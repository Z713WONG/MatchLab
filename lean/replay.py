"""Replay isolated components against prebuilt, pinned dependencies (Python 3.12)."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parent
# Independent of the case descriptions and of any particular run.
CASES = """reversal-means reversal-pose counts-cell clusters-count hidden-balance
threshold-lens contact-clamp obstructions-sign ensemble-sign transverse-sign
geometry-endpoint pools-shift rates-product rays-spacing rings-boundary stability-shift""".split()
COMPONENTS = list(dict.fromkeys(k.split('-')[0] for k in CASES))
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
LOCK = 'f7859d61b8941db15b3a802fbecb6d0cde2b7dda128705df36aed3438fcfb26c'
VERSION = '4.37.1'
COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'


class Failure(Exception):
    def __init__(self, where, reason, code=4):
        self.code = code
        label = {2: 'UNEXPECTED_ACCEPTANCE', 3: 'WRONG_FAILURE',
                 4: 'INFRASTRUCTURE', 5: 'INVENTORY_OR_AUDIT'}[code]
        super().__init__(f'{where} {label} exit={code} {reason}')


def need(ok, where, message, code=4):
    if not ok:
        raise Failure(where, message, code)


def read(p):
    return p.read_text(encoding='utf-8-sig')


def unique(pairs):
    data = {}
    for k, v in pairs:
        need(k not in data, k, 'duplicate JSON field', 5)
        data[k] = v
    return data


def load(p):
    return json.loads(read(p), object_pairs_hook=unique)


def digest(p):
    return sha256(read(p).encode('utf-8')).hexdigest()


def fresh(out):
    if out.exists():
        # Revoke an earlier completion record without reusing objects or logs.
        marker = out/'pass.json'
        if marker.is_file():
            marker.rename(out/('invalidated-' + uuid.uuid4().hex + '.json'))
        raise Failure('suite', 'output already exists, choose a fresh directory')
    out.mkdir(parents=True)


def inventory(names, expected, where):
    got, want = Counter(names), Counter(expected)
    need(got == want and len(got) > 0 and all(v == 1 for v in got.values()),
         where, f'missing {list(want-got)[:4]}, extra {list(got-want)[:4]}', 5)


def validate(root):
    rows = load(root/'cases.json')
    inventory([r['id'] for r in rows], CASES, 'cases')
    cases = {r['id']: r for r in rows}
    lock = root/'inventory.json'
    need(digest(lock) == LOCK, 'inventory', 'unexpected source inventory', 5)
    fixed = load(lock)
    paths = {p.relative_to(root).as_posix(): p for p in root.rglob('*')
             if p.is_file() and (p.suffix in ('.lean', '.olean', '.ilean', '.ir') or
                                 p.name in ('versions.json','lean-toolchain'))}
    inventory(paths.keys(), fixed['files'].keys(), 'sources')
    for key, r in cases.items():
        need(r['component'] == key.split('-')[0], key, 'wrong component', 5)
        a, b = [read(root/'controls'/key/f'{role}.lean') for role in ('Positive','Negative')]
        target = '\n    ' + r['correct'] + ' := by\n'
        need(a.count(target) == 1 and a != b and
             a.replace(target, '\n    '+r['mutation']+' := by\n') == b and
             b.splitlines()[r['line']-1] == '  exact witness', key, 'invalid mutation pair', 5)
    for comp in COMPONENTS:
        src = root/comp
        names = re.findall(r'(?m)^#print axioms\s+(\S+)', read(src/'Audit.lean'))
        inventory(names, fixed['names'][comp], comp+'/Audit')
        need(read(src/'lean-toolchain').strip() == 'leanprover/lean4:v'+VERSION,
             comp, 'wrong toolchain', 5)
    for name, p in paths.items():
        need(not p.is_symlink() and p.resolve() == p.absolute() and
             digest(p) == fixed['files'][name], name, 'changed source', 5)
    need(digest(root/'cases.json') == fixed['cases'], 'cases', 'changed oracle', 5)
    return cases, fixed


def environment(root, out, cfg):
    binary = Path(cfg['runtime_bin'])/('lean.exe' if os.name == 'nt' else 'lean')
    libs = [Path(p) for p in cfg['lean_path']]
    dynamic = [Path(p) for p in cfg['dynamic_library_paths']]
    manifest = Path(cfg['manifest'])
    need(binary.is_absolute() and binary.is_file() and manifest.is_absolute(),
         'toolchain', 'missing binary or manifest')
    packages = load(manifest)['packages']
    pins = {p['name']: p['rev'] for p in packages}
    need(len(pins) == len(packages), 'dependencies', 'duplicate package')
    for name in COMPONENTS:
        need(load(root/name/'versions.json') == pins, name, 'dependency revision mismatch')
    expected = {p: manifest.parent/'.lake/packages'/p/'.lake/build/lib/lean' for p in pins}
    need(all(p.is_absolute() and p.is_dir() for p in libs + dynamic),
         'dependencies', 'missing library directory')
    active = {p for p in expected if p != 'Cli' or expected[p] in libs}
    inventory(libs, [expected[p] for p in active], 'dependency paths')
    for k in active:
        need(next(expected[k].rglob('*.olean'), None) is not None, k, 'empty dependency')
    allowed = {binary.parent} | {p.parent for p in libs} | {p.parents[1]/'bin' for p in libs}
    need(set(dynamic) <= allowed, 'dependencies', 'unregistered runtime path')
    env = {k:v for k,v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_'))}
    env.update(LEAN_NUM_THREADS='2', TMP=str(out), TEMP=str(out), TMPDIR=str(out),
               PATH=os.pathsep.join([*map(str,dynamic), env['PATH']]))
    v = subprocess.run([binary,'--version'], env=env, cwd=out, capture_output=True, timeout=30)
    version = v.stdout.decode('utf-8').strip()
    need(v.returncode == 0 and not v.stderr and
         re.fullmatch(r'Lean \(version 4\.37\.1, [^,]+, commit '+COMMIT+r', Release\)',version),
         'toolchain', 'unexpected version '+version)
    (out/'version.txt').write_text(version+'\n'+json.dumps(pins,indent=2), encoding='utf-8')
    return binary, libs, env


def messages(data, file, tag):
    need(data.strip(), tag, 'empty compiler output')
    try:
        rows = [json.loads(s, object_pairs_hook=unique) for s in data.decode('utf-8').splitlines()]
    except (ValueError, UnicodeError) as exc:
        raise Failure(tag, f'malformed compiler output {exc}') from exc
    for m in rows:
        need(isinstance(m,dict) and m.get('severity') in ('information','warning','error')
             and isinstance(m.get('data'),str) and bool(m['data'].strip())
             and m.get('fileName','').replace('\\','/') == file
             and all(type(m.get('pos',{}).get(k)) is int for k in ('line','column')),
             tag, 'unexpected diagnostic format or file')
        need(not re.search(r"uses .sorry.|sorryAx|ofReduceBool|out of memory|stack overflow|"
                           r"heartbeat|maximum recursion|interrupted|timeout|kernel exception|panic",
                           m['data'],re.I) if m['severity'] != 'information' else True,
             tag, 'resource or unsoundness diagnostic')
    return rows


def completion(rows, line, tag):
    matches = [m for m in rows if m['severity']=='information' and
               m['pos']['line']==line and m['data'].strip()=='Nat : Type']
    need(len(matches)==1,tag,'missing completion diagnostic')


def evaluate(case, role, rc, rows, end):
    key = case['id']
    need(role in ('Positive','Negative'), key, 'unknown role',5)
    need(rc in (0,1), key, f'compiler exit {rc}')
    errors = [m for m in rows if m['severity']=='error']
    if role=='Negative' and rc==0 and not errors:
        raise Failure(key,'mutated target elaborated',2)
    if errors and re.search(r'unknown module|object file|failed to open|unknown package',
                            '\n'.join(m['data'] for m in errors),re.I):
        raise Failure(key,'missing dependency')
    need(not any(m['severity']=='warning' for m in rows), key, 'unexpected warning',3)
    if role=='Positive':
        need(rc==0 and not errors, key, 'positive proof rejected',3)
        verdict = 'POSITIVE_COMPILED'
    else:
        need(rc==1 and len(errors)==1,key,f'expected one rejection, saw {len(errors)}',3)
        m = errors[0]
        line = case['line']
        expected = ('Type mismatch\n  witness\nhas type\n  '+case['actual']+
                    '\nbut is expected to have type\n  '+case['expected'])
        need(m['pos']==dict(line=line,column=2) and m.get('endPos')==dict(line=line,column=15)
             and m['data'].strip()==expected, key, 'wrong span, term or type pair',3)
        verdict = 'INTENDED_REJECTION'
    completion(rows,end,key)
    notes = [m['data'].strip() for m in rows if m['severity']=='information']
    allowed = ['Nat : Type']
    if key == 'stability-shift':
        allowed.insert(0,'PHYS437.InteriorStability.g106_certificate : certify g106 106 231 89 187 3 180 = true')
    need(notes==allowed,key,'unexpected compiler output')
    return verdict


def audit(names, rows, tag):
    found = {}
    for m in rows:
        s = m['data'].strip()
        need('sorryAx' not in s and 'ofReduceBool' not in s, tag, 'untrusted proof',5)
        if 'depends on axioms' not in s and 'does not depend on any axioms' not in s:
            continue
        hit = re.fullmatch(r"'(.+?)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)",s)
        need(hit and m['severity']=='information', tag, 'malformed axiom report',5)
        name, axioms = hit.groups()
        used = [x.strip() for x in axioms.split(',')] if axioms else []
        need(name not in found and set(used) <= ALLOWED,tag, f'duplicate or unsafe {name} {used}',5)
        found[name] = used
    inventory(found.keys(), names, tag)
    return found

def execute(command, env, cwd, tag, timeout):
    try:
        return subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Failure(tag, str(e)) from e


def invoke(binary, env, cwd, file, log, tag, extra=(), timeout=1750):
    start = time.monotonic()
    r = execute([binary,'-j2','--json',*extra,file],env,cwd,tag,timeout)
    log.write_bytes(r.stdout)
    print(tag, 'lean_exit', r.returncode, 'seconds', round(time.monotonic()-start,2),flush=True)
    if r.stderr:
        log.with_suffix('.stderr').write_bytes(r.stderr)
        raise Failure(tag, 'unexpected stderr')
    need(r.returncode in (0,1), tag, f'compiler exit {r.returncode}')
    return r.returncode, messages(r.stdout,file,tag)


def component(root, name, dest, tools, fixed):
    binary, paths, env = tools
    src, obj = dest/'src', dest/'objects'
    obj.mkdir(parents=True)
    src.mkdir()
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str,[obj,*paths])),
               TMP=str(dest), TEMP=str(dest), TMPDIR=str(dest))
    modules = {'.'.join(p.relative_to(root/name).with_suffix('').parts):p
               for p in (root/name).rglob('*.lean')}
    done = {}
    visiting = set()

    def build(key):
        if key in done or key not in modules:
            return
        tag = name+'/'+key
        need(key not in visiting,tag,'circular import')
        visiting.add(key)
        path = modules[key]
        code = read(path)
        for imp in re.findall(r'(?m)^\s*(?:public\s+)?import\s+([\w.]+)',code):
            build(imp)
        rel = path.relative_to(root/name)
        target = obj/rel.with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        need(not target.exists(),tag,'stale object')
        (src/rel).parent.mkdir(parents=True,exist_ok=True)
        text = code.rstrip()+'\n\n#check Nat\n'
        (src/rel).write_text(text,encoding='utf-8',newline='\n')
        extra = () if key == 'Audit' else ('-o',str(target))
        rc, rows = invoke(binary,env,src,rel.as_posix(),dest/(key+'.jsonl'),tag,extra)
        need(rc==0 and not any(m['severity']=='error' for m in rows),tag,'compilation failed')
        completion(rows,text.count('\n'),tag)
        if key=='Audit':
            reports = audit(fixed['names'][name],rows,tag)
            (dest/'axioms.json').write_text(json.dumps(reports,indent=2),encoding='utf-8')
        else:
            need(target.is_file() and target.stat().st_size>0,tag,'missing object')
        done[key] = True
        visiting.remove(key)

    for key in sorted(set(modules)-{'Audit'}):
        build(key)
    build('Audit')
    inventory(done.keys(),modules.keys(),name)
    return env, len(done)-1


def run_case(root, case, role, dest, binary, env, change=None):
    key = case['id']
    tag = key+'/'+role
    dest.mkdir(parents=True)
    file = role+'.lean'
    source = read(root/'controls'/key/file)
    if change:
        source = change(source)
    (dest/file).write_text(source,encoding='utf-8',newline='\n')
    rc, rows = invoke(binary,env,dest,file,dest/'compiler.jsonl',tag)
    verdict = evaluate(case,role,rc,rows,len(source.splitlines()))
    print(key,verdict,flush=True)
    return verdict


def run(selection, out, cfg, root=ROOT):
    fresh(out)
    cases, fixed = validate(root)
    tools = environment(root,out,load(cfg))
    names = COMPONENTS if selection=='all' else [selection]
    plan = [k for k in CASES if cases[k]['component'] in names]
    envs, modules, results, failures = {}, {}, [], []
    for name in names:
        envs[name], modules[name] = component(root,name,out/name,tools,fixed)
    for k in plan:
        for role in ['Positive','Negative']:
            try:
                result = run_case(root,cases[k],role,out/'controls'/k/role,
                                  tools[0],envs[cases[k]['component']])
                results.append((k,role,result))
            except Failure as e:
                print(e,file=sys.stderr,flush=True)
                failures.append(e)
    if failures:
        raise failures[0]
    inventory(results,[(k,r,s) for k in plan for r,s in
              [('Positive','POSITIVE_COMPILED'),('Negative','INTENDED_REJECTION')]],'suite')
    validate(root)
    result = dict(components=modules,audits={n:len(fixed['names'][n]) for n in names},
                  results=results,inventory=LOCK,run=uuid.uuid4().hex)
    temp = out/'result.tmp'
    temp.write_text(json.dumps(result,indent=2),encoding='utf-8')
    temp.rename(out/'pass.json')
    print(selection,'PASS',len(plan),'pairs',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('component', choices=['all',*COMPONENTS])
    parser.add_argument('output', type=Path)
    parser.add_argument('config', type=Path)
    args = parser.parse_args()
    try:
        run(args.component,args.output.resolve(),args.config.resolve())
    except Failure as error:
        print(error,file=sys.stderr)
        return error.code
    except Exception as error:
        print(Failure(args.component,repr(error)),file=sys.stderr)
        return 4
    return 0


if __name__ == '__main__':
    sys.exit(main())

