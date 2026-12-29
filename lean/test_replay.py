"""Offline regression entry point. Use a fresh directory and the replay configuration."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import argparse

sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay as r


def rejects(tag, code, func):
    try:
        func()
    except r.Failure as exc:
        r.need(exc.code == code, tag, f'unexpected failure category {exc}')
        print('DETECTED', tag, str(exc), flush=True)
        return
    raise RuntimeError('Gate failed to reject '+tag)


def fixtures(out):
    out.mkdir()
    root = out/'copy'
    shutil.copytree(r.ROOT, root)
    cases, fixed = r.validate(root)
    key = 'reversal-means'
    spec = cases[key]
    path = root/'cases.json'
    save = path.read_bytes()
    for name,rows in [('omission',list(cases.values())[1:]),
                      ('duplicate',[*cases.values(),spec])]:
        path.write_text(json.dumps(rows),encoding='utf-8')
        rejects('manifest '+name,5,lambda:r.validate(root))
    path.write_bytes(save)
    p = root/'reversal/Audit.lean'
    old = r.read(p)
    first = next(s for s in old.splitlines() if s.startswith('#print axioms'))
    p.write_text(old.replace(first,''),encoding='utf-8')
    rejects('audit omission',5,lambda:r.validate(root))
    p.write_text(old+'\n'+first+'\n',encoding='utf-8')
    rejects('audit duplicate',5,lambda:r.validate(root))
    p.write_text(old,encoding='utf-8')
    (root/'reversal/stale.olean').write_bytes(b'old object')
    rejects('object in source',5,lambda:r.validate(root))
    stale = out/'old-run'
    stale.mkdir()
    (stale/'pass.json').write_text('{}',encoding='utf-8')
    rejects('stale run',4,lambda:r.run('all',stale,Path('unused'),root))
    r.need(not (stale/'pass.json').exists(),'stale','old pass marker survived')
    for text in (b'',b'{}',b'{',b'panic\n'):
        rejects('empty or malformed output',4,lambda:r.messages(text,'Negative.lean',key))
    end = 70
    def pos(line,column):
        return dict(line=line,column=column)
    info = dict(severity='information',data='Nat : Type',pos=pos(end,0))
    err = dict(severity='error',pos=pos(spec['line'],2),endPos=pos(spec['line'],15),
               data='Type mismatch\n  witness\nhas type\n  '+spec['actual']+
                    '\nbut is expected to have type\n  '+spec['expected'])
    def judge(rc,rows):
        return r.evaluate(spec,'Negative',rc,rows,end)
    r.need(judge(1,[err,info])=='INTENDED_REJECTION',key,'fixture baseline')
    for title,code,rc,rows in [
        ('extra error',3,1,[err,err,info]),
        ('stray information',4,1,[err,dict(info,data='unrelated'),info]),
        ('type change',3,1,[dict(err,data=err['data']+'?'),info]),
        ('wrong line',3,1,[dict(err,pos=pos(9,2)),info]),
        ('wrong column',3,1,[dict(err,endPos=pos(spec['line'],14)),info]),
        ('truncated output',4,1,[err]),
        ('crash',4,9,[err,info]),
        ('missing diagnostic',3,1,[info]),
        ('acceptance',2,0,[info])]:
        rejects(title,code,lambda:judge(rc,rows))
    for title,s in [('extra axiom',"'foo' depends on axioms: [propext, Custom]"),
                    ('malformed axiom',"'foo' depends on axioms: []")]:
        rejects(title,5,lambda:r.audit(['foo'],[dict(info,data=s)],'audit'))
    rejects('absent report',5,lambda:r.audit(['foo'],[],'audit'))
    rejects('duplicate result',5,lambda:r.inventory(['a','a'],['a'],'aggregation'))
    rejects('missing result',5,lambda:r.inventory([],['a'],'aggregation'))
    # Real subprocess timeout on a disposable child, independent of Lean runtime.
    sleeper = out/'sleep.py'
    sleeper.write_text('import time\ntime.sleep(5)\n',encoding='utf-8')
    rejects('timeout',4,lambda:r.execute(
            [sys.executable,'-I','-B','-X','utf8',sleeper.name],
            os.environ.copy(),out,'timeout',0.2))
    print('PARSER AND INVENTORY FIXTURES PASS',flush=True)


def compiler_tests(out, config, objects):
    out.mkdir()
    root = out/'source'
    shutil.copytree(r.ROOT,root)
    cases, _ = r.validate(root)
    binary, libs, env = r.environment(root,out,config)
    env['LEAN_PATH'] = os.pathsep.join(map(str,[objects,*libs]))
    means, pose = 'reversal-means','reversal-pose'

    def trial(label,k,role='Negative',change=None):
        return r.run_case(root,cases[k],role,out/label/k/role,binary,env,change)

    for k in [means,pose]:
        r.need(trial('baseline',k,'Positive')=='POSITIVE_COMPILED',k,'positive')
        r.need(trial('baseline',k)=='INTENDED_REJECTION',k,'baseline')
    for k,other in [(means,pose),(pose,means)]:
        label = 'disable-'+k
        def correct(s):
            return s.replace(cases[k]['mutation'],cases[k]['correct'],1)
        rejects(label,2,lambda:trial(label,k,change=correct))
        r.need(trial(label,other)=='INTENDED_REJECTION',other,'sibling masked')
        print('SIBLING',other,'remains effective with',k,'disabled',flush=True)
    def stuck(s):
        return s.split('example')[0]+'example : mean initial line < mean treated line := by decide +kernel\n#check Nat\n'
    for label,code,change in [
        ('reduction',3,stuck),
        ('import',4,lambda s:s.replace('import BridgeReversal','import MissingBridgeDependency')),
        ('syntax',3,lambda s:s.replace('exact witness','exact )')),
        ('unknown',3,lambda s:s.replace('exact witness','exact absentWitness')),
        ('stray',3,lambda s:s.replace('#check Nat','#check absentWitness\n#check Nat'))]:
        rejects(label,code,lambda:trial(label,means,change=change))
    rejects('broken positive',3,lambda:trial('broken-positive',pose,'Positive',
        lambda s:s.replace('exact witness','exact absentWitness')))
    log = r.read(out/'reduction'/means/'Negative/compiler.jsonl')
    r.need('failed to reduce' in log and 'Reduction got stuck' in log,means,'wrong reduction fixture')
    print('COMPILER REGRESSIONS PASS',sys.flags.optimize,flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('config',type=Path,nargs='?')
    args = parser.parse_args()
    out = args.output.resolve()
    r.fresh(out)
    fixtures(out/'fixtures')
    if args.config:
        _, fixed = r.validate(r.ROOT)
        config = r.load(args.config)
        tools = r.environment(r.ROOT,out,config)
        r.component(r.ROOT,'reversal',out/'reversal',tools,fixed)
        compiler_tests(out/'real',config,out/'reversal/objects')


if __name__=='__main__':
    main()

