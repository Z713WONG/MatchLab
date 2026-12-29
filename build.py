"""Build standalone notes and volume from one set of chapter sources."""
from pathlib import Path
import subprocess
import sys
import shutil
import tempfile

root = Path(__file__).resolve().parent
pdf = root / "pdf"
pdf.mkdir(exist_ok=True)
out = Path(tempfile.mkdtemp(prefix="tex-", dir=root.parent / "build" if (root.parent / "build").is_dir() else root.parent))
print("Build logs", out, flush=True)
sources = sorted((root / "notes").glob("[0-9][0-9]*.tex"))
volume = r"""\input{notes/style}
\noindent{\Large Occupancy and competition in matching and bridge models}
\par\medskip\noindent Zhaolin Wang\par
\tableofcontents
"""
jobs = {}
for i, p in enumerate(sources):
    body = r"\input{notes/" + p.name + "}\n"
    volume += "\\clearpage\n" + body
    jobs[p.stem] = (
        r"\input{notes/style}" + "\n"
        + r"\setcounter{section}{" + str(i) + "}\n"
        + r"\thispagestyle{firstnote}" + "\n"
        + body
    )
jobs["volume"] = volume
for job, tex in jobs.items():
    if sys.argv[1:] and job not in sys.argv[1:]:
        continue
    wrapper = out / (job + ".tex")
    wrapper.write_text(tex + "\\end{document}\n", encoding="utf-8")
    for run in range(5):
        with (out / f"{job}.{run}.txt").open("wb") as f:
            result = subprocess.run(
                [
                    "pdflatex", "-no-shell-escape", "-halt-on-error",
                    "-interaction=nonstopmode", "-file-line-error",
                    "-output-directory=" + str(out), str(wrapper),
                ],
                cwd=root, stdout=f, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            print((out / f"{job}.{run}.txt").read_text(encoding="utf-8", errors="replace")[-1200:])
            raise SystemExit(1)
        log = (out / (job + ".log")).read_text(encoding="utf-8", errors="replace")
        if run and not any(x in log for x in ["Rerun to get", "undefined", "rerunfilecheck Warning"]):
            break
    print(
        job,
        *[s for s in log.splitlines() if any(x in s for x in ("Overfull", "Missing character", "undefined", "duplicate", "Warning:", "Output written"))],
        sep="\n", flush=True,
    )
    if any(x in log for x in ("Overfull", "undefined", "Missing character", "duplicate ignored", "Rerun to get", "rerunfilecheck Warning")):
        raise RuntimeError(job + " needs inspection")
    shutil.copyfile(out / (job + ".pdf"), pdf / (job + ".pdf"))
