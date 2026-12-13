"""本地与 CI 共用的验证入口。可选导出证明并交给两个内核复核。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
EXPORT_REV = "076e8e57707e813375e8f9da8bf989799ace9680"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def run(*cmd, **kwargs):
    print("+", *cmd, flush=True)
    return subprocess.run(cmd, cwd=ROOT, check=True, **kwargs)


def output(*cmd, **kwargs):
    try:
        text = run(*cmd, stdout=subprocess.PIPE, **kwargs).stdout.decode("utf-8")
    except subprocess.CalledProcessError as err:
        print(err.stdout.decode("utf-8", "replace"), flush=True)
        raise
    print(text.strip(), flush=True)
    return text


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def tests():
    source = (ROOT / "ArithmeticTensor.lean").read_bytes()
    print("Source SHA-256", hashlib.sha256(source).hexdigest())
    forbidden = rb"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern)\b"
    for path in [ROOT / "ArithmeticTensor.lean", *ROOT.glob("Tests/*.lean")]:
        require(not re.search(forbidden, path.read_bytes()), f"Review {path}")
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {expected}," in output("lean", "--version"), "Wrong Lean version")
    run("lake", "build")
    for name in ["Statement", "Examples", "Axioms"]:
        run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
            f"Tests/{name}.lean")
    audit = (ROOT / "Tests/Axioms.lean").read_text(encoding="utf-8")
    targets = re.findall(r"^#print axioms (TwoErrors\.\w+)$", audit, re.M)
    require(len(set(targets)) == 8, "Expected eight audited declarations")
    print("Passed statement, examples and axiom checks", flush=True)
    return targets


def replay(exporter, checkers, targets, directory):
    rev = output("git", "-C", exporter, "rev-parse", "HEAD").strip()
    require(rev == EXPORT_REV, "Unexpected lean4export revision")
    lib = exporter / ".lake/build/lib/lean"
    require((lib / "Export.olean").is_file(), "Build Export with the project toolchain first")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(lib)
    proof = directory / "proof.ndjson"
    with proof.open("wb") as out:
        run("lake", "env", "lean", "-s32768", "--run", exporter / "Main.lean",
            "ArithmeticTensor", "--", "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
            *targets, *AXIOMS, env=env, stdout=out)
    with proof.open("rb") as data:
        digest = hashlib.file_digest(data, "sha256").hexdigest()
    print("Export SHA-256", digest, flush=True)
    cfg = directory / "nanoda.json"
    pp = directory / "statements.txt"
    pp.touch()  # Nanoda opens an existing file for the printed declarations.
    cfg.write_text(json.dumps({
        "export_file_path": str(proof), "use_stdin": False,
        "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
        "num_threads": 4, "nat_extension": True, "string_extension": True,
        "print_success_message": True, "pp_declars": targets,
        "pp_output_path": str(pp), "pp_to_stdout": False,
        "pp_options": {"proofs": False, "width": 110}
    }), encoding="utf-8")
    env = os.environ.copy()
    env["PATH"] = str(checkers) + os.pathsep + env["PATH"]
    suffix = ".exe" if os.name == "nt" else ""
    n = output(checkers / ("nanoda_bin" + suffix), cfg, env=env, stderr=subprocess.STDOUT)
    require("with no errors" in n, "Nanoda did not confirm success")
    statements = pp.read_text(encoding="utf-8")
    require(all(t in statements for t in targets), "Missing exported theorem")
    k = output(checkers / ("leanchecker" + suffix), "--from-export", proof,
               env=env, stderr=subprocess.STDOUT)
    require("accepts the solution" in k, "Lean kernel did not confirm success")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exporter", type=Path, help="built lean4export checkout")
    parser.add_argument("--checkers", type=Path, help="Lean 4.36.0 bin directory")
    args = parser.parse_args()
    if bool(args.exporter) != bool(args.checkers):
        parser.error("Supply both --exporter and --checkers for independent replay")
    targets = tests()
    if args.exporter:
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as folder:
            replay(args.exporter.resolve(), args.checkers.resolve(), targets, Path(folder))


if __name__ == "__main__":
    main()
