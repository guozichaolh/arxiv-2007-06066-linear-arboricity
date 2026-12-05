import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

WORKSPACE = Path(r"E:\lunwen\arxiv-2007-06066")
LEAN_SRC = WORKSPACE / "lean"
LEAN_BUILD = LEAN_SRC / "build"
LEAN_EXE = Path(r"C:\Users\Administrator\.elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe")
TOOLCHAIN_DIR = Path(r"C:\Users\Administrator\.elan\toolchains\leanprover--lean4---v4.33.1\lib\lean")

FC_PKGS = Path(r"E:\oma\open-math-agents\.oma\formal-conjectures\.lake\packages")
PKG_LIB_DIRS = [
    FC_PKGS / "mathlib" / ".lake" / "build" / "lib" / "lean",
    FC_PKGS / "batteries" / ".lake" / "build" / "lib" / "lean",
    FC_PKGS / "aesop" / ".lake" / "build" / "lib" / "lean",
    FC_PKGS / "Qq" / ".lake" / "build" / "lib" / "lean",
    FC_PKGS / "importGraph" / ".lake" / "build" / "lib" / "lean",
    FC_PKGS / "LeanSearchClient" / ".lake" / "build" / "lib" / "lean",
    FC_PKGS / "plausible" / ".lake" / "build" / "lib" / "lean",
    FC_PKGS / "proofwidgets" / ".lake" / "build" / "lib" / "lean",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def build_env():
    env = os.environ.copy()
    paths = [str(LEAN_BUILD)] + [str(d) for d in PKG_LIB_DIRS]
    if TOOLCHAIN_DIR.exists():
        paths.append(str(TOOLCHAIN_DIR))
    env["LEAN_PATH"] = ";".join(paths)
    return env


def compile_statement():
    src = LEAN_SRC / "OMAStatements" / "S_arxiv_2007_06066.lean"
    out = LEAN_BUILD / "OMAStatements" / "S_arxiv_2007_06066.olean"
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(LEAN_EXE),
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-o",
        str(out),
        "-R",
        str(LEAN_SRC),
        str(src),
    ]
    print("Compiling statement:", " ".join(cmd))
    res = subprocess.run(cmd, env=build_env(), capture_output=True, text=True, encoding="utf-8", errors="replace")
    if res.stdout:
        print(res.stdout)
    if res.stderr:
        print(res.stderr, file=sys.stderr)
    if res.returncode != 0:
        print(f"Statement compile failed with rc={res.returncode}", file=sys.stderr)
        sys.exit(res.returncode)
    print(f"OK: {out} ({out.stat().st_size} bytes)")


def lint_oma_rules(lean_path: Path):
    text = lean_path.read_text(encoding="utf-8")
    errors = []
    if '"' in text:
        errors.append("Contains double-quote character '\"' (forbidden by OMA lint)")
    for bad in ["sorry", "admit", "axiom ", "native_decide", "decide := true", "sorryAx", "#print", "#check", "#eval", "unsafe ", "partial "]:
        if re.search(r"\b" + re.escape(bad.strip()) + r"\b" if bad[0].isalpha() else re.escape(bad), text):
            errors.append(f"Contains forbidden token: {bad.strip()}")
    if errors:
        print("LINT WARNINGS/ERRORS:")
        for e in errors:
            print("  -", e)
        return False
    return True


def check_file(lean_path: Path, axioms_decls=None, out_olean: Path = None):
    if not lean_path.exists():
        print(f"File not found: {lean_path}", file=sys.stderr)
        sys.exit(1)
    lint_ok = lint_oma_rules(lean_path)
    cmd = [str(LEAN_EXE), "-R", str(LEAN_SRC)]
    if out_olean is not None:
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        cmd.extend(["-o", str(out_olean)])
    cmd.append(str(lean_path))
    print("Checking:", " ".join(cmd))
    res = subprocess.run(cmd, env=build_env(), capture_output=True, text=True, encoding="utf-8", errors="replace")
    if res.stdout:
        print(res.stdout)
    if res.stderr:
        print(res.stderr, file=sys.stderr)
    if res.returncode != 0:
        print(f"Lean check FAILED with rc={res.returncode}", file=sys.stderr)
        sys.exit(res.returncode)
    print("Lean compile OK!")

    if axioms_decls:
        src = lean_path.read_text(encoding="utf-8")
        extra = "\n" + "\n".join(f"#print axioms {d}" for d in axioms_decls) + "\n"
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".lean", dir=str(lean_path.parent), delete=False, encoding="utf-8"
        ) as tf:
            tf.write(src + extra)
            tmp_path = Path(tf.name)
        try:
            cmd_ax = [str(LEAN_EXE), "-R", str(LEAN_SRC), str(tmp_path)]
            res_ax = subprocess.run(cmd_ax, env=build_env(), capture_output=True, text=True, encoding="utf-8", errors="replace")
            print("--- Axiom audit ---")
            print(res_ax.stdout)
            if res_ax.stderr:
                print(res_ax.stderr, file=sys.stderr)
            if res_ax.returncode != 0:
                print(f"Axiom audit failed rc={res_ax.returncode}", file=sys.stderr)
                sys.exit(res_ax.returncode)
            for line in res_ax.stdout.splitlines():
                m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
                if m:
                    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
                    bad = axs - ALLOWED_AXIOMS
                    if bad:
                        print(f"FORBIDDEN AXIOMS: {bad}", file=sys.stderr)
                        sys.exit(1)
            print("Axioms OK (all within {propext, Classical.choice, Quot.sound})")
        finally:
            if tmp_path.exists():
                tmp_path.unlink()

    if not lint_ok:
        sys.exit(2)


def main():
    args = sys.argv[1:]
    if not args or args[0] == "--compile-statement":
        compile_statement()
        return
    file_arg = Path(args[0])
    axioms = []
    out_olean = None
    i = 1
    while i < len(args):
        if args[i] == "--axioms":
            i += 1
            while i < len(args) and not args[i].startswith("--"):
                axioms.append(args[i])
                i += 1
        elif args[i] == "--out":
            out_olean = Path(args[i + 1])
            i += 2
        else:
            print(f"Unknown arg: {args[i]}", file=sys.stderr)
            sys.exit(1)
    check_file(file_arg, axioms_decls=axioms, out_olean=out_olean)


if __name__ == "__main__":
    main()
