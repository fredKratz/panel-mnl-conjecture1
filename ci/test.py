"""Negative controls for ci/check.py. Everything runs on scratch copies; the checkout is only read.

Usage: python3 ci/test.py
"""
import json, shutil, subprocess, sys, tempfile, time
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
from check import ROOT, Reject

SOURCES = {p.stem: p.read_text(encoding="utf-8") for p in (ROOT / "proofs").glob("*.lean")}
PINS = json.loads((ROOT / "ci/pins.json").read_text())
passed = 0


def expect(label, wanted, action):
    """`action` must reject with a message containing `wanted`; with wanted=None it must accept."""
    global passed
    try:
        action()
        got = None
    except Reject as e:
        got = str(e)
    if (got is None) != (wanted is None) or (wanted and wanted not in got):
        raise SystemExit(f"CONTROL FAILED: {label}: expected {wanted or 'acceptance'}, got {got or 'acceptance'}")
    passed += 1
    print(f"ok: {label}: {got or 'accepted'}", flush=True)


def edit(name, old, new):
    """The source of a proof file with one exact replacement."""
    if SOURCES[name].count(old) != 1:
        raise SystemExit(f"CONTROL IS STALE: the text to replace is not unique in {name}.lean: {old!r}")
    return SOURCES[name].replace(old, new)


def tree(folder, changes):
    """A scratch copy of the files that the checker reads, with `changes` {path: text} applied."""
    shutil.copytree(ROOT / "proofs", folder / "proofs")
    for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(ROOT / f, folder / f)
    for path, text in changes.items():
        (folder / path).write_text(text, encoding="utf-8")


def source_check(changes):
    """The part of the check that needs no Lean."""
    with tempfile.TemporaryDirectory() as tmp:
        tree(Path(tmp), changes)
        check.check_text(check.read_sources(Path(tmp)), PINS)


def source_controls():
    def case(label, wanted, changes):
        expect(label, wanted, lambda: source_check(changes))

    def added(text, name="Completeness"):
        return {f"proofs/{name}.lean": SOURCES[name] + "\n" + text + "\n"}

    case("unmodified tree", None, {})
    case("'constant' in a comment", None, added("-- a constant\n/- a /- nested constant -/ sorry -/"))
    case("set_option autoImplicit false", None, added("set_option autoImplicit false"))
    for text in ("theorem t : 1 = 2 := by sorry", "theorem t : 1 = 2 := by admit", "axiom t : 1 = 2",
                 "example := sorryAx", "example : 1 = 1 := by native_decide", "unsafe def t := 1",
                 "#eval 1", "run_cmd pure ()", "macro \"t\" : term => `(1)", "elab \"t\" : term => 1",
                 "initialize pure ()", "constant t : Nat", "@[implemented_by id] def t := 1",
                 "@[extern \"t\"] def t := 1", "example := Lean.ofReduceBool", "#print axioms",
                 "set_option maxRecDepth 9", "set_option autoImplicit true",
                 "local notation \"ℓ\" => 0", "attribute [simp] id"):
        case(f"token: {text}", "restricted token in proofs/Completeness.lean", added(text))
    # Text that looks like a comment or string but is not one.
    case("sorry after a string with --", "restricted token", added('example := "--"; example := sorry'))
    case("sorry after a string with /-", "restricted token", added('example := "/-"\nexample := sorry -- -/'))
    case("sorry after a quote character", "restricted token", added("example := '\"'\nexample := sorry -- \""))
    case("sorry after a nested comment", "restricted token", added("/- /- -/ -/ example := sorry"))

    case("changed definition: ell", "pinned definition changed: PanelMNL.ell", {
        "proofs/PanelMNL.lean": edit("PanelMNL", "* (T - 2 - j) * Q ^ (j + 1))).foldl", "* (T - 2 - j) * Q ^ j)).foldl")})
    case("changed definition: IsValidMoment", "pinned definition changed: PanelMNL.IsValidMoment", {
        "proofs/PanelMNL.lean": edit("PanelMNL", "seqSum (fun y => m y * jointProb M y₀ α y) = 0\n\ntheorem validMoment_zero",
                                     "seqSum (fun y => m y * jointProb M y₀ α y) = m (fun _ => y₀)\n\ntheorem validMoment_zero")})
    case("changed definition: Statement.IsValid", "pinned definition changed: PanelMNL.Statement.IsValid", {
        "proofs/Statement.lean": edit("Statement", "∑ y, m y * jointProb z y₀ α y = 0\n", "0 * ∑ y, m y * jointProb z y₀ α y = 0\n")})
    case("new definition in Statement.lean", "no entry in ci/pins.json: PanelMNL.Statement.extra", {
        "proofs/Statement.lean": edit("Statement", "end PanelMNL.Statement", "def extra := 1\n\nend PanelMNL.Statement")})

    case("unregistered file", "unregistered Lean file: proofs/Extra.lean", {"proofs/Extra.lean": "import PanelMNL\n"})
    lib = '\n[[lean_lib]]\nname = "Extra"\nsrcDir = "proofs"\n'
    lakefile = (ROOT / "lakefile.toml").read_text()
    case("registered but unreachable file", "not reachable from proofs/Proofs.lean: Extra",
         {"proofs/Extra.lean": "import PanelMNL\n", "lakefile.toml": lakefile + lib})
    case("Mathlib import in PanelMNL.lean", "PanelMNL.lean must not import Mathlib",
         {"proofs/PanelMNL.lean": edit("PanelMNL", "\nnamespace PanelMNL\n", "\nimport Mathlib.Data.Nat.Basic\n\nnamespace PanelMNL\n")})
    case("other toolchain", "toolchain pin changed", {"lean-toolchain": "leanprover/lean4:v4.33.0\n"})
    case("other Mathlib revision", "Mathlib pin changed", {"lakefile.toml": lakefile.replace('"v4.33.1"', '"master"')})
    expect("other dependency commit", "dependency revisions in lake-manifest.json differ",
           lambda: check.check_packages(ROOT, {"packages": {**PINS["packages"], "mathlib": "0" * 40}}))
    case("extra Lean options", "unexpected settings", {"lakefile.toml": 'moreLeanArgs = ["-DwarningAsError=false"]\n' + lakefile})


def lean_controls(work):
    """One build of the real tree, then small changes on top of it with the source checks bypassed.
    These show that Lean's own audit catches the change without help from the source scan."""
    sources = check.read_sources(ROOT)
    check.prepare(ROOT, work)
    check.compile_files(work, sources)

    def verify(pins=PINS):
        check.check_meaning(check.audit(work, sources), sources, pins)

    expect("full build and audit of the unmodified tree", None, verify)

    altered = json.loads(json.dumps(PINS))
    altered["definitions"]["PanelMNL.ell"]["meaning"] = "0" * 32
    expect("other elaborated meaning of ell", "changed in meaning: PanelMNL.ell", lambda: verify(altered))

    def mutant(label, wanted, *changes):
        text = SOURCES["Statement"]
        for old, new in changes:
            edit("Statement", old, new)  # fails if the text is no longer there
            text = text.replace(old, new)
        (work / "proofs/Statement.lean").write_text(text, encoding="utf-8")
        check.compile_files(work, ["Statement", "Proofs"])
        expect(label, wanted, verify)

    theorem = "PanelMNL.Statement.conjecture_counting"
    end_of_proof = "=>\n      basis_of_conditionG hQ hT (linSpec_toParam p) y₀ (hp y₀)\n"
    mutant("sorry in a proof, scan bypassed", f"forbidden axiom sorryAx in {theorem}",
           (end_of_proof, "=> sorry\n"))
    mutant("added axiom, scan bypassed", "forbidden axiom PanelMNL.Statement.fake",
           ("\nend Bridge\n", "\nend Bridge\n\naxiom fake : False\n"), (end_of_proof, "=> fake.elim\n"))
    mutant("weakened headline theorem (extra hypothesis)",
           f"headline theorem does not have its pinned statement: {theorem}",
           ("theorem conjecture_counting {Q T d : ℕ} ", "theorem conjecture_counting {Q T d : ℕ} (_ : 5 ≤ Q) "))


def main():
    start = time.time()
    source_controls()
    # The command line itself: a rejected tree gives a non-zero exit and a JSON verdict.
    with tempfile.TemporaryDirectory() as tmp:
        tree(Path(tmp), {"lean-toolchain": "other\n"})
        shutil.copytree(ROOT / "ci", Path(tmp) / "ci")
        res = subprocess.run([sys.executable, "-B", str(Path(tmp) / "ci/check.py")], capture_output=True, text=True)
        verdict = json.loads(res.stdout.splitlines()[-1])
        if res.returncode == 0 or verdict != {"verdict": "rejected", "reason": "toolchain pin changed"}:
            raise SystemExit(f"CONTROL FAILED: command line verdict: {res.returncode} {verdict}")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        try:
            lean_controls(work)
        finally:
            (work / ".lake/packages").unlink(missing_ok=True)  # the link only
    print(f"All {passed} controls behaved as expected ({time.time() - start:.0f} s)")


if __name__ == "__main__":
    main()
