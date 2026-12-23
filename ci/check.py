"""Machine verification for this repository. Python standard library only.

Usage: python3 ci/check.py            verify the working tree; last stdout line is a JSON verdict
       python3 ci/check.py --pins     print a fresh ci/pins.json for a policy author to review

Steps:
 1. Sources: registration and imports, restricted tokens, toolchain and dependency pins, and the
    pinned text of every definition that the headline statements rest on.
 2. Build: every project file is compiled from source in a fresh temporary copy. `lean` is called
    directly rather than through `lake`, so nothing can write to the shared .lake/packages.
 3. Audit: a generated file, compiled against that build, states each headline theorem's full type,
    lists the axioms, and fingerprints the elaborated definitions behind the headline types.
    Then `leanchecker` replays every project declaration through the kernel.
"""
import hashlib, json, os, re, secrets, shutil, subprocess, sys, tempfile, tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB = {"name": "mathlib", "scope": "leanprover-community", "rev": "v4.33.1"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CORE = "PanelMNL"  # this file, and all it imports, stays free of Mathlib

# (theorem, its full type). An `example` in the audit file checks each one.
FIELD = "{K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q T : ℕ}"
HEADLINES = [
    ("PanelMNL.theorem_MainTheorem", """∀ {K : Type} [OrderedField K] {Q T : Nat} (_ : 0 < Q) (hT : 0 < T)
      (M : MNLWeights K Q T) (y₀ : Fin Q) (c₁ c₂ : CyclicPerm T hT) (k : Nat) (hk : k < T)
      (_ : ∀ j : Fin T, j.val < k → c₁.τ.toFun j = c₂.τ.toFun j) (qs : Fin k → Fin Q) (q : Fin Q),
      IsValidMoment M y₀ (mainMoment hT M y₀ c₁ c₂ k hk qs q)"""),
    ("PanelMNL.length_momentFamily", """∀ {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
      (y₀ : Fin Q), (momentFamily M y₀).length = ell Q T"""),
    ("PanelMNL.momentFamily_valid", """∀ {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
      (y₀ : Fin Q), ∀ m ∈ momentFamily M y₀, IsValidMoment M y₀ m"""),
    ("PanelMNL.witness_satisfies_ConditionG", """∀ (K : Type) [OrderedField K] (Q T : Nat), 2 ≤ Q → 1 ≤ T →
      ∀ y₀ : Fin Q, ConditionG (witnessWeights K Q T) y₀"""),
    ("PanelMNL.RankBound.ell_closed_form", """∀ (Q T : ℕ), 2 ≤ Q → 1 ≤ T →
      ell Q T = Q ^ T - ∑ k ∈ Finset.range Q, (T - 1).choose k * Q ^ k * (Q - k)"""),
    ("PanelMNL.RankBound.finrank_validMoments_le_ell", f"""∀ {FIELD}, 2 ≤ Q → 0 < T →
      ∀ (M : MNLWeights K Q T) (y₀ : Fin Q), ConditionG M y₀ →
      Module.finrank K (validMoments M y₀) ≤ ell Q T"""),
    ("PanelMNL.LinearIndependence.momentFamily_linearlyIndependent", f"""∀ {FIELD}, 2 ≤ Q → 3 ≤ T →
      ∀ (M : MNLWeights K Q T) (y₀ : Fin Q), ConditionG M y₀ → LinearlyIndependent (momentFamily M y₀)"""),
    ("PanelMNL.CaseT3.conjecture1At_T3", """∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      {Q : ℕ} (M : MNLWeights K Q 3) (y₀ : Fin Q), Conjecture1At M y₀"""),
    ("PanelMNL.Genericity.exists_param", """∀ {K Q T : ℕ} (γ : Fin Q → Fin Q → ℝ) (β : Fin Q → Fin K → ℝ)
      (x : Fin T → Fin K → ℝ), (∀ r l, r.val = 0 → γ r l = 0) → (∀ r l, l.val = 0 → γ r l = 0) →
      (∀ r k, r.val = 0 → β r k = 0) → ∃ θ : Param K Q T, gam θ = γ ∧ bet θ = β ∧ cov θ = x"""),
    ("PanelMNL.Genericity.ae_conditionG", """∀ {K Q T : ℕ}, 2 ≤ Q → 1 ≤ T → 1 ≤ K →
      ∀ᵐ θ : Param K Q T, ∀ y₀ : Fin Q, ConditionG (linSpec θ) y₀"""),
    ("PanelMNL.Genericity.volume_not_conditionG", """∀ {K Q T : ℕ}, 2 ≤ Q → 1 ≤ T → 1 ≤ K → ∀ y₀ : Fin Q,
      volume {θ : Param K Q T | ¬ ConditionG (linSpec θ) y₀} = 0"""),
    ("PanelMNL.Completeness.momentFamily_spansValidMoments", f"""∀ {FIELD}, 2 ≤ Q → 3 ≤ T →
      ∀ (M : MNLWeights K Q T) (y₀ : Fin Q), ConditionG M y₀ → SpansValidMoments M y₀ (momentFamily M y₀)"""),
    ("PanelMNL.Completeness.finrank_validMoments_eq_ell", f"""∀ {FIELD}, 2 ≤ Q → 3 ≤ T →
      ∀ (M : MNLWeights K Q T) (y₀ : Fin Q), ConditionG M y₀ →
      Module.finrank K (validMoments M y₀) = ell Q T"""),
    ("PanelMNL.Completeness.conjecture1", """∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      Conjecture1 K"""),
    ("PanelMNL.Completeness.conjecture1_real", "Conjecture1 ℝ"),
    ("PanelMNL.Completeness.basis_witness", f"""∀ {FIELD}, 2 ≤ Q → 3 ≤ T → ∀ y₀ : Fin Q,
      LinearlyIndependent (momentFamily (witnessWeights K Q T) y₀) ∧
      SpansValidMoments (witnessWeights K Q T) y₀ (momentFamily (witnessWeights K Q T) y₀)"""),
    ("PanelMNL.Completeness.ae_basis_linSpec", """∀ {Q T d : ℕ}, 2 ≤ Q → 3 ≤ T → 1 ≤ d →
      ∀ᵐ θ : Param d Q T, ∀ y₀ : Fin Q, LinearlyIndependent (momentFamily (linSpec θ) y₀) ∧
      SpansValidMoments (linSpec θ) y₀ (momentFamily (linSpec θ) y₀)"""),
    ("PanelMNL.Completeness.ae_finrank_validMoments_linSpec", """∀ {Q T d : ℕ}, 2 ≤ Q → 3 ≤ T → 1 ≤ d →
      ∀ᵐ θ : Param d Q T, ∀ y₀ : Fin Q, Module.finrank ℝ (validMoments (linSpec θ) y₀) = ell Q T"""),
    ("PanelMNL.Statement.conjecture_counting", """∀ {Q T d : ℕ}, 2 ≤ Q → 3 ≤ T → 1 ≤ d →
      ∀ᵐ p : (Statement.Other Q → Statement.Other Q → ℝ) × (Statement.Other Q → Fin d → ℝ) ×
        (Fin T → Fin d → ℝ) ∂volume, ∀ y₀ : Fin Q,
      let z := Statement.linearSpec (Statement.gamma p.1) (Statement.beta p.2.1) p.2.2
      LinearIndependent ℝ (fun i : Statement.Index Q T => Statement.moment z y₀ i) ∧
      (∀ m : (Fin T → Fin Q) → ℝ, Statement.IsValid z y₀ m ↔
        m ∈ Submodule.span ℝ (Set.range fun i : Statement.Index Q T => Statement.moment z y₀ i)) ∧
      Nat.card (Statement.Index Q T) = Statement.ell Q T ∧
      Module.finrank ℝ (Statement.validMoments z y₀) = Statement.ell Q T"""),
]
# Pinned by text even where no headline type reaches them.
REQUIRED = {"PanelMNL." + n for n in """MNLWeights FixedEffect prevChoice stepDenom stepProb jointProb
    IsValidMoment predIdx ratioS ell choose MomentIndex remainingIndices genOrderList₁ genOrderList₂
    MomentIndex.tau₁ MomentIndex.tau₂ paramMoment allMomentIndex momentFamily LinearlyIndependent
    SpansValidMoments LabelledSet ConditionG Conjecture1At Conjecture1 Genericity.Free
    Genericity.ParamIdx Genericity.Param Genericity.gam Genericity.bet Genericity.cov
    Genericity.linSpec""".split()}


class Reject(Exception):
    pass


# ---------------------------------------------------------------- source scan

RESTRICTED = re.compile(
    r"(?<!\w)(?:sorry|admit|sorryAx|axioms?|constant|native_decide|ofReduceBool|ofReduceNat|unsafe|"
    r"implemented_by|extern|run_cmd|elab|macro|initialize|set_option|#eval"
    # Not in the built-in list: other ways to run code while compiling or to change what text means.
    r"|builtin_initialize|run_tac|run_elab|run_meta|by_elab|elab_rules|macro_rules|syntax|notation|"
    r"infixl?|infixr|prefix|postfix|declare_syntax_cat|simproc|csimp|opaque|partial|attribute|"
    r"Lean|#eval!|#exit|«)(?!\w)|«")
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'")


def strip(src, strings=False):
    """Remove comments (nested ones too) and, if asked, the contents of plain string literals."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("/-", i):
            depth, i = 1, i + 2
            while depth:
                if i >= n:
                    raise Reject("unterminated block comment")
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif c == '"':
            before = src[max(0, i - 1):i]
            if before in ("r", "#"):
                raise Reject("raw string literals are not allowed")
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            if j >= n:
                raise Reject("unterminated string literal")
            # An interpolated string (s!"...") can hold code, so its contents are kept.
            out.append('""' if strings and before != "!" else src[i:j + 1])
            i = j + 1
        elif c == "'" and (m := CHAR.match(src, i)) and not re.match(r"[\w'!?]", src[i - 1:i] or " "):
            out.append("' '" if strings else m.group())
            i = m.end()
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan(label, src):
    text = strip(src, strings=True)
    text = re.sub(r"^#print axioms [\w.']+[ \t]*$", "", text, flags=re.M)
    text = re.sub(r"\bset_option autoImplicit false(?![\w.])", "", text)
    if bad := RESTRICTED.search(text):
        raise Reject(f"restricted token in {label}: {bad.group()}")


def imports(label, src):
    text = strip(src, strings=True)
    names = re.findall(r"^import ([\w.]+)[ \t]*$", text, flags=re.M)
    if len(names) != len(re.findall(r"(?<!\w)import(?!\w)", text)):
        raise Reject(f"unrecognized import line in {label}")
    return names


# ------------------------------------------------------- definitions and their text

MODS = r"(?:private |protected |noncomputable |nonrec |@\[[^\]]*\]\s*)*"
KIND = r"def|structure|class inductive|class|inductive|abbrev|instance"
COMMAND = re.compile(MODS + r"(?:" + KIND + r"|theorem|lemma|example|variable|open|namespace|section|"
                     r"noncomputable section|end|import|universe|export|set_option|mutual|include|omit|"
                     r"alias|deriving|#\w+)(?!\w)|@\[")
DECL = re.compile(r"\s*" + MODS + r"(" + KIND + r")(?!\w)(?:\s*\(priority := \w+\))?\s*([^\s:({\[]*)")


def definitions(src):
    """Map full name -> whitespace-normalized text, for each definition-like command."""
    chunks = []
    for line in strip(src).splitlines():
        if line[:1].strip() and COMMAND.match(line) and not (
                chunks and re.search(r"(?:^@\[[^\]]*\]|\bin)\s*$", chunks[-1])):
            chunks.append(line)
        elif chunks:
            chunks[-1] += "\n" + line
    found, scope = {}, []
    for chunk in chunks:
        if m := re.match(r"(?:noncomputable )?(namespace|section)(?!\w)[ \t]*([\w.]*)", chunk):
            scope.append((m[1], m[2]))
        elif re.match(r"end(?!\w)", chunk):
            if scope:
                scope.pop()
        else:
            body = re.sub(r"^(?:open|variable|set_option)\b[^\n]*\bin\s+", "", chunk)
            if (m := DECL.match(body)) and m[2]:
                name = ".".join([s for k, s in scope if k == "namespace"] + [m[2]])
                if name in found:
                    raise Reject(f"definition given twice: {name}")
                found[name] = " ".join(chunk.split())
    return found


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()[:32]


# ---------------------------------------------------------------- repository checks

def read_sources(root):
    """Check registration, imports, tokens and version pins. Return {module: source} in build order."""
    if (root / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise Reject("toolchain pin changed")
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    libs = lake.pop("lean_lib", [])
    if lake.pop("require", None) != [MATHLIB]:
        raise Reject("Mathlib pin changed in lakefile.toml")
    if set(lake) != {"name", "version", "defaultTargets"} or "Proofs" not in lake["defaultTargets"]:
        raise Reject("unexpected settings in lakefile.toml")
    if any(lib != {"name": lib.get("name"), "srcDir": "proofs"} for lib in libs):
        raise Reject("each lean_lib in lakefile.toml must have only a name and srcDir = \"proofs\"")
    registered = {lib["name"] for lib in libs}

    sources = {}
    for folder, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for f in files:
            path = Path(folder) / f
            if path.suffix == ".lean":
                rel = path.relative_to(root)
                if rel.parent != Path("proofs") or path.stem not in registered or path.is_symlink():
                    raise Reject(f"unregistered Lean file: {rel}")
                sources[path.stem] = path.read_text(encoding="utf-8")
    if "Proofs" not in sources or CORE not in sources:
        raise Reject("proofs/Proofs.lean or proofs/PanelMNL.lean is missing")

    graph = {}
    for name, src in sources.items():
        scan(f"proofs/{name}.lean", src)
        graph[name] = imports(f"proofs/{name}.lean", src)
        for dep in graph[name]:
            if dep not in sources and dep.split(".")[0] != "Mathlib":
                raise Reject(f"proofs/{name}.lean imports {dep}, which is neither registered nor Mathlib")

    order = []

    def visit(name, path=()):
        if name in path:
            raise Reject("import cycle: " + " -> ".join(path + (name,)))
        if name not in order:
            for dep in graph[name]:
                if dep in sources:
                    visit(dep, path + (name,))
            order.append(name)

    visit(CORE)
    if any(dep not in sources for name in order for dep in graph[name]):
        raise Reject("proofs/PanelMNL.lean must not import Mathlib")
    order.clear()
    visit("Proofs")
    if missing := sorted(set(sources) - set(order)):
        raise Reject("not reachable from proofs/Proofs.lean: " + ", ".join(missing))
    return {name: sources[name] for name in order}


def all_definitions(sources):
    found = {}
    for src in sources.values():
        for name, text in definitions(src).items():
            if name in found:
                raise Reject(f"definition given twice: {name}")
            found[name] = text
    return found


def must_pin(sources):
    return REQUIRED | set(definitions(sources.get("Statement", "")))


def check_text(sources, pins):
    """Every pinned definition must still have its pinned text."""
    found = all_definitions(sources)
    for name, pin in pins["definitions"].items():
        if pin["text"] and name not in found:
            raise Reject(f"pinned definition is missing: {name}")
        if pin["text"] and digest(found[name]) != pin["text"]:
            raise Reject(f"pinned definition changed: {name}")
    if new := sorted(must_pin(sources) - set(pins["definitions"])):
        raise Reject("definition has no entry in ci/pins.json: " + ", ".join(new))


def check_packages(root, pins):
    """The lock file and the shared package checkouts must be at the pinned commits (read only)."""
    manifest = json.loads((root / "lake-manifest.json").read_text())
    locked = {p["name"]: p.get("rev") for p in manifest["packages"]}
    if locked != pins["packages"]:
        raise Reject("dependency revisions in lake-manifest.json differ from ci/pins.json")
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    for name, rev in locked.items():
        head = subprocess.run(["git", "-C", str(root / ".lake/packages" / name), "rev-parse", "HEAD"],
                              env=env, capture_output=True, text=True)
        if head.stdout.strip() != rev:
            raise Reject(f"package {name} in .lake/packages is not at its pinned commit")


# ---------------------------------------------------------------- build and audit

def lean(work, *args, tool="lean"):
    """Run the pinned `lean` in `work`. It reads the packages and writes only where -o says."""
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN_TOOLCHAIN"))}
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")
    packages = sorted((work / ".lake/packages").iterdir())
    env["LEAN_PATH"] = os.pathsep.join(
        [str(work / "build")] + [str(p / ".lake/build/lib/lean") for p in packages])
    return subprocess.run([tool, *args], cwd=work, env=env, capture_output=True, text=True)


def prepare(root, work):
    """Copy the project files; link the packages. No build product of `root` is copied."""
    shutil.copytree(root / "proofs", work / "proofs", dirs_exist_ok=True)
    for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(root / f, work / f)
    (work / "build").mkdir()
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to((root / ".lake/packages").resolve(strict=True))
    version = lean(work, "--version").stdout
    if f"version {TOOLCHAIN.split(':v')[1]}," not in version:
        raise Reject(f"unexpected Lean version: {version.strip()}")


def compile_files(work, names):
    for name in names:
        res = lean(work, "-o", f"build/{name}.olean", f"proofs/{name}.lean")
        if res.returncode:
            errors = [l for l in res.stdout.splitlines() if "error" in l] or [res.stderr]
            raise Reject(f"proofs/{name}.lean does not compile: {errors[0][:400]}")


AUDIT = r"""
open Lean in
/-- Elaborated terms as numbered nodes, without binder names. A theorem used inside a term is
    written `_`: only the statement being pinned matters, not how a side condition was proved. -/
partial def auditTerm (env : Environment) (e : Expr) : StateM (Std.HashMap Expr Nat × Array String) Nat := do
  if let some i := (← get).1[e]? then return i
  let go := auditTerm env
  let s ← match e with
    | .bvar i => pure s!"v{i}"
    | .sort u => pure s!"s {u}"
    | .const n us => pure <| match env.find? n with
        | some (.thmInfo _) => "_"
        | _ => s!"c {n} {us}"
    | .app f a => do pure s!"a {← go f} {← go a}"
    | .lam _ t b _ => do pure s!"l {← go t} {← go b}"
    | .forallE _ t b _ => do pure s!"p {← go t} {← go b}"
    | .letE _ t v b _ => do pure s!"d {← go t} {← go v} {← go b}"
    | .lit (.natVal k) => pure s!"n{k}"
    | .lit (.strVal k) => pure s!"t{repr k}"
    | .mdata _ b => return ← go b
    | .proj n i b => do pure s!"j {n} {i} {← go b}"
    | .fvar _ | .mvar _ => pure "?"
  modifyGet fun (m, a) => (a.size, (m.insert e a.size, a.push s))

open Lean in
run_cmd do
  let env ← getEnv
  let project : List Name := [PROJECT]
  let heads : List Name := [HEADS]
  let mine (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => project.contains env.header.moduleNames[i.toNat]!
    | none => false
  let emit (kind : String) (n : Name) (x : String) : Elab.Command.CommandElabM Unit :=
    IO.println ("NONCE" ++ (Json.arr #[kind, toString n, x]).compress)
  let print (es : List Expr) : String :=
    let (_, (_, a)) := (es.forM fun e => discard (auditTerm env e)).run ({}, #[])
    "\n".intercalate a.toList
  -- Axioms declared by, or used in, any declaration of the project. Direct uses are read off the
  -- terms themselves; `collectAxioms` covers what the used Mathlib theorems depend on.
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if project.contains m then
      for n in data.constNames do
        let some c := env.find? n | throwError "missing constant {n}"
        if let .axiomInfo _ := c then emit "axiom" n (toString n)
        for u in c.getUsedConstantsAsSet do
          if let some (.axiomInfo _) := env.find? u then emit "axiom" n (toString u)
        for a in ← Elab.Command.liftCoreM (collectAxioms n) do
          unless [AXIOMS].contains a do emit "axiom" n (toString a)
  -- Everything of the project that the headline types unfold to.
  let mut todo : List Name := []
  for h in heads do
    let some (.thmInfo c) := env.find? h | throwError "headline is not a theorem: {h}"
    emit "headline" h (print [c.type])
    for a in ← Elab.Command.liftCoreM (collectAxioms h) do emit "axiom" h (toString a)
    todo := c.type.getUsedConstants.toList ++ todo
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n || !mine n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing constant {n}"
    let parts : List Expr ← match c with
      | .thmInfo _ => continue
      | .defnInfo d => pure [d.type, d.value]
      | .opaqueInfo d => pure [d.type, d.value]
      | .inductInfo d => do
          todo := d.ctors ++ todo
          pure (d.type :: d.ctors.filterMap fun k => (env.find? k).map (·.type))
      | c => pure [c.type]
    for e in parts do todo := e.getUsedConstants.toList ++ todo
    emit "definition" (privateToUserName n) (print parts)
"""


def audit(work, sources):
    """Compile the audit file. Return {"headline": {...}, "definition": {...}} fingerprints."""
    nonce = secrets.token_hex(16)
    ticks = lambda names: ", ".join("`" + n for n in names)
    text = "\n".join(f"import {n}" for n in sources) + "\nimport Lean\n"
    text += "open PanelMNL PanelMNL.RankBound PanelMNL.Genericity MeasureTheory\n"
    for name, statement in HEADLINES:
        text += f"example :\n    {statement} :=\n  @{name}\n"
    text += AUDIT.replace("NONCE", nonce).replace("PROJECT", ticks(sources)).replace(
        "HEADS", ticks(n for n, _ in HEADLINES)).replace("AXIOMS", ticks(sorted(AXIOMS)))
    (work / "Audit.lean").write_text(text, encoding="utf-8")
    res = lean(work, "Audit.lean")
    if res.returncode:
        lines = res.stdout.splitlines()
        m = next((re.match(r"Audit\.lean:(\d+):\d+: error", l) for l in lines if ": error" in l), None)
        before = "\n".join(text.splitlines()[:int(m[1])]) if m else ""
        done = len(re.findall(r"^  @", before, flags=re.M)) if m else 0
        at_example = m and int(m[1]) <= text[:text.index("open Lean in")].count("\n")
        if at_example:
            # An error on the closing `:= @name` line is already counted in `done`.
            k = done - 1 if before.splitlines()[-1].startswith("  @") else done
            raise Reject(f"headline theorem does not have its pinned statement: {HEADLINES[k][0]}")
        raise Reject("audit file failed: " + "; ".join(l for l in lines if ": error" in l)[:400] + res.stderr[:400])
    result = {"headline": {}, "definition": {}, "axiom": {}}
    for line in res.stdout.splitlines():
        if line.startswith(nonce):
            kind, name, value = json.loads(line[len(nonce):])
            if kind == "axiom":
                if value not in AXIOMS:
                    raise Reject(f"forbidden axiom {value} in {name}")
            else:
                result[kind][name] = digest(value)
    if set(result["headline"]) != {n for n, _ in HEADLINES}:
        raise Reject("audit output is incomplete")
    return result


def replay(work, sources):
    """Check every project declaration again with Lean's separate kernel replay tool."""
    with ThreadPoolExecutor(3) as pool:  # one file per process; most of the time is loading Mathlib
        for name, res in zip(sources, pool.map(lambda n: lean(work, n, tool="leanchecker"), sources)):
            if res.returncode:
                raise Reject(f"kernel replay of {name} failed: " + (res.stdout + res.stderr)[:400])


def group(audited, sources):
    """Attach generated constants (constructors, matchers, projections) to their definition."""
    found, parts = all_definitions(sources), {}
    for const, value in sorted(audited["definition"].items()):
        owner = const
        while owner not in found and "." in owner:
            owner = owner.rpartition(".")[0]
        parts.setdefault(owner if owner in found else const, []).append(const + " " + value)
    return {name: digest("\n".join(p)) for name, p in parts.items()}


def check_meaning(audited, sources, pins):
    """The elaborated definitions behind the headline types must be exactly the pinned ones."""
    now = group(audited, sources)
    then = {n: p["meaning"] for n, p in pins["definitions"].items() if p["meaning"]}
    for name in sorted(now.keys() | then.keys()):
        if name not in then:
            raise Reject(f"a headline statement now rests on an unpinned definition: {name}")
        if now.get(name) != then[name]:
            raise Reject(f"pinned definition changed in meaning: {name}")
    for name, _ in HEADLINES:
        if audited["headline"][name] != pins["headlines"].get(name):
            raise Reject(f"statement of headline theorem changed: {name}")


def make_pins(root, audited, sources):
    found, meaning = all_definitions(sources), group(audited, sources)
    manifest = json.loads((root / "lake-manifest.json").read_text())
    return {
        "packages": {p["name"]: p["rev"] for p in manifest["packages"]},
        "headlines": audited["headline"],
        "definitions": {n: {"text": digest(found[n]) if n in found else None, "meaning": meaning.get(n)}
                        for n in sorted(must_pin(sources) | set(meaning))},
    }


def check(root, new_pins=False):
    sources = read_sources(root)
    pins = {} if new_pins else json.loads((root / "ci/pins.json").read_text())
    if not new_pins:
        check_text(sources, pins)
        check_packages(root, pins)
    with tempfile.TemporaryDirectory(prefix="panel-mnl-check-") as tmp:
        work = Path(tmp).resolve()
        prepare(root, work)
        # Compile exactly the text that was scanned.
        for name, src in sources.items():
            (work / f"proofs/{name}.lean").write_text(src, encoding="utf-8")
        compile_files(work, sources)
        audited = audit(work, sources)
        replay(work, sources)
        (work / ".lake/packages").unlink()  # remove the link itself before the folder is deleted
    if new_pins:
        return make_pins(root, audited, sources)
    check_meaning(audited, sources, pins)
    return hashlib.sha256("".join(sources[n] for n in sorted(sources)).encode()).hexdigest()


def main():
    if sys.argv[1:] == ["--pins"]:
        print(json.dumps(check(ROOT, new_pins=True), indent=1, ensure_ascii=False))
        return 0
    try:
        sha = check(ROOT)
        result = {"verdict": "accepted", "sha256": sha,
                  "reason": "Sources, clean build, statements, definitions and axioms all match the pins"}
    except Reject as e:
        result = {"verdict": "rejected", "reason": str(e)}
    except Exception as e:  # a missing tool or file is never an acceptance
        result = {"verdict": "inconclusive", "reason": f"{type(e).__name__}: {e}"}
    print(json.dumps(result, ensure_ascii=False), flush=True)
    return 0 if result["verdict"] == "accepted" else 1


if __name__ == "__main__":
    sys.exit(main())
