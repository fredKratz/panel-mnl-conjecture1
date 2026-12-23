/-
Claim C05, the parts that need Mathlib. `ConditionG` is Condition (G) of ci/statement.txt, section 6.

Part (i), over `ℝ`, for the paper's linear specification `z_t(r, l) = γ_{r,l} + x_t' β_r` (label
LinearSpec) under its normalizations `γ_{1,l} = γ_{r,1} = 0`, `β_1 = 0`:
* `exists_param_witness`, `exists_param_conditionG`: the explicit weights of `GeneralPosition.lean`
  are those of an explicit normalized parameter, and (G) holds there;
* `ae_conditionG`, `volume_not_conditionG`: (G) fails only on a Lebesgue-null set of normalized
  parameters `(γ, β, x)`. The measure is the joint one, with the covariates `x` among the
  coordinates, so nothing is claimed for a particular `x`.

Part (ii), over any linearly ordered field:
* `eq_zero_of_mem_compl`: Lemma A with fixed complements that contain `L_1`;
* `exists_compl`: such complements exist under (G);
* `poleFn_linearIndependent`: the pole functions `u_P`, `|P| ≤ Q - 1`, are linearly independent;
* `poleSum_normalized_iff`: it does not matter whether the relation is required for all `η > 0` or
  only for those with `η_1 = 1`.

Conjecture 1 is not proved here.
-/
import GeneralPosition
import RankBound
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.List

open MeasureTheory Set PanelMNL.RankBound

namespace PanelMNL.Genericity

/-! ## Zero sets of real-analytic functions are null -/

theorem ae_ne_zero_real {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {a : ℝ} (ha : f a ≠ 0) :
    ∀ᵐ t, f t ≠ 0 := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact absurd (h (mem_univ a)) ha
  · have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ h
    rwa [Measure.restrict_univ] at this

theorem ae_ne_zero_fin : ∀ (n : ℕ) {f : (Fin n → ℝ) → ℝ}, AnalyticOnNhd ℝ f univ →
    ∀ {a : Fin n → ℝ}, f a ≠ 0 → ∀ᵐ x, f x ≠ 0
  | 0, f, _, a, ha => Filter.Eventually.of_forall fun x => by rwa [Subsingleton.elim x a]
  | n + 1, f, hf, a, ha => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hcons : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hc : Continuous f := continuousOn_univ.1 hf.continuousOn
    have hmeas : MeasurableSet {p : ℝ × (Fin n → ℝ) | f (e.symm p) ≠ 0} :=
      (hc.measurable.comp e.symm.measurable) (measurableSet_singleton 0).compl
    have key : ∀ᵐ p : ℝ × (Fin n → ℝ), f (e.symm p) ≠ 0 := by
      refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
      have h1 : AnalyticOnNhd ℝ (fun t : ℝ => f (Fin.cons t (Fin.tail a))) univ := by
        intro t _
        refine (hf _ (mem_univ _)).fun_comp (f := fun t : ℝ => (Fin.cons t (Fin.tail a) : Fin (n+1) → ℝ)) ?_
        refine analyticAt_pi_iff.2 fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; exact analyticAt_id
        · simpa using analyticAt_const
      have h1a : f (Fin.cons (a 0) (Fin.tail a)) ≠ 0 := by rwa [Fin.cons_self_tail]
      filter_upwards [ae_ne_zero_real h1 h1a] with t ht
      have h2 : AnalyticOnNhd ℝ (fun y : Fin n → ℝ => f (Fin.cons t y)) univ := by
        intro y _
        refine (hf _ (mem_univ _)).fun_comp (f := fun y : Fin n → ℝ => (Fin.cons t y : Fin (n+1) → ℝ)) ?_
        refine analyticAt_pi_iff.2 fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using analyticAt_const
        · simp only [Fin.cons_succ]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).analyticAt y
      simpa only [hcons] using ae_ne_zero_fin n h2 ht
    have := he.quasiMeasurePreserving.ae key
    simpa using this

/-- A real-analytic function on `ℝ^ι` (`ι` finite) that is nonzero at one point is nonzero
    Lebesgue-almost everywhere. -/
theorem ae_ne_zero_of_analytic {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) {a : ι → ℝ} (ha : f a ≠ 0) : ∀ᵐ x, f x ≠ 0 := by
  let σ := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ
  have he : MeasurePreserving e := volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ
  have hap : ∀ y i, e y i = y (σ.symm i) := fun y i => by
    have := MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ : ι => ℝ) y (σ.symm i)
    simpa [e] using this
  have h : AnalyticOnNhd ℝ (fun y => f (e y)) univ := by
    intro y _
    refine (hf _ (mem_univ _)).fun_comp (f := fun y => e y) ?_
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [hap]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (σ.symm i)).analyticAt y
  have key := ae_ne_zero_fin _ h (a := e.symm a) (by simpa using ha)
  have := (he.symm e).quasiMeasurePreserving.ae key
  simpa using this

/-! ## Linear independence is generic along an analytic family -/

theorem ae_linearIndependent {ι : Type*} [Fintype ι] {n Q : ℕ}
    {v : (ι → ℝ) → Fin n → Fin Q → ℝ}
    (hv : ∀ i r, AnalyticOnNhd ℝ (fun θ => v θ i r) univ) {a : ι → ℝ}
    (ha : LinearIndependent ℝ (v a)) : ∀ᵐ θ, LinearIndependent ℝ (v θ) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin Q → ℝ)).symm
  have hiff : ∀ θ, (Matrix.gram ℝ (fun i => L (v θ i))).det ≠ 0 ↔ LinearIndependent ℝ (v θ) := by
    intro θ
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
    exact L.toLinearMap.linearIndependent_iff (v := v θ) L.ker
  have han : AnalyticOnNhd ℝ (fun θ => (Matrix.gram ℝ (fun i => L (v θ i))).det) univ := by
    intro θ _
    simp only [Matrix.det_apply', Matrix.gram_apply, PiLp.inner_apply]
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_prod _ fun i _ => ?_
    refine Finset.analyticAt_fun_sum _ fun r _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    exact (hv _ r θ (mem_univ _)).mul (hv _ r θ (mem_univ _))
  filter_upwards [ae_ne_zero_of_analytic han ((hiff a).2 ha)] with θ hθ
  exact (hiff θ).1 hθ

/-! ## `LinIndep` and `InSpan` in Mathlib's terms -/

section Lists

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem listSum_zip_eq {ι : Type} (fs : List (ι → K)) (cs : List K) (h : cs.length = fs.length)
    (i : ι) : listSum ((cs.zip fs).map (fun p => p.1 * p.2 i)) =
      ∑ j : Fin fs.length, cs[j.val]'(by omega) * fs[j.val] i := by
  rw [listSum_eq]
  induction fs generalizing cs with
  | nil => simp
  | cons f fs ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      have := ih cs (by simpa using h)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, this]
      exact (Fin.sum_univ_succ (n := fs.length)
        (fun j => (c :: cs)[j.val]'(by have := j.isLt; simp at h ⊢; omega) * (f :: fs)[j.val] i)).symm

theorem linIndep_iff {ι : Type} (fs : List (ι → K)) :
    LinIndep fs ↔ LinearIndependent K (fun j : Fin fs.length => fs[j.val]) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg j
    refine h (List.ofFn g) (by simp) (fun i => ?_) (g j) (by simp [List.mem_ofFn])
    rw [listSum_zip_eq _ _ (by simp)]
    simpa using congrFun hg i
  · intro h cs hlen h0 c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    refine h (fun j => cs[j.val]'(by omega)) ?_ ⟨k, by omega⟩
    funext i
    have := h0 i
    rw [listSum_zip_eq _ _ hlen] at this
    simpa using this

theorem inSpan_iff {ι : Type} (f : ι → K) (fs : List (ι → K)) :
    InSpan f fs ↔ f ∈ Submodule.span K (range (fun j : Fin fs.length => fs[j.val])) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨cs, hlen, h⟩
    refine ⟨fun j => cs[j.val]'(by omega), ?_⟩
    funext i
    rw [h i, listSum_zip_eq _ _ hlen]
    simp
  · rintro ⟨c, rfl⟩
    refine ⟨List.ofFn c, by simp, fun i => ?_⟩
    rw [listSum_zip_eq _ _ (by simp)]
    simp

/-- "`fs` is independent and `f` is outside its span" says that `f :: fs` is independent. -/
theorem linIndep_cons_iff {ι : Type} (f : ι → K) (fs : List (ι → K)) :
    LinIndep (f :: fs) ↔ LinIndep fs ∧ ¬ InSpan f fs := by
  rw [linIndep_iff, linIndep_iff, inSpan_iff, ← linearIndependent_finCons]
  have : (fun j : Fin (f :: fs).length => (f :: fs)[j.val]) =
      (Fin.cons f (fun j : Fin fs.length => fs[j.val]) : Fin (fs.length + 1) → ι → K) := by
    funext j
    refine Fin.cases rfl (fun k => rfl) j
  rw [this]

end Lists

/-! ## The normalized linear specification -/

/-- Free indices: all alternatives other than the paper's alternative 1 (index `0`). -/
abbrev Free (Q : ℕ) : Type := {r : Fin Q // r.val ≠ 0}

/-- Index set of the free scalar parameters, in order: `γ_{r,l}` with `r, l ≠ 1`; `β_{r,k}` with
    `r ≠ 1`; `x_{t,k}`. (The paper's alternative 1 is index `0`.) -/
abbrev ParamIdx (K Q T : ℕ) : Type := (Free Q × Free Q) ⊕ (Free Q × Fin K) ⊕ (Fin T × Fin K)

/-- Normalized parameter space `ℝ^{(Q-1)² + (Q-1)K + TK}` (`card_paramIdx`), with Lebesgue measure
    `volume`. Its points correspond one to one to the normalized triples `(γ, β, x)`
    (`gam_eq_zero`, `bet_eq_zero`, `exists_param`, `param_ext`). -/
abbrev Param (K Q T : ℕ) : Type := ParamIdx K Q T → ℝ

variable {K Q T : ℕ}

/-- `γ_{r,l}` (current choice `r`, previous choice `l`), with `γ_{1,l} = γ_{r,1} = 0`. -/
def gam (θ : Param K Q T) (r l : Fin Q) : ℝ :=
  if h : r.val ≠ 0 ∧ l.val ≠ 0 then θ (.inl (⟨r, h.1⟩, ⟨l, h.2⟩)) else 0

/-- `β_{r,k}`, with `β_1 = 0`. -/
def bet (θ : Param K Q T) (r : Fin Q) (k : Fin K) : ℝ :=
  if h : r.val ≠ 0 then θ (.inr (.inl (⟨r, h⟩, k))) else 0

/-- `x_{t,k}`, unrestricted. -/
def cov (θ : Param K Q T) (t : Fin T) (k : Fin K) : ℝ := θ (.inr (.inr (t, k)))

/-- The weights of the paper's linear specification (label LinearSpec):
    `w_t(r, l) = exp(γ_{r,l} + ∑_k x_{t,k} β_{r,k})`, current choice `r`, previous choice `l`. -/
noncomputable def linSpec (θ : Param K Q T) : MNLWeights ℝ Q T where
  w := fun t r l => Real.exp (gam θ r l + ∑ k, cov θ t k * bet θ r k)
  w_pos := fun _ _ _ => Real.exp_pos _

theorem card_paramIdx (K Q T : ℕ) :
    Fintype.card (ParamIdx K Q T) = (Q - 1) ^ 2 + (Q - 1) * K + T * K := by
  have : Fintype.card (Free Q) = Q - 1 := by
    cases Q with
    | zero => simp
    | succ q =>
      have h : ∀ r : Fin (q + 1), r.val ≠ 0 ↔ r ≠ 0 := fun r =>
        not_congr (Fin.ext_iff (a := r) (b := 0)).symm
      rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
      simp
  simp only [Fintype.card_sum, Fintype.card_prod, this, Fintype.card_fin]
  ring

/-- Every normalized triple `(γ, β, x)` comes from a parameter vector. -/
theorem exists_param (γ : Fin Q → Fin Q → ℝ) (β : Fin Q → Fin K → ℝ) (x : Fin T → Fin K → ℝ)
    (h1 : ∀ r l, r.val = 0 → γ r l = 0) (h2 : ∀ r l, l.val = 0 → γ r l = 0)
    (h3 : ∀ r k, r.val = 0 → β r k = 0) :
    ∃ θ : Param K Q T, gam θ = γ ∧ bet θ = β ∧ cov θ = x := by
  refine ⟨Sum.elim (fun p => γ p.1 p.2) (Sum.elim (fun p => β p.1 p.2) (fun p => x p.1 p.2)),
    ?_, ?_, rfl⟩
  · funext r l
    unfold gam
    split_ifs with h
    · rfl
    · rcases not_and_or.1 h with h | h
      · exact (h1 r l (not_not.1 h)).symm
      · exact (h2 r l (not_not.1 h)).symm
  · funext r k
    unfold bet
    split_ifs with h
    · rfl
    · exact (h3 r k (not_not.1 h)).symm

/-- The normalizations `γ_{1,l} = 0` and `γ_{r,1} = 0` hold at every parameter. -/
theorem gam_eq_zero (θ : Param K Q T) (r l : Fin Q) (h : r.val = 0 ∨ l.val = 0) :
    gam θ r l = 0 :=
  dif_neg fun h' => h.elim h'.1 h'.2

/-- The normalization `β_1 = 0` holds at every parameter. -/
theorem bet_eq_zero (θ : Param K Q T) (r : Fin Q) (k : Fin K) (h : r.val = 0) : bet θ r k = 0 :=
  dif_neg fun h' => h' h

/-- The parameter vector is determined by its triple `(γ, β, x)`. -/
theorem param_ext {θ θ' : Param K Q T} (hg : gam θ = gam θ') (hb : bet θ = bet θ')
    (hx : cov θ = cov θ') : θ = θ' := by
  funext i
  rcases i with ⟨r, l⟩ | ⟨r, k⟩ | ⟨t, k⟩
  · have := congrFun (congrFun hg r.1) l.1
    simpa only [gam, dif_pos (And.intro r.2 l.2)] using this
  · have := congrFun (congrFun hb r.1) k
    simpa only [bet, dif_pos r.2] using this
  · exact congrFun (congrFun hx t) k

theorem analytic_linSpec (t : Fin T) (r l : Fin Q) :
    AnalyticOnNhd ℝ (fun θ : Param K Q T => (linSpec θ).w t r l) univ := by
  intro θ _
  have hp : ∀ i, AnalyticAt ℝ (fun θ : Param K Q T => θ i) θ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ParamIdx K Q T => ℝ) i).analyticAt θ
  have hg : AnalyticAt ℝ (fun θ : Param K Q T => gam θ r l) θ := by
    unfold gam; split_ifs
    · exact hp _
    · exact analyticAt_const
  have hb : ∀ k, AnalyticAt ℝ (fun θ : Param K Q T => bet θ r k) θ := fun k => by
    unfold bet; split_ifs
    · exact hp _
    · exact analyticAt_const
  exact (hg.add (Finset.analyticAt_fun_sum _ fun k _ => (hp _).mul (hb k))).rexp

/-! ## The witness -/

theorem twoPow_eq (n : ℕ) : (twoPow n : ℝ) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih, ← one_add_one_eq_two]; rfl

theorem powK_eq (x : ℝ) (n : ℕ) : powK x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih]; rfl

/-- The pinned witness `x_t = t`, `β_r = (r-1) log 2`, `γ_{r,l} = (l-1)(T+1) β_r` (1-based; first
    covariate only, the others zero) lies in the normalized parameter space, and its weights are
    `witnessWeights ℝ Q T`. -/
theorem exists_param_witness (hK : 1 ≤ K) (Q T : ℕ) :
    ∃ θ : Param K Q T,
      (∀ t k, cov θ t k = if k.val = 0 then (t.val + 1 : ℝ) else 0) ∧
      (∀ r k, bet θ r k = if k.val = 0 then r.val * Real.log 2 else 0) ∧
      (∀ r l, gam θ r l = l.val * (T + 1) * (r.val * Real.log 2)) ∧
      linSpec θ = witnessWeights ℝ Q T := by
  obtain ⟨θ, hg, hb, hx⟩ := exists_param (K := K) (Q := Q) (T := T)
    (fun r l => l.val * (T + 1) * (r.val * Real.log 2))
    (fun r k => if k.val = 0 then r.val * Real.log 2 else 0)
    (fun t k => if k.val = 0 then (t.val + 1 : ℝ) else 0)
    (fun r l h => by simp [h]) (fun r l h => by simp [h]) (fun r k h => by simp [h])
  refine ⟨θ, fun t k => by rw [hx], fun r k => by rw [hb], fun r l => by rw [hg], ?_⟩
  unfold linSpec witnessWeights
  congr 1
  funext t r l
  rw [hg, hb, hx, powK_eq, witnessNode, twoPow_eq]
  have hs : ∑ k : Fin K, (if k.val = 0 then (t.val + 1 : ℝ) else 0) *
      (if k.val = 0 then r.val * Real.log 2 else 0) = (t.val + 1) * (r.val * Real.log 2) := by
    rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
    · simp
    · intro k _ hk
      have : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  rw [hs, ← pow_mul, ← Real.exp_log (show (0:ℝ) < 2 ^ ((t.val + 1 + l.val * (T + 1)) * r.val) by
    positivity), Real.log_pow]
  congr 1
  push_cast
  ring

/-- **C05, part (i), witness.** For `Q ≥ 2`, `T ≥ 1`, `K ≥ 1`, Condition (G) holds for every `y₀` at
    the normalized parameter `x_t = t`, `β_r = (r-1) log 2`, `γ_{r,l} = (l-1)(T+1) β_r` (1-based; for
    `K > 1` the covariates after the first and their coefficients are zero). -/
theorem exists_param_conditionG (hQ : 2 ≤ Q) (hT : 1 ≤ T) (hK : 1 ≤ K) :
    ∃ θ : Param K Q T,
      (∀ t k, cov θ t k = if k.val = 0 then (t.val + 1 : ℝ) else 0) ∧
      (∀ r k, bet θ r k = if k.val = 0 then r.val * Real.log 2 else 0) ∧
      (∀ r l, gam θ r l = l.val * (T + 1) * (r.val * Real.log 2)) ∧
      ∀ y₀ : Fin Q, ConditionG (linSpec θ) y₀ := by
  obtain ⟨θ, hx, hb, hg, hw⟩ := exists_param_witness hK Q T
  exact ⟨θ, hx, hb, hg, fun y₀ => hw ▸ witness_satisfies_ConditionG ℝ Q T hQ hT y₀⟩

/-! ## Genericity of Condition (G) -/

instance : Countable (LabelledSet Q T) :=
  Function.Injective.countable (f := LabelledSet.poles) fun P P' h => by
    cases P; cases P'; cases h; rfl

/-- An analytic family of lists of `ℝ^Q`-vectors that is independent at one parameter is
    independent at almost every parameter. -/
theorem ae_linIndep {ι α : Type} [Fintype ι] (ps : List α) (F : (ι → ℝ) → α → Fin Q → ℝ)
    (hF : ∀ p r, AnalyticOnNhd ℝ (fun θ => F θ p r) univ) {a : ι → ℝ}
    (ha : LinIndep (ps.map (F a))) : ∀ᵐ θ, LinIndep (ps.map (F θ)) := by
  have hiff : ∀ θ, LinIndep (ps.map (F θ)) ↔
      LinearIndependent ℝ (fun j : Fin ps.length => F θ ps[j.val]) := fun θ => by
    rw [linIndep_iff, ← linearIndependent_equiv (finCongr (List.length_map (F θ) (as := ps)).symm)]
    simp [Function.comp_def]
  simp only [hiff] at ha ⊢
  exact ae_linearIndependent (fun i r => hF _ r) ha

/-- If one more analytic form `f θ` is outside the span of the (independent) forms of `P` at one
    parameter, it is outside the span at almost every parameter. -/
theorem ae_not_inSpan (P : LabelledSet Q T) (f : Param K Q T → Fin Q → ℝ)
    (hf : ∀ r, AnalyticOnNhd ℝ (fun θ => f θ r) univ) {a : Param K Q T}
    (hP : LinIndep (P.forms (linSpec a))) (ha : ¬ InSpan (f a) (P.forms (linSpec a))) :
    ∀ᵐ θ, ¬ InSpan (f θ) (P.forms (linSpec θ)) := by
  let F : Param K Q T → Option (Fin T × Fin Q) → Fin Q → ℝ :=
    fun θ o => o.elim (f θ) (fun p => linForm (linSpec θ) p.1 p.2)
  have hF : ∀ θ, (none :: P.poles.map some).map (F θ) = f θ :: P.forms (linSpec θ) := fun θ => by
    simp [F, LabelledSet.forms, Function.comp_def]
  have := ae_linIndep (none :: P.poles.map some) F
    (fun p r => by
      cases p with
      | none => exact hf r
      | some p => exact analytic_linSpec p.1 r p.2)
    (a := a) (by rw [hF]; exact (linIndep_cons_iff _ _).2 ⟨hP, ha⟩)
  filter_upwards [this] with θ hθ
  rw [hF] at hθ
  exact ((linIndep_cons_iff _ _).1 hθ).2

/-- If Condition (G) holds at one parameter, it holds at almost every parameter. -/
theorem ae_conditionG_of_exists (y₀ : Fin Q) {a : Param K Q T} (ha : ConditionG (linSpec a) y₀) :
    ∀ᵐ θ : Param K Q T, ConditionG (linSpec θ) y₀ := by
  have hconst : ∀ (c : Fin Q → ℝ) r, AnalyticOnNhd ℝ (fun _ : Param K Q T => c r) univ :=
    fun _ _ _ _ => analyticAt_const
  have h1 : ∀ᵐ θ : Param K Q T, ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 →
      LinIndep (P.forms (linSpec θ)) := by
    refine ae_all_iff.2 fun P => Filter.eventually_all.2 fun hP => ?_
    exact ae_linIndep P.poles (fun θ p => linForm (linSpec θ) p.1 p.2)
      (fun p r => analytic_linSpec p.1 r p.2) (ha.indep P hP)
  have h2 : ∀ᵐ θ : Param K Q T, ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 →
      ∀ t : Fin T, t.val = 0 → ¬ InSpan (linForm (linSpec θ) t y₀) (P.forms (linSpec θ)) := by
    refine ae_all_iff.2 fun P => Filter.eventually_all.2 fun hP => ae_all_iff.2 fun t =>
      Filter.eventually_all.2 fun ht => ?_
    exact ae_not_inSpan P (fun θ => linForm (linSpec θ) t y₀)
      (fun r => analytic_linSpec t r y₀) (ha.indep P hP) (ha.first P hP t ht)
  have h3 : ∀ᵐ θ : Param K Q T, ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 →
      ∀ (t : Fin T) (l : Fin Q), t.val ≠ 0 → (t, l) ∉ P.poles →
        ¬ InSpan (linForm (linSpec θ) t l) (P.forms (linSpec θ)) := by
    refine ae_all_iff.2 fun P => Filter.eventually_all.2 fun hP => ae_all_iff.2 fun t =>
      ae_all_iff.2 fun l => Filter.eventually_all.2 fun ht => Filter.eventually_all.2 fun hl => ?_
    exact ae_not_inSpan P (fun θ => linForm (linSpec θ) t l)
      (fun r => analytic_linSpec t r l) (ha.indep P hP) (ha.other P hP t l ht hl)
  have h4 : ∀ᵐ θ : Param K Q T, ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 →
      ∀ l : Fin Q, ¬ InSpan (coordForm l) (P.forms (linSpec θ)) := by
    refine ae_all_iff.2 fun P => Filter.eventually_all.2 fun hP => ae_all_iff.2 fun l => ?_
    exact ae_not_inSpan P (fun _ => coordForm l) (hconst _) (ha.indep P hP) (ha.coord P hP l)
  filter_upwards [h1, h2, h3, h4] with θ a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- **C05, part (i), genericity.** For `Q ≥ 2`, `T ≥ 1`, `K ≥ 1`, almost every normalized parameter
    `(γ, β, x)` of the linear specification satisfies Condition (G) for every `y₀`. "Almost every"
    refers to Lebesgue measure on all normalized parameters jointly, `x` included. -/
theorem ae_conditionG (hQ : 2 ≤ Q) (hT : 1 ≤ T) (hK : 1 ≤ K) :
    ∀ᵐ θ : Param K Q T, ∀ y₀ : Fin Q, ConditionG (linSpec θ) y₀ := by
  obtain ⟨a, -, -, -, ha⟩ := exists_param_conditionG (K := K) hQ hT hK
  exact ae_all_iff.2 fun y₀ => ae_conditionG_of_exists y₀ (ha y₀)

/-- **C05, part (i), genericity**, as a statement on Lebesgue measure: for each `y₀`, the parameters at
    which Condition (G) fails form a null set. -/
theorem volume_not_conditionG (hQ : 2 ≤ Q) (hT : 1 ≤ T) (hK : 1 ≤ K) (y₀ : Fin Q) :
    volume {θ : Param K Q T | ¬ ConditionG (linSpec θ) y₀} = 0 :=
  ae_iff.1 ((ae_conditionG hQ hT hK).mono fun _ h => h y₀)

/-- A conditional statement: **if** `Conjecture1 ℝ`, the pinned form of the conjecture under (G),
    is true, then its conclusion holds for almost every normalized parameter of the linear
    specification. `Conjecture1 ℝ` is a hypothesis here; it is not proved. -/
theorem generic_of_conjecture1 (h : Conjecture1 ℝ) (hQ : 2 ≤ Q) (hT : 3 ≤ T) (hK : 1 ≤ K) :
    ∀ᵐ θ : Param K Q T, ∀ y₀ : Fin Q,
      LinearlyIndependent (momentFamily (linSpec θ) y₀) ∧
        SpansValidMoments (linSpec θ) y₀ (momentFamily (linSpec θ) y₀) :=
  (ae_conditionG hQ (by omega) hK).mono fun θ hθ y₀ => h Q T (linSpec θ) y₀ hQ hT (hθ y₀)

/-- The order and field structure used on `ℝ` is Mathlib's. -/
example : (inferInstance : OrderedField ℝ) = RankBound.orderedFieldOfMathlib ℝ := rfl

/-! ## Part (ii): Lemma A with fixed complements -/

section Complements

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q T : ℕ}

instance : Finite (LabelledSet Q T) :=
  Finite.of_injective
    (fun P => (⟨P.poles, P.sorted.imp fun h heq => absurd (heq ▸ h) (lt_irrefl _)⟩ :
      {l : List (Fin T × Fin Q) // l.Nodup}))
    fun P P' h => by
      cases P; cases P'; cases congrArg Subtype.val h; rfl

noncomputable instance : Fintype (LabelledSet Q T) := Fintype.ofFinite _

/-- All labelled sets `P` with `|P| ≤ Q - 1`. (`|P| ≤ T - 1` holds for every labelled set.) -/
noncomputable def smallSets (Q T : ℕ) : Finset (LabelledSet Q T) :=
  Finset.univ.filter fun P => P.poles.length ≤ Q - 1

theorem mem_smallSets {P : LabelledSet Q T} : P ∈ smallSets Q T ↔ P.poles.length ≤ Q - 1 := by
  simp [smallSets]

/-- The function `∑_{|P| ≤ Q-1} u_P(η) N_P(η) / L_1(η)` of `η > 0`. -/
noncomputable def poleSum (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
    (N : LabelledSet Q T → Fin Q → K) (α : FixedEffect K Q) : K :=
  ∑ P ∈ smallSets Q T,
    poleFn M P α.η * evalForm (N P) α.η / evalForm (linForm M ⟨0, hT⟩ y₀) α.η

/-- **C05, part (ii).** Assume Condition (G). For each labelled set `P` with `|P| ≤ Q - 1` fix a
    complement `C P` of the span of the forms of `P` that contains `L_1`, and let `N P ∈ C P`. If
    `∑_P u_P N_P / L_1 = 0` for all `η > 0`, then every `N_P` is zero.

    `L_1 ∈ C P` is part of the claim's statement. The proof does not use it (hence the underscore);
    it is what makes the independence of the `u_P` a special case, see `poleFn_linearIndependent`. -/
theorem eq_zero_of_mem_compl (hT : 0 < T) {M : MNLWeights K Q T} {y₀ : Fin Q}
    (hG : ConditionG M y₀) (C : LabelledSet Q T → Submodule K (Fin Q → K))
    (hC : ∀ P, P.poles.length ≤ Q - 1 → IsCompl (formSpan M P) (C P))
    (_hL : ∀ P, P.poles.length ≤ Q - 1 → linForm M ⟨0, hT⟩ y₀ ∈ C P)
    (N : LabelledSet Q T → Fin Q → K) (hN : ∀ P, P.poles.length ≤ Q - 1 → N P ∈ C P)
    (hsum : ∀ α : FixedEffect K Q, poleSum hT M y₀ N α = 0) :
    ∀ P, P.poles.length ≤ Q - 1 → N P = 0 := by
  intro P hP
  refine eq_zero_of_poleSum_eq_zero hG hT (smallSets Q T).toList (Finset.nodup_toList _)
    (fun P hP => mem_smallSets.1 (Finset.mem_toList.1 hP)) N (fun P hP => ?_) (fun α => ?_) P
    (Finset.mem_toList.2 (mem_smallSets.2 hP))
  · have hP := mem_smallSets.1 (Finset.mem_toList.1 hP)
    by_cases h : InSpan (N P) (P.forms M)
    · exact Or.inl (Submodule.disjoint_def.1 (hC P hP).disjoint _ (mem_span_of_inSpan h) (hN P hP))
    · exact Or.inr h
  · rw [listSum_eq, Finset.sum_map_toList]
    exact hsum α

/-- Under Condition (G), complements as in `eq_zero_of_mem_compl` exist. -/
theorem exists_compl (hT : 0 < T) {M : MNLWeights K Q T} {y₀ : Fin Q} (hG : ConditionG M y₀)
    (P : LabelledSet Q T) (hP : P.poles.length ≤ Q - 1) :
    ∃ C : Submodule K (Fin Q → K), IsCompl (formSpan M P) C ∧ linForm M ⟨0, hT⟩ y₀ ∈ C := by
  have hL : linForm M ⟨0, hT⟩ y₀ ∉ formSpan M P := fun h => by
    refine hG.first P hP ⟨0, hT⟩ rfl ((inSpan_iff _ _).2 ?_)
    refine Submodule.span_mono (fun g hg => ?_) h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    exact ⟨⟨k, hk⟩, rfl⟩
  have hd : Disjoint (K ∙ linForm M ⟨0, hT⟩ y₀) (formSpan M P) := by
    rw [disjoint_comm]
    exact Submodule.disjoint_span_singleton_of_notMem hL
  obtain ⟨C, hle, hC⟩ := hd.exists_isCompl
  exact ⟨C, hC.symm, hle (Submodule.mem_span_singleton_self _)⟩

/-- **C05, part (ii), last clause.** Under Condition (G) the pole functions `u_P`, `|P| ≤ Q - 1`, are
    linearly independent as functions of `η > 0`. -/
theorem poleFn_linearIndependent (hT : 0 < T) {M : MNLWeights K Q T} {y₀ : Fin Q}
    (hG : ConditionG M y₀) :
    LinearIndependent K
      (fun (P : smallSets Q T) (α : FixedEffect K Q) => poleFn M P.1 α.η) := by
  classical
  choose! C hC hL using exists_compl hT hG
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) y₀.isLt
  rw [Fintype.linearIndependent_iff]
  intro g hg P
  let a : LabelledSet Q T → K := fun P => if h : P ∈ smallSets Q T then g ⟨P, h⟩ else 0
  have hz := eq_zero_of_mem_compl hT hG C hC hL (fun P => a P • linForm M ⟨0, hT⟩ y₀)
    (fun P hP => Submodule.smul_mem _ _ (hL P hP)) (fun α => ?_) P.1 (mem_smallSets.1 P.2)
  · have h := congrFun hz y₀
    have hw : linForm M ⟨0, hT⟩ y₀ y₀ ≠ 0 := ne_of_gt (M.w_pos ⟨0, hT⟩ y₀ y₀)
    have : a P.1 = 0 := (_root_.mul_eq_zero.1 h).resolve_right hw
    simpa [a, P.2] using this
  · have h0 : evalForm (linForm M ⟨0, hT⟩ y₀) α.η ≠ 0 := ne_of_gt (stepDenom_pos hQ M α ⟨0, hT⟩ y₀)
    have h := congrFun hg α
    rw [Finset.sum_apply] at h
    rw [poleSum, ← Finset.sum_coe_sort]
    refine Eq.trans (Finset.sum_congr rfl fun P _ => ?_) h
    have he : evalForm (a P.1 • linForm M ⟨0, hT⟩ y₀) α.η =
        g P * evalForm (linForm M ⟨0, hT⟩ y₀) α.η := by
      simp only [evalForm_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, _root_.mul_assoc]
      simp [a, P.2]
    rw [he, Pi.smul_apply, smul_eq_mul, ← _root_.mul_assoc, mul_div_assoc, div_self h0,
      _root_.mul_one, _root_.mul_comm]

/-- The sum in part (ii) is homogeneous of degree 0 in `η`. Hence it vanishes for all `η > 0` if and
    only if it vanishes for all `η > 0` with `η_1 = 1`, the paper's normalization `α_1 = 0`. -/
theorem poleSum_normalized_iff (hQ : 0 < Q) (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
    (N : LabelledSet Q T → Fin Q → K) :
    (∀ α : FixedEffect K Q, α.η ⟨0, hQ⟩ = 1 → poleSum hT M y₀ N α = 0) ↔
      ∀ α : FixedEffect K Q, poleSum hT M y₀ N α = 0 := by
  refine ⟨fun h α => ?_, fun h α _ => h α⟩
  have hc : 0 < (α.η ⟨0, hQ⟩)⁻¹ := inv_pos.2 (α.η_pos _)
  let β : FixedEffect K Q := ⟨(α.η ⟨0, hQ⟩)⁻¹ • α.η, fun q => mul_pos hc (α.η_pos q)⟩
  have hev : ∀ c : Fin Q → K, evalForm c β.η = (α.η ⟨0, hQ⟩)⁻¹ * evalForm c α.η := fun c => by
    simp only [evalForm_eq, β, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  have hpole : ∀ P : LabelledSet Q T, poleFn M P β.η = poleFn M P α.η := fun P => by
    unfold poleFn
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [hev]
    exact mul_div_mul_left _ _ hc.ne'
  rw [← h β (inv_mul_cancel₀ (ne_of_gt (α.η_pos _)))]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hpole, hev, hev, mul_left_comm, mul_div_mul_left _ _ hc.ne']

end Complements

end PanelMNL.Genericity

#print axioms PanelMNL.Genericity.ae_ne_zero_of_analytic
#print axioms PanelMNL.Genericity.exists_param
#print axioms PanelMNL.Genericity.card_paramIdx
#print axioms PanelMNL.Genericity.exists_param_witness
#print axioms PanelMNL.Genericity.exists_param_conditionG
#print axioms PanelMNL.Genericity.ae_conditionG
#print axioms PanelMNL.Genericity.volume_not_conditionG
#print axioms PanelMNL.Genericity.generic_of_conjecture1
#print axioms PanelMNL.Genericity.eq_zero_of_mem_compl
#print axioms PanelMNL.Genericity.exists_compl
#print axioms PanelMNL.Genericity.poleFn_linearIndependent
#print axioms PanelMNL.Genericity.poleSum_normalized_iff
