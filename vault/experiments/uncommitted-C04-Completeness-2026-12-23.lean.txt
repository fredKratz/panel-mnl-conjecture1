/-
Claim C04: the paper's `ℓ(Q, T)` moment functions span the space of valid moment functions, for all
`Q ≥ 2` and `T ≥ 3`, under Condition (G). With claim C03 this is Conjecture 1 of arXiv:2610.17104
under (G).

Proof. The family `momentFamily M y₀` has `ℓ(Q, T)` members (`length_momentFamily`), all valid
(`momentFamily_valid`), and is linearly independent (claim C03,
`LinearIndependence.momentFamily_linearlyIndependent`). It lies in the space `validMoments M y₀`,
whose dimension is at most `ℓ(Q, T)` (claim C06, `RankBound.finrank_validMoments_le_ell`). So its
span is the whole space.

The last section gives the paper's form, for almost every parameter of the real linear
specification, using `Genericity.ae_conditionG` (claim C05).

The first section translates the list-based notions of `PanelMNL.lean` into Mathlib's.
-/
import PanelMNL
import GeneralPosition
import RankBound
import LinearIndependence
import Genericity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PanelMNL.Completeness

open PanelMNL.RankBound

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q T : ℕ}

/-! ## List combinations in Mathlib's terms -/

/-- A combination of a list of functions, as in `PanelMNL.LinearlyIndependent` and
    `PanelMNL.SpansValidMoments`, is a sum over the positions of the list. -/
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
        (fun j => (c :: cs)[j.val]'(by have := j.isLt; simp at h ⊢; omega) *
          (f :: fs)[j.val] i)).symm

/-- `PanelMNL.LinearlyIndependent` gives Mathlib's `LinearIndependent` for the family indexed by
    list positions. -/
theorem linearIndependent_of_list {ms : List (OutcomeSeq Q T → K)} (h : LinearlyIndependent ms) :
    LinearIndependent K (fun j : Fin ms.length => ms[j.val]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  refine h (List.ofFn g) (by simp) (fun y => ?_) (g j) (by simp [List.mem_ofFn])
  rw [listSum_zip_eq _ _ (by simp)]
  simpa using congrFun hg y

/-- A member of the span of the family indexed by list positions is a list combination in the
    sense of `PanelMNL.SpansValidMoments`. -/
theorem exists_coeffs_of_mem_span {ms : List (OutcomeSeq Q T → K)} {m : OutcomeSeq Q T → K}
    (h : m ∈ Submodule.span K (Set.range fun j : Fin ms.length => ms[j.val])) :
    ∃ cs : List K, cs.length = ms.length ∧
      ∀ y : OutcomeSeq Q T, m y = listSum ((cs.zip ms).map (fun p => p.1 * p.2 y)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
  refine ⟨List.ofFn c, by simp, fun y => ?_⟩
  rw [listSum_zip_eq _ _ (by simp)]
  simp

/-! ## The family is a basis of the space of valid moments -/

/-- Under Condition (G) the span of the moment family is the whole space `M(Q, T)`. -/
theorem span_momentFamily (hQ : 2 ≤ Q) (hT : 3 ≤ T) (M : MNLWeights K Q T) (y₀ : Fin Q)
    (hG : ConditionG M y₀) :
    Submodule.span K (Set.range fun j : Fin (momentFamily M y₀).length =>
      (momentFamily M y₀)[j.val]) = validMoments M y₀ := by
  have hle : Submodule.span K (Set.range fun j : Fin (momentFamily M y₀).length =>
      (momentFamily M y₀)[j.val]) ≤ validMoments M y₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact momentFamily_valid M y₀ _ (List.getElem_mem _)
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [finrank_span_eq_card (linearIndependent_of_list
    (LinearIndependence.momentFamily_linearlyIndependent hQ hT M y₀ hG)), Fintype.card_fin,
    length_momentFamily]
  exact finrank_validMoments_le_ell hQ (by omega) M y₀ hG

/-- **Exact dimension**: under Condition (G), `dim M(Q, T) = ℓ(Q, T)` for `Q ≥ 2`, `T ≥ 3`. -/
theorem finrank_validMoments_eq_ell (hQ : 2 ≤ Q) (hT : 3 ≤ T) (M : MNLWeights K Q T)
    (y₀ : Fin Q) (hG : ConditionG M y₀) :
    Module.finrank K (validMoments M y₀) = ell Q T := by
  rw [← span_momentFamily hQ hT M y₀ hG, finrank_span_eq_card (linearIndependent_of_list
    (LinearIndependence.momentFamily_linearlyIndependent hQ hT M y₀ hG)), Fintype.card_fin,
    length_momentFamily]

/-- **Completeness (claim C04)**: under Condition (G), for `Q ≥ 2` and `T ≥ 3`, every valid moment
    function is a linear combination of the moment family. -/
theorem momentFamily_spansValidMoments (hQ : 2 ≤ Q) (hT : 3 ≤ T) (M : MNLWeights K Q T)
    (y₀ : Fin Q) (hG : ConditionG M y₀) : SpansValidMoments M y₀ (momentFamily M y₀) :=
  fun m hm => exists_coeffs_of_mem_span (by
    rw [span_momentFamily hQ hT M y₀ hG]
    exact hm)

/-- **Conjecture 1 under Condition (G)**, at each model and initial choice. -/
theorem conjecture1At (M : MNLWeights K Q T) (y₀ : Fin Q) : Conjecture1At M y₀ :=
  fun hQ hT hG => ⟨LinearIndependence.momentFamily_linearlyIndependent hQ hT M y₀ hG,
    momentFamily_spansValidMoments hQ hT M y₀ hG⟩

variable (K) in
/-- **Conjecture 1 under Condition (G)**, over any linearly ordered field. -/
theorem conjecture1 : Conjecture1 K := fun _ _ M y₀ => conjecture1At M y₀

/-- **Conjecture 1 under Condition (G)**, over `ℝ`. -/
theorem conjecture1_real : Conjecture1 ℝ := conjecture1 ℝ

/-- With no hypothesis left beyond `Q ≥ 2`, `T ≥ 3`: at the explicit weights of claim C05 the
    family is linearly independent and spans the valid moments. So (G) is not vacuous here. -/
theorem basis_witness (hQ : 2 ≤ Q) (hT : 3 ≤ T) (y₀ : Fin Q) :
    LinearlyIndependent (momentFamily (witnessWeights K Q T) y₀) ∧
      SpansValidMoments (witnessWeights K Q T) y₀ (momentFamily (witnessWeights K Q T) y₀) :=
  conjecture1At _ y₀ hQ hT (witness_satisfies_ConditionG K Q T hQ (by omega) y₀)

/-! ## The paper's form: almost every parameter of the linear specification -/

section Generic

open MeasureTheory Genericity

variable {d : ℕ}

/-- **Conjecture 1 for generic parameters.** For `Q ≥ 2` alternatives, `T ≥ 3` periods and `d ≥ 1`
    covariates, at Lebesgue-almost every normalized parameter `(γ, β, x)` of the real linear
    specification, for all initial choices `y₀`, the moment family is linearly independent and
    spans the valid moments. -/
theorem ae_basis_linSpec (hQ : 2 ≤ Q) (hT : 3 ≤ T) (hd : 1 ≤ d) :
    ∀ᵐ θ : Param d Q T, ∀ y₀ : Fin Q,
      LinearlyIndependent (momentFamily (linSpec θ) y₀) ∧
        SpansValidMoments (linSpec θ) y₀ (momentFamily (linSpec θ) y₀) :=
  generic_of_conjecture1 conjecture1_real hQ hT hd

/-- For generic parameters, `dim M(Q, T) = ℓ(Q, T)` for all initial choices. -/
theorem ae_finrank_validMoments_linSpec (hQ : 2 ≤ Q) (hT : 3 ≤ T) (hd : 1 ≤ d) :
    ∀ᵐ θ : Param d Q T, ∀ y₀ : Fin Q,
      Module.finrank ℝ (validMoments (linSpec θ) y₀) = ell Q T :=
  (ae_conditionG hQ (by omega) hd).mono fun θ hθ y₀ =>
    finrank_validMoments_eq_ell hQ hT (linSpec θ) y₀ (hθ y₀)

end Generic

end PanelMNL.Completeness

#print axioms PanelMNL.Completeness.momentFamily_spansValidMoments
#print axioms PanelMNL.Completeness.finrank_validMoments_eq_ell
#print axioms PanelMNL.Completeness.conjecture1At
#print axioms PanelMNL.Completeness.conjecture1
#print axioms PanelMNL.Completeness.conjecture1_real
#print axioms PanelMNL.Completeness.basis_witness
#print axioms PanelMNL.Completeness.ae_basis_linSpec
#print axioms PanelMNL.Completeness.ae_finrank_validMoments_linSpec
