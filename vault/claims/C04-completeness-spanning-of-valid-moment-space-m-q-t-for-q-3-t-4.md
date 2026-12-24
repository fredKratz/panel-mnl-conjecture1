---
id: C04
type: claim
title: Completeness / spanning of valid moment space M(Q,T) for Q>=2, T>=3
track: Completeness
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C03]]'
- '[[C05]]'
- '[[C06]]'
lean_file: proofs/Completeness.lean
lean_decls: []
decl_hash: ''
commit: dbbc26ce41f7dc784650af78074e546121160034
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C04: Completeness / spanning of valid moment space M(Q,T) for Q>=2, T>=3

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

For all Q>=2, T>=3 and every y0, every valid fixed-effect-free moment function is a linear combination of the l(Q,T) constructed functions whenever Condition (G) of [[C05]] holds; hence, by [[C05]], for generic (y0,x,theta0). With [[C03]], the constructed functions are a basis and dim M(Q,T) = l(Q,T).

"Generic" means: for Lebesgue-almost every normalized parameter (gamma, beta, x) of the paper's linear specification with at least one covariate, for every y0. The set is a set of joint parameters: nothing is claimed for one fixed x, or for restricted specifications such as the paper's EmpiricalSpec.

*Wording changed 2026-12-23 with the user's approval (was: Q>=3, T>=4, "generic" undefined). The Lean proof and its Gate 2 review already covered this range.*

## Human-Readable Proof

**State.** `proofs/Completeness.lean` is committed at `719ec6f35215e2f2a68ee28e4044c4302bab3328`. It builds there, and each headline theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. It passed Gate 2 (REV-3ed5398c); `proofs/Statement.lean` at `dbbc26c` passed separately (REV-b5997654). Both reviews are same-family.

**Scope.** All `Q ≥ 2` and `T ≥ 3`, as in the Statement above. `K` is any linearly ordered field, for example `ℝ`. The argument rests on C03 (independence), C05 (Condition (G) and its genericity) and C06 (dimension bound), which have all passed Gate 2 (same-family reviewers).

1. *The span is everything* (`span_momentFamily`). Assume Condition (G). The family `momentFamily M y₀` has `ℓ(Q,T)` entries (`length_momentFamily`). Each is a valid moment (`momentFamily_valid`), so its span lies in the space `M(Q,T)` of valid moments (`validMoments`). By C03 (`momentFamily_linearlyIndependent`) the entries are independent, so the span has dimension `ℓ(Q,T)`. By C06 (`finrank_validMoments_le_ell`), `dim M(Q,T) ≤ ℓ(Q,T)`. A subspace of at least the same finite dimension is the whole space.
2. *Exact dimension* (`finrank_validMoments_eq_ell`). Hence `dim M(Q,T) = ℓ(Q,T)`.
3. *Completeness* (`momentFamily_spansValidMoments`). Every valid moment is a linear combination of the family. `linearIndependent_of_list` and `exists_coeffs_of_mem_span` translate between the list-based definitions of `PanelMNL.lean` and Mathlib's, using `listSum_zip_eq`.
4. *Conjecture 1 under (G)* (`conjecture1At`, `conjecture1`, `conjecture1_real`). Together with C03 this is the pinned statement, with its definitions unchanged. (G) is not vacuous: `basis_witness` gives the conclusion at the explicit weights of C05.
5. *The paper's form* (`ae_basis_linSpec`, `ae_finrank_validMoments_linSpec`). With at least one covariate, (G) holds for every `y₀` at Lebesgue-almost every normalized parameter `(γ, β, x)` of the real linear specification (`Genericity.ae_conditionG`). So at almost every parameter, for all `y₀`, the family is independent and spans the valid moments, and the dimension is `ℓ(Q,T)`. The measure is the joint one, with `x` among the coordinates; nothing is claimed for a particular `x`.

**Where to read the statement.** To compare the result with the paper, read `proofs/Statement.lean` at `dbbc26ce41f7dc784650af78074e546121160034`: Part A (the definitions, each with the paper's LaTeX label, using only Mathlib) and the theorem `conjecture_counting` at the end of the file. The part between them only connects these definitions to the other files and can be skipped. The theorem says: for `Q ≥ 2`, `T ≥ 3`, at least one covariate, Lebesgue-almost every normalized `(γ, β, x)` and every `y₀`, the moment functions are linearly independent, a function is a valid moment if and only if it lies in their span, there are `ℓ(Q,T)` of them, and the space of valid moments has dimension `ℓ(Q,T)`. It depends only on `propext`, `Classical.choice` and `Quot.sound`. It passed Gate 2 as REV-b5997654 (same-family).

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `proofs/Completeness.lean`](../../proofs/Completeness.lean) · commit `dbbc26c`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> theorem listSum_zip_eq {ι : Type} (fs : List (ι → K)) (cs : List K) (h : cs.length = fs.length)
>     (i : ι) : listSum ((cs.zip fs).map (fun p => p.1 * p.2 i)) =
>       ∑ j : Fin fs.length, cs[j.val]'(by omega) * fs[j.val] i := by
>   rw [listSum_eq]
>   induction fs generalizing cs with
>   | nil => simp
>   | cons f fs ih =>
>     cases cs with
>     | nil => simp at h
>     | cons c cs =>
>       have := ih cs (by simpa using h)
>       simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, this]
>       exact (Fin.sum_univ_succ (n := fs.length)
>         (fun j => (c :: cs)[j.val]'(by have := j.isLt; simp at h ⊢; omega) *
>           (f :: fs)[j.val] i)).symm
> 
> /-- `PanelMNL.LinearlyIndependent` gives Mathlib's `LinearIndependent` for the family indexed by
>     list positions. -/
> 
> theorem linearIndependent_of_list {ms : List (OutcomeSeq Q T → K)} (h : LinearlyIndependent ms) :
>     LinearIndependent K (fun j : Fin ms.length => ms[j.val]) := by
>   rw [Fintype.linearIndependent_iff]
>   intro g hg j
>   refine h (List.ofFn g) (by simp) (fun y => ?_) (g j) (by simp [List.mem_ofFn])
>   rw [listSum_zip_eq _ _ (by simp)]
>   simpa using congrFun hg y
> 
> /-- A member of the span of the family indexed by list positions is a list combination in the
>     sense of `PanelMNL.SpansValidMoments`. -/
> 
> theorem exists_coeffs_of_mem_span {ms : List (OutcomeSeq Q T → K)} {m : OutcomeSeq Q T → K}
>     (h : m ∈ Submodule.span K (Set.range fun j : Fin ms.length => ms[j.val])) :
>     ∃ cs : List K, cs.length = ms.length ∧
>       ∀ y : OutcomeSeq Q T, m y = listSum ((cs.zip ms).map (fun p => p.1 * p.2 y)) := by
>   obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
>   refine ⟨List.ofFn c, by simp, fun y => ?_⟩
>   rw [listSum_zip_eq _ _ (by simp)]
>   simp
> 
> /-! ## The family is a basis of the space of valid moments -/
> 
> /-- Under Condition (G) the span of the moment family is the whole space `M(Q, T)`. -/
> 
> theorem span_momentFamily (hQ : 2 ≤ Q) (hT : 3 ≤ T) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (hG : ConditionG M y₀) :
>     Submodule.span K (Set.range fun j : Fin (momentFamily M y₀).length =>
>       (momentFamily M y₀)[j.val]) = validMoments M y₀ := by
>   have hle : Submodule.span K (Set.range fun j : Fin (momentFamily M y₀).length =>
>       (momentFamily M y₀)[j.val]) ≤ validMoments M y₀ := by
>     rw [Submodule.span_le]
>     rintro _ ⟨j, rfl⟩
>     exact momentFamily_valid M y₀ _ (List.getElem_mem _)
>   refine Submodule.eq_of_le_of_finrank_le hle ?_
>   rw [finrank_span_eq_card (linearIndependent_of_list
>     (LinearIndependence.momentFamily_linearlyIndependent hQ hT M y₀ hG)), Fintype.card_fin,
>     length_momentFamily]
>   exact finrank_validMoments_le_ell hQ (by omega) M y₀ hG
> 
> /-- **Exact dimension**: under Condition (G), `dim M(Q, T) = ℓ(Q, T)` for `Q ≥ 2`, `T ≥ 3`. -/
> 
> theorem finrank_validMoments_eq_ell (hQ : 2 ≤ Q) (hT : 3 ≤ T) (M : MNLWeights K Q T)
>     (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     Module.finrank K (validMoments M y₀) = ell Q T := by
>   rw [← span_momentFamily hQ hT M y₀ hG, finrank_span_eq_card (linearIndependent_of_list
>     (LinearIndependence.momentFamily_linearlyIndependent hQ hT M y₀ hG)), Fintype.card_fin,
>     length_momentFamily]
> 
> /-- **Completeness (claim C04)**: under Condition (G), for `Q ≥ 2` and `T ≥ 3`, every valid moment
>     function is a linear combination of the moment family. -/
> 
> theorem momentFamily_spansValidMoments (hQ : 2 ≤ Q) (hT : 3 ≤ T) (M : MNLWeights K Q T)
>     (y₀ : Fin Q) (hG : ConditionG M y₀) : SpansValidMoments M y₀ (momentFamily M y₀) :=
>   fun m hm => exists_coeffs_of_mem_span (by
>     rw [span_momentFamily hQ hT M y₀ hG]
>     exact hm)
> 
> /-- **Conjecture 1 under Condition (G)**, at each model and initial choice. -/
> 
> theorem conjecture1At (M : MNLWeights K Q T) (y₀ : Fin Q) : Conjecture1At M y₀ :=
>   fun hQ hT hG => ⟨LinearIndependence.momentFamily_linearlyIndependent hQ hT M y₀ hG,
>     momentFamily_spansValidMoments hQ hT M y₀ hG⟩
> 
> variable (K) in
> /-- **Conjecture 1 under Condition (G)**, over any linearly ordered field. -/
> 
> theorem conjecture1 : Conjecture1 K := fun _ _ M y₀ => conjecture1At M y₀
> 
> /-- **Conjecture 1 under Condition (G)**, over `ℝ`. -/
> 
> theorem conjecture1_real : Conjecture1 ℝ := conjecture1 ℝ
> 
> /-- With no hypothesis left beyond `Q ≥ 2`, `T ≥ 3`: at the explicit weights of claim C05 the
>     family is linearly independent and spans the valid moments. So (G) is not vacuous here. -/
> 
> theorem basis_witness (hQ : 2 ≤ Q) (hT : 3 ≤ T) (y₀ : Fin Q) :
>     LinearlyIndependent (momentFamily (witnessWeights K Q T) y₀) ∧
>       SpansValidMoments (witnessWeights K Q T) y₀ (momentFamily (witnessWeights K Q T) y₀) :=
>   conjecture1At _ y₀ hQ hT (witness_satisfies_ConditionG K Q T hQ (by omega) y₀)
> 
> /-! ## The paper's form: almost every parameter of the linear specification -/
> 
> section Generic
> 
> open MeasureTheory Genericity
> 
> variable {d : ℕ}
> 
> /-- **Conjecture 1 for generic parameters.** For `Q ≥ 2` alternatives, `T ≥ 3` periods and `d ≥ 1`
>     covariates, at Lebesgue-almost every normalized parameter `(γ, β, x)` of the real linear
>     specification, for all initial choices `y₀`, the moment family is linearly independent and
>     spans the valid moments. -/
> 
> theorem ae_basis_linSpec (hQ : 2 ≤ Q) (hT : 3 ≤ T) (hd : 1 ≤ d) :
>     ∀ᵐ θ : Param d Q T, ∀ y₀ : Fin Q,
>       LinearlyIndependent (momentFamily (linSpec θ) y₀) ∧
>         SpansValidMoments (linSpec θ) y₀ (momentFamily (linSpec θ) y₀) :=
>   generic_of_conjecture1 conjecture1_real hQ hT hd
> 
> /-- For generic parameters, `dim M(Q, T) = ℓ(Q, T)` for all initial choices. -/
> 
> theorem ae_finrank_validMoments_linSpec (hQ : 2 ≤ Q) (hT : 3 ≤ T) (hd : 1 ≤ d) :
>     ∀ᵐ θ : Param d Q T, ∀ y₀ : Fin Q,
>       Module.finrank ℝ (validMoments (linSpec θ) y₀) = ell Q T :=
>   (ae_conditionG hQ (by omega) hd).mono fun θ hθ y₀ =>
>     finrank_validMoments_eq_ell hQ hT (linSpec θ) y₀ (hθ y₀)
> 
> end Generic
> 
> end PanelMNL.Completeness
> 
> #print axioms PanelMNL.Completeness.momentFamily_spansValidMoments
> #print axioms PanelMNL.Completeness.finrank_validMoments_eq_ell
> #print axioms PanelMNL.Completeness.conjecture1At
> #print axioms PanelMNL.Completeness.conjecture1
> #print axioms PanelMNL.Completeness.conjecture1_real
> #print axioms PanelMNL.Completeness.basis_witness
> #print axioms PanelMNL.Completeness.ae_basis_linSpec
> #print axioms PanelMNL.Completeness.ae_finrank_validMoments_linSpec
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

- [[REV-3ed5398c-C04]]: pass_with_findings @ 719ec6f (same-family)
- [[REV-b5997654-C04]]: pass_with_findings @ dbbc26c (same-family)
