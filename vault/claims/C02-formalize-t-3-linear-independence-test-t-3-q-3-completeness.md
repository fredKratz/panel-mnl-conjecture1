---
id: C02
type: claim
title: Formalize T=3 linear independence & test T=3 Q=3 completeness
track: Benchmark
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C01]]'
lean_file: proofs/CaseT3.lean
lean_decls: []
decl_hash: ''
commit: 12163f05d449d9c33cf04fb3ec7d6b65b274f8c6
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C02: Formalize T=3 linear independence & test T=3 Q=3 completeness

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Formalize the appendix proof of linear independence for T=3, any Q>=2 (l(Q,3)=Q), and determine completeness for T=3, Q>=3.

## Human-Readable Proof

Both halves of Claim C02 are formalized in `proofs/CaseT3.lean` (namespace `PanelMNL.CaseT3`) for $T = 3$ and all $Q \ge 2$ (including all $Q \ge 3$), with zero `sorry` and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

### 1. Explicit structure of the $T = 3$ moment family

At $T = 3$, the index enumeration `allMomentIndex Q 3` has only $j = 0$, $t = []$, $s_1 = 0$, $s_2 = 1$, and $q_0 = q \in \text{Fin } Q$ (`allMomentIndex_T3`, `t3Index`). Thus `momentFamily M y₀` consists of the $Q = \ell(Q, 3)$ functions `paramMoment M y₀ (t3Index Q q)` (`momentFamily_T3`).

For each $q \in \text{Fin } Q$, the two generation orders are $\tau_1 = (0, 1, 2)$ and $\tau_2 = (1, 0, 2)$ (`t3Index_genOrderList1`, `t3Index_genOrderList2`), yielding the cyclic permutations $\sigma_1 = \text{succPerm } 3$ (`t3Index_cyc1_sigma_toFun`) and $\sigma_2 = \text{predPerm } 3$ (`t3Index_cyc2_sigma_toFun`). Because $\sigma_1$ is the true-model shift, $S^{\sigma_1}_{y_0}(y) = 1$ identically (`ratioS_t3_cyc1`), and the $q$-th moment function simplifies to
$$m_q(y) = \mathbf{1}\{y_1 = q\} - \mathbf{1}\{y_2 = q\}\, S^{\sigma_2}_{y_0}(y)$$
(`paramMoment_t3_eq`, with 0-based time indices $0, 1$).

### 2. Appendix proof of $T = 3$ linear independence (Proposition `prop:T3indep`)

For any $q, c \in \text{Fin } Q$, define the test outcome sequence $y_{q,c} = (q, q, c)$ (`testSeqT3`). Evaluating $S^{\sigma_2}_{y_0}$ at $y_{q,c}$ cancels the $t = 0$ factor $w_1(q, y_0) / w_1(q, y_0) = 1$ and gives
$$S^{\sigma_2}_{y_0}(q, q, c) = \frac{w_2(c, q)}{w_2(q, q)} \cdot \frac{w_3(q, q)}{w_3(c, q)}$$
(`ratioS_predPerm_testSeqT3`), so $S^{\sigma_2}_{y_0}(q, q, c) \ne 1$ if and only if $w_2(c, q) / w_2(q, q) \ne w_3(c, q) / w_3(q, q)$ (`ratioS_predPerm_testSeqT3_ne_one_iff`, and cross-multiplied form `ratioS_predPerm_testSeqT3_ne_one_of_cross_ne`).

Evaluating the $Q$ moment functions at the $Q$ test sequences $y_{q, c_q}$ produces a diagonal $Q \times Q$ matrix:
- For $r \ne q$, both indicators $\mathbf{1}\{q = r\}$ vanish, so $m_r(y_{q, c_q}) = 0$ (`paramMoment_t3_testSeqT3_offdiag`).
- For $r = q$, both indicators equal $1$, so $m_q(y_{q, c_q}) = 1 - S^{\sigma_2}_{y_0}(y_{q, c_q})$ (`paramMoment_t3_testSeqT3_diag`).

Consequently, if a linear combination $\sum_{r} \lambda_r m_r = 0$ vanishes on all outcome sequences, evaluating at $y_{q, c_q}$ yields $\lambda_q (1 - S^{\sigma_2}_{y_0}(y_{q, c_q})) = 0$, forcing $\lambda_q = 0$ whenever $S^{\sigma_2}_{y_0}(y_{q, c_q}) \ne 1$. This establishes `linearlyIndependent_T3_of_ratio_ne_one` and its weight-ratio equivalent `linearlyIndependent_T3_of_weight_ratios` over any `OrderedField K`.

We verify the hypothesis in two ways:
- **Under Condition (G)** (`exists_test_choice_of_ConditionG`, `linearlyIndependent_T3_of_ConditionG`): for any $Q \ge 2$ and $q \in \text{Fin } Q$, taking the singleton labelled set $P = \{(1, q)\}$ (size $1 \le Q - 1$), `ConditionG.other` gives $L_{3, q} \notin \operatorname{span}(L_{2, q})$, so $w_3(\cdot, q)$ is not proportional to $w_2(\cdot, q)$, guaranteeing $c_q \ne q$ with $w_2(c_q, q)/w_2(q, q) \ne w_3(c_q, q)/w_3(q, q)$.
- **Unconditional Vandermonde witness** (`witnessWeights_T3_ratio_ne_one`, `linearlyIndependent_T3_witness`): at `witnessWeights K Q 3` (where $w_t(r, q) = 2^{((t+1)+4q) r}$), the cross-product exponents differ by $c - q \ne 0$, so $S^{\sigma_2}_{y_0}(q, q, c) \ne 1$ for every $c \ne q$ and `LinearlyIndependent (momentFamily (witnessWeights K Q 3) y₀)` holds unconditionally for all $Q \ge 2$.

### 3. Completeness (spanning) and full Conjecture 1 for $T = 3$ and all $Q \ge 2$

Over any linearly ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`), we bridge `PanelMNL.LinearlyIndependent` to Mathlib's `_root_.LinearIndependent` (`mathlib_linearIndependent_of_panelMNL`) and Mathlib's `Submodule.span` back to `PanelMNL.InSpan` (`inSpan_of_mem_span_list`).

Under `ConditionG M y₀` for any $Q \ge 2$ (including all $Q \ge 3$):
1. Each of the $Q = \ell(Q, 3)$ members of `momentFamily M y₀` lies in `validMoments M y₀` (`momentFamily_valid`), so their span $S$ satisfies $S \le \text{validMoments } M\ y_0$.
2. By `linearlyIndependent_T3_of_ConditionG`, $\operatorname{finrank}_K S = \ell(Q, 3) = Q$.
3. By Claim C06 (`RankBound.finrank_validMoments_le_ell`), $\operatorname{finrank}_K(\text{validMoments } M\ y_0) \le \ell(Q, 3) = Q$.
4. By `Submodule.eq_of_le_of_finrank_le`, $S = \text{validMoments } M\ y_0$ (`span_momentFamily_eq_validMoments_T3`).

Hence:
- $\dim_K M(Q, 3) = Q$ (`finrank_validMoments_T3`),
- `SpansValidMoments M y₀ (momentFamily M y₀)` holds for all $Q \ge 2$ (`spansValidMoments_T3_of_ConditionG`),
- Full `Conjecture1At M y₀` holds at $T = 3$ for all $Q$, $M$, $y_0$ (`conjecture1At_T3`), and
- At `witnessWeights ℝ Q 3`, linear independence, completeness, and $\dim_{\mathbb{R}} M(Q, 3) = Q$ hold unconditionally for all $Q \ge 2$ (`conjecture1At_T3_witness_real`).

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `proofs/CaseT3.lean`](../../proofs/CaseT3.lean) · commit `12163f0`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> private theorem nil_mem_tChoices_T3 (Q : Nat) :
>     ([] : List (Fin 3)) ∈ tChoices Q 3 0 (by omega) := by
>   rw [mem_tChoices]
>   exact ⟨rfl, (fun _ h => by cases h), List.Pairwise.nil, (fun r hr _ => by omega)⟩
> 
> private theorem outside_nil_T3 :
>     outside (T := 3) ([] : List (Fin 3)) = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
>   decide
> 
> private theorem one_mem_outside_tail_T3 :
>     (⟨1, by omega⟩ : Fin 3) ∈ (outside (T := 3) ([] : List (Fin 3))).tail := by
>   rw [outside_nil_T3]
>   simp
> 
> /-- The `q`-th index tuple of `allMomentIndex Q 3`, corresponding to `j = 0`, `t = []`,
>     `s₁ = 0`, `s₂ = 1`, and `q₀ = q`. -/
> 
> def t3Index (Q : Nat) (q : Fin Q) : MomentIndex Q 3 :=
>   mkIndex 0 (by omega) [] (nil_mem_tChoices_T3 Q) ⟨1, by omega⟩ one_mem_outside_tail_T3
>     (fun i => i.elim0) q
> 
> theorem t3Index_s1 (Q : Nat) (q : Fin Q) : (t3Index Q q).s₁ = ⟨0, by omega⟩ := by
>   simp [t3Index, mkIndex, outside_nil_T3]
> 
> theorem t3Index_s2 (Q : Nat) (q : Fin Q) : (t3Index Q q).s₂ = ⟨1, by omega⟩ := rfl
> 
> theorem t3Index_q0 (Q : Nat) (q : Fin Q) : (t3Index Q q).q₀ = q := rfl
> 
> theorem t3Index_j (Q : Nat) (q : Fin Q) : (t3Index Q q).j = 0 := rfl
> 
> private theorem tChoices_T3_zero (Q : Nat) :
>     tChoices Q 3 0 (by omega) = [[]] := by
>   simp [tChoices, chooseLists, periodsFrom]
> 
> /-- At `T = 3`, `allMomentIndex Q 3` consists of exactly the `Q` indices `t3Index Q q`. -/
> 
> theorem allMomentIndex_T3 (Q : Nat) :
>     allMomentIndex Q 3 = (List.finRange Q).map (t3Index Q) := by
>   have h1 : List.finRange (3 - 2) = [⟨0, by omega⟩] := rfl
>   have h2 : tChoices Q 3 0 (by omega) = [[]] := tChoices_T3_zero Q
>   have h3 : (outside (T := 3) ([] : List (Fin 3))).tail = [⟨1, by omega⟩] := by
>     rw [outside_nil_T3]; rfl
>   have h4 : allSeqs Q 0 = [fun i => i.elim0] := rfl
>   unfold allMomentIndex
>   rw [h1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
>   have hp1 : (tChoices Q 3 0 (by omega)).attach =
>       [⟨[], nil_mem_tChoices_T3 Q⟩] := by
>     apply List.ext_getElem
>     · simp [h2]
>     · intro i hi1 hi2
>       simp only [List.length_singleton] at hi2
>       have hi0 : i = 0 := by omega
>       subst hi0
>       apply Subtype.ext
>       simp [h2]
>   rw [hp1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
>   have hp2 : (outside (T := 3) []).tail.attach =
>       [⟨⟨1, by omega⟩, one_mem_outside_tail_T3⟩] := by
>     apply List.ext_getElem
>     · simp [h3]
>     · intro i hi1 hi2
>       simp only [List.length_singleton] at hi2
>       have hi0 : i = 0 := by omega
>       subst hi0
>       apply Subtype.ext
>       simp [h3]
>   rw [hp2, List.flatMap_cons, List.flatMap_nil, List.append_nil,
>       h4, List.flatMap_cons, List.flatMap_nil, List.append_nil]
>   rfl
> 
> /-- At `T = 3`, `momentFamily M y₀` is the list of `Q` functions `paramMoment M y₀ (t3Index Q q)`. -/
> 
> theorem momentFamily_T3 {Q : Nat} (M : MNLWeights K Q 3) (y₀ : Fin Q) :
>     momentFamily M y₀ = (List.finRange Q).map (fun q => paramMoment M y₀ (t3Index Q q)) := by
>   rw [momentFamily, allMomentIndex_T3, List.map_map]
>   rfl
> 
> private theorem filter_rem_T3 :
>     (List.finRange 3).filter (fun x : Fin 3 =>
>       x.val < 3 - 1 ∧ x ∉ ([] : List (Fin 3)) ∧ x ≠ ⟨0, by omega⟩ ∧ x ≠ ⟨1, by omega⟩) = [] := by
>   decide
> 
> theorem t3Index_genOrderList1 {Q : Nat} (q : Fin Q) :
>     genOrderList₁ (t3Index Q q).T_pos (t3Index Q q) =
>       [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by
>   have hs1 : (t3Index Q q).s₁ = ⟨0, by omega⟩ := t3Index_s1 Q q
>   have hs2 : (t3Index Q q).s₂ = ⟨1, by omega⟩ := rfl
>   have ht : (t3Index Q q).t = [] := rfl
>   have hrem : remainingIndices (t3Index Q q) = [] := by
>     unfold remainingIndices
>     rw [hs1, hs2, ht]
>     exact filter_rem_T3
>   unfold genOrderList₁
>   rw [ht, hs1, hs2, hrem]
>   rfl
> 
> theorem t3Index_genOrderList2 {Q : Nat} (q : Fin Q) :
>     genOrderList₂ (t3Index Q q).T_pos (t3Index Q q) =
>       [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩] := by
>   have hs1 : (t3Index Q q).s₁ = ⟨0, by omega⟩ := t3Index_s1 Q q
>   have hs2 : (t3Index Q q).s₂ = ⟨1, by omega⟩ := rfl
>   have ht : (t3Index Q q).t = [] := rfl
>   have hrem : remainingIndices (t3Index Q q) = [] := by
>     unfold remainingIndices
>     rw [hs1, hs2, ht]
>     exact filter_rem_T3
>   unfold genOrderList₂
>   rw [ht, hs1, hs2, hrem]
>   rfl
> 
> theorem t3Index_tau1_toFun {Q : Nat} (q : Fin Q) (t : Fin 3) :
>     (t3Index Q q).tau₁.toFun t = t := by
>   rw [MomentIndex.tau₁_apply]
>   have hlist := t3Index_genOrderList1 q
>   have : ∀ (l : List (Fin 3)) (hl : l = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩])
>       (hlt : t.val < l.length), l[t.val]'hlt = t := by
>     intro l hl hlt
>     subst hl
>     fin_cases t <;> rfl
>   exact this _ hlist _
> 
> theorem t3Index_tau1_invFun {Q : Nat} (q : Fin Q) (t : Fin 3) :
>     (t3Index Q q).tau₁.invFun t = t := by
>   have h := (t3Index Q q).tau₁.left_inv t
>   rwa [t3Index_tau1_toFun] at h
> 
> /-- For `T = 3`, the first cyclic permutation `σ₁` is `succPerm 3` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
> 
> theorem t3Index_cyc1_sigma_toFun {Q : Nat} (q : Fin Q) (t : Fin 3) :
>     (t3Index Q q).cyc₁.σ.toFun t = (succPerm 3).toFun t := by
>   change (t3Index Q q).tau₁.toFun (nextIdx ((t3Index Q q).tau₁.invFun t)) = nextIdx t
>   rw [t3Index_tau1_toFun, t3Index_tau1_invFun]
> 
> private def swap01 : Fin 3 → Fin 3
>   | ⟨0, _⟩ => ⟨1, by omega⟩
>   | ⟨1, _⟩ => ⟨0, by omega⟩
>   | ⟨2, _⟩ => ⟨2, by omega⟩
> 
> theorem t3Index_tau2_toFun {Q : Nat} (q : Fin Q) (t : Fin 3) :
>     (t3Index Q q).tau₂.toFun t = swap01 t := by
>   rw [MomentIndex.tau₂_apply]
>   have hlist := t3Index_genOrderList2 q
>   have : ∀ (l : List (Fin 3)) (hl : l = [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩])
>       (hlt : t.val < l.length), l[t.val]'hlt = swap01 t := by
>     intro l hl hlt
>     subst hl
>     fin_cases t <;> rfl
>   exact this _ hlist _
> 
> theorem t3Index_tau2_invFun {Q : Nat} (q : Fin Q) (t : Fin 3) :
>     (t3Index Q q).tau₂.invFun t = swap01 t := by
>   have hinv : swap01 (swap01 t) = t := by fin_cases t <;> rfl
>   have h := (t3Index Q q).tau₂.left_inv (swap01 t)
>   rw [t3Index_tau2_toFun, hinv] at h
>   exact h
> 
> /-- For `T = 3`, the second cyclic permutation `σ₂` is `predPerm 3` (`0 ↦ 2 ↦ 1 ↦ 0`). -/
> 
> theorem t3Index_cyc2_sigma_toFun {Q : Nat} (q : Fin Q) (t : Fin 3) :
>     (t3Index Q q).cyc₂.σ.toFun t = (predPerm 3).toFun t := by
>   change (t3Index Q q).tau₂.toFun (nextIdx ((t3Index Q q).tau₂.invFun t)) = predIdx t
>   rw [t3Index_tau2_toFun, t3Index_tau2_invFun]
>   fin_cases t <;> rfl
> 
> /-- At `T = 3`, `S^{σ₁}_{y₀}(y) = 1` identically because `σ₁ = succPerm 3` is the true model. -/
> 
> theorem ratioS_t3_cyc1 {Q : Nat} (M : MNLWeights K Q 3) (y₀ : Fin Q) (q : Fin Q)
>     (y : OutcomeSeq Q 3) :
>     ratioS M y₀ (t3Index Q q).cyc₁.σ y = 1 := by
>   unfold ratioS
>   have hcongr : finProd (fun t : Fin 3 =>
>       M.w t (y ((t3Index Q q).cyc₁.σ.toFun (predIdx t))) (prevChoice y₀ y t) /
>       M.w t (y t) (prevChoice y₀ y t)) = finProd (fun _ : Fin 3 => (1 : K)) := by
>     apply finProd_congr
>     intro t
>     rw [t3Index_cyc1_sigma_toFun]
>     change M.w t (y (nextIdx (predIdx t))) (prevChoice y₀ y t) /
>       M.w t (y t) (prevChoice y₀ y t) = 1
>     rw [nextIdx_predIdx]
>     exact div_self (OrderedField.pos_ne_zero _ (M.w_pos t _ _))
>   rw [hcongr]
>   have hfin : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
>   unfold finProd
>   rw [hfin]
>   simp [listProd, OrderedField.one_mul]
> 
> /-- At `T = 3`, `S^{σ₂}_{y₀}(y)` equals `ratioS M y₀ (predPerm 3) y`. -/
> 
> theorem ratioS_t3_cyc2 {Q : Nat} (M : MNLWeights K Q 3) (y₀ : Fin Q) (q : Fin Q)
>     (y : OutcomeSeq Q 3) :
>     ratioS M y₀ (t3Index Q q).cyc₂.σ y = ratioS M y₀ (predPerm 3) y := by
>   unfold ratioS
>   apply finProd_congr
>   intro t
>   rw [t3Index_cyc2_sigma_toFun]
> 
> /-- Explicit formula for the `q`-th `T = 3` moment function:
>     `m_q(y) = 1{y₁ = q} - 1{y₂ = q} * S^{σ₂}_{y₀}(y)`. -/
> 
> theorem paramMoment_t3_eq {Q : Nat} (M : MNLWeights K Q 3) (y₀ : Fin Q) (q : Fin Q)
>     (y : OutcomeSeq Q 3) :
>     paramMoment M y₀ (t3Index Q q) y =
>       ind (y ⟨0, by omega⟩) q - ind (y ⟨1, by omega⟩) q * ratioS M y₀ (predPerm 3) y := by
>   unfold paramMoment
>   have hj0 : finProd (fun l : Fin (t3Index Q q).j =>
>       ind (K := K) (y ((t3Index Q q).t[l.val]'(by rw [(t3Index Q q).ht_len]; exact l.isLt)))
>         ((t3Index Q q).qs l)) = 1 := rfl
>   rw [hj0, OrderedField.one_mul, t3Index_s1, t3Index_s2, t3Index_q0,
>       ratioS_t3_cyc1, mul_one, ratioS_t3_cyc2]
> 
> end T3Family
> 
> /-! ## Section 2: Appendix Proof of T = 3 Linear Independence (Proposition `prop:T3indep`) -/
> 
> section LinearIndepT3
> 
> variable {K : Type} [OrderedField K]
> 
> /-- The appendix test outcome sequence `y_q = (q, q, c)` for `T = 3`. -/
> 
> def testSeqT3 {Q : Nat} (q c : Fin Q) : OutcomeSeq Q 3 :=
>   fun t => if t.val < 2 then q else c
> 
> theorem testSeqT3_0 {Q : Nat} (q c : Fin Q) : testSeqT3 q c ⟨0, by omega⟩ = q := rfl
> 
> theorem testSeqT3_1 {Q : Nat} (q c : Fin Q) : testSeqT3 q c ⟨1, by omega⟩ = q := rfl
> 
> theorem testSeqT3_2 {Q : Nat} (q c : Fin Q) : testSeqT3 q c ⟨2, by omega⟩ = c := rfl
> 
> /-- Explicit evaluation of `S^{σ₂}_{y₀}` on the test sequence `y_q = (q, q, c)`:
>     `S^{σ₂}_{y₀}(q, q, c) = (w_2(c, q) / w_2(q, q)) * (w_3(q, q) / w_3(c, q))`
>     (in 0-based time indices, periods `1` and `2`). -/
> 
> theorem ratioS_predPerm_testSeqT3 {Q : Nat} (M : MNLWeights K Q 3) (y₀ q c : Fin Q) :
>     ratioS M y₀ (predPerm 3) (testSeqT3 q c) =
>       (M.w ⟨1, by omega⟩ c q / M.w ⟨1, by omega⟩ q q) *
>       (M.w ⟨2, by omega⟩ q q / M.w ⟨2, by omega⟩ c q) := by
>   have hfin : (List.finRange 3) = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
>   unfold ratioS finProd
>   rw [hfin]
>   simp only [List.map_cons, List.map_nil, listProd, mul_one]
>   have h0 : (predPerm 3).toFun (predIdx ⟨0, by omega⟩) = ⟨1, by omega⟩ := rfl
>   have h1 : (predPerm 3).toFun (predIdx ⟨1, by omega⟩) = ⟨2, by omega⟩ := rfl
>   have h2 : (predPerm 3).toFun (predIdx ⟨2, by omega⟩) = ⟨0, by omega⟩ := rfl
>   have hp0 : prevChoice y₀ (testSeqT3 q c) ⟨0, by omega⟩ = y₀ := rfl
>   have hp1 : prevChoice y₀ (testSeqT3 q c) ⟨1, by omega⟩ = q := rfl
>   have hp2 : prevChoice y₀ (testSeqT3 q c) ⟨2, by omega⟩ = q := rfl
>   rw [h0, h1, h2, hp0, hp1, hp2, testSeqT3_0, testSeqT3_1, testSeqT3_2,
>       div_self (OrderedField.pos_ne_zero _ (M.w_pos ⟨0, by omega⟩ q y₀)),
>       OrderedField.one_mul]
> 
> /-- The non-degeneracy condition `S^{σ₂}_{y₀}(q, q, c) ≠ 1` is equivalent to the weight-ratio
>     inequality `w_2(c, q) / w_2(q, q) ≠ w_3(c, q) / w_3(q, q)`. -/
> 
> theorem ratioS_predPerm_testSeqT3_ne_one_iff {Q : Nat} (M : MNLWeights K Q 3) (y₀ q c : Fin Q) :
>     ratioS M y₀ (predPerm 3) (testSeqT3 q c) ≠ 1 ↔
>       M.w ⟨1, by omega⟩ c q / M.w ⟨1, by omega⟩ q q ≠
>       M.w ⟨2, by omega⟩ c q / M.w ⟨2, by omega⟩ q q := by
>   rw [ratioS_predPerm_testSeqT3]
>   have hw1q : M.w ⟨1, by omega⟩ q q ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos _ _ _)
>   have hw2q : M.w ⟨2, by omega⟩ q q ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos _ _ _)
>   have hw2c : M.w ⟨2, by omega⟩ c q ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos _ _ _)
>   have hprod_id :
>       (M.w ⟨2, by omega⟩ q q / M.w ⟨2, by omega⟩ c q) *
>       (M.w ⟨2, by omega⟩ c q / M.w ⟨2, by omega⟩ q q) = 1 := by
>     rw [OrderedField.div_mul_div _ _ _ _ hw2c hw2q,
>         OrderedField.mul_comm (M.w ⟨2, by omega⟩ c q) (M.w ⟨2, by omega⟩ q q)]
>     exact div_self (mul_ne_zero hw2q hw2c)
>   have hrat_ne : M.w ⟨2, by omega⟩ c q / M.w ⟨2, by omega⟩ q q ≠ 0 :=
>     OrderedField.pos_ne_zero _ (OrderedField.pos_div _ _ (M.w_pos _ _ _) (M.w_pos _ _ _))
>   constructor
>   · intro hne heq
>     apply hne
>     rw [heq, OrderedField.mul_comm, hprod_id]
>   · intro hne heq
>     apply hne
>     have hmul := congrArg (fun x => x * (M.w ⟨2, by omega⟩ c q / M.w ⟨2, by omega⟩ q q)) heq
>     rw [OrderedField.mul_assoc, hprod_id, mul_one, OrderedField.one_mul] at hmul
>     exact hmul
> 
> /-- Cross-multiplied form of the non-degeneracy condition:
>     `w_2(c, q) * w_3(q, q) ≠ w_2(q, q) * w_3(c, q)` implies `S^{σ₂}_{y₀}(q, q, c) ≠ 1`. -/
> 
> theorem ratioS_predPerm_testSeqT3_ne_one_of_cross_ne {Q : Nat} (M : MNLWeights K Q 3)
>     (y₀ q c : Fin Q)
>     (hcross : M.w ⟨1, by omega⟩ c q * M.w ⟨2, by omega⟩ q q ≠
>               M.w ⟨1, by omega⟩ q q * M.w ⟨2, by omega⟩ c q) :
>     ratioS M y₀ (predPerm 3) (testSeqT3 q c) ≠ 1 := by
>   rw [ratioS_predPerm_testSeqT3_ne_one_iff]
>   intro heq
>   apply hcross
>   have hw1q : M.w ⟨1, by omega⟩ q q ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos _ _ _)
>   have hw2q : M.w ⟨2, by omega⟩ q q ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos _ _ _)
>   have hmul := congrArg (fun x => x * (M.w ⟨1, by omega⟩ q q * M.w ⟨2, by omega⟩ q q)) heq
>   rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ _ hw1q] at hmul
>   rw [OrderedField.mul_comm (M.w ⟨1, by omega⟩ q q) (M.w ⟨2, by omega⟩ q q),
>       ← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ _ hw2q,
>       OrderedField.mul_comm (M.w ⟨2, by omega⟩ c q) (M.w ⟨1, by omega⟩ q q)] at hmul
>   exact hmul
> 
> /-- Diagonal entry of the `Q × Q` evaluation matrix: `m_q(q, q, c) = 1 - S^{σ₂}_{y₀}(q, q, c)`. -/
> 
> theorem paramMoment_t3_testSeqT3_diag {Q : Nat} (M : MNLWeights K Q 3) (y₀ q c : Fin Q) :
>     paramMoment M y₀ (t3Index Q q) (testSeqT3 q c) =
>       1 - ratioS M y₀ (predPerm 3) (testSeqT3 q c) := by
>   rw [paramMoment_t3_eq, testSeqT3_0, testSeqT3_1]
>   simp [ind, OrderedField.one_mul]
> 
> /-- Off-diagonal entries of the `Q × Q` evaluation matrix vanish: for `r ≠ q`, `m_r(q, q, c) = 0`. -/
> 
> theorem paramMoment_t3_testSeqT3_offdiag {Q : Nat} (M : MNLWeights K Q 3) (y₀ r q c : Fin Q)
>     (hne : r ≠ q) :
>     paramMoment M y₀ (t3Index Q r) (testSeqT3 q c) = 0 := by
>   rw [paramMoment_t3_eq, testSeqT3_0, testSeqT3_1]
>   have hne' : q ≠ r := hne.symm
>   simp [ind, hne', zero_mul, sub_self]
> 
> private theorem listSum_zip_diag_pick {α : Type} (cs : List K) (qs : List α)
>     (f : α → K) (i : Nat) (hlen : cs.length = qs.length) (hi : i < cs.length)
>     (hother : ∀ (j : Nat) (hj : j < qs.length), j ≠ i → f (qs[j]'hj) = 0) :
>     listSum ((cs.zip (qs.map f)).map (fun p => p.1 * p.2)) =
>       cs[i]'hi * f (qs[i]'(by omega)) := by
>   induction cs generalizing qs i with
>   | nil => simp at hi
>   | cons c cs ih =>
>     match qs with
>     | [] => simp at hlen
>     | q :: qs' =>
>       simp only [List.map_cons, List.zip_cons_cons, listSum]
>       match i with
>       | 0 =>
>         have hrest : listSum ((cs.zip (qs'.map f)).map (fun p => p.1 * p.2)) = 0 := by
>           have haux : ∀ (bs : List K) (rs : List α), bs.length = rs.length →
>               (∀ r ∈ rs, f r = 0) →
>               listSum ((bs.zip (rs.map f)).map (fun p => p.1 * p.2)) = 0 := by
>             intro bs
>             induction bs with
>             | nil => intro _ _ _; rfl
>             | cons b bs ihb =>
>               intro rs hlr h0
>               match rs with
>               | [] => simp at hlr
>               | r :: rs' =>
>                 simp only [List.map_cons, List.zip_cons_cons, listSum,
>                     h0 r (List.mem_cons_self ..), mul_zero, OrderedField.zero_add]
>                 exact ihb rs' (by simp at hlr; exact hlr)
>                   (fun x hx => h0 x (List.mem_cons_of_mem r hx))
>           apply haux cs qs' (by simp at hlen; exact hlen)
>           intro r hr
>           obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
>           exact hother (j + 1) (by simp; omega) (by omega)
>         rw [hrest, add_zero]
>         rfl
>       | i + 1 =>
>         have h0 := hother 0 (by simp) (by omega)
>         simp only [List.getElem_cons_zero] at h0
>         rw [h0, mul_zero, OrderedField.zero_add]
>         exact ih qs' i (by simp at hlen; exact hlen) (by simp at hi; omega)
>           (fun j hj hne => hother (j + 1) (by simp; omega) (by omega))
> 
> /-- **Appendix Proposition (`prop:T3indep`)**: At `T = 3` and any `Q`, if for every `q : Fin Q`
>     there exists `c : Fin Q` such that `S^{σ₂}_{y₀}(q, q, c) ≠ 1`, then the `Q` moment functions
>     in `momentFamily M y₀` are linearly independent. -/
> 
> theorem linearlyIndependent_T3_of_ratio_ne_one {Q : Nat} (M : MNLWeights K Q 3) (y₀ : Fin Q)
>     (hcond : ∀ q : Fin Q, ∃ c : Fin Q, ratioS M y₀ (predPerm 3) (testSeqT3 q c) ≠ 1) :
>     LinearlyIndependent (momentFamily M y₀) := by
>   intro cs hlen hzero c hc
>   rw [momentFamily_T3] at hlen hzero
>   obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
>   have hiQ : i < Q := by rw [hlen, List.length_map, List.length_finRange] at hi; exact hi
>   let q : Fin Q := ⟨i, hiQ⟩
>   obtain ⟨cq, hcq⟩ := hcond q
>   have hval := hzero (testSeqT3 q cq)
>   have hzip_map : ∀ (as : List K) (qs : List (Fin Q)),
>       ((as.zip (qs.map (fun r => paramMoment M y₀ (t3Index Q r)))).map
>         (fun p => p.1 * p.2 (testSeqT3 q cq))) =
>       ((as.zip (qs.map (fun r => paramMoment M y₀ (t3Index Q r) (testSeqT3 q cq)))).map
>         (fun p => p.1 * p.2)) := by
>     intro as
>     induction as with
>     | nil => intro _; rfl
>     | cons a as iha =>
>       intro qs
>       match qs with
>       | [] => rfl
>       | r :: rs => simp only [List.map_cons, List.zip_cons_cons, iha]
>   rw [hzip_map cs (List.finRange Q)] at hval
>   have hpick := listSum_zip_diag_pick cs (List.finRange Q)
>     (fun r => paramMoment M y₀ (t3Index Q r) (testSeqT3 q cq)) i
>     (by simpa [List.length_map] using hlen) hi (by
>       intro j hj hji
>       have hne : (List.finRange Q)[j]'hj ≠ q := by
>         intro heq
>         have hv := congrArg Fin.val heq
>         simp [q] at hv
>         exact hji hv
>       exact paramMoment_t3_testSeqT3_offdiag M y₀ _ q cq hne)
>   rw [hval] at hpick
>   have hget : (List.finRange Q)[i]'(by simp [hiQ]) = q := by
>     apply Fin.ext; simp [q]
>   rw [hget, paramMoment_t3_testSeqT3_diag] at hpick
>   have hdiag_ne : 1 - ratioS M y₀ (predPerm 3) (testSeqT3 q cq) ≠ 0 := by
>     intro h0
>     exact hcq (sub_eq_zero_iff.1 h0).symm
>   rcases mul_eq_zero_iff.1 hpick.symm with hcs0 | hbad
>   · exact hcs0
>   · exact absurd hbad hdiag_ne
> 
> /-- Equivalent weight-ratio formulation of `prop:T3indep`: if for every `q : Fin Q` there exists
>     `c : Fin Q` with `w_2(c, q) / w_2(q, q) ≠ w_3(c, q) / w_3(q, q)`, then `momentFamily M y₀`
>     is linearly independent. -/
> 
> theorem linearlyIndependent_T3_of_weight_ratios {Q : Nat} (M : MNLWeights K Q 3) (y₀ : Fin Q)
>     (hcond : ∀ q : Fin Q, ∃ c : Fin Q,
>       M.w ⟨1, by omega⟩ c q / M.w ⟨1, by omega⟩ q q ≠
>       M.w ⟨2, by omega⟩ c q / M.w ⟨2, by omega⟩ q q) :
>     LinearlyIndependent (momentFamily M y₀) := by
>   apply linearlyIndependent_T3_of_ratio_ne_one M y₀
>   intro q
>   obtain ⟨c, hc⟩ := hcond q
>   exact ⟨c, (ratioS_predPerm_testSeqT3_ne_one_iff M y₀ q c).2 hc⟩
> 
> /-- Under `ConditionG M y₀` and `Q ≥ 2`, the `T = 3` weight-ratio condition holds for every `q`:
>     since `L_{3,q} ∉ span(L_{2,q})`, `w_3(·, q)` is not proportional to `w_2(·, q)`, so some
>     `c ≠ q` achieves `w_2(c, q) / w_2(q, q) ≠ w_3(c, q) / w_3(q, q)`. -/
> 
> theorem exists_test_choice_of_ConditionG {Q : Nat} (hQ : 2 ≤ Q)
>     (M : MNLWeights K Q 3) (y₀ : Fin Q) (hG : ConditionG M y₀) (q : Fin Q) :
>     ∃ c : Fin Q, c ≠ q ∧
>       M.w ⟨1, by omega⟩ c q / M.w ⟨1, by omega⟩ q q ≠
>       M.w ⟨2, by omega⟩ c q / M.w ⟨2, by omega⟩ q q := by
>   let P : LabelledSet Q 3 := {
>     poles := [(⟨1, by omega⟩, q)]
>     period_ne_zero := by intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; simp
>     sorted := List.pairwise_singleton _ _
>   }
>   have hnotspan : ¬ InSpan (linForm M ⟨2, by omega⟩ q) (P.forms M) :=
>     hG.other P (by simp [P]; omega) ⟨2, by omega⟩ q (by simp) (by simp [P])
>   have hw1q : M.w ⟨1, by omega⟩ q q ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos _ _ _)
>   have hw2q : M.w ⟨2, by omega⟩ q q ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos _ _ _)
>   -- If all ratios were equal, L_{3,q} would be (w_3(q,q) / w_2(q,q)) * L_{2,q} ∈ span(P.forms M)
>   have hex : ∃ c : Fin Q,
>       M.w ⟨1, by omega⟩ c q / M.w ⟨1, by omega⟩ q q ≠
>       M.w ⟨2, by omega⟩ c q / M.w ⟨2, by omega⟩ q q := by
>     apply Classical.byContradiction
>     intro hall
>     apply hnotspan
>     refine ⟨[M.w ⟨2, by omega⟩ q q / M.w ⟨1, by omega⟩ q q], by simp [P, LabelledSet.forms], ?_⟩
>     intro r
>     have hreq : M.w ⟨1, by omega⟩ r q / M.w ⟨1, by omega⟩ q q =
>                 M.w ⟨2, by omega⟩ r q / M.w ⟨2, by omega⟩ q q :=
>       Classical.byContradiction (fun hne => hall ⟨r, hne⟩)
>     simp only [P, LabelledSet.forms, List.map_cons, List.map_nil, List.zip_cons_cons,
>         List.zip_nil_right, listSum, add_zero, linForm]
>     have hmul := congrArg (fun x => x * M.w ⟨2, by omega⟩ q q) hreq
>     rw [OrderedField.div_mul_cancel _ _ hw2q] at hmul
>     rw [← hmul]
>     apply mul_right_cancel hw1q
>     rw [OrderedField.mul_assoc, OrderedField.mul_comm (M.w ⟨2, by omega⟩ q q) (M.w ⟨1, by omega⟩ q q),
>         ← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ _ hw1q,
>         OrderedField.mul_assoc, OrderedField.mul_comm (M.w ⟨1, by omega⟩ r q) (M.w ⟨1, by omega⟩ q q),
>         ← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ _ hw1q,
>         OrderedField.mul_comm (M.w ⟨2, by omega⟩ q q) (M.w ⟨1, by omega⟩ r q)]
>   obtain ⟨c, hc⟩ := hex
>   refine ⟨c, ?_, hc⟩
>   intro hcq
>   subst hcq
>   apply hc
>   rw [div_self hw1q, div_self hw2q]
> 
> /-- **T = 3 linear independence under Condition (G)**: for any `Q ≥ 2` and any model satisfying
>     `ConditionG M y₀`, `momentFamily M y₀` is linearly independent. -/
> 
> theorem linearlyIndependent_T3_of_ConditionG {Q : Nat} (hQ : 2 ≤ Q)
>     (M : MNLWeights K Q 3) (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     LinearlyIndependent (momentFamily M y₀) := by
>   apply linearlyIndependent_T3_of_weight_ratios M y₀
>   intro q
>   obtain ⟨c, _, hc⟩ := exists_test_choice_of_ConditionG hQ M y₀ hG q
>   exact ⟨c, hc⟩
> 
> /-- At the explicit Vandermonde witness `witnessWeights K Q 3`, the `T = 3` non-degeneracy
>     condition `S^{σ₂}_{y₀}(q, q, c) ≠ 1` holds for EVERY pair `c ≠ q`. -/
> 
> theorem witnessWeights_T3_ratio_ne_one {Q : Nat} (y₀ q c : Fin Q) (hne : c ≠ q) :
>     ratioS (witnessWeights K Q 3) y₀ (predPerm 3) (testSeqT3 q c) ≠ 1 := by
>   apply ratioS_predPerm_testSeqT3_ne_one_of_cross_ne
>   -- w_t(r, q) = (2^{(t+1) + 4q})^r = 2^{((t+1) + 4q) * r}
>   have hpow_twoPow : ∀ (a b : Nat), powK (twoPow (K := K) a) b = twoPow (K := K) (a * b) := by
>     intro a b
>     induction b with
>     | zero => rfl
>     | succ b ih =>
>       rw [powK, ih, Nat.mul_succ, Nat.add_comm (a * b) a]
>       exact (powK_add (1 + 1) a (a * b)).symm
>   simp only [witnessWeights, witnessNode, hpow_twoPow]
>   simp only [twoPow]
>   rw [← powK_add (1 + 1), ← powK_add (1 + 1)]
>   apply twoPow_ne_of_ne
>   have hval : c.val ≠ q.val := fun h => hne (Fin.ext h)
>   intro heq
>   -- LHS exponent: (2 + 4q) * c + (3 + 4q) * q
>   -- RHS exponent: (2 + 4q) * q + (3 + 4q) * c
>   have h1 : (1 + 1 + q.val * (3 + 1)) * c.val + (2 + 1 + q.val * (3 + 1)) * q.val =
>       (2 + q.val * 4) * (c.val + q.val) + q.val := by ring
>   have h2 : (1 + 1 + q.val * (3 + 1)) * q.val + (2 + 1 + q.val * (3 + 1)) * c.val =
>       (2 + q.val * 4) * (c.val + q.val) + c.val := by ring
>   rw [h1, h2] at heq
>   omega
> 
> /-- **Unconditional witness for T = 3 linear independence**: for ALL `Q ≥ 2` and all `y₀ : Fin Q`,
>     `momentFamily (witnessWeights K Q 3) y₀` is linearly independent. -/
> 
> theorem linearlyIndependent_T3_witness {Q : Nat} (hQ : 2 ≤ Q) (y₀ : Fin Q) :
>     LinearlyIndependent (momentFamily (witnessWeights K Q 3) y₀) := by
>   apply linearlyIndependent_T3_of_ratio_ne_one
>   intro q
>   -- Pick any c ≠ q (since Q ≥ 2)
>   let c : Fin Q := if h : q.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
>   have hne : c ≠ q := by
>     intro heq
>     have hv := congrArg Fin.val heq
>     by_cases h0 : q.val = 0
>     · simp [c, h0] at hv
>     · simp [c, h0] at hv
>       omega
>   exact ⟨c, witnessWeights_T3_ratio_ne_one y₀ q c hne⟩
> 
> end LinearIndepT3
> 
> /-! ## Section 3: Completeness and Full Conjecture 1 at T = 3 for ALL Q ≥ 2 -/
> 
> section CompletenessT3
> 
> open PanelMNL.RankBound
> 
> variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
> 
> private theorem listSum_zip_ofFn {ι : Type} (ms : List (ι → K)) (c : Fin ms.length → K) (x : ι) :
>     listSum (((List.ofFn c).zip ms).map (fun p => p.1 * p.2 x)) =
>       ∑ i : Fin ms.length, c i * ms[i.val] x := by
>   induction ms with
>   | nil =>
>     simp [listSum]
>   | cons m ms ih =>
>     rw [List.ofFn_succ, List.zip_cons_cons, List.map_cons, listSum]
>     change c 0 * m x + listSum (((List.ofFn (fun i => c i.succ)).zip ms).map (fun p => p.1 * p.2 x)) =
>       ∑ i : Fin (ms.length + 1), c i * (m :: ms)[i.val] x
>     rw [Fin.sum_univ_succ]
>     simp only [List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
>     congr 1
>     exact ih (fun i => c i.succ)
> 
> /-- Bridge from `PanelMNL.LinearlyIndependent` to Mathlib's `_root_.LinearIndependent`. -/
> 
> theorem mathlib_linearIndependent_of_panelMNL {Q T : Nat}
>     {ms : List (OutcomeSeq Q T → K)} (hli : PanelMNL.LinearlyIndependent ms) :
>     _root_.LinearIndependent K (fun i : Fin ms.length => ms[i.val]) := by
>   rw [Fintype.linearIndependent_iff]
>   intro c hc i
>   have hzero : ∀ y : OutcomeSeq Q T,
>       listSum (((List.ofFn c).zip ms).map (fun p => p.1 * p.2 y)) = 0 := by
>     intro y
>     rw [listSum_zip_ofFn]
>     have hy := congrFun hc y
>     rw [Finset.sum_apply] at hy
>     simpa [Pi.smul_apply, smul_eq_mul] using hy
>   have hall := hli (List.ofFn c) (List.length_ofFn ..) hzero
>   have hmem : c i ∈ List.ofFn c := by
>     rw [List.mem_ofFn]
>     exact ⟨i, rfl⟩
>   exact hall (c i) hmem
> 
> /-- Bridge from membership in Mathlib's `Submodule.span` of a list to `PanelMNL.InSpan`. -/
> 
> theorem inSpan_of_mem_span_list {ι : Type} {ms : List (ι → K)} {f : ι → K}
>     (hf : f ∈ Submodule.span K (Set.range fun i : Fin ms.length => ms[i.val])) :
>     InSpan f ms := by
>   rw [← Fintype.range_linearCombination] at hf
>   obtain ⟨c, rfl⟩ := hf
>   refine ⟨List.ofFn c, List.length_ofFn .., fun x => ?_⟩
>   rw [listSum_zip_ofFn, Fintype.linearCombination_apply, Finset.sum_apply]
>   simp [Pi.smul_apply, smul_eq_mul]
> 
> /-- The span of `momentFamily M y₀` equals `validMoments M y₀` at `T = 3` under `ConditionG`. -/
> 
> theorem span_momentFamily_eq_validMoments_T3 {Q : Nat} (hQ : 2 ≤ Q)
>     (M : MNLWeights K Q 3) (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     Submodule.span K (Set.range fun i : Fin (momentFamily M y₀).length => (momentFamily M y₀)[i.val]) =
>       validMoments M y₀ := by
>   let ms := momentFamily M y₀
>   let S := Submodule.span K (Set.range fun i : Fin ms.length => ms[i.val])
>   have hle : S ≤ validMoments M y₀ := by
>     rw [Submodule.span_le]
>     rintro m ⟨i, rfl⟩
>     exact momentFamily_valid M y₀ _ (List.getElem_mem i.isLt)
>   have hli : _root_.LinearIndependent K (fun i : Fin ms.length => ms[i.val]) :=
>     mathlib_linearIndependent_of_panelMNL (linearlyIndependent_T3_of_ConditionG hQ M y₀ hG)
>   have hdimS : Module.finrank K S = ell Q 3 := by
>     rw [finrank_span_eq_card hli, Fintype.card_fin]
>     exact length_momentFamily M y₀
>   have hdimV : Module.finrank K (validMoments M y₀) ≤ ell Q 3 :=
>     finrank_validMoments_le_ell hQ (by omega) M y₀ hG
>   exact Submodule.eq_of_le_of_finrank_le hle (hdimV.trans hdimS.ge)
> 
> /-- **Exact dimension of the valid moment space at `T = 3`**: for all `Q ≥ 2` and any model
>     satisfying `ConditionG M y₀`, `dim M(Q, 3) = Q = ℓ(Q, 3)`. -/
> 
> theorem finrank_validMoments_T3 {Q : Nat} (hQ : 2 ≤ Q)
>     (M : MNLWeights K Q 3) (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     Module.finrank K (validMoments M y₀) = Q := by
>   rw [← span_momentFamily_eq_validMoments_T3 hQ M y₀ hG]
>   have hli := mathlib_linearIndependent_of_panelMNL
>     (linearlyIndependent_T3_of_ConditionG hQ M y₀ hG)
>   rw [finrank_span_eq_card hli, Fintype.card_fin, length_momentFamily, ell_T3]
> 
> /-- **Completeness (spanning) at `T = 3` for ALL `Q ≥ 2`** (including `Q ≥ 3`): under
>     `ConditionG M y₀`, every valid moment function is a linear combination of `momentFamily M y₀`. -/
> 
> theorem spansValidMoments_T3_of_ConditionG {Q : Nat} (hQ : 2 ≤ Q)
>     (M : MNLWeights K Q 3) (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     SpansValidMoments M y₀ (momentFamily M y₀) := by
>   intro m hm
>   have hmem : m ∈ Submodule.span K
>       (Set.range fun i : Fin (momentFamily M y₀).length => (momentFamily M y₀)[i.val]) := by
>     rw [span_momentFamily_eq_validMoments_T3 hQ M y₀ hG]
>     exact hm
>   exact inSpan_of_mem_span_list hmem
> 
> /-- **Full Conjecture 1 at `T = 3`**: for ALL `Q`, ALL positive weights `M : MNLWeights K Q 3`,
>     and ALL initial conditions `y₀ : Fin Q` over any linearly ordered field `K`, `Conjecture1At M y₀`
>     holds (both linear independence and completeness of `momentFamily M y₀` under `ConditionG`). -/
> 
> theorem conjecture1At_T3 {Q : Nat} (M : MNLWeights K Q 3) (y₀ : Fin Q) :
>     Conjecture1At M y₀ := by
>   intro hQ _ hG
>   exact ⟨linearlyIndependent_T3_of_ConditionG hQ M y₀ hG,
>          spansValidMoments_T3_of_ConditionG hQ M y₀ hG⟩
> 
> /-- **Unconditional real witness at `T = 3` for all `Q ≥ 2`**: at `witnessWeights ℝ Q 3`, the
>     `Q` moments in `momentFamily` are linearly independent, span `M(Q, 3)`, and `dim M(Q, 3) = Q`. -/
> 
> theorem conjecture1At_T3_witness_real {Q : Nat} (hQ : 2 ≤ Q) (y₀ : Fin Q) :
>     PanelMNL.LinearlyIndependent (momentFamily (witnessWeights ℝ Q 3) y₀) ∧
>     SpansValidMoments (witnessWeights ℝ Q 3) y₀ (momentFamily (witnessWeights ℝ Q 3) y₀) ∧
>     Module.finrank ℝ (validMoments (witnessWeights ℝ Q 3) y₀) = Q := by
>   have hG := witness_satisfies_ConditionG ℝ Q 3 hQ (by omega) y₀
>   exact ⟨linearlyIndependent_T3_of_ConditionG hQ _ y₀ hG,
>          spansValidMoments_T3_of_ConditionG hQ _ y₀ hG,
>          finrank_validMoments_T3 hQ _ y₀ hG⟩
> 
> end CompletenessT3
> 
> end PanelMNL.CaseT3
> 
> #print axioms PanelMNL.CaseT3.linearlyIndependent_T3_of_ratio_ne_one
> #print axioms PanelMNL.CaseT3.linearlyIndependent_T3_of_weight_ratios
> #print axioms PanelMNL.CaseT3.linearlyIndependent_T3_of_ConditionG
> #print axioms PanelMNL.CaseT3.linearlyIndependent_T3_witness
> #print axioms PanelMNL.CaseT3.finrank_validMoments_T3
> #print axioms PanelMNL.CaseT3.spansValidMoments_T3_of_ConditionG
> #print axioms PanelMNL.CaseT3.conjecture1At_T3
> #print axioms PanelMNL.CaseT3.conjecture1At_T3_witness_real
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

_No Gate 2 review recorded yet._
