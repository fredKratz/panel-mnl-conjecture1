---
id: C06
type: claim
title: 'Rank lower bound: dim W >= sum_k C(T-1,k) Q^k (Q-k), and closed form for l(Q,T)'
track: Completeness
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C01]]'
- '[[C05]]'
lean_file: proofs/RankBound.lean
lean_decls: []
decl_hash: ''
commit: 17603bdc77010349083172bb875f9bd32bfd49f1
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C06: Rank lower bound: dim W >= sum_k C(T-1,k) Q^k (Q-k), and closed form for l(Q,T)

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Let W be the span over y of the likelihoods p(y|y0,.) as functions of the fixed effect. Under (G), dim W >= sum_{k=0}^{Q-1} C(T-1,k) Q^k (Q-k). Moreover l(Q,T) = Q^T - sum_{k=0}^{Q-1} C(T-1,k) Q^k (Q-k) for Q>=2, T>=2. Consequence: dim M(Q,T) <= l(Q,T) under (G). Does not use C03.

## Human-Readable Proof

**Status: formalized at commit `17603bd`; no Gate 2 review yet.** Every part of the Statement has a Lean proof in `proofs/RankBound.lean`, and Condition (G) (`ConditionG M y₀`) is the only mathematical assumption beyond the ranges of $Q$ and $T$. The rank bound **relies on [[C05]]**: it uses `PanelMNL.lemmaA_complement` from `proofs/GeneralPosition.lean`, whose Gate 2 review is under way. If that review changes C05, this claim must be rechecked. Axiom report for `ell_closed_form`, `rank_lower_bound` and `finrank_validMoments_le_ell`: `propext`, `Classical.choice`, `Quot.sound`.

All declarations are in `proofs/RankBound.lean`, namespace `PanelMNL.RankBound`, and use the unchanged definition `PanelMNL.ell`.

Write $r(Q,T) = \sum_{k=0}^{Q-1} \binom{T-1}{k} Q^k (Q-k)$.

**Set-up** (`choose_eq_natChoose`, `ell_eq_sum`). The hand-written binomial and list sum in `PanelMNL.ell` equal Mathlib's `Nat.choose` and a finite sum over $0 \le j \le T-3$.

**Step 1, recursion for $\ell$** (`ell_recursion`). For $Q \ge 2$, $T \ge 3$,
$$\ell(Q,T) = Q\,\ell(Q,T-1) + \sum_{j=0}^{\min(Q-2,\,T-3)} \binom{T-2}{j}(T-2-j)\,Q^{j+1}.$$
For $T=3$ both sides are $Q$. For $T \ge 4$, compare level $i+1$ of $\ell(Q,T)$ with level $i$ of $Q\,\ell(Q,T-1)$; both carry the factor $(T-3-i)Q^{i+2}$. If $i \ge Q-2$ the binomials are equal. If $i < Q-2$ they are $\binom{T-1}{i+1}$ and $\binom{T-2}{i}$, which differ by $\binom{T-2}{i+1}$ (Pascal). That is the term $j=i+1$ of the sum, and level $0$ of $\ell(Q,T)$ is the term $j=0$.

**Step 2, complementary recursion for $r$** (`partial_sum_identity`, `closedSum_recursion`). With $N = T-2$, for every $K$ with $K+1 \le Q$,
$$Q\sum_{k\le K}\binom{N}{k}Q^k(Q-k) = \sum_{k\le K}\binom{N+1}{k}Q^k(Q-k) + \sum_{j<K}\binom{N}{j}(N-j)Q^{j+1} + \binom{N}{K}Q^{K+1}(Q-K-1).$$
This is an induction on $K$ using Pascal and $(K+1)\binom{N}{K+1} = (N-K)\binom{N}{K}$. At $K=Q-1$ the last term vanishes. Terms with $j \ge N$ are zero, so the middle sum is the one in Step 1. Hence $Q\,r(Q,T-1) = r(Q,T) + \sum_j \binom{T-2}{j}(T-2-j)Q^{j+1}$.

**Step 3, closed form** (`ell_add_closedSum`). For $Q \ge 2$, $T \ge 1$,
$$\ell(Q,T) + r(Q,T) = Q^T.$$
Induct on $T$. At $T=1$, $\ell=0$ and $r=Q$. In the step, the sums in Steps 1 and 2 cancel, so $\ell(Q,T)+r(Q,T) = Q\,(\ell(Q,T-1)+r(Q,T-1)) = Q^T$. (From $T=1$ to $T=2$ the sum is zero and $\ell(Q,2)=0$.)

**Subtraction form** (`closedSum_le`, `ell_closed_form`). Since $r(Q,T) \le Q^T$, the natural-number identity $\ell(Q,T) = Q^T - r(Q,T)$ holds without truncation.

### Rank bound (under Condition (G))

Here $K$ is any linearly ordered field in Mathlib's sense, for example $\mathbb R$; the instance `orderedFieldOfMathlib` links it to `PanelMNL.OrderedField`, and `totalOrderedFieldOfMathlib` adds the trichotomy of the sign that C05 needs, on top of the same instance. Write $u_P(\eta) = \prod_{(t,l)\in P} \eta_l / L_{t,l}(\eta)$ (`poleFn`), where a pole at 0-based period $t\ge 1$ is the paper's time $t$. $W$ (`likelihoodSpan`) is the span over $y$ of $\eta \mapsto p(y\mid y_0,\eta)$ on $\eta>0$.

**Input from C05** (`eq_zero_of_poleSum_eq_zero`, which is `PanelMNL.lemmaA_complement` over these fields). Assume (G) and $T\ge1$. Take a finite set $s$ of labelled sets with at most $Q-1$ poles each, and linear forms $N_P$, each of them zero or outside the span of the forms of $P$. If $\sum_{P\in s} u_P N_P/L_1 = 0$ for all $\eta>0$, then every $N_P$ is zero.

**Step 4, functions in $W$** (`poleFn_mul_coord_mem_span`, no hypothesis). For every labelled set $P$ and choice $v$, $u_P\,\eta_v/L_1 \in W$. Take a cyclic $\sigma$ that generates the periods just before the poles of $P$ first, then the other periods, with $T$ last (`exists_cyclic`). As $|P|\le T-1$, there is always a further period; it is $T$ itself when $|P|=T-1$. Give the first $|P|$ generated periods the labels of $P$ and the next one the value $v$, and sum out the rest. The result is a nonzero constant times $u_P\,\eta_v/L_1$ (`prefixProb_logit`). By Lemma 2, $p^\sigma(y) = S^\sigma(y)\,p(y)$ with $S^\sigma$ free of $\eta$, so this marginal is in $W$ (`prefixProb_mem_span`).

**Step 5, counting** (`rank_lower_bound`, needs (G)). For each $P$ with $|P|\le Q-1$ fix a complement $C_P$ of the span of its forms; $\dim C_P \ge Q-|P|$, since $|P|$ forms span at most $|P|$ dimensions. The linear map $(N_P)_P \mapsto \sum_P u_P N_P/L_1$ from $\prod_P C_P$ to $W$ is injective: each $N_P \in C_P$ is zero or outside the span of the forms of $P$, so if the image is zero, the input from C05 gives $N_P=0$ for every $P$. There are $\binom{T-1}{k}Q^k$ labelled sets with $k$ poles (`sum_numLabelled`), hence for $T\ge1$
$$\dim W \ge \sum_{k=0}^{Q-1}\binom{T-1}{k}Q^k(Q-k).$$
Condition (G) is used only through the input from C05.

**Step 6, rank-nullity** (`finrank_validMoments_add_finrank_span`, no hypothesis). $M(Q,T)$ is the kernel of $m\mapsto\sum_y m(y)p(y\mid y_0,\cdot)$, whose range is $W$, so $\dim M(Q,T)+\dim W = Q^T$.

**Conclusion** (`finrank_validMoments_le_ell`, needs (G)). With Step 3, for $Q\ge2$ and $T\ge1$, $\dim M(Q,T)\le\ell(Q,T)$.

**Checks over $\mathbb R$.** Two `example`s in the file state both bounds at $K=\mathbb R$. For every $Q\ge2$, $T\ge1$ and $y_0$, the explicit weights `witnessWeights` of C05 satisfy (G) over $\mathbb R$ (`exists_conditionG_real`), so the assumptions can be met; both bounds then hold at these weights with no assumption left (`bounds_witness_real`).

**Not covered.** The bounds are proved under (G). That (G) holds for generic parameters is not part of this claim.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `proofs/RankBound.lean`](../../proofs/RankBound.lean) · commit `17603bd`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> theorem choose_eq_natChoose (n k : ℕ) : PanelMNL.choose n k = n.choose k := by
>   induction n generalizing k with
>   | zero => cases k <;> simp [PanelMNL.choose]
>   | succ n ih => cases k <;> simp [PanelMNL.choose, Nat.choose_succ_succ, ih]
> 
> /-- `PanelMNL.ell` as a `Finset` sum with Mathlib's binomial coefficients, for `T ≥ 3`. -/
> 
> theorem ell_eq_sum (Q T : ℕ) (hT : 3 ≤ T) :
>     ell Q T = ∑ j ∈ range (T - 2),
>       (T - 1 - (j - (Q - 2))).choose (min (Q - 2) j) * (T - 2 - j) * Q ^ (j + 1) := by
>   have hfold : ∀ (F : ℕ → ℕ) (n : ℕ),
>       ((List.range n).map F).foldl (· + ·) 0 = ∑ j ∈ range n, F j := by
>     intro F n
>     induction n with
>     | zero => simp
>     | succ n ih =>
>       rw [List.range_succ, List.map_append, List.foldl_append, ih, sum_range_succ]
>       rfl
>   rw [ell, if_neg (by omega), hfold]
>   simp only [choose_eq_natChoose]
> 
> /-- **Recursion for `ℓ(Q, T)`**: for `Q ≥ 2` and `T ≥ 3`,
>     `ℓ(Q, T) = Q ℓ(Q, T-1) + ∑_{j ≤ min(Q-2, T-3)} C(T-2, j) (T-2-j) Q^{j+1}`. -/
> 
> theorem ell_recursion (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 3 ≤ T) :
>     ell Q T = Q * ell Q (T - 1) +
>       ∑ j ∈ range (min (Q - 2) (T - 3) + 1),
>         (T - 2).choose j * (T - 2 - j) * Q ^ (j + 1) := by
>   obtain ⟨q, rfl⟩ : ∃ q, Q = q + 2 := ⟨Q - 2, by omega⟩
>   obtain ⟨n, rfl⟩ : ∃ n, T = n + 3 := ⟨T - 3, by omega⟩
>   rcases n with _ | n
>   · simp [ell_T3, ell_T2]
>   rw [ell_eq_sum _ _ hT, ell_eq_sum _ _ (by omega)]
>   simp only [show n + 1 + 3 - 2 = n + 2 by omega, show n + 1 + 3 - 1 = n + 3 by omega,
>     show n + 1 + 3 - 3 = n + 1 by omega, show n + 3 - 2 = n + 1 by omega,
>     show n + 3 - 1 = n + 2 by omega, show q + 2 - 2 = q by omega]
>   -- the correction terms, written over the full range with an indicator
>   have hrange : (range (n + 1)).filter (fun i => i < q) = range (min q (n + 1)) := by
>     ext i; simp only [mem_filter, mem_range]; omega
>   rw [sum_range_succ' _ (n + 1), sum_range_succ' _ (min q (n + 1)), ← hrange, sum_filter,
>     mul_sum, ← add_assoc, ← sum_add_distrib]
>   congr 1
>   · refine sum_congr rfl fun i _ => ?_
>     rw [show n + 2 - (i + 1) = n + 1 - i by omega]
>     by_cases hi : i < q
>     · -- low levels: Pascal's rule
>       rw [if_pos hi, show n + 3 - (i + 1 - q) = n + 2 + 1 by omega,
>         show n + 2 - (i - q) = n + 2 by omega, show min q (i + 1) = i + 1 by omega,
>         show min q i = i by omega, Nat.choose_succ_succ]
>       ring
>     · -- high levels: the binomials agree
>       rw [if_neg hi, show n + 3 - (i + 1 - q) = n + 2 - (i - q) by omega,
>         show min q (i + 1) = q by omega, show min q i = q by omega]
>       ring
>   · simp
> 
> /-- Partial-sum identity behind the closed form. At `K = Q - 1` the last term vanishes. -/
> 
> theorem partial_sum_identity (Q N K : ℕ) (hK : K + 1 ≤ Q) :
>     Q * ∑ k ∈ range (K + 1), N.choose k * Q ^ k * (Q - k) =
>       ∑ k ∈ range (K + 1), (N + 1).choose k * Q ^ k * (Q - k) +
>       ∑ j ∈ range K, N.choose j * (N - j) * Q ^ (j + 1) +
>       N.choose K * Q ^ (K + 1) * (Q - (K + 1)) := by
>   induction K with
>   | zero =>
>     obtain ⟨d, rfl⟩ : ∃ d, Q = d + 1 := ⟨Q - 1, by omega⟩
>     simp
>     ring
>   | succ K ih =>
>     have ih := ih (by omega)
>     rw [sum_range_succ _ (K + 1), mul_add, ih, sum_range_succ _ (K + 1),
>       sum_range_succ (fun j => N.choose j * (N - j) * Q ^ (j + 1)) K,
>       ← Nat.choose_succ_right_eq N K, Nat.choose_succ_succ N K]
>     obtain ⟨d, rfl⟩ : ∃ d, Q = K + 2 + d := ⟨Q - (K + 2), by omega⟩
>     rw [show K + 2 + d - (K + 1) = d + 1 by omega, show K + 2 + d - (K + 1 + 1) = d by omega]
>     ring
> 
> /-- The subtracted sum `r(Q, T) = ∑_{k<Q} C(T-1, k) Q^k (Q-k)` satisfies the recursion
>     complementary to `ell_recursion` (stated with `N = T - 2`). -/
> 
> theorem closedSum_recursion (Q N : ℕ) (hQ : 2 ≤ Q) :
>     Q * ∑ k ∈ range Q, N.choose k * Q ^ k * (Q - k) =
>       ∑ k ∈ range Q, (N + 1).choose k * Q ^ k * (Q - k) +
>       ∑ j ∈ range (min (Q - 2) (N - 1) + 1), N.choose j * (N - j) * Q ^ (j + 1) := by
>   have h := partial_sum_identity Q N (Q - 1) (by omega)
>   rw [show Q - 1 + 1 = Q by omega, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h
>   rw [h]
>   congr 1
>   symm
>   apply sum_subset
>   · intro j; simp only [mem_range]; omega
>   · intro j h1 h2
>     simp only [mem_range] at h1 h2
>     rw [show N - j = 0 by omega]
>     simp
> 
> /-- **Closed form of the counting formula**, stated without subtraction: for `Q ≥ 2`, `T ≥ 1`,
>     `ℓ(Q, T) + ∑_{k=0}^{Q-1} C(T-1, k) Q^k (Q-k) = Q^T`. (In `Q - k` one has `k < Q`, and in
>     `T - 1` one has `T ≥ 1`, so neither subtraction truncates.) -/
> 
> theorem ell_add_closedSum (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 1 ≤ T) :
>     ell Q T + ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) = Q ^ T := by
>   induction T, hT using Nat.le_induction with
>   | base =>
>     obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
>     rw [ell_T1, sum_range_succ']
>     simp
>   | succ T hT ih =>
>     obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by omega⟩
>     have hr := closedSum_recursion Q N hQ
>     have hl : ell Q (N + 1 + 1) = Q * ell Q (N + 1) +
>         ∑ j ∈ range (min (Q - 2) (N - 1) + 1), N.choose j * (N - j) * Q ^ (j + 1) := by
>       rcases N with _ | N
>       · simp [ell_T1, ell_T2]
>       · exact ell_recursion Q (N + 3) hQ (by omega)
>     simp only [Nat.add_sub_cancel] at ih ⊢
>     rw [pow_succ, ← ih, hl, Nat.mul_comm _ Q, Nat.mul_add, hr]
>     ring
> 
> /-- The subtracted sum never exceeds `Q^T`, so the subtraction in `ell_closed_form` is exact. -/
> 
> theorem closedSum_le (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 1 ≤ T) :
>     ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) ≤ Q ^ T :=
>   ell_add_closedSum Q T hQ hT ▸ Nat.le_add_left _ _
> 
> /-- **Closed form, subtraction version**: `ℓ(Q, T) = Q^T - ∑_{k=0}^{Q-1} C(T-1, k) Q^k (Q-k)`. -/
> 
> theorem ell_closed_form (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 1 ≤ T) :
>     ell Q T = Q ^ T - ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) :=
>   Nat.eq_sub_of_add_eq (ell_add_closedSum Q T hQ hT)
> 
> end PanelMNL.RankBound
> 
> #print axioms PanelMNL.RankBound.ell_recursion
> #print axioms PanelMNL.RankBound.ell_add_closedSum
> #print axioms PanelMNL.RankBound.ell_closed_form
> 
> namespace PanelMNL.RankBound
> 
> set_option autoImplicit false
> 
> open Finset
> 
> /-! # Part 2: the rank lower bound under Condition (G) -/
> 
> /-! ## Pole functions -/
> 
> section Poles
> 
> variable {K : Type} [OrderedField K] {Q T : ℕ}
> 
> /-- The pole function `u_P(η) = ∏_{(t,l) ∈ P} η_l / L_{t,l}(η)`. A pole at the 0-based period
>     `t ≥ 1` is the paper's time index `t ∈ {1, ..., T-1}`. -/
> 
> def poleFn (M : MNLWeights K Q T) (P : LabelledSet Q T) (η : Fin Q → K) : K :=
>   listProd (P.poles.map (fun p => η p.2 / evalForm (linForm M p.1 p.2) η))
> 
> end Poles
> 
> /-! ## Linking Mathlib's ordered fields to `PanelMNL.OrderedField` -/
> 
> /-- Every linearly ordered field in Mathlib's sense (in particular `ℝ`) is an
>     `PanelMNL.OrderedField`, with the same operations and the same `<`. (For `ℚ` the instance
>     `PanelMNL.ratOrderedField` takes precedence; hence the low priority.) -/
> instance (priority := 50) orderedFieldOfMathlib (K : Type) [Field K] [LinearOrder K]
>     [IsStrictOrderedRing K] : PanelMNL.OrderedField K where
>   add_assoc := _root_.add_assoc
>   add_comm := _root_.add_comm
>   zero_add := _root_.zero_add
>   add_neg_cancel := _root_.add_neg_cancel
>   sub_eq_add_neg := _root_.sub_eq_add_neg
>   mul_assoc := _root_.mul_assoc
>   mul_comm := _root_.mul_comm
>   one_mul := _root_.one_mul
>   left_distrib := _root_.mul_add
>   zero_ne_one := _root_.zero_ne_one
>   div_mul_cancel := fun a _ h => div_mul_cancel₀ a h
>   mul_div_assoc := _root_.mul_div_assoc
>   div_mul_div := fun a b c d _ _ => div_mul_div_comm a b c d
>   zero_lt_one := _root_.zero_lt_one
>   pos_add := fun _ _ => add_pos
>   pos_mul := fun _ _ => mul_pos
>   pos_div := fun _ _ => div_pos
>   pos_ne_zero := fun _ h => ne_of_gt h
> 
> /-- The same structure with trichotomy of the sign, as `lemmaA_complement` requires. It extends
>     `orderedFieldOfMathlib K` itself. It is not an instance, so instance search still finds only
>     one `PanelMNL.OrderedField K`. -/
> @[reducible] def totalOrderedFieldOfMathlib (K : Type) [Field K] [LinearOrder K]
>     [IsStrictOrderedRing K] : PanelMNL.TotalOrderedField K where
>   toOrderedField := orderedFieldOfMathlib K
>   pos_or_neg := fun a => by
>     rcases lt_trichotomy a 0 with h | h | h
>     · exact Or.inr (Or.inr (_root_.neg_pos.2 h))
>     · exact Or.inl h
>     · exact Or.inr (Or.inl h)
> 
> /-- **Lemma A in complement form (claim C05), over Mathlib's ordered fields.** Under Condition (G),
>     let `s` be a finite set of labelled sets with at most `Q - 1` poles each, and let every `N_P` be
>     zero or outside the span of the forms of `P`. If `∑_{P ∈ s} u_P(η) N_P(η) / L_1(η) = 0` for all
>     positive `η`, then every `N_P` is zero. This is `PanelMNL.lemmaA_complement`. -/
> 
> theorem eq_zero_of_poleSum_eq_zero {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
>     {Q T : ℕ} {M : MNLWeights K Q T} {y₀ : Fin Q} (hG : ConditionG M y₀) (hT : 0 < T)
>     (s : List (LabelledSet Q T)) (hs : s.Nodup) (hlen : ∀ P ∈ s, P.poles.length ≤ Q - 1)
>     (N : LabelledSet Q T → Fin Q → K)
>     (hN : ∀ P ∈ s, N P = (fun _ => 0) ∨ ¬ InSpan (N P) (P.forms M))
>     (hsum : ∀ α : FixedEffect K Q,
>       listSum (s.map (fun P =>
>         poleFn M P α.η * evalForm (N P) α.η / evalForm (linForm M ⟨0, hT⟩ y₀) α.η)) = 0) :
>     ∀ P ∈ s, N P = (fun _ => 0) :=
>   @lemmaA_complement K (totalOrderedFieldOfMathlib K) Q T
>     (Nat.lt_of_le_of_lt (Nat.zero_le _) y₀.isLt) hT M y₀ hG s hs hlen N hN hsum
> 
> section Bridge
> 
> variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q T : ℕ}
> 
> theorem listSum_eq (l : List K) : listSum l = l.sum := by
>   induction l with
>   | nil => rfl
>   | cons x xs ih => rw [List.sum_cons, ← ih]; rfl
> 
> theorem listProd_eq (l : List K) : listProd l = l.prod := by
>   induction l with
>   | nil => rfl
>   | cons x xs ih => rw [List.prod_cons, ← ih]; rfl
> 
> theorem evalForm_eq (c v : Fin Q → K) : evalForm c v = ∑ r, c r * v r := by
>   unfold evalForm finSum
>   rw [listSum_eq, ← List.ofFn_eq_map, List.sum_ofFn]
> 
> theorem seqSum_eq (f : OutcomeSeq Q T → K) : seqSum f = ∑ y, f y := by
>   classical
>   unfold seqSum
>   rw [listSum_eq, ← List.sum_toFinset _ (nodup_allSeqs Q T)]
>   exact sum_congr (by ext y; simp [mem_allSeqs]) fun _ _ => rfl
> 
> /-- `PanelMNL.InSpan` implies membership in Mathlib's `Submodule.span`. -/
> 
> theorem mem_span_of_inSpan {ι : Type} {f : ι → K} {fs : List (ι → K)} (h : InSpan f fs) :
>     f ∈ Submodule.span K {g | g ∈ fs} := by
>   obtain ⟨cs, hlen, hf⟩ := h
>   have : f = ((cs.zip fs).map (fun p => p.1 • p.2)).sum := by
>     funext i
>     rw [hf i, listSum_eq]
>     clear hf hlen
>     induction cs.zip fs with
>     | nil => rfl
>     | cons x xs ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ← ih]; rfl
>   rw [this]
>   refine list_sum_mem fun g hg => ?_
>   obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
>   exact Submodule.smul_mem _ _ (Submodule.subset_span (List.of_mem_zip hp).2)
> 
> end Bridge
> 
> /-! ## The pole functions lie in the span `W` of the likelihoods -/
> 
> section Span
> 
> variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q T : ℕ}
> 
> /-- `W`: the span over outcome sequences `y` of the likelihoods `η ↦ p(y | y₀, η)`, as functions on
>     the positive fixed effects. -/
> 
> def likelihoodSpan (M : MNLWeights K Q T) (y₀ : Fin Q) : Submodule K (FixedEffect K Q → K) :=
>   Submodule.span K (Set.range fun (y : OutcomeSeq Q T) (α : FixedEffect K Q) => jointProb M y₀ α y)
> 
> /-- The marginal of `p^σ`, for cyclic `σ`, over the first `k + 1` generated periods lies in `W`. -/
> 
> theorem prefixProb_mem_span (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (c : CyclicPerm T hT) (m : ℕ) (hm : m ≤ T) (qs : Fin m → Fin Q) :
>     (fun α : FixedEffect K Q =>
>       prefixProb m (fun t => stepProb M α (chainPeriod hT c t)) y₀ qs) ∈ likelihoodSpan M y₀ := by
>   have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) y₀.isLt
>   have h : (fun α : FixedEffect K Q =>
>       prefixProb m (fun t => stepProb M α (chainPeriod hT c t)) y₀ qs) =
>       ∑ y : OutcomeSeq Q T, (prefixInd m qs (fun i => y (c.τ.toFun i)) * ratioS M y₀ c.σ y) •
>         (fun α : FixedEffect K Q => jointProb M y₀ α y) := by
>     funext α
>     rw [← seqSum_prefixInd_markovProd m hm _
>       (fun t r => stepProb_sum_one hQ M α (chainPeriod hT c t) r) y₀ qs]
>     rw [Finset.sum_apply]
>     simp only [Pi.smul_apply, smul_eq_mul]
>     rw [← seqSum_eq, ← seqSum_reindex c.τ (fun y =>
>       prefixInd m qs (fun i => y (c.τ.toFun i)) * ratioS M y₀ c.σ y * jointProb M y₀ α y)]
>     apply seqSum_congr
>     intro y
>     have h2 : ∀ z : OutcomeSeq Q T,
>         prefixInd m qs (fun i => z (c.τ.toFun i)) * ratioS M y₀ c.σ z * jointProb M y₀ α z =
>         prefixInd m qs (fun i => z (c.τ.toFun i)) *
>           markovProd (fun t => stepProb M α (chainPeriod hT c t)) y₀
>             (fun i => z (c.τ.toFun i)) := by
>       intro z
>       rw [_root_.mul_assoc, ← finProd_eq_markovProd]
>       congr 1
>       exact (lemma_SnoAlpha hQ M y₀ c.σ α z).symm.trans (transformedProb_markov hT M y₀ c α z)
>     refine Eq.trans ?_ (h2 fun i => y (c.τ.invFun i)).symm
>     simp only [c.τ.left_inv]
>   rw [h]
>   exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
> 
> /-- A prefix probability of a chain with logit steps `w_t(a, b) η_a / D_t(b)`, written as a nonzero
>     constant (free of `η` and `D`) times the product of the pole factors, the last `η` and `1/D_0`. -/
> 
> theorem prefixProb_logit (k : ℕ) : ∀ {T : ℕ} (hk : k < T) (w : Fin T → Fin Q → Fin Q → K)
>     (_ : ∀ t a b, 0 < w t a b) (y₀ : Fin Q) (qs : Fin k → Fin Q) (q : Fin Q),
>     ∃ C : K, C ≠ 0 ∧ ∀ (η : Fin Q → K) (D : Fin T → Fin Q → K),
>       prefixProb (k + 1) (fun t a b => w t a b * η a / D t b) y₀ (snocChoice qs q) =
>         C * ((∏ i : Fin k, η (qs i) / D ⟨i.val + 1, by omega⟩ (qs i)) * η q /
>           D ⟨0, by omega⟩ y₀) := by
>   induction k with
>   | zero =>
>     intro T hk w hw y₀ qs q
>     obtain ⟨T, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
>     refine ⟨w ⟨0, by omega⟩ q y₀, ne_of_gt (hw _ _ _), fun η D => ?_⟩
>     have : prefixProb (0 + 1) (fun t a b => w t a b * η a / D t b) y₀ (snocChoice qs q) =
>       w ⟨0, by omega⟩ q y₀ * η q / D ⟨0, by omega⟩ y₀ * 1 := by
>         simp only [prefixProb]; rfl
>     rw [this]
>     simp only [Finset.univ_eq_empty, Finset.prod_empty]
>     ring
>   | succ k ih =>
>     intro T hk w hw y₀ qs q
>     obtain ⟨T, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
>     obtain ⟨C, hC, h⟩ := ih (T := T) (by omega) (fun i => w ⟨i.val + 1, by omega⟩)
>       (fun _ _ _ => hw _ _ _) (qs ⟨0, by omega⟩) (fun i => qs ⟨i.val + 1, by omega⟩) q
>     refine ⟨w ⟨0, by omega⟩ (qs ⟨0, by omega⟩) y₀ * C,
>       _root_.mul_ne_zero (ne_of_gt (hw _ _ _)) hC, fun η D => ?_⟩
>     have hrest : (fun i : Fin (k + 1) => snocChoice qs q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
>         snocChoice (fun i : Fin k => qs ⟨i.val + 1, by omega⟩) q := by
>       funext i
>       by_cases hi : i.val < k <;> simp [snocChoice, hi]
>     have h0 : snocChoice qs q ⟨0, Nat.zero_lt_succ _⟩ = qs ⟨0, by omega⟩ := by simp [snocChoice]
>     have hstep : prefixProb (k + 1 + 1) (fun t a b => w t a b * η a / D t b) y₀ (snocChoice qs q) =
>         w ⟨0, by omega⟩ (qs ⟨0, by omega⟩) y₀ * η (qs ⟨0, by omega⟩) / D ⟨0, by omega⟩ y₀ *
>         prefixProb (k + 1) (fun (t : Fin T) a b => w ⟨t.val + 1, by omega⟩ a b * η a /
>           D ⟨t.val + 1, by omega⟩ b) (qs ⟨0, by omega⟩)
>           (snocChoice (fun i : Fin k => qs ⟨i.val + 1, by omega⟩) q) := by
>       rw [prefixProb, hrest, h0]
>     rw [hstep, h η (fun t => D ⟨t.val + 1, by omega⟩), Fin.prod_univ_succ]
>     simp only [Fin.val_succ, Fin.val_zero]
>     have e1 : (0 : Fin (k + 1)) = ⟨0, by omega⟩ := rfl
>     have e2 : ∀ i : Fin k, i.succ = ⟨i.val + 1, by omega⟩ := fun i => rfl
>     simp only [e1, e2, Nat.zero_add]
>     ring
> 
> /-- A cyclic permutation that generates the periods just before the poles of `P` first. -/
> 
> theorem exists_cyclic (hT : 0 < T) (P : LabelledSet Q T) :
>     P.poles.length < T ∧ ∃ c : CyclicPerm T hT, ∀ (i : ℕ) (hi : i < P.poles.length)
>       (hi' : i + 1 < T), chainPeriod hT c ⟨i + 1, hi'⟩ = (P.poles[i]).1 := by
>   let pre : List (Fin T) := P.poles.map (fun p => predIdx p.1)
>   have hpred : ∀ p ∈ P.poles, (predIdx p.1).val + 1 = p.1.val := by
>     intro p hp
>     have := P.period_ne_zero p hp
>     simp only [predIdx, this, dite_false]; omega
>   have hpre_lt : ∀ x ∈ pre, x.val < T - 1 := by
>     intro x hx
>     obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
>     have := hpred p hp
>     have := p.1.isLt
>     omega
>   have hpre_nd : pre.Nodup := by
>     refine List.pairwise_map.2 (P.sorted.imp_of_mem fun {p p'} hp hp' hlt h => ?_)
>     have h1 := hpred p hp
>     have h2 := hpred p' hp'
>     rw [h] at h1
>     omega
>   let rest := (List.finRange T).filter (fun x => x.val < T - 1 ∧ x ∉ pre)
>   let l := pre ++ rest ++ [lastIdx hT]
>   have hnd : l.Nodup := by
>     simp only [l, List.nodup_append, List.nodup_cons, List.mem_append, List.mem_singleton]
>     refine ⟨⟨hpre_nd, (List.nodup_finRange T).filter _, ?_⟩, by simp, ?_⟩
>     · rintro a ha b hb rfl
>       simp [rest] at hb
>       exact hb.2 ha
>     · rintro a (ha | ha) b rfl rfl
>       · have := hpre_lt _ ha
>         simp [lastIdx] at this
>       · simp [rest, lastIdx] at ha
>   have hmem : ∀ x, x ∈ l := by
>     intro x
>     simp only [l, List.mem_append, List.mem_singleton, rest, List.mem_filter, List.mem_finRange,
>       true_and, decide_eq_true_eq]
>     by_cases hx : x.val < T - 1
>     · by_cases hp : x ∈ pre
>       · exact Or.inl (Or.inl hp)
>       · exact Or.inl (Or.inr ⟨hx, hp⟩)
>     · right; apply Fin.ext; simp only [lastIdx]; omega
>   have hlen : l.length = T := MomentIndex.length_eq_of_nodup_mem hnd hmem
>   have hk : P.poles.length < T := by
>     have : l.length = P.poles.length + rest.length + 1 := by simp [l, pre]; omega
>     omega
>   refine ⟨hk, CyclicPerm.ofGenOrder hT (permOfList l hnd hmem) ?_, ?_⟩
>   · rw [permOfList_apply _ _ _ _ (by rw [hlen]; exact (lastIdx hT).isLt)]
>     exact getElem_append_last _ _ _ _ (by
>       change T - 1 + 1 = l.length; omega)
>   · intro i hi hi'
>     have h1 : (permOfList l hnd hmem).toFun ⟨i, by omega⟩ = predIdx (P.poles[i]).1 := by
>       rw [permOfList_apply _ _ _ _ (by rw [hlen]; change i < T; omega)]
>       simp only [l, List.append_assoc]
>       rw [List.getElem_append_left (by simpa [pre] using hi)]
>       simp [pre]
>     simp only [chainPeriod, CyclicPerm.ofGenOrder, Nat.add_sub_cancel]
>     rw [dif_neg (by omega), h1, nextIdx_predIdx]
> 
> /-- **The marginals of the transformed model**: for every labelled set `P` and choice `v`, the
>     function `u_P(η) η_v / L_1(η)` lies in the span `W` of the likelihoods. (Any `P` has at most
>     `T - 1` poles; no bound by `Q - 1` and no genericity is needed.) -/
> 
> theorem poleFn_mul_coord_mem_span (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (P : LabelledSet Q T) (v : Fin Q) :
>     (fun α : FixedEffect K Q =>
>       poleFn M P α.η * α.η v / evalForm (linForm M ⟨0, hT⟩ y₀) α.η) ∈ likelihoodSpan M y₀ := by
>   obtain ⟨hk, c, hc⟩ := exists_cyclic hT P
>   let qs : Fin P.poles.length → Fin Q := fun i => (P.poles[i.val]).2
>   obtain ⟨C, hC, h⟩ := prefixProb_logit (K := K) P.poles.length hk
>     (fun t a b => M.w (chainPeriod hT c t) a b) (fun _ _ _ => M.w_pos _ _ _) y₀ qs v
>   have hmem := Submodule.smul_mem _ C⁻¹
>     (prefixProb_mem_span hT M y₀ c (P.poles.length + 1) hk (snocChoice qs v))
>   convert hmem using 1
>   funext α
>   have h' := h α.η (fun t b => evalForm (linForm M (chainPeriod hT c t) b) α.η)
>   have hstep : (fun t => stepProb M α (chainPeriod hT c t)) = fun t a b =>
>       M.w (chainPeriod hT c t) a b * α.η a / evalForm (linForm M (chainPeriod hT c t) b) α.η := rfl
>   simp only [Pi.smul_apply, smul_eq_mul]
>   rw [hstep, h', inv_mul_cancel_left₀ hC]
>   have h0 : chainPeriod hT c ⟨0, by omega⟩ = ⟨0, hT⟩ := by simp [chainPeriod]
>   rw [h0]
>   have hprod : poleFn M P α.η = ∏ i : Fin P.poles.length, α.η (qs i) /
>       evalForm (linForm M (chainPeriod hT c ⟨i.val + 1, by omega⟩) (qs i)) α.η := by
>     unfold poleFn
>     rw [listProd_eq, ← Fin.prod_univ_fun_getElem]
>     refine Finset.prod_congr rfl fun i _ => ?_
>     rw [hc i.val i.isLt (by omega)]
>   rw [hprod]
> 
> end Span
> 
> /-! ## Counting labelled sets -/
> 
> section Count
> 
> variable {Q : ℕ}
> 
> /-- Number of labelled times of a partial labelling. -/
> 
> def numLabelled : {n : ℕ} → (Fin n → Option (Fin Q)) → ℕ := fun g =>
>   ((List.finRange _).filterMap g).length
> 
> theorem numLabelled_cons {n : ℕ} (a : Option (Fin Q)) (g : Fin n → Option (Fin Q)) :
>     numLabelled (Fin.cons a g : Fin (n + 1) → Option (Fin Q)) = numLabelled g + if a.isSome then 1 else 0 := by
>   unfold numLabelled
>   rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
>   cases a <;> simp
> 
> /-- There are `C(n, k) Q^k` partial labellings of `n` times with `k` labelled times. -/
> 
> theorem sum_numLabelled (n : ℕ) (F : ℕ → ℕ) :
>     ∑ g : Fin n → Option (Fin Q), F (numLabelled g) = ∑ k ∈ range (n + 1), n.choose k * Q ^ k * F k := by
>   induction n generalizing F with
>   | zero => simp [numLabelled]
>   | succ n ih =>
>     rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Option (Fin Q)).sum_comp, Fintype.sum_prod_type,
>       Fintype.sum_option]
>     have hcons : ∀ (a : Option (Fin Q)) (g : Fin n → Option (Fin Q)),
>         numLabelled ((Fin.consEquiv fun _ : Fin (n + 1) => Option (Fin Q)) (a, g)) =
>           numLabelled g + if a.isSome then 1 else 0 := numLabelled_cons
>     simp only [hcons]
>     simp only [Option.isSome_none, Option.isSome_some, if_true, Bool.false_eq_true, if_false,
>       Nat.add_zero]
>     rw [ih F, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ih (fun k => F (k + 1)),
>       sum_range_succ' _ (n + 1)]
>     simp only [Nat.choose_succ_succ, Nat.add_mul, sum_add_distrib]
>     have h1 := sum_range_succ' (fun k => n.choose k * Q ^ k * F k) (n + 1)
>     rw [sum_range_succ, Nat.choose_succ_self] at h1
>     simp only [Nat.zero_mul, Nat.add_zero] at h1
>     rw [h1, mul_sum]
>     have h2 : ∀ k, Q * (n.choose k * Q ^ k * F (k + 1)) = n.choose k * Q ^ (k + 1) * F (k + 1) :=
>       fun k => by ring
>     simp only [h2, Nat.choose_zero_right]
>     ring
> 
> /-- The labelled set of a partial labelling `g` of the times `1, ..., n` (in `Fin (n+1)`). -/
> 
> def toLabelledSet {n : ℕ} (g : Fin n → Option (Fin Q)) : LabelledSet Q (n + 1) where
>   poles := (List.finRange n).filterMap fun i => (g i).map fun l => (i.succ, l)
>   period_ne_zero := by
>     intro p hp
>     simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp
>     obtain ⟨i, _, l, _, rfl⟩ := hp
>     simp
>   sorted := by
>     rw [List.pairwise_filterMap]
>     refine (List.pairwise_lt_finRange n).imp ?_
>     intro i j hij b hb b' hb'
>     simp only [Option.map_eq_some_iff] at hb hb'
>     obtain ⟨l, _, rfl⟩ := hb
>     obtain ⟨l', _, rfl⟩ := hb'
>     simpa using hij
> 
> theorem length_toLabelledSet {n : ℕ} (g : Fin n → Option (Fin Q)) :
>     (toLabelledSet g).poles.length = numLabelled g := by
>   unfold toLabelledSet numLabelled
>   simp only [List.length_filterMap_eq_countP, Option.isSome_map]
> 
> theorem toLabelledSet_injective {n : ℕ} :
>     Function.Injective (toLabelledSet (Q := Q) (n := n)) := by
>   have hmem : ∀ (g : Fin n → Option (Fin Q)) i l,
>       (i.succ, l) ∈ (toLabelledSet g).poles ↔ g i = some l := by
>     intro g i l
>     simp [toLabelledSet]
>   intro g g' h
>   funext i
>   apply Option.ext
>   intro l
>   rw [← hmem, ← hmem, h]
> 
> end Count
> 
> /-! ## The rank bound -/
> 
> section Rank
> 
> variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q T : ℕ}
> 
> instance (M : MNLWeights K Q T) (y₀ : Fin Q) : FiniteDimensional K (likelihoodSpan M y₀) :=
>   FiniteDimensional.span_of_finite K (Set.finite_range _)
> 
> /-- The span of the forms of a labelled set. -/
> 
> def formSpan (M : MNLWeights K Q T) (P : LabelledSet Q T) : Submodule K (Fin Q → K) :=
>   Submodule.span K {g | g ∈ P.forms M}
> 
> /-- A fixed complement of the span of the forms of `P`. -/
> noncomputable def formCompl (M : MNLWeights K Q T) (P : LabelledSet Q T) :
>     Submodule K (Fin Q → K) := (formSpan M P).exists_isCompl.choose
> 
> theorem isCompl_formCompl (M : MNLWeights K Q T) (P : LabelledSet Q T) :
>     IsCompl (formSpan M P) (formCompl M P) := (formSpan M P).exists_isCompl.choose_spec
> 
> theorem le_finrank_formCompl (M : MNLWeights K Q T) (P : LabelledSet Q T) :
>     Q - P.poles.length ≤ Module.finrank K (formCompl M P) := by
>   classical
>   have h1 := Submodule.finrank_add_eq_of_isCompl (isCompl_formCompl M P)
>   rw [Module.finrank_fin_fun] at h1
>   have h2 : Module.finrank K (formSpan M P) ≤ P.poles.length := by
>     have hset : {g | g ∈ P.forms M} = ((P.forms M).toFinset : Set (Fin Q → K)) := by
>       ext g; simp
>     unfold formSpan
>     rw [hset]
>     refine (finrank_span_finset_le_card _).trans ((List.toFinset_card_le _).trans ?_)
>     simp [LabelledSet.forms]
>   omega
> 
> /-- The linear map `N ↦ u_P N / L_1` from linear forms to functions of the fixed effect. -/
> 
> def poleMap (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q) (P : LabelledSet Q T) :
>     (Fin Q → K) →ₗ[K] (FixedEffect K Q → K) where
>   toFun N := fun α => poleFn M P α.η * evalForm N α.η / evalForm (linForm M ⟨0, hT⟩ y₀) α.η
>   map_add' N N' := by
>     funext α
>     simp only [evalForm_eq N, evalForm_eq N', evalForm_eq (N + N'), Pi.add_apply, _root_.add_mul,
>       sum_add_distrib]
>     ring
>   map_smul' a N := by
>     funext α
>     simp only [evalForm_eq N, evalForm_eq (a • N), Pi.smul_apply, smul_eq_mul, _root_.mul_assoc,
>       ← mul_sum, RingHom.id_apply]
>     ring
> 
> theorem poleMap_mem_span (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q) (P : LabelledSet Q T)
>     (N : Fin Q → K) : poleMap hT M y₀ P N ∈ likelihoodSpan M y₀ := by
>   have : poleMap hT M y₀ P N = ∑ v, N v • (fun α : FixedEffect K Q =>
>       poleFn M P α.η * α.η v / evalForm (linForm M ⟨0, hT⟩ y₀) α.η) := by
>     funext α
>     rw [Finset.sum_apply]
>     simp only [poleMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
>     rw [evalForm_eq N, mul_sum, sum_div]
>     exact sum_congr rfl fun v _ => by ring
>   rw [this]
>   exact Submodule.sum_mem _ fun v _ =>
>     Submodule.smul_mem _ _ (poleFn_mul_coord_mem_span hT M y₀ P v)
> 
> /-- **Rank lower bound (claim C06)**: under Condition (G) and for `T ≥ 1`,
>     `dim W ≥ ∑_{k=0}^{Q-1} C(T-1, k) Q^k (Q-k)`. Condition (G) enters only through Lemma A
>     (`eq_zero_of_poleSum_eq_zero`). -/
> 
> theorem rank_lower_bound (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (hG : ConditionG M y₀) :
>     ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) ≤
>       Module.finrank K (likelihoodSpan M y₀) := by
>   classical
>   obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
>   have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) y₀.isLt
>   let I := {g : Fin n → Option (Fin Q) // numLabelled g < Q}
>   let e : I → LabelledSet Q (n + 1) := fun g => toLabelledSet g.1
>   have he : Function.Injective e := toLabelledSet_injective.comp Subtype.val_injective
>   let Φ : ((g : I) → formCompl M (e g)) →ₗ[K] likelihoodSpan M y₀ :=
>     LinearMap.codRestrict _
>       (∑ g : I, (poleMap hT M y₀ (e g)).comp ((formCompl M (e g)).subtype.comp (LinearMap.proj g)))
>       (fun N => by
>         rw [LinearMap.sum_apply]
>         exact Submodule.sum_mem _ fun g _ => poleMap_mem_span hT M y₀ _ _)
>   have hinj : Function.Injective Φ := by
>     rw [injective_iff_map_eq_zero]
>     intro N hN
>     -- extend `N` to all labelled sets
>     let N' : LabelledSet Q (n + 1) → Fin Q → K := fun P =>
>       if h : ∃ g : I, e g = P then (N h.choose : Fin Q → K) else 0
>     have hN' : ∀ g : I, N' (e g) = (N g : Fin Q → K) := by
>       intro g
>       have h : ∃ g' : I, e g' = e g := ⟨g, rfl⟩
>       have hg : h.choose = g := he h.choose_spec
>       simp only [N', dif_pos h]
>       rw [hg]
>     let s : List (LabelledSet Q (n + 1)) := (univ : Finset I).toList.map e
>     have hzero := eq_zero_of_poleSum_eq_zero hG hT s ((Finset.nodup_toList _).map he) (by
>         intro P hP
>         obtain ⟨g, _, rfl⟩ := List.mem_map.1 hP
>         have h1 := length_toLabelledSet g.1
>         have h2 := g.2
>         change (toLabelledSet g.1).poles.length ≤ Q - 1
>         omega) N' (by
>         intro P hP
>         obtain ⟨g, _, rfl⟩ := List.mem_map.1 hP
>         rw [hN']
>         by_cases hz : (N g : Fin Q → K) = 0
>         · exact Or.inl hz
>         · right
>           intro hsp
>           exact hz (Submodule.disjoint_def.1 (isCompl_formCompl M (e g)).disjoint _
>             (mem_span_of_inSpan hsp) (N g).2)) (by
>         intro α
>         have h1 := congrFun (congrArg Subtype.val hN) α
>         rw [listSum_eq, List.map_map, Finset.sum_map_toList]
>         simp only [Φ, LinearMap.codRestrict_apply, LinearMap.sum_apply, Finset.sum_apply] at h1
>         refine Eq.trans (sum_congr rfl fun g _ => ?_) h1
>         simp only [Function.comp_apply, hN']
>         rfl)
>     funext g
>     apply Subtype.ext
>     rw [← hN']
>     exact hzero (e g) (List.mem_map.2 ⟨g, by simp, rfl⟩)
>   have hle := LinearMap.finrank_le_finrank_of_injective hinj
>   rw [Module.finrank_pi_fintype] at hle
>   refine le_trans ?_ hle
>   have hcount : ∑ k ∈ range Q, (n + 1 - 1).choose k * Q ^ k * (Q - k) =
>       ∑ g : I, (Q - numLabelled g.1) := by
>     have h1 : ∑ g : I, (Q - numLabelled g.1) = ∑ g : Fin n → Option (Fin Q), (Q - numLabelled g) := by
>       rw [← Finset.sum_subtype (univ.filter fun g : Fin n → Option (Fin Q) => numLabelled g < Q)
>         (by simp) (fun g => Q - numLabelled g)]
>       refine Finset.sum_filter_of_ne fun g _ h => ?_
>       omega
>     rw [h1, sum_numLabelled n (fun k => Q - k), Nat.add_sub_cancel]
>     trans ∑ k ∈ range (max Q (n + 1)), n.choose k * Q ^ k * (Q - k)
>     · refine sum_subset (range_subset_range.2 (le_max_left _ _)) fun k _ hk => ?_
>       rw [mem_range, not_lt] at hk
>       rw [Nat.sub_eq_zero_of_le hk, Nat.mul_zero]
>     · symm
>       refine sum_subset (range_subset_range.2 (le_max_right _ _)) fun k _ hk => ?_
>       rw [mem_range, not_lt] at hk
>       rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul, Nat.zero_mul]
>   rw [hcount]
>   refine sum_le_sum fun g _ => ?_
>   have := le_finrank_formCompl M (e g)
>   rwa [length_toLabelledSet] at this
> 
> /-! ## The bound on the space of valid moments -/
> 
> /-- The moment map `m ↦ (η ↦ ∑_y m(y) p(y | y₀, η))`. -/
> noncomputable def momentMap (M : MNLWeights K Q T) (y₀ : Fin Q) :
>     (OutcomeSeq Q T → K) →ₗ[K] (FixedEffect K Q → K) :=
>   Fintype.linearCombination K
>     (fun (y : OutcomeSeq Q T) (α : FixedEffect K Q) => jointProb M y₀ α y)
> 
> /-- The space `M(Q, T)` of valid moment functions, as a subspace of `K^(Q^T)`. -/
> 
> def validMoments (M : MNLWeights K Q T) (y₀ : Fin Q) : Submodule K (OutcomeSeq Q T → K) where
>   carrier := {m | IsValidMoment M y₀ m}
>   zero_mem' := validMoment_zero M y₀
>   add_mem' := fun h₁ h₂ => validMoment_add M y₀ h₁ h₂
>   smul_mem' := fun c _ h => validMoment_smul M y₀ c h
> 
> theorem mem_validMoments (M : MNLWeights K Q T) (y₀ : Fin Q) (m : OutcomeSeq Q T → K) :
>     m ∈ validMoments M y₀ ↔ IsValidMoment M y₀ m := Iff.rfl
> 
> theorem ker_momentMap (M : MNLWeights K Q T) (y₀ : Fin Q) :
>     LinearMap.ker (momentMap M y₀) = validMoments M y₀ := by
>   ext m
>   rw [LinearMap.mem_ker, mem_validMoments, funext_iff]
>   refine forall_congr' fun α => ?_
>   rw [seqSum_eq, momentMap, Fintype.linearCombination_apply, Finset.sum_apply]
>   rfl
> 
> /-- **Rank-nullity**: `dim M(Q, T) + dim W = Q^T`. Unconditional. -/
> 
> theorem finrank_validMoments_add_finrank_span (M : MNLWeights K Q T) (y₀ : Fin Q) :
>     Module.finrank K (validMoments M y₀) + Module.finrank K (likelihoodSpan M y₀) = Q ^ T := by
>   have h := LinearMap.finrank_range_add_finrank_ker (momentMap M y₀)
>   rw [ker_momentMap, momentMap, Fintype.range_linearCombination, Module.finrank_fintype_fun_eq_card,
>     Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
>   rw [← h, Nat.add_comm]
>   rfl
> 
> /-- **Upper bound on the moment space (claim C06)**: under Condition (G), for `Q ≥ 2` and
>     `T ≥ 1`, `dim M(Q, T) ≤ ℓ(Q, T)`. -/
> 
> theorem finrank_validMoments_le_ell (hQ : 2 ≤ Q) (hT : 0 < T) (M : MNLWeights K Q T)
>     (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     Module.finrank K (validMoments M y₀) ≤ ell Q T := by
>   have h1 := rank_lower_bound hT M y₀ hG
>   have h2 := finrank_validMoments_add_finrank_span M y₀
>   have h3 := ell_add_closedSum Q T hQ hT
>   omega
> 
> end Rank
> 
> /-! ## Checks: the results apply to `ℝ`, and Condition (G) can be met there -/
> 
> section Checks
> 
> variable {Q T : ℕ}
> 
> example (hT : 0 < T) (M : MNLWeights ℝ Q T) (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) ≤ Module.finrank ℝ (likelihoodSpan M y₀) :=
>   rank_lower_bound hT M y₀ hG
> 
> example (hQ : 2 ≤ Q) (hT : 0 < T) (M : MNLWeights ℝ Q T) (y₀ : Fin Q) (hG : ConditionG M y₀) :
>     Module.finrank ℝ (validMoments M y₀) ≤ ell Q T :=
>   finrank_validMoments_le_ell hQ hT M y₀ hG
> 
> /-- Condition (G) holds over `ℝ` for the explicit weights of `GeneralPosition.lean`, for every
>     `Q ≥ 2`, `T ≥ 1` and initial choice, so the hypotheses of both theorems can be met. -/
> 
> theorem exists_conditionG_real (hQ : 2 ≤ Q) (hT : 0 < T) (y₀ : Fin Q) :
>     ∃ M : MNLWeights ℝ Q T, ConditionG M y₀ :=
>   ⟨witnessWeights ℝ Q T, witness_satisfies_ConditionG ℝ Q T hQ hT y₀⟩
> 
> /-- Both bounds, with no hypothesis left, at the explicit weights over `ℝ`. -/
> 
> theorem bounds_witness_real (hQ : 2 ≤ Q) (hT : 0 < T) (y₀ : Fin Q) :
>     ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) ≤
>         Module.finrank ℝ (likelihoodSpan (witnessWeights ℝ Q T) y₀) ∧
>       Module.finrank ℝ (validMoments (witnessWeights ℝ Q T) y₀) ≤ ell Q T :=
>   have hG := witness_satisfies_ConditionG ℝ Q T hQ hT y₀
>   ⟨rank_lower_bound hT _ y₀ hG, finrank_validMoments_le_ell hQ hT _ y₀ hG⟩
> 
> end Checks
> 
> end PanelMNL.RankBound
> 
> #print axioms PanelMNL.RankBound.poleFn_mul_coord_mem_span
> #print axioms PanelMNL.RankBound.rank_lower_bound
> #print axioms PanelMNL.RankBound.finrank_validMoments_add_finrank_span
> #print axioms PanelMNL.RankBound.finrank_validMoments_le_ell
> #print axioms PanelMNL.RankBound.exists_conditionG_real
> #print axioms PanelMNL.RankBound.bounds_witness_real
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

- [[REV-cf3f5f86-C06]]: pass_with_findings @ 17603bd (same-family)
