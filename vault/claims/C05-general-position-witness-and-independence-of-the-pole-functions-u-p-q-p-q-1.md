---
id: C05
type: claim
title: General-position witness and independence of the pole functions u_(P,q), |P|<=Q-1
track: Foundation
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C01]]'
lean_file: proofs/GeneralPosition.lean
lean_decls: []
decl_hash: ''
commit: b56d15d
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C05: General-position witness and independence of the pole functions u_(P,q), |P|<=Q-1

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Condition (G): for every P subset {1..T-1} with |P|<=Q-1 and labels q, the forms L_{t+1,q_t} (t in P) are linearly independent and their span contains neither L_1, nor any other L_{t,l} (t>=2), nor any coordinate form eta_l. Show: (i) (G) holds at an explicit normalized LinearSpec parameter with K=1 (Vandermonde witness), hence off a null set; (ii) under (G), fix for each (P,q) with |P|<=min(Q-1,T-1) a complement C_{P,q} of span{L_{t+1,q_t}: t in P} containing L_1; if N_{P,q} in C_{P,q} and sum u_{P,q} N_{P,q}/L_1 = 0, then every N_{P,q}=0; in particular the u_{P,q} are linearly independent. Here u_{P,q} = prod_{t in P} eta_{q_t}/L_{t+1,q_t}.

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

> [!note] Statement corrected 2026-12-23 (human-approved)
> Part (ii) was first approved with a false conclusion: N_{P,q} ∈ span S_{P,q} for arbitrary linear forms. Counterexample: P={t}, label q, N_{P,q} = L_{t+1,q}, N_∅ = −η_q. The terms η_q/L_1 and −η_q/L_1 cancel, but η_q ∉ span(∅) = {0}. The Statement now restricts N_{P,q} to fixed complements, written (ii′) below. Lean proofs exist for (i) and (ii′); see the declarations named in each step. Gate 2 at `73f34c2` asked for changes, and the revision has not been re-reviewed.

**Notation.** T ≥ 2, Q ≥ 2, π_t(r,l) = exp z_t(r,l) > 0, L_{t,l}(η) = Σ_r π_t(r,l) η_r, L_1 := L_{1,y0}. For P ⊂ {1..T−1} and q ∈ {1..Q}^P let S_{P,q} = {L_{t+1,q_t} : t ∈ P} and V_{P,q} ⊂ R^Q its common zero space. A linear form lies outside span S_{P,q} exactly when it is not identically zero on V_{P,q}.

**(ii′)** Assume (G). For each (P,q) with |P| ≤ min(Q−1,T−1) fix a complement C_{P,q} of span S_{P,q} in the space of linear forms, with L_1 ∈ C_{P,q}; it exists since L_1 ∉ span S_{P,q}. If N_{P,q} ∈ C_{P,q} and Σ u_{P,q} N_{P,q}/L_1 = 0 on η > 0, then every N_{P,q} = 0. In particular the u_{P,q} are linearly independent.

**Where the Lean is.** `proofs/GeneralPosition.lean` (`PanelMNL`) works over an abstract ordered field. `proofs/Genericity.lean` (`PanelMNL.Genericity`) uses Mathlib: part (i) over ℝ, part (ii′) over any linearly ordered field.

**Step 1: the witness.** Take K = 1, β_r = (r−1) log 2, γ_{rl} = c_l β_r, c_1 = 0, with c_l and x_t chosen so that all x_t + c_l (1 ≤ t ≤ T, 1 ≤ l ≤ Q) are distinct, e.g. x_t = t, c_l = (l−1)(T+1). The normalizations β_1 = 0, γ_{1l} = 0, γ_{r1} = 0 hold. Then π_t(r,l) = X_{t,l}^{r−1} with X_{t,l} = 2^{x_t+c_l}, distinct and positive. Identify v ∈ R^Q with the polynomial v(X) = Σ_r v_r X^{r−1} of degree ≤ Q−1; then L_{t,l}(v) = v(X_{t,l}).

*Lean.* `witnessWeights` has the weights X_{t,l}^{r−1}, and `witnessNode_inj` gives distinct nodes. `linSpec` is the paper's linear specification exp(γ_{rl} + x_t'β_r) over ℝ. `gam_eq_zero`, `bet_eq_zero`, `exists_param` and `param_ext` show that the parameter vectors `Param K Q T` correspond one to one to normalized (γ, β, x). `exists_param_witness` shows that the parameter above has the weights `witnessWeights ℝ Q T`.

**Step 2: (G) holds at the witness, for every y0.** Let k = |P| ≤ Q−1 and let X_1,…,X_k be the nodes of S_{P,q}, which are distinct because the times t are.
- *Independence.* For each i, the polynomial ∏_{m≠i}(X−X_m) has degree k−1 and is nonzero at X_i only, so no form in S_{P,q} is a combination of the others.
- *L_1 and the other L_{t,l}.* Let X' be the node of such a form; it differs from X_1,…,X_k. Then ∏_i (X−X_i) has degree k ≤ Q−1, lies in V_{P,q}, and is nonzero at X'.
- *Coordinate forms.* Add further distinct positive nodes to reach exactly Q−1, and expand f = ∏_{i=1}^{Q−1}(X−X_i). Its coefficients are, up to sign, elementary symmetric functions of positive numbers, so all Q are nonzero. Thus f ∈ V_{P,q} and η_l(f) ≠ 0 for every l.

*Lean.* `witness_satisfies_ConditionG` (weights, any ordered field, Q ≥ 2, T ≥ 1, every y0); `exists_param_conditionG` (the normalized real parameter, K ≥ 1).

**Step 3: (G) is generic.** Fix y0 and K ≥ 1. (G) is a finite list of statements that some k ≤ Q forms are linearly independent. Each says that the Gram determinant of the forms (equal to the sum of squares of the k×k minors), a real-analytic function of the normalized (γ, β, x) in a Euclidean space, is nonzero. By Step 2 each function is nonzero at the witness (set the other K−1 covariates to 0), so its zero set is null. A finite union of null sets is null, and there are finitely many y0.

*Lean.* `ae_ne_zero_of_analytic` (zero sets of real-analytic functions are null), `ae_linearIndependent` (Gram determinant), `ae_conditionG` (for Q ≥ 2, T ≥ 1, K ≥ 1, almost every parameter satisfies (G) for all y0 at once), `volume_not_conditionG` (the exceptional set has Lebesgue measure 0, for each y0). The measure is on (γ, β, x) jointly; nothing is claimed for a particular x.

**Step 4: proof of (ii′).** Suppose some N_{P,q} ≠ 0. Order labelled sets by (P,q) ≤ (P',q') when P ⊂ P' and q' restricts to q; choose (P,q) maximal among those with N_{P,q} ≠ 0 (the Lean picks one with |P| largest, which also works). Write V = V_{P,q}; by (G), dim V = Q−|P| ≥ 1.

Clear all denominators. The result is a polynomial identity on the open set η > 0, hence on R^Q. So the original identity, multiplied by A := ∏_{t∈P} L_{t+1,q_t}, holds at every point where the *uncancelled* denominators are nonzero. Those denominators are L_1 and forms L_{t,l} ∉ S_{P,q} with t ≥ 2. By (G) each is not identically zero on V, and neither is any η_{q_t}. A real vector space is not a finite union of proper subspaces, so on a dense open subset V° of V all of them are nonzero.

Evaluate on V°. Let (P',q') ≠ (P,q) have N_{P',q'} ≠ 0. By maximality (P',q') is not above (P,q), so for some t ∈ P the form L_{t+1,q_t} is not a denominator of u_{P',q'}. It stays as a factor from A and vanishes on V, so this term is 0. The (P,q) term is (∏_{t∈P} η_{q_t}) N_{P,q}/L_1. Hence N_{P,q} = 0 on V°, so on V by density, so N_{P,q} ∈ span S_{P,q} ∩ C_{P,q} = {0}. Contradiction.

For independence of the u_{P,q}, apply this with N_{P,q} = a_{P,q} L_1 ∈ C_{P,q}. ∎

*Lean.* `lemmaA_complement` assumes only that each N_P is zero or outside the span, which is weaker than lying in a complement. `eq_zero_of_mem_compl` derives (ii′) as stated, with fixed complements containing L_1 and the sum over all |P| ≤ Q−1. `exists_compl` shows that such complements exist under (G). `poleFn_linearIndependent` (also `lemmaA_u_indep`) gives independence of the u_{P,q}.

**Normalization η_1 = 1.** Every summand is homogeneous of degree 0 in η, so the relation holds for all η > 0 exactly when it holds for all η > 0 with η_1 = 1. *Lean:* `poleSum_normalized_iff`.

**Numerical evidence (not proof), exact mod p = 2147483629.** (G) at the exact witness, all y0: (Q,T) = (2,3), (2,5), (3,3), (3,4), (4,3), (4,4). (ii′) at random parameters: full rank at (2,3), (2,5), (3,3), (3,4), (3,5), (4,4), (5,4).

- author · claude-opus-5-6 · 2026-12-23 · no commit: prose proof of (i) and corrected (ii′). Open: cross-model check; Lean.
- author · claude-opus-5-6 · 2026-12-23 · no commit: Statement (ii) corrected to (ii′) on the human's instruction. Open: cross-model check; Lean.
- author · gemini-neon · 2026-12-23 · `73f34c2`: Lean 4 formalization complete in `proofs/GeneralPosition.lean` [correction, claude-opus-5-6: at this commit it covered Steps 1–2 (as weights) and Step 4, not Step 3] (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, `lake build` passes). Declaration mapping:
  - Step 1–2 (Witness & `(G)`): `PanelMNL.witnessNode`, `PanelMNL.witnessWeights`, `PanelMNL.polyOfRoots_coeff_ne_zero`, `PanelMNL.witness_satisfies_ConditionG` (holds for all `Q ≥ 2`, `T ≥ 1`, all `y₀ : Fin Q`, over any `OrderedField K`).
  - Step 4 (Corrected Lemma A `(ii')`): `PanelMNL.not_inSpan_exists_ker` (Gaussian-elimination duality), `PanelMNL.exists_ker_avoiding_all` (finite hyperplane avoidance on a subspace), `PanelMNL.clearedSum_eq_zero_all` (extension from `K_{>0}^Q` to `K^Q` via univariate root-bound `polyEval_eq_zero_of_roots`), `PanelMNL.lemmaA_complement` (main complement theorem), and `PanelMNL.lemmaA_u_indep` (linear independence of `{u_P : |P| ≤ Q - 1}`).
- author · claude-opus-5-6 · 2026-12-23 · `b56d15d`: Gate 2 findings of REV-8685d909 addressed in `proofs/Genericity.lean` (new) and `proofs/GeneralPosition.lean` (docstrings only). `proofs/Proofs.lean` imports both since `12163f0`. `lake build` passes; the declarations named above use only `propext`, `Classical.choice`, `Quot.sound`. Open: a fresh Gate 2 review.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `proofs/GeneralPosition.lean`](../../proofs/GeneralPosition.lean) · commit `b56d15d`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> theorem neg_neg_K (a : K) : -(-a) = a := by
>   have h : (-a) + -(-a) = (-a) + a := by
>     rw [OrderedField.add_neg_cancel, OrderedField.add_comm, OrderedField.add_neg_cancel]
>   exact add_left_cancel h
> 
> theorem neg_zero_K : -(0 : K) = 0 := by
>   have h : (0 : K) + -(0 : K) = (0 : K) + 0 := by
>     rw [OrderedField.add_neg_cancel, add_zero]
>   exact add_left_cancel h
> 
> theorem neg_add_K (a b : K) : -(a + b) = -a + -b := by
>   have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by
>     rw [OrderedField.add_neg_cancel]
>     rw [OrderedField.add_assoc a b (-a + -b), ← OrderedField.add_assoc b (-a) (-b),
>         OrderedField.add_comm b (-a), OrderedField.add_assoc (-a) b (-b),
>         OrderedField.add_neg_cancel, add_zero, OrderedField.add_neg_cancel]
>   exact add_left_cancel h
> 
> theorem neg_ne_zero {a : K} (ha : a ≠ 0) : -a ≠ 0 := by
>   intro h
>   have := congrArg (fun x => -x) h
>   rw [neg_neg_K, neg_zero_K] at this
>   exact ha this
> 
> theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
>   rw [neg_mul, mul_neg, neg_neg_K]
> 
> theorem sub_eq_zero_iff {a b : K} : a - b = 0 ↔ a = b := by
>   constructor
>   · intro h
>     have h1 : (a - b) + b = 0 + b := congrArg (fun x => x + b) h
>     rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
>         OrderedField.add_comm (-b) b, OrderedField.add_neg_cancel,
>         add_zero, OrderedField.zero_add] at h1
>     exact h1
>   · intro h; subst h; exact sub_self a
> 
> theorem mul_eq_zero_iff {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
>   constructor
>   · intro h
>     by_cases ha : a = 0
>     · exact Or.inl ha
>     · by_cases hb : b = 0
>       · exact Or.inr hb
>       · exact absurd h (mul_ne_zero ha hb)
>   · rintro (rfl | rfl)
>     · exact zero_mul b
>     · exact mul_zero a
> 
> /-- Natural number power `x^n` in `K`. -/
> 
> def powK (x : K) : Nat → K
>   | 0 => 1
>   | n + 1 => x * powK x n
> 
> theorem powK_pos {x : K} (hx : 0 < x) (n : Nat) : 0 < powK x n := by
>   induction n with
>   | zero => exact OrderedField.zero_lt_one
>   | succ n ih => exact OrderedField.pos_mul _ _ hx ih
> 
> theorem powK_add (x : K) (m n : Nat) : powK x (m + n) = powK x m * powK x n := by
>   induction m with
>   | zero => simp [powK, OrderedField.one_mul]
>   | succ m ih =>
>     rw [Nat.succ_add, powK, ih, powK, OrderedField.mul_assoc]
> 
> /-- `2^n` in `K`. -/
> 
> def twoPow (n : Nat) : K := powK (1 + 1) n
> 
> theorem two_pos : (0 : K) < 1 + 1 :=
>   OrderedField.pos_add _ _ OrderedField.zero_lt_one OrderedField.zero_lt_one
> 
> theorem twoPow_pos (n : Nat) : 0 < twoPow (K := K) n :=
>   powK_pos two_pos n
> 
> theorem twoPow_succ_sub_one_pos (k : Nat) : 0 < twoPow (K := K) (k + 1) - 1 := by
>   induction k with
>   | zero =>
>     change 0 < (1 + 1) * (1 : K) - 1
>     rw [mul_one, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
>         OrderedField.add_neg_cancel, add_zero]
>     exact OrderedField.zero_lt_one
>   | succ k ih =>
>     have hsplit : twoPow (K := K) (k + 2) - 1 =
>         (twoPow (K := K) (k + 1) - 1) + twoPow (K := K) (k + 1) := by
>       change (1 + 1) * twoPow (K := K) (k + 1) - 1 = _
>       rw [right_distrib, OrderedField.one_mul, OrderedField.sub_eq_add_neg,
>           OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
>           OrderedField.add_comm (twoPow (K := K) (k + 1)) (-1),
>           ← OrderedField.add_assoc]
>       congr 1; exact OrderedField.add_comm _ _
>     rw [hsplit]
>     exact OrderedField.pos_add _ _ ih (twoPow_pos (k + 1))
> 
> theorem twoPow_sub_pos {m n : Nat} (h : m < n) :
>     0 < twoPow (K := K) n - twoPow (K := K) m := by
>   obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
>   have hfac : twoPow (K := K) (m + (k + 1)) - twoPow (K := K) m =
>       twoPow (K := K) m * (twoPow (K := K) (k + 1) - 1) := by
>     unfold twoPow
>     rw [powK_add, mul_sub, mul_one]
>   rw [hfac]
>   exact OrderedField.pos_mul _ _ (twoPow_pos m) (twoPow_succ_sub_one_pos k)
> 
> theorem twoPow_ne_of_ne {m n : Nat} (h : m ≠ n) :
>     twoPow (K := K) m ≠ twoPow (K := K) n := by
>   intro heq
>   rcases Nat.lt_or_gt_of_ne h with hlt | hgt
>   · have hpos := twoPow_sub_pos (K := K) hlt
>     rw [heq, sub_self] at hpos
>     exact OrderedField.pos_ne_zero _ hpos rfl
>   · have hpos := twoPow_sub_pos (K := K) hgt
>     rw [heq, sub_self] at hpos
>     exact OrderedField.pos_ne_zero _ hpos rfl
> 
> /-- Natural number cast into `K`. -/
> 
> def natCastK : Nat → K
>   | 0 => 0
>   | n + 1 => natCastK n + 1
> 
> theorem natCastK_pos {n : Nat} (hn : 0 < n) : 0 < natCastK (K := K) n := by
>   match n with
>   | 0 => omega
>   | 1 => simpa [natCastK, OrderedField.zero_add] using OrderedField.zero_lt_one (K := K)
>   | k + 2 =>
>     exact OrderedField.pos_add _ _ (natCastK_pos (by omega)) OrderedField.zero_lt_one
> 
> theorem natCastK_add (m n : Nat) :
>     natCastK (K := K) (m + n) = natCastK m + natCastK n := by
>   induction n with
>   | zero => simp [natCastK, add_zero]
>   | succ n ih =>
>     rw [Nat.add_succ, natCastK, ih, natCastK, OrderedField.add_assoc]
> 
> theorem natCastK_ne_of_ne {m n : Nat} (h : m ≠ n) :
>     natCastK (K := K) m ≠ natCastK (K := K) n := by
>   intro heq
>   rcases Nat.lt_or_gt_of_ne h with hlt | hgt
>   · obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
>     rw [natCastK_add] at heq
>     have h0 : (0 : K) = natCastK (k + 1) := by
>       have : natCastK (K := K) m + 0 = natCastK m + natCastK (k + 1) := by rw [add_zero]; exact heq
>       exact add_left_cancel this
>     exact OrderedField.pos_ne_zero _ (natCastK_pos (K := K) (by omega)) h0.symm
>   · obtain ⟨k, rfl⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
>     rw [natCastK_add] at heq
>     have h0 : natCastK (K := K) (k + 1) = 0 := by
>       have : natCastK (K := K) n + natCastK (k + 1) = natCastK n + 0 := by rw [add_zero]; exact heq
>       exact add_left_cancel this
>     exact OrderedField.pos_ne_zero _ (natCastK_pos (K := K) (by omega)) h0
> 
> theorem finSum_add {n : Nat} (f g : Fin n → K) :
>     finSum (fun i => f i + g i) = finSum f + finSum g :=
>   listSum_map_add _ f g
> 
> theorem finSum_sub {n : Nat} (f g : Fin n → K) :
>     finSum (fun i => f i - g i) = finSum f - finSum g :=
>   listSum_map_sub _ f g
> 
> theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
>     finSum (fun i => c * f i) = c * finSum f :=
>   listSum_map_mul_left _ c f
> 
> theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
>     finSum (fun i => f i * c) = finSum f * c :=
>   listSum_map_mul_right _ f c
> 
> theorem finSum_zero {n : Nat} : finSum (fun (_ : Fin n) => (0 : K)) = 0 :=
>   listSum_map_zero _
> 
> theorem finSum_succ {n : Nat} (f : Fin (n + 1) → K) :
>     finSum f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun i : Fin n => f i.succ) := by
>   unfold finSum
>   rw [List.finRange_succ, List.map_cons, listSum, List.map_map]
>   rfl
> 
> theorem listProd_ne_zero {α : Type} (l : List α) (f : α → K) (hf : ∀ x ∈ l, f x ≠ 0) :
>     listProd (l.map f) ≠ 0 := by
>   induction l with
>   | nil => exact Ne.symm OrderedField.zero_ne_one
>   | cons x xs ih =>
>     simp only [List.map_cons, listProd]
>     exact mul_ne_zero (hf x (List.mem_cons_self ..))
>       (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)))
> 
> end AlgebraHelpers
> 
> section TotalOrderHelpers
> 
> variable {K : Type} [TotalOrderedField K]
> 
> theorem sq_add_pos {a b : K} (ha : 0 < a) : 0 < b * b + a := by
>   rcases TotalOrderedField.pos_or_neg b with rfl | hb | hnb
>   · rw [zero_mul, OrderedField.zero_add]; exact ha
>   · exact OrderedField.pos_add _ _ (OrderedField.pos_mul _ _ hb hb) ha
>   · have : b * b = (-b) * (-b) := (neg_mul_neg b b).symm
>     rw [this]
>     exact OrderedField.pos_add _ _ (OrderedField.pos_mul _ _ hnb hnb) ha
> 
> /-- For any `a ∈ K`, `0 < a + (1 + a * a)` (since `2(a + 1 + a²) = (a+1)² + a² + 1 > 0`). -/
> 
> theorem shift_pos (a : K) : 0 < a + (1 + a * a) := by
>   have h2 : (1 + 1) * (a + (1 + a * a)) = (a + 1) * (a + 1) + (a * a + 1) := by
>     rw [OrderedField.left_distrib, OrderedField.left_distrib,
>         right_distrib 1 1 a, right_distrib 1 1 1, right_distrib 1 1 (a * a),
>         OrderedField.one_mul, OrderedField.one_mul, OrderedField.one_mul]
>     have h1 : (a + 1) * (a + 1) = a * a + (a + a + 1) := by
>       rw [right_distrib, OrderedField.left_distrib, OrderedField.one_mul, mul_one,
>           OrderedField.add_assoc (a * a), OrderedField.add_assoc a a 1]
>     have h2' : a + a + (1 + 1 + (a * a + a * a)) = a * a + (a + a + 1) + (a * a + 1) := by
>       rw [OrderedField.add_assoc (a * a) (a + a + 1) (a * a + 1),
>           OrderedField.add_comm (a * a) ((a + a + 1) + (a * a + 1)),
>           OrderedField.add_assoc (a + a + 1) (a * a + 1) (a * a),
>           OrderedField.add_comm (a * a + 1) (a * a),
>           ← OrderedField.add_assoc (a * a) (a * a) 1,
>           OrderedField.add_assoc (a + a) 1 (a * a + a * a + 1),
>           OrderedField.add_comm 1 (a * a + a * a + 1),
>           OrderedField.add_assoc (a * a + a * a) 1 1,
>           OrderedField.add_comm (a * a + a * a) (1 + 1)]
>     rw [h1]
>     exact h2'
>   have hpos2 : 0 < (1 + 1) * (a + (1 + a * a)) := by
>     rw [h2]
>     exact sq_add_pos (sq_add_pos OrderedField.zero_lt_one)
>   have hdiv : ((1 + 1) * (a + (1 + a * a))) / (1 + 1) = a + (1 + a * a) := by
>     apply mul_right_cancel (OrderedField.pos_ne_zero _ two_pos)
>     rw [OrderedField.div_mul_cancel _ _ (OrderedField.pos_ne_zero _ two_pos),
>         OrderedField.mul_comm]
>   rw [← hdiv]
>   exact OrderedField.pos_div _ _ hpos2 two_pos
> 
> /-- For any vector `v : Fin Q → K`, there exists `s₀ > 0` such that `v_r + s₀ > 0` for all `r`. -/
> 
> theorem exists_pos_shift {Q : Nat} (v : Fin Q → K) :
>     ∃ s₀ : K, 0 < s₀ ∧ ∀ r : Fin Q, 0 < v r + s₀ := by
>   refine ⟨1 + finSum (fun r => 1 + v r * v r), ?_, ?_⟩
>   · have hsum : ∀ (l : List (Fin Q)), 0 < 1 + listSum (l.map (fun r => 1 + v r * v r)) := by
>       intro l
>       induction l with
>       | nil => simpa [listSum, add_zero] using OrderedField.zero_lt_one (K := K)
>       | cons x xs ih =>
>         simp only [List.map_cons, listSum]
>         rw [← OrderedField.add_assoc, OrderedField.add_comm 1 (1 + v x * v x),
>             OrderedField.add_assoc]
>         exact OrderedField.pos_add _ _ (by
>           rw [OrderedField.add_comm]; exact sq_add_pos OrderedField.zero_lt_one) ih
>     exact hsum (List.finRange Q)
>   · intro r
>     have hmem : r ∈ List.finRange Q := List.mem_finRange r
>     have hsplit : ∀ (l : List (Fin Q)), r ∈ l →
>         0 < v r + (1 + listSum (l.map (fun u => 1 + v u * v u))) := by
>       intro l hl
>       induction l with
>       | nil => cases hl
>       | cons x xs ih =>
>         simp only [List.map_cons, listSum]
>         cases hl with
>         | head =>
>           have h1 : v r + (1 + (1 + v r * v r + listSum (xs.map (fun u => 1 + v u * v u)))) =
>               (v r + (1 + v r * v r)) + (1 + listSum (xs.map (fun u => 1 + v u * v u))) := by
>             rw [← OrderedField.add_assoc 1 (1 + v r * v r),
>                 OrderedField.add_comm 1 (1 + v r * v r),
>                 OrderedField.add_assoc (1 + v r * v r) 1,
>                 ← OrderedField.add_assoc (v r) (1 + v r * v r)]
>           rw [h1]
>           have hrest : ∀ (m : List (Fin Q)), 0 < 1 + listSum (m.map (fun u => 1 + v u * v u)) := by
>             intro m
>             induction m with
>             | nil => simpa [listSum, add_zero] using OrderedField.zero_lt_one (K := K)
>             | cons y ys ihy =>
>               simp only [List.map_cons, listSum]
>               rw [← OrderedField.add_assoc, OrderedField.add_comm 1 (1 + v y * v y),
>                   OrderedField.add_assoc]
>               exact OrderedField.pos_add _ _ (by
>                 rw [OrderedField.add_comm]; exact sq_add_pos OrderedField.zero_lt_one) ihy
>           exact OrderedField.pos_add _ _ (shift_pos (v r)) (hrest xs)
>         | tail _ hm =>
>           have h1 : v r + (1 + (1 + v x * v x + listSum (xs.map (fun u => 1 + v u * v u)))) =
>               (1 + v x * v x) + (v r + (1 + listSum (xs.map (fun u => 1 + v u * v u)))) := by
>             rw [← OrderedField.add_assoc 1 (1 + v x * v x),
>                 OrderedField.add_comm 1 (1 + v x * v x),
>                 OrderedField.add_assoc (1 + v x * v x) 1,
>                 ← OrderedField.add_assoc (v r) (1 + v x * v x),
>                 OrderedField.add_comm (v r) (1 + v x * v x),
>                 OrderedField.add_assoc (1 + v x * v x) (v r)]
>           rw [h1]
>           exact OrderedField.pos_add _ _ (by
>             rw [OrderedField.add_comm]; exact sq_add_pos OrderedField.zero_lt_one) (ih hm)
>     exact hsplit (List.finRange Q) hmem
> 
> end TotalOrderHelpers
> 
> /-! ## Section 2: Univariate Polynomials & Vieta Alternating Signs -/
> 
> section UnivPoly
> 
> variable {K : Type} [OrderedField K]
> 
> /-- Evaluate univariate polynomial `p = [c₀, c₁, ..., c_d]` at `x` by Horner's rule. -/
> 
> def polyEval : List K → K → K
>   | [], _ => 0
>   | c :: cs, x => c + x * polyEval cs x
> 
> /-- Pointwise addition of coefficient lists. -/
> 
> def polyAdd : List K → List K → List K
>   | [], q => q
>   | p, [] => p
>   | a :: p, b :: q => (a + b) :: polyAdd p q
> 
> theorem polyEval_add (p q : List K) (x : K) :
>     polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
>   induction p generalizing q with
>   | nil => simp [polyAdd, polyEval, OrderedField.zero_add]
>   | cons a p ih =>
>     match q with
>     | [] => simp [polyAdd, polyEval, add_zero]
>     | b :: q =>
>       simp only [polyAdd, polyEval, ih, OrderedField.left_distrib]
>       rw [OrderedField.add_assoc a b, OrderedField.add_assoc a (x * polyEval p x),
>           ← OrderedField.add_assoc b (x * polyEval p x),
>           OrderedField.add_comm b (x * polyEval p x),
>           OrderedField.add_assoc (x * polyEval p x) b]
> 
> theorem polyEval_map_mul (c : K) (p : List K) (x : K) :
>     polyEval (p.map (fun a => c * a)) x = c * polyEval p x := by
>   induction p with
>   | nil => simp [polyEval, mul_zero]
>   | cons a p ih =>
>     simp only [List.map_cons, polyEval, ih, OrderedField.left_distrib]
>     rw [← OrderedField.mul_assoc x c, OrderedField.mul_comm x c, OrderedField.mul_assoc]
> 
> /-- Multiply polynomial `p(X)` by `(X - a)`. -/
> 
> def polyMulLinear (p : List K) (a : K) : List K :=
>   polyAdd (0 :: p) (p.map (fun c => (-a) * c))
> 
> theorem length_polyMulLinear (p : List K) (a : K) :
>     (polyMulLinear p a).length = p.length + 1 := by
>   have hlen : ∀ (l₁ l₂ : List K), (polyAdd l₁ l₂).length = max l₁.length l₂.length := by
>     intro l₁
>     induction l₁ with
>     | nil => intro l₂; simp [polyAdd]
>     | cons x xs ih =>
>       intro l₂
>       match l₂ with
>       | [] => simp [polyAdd]
>       | y :: ys => simp [polyAdd, ih]
>   unfold polyMulLinear
>   rw [hlen, List.length_cons, List.length_map]
>   omega
> 
> theorem polyEval_mulLinear (p : List K) (a x : K) :
>     polyEval (polyMulLinear p a) x = (x - a) * polyEval p x := by
>   unfold polyMulLinear
>   rw [polyEval_add, polyEval, OrderedField.zero_add, polyEval_map_mul,
>       ← right_distrib, ← OrderedField.sub_eq_add_neg]
> 
> /-- Monic polynomial `∏_{a ∈ roots} (X - a)`. -/
> 
> def polyOfRoots : List K → List K
>   | [] => [1]
>   | a :: as => polyMulLinear (polyOfRoots as) a
> 
> theorem length_polyOfRoots (roots : List K) :
>     (polyOfRoots roots).length = roots.length + 1 := by
>   induction roots with
>   | nil => rfl
>   | cons a as ih =>
>     simp only [polyOfRoots, length_polyMulLinear, ih, List.length_cons]
> 
> theorem polyEval_polyOfRoots (roots : List K) (x : K) :
>     polyEval (polyOfRoots roots) x = listProd (roots.map (fun a => x - a)) := by
>   induction roots with
>   | nil => simp [polyOfRoots, polyEval, listProd, mul_zero, add_zero]
>   | cons a as ih =>
>     simp only [polyOfRoots, polyEval_mulLinear, ih, List.map_cons, listProd]
> 
> /-- Sign-adjusted coefficient predicate: `(-1)^p * c > 0`. -/
> 
> def signedPos (parity : Nat) (c : K) : Prop :=
>   if parity % 2 = 0 then 0 < c else 0 < -c
> 
> theorem signedPos_ne_zero {p : Nat} {c : K} (h : signedPos p c) : c ≠ 0 := by
>   unfold signedPos at h
>   by_cases hp : p % 2 = 0
>   · simp only [hp, ite_true] at h
>     exact OrderedField.pos_ne_zero _ h
>   · simp only [hp, ite_false] at h
>     intro hc; subst hc; rw [neg_zero_K] at h
>     exact OrderedField.pos_ne_zero _ h rfl
> 
> theorem signedPos_add {p : Nat} {c₁ c₂ : K} (h₁ : signedPos p c₁) (h₂ : signedPos p c₂) :
>     signedPos p (c₁ + c₂) := by
>   unfold signedPos at *
>   by_cases hp : p % 2 = 0
>   · simp only [hp, ite_true] at *
>     exact OrderedField.pos_add _ _ h₁ h₂
>   · simp only [hp, ite_false] at *
>     rw [neg_add_K]
>     exact OrderedField.pos_add _ _ h₁ h₂
> 
> theorem signedPos_mul_neg {p : Nat} {a c : K} (ha : 0 < a) (hc : signedPos p c) :
>     signedPos (p + 1) ((-a) * c) := by
>   unfold signedPos at *
>   by_cases hp : p % 2 = 0
>   · have hp1 : ¬ ((p + 1) % 2 = 0) := by omega
>     simp only [hp, ite_true] at hc
>     simp only [hp1, ite_false]
>     rw [neg_mul, neg_neg_K]
>     exact OrderedField.pos_mul _ _ ha hc
>   · have hp1 : (p + 1) % 2 = 0 := by omega
>     simp only [hp, ite_false] at hc
>     simp only [hp1, ite_true]
>     have hneg : (-a) * c = a * (-c) := by rw [neg_mul, mul_neg]
>     rw [hneg]
>     exact OrderedField.pos_mul _ _ ha hc
> 
> theorem getElem_polyAdd {l₁ l₂ : List K} (i : Nat) (hi : i < (polyAdd l₁ l₂).length) :
>     (polyAdd l₁ l₂)[i]'hi = l₁.getD i 0 + l₂.getD i 0 := by
>   induction l₁ generalizing l₂ i with
>   | nil =>
>     simp only [polyAdd, List.getD, List.getElem?_nil, Option.getD_none, OrderedField.zero_add]
>     simp only [polyAdd] at hi
>     rw [List.getElem?_eq_getElem hi, Option.getD_some]
>   | cons x xs ih =>
>     match l₂ with
>     | [] =>
>       simp only [polyAdd, List.getD, List.getElem?_nil, Option.getD_none, add_zero]
>       simp only [polyAdd] at hi
>       rw [List.getElem?_eq_getElem hi, Option.getD_some]
>     | y :: ys =>
>       match i with
>       | 0 => simp [polyAdd, List.getD]
>       | i + 1 =>
>         simp only [polyAdd, List.getElem_cons_succ, List.getD, List.getElem?_cons_succ]
>         exact ih i (by simp only [polyAdd, List.length_cons] at hi; omega)
> 
> /-- **Vieta alternating-sign positivity**: if all roots are strictly positive, every coefficient
>     of `∏ (X - a)` has strictly alternating sign and is therefore nonzero. -/
> 
> theorem polyOfRoots_signedPos (roots : List K) (hpos : ∀ a ∈ roots, 0 < a) :
>     ∀ (i : Nat) (hi : i < (polyOfRoots roots).length),
>       signedPos (roots.length - i) ((polyOfRoots roots)[i]'hi) := by
>   induction roots with
>   | nil =>
>     intro i hi
>     simp only [polyOfRoots, List.length_singleton] at hi
>     have hi0 : i = 0 := by omega
>     subst hi0
>     simp [polyOfRoots, signedPos, OrderedField.zero_lt_one]
>   | cons a as ih =>
>     have ha : 0 < a := hpos a (List.mem_cons_self ..)
>     have has : ∀ b ∈ as, 0 < b := fun b hb => hpos b (List.mem_cons_of_mem a hb)
>     have iha := ih has
>     intro i hi
>     have hlen_p : (polyOfRoots as).length = as.length + 1 := length_polyOfRoots as
>     simp only [polyOfRoots, polyMulLinear] at hi ⊢
>     rw [getElem_polyAdd]
>     match i with
>     | 0 =>
>       simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, OrderedField.zero_add,
>           List.length_cons, Nat.sub_zero]
>       have h0 : 0 < (polyOfRoots as).length := by omega
>       rw [List.getElem?_map, List.getElem?_eq_getElem h0, Option.map_some, Option.getD_some]
>       have := iha 0 h0
>       rw [Nat.sub_zero] at this
>       exact signedPos_mul_neg ha this
>     | i + 1 =>
>       simp only [List.getD, List.getElem?_cons_succ, List.length_cons]
>       have hsub : as.length + 1 - (i + 1) = as.length - i := by omega
>       rw [hsub]
>       by_cases hilt : i + 1 < (polyOfRoots as).length
>       · have hi1 : i < (polyOfRoots as).length := by omega
>         rw [List.getElem?_eq_getElem hi1, Option.getD_some,
>             List.getElem?_map, List.getElem?_eq_getElem hilt, Option.map_some, Option.getD_some]
>         have h1 := iha i hi1
>         have h2 := signedPos_mul_neg ha (iha (i + 1) hilt)
>         have heq_p : as.length - (i + 1) + 1 = as.length - i := by omega
>         rw [heq_p] at h2
>         exact signedPos_add h1 h2
>       · have hieq : i = as.length := by
>           have hlen_m := length_polyMulLinear (polyOfRoots as) a
>           unfold polyMulLinear at hlen_m
>           omega
>         have hi1 : i < (polyOfRoots as).length := by omega
>         rw [List.getElem?_eq_getElem hi1, Option.getD_some,
>             List.getElem?_map, List.getElem?_eq_none (by omega), Option.map_none,
>             Option.getD_none, add_zero]
>         exact iha i hi1
> 
> theorem polyOfRoots_coeff_ne_zero (roots : List K) (hpos : ∀ a ∈ roots, 0 < a)
>     (i : Nat) (hi : i < (polyOfRoots roots).length) :
>     (polyOfRoots roots)[i]'hi ≠ 0 :=
>   signedPos_ne_zero (polyOfRoots_signedPos roots hpos i hi)
> 
> /-- Synthetic division by `(X - a)` in ascending coefficient form. -/
> 
> def polyDivLinear : List K → K → List K
>   | [], _ => []
>   | [_], _ => []
>   | _ :: d :: ds, a => polyEval (d :: ds) a :: polyDivLinear (d :: ds) a
> 
> theorem length_polyDivLinear (p : List K) (a : K) :
>     (polyDivLinear p a).length = p.length - 1 := by
>   induction p with
>   | nil => rfl
>   | cons c cs ih =>
>     match cs with
>     | [] => rfl
>     | d :: ds =>
>       simp only [polyDivLinear, List.length_cons] at ih ⊢
>       omega
> 
> theorem polyEval_divLinear (p : List K) (a x : K) :
>     polyEval p x = polyEval p a + (x - a) * polyEval (polyDivLinear p a) x := by
>   induction p with
>   | nil => simp [polyDivLinear, polyEval, mul_zero, add_zero]
>   | cons c cs ih =>
>     match cs with
>     | [] => simp [polyDivLinear, polyEval, mul_zero, add_zero]
>     | d :: ds =>
>       change c + x * polyEval (d :: ds) x =
>         c + a * polyEval (d :: ds) a +
>         (x - a) * (polyEval (d :: ds) a + x * polyEval (polyDivLinear (d :: ds) a) x)
>       rw [ih, OrderedField.left_distrib x, OrderedField.left_distrib (x - a)]
>       -- c + (x * E + x * ((x - a) * Q)) = (c + a * E) + ((x - a) * E + (x - a) * (x * Q))
>       have hmid : x * polyEval (d :: ds) a = a * polyEval (d :: ds) a + (x - a) * polyEval (d :: ds) a := by
>         rw [← right_distrib, OrderedField.sub_eq_add_neg, OrderedField.add_comm x (-a),
>             ← OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.zero_add]
>       have hcomm : x * ((x - a) * polyEval (polyDivLinear (d :: ds) a) x) =
>           (x - a) * (x * polyEval (polyDivLinear (d :: ds) a) x) := by
>         rw [← OrderedField.mul_assoc, OrderedField.mul_comm x (x - a), OrderedField.mul_assoc]
>       rw [hmid, hcomm, ← OrderedField.add_assoc c, ← OrderedField.add_assoc c,
>           OrderedField.add_assoc (c + a * polyEval (d :: ds) a)]
> 
> /-- **Root-bound theorem**: a polynomial of length `≤ d` vanishing at `d` distinct points vanishes identically. -/
> 
> theorem polyEval_eq_zero_of_roots (d : Nat) (p : List K) (hlen : p.length ≤ d)
>     (xs : List K) (hnd : xs.Nodup) (hxs : xs.length = d)
>     (hroots : ∀ a ∈ xs, polyEval p a = 0) :
>     ∀ x : K, polyEval p x = 0 := by
>   induction d generalizing p xs with
>   | zero =>
>     have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
>     subst hp; intro x; rfl
>   | succ d ih =>
>     match xs with
>     | [] => simp at hxs
>     | a :: as =>
>       rw [List.nodup_cons] at hnd
>       have ha : polyEval p a = 0 := hroots a (List.mem_cons_self ..)
>       have hdiv_roots : ∀ b ∈ as, polyEval (polyDivLinear p a) b = 0 := by
>         intro b hb
>         have hpb := hroots b (List.mem_cons_of_mem a hb)
>         rw [polyEval_divLinear p a b, ha, OrderedField.zero_add] at hpb
>         have hba : b - a ≠ 0 := by
>           intro h0; exact hnd.1 ((sub_eq_zero_iff.1 h0) ▸ hb)
>         rcases mul_eq_zero_iff.1 hpb with h1 | h2
>         · exact absurd h1 hba
>         · exact h2
>       have hq : ∀ x : K, polyEval (polyDivLinear p a) x = 0 :=
>         ih (polyDivLinear p a) (by rw [length_polyDivLinear]; omega)
>           as hnd.2 (by simp at hxs; exact hxs) hdiv_roots
>       intro x
>       rw [polyEval_divLinear p a x, ha, hq x, mul_zero, add_zero]
> 
> /-- Pad a coefficient list of length `≤ Q` to a vector `Fin Q → K`. -/
> 
> def polyToVec {Q : Nat} (p : List K) : Fin Q → K :=
>   fun r => p.getD r.val 0
> 
> /-- Evaluating the Vandermonde form `r ↦ x^r` against `polyToVec p` equals `polyEval p x`. -/
> 
> theorem evalForm_vandermonde_polyToVec {Q : Nat} (p : List K) (hp : p.length ≤ Q) (x : K) :
>     evalForm (fun r : Fin Q => powK x r.val) (polyToVec p) = polyEval p x := by
>   induction Q generalizing p with
>   | zero =>
>     have hnil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
>     subst hnil; rfl
>   | succ Q ih =>
>     unfold evalForm
>     rw [finSum_succ]
>     match p with
>     | [] =>
>       simp only [polyToVec, List.getD, List.getElem?_nil, Option.getD_none, mul_zero,
>           OrderedField.zero_add, polyEval]
>       exact finSum_zero
>     | c :: cs =>
>       simp only [polyToVec, List.getD, List.getElem?_cons_zero, Option.getD_some,
>           powK, OrderedField.one_mul, polyEval]
>       congr 1
>       have htail :
>           finSum (fun i : Fin Q => powK x i.succ.val * (c :: cs)[i.succ.val]?.getD 0) =
>           x * evalForm (fun i : Fin Q => powK x i.val) (polyToVec cs) := by
>         unfold evalForm
>         rw [← finSum_mul_left]
>         apply finSum_congr
>         intro i
>         simp only [Fin.succ, powK, polyToVec, List.getD, List.getElem?_cons_succ, OrderedField.mul_assoc]
>       rw [htail, ih cs (by simp at hp; omega)]
> 
> end UnivPoly
> 
> /-! ## Section 3: Finite Linear Algebra on `Fin Q → K` -/
> 
> section LinearAlgebra
> 
> variable {K : Type} [OrderedField K]
> 
> theorem evalForm_add_right {Q : Nat} (f v w : Fin Q → K) :
>     evalForm f (fun r => v r + w r) = evalForm f v + evalForm f w := by
>   unfold evalForm
>   rw [finSum_congr (fun r => OrderedField.left_distrib (f r) (v r) (w r)), finSum_add]
> 
> theorem evalForm_smul_right {Q : Nat} (f : Fin Q → K) (c : K) (v : Fin Q → K) :
>     evalForm f (fun r => c * v r) = c * evalForm f v := by
>   unfold evalForm
>   rw [← finSum_mul_left]
>   apply finSum_congr
>   intro r
>   rw [← OrderedField.mul_assoc, OrderedField.mul_comm (f r) c, OrderedField.mul_assoc]
> 
> theorem evalForm_zero_right {Q : Nat} (f : Fin Q → K) :
>     evalForm f (fun _ => 0) = 0 := by
>   unfold evalForm
>   rw [finSum_congr (fun _ => mul_zero _)]
>   exact finSum_zero
> 
> theorem evalForm_inSpan_zero {Q : Nat} {f : Fin Q → K} {fs : List (Fin Q → K)}
>     (hspan : InSpan f fs) {v : Fin Q → K} (hv : ∀ g ∈ fs, evalForm g v = 0) :
>     evalForm f v = 0 := by
>   obtain ⟨cs, hlen, hcomb⟩ := hspan
>   unfold evalForm
>   rw [finSum_congr (fun r => by rw [hcomb r])]
>   -- Prove by induction on cs, fs
>   have haux : ∀ (cs : List K) (fs : List (Fin Q → K)),
>       cs.length = fs.length → (∀ g ∈ fs, evalForm g v = 0) →
>       finSum (fun r => listSum ((cs.zip fs).map (fun p => p.1 * p.2 r)) * v r) = 0 := by
>     intro cs
>     induction cs with
>     | nil =>
>       intro fs _ _
>       simp only [List.zip_nil_left, List.map_nil, listSum]
>       rw [finSum_congr (fun _ => zero_mul _)]
>       exact finSum_zero
>     | cons c cs ih =>
>       intro fs hlen hv
>       match fs with
>       | [] => simp at hlen
>       | g :: gs =>
>         simp only [List.zip_cons_cons, List.map_cons, listSum]
>         rw [finSum_congr (fun r => right_distrib _ _ (v r)), finSum_add]
>         have h1 : finSum (fun r => c * g r * v r) = c * evalForm g v := by
>           unfold evalForm
>           rw [← finSum_mul_left]
>           apply finSum_congr; intro r; rw [OrderedField.mul_assoc]
>         rw [h1, hv g (List.mem_cons_self ..), mul_zero, OrderedField.zero_add]
>         exact ih gs (by simp at hlen; exact hlen) (fun h hh => hv h (List.mem_cons_of_mem g hh))
>   exact haux cs fs hlen hv
> 
> /-- Separating vector witnesses `¬ InSpan f fs`. -/
> 
> theorem not_inSpan_of_sep {Q : Nat} {f : Fin Q → K} {fs : List (Fin Q → K)}
>     (v : Fin Q → K) (hv : ∀ g ∈ fs, evalForm g v = 0) (hf : evalForm f v ≠ 0) :
>     ¬ InSpan f fs :=
>   fun hspan => hf (evalForm_inSpan_zero hspan hv)
> 
> theorem inSpan_zero {Q : Nat} (fs : List (Fin Q → K)) :
>     InSpan (fun _ : Fin Q => (0 : K)) fs := by
>   refine ⟨fs.map (fun _ => (0 : K)), List.length_map .., fun r => ?_⟩
>   induction fs with
>   | nil => rfl
>   | cons g gs ih =>
>     simp only [List.map_cons, List.zip_cons_cons, listSum, zero_mul, OrderedField.zero_add]
>     exact ih
> 
> theorem inSpan_self {Q : Nat} {g : Fin Q → K} {fs : List (Fin Q → K)} (hg : g ∈ fs) :
>     InSpan g fs := by
>   induction fs with
>   | nil => cases hg
>   | cons x xs ih =>
>     cases hg with
>     | head =>
>       refine ⟨1 :: xs.map (fun _ => (0 : K)), by simp, fun r => ?_⟩
>       simp only [List.zip_cons_cons, List.map_cons, listSum, OrderedField.one_mul]
>       have h0 : ∀ (l : List (Fin Q → K)),
>           listSum (((l.map (fun _ => (0 : K))).zip l).map (fun p => p.1 * p.2 r)) = 0 := by
>         intro l
>         induction l with
>         | nil => rfl
>         | cons y ys ihy => simp [listSum, zero_mul, OrderedField.zero_add, ihy]
>       rw [h0 xs, add_zero]
>     | tail _ hm =>
>       obtain ⟨cs, hlen, hcomb⟩ := ih hm
>       refine ⟨0 :: cs, by simp [hlen], fun r => ?_⟩
>       simp only [List.zip_cons_cons, List.map_cons, listSum, zero_mul, OrderedField.zero_add]
>       exact hcomb r
> 
> theorem inSpan_add {Q : Nat} {f₁ f₂ : Fin Q → K} {fs : List (Fin Q → K)}
>     (h₁ : InSpan f₁ fs) (h₂ : InSpan f₂ fs) :
>     InSpan (fun r => f₁ r + f₂ r) fs := by
>   obtain ⟨cs₁, hl₁, hc₁⟩ := h₁
>   obtain ⟨cs₂, hl₂, hc₂⟩ := h₂
>   have haux : ∀ (cs₁ cs₂ : List K) (fs : List (Fin Q → K)),
>       cs₁.length = fs.length → cs₂.length = fs.length →
>       ∃ cs : List K, cs.length = fs.length ∧ ∀ r,
>         listSum ((cs.zip fs).map (fun p => p.1 * p.2 r)) =
>         listSum ((cs₁.zip fs).map (fun p => p.1 * p.2 r)) +
>         listSum ((cs₂.zip fs).map (fun p => p.1 * p.2 r)) := by
>     intro cs₁
>     induction cs₁ with
>     | nil =>
>       intro cs₂ fs hl₁ hl₂
>       match fs, cs₂ with
>       | [], [] => exact ⟨[], rfl, fun _ => by simp [listSum, add_zero]⟩
>       | [], _ :: _ => simp at hl₂
>       | _ :: _, _ => simp at hl₁
>     | cons a as ih =>
>       intro cs₂ fs hl₁ hl₂
>       match fs, cs₂ with
>       | g :: gs, b :: bs =>
>         obtain ⟨cs, hlen, hsum⟩ := ih bs gs (by simp at hl₁; exact hl₁) (by simp at hl₂; exact hl₂)
>         refine ⟨(a + b) :: cs, by simp [hlen], fun r => ?_⟩
>         simp only [List.zip_cons_cons, List.map_cons, listSum, hsum, right_distrib]
>         rw [OrderedField.add_assoc (a * g r), OrderedField.add_assoc (a * g r),
>             ← OrderedField.add_assoc (b * g r),
>             OrderedField.add_comm (b * g r) (listSum ((as.zip gs).map _)),
>             OrderedField.add_assoc (listSum ((as.zip gs).map _))]
>       | [], _ => simp at hl₁
>       | _ :: _, [] => simp at hl₂
>   obtain ⟨cs, hlen, hsum⟩ := haux cs₁ cs₂ fs hl₁ hl₂
>   exact ⟨cs, hlen, fun r => by rw [hsum r, ← hc₁ r, ← hc₂ r]⟩
> 
> theorem inSpan_smul {Q : Nat} (c : K) {f : Fin Q → K} {fs : List (Fin Q → K)}
>     (hf : InSpan f fs) : InSpan (fun r => c * f r) fs := by
>   obtain ⟨cs, hlen, hc⟩ := hf
>   refine ⟨cs.map (fun a => c * a), by simp [hlen], fun r => ?_⟩
>   dsimp only
>   rw [hc r]
>   clear hc
>   induction cs generalizing fs with
>   | nil => simp [listSum, mul_zero]
>   | cons a as ih =>
>     match fs with
>     | [] => simp at hlen
>     | g :: gs =>
>       simp only [List.map_cons, List.zip_cons_cons, listSum, OrderedField.left_distrib,
>           OrderedField.mul_assoc]
>       congr 1
>       exact ih (by simp at hlen; exact hlen)
> 
> /-- **Gaussian-elimination duality**: if `f ∉ span(fs)` in `Fin Q → K`, there exists a
>     vector `v ∈ ⋂_{g ∈ fs} ker(g)` with `evalForm f v ≠ 0`. -/
> 
> theorem not_inSpan_exists_ker {Q : Nat} (fs : List (Fin Q → K)) (f : Fin Q → K)
>     (hf : ¬ InSpan f fs) :
>     ∃ v : Fin Q → K, (∀ g ∈ fs, evalForm g v = 0) ∧ evalForm f v ≠ 0 := by
>   induction Q with
>   | zero =>
>     exfalso
>     apply hf
>     have hf0 : f = fun _ => 0 := funext (fun i => i.elim0)
>     rw [hf0]; exact inSpan_zero fs
>   | succ Q ih =>
>     by_cases hall0 : ∀ g ∈ fs, g ⟨0, Nat.zero_lt_succ Q⟩ = 0
>     · by_cases hf0 : f ⟨0, Nat.zero_lt_succ Q⟩ = 0
>       · -- Restrict to tail Fin Q
>         have hntail : ¬ InSpan (fun i : Fin Q => f i.succ) (fs.map (fun g i => g i.succ)) := by
>           intro ⟨cs, hlen, hcomb⟩
>           apply hf
>           refine ⟨cs, by simp at hlen; exact hlen, fun r => ?_⟩
>           by_cases hr : r.val = 0
>           · have hr0 : r = ⟨0, Nat.zero_lt_succ Q⟩ := Fin.ext hr
>             subst hr0; rw [hf0]
>             have h0 : ∀ (cs : List K) (gs : List (Fin (Q + 1) → K)),
>                 (∀ g ∈ gs, g ⟨0, Nat.zero_lt_succ Q⟩ = 0) →
>                 listSum ((cs.zip gs).map (fun p => p.1 * p.2 ⟨0, Nat.zero_lt_succ Q⟩)) = 0 := by
>               intro cs
>               induction cs with
>               | nil => intro _ _; rfl
>               | cons c cs ihc =>
>                 intro gs hgs
>                 match gs with
>                 | [] => rfl
>                 | g :: gs' =>
>                   simp only [List.zip_cons_cons, List.map_cons, listSum,
>                       hgs g (List.mem_cons_self ..), mul_zero, OrderedField.zero_add]
>                   exact ihc gs' (fun h hh => hgs h (List.mem_cons_of_mem g hh))
>             exact (h0 cs fs hall0).symm
>           · have hreq : r = (⟨r.val - 1, by omega⟩ : Fin Q).succ := Fin.ext (by simp [Fin.succ]; omega)
>             rw [hreq]
>             have hci := hcomb ⟨r.val - 1, by omega⟩
>             dsimp only at hci
>             rw [hci]
>             have hzip : ∀ (cs : List K) (gs : List (Fin (Q + 1) → K)) (i : Fin Q),
>                 ((cs.zip (gs.map (fun g j => g j.succ))).map (fun p => p.1 * p.2 i)) =
>                 ((cs.zip gs).map (fun p => p.1 * p.2 i.succ)) := by
>               intro cs
>               induction cs with
>               | nil => intro _ _; rfl
>               | cons c cs ihc =>
>                 intro gs i
>                 match gs with
>                 | [] => rfl
>                 | g :: gs' => simp [ihc]
>             rw [hzip]
>         obtain ⟨v', hv', hfv'⟩ := ih (fs.map (fun g i => g i.succ)) (fun i => f i.succ) hntail
>         refine ⟨fun r => if h : r.val = 0 then 0 else v' ⟨r.val - 1, by omega⟩, ?_, ?_⟩
>         · intro g hg
>           unfold evalForm
>           rw [finSum_succ]
>           simp only [dite_true, mul_zero, OrderedField.zero_add]
>           have hcongr : finSum (fun i : Fin Q =>
>               g i.succ * (if h : i.succ.val = 0 then 0 else v' ⟨i.succ.val - 1, by omega⟩)) =
>               evalForm (fun i : Fin Q => g i.succ) v' := by
>             unfold evalForm; apply finSum_congr; intro i
>             have hnz : ¬ (i.val + 1 = 0) := by omega
>             simp only [Fin.succ, hnz, dite_false]
>             congr 2
>           rw [hcongr]
>           exact hv' (fun i => g i.succ) (List.mem_map_of_mem hg)
>         · unfold evalForm
>           rw [finSum_succ]
>           simp only [dite_true, mul_zero, OrderedField.zero_add]
>           have hcongr : finSum (fun i : Fin Q =>
>               f i.succ * (if h : i.succ.val = 0 then 0 else v' ⟨i.succ.val - 1, by omega⟩)) =
>               evalForm (fun i : Fin Q => f i.succ) v' := by
>             unfold evalForm; apply finSum_congr; intro i
>             have hnz : ¬ (i.val + 1 = 0) := by omega
>             simp only [Fin.succ, hnz, dite_false]
>             congr 2
>           rw [hcongr]; exact hfv'
>       · -- f 0 ≠ 0 and all g 0 = 0: take v = e_0
>         refine ⟨coordForm ⟨0, Nat.zero_lt_succ Q⟩, ?_, ?_⟩
>         · intro g hg
>           rw [evalForm_coordForm_right]
>           exact hall0 g hg
>         · rw [evalForm_coordForm_right]; exact hf0
>     · -- Some g₀ ∈ fs has g₀ 0 ≠ 0
>       have hex : ∃ g₀ ∈ fs, g₀ ⟨0, Nat.zero_lt_succ Q⟩ ≠ 0 :=
>         Classical.byContradiction (fun h => hall0 (fun g hg =>
>           Classical.byContradiction (fun hne => h ⟨g, hg, hne⟩)))
>       obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ := hex
>       let elim : (Fin (Q + 1) → K) → (Fin Q → K) :=
>         fun h i => h i.succ - (h ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ i.succ
>       have hnelim : ¬ InSpan (elim f) (fs.map elim) := by
>         intro ⟨cs, hlen, hcomb⟩
>         apply hf
>         -- First show `fun r => f r - (f 0 / g₀ 0) * g₀ r` is in span of fs
>         have hlin : InSpan (fun r => f r - (f ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r) fs := by
>           have hsub_span : ∀ (cs : List K) (gs : List (Fin (Q + 1) → K)),
>               cs.length = gs.length → (∀ g ∈ gs, g ∈ fs) →
>               InSpan (fun r => listSum ((cs.zip gs).map
>                 (fun p => p.1 * (p.2 r - (p.2 ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r)))) fs := by
>             intro cs
>             induction cs with
>             | nil => intro _ _ _; exact inSpan_zero fs
>             | cons c cs ihc =>
>               intro gs hlen hgs
>               match gs with
>               | [] => simp at hlen
>               | g :: gs' =>
>                 simp only [List.zip_cons_cons, List.map_cons, listSum]
>                 apply inSpan_add
>                 · apply inSpan_smul
>                   have h1 := inSpan_self (hgs g (List.mem_cons_self ..))
>                   have h2 := inSpan_smul (-(g ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩))
>                     (inSpan_self hg₀_mem)
>                   have hsum := inSpan_add h1 h2
>                   have heq : (fun r => g r + -(g ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r) =
>                       (fun r => g r - (g ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r) := by
>                     funext r; rw [neg_mul, ← OrderedField.sub_eq_add_neg]
>                   rw [← heq]; exact hsum
>                 · exact ihc gs' (by simp at hlen; exact hlen)
>                     (fun h hh => hgs h (List.mem_cons_of_mem g hh))
>           have hraw := hsub_span cs fs (by simp at hlen; exact hlen) (fun _ h => h)
>           have heq : (fun r => f r - (f ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r) =
>               (fun r => listSum ((cs.zip fs).map
>                 (fun p => p.1 * (p.2 r - (p.2 ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r)))) := by
>             funext r
>             by_cases hr : r.val = 0
>             · have hr0 : r = ⟨0, Nat.zero_lt_succ Q⟩ := Fin.ext hr
>               subst hr0
>               rw [OrderedField.div_mul_cancel _ _ hg₀_ne, sub_self]
>               have h0 : ∀ (cs : List K) (gs : List (Fin (Q + 1) → K)),
>                   listSum ((cs.zip gs).map (fun p => p.1 *
>                     (p.2 ⟨0, Nat.zero_lt_succ Q⟩ - (p.2 ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ ⟨0, Nat.zero_lt_succ Q⟩))) = 0 := by
>                 intro cs
>                 induction cs with
>                 | nil => intro _; rfl
>                 | cons c cs ihc =>
>                   intro gs
>                   match gs with
>                   | [] => rfl
>                   | g :: gs' =>
>                     simp only [List.zip_cons_cons, List.map_cons, listSum]
>                     rw [OrderedField.div_mul_cancel _ _ hg₀_ne, sub_self, mul_zero, OrderedField.zero_add]
>                     exact ihc gs'
>               exact (h0 cs fs).symm
>             · have hreq : r = (⟨r.val - 1, by omega⟩ : Fin Q).succ := Fin.ext (by simp [Fin.succ]; omega)
>               rw [hreq]
>               have hci := hcomb ⟨r.val - 1, by omega⟩
>               have hzip : ∀ (cs : List K) (gs : List (Fin (Q + 1) → K)) (i : Fin Q),
>                   ((cs.zip (gs.map elim)).map (fun p => p.1 * p.2 i)) =
>                   ((cs.zip gs).map (fun p => p.1 * elim p.2 i)) := by
>                 intro cs
>                 induction cs with
>                 | nil => intro _ _; rfl
>                 | cons c cs ihc =>
>                   intro gs i
>                   match gs with
>                   | [] => rfl
>                   | g :: gs' => simp [ihc]
>               rw [hzip] at hci
>               exact hci
>           rw [heq]; exact hraw
>         have hadd := inSpan_add hlin
>           (inSpan_smul (f ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) (inSpan_self hg₀_mem))
>         have hf_eq : (fun r => (f r - (f ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r) +
>             (f ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) * g₀ r) = f := by
>           funext r
>           rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
>               OrderedField.add_comm (-_), OrderedField.add_neg_cancel, add_zero]
>         rw [← hf_eq]; exact hadd
>       obtain ⟨v', hv', hfv'⟩ := ih (fs.map elim) (elim f) hnelim
>       let v₀ : K := -(finSum (fun i : Fin Q => g₀ i.succ * v' i)) / g₀ ⟨0, Nat.zero_lt_succ Q⟩
>       let v : Fin (Q + 1) → K := fun r => if h : r.val = 0 then v₀ else v' ⟨r.val - 1, by omega⟩
>       have heval_v : ∀ h : Fin (Q + 1) → K, evalForm h v = evalForm (elim h) v' := by
>         intro h
>         unfold evalForm
>         rw [finSum_succ]
>         have hv_zero : v ⟨0, Nat.zero_lt_succ Q⟩ = v₀ := rfl
>         have hv_succ : ∀ i : Fin Q, v i.succ = v' i := by
>           intro i
>           have hnz : ¬ (i.val + 1 = 0) := by omega
>           simp only [v, Fin.succ, hnz, dite_false]
>           congr 1
>         rw [hv_zero, finSum_congr (fun i => by rw [hv_succ i])]
>         -- Expand evalForm (elim h) v'
>         have hexp : finSum (fun i : Fin Q => elim h i * v' i) =
>             finSum (fun i : Fin Q => h i.succ * v' i) -
>             (h ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) *
>               finSum (fun i : Fin Q => g₀ i.succ * v' i) := by
>           rw [finSum_congr (fun i => sub_mul _ _ (v' i)), finSum_sub,
>               ← finSum_mul_left]
>           congr 1; apply finSum_congr; intro i; rw [OrderedField.mul_assoc]
>         rw [hexp]
>         have hterm0 : h ⟨0, Nat.zero_lt_succ Q⟩ * v₀ =
>             -((h ⟨0, Nat.zero_lt_succ Q⟩ / g₀ ⟨0, Nat.zero_lt_succ Q⟩) *
>               finSum (fun i : Fin Q => g₀ i.succ * v' i)) := by
>           apply mul_right_cancel hg₀_ne
>           simp only [v₀]
>           rw [OrderedField.mul_assoc, OrderedField.div_mul_cancel _ _ hg₀_ne, mul_neg,
>               neg_mul, OrderedField.mul_assoc,
>               OrderedField.mul_comm (finSum _) (g₀ ⟨0, Nat.zero_lt_succ Q⟩),
>               ← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ _ hg₀_ne]
>         rw [hterm0, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg]
>       refine ⟨v, fun g hg => ?_, ?_⟩
>       · rw [heval_v g]; exact hv' (elim g) (List.mem_map_of_mem hg)
>       · rw [heval_v f]; exact hfv'
> where
>   evalForm_coordForm_right {Q : Nat} (f : Fin Q → K) (l : Fin Q) :
>       evalForm f (coordForm l) = f l := by
>     unfold evalForm coordForm
>     rw [finSum_congr (fun r => OrderedField.mul_comm (f r) (ind r l))]
>     exact listSum_finRange_ind_mul l f
> 
> /-- **Finite hyperplane avoidance on a subspace**: if none of `h ∈ hs` lies in `span(fs)`,
>     there exists a single vector `v ∈ ⋂_{g ∈ fs} ker(g)` with `evalForm h v ≠ 0` for all `h ∈ hs`. -/
> 
> theorem exists_ker_avoiding_all {Q : Nat} (fs hs : List (Fin Q → K))
>     (havoid : ∀ h ∈ hs, ¬ InSpan h fs) :
>     ∃ v : Fin Q → K, (∀ g ∈ fs, evalForm g v = 0) ∧ (∀ h ∈ hs, evalForm h v ≠ 0) := by
>   induction hs with
>   | nil =>
>     exact ⟨fun _ => 0, fun g _ => evalForm_zero_right g, fun _ h => by cases h⟩
>   | cons h₀ hs ih =>
>     obtain ⟨v, hv_ker, hv_ne⟩ := ih (fun h hh => havoid h (List.mem_cons_of_mem h₀ hh))
>     obtain ⟨w, hw_ker, hw_ne⟩ := not_inSpan_exists_ker fs h₀ (havoid h₀ (List.mem_cons_self ..))
>     -- Among s = 0, 1, ..., hs.length + 1, at least one avoids h₀ :: hs
>     -- because each h ∈ h₀ :: hs vanishes on v + (natCastK s) * w for at most ONE s.
>     have huniq : ∀ (h : Fin Q → K),
>         (evalForm h v ≠ 0 ∨ evalForm h w ≠ 0) →
>         ∀ s₁ s₂ : Nat,
>           evalForm h (fun r => v r + natCastK s₁ * w r) = 0 →
>           evalForm h (fun r => v r + natCastK s₂ * w r) = 0 → s₁ = s₂ := by
>       intro h hne s₁ s₂ h1 h2
>       rw [evalForm_add_right, evalForm_smul_right] at h1 h2
>       apply Classical.byContradiction
>       intro hne_s
>       have hdiff : (natCastK (K := K) s₁ - natCastK s₂) * evalForm h w = 0 := by
>         rw [sub_mul]
>         have : (evalForm h v + natCastK s₁ * evalForm h w) -
>                (evalForm h v + natCastK s₂ * evalForm h w) = 0 := by rw [h1, h2, sub_self]
>         have hsimp : (evalForm h v + natCastK s₁ * evalForm h w) -
>                      (evalForm h v + natCastK s₂ * evalForm h w) =
>                      natCastK s₁ * evalForm h w - natCastK s₂ * evalForm h w := by
>           rw [OrderedField.sub_eq_add_neg, neg_add_K,
>               OrderedField.add_assoc (evalForm h v),
>               ← OrderedField.add_assoc (natCastK s₁ * evalForm h w) (-(evalForm h v)),
>               OrderedField.add_comm (natCastK s₁ * evalForm h w) (-(evalForm h v)),
>               OrderedField.add_assoc (-(evalForm h v)),
>               ← OrderedField.add_assoc (evalForm h v) (-(evalForm h v)),
>               OrderedField.add_neg_cancel, OrderedField.zero_add,
>               ← OrderedField.sub_eq_add_neg]
>         rw [← hsimp]; exact this
>       have hsub_ne : natCastK (K := K) s₁ - natCastK s₂ ≠ 0 :=
>         fun h0 => natCastK_ne_of_ne hne_s (sub_eq_zero_iff.1 h0)
>       rcases mul_eq_zero_iff.1 hdiff with hbad | hhw0
>       · exact hsub_ne hbad
>       · rw [hhw0, mul_zero, add_zero] at h1
>         rcases hne with hfv | hfw
>         · exact hfv h1
>         · exact hfw hhw0
>     -- Pigeonhole on List.range (hs.length + 2)
>     have hpigeon : ∀ (bad : List (Fin Q → K)) (cands : List Nat),
>         cands.Nodup → bad.length < cands.length →
>         (∀ h ∈ bad, evalForm h v ≠ 0 ∨ evalForm h w ≠ 0) →
>         ∃ s ∈ cands, ∀ h ∈ bad, evalForm h (fun r => v r + natCastK s * w r) ≠ 0 := by
>       intro bad
>       induction bad with
>       | nil =>
>         intro cands _ hlen _
>         match cands with
>         | [] => simp at hlen
>         | s :: _ => exact ⟨s, List.mem_cons_self .., fun _ h => by cases h⟩
>       | cons b bs ihb =>
>         intro cands hnd hlen hok
>         by_cases hex : ∃ s ∈ cands, evalForm b (fun r => v r + natCastK s * w r) = 0
>         · obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := hex
>           let cands' := cands.filter (fun s => s != s₀)
>           have hnd' : cands'.Nodup := List.Pairwise.filter _ hnd
>           have hlen' : bs.length < cands'.length := by
>             have hrem : (cands.filter (fun s => s != s₀)).length + 1 = cands.length := by
>               clear ihb hok hlen hs₀_zero hnd' cands'
>               induction cands with
>               | nil => cases hs₀_mem
>               | cons c cs ihc =>
>                 rw [List.nodup_cons] at hnd
>                 simp only [List.filter_cons]
>                 cases hs₀_mem with
>                 | head =>
>                   have hfilt : cs.filter (fun s => s != s₀) = cs :=
>                     List.filter_eq_self.2 (fun x hx => by simp; exact fun heq => hnd.1 (heq ▸ hx))
>                   simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hfilt, List.length_cons]
>                 | tail _ hm =>
>                   have hne : c ≠ s₀ := fun heq => hnd.1 (heq ▸ hm)
>                   have hb : (c != s₀) = true := by simp [hne]
>                   simp only [hb, ite_true, List.length_cons]
>                   have := ihc hnd.2 hm
>                   omega
>             simp only [List.length_cons] at hlen
>             change bs.length < (cands.filter (fun s => s != s₀)).length
>             omega
>           obtain ⟨s, hs_mem, hs_good⟩ := ihb cands' hnd' hlen'
>             (fun h hh => hok h (List.mem_cons_of_mem b hh))
>           have hs_in : s ∈ cands := (List.mem_filter.1 hs_mem).1
>           have hs_ne : s ≠ s₀ := by
>             have := (List.mem_filter.1 hs_mem).2; simpa using this
>           refine ⟨s, hs_in, fun h hh => ?_⟩
>           cases hh with
>           | head =>
>             intro hzero
>             exact hs_ne (huniq b (hok b (List.mem_cons_self ..)) s s₀ hzero hs₀_zero)
>           | tail _ hm => exact hs_good h hm
>         · -- No s ∈ cands kills b; still need to avoid bs!
>           obtain ⟨s', hs'_mem, hs'_good⟩ := ihb cands hnd
>             (by simp only [List.length_cons] at hlen; omega)
>             (fun h hh => hok h (List.mem_cons_of_mem b hh))
>           refine ⟨s', hs'_mem, fun h hh => ?_⟩
>           cases hh with
>           | head => exact fun hzero => hex ⟨s', hs'_mem, hzero⟩
>           | tail _ hm => exact hs'_good h hm
>     obtain ⟨s, _, hs_good⟩ := hpigeon (h₀ :: hs) (List.range (hs.length + 2))
>       List.nodup_range (by simp) (fun h hh => by
>         cases hh with
>         | head => exact Or.inr hw_ne
>         | tail _ hm => exact Or.inl (hv_ne h hm))
>     refine ⟨fun r => v r + natCastK s * w r, fun g hg => ?_, hs_good⟩
>     rw [evalForm_add_right, evalForm_smul_right, hv_ker g hg, hw_ker g hg, mul_zero, add_zero]
> 
> end LinearAlgebra
> 
> /-! ## Section 4: C05 Part (i) — Explicit Normalized Witness Satisfying Condition (G) -/
> 
> section Witness
> 
> variable {K : Type} [OrderedField K]
> 
> /-- Distinct positive base-`(T+1)` witness node `X_{t,l} = 2^{(t+1) + l*(T+1)}`.
>     It is meant to match the normalized `LinearSpec` with one covariate, `x_t = t + 1`,
>     `β_r = r * log 2`, `γ_{r,l} = l * (T + 1) * β_r` (0-based, so `β_0 = γ_{0,l} = γ_{r,0} = 0`).
>     That match is not proved in this file; see `Genericity.exists_param_witness`. -/
> 
> def witnessNode (Q T : Nat) (t : Fin T) (l : Fin Q) : K :=
>   twoPow ((t.val + 1) + l.val * (T + 1))
> 
> theorem witnessNode_pos (Q T : Nat) (t : Fin T) (l : Fin Q) :
>     0 < witnessNode (K := K) Q T t l :=
>   twoPow_pos _
> 
> theorem witnessNode_inj {Q T : Nat} {t₁ t₂ : Fin T} {l₁ l₂ : Fin Q}
>     (h : witnessNode (K := K) Q T t₁ l₁ = witnessNode Q T t₂ l₂) :
>     t₁ = t₂ ∧ l₁ = l₂ := by
>   have hexp : (t₁.val + 1) + l₁.val * (T + 1) = (t₂.val + 1) + l₂.val * (T + 1) := by
>     apply Classical.byContradiction
>     intro hne
>     exact twoPow_ne_of_ne hne h
>   have ht1 := t₁.isLt
>   have ht2 := t₂.isLt
>   have hl : l₁.val = l₂.val := by
>     apply Classical.byContradiction
>     intro hne
>     rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
>     · have : (l₁.val + 1) * (T + 1) ≤ l₂.val * (T + 1) :=
>         Nat.mul_le_mul_right (T + 1) hlt
>       rw [Nat.succ_mul] at this; omega
>     · have : (l₂.val + 1) * (T + 1) ≤ l₁.val * (T + 1) :=
>         Nat.mul_le_mul_right (T + 1) hgt
>       rw [Nat.succ_mul] at this; omega
>   constructor
>   · exact Fin.ext (by rw [hl] at hexp; omega)
>   · exact Fin.ext hl
> 
> /-- Explicit positive MNL weights for the Vandermonde witness: `w_t(r, l) = X_{t,l}^r`. -/
> 
> def witnessWeights (K : Type) [OrderedField K] (Q T : Nat) : MNLWeights K Q T where
>   w := fun t r l => powK (witnessNode Q T t l) r.val
>   w_pos := fun t r l => powK_pos (witnessNode_pos Q T t l) r.val
> 
> theorem evalForm_witness_polyToVec {Q T : Nat} (p : List K) (hp : p.length ≤ Q)
>     (t : Fin T) (l : Fin Q) :
>     evalForm (linForm (witnessWeights K Q T) t l) (polyToVec p) =
>       polyEval p (witnessNode Q T t l) :=
>   evalForm_vandermonde_polyToVec p hp (witnessNode Q T t l)
> 
> theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
>     {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
>   induction l generalizing i j with
>   | nil => simp at hi
>   | cons x xs ih =>
>     rw [List.nodup_cons] at hnd
>     match i, j with
>     | 0, 0 => rfl
>     | 0, j + 1 =>
>       simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
>       exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) hnd.1
>     | i + 1, 0 =>
>       simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
>       exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd.1
>     | i + 1, j + 1 =>
>       simp only [List.getElem_cons_succ] at heq
>       exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)
> 
> /-- **C05 Part (i), witness**: For all `Q ≥ 2`, `T ≥ 1`, and ALL initial conditions `y₀ : Fin Q`,
>     the explicit weights `witnessWeights K Q T` satisfy `ConditionG`. This is a statement about one
>     weight array per `(Q, T)`, not about generic parameters (for those see
>     `Genericity.ae_conditionG`). -/
> 
> theorem witness_satisfies_ConditionG (K : Type) [OrderedField K] (Q T : Nat)
>     (hQ : 2 ≤ Q) (_hT : 1 ≤ T) (y₀ : Fin Q) :
>     ConditionG (witnessWeights K Q T) y₀ where
>   indep := by
>     intro P hPlen cs hcs_len hzero c hc
>     -- For each index i < P.poles.length, build polyOfRoots of all OTHER nodes in P.poles
>     have hall : ∀ (i : Nat) (hi : i < cs.length), cs[i]'hi = 0 := by
>       intro i hi
>       have hip : i < P.poles.length := by
>         rw [hcs_len, LabelledSet.forms, List.length_map] at hi; exact hi
>       let pi := P.poles[i]'hip
>       let others := P.poles.eraseIdx i
>       let roots : List K := others.map (fun p => witnessNode Q T p.1 p.2)
>       let poly := polyOfRoots roots
>       have hpoly_len : poly.length ≤ Q := by
>         rw [length_polyOfRoots, List.length_map, List.length_eraseIdx_of_lt hip]
>         omega
>       let v : Fin Q → K := polyToVec poly
>       -- Evaluate ∑ cs_j * (evalForm f_j v) = 0
>       have hsum0 : listSum ((cs.zip (P.forms (witnessWeights K Q T))).map
>           (fun p => p.1 * evalForm p.2 v)) = 0 := by
>         have h1 : finSum (fun r => listSum ((cs.zip (P.forms (witnessWeights K Q T))).map
>             (fun p => p.1 * p.2 r)) * v r) = 0 := by
>           rw [finSum_congr (fun r => by rw [hzero r, zero_mul])]; exact finSum_zero
>         have haux : ∀ (as : List K) (fs : List (Fin Q → K)),
>             finSum (fun r => listSum ((as.zip fs).map (fun p => p.1 * p.2 r)) * v r) =
>             listSum ((as.zip fs).map (fun p => p.1 * evalForm p.2 v)) := by
>           intro as
>           induction as with
>           | nil => intro _; simp [listSum, zero_mul, finSum_zero]
>           | cons a as iha =>
>             intro fs
>             match fs with
>             | [] => simp [listSum, zero_mul, finSum_zero]
>             | f :: fs' =>
>               simp only [List.zip_cons_cons, List.map_cons, listSum]
>               rw [finSum_congr (fun r => right_distrib _ _ (v r)), finSum_add, iha]
>               congr 1
>               unfold evalForm; rw [← finSum_mul_left]
>               apply finSum_congr; intro r; rw [OrderedField.mul_assoc]
>         rw [← haux]; exact h1
>       -- Each j ≠ i has evalForm f_j v = 0, while j = i has evalForm f_i v ≠ 0
>       have hPnd : P.poles.Nodup :=
>         P.sorted.imp (fun h heq => by subst heq; omega)
>       have heval_p : ∀ p : Fin T × Fin Q,
>           evalForm (linForm (witnessWeights K Q T) p.1 p.2) v =
>           listProd (roots.map (fun a => witnessNode Q T p.1 p.2 - a)) := by
>         intro p
>         exact (evalForm_vandermonde_polyToVec poly hpoly_len (witnessNode Q T p.1 p.2)).trans
>           (polyEval_polyOfRoots roots _)
>       have hpi_ne : evalForm (linForm (witnessWeights K Q T) pi.1 pi.2) v ≠ 0 := by
>         rw [heval_p]
>         apply listProd_ne_zero
>         intro a ha
>         rw [List.mem_map] at ha
>         obtain ⟨q, hq_mem, rfl⟩ := ha
>         intro h0
>         have heq := sub_eq_zero_iff.1 h0
>         have ⟨ht, hl⟩ := witnessNode_inj heq
>         have hqp : pi = q := Prod.ext ht hl
>         -- Contradicts P.poles.Nodup since q ∈ P.poles.eraseIdx i and pi = P.poles[i]
>         have hidx : ∃ j, ∃ (hj : j < P.poles.length), j ≠ i ∧ P.poles[j]'hj = q := by
>           obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hq_mem
>           rw [List.length_eraseIdx_of_lt hip] at hk
>           by_cases hki : k < i
>           · refine ⟨k, by omega, by omega, ?_⟩
>             rw [List.getElem_eraseIdx_of_lt _ hki] at hkq; exact hkq
>           · refine ⟨k + 1, by omega, by omega, ?_⟩
>             rw [List.getElem_eraseIdx_of_ge _ (by omega)] at hkq; exact hkq
>         obtain ⟨j, hj, hji, hjq⟩ := hidx
>         have heq_ij : P.poles[i]'hip = P.poles[j]'hj := hqp.trans hjq.symm
>         exact hji (nodup_getElem_inj hPnd hip hj heq_ij).symm
>       -- Now extract cs[i] * evalForm f_i v = 0 from hsum0
>       have hpick : ∀ (as : List K) (ps : List (Fin T × Fin Q)) (idx : Nat)
>           (h1 : as.length = ps.length) (h2 : idx < as.length)
>           (hother : ∀ (j : Nat) (hj : j < ps.length), j ≠ idx →
>             evalForm (linForm (witnessWeights K Q T) (ps[j]'hj).1 (ps[j]'hj).2) v = 0),
>           listSum ((as.zip (ps.map (fun p => linForm (witnessWeights K Q T) p.1 p.2))).map
>             (fun p => p.1 * evalForm p.2 v)) =
>           as[idx]'h2 * evalForm (linForm (witnessWeights K Q T) (ps[idx]'(by omega)).1 (ps[idx]'(by omega)).2) v := by
>         intro as
>         induction as with
>         | nil => intro _ _ _ h2 _; simp at h2
>         | cons a as iha =>
>           intro ps idx h1 h2 hother
>           match ps with
>           | [] => simp at h1
>           | p :: ps' =>
>             simp only [List.map_cons, List.zip_cons_cons, listSum]
>             match idx with
>             | 0 =>
>               have hrest : listSum ((as.zip (ps'.map (fun p => linForm (witnessWeights K Q T) p.1 p.2))).map
>                   (fun p => p.1 * evalForm p.2 v)) = 0 := by
>                 have hzero_rest : ∀ (bs : List K) (qs : List (Fin T × Fin Q)),
>                     bs.length = qs.length →
>                     (∀ q ∈ qs, evalForm (linForm (witnessWeights K Q T) q.1 q.2) v = 0) →
>                     listSum ((bs.zip (qs.map (fun p => linForm (witnessWeights K Q T) p.1 p.2))).map
>                       (fun p => p.1 * evalForm p.2 v)) = 0 := by
>                   intro bs
>                   induction bs with
>                   | nil => intro _ _ _; rfl
>                   | cons b bs ihb =>
>                     intro qs hl hq0
>                     match qs with
>                     | [] => simp at hl
>                     | q :: qs' =>
>                       simp only [List.map_cons, List.zip_cons_cons, listSum,
>                           hq0 q (List.mem_cons_self ..), mul_zero, OrderedField.zero_add]
>                       exact ihb qs' (by simp at hl; exact hl)
>                         (fun x hx => hq0 x (List.mem_cons_of_mem q hx))
>                 apply hzero_rest as ps' (by simp at h1; exact h1)
>                 intro q hq
>                 obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
>                 exact hother (j + 1) (by simp; omega) (by omega)
>               rw [hrest, add_zero]; rfl
>             | idx + 1 =>
>               have h0 := hother 0 (by simp) (by omega)
>               simp only [List.getElem_cons_zero] at h0
>               rw [h0, mul_zero, OrderedField.zero_add]
>               exact iha ps' idx (by simp at h1; exact h1) (by simp at h2; omega)
>                 (fun j hj hne => hother (j + 1) (by simp; omega) (by omega))
>       have hzero_other : ∀ (j : Nat) (hj : j < P.poles.length), j ≠ i →
>           evalForm (linForm (witnessWeights K Q T) (P.poles[j]'hj).1 (P.poles[j]'hj).2) v = 0 := by
>         intro j hj hji
>         rw [heval_p]
>         have hmem_other : P.poles[j]'hj ∈ others := by
>           by_cases hlt : j < i
>           · have h1 : j < others.length := by rw [List.length_eraseIdx_of_lt hip]; omega
>             have h2 := List.getElem_eraseIdx_of_lt (l := P.poles) (i := i) (j := j) (by rw [List.length_eraseIdx_of_lt hip]; omega) hlt
>             rw [← h2]; exact List.getElem_mem h1
>           · have h1 : j - 1 < others.length := by rw [List.length_eraseIdx_of_lt hip]; omega
>             have h2 := List.getElem_eraseIdx_of_ge (l := P.poles) (i := i) (j := j - 1) (by rw [List.length_eraseIdx_of_lt hip]; omega) (by omega)
>             have hj_eq : j - 1 + 1 = j := by omega
>             simp only [hj_eq] at h2
>             rw [← h2]; exact List.getElem_mem h1
>         have hroot_mem : witnessNode (K := K) Q T (P.poles[j]'hj).1 (P.poles[j]'hj).2 ∈ roots :=
>           List.mem_map_of_mem hmem_other
>         have hprod0 : ∀ (l : List K) (x : K), x ∈ l → listProd (l.map (fun a => x - a)) = 0 := by
>           intro l x hx
>           induction l with
>           | nil => cases hx
>           | cons y ys ihy =>
>             simp only [List.map_cons, listProd]
>             cases hx with
>             | head => rw [sub_self, zero_mul]
>             | tail _ hm => rw [ihy hm, mul_zero]
>         exact hprod0 roots _ hroot_mem
>       have hcs_mul := hpick cs P.poles i (by rw [hcs_len, LabelledSet.forms, List.length_map]) hi hzero_other
>       unfold LabelledSet.forms at hsum0
>       rw [hsum0] at hcs_mul
>       rcases mul_eq_zero_iff.1 hcs_mul.symm with h0 | hbad
>       · exact h0
>       · exact absurd hbad hpi_ne
>     obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
>     exact hall i hi
>   first := by
>     intro P hPlen t ht0
>     let roots : List K := P.poles.map (fun p => witnessNode Q T p.1 p.2)
>     let poly := polyOfRoots roots
>     have hpoly_len : poly.length ≤ Q := by
>       rw [length_polyOfRoots, List.length_map]; omega
>     let v : Fin Q → K := polyToVec poly
>     apply not_inSpan_of_sep v
>     · intro g hg
>       rw [LabelledSet.forms, List.mem_map] at hg
>       obtain ⟨p, hp, rfl⟩ := hg
>       rw [evalForm_witness_polyToVec poly hpoly_len, polyEval_polyOfRoots]
>       have hmem : witnessNode (K := K) Q T p.1 p.2 ∈ roots := List.mem_map_of_mem hp
>       have hprod0 : ∀ (l : List K) (x : K), x ∈ l → listProd (l.map (fun a => x - a)) = 0 := by
>         intro l x hx
>         induction l with
>         | nil => cases hx
>         | cons y ys ihy =>
>           simp only [List.map_cons, listProd]
>           cases hx with
>           | head => rw [sub_self, zero_mul]
>           | tail _ hm => rw [ihy hm, mul_zero]
>       exact hprod0 roots _ hmem
>     · rw [evalForm_witness_polyToVec poly hpoly_len, polyEval_polyOfRoots]
>       apply listProd_ne_zero
>       intro a ha
>       rw [List.mem_map] at ha
>       obtain ⟨p, hp, rfl⟩ := ha
>       intro h0
>       have ⟨ht, _⟩ := witnessNode_inj (sub_eq_zero_iff.1 h0)
>       exact P.period_ne_zero p hp (ht ▸ ht0)
>   other := by
>     intro P hPlen t l _ hnotmem
>     let roots : List K := P.poles.map (fun p => witnessNode Q T p.1 p.2)
>     let poly := polyOfRoots roots
>     have hpoly_len : poly.length ≤ Q := by
>       rw [length_polyOfRoots, List.length_map]; omega
>     let v : Fin Q → K := polyToVec poly
>     apply not_inSpan_of_sep v
>     · intro g hg
>       rw [LabelledSet.forms, List.mem_map] at hg
>       obtain ⟨p, hp, rfl⟩ := hg
>       rw [evalForm_witness_polyToVec poly hpoly_len, polyEval_polyOfRoots]
>       have hmem : witnessNode (K := K) Q T p.1 p.2 ∈ roots := List.mem_map_of_mem hp
>       have hprod0 : ∀ (l : List K) (x : K), x ∈ l → listProd (l.map (fun a => x - a)) = 0 := by
>         intro l x hx
>         induction l with
>         | nil => cases hx
>         | cons y ys ihy =>
>           simp only [List.map_cons, listProd]
>           cases hx with
>           | head => rw [sub_self, zero_mul]
>           | tail _ hm => rw [ihy hm, mul_zero]
>       exact hprod0 roots _ hmem
>     · rw [evalForm_witness_polyToVec poly hpoly_len, polyEval_polyOfRoots]
>       apply listProd_ne_zero
>       intro a ha
>       rw [List.mem_map] at ha
>       obtain ⟨p, hp, rfl⟩ := ha
>       intro h0
>       have ⟨ht, hl⟩ := witnessNode_inj (sub_eq_zero_iff.1 h0)
>       exact hnotmem (by rw [ht, hl]; exact hp)
>   coord := by
>     intro P hPlen l
>     -- Pad P's nodes with (Q - 1 - |P|) extra positive nodes 2^1, ..., 2^{Q-1-|P|} to length Q - 1
>     let extra : List K := (List.range (Q - 1 - P.poles.length)).map (fun k => twoPow (k + 1))
>     let roots : List K := P.poles.map (fun p => witnessNode Q T p.1 p.2) ++ extra
>     let poly := polyOfRoots roots
>     have hroots_len : roots.length = Q - 1 := by
>       simp only [roots, extra, List.length_append, List.length_map, List.length_range]
>       omega
>     have hpoly_len : poly.length = Q := by
>       rw [length_polyOfRoots, hroots_len]; omega
>     let v : Fin Q → K := polyToVec poly
>     apply not_inSpan_of_sep v
>     · intro g hg
>       rw [LabelledSet.forms, List.mem_map] at hg
>       obtain ⟨p, hp, rfl⟩ := hg
>       rw [evalForm_witness_polyToVec poly (by omega), polyEval_polyOfRoots]
>       have hmem : witnessNode (K := K) Q T p.1 p.2 ∈ roots :=
>         List.mem_append_left extra (List.mem_map_of_mem hp)
>       have hprod0 : ∀ (l : List K) (x : K), x ∈ l → listProd (l.map (fun a => x - a)) = 0 := by
>         intro l x hx
>         induction l with
>         | nil => cases hx
>         | cons y ys ihy =>
>           simp only [List.map_cons, listProd]
>           cases hx with
>           | head => rw [sub_self, zero_mul]
>           | tail _ hm => rw [ihy hm, mul_zero]
>       exact hprod0 roots _ hmem
>     · rw [evalForm_coordForm]
>       have hroots_pos : ∀ a ∈ roots, 0 < a := by
>         intro a ha
>         rcases List.mem_append.1 ha with h1 | h2
>         · rw [List.mem_map] at h1
>           obtain ⟨p, _, rfl⟩ := h1
>           exact witnessNode_pos Q T p.1 p.2
>         · rw [List.mem_map] at h2
>           obtain ⟨k, _, rfl⟩ := h2
>           exact twoPow_pos (k + 1)
>       have hl_lt : l.val < poly.length := by rw [hpoly_len]; exact l.isLt
>       have hget : v l = poly[l.val]'hl_lt := by
>         simp only [v, polyToVec, List.getD, List.getElem?_eq_getElem hl_lt, Option.getD_some]
>       rw [hget]
>       exact polyOfRoots_coeff_ne_zero roots hroots_pos l.val hl_lt
> 
> end Witness
> 
> /-! ## Section 5: C05 Part (ii') — Corrected Lemma A -/
> 
> section LemmaA
> 
> variable {K : Type} [TotalOrderedField K]
> 
> /-- The pole function `u_{P}(v) = ∏_{(t,l) ∈ P.poles} v_l / L_{t,l}(v)`. -/
> 
> def poleFunc {Q T : Nat} (M : MNLWeights K Q T) (P : LabelledSet Q T) (v : Fin Q → K) : K :=
>   listProd (P.poles.map (fun p => v p.2 / evalForm (linForm M p.1 p.2) v))
> 
> /-- All nonzero-period pole pairs `(t, l)` with `t ≥ 1` (0-based) and `l ∈ Fin Q`. -/
> 
> def allPolePairs (Q T : Nat) : List (Fin T × Fin Q) :=
>   ((List.finRange T).filter (fun t => t.val != 0)).flatMap
>     (fun t => (List.finRange Q).map (fun l => (t, l)))
> 
> theorem mem_allPolePairs {Q T : Nat} (p : Fin T × Fin Q) :
>     p ∈ allPolePairs Q T ↔ p.1.val ≠ 0 := by
>   simp only [allPolePairs, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
>       bne_iff_ne, ne_eq, List.mem_map]
>   constructor
>   · rintro ⟨a, ha, b, rfl⟩; exact ha
>   · intro hp; exact ⟨p.1, hp, p.2, rfl⟩
> 
> /-- Cleared-denominator polynomial numerator for a single term `u_P * N_P`:
>     `(∏_{p ∈ P.poles} v_{p.2}) * N_P(v) * (∏_{p ∈ allPolePairs \ P.poles} L_{p.1, p.2}(v))`. -/
> 
> def clearedTerm {Q T : Nat} (M : MNLWeights K Q T) (P : LabelledSet Q T)
>     (N : Fin Q → K) (v : Fin Q → K) : K :=
>   listProd (P.poles.map (fun p => v p.2)) *
>   evalForm N v *
>   listProd (((allPolePairs Q T).filter (fun p => p ∉ P.poles)).map
>     (fun p => evalForm (linForm M p.1 p.2) v))
> 
> /-- Product of all denominators `L_{t,l}(v)` for `t ≥ 1`. -/
> 
> def allPoleDenom {Q T : Nat} (M : MNLWeights K Q T) (v : Fin Q → K) : K :=
>   listProd ((allPolePairs Q T).map (fun p => evalForm (linForm M p.1 p.2) v))
> 
> theorem allPolePairs_nodup (Q T : Nat) : (allPolePairs Q T).Nodup := by
>   unfold allPolePairs
>   have h1 : ((List.finRange T).filter (fun t => t.val != 0)).Nodup :=
>     List.Pairwise.filter _ (List.nodup_finRange T)
>   generalize ((List.finRange T).filter (fun t => t.val != 0)) = ts at h1
>   induction ts with
>   | nil => simp
>   | cons t ts ih =>
>     rw [List.nodup_cons] at h1
>     simp only [List.flatMap_cons]
>     apply Perm.nodup_append_of_disjoint
>     · exact Perm.nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_finRange Q)
>     · exact ih h1.2
>     · intro x hx₁ hx₂
>       rw [List.mem_map] at hx₁
>       obtain ⟨l, _, rfl⟩ := hx₁
>       rw [List.mem_flatMap] at hx₂
>       obtain ⟨t', ht', hx₂'⟩ := hx₂
>       rw [List.mem_map] at hx₂'
>       obtain ⟨l', _, heq⟩ := hx₂'
>       exact h1.1 ((Prod.mk.inj heq).1 ▸ ht')
> 
> theorem allPoleDenom_split {Q T : Nat} (M : MNLWeights K Q T) (P : LabelledSet Q T)
>     (v : Fin Q → K) :
>     allPoleDenom M v =
>       listProd (P.poles.map (fun p => evalForm (linForm M p.1 p.2) v)) *
>       listProd (((allPolePairs Q T).filter (fun p => p ∉ P.poles)).map
>         (fun p => evalForm (linForm M p.1 p.2) v)) := by
>   have hPnd : P.poles.Nodup := P.sorted.imp (fun h heq => by subst heq; omega)
>   have hrest_nd : ((allPolePairs Q T).filter (fun p => p ∉ P.poles)).Nodup :=
>     List.Pairwise.filter _ (allPolePairs_nodup Q T)
>   have hperm : (allPolePairs Q T).Perm
>       (P.poles ++ (allPolePairs Q T).filter (fun p => p ∉ P.poles)) := by
>     rw [List.perm_ext_iff_of_nodup (allPolePairs_nodup Q T)]
>     · intro p
>       simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, mem_allPolePairs]
>       constructor
>       · intro hp
>         by_cases hm : p ∈ P.poles
>         · exact Or.inl hm
>         · exact Or.inr ⟨hp, hm⟩
>       · rintro (hm | ⟨hp, _⟩)
>         · exact P.period_ne_zero p hm
>         · exact hp
>     · apply Perm.nodup_append_of_disjoint hPnd hrest_nd
>       intro p hp hrest
>       have hnot : p ∉ P.poles := by simpa using (List.mem_filter.1 hrest).2
>       exact hnot hp
>   unfold allPoleDenom
>   have hprod_app : ∀ (l₁ l₂ : List K), listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
>     intro l₁ l₂
>     induction l₁ with
>     | nil => simp [listProd, OrderedField.one_mul]
>     | cons x xs ih => simp [listProd, ih, OrderedField.mul_assoc]
>   rw [listProd_perm (hperm.map _), List.map_append, hprod_app]
> 
> /-- Clearing denominators for a single term at `α : FixedEffect K Q`. -/
> 
> theorem clearedTerm_eq_poleFunc {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (P : LabelledSet Q T) (N : Fin Q → K)
>     (α : FixedEffect K Q) :
>     clearedTerm M P N α.η =
>       (poleFunc M P α.η * evalForm N α.η / stepDenom M α ⟨0, hT⟩ y₀) *
>       (stepDenom M α ⟨0, hT⟩ y₀ * allPoleDenom M α.η) := by
>   have hL1_ne : stepDenom M α ⟨0, hT⟩ y₀ ≠ 0 :=
>     OrderedField.pos_ne_zero _ (stepDenom_pos hQ M α ⟨0, hT⟩ y₀)
>   have hP_ne : ∀ p ∈ P.poles, evalForm (linForm M p.1 p.2) α.η ≠ 0 :=
>     fun p _ => OrderedField.pos_ne_zero _ (stepDenom_pos hQ M α p.1 p.2)
>   have hPprod_ne : listProd (P.poles.map (fun p => evalForm (linForm M p.1 p.2) α.η)) ≠ 0 :=
>     listProd_ne_zero _ _ hP_ne
>   rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel _ _ hL1_ne,
>       allPoleDenom_split M P α.η]
>   unfold poleFunc clearedTerm
>   rw [listProd_map_div _ _ _ hP_ne]
>   -- ((A / B) * N) * (B * C) = A * N * C
>   rw [OrderedField.mul_assoc (listProd (P.poles.map (fun p => α.η p.2)) / _) (evalForm N α.η),
>       OrderedField.mul_comm (evalForm N α.η),
>       ← OrderedField.mul_assoc (listProd (P.poles.map (fun p => α.η p.2)) / _),
>       ← OrderedField.mul_assoc (listProd (P.poles.map (fun p => α.η p.2)) / _),
>       OrderedField.div_mul_cancel _ _ hPprod_ne,
>       OrderedField.mul_assoc (listProd (P.poles.map (fun p => α.η p.2))),
>       OrderedField.mul_comm (evalForm N α.η) (listProd (((allPolePairs Q T).filter _).map _)),
>       ← OrderedField.mul_assoc]
> 
> /-- Any product of `d` linear forms evaluated along a line `s ↦ v + s • w` is a univariate
>     polynomial of length `≤ d + 1`. -/
> 
> theorem line_prod_linear_poly {Q : Nat} (fs : List (Fin Q → K)) (v w : Fin Q → K) :
>     ∃ p : List K, p.length ≤ fs.length + 1 ∧
>       ∀ s : K, listProd (fs.map (fun f => evalForm f (fun r => v r + s * w r))) = polyEval p s := by
>   induction fs with
>   | nil =>
>     exact ⟨[1], by simp, fun s => by simp [listProd, polyEval, mul_zero, add_zero]⟩
>   | cons f fs ih =>
>     obtain ⟨p, hplen, hp⟩ := ih
>     -- Multiply p(s) by (evalForm f v + s * evalForm f w)
>     let a := evalForm f v
>     let b := evalForm f w
>     let q := polyAdd (p.map (fun c => a * c)) (0 :: p.map (fun c => b * c))
>     have hq_len : q.length ≤ fs.length + 2 := by
>       have hlen : ∀ (l₁ l₂ : List K), (polyAdd l₁ l₂).length = max l₁.length l₂.length := by
>         intro l₁
>         induction l₁ with
>         | nil => intro l₂; simp [polyAdd]
>         | cons x xs ihx =>
>           intro l₂; match l₂ with | [] => simp [polyAdd] | y :: ys => simp [polyAdd, ihx]
>       simp only [q, hlen, List.length_cons, List.length_map]
>       omega
>     refine ⟨q, hq_len, fun s => ?_⟩
>     rw [List.map_cons, listProd, hp s]
>     simp only [q, polyEval_add, polyEval_map_mul, polyEval, OrderedField.zero_add,
>         evalForm_add_right, evalForm_smul_right, a, b]
>     rw [right_distrib, OrderedField.mul_assoc]
> 
> /-- Sum of univariate polynomials of bounded length. -/
> 
> theorem poly_sum_exists {α : Type} (l : List α) (d : Nat) (F : α → K → K)
>     (hF : ∀ x ∈ l, ∃ p : List K, p.length ≤ d ∧ ∀ s, F x s = polyEval p s) :
>     ∃ p : List K, p.length ≤ d ∧ ∀ s, listSum (l.map (fun x => F x s)) = polyEval p s := by
>   induction l with
>   | nil => exact ⟨[], by simp, fun _ => rfl⟩
>   | cons x xs ih =>
>     obtain ⟨p₁, hp₁, h1⟩ := hF x (List.mem_cons_self ..)
>     obtain ⟨p₂, hp₂, h2⟩ := ih (fun y hy => hF y (List.mem_cons_of_mem x hy))
>     have hlen : ∀ (l₁ l₂ : List K), (polyAdd l₁ l₂).length = max l₁.length l₂.length := by
>       intro l₁
>       induction l₁ with
>       | nil => intro l₂; simp [polyAdd]
>       | cons a as iha =>
>         intro l₂; match l₂ with | [] => simp [polyAdd] | b :: bs => simp [polyAdd, iha]
>     refine ⟨polyAdd p₁ p₂, by rw [hlen]; omega, fun s => ?_⟩
>     simp only [List.map_cons, listSum, polyEval_add, h1 s, h2 s]
> 
> /-- **Extension from `K_{>0}^Q` to `K^Q`**: if the cleared-denominator sum vanishes for all
>     strictly positive `α : FixedEffect K Q`, then it vanishes for ALL `v : Fin Q → K`. -/
> 
> theorem clearedSum_eq_zero_all {Q T : Nat} (M : MNLWeights K Q T)
>     (Ps : List (LabelledSet Q T)) (Ns : LabelledSet Q T → Fin Q → K)
>     (hpos : ∀ α : FixedEffect K Q,
>       listSum (Ps.map (fun P => clearedTerm M P (Ns P) α.η)) = 0) :
>     ∀ v : Fin Q → K, listSum (Ps.map (fun P => clearedTerm M P (Ns P) v)) = 0 := by
>   intro v
>   let w : Fin Q → K := fun _ => 1
>   -- Degree bound D = Q * T + 2
>   let D : Nat := (allPolePairs Q T).length + 2
>   have hpoly : ∃ p : List K, p.length ≤ D ∧
>       ∀ s : K, listSum (Ps.map (fun P => clearedTerm M P (Ns P) (fun r => v r + s * w r))) =
>         polyEval p s := by
>     apply poly_sum_exists Ps D
>     intro P _
>     -- clearedTerm M P (Ns P) u is a product of linear forms:
>     -- (P.poles.map coordForm) ++ [Ns P] ++ (remaining poles).map linForm
>     let fs : List (Fin Q → K) :=
>       P.poles.map (fun p => coordForm p.2) ++
>       [Ns P] ++
>       ((allPolePairs Q T).filter (fun p => p ∉ P.poles)).map (fun p => linForm M p.1 p.2)
>     have hfs_len : fs.length + 1 ≤ D := by
>       -- P.poles.length + remaining.length = (allPolePairs Q T).length
>       have hPnd : P.poles.Nodup := P.sorted.imp (fun h heq => by subst heq; omega)
>       have hrest_nd : ((allPolePairs Q T).filter (fun p => p ∉ P.poles)).Nodup :=
>         List.Pairwise.filter _ (allPolePairs_nodup Q T)
>       have hperm : (allPolePairs Q T).Perm
>           (P.poles ++ (allPolePairs Q T).filter (fun p => p ∉ P.poles)) := by
>         rw [List.perm_ext_iff_of_nodup (allPolePairs_nodup Q T)]
>         · intro p
>           simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, mem_allPolePairs]
>           constructor
>           · intro hp; by_cases hm : p ∈ P.poles
>             · exact Or.inl hm
>             · exact Or.inr ⟨hp, hm⟩
>           · rintro (hm | ⟨hp, _⟩)
>             · exact P.period_ne_zero p hm
>             · exact hp
>         · apply Perm.nodup_append_of_disjoint hPnd hrest_nd
>           intro p hp hrest
>           have hnot : p ∉ P.poles := by simpa using (List.mem_filter.1 hrest).2
>           exact hnot hp
>       have hlen_eq := hperm.length_eq
>       simp only [fs, List.length_append, List.length_map, List.length_singleton, D] at hlen_eq ⊢
>       omega
>     obtain ⟨p, hplen, hp⟩ := line_prod_linear_poly fs v w
>     refine ⟨p, by omega, fun s => ?_⟩
>     rw [← hp s]
>     have hprod_app : ∀ (l₁ l₂ : List K), listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
>       intro l₁ l₂
>       induction l₁ with
>       | nil => simp [listProd, OrderedField.one_mul]
>       | cons x xs ih => simp [listProd, ih, OrderedField.mul_assoc]
>     simp only [fs, List.map_append, List.map_cons, List.map_nil, hprod_app, listProd, mul_one,
>         List.map_map, Function.comp_def, evalForm_coordForm, clearedTerm]
>   obtain ⟨p, hplen, hp⟩ := hpoly
>   -- Pick s₀ > 0 such that v r + s₀ > 0 for all r; then s₀ + natCastK k gives D distinct roots!
>   obtain ⟨s₀, _, hs₀⟩ := exists_pos_shift v
>   let xs : List K := (List.range D).map (fun k => s₀ + natCastK k)
>   have hxs_nd : xs.Nodup := by
>     apply Perm.nodup_map_of_inj _ List.nodup_range
>     intro a b heq
>     have h1 : natCastK (K := K) a = natCastK b := add_left_cancel heq
>     apply Classical.byContradiction
>     intro hne
>     exact natCastK_ne_of_ne hne h1
>   have hxs_len : xs.length = D := by simp [xs]
>   have hroots : ∀ a ∈ xs, polyEval p a = 0 := by
>     intro a ha
>     rw [List.mem_map] at ha
>     obtain ⟨k, _, rfl⟩ := ha
>     rw [← hp]
>     let α : FixedEffect K Q :=
>       ⟨fun r => v r + (s₀ + natCastK k) * w r, fun r => by
>         simp only [w, mul_one, ← OrderedField.add_assoc]
>         match k with
>         | 0 => simpa [natCastK, add_zero] using hs₀ r
>         | k + 1 => exact OrderedField.pos_add _ _ (hs₀ r) (natCastK_pos (by omega))⟩
>     exact hpos α
>   have hzero0 := polyEval_eq_zero_of_roots D p hplen xs hxs_nd hxs_len hroots 0
>   rw [← hp 0] at hzero0
>   have hv_eq : (fun r => v r + 0 * w r) = v := by
>     funext r; rw [zero_mul, add_zero]
>   rw [hv_eq] at hzero0
>   exact hzero0
> 
> /-- **C05 Part (ii') — Corrected Lemma A**:
>     Under `ConditionG M y₀`, let `Ps` be a duplicate-free list of labelled sets with `|P| ≤ Q - 1`,
>     and for each `P ∈ Ps` let `N P` be a linear form that is zero or outside `span(P.forms M)`.
>     This hypothesis is implied by `N P` lying in a fixed complement of `span(P.forms M)`, and is
>     weaker; the version with complements is `Genericity.eq_zero_of_mem_compl`.
>     If `∑_{P ∈ Ps} u_P(η) * N_P(η) / L₁(η) = 0` for all `η > 0`, then `N P = 0` for every `P ∈ Ps`. -/
> 
> theorem lemmaA_complement {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (hG : ConditionG M y₀)
>     (Ps : List (LabelledSet Q T)) (hPs_nd : Ps.Nodup)
>     (hPs_len : ∀ P ∈ Ps, P.poles.length ≤ Q - 1)
>     (Ns : LabelledSet Q T → Fin Q → K)
>     (hcomp : ∀ P ∈ Ps, Ns P = (fun _ => 0) ∨ ¬ InSpan (Ns P) (P.forms M))
>     (hsum : ∀ α : FixedEffect K Q,
>       listSum (Ps.map (fun P => poleFunc M P α.η * evalForm (Ns P) α.η / stepDenom M α ⟨0, hT⟩ y₀)) = 0) :
>     ∀ P ∈ Ps, Ns P = fun _ => 0 := by
>   -- Step 1: Clear denominators and extend to all v : Fin Q → K
>   have hcleared_pos : ∀ α : FixedEffect K Q,
>       listSum (Ps.map (fun P => clearedTerm M P (Ns P) α.η)) = 0 := by
>     intro α
>     have hcongr : Ps.map (fun P => clearedTerm M P (Ns P) α.η) =
>         Ps.map (fun P => (poleFunc M P α.η * evalForm (Ns P) α.η / stepDenom M α ⟨0, hT⟩ y₀) *
>           (stepDenom M α ⟨0, hT⟩ y₀ * allPoleDenom M α.η)) :=
>       List.map_congr_left (fun P _ => clearedTerm_eq_poleFunc hQ hT M y₀ P (Ns P) α)
>     rw [hcongr, listSum_map_mul_right, hsum α, zero_mul]
>   have hcleared : ∀ v : Fin Q → K,
>       listSum (Ps.map (fun P => clearedTerm M P (Ns P) v)) = 0 :=
>     clearedSum_eq_zero_all M Ps Ns hcleared_pos
>   -- Step 2: Suppose by contradiction some P ∈ Ps has Ns P ≠ 0; choose one of maximum |P.poles|!
>   apply Classical.byContradiction
>   intro hnotall
>   have hex : ∃ P ∈ Ps, Ns P ≠ fun _ => 0 :=
>     Classical.byContradiction (fun h => hnotall (fun P hP =>
>       Classical.byContradiction (fun hne => h ⟨P, hP, hne⟩)))
>   -- Pick P₀ ∈ Ps with Ns P₀ ≠ 0 of maximal P₀.poles.length
>   have hmax : ∀ (l : List (LabelledSet Q T)),
>       (∃ P ∈ l, Ns P ≠ fun _ => 0) →
>       ∃ P₀ ∈ l, Ns P₀ ≠ (fun _ => 0) ∧
>         ∀ P' ∈ l, Ns P' ≠ (fun _ => 0) → P'.poles.length ≤ P₀.poles.length := by
>     intro l
>     induction l with
>     | nil => rintro ⟨_, h, _⟩; cases h
>     | cons a as ih =>
>       rintro ⟨P, hP, hne⟩
>       by_cases hex_as : ∃ Q' ∈ as, Ns Q' ≠ fun _ => 0
>       · obtain ⟨P₁, hP₁_mem, hP₁_ne, hP₁_max⟩ := ih hex_as
>         by_cases ha : Ns a = fun _ => 0
>         · refine ⟨P₁, List.mem_cons_of_mem a hP₁_mem, hP₁_ne, fun P' hP' hne' => ?_⟩
>           cases hP' with
>           | head => exact absurd ha hne'
>           | tail _ hm => exact hP₁_max P' hm hne'
>         · by_cases hle : P₁.poles.length ≤ a.poles.length
>           · refine ⟨a, List.mem_cons_self .., ha, fun P' hP' hne' => ?_⟩
>             cases hP' with
>             | head => exact Nat.le_refl _
>             | tail _ hm => exact Nat.le_trans (hP₁_max P' hm hne') hle
>           · refine ⟨P₁, List.mem_cons_of_mem a hP₁_mem, hP₁_ne, fun P' hP' hne' => ?_⟩
>             cases hP' with
>             | head => omega
>             | tail _ hm => exact hP₁_max P' hm hne'
>       · cases hP with
>         | head =>
>           refine ⟨a, List.mem_cons_self .., hne, fun P' hP' hne' => ?_⟩
>           cases hP' with
>           | head => exact Nat.le_refl _
>           | tail _ hm => exact absurd ⟨P', hm, hne'⟩ hex_as
>         | tail _ hm => exact absurd ⟨P, hm, hne⟩ hex_as
>   obtain ⟨P₀, hP₀_mem, hP₀_ne, hP₀_max⟩ := hmax Ps hex
>   have hP₀_len : P₀.poles.length ≤ Q - 1 := hPs_len P₀ hP₀_mem
>   have hN₀_not_span : ¬ InSpan (Ns P₀) (P₀.forms M) := by
>     rcases hcomp P₀ hP₀_mem with h0 | hns
>     · exact absurd h0 hP₀_ne
>     · exact hns
>   -- Step 3: Build a single vector v ∈ V_{P₀} avoiding Ns P₀, all η_{p.2} (p ∈ P₀), and all L_{t,l} ∉ P₀
>   let avoidForms : List (Fin Q → K) :=
>     Ns P₀ ::
>     (P₀.poles.map (fun p => coordForm p.2) ++
>      ((allPolePairs Q T).filter (fun p => p ∉ P₀.poles)).map (fun p => linForm M p.1 p.2))
>   have havoid : ∀ h ∈ avoidForms, ¬ InSpan h (P₀.forms M) := by
>     intro h hh
>     simp only [avoidForms, List.mem_cons] at hh
>     rcases hh with rfl | hm
>     · exact hN₀_not_span
>     · rcases List.mem_append.1 hm with h1 | h2
>       · rw [List.mem_map] at h1
>         obtain ⟨p, _, rfl⟩ := h1
>         exact hG.coord P₀ hP₀_len p.2
>       · rw [List.mem_map] at h2
>         obtain ⟨p, hp, rfl⟩ := h2
>         have ⟨hp_all, hp_not⟩ := List.mem_filter.1 hp
>         exact hG.other P₀ hP₀_len p.1 p.2 ((mem_allPolePairs p).1 hp_all) (by simpa using hp_not)
>   obtain ⟨v, hv_ker, hv_avoid⟩ := exists_ker_avoiding_all (P₀.forms M) avoidForms havoid
>   -- Step 4: Every P' ∈ Ps with P' ≠ P₀ has clearedTerm M P' (Ns P') v = 0
>   have hother_zero : ∀ P' ∈ Ps, P' ≠ P₀ → clearedTerm M P' (Ns P') v = 0 := by
>     intro P' hP'_mem hne_P
>     by_cases hN' : Ns P' = fun _ => 0
>     · unfold clearedTerm
>       rw [hN']
>       have h0 : evalForm (fun _ : Fin Q => (0 : K)) v = 0 := by
>         unfold evalForm; rw [finSum_congr (fun _ => zero_mul _)]; exact finSum_zero
>       rw [h0, mul_zero, zero_mul]
>     · -- Since |P'.poles| ≤ |P₀.poles| and P' ≠ P₀ (with strictly sorted poles),
>       -- there exists p ∈ P₀.poles such that p ∉ P'.poles!
>       have hlen_le : P'.poles.length ≤ P₀.poles.length := hP₀_max P' hP'_mem hN'
>       have hmiss : ∃ p ∈ P₀.poles, p ∉ P'.poles := by
>         apply Classical.byContradiction
>         intro hall_in
>         have hsub : ∀ p ∈ P₀.poles, p ∈ P'.poles :=
>           fun p hp => Classical.byContradiction (fun hnot => hall_in ⟨p, hp, hnot⟩)
>         -- Two strictly-sorted lists with P₀.poles ⊆ P'.poles and |P'| ≤ |P₀| must be equal!
>         have hP₀_nd : P₀.poles.Nodup := P₀.sorted.imp (fun h heq => by subst heq; omega)
>         have hP'_nd : P'.poles.Nodup := P'.sorted.imp (fun h heq => by subst heq; omega)
>         have hsub_len : ∀ (l₁ l₂ : List (Fin T × Fin Q)),
>             l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
>           intro l₁
>           induction l₁ with
>           | nil => intro _ _ _; simp
>           | cons x xs ih =>
>             intro l₂ hnd hs
>             rw [List.nodup_cons] at hnd
>             have hx : x ∈ l₂ := hs x (List.mem_cons_self ..)
>             let l₂' := l₂.erase x
>             have hle' : xs.length ≤ l₂'.length := by
>               apply ih l₂' hnd.2
>               intro y hy
>               have hne_yx : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
>               exact (List.mem_erase_of_ne hne_yx).2 (hs y (List.mem_cons_of_mem x hy))
>             have herase : l₂'.length + 1 = l₂.length := by
>               rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
>             simp only [List.length_cons]; omega
>         -- Moreover every x ∈ P'.poles must be in P₀.poles (else length > |P₀.poles|)
>         have hsub_rev : ∀ p ∈ P'.poles, p ∈ P₀.poles := by
>           intro p hp
>           apply Classical.byContradiction
>           intro hnot
>           have hnd_cons : (p :: P₀.poles).Nodup := List.nodup_cons.2 ⟨hnot, hP₀_nd⟩
>           have h1 := hsub_len (p :: P₀.poles) P'.poles hnd_cons (fun x hx => by
>             cases hx with | head => exact hp | tail _ hm => exact hsub x hm)
>           simp only [List.length_cons] at h1; omega
>         -- Strictly increasing lists with the same elements are equal!
>         have hsorted_eq : ∀ (l₁ l₂ : List (Fin T × Fin Q)),
>             l₁.Pairwise (fun a b => a.1.val < b.1.val) →
>             l₂.Pairwise (fun a b => a.1.val < b.1.val) →
>             (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
>           intro l₁
>           induction l₁ with
>           | nil =>
>             intro l₂ _ _ hiff
>             match l₂ with
>             | [] => rfl
>             | y :: _ => exfalso; exact (List.not_mem_nil (a := y)) ((hiff y).2 (List.mem_cons_self ..))
>           | cons x xs ih =>
>             intro l₂ hs₁ hs₂ hiff
>             match l₂ with
>             | [] => exfalso; exact (List.not_mem_nil (a := x)) ((hiff x).1 (List.mem_cons_self ..))
>             | y :: ys =>
>               rw [List.pairwise_cons] at hs₁ hs₂
>               have hxy : x = y := by
>                 have hx_in : x ∈ y :: ys := (hiff x).1 (List.mem_cons_self ..)
>                 have hy_in : y ∈ x :: xs := (hiff y).2 (List.mem_cons_self ..)
>                 cases hx_in with
>                 | head => rfl
>                 | tail _ hxs' =>
>                   cases hy_in with
>                   | head => rfl
>                   | tail _ hys' =>
>                     have h1 := hs₂.1 x hxs'
>                     have h2 := hs₁.1 y hys'
>                     omega
>               subst hxy
>               congr 1
>               apply ih ys hs₁.2 hs₂.2
>               intro z
>               have hzx : z ∈ xs → z ≠ x := fun hz heq => by
>                 have := hs₁.1 z hz; rw [heq] at this; omega
>               have hzy : z ∈ ys → z ≠ x := fun hz heq => by
>                 have := hs₂.1 z hz; rw [heq] at this; omega
>               constructor
>               · intro hz
>                 have := (hiff z).1 (List.mem_cons_of_mem x hz)
>                 cases this with
>                 | head => exact absurd rfl (hzx hz)
>                 | tail _ hm => exact hm
>               · intro hz
>                 have := (hiff z).2 (List.mem_cons_of_mem x hz)
>                 cases this with
>                 | head => exact absurd rfl (hzy hz)
>                 | tail _ hm => exact hm
>         have hpoles_eq : P'.poles = P₀.poles :=
>           hsorted_eq P'.poles P₀.poles P'.sorted P₀.sorted (fun x => ⟨hsub_rev x, hsub x⟩)
>         apply hne_P
>         cases P'; cases P₀; simp only at hpoles_eq; subst hpoles_eq; rfl
>       obtain ⟨p, hp_in, hp_not⟩ := hmiss
>       -- p ∈ allPolePairs \ P'.poles, and evalForm (linForm M p.1 p.2) v = 0!
>       have hp_rem : p ∈ (allPolePairs Q T).filter (fun q => q ∉ P'.poles) :=
>         List.mem_filter.2 ⟨(mem_allPolePairs p).2 (P₀.period_ne_zero p hp_in), by simpa using hp_not⟩
>       have hp_zero : evalForm (linForm M p.1 p.2) v = 0 :=
>         hv_ker (linForm M p.1 p.2) (List.mem_map_of_mem hp_in)
>       have hprod0 : ∀ (l : List (Fin T × Fin Q)), p ∈ l →
>           listProd (l.map (fun q => evalForm (linForm M q.1 q.2) v)) = 0 := by
>         intro l hl
>         induction l with
>         | nil => cases hl
>         | cons x xs ih =>
>           simp only [List.map_cons, listProd]
>           cases hl with
>           | head => rw [hp_zero, zero_mul]
>           | tail _ hm => rw [ih hm, mul_zero]
>       unfold clearedTerm
>       rw [hprod0 _ hp_rem, mul_zero]
>   -- Step 5: Pick out the surviving P₀ term from hcleared v = 0
>   have hsurv : listSum (Ps.map (fun P => clearedTerm M P (Ns P) v)) =
>       clearedTerm M P₀ (Ns P₀) v := by
>     have haux : ∀ (l : List (LabelledSet Q T)), l.Nodup → P₀ ∈ l →
>         (∀ P' ∈ l, P' ≠ P₀ → clearedTerm M P' (Ns P') v = 0) →
>         listSum (l.map (fun P => clearedTerm M P (Ns P) v)) = clearedTerm M P₀ (Ns P₀) v := by
>       intro l hnd hmem hzero
>       induction l with
>       | nil => cases hmem
>       | cons a as ih =>
>         rw [List.nodup_cons] at hnd
>         simp only [List.map_cons, listSum]
>         cases hmem with
>         | head =>
>           have hrest : listSum (as.map (fun P => clearedTerm M P (Ns P) v)) = 0 := by
>             have hcongr : as.map (fun P => clearedTerm M P (Ns P) v) = as.map (fun _ => (0 : K)) :=
>               List.map_congr_left (fun P' hP' =>
>                 hzero P' (List.mem_cons_of_mem P₀ hP') (fun heq => hnd.1 (heq ▸ hP')))
>             rw [hcongr, listSum_map_zero]
>           rw [hrest, add_zero]
>         | tail _ hm =>
>           have hne : a ≠ P₀ := fun heq => hnd.1 (heq ▸ hm)
>           rw [hzero a (List.mem_cons_self ..) hne, OrderedField.zero_add]
>           exact ih hnd.2 hm (fun P' hP' hne' => hzero P' (List.mem_cons_of_mem a hP') hne')
>     exact haux Ps hPs_nd hP₀_mem hother_zero
>   have hP₀_zero : clearedTerm M P₀ (Ns P₀) v = 0 := by
>     rw [← hsurv]; exact hcleared v
>   -- Step 6: Contradiction because every factor of clearedTerm M P₀ (Ns P₀) v is nonzero!
>   have hP₀_ne_zero : clearedTerm M P₀ (Ns P₀) v ≠ 0 := by
>     unfold clearedTerm
>     apply mul_ne_zero
>     · apply mul_ne_zero
>       · apply listProd_ne_zero
>         intro p hp
>         have := hv_avoid (coordForm p.2)
>           (List.mem_cons_of_mem (Ns P₀) (List.mem_append_left _ (List.mem_map_of_mem hp)))
>         rwa [evalForm_coordForm] at this
>       · exact hv_avoid (Ns P₀) (List.mem_cons_self ..)
>     · apply listProd_ne_zero
>       intro p hp
>       exact hv_avoid (linForm M p.1 p.2)
>         (List.mem_cons_of_mem (Ns P₀) (List.mem_append_right _ (List.mem_map_of_mem hp)))
>   exact hP₀_ne_zero hP₀_zero
> 
> /-- **C05 Part (ii') Corollary**: Under `ConditionG M y₀`, the pole functions
>     `{u_P : |P| ≤ Q - 1}` are linearly independent as functions of `α : FixedEffect K Q`. -/
> 
> theorem lemmaA_u_indep {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (hG : ConditionG M y₀)
>     (Ps : List (LabelledSet Q T)) (hPs_nd : Ps.Nodup)
>     (hPs_len : ∀ P ∈ Ps, P.poles.length ≤ Q - 1)
>     (cs : LabelledSet Q T → K)
>     (hsum : ∀ α : FixedEffect K Q,
>       listSum (Ps.map (fun P => cs P * poleFunc M P α.η)) = 0) :
>     ∀ P ∈ Ps, cs P = 0 := by
>   let Ns : LabelledSet Q T → Fin Q → K := fun P r => cs P * linForm M ⟨0, hT⟩ y₀ r
>   have hcomp : ∀ P ∈ Ps, Ns P = (fun _ => 0) ∨ ¬ InSpan (Ns P) (P.forms M) := by
>     intro P hP
>     by_cases hc : cs P = 0
>     · left; funext r; simp [Ns, hc, zero_mul]
>     · right
>       intro hspan
>       have h1 : InSpan (linForm M ⟨0, hT⟩ y₀) (P.forms M) := by
>         have hs := inSpan_smul (1 / cs P) hspan
>         have heq : (fun r => (1 / cs P) * Ns P r) = linForm M ⟨0, hT⟩ y₀ := by
>           funext r
>           simp only [Ns, ← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 (cs P) hc,
>               OrderedField.one_mul]
>         rw [← heq]; exact hs
>       exact hG.first P (hPs_len P hP) ⟨0, hT⟩ rfl h1
>   have hsum' : ∀ α : FixedEffect K Q,
>       listSum (Ps.map (fun P => poleFunc M P α.η * evalForm (Ns P) α.η / stepDenom M α ⟨0, hT⟩ y₀)) = 0 := by
>     intro α
>     have hL1_ne : stepDenom M α ⟨0, hT⟩ y₀ ≠ 0 :=
>       OrderedField.pos_ne_zero _ (stepDenom_pos hQ M α ⟨0, hT⟩ y₀)
>     have hcongr : Ps.map (fun P => poleFunc M P α.η * evalForm (Ns P) α.η / stepDenom M α ⟨0, hT⟩ y₀) =
>         Ps.map (fun P => cs P * poleFunc M P α.η) := by
>       apply List.map_congr_left
>       intro P _
>       have hev : evalForm (Ns P) α.η = cs P * stepDenom M α ⟨0, hT⟩ y₀ := by
>         unfold evalForm Ns stepDenom linForm
>         rw [← finSum_mul_left]
>         apply finSum_congr; intro r; rw [OrderedField.mul_assoc]
>       rw [hev]
>       apply mul_right_cancel hL1_ne
>       rw [OrderedField.div_mul_cancel _ _ hL1_ne,
>           ← OrderedField.mul_assoc (poleFunc M P α.η) (cs P),
>           OrderedField.mul_comm (poleFunc M P α.η) (cs P)]
>     rw [hcongr]; exact hsum α
>   have hN0 := lemmaA_complement hQ hT M y₀ hG Ps hPs_nd hPs_len Ns hcomp hsum'
>   intro P hP
>   have h0 := congrFun (hN0 P hP) y₀
>   have hw_ne : M.w ⟨0, hT⟩ y₀ y₀ ≠ 0 := OrderedField.pos_ne_zero _ (M.w_pos ⟨0, hT⟩ y₀ y₀)
>   rcases mul_eq_zero_iff.1 h0 with hc0 | hbad
>   · exact hc0
>   · exact absurd hbad hw_ne
> 
> end LemmaA
> 
> end PanelMNL
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

- [[REV-8685d909-C05]]: changes_requested @ 73f34c2
- [[REV-3ce82975-C05]]: pass_with_findings @ b56d15d (same-family for Genericity.lean)
