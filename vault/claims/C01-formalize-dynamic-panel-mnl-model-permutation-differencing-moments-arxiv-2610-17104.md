---
id: C01
type: claim
title: Formalize dynamic panel MNL model & permutation-differencing moments (arXiv:2610.17104)
track: Foundation
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: proofs/PanelMNL.lean
lean_decls: []
decl_hash: ''
commit: 33ce14472901fe5bc20951ddc54b8ab0eff3a4fa
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C01: Formalize dynamic panel MNL model & permutation-differencing moments (arXiv:2610.17104)

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Pin exact definitions from Dano-Honore-Weidner (arXiv:2610.17104): dynamic panel MNL probabilities, valid fixed-effect-free moment space M(Q,T), and the l(Q,T) permutation-differencing moment functions.

## Human-Readable Proof

Source: Dano, Honoré & Weidner (2026), *Dynamic Panel Multinomial Logit Models* (`arXiv:2610.17104`, `draft-2026-12.tex`). Lean: `proofs/PanelMNL.lean` at commit `499c756`, Lean 4.33.1, no Mathlib, no `sorry`. The headline theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. References to the paper are to its LaTeX labels. Lean indices are 0-based: the paper's period $t$ is `t - 1`.

**What is and is not established.** Proved in Lean: Lemma 1, Lemma 2, Theorem 1 (also for a general weighting function), validity of every member of the paper's explicit family, and the count $\ell(Q,T)$ of its index set. **Conjecture 1 is only stated.** Neither linear independence nor spanning is proved for any $(Q,T)$, and no dimension result for $\mathcal{M}(Q,T)$ is proved.

**1. Coefficients and model (`OrderedField`, `ratOrderedField`, `MNLWeights`, `FixedEffect`, `stepProb`, `jointProb`).**
$K$ is a commutative field with a relation `<` used only through the elements $a$ with $0<a$: these contain $1$, are closed under $+,\times,/$ and exclude $0$. Transitivity, irreflexivity, totality and translation-invariance of `<` are *not* assumed, so the class is weaker than an ordered field and the name is loose. `ratOrderedField` shows that $\mathbb{Q}$ is an instance. There is no instance for $\mathbb{R}$, so the link to the paper's $w_t(q,r)=\exp z_t(q,r,x,\theta)$ and $\eta_q=\exp\alpha_q$ is informal. Weights $w_t(q,r)>0$ and fixed effects $\eta_q>0$ are arbitrary, with no normalization. `stepProb` is DefPt and `jointProb` is JointProb; `stepProb_pos`, `stepProb_sum_one` and `jointProb_pos` give positivity and normalization.

**2. Valid moments (`IsValidMoment`, `validMoment_zero`, `validMoment_add`, `validMoment_smul`, `validMoment_sub`, `validMoment_listSum`).**
For fixed weights and $y_0$, `IsValidMoment M y₀ m` says $\sum_y m(y)\,p(y\mid y_0,\alpha)=0$ for all fixed effects (MomentConditionSum). Valid moments are closed under zero, sums, differences, scalar multiples and finite sums.

**3. Transformed model and Lemma 2 (`transformedProb`, `ratioS`, `lemma_SnoAlpha`).**
For any permutation $\sigma$, with $\sigma(0):=\sigma(T)$ encoded by `predIdx`, `transformedProb` is AuxModelSimplified and `ratioS` is DefS written as a product of weight ratios. `lemma_SnoAlpha` proves $p^\sigma = S^\sigma p$: the denominators cancel, and $\prod_t \eta_{y_{\sigma(t-1)}}=\prod_t\eta_{y_t}$ because $\sigma$ is a permutation (`Perm.finProd_comp`).

**4. Cyclic permutations and Lemma 1 (`CyclicPerm`, `CyclicPerm.ofGenOrder`, `transformedProb_markov`, `lemma_cyclic`).**
A `CyclicPerm` is a permutation $\sigma$ with a bijective generation order $\tau(k)=\sigma^k(T)$ (TauDefinition). `ofGenOrder` builds one from any permutation $\tau$ that fixes the last period. `transformedProb_markov` is AuxModelTau. Reindexing the sum by $\tau$ and telescoping gives $\sum_y p^\sigma(y\mid y_0,\alpha)=1$.

**5. Theorem 1 (`mainMoment`, `mainMoment_eq`, `theorem_MainTheorem`, `theorem_MainTheorem_weighted`).**
Let $\tau_1,\tau_2$ agree on their first $k$ entries (0-based $k$, the paper's $k-1$). `theorem_MainTheorem` proves that
$$\Big(\prod_{j<k}\mathbf 1\{y_{\tau_1(j)}=q_j\}\Big)\big[\mathbf 1\{y_{\tau_1(k)}=q\}S^{\sigma_1}(y)-\mathbf 1\{y_{\tau_2(k)}=q\}S^{\sigma_2}(y)\big]$$
is valid for every prefix $(q_j)$ and every $q$. By sections 3 and 4, each term sums to the probability of the same prefix path, and these agree because the periods used in steps $0,\ldots,k$ depend only on the first $k$ entries of $\tau$ (`prefixProb_congr`). `theorem_MainTheorem_weighted` replaces the indicators by an arbitrary $g(y_{\tau_1(0)},\ldots,y_{\tau_1(k-1)})$ (MainMomentUnconditional): write $g=\sum_{q}g(q)\mathbf 1\{\cdot=q\}$ and use linearity. The paper's assumptions that $\sigma_1\neq\sigma_2$ and that $k$ is the *first* disagreement are not needed.

**6. The explicit family (`MomentIndex`, `MomentIndex.cyc₁`, `MomentIndex.cyc₂`, `paramMoment`, `paramMoment_eq_mainMoment`, `paramMoment_valid`).**
`MomentIndex Q T` is the paper's index tuple $(j,\mathbf t,s_1,s_2,\mathbf q)$, with $s_1$ the least period outside $\mathbf t$ and $t_r=r$ for $r\le\max(0,j-(Q-2))$. The lists $(\mathbf t,s_1,s_2,r,T)$ and $(\mathbf t,s_2,s_1,r,T)$ contain every period once (`MomentIndex.order_nodup_mem`), so they define permutations that fix $T$ (`tau₁`, `tau₂`), and hence cyclic permutations $\sigma_1,\sigma_2$ via `ofGenOrder`. `paramMoment M y₀ idx` is literally the formula MomentParameterized. It equals `mainMoment` for $\sigma_1,\sigma_2$ at position $j$, so it is valid by Theorem 1.

**7. Enumeration and count (`allMomentIndex`, `mem_allMomentIndex`, `nodup_allMomentIndex`, `length_allMomentIndex`, `momentFamily`, `length_momentFamily`, `momentFamily_valid`).**
`allMomentIndex Q T` lists the tuples by looping over $j$, $\mathbf t$, $s_2$, $(q_1,\ldots,q_j)$, $q_0$. It contains every index and has no repetition. Its length is `ell Q T` for **all** $Q$ and $T$: for each $j$, the first $\max(0,j-(Q-2))$ entries of $\mathbf t$ are forced and $\min(Q-2,j)$ are chosen from the rest, giving the binomial coefficient; there are $T-2-j$ choices of $s_2$ and $Q^{j+1}$ of $\mathbf q$ (CountingFormula). `momentFamily M y₀` is the list of the functions `paramMoment` over this enumeration. It has $\ell(Q,T)$ entries, all valid. That the entries are distinct *as functions* is not claimed.

**8. Table values (`ell_T1`, `ell_T2`, `ell_T3`, `ell_table_Q2`–`ell_table_Q5`, `ell_table_rest`).**
These evaluate the arithmetic formula `ell` only. `ell_table_Q2` and `ell_table_Q3` cover $3\le T\le 8$, `ell_table_Q4` covers $3\le T\le 7$, `ell_table_Q5` covers $3\le T\le 6$, and `ell_table_rest` covers the remaining entries: $Q=4$ at $T=8$, $Q=5$ at $T=7,8$, and $Q=6,7,8$ for $3\le T\le 8$. With `ell_T1` and `ell_T2` this is every entry of the paper's table (tab:counting). `ell_T3` proves $\ell(Q,3)=Q$ for all $Q$.

**9. Condition (G) and the statement of Conjecture 1 (`linForm`, `coordForm`, `LinIndep`, `InSpan`, `LabelledSet`, `ConditionG`, `Conjecture1At`, `Conjecture1`).**
`linForm M t l` is the coefficient vector of $L_{t,l}(\eta)=\sum_r w_t(r,l)\eta_r$, whose value at $\eta$ is the logit denominator (`evalForm_linForm`). `ConditionG M y₀` is condition (G) of `ci/statement.txt`, section 6, for arbitrary positive weights: for every labelled set $P$ of at most $Q-1$ periods, the forms $L_{s+1,q_s}$ are linearly independent and their span contains neither $L_{1,y_0}$, nor any other $L_{t,l}$ with $t\ge2$, nor any $\eta_l$. `Conjecture1At M y₀` is the *proposition*: if $Q\ge2$, $T\ge3$ and (G) holds, then `momentFamily M y₀` is linearly independent and spans the valid moments. `Conjecture1 K` quantifies it over all $Q,T$, weights and $y_0$. Both are definitions, not theorems.

(G) is this project's substitute for the paper's word "generic" (conj:counting); the paper does not state it. The Lean file does not prove that any weights satisfy (G), nor that (G) holds generically (claim C05).

**Checks outside Lean (evidence, not proof).** `paramMoment` over $\mathbb Q$, at one set of positive weights per case, agrees exactly with an independent Python implementation of MomentParameterized, on the full family and all $y$, at $(Q,T)=(2,3),(2,5),(3,3),(3,4),(4,4)$. In a Python version of (G), computed mod $p=2147483629$, the witness of `ci/statement.txt` satisfies (G) for every $y_0$ at $(2,3),(3,3),(2,4),(3,4)$, and there the rank of the family and $\dim\mathcal M$ both equal $\ell$. The same held at 217 random small-integer weight choices satisfying (G), with $(Q,T)\in\{(2,3),(2,4),(2,5),(3,3),(3,4)\}$.

- author · claude-opus-5-6 · 2026-12-23 · `499c756`: Gate 2 findings of REV-3269cc47 addressed. `Conjecture1At` changed signature and meaning. Open: fresh Gate 2 review; `ci/statement.txt` still cites equation numbers (policy file, not edited).

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `proofs/PanelMNL.lean`](../../proofs/PanelMNL.lean) · commit `33ce144`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> theorem add_zero (a : K) : a + 0 = a := by
>   rw [OrderedField.add_comm, OrderedField.zero_add]
> 
> theorem mul_one (a : K) : a * 1 = a := by
>   rw [OrderedField.mul_comm, OrderedField.one_mul]
> 
> theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
>   rw [OrderedField.mul_comm, OrderedField.left_distrib,
>       OrderedField.mul_comm c a, OrderedField.mul_comm c b]
> 
> theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
>   have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
>   rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
>       OrderedField.add_comm (-a) a, OrderedField.add_neg_cancel,
>       OrderedField.zero_add, OrderedField.zero_add] at h1
>   exact h1
> 
> theorem mul_zero (a : K) : a * 0 = 0 := by
>   have h : a * 0 + a * 0 = a * 0 + 0 := by
>     rw [← OrderedField.left_distrib, add_zero, add_zero]
>   exact add_left_cancel h
> 
> theorem zero_mul (a : K) : 0 * a = 0 := by
>   rw [OrderedField.mul_comm, mul_zero]
> 
> theorem sub_self (a : K) : a - a = 0 := by
>   rw [OrderedField.sub_eq_add_neg, OrderedField.add_neg_cancel]
> 
> theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
>   have h : a * b + a * (-b) = a * b + -(a * b) := by
>     rw [← OrderedField.left_distrib, OrderedField.add_neg_cancel, mul_zero,
>         OrderedField.add_neg_cancel]
>   exact add_left_cancel h
> 
> theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
>   rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]
> 
> theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
>   rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg,
>       ← OrderedField.sub_eq_add_neg]
> 
> theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
>   rw [OrderedField.mul_comm, mul_sub, OrderedField.mul_comm c a, OrderedField.mul_comm c b]
> 
> theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := by
>   have h1 : (a / a) * a = 1 * a := by
>     rw [OrderedField.div_mul_cancel a a ha, OrderedField.one_mul]
>   have h2 : ((a / a) * a) / a = (1 * a) / a := congrArg (fun x => x / a) h1
>   rw [OrderedField.mul_div_assoc, OrderedField.mul_comm (a / a),
>       ← OrderedField.mul_div_assoc] at h2
>   -- simpler: use mul_right_cancel
>   have h3 : (a / a) * a + -(1 * a) = 0 := by
>     rw [h1, OrderedField.add_neg_cancel]
>   -- actually we can prove a / a = 1 directly from div_mul_div and one_mul!
>   have h4 : (1 / a) * a = 1 := OrderedField.div_mul_cancel 1 a ha
>   have h5 : (a / a) = (a / a) * ((1 / a) * a) := by rw [h4, mul_one]
>   rw [← OrderedField.mul_assoc, OrderedField.mul_comm (a / a) (1 / a),
>       OrderedField.mul_assoc, OrderedField.div_mul_cancel a a ha,
>       OrderedField.mul_comm (1 / a) a, OrderedField.mul_comm a (1 / a), h4] at h5
>   exact h5
> 
> theorem mul_right_cancel {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
>   have h1 : (1 / c) * (a * c) = (1 / c) * (b * c) := congrArg (fun x => (1 / c) * x) h
>   have hc1 : (1 / c) * c = 1 := OrderedField.div_mul_cancel 1 c hc
>   rw [OrderedField.mul_comm (1 / c) (a * c), OrderedField.mul_assoc a c (1 / c),
>       OrderedField.mul_comm c (1 / c), hc1, mul_one,
>       OrderedField.mul_comm (1 / c) (b * c), OrderedField.mul_assoc b c (1 / c),
>       OrderedField.mul_comm c (1 / c), hc1, mul_one] at h1
>   exact h1
> 
> theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
>   intro h
>   have h1 : a * b = 0 * b := by rw [h, zero_mul]
>   exact ha (mul_right_cancel hb h1)
> 
> theorem div_add_div_same {a b c : K} (hc : c ≠ 0) : a / c + b / c = (a + b) / c := by
>   apply mul_right_cancel hc
>   rw [right_distrib, OrderedField.div_mul_cancel a c hc,
>       OrderedField.div_mul_cancel b c hc, OrderedField.div_mul_cancel (a + b) c hc]
> 
> theorem zero_div {a : K} (ha : a ≠ 0) : (0 : K) / a = 0 := by
>   apply mul_right_cancel ha
>   rw [OrderedField.div_mul_cancel 0 a ha, zero_mul]
> 
> theorem div_cancel_right {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
>     (a * c) / (b * c) = a / b := by
>   apply mul_right_cancel (mul_ne_zero hb hc)
>   rw [OrderedField.div_mul_cancel (a * c) (b * c) (mul_ne_zero hb hc),
>       ← OrderedField.mul_assoc, OrderedField.div_mul_cancel a b hb]
> 
> end FieldLemmas
> 
> /-! ## Section 2: Finite Sums, Products, and Permutation Invariance -/
> 
> section ListOps
> 
> variable {K : Type} [OrderedField K]
> 
> def listSum : List K → K
>   | [] => 0
>   | x :: xs => x + listSum xs
> 
> def listProd : List K → K
>   | [] => 1
>   | x :: xs => x * listProd xs
> 
> theorem listSum_append (l₁ l₂ : List K) :
>     listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
>   induction l₁ with
>   | nil => simp [listSum, OrderedField.zero_add]
>   | cons x xs ih => simp [listSum, ih, OrderedField.add_assoc]
> 
> theorem listSum_map_add {α : Type} (l : List α) (f g : α → K) :
>     listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
>   induction l with
>   | nil => simp [listSum, add_zero]
>   | cons x xs ih =>
>     simp only [List.map_cons, listSum, ih]
>     rw [OrderedField.add_assoc (f x), OrderedField.add_assoc (f x),
>         ← OrderedField.add_assoc (g x), OrderedField.add_comm (g x) (listSum (xs.map f)),
>         OrderedField.add_assoc (listSum (xs.map f))]
> 
> theorem listSum_map_sub {α : Type} (l : List α) (f g : α → K) :
>     listSum (l.map (fun x => f x - g x)) = listSum (l.map f) - listSum (l.map g) := by
>   have h := listSum_map_add l (fun x => f x - g x) g
>   have hfg : (l.map (fun x => f x - g x + g x)) = l.map f := by
>     apply List.map_congr_left
>     intro x _
>     rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
>         OrderedField.add_comm (-g x) (g x), OrderedField.add_neg_cancel, add_zero]
>   rw [hfg] at h
>   have h2 : listSum (l.map (fun x => f x - g x)) + listSum (l.map g) + -(listSum (l.map g)) =
>       listSum (l.map f) + -(listSum (l.map g)) := by rw [← h]
>   rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero,
>       ← OrderedField.sub_eq_add_neg] at h2
>   exact h2
> 
> theorem listSum_map_mul_left {α : Type} (l : List α) (c : K) (f : α → K) :
>     listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
>   induction l with
>   | nil => simp [listSum, mul_zero]
>   | cons x xs ih => simp [listSum, ih, OrderedField.left_distrib]
> 
> theorem listSum_map_mul_right {α : Type} (l : List α) (f : α → K) (c : K) :
>     listSum (l.map (fun x => f x * c)) = listSum (l.map f) * c := by
>   induction l with
>   | nil => simp [listSum, zero_mul]
>   | cons x xs ih => simp [listSum, ih, right_distrib]
> 
> theorem listSum_map_zero {α : Type} (l : List α) :
>     listSum (l.map (fun _ => (0 : K))) = 0 := by
>   induction l with
>   | nil => rfl
>   | cons _ xs ih => simp [listSum, ih, OrderedField.zero_add]
> 
> theorem listSum_map_div_const {α : Type} (l : List α) (f : α → K) (c : K) (hc : c ≠ 0) :
>     listSum (l.map (fun x => f x / c)) = listSum (l.map f) / c := by
>   induction l with
>   | nil => simp [listSum, zero_div hc]
>   | cons x xs ih => simp [listSum, ih, div_add_div_same hc]
> 
> theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → K) :
>     listSum ((l.flatMap g).map f) = listSum (l.map (fun a => listSum ((g a).map f))) := by
>   induction l with
>   | nil => rfl
>   | cons x xs ih => simp [List.flatMap_cons, List.map_append, listSum_append, listSum, ih]
> 
> theorem listSum_perm {l₁ l₂ : List K} (h : l₁.Perm l₂) : listSum l₁ = listSum l₂ := by
>   induction h with
>   | nil => rfl
>   | cons x _ ih => simp [listSum, ih]
>   | swap x y l =>
>     simp only [listSum]
>     rw [← OrderedField.add_assoc, OrderedField.add_comm y x, OrderedField.add_assoc]
>   | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
> 
> theorem listProd_perm {l₁ l₂ : List K} (h : l₁.Perm l₂) : listProd l₁ = listProd l₂ := by
>   induction h with
>   | nil => rfl
>   | cons x _ ih => simp [listProd, ih]
>   | swap x y l =>
>     simp only [listProd]
>     rw [← OrderedField.mul_assoc, OrderedField.mul_comm y x, OrderedField.mul_assoc]
>   | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
> 
> theorem listProd_map_mul {α : Type} (l : List α) (f g : α → K) :
>     listProd (l.map (fun x => f x * g x)) = listProd (l.map f) * listProd (l.map g) := by
>   induction l with
>   | nil => simp [listProd, OrderedField.one_mul]
>   | cons x xs ih =>
>     simp only [List.map_cons, listProd, ih]
>     rw [OrderedField.mul_assoc (f x), OrderedField.mul_assoc (f x),
>         ← OrderedField.mul_assoc (g x), OrderedField.mul_comm (g x) (listProd (xs.map f)),
>         OrderedField.mul_assoc (listProd (xs.map f))]
> 
> theorem listProd_map_pos {α : Type} (l : List α) (f : α → K) (hf : ∀ x ∈ l, 0 < f x) :
>     0 < listProd (l.map f) := by
>   induction l with
>   | nil => exact OrderedField.zero_lt_one
>   | cons x xs ih =>
>     simp only [List.map_cons, listProd]
>     exact OrderedField.pos_mul _ _ (hf x (List.mem_cons_self ..))
>       (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)))
> 
> theorem listProd_map_div {α : Type} (l : List α) (f g : α → K) (hg : ∀ x ∈ l, g x ≠ 0) :
>     listProd (l.map (fun x => f x / g x)) = listProd (l.map f) / listProd (l.map g) := by
>   induction l with
>   | nil => simp [listProd, div_self (Ne.symm OrderedField.zero_ne_one)]
>   | cons x xs ih =>
>     have hgx : g x ≠ 0 := hg x (List.mem_cons_self ..)
>     have hgxs : listProd (xs.map g) ≠ 0 := by
>       clear ih
>       induction xs with
>       | nil => exact Ne.symm OrderedField.zero_ne_one
>       | cons y ys ihy =>
>         simp only [List.map_cons, listProd]
>         exact mul_ne_zero (hg y (List.mem_cons_of_mem x (List.mem_cons_self ..)))
>           (ihy (fun z hz => hg z (by
>             cases hz with
>             | head => exact List.mem_cons_self ..
>             | tail _ hz' => exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hz'))))
>     simp only [List.map_cons, listProd]
>     rw [ih (fun y hy => hg y (List.mem_cons_of_mem x hy)),
>         OrderedField.div_mul_div _ _ _ _ hgx hgxs]
> 
> theorem listSum_map_pos {α : Type} (l : List α) (hne : l ≠ []) (f : α → K)
>     (hf : ∀ x ∈ l, 0 < f x) : 0 < listSum (l.map f) := by
>   match l with
>   | [] => exact absurd rfl hne
>   | [x] =>
>     simp only [List.map_cons, List.map_nil, listSum, add_zero]
>     exact hf x (List.mem_cons_self ..)
>   | x :: y :: ys =>
>     simp only [List.map_cons, listSum]
>     exact OrderedField.pos_add _ _ (hf x (List.mem_cons_self ..))
>       (listSum_map_pos (y :: ys) (by simp) f
>         (fun z hz => hf z (List.mem_cons_of_mem x hz)))
> 
> /-- Finite sum over `Fin n`. -/
> 
> def finSum {n : Nat} (f : Fin n → K) : K :=
>   listSum ((List.finRange n).map f)
> 
> /-- Finite product over `Fin n`. -/
> 
> def finProd {n : Nat} (f : Fin n → K) : K :=
>   listProd ((List.finRange n).map f)
> 
> theorem finProd_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
>     finProd f = finProd g := by
>   unfold finProd
>   congr 1
>   apply List.map_congr_left
>   intro i _
>   exact h i
> 
> theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
>     finSum f = finSum g := by
>   unfold finSum
>   congr 1
>   apply List.map_congr_left
>   intro i _
>   exact h i
> 
> theorem finProd_pos {n : Nat} (f : Fin n → K) (hf : ∀ i, 0 < f i) : 0 < finProd f :=
>   listProd_map_pos _ f (fun i _ => hf i)
> 
> theorem finSum_pos {n : Nat} (hn : 0 < n) (f : Fin n → K) (hf : ∀ i, 0 < f i) :
>     0 < finSum f := by
>   apply listSum_map_pos
>   · intro h
>     have hlen : (List.finRange n).length = 0 := by rw [h]; rfl
>     rw [List.length_finRange] at hlen
>     omega
>   · intro i _; exact hf i
> 
> theorem finProd_mul {n : Nat} (f g : Fin n → K) :
>     finProd (fun i => f i * g i) = finProd f * finProd g :=
>   listProd_map_mul _ f g
> 
> theorem finProd_div {n : Nat} (f g : Fin n → K) (hg : ∀ i, g i ≠ 0) :
>     finProd (fun i => f i / g i) = finProd f / finProd g :=
>   listProd_map_div _ f g (fun i _ => hg i)
> 
> /-- Indicator function `1{a = b}` taking values in `K`. -/
> 
> def ind {α : Type} [DecidableEq α] (a b : α) : K :=
>   if a = b then 1 else 0
> 
> end ListOps
> 
> /-! ## Section 3: Permutations on `Fin T` and Invariance -/
> 
> structure Perm (T : Nat) where
>   toFun : Fin T → Fin T
>   invFun : Fin T → Fin T
>   left_inv : ∀ i, invFun (toFun i) = i
>   right_inv : ∀ i, toFun (invFun i) = i
> 
> namespace Perm
> 
> def id (T : Nat) : Perm T :=
>   ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩
> 
> def symm {T : Nat} (σ : Perm T) : Perm T :=
>   ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩
> 
> def comp {T : Nat} (σ₁ σ₂ : Perm T) : Perm T :=
>   ⟨fun i => σ₁.toFun (σ₂.toFun i),
>    fun i => σ₂.invFun (σ₁.invFun i),
>    fun i => by simp [σ₁.left_inv, σ₂.left_inv],
>    fun i => by simp [σ₁.right_inv, σ₂.right_inv]⟩
> 
> theorem injective {T : Nat} (σ : Perm T) {i j : Fin T} (h : σ.toFun i = σ.toFun j) : i = j := by
>   have := congrArg σ.invFun h
>   simpa [σ.left_inv] using this
> 
> theorem surjective {T : Nat} (σ : Perm T) (j : Fin T) : ∃ i, σ.toFun i = j :=
>   ⟨σ.invFun j, σ.right_inv j⟩
> 
> theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
>     {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
>   induction l with
>   | nil => simp
>   | cons x xs ih =>
>     rw [List.nodup_cons] at hl
>     simp only [List.map_cons, List.nodup_cons, List.mem_map]
>     refine ⟨?_, ih hl.2⟩
>     rintro ⟨y, hy, heq⟩
>     exact hl.1 (hf y x heq ▸ hy)
> 
> theorem nodup_append_of_disjoint {α : Type} {l₁ l₂ : List α}
>     (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
>     (l₁ ++ l₂).Nodup := by
>   induction l₁ with
>   | nil => simpa using h₂
>   | cons x xs ih =>
>     rw [List.nodup_cons] at h₁
>     simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
>     exact ⟨⟨h₁.1, hdisj x (List.mem_cons_self ..)⟩,
>       ih h₁.2 (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
> 
> theorem map_finRange_perm {T : Nat} (σ : Perm T) :
>     ((List.finRange T).map σ.toFun).Perm (List.finRange T) := by
>   rw [List.perm_ext_iff_of_nodup]
>   · intro x
>     simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
>     exact σ.surjective x
>   · exact nodup_map_of_inj (fun _ _ h => σ.injective h) (List.nodup_finRange T)
>   · exact List.nodup_finRange T
> 
> theorem finProd_comp {K : Type} [OrderedField K] {T : Nat} (σ : Perm T) (f : Fin T → K) :
>     finProd (fun i => f (σ.toFun i)) = finProd f := by
>   unfold finProd
>   have hmap : (List.finRange T).map (fun i => f (σ.toFun i)) =
>       ((List.finRange T).map σ.toFun).map f := by
>     simp [List.map_map, Function.comp_def]
>   rw [hmap]
>   exact listProd_perm ((map_finRange_perm σ).map f)
> 
> theorem finSum_comp {K : Type} [OrderedField K] {T : Nat} (σ : Perm T) (f : Fin T → K) :
>     finSum (fun i => f (σ.toFun i)) = finSum f := by
>   unfold finSum
>   have hmap : (List.finRange T).map (fun i => f (σ.toFun i)) =
>       ((List.finRange T).map σ.toFun).map f := by
>     simp [List.map_map, Function.comp_def]
>   rw [hmap]
>   exact listSum_perm ((map_finRange_perm σ).map f)
> 
> /-- Iterate `σ.toFun` `k` times. -/
> 
> def iterate {T : Nat} (σ : Perm T) : Nat → Fin T → Fin T
>   | 0, x => x
>   | k + 1, x => σ.toFun (iterate σ k x)
> 
> end Perm
> 
> /-! ## Section 4: Outcome Sequences and Summation -/
> 
> /-- An outcome sequence `y = (y₁, ..., y_T) ∈ {1, ..., Q}^T` (0-indexed as `Fin T → Fin Q`). -/
> 
> abbrev OutcomeSeq (Q T : Nat) := Fin T → Fin Q
> 
> /-- Extend a sequence of length `T` by prepending `q` at index `0`. -/
> 
> def consSeq {Q T : Nat} (q : Fin Q) (y : OutcomeSeq Q T) : OutcomeSeq Q (T + 1) :=
>   fun i => if h : i.val = 0 then q else y ⟨i.val - 1, by omega⟩
> 
> theorem consSeq_zero {Q T : Nat} (q : Fin Q) (y : OutcomeSeq Q T) :
>     consSeq q y ⟨0, Nat.zero_lt_succ T⟩ = q := rfl
> 
> theorem consSeq_succ {Q T : Nat} (q : Fin Q) (y : OutcomeSeq Q T) (i : Fin T) :
>     consSeq q y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = y i := by
>   simp [consSeq]
> 
> theorem consSeq_inj {Q T : Nat} {q₁ q₂ : Fin Q} {y₁ y₂ : OutcomeSeq Q T}
>     (h : consSeq q₁ y₁ = consSeq q₂ y₂) : q₁ = q₂ ∧ y₁ = y₂ := by
>   constructor
>   · exact congrFun h ⟨0, Nat.zero_lt_succ T⟩
>   · funext i
>     have hi := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
>     simpa [consSeq_succ] using hi
> 
> /-- Exhaustive duplicate-free list of all outcome sequences in `{0, ..., Q-1}^T`. -/
> 
> def allSeqs (Q : Nat) : (T : Nat) → List (OutcomeSeq Q T)
>   | 0 => [fun i => i.elim0]
>   | T + 1 => (List.finRange Q).flatMap (fun q => (allSeqs Q T).map (consSeq q))
> 
> theorem mem_allSeqs {Q T : Nat} (y : OutcomeSeq Q T) : y ∈ allSeqs Q T := by
>   induction T with
>   | zero =>
>     simp only [allSeqs, List.mem_singleton]
>     funext i; exact i.elim0
>   | succ T ih =>
>     simp only [allSeqs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
>     refine ⟨y ⟨0, Nat.zero_lt_succ T⟩, fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ih _, ?_⟩
>     funext i
>     by_cases h : i.val = 0
>     · simp only [consSeq, h, dite_true]
>       congr 1; exact Fin.ext h.symm
>     · simp only [consSeq, h, dite_false]
>       congr 1; apply Fin.ext; simp; omega
> 
> theorem nodup_allSeqs (Q T : Nat) : (allSeqs Q T).Nodup := by
>   induction T with
>   | zero => simp [allSeqs]
>   | succ T ih =>
>     simp only [allSeqs]
>     have hflat : ∀ l : List (Fin Q), l.Nodup →
>         (l.flatMap (fun q => (allSeqs Q T).map (consSeq q))).Nodup := by
>       intro l hl
>       induction l with
>       | nil => simp
>       | cons q qs ihq =>
>         rw [List.nodup_cons] at hl
>         simp only [List.flatMap_cons]
>         apply Perm.nodup_append_of_disjoint
>         · exact Perm.nodup_map_of_inj (fun _ _ h => (consSeq_inj h).2) ih
>         · exact ihq hl.2
>         · intro y hy₁ hy₂
>           rw [List.mem_map] at hy₁
>           rw [List.mem_flatMap] at hy₂
>           obtain ⟨y₁, _, rfl⟩ := hy₁
>           obtain ⟨q', hq', hy₂'⟩ := hy₂
>           rw [List.mem_map] at hy₂'
>           obtain ⟨y₂, _, heq⟩ := hy₂'
>           have hqq' : q' = q := (consSeq_inj heq).1
>           exact hl.1 (hqq' ▸ hq')
>     exact hflat (List.finRange Q) (List.nodup_finRange Q)
> 
> /-- Sum of `f : OutcomeSeq Q T → K` over all `Q^T` outcome sequences. -/
> 
> def seqSum {K : Type} [OrderedField K] {Q T : Nat} (f : OutcomeSeq Q T → K) : K :=
>   listSum ((allSeqs Q T).map f)
> 
> theorem seqSum_add {K : Type} [OrderedField K] {Q T : Nat} (f g : OutcomeSeq Q T → K) :
>     seqSum (fun y => f y + g y) = seqSum f + seqSum g :=
>   listSum_map_add _ f g
> 
> theorem seqSum_sub {K : Type} [OrderedField K] {Q T : Nat} (f g : OutcomeSeq Q T → K) :
>     seqSum (fun y => f y - g y) = seqSum f - seqSum g :=
>   listSum_map_sub _ f g
> 
> theorem seqSum_mul_left {K : Type} [OrderedField K] {Q T : Nat} (c : K) (f : OutcomeSeq Q T → K) :
>     seqSum (fun y => c * f y) = c * seqSum f :=
>   listSum_map_mul_left _ c f
> 
> theorem seqSum_zero {K : Type} [OrderedField K] {Q T : Nat} :
>     seqSum (fun (_ : OutcomeSeq Q T) => (0 : K)) = 0 :=
>   listSum_map_zero _
> 
> theorem seqSum_congr {K : Type} [OrderedField K] {Q T : Nat} {f g : OutcomeSeq Q T → K}
>     (h : ∀ y, f y = g y) : seqSum f = seqSum g := by
>   unfold seqSum
>   congr 1
>   apply List.map_congr_left
>   intro y _; exact h y
> 
> /-- Reindexing an outcome sequence by a time permutation preserves `seqSum`. -/
> 
> theorem seqSum_reindex {K : Type} [OrderedField K] {Q T : Nat} (τ : Perm T)
>     (f : OutcomeSeq Q T → K) :
>     seqSum (fun y => f (fun i => y (τ.invFun i))) = seqSum f := by
>   let φ : OutcomeSeq Q T → OutcomeSeq Q T := fun y i => y (τ.invFun i)
>   have hφ_inj : ∀ y₁ y₂, φ y₁ = φ y₂ → y₁ = y₂ := by
>     intro y₁ y₂ h
>     funext t
>     have ht := congrFun h (τ.toFun t)
>     simpa [φ, τ.left_inv] using ht
>   have hφ_surj : ∀ y, ∃ y', φ y' = y := by
>     intro y
>     refine ⟨fun i => y (τ.toFun i), ?_⟩
>     funext t; simp [φ, τ.right_inv]
>   have hperm : ((allSeqs Q T).map φ).Perm (allSeqs Q T) := by
>     rw [List.perm_ext_iff_of_nodup]
>     · intro y
>       simp only [List.mem_map, mem_allSeqs, true_and, iff_true]
>       exact hφ_surj y
>     · exact Perm.nodup_map_of_inj hφ_inj (nodup_allSeqs Q T)
>     · exact nodup_allSeqs Q T
>   unfold seqSum
>   have hmap : (allSeqs Q T).map (fun y => f (fun i => y (τ.invFun i))) =
>       ((allSeqs Q T).map φ).map f := by
>     simp [List.map_map, Function.comp_def, φ]
>   rw [hmap]
>   exact listSum_perm (hperm.map f)
> 
> /-! ## Section 5: Dynamic Panel Multinomial Logit Model (Section 2) -/
> 
> /-- Strictly positive exponentiated index weights `w_t(q, r) = exp(z_t(q, r, x, θ)) > 0`. -/
> 
> structure MNLWeights (K : Type) [OrderedField K] (Q T : Nat) where
>   w : Fin T → Fin Q → Fin Q → K
>   w_pos : ∀ t q r, 0 < w t q r
> 
> /-- Individual-specific fixed effects in multiplicative coordinates `η_q = exp(α_q) > 0`. -/
> 
> structure FixedEffect (K : Type) [OrderedField K] (Q : Nat) where
>   η : Fin Q → K
>   η_pos : ∀ q, 0 < η q
> 
> /-- Previous choice `y_{t-1}` for period `t ∈ Fin T`, using initial condition `y₀` at `t = 0`. -/
> 
> def prevChoice {Q T : Nat} (y₀ : Fin Q) (y : OutcomeSeq Q T) (t : Fin T) : Fin Q :=
>   if h : t.val = 0 then y₀ else y ⟨t.val - 1, by omega⟩
> 
> /-- One-step logit denominator `∑_{r=1}^Q w_t(r, y_{t-1}) * η_r`. -/
> 
> def stepDenom {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (r : Fin Q) : K :=
>   finSum (fun u => M.w t u r * α.η u)
> 
> theorem stepDenom_pos {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
>     (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (r : Fin Q) :
>     0 < stepDenom M α t r :=
>   finSum_pos hQ _ (fun u => OrderedField.pos_mul _ _ (M.w_pos t u r) (α.η_pos u))
> 
> /-- One-step conditional choice probability `p_t(q | r, x, θ, α)` (label DefPt). -/
> 
> def stepProb {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (q r : Fin Q) : K :=
>   (M.w t q r * α.η q) / stepDenom M α t r
> 
> theorem stepProb_pos {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
>     (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (q r : Fin Q) :
>     0 < stepProb M α t q r :=
>   OrderedField.pos_div _ _ (OrderedField.pos_mul _ _ (M.w_pos t q r) (α.η_pos q))
>     (stepDenom_pos hQ M α t r)
> 
> theorem stepProb_sum_one {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
>     (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (r : Fin Q) :
>     finSum (fun q => stepProb M α t q r) = 1 := by
>   have hd : stepDenom M α t r ≠ 0 := OrderedField.pos_ne_zero _ (stepDenom_pos hQ M α t r)
>   unfold finSum stepProb
>   rw [listSum_map_div_const _ _ _ hd]
>   exact div_self hd
> 
> /-- Joint probability `p(y | y₀, x, θ, α) = ∏_{t=1}^T p_t(y_t | y_{t-1}, x, θ, α)` (label JointProb). -/
> 
> def jointProb {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (y : OutcomeSeq Q T) : K :=
>   finProd (fun t => stepProb M α t (y t) (prevChoice y₀ y t))
> 
> theorem jointProb_pos {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (y : OutcomeSeq Q T) :
>     0 < jointProb M y₀ α y :=
>   finProd_pos _ (fun t => stepProb_pos hQ M α t _ _)
> 
> /-! ## Section 6: Valid Fixed-Effect-Free Moment Space M(Q, T) (Section 3.1, label MomentConditionSum) -/
> 
> /-- A function `m : OutcomeSeq Q T → K` lies in the valid moment space `M(Q, T)` if
>     `∑_y m(y) * p(y | y₀, α) = 0` for all fixed effects `α`. -/
> 
> def IsValidMoment {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (m : OutcomeSeq Q T → K) : Prop :=
>   ∀ α : FixedEffect K Q, seqSum (fun y => m y * jointProb M y₀ α y) = 0
> 
> theorem validMoment_zero {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) :
>     IsValidMoment M y₀ (fun _ => 0) := by
>   intro α
>   rw [seqSum_congr (fun y => zero_mul _)]
>   exact seqSum_zero
> 
> theorem validMoment_add {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) {m₁ m₂ : OutcomeSeq Q T → K}
>     (h₁ : IsValidMoment M y₀ m₁) (h₂ : IsValidMoment M y₀ m₂) :
>     IsValidMoment M y₀ (fun y => m₁ y + m₂ y) := by
>   intro α
>   rw [seqSum_congr (fun y => right_distrib (m₁ y) (m₂ y) (jointProb M y₀ α y)),
>       seqSum_add, h₁ α, h₂ α, add_zero]
> 
> theorem validMoment_smul {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (c : K) {m : OutcomeSeq Q T → K}
>     (hm : IsValidMoment M y₀ m) :
>     IsValidMoment M y₀ (fun y => c * m y) := by
>   intro α
>   rw [seqSum_congr (fun y => OrderedField.mul_assoc c (m y) (jointProb M y₀ α y)),
>       seqSum_mul_left, hm α, mul_zero]
> 
> theorem validMoment_sub {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) {m₁ m₂ : OutcomeSeq Q T → K}
>     (h₁ : IsValidMoment M y₀ m₁) (h₂ : IsValidMoment M y₀ m₂) :
>     IsValidMoment M y₀ (fun y => m₁ y - m₂ y) := by
>   intro α
>   rw [seqSum_congr (fun y => sub_mul (m₁ y) (m₂ y) (jointProb M y₀ α y)),
>       seqSum_sub, h₁ α, h₂ α, sub_self]
> 
> /-! ## Section 7: Transformed Model, Cyclic Permutations & Lemmas 1-2 (Sections 3.2-3.3) -/
> 
> /-- Cyclic predecessor index on `Fin T`: maps `0 ↦ T - 1` and `t ↦ t - 1` for `t > 0`.
>     Encodes the paper's convention `σ(0) := σ(T)` in 0-indexed coordinates. -/
> 
> def predIdx {T : Nat} (t : Fin T) : Fin T :=
>   if h : t.val = 0 then ⟨T - 1, by omega⟩ else ⟨t.val - 1, by omega⟩
> 
> /-- Cyclic successor index on `Fin T`: inverse of `predIdx`. -/
> 
> def nextIdx {T : Nat} (t : Fin T) : Fin T :=
>   if h : t.val + 1 < T then ⟨t.val + 1, h⟩ else ⟨0, by omega⟩
> 
> theorem predIdx_nextIdx {T : Nat} (t : Fin T) : predIdx (nextIdx t) = t := by
>   unfold nextIdx predIdx
>   by_cases h : t.val + 1 < T
>   · simp [h]
>   · simp only [h, dite_false, dite_true]
>     apply Fin.ext; simp; omega
> 
> theorem nextIdx_predIdx {T : Nat} (t : Fin T) : nextIdx (predIdx t) = t := by
>   unfold predIdx nextIdx
>   by_cases h : t.val = 0
>   · simp only [h, dite_true]
>     have hlt : ¬ (T - 1 + 1 < T) := by omega
>     simp only [hlt, dite_false]
>     exact Fin.ext h.symm
>   · simp only [h, dite_false]
>     have hlt : t.val - 1 + 1 < T := by omega
>     simp only [hlt, dite_true]
>     apply Fin.ext; simp; omega
> 
> /-- The cyclic predecessor permutation `predPerm : Perm T`. -/
> 
> def predPerm (T : Nat) : Perm T :=
>   ⟨predIdx, nextIdx, nextIdx_predIdx, predIdx_nextIdx⟩
> 
> /-- The cyclic increment permutation `σ_+` corresponding to the true model. -/
> 
> def succPerm (T : Nat) : Perm T :=
>   ⟨nextIdx, predIdx, predIdx_nextIdx, nextIdx_predIdx⟩
> 
> /-- Transformed model probability `p^σ(y | y₀, x, θ, α)` (labels AuxModel, AuxModelSimplified). -/
> 
> def transformedProb {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (σ : Perm T) (α : FixedEffect K Q)
>     (y : OutcomeSeq Q T) : K :=
>   finProd (fun t => stepProb M α t (y (σ.toFun (predIdx t))) (prevChoice y₀ y t))
> 
> theorem transformedProb_succPerm {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (y : OutcomeSeq Q T) :
>     transformedProb M y₀ (succPerm T) α y = jointProb M y₀ α y := by
>   unfold transformedProb jointProb succPerm
>   apply finProd_congr
>   intro t
>   simp [nextIdx_predIdx]
> 
> /-- Fixed-effect-free likelihood ratio `S^σ_{y₀}(y, x, θ)` (label DefS). -/
> 
> def ratioS {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (σ : Perm T) (y : OutcomeSeq Q T) : K :=
>   finProd (fun t => M.w t (y (σ.toFun (predIdx t))) (prevChoice y₀ y t) /
>                     M.w t (y t) (prevChoice y₀ y t))
> 
> /-- **Lemma 2 (`lemma:SnoAlpha`)**: For any permutation `σ`,
>     `p^σ(y | y₀, α) = S^σ_{y₀}(y) * p(y | y₀, α)`, so the ratio is free of `α`. -/
> 
> theorem lemma_SnoAlpha {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (σ : Perm T) (α : FixedEffect K Q)
>     (y : OutcomeSeq Q T) :
>     transformedProb M y₀ σ α y = ratioS M y₀ σ y * jointProb M y₀ α y := by
>   unfold transformedProb ratioS jointProb stepProb
>   have hD_ne : ∀ t : Fin T, stepDenom M α t (prevChoice y₀ y t) ≠ 0 :=
>     fun t => OrderedField.pos_ne_zero _ (stepDenom_pos hQ M α t _)
>   have hw_ne : ∀ t : Fin T, M.w t (y t) (prevChoice y₀ y t) ≠ 0 :=
>     fun t => OrderedField.pos_ne_zero _ (M.w_pos t _ _)
>   have hη_ne : ∀ t : Fin T, α.η (y t) ≠ 0 :=
>     fun t => OrderedField.pos_ne_zero _ (α.η_pos _)
>   -- Rewrite all three finProds as ratios of numerator finProds over denominator finProds
>   rw [finProd_div _ _ hD_ne, finProd_div _ _ hw_ne, finProd_div _ _ hD_ne]
>   rw [finProd_mul, finProd_mul]
>   -- By permutation invariance, ∏_t η(y_{σ(predIdx t)}) = ∏_t η(y_t)
>   have hη_perm :
>       finProd (fun t => α.η (y (σ.toFun (predIdx t)))) = finProd (fun t => α.η (y t)) := by
>     have h := Perm.finProd_comp (Perm.comp σ (predPerm T)) (fun t => α.η (y t))
>     exact h
>   rw [hη_perm]
>   -- Now cancel the common factor finProd (fun t => M.w t (y t) (prevChoice y₀ y t))
>   have hW_ne : finProd (fun t => M.w t (y t) (prevChoice y₀ y t)) ≠ 0 :=
>     OrderedField.pos_ne_zero _ (finProd_pos _ (fun t => M.w_pos t _ _))
>   have hDen_ne : finProd (fun t => stepDenom M α t (prevChoice y₀ y t)) ≠ 0 :=
>     OrderedField.pos_ne_zero _ (finProd_pos _ (fun t => stepDenom_pos hQ M α t _))
>   rw [OrderedField.div_mul_div _ _ _ _ hW_ne hDen_ne]
>   -- Goal: (A * H) / D = (A * (B * H)) / (B * D)
>   rw [OrderedField.mul_comm (finProd (fun t => M.w t (y t) (prevChoice y₀ y t)))
>         (finProd (fun t => α.η (y t))),
>       ← OrderedField.mul_assoc,
>       OrderedField.mul_comm (finProd (fun t => M.w t (y t) (prevChoice y₀ y t)))
>         (finProd (fun t => stepDenom M α t (prevChoice y₀ y t)))]
>   exact (div_cancel_right hDen_ne hW_ne).symm
> 
> /-- Last time index `T - 1` (representing period `T` in 1-indexed notation). -/
> 
> def lastIdx {T : Nat} (hT : 0 < T) : Fin T := ⟨T - 1, by omega⟩
> 
> /-- Generation order `τ(k) = σ^{k+1}(T)` (label TauDefinition). -/
> 
> def genOrder {T : Nat} (hT : 0 < T) (σ : Perm T) (k : Fin T) : Fin T :=
>   Perm.iterate σ (k.val + 1) (lastIdx hT)
> 
> /-- A cyclic permutation of `Fin T` bundled with its bijective generation order `τ`
>     satisfying `τ(k) = σ^{k+1}(T)` and `τ(T - 1) = T - 1`. -/
> 
> structure CyclicPerm (T : Nat) (hT : 0 < T) where
>   σ : Perm T
>   τ : Perm T
>   τ_eq : ∀ k : Fin T, τ.toFun k = genOrder hT σ k
>   τ_last : τ.toFun (lastIdx hT) = lastIdx hT
> 
> /-- Construct a `CyclicPerm` directly from any generation-order permutation `τ`
>     satisfying `τ(T - 1) = T - 1`.
>     Specifically, `σ(x) = τ(nextIdx(τ⁻¹(x)))`. -/
> 
> def CyclicPerm.ofGenOrder {T : Nat} (hT : 0 < T) (τ : Perm T)
>     (hlast : τ.toFun (lastIdx hT) = lastIdx hT) : CyclicPerm T hT where
>   σ := Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))
>   τ := τ
>   τ_last := hlast
>   τ_eq := by
>     intro k
>     unfold genOrder
>     have hiter : ∀ m (hm : m < T),
>         Perm.iterate (Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))) (m + 1) (lastIdx hT) =
>         τ.toFun ⟨m, hm⟩ := by
>       intro m
>       induction m with
>       | zero =>
>         intro hm
>         simp only [Perm.iterate, Perm.comp, Perm.symm, succPerm]
>         have hinv : τ.invFun (lastIdx hT) = lastIdx hT := by
>           have h1 := congrArg τ.invFun hlast
>           rw [τ.left_inv] at h1
>           exact h1.symm
>         rw [hinv]
>         unfold nextIdx lastIdx
>         have hnot : ¬ (T - 1 + 1 < T) := by omega
>         simp [hnot]
>       | succ m ih =>
>         intro hm
>         change (Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))).toFun
>           (Perm.iterate (Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))) (m + 1) (lastIdx hT)) =
>           τ.toFun ⟨m + 1, hm⟩
>         rw [ih (by omega)]
>         simp only [Perm.comp, Perm.symm, succPerm, τ.left_inv]
>         unfold nextIdx
>         have hlt : m + 1 < T := hm
>         simp [hlt]
>     exact (hiter k.val k.isLt).symm
> 
> /-- Time period index associated with step `k` of a cyclic permutation's Markov chain. -/
> 
> def chainPeriod {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) (k : Fin T) : Fin T :=
>   if h : k.val = 0 then ⟨0, hT⟩ else nextIdx (c.τ.toFun ⟨k.val - 1, by omega⟩)
> 
> def chainPeriod_bijective {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) :
>     Perm T :=
>   Perm.comp (succPerm T) (Perm.comp c.τ (predPerm T))
> 
> theorem chainPeriod_eq {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) (k : Fin T) :
>     chainPeriod hT c k = (chainPeriod_bijective hT c).toFun k := by
>   unfold chainPeriod chainPeriod_bijective Perm.comp succPerm predPerm
>   by_cases h : k.val = 0
>   · simp only [h, dite_true, predIdx]
>     have hl : c.τ.toFun ⟨T - 1, by omega⟩ = lastIdx hT := c.τ_last
>     rw [hl]
>     unfold nextIdx lastIdx
>     have hnot : ¬ (T - 1 + 1 < T) := by omega
>     simp [hnot]
>   · simp only [h, dite_false, predIdx]
> 
> theorem cyclic_step_eq {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) (k : Fin T) :
>     c.σ.toFun (predIdx (chainPeriod hT c k)) = c.τ.toFun k := by
>   rw [chainPeriod_eq]
>   unfold chainPeriod_bijective Perm.comp succPerm predPerm
>   simp only [predIdx_nextIdx]
>   by_cases h : k.val = 0
>   · simp only [predIdx, h, dite_true]
>     have hl : c.τ.toFun ⟨T - 1, by omega⟩ = lastIdx hT := c.τ_last
>     rw [hl, c.τ_eq k]
>     unfold genOrder
>     simp [h, Perm.iterate]
>   · simp only [predIdx, h, dite_false]
>     rw [c.τ_eq ⟨k.val - 1, by omega⟩, c.τ_eq k]
>     unfold genOrder
>     have hk : k.val - 1 + 1 + 1 = k.val + 1 := by omega
>     rw [← hk]; rfl
> 
> theorem cyclic_prevChoice_eq {Q T : Nat} (hT : 0 < T) (c : CyclicPerm T hT)
>     (y₀ : Fin Q) (y : OutcomeSeq Q T) (k : Fin T) :
>     prevChoice y₀ y (chainPeriod hT c k) =
>       prevChoice y₀ (fun i => y (c.τ.toFun i)) k := by
>   by_cases h : k.val = 0
>   · simp only [chainPeriod, h, dite_true, prevChoice]
>   · have hne : c.τ.toFun ⟨k.val - 1, by omega⟩ ≠ lastIdx hT := by
>       intro heq
>       rw [← c.τ_last] at heq
>       have hidx := c.τ.injective heq
>       have hval := congrArg Fin.val hidx
>       simp only [lastIdx] at hval
>       omega
>     have hlt : (c.τ.toFun ⟨k.val - 1, by omega⟩).val + 1 < T := by
>       have := (c.τ.toFun ⟨k.val - 1, by omega⟩).isLt
>       have hne' : (c.τ.toFun ⟨k.val - 1, by omega⟩).val ≠ T - 1 := by
>         intro hv; exact hne (Fin.ext hv)
>       omega
>     simp only [chainPeriod, h, dite_false, nextIdx, hlt, dite_true, prevChoice]
>     have hnz : ¬ ((c.τ.toFun ⟨k.val - 1, by omega⟩).val + 1 = 0) := by omega
>     simp only [hnz, dite_false]
>     congr 1
> 
> /-- **Markov Factorization (label AuxModelTau)**:
>     Rewriting `p^σ` in generation order `τ` yields a standard `T`-step Markov chain. -/
> 
> theorem transformedProb_markov {K : Type} [OrderedField K] {Q T : Nat} (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (c : CyclicPerm T hT) (α : FixedEffect K Q)
>     (y : OutcomeSeq Q T) :
>     transformedProb M y₀ c.σ α y =
>       finProd (fun k =>
>         stepProb M α (chainPeriod hT c k) (y (c.τ.toFun k))
>           (prevChoice y₀ (fun i => y (c.τ.toFun i)) k)) := by
>   unfold transformedProb
>   rw [← Perm.finProd_comp (chainPeriod_bijective hT c)]
>   apply finProd_congr
>   intro k
>   rw [← chainPeriod_eq hT c k, cyclic_step_eq hT c k, cyclic_prevChoice_eq hT c y₀ y k]
> 
> /-! ### Generic Markov Chain Summation & Prefix Conditioning -/
> 
> section MarkovSum
> 
> variable {K : Type} [OrderedField K]
> 
> /-- Product of a `T`-step Markov chain with transition kernels `P_t(q | r)`. -/
> 
> def markovProd {Q : Nat} : {T : Nat} → (Fin T → Fin Q → Fin Q → K) →
>     Fin Q → OutcomeSeq Q T → K
>   | 0, _, _, _ => 1
>   | T + 1, P, y₀, y =>
>     P ⟨0, Nat.zero_lt_succ T⟩ (y ⟨0, Nat.zero_lt_succ T⟩) y₀ *
>       markovProd (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (y ⟨0, Nat.zero_lt_succ T⟩)
>         (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
> 
> theorem finProd_eq_markovProd {Q T : Nat} (P : Fin T → Fin Q → Fin Q → K)
>     (y₀ : Fin Q) (y : OutcomeSeq Q T) :
>     finProd (fun t => P t (y t) (prevChoice y₀ y t)) = markovProd P y₀ y := by
>   induction T generalizing y₀ with
>   | zero => rfl
>   | succ T ih =>
>     unfold finProd
>     rw [List.finRange_succ, List.map_cons, listProd, List.map_map]
>     simp only [markovProd, prevChoice, Function.comp_def]
>     congr 1
>     have htail :
>         listProd ((List.finRange T).map (fun i =>
>           P i.succ (y i.succ) (if h : i.succ.val = 0 then y₀ else y ⟨i.succ.val - 1, by omega⟩))) =
>         finProd (fun i =>
>           P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
>             (y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>             (prevChoice (y ⟨0, Nat.zero_lt_succ T⟩)
>               (fun j => y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) i)) := by
>       unfold finProd
>       congr 1
>       apply List.map_congr_left
>       intro i _
>       simp only [Fin.succ, prevChoice]
>       by_cases hi : i.val = 0
>       · simp only [hi, dite_true]
>         have hnz : ¬ (0 + 1 = 0) := by omega
>         simp [hnz]
>       · simp only [hi, dite_false]
>         have hnz : ¬ (i.val + 1 = 0) := by omega
>         simp only [hnz, dite_false]
>         congr 2; apply Fin.ext; simp; omega
>     rw [htail]
>     exact ih (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>       (y ⟨0, Nat.zero_lt_succ T⟩)
>       (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
> 
> /-- Summing a normalized Markov chain over all outcome sequences yields `1`. -/
> 
> theorem seqSum_markovProd {Q T : Nat} (P : Fin T → Fin Q → Fin Q → K)
>     (hP : ∀ t r, finSum (fun q => P t q r) = 1) (y₀ : Fin Q) :
>     seqSum (fun y => markovProd P y₀ y) = 1 := by
>   induction T generalizing y₀ with
>   | zero =>
>     simp [seqSum, allSeqs, listSum, markovProd, add_zero]
>   | succ T ih =>
>     unfold seqSum allSeqs
>     rw [listSum_flatMap]
>     have hstep : ∀ q ∈ List.finRange Q,
>         listSum (((allSeqs Q T).map (consSeq q)).map (fun y => markovProd P y₀ y)) =
>         P ⟨0, Nat.zero_lt_succ T⟩ q y₀ := by
>       intro q _
>       simp only [List.map_map, Function.comp_def]
>       have hcongr :
>           (allSeqs Q T).map (fun y => markovProd P y₀ (consSeq q y)) =
>           (allSeqs Q T).map (fun y =>
>             P ⟨0, Nat.zero_lt_succ T⟩ q y₀ *
>               markovProd (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) q y) := by
>         apply List.map_congr_left
>         intro y _
>         simp only [markovProd, consSeq_zero, consSeq_succ]
>       rw [hcongr, listSum_map_mul_left]
>       have hih := ih (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (fun i r => hP ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ r) q
>       unfold seqSum at hih
>       rw [hih, mul_one]
>     rw [List.map_congr_left hstep]
>     exact hP ⟨0, Nat.zero_lt_succ T⟩ y₀
> 
> /-- Prefix indicator `∏_{j=0}^{m-1} 1{y_j = qs_j}` for `m ≤ T`. -/
> 
> def prefixInd {Q : Nat} : {T : Nat} → (m : Nat) → (Fin m → Fin Q) →
>     OutcomeSeq Q T → K
>   | _, 0, _, _ => 1
>   | 0, _ + 1, _, _ => 1
>   | T + 1, m + 1, qs, y =>
>     ind (y ⟨0, Nat.zero_lt_succ T⟩) (qs ⟨0, Nat.zero_lt_succ m⟩) *
>       prefixInd m (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
> 
> /-- Exact prefix transition probability `∏_{j=0}^{m-1} P_j(qs_j | prev_j)`. -/
> 
> def prefixProb {Q : Nat} : {T : Nat} → (m : Nat) → (Fin T → Fin Q → Fin Q → K) →
>     Fin Q → (Fin m → Fin Q) → K
>   | _, 0, _, _, _ => 1
>   | 0, _ + 1, _, _, _ => 1
>   | T + 1, m + 1, P, y₀, qs =>
>     P ⟨0, Nat.zero_lt_succ T⟩ (qs ⟨0, Nat.zero_lt_succ m⟩) y₀ *
>       prefixProb m (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (qs ⟨0, Nat.zero_lt_succ m⟩)
>         (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
> 
> theorem listSum_finRange_ind_mul {Q : Nat} (q₀ : Fin Q) (f : Fin Q → K) :
>     listSum ((List.finRange Q).map (fun q => ind q q₀ * f q)) = f q₀ := by
>   have hnodup : (List.finRange Q).Nodup := List.nodup_finRange Q
>   have hmem : q₀ ∈ List.finRange Q := List.mem_finRange q₀
>   generalize List.finRange Q = l at hnodup hmem
>   induction l with
>   | nil => cases hmem
>   | cons x xs ih =>
>     rw [List.nodup_cons] at hnodup
>     simp only [List.map_cons, listSum]
>     by_cases hxq : x = q₀
>     · subst hxq
>       simp only [ind, ite_true, OrderedField.one_mul]
>       have hrest : listSum (xs.map (fun q => (if q = x then (1 : K) else 0) * f q)) = 0 := by
>         have hzero : xs.map (fun q => (if q = x then (1 : K) else 0) * f q) =
>             xs.map (fun _ => (0 : K)) := by
>           apply List.map_congr_left
>           intro q hq
>           have hne : q ≠ x := fun heq => hnodup.1 (heq ▸ hq)
>           simp [hne, zero_mul]
>         rw [hzero, listSum_map_zero]
>       rw [hrest, add_zero]
>     · simp only [ind, hxq, ite_false, zero_mul, OrderedField.zero_add]
>       have hmem' : q₀ ∈ xs := by
>         cases hmem with
>         | head => exact absurd rfl hxq
>         | tail _ hm => exact hm
>       exact ih hnodup.2 hmem'
> 
> /-- Summing a prefix-conditioned Markov chain telescopes the suffix to `1`,
>     leaving `prefixProb m P y₀ qs`, which depends only on `P_0, ..., P_{m-1}`. -/
> 
> theorem seqSum_prefixInd_markovProd {Q T : Nat} (m : Nat) (hm : m ≤ T)
>     (P : Fin T → Fin Q → Fin Q → K) (hP : ∀ t r, finSum (fun q => P t q r) = 1)
>     (y₀ : Fin Q) (qs : Fin m → Fin Q) :
>     seqSum (fun y => prefixInd m qs y * markovProd P y₀ y) = prefixProb m P y₀ qs := by
>   induction m generalizing T y₀ with
>   | zero =>
>     simp only [prefixInd, prefixProb]
>     rw [seqSum_congr (fun y => OrderedField.one_mul _)]
>     exact seqSum_markovProd P hP y₀
>   | succ m ih =>
>     match T with
>     | 0 => omega
>     | T + 1 =>
>       unfold seqSum allSeqs
>       rw [listSum_flatMap]
>       have hstep : ∀ q ∈ List.finRange Q,
>           listSum (((allSeqs Q T).map (consSeq q)).map
>             (fun y => prefixInd (m + 1) qs y * markovProd P y₀ y)) =
>           ind q (qs ⟨0, Nat.zero_lt_succ m⟩) *
>             (P ⟨0, Nat.zero_lt_succ T⟩ q y₀ *
>               prefixProb m (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>                 q (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
>         intro q _
>         simp only [List.map_map, Function.comp_def]
>         have hcongr :
>             (allSeqs Q T).map (fun y =>
>               prefixInd (m + 1) qs (consSeq q y) * markovProd P y₀ (consSeq q y)) =
>             (allSeqs Q T).map (fun y =>
>               (ind q (qs ⟨0, Nat.zero_lt_succ m⟩) * P ⟨0, Nat.zero_lt_succ T⟩ q y₀) *
>                 (prefixInd m (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) y *
>                   markovProd (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) q y)) := by
>           apply List.map_congr_left
>           intro y _
>           simp only [prefixInd, markovProd, consSeq_zero, consSeq_succ]
>           rw [OrderedField.mul_assoc (ind q (qs ⟨0, Nat.zero_lt_succ m⟩)),
>               OrderedField.mul_assoc (ind q (qs ⟨0, Nat.zero_lt_succ m⟩)),
>               ← OrderedField.mul_assoc (prefixInd m _ y),
>               OrderedField.mul_comm (prefixInd m _ y) (P ⟨0, Nat.zero_lt_succ T⟩ q y₀),
>               OrderedField.mul_assoc (P ⟨0, Nat.zero_lt_succ T⟩ q y₀)]
>         rw [hcongr, listSum_map_mul_left]
>         have hih := ih (Nat.le_of_succ_le_succ hm)
>           (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>           (fun i r => hP ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ r)
>           q (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         unfold seqSum at hih
>         rw [hih, OrderedField.mul_assoc]
>       rw [List.map_congr_left hstep, listSum_finRange_ind_mul]
>       rfl
> 
> theorem prefixProb_congr {Q T : Nat} (m : Nat) (hm : m ≤ T)
>     (P₁ P₂ : Fin T → Fin Q → Fin Q → K)
>     (hagree : ∀ (j : Fin T), j.val < m → P₁ j = P₂ j)
>     (y₀ : Fin Q) (qs : Fin m → Fin Q) :
>     prefixProb m P₁ y₀ qs = prefixProb m P₂ y₀ qs := by
>   induction m generalizing T y₀ with
>   | zero => cases T <;> rfl
>   | succ m ih =>
>     match T with
>     | 0 => omega
>     | T + 1 =>
>       simp only [prefixProb]
>       have h0 : P₁ ⟨0, Nat.zero_lt_succ T⟩ = P₂ ⟨0, Nat.zero_lt_succ T⟩ :=
>         hagree ⟨0, Nat.zero_lt_succ T⟩ (Nat.zero_lt_succ m)
>       rw [h0]
>       congr 1
>       exact ih (Nat.le_of_succ_le_succ hm)
>         (fun i => P₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (fun i => P₂ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (fun j hj => hagree ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hj))
>         _ _
> 
> end MarkovSum
> 
> /-- **Lemma 1 (`lemma:cyclic`)**: For any cyclic permutation `σ`,
>     `∑_y p^σ(y | y₀, α) = 1`. -/
> 
> theorem lemma_cyclic {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (c : CyclicPerm T hT) (α : FixedEffect K Q) :
>     seqSum (fun y => transformedProb M y₀ c.σ α y) = 1 := by
>   rw [seqSum_congr (fun y => transformedProb_markov hT M y₀ c α y)]
>   rw [← seqSum_reindex c.τ]
>   have hcongr : ∀ y : OutcomeSeq Q T,
>       finProd (fun k =>
>         stepProb M α (chainPeriod hT c k) (y (c.τ.invFun (c.τ.toFun k)))
>           (prevChoice y₀ (fun i => y (c.τ.invFun (c.τ.toFun i))) k)) =
>       markovProd (fun k => stepProb M α (chainPeriod hT c k)) y₀ y := by
>     intro y
>     rw [← finProd_eq_markovProd]
>     apply finProd_congr
>     intro k
>     simp [c.τ.left_inv]
>   rw [seqSum_congr hcongr]
>   exact seqSum_markovProd _ (fun k r => stepProb_sum_one hQ M α (chainPeriod hT c k) r) y₀
> 
> /-! ## Section 8: Permutation-Differencing Moment Construction (Theorem 1, label th:MainTheorem) -/
> 
> /-- Append one choice `q` to a prefix vector `qs : Fin k → Fin Q`. -/
> 
> def snocChoice {Q k : Nat} (qs : Fin k → Fin Q) (q : Fin Q) : Fin (k + 1) → Fin Q :=
>   fun i => if h : i.val < k then qs ⟨i.val, h⟩ else q
> 
> /-- Indicator for the first `k` positions of `τ` matching `qs` AND position `k` matching `q`. -/
> 
> def prefixChoiceInd {K : Type} [OrderedField K] {Q T : Nat} (hT : 0 < T)
>     (c : CyclicPerm T hT) (k : Nat) (_hk : k < T)
>     (qs : Fin k → Fin Q) (q : Fin Q) (y : OutcomeSeq Q T) : K :=
>   prefixInd (k + 1) (snocChoice qs q) (fun i => y (c.τ.toFun i))
> 
> /-- Theorem 1 weighted moment function (label MainMoment, times prefix indicators):
>     `m(y) = (∏_{j<k} 1{y_{τ₁(j)} = qs_j}) * (1{y_{τ₁(k)} = q} S^{σ₁}(y) - 1{y_{τ₂(k)} = q} S^{σ₂}(y))`
>     when `τ₁` and `τ₂` agree before position `k` (`mainMoment_eq`). In general the second term
>     carries the prefix indicators of `τ₂`. -/
> 
> def mainMoment {K : Type} [OrderedField K] {Q T : Nat} (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (c₁ c₂ : CyclicPerm T hT) (k : Nat) (hk : k < T)
>     (qs : Fin k → Fin Q) (q : Fin Q) (y : OutcomeSeq Q T) : K :=
>   prefixChoiceInd hT c₁ k hk qs q y * ratioS M y₀ c₁.σ y -
>     prefixChoiceInd hT c₂ k hk qs q y * ratioS M y₀ c₂.σ y
> 
> /-- **Theorem 1 (`th:MainTheorem`)**: If two cyclic permutations `c₁, c₂` agree on the first `k`
>     entries of their generation orders (`τ₁(j) = τ₂(j)` for all `j < k`), then for any
>     prefix values `qs : Fin k → Fin Q` and target choice `q : Fin Q`, `mainMoment` is a
>     valid fixed-effect-free moment function in `M(Q, T)`. -/
> 
> theorem theorem_MainTheorem {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (c₁ c₂ : CyclicPerm T hT) (k : Nat) (hk : k < T)
>     (hagree : ∀ (j : Fin T), j.val < k → c₁.τ.toFun j = c₂.τ.toFun j)
>     (qs : Fin k → Fin Q) (q : Fin Q) :
>     IsValidMoment M y₀ (mainMoment hT M y₀ c₁ c₂ k hk qs q) := by
>   intro α
>   unfold mainMoment
>   rw [seqSum_congr (fun y => sub_mul _ _ (jointProb M y₀ α y)), seqSum_sub]
>   -- Evaluate each of the two terms using Lemma 2 + Markov factorization + prefix telescoping
>   have heval : ∀ (c : CyclicPerm T hT),
>       seqSum (fun y => prefixChoiceInd hT c k hk qs q y * ratioS M y₀ c.σ y * jointProb M y₀ α y) =
>       prefixProb (k + 1) (fun m => stepProb M α (chainPeriod hT c m)) y₀ (snocChoice qs q) := by
>     intro c
>     have h1 : ∀ y : OutcomeSeq Q T,
>         prefixChoiceInd hT c k hk qs q y * ratioS M y₀ c.σ y * jointProb M y₀ α y =
>         prefixInd (k + 1) (snocChoice qs q) (fun i => y (c.τ.toFun i)) *
>           finProd (fun m =>
>             stepProb M α (chainPeriod hT c m) (y (c.τ.toFun m))
>               (prevChoice y₀ (fun i => y (c.τ.toFun i)) m)) := by
>       intro y
>       rw [OrderedField.mul_assoc, ← lemma_SnoAlpha hQ M y₀ c.σ α y,
>           transformedProb_markov hT M y₀ c α y]
>       rfl
>     rw [seqSum_congr h1, ← seqSum_reindex c.τ]
>     have h2 : ∀ y : OutcomeSeq Q T,
>         prefixInd (k + 1) (snocChoice qs q) (fun i => y (c.τ.invFun (c.τ.toFun i))) *
>           finProd (fun m =>
>             stepProb M α (chainPeriod hT c m) (y (c.τ.invFun (c.τ.toFun m)))
>               (prevChoice y₀ (fun i => y (c.τ.invFun (c.τ.toFun i))) m)) =
>         prefixInd (k + 1) (snocChoice qs q) y *
>           markovProd (fun m => stepProb M α (chainPeriod hT c m)) y₀ y := by
>       intro y
>       have hsimp : (fun i => y (c.τ.invFun (c.τ.toFun i))) = y := by
>         funext i; exact congrArg y (c.τ.left_inv i)
>       rw [hsimp]
>       congr 1
>       rw [← finProd_eq_markovProd]
>       apply finProd_congr
>       intro m
>       simp [c.τ.left_inv]
>     rw [seqSum_congr h2]
>     exact seqSum_prefixInd_markovProd (k + 1) hk _
>       (fun m r => stepProb_sum_one hQ M α (chainPeriod hT c m) r) y₀ (snocChoice qs q)
>   rw [heval c₁, heval c₂]
>   -- Show chainPeriod agrees for all m < k + 1
>   have hP_agree : ∀ (m : Fin T), m.val < k + 1 →
>       stepProb M α (chainPeriod hT c₁ m) = stepProb M α (chainPeriod hT c₂ m) := by
>     intro m hm
>     unfold chainPeriod
>     by_cases hm0 : m.val = 0
>     · simp [hm0]
>     · simp only [hm0, dite_false]
>       have hlt : (⟨m.val - 1, by omega⟩ : Fin T).val < k := by simp; omega
>       rw [hagree ⟨m.val - 1, by omega⟩ hlt]
>   rw [prefixProb_congr (k + 1) hk _ _ hP_agree y₀ (snocChoice qs q)]
>   exact sub_self _
> 
> /-! ## Section 8b: Theorem 1 for a general weighting function -/
> 
> section GeneralWeight
> 
> variable {K : Type} [OrderedField K]
> 
> open Classical in
> /-- A product of coordinate indicators is the indicator of equality of vectors. -/
> 
> theorem finProd_ind {Q n : Nat} (u v : Fin n → Fin Q) :
>     finProd (K := K) (fun i => ind (u i) (v i)) = if u = v then 1 else 0 := by
>   by_cases h : u = v
>   · subst h
>     simp only [ite_true]
>     unfold finProd
>     have : ∀ l : List (Fin n), listProd (l.map (fun i => ind (K := K) (u i) (u i))) = 1 := by
>       intro l
>       induction l with
>       | nil => rfl
>       | cons x xs ih =>
>         simp only [List.map_cons, listProd, ih]
>         simp [ind, OrderedField.one_mul]
>     exact this _
>   · simp only [h, ite_false]
>     have hex : ∃ i, u i ≠ v i := Classical.byContradiction fun hc =>
>       h (funext fun i => Classical.byContradiction fun hi => hc ⟨i, hi⟩)
>     obtain ⟨i, hi⟩ := hex
>     unfold finProd
>     have : ∀ l : List (Fin n), i ∈ l → listProd (l.map (fun i => ind (K := K) (u i) (v i))) = 0 := by
>       intro l hl
>       induction l with
>       | nil => cases hl
>       | cons x xs ih =>
>         simp only [List.map_cons, listProd]
>         cases hl with
>         | head => simp [ind, hi, zero_mul]
>         | tail _ hm => rw [ih hm, mul_zero]
>     exact this _ (List.mem_finRange i)
> 
> /-- The prefix indicator of `snocChoice qs q`, for the first `k + 1` coordinates of `z`, is the
>     product of the `k` individual indicators and the final one. -/
> 
> theorem prefixInd_snoc {Q T : Nat} (k : Nat) (hk : k < T) (qs : Fin k → Fin Q) (q : Fin Q)
>     (z : OutcomeSeq Q T) :
>     prefixInd (K := K) (k + 1) (snocChoice qs q) z =
>       finProd (fun i : Fin k => ind (z ⟨i.val, by omega⟩) (qs i)) * ind (z ⟨k, hk⟩) q := by
>   induction k generalizing T with
>   | zero =>
>     match T, hk with
>     | T + 1, _ =>
>       simp [prefixInd, snocChoice, finProd, listProd, OrderedField.one_mul, mul_one]
>   | succ k ih =>
>     match T, hk with
>     | T + 1, hk =>
>       have hrest : (fun i : Fin (k + 1) =>
>           snocChoice qs q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
>           snocChoice (fun i : Fin k => qs ⟨i.val + 1, by omega⟩) q := by
>         funext i
>         by_cases hi : i.val < k
>         · simp [snocChoice, hi]
>         · simp [snocChoice, hi]
>       rw [prefixInd, hrest, ih (by omega)]
>       unfold finProd
>       rw [List.finRange_succ, List.map_cons, listProd, List.map_map, OrderedField.mul_assoc]
>       simp only [snocChoice, Function.comp_def]
>       rfl
> 
> /-- `mainMoment` written out as in the paper (label MainMoment, multiplied by the prefix
>     indicators): when `τ₁` and `τ₂` agree before position `k`,
>     `m(y) = (∏_{j<k} 1{y_{τ₁(j)} = qs_j}) * (1{y_{τ₁(k)} = q} S^{σ₁}(y) - 1{y_{τ₂(k)} = q} S^{σ₂}(y))`. -/
> 
> theorem mainMoment_eq {Q T : Nat} (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (c₁ c₂ : CyclicPerm T hT) (k : Nat) (hk : k < T)
>     (hagree : ∀ (j : Fin T), j.val < k → c₁.τ.toFun j = c₂.τ.toFun j)
>     (qs : Fin k → Fin Q) (q : Fin Q) (y : OutcomeSeq Q T) :
>     mainMoment hT M y₀ c₁ c₂ k hk qs q y =
>       finProd (fun i : Fin k => ind (y (c₁.τ.toFun ⟨i.val, by omega⟩)) (qs i)) *
>         (ind (y (c₁.τ.toFun ⟨k, hk⟩)) q * ratioS M y₀ c₁.σ y -
>           ind (y (c₂.τ.toFun ⟨k, hk⟩)) q * ratioS M y₀ c₂.σ y) := by
>   have h2 : finProd (K := K) (fun i : Fin k => ind (y (c₂.τ.toFun ⟨i.val, by omega⟩)) (qs i)) =
>       finProd (fun i : Fin k => ind (y (c₁.τ.toFun ⟨i.val, by omega⟩)) (qs i)) := by
>     apply finProd_congr
>     intro i
>     rw [hagree ⟨i.val, by omega⟩ i.isLt]
>   unfold mainMoment prefixChoiceInd
>   rw [prefixInd_snoc k hk, prefixInd_snoc k hk, h2, mul_sub,
>       OrderedField.mul_assoc, OrderedField.mul_assoc]
> 
> open Classical in
> /-- Picking out one term of a duplicate-free sum with an indicator. -/
> 
> theorem listSum_ite_eq_mul {α : Type} (l : List α) (hl : l.Nodup) (a : α)
>     (ha : a ∈ l) (f : α → K) :
>     listSum (l.map (fun x => f x * (if a = x then 1 else 0))) = f a := by
>   induction l with
>   | nil => cases ha
>   | cons x xs ih =>
>     rw [List.nodup_cons] at hl
>     simp only [List.map_cons, listSum]
>     by_cases hx : a = x
>     · subst hx
>       have hz : xs.map (fun x => f x * (if a = x then (1 : K) else 0)) = xs.map (fun _ => 0) := by
>         apply List.map_congr_left
>         intro b hb
>         have : a ≠ b := fun h => hl.1 (h ▸ hb)
>         simp [this, mul_zero]
>       rw [hz, listSum_map_zero]
>       simp [mul_one, add_zero]
>     · have ha' : a ∈ xs := by
>         cases ha with
>         | head => exact absurd rfl hx
>         | tail _ h => exact h
>       rw [ih hl.2 ha']
>       simp [hx, mul_zero, OrderedField.zero_add]
> 
> /-- A finite sum of valid moment functions is a valid moment function. -/
> 
> theorem validMoment_listSum {Q T : Nat} (M : MNLWeights K Q T) (y₀ : Fin Q) {α : Type}
>     (l : List α) (f : α → OutcomeSeq Q T → K) (hf : ∀ a ∈ l, IsValidMoment M y₀ (f a)) :
>     IsValidMoment M y₀ (fun y => listSum (l.map (fun a => f a y))) := by
>   induction l with
>   | nil => exact validMoment_zero M y₀
>   | cons a l ih =>
>     exact validMoment_add M y₀ (hf a (List.mem_cons_self ..))
>       (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))
> 
> open Classical in
> /-- **Theorem 1 with a general weighting function (label MainMomentUnconditional)**: if `τ₁` and
>     `τ₂` agree before position `k`, then for every `g : {1, ..., Q}^k → K` and every `q`,
>     `y ↦ g(y_{τ₁(0)}, ..., y_{τ₁(k-1)}) * (1{y_{τ₁(k)} = q} S^{σ₁}(y) - 1{y_{τ₂(k)} = q} S^{σ₂}(y))`
>     is a valid moment function. Here `k` is 0-based, so it is the paper's `k - 1`. The paper also
>     assumes that `k` is the first position where the orders differ; that is not needed here. -/
> 
> theorem theorem_MainTheorem_weighted {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
>     (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (c₁ c₂ : CyclicPerm T hT) (k : Nat) (hk : k < T)
>     (hagree : ∀ (j : Fin T), j.val < k → c₁.τ.toFun j = c₂.τ.toFun j)
>     (g : (Fin k → Fin Q) → K) (q : Fin Q) :
>     IsValidMoment M y₀ (fun y =>
>       g (fun i => y (c₁.τ.toFun ⟨i.val, Nat.lt_trans i.isLt hk⟩)) *
>         (ind (y (c₁.τ.toFun ⟨k, hk⟩)) q * ratioS M y₀ c₁.σ y -
>           ind (y (c₂.τ.toFun ⟨k, hk⟩)) q * ratioS M y₀ c₂.σ y)) := by
>   have h := validMoment_listSum M y₀ (allSeqs Q k)
>     (fun qs y => g qs * mainMoment hT M y₀ c₁ c₂ k hk qs q y)
>     (fun qs _ => validMoment_smul M y₀ (g qs)
>       (theorem_MainTheorem hQ hT M y₀ c₁ c₂ k hk hagree qs q))
>   intro α
>   rw [← h α]
>   apply seqSum_congr
>   intro y
>   congr 1
>   have hterm : ∀ qs ∈ allSeqs Q k, g qs * mainMoment hT M y₀ c₁ c₂ k hk qs q y =
>       (g qs * (if (fun i : Fin k => y (c₁.τ.toFun ⟨i.val, Nat.lt_trans i.isLt hk⟩)) = qs
>         then 1 else 0)) *
>         (ind (y (c₁.τ.toFun ⟨k, hk⟩)) q * ratioS M y₀ c₁.σ y -
>           ind (y (c₂.τ.toFun ⟨k, hk⟩)) q * ratioS M y₀ c₂.σ y) := by
>     intro qs _
>     rw [mainMoment_eq hT M y₀ c₁ c₂ k hk hagree, finProd_ind, OrderedField.mul_assoc]
>   dsimp only
>   rw [List.map_congr_left hterm, listSum_map_mul_right,
>       listSum_ite_eq_mul _ (nodup_allSeqs Q k) _ (mem_allSeqs _)]
> 
> end GeneralWeight
> 
> /-! ## Section 9: Exact Counting Formula ℓ(Q, T) and Conjecture 1 (Section 3.4) -/
> 
> /-- Binomial coefficient `C(n, k)`. -/
> 
> def choose : Nat → Nat → Nat
>   | _, 0 => 1
>   | 0, _ + 1 => 0
>   | n + 1, k + 1 => choose n k + choose n (k + 1)
> 
> /-- Exact conjectured dimension `ℓ(Q, T)` of the valid moment space `M(Q, T)` (label CountingFormula):
>     `ℓ(Q, T) = ∑_{j=0}^{T-3} C(T - 1 - max(j - (Q - 2), 0), min(Q - 2, j)) * (T - 2 - j) * Q^{j+1}`. -/
> 
> def ell (Q T : Nat) : Nat :=
>   if T < 3 then 0
>   else
>     ((List.range (T - 2)).map (fun j =>
>       choose (T - 1 - (j - (Q - 2))) (min (Q - 2) j) * (T - 2 - j) * Q ^ (j + 1))).foldl (· + ·) 0
> 
> /-! ### Values of the counting formula in the paper's table (label tab:counting)
> 
> These theorems evaluate the arithmetic formula `ell`; they say nothing about the dimension of the
> moment space. Together, `ell_T1`, `ell_T2` and the `ell_table_*` theorems cover every entry of the
> paper's table, `2 ≤ Q ≤ 8` and `1 ≤ T ≤ 8`. -/
> 
> theorem ell_T1 (Q : Nat) : ell Q 1 = 0 := rfl
> 
> theorem ell_T2 (Q : Nat) : ell Q 2 = 0 := rfl
> 
> theorem ell_T3 (Q : Nat) : ell Q 3 = Q := by
>   simp [ell, List.range, List.range.loop, choose]
> 
> /-- Row `Q = 2` of the table, for `3 ≤ T ≤ 8`. -/
> 
> theorem ell_table_Q2 :
>     ell 2 3 = 2 ∧ ell 2 4 = 8 ∧ ell 2 5 = 22 ∧ ell 2 6 = 52 ∧ ell 2 7 = 114 ∧ ell 2 8 = 240 := by
>   decide
> 
> /-- Row `Q = 3` of the table, for `3 ≤ T ≤ 8`. -/
> 
> theorem ell_table_Q3 :
>     ell 3 3 = 3 ∧ ell 3 4 = 33 ∧ ell 3 5 = 162 ∧ ell 3 6 = 606 ∧ ell 3 7 = 2013 ∧ ell 3 8 = 6327 := by
>   decide
> 
> /-- Row `Q = 4` of the table, for `3 ≤ T ≤ 7`. -/
> 
> theorem ell_table_Q4 :
>     ell 4 3 = 4 ∧ ell 4 4 = 56 ∧ ell 4 5 = 524 ∧ ell 4 6 = 3072 ∧ ell 4 7 = 14548 := by
>   decide
> 
> /-- Row `Q = 5` of the table, for `3 ≤ T ≤ 6`. -/
> 
> theorem ell_table_Q5 :
>     ell 5 3 = 5 ∧ ell 5 4 = 85 ∧ ell 5 5 = 965 ∧ ell 5 6 = 9145 := by
>   decide
> 
> /-- The table entries not covered by the four theorems above: `Q = 4` at `T = 8`, `Q = 5` at
>     `T = 7, 8`, and the rows `Q = 6, 7, 8` for `3 ≤ T ≤ 8`. -/
> 
> theorem ell_table_rest :
>     ell 4 8 = 62536 ∧ ell 5 7 = 62500 ∧ ell 5 8 = 358280 ∧
>     ell 6 3 = 6 ∧ ell 6 4 = 120 ∧ ell 6 5 = 1602 ∧ ell 6 6 = 17844 ∧ ell 6 7 = 179094 ∧
>       ell 6 8 = 1399680 ∧
>     ell 7 3 = 7 ∧ ell 7 4 = 161 ∧ ell 7 5 = 2471 ∧ ell 7 6 = 31633 ∧ ell 7 7 = 364791 ∧
>       ell 7 8 = 3929793 ∧
>     ell 8 3 = 8 ∧ ell 8 4 = 208 ∧ ell 8 5 = 3608 ∧ ell 8 6 = 52192 ∧ ell 8 7 = 679976 ∧
>       ell 8 8 = 8274160 := by
>   decide
> 
> /-! ### Parameterized Index Tuples & Generation Orders (Section 3.4) -/
> 
> /-- Valid index tuple `(j, t, s₁, s₂, q)` parameterizing the `ℓ(Q, T)` moment functions
>     in Section 3.4 (label MomentParameterized) of
>     `arXiv:2610.17104`. Periods are 0-based, so `t`, `s₁`, `s₂` lie in `{0, ..., T - 2}`. -/
> 
> structure MomentIndex (Q T : Nat) where
>   j : Nat
>   hj : j + 3 ≤ T
>   t : List (Fin T)
>   ht_len : t.length = j
>   ht_lt : ∀ x ∈ t, x.val < T - 1
>   ht_sorted : t.Pairwise (fun a b => a.val < b.val)
>   /-- Redundancy-elimination constraint: `t_r = r` for `r < max(0, j - (Q - 2))`. -/
>   ht_prefix : ∀ (r : Nat) (_hr : r < j - (Q - 2)) (hlt : r < t.length),
>     (t[r]'hlt).val = r
>   s₁ : Fin T
>   hs₁_lt : s₁.val < T - 1
>   hs₁_not_mem : s₁ ∉ t
>   hs₁_min : ∀ x : Fin T, x.val < T - 1 → x ∉ t → s₁.val ≤ x.val
>   s₂ : Fin T
>   hs₂_lt : s₂.val < T - 1
>   hs₂_not_mem : s₂ ∉ t
>   hs₂_ne : s₂ ≠ s₁
>   qs : Fin j → Fin Q
>   q₀ : Fin Q
> 
> /-- Remaining elements of `{0, ..., T-2}` outside `t ∪ {s₁, s₂}` in increasing order. -/
> 
> def remainingIndices {Q T : Nat} (idx : MomentIndex Q T) : List (Fin T) :=
>   (List.finRange T).filter (fun x => x.val < T - 1 ∧ x ∉ idx.t ∧ x ≠ idx.s₁ ∧ x ≠ idx.s₂)
> 
> /-- Generation order list `τ₁ = (t₁, ..., t_j, s₁, s₂, r₁, ..., r_{T-j-3}, T-1)`. -/
> 
> def genOrderList₁ {Q T : Nat} (hT : 0 < T) (idx : MomentIndex Q T) : List (Fin T) :=
>   idx.t ++ [idx.s₁, idx.s₂] ++ remainingIndices idx ++ [lastIdx hT]
> 
> /-- Generation order list `τ₂ = (t₁, ..., t_j, s₂, s₁, r₁, ..., r_{T-j-3}, T-1)`. -/
> 
> def genOrderList₂ {Q T : Nat} (hT : 0 < T) (idx : MomentIndex Q T) : List (Fin T) :=
>   idx.t ++ [idx.s₂, idx.s₁] ++ remainingIndices idx ++ [lastIdx hT]
> 
> /-! ### Generation orders of an index as cyclic permutations -/
> 
> theorem getElem_append_last {α : Type} (l : List α) (a : α) (n : Nat)
>     (h : n < (l ++ [a]).length) (hn : n + 1 = (l ++ [a]).length) : (l ++ [a])[n] = a := by
>   have hl : n = l.length := by simp at hn; exact hn
>   subst hl
>   simp
> 
> /-- The permutation `k ↦ l[k]` given by a duplicate-free list `l` containing every element of
>     `Fin T`. -/
> 
> def permOfList {T : Nat} (l : List (Fin T)) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) : Perm T :=
>   have hlen : l.length = T := by
>     have h : l.Perm (List.finRange T) :=
>       (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange T)).2
>         (fun x => by simp [hmem x])
>     simpa using h.length_eq
>   { toFun := fun k => l[k.val]'(by omega)
>     invFun := fun x => ⟨l.idxOf x, by
>       have := List.idxOf_lt_length_iff.2 (hmem x); omega⟩
>     left_inv := fun k => Fin.ext (List.Nodup.idxOf_getElem hnd k.val (by omega))
>     right_inv := fun x => List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hmem x)) }
> 
> theorem permOfList_apply {T : Nat} (l : List (Fin T)) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l)
>     (k : Fin T) (hk : k.val < l.length) : (permOfList l hnd hmem).toFun k = l[k.val] := rfl
> 
> namespace MomentIndex
> 
> variable {Q T : Nat}
> 
> theorem T_pos (idx : MomentIndex Q T) : 0 < T := by have := idx.hj; omega
> 
> theorem mem_remaining (idx : MomentIndex Q T) (x : Fin T) :
>     x ∈ remainingIndices idx ↔ x.val < T - 1 ∧ x ∉ idx.t ∧ x ≠ idx.s₁ ∧ x ≠ idx.s₂ := by
>   simp [remainingIndices]
> 
> /-- Any arrangement `(t, a, b, r, T - 1)` with `{a, b} = {s₁, s₂}` lists `Fin T` without
>     repetition. -/
> 
> theorem order_nodup_mem (idx : MomentIndex Q T) (a b : Fin T)
>     (hab : (a = idx.s₁ ∧ b = idx.s₂) ∨ (a = idx.s₂ ∧ b = idx.s₁)) :
>     (idx.t ++ [a, b] ++ remainingIndices idx ++ [lastIdx idx.T_pos]).Nodup ∧
>       ∀ x, x ∈ idx.t ++ [a, b] ++ remainingIndices idx ++ [lastIdx idx.T_pos] := by
>   have ht : idx.t.Nodup := idx.ht_sorted.imp (fun h he => by subst he; omega)
>   have hr : (remainingIndices idx).Nodup :=
>     List.Pairwise.filter _ (List.nodup_finRange T)
>   have hs1 := idx.hs₁_lt
>   have hs2 := idx.hs₂_lt
>   have hs1' := idx.hs₁_not_mem
>   have hs2' := idx.hs₂_not_mem
>   have hne := idx.hs₂_ne
>   have hT := idx.T_pos
>   have ha : a.val < T - 1 ∧ a ∉ idx.t := by
>     rcases hab with ⟨h, _⟩ | ⟨h, _⟩ <;> subst h <;> exact ⟨by assumption, by assumption⟩
>   have hb : b.val < T - 1 ∧ b ∉ idx.t := by
>     rcases hab with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> exact ⟨by assumption, by assumption⟩
>   have hab' : a ≠ b := by
>     rcases hab with ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h <;> subst h'
>     · exact hne.symm
>     · exact hne
>   have hrem : ∀ x, x ∈ remainingIndices idx ↔ x.val < T - 1 ∧ x ∉ idx.t ∧ x ≠ a ∧ x ≠ b := by
>     intro x
>     rw [mem_remaining]
>     rcases hab with ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h <;> subst h'
>     · exact Iff.rfl
>     · constructor
>       · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h4, h3⟩
>       · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h4, h3⟩
>   refine ⟨?_, ?_⟩
>   · refine Perm.nodup_append_of_disjoint (Perm.nodup_append_of_disjoint
>       (Perm.nodup_append_of_disjoint ht (by simp [hab']) ?_) hr ?_) (by simp) ?_
>     · intro x hx hx'
>       simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
>       rcases hx' with h | h <;> subst h
>       · exact ha.2 hx
>       · exact hb.2 hx
>     · intro x hx hx'
>       have := (hrem x).1 hx'
>       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
>       rcases hx with h | h | h
>       · exact this.2.1 h
>       · exact this.2.2.1 h
>       · exact this.2.2.2 h
>     · intro x hx hx'
>       simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
>       have hv : x.val = T - 1 := by rw [hx']; rfl
>       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
>       rcases hx with (h | h | h) | h
>       · have := idx.ht_lt x h; omega
>       · subst h; omega
>       · subst h; omega
>       · have := ((hrem x).1 h).1; omega
>   · intro x
>     simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hrem]
>     by_cases h1 : x.val < T - 1
>     · by_cases h2 : x ∈ idx.t
>       · exact Or.inl (Or.inl (Or.inl h2))
>       · by_cases h3 : x = a
>         · exact Or.inl (Or.inl (Or.inr (Or.inl h3)))
>         · by_cases h4 : x = b
>           · exact Or.inl (Or.inl (Or.inr (Or.inr h4)))
>           · exact Or.inl (Or.inr ⟨h1, h2, h3, h4⟩)
>     · refine Or.inr (Fin.ext ?_)
>       simp only [lastIdx]; omega
> 
> /-- `genOrderList₁` as a permutation `τ₁` of `Fin T`: `τ₁(k)` is entry `k` of the list. -/
> 
> def tau₁ (idx : MomentIndex Q T) : Perm T :=
>   permOfList (genOrderList₁ idx.T_pos idx)
>     (idx.order_nodup_mem _ _ (Or.inl ⟨rfl, rfl⟩)).1 (idx.order_nodup_mem _ _ (Or.inl ⟨rfl, rfl⟩)).2
> 
> /-- `genOrderList₂` as a permutation `τ₂` of `Fin T`: `τ₂(k)` is entry `k` of the list. -/
> 
> def tau₂ (idx : MomentIndex Q T) : Perm T :=
>   permOfList (genOrderList₂ idx.T_pos idx)
>     (idx.order_nodup_mem _ _ (Or.inr ⟨rfl, rfl⟩)).1 (idx.order_nodup_mem _ _ (Or.inr ⟨rfl, rfl⟩)).2
> 
> theorem length_eq_of_nodup_mem {l : List (Fin T)} (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) :
>     l.length = T := by
>   have h : l.Perm (List.finRange T) :=
>     (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange T)).2 (fun x => by simp [hmem x])
>   simpa using h.length_eq
> 
> theorem length_genOrderList₁ (idx : MomentIndex Q T) :
>     (genOrderList₁ idx.T_pos idx).length = T :=
>   length_eq_of_nodup_mem (idx.order_nodup_mem _ _ (Or.inl ⟨rfl, rfl⟩)).1
>     (idx.order_nodup_mem _ _ (Or.inl ⟨rfl, rfl⟩)).2
> 
> theorem length_genOrderList₂ (idx : MomentIndex Q T) :
>     (genOrderList₂ idx.T_pos idx).length = T :=
>   length_eq_of_nodup_mem (idx.order_nodup_mem _ _ (Or.inr ⟨rfl, rfl⟩)).1
>     (idx.order_nodup_mem _ _ (Or.inr ⟨rfl, rfl⟩)).2
> 
> theorem tau₁_apply (idx : MomentIndex Q T) (k : Fin T) :
>     idx.tau₁.toFun k = (genOrderList₁ idx.T_pos idx)[k.val]'(by
>       rw [idx.length_genOrderList₁]; exact k.isLt) := rfl
> 
> theorem tau₂_apply (idx : MomentIndex Q T) (k : Fin T) :
>     idx.tau₂.toFun k = (genOrderList₂ idx.T_pos idx)[k.val]'(by
>       rw [idx.length_genOrderList₂]; exact k.isLt) := rfl
> 
> theorem tau₁_last (idx : MomentIndex Q T) :
>     idx.tau₁.toFun (lastIdx idx.T_pos) = lastIdx idx.T_pos := by
>   rw [tau₁_apply]
>   have hl := idx.length_genOrderList₁
>   have hT := idx.T_pos
>   exact getElem_append_last _ _ _ _ (by
>     change T - 1 + 1 = (genOrderList₁ idx.T_pos idx).length; omega)
> 
> theorem tau₂_last (idx : MomentIndex Q T) :
>     idx.tau₂.toFun (lastIdx idx.T_pos) = lastIdx idx.T_pos := by
>   rw [tau₂_apply]
>   have hl := idx.length_genOrderList₂
>   have hT := idx.T_pos
>   exact getElem_append_last _ _ _ _ (by
>     change T - 1 + 1 = (genOrderList₂ idx.T_pos idx).length; omega)
> 
> /-- The cyclic permutation `σ₁` whose generation order is `(t, s₁, s₂, r, T)`. -/
> 
> def cyc₁ (idx : MomentIndex Q T) : CyclicPerm T idx.T_pos :=
>   CyclicPerm.ofGenOrder idx.T_pos idx.tau₁ idx.tau₁_last
> 
> /-- The cyclic permutation `σ₂` whose generation order is `(t, s₂, s₁, r, T)`. -/
> 
> def cyc₂ (idx : MomentIndex Q T) : CyclicPerm T idx.T_pos :=
>   CyclicPerm.ofGenOrder idx.T_pos idx.tau₂ idx.tau₂_last
> 
> theorem j_lt (idx : MomentIndex Q T) : idx.j < T := by have := idx.hj; omega
> 
> theorem tau₁_lt_j (idx : MomentIndex Q T) (i : Fin T) (hi : i.val < idx.j) :
>     idx.tau₁.toFun i = idx.t[i.val]'(by rw [idx.ht_len]; exact hi) := by
>   rw [tau₁_apply]
>   have := idx.ht_len
>   simp only [genOrderList₁, List.append_assoc]
>   rw [List.getElem_append_left]
> 
> theorem tau₂_lt_j (idx : MomentIndex Q T) (i : Fin T) (hi : i.val < idx.j) :
>     idx.tau₂.toFun i = idx.t[i.val]'(by rw [idx.ht_len]; exact hi) := by
>   rw [tau₂_apply]
>   have := idx.ht_len
>   simp only [genOrderList₂, List.append_assoc]
>   rw [List.getElem_append_left]
> 
> theorem tau₁_j (idx : MomentIndex Q T) : idx.tau₁.toFun ⟨idx.j, idx.j_lt⟩ = idx.s₁ := by
>   rw [tau₁_apply]
>   have := idx.ht_len
>   simp only [genOrderList₁, List.append_assoc]
>   rw [List.getElem_append_right (by omega)]
>   simp [this]
> 
> theorem tau₂_j (idx : MomentIndex Q T) : idx.tau₂.toFun ⟨idx.j, idx.j_lt⟩ = idx.s₂ := by
>   rw [tau₂_apply]
>   have := idx.ht_len
>   simp only [genOrderList₂, List.append_assoc]
>   rw [List.getElem_append_right (by omega)]
>   simp [this]
> 
> theorem tau_agree (idx : MomentIndex Q T) (i : Fin T) (hi : i.val < idx.j) :
>     idx.cyc₁.τ.toFun i = idx.cyc₂.τ.toFun i :=
>   (idx.tau₁_lt_j i hi).trans (idx.tau₂_lt_j i hi).symm
> 
> end MomentIndex
> 
> /-- **The parameterized moment function (label MomentParameterized)** of an index
>     `(j, t, s₁, s₂, q)`:
>     `(∏_{l=1}^j 1{y_{t_l} = q_l}) * (1{y_{s₁} = q₀} S^{σ₁}(y) - 1{y_{s₂} = q₀} S^{σ₂}(y))`,
>     where `σ₁`, `σ₂` are the cyclic permutations with generation orders
>     `(t, s₁, s₂, r, T)` and `(t, s₂, s₁, r, T)`. -/
> 
> def paramMoment {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (idx : MomentIndex Q T) : OutcomeSeq Q T → K := fun y =>
>   finProd (fun l : Fin idx.j => ind (y (idx.t[l.val]'(by rw [idx.ht_len]; exact l.isLt)))
>       (idx.qs l)) *
>     (ind (y idx.s₁) idx.q₀ * ratioS M y₀ idx.cyc₁.σ y -
>       ind (y idx.s₂) idx.q₀ * ratioS M y₀ idx.cyc₂.σ y)
> 
> /-- `paramMoment` is the Theorem 1 function `mainMoment` for `σ₁`, `σ₂` at position `j`. -/
> 
> theorem paramMoment_eq_mainMoment {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (idx : MomentIndex Q T) :
>     paramMoment M y₀ idx =
>       mainMoment idx.T_pos M y₀ idx.cyc₁ idx.cyc₂ idx.j idx.j_lt idx.qs idx.q₀ := by
>   funext y
>   rw [mainMoment_eq _ _ _ _ _ _ _ idx.tau_agree]
>   have h1 : idx.cyc₁.τ.toFun ⟨idx.j, idx.j_lt⟩ = idx.s₁ := idx.tau₁_j
>   have h2 : idx.cyc₂.τ.toFun ⟨idx.j, idx.j_lt⟩ = idx.s₂ := idx.tau₂_j
>   rw [h1, h2]
>   unfold paramMoment
>   congr 1
>   apply finProd_congr
>   intro l
>   have h : idx.cyc₁.τ.toFun ⟨l.val, Nat.lt_trans l.isLt idx.j_lt⟩ = _ :=
>     idx.tau₁_lt_j ⟨l.val, Nat.lt_trans l.isLt idx.j_lt⟩ l.isLt
>   rw [h]
> 
> /-- Every function of the parameterized family is a valid moment function. -/
> 
> theorem paramMoment_valid {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (idx : MomentIndex Q T) :
>     IsValidMoment M y₀ (paramMoment M y₀ idx) := by
>   rw [paramMoment_eq_mainMoment]
>   exact theorem_MainTheorem (Nat.lt_of_le_of_lt (Nat.zero_le _) y₀.isLt) idx.T_pos M y₀
>     idx.cyc₁ idx.cyc₂ idx.j idx.j_lt idx.tau_agree idx.qs idx.q₀
> 
> /-! ### Enumeration of the index set and the count ℓ(Q, T) -/
> 
> /-- All sublists of `l` of length `m`, i.e. all ways to choose `m` entries in order. -/
> 
> def chooseLists {α : Type} : List α → Nat → List (List α)
>   | _, 0 => [[]]
>   | [], _ + 1 => []
>   | x :: xs, m + 1 => (chooseLists xs m).map (x :: ·) ++ chooseLists xs (m + 1)
> 
> theorem length_chooseLists {α : Type} (l : List α) (m : Nat) :
>     (chooseLists l m).length = choose l.length m := by
>   induction l generalizing m with
>   | nil => cases m <;> simp [chooseLists, choose]
>   | cons x xs ih => cases m <;> simp [chooseLists, choose, ih]
> 
> theorem mem_chooseLists {α : Type} (l : List α) (m : Nat) (a : List α) :
>     a ∈ chooseLists l m ↔ a.Sublist l ∧ a.length = m := by
>   induction l generalizing m a with
>   | nil =>
>     cases m with
>     | zero => simp only [chooseLists, List.mem_singleton, List.sublist_nil]
>               exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
>     | succ m => simp only [chooseLists, List.not_mem_nil, List.sublist_nil, false_iff]
>                 rintro ⟨rfl, h⟩; simp at h
>   | cons x xs ih =>
>     cases m with
>     | zero =>
>       simp only [chooseLists, List.mem_singleton]
>       constructor
>       · rintro rfl; exact ⟨List.nil_sublist _, rfl⟩
>       · rintro ⟨_, h⟩; exact List.length_eq_zero_iff.1 h
>     | succ m =>
>       simp only [chooseLists, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
>       constructor
>       · rintro (⟨b, ⟨hb, hl⟩, rfl⟩ | ⟨h, hl⟩)
>         · exact ⟨Or.inr ⟨b, rfl, hb⟩, by simp [hl]⟩
>         · exact ⟨Or.inl h, hl⟩
>       · rintro ⟨h | ⟨b, rfl, hb⟩, hl⟩
>         · exact Or.inr ⟨h, hl⟩
>         · exact Or.inl ⟨b, ⟨hb, by simpa using hl⟩, rfl⟩
> 
> theorem nodup_chooseLists {α : Type} (l : List α) (hl : l.Nodup) (m : Nat) :
>     (chooseLists l m).Nodup := by
>   induction l generalizing m with
>   | nil => cases m <;> simp [chooseLists]
>   | cons x xs ih =>
>     rw [List.nodup_cons] at hl
>     cases m with
>     | zero => simp [chooseLists]
>     | succ m =>
>       simp only [chooseLists]
>       refine Perm.nodup_append_of_disjoint
>         (Perm.nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (ih hl.2 m)) (ih hl.2 _) ?_
>       intro a ha ha'
>       obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
>       exact hl.1 (((mem_chooseLists _ _ _).1 ha').1.subset (List.mem_cons_self ..))
> 
> /-- A strictly increasing list whose entries lie in a strictly increasing list `l` is a
>     sublist of `l`. -/
> 
> theorem sublist_of_sorted {T : Nat} (l a : List (Fin T))
>     (hl : l.Pairwise (fun a b => a.val < b.val)) (ha : a.Pairwise (fun a b => a.val < b.val))
>     (h : ∀ x ∈ a, x ∈ l) : a.Sublist l := by
>   induction l generalizing a with
>   | nil =>
>     cases a with
>     | nil => exact List.nil_sublist _
>     | cons x _ => exact absurd (h x (List.mem_cons_self ..)) (by simp)
>   | cons y ys ih =>
>     rw [List.pairwise_cons] at hl
>     cases a with
>     | nil => exact List.nil_sublist _
>     | cons x xs =>
>       have ha' := List.pairwise_cons.1 ha
>       have hxs : ∀ z ∈ xs, z ∈ ys := by
>         intro z hz
>         have hxz := ha'.1 z hz
>         cases h z (List.mem_cons_of_mem x hz) with
>         | tail _ hm => exact hm
>         | head =>
>           cases h x (List.mem_cons_self ..) with
>           | head => omega
>           | tail _ hm => have := hl.1 x hm; omega
>       by_cases hxy : x = y
>       · subst hxy
>         exact (ih xs hl.2 ha'.2 hxs).cons_cons x
>       · refine (ih (x :: xs) hl.2 ha ?_).cons y
>         intro z hz
>         cases hz with
>         | head =>
>           cases h x (List.mem_cons_self ..) with
>           | head => exact absurd rfl hxy
>           | tail _ hm => exact hm
>         | tail _ hm => exact hxs z hm
> 
> /-- The `n` consecutive 0-based periods `a, a + 1, ..., a + n - 1`. -/
> 
> def periodsFrom (T a n : Nat) (h : a + n ≤ T) : List (Fin T) :=
>   (List.finRange n).map (fun i => ⟨a + i.val, by omega⟩)
> 
> theorem length_periodsFrom (T a n : Nat) (h : a + n ≤ T) :
>     (periodsFrom T a n h).length = n := by simp [periodsFrom]
> 
> theorem mem_periodsFrom (T a n : Nat) (h : a + n ≤ T) (x : Fin T) :
>     x ∈ periodsFrom T a n h ↔ a ≤ x.val ∧ x.val < a + n := by
>   simp only [periodsFrom, List.mem_map, List.mem_finRange, true_and]
>   constructor
>   · rintro ⟨i, rfl⟩; exact ⟨by simp, by simp⟩
>   · rintro ⟨h1, h2⟩
>     exact ⟨⟨x.val - a, by omega⟩, Fin.ext (by simp; omega)⟩
> 
> theorem sorted_periodsFrom (T a n : Nat) (h : a + n ≤ T) :
>     (periodsFrom T a n h).Pairwise (fun a b => a.val < b.val) := by
>   unfold periodsFrom
>   rw [List.pairwise_map]
>   exact (List.pairwise_lt_finRange n).imp (fun {a b} hab => by
>     have : a.val < b.val := hab
>     simp only; omega)
> 
> theorem nodup_of_sorted {T : Nat} {l : List (Fin T)}
>     (h : l.Pairwise (fun a b => a.val < b.val)) : l.Nodup :=
>   h.imp (fun h he => by subst he; omega)
> 
> /-- All admissible `t`: the first `max(0, j - (Q - 2))` entries are forced to be the smallest
>     periods, and the other `min(Q - 2, j)` entries are chosen freely from the periods that
>     remain in `{1, ..., T - 1}` (0-based `{0, ..., T - 2}`). -/
> 
> def tChoices (Q T j : Nat) (hj : j + 3 ≤ T) : List (List (Fin T)) :=
>   (chooseLists (periodsFrom T (j - (Q - 2)) (T - 1 - (j - (Q - 2))) (by omega))
>     (min (Q - 2) j)).map (periodsFrom T 0 (j - (Q - 2)) (by omega) ++ ·)
> 
> theorem length_tChoices (Q T j : Nat) (hj : j + 3 ≤ T) :
>     (tChoices Q T j hj).length = choose (T - 1 - (j - (Q - 2))) (min (Q - 2) j) := by
>   simp [tChoices, length_chooseLists, length_periodsFrom]
> 
> theorem nodup_tChoices (Q T j : Nat) (hj : j + 3 ≤ T) : (tChoices Q T j hj).Nodup :=
>   Perm.nodup_map_of_inj (fun _ _ h => List.append_cancel_left h)
>     (nodup_chooseLists _ (nodup_of_sorted (sorted_periodsFrom ..)) _)
> 
> theorem sorted_getElem_ge {T : Nat} (l : List (Fin T))
>     (h : l.Pairwise (fun a b => a.val < b.val)) (r : Nat) (hr : r < l.length) :
>     r ≤ (l[r]).val := by
>   induction r with
>   | zero => exact Nat.zero_le _
>   | succ r ih =>
>     have h1 := ih (by omega)
>     have h2 := List.pairwise_iff_getElem.1 h r (r + 1) (by omega) hr (by omega)
>     omega
> 
> /-- `tChoices` contains exactly the lists `t` allowed by `MomentIndex`. -/
> 
> theorem mem_tChoices (Q T j : Nat) (hj : j + 3 ≤ T) (t : List (Fin T)) :
>     t ∈ tChoices Q T j hj ↔
>       t.length = j ∧ (∀ x ∈ t, x.val < T - 1) ∧ t.Pairwise (fun a b => a.val < b.val) ∧
>       ∀ (r : Nat) (_ : r < j - (Q - 2)) (hlt : r < t.length), (t[r]'hlt).val = r := by
>   simp only [tChoices, List.mem_map, mem_chooseLists]
>   constructor
>   · rintro ⟨b, ⟨hb, hl⟩, rfl⟩
>     have hbm : ∀ x ∈ b, j - (Q - 2) ≤ x.val ∧ x.val < T - 1 := by
>       intro x hx
>       have := (mem_periodsFrom _ _ _ _ x).1 (hb.subset hx)
>       omega
>     refine ⟨?_, ?_, ?_, ?_⟩
>     · rw [List.length_append, length_periodsFrom, hl]; omega
>     · intro x hx
>       rcases List.mem_append.1 hx with h | h
>       · have := (mem_periodsFrom _ _ _ _ x).1 h; omega
>       · exact (hbm x h).2
>     · rw [List.pairwise_append]
>       refine ⟨sorted_periodsFrom .., (sorted_periodsFrom ..).sublist hb, ?_⟩
>       intro x hx y hy
>       have h1 := (mem_periodsFrom _ _ _ _ x).1 hx
>       have h2 := hbm y hy
>       omega
>     · intro r hr hlt
>       rw [List.getElem_append_left (by rw [length_periodsFrom]; exact hr)]
>       simp [periodsFrom]
>   · rintro ⟨hlen, hlt, hs, hpre⟩
>     refine ⟨t.drop (j - (Q - 2)), ⟨?_, ?_⟩, ?_⟩
>     · apply sublist_of_sorted _ _ (sorted_periodsFrom ..) (hs.sublist (List.drop_sublist ..))
>       intro x hx
>       rw [mem_periodsFrom]
>       have h1 := hlt x (List.mem_of_mem_drop hx)
>       obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
>       rw [List.getElem_drop] at h1 ⊢
>       have := sorted_getElem_ge t hs (j - (Q - 2) + i) (by
>         rw [List.length_drop] at hi; omega)
>       omega
>     · rw [List.length_drop, hlen]; omega
>     · have htake : periodsFrom T 0 (j - (Q - 2)) (by omega) = t.take (j - (Q - 2)) := by
>         apply List.ext_getElem
>         · rw [length_periodsFrom, List.length_take, hlen]; omega
>         · intro r h1 h2
>           rw [length_periodsFrom] at h1
>           rw [List.getElem_take]
>           apply Fin.ext
>           rw [hpre r h1 (by omega)]
>           simp [periodsFrom]
>       rw [htake, List.take_append_drop]
> 
> /-- The elements of `{1, ..., T - 1}` (0-based `{0, ..., T - 2}`) outside `t`, in increasing
>     order. Its first entry is `s₁` and its other entries are the choices for `s₂`. -/
> 
> def outside {T : Nat} (t : List (Fin T)) : List (Fin T) :=
>   (periodsFrom T 0 (T - 1) (by omega)).filter (fun x => decide (x ∉ t))
> 
> theorem mem_outside {T : Nat} (t : List (Fin T)) (x : Fin T) :
>     x ∈ outside t ↔ x.val < T - 1 ∧ x ∉ t := by
>   simp [outside, mem_periodsFrom]
> 
> theorem sorted_outside {T : Nat} (t : List (Fin T)) :
>     (outside t).Pairwise (fun a b => a.val < b.val) :=
>   (sorted_periodsFrom ..).filter _
> 
> theorem length_outside {T : Nat} (t : List (Fin T)) (hnd : t.Nodup)
>     (hlt : ∀ x ∈ t, x.val < T - 1) : (outside t).length = T - 1 - t.length := by
>   have h : (t ++ outside t).Perm (periodsFrom T 0 (T - 1) (by omega)) := by
>     refine (List.perm_ext_iff_of_nodup ?_ (nodup_of_sorted (sorted_periodsFrom ..))).2 ?_
>     · exact Perm.nodup_append_of_disjoint hnd (nodup_of_sorted (sorted_outside t))
>         (fun x hx hx' => ((mem_outside t x).1 hx').2 hx)
>     · intro x
>       rw [List.mem_append, mem_outside, mem_periodsFrom]
>       by_cases hx : x ∈ t
>       · have := hlt x hx; simp [hx]; omega
>       · simp [hx]
>   have hl := h.length_eq
>   rw [List.length_append, length_periodsFrom] at hl
>   omega
> 
> theorem outside_ne_nil {Q T j : Nat} {hj : j + 3 ≤ T} {t : List (Fin T)}
>     (ht : t ∈ tChoices Q T j hj) : outside t ≠ [] := by
>   obtain ⟨h1, h2, h3, _⟩ := (mem_tChoices ..).1 ht
>   have hl := length_outside t (nodup_of_sorted h3) h2
>   intro h
>   rw [h, List.length_nil] at hl
>   omega
> 
> theorem head_le_of_sorted {T : Nat} {l : List (Fin T)}
>     (h : l.Pairwise (fun a b => a.val < b.val)) (hne : l ≠ []) (x : Fin T) (hx : x ∈ l) :
>     (l.head hne).val ≤ x.val := by
>   cases l with
>   | nil => exact absurd rfl hne
>   | cons a as =>
>     cases hx with
>     | head => exact Nat.le_refl _
>     | tail _ hm => exact Nat.le_of_lt ((List.pairwise_cons.1 h).1 x hm)
> 
> theorem mem_tail_iff_of_sorted {T : Nat} {l : List (Fin T)}
>     (h : l.Pairwise (fun a b => a.val < b.val)) (hne : l ≠ []) (x : Fin T) :
>     x ∈ l.tail ↔ x ∈ l ∧ x ≠ l.head hne := by
>   cases l with
>   | nil => exact absurd rfl hne
>   | cons a as =>
>     simp only [List.tail_cons, List.head_cons, List.mem_cons]
>     constructor
>     · intro hx
>       refine ⟨Or.inr hx, fun he => ?_⟩
>       have := (List.pairwise_cons.1 h).1 x hx
>       subst he; omega
>     · rintro ⟨h1 | h1, h2⟩
>       · exact absurd h1 h2
>       · exact h1
> 
> /-- Assemble an index from its free coordinates `(j, t, s₂, q)`; `s₁` is the least period
>     outside `t`. -/
> 
> def mkIndex {Q T : Nat} (j : Nat) (hj : j + 3 ≤ T) (t : List (Fin T))
>     (ht : t ∈ tChoices Q T j hj) (s : Fin T) (hs : s ∈ (outside t).tail)
>     (qs : Fin j → Fin Q) (q : Fin Q) : MomentIndex Q T :=
>   have h := (mem_tChoices Q T j hj t).1 ht
>   have hne := outside_ne_nil ht
>   have hhead := (mem_outside t _).1 (List.head_mem hne)
>   have hs' := (mem_tail_iff_of_sorted (sorted_outside t) hne s).1 hs
>   { j := j, hj := hj, t := t, ht_len := h.1, ht_lt := h.2.1, ht_sorted := h.2.2.1
>     ht_prefix := h.2.2.2
>     s₁ := (outside t).head hne
>     hs₁_lt := hhead.1
>     hs₁_not_mem := hhead.2
>     hs₁_min := fun x hx hxt =>
>       head_le_of_sorted (sorted_outside t) hne x ((mem_outside t x).2 ⟨hx, hxt⟩)
>     s₂ := s
>     hs₂_lt := ((mem_outside t s).1 hs'.1).1
>     hs₂_not_mem := ((mem_outside t s).1 hs'.1).2
>     hs₂_ne := hs'.2
>     qs := qs
>     q₀ := q }
> 
> /-- Explicit enumeration of the index set: over `j ∈ {0, ..., T - 3}`, admissible `t`,
>     `s₂`, `(q₁, ..., q_j)` and `q₀`. -/
> 
> def allMomentIndex (Q T : Nat) : List (MomentIndex Q T) :=
>   (List.finRange (T - 2)).flatMap fun j =>
>     (tChoices Q T j.val (by omega)).attach.flatMap fun t =>
>       (outside t.val).tail.attach.flatMap fun s =>
>         (allSeqs Q j.val).flatMap fun qs =>
>           (List.finRange Q).map fun q =>
>             mkIndex j.val (by omega) t.val t.property s.val s.property qs q
> 
> /-- The enumeration is complete: every index tuple occurs in it. -/
> 
> theorem mem_allMomentIndex {Q T : Nat} (idx : MomentIndex Q T) : idx ∈ allMomentIndex Q T := by
>   obtain ⟨j, hj, t, h1, h2, h3, h4, s₁, h5, h6, h7, s₂, h8, h9, h10, qs, q₀⟩ := idx
>   have ht : t ∈ tChoices Q T j hj := (mem_tChoices ..).2 ⟨h1, h2, h3, h4⟩
>   have hne := outside_ne_nil ht
>   have hs : s₁ = (outside t).head hne := by
>     apply Fin.ext
>     have ha := (mem_outside t _).1 (List.head_mem hne)
>     have hb := h7 _ ha.1 ha.2
>     have hc := head_le_of_sorted (sorted_outside t) hne s₁ ((mem_outside t _).2 ⟨h5, h6⟩)
>     omega
>   subst hs
>   have hs2 : s₂ ∈ (outside t).tail :=
>     (mem_tail_iff_of_sorted (sorted_outside t) hne s₂).2 ⟨(mem_outside t _).2 ⟨h8, h9⟩, h10⟩
>   simp only [allMomentIndex, List.mem_flatMap, List.mem_map]
>   exact ⟨⟨j, by omega⟩, List.mem_finRange _, ⟨t, ht⟩, List.mem_attach .., ⟨s₂, hs2⟩,
>     List.mem_attach .., qs, mem_allSeqs _, q₀, List.mem_finRange _, rfl⟩
> 
> theorem nodup_flatMap {α β : Type} (l : List α) (f : α → List β) (hl : l.Nodup)
>     (hf : ∀ a ∈ l, (f a).Nodup) (hinj : ∀ a b x, x ∈ f a → x ∈ f b → a = b) :
>     (l.flatMap f).Nodup := by
>   induction l with
>   | nil => simp
>   | cons a l ih =>
>     rw [List.nodup_cons] at hl
>     rw [List.flatMap_cons]
>     refine Perm.nodup_append_of_disjoint (hf a (List.mem_cons_self ..))
>       (ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))) ?_
>     intro x hx hx'
>     obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hx'
>     exact hl.1 (hinj a b x hx hxb ▸ hb)
> 
> theorem nodup_attach {α : Type} (l : List α) (hl : l.Nodup) : l.attach.Nodup := by
>   have h : (l.attach.map Subtype.val).Nodup := by simpa using hl
>   exact (List.pairwise_map.1 h).imp (fun h he => h (congrArg _ he))
> 
> /-- The enumeration has no repetitions. -/
> 
> theorem nodup_allMomentIndex (Q T : Nat) : (allMomentIndex Q T).Nodup := by
>   unfold allMomentIndex
>   refine nodup_flatMap _ _ (List.nodup_finRange _) (fun j _ => ?_) ?_
>   · refine nodup_flatMap _ _ (nodup_attach _ (nodup_tChoices ..)) (fun t _ => ?_) ?_
>     · refine nodup_flatMap _ _ (nodup_attach _
>         ((nodup_of_sorted (sorted_outside t.val)).sublist (List.tail_sublist _)))
>         (fun s _ => ?_) ?_
>       · refine nodup_flatMap _ _ (nodup_allSeqs ..) (fun qs _ => ?_) ?_
>         · exact Perm.nodup_map_of_inj (fun a b h => congrArg MomentIndex.q₀ h)
>             (List.nodup_finRange Q)
>         · intro a b x ha hb
>           obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
>           obtain ⟨q', _, h⟩ := List.mem_map.1 hb
>           simp only [mkIndex, MomentIndex.mk.injEq, heq_eq_eq, true_and] at h
>           exact h.1.symm
>       · intro a b x ha hb
>         simp only [List.mem_flatMap, List.mem_map] at ha hb
>         obtain ⟨_, _, _, _, rfl⟩ := ha
>         obtain ⟨_, _, _, _, h⟩ := hb
>         exact Subtype.ext (congrArg MomentIndex.s₂ h).symm
>     · intro a b x ha hb
>       simp only [List.mem_flatMap, List.mem_map] at ha hb
>       obtain ⟨_, _, _, _, _, _, rfl⟩ := ha
>       obtain ⟨_, _, _, _, _, _, h⟩ := hb
>       exact Subtype.ext (congrArg MomentIndex.t h).symm
>   · intro a b x ha hb
>     simp only [List.mem_flatMap, List.mem_map] at ha hb
>     obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ha
>     obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hb
>     exact Fin.ext (congrArg MomentIndex.j h).symm
> 
> theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (n : Nat)
>     (h : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = l.length * n := by
>   induction l with
>   | nil => simp
>   | cons a l ih =>
>     rw [List.flatMap_cons, List.length_append, h a (List.mem_cons_self ..),
>       ih (fun b hb => h b (List.mem_cons_of_mem a hb)), List.length_cons, Nat.succ_mul,
>       Nat.add_comm]
> 
> theorem length_allSeqs (Q T : Nat) : (allSeqs Q T).length = Q ^ T := by
>   induction T with
>   | zero => simp [allSeqs]
>   | succ T ih =>
>     rw [allSeqs, length_flatMap_const _ _ (Q ^ T) (fun q _ => by rw [List.length_map, ih]),
>       List.length_finRange, Nat.pow_succ, Nat.mul_comm]
> 
> /-- **The paper's count (label CountingFormula)**: for all `Q` and `T`, the enumeration of the
>     index set has exactly `ℓ(Q, T)` entries. -/
> 
> theorem length_allMomentIndex (Q T : Nat) : (allMomentIndex Q T).length = ell Q T := by
>   have hblock : ∀ j : Fin (T - 2),
>       ((tChoices Q T j.val (by omega)).attach.flatMap fun t =>
>         (outside t.val).tail.attach.flatMap fun s =>
>           (allSeqs Q j.val).flatMap fun qs =>
>             (List.finRange Q).map fun q =>
>               mkIndex (Q := Q) (T := T) j.val (by omega) t.val t.property s.val s.property
>                 qs q).length =
>         choose (T - 1 - (j.val - (Q - 2))) (min (Q - 2) j.val) * (T - 2 - j.val) *
>           Q ^ (j.val + 1) := by
>     intro j
>     rw [length_flatMap_const _ _ ((T - 2 - j.val) * Q ^ (j.val + 1)), List.length_attach,
>       length_tChoices, Nat.mul_assoc]
>     intro t _
>     obtain ⟨h1, h2, h3, _⟩ := (mem_tChoices ..).1 t.property
>     rw [length_flatMap_const _ _ (Q ^ (j.val + 1)), List.length_attach, List.length_tail,
>       length_outside t.val (nodup_of_sorted h3) h2, h1]
>     · congr 1; omega
>     intro s _
>     rw [length_flatMap_const _ _ Q (fun qs _ => by rw [List.length_map, List.length_finRange]),
>       length_allSeqs, Nat.pow_succ]
>   have hfold : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum := by
>     intro l
>     induction l with
>     | nil => simp
>     | cons x xs ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]
>   have hval : ∀ (n : Nat) (F : Nat → Nat),
>       (List.finRange n).map (fun j => F j.val) = (List.range n).map F := by
>     intro n F
>     apply List.ext_getElem
>     · simp
>     · intro i h1 h2; simp
>   unfold allMomentIndex
>   rw [List.length_flatMap, List.map_congr_left (fun j _ => hblock j),
>     hval (T - 2) (fun j => choose (T - 1 - (j - (Q - 2))) (min (Q - 2) j) * (T - 2 - j) *
>       Q ^ (j + 1))]
>   unfold ell
>   by_cases hT : T < 3
>   · simp only [hT, ite_true]
>     have : T - 2 = 0 := by omega
>     simp [this]
>   · simp only [hT, ite_false]
>     rw [hfold, Nat.zero_add]
> 
> /-- The paper's explicit family: the list of the functions `paramMoment` (label
>     MomentParameterized), one for each entry of `allMomentIndex Q T`. -/
> 
> def momentFamily {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T) (y₀ : Fin Q) :
>     List (OutcomeSeq Q T → K) :=
>   (allMomentIndex Q T).map (paramMoment M y₀)
> 
> /-- The family has exactly `ℓ(Q, T)` members, counted as list entries. This does not say that
>     they are distinct as functions; that would follow from linear independence. -/
> 
> theorem length_momentFamily {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
>     (y₀ : Fin Q) : (momentFamily M y₀).length = ell Q T := by
>   rw [momentFamily, List.length_map, length_allMomentIndex]
> 
> /-- Membership in the family: exactly the functions `paramMoment M y₀ idx`. -/
> 
> theorem mem_momentFamily {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
>     (y₀ : Fin Q) (m : OutcomeSeq Q T → K) :
>     m ∈ momentFamily M y₀ ↔ ∃ idx : MomentIndex Q T, paramMoment M y₀ idx = m := by
>   simp [momentFamily, mem_allMomentIndex]
> 
> /-- Every member of the family is a valid moment function. -/
> 
> theorem momentFamily_valid {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
>     (y₀ : Fin Q) : ∀ m ∈ momentFamily M y₀, IsValidMoment M y₀ m := by
>   intro m hm
>   obtain ⟨idx, rfl⟩ := (mem_momentFamily M y₀ m).1 hm
>   exact paramMoment_valid M y₀ idx
> 
> /-! ### Linear independence, spans, linear forms and Condition (G) -/
> 
> /-- Abstract linear independence of a finite family of functions `OutcomeSeq Q T → K`. -/
> 
> def LinearlyIndependent {K : Type} [OrderedField K] {Q T : Nat}
>     (ms : List (OutcomeSeq Q T → K)) : Prop :=
>   ∀ cs : List K, cs.length = ms.length →
>     (∀ y : OutcomeSeq Q T, listSum ((cs.zip ms).map (fun p => p.1 * p.2 y)) = 0) →
>     ∀ c ∈ cs, c = 0
> 
> /-- Abstract spanning of the valid moment space `M(Q, T)` by a finite family `ms`. -/
> 
> def SpansValidMoments {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (ms : List (OutcomeSeq Q T → K)) : Prop :=
>   ∀ m : OutcomeSeq Q T → K, IsValidMoment M y₀ m →
>     ∃ cs : List K, cs.length = ms.length ∧
>       ∀ y : OutcomeSeq Q T, m y = listSum ((cs.zip ms).map (fun p => p.1 * p.2 y))
> 
> /-- `f` is a linear combination of the finite family `fs` of functions `ι → K`. -/
> 
> def InSpan {K : Type} [OrderedField K] {ι : Type} (f : ι → K) (fs : List (ι → K)) : Prop :=
>   ∃ cs : List K, cs.length = fs.length ∧
>     ∀ i, f i = listSum ((cs.zip fs).map (fun p => p.1 * p.2 i))
> 
> /-- Linear independence of a finite family of functions `ι → K`, for any `ι`: only the zero
>     combination vanishes identically. Repeated entries make a family dependent. -/
> 
> def LinIndep {K : Type} [OrderedField K] {ι : Type} (fs : List (ι → K)) : Prop :=
>   ∀ cs : List K, cs.length = fs.length →
>     (∀ i, listSum ((cs.zip fs).map (fun p => p.1 * p.2 i)) = 0) → ∀ c ∈ cs, c = 0
> 
> theorem linearlyIndependent_iff_linIndep {K : Type} [OrderedField K] {Q T : Nat}
>     (ms : List (OutcomeSeq Q T → K)) : LinearlyIndependent ms ↔ LinIndep ms := Iff.rfl
> 
> theorem spansValidMoments_iff_inSpan {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) (ms : List (OutcomeSeq Q T → K)) :
>     SpansValidMoments M y₀ ms ↔ ∀ m, IsValidMoment M y₀ m → InSpan m ms := Iff.rfl
> 
> /-- A linear form in `v = (v_1, ..., v_Q)` is represented by its coefficient vector
>     `c : Fin Q → K`; this is its value `∑_r c_r v_r`. -/
> 
> def evalForm {K : Type} [OrderedField K] {Q : Nat} (c v : Fin Q → K) : K :=
>   finSum (fun r => c r * v r)
> 
> /-- Coefficient vector of the linear form `L_{t,l}(η) = ∑_r w_t(r, l) η_r`: current choice `r`,
>     previous choice `l`, period `t` (0-based, so `t` here is the paper's period `t + 1`). -/
> 
> def linForm {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
>     (t : Fin T) (l : Fin Q) : Fin Q → K :=
>   fun r => M.w t r l
> 
> /-- `L_{t,l}(η)` is the logit denominator of period `t` after previous choice `l`. -/
> 
> theorem evalForm_linForm {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
>     (α : FixedEffect K Q) (t : Fin T) (l : Fin Q) :
>     evalForm (linForm M t l) α.η = stepDenom M α t l := rfl
> 
> /-- Coefficient vector of the coordinate form `η ↦ η_l`. -/
> 
> def coordForm {K : Type} [OrderedField K] {Q : Nat} (l : Fin Q) : Fin Q → K :=
>   fun r => ind r l
> 
> theorem evalForm_coordForm {K : Type} [OrderedField K] {Q : Nat} (l : Fin Q) (v : Fin Q → K) :
>     evalForm (coordForm l) v = v l :=
>   listSum_finRange_ind_mul l v
> 
> /-- A set `P` of periods in `{1, ..., T - 1}` with a label `q_s ∈ {1, ..., Q}` for each `s ∈ P`.
>     It is stored as the list of pairs `(t, l)` that index the forms `L_{s+1, q_s}`: in 1-based
>     terms `t = s + 1` and `l = q_s`, so `t` runs over the periods `2, ..., T`, which are the
>     nonzero elements of `Fin T`. Strictly increasing periods give at most one label per period
>     and exactly one list per labelled set. -/
> 
> structure LabelledSet (Q T : Nat) where
>   poles : List (Fin T × Fin Q)
>   period_ne_zero : ∀ p ∈ poles, p.1.val ≠ 0
>   sorted : poles.Pairwise (fun a b => a.1.val < b.1.val)
> 
> /-- The linear forms `L_{s+1, q_s}`, `s ∈ P`, of a labelled set. -/
> 
> def LabelledSet.forms {K : Type} [OrderedField K] {Q T : Nat} (P : LabelledSet Q T)
>     (M : MNLWeights K Q T) : List (Fin Q → K) :=
>   P.poles.map (fun p => linForm M p.1 p.2)
> 
> /-- **Condition (G)** (general position), as pinned in ci/statement.txt, Section 6, for
>     arbitrary positive weights. For every labelled set `P` with at most `Q - 1` periods, the
>     forms `L_{s+1, q_s}`, `s ∈ P`, are linearly independent, and their span contains none of
>     (a) `L_{1, y₀}`, (b) the other forms `L_{t,l}` with `t ≥ 2`, (c) the coordinate forms `η_l`.
>     In `first`, `t.val = 0` picks out the paper's period 1.
> 
>     (G) is this project's explicit substitute for the word "generic" in the paper's conjecture;
>     the paper does not state it. This file does not prove that any weights satisfy (G). -/
> 
> structure ConditionG {K : Type} [OrderedField K] {Q T : Nat} (M : MNLWeights K Q T)
>     (y₀ : Fin Q) : Prop where
>   indep : ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 → LinIndep (P.forms M)
>   first : ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 →
>     ∀ t : Fin T, t.val = 0 → ¬ InSpan (linForm M t y₀) (P.forms M)
>   other : ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 →
>     ∀ (t : Fin T) (l : Fin Q), t.val ≠ 0 → (t, l) ∉ P.poles → ¬ InSpan (linForm M t l) (P.forms M)
>   coord : ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 →
>     ∀ l : Fin Q, ¬ InSpan (coordForm l) (P.forms M)
> 
> /-- **Statement of Conjecture 1 (label conj:counting) at one model `(M, y₀)`.** This is a
>     definition of a proposition. It is NOT proved in this file.
> 
>     It says: if `Q ≥ 2`, `T ≥ 3` and Condition (G) holds, then the paper's explicit family
>     `momentFamily M y₀` (label MomentParameterized) is linearly independent and every valid moment
>     function is a linear combination of its members.
> 
>     Two facts are theorems, so they are not part of the statement: the family has `ℓ(Q, T)`
>     entries (`length_momentFamily`) and they are valid moments (`momentFamily_valid`).
> 
>     Differences from the paper: "generic `(y₀, x, θ₀)`" is replaced by (G), which the paper does
>     not state, and the weights are arbitrary positive elements of `K` rather than exponentials of
>     a real index. To recover the paper's generic form one must also show that (G) holds for
>     generic parameters, which is not done here. -/
> 
> def Conjecture1At {K : Type} [OrderedField K] {Q T : Nat}
>     (M : MNLWeights K Q T) (y₀ : Fin Q) : Prop :=
>   2 ≤ Q → 3 ≤ T → ConditionG M y₀ →
>     LinearlyIndependent (momentFamily M y₀) ∧ SpansValidMoments M y₀ (momentFamily M y₀)
> 
> /-- **Statement of Conjecture 1 over `K`, under Condition (G)**: `Conjecture1At` for all `Q`, `T`,
>     all positive weights and all initial choices. This is a definition of a proposition. It is
>     NOT proved in this file. -/
> 
> def Conjecture1 (K : Type) [OrderedField K] : Prop :=
>   ∀ (Q T : Nat) (M : MNLWeights K Q T) (y₀ : Fin Q), Conjecture1At M y₀
> 
> end PanelMNL
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

_No Gate 2 review recorded yet._
