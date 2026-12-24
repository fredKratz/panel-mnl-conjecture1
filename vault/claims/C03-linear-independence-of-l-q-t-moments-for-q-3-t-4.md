---
id: C03
type: claim
title: Linear independence of l(Q,T) moments for Q>=2, T>=3
track: Linear Independence
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C01]]'
- '[[C05]]'
- '[[C06]]'
lean_file: proofs/LinearIndependence.lean
lean_decls: []
decl_hash: ''
commit: 18bed483bb42e40516b5e56074319d65bf28d8d5
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C03: Linear independence of l(Q,T) moments for Q>=2, T>=3

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

For all Q>=2, T>=3 and every y0, the l(Q,T) constructed moment functions are linearly independent whenever Condition (G) of [[C05]] holds; hence, by [[C05]], for generic (y0,x,theta0).

"Generic" means: for Lebesgue-almost every normalized parameter (gamma, beta, x) of the paper's linear specification with at least one covariate, for every y0. The set is a set of joint parameters: nothing is claimed for one fixed x, or for restricted specifications such as the paper's EmpiricalSpec.

*Wording changed 2026-12-23 with the user's approval (was: Q>=3, T>=4, "generic" undefined). The Lean proof and its Gate 2 review already covered this range.*

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

**What is proved** (commit `18bed48`, `proofs/LinearIndependence.lean`, namespace `PanelMNL.LinearIndependence`; axioms: propext, Classical.choice, Quot.sound). `momentFamily_linearlyIndependent`: over any linearly ordered field (in particular the reals), for all Q ≥ 2, T ≥ 3, positive weights M and initial choice y₀, `ConditionG M y₀` implies `LinearlyIndependent (momentFamily M y₀)`.

**What it depends on.** The hypothesis is Condition (G), not the word "generic" of the Statement above. That (G) holds for generic (γ, β, x) is NOT proved here. (G) does hold at the explicit weights of [[C05]], which gives `momentFamily_linearlyIndependent_witness`. The proof uses C05's theorem `lemmaA_u_indep` (73f34c2), whose Gate 2 review was still open when this was written, and the field bridge in `RankBound.lean` (17603bd). Completeness is claim C04 and is not addressed.

**Notation.** Periods are 1-based here and 0-based in Lean. L_{t,l}(η) = Σ_r w_t(r,l) η_r. For a set S of poles (t,l), u_S(η) = ∏ η_l / L_{t,l}(η) (`poleProd`). For an index (j, t, s₁, s₂, q, q₀), s₁ is the first period missing from t, A is the set of poles (t_i+1, q_i) with t_i > s₁ (`tailPoles`), and p = (s₂+1, q₀) (`sPole`).

**Step 0: C05 input.** Under (G) the functions u_S with |S| ≤ Q−1 are linearly independent on η > 0 (`poleIndependent_of_conditionG`, `poleProd_indep`).

**Step 1: pairing.** Fix a period s and values b. Pair a function m with y ↦ 1{y_t = b_t for t ≤ s} p(y | y₀, η) (`pairing`).
- If s₁ > s, then t contains 1, ..., s, so the indicator is constant on the support of the moment. The pairing is 0 because the moment is valid (`pairing_of_lt`).
- If s₁ = s and b disagrees with the index before s, the pairing is 0 (`pairing_of_not_agree`).
- If s₁ = s and b agrees, summing out both Markov chains (`sum_prefix_ratioS`, `sum_first`, `sum_second`) gives
  G(b,s,η) · κ · ( 1{b_s = q₀} u_A − w_{s₂+1}(b_s, q₀) u_{A∪{p}} ),
  with κ > 0 free of η, and G ≠ 0 the same for all such indices (`pairing_formula`). This is the council's slot map Φ, up to the factor G.

**Step 2: size of A.** The restriction t_r = r for r ≤ j−(Q−2) gives |A| ≤ Q−2 (`card_tailPoles`), so |A∪{p}| ≤ Q−1 (`insert_mem_adm`).

**Step 3: descent on the number of poles** (`descent`). Fix s and the values before s, and suppose Σ d_i (1{a = q₀} u_{A_i} − w(a, p_i) u_{A_i∪{p_i}}) = 0 for all a and η. Compare the coefficients of u_S, starting from the largest sets. If the d_i with larger A_i vanish, only the second terms contribute at S = A_i∪{p_i}, so Σ_{p∈S} g_p L_p = 0, where g_p is the sum of the d_i with A_i∪{p_i} = S and p_i = p. The forms of S are independent by the first clause of (G) (`forms_indep`), and each g_p is a single d_i because (A, p) determines the index (`index_eq_of_poles`). So d_i = 0.

**Step 4: assembly.** Strong induction on s₁ (`coeff_eq_zero`): at stage s the indices with s₁ < s have zero coefficients, those with s₁ > s pair to 0, and Step 3 handles s₁ = s. `linIndep_map_of` turns this into the list form of `LinearlyIndependent`.

**Difference from the council's argument.** That argument inducts on T and passes (G) to a shifted model. Here the induction is on s₁ and everything stays in the one model (M, y₀), so no shift of the weights or of the restriction is needed.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `proofs/LinearIndependence.lean`](../../proofs/LinearIndependence.lean) · commit `18bed48`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> theorem listSum_eq (l : List K) : listSum l = l.sum := by
>   induction l with
>   | nil => rfl
>   | cons a l ih => rw [List.sum_cons, ← ih]; rfl
> 
> theorem listProd_eq (l : List K) : listProd l = l.prod := by
>   induction l with
>   | nil => rfl
>   | cons a l ih => rw [List.prod_cons, ← ih]; rfl
> 
> theorem finSum_eq {n : ℕ} (f : Fin n → K) : finSum f = ∑ i, f i := by
>   rw [finSum, listSum_eq, ← List.ofFn_eq_map, List.sum_ofFn]
> 
> theorem finProd_eq {n : ℕ} (f : Fin n → K) : finProd f = ∏ i, f i := by
>   rw [finProd, listProd_eq, ← List.ofFn_eq_map, List.prod_ofFn]
> 
> theorem seqSum_eq {Q T : ℕ} (f : OutcomeSeq Q T → K) : seqSum f = ∑ y, f y := by
>   classical
>   have h : (univ : Finset (OutcomeSeq Q T)) = (allSeqs Q T).toFinset := by
>     ext y; simp [mem_allSeqs]
>   rw [h, List.sum_toFinset _ (nodup_allSeqs Q T), seqSum, listSum_eq]
> 
> theorem ind_eq {α : Type} [DecidableEq α] (a b : α) : (ind a b : K) = if a = b then 1 else 0 := rfl
> 
> theorem evalForm_eq {Q : ℕ} (c v : Fin Q → K) : evalForm c v = ∑ r, c r * v r := by
>   rw [evalForm, finSum_eq]
> 
> theorem stepProb_eq {Q T : ℕ} (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T)
>     (q r : Fin Q) : stepProb M α t q r = M.w t q r * α.η q / evalForm (linForm M t r) α.η := rfl
> 
> theorem evalForm_pos {Q T : ℕ} (M : MNLWeights K Q T) (t : Fin T) (l : Fin Q) (η : Fin Q → K)
>     (hη : ∀ q, 0 < η q) : 0 < evalForm (linForm M t l) η := by
>   rw [evalForm_eq]
>   exact Finset.sum_pos (fun r _ => mul_pos (M.w_pos t r l) (hη r)) ⟨l, mem_univ _⟩
> 
> /-! ### Independence of the pole functions (claim C05) -/
> 
> /-- The pole functions `u_P = ∏_{(t,l) ∈ P} η_l / L_{t,l}(η)` with at most `Q - 1` poles are linearly
>     independent as functions of `η > 0`. This is all that the main theorem needs from C05. -/
> 
> def PoleIndependent {Q T : ℕ} (M : MNLWeights K Q T) : Prop :=
>   ∀ (s : Finset (LabelledSet Q T)) (c : LabelledSet Q T → K),
>     (∀ P ∈ s, P.poles.length ≤ Q - 1) →
>     (∀ η : Fin Q → K, (∀ l, 0 < η l) → ∑ P ∈ s, c P * RankBound.poleFn M P η = 0) →
>     ∀ P ∈ s, c P = 0
> 
> theorem LabelledSet.nodup {Q T : ℕ} (P : LabelledSet Q T) : P.poles.Nodup :=
>   P.sorted.imp (fun h he => by subst he; omega)
> 
> /-- Claim C05 (`lemmaA_u_indep`) gives independence of the pole functions under (G). -/
> 
> theorem poleIndependent_of_conditionG {Q T : ℕ} (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (hG : ConditionG M y₀) : PoleIndependent M := by
>   intro s c hs hsum P hP
>   refine @lemmaA_u_indep K (RankBound.totalOrderedFieldOfMathlib K) Q T
>     (Nat.lt_of_le_of_lt (Nat.zero_le _) y₀.isLt) hT M y₀ hG s.toList s.nodup_toList
>     (fun P hP => hs P (mem_toList.1 hP)) c (fun α => ?_) P (mem_toList.2 hP)
>   have h := hsum α.η α.η_pos
>   rw [← Finset.sum_map_toList] at h
>   exact (listSum_eq _).trans h
> 
> /-! ### The descent, in abstract form -/
> 
> /-- **Descent.** `X` is the type of poles, `adm` the family of admissible pole sets (at most `Q - 1`
>     poles), `u S` the pole functions and `ℓ x` the forms. If the functions `u S` are independent
>     over `adm`, and the forms of each admissible set are independent, then a relation
>     `∑_i d_i (δ_i(a) u(A_i) - ℓ(p_i)(a) u(A_i ∪ {p_i})) = 0`, for all `a`, has only zero
>     coefficients. Coefficients are compared from the largest number of poles down. -/
> 
> theorem descent {ι X E Y : Type} [DecidableEq X] (I : Finset ι)
>     (A : ι → Finset X) (p : ι → X) (adm : Finset (Finset X)) (u : Finset X → E → K)
>     (dom : E → Prop) (ℓ : X → Y → K) (δ : ι → Y → K) (d : ι → K)
>     (hu : ∀ g : Finset X → K, (∀ e, dom e → ∑ S ∈ adm, g S * u S e = 0) → ∀ S ∈ adm, g S = 0)
>     (hℓ : ∀ S ∈ adm, ∀ g : X → K, (∀ a, ∑ x ∈ S, g x * ℓ x a = 0) → ∀ x ∈ S, g x = 0)
>     (hA : ∀ i ∈ I, A i ∈ adm) (hB : ∀ i ∈ I, insert (p i) (A i) ∈ adm)
>     (hp : ∀ i ∈ I, p i ∉ A i)
>     (hinj : ∀ i ∈ I, ∀ i' ∈ I, A i = A i' → p i = p i' → i = i')
>     (hrel : ∀ a e, dom e →
>       ∑ i ∈ I, d i * (δ i a * u (A i) e - ℓ (p i) a * u (insert (p i) (A i)) e) = 0) :
>     ∀ i ∈ I, d i = 0 := by
>   classical
>   -- compare the coefficient of `u S`
>   have hcoef : ∀ S ∈ adm, ∀ a,
>       ∑ i ∈ I with A i = S, d i * δ i a -
>         ∑ i ∈ I with insert (p i) (A i) = S, d i * ℓ (p i) a = 0 := by
>     intro S hS a
>     refine hu (fun S => ∑ i ∈ I with A i = S, d i * δ i a -
>         ∑ i ∈ I with insert (p i) (A i) = S, d i * ℓ (p i) a) (fun e he => ?_) S hS
>     have h1 : ∑ S ∈ adm, ∑ i ∈ I with A i = S, d i * δ i a * u (A i) e =
>         ∑ i ∈ I, d i * δ i a * u (A i) e := Finset.sum_fiberwise_of_maps_to hA _
>     have h2 : ∑ S ∈ adm, ∑ i ∈ I with insert (p i) (A i) = S,
>           d i * ℓ (p i) a * u (insert (p i) (A i)) e =
>         ∑ i ∈ I, d i * ℓ (p i) a * u (insert (p i) (A i)) e := Finset.sum_fiberwise_of_maps_to hB _
>     have h3 := hrel a e he
>     have h4 : ∑ i ∈ I, d i * (δ i a * u (A i) e - ℓ (p i) a * u (insert (p i) (A i)) e) =
>         ∑ i ∈ I, d i * δ i a * u (A i) e -
>           ∑ i ∈ I, d i * ℓ (p i) a * u (insert (p i) (A i)) e := by
>       rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
>     rw [h4, ← h1, ← h2, ← sum_sub_distrib] at h3
>     rw [← h3]
>     refine sum_congr rfl fun S _ => ?_
>     have e1 : (∑ i ∈ I with A i = S, d i * δ i a) * u S e =
>         ∑ i ∈ I with A i = S, d i * δ i a * u (A i) e := by
>       rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
>     have e2 : (∑ i ∈ I with insert (p i) (A i) = S, d i * ℓ (p i) a) * u S e =
>         ∑ i ∈ I with insert (p i) (A i) = S, d i * ℓ (p i) a * u (insert (p i) (A i)) e := by
>       rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
>     rw [← e1, ← e2]; ring
>   obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ I, (A i).card ≤ m :=
>     ⟨I.sup (fun i => (A i).card), fun i hi => Finset.le_sup (f := fun i => (A i).card) hi⟩
>   have key : ∀ n, ∀ i ∈ I, m < (A i).card + n → d i = 0 := by
>     intro n
>     induction n with
>     | zero => intro i hi h; have := hm i hi; omega
>     | succ n ih =>
>       intro i₀ hi₀ hn
>       have hS := hB i₀ hi₀
>       have hcard : (insert (p i₀) (A i₀)).card = (A i₀).card + 1 := card_insert_of_notMem (hp i₀ hi₀)
>       have hzero := hℓ _ hS
>         (fun x => ∑ i ∈ I with (insert (p i) (A i) = insert (p i₀) (A i₀) ∧ p i = x), d i) (by
>           intro a
>           have hc := hcoef _ hS a
>           rw [sum_eq_zero (s := I.filter (fun i => A i = insert (p i₀) (A i₀))) (by
>             intro i hi
>             rw [mem_filter] at hi
>             rw [ih i hi.1 (by rw [hi.2, hcard]; omega)]; ring)] at hc
>           have hc' : ∑ i ∈ I with insert (p i) (A i) = insert (p i₀) (A i₀), d i * ℓ (p i) a = 0 := by
>             linear_combination -hc
>           rw [← hc', ← Finset.sum_fiberwise_of_maps_to (t := insert (p i₀) (A i₀)) (g := p)
>             (fun i hi => by rw [← (mem_filter.1 hi).2]; exact mem_insert_self _ _)]
>           refine sum_congr rfl fun x _ => ?_
>           rw [filter_filter, sum_mul]
>           exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2.2])
>         (p i₀) (mem_insert_self _ _)
>       have hone : I.filter (fun i => insert (p i) (A i) = insert (p i₀) (A i₀) ∧ p i = p i₀) =
>           {i₀} := by
>         ext i
>         simp only [mem_filter, mem_singleton]
>         constructor
>         · rintro ⟨hi, h1, h2⟩
>           refine hinj i hi i₀ hi₀ ?_ h2
>           have := congrArg (fun S => S.erase (p i₀)) h1
>           rwa [← h2, erase_insert (hp i hi), h2, erase_insert (hp i₀ hi₀)] at this
>         · rintro rfl; exact ⟨hi₀, rfl, rfl⟩
>       rwa [hone, sum_singleton] at hzero
>   intro i hi
>   exact key (m + 1) i hi (by omega)
> 
> /-! ### Summing a prefix-restricted moment against the model -/
> 
> theorem prefixInd_eq {Q T : ℕ} (m : ℕ) (hm : m ≤ T) (v : Fin m → Fin Q) (y : OutcomeSeq Q T) :
>     (prefixInd m v y : K) = if ∀ i : Fin m, y ⟨i.val, by omega⟩ = v i then 1 else 0 := by
>   induction m generalizing T with
>   | zero => cases T <;> simp [prefixInd]
>   | succ m ih =>
>     cases T with
>     | zero => omega
>     | succ T =>
>       have h := ih (Nat.le_of_succ_le_succ hm) (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>       have h' : (prefixInd (m + 1) v y : K) = ind (y ⟨0, Nat.zero_lt_succ T⟩) (v ⟨0, Nat.zero_lt_succ m⟩) *
>         prefixInd m (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>         (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
>       have hiff : (∀ i : Fin (m + 1), y ⟨i.val, by omega⟩ = v i) ↔
>           y ⟨0, Nat.zero_lt_succ T⟩ = v ⟨0, Nat.zero_lt_succ m⟩ ∧
>             ∀ i : Fin m, y ⟨i.val + 1, by omega⟩ = v ⟨i.val + 1, by omega⟩ := Fin.forall_fin_succ
>       rw [h', h, ind_eq, if_congr hiff rfl rfl, ite_and]
>       split_ifs <;> simp
> 
> theorem prefixProb_eq {Q T : ℕ} (m : ℕ) (hm : m ≤ T) (P : Fin T → Fin Q → Fin Q → K)
>     (y₀ : Fin Q) (v : Fin m → Fin Q) :
>     prefixProb m P y₀ v =
>       ∏ i : Fin m, P ⟨i.val, by omega⟩ (v i) (prevChoice y₀ (T := m) v i) := by
>   rw [← finProd_eq, finProd_eq_markovProd (fun i : Fin m => P ⟨i.val, by omega⟩) y₀ v]
>   induction m generalizing T y₀ with
>   | zero => cases T <;> rfl
>   | succ m ih =>
>     cases T with
>     | zero => omega
>     | succ T =>
>       exact congrArg (P ⟨0, Nat.zero_lt_succ T⟩ (v ⟨0, Nat.zero_lt_succ m⟩) y₀ * ·)
>         (ih (Nat.le_of_succ_le_succ hm) (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
>           (v ⟨0, Nat.zero_lt_succ m⟩) (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
> 
> /-- Summing `S^σ p` over the sequences whose first `m` choices in generation order are `v` gives the
>     product of the first `m` steps of the Markov chain. -/
> 
> theorem sum_prefix_ratioS {Q T : ℕ} (hT : 0 < T) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (c : CyclicPerm T hT) (α : FixedEffect K Q) (m : ℕ) (hm : m ≤ T) (v : Fin m → Fin Q) :
>     ∑ y : OutcomeSeq Q T, (if ∀ i : Fin m, y (c.τ.toFun ⟨i.val, by omega⟩) = v i then (1 : K) else 0) *
>         ratioS M y₀ c.σ y * jointProb M y₀ α y =
>       ∏ i : Fin m, stepProb M α (chainPeriod hT c ⟨i.val, by omega⟩) (v i)
>         (prevChoice y₀ (T := m) v i) := by
>   have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) y₀.isLt
>   rw [← prefixProb_eq m hm (fun k => stepProb M α (chainPeriod hT c k)) y₀ v,
>     ← seqSum_prefixInd_markovProd m hm _
>       (fun k r => stepProb_sum_one hQ M α (chainPeriod hT c k) r) y₀ v,
>     ← seqSum_reindex c.τ.symm, seqSum_eq]
>   refine sum_congr rfl fun y => fun _ => ?_
>   have h1 := prefixInd_eq (K := K) m hm v (fun i => y (c.τ.toFun i))
>   have h2 := lemma_SnoAlpha hQ M y₀ c.σ α y
>   have h3 := transformedProb_markov hT M y₀ c α y
>   have h4 := finProd_eq_markovProd (fun k => stepProb M α (chainPeriod hT c k)) y₀
>     (fun i => y (c.τ.toFun i))
>   rw [← h1]
>   refine (_root_.mul_assoc _ _ _).trans ?_
>   exact congrArg (prefixInd m v (fun i => y (c.τ.toFun i)) * ·) (h2.symm.trans (h3.trans h4))
> 
> /-! ### Combinatorics of the index set -/
> 
> section Index
> 
> variable {Q T : ℕ}
> 
> /-- Entry `i` of the list `t` of an index. -/
> 
> def tAt (idx : MomentIndex Q T) (i : Fin idx.j) : Fin T :=
>   idx.t[i.val]'(by rw [idx.ht_len]; exact i.isLt)
> 
> theorem tAt_mem (idx : MomentIndex Q T) (i : Fin idx.j) : tAt idx i ∈ idx.t :=
>   List.getElem_mem _
> 
> theorem exists_tAt {idx : MomentIndex Q T} {x : Fin T} (h : x ∈ idx.t) : ∃ i, tAt idx i = x := by
>   obtain ⟨n, hn, h⟩ := List.getElem_of_mem h
>   exact ⟨⟨n, by rw [← idx.ht_len]; exact hn⟩, h⟩
> 
> theorem tAt_lt (idx : MomentIndex Q T) {i i' : Fin idx.j} (h : i.val < i'.val) :
>     (tAt idx i).val < (tAt idx i').val :=
>   List.pairwise_iff_getElem.1 idx.ht_sorted _ _ _ _ h
> 
> theorem tAt_inj (idx : MomentIndex Q T) {i i' : Fin idx.j} (h : tAt idx i = tAt idx i') :
>     i = i' := by
>   rcases Nat.lt_trichotomy i.val i'.val with h1 | h1 | h1
>   · have := tAt_lt idx h1; rw [h] at this; omega
>   · exact Fin.ext h1
>   · have := tAt_lt idx h1; rw [h] at this; omega
> 
> /-- Every period before `s₁` belongs to `t`. -/
> 
> theorem mem_t_of_lt (idx : MomentIndex Q T) (x : Fin T) (hx : x.val < idx.s₁.val) : x ∈ idx.t := by
>   by_contra h
>   have := idx.hs₁_min x (by have := idx.hs₁_lt; omega) h
>   omega
> 
> theorem tAt_ne_s₁ (idx : MomentIndex Q T) (i : Fin idx.j) : (tAt idx i).val ≠ idx.s₁.val :=
>   fun h => idx.hs₁_not_mem (Fin.ext h ▸ tAt_mem idx i)
> 
> theorem s₁_lt_s₂ (idx : MomentIndex Q T) : idx.s₁.val < idx.s₂.val := by
>   have h1 := idx.hs₁_min _ idx.hs₂_lt idx.hs₂_not_mem
>   have h2 : idx.s₂.val ≠ idx.s₁.val := fun h => idx.hs₂_ne (Fin.ext h)
>   omega
> 
> theorem nextIdx_val {x : Fin T} (h : x.val < T - 1) : (nextIdx x).val = x.val + 1 := by
>   have : x.val + 1 < T := by omega
>   simp [nextIdx, this]
> 
> theorem nextIdx_inj {x y : Fin T} (h : nextIdx x = nextIdx y) : x = y := by
>   rw [← predIdx_nextIdx x, h, predIdx_nextIdx]
> 
> /-- The pole attached to entry `i` of `t`. -/
> 
> def tPole (idx : MomentIndex Q T) (i : Fin idx.j) : Fin T × Fin Q :=
>   (nextIdx (tAt idx i), idx.qs i)
> 
> /-- The pole attached to `s₂`. -/
> 
> def sPole (idx : MomentIndex Q T) : Fin T × Fin Q := (nextIdx idx.s₂, idx.q₀)
> 
> /-- The poles attached to the entries of `t` after `s₁`. -/
> 
> def tailPoles (idx : MomentIndex Q T) : Finset (Fin T × Fin Q) :=
>   (univ.filter (fun i : Fin idx.j => idx.s₁.val < (tAt idx i).val)).image (tPole idx)
> 
> theorem tPole_inj (idx : MomentIndex Q T) : Function.Injective (tPole idx) :=
>   fun _ _ h => tAt_inj idx (nextIdx_inj (congrArg Prod.fst h))
> 
> /-- This is where the restriction `t_r = r` for `r ≤ j - (Q - 2)` is used. -/
> 
> theorem card_tailPoles (idx : MomentIndex Q T) : (tailPoles idx).card ≤ Q - 2 := by
>   rw [tailPoles, card_image_of_injective _ (tPole_inj idx)]
>   have he : idx.j - (Q - 2) ≤ idx.s₁.val := by
>     by_contra h
>     have h1 := idx.ht_prefix idx.s₁.val (by omega) (by rw [idx.ht_len]; omega)
>     exact tAt_ne_s₁ idx ⟨idx.s₁.val, by omega⟩ h1
>   have h := card_le_card_of_injOn (s := univ.filter (fun i : Fin idx.j => idx.s₁.val < (tAt idx i).val))
>     (t := Finset.Ico (idx.j - (Q - 2)) idx.j) (fun i => i.val) (by
>       intro i hi
>       have hi := (mem_filter.1 (mem_coe.1 hi)).2
>       refine mem_coe.2 (mem_Ico.2 ⟨?_, i.isLt⟩)
>       by_contra hlt
>       have hlt : i.val < idx.j - (Q - 2) := not_le.1 hlt
>       have h1 : (tAt idx i).val = i.val :=
>         idx.ht_prefix i.val (by omega) (by rw [idx.ht_len]; exact i.isLt)
>       omega) (fun i _ i' _ h => Fin.ext h)
>   rw [Nat.card_Ico] at h
>   omega
> 
> theorem mem_tailPoles {idx : MomentIndex Q T} {x : Fin T × Fin Q} :
>     x ∈ tailPoles idx ↔ ∃ i : Fin idx.j, idx.s₁.val < (tAt idx i).val ∧ tPole idx i = x := by
>   simp [tailPoles]
> 
> theorem sPole_notMem (idx : MomentIndex Q T) : sPole idx ∉ tailPoles idx := by
>   rw [mem_tailPoles]
>   rintro ⟨i, _, h⟩
>   have := nextIdx_inj (congrArg Prod.fst h)
>   exact idx.hs₂_not_mem (this ▸ tAt_mem idx i)
> 
> /-- Admissible pole sets: periods nonzero, at most one label per period, at most `Q - 1` poles.
>     These are the pole sets of the labelled sets in (G). -/
> 
> def adm (Q T : ℕ) : Finset (Finset (Fin T × Fin Q)) :=
>   univ.filter fun S => (∀ p ∈ S, p.1.val ≠ 0) ∧ (∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p') ∧
>     S.card ≤ Q - 1
> 
> theorem insert_mem_adm (hQ : 2 ≤ Q) (idx : MomentIndex Q T) :
>     insert (sPole idx) (tailPoles idx) ∈ adm Q T := by
>   rw [adm, mem_filter]
>   have hs := idx.hs₂_not_mem
>   have key : ∀ i, (tPole idx i).1 ≠ (sPole idx).1 := fun i h =>
>     hs (nextIdx_inj h ▸ tAt_mem idx i)
>   refine ⟨mem_univ _, ?_, ?_, ?_⟩
>   · intro p hp
>     rcases mem_insert.1 hp with rfl | hp
>     · simp only [sPole]; rw [nextIdx_val idx.hs₂_lt]; omega
>     · obtain ⟨i, _, rfl⟩ := mem_tailPoles.1 hp
>       simp only [tPole]; rw [nextIdx_val (idx.ht_lt _ (tAt_mem idx i))]; omega
>   · intro p hp p' hp' h
>     rcases mem_insert.1 hp with rfl | hp <;> rcases mem_insert.1 hp' with rfl | hp'
>     · rfl
>     · obtain ⟨i, _, rfl⟩ := mem_tailPoles.1 hp'
>       exact absurd h.symm (key i)
>     · obtain ⟨i, _, rfl⟩ := mem_tailPoles.1 hp
>       exact absurd h (key i)
>     · obtain ⟨i, _, rfl⟩ := mem_tailPoles.1 hp
>       obtain ⟨i', _, rfl⟩ := mem_tailPoles.1 hp'
>       rw [tAt_inj idx (nextIdx_inj h)]
>   · have := card_insert_le (sPole idx) (tailPoles idx)
>     have := card_tailPoles idx
>     omega
> 
> theorem adm_subset {S S' : Finset (Fin T × Fin Q)} (h : S ⊆ S') (hS' : S' ∈ adm Q T) :
>     S ∈ adm Q T := by
>   rw [adm, mem_filter] at hS' ⊢
>   exact ⟨mem_univ _, fun p hp => hS'.2.1 p (h hp),
>     fun p hp p' hp' => hS'.2.2.1 p (h hp) p' (h hp'), (card_le_card h).trans hS'.2.2.2⟩
> 
> /-- An index is determined by its free coordinates. -/
> 
> theorem index_ext {idx idx' : MomentIndex Q T} (ht : idx.t = idx'.t) (h₁ : idx.s₁ = idx'.s₁)
>     (h₂ : idx.s₂ = idx'.s₂) (hq₀ : idx.q₀ = idx'.q₀)
>     (hqs : ∀ (i : Fin idx.j) (i' : Fin idx'.j), i.val = i'.val → idx.qs i = idx'.qs i') :
>     idx = idx' := by
>   obtain ⟨j, hj, t, h1, h2, h3, h4, s₁, h5, h6, h7, s₂, h8, h9, h10, qs, q₀⟩ := idx
>   obtain ⟨j', hj', t', h1', h2', h3', h4', s₁', h5', h6', h7', s₂', h8', h9', h10', qs', q₀'⟩ := idx'
>   simp only at ht h₁ h₂ hq₀ hqs
>   subst ht h₁ h₂ hq₀
>   obtain rfl : j = j' := h1.symm.trans h1'
>   obtain rfl : qs = qs' := funext fun i => hqs i i rfl
>   rfl
> 
> /-- `b` agrees with the values prescribed by the index in the periods before `s₁`. -/
> 
> def Agree (b : OutcomeSeq Q T) (idx : MomentIndex Q T) : Prop :=
>   ∀ i : Fin idx.j, (tAt idx i).val < idx.s₁.val → idx.qs i = b (tAt idx i)
> 
> theorem index_eq_of_poles {b : OutcomeSeq Q T} {idx idx' : MomentIndex Q T}
>     (h₁ : idx.s₁ = idx'.s₁) (hb : Agree b idx) (hb' : Agree b idx')
>     (ht : tailPoles idx = tailPoles idx') (hs : sPole idx = sPole idx') : idx = idx' := by
>   -- one inclusion between the lists `t`, together with the values
>   have key : ∀ (a a' : MomentIndex Q T), a.s₁ = a'.s₁ → Agree b a → Agree b a' →
>       tailPoles a = tailPoles a' → ∀ i : Fin a.j, ∃ i' : Fin a'.j,
>         tAt a' i' = tAt a i ∧ a'.qs i' = a.qs i := by
>     intro a a' h₁ hb hb' ht i
>     rcases Nat.lt_trichotomy (tAt a i).val a.s₁.val with h | h | h
>     · obtain ⟨i', hi'⟩ := exists_tAt (mem_t_of_lt a' (tAt a i) (h₁ ▸ h))
>       refine ⟨i', hi', ?_⟩
>       rw [hb i h, hb' i' (by rw [hi', ← h₁]; exact h), hi']
>     · exact absurd h (tAt_ne_s₁ a i)
>     · have hm : tPole a i ∈ tailPoles a' := ht ▸ mem_tailPoles.2 ⟨i, h, rfl⟩
>       obtain ⟨i', _, hi'⟩ := mem_tailPoles.1 hm
>       exact ⟨i', nextIdx_inj (congrArg Prod.fst hi'), congrArg Prod.snd hi'⟩
>   have hsub : ∀ (a a' : MomentIndex Q T), a.s₁ = a'.s₁ → Agree b a → Agree b a' →
>       tailPoles a = tailPoles a' → ∀ x ∈ a.t, x ∈ a'.t := by
>     intro a a' h₁ hb hb' ht x hx
>     obtain ⟨i, rfl⟩ := exists_tAt hx
>     obtain ⟨i', hi', _⟩ := key a a' h₁ hb hb' ht i
>     exact hi' ▸ tAt_mem a' i'
>   have htt : idx.t = idx'.t := by
>     have hperm : idx.t.Perm idx'.t :=
>       (List.perm_ext_iff_of_nodup (nodup_of_sorted idx.ht_sorted) (nodup_of_sorted idx'.ht_sorted)).2
>         fun x => ⟨hsub idx idx' h₁ hb hb' ht x, hsub idx' idx h₁.symm hb' hb ht.symm x⟩
>     exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) idx.ht_sorted idx'.ht_sorted
>   refine index_ext htt h₁ (nextIdx_inj (congrArg Prod.fst hs)) (congrArg Prod.snd hs) ?_
>   intro i i' hii
>   obtain ⟨i'', h1, h2⟩ := key idx idx' h₁ hb hb' ht i
>   have h3 : tAt idx' i' = tAt idx i := by
>     simp only [tAt, htt, hii]
>   rw [← h2, tAt_inj idx' (h1.trans h3.symm)]
> 
> /-- Every admissible pole set is the pole set of a labelled set. -/
> 
> theorem exists_labelledSet {S : Finset (Fin T × Fin Q)} (hS : S ∈ adm Q T) :
>     ∃ P : LabelledSet Q T, P.poles.toFinset = S := by
>   rw [adm, mem_filter] at hS
>   let l := S.toList.mergeSort (fun a b => decide (a.1.val ≤ b.1.val))
>   have hperm : l.Perm S.toList := List.mergeSort_perm _ _
>   have hnd : l.Nodup := hperm.nodup_iff.2 S.nodup_toList
>   have hmem : ∀ x, x ∈ l ↔ x ∈ S := fun x => hperm.mem_iff.trans mem_toList
>   have hle : l.Pairwise (fun a b => decide (a.1.val ≤ b.1.val) = true) :=
>     List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega)
>       (fun a b => by simp; omega) _
>   refine ⟨⟨l, fun p hp => hS.2.1 p ((hmem p).1 hp), ?_⟩, by ext x; simp [hmem]⟩
>   refine (hle.and hnd).imp_of_mem ?_
>   intro a b ha hb h
>   have h1 := of_decide_eq_true h.1
>   have h2 : a.1.val ≠ b.1.val := fun he =>
>     h.2 (hS.2.2.1 a ((hmem a).1 ha) b ((hmem b).1 hb) (Fin.ext he))
>   omega
> 
> end Index
> 
> /-! ### The slot map on one moment function -/
> 
> section Pairing
> 
> variable {Q T : ℕ}
> 
> /-- The factor of one pole, `η_l / L_{t,l}(η)`. -/
> 
> def poleFactor (M : MNLWeights K Q T) (η : Fin Q → K) (p : Fin T × Fin Q) : K :=
>   η p.2 / evalForm (linForm M p.1 p.2) η
> 
> /-- The pole function of a finite set of poles. -/
> 
> def poleProd (M : MNLWeights K Q T) (S : Finset (Fin T × Fin Q)) (η : Fin Q → K) : K :=
>   ∏ p ∈ S, poleFactor M η p
> 
> theorem poleFn_eq (M : MNLWeights K Q T) (P : LabelledSet Q T) (η : Fin Q → K) :
>     RankBound.poleFn M P η = poleProd M P.poles.toFinset η := by
>   rw [poleProd, List.prod_toFinset _ (LabelledSet.nodup P), RankBound.poleFn, listProd_eq]
>   rfl
> 
> theorem chainPeriod_succ (hT : 0 < T) (c : CyclicPerm T hT) (n : ℕ) (hn : n + 1 < T) :
>     chainPeriod hT c ⟨n + 1, hn⟩ = nextIdx (c.τ.toFun ⟨n, by omega⟩) := by
>   simp [chainPeriod]
> 
> /-- Choices along the first `j + 1` steps of both chains: `q_1, ..., q_j, q_0`. -/
> 
> def chainVals (idx : MomentIndex Q T) : Fin (idx.j + 1) → Fin Q := snocChoice idx.qs idx.q₀
> 
> theorem snocChoice_castSucc {k : ℕ} (qs : Fin k → Fin Q) (q : Fin Q) (i : Fin k) :
>     snocChoice qs q i.castSucc = qs i := by
>   simp [snocChoice]
> 
> theorem snocChoice_last {k : ℕ} (qs : Fin k → Fin Q) (q : Fin Q) :
>     snocChoice qs q (Fin.last k) = q := by
>   simp [snocChoice]
> 
> theorem prevChoice_succ {k : ℕ} (y₀ : Fin Q) (v : Fin (k + 1) → Fin Q) (i : Fin k) :
>     prevChoice y₀ (T := k + 1) v i.succ = v i.castSucc := by
>   simp [prevChoice]; rfl
> 
> theorem prevChoice_snoc {k : ℕ} (y₀ : Fin Q) (v : Fin (k + 1) → Fin Q) (q : Fin Q)
>     (i : Fin (k + 1)) :
>     prevChoice y₀ (T := k + 2) (snocChoice v q) i.castSucc = prevChoice y₀ (T := k + 1) v i := by
>   have := i.isLt
>   by_cases h : i.val = 0
>   · simp [prevChoice, h]
>   · simp [prevChoice, h, snocChoice, show i.val - 1 < k + 1 by omega]
> 
> /-- Product of the first `j + 1` steps, common to both generation orders. -/
> 
> def commonSteps (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (idx : MomentIndex Q T) :
>     K :=
>   ∏ i : Fin (idx.j + 1), stepProb M α
>     (chainPeriod idx.T_pos idx.cyc₁ ⟨i.val, by have := idx.j_lt; omega⟩) (chainVals idx i)
>     (prevChoice y₀ (T := idx.j + 1) (chainVals idx) i)
> 
> /-- The product of the weights in the numerators of `commonSteps`. It is free of the fixed effect. -/
> 
> def commonWeight (M : MNLWeights K Q T) (y₀ : Fin Q) (idx : MomentIndex Q T) : K :=
>   ∏ i : Fin (idx.j + 1), M.w
>     (chainPeriod idx.T_pos idx.cyc₁ ⟨i.val, by have := idx.j_lt; omega⟩) (chainVals idx i)
>     (prevChoice y₀ (T := idx.j + 1) (chainVals idx) i)
> 
> theorem commonWeight_pos (M : MNLWeights K Q T) (y₀ : Fin Q) (idx : MomentIndex Q T) :
>     0 < commonWeight M y₀ idx :=
>   Finset.prod_pos fun _ _ => M.w_pos _ _ _
> 
> theorem commonSteps_eq (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q)
>     (idx : MomentIndex Q T) :
>     commonSteps M y₀ α idx = commonWeight M y₀ idx /
>       evalForm (linForm M ⟨0, idx.T_pos⟩ y₀) α.η *
>         (∏ i : Fin idx.j, poleFactor M α.η (tPole idx i)) * α.η idx.q₀ := by
>   have hden : ∏ i : Fin (idx.j + 1), evalForm (linForm M
>       (chainPeriod idx.T_pos idx.cyc₁ ⟨i.val, by have := idx.j_lt; omega⟩)
>       (prevChoice y₀ (T := idx.j + 1) (chainVals idx) i)) α.η =
>       evalForm (linForm M ⟨0, idx.T_pos⟩ y₀) α.η *
>         ∏ i : Fin idx.j, evalForm (linForm M (tPole idx i).1 (tPole idx i).2) α.η := by
>     rw [Fin.prod_univ_succ]
>     refine congrArg₂ (· * ·) (by simp [chainPeriod, prevChoice]) (prod_congr rfl fun i _ => ?_)
>     have h1 : chainPeriod idx.T_pos idx.cyc₁ ⟨i.succ.val, by have := idx.j_lt; simp; omega⟩ =
>         nextIdx (tAt idx i) := by
>       refine (chainPeriod_succ idx.T_pos idx.cyc₁ i.val (by have := idx.j_lt; omega)).trans ?_
>       exact congrArg nextIdx (idx.tau₁_lt_j ⟨i.val, by have := idx.j_lt; omega⟩ i.isLt)
>     rw [h1, prevChoice_succ, chainVals, snocChoice_castSucc]
>     rfl
>   have hnum : ∏ i : Fin (idx.j + 1), α.η (chainVals idx i) =
>       (∏ i : Fin idx.j, α.η (tPole idx i).2) * α.η idx.q₀ := by
>     rw [Fin.prod_univ_castSucc, chainVals, snocChoice_last]
>     exact congrArg (· * α.η idx.q₀) (prod_congr rfl fun i _ => by rw [snocChoice_castSucc]; rfl)
>   have h : commonSteps M y₀ α idx = commonWeight M y₀ idx * ∏ i : Fin (idx.j + 1), α.η (chainVals idx i) /
>       evalForm (linForm M
>       (chainPeriod idx.T_pos idx.cyc₁ ⟨i.val, by have := idx.j_lt; omega⟩)
>       (prevChoice y₀ (T := idx.j + 1) (chainVals idx) i)) α.η := by
>     rw [commonWeight, ← prod_mul_distrib, commonSteps]
>     exact prod_congr rfl fun i _ => by rw [stepProb_eq]; exact _root_.mul_div_assoc _ _ _
>   rw [h, prod_div_distrib, hden, hnum]
>   have : ∏ i : Fin idx.j, poleFactor M α.η (tPole idx i) = (∏ i : Fin idx.j, α.η (tPole idx i).2) /
>       ∏ i : Fin idx.j, evalForm (linForm M (tPole idx i).1 (tPole idx i).2) α.η := by
>     rw [← prod_div_distrib]; rfl
>   rw [this, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
>   ring
> 
> theorem tau₂_succ_j (idx : MomentIndex Q T) :
>     idx.tau₂.toFun ⟨idx.j + 1, by have := idx.hj; omega⟩ = idx.s₁ := by
>   rw [MomentIndex.tau₂_apply]
>   have := idx.ht_len
>   simp only [genOrderList₂, List.append_assoc]
>   rw [List.getElem_append_right (by omega)]
>   simp [this]
> 
> /-- First half of the moment, summed against the model. -/
> 
> theorem sum_first (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (idx : MomentIndex Q T) :
>     ∑ y : OutcomeSeq Q T, (if (∀ i, y (tAt idx i) = idx.qs i) ∧ y idx.s₁ = idx.q₀ then (1 : K) else 0) *
>       ratioS M y₀ idx.cyc₁.σ y * jointProb M y₀ α y = commonSteps M y₀ α idx := by
>   have hj := idx.hj
>   rw [commonSteps, ← sum_prefix_ratioS idx.T_pos M y₀ idx.cyc₁ α (idx.j + 1) (by omega)
>     (chainVals idx)]
>   refine sum_congr rfl fun y _ => ?_
>   congr 2
>   refine if_congr ?_ rfl rfl
>   rw [Fin.forall_fin_succ']
>   refine and_congr (forall_congr' fun i => ?_) ?_
>   · have h1 : idx.cyc₁.τ.toFun ⟨i.castSucc.val, by have := idx.j_lt; simp; omega⟩ = tAt idx i :=
>       idx.tau₁_lt_j ⟨i.val, by have := idx.j_lt; omega⟩ i.isLt
>     rw [h1, chainVals, snocChoice_castSucc]
>   · have h1 : idx.cyc₁.τ.toFun ⟨(Fin.last idx.j).val, idx.j_lt⟩ = idx.s₁ := idx.tau₁_j
>     rw [h1, chainVals, snocChoice_last]
> 
> /-- Second half of the moment, restricted to `y_{s₁} = a`, summed against the model. -/
> 
> theorem sum_second (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (idx : MomentIndex Q T)
>     (a : Fin Q) :
>     ∑ y : OutcomeSeq Q T, (if ((∀ i, y (tAt idx i) = idx.qs i) ∧ y idx.s₂ = idx.q₀) ∧ y idx.s₁ = a
>         then (1 : K) else 0) *
>       ratioS M y₀ idx.cyc₂.σ y * jointProb M y₀ α y =
>       commonSteps M y₀ α idx * stepProb M α (nextIdx idx.s₂) a idx.q₀ := by
>   have hj := idx.hj
>   have hR : commonSteps M y₀ α idx * stepProb M α (nextIdx idx.s₂) a idx.q₀ =
>       ∏ i : Fin (idx.j + 2), stepProb M α
>         (chainPeriod idx.T_pos idx.cyc₂ ⟨i.val, by omega⟩) (snocChoice (chainVals idx) a i)
>         (prevChoice y₀ (T := idx.j + 2) (snocChoice (chainVals idx) a) i) := by
>     rw [Fin.prod_univ_castSucc]
>     refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) ?_
>     · rw [prevChoice_snoc, snocChoice_castSucc]
>       have h1 : chainPeriod idx.T_pos idx.cyc₁ ⟨i.val, by omega⟩ =
>           chainPeriod idx.T_pos idx.cyc₂ ⟨i.castSucc.val, by have := i.isLt; simp; omega⟩ := by
>         unfold chainPeriod
>         by_cases h : i.val = 0
>         · simp [h]
>         · have h2 := idx.tau_agree ⟨i.val - 1, by omega⟩ (by simp only; omega)
>           simp only [h, Fin.val_castSucc, dite_false]
>           rw [h2]
>       rw [h1]
>     · have h1 : chainPeriod idx.T_pos idx.cyc₂ ⟨(Fin.last (idx.j + 1)).val, by simp; omega⟩ =
>           nextIdx idx.s₂ :=
>         (chainPeriod_succ idx.T_pos idx.cyc₂ idx.j (by omega)).trans (congrArg nextIdx idx.tau₂_j)
>       have h2 : prevChoice y₀ (T := idx.j + 2) (snocChoice (chainVals idx) a) (Fin.last (idx.j + 1)) =
>           idx.q₀ := by
>         refine (prevChoice_succ y₀ _ (Fin.last idx.j)).trans ?_
>         rw [snocChoice_castSucc, chainVals, snocChoice_last]
>       rw [h1, h2, snocChoice_last]
>   rw [hR, ← sum_prefix_ratioS idx.T_pos M y₀ idx.cyc₂ α (idx.j + 2) (by omega)
>     (snocChoice (chainVals idx) a)]
>   refine sum_congr rfl fun y _ => ?_
>   congr 2
>   refine if_congr ?_ rfl rfl
>   rw [Fin.forall_fin_succ', Fin.forall_fin_succ']
>   refine and_congr (and_congr (forall_congr' fun i => ?_) ?_) ?_
>   · have h1 : idx.cyc₂.τ.toFun ⟨i.castSucc.castSucc.val, by simp; omega⟩ = tAt idx i :=
>       idx.tau₂_lt_j ⟨i.val, by omega⟩ i.isLt
>     rw [h1, snocChoice_castSucc, chainVals, snocChoice_castSucc]
>   · have h1 : idx.cyc₂.τ.toFun ⟨(Fin.last idx.j).castSucc.val, by simp; omega⟩ = idx.s₂ := idx.tau₂_j
>     rw [h1, snocChoice_castSucc, chainVals, snocChoice_last]
>   · have h1 : idx.cyc₂.τ.toFun ⟨(Fin.last (idx.j + 1)).val, by simp; omega⟩ = idx.s₁ :=
>       tau₂_succ_j idx
>     rw [h1, snocChoice_last]
> 
> theorem paramMoment_apply (M : MNLWeights K Q T) (y₀ : Fin Q) (idx : MomentIndex Q T)
>     (y : OutcomeSeq Q T) :
>     paramMoment M y₀ idx y =
>       (if ∀ i, y (tAt idx i) = idx.qs i then (1 : K) else 0) *
>         ((if y idx.s₁ = idx.q₀ then 1 else 0) * ratioS M y₀ idx.cyc₁.σ y -
>           (if y idx.s₂ = idx.q₀ then 1 else 0) * ratioS M y₀ idx.cyc₂.σ y) := by
>   have h : (finProd (fun l : Fin idx.j => ind (y (tAt idx l)) (idx.qs l)) : K) =
>       if ∀ i, y (tAt idx i) = idx.qs i then (1 : K) else 0 := by
>     rw [finProd_eq]
>     simp only [ind_eq]
>     rw [Finset.prod_ite_zero]
>     simp
>   rw [← h]
>   rfl
> 
> /-- The pairing of a moment with `y ↦ 1{y_t = b_t for t ≤ s} p(y)`. -/
> 
> def pairing (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (s : Fin T)
>     (b : OutcomeSeq Q T) (m : OutcomeSeq Q T → K) : K :=
>   ∑ y : OutcomeSeq Q T, m y * ((if ∀ x : Fin T, x.val ≤ s.val → y x = b x then 1 else 0) *
>     jointProb M y₀ α y)
> 
> /-- The pairing vanishes when `s₁` is later than `s`: then `t` contains all periods up to `s`, and
>     the moment is valid. -/
> 
> theorem pairing_of_lt (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (s : Fin T)
>     (b : OutcomeSeq Q T) (idx : MomentIndex Q T) (h : s.val < idx.s₁.val) :
>     pairing M y₀ α s b (paramMoment M y₀ idx) = 0 := by
>   classical
>   have hv := paramMoment_valid M y₀ idx α
>   rw [seqSum_eq] at hv
>   have : pairing M y₀ α s b (paramMoment M y₀ idx) =
>       (if ∀ i, (tAt idx i).val ≤ s.val → idx.qs i = b (tAt idx i) then 1 else 0) *
>         ∑ y, paramMoment M y₀ idx y * jointProb M y₀ α y := by
>     rw [pairing, mul_sum]
>     refine sum_congr rfl fun y _ => ?_
>     rw [paramMoment_apply]
>     by_cases h1 : ∀ i, y (tAt idx i) = idx.qs i
>     · have hiff : (∀ x : Fin T, x.val ≤ s.val → y x = b x) ↔
>           ∀ i, (tAt idx i).val ≤ s.val → idx.qs i = b (tAt idx i) := by
>         constructor
>         · intro h2 i hi; rw [← h1 i, h2 _ hi]
>         · intro h2 x hx
>           obtain ⟨i, rfl⟩ := exists_tAt (mem_t_of_lt idx x (by omega))
>           rw [h1 i, h2 i hx]
>       rw [if_congr hiff rfl rfl]
>       ring
>     · rw [if_neg h1]; ring
>   rw [this]
>   exact (congrArg _ hv).trans (MulZeroClass.mul_zero _)
> 
> theorem pairing_of_not_agree (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q)
>     (b : OutcomeSeq Q T) (idx : MomentIndex Q T) (h : ¬ Agree b idx) :
>     pairing M y₀ α idx.s₁ b (paramMoment M y₀ idx) = 0 := by
>   refine sum_eq_zero fun y _ => ?_
>   rw [paramMoment_apply]
>   by_cases h1 : ∀ i, y (tAt idx i) = idx.qs i
>   · rw [if_neg (c := ∀ x : Fin T, x.val ≤ idx.s₁.val → y x = b x)]
>     · ring
>     · intro h2; exact h fun i hi => by rw [← h1 i, h2 _ hi.le]
>   · rw [if_neg h1]; ring
> 
> theorem pairing_of_agree (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q)
>     (b : OutcomeSeq Q T) (idx : MomentIndex Q T) (h : Agree b idx) :
>     pairing M y₀ α idx.s₁ b (paramMoment M y₀ idx) = commonSteps M y₀ α idx *
>       ((if b idx.s₁ = idx.q₀ then 1 else 0) - stepProb M α (nextIdx idx.s₂) (b idx.s₁) idx.q₀) := by
>   classical
>   rw [_root_.mul_sub, ← sum_second M y₀ α idx (b idx.s₁), ← sum_first M y₀ α idx, sum_mul,
>     ← sum_sub_distrib, pairing]
>   refine sum_congr rfl fun y _ => ?_
>   rw [paramMoment_apply]
>   by_cases h1 : ∀ i, y (tAt idx i) = idx.qs i
>   · have hiff : (∀ x : Fin T, x.val ≤ idx.s₁.val → y x = b x) ↔ y idx.s₁ = b idx.s₁ := by
>       constructor
>       · intro h2; exact h2 _ le_rfl
>       · intro h2 x hx
>         rcases Nat.lt_or_eq_of_le hx with hx | hx
>         · obtain ⟨i, rfl⟩ := exists_tAt (mem_t_of_lt idx x hx)
>           rw [h1 i, h i hx]
>         · rw [Fin.ext hx, h2]
>     simp only [if_congr hiff rfl rfl, h1, implies_true, true_and, if_true]
>     by_cases h2 : y idx.s₁ = b idx.s₁
>     · simp only [h2, and_true, if_true]
>       by_cases h3 : b idx.s₁ = idx.q₀
>       · simp only [h3, if_true]; ring
>       · simp only [h3, if_false]; ring
>     · by_cases h3 : b idx.s₁ = idx.q₀
>       · simp only [h2, h3 ▸ h2, and_false, if_false]; ring
>       · simp only [h2, h3, and_false, if_false]; ring
>   · simp only [h1, false_and, if_false]; ring
> 
> /-- **Formula for the slot map.** For `b` agreeing with the index before `s₁`, the pairing is a
>     factor that depends only on `b`, `s₁` and `η`, times `κ (1{a = q₀} u(A) - w(a, q₀) u(A ∪ {p}))`,
>     with `a = b_{s₁}`, `A` the poles after `s₁` and `p` the pole of `s₂`. -/
> 
> theorem pairing_formula (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q)
>     (b : OutcomeSeq Q T) (idx : MomentIndex Q T) (h : Agree b idx) :
>     pairing M y₀ α idx.s₁ b (paramMoment M y₀ idx) =
>       ((∏ x : Fin T with x.val < idx.s₁.val, poleFactor M α.η (nextIdx x, b x)) *
>         α.η (b idx.s₁) / evalForm (linForm M ⟨0, idx.T_pos⟩ y₀) α.η) *
>       (commonWeight M y₀ idx *
>         ((if b idx.s₁ = idx.q₀ then 1 else 0) * poleProd M (tailPoles idx) α.η -
>           M.w (sPole idx).1 (b idx.s₁) (sPole idx).2 *
>             poleProd M (insert (sPole idx) (tailPoles idx)) α.η)) := by
>   classical
>   have hsplit : ∏ i : Fin idx.j, poleFactor M α.η (tPole idx i) =
>       (∏ x : Fin T with x.val < idx.s₁.val, poleFactor M α.η (nextIdx x, b x)) *
>         poleProd M (tailPoles idx) α.η := by
>     rw [← prod_filter_mul_prod_filter_not univ (fun i => (tAt idx i).val < idx.s₁.val)]
>     refine congrArg₂ (· * ·) ?_ ?_
>     · refine prod_bij (fun i _ => tAt idx i) ?_ ?_ ?_ ?_
>       · intro i hi; simpa using hi
>       · intro i _ i' _ hii; exact tAt_inj idx hii
>       · intro x hx
>         have hx := (mem_filter.1 hx).2
>         obtain ⟨i, rfl⟩ := exists_tAt (mem_t_of_lt idx x hx)
>         exact ⟨i, by simpa using hx, rfl⟩
>       · intro i hi
>         rw [← h i (mem_filter.1 hi).2]; rfl
>     · rw [poleProd, tailPoles, prod_image (fun _ _ _ _ h => tPole_inj idx h)]
>       refine prod_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
>       have := tAt_ne_s₁ idx i
>       omega
>   have hins : poleProd M (insert (sPole idx) (tailPoles idx)) α.η =
>       α.η idx.q₀ / evalForm (linForm M (nextIdx idx.s₂) idx.q₀) α.η *
>         poleProd M (tailPoles idx) α.η := by
>     rw [poleProd, prod_insert (sPole_notMem idx)]; rfl
>   rw [pairing_of_agree M y₀ α b idx h, commonSteps_eq, hsplit, hins, stepProb_eq]
>   simp only [sPole, div_eq_mul_inv]
>   by_cases hq : b idx.s₁ = idx.q₀
>   · simp only [hq, if_true]; ring
>   · simp only [hq, if_false]; ring
> 
> end Pairing
> 
> /-! ### Assembly -/
> 
> section Main
> 
> variable {Q T : ℕ}
> 
> /-- `PoleIndependent`, restated for finite sets of poles. -/
> 
> theorem poleProd_indep (M : MNLWeights K Q T) (hP : PoleIndependent M)
>     (g : Finset (Fin T × Fin Q) → K)
>     (hg : ∀ η : Fin Q → K, (∀ l, 0 < η l) → ∑ S ∈ adm Q T, g S * poleProd M S η = 0) :
>     ∀ S ∈ adm Q T, g S = 0 := by
>   classical
>   have : Nonempty (LabelledSet Q T) := ⟨⟨[], by simp, by simp⟩⟩
>   have hex : ∀ S : Finset (Fin T × Fin Q), ∃ P : LabelledSet Q T, S ∈ adm Q T → P.poles.toFinset = S := by
>     intro S
>     by_cases hS : S ∈ adm Q T
>     · obtain ⟨P, h⟩ := exists_labelledSet hS; exact ⟨P, fun _ => h⟩
>     · exact ⟨Classical.arbitrary _, fun h => absurd h hS⟩
>   choose F hF using hex
>   have h := hP ((adm Q T).image F) (fun P => g P.poles.toFinset) (by
>     intro P hP'
>     obtain ⟨S, hS, rfl⟩ := mem_image.1 hP'
>     rw [← List.toFinset_card_of_nodup (LabelledSet.nodup _), hF S hS]
>     exact (mem_filter.1 hS).2.2.2) (by
>     intro η hη
>     rw [sum_image (fun S hS S' hS' h => by rw [← hF S hS, h, hF S' hS'])]
>     rw [← hg η hη]
>     exact sum_congr rfl fun S hS => by rw [poleFn_eq, hF S hS])
>   intro S hS
>   have := h (F S) (mem_image_of_mem F hS)
>   simpa only [hF S hS] using this
> 
> /-- The first clause of (G), restated for finite sets of poles. -/
> 
> theorem forms_indep (M : MNLWeights K Q T)
>     (hG : ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 → LinIndep (P.forms M))
>     (S : Finset (Fin T × Fin Q)) (hS : S ∈ adm Q T) (g : Fin T × Fin Q → K)
>     (hg : ∀ a, ∑ x ∈ S, g x * M.w x.1 a x.2 = 0) : ∀ x ∈ S, g x = 0 := by
>   classical
>   obtain ⟨P, rfl⟩ := exists_labelledSet hS
>   have hnd := LabelledSet.nodup P
>   have hl : P.poles.length ≤ Q - 1 := by
>     rw [← List.toFinset_card_of_nodup hnd]; exact (mem_filter.1 hS).2.2.2
>   have h := hG P hl (P.poles.map g) (by simp [LabelledSet.forms]) (by
>     intro a
>     rw [LabelledSet.forms, List.zip_map', List.map_map, listSum_eq]
>     refine Eq.trans ?_ (hg a)
>     rw [List.sum_toFinset _ hnd]
>     rfl)
>   intro x hx
>   exact h _ (List.mem_map_of_mem (List.mem_toFinset.1 hx))
> 
> /-- The index set is finite, by the enumeration `allMomentIndex`. -/
> noncomputable instance : Fintype (MomentIndex Q T) :=
>   haveI := Classical.decEq (MomentIndex Q T)
>   ⟨(allMomentIndex Q T).toFinset, fun idx => List.mem_toFinset.2 (mem_allMomentIndex idx)⟩
> 
> /-- A vanishing combination of the parameterized moments has zero coefficients. Induction on `s₁`,
>     the first period missing from `t`; for fixed `s₁`, descent on the number of poles. -/
> 
> theorem coeff_eq_zero (hQ : 2 ≤ Q) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (hG : ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 → LinIndep (P.forms M))
>     (hP : PoleIndependent M) (c : MomentIndex Q T → K)
>     (hc : ∀ y, ∑ idx, c idx * paramMoment M y₀ idx y = 0) : ∀ idx, c idx = 0 := by
>   classical
>   suffices h : ∀ k, ∀ idx : MomentIndex Q T, idx.s₁.val = k → c idx = 0 from fun idx => h _ idx rfl
>   intro k
>   induction k using Nat.strong_induction_on with
>   | _ k ih =>
>   intro idx₀ hk
>   -- the values of `idx₀` before `s₁`, as an outcome sequence
>   let b₀ : OutcomeSeq Q T := fun x =>
>     if h : ∃ i, tAt idx₀ i = x then idx₀.qs h.choose else y₀
>   have hb₀ : Agree b₀ idx₀ := by
>     intro i _
>     have h : ∃ i', tAt idx₀ i' = tAt idx₀ i := ⟨i, rfl⟩
>     have h' : b₀ (tAt idx₀ i) = idx₀.qs h.choose := dif_pos h
>     rw [h', tAt_inj idx₀ h.choose_spec]
>   let I : Finset (MomentIndex Q T) := univ.filter fun idx => idx.s₁ = idx₀.s₁ ∧ Agree b₀ idx
>   have hd := descent I tailPoles sPole (adm Q T) (poleProd M) (fun η : Fin Q → K => ∀ l, 0 < η l)
>     (fun x a => M.w x.1 a x.2) (fun idx a => if a = idx.q₀ then 1 else 0)
>     (fun idx => c idx * commonWeight M y₀ idx)
>     (poleProd_indep M hP) (forms_indep M hG)
>     (fun idx _ => adm_subset (subset_insert _ _) (insert_mem_adm hQ idx))
>     (fun idx _ => insert_mem_adm hQ idx) (fun idx _ => sPole_notMem idx)
>     (fun idx hi idx' hi' h1 h2 => by
>       have hi := (mem_filter.1 hi).2
>       have hi' := (mem_filter.1 hi').2
>       exact index_eq_of_poles (hi.1.trans hi'.1.symm) hi.2 hi'.2 h1 h2)
>     (by
>       intro a η hη
>       let α : FixedEffect K Q := ⟨η, hη⟩
>       let b : OutcomeSeq Q T := Function.update b₀ idx₀.s₁ a
>       have hba : b idx₀.s₁ = a := Function.update_self _ _ _
>       have hbx : ∀ x : Fin T, x.val < idx₀.s₁.val → b x = b₀ x := fun x hx =>
>         Function.update_of_ne (fun h => by rw [h] at hx; omega) _ _
>       have hagree : ∀ idx : MomentIndex Q T, idx.s₁ = idx₀.s₁ → (Agree b idx ↔ Agree b₀ idx) := by
>         intro idx h
>         refine forall_congr' fun i => forall_congr' fun hi => ?_
>         rw [hbx _ (h ▸ hi)]
>       let G : K := (∏ x : Fin T with x.val < idx₀.s₁.val, poleFactor M η (nextIdx x, b x)) *
>         η a / evalForm (linForm M ⟨0, idx₀.T_pos⟩ y₀) η
>       have hGne : G ≠ 0 := by
>         have h1 : ∀ p : Fin T × Fin Q, 0 < poleFactor M η p := fun p =>
>           _root_.div_pos (hη _) (evalForm_pos M _ _ η hη)
>         exact (_root_.div_pos (_root_.mul_pos (Finset.prod_pos fun _ _ => h1 _) (hη a))
>           (evalForm_pos M _ _ η hη)).ne'
>       -- pair the relation with the restricted likelihood
>       have h0 : ∑ idx, c idx * pairing M y₀ α idx₀.s₁ b (paramMoment M y₀ idx) = 0 := by
>         simp only [pairing, mul_sum]
>         rw [sum_comm]
>         refine sum_eq_zero fun y _ => ?_
>         have := congrArg (· * ((if ∀ x : Fin T, x.val ≤ idx₀.s₁.val → y x = b x then (1 : K) else 0) *
>           jointProb M y₀ α y)) (hc y)
>         simp only [sum_mul, MulZeroClass.zero_mul] at this
>         refine Eq.trans ?_ this
>         exact sum_congr rfl fun idx _ => (_root_.mul_assoc _ _ _).symm
>       have h1 : ∑ idx ∈ I, c idx * pairing M y₀ α idx₀.s₁ b (paramMoment M y₀ idx) = 0 := by
>         rw [← h0]
>         refine sum_subset (subset_univ _) fun idx _ hi => ?_
>         rcases Nat.lt_trichotomy idx.s₁.val idx₀.s₁.val with h | h | h
>         · rw [ih _ (hk ▸ h) idx rfl]; exact MulZeroClass.zero_mul _
>         · have hs : idx.s₁ = idx₀.s₁ := Fin.ext h
>           have hn : ¬ Agree b idx := fun h2 =>
>             hi (mem_filter.2 ⟨mem_univ _, hs, (hagree idx hs).1 h2⟩)
>           rw [← hs, pairing_of_not_agree M y₀ α b idx hn]; exact MulZeroClass.mul_zero _
>         · rw [pairing_of_lt M y₀ α idx₀.s₁ b idx h]; exact MulZeroClass.mul_zero _
>       refine (mul_eq_zero.1 ?_ : G = 0 ∨ _).resolve_left hGne
>       rw [mul_sum]
>       refine Eq.trans ?_ h1
>       refine sum_congr rfl fun idx hi => ?_
>       have hi := (mem_filter.1 hi).2
>       have hf := pairing_formula M y₀ α b idx ((hagree idx hi.1).2 hi.2)
>       simp only [hi.1, hba] at hf
>       rw [hf]
>       simp only [G, α]
>       ring)
>   have h := hd idx₀ (mem_filter.2 ⟨mem_univ _, rfl, hb₀⟩)
>   exact (mul_eq_zero.1 h).resolve_right (commonWeight_pos M y₀ idx₀).ne'
> 
> /-- Independence of a duplicate-free list-indexed family from the coefficient-function form. -/
> 
> theorem linIndep_map_of {ι β : Type} [Fintype ι] (l : List ι) (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
>     (f : ι → β → K)
>     (h : ∀ c : ι → K, (∀ y, ∑ i, c i * f i y = 0) → ∀ i, c i = 0) : LinIndep (l.map f) := by
>   classical
>   intro cs hlen hcs x hx
>   rw [List.length_map] at hlen
>   let c : ι → K := fun i => cs.getD (l.idxOf i) 0
>   have hcl : cs = l.map c := by
>     refine List.ext_getElem (by simpa using hlen) fun n h1 h2 => ?_
>     have hn : n < l.length := by omega
>     simp only [List.getElem_map, c]
>     rw [hl.idxOf_getElem n hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
>     rfl
>   have huniv : (univ : Finset ι) = l.toFinset := by ext i; simp [hmem]
>   have h0 := h c (fun y => by
>     have := hcs y
>     rw [hcl, List.zip_map', List.map_map, listSum_eq] at this
>     rw [huniv, List.sum_toFinset _ hl]
>     exact this)
>   rw [hcl] at hx
>   obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
>   exact h0 i
> 
> /-- Linear independence of the parameterized family from its two ingredients: the first clause of
>     (G) and independence of the pole functions. -/
> 
> theorem linearlyIndependent_of_poleIndependent (hQ : 2 ≤ Q) (M : MNLWeights K Q T) (y₀ : Fin Q)
>     (hindep : ∀ P : LabelledSet Q T, P.poles.length ≤ Q - 1 → LinIndep (P.forms M))
>     (hP : PoleIndependent M) : LinearlyIndependent (momentFamily M y₀) :=
>   linIndep_map_of (allMomentIndex Q T) (nodup_allMomentIndex Q T) mem_allMomentIndex
>     (paramMoment M y₀) (fun c hc => coeff_eq_zero hQ M y₀ hindep hP c hc)
> 
> /-- **Claim C03 (first half of Conjecture 1).** Over any linearly ordered field, for `Q ≥ 2` and
>     `T ≥ 3`, arbitrary positive weights and any initial choice: under Condition (G) the paper's
>     `ℓ(Q, T)` moment functions are linearly independent. That (G) holds for generic parameters is
>     not part of this statement. -/
> 
> theorem momentFamily_linearlyIndependent (hQ : 2 ≤ Q) (hT : 3 ≤ T) (M : MNLWeights K Q T)
>     (y₀ : Fin Q) (hG : ConditionG M y₀) : LinearlyIndependent (momentFamily M y₀) :=
>   linearlyIndependent_of_poleIndependent hQ M y₀ hG.indep
>     (poleIndependent_of_conditionG (by omega) M y₀ hG)
> 
> /-- The hypothesis (G) can be met: at the witness weights of claim C05 the family is linearly
>     independent for every initial choice. -/
> 
> theorem momentFamily_linearlyIndependent_witness (hQ : 2 ≤ Q) (hT : 3 ≤ T) (y₀ : Fin Q) :
>     LinearlyIndependent (momentFamily (witnessWeights K Q T) y₀) :=
>   momentFamily_linearlyIndependent hQ hT _ y₀
>     (witness_satisfies_ConditionG K Q T (by omega) (by omega) y₀)
> 
> end Main
> 
> end PanelMNL.LinearIndependence
> 
> #print axioms PanelMNL.LinearIndependence.momentFamily_linearlyIndependent
> #print axioms PanelMNL.LinearIndependence.momentFamily_linearlyIndependent_witness
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

- [[REV-dee69e37-C03]]: pass_with_findings @ 18bed48 (same-family)
