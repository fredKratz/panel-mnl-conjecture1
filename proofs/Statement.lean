/-
The final theorem, stated so that it can be compared with the paper: Conjecture 1 (label
conj:counting) of Dano, Honoré and Weidner, "Dynamic Panel Multinomial Logit Models",
arXiv:2610.17104.

What to read: Part A (the definitions) and the theorem `conjecture_counting` at the end of the
file. Part A uses only Mathlib, none of this project's own definitions. Everything between the
two is proof, which Lean checks.

Conventions. The paper numbers alternatives `1, …, Q` and periods `1, …, T`. Lean's `Fin n` is
`{0, …, n-1}`, so alternative `q` is `q - 1` here and period `t` is `t - 1`. In particular the
reference alternative 1 is `0`, and the last period `T` is `T - 1`. The number of covariates
(the paper's `K`) is `d`.
-/
import PanelMNL
import RankBound
import LinearIndependence
import Genericity
import Completeness
import Mathlib.GroupTheory.Perm.List
import Mathlib.MeasureTheory.Constructions.Pi

namespace PanelMNL.Statement

open MeasureTheory

/-! # Part A. Definitions -/

section Definitions

variable {Q T d : ℕ}

/-! ## The model -/

/-- The alternatives other than the paper's alternative 1. -/
abbrev Other (Q : ℕ) : Type := {q : Fin Q // q.val ≠ 0}

/-- The coefficients `γ_{qr}`, from their free entries `q, r ≠ 1`, with the paper's
normalizations `γ_{1r} = 0` and `γ_{q1} = 0` (text after label LinearSpec). -/
def gamma (g : Other Q → Other Q → ℝ) (q r : Fin Q) : ℝ :=
  if h : q.val ≠ 0 ∧ r.val ≠ 0 then g ⟨q, h.1⟩ ⟨r, h.2⟩ else 0

/-- The coefficients `β_q ∈ ℝ^d`, from their free entries `q ≠ 1`, with the paper's
normalization `β_1 = 0` (text after label LinearSpec). -/
def beta (b : Other Q → Fin d → ℝ) (q : Fin Q) (k : Fin d) : ℝ :=
  if h : q.val ≠ 0 then b ⟨q, h⟩ k else 0

/-- Label LinearSpec: `z_t(q, l, x, θ) = ∑_r γ_{qr} 1{l = r} + x_t' β_q`, where `q` is the current
and `l` the previous choice. -/
def linearSpec (γ : Fin Q → Fin Q → ℝ) (β : Fin Q → Fin d → ℝ) (x : Fin T → Fin d → ℝ)
    (t : Fin T) (q l : Fin Q) : ℝ :=
  ∑ r, γ q r * (if l = r then 1 else 0) + ∑ k, x t k * β q k

/-- Label DefPt: the probability `p_t(q | l, α)` of choosing `q` in period `t` after choice `l`. -/
noncomputable def choiceProb (z : Fin T → Fin Q → Fin Q → ℝ) (α : Fin Q → ℝ)
    (t : Fin T) (q l : Fin Q) : ℝ :=
  Real.exp (z t q l + α q) / ∑ r, Real.exp (z t r l + α r)

/-- The previous choice `y_{t-1}`, which is the initial choice `y₀` in the first period. -/
def prev (y₀ : Fin Q) (y : Fin T → Fin Q) (t : Fin T) : Fin Q :=
  if t.val = 0 then y₀ else y ⟨t.val - 1, by omega⟩

/-- Label JointProb: `p(y | y₀, α) = ∏_t p_t(y_t | y_{t-1}, α)`. -/
noncomputable def jointProb (z : Fin T → Fin Q → Fin Q → ℝ) (y₀ : Fin Q) (α : Fin Q → ℝ)
    (y : Fin T → Fin Q) : ℝ :=
  ∏ t, choiceProb z α t (y t) (prev y₀ y t)

/-- Label MomentConditionSum: `m` is a valid moment function if `∑_y m(y) p(y | y₀, α) = 0` for all
`α ∈ ℝ^Q`. -/
def IsValid (z : Fin T → Fin Q → Fin Q → ℝ) (y₀ : Fin Q) (m : (Fin T → Fin Q) → ℝ) : Prop :=
  ∀ α : Fin Q → ℝ, ∑ y, m y * jointProb z y₀ α y = 0

/-- The valid moment functions (label MomentConditionSum) as a linear subspace of all functions
of `y`. -/
def validMoments (z : Fin T → Fin Q → Fin Q → ℝ) (y₀ : Fin Q) :
    Submodule ℝ ((Fin T → Fin Q) → ℝ) where
  carrier := {m | IsValid z y₀ m}
  zero_mem' α := by simp
  add_mem' h h' α := by simp [add_mul, Finset.sum_add_distrib, h α, h' α]
  smul_mem' c m h α := by simp [mul_assoc, ← Finset.mul_sum, h α]

/-! ## The moment functions -/

/-- The period `t - 1` as an argument of `σ`, with period `0` read as period `T`, which is the
paper's convention `σ(0) := σ(T)` (text before label AuxModelSimplified). -/
def before (t : Fin T) : Fin T :=
  if t.val = 0 then ⟨T - 1, by have := t.isLt; omega⟩ else ⟨t.val - 1, by omega⟩

/-- Label DefS: `S^σ_{y₀}(y) = exp(∑_t [z_t(y_{σ(t-1)}, y_{t-1}) - z_t(y_t, y_{t-1})])`. -/
noncomputable def S (z : Fin T → Fin Q → Fin Q → ℝ) (y₀ : Fin Q) (σ : Equiv.Perm (Fin T))
    (y : Fin T → Fin Q) : ℝ :=
  Real.exp (∑ t, (z t (y (σ (before t))) (prev y₀ y t) - z t (y t) (prev y₀ y t)))

/-- The index tuples `(j, t, s₁, s₂, q)` of label MomentParameterized, with all the restrictions of
the text around it. `x.val + 1 < T` says that `x` is one of the paper's periods `1, …, T-1`. -/
structure Index (Q T : ℕ) where
  /-- `j ∈ {0, …, T-3}` -/
  j : ℕ
  j_le : j + 3 ≤ T
  /-- `t_1 < ⋯ < t_j` in `{1, …, T-1}` -/
  t : Fin j → Fin T
  t_lt : ∀ l, (t l).val + 1 < T
  t_strictMono : StrictMono t
  /-- `t_r = r` for `r = 1, …, max(0, j - (Q-2))`; subtraction in `ℕ` stops at `0` -/
  t_initial : ∀ r : Fin j, r.val < j - (Q - 2) → (t r).val = r.val
  /-- `s₁ = min({1, …, T-1} \ t)` -/
  s₁ : Fin T
  s₁_min : IsLeast {s : Fin T | s.val + 1 < T ∧ s ∉ Set.range t} s₁
  /-- `s₂ ∈ {1, …, T-1} \ (t ∪ {s₁})` -/
  s₂ : Fin T
  s₂_mem : s₂.val + 1 < T ∧ s₂ ∉ Set.range t ∧ s₂ ≠ s₁
  /-- `(q_0, q_1, …, q_j) ∈ {1, …, Q}^{j+1}` -/
  q : Fin (j + 1) → Fin Q

/-- `(r_1 < ⋯ < r_{T-j-3}, T)`: the periods of `{1, …, T-1}` outside `t ∪ {s₁, s₂}` in increasing
order, then `T` (footnote to label MomentParameterized). -/
def Index.rest (i : Index Q T) : List (Fin T) :=
  (List.finRange T).filter (fun r => r.val + 1 < T ∧ (∀ l, r ≠ i.t l) ∧ r ≠ i.s₁ ∧ r ≠ i.s₂) ++
    [⟨T - 1, by have := i.j_le; omega⟩]

/-- The cyclic permutation `σ₁` with generation order `(t_1, …, t_j, s₁, s₂, r_1, …, r_{T-j-3}, T)`
(same footnote). `List.formPerm` sends each entry of a list to the next one and the last entry to
the first, so `σ₁(T) = t_1`, `σ₁(t_1) = t_2`, and so on. -/
def Index.σ₁ (i : Index Q T) : Equiv.Perm (Fin T) :=
  (List.ofFn i.t ++ [i.s₁, i.s₂] ++ i.rest).formPerm

/-- The cyclic permutation `σ₂` with generation order `(t_1, …, t_j, s₂, s₁, r_1, …, r_{T-j-3}, T)`
(same footnote). -/
def Index.σ₂ (i : Index Q T) : Equiv.Perm (Fin T) :=
  (List.ofFn i.t ++ [i.s₂, i.s₁] ++ i.rest).formPerm

/-- Label MomentParameterized: the moment function
`∏_{l=1}^j 1{y_{t_l} = q_l} [1{y_{s₁} = q_0} S^{σ₁}(y) - 1{y_{s₂} = q_0} S^{σ₂}(y)]`. -/
noncomputable def moment (z : Fin T → Fin Q → Fin Q → ℝ) (y₀ : Fin Q) (i : Index Q T)
    (y : Fin T → Fin Q) : ℝ :=
  (∏ l : Fin i.j, if y (i.t l) = i.q l.succ then 1 else 0) *
    ((if y i.s₁ = i.q 0 then 1 else 0) * S z y₀ i.σ₁ y -
      (if y i.s₂ = i.q 0 then 1 else 0) * S z y₀ i.σ₂ y)

/-- Label CountingFormula:
`ℓ(Q,T) = ∑_{j=0}^{T-3} C(T-1-max(j-(Q-2),0), min(Q-2,j)) (T-2-j) Q^{j+1}`; subtraction in `ℕ`
stops at `0`, so `j - (Q - 2)` is the paper's maximum. -/
def ell (Q T : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (T - 2),
    Nat.choose (T - 1 - (j - (Q - 2))) (min (Q - 2) j) * (T - 2 - j) * Q ^ (j + 1)

end Definitions

/-! # Part B. Proof

The next sections connect the definitions above to those of the other files. They can be skipped:
the theorem at the end of the file refers only to Part A and Mathlib. -/

section Bridge

variable {Q T d : ℕ}

/-! ## Sums and products -/

theorem finSum_eq {n : ℕ} (f : Fin n → ℝ) : finSum f = ∑ i, f i := by
  unfold finSum
  rw [RankBound.listSum_eq, ← List.ofFn_eq_map, List.sum_ofFn]

theorem finProd_eq {n : ℕ} (f : Fin n → ℝ) : finProd f = ∏ i, f i := by
  have h : ∀ l : List ℝ, listProd l = l.prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.prod_cons, ← ih]; rfl
  unfold finProd
  rw [h, ← List.ofFn_eq_map, List.prod_ofFn]

theorem seqSum_eq (f : OutcomeSeq Q T → ℝ) : seqSum f = ∑ y, f y := by
  unfold seqSum
  rw [RankBound.listSum_eq, ← List.sum_toFinset _ (nodup_allSeqs Q T)]
  congr 1
  ext y
  simp [mem_allSeqs]

/-! ## The model -/

variable {z : Fin T → Fin Q → Fin Q → ℝ} {M : MNLWeights ℝ Q T}

theorem jointProb_eq (hM : ∀ t q l, M.w t q l = Real.exp (z t q l)) (y₀ : Fin Q)
    (η : FixedEffect ℝ Q) (α : Fin Q → ℝ) (h : ∀ q, η.η q = Real.exp (α q))
    (y : Fin T → Fin Q) : PanelMNL.jointProb M y₀ η y = jointProb z y₀ α y := by
  unfold PanelMNL.jointProb jointProb
  rw [finProd_eq]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold stepProb stepDenom choiceProb
  rw [finSum_eq]
  simp only [h, hM, Real.exp_add]
  rfl

theorem isValid_iff (hM : ∀ t q l, M.w t q l = Real.exp (z t q l)) (y₀ : Fin Q)
    (m : (Fin T → Fin Q) → ℝ) : IsValid z y₀ m ↔ IsValidMoment M y₀ m := by
  constructor
  · intro h η
    rw [seqSum_eq, ← h (fun q => Real.log (η.η q))]
    exact Finset.sum_congr rfl fun y _ => by
      rw [jointProb_eq hM y₀ η _ (fun q => (Real.exp_log (η.η_pos q)).symm)]
  · intro h α
    have := h ⟨fun q => Real.exp (α q), fun q => Real.exp_pos _⟩
    rw [seqSum_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by rw [jointProb_eq hM y₀ _ α (fun _ => rfl)]

theorem ratioS_eq (hM : ∀ t q l, M.w t q l = Real.exp (z t q l)) (y₀ : Fin Q)
    (σ' : Perm T) (σ : Equiv.Perm (Fin T)) (h : ∀ t, σ'.toFun t = σ t) (y : Fin T → Fin Q) :
    ratioS M y₀ σ' y = S z y₀ σ y := by
  unfold ratioS S
  rw [finProd_eq, Real.exp_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Real.exp_sub, h, hM, hM]
  rfl

/-! ## The cyclic permutations -/

theorem formPerm_eq (hT : 0 < T) (l : List (Fin T)) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l)
    (hlast : (permOfList l hnd hmem).toFun (lastIdx hT) = lastIdx hT) (x : Fin T) :
    (CyclicPerm.ofGenOrder hT (permOfList l hnd hmem) hlast).σ.toFun x = l.formPerm x := by
  have hlen : l.length = T := MomentIndex.length_eq_of_nodup_mem hnd hmem
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (hmem x)
  rw [List.formPerm_apply_getElem l hnd n hn]
  change l[(nextIdx (⟨l.idxOf l[n], _⟩ : Fin T)).val]'_ = _
  congr 1
  simp only [hnd.idxOf_getElem n hn, nextIdx]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · have : n + 1 = l.length := by simp at h; omega
    simp [this]

/-- Check of `List.formPerm`: the permutation of a duplicate-free list `τ` of all periods that ends
with `T` has generation order `τ`, that is `σ^k(T) = τ(k)` (label TauDefinition). -/
theorem formPerm_generationOrder (hT : 0 < T) (τ : List (Fin T)) (hnd : τ.Nodup)
    (hlen : τ.length = T) (hlast : τ[T - 1]'(by omega) = ⟨T - 1, by omega⟩) (k : ℕ) (hk : k < T) :
    (τ.formPerm ^ (k + 1)) ⟨T - 1, by omega⟩ = τ[k]'(by omega) := by
  rw [← hlast, List.formPerm_pow_apply_getElem τ hnd]
  congr 1
  rw [hlen, show T - 1 + (k + 1) = k + T by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

/-! ## The index set -/

/-- The index tuple in the form used by the other files. -/
def toMomentIndex (i : Index Q T) : MomentIndex Q T where
  j := i.j
  hj := i.j_le
  t := List.ofFn i.t
  ht_len := by simp
  ht_lt x hx := by
    obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    have := i.t_lt l
    omega
  ht_sorted := List.pairwise_ofFn.2 fun _ _ h => i.t_strictMono h
  ht_prefix r hr hlt := by
    rw [List.getElem_ofFn]
    exact i.t_initial ⟨r, by simpa using hlt⟩ hr
  s₁ := i.s₁
  hs₁_lt := by have := i.s₁_min.1.1; omega
  hs₁_not_mem h := i.s₁_min.1.2 ((List.mem_ofFn' _ _).1 h)
  hs₁_min x hx hx' := i.s₁_min.2 ⟨by omega, fun h => hx' ((List.mem_ofFn' _ _).2 h)⟩
  s₂ := i.s₂
  hs₂_lt := by have := i.s₂_mem.1; omega
  hs₂_not_mem h := i.s₂_mem.2.1 ((List.mem_ofFn' _ _).1 h)
  hs₂_ne := i.s₂_mem.2.2
  qs l := i.q l.succ
  q₀ := i.q 0

theorem toMomentIndex_injective : Function.Injective (toMomentIndex (Q := Q) (T := T)) := by
  rintro ⟨j, hj, t, h1, h2, h3, s₁, h4, s₂, h5, q⟩
    ⟨j', hj', t', h1', h2', h3', s₁', h4', s₂', h5', q'⟩ h
  simp only [toMomentIndex, MomentIndex.mk.injEq] at h
  obtain ⟨rfl, ht, rfl, rfl, hq, hq0⟩ := h
  obtain rfl := List.ofFn_injective ht
  obtain rfl : q = q' := by
    funext l
    refine Fin.cases hq0 (fun l => ?_) l
    exact congrFun (eq_of_heq hq) l
  rfl

theorem toMomentIndex_surjective : Function.Surjective (toMomentIndex (Q := Q) (T := T)) := by
  rintro ⟨j, hj, t, rfl, h1, h2, h3, s₁, h4, h5, h6, s₂, h7, h8, h9, qs, q₀⟩
  have hr : ∀ x, x ∈ Set.range (fun l : Fin t.length => t[l.val]) ↔ x ∈ t := fun x => by
    rw [← List.mem_ofFn', List.ofFn_getElem]
  refine ⟨⟨t.length, hj, fun l => t[l.val], fun l => ?_, fun a b h => ?_, fun r hr => ?_, s₁,
    ⟨⟨by omega, by rwa [hr]⟩, fun x hx => h6 x (by have := hx.1; omega) (by
      have := hx.2; rwa [hr] at this)⟩, s₂, ⟨by omega, by rwa [hr], h9⟩, Fin.cons q₀ qs⟩, ?_⟩
  · have := h1 _ (List.getElem_mem l.isLt)
    omega
  · exact List.pairwise_iff_getElem.1 h2 a.val b.val a.isLt b.isLt h
  · exact h3 r.val hr r.isLt
  · simp [toMomentIndex]

/-- The two index sets correspond one to one. -/
noncomputable def indexEquiv (Q T : ℕ) : Index Q T ≃ MomentIndex Q T :=
  Equiv.ofBijective toMomentIndex ⟨toMomentIndex_injective, toMomentIndex_surjective⟩

theorem rest_eq (i : Index Q T) : i.rest =
    remainingIndices (toMomentIndex i) ++ [lastIdx (toMomentIndex i).T_pos] := by
  unfold Index.rest remainingIndices lastIdx
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [toMomentIndex, List.mem_ofFn', Set.mem_range, not_exists, decide_eq_decide]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, fun l h => h2 l h.symm, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, fun l h => h2 l h.symm, h3⟩

theorem cyc₁_eq (i : Index Q T) (x : Fin T) : (toMomentIndex i).cyc₁.σ.toFun x = i.σ₁ x := by
  refine (formPerm_eq (toMomentIndex i).T_pos _ _ _ (toMomentIndex i).tau₁_last x).trans ?_
  unfold Index.σ₁
  rw [rest_eq, ← List.append_assoc]
  rfl

theorem cyc₂_eq (i : Index Q T) (x : Fin T) : (toMomentIndex i).cyc₂.σ.toFun x = i.σ₂ x := by
  refine (formPerm_eq (toMomentIndex i).T_pos _ _ _ (toMomentIndex i).tau₂_last x).trans ?_
  unfold Index.σ₂
  rw [rest_eq, ← List.append_assoc]
  rfl

/-- Check: `σ₁` has the generation order of the paper's footnote, that is, `σ₁^k(T)` is entry `k`
of the list (label TauDefinition; `k` is `k + 1` here). -/
theorem σ₁_generationOrder (i : Index Q T) (k : ℕ) (hk : k < T) :
    some ((i.σ₁ ^ (k + 1)) ⟨T - 1, by omega⟩) =
      (List.ofFn i.t ++ [i.s₁, i.s₂] ++ i.rest)[k]? := by
  obtain ⟨hnd, hmem⟩ := (toMomentIndex i).order_nodup_mem i.s₁ i.s₂ (Or.inl ⟨rfl, rfl⟩)
  have hl : List.ofFn i.t ++ [i.s₁, i.s₂] ++ i.rest = (toMomentIndex i).t ++ [i.s₁, i.s₂] ++
      remainingIndices (toMomentIndex i) ++ [lastIdx (toMomentIndex i).T_pos] := by
    rw [rest_eq, ← List.append_assoc]
    rfl
  have hlen := MomentIndex.length_eq_of_nodup_mem hnd hmem
  unfold Index.σ₁
  rw [hl, List.getElem?_eq_getElem (by omega), formPerm_generationOrder (by omega) _ hnd hlen
    (getElem_append_last _ _ _ _ (by omega)) k hk]

/-- Check: `σ₂` has the generation order of the paper's footnote, that is, `σ₂^k(T)` is entry `k`
of the list (label TauDefinition; `k` is `k + 1` here). -/
theorem σ₂_generationOrder (i : Index Q T) (k : ℕ) (hk : k < T) :
    some ((i.σ₂ ^ (k + 1)) ⟨T - 1, by omega⟩) =
      (List.ofFn i.t ++ [i.s₂, i.s₁] ++ i.rest)[k]? := by
  obtain ⟨hnd, hmem⟩ := (toMomentIndex i).order_nodup_mem i.s₂ i.s₁ (Or.inr ⟨rfl, rfl⟩)
  have hl : List.ofFn i.t ++ [i.s₂, i.s₁] ++ i.rest = (toMomentIndex i).t ++ [i.s₂, i.s₁] ++
      remainingIndices (toMomentIndex i) ++ [lastIdx (toMomentIndex i).T_pos] := by
    rw [rest_eq, ← List.append_assoc]
    rfl
  have hlen := MomentIndex.length_eq_of_nodup_mem hnd hmem
  unfold Index.σ₂
  rw [hl, List.getElem?_eq_getElem (by omega), formPerm_generationOrder (by omega) _ hnd hlen
    (getElem_append_last _ _ _ _ (by omega)) k hk]

theorem moment_eq (hM : ∀ t q l, M.w t q l = Real.exp (z t q l)) (y₀ : Fin Q) (i : Index Q T) :
    moment z y₀ i = paramMoment M y₀ (toMomentIndex i) := by
  funext y
  unfold moment paramMoment
  rw [ratioS_eq hM y₀ _ _ (cyc₁_eq i), ratioS_eq hM y₀ _ _ (cyc₂_eq i), finProd_eq]
  simp only [toMomentIndex, List.getElem_ofFn]
  rfl

theorem ell_eq (hT : 3 ≤ T) : PanelMNL.ell Q T = ell Q T := RankBound.ell_eq_sum Q T hT

theorem card_momentIndex (Q T : ℕ) : Nat.card (MomentIndex Q T) = PanelMNL.ell Q T := by
  classical
  let e : Fin (allMomentIndex Q T).length ≃ MomentIndex Q T :=
    (nodup_allMomentIndex Q T).getEquivOfForallMemList _ mem_allMomentIndex
  rw [← Nat.card_congr e, Nat.card_fin, length_allMomentIndex]

/-! ## Linear independence and span under Condition (G) -/

theorem basis_of_conditionG (hQ : 2 ≤ Q) (hT : 3 ≤ T)
    (hM : ∀ t q l, M.w t q l = Real.exp (z t q l)) (y₀ : Fin Q) (hG : ConditionG M y₀) :
    LinearIndependent ℝ (fun i : Index Q T => moment z y₀ i) ∧
      (∀ m, IsValid z y₀ m ↔
        m ∈ Submodule.span ℝ (Set.range fun i : Index Q T => moment z y₀ i)) ∧
      Nat.card (Index Q T) = ell Q T ∧
      Module.finrank ℝ (validMoments z y₀) = ell Q T := by
  classical
  let e : Fin (allMomentIndex Q T).length ≃ MomentIndex Q T :=
    (nodup_allMomentIndex Q T).getEquivOfForallMemList _ mem_allMomentIndex
  let c : Index Q T ≃ Fin (momentFamily M y₀).length :=
    ((indexEquiv Q T).trans e.symm).trans (finCongr (by simp [momentFamily]))
  have hc : (fun j : Fin (momentFamily M y₀).length => (momentFamily M y₀)[j.val]) ∘ c =
      fun i : Index Q T => moment z y₀ i := by
    funext i
    have h : (allMomentIndex Q T)[(e.symm (indexEquiv Q T i)).val] = toMomentIndex i :=
      e.apply_symm_apply (indexEquiv Q T i)
    rw [moment_eq hM, ← h]
    simp only [Function.comp, momentFamily, List.getElem_map]
    rfl
  have hspan := Completeness.span_momentFamily hQ hT M y₀ hG
  have hV : validMoments z y₀ = RankBound.validMoments M y₀ :=
    Submodule.ext fun m => isValid_iff hM y₀ m
  refine ⟨?_, fun m => ?_, ?_, ?_⟩
  · rw [← hc]
    exact (Completeness.linearIndependent_of_list
      (LinearIndependence.momentFamily_linearlyIndependent hQ hT M y₀ hG)).comp c c.injective
  · rw [← hc, c.surjective.range_comp, hspan, isValid_iff hM]
    exact Iff.rfl
  · rw [Nat.card_congr (indexEquiv Q T), card_momentIndex, ell_eq hT]
  · rw [hV, Completeness.finrank_validMoments_eq_ell hQ hT M y₀ hG, ell_eq hT]

/-! ## Lebesgue measure on the parameters -/

theorem measurePreserving_uncurry (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun (f : ι → κ → ℝ) (p : ι × κ) => f p.1 p.2) := by
  refine ⟨by fun_prop, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have : (fun (f : ι → κ → ℝ) (p : ι × κ) => f p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun k => s (i, k) := by
    ext f
    simp [Set.mem_pi]
  rw [this, volume_pi_pi, Fintype.prod_prod_type]
  simp only [volume_pi_pi]

/-- The free entries of `(γ, β, x)` as one vector, the form used by the other files. -/
def toParam (p : (Other Q → Other Q → ℝ) × (Other Q → Fin d → ℝ) × (Fin T → Fin d → ℝ)) :
    Genericity.Param d Q T :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm (fun a => p.1 a.1 a.2,
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm
      (fun a => p.2.1 a.1 a.2, fun a => p.2.2 a.1 a.2))

theorem measurePreserving_toParam : MeasurePreserving (toParam (Q := Q) (T := T) (d := d)) :=
  (volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ).comp
    ((measurePreserving_uncurry _ _).prod
      ((volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ).comp
        ((measurePreserving_uncurry _ _).prod (measurePreserving_uncurry _ _))))

theorem linSpec_toParam
    (p : (Other Q → Other Q → ℝ) × (Other Q → Fin d → ℝ) × (Fin T → Fin d → ℝ))
    (t : Fin T) (q l : Fin Q) : (Genericity.linSpec (toParam p)).w t q l =
      Real.exp (linearSpec (gamma p.1) (beta p.2.1) p.2.2 t q l) := by
  have h : linearSpec (gamma p.1) (beta p.2.1) p.2.2 t q l =
      gamma p.1 q l + ∑ k, p.2.2 t k * beta p.2.1 q k := by
    simp [linearSpec]
  rw [h]
  rfl

end Bridge

/-! # The theorem -/

/-- **Conjecture 1 of the paper (label conj:counting).** Let there be `Q ≥ 2` alternatives, `T ≥ 3`
periods and `d ≥ 1` covariates. For almost every `(γ, β, x)`, with respect to Lebesgue measure
(`volume`) on the free entries of `γ` and `β` and all entries of `x`, and for every initial choice
`y₀`:
* the moment functions of label MomentParameterized are linearly independent;
* a function `m` of `y` is a valid moment function if and only if it is a linear combination of
  them;
* there are `ℓ(Q, T)` of them;
* the space of valid moment functions has dimension `ℓ(Q, T)`. -/
theorem conjecture_counting {Q T d : ℕ} (hQ : 2 ≤ Q) (hT : 3 ≤ T) (hd : 1 ≤ d) :
    ∀ᵐ p : (Other Q → Other Q → ℝ) × (Other Q → Fin d → ℝ) × (Fin T → Fin d → ℝ) ∂volume,
      ∀ y₀ : Fin Q,
        let z := linearSpec (gamma p.1) (beta p.2.1) p.2.2
        LinearIndependent ℝ (fun i : Index Q T => moment z y₀ i) ∧
        (∀ m : (Fin T → Fin Q) → ℝ, IsValid z y₀ m ↔
          m ∈ Submodule.span ℝ (Set.range fun i : Index Q T => moment z y₀ i)) ∧
        Nat.card (Index Q T) = ell Q T ∧
        Module.finrank ℝ (validMoments z y₀) = ell Q T :=
  (measurePreserving_toParam.quasiMeasurePreserving.ae
    (Genericity.ae_conditionG hQ (by omega) hd)).mono fun p hp y₀ =>
      basis_of_conditionG hQ hT (linSpec_toParam p) y₀ (hp y₀)

end PanelMNL.Statement

#print axioms PanelMNL.Statement.conjecture_counting
