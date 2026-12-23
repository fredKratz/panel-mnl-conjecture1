/-
  Dynamic Panel Multinomial Logit Models — C01 Foundation
  Source: Kevin Dano, Bo E. Honoré, and Martin Weidner (2026),
          "Dynamic Panel Multinomial Logit Models", arXiv:2610.17104

  This module formalizes:
  1. Ordered field abstraction and finite sum / product combinators (with permutation invariance).
  2. The dynamic panel multinomial logit (MNL) model in multiplicative coordinates
     w_t(q, r) = exp(z_t(q, r, x, θ)) > 0 and η_q = exp(α_q) > 0:
     - One-step conditional choice probabilities p_t(q | r, α) (eq. (5))
     - Joint outcome probabilities p(y | y₀, α) (eq. (6))
  3. The valid fixed-effect-free moment space M(Q, T) (eq. (8)) and its K-linear subspace structure.
  4. Permutations, cyclic permutations, generation order τ(k) = σ^k(T) (eq. (10)),
     transformed model p^σ (eq. (9), (12)), and likelihood ratio S^σ (eq. (13)).
  5. Complete kernel-verified proofs of:
     - Lemma 1 (`lemma_cyclic`): ∑_y p^σ(y | y₀, α) = 1 for cyclic σ.
     - Lemma 2 (`lemma_SnoAlpha`): p^σ(y | y₀, α) = S^σ_{y₀}(y) * p(y | y₀, α).
     - Theorem 1 (`theorem_MainTheorem`): permutation-differencing moment functions lie in M(Q, T).
  6. The parameterized family of moments (eq. (22)), exact counting formula ℓ(Q, T) (eq. (23)),
     verification of Table 1 values, and the statement of Conjecture 1.
-/

namespace PanelMNL

/-! ## Section 1: Ordered Field Abstraction -/

class OrderedField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, Zero K, One K, LT K where
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : K) ≠ 1
  div_mul_cancel : ∀ a b : K, b ≠ 0 → (a / b) * b = a
  mul_div_assoc : ∀ a b c : K, (a * b) / c = a * (b / c)
  div_mul_div : ∀ a b c d : K, b ≠ 0 → d ≠ 0 → (a / b) * (c / d) = (a * c) / (b * d)
  zero_lt_one : (0 : K) < 1
  pos_add : ∀ a b : K, 0 < a → 0 < b → 0 < a + b
  pos_mul : ∀ a b : K, 0 < a → 0 < b → 0 < a * b
  pos_div : ∀ a b : K, 0 < a → 0 < b → 0 < a / b
  pos_ne_zero : ∀ a : K, 0 < a → a ≠ 0

section FieldLemmas

variable {K : Type} [OrderedField K]

theorem add_zero (a : K) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem mul_one (a : K) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
      OrderedField.add_comm (-a) a, OrderedField.add_neg_cancel,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← OrderedField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem sub_self (a : K) : a - a = 0 := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_neg_cancel]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + -(a * b) := by
    rw [← OrderedField.left_distrib, OrderedField.add_neg_cancel, mul_zero,
        OrderedField.add_neg_cancel]
  exact add_left_cancel h

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg,
      ← OrderedField.sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [OrderedField.mul_comm, mul_sub, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := by
  have h1 : (a / a) * a = 1 * a := by
    rw [OrderedField.div_mul_cancel a a ha, OrderedField.one_mul]
  have h2 : ((a / a) * a) / a = (1 * a) / a := congrArg (fun x => x / a) h1
  rw [OrderedField.mul_div_assoc, OrderedField.mul_comm (a / a),
      ← OrderedField.mul_div_assoc] at h2
  -- simpler: use mul_right_cancel
  have h3 : (a / a) * a + -(1 * a) = 0 := by
    rw [h1, OrderedField.add_neg_cancel]
  -- actually we can prove a / a = 1 directly from div_mul_div and one_mul!
  have h4 : (1 / a) * a = 1 := OrderedField.div_mul_cancel 1 a ha
  have h5 : (a / a) = (a / a) * ((1 / a) * a) := by rw [h4, mul_one]
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm (a / a) (1 / a),
      OrderedField.mul_assoc, OrderedField.div_mul_cancel a a ha,
      OrderedField.mul_comm (1 / a) a, OrderedField.mul_comm a (1 / a), h4] at h5
  exact h5

theorem mul_right_cancel {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (1 / c) * (a * c) = (1 / c) * (b * c) := congrArg (fun x => (1 / c) * x) h
  have hc1 : (1 / c) * c = 1 := OrderedField.div_mul_cancel 1 c hc
  rw [OrderedField.mul_comm (1 / c) (a * c), OrderedField.mul_assoc a c (1 / c),
      OrderedField.mul_comm c (1 / c), hc1, mul_one,
      OrderedField.mul_comm (1 / c) (b * c), OrderedField.mul_assoc b c (1 / c),
      OrderedField.mul_comm c (1 / c), hc1, mul_one] at h1
  exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : a * b = 0 * b := by rw [h, zero_mul]
  exact ha (mul_right_cancel hb h1)

theorem div_add_div_same {a b c : K} (hc : c ≠ 0) : a / c + b / c = (a + b) / c := by
  apply mul_right_cancel hc
  rw [right_distrib, OrderedField.div_mul_cancel a c hc,
      OrderedField.div_mul_cancel b c hc, OrderedField.div_mul_cancel (a + b) c hc]

theorem zero_div {a : K} (ha : a ≠ 0) : (0 : K) / a = 0 := by
  apply mul_right_cancel ha
  rw [OrderedField.div_mul_cancel 0 a ha, zero_mul]

theorem div_cancel_right {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  apply mul_right_cancel (mul_ne_zero hb hc)
  rw [OrderedField.div_mul_cancel (a * c) (b * c) (mul_ne_zero hb hc),
      ← OrderedField.mul_assoc, OrderedField.div_mul_cancel a b hb]

end FieldLemmas

/-! ## Section 2: Finite Sums, Products, and Permutation Invariance -/

section ListOps

variable {K : Type} [OrderedField K]

def listSum : List K → K
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List K → K
  | [] => 1
  | x :: xs => x * listProd xs

theorem listSum_append (l₁ l₂ : List K) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum, OrderedField.zero_add]
  | cons x xs ih => simp [listSum, ih, OrderedField.add_assoc]

theorem listSum_map_add {α : Type} (l : List α) (f g : α → K) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum, add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    rw [OrderedField.add_assoc (f x), OrderedField.add_assoc (f x),
        ← OrderedField.add_assoc (g x), OrderedField.add_comm (g x) (listSum (xs.map f)),
        OrderedField.add_assoc (listSum (xs.map f))]

theorem listSum_map_sub {α : Type} (l : List α) (f g : α → K) :
    listSum (l.map (fun x => f x - g x)) = listSum (l.map f) - listSum (l.map g) := by
  have h := listSum_map_add l (fun x => f x - g x) g
  have hfg : (l.map (fun x => f x - g x + g x)) = l.map f := by
    apply List.map_congr_left
    intro x _
    rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-g x) (g x), OrderedField.add_neg_cancel, add_zero]
  rw [hfg] at h
  have h2 : listSum (l.map (fun x => f x - g x)) + listSum (l.map g) + -(listSum (l.map g)) =
      listSum (l.map f) + -(listSum (l.map g)) := by rw [← h]
  rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero,
      ← OrderedField.sub_eq_add_neg] at h2
  exact h2

theorem listSum_map_mul_left {α : Type} (l : List α) (c : K) (f : α → K) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum, mul_zero]
  | cons x xs ih => simp [listSum, ih, OrderedField.left_distrib]

theorem listSum_map_mul_right {α : Type} (l : List α) (f : α → K) (c : K) :
    listSum (l.map (fun x => f x * c)) = listSum (l.map f) * c := by
  induction l with
  | nil => simp [listSum, zero_mul]
  | cons x xs ih => simp [listSum, ih, right_distrib]

theorem listSum_map_zero {α : Type} (l : List α) :
    listSum (l.map (fun _ => (0 : K))) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [listSum, ih, OrderedField.zero_add]

theorem listSum_map_div_const {α : Type} (l : List α) (f : α → K) (c : K) (hc : c ≠ 0) :
    listSum (l.map (fun x => f x / c)) = listSum (l.map f) / c := by
  induction l with
  | nil => simp [listSum, zero_div hc]
  | cons x xs ih => simp [listSum, ih, div_add_div_same hc]

theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → K) :
    listSum ((l.flatMap g).map f) = listSum (l.map (fun a => listSum ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, listSum_append, listSum, ih]

theorem listSum_perm {l₁ l₂ : List K} (h : l₁.Perm l₂) : listSum l₁ = listSum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listSum, ih]
  | swap x y l =>
    simp only [listSum]
    rw [← OrderedField.add_assoc, OrderedField.add_comm y x, OrderedField.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listProd_perm {l₁ l₂ : List K} (h : l₁.Perm l₂) : listProd l₁ = listProd l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listProd, ih]
  | swap x y l =>
    simp only [listProd]
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm y x, OrderedField.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listProd_map_mul {α : Type} (l : List α) (f g : α → K) :
    listProd (l.map (fun x => f x * g x)) = listProd (l.map f) * listProd (l.map g) := by
  induction l with
  | nil => simp [listProd, OrderedField.one_mul]
  | cons x xs ih =>
    simp only [List.map_cons, listProd, ih]
    rw [OrderedField.mul_assoc (f x), OrderedField.mul_assoc (f x),
        ← OrderedField.mul_assoc (g x), OrderedField.mul_comm (g x) (listProd (xs.map f)),
        OrderedField.mul_assoc (listProd (xs.map f))]

theorem listProd_map_pos {α : Type} (l : List α) (f : α → K) (hf : ∀ x ∈ l, 0 < f x) :
    0 < listProd (l.map f) := by
  induction l with
  | nil => exact OrderedField.zero_lt_one
  | cons x xs ih =>
    simp only [List.map_cons, listProd]
    exact OrderedField.pos_mul _ _ (hf x (List.mem_cons_self ..))
      (ih (fun y hy => hf y (List.mem_cons_of_mem x hy)))

theorem listProd_map_div {α : Type} (l : List α) (f g : α → K) (hg : ∀ x ∈ l, g x ≠ 0) :
    listProd (l.map (fun x => f x / g x)) = listProd (l.map f) / listProd (l.map g) := by
  induction l with
  | nil => simp [listProd, div_self (Ne.symm OrderedField.zero_ne_one)]
  | cons x xs ih =>
    have hgx : g x ≠ 0 := hg x (List.mem_cons_self ..)
    have hgxs : listProd (xs.map g) ≠ 0 := by
      clear ih
      induction xs with
      | nil => exact Ne.symm OrderedField.zero_ne_one
      | cons y ys ihy =>
        simp only [List.map_cons, listProd]
        exact mul_ne_zero (hg y (List.mem_cons_of_mem x (List.mem_cons_self ..)))
          (ihy (fun z hz => hg z (by
            cases hz with
            | head => exact List.mem_cons_self ..
            | tail _ hz' => exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hz'))))
    simp only [List.map_cons, listProd]
    rw [ih (fun y hy => hg y (List.mem_cons_of_mem x hy)),
        OrderedField.div_mul_div _ _ _ _ hgx hgxs]

theorem listSum_map_pos {α : Type} (l : List α) (hne : l ≠ []) (f : α → K)
    (hf : ∀ x ∈ l, 0 < f x) : 0 < listSum (l.map f) := by
  match l with
  | [] => exact absurd rfl hne
  | [x] =>
    simp only [List.map_cons, List.map_nil, listSum, add_zero]
    exact hf x (List.mem_cons_self ..)
  | x :: y :: ys =>
    simp only [List.map_cons, listSum]
    exact OrderedField.pos_add _ _ (hf x (List.mem_cons_self ..))
      (listSum_map_pos (y :: ys) (by simp) f
        (fun z hz => hf z (List.mem_cons_of_mem x hz)))

/-- Finite sum over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → K) : K :=
  listSum ((List.finRange n).map f)

/-- Finite product over `Fin n`. -/
def finProd {n : Nat} (f : Fin n → K) : K :=
  listProd ((List.finRange n).map f)

theorem finProd_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  unfold finProd
  congr 1
  apply List.map_congr_left
  intro i _
  exact h i

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  unfold finSum
  congr 1
  apply List.map_congr_left
  intro i _
  exact h i

theorem finProd_pos {n : Nat} (f : Fin n → K) (hf : ∀ i, 0 < f i) : 0 < finProd f :=
  listProd_map_pos _ f (fun i _ => hf i)

theorem finSum_pos {n : Nat} (hn : 0 < n) (f : Fin n → K) (hf : ∀ i, 0 < f i) :
    0 < finSum f := by
  apply listSum_map_pos
  · intro h
    have hlen : (List.finRange n).length = 0 := by rw [h]; rfl
    rw [List.length_finRange] at hlen
    omega
  · intro i _; exact hf i

theorem finProd_mul {n : Nat} (f g : Fin n → K) :
    finProd (fun i => f i * g i) = finProd f * finProd g :=
  listProd_map_mul _ f g

theorem finProd_div {n : Nat} (f g : Fin n → K) (hg : ∀ i, g i ≠ 0) :
    finProd (fun i => f i / g i) = finProd f / finProd g :=
  listProd_map_div _ f g (fun i _ => hg i)

/-- Indicator function `1{a = b}` taking values in `K`. -/
def ind {α : Type} [DecidableEq α] (a b : α) : K :=
  if a = b then 1 else 0

end ListOps

/-! ## Section 3: Permutations on `Fin T` and Invariance -/

structure Perm (T : Nat) where
  toFun : Fin T → Fin T
  invFun : Fin T → Fin T
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

def id (T : Nat) : Perm T :=
  ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def symm {T : Nat} (σ : Perm T) : Perm T :=
  ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩

def comp {T : Nat} (σ₁ σ₂ : Perm T) : Perm T :=
  ⟨fun i => σ₁.toFun (σ₂.toFun i),
   fun i => σ₂.invFun (σ₁.invFun i),
   fun i => by simp [σ₁.left_inv, σ₂.left_inv],
   fun i => by simp [σ₁.right_inv, σ₂.right_inv]⟩

theorem injective {T : Nat} (σ : Perm T) {i j : Fin T} (h : σ.toFun i = σ.toFun j) : i = j := by
  have := congrArg σ.invFun h
  simpa [σ.left_inv] using this

theorem surjective {T : Nat} (σ : Perm T) (j : Fin T) : ∃ i, σ.toFun i = j :=
  ⟨σ.invFun j, σ.right_inv j⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2⟩
    rintro ⟨y, hy, heq⟩
    exact hl.1 (hf y x heq ▸ hy)

theorem nodup_append_of_disjoint {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    rw [List.nodup_cons] at h₁
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h₁.1, hdisj x (List.mem_cons_self ..)⟩,
      ih h₁.2 (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩

theorem map_finRange_perm {T : Nat} (σ : Perm T) :
    ((List.finRange T).map σ.toFun).Perm (List.finRange T) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact σ.surjective x
  · exact nodup_map_of_inj (fun _ _ h => σ.injective h) (List.nodup_finRange T)
  · exact List.nodup_finRange T

theorem finProd_comp {K : Type} [OrderedField K] {T : Nat} (σ : Perm T) (f : Fin T → K) :
    finProd (fun i => f (σ.toFun i)) = finProd f := by
  unfold finProd
  have hmap : (List.finRange T).map (fun i => f (σ.toFun i)) =
      ((List.finRange T).map σ.toFun).map f := by
    simp [List.map_map, Function.comp_def]
  rw [hmap]
  exact listProd_perm ((map_finRange_perm σ).map f)

theorem finSum_comp {K : Type} [OrderedField K] {T : Nat} (σ : Perm T) (f : Fin T → K) :
    finSum (fun i => f (σ.toFun i)) = finSum f := by
  unfold finSum
  have hmap : (List.finRange T).map (fun i => f (σ.toFun i)) =
      ((List.finRange T).map σ.toFun).map f := by
    simp [List.map_map, Function.comp_def]
  rw [hmap]
  exact listSum_perm ((map_finRange_perm σ).map f)

/-- Iterate `σ.toFun` `k` times. -/
def iterate {T : Nat} (σ : Perm T) : Nat → Fin T → Fin T
  | 0, x => x
  | k + 1, x => σ.toFun (iterate σ k x)

end Perm

/-! ## Section 4: Outcome Sequences and Summation -/

/-- An outcome sequence `y = (y₁, ..., y_T) ∈ {1, ..., Q}^T` (0-indexed as `Fin T → Fin Q`). -/
abbrev OutcomeSeq (Q T : Nat) := Fin T → Fin Q

/-- Extend a sequence of length `T` by prepending `q` at index `0`. -/
def consSeq {Q T : Nat} (q : Fin Q) (y : OutcomeSeq Q T) : OutcomeSeq Q (T + 1) :=
  fun i => if h : i.val = 0 then q else y ⟨i.val - 1, by omega⟩

theorem consSeq_zero {Q T : Nat} (q : Fin Q) (y : OutcomeSeq Q T) :
    consSeq q y ⟨0, Nat.zero_lt_succ T⟩ = q := rfl

theorem consSeq_succ {Q T : Nat} (q : Fin Q) (y : OutcomeSeq Q T) (i : Fin T) :
    consSeq q y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = y i := by
  simp [consSeq]

theorem consSeq_inj {Q T : Nat} {q₁ q₂ : Fin Q} {y₁ y₂ : OutcomeSeq Q T}
    (h : consSeq q₁ y₁ = consSeq q₂ y₂) : q₁ = q₂ ∧ y₁ = y₂ := by
  constructor
  · exact congrFun h ⟨0, Nat.zero_lt_succ T⟩
  · funext i
    have hi := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    simpa [consSeq_succ] using hi

/-- Exhaustive duplicate-free list of all outcome sequences in `{0, ..., Q-1}^T`. -/
def allSeqs (Q : Nat) : (T : Nat) → List (OutcomeSeq Q T)
  | 0 => [fun i => i.elim0]
  | T + 1 => (List.finRange Q).flatMap (fun q => (allSeqs Q T).map (consSeq q))

theorem mem_allSeqs {Q T : Nat} (y : OutcomeSeq Q T) : y ∈ allSeqs Q T := by
  induction T with
  | zero =>
    simp only [allSeqs, List.mem_singleton]
    funext i; exact i.elim0
  | succ T ih =>
    simp only [allSeqs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨y ⟨0, Nat.zero_lt_succ T⟩, fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ih _, ?_⟩
    funext i
    by_cases h : i.val = 0
    · simp only [consSeq, h, dite_true]
      congr 1; exact Fin.ext h.symm
    · simp only [consSeq, h, dite_false]
      congr 1; apply Fin.ext; simp; omega

theorem nodup_allSeqs (Q T : Nat) : (allSeqs Q T).Nodup := by
  induction T with
  | zero => simp [allSeqs]
  | succ T ih =>
    simp only [allSeqs]
    have hflat : ∀ l : List (Fin Q), l.Nodup →
        (l.flatMap (fun q => (allSeqs Q T).map (consSeq q))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons q qs ihq =>
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons]
        apply Perm.nodup_append_of_disjoint
        · exact Perm.nodup_map_of_inj (fun _ _ h => (consSeq_inj h).2) ih
        · exact ihq hl.2
        · intro y hy₁ hy₂
          rw [List.mem_map] at hy₁
          rw [List.mem_flatMap] at hy₂
          obtain ⟨y₁, _, rfl⟩ := hy₁
          obtain ⟨q', hq', hy₂'⟩ := hy₂
          rw [List.mem_map] at hy₂'
          obtain ⟨y₂, _, heq⟩ := hy₂'
          have hqq' : q' = q := (consSeq_inj heq).1
          exact hl.1 (hqq' ▸ hq')
    exact hflat (List.finRange Q) (List.nodup_finRange Q)

/-- Sum of `f : OutcomeSeq Q T → K` over all `Q^T` outcome sequences. -/
def seqSum {K : Type} [OrderedField K] {Q T : Nat} (f : OutcomeSeq Q T → K) : K :=
  listSum ((allSeqs Q T).map f)

theorem seqSum_add {K : Type} [OrderedField K] {Q T : Nat} (f g : OutcomeSeq Q T → K) :
    seqSum (fun y => f y + g y) = seqSum f + seqSum g :=
  listSum_map_add _ f g

theorem seqSum_sub {K : Type} [OrderedField K] {Q T : Nat} (f g : OutcomeSeq Q T → K) :
    seqSum (fun y => f y - g y) = seqSum f - seqSum g :=
  listSum_map_sub _ f g

theorem seqSum_mul_left {K : Type} [OrderedField K] {Q T : Nat} (c : K) (f : OutcomeSeq Q T → K) :
    seqSum (fun y => c * f y) = c * seqSum f :=
  listSum_map_mul_left _ c f

theorem seqSum_zero {K : Type} [OrderedField K] {Q T : Nat} :
    seqSum (fun (_ : OutcomeSeq Q T) => (0 : K)) = 0 :=
  listSum_map_zero _

theorem seqSum_congr {K : Type} [OrderedField K] {Q T : Nat} {f g : OutcomeSeq Q T → K}
    (h : ∀ y, f y = g y) : seqSum f = seqSum g := by
  unfold seqSum
  congr 1
  apply List.map_congr_left
  intro y _; exact h y

/-- Reindexing an outcome sequence by a time permutation preserves `seqSum`. -/
theorem seqSum_reindex {K : Type} [OrderedField K] {Q T : Nat} (τ : Perm T)
    (f : OutcomeSeq Q T → K) :
    seqSum (fun y => f (fun i => y (τ.invFun i))) = seqSum f := by
  let φ : OutcomeSeq Q T → OutcomeSeq Q T := fun y i => y (τ.invFun i)
  have hφ_inj : ∀ y₁ y₂, φ y₁ = φ y₂ → y₁ = y₂ := by
    intro y₁ y₂ h
    funext t
    have ht := congrFun h (τ.toFun t)
    simpa [φ, τ.left_inv] using ht
  have hφ_surj : ∀ y, ∃ y', φ y' = y := by
    intro y
    refine ⟨fun i => y (τ.toFun i), ?_⟩
    funext t; simp [φ, τ.right_inv]
  have hperm : ((allSeqs Q T).map φ).Perm (allSeqs Q T) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro y
      simp only [List.mem_map, mem_allSeqs, true_and, iff_true]
      exact hφ_surj y
    · exact Perm.nodup_map_of_inj hφ_inj (nodup_allSeqs Q T)
    · exact nodup_allSeqs Q T
  unfold seqSum
  have hmap : (allSeqs Q T).map (fun y => f (fun i => y (τ.invFun i))) =
      ((allSeqs Q T).map φ).map f := by
    simp [List.map_map, Function.comp_def, φ]
  rw [hmap]
  exact listSum_perm (hperm.map f)

/-! ## Section 5: Dynamic Panel Multinomial Logit Model (Section 2, eqs. (5)-(6)) -/

/-- Strictly positive exponentiated index weights `w_t(q, r) = exp(z_t(q, r, x, θ)) > 0`. -/
structure MNLWeights (K : Type) [OrderedField K] (Q T : Nat) where
  w : Fin T → Fin Q → Fin Q → K
  w_pos : ∀ t q r, 0 < w t q r

/-- Individual-specific fixed effects in multiplicative coordinates `η_q = exp(α_q) > 0`. -/
structure FixedEffect (K : Type) [OrderedField K] (Q : Nat) where
  η : Fin Q → K
  η_pos : ∀ q, 0 < η q

/-- Previous choice `y_{t-1}` for period `t ∈ Fin T`, using initial condition `y₀` at `t = 0`. -/
def prevChoice {Q T : Nat} (y₀ : Fin Q) (y : OutcomeSeq Q T) (t : Fin T) : Fin Q :=
  if h : t.val = 0 then y₀ else y ⟨t.val - 1, by omega⟩

/-- One-step logit denominator `∑_{r=1}^Q w_t(r, y_{t-1}) * η_r`. -/
def stepDenom {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (r : Fin Q) : K :=
  finSum (fun u => M.w t u r * α.η u)

theorem stepDenom_pos {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
    (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (r : Fin Q) :
    0 < stepDenom M α t r :=
  finSum_pos hQ _ (fun u => OrderedField.pos_mul _ _ (M.w_pos t u r) (α.η_pos u))

/-- One-step conditional choice probability `p_t(q | r, x, θ, α)` (eq. (5), `\eqref{DefPt}`). -/
def stepProb {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (q r : Fin Q) : K :=
  (M.w t q r * α.η q) / stepDenom M α t r

theorem stepProb_pos {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
    (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (q r : Fin Q) :
    0 < stepProb M α t q r :=
  OrderedField.pos_div _ _ (OrderedField.pos_mul _ _ (M.w_pos t q r) (α.η_pos q))
    (stepDenom_pos hQ M α t r)

theorem stepProb_sum_one {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
    (M : MNLWeights K Q T) (α : FixedEffect K Q) (t : Fin T) (r : Fin Q) :
    finSum (fun q => stepProb M α t q r) = 1 := by
  have hd : stepDenom M α t r ≠ 0 := OrderedField.pos_ne_zero _ (stepDenom_pos hQ M α t r)
  unfold finSum stepProb
  rw [listSum_map_div_const _ _ _ hd]
  exact div_self hd

/-- Joint probability `p(y | y₀, x, θ, α) = ∏_{t=1}^T p_t(y_t | y_{t-1}, x, θ, α)` (eq. (6)). -/
def jointProb {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (y : OutcomeSeq Q T) : K :=
  finProd (fun t => stepProb M α t (y t) (prevChoice y₀ y t))

theorem jointProb_pos {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
    (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (y : OutcomeSeq Q T) :
    0 < jointProb M y₀ α y :=
  finProd_pos _ (fun t => stepProb_pos hQ M α t _ _)

/-! ## Section 6: Valid Fixed-Effect-Free Moment Space M(Q, T) (Section 3.1, eq. (8)) -/

/-- A function `m : OutcomeSeq Q T → K` lies in the valid moment space `M(Q, T)` if
    `∑_y m(y) * p(y | y₀, α) = 0` for all fixed effects `α`. -/
def IsValidMoment {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (m : OutcomeSeq Q T → K) : Prop :=
  ∀ α : FixedEffect K Q, seqSum (fun y => m y * jointProb M y₀ α y) = 0

theorem validMoment_zero {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) :
    IsValidMoment M y₀ (fun _ => 0) := by
  intro α
  rw [seqSum_congr (fun y => zero_mul _)]
  exact seqSum_zero

theorem validMoment_add {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) {m₁ m₂ : OutcomeSeq Q T → K}
    (h₁ : IsValidMoment M y₀ m₁) (h₂ : IsValidMoment M y₀ m₂) :
    IsValidMoment M y₀ (fun y => m₁ y + m₂ y) := by
  intro α
  rw [seqSum_congr (fun y => right_distrib (m₁ y) (m₂ y) (jointProb M y₀ α y)),
      seqSum_add, h₁ α, h₂ α, add_zero]

theorem validMoment_smul {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (c : K) {m : OutcomeSeq Q T → K}
    (hm : IsValidMoment M y₀ m) :
    IsValidMoment M y₀ (fun y => c * m y) := by
  intro α
  rw [seqSum_congr (fun y => OrderedField.mul_assoc c (m y) (jointProb M y₀ α y)),
      seqSum_mul_left, hm α, mul_zero]

theorem validMoment_sub {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) {m₁ m₂ : OutcomeSeq Q T → K}
    (h₁ : IsValidMoment M y₀ m₁) (h₂ : IsValidMoment M y₀ m₂) :
    IsValidMoment M y₀ (fun y => m₁ y - m₂ y) := by
  intro α
  rw [seqSum_congr (fun y => sub_mul (m₁ y) (m₂ y) (jointProb M y₀ α y)),
      seqSum_sub, h₁ α, h₂ α, sub_self]

/-! ## Section 7: Transformed Model, Cyclic Permutations & Lemmas 1-2 (Sections 3.2-3.3) -/

/-- Cyclic predecessor index on `Fin T`: maps `0 ↦ T - 1` and `t ↦ t - 1` for `t > 0`.
    Encodes the paper's convention `σ(0) := σ(T)` in 0-indexed coordinates. -/
def predIdx {T : Nat} (t : Fin T) : Fin T :=
  if h : t.val = 0 then ⟨T - 1, by omega⟩ else ⟨t.val - 1, by omega⟩

/-- Cyclic successor index on `Fin T`: inverse of `predIdx`. -/
def nextIdx {T : Nat} (t : Fin T) : Fin T :=
  if h : t.val + 1 < T then ⟨t.val + 1, h⟩ else ⟨0, by omega⟩

theorem predIdx_nextIdx {T : Nat} (t : Fin T) : predIdx (nextIdx t) = t := by
  unfold nextIdx predIdx
  by_cases h : t.val + 1 < T
  · simp [h]
  · simp only [h, dite_false, dite_true]
    apply Fin.ext; simp; omega

theorem nextIdx_predIdx {T : Nat} (t : Fin T) : nextIdx (predIdx t) = t := by
  unfold predIdx nextIdx
  by_cases h : t.val = 0
  · simp only [h, dite_true]
    have hlt : ¬ (T - 1 + 1 < T) := by omega
    simp only [hlt, dite_false]
    exact Fin.ext h.symm
  · simp only [h, dite_false]
    have hlt : t.val - 1 + 1 < T := by omega
    simp only [hlt, dite_true]
    apply Fin.ext; simp; omega

/-- The cyclic predecessor permutation `predPerm : Perm T`. -/
def predPerm (T : Nat) : Perm T :=
  ⟨predIdx, nextIdx, nextIdx_predIdx, predIdx_nextIdx⟩

/-- The cyclic increment permutation `σ_+` corresponding to the true model. -/
def succPerm (T : Nat) : Perm T :=
  ⟨nextIdx, predIdx, predIdx_nextIdx, nextIdx_predIdx⟩

/-- Transformed model probability `p^σ(y | y₀, x, θ, α)` (eq. (9), (12)). -/
def transformedProb {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (σ : Perm T) (α : FixedEffect K Q)
    (y : OutcomeSeq Q T) : K :=
  finProd (fun t => stepProb M α t (y (σ.toFun (predIdx t))) (prevChoice y₀ y t))

theorem transformedProb_succPerm {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (α : FixedEffect K Q) (y : OutcomeSeq Q T) :
    transformedProb M y₀ (succPerm T) α y = jointProb M y₀ α y := by
  unfold transformedProb jointProb succPerm
  apply finProd_congr
  intro t
  simp [nextIdx_predIdx]

/-- Fixed-effect-free likelihood ratio `S^σ_{y₀}(y, x, θ)` (eq. (13), `\eqref{DefS}`). -/
def ratioS {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (σ : Perm T) (y : OutcomeSeq Q T) : K :=
  finProd (fun t => M.w t (y (σ.toFun (predIdx t))) (prevChoice y₀ y t) /
                    M.w t (y t) (prevChoice y₀ y t))

/-- **Lemma 2 (`lemma:SnoAlpha`)**: For any permutation `σ`,
    `p^σ(y | y₀, α) = S^σ_{y₀}(y) * p(y | y₀, α)`, so the ratio is free of `α`. -/
theorem lemma_SnoAlpha {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q)
    (M : MNLWeights K Q T) (y₀ : Fin Q) (σ : Perm T) (α : FixedEffect K Q)
    (y : OutcomeSeq Q T) :
    transformedProb M y₀ σ α y = ratioS M y₀ σ y * jointProb M y₀ α y := by
  unfold transformedProb ratioS jointProb stepProb
  have hD_ne : ∀ t : Fin T, stepDenom M α t (prevChoice y₀ y t) ≠ 0 :=
    fun t => OrderedField.pos_ne_zero _ (stepDenom_pos hQ M α t _)
  have hw_ne : ∀ t : Fin T, M.w t (y t) (prevChoice y₀ y t) ≠ 0 :=
    fun t => OrderedField.pos_ne_zero _ (M.w_pos t _ _)
  have hη_ne : ∀ t : Fin T, α.η (y t) ≠ 0 :=
    fun t => OrderedField.pos_ne_zero _ (α.η_pos _)
  -- Rewrite all three finProds as ratios of numerator finProds over denominator finProds
  rw [finProd_div _ _ hD_ne, finProd_div _ _ hw_ne, finProd_div _ _ hD_ne]
  rw [finProd_mul, finProd_mul]
  -- By permutation invariance, ∏_t η(y_{σ(predIdx t)}) = ∏_t η(y_t)
  have hη_perm :
      finProd (fun t => α.η (y (σ.toFun (predIdx t)))) = finProd (fun t => α.η (y t)) := by
    have h := Perm.finProd_comp (Perm.comp σ (predPerm T)) (fun t => α.η (y t))
    exact h
  rw [hη_perm]
  -- Now cancel the common factor finProd (fun t => M.w t (y t) (prevChoice y₀ y t))
  have hW_ne : finProd (fun t => M.w t (y t) (prevChoice y₀ y t)) ≠ 0 :=
    OrderedField.pos_ne_zero _ (finProd_pos _ (fun t => M.w_pos t _ _))
  have hDen_ne : finProd (fun t => stepDenom M α t (prevChoice y₀ y t)) ≠ 0 :=
    OrderedField.pos_ne_zero _ (finProd_pos _ (fun t => stepDenom_pos hQ M α t _))
  rw [OrderedField.div_mul_div _ _ _ _ hW_ne hDen_ne]
  -- Goal: (A * H) / D = (A * (B * H)) / (B * D)
  rw [OrderedField.mul_comm (finProd (fun t => M.w t (y t) (prevChoice y₀ y t)))
        (finProd (fun t => α.η (y t))),
      ← OrderedField.mul_assoc,
      OrderedField.mul_comm (finProd (fun t => M.w t (y t) (prevChoice y₀ y t)))
        (finProd (fun t => stepDenom M α t (prevChoice y₀ y t)))]
  exact (div_cancel_right hDen_ne hW_ne).symm

/-- Last time index `T - 1` (representing period `T` in 1-indexed notation). -/
def lastIdx {T : Nat} (hT : 0 < T) : Fin T := ⟨T - 1, by omega⟩

/-- Generation order `τ(k) = σ^{k+1}(T)` (eq. (10), `\eqref{TauDefinition}`). -/
def genOrder {T : Nat} (hT : 0 < T) (σ : Perm T) (k : Fin T) : Fin T :=
  Perm.iterate σ (k.val + 1) (lastIdx hT)

/-- A cyclic permutation of `Fin T` bundled with its bijective generation order `τ`
    satisfying `τ(k) = σ^{k+1}(T)` and `τ(T - 1) = T - 1`. -/
structure CyclicPerm (T : Nat) (hT : 0 < T) where
  σ : Perm T
  τ : Perm T
  τ_eq : ∀ k : Fin T, τ.toFun k = genOrder hT σ k
  τ_last : τ.toFun (lastIdx hT) = lastIdx hT

/-- Construct a `CyclicPerm` directly from any generation-order permutation `τ`
    satisfying `τ(T - 1) = T - 1`.
    Specifically, `σ(x) = τ(nextIdx(τ⁻¹(x)))`. -/
def CyclicPerm.ofGenOrder {T : Nat} (hT : 0 < T) (τ : Perm T)
    (hlast : τ.toFun (lastIdx hT) = lastIdx hT) : CyclicPerm T hT where
  σ := Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))
  τ := τ
  τ_last := hlast
  τ_eq := by
    intro k
    unfold genOrder
    have hiter : ∀ m (hm : m < T),
        Perm.iterate (Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))) (m + 1) (lastIdx hT) =
        τ.toFun ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp only [Perm.iterate, Perm.comp, Perm.symm, succPerm]
        have hinv : τ.invFun (lastIdx hT) = lastIdx hT := by
          have h1 := congrArg τ.invFun hlast
          rw [τ.left_inv] at h1
          exact h1.symm
        rw [hinv]
        unfold nextIdx lastIdx
        have hnot : ¬ (T - 1 + 1 < T) := by omega
        simp [hnot]
      | succ m ih =>
        intro hm
        change (Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))).toFun
          (Perm.iterate (Perm.comp τ (Perm.comp (succPerm T) (Perm.symm τ))) (m + 1) (lastIdx hT)) =
          τ.toFun ⟨m + 1, hm⟩
        rw [ih (by omega)]
        simp only [Perm.comp, Perm.symm, succPerm, τ.left_inv]
        unfold nextIdx
        have hlt : m + 1 < T := hm
        simp [hlt]
    exact (hiter k.val k.isLt).symm

/-- Time period index associated with step `k` of a cyclic permutation's Markov chain. -/
def chainPeriod {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) (k : Fin T) : Fin T :=
  if h : k.val = 0 then ⟨0, hT⟩ else nextIdx (c.τ.toFun ⟨k.val - 1, by omega⟩)

def chainPeriod_bijective {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) :
    Perm T :=
  Perm.comp (succPerm T) (Perm.comp c.τ (predPerm T))

theorem chainPeriod_eq {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) (k : Fin T) :
    chainPeriod hT c k = (chainPeriod_bijective hT c).toFun k := by
  unfold chainPeriod chainPeriod_bijective Perm.comp succPerm predPerm
  by_cases h : k.val = 0
  · simp only [h, dite_true, predIdx]
    have hl : c.τ.toFun ⟨T - 1, by omega⟩ = lastIdx hT := c.τ_last
    rw [hl]
    unfold nextIdx lastIdx
    have hnot : ¬ (T - 1 + 1 < T) := by omega
    simp [hnot]
  · simp only [h, dite_false, predIdx]

theorem cyclic_step_eq {T : Nat} (hT : 0 < T) (c : CyclicPerm T hT) (k : Fin T) :
    c.σ.toFun (predIdx (chainPeriod hT c k)) = c.τ.toFun k := by
  rw [chainPeriod_eq]
  unfold chainPeriod_bijective Perm.comp succPerm predPerm
  simp only [predIdx_nextIdx]
  by_cases h : k.val = 0
  · simp only [predIdx, h, dite_true]
    have hl : c.τ.toFun ⟨T - 1, by omega⟩ = lastIdx hT := c.τ_last
    rw [hl, c.τ_eq k]
    unfold genOrder
    simp [h, Perm.iterate]
  · simp only [predIdx, h, dite_false]
    rw [c.τ_eq ⟨k.val - 1, by omega⟩, c.τ_eq k]
    unfold genOrder
    have hk : k.val - 1 + 1 + 1 = k.val + 1 := by omega
    rw [← hk]; rfl

theorem cyclic_prevChoice_eq {Q T : Nat} (hT : 0 < T) (c : CyclicPerm T hT)
    (y₀ : Fin Q) (y : OutcomeSeq Q T) (k : Fin T) :
    prevChoice y₀ y (chainPeriod hT c k) =
      prevChoice y₀ (fun i => y (c.τ.toFun i)) k := by
  by_cases h : k.val = 0
  · simp only [chainPeriod, h, dite_true, prevChoice]
  · have hne : c.τ.toFun ⟨k.val - 1, by omega⟩ ≠ lastIdx hT := by
      intro heq
      rw [← c.τ_last] at heq
      have hidx := c.τ.injective heq
      have hval := congrArg Fin.val hidx
      simp only [lastIdx] at hval
      omega
    have hlt : (c.τ.toFun ⟨k.val - 1, by omega⟩).val + 1 < T := by
      have := (c.τ.toFun ⟨k.val - 1, by omega⟩).isLt
      have hne' : (c.τ.toFun ⟨k.val - 1, by omega⟩).val ≠ T - 1 := by
        intro hv; exact hne (Fin.ext hv)
      omega
    simp only [chainPeriod, h, dite_false, nextIdx, hlt, dite_true, prevChoice]
    have hnz : ¬ ((c.τ.toFun ⟨k.val - 1, by omega⟩).val + 1 = 0) := by omega
    simp only [hnz, dite_false]
    congr 1

/-- **Markov Factorization (`\eqref{AuxModelTau}`)**:
    Rewriting `p^σ` in generation order `τ` yields a standard `T`-step Markov chain. -/
theorem transformedProb_markov {K : Type} [OrderedField K] {Q T : Nat} (hT : 0 < T)
    (M : MNLWeights K Q T) (y₀ : Fin Q) (c : CyclicPerm T hT) (α : FixedEffect K Q)
    (y : OutcomeSeq Q T) :
    transformedProb M y₀ c.σ α y =
      finProd (fun k =>
        stepProb M α (chainPeriod hT c k) (y (c.τ.toFun k))
          (prevChoice y₀ (fun i => y (c.τ.toFun i)) k)) := by
  unfold transformedProb
  rw [← Perm.finProd_comp (chainPeriod_bijective hT c)]
  apply finProd_congr
  intro k
  rw [← chainPeriod_eq hT c k, cyclic_step_eq hT c k, cyclic_prevChoice_eq hT c y₀ y k]

/-! ### Generic Markov Chain Summation & Prefix Conditioning -/

section MarkovSum

variable {K : Type} [OrderedField K]

/-- Product of a `T`-step Markov chain with transition kernels `P_t(q | r)`. -/
def markovProd {Q : Nat} : {T : Nat} → (Fin T → Fin Q → Fin Q → K) →
    Fin Q → OutcomeSeq Q T → K
  | 0, _, _, _ => 1
  | T + 1, P, y₀, y =>
    P ⟨0, Nat.zero_lt_succ T⟩ (y ⟨0, Nat.zero_lt_succ T⟩) y₀ *
      markovProd (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (y ⟨0, Nat.zero_lt_succ T⟩)
        (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finProd_eq_markovProd {Q T : Nat} (P : Fin T → Fin Q → Fin Q → K)
    (y₀ : Fin Q) (y : OutcomeSeq Q T) :
    finProd (fun t => P t (y t) (prevChoice y₀ y t)) = markovProd P y₀ y := by
  induction T generalizing y₀ with
  | zero => rfl
  | succ T ih =>
    unfold finProd
    rw [List.finRange_succ, List.map_cons, listProd, List.map_map]
    simp only [markovProd, prevChoice, Function.comp_def]
    congr 1
    have htail :
        listProd ((List.finRange T).map (fun i =>
          P i.succ (y i.succ) (if h : i.succ.val = 0 then y₀ else y ⟨i.succ.val - 1, by omega⟩))) =
        finProd (fun i =>
          P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            (y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (prevChoice (y ⟨0, Nat.zero_lt_succ T⟩)
              (fun j => y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) i)) := by
      unfold finProd
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Fin.succ, prevChoice]
      by_cases hi : i.val = 0
      · simp only [hi, dite_true]
        have hnz : ¬ (0 + 1 = 0) := by omega
        simp [hnz]
      · simp only [hi, dite_false]
        have hnz : ¬ (i.val + 1 = 0) := by omega
        simp only [hnz, dite_false]
        congr 2; apply Fin.ext; simp; omega
    rw [htail]
    exact ih (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (y ⟨0, Nat.zero_lt_succ T⟩)
      (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Summing a normalized Markov chain over all outcome sequences yields `1`. -/
theorem seqSum_markovProd {Q T : Nat} (P : Fin T → Fin Q → Fin Q → K)
    (hP : ∀ t r, finSum (fun q => P t q r) = 1) (y₀ : Fin Q) :
    seqSum (fun y => markovProd P y₀ y) = 1 := by
  induction T generalizing y₀ with
  | zero =>
    simp [seqSum, allSeqs, listSum, markovProd, add_zero]
  | succ T ih =>
    unfold seqSum allSeqs
    rw [listSum_flatMap]
    have hstep : ∀ q ∈ List.finRange Q,
        listSum (((allSeqs Q T).map (consSeq q)).map (fun y => markovProd P y₀ y)) =
        P ⟨0, Nat.zero_lt_succ T⟩ q y₀ := by
      intro q _
      simp only [List.map_map, Function.comp_def]
      have hcongr :
          (allSeqs Q T).map (fun y => markovProd P y₀ (consSeq q y)) =
          (allSeqs Q T).map (fun y =>
            P ⟨0, Nat.zero_lt_succ T⟩ q y₀ *
              markovProd (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) q y) := by
        apply List.map_congr_left
        intro y _
        simp only [markovProd, consSeq_zero, consSeq_succ]
      rw [hcongr, listSum_map_mul_left]
      have hih := ih (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i r => hP ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ r) q
      unfold seqSum at hih
      rw [hih, mul_one]
    rw [List.map_congr_left hstep]
    exact hP ⟨0, Nat.zero_lt_succ T⟩ y₀

/-- Prefix indicator `∏_{j=0}^{m-1} 1{y_j = qs_j}` for `m ≤ T`. -/
def prefixInd {Q : Nat} : {T : Nat} → (m : Nat) → (Fin m → Fin Q) →
    OutcomeSeq Q T → K
  | _, 0, _, _ => 1
  | 0, _ + 1, _, _ => 1
  | T + 1, m + 1, qs, y =>
    ind (y ⟨0, Nat.zero_lt_succ T⟩) (qs ⟨0, Nat.zero_lt_succ m⟩) *
      prefixInd m (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Exact prefix transition probability `∏_{j=0}^{m-1} P_j(qs_j | prev_j)`. -/
def prefixProb {Q : Nat} : {T : Nat} → (m : Nat) → (Fin T → Fin Q → Fin Q → K) →
    Fin Q → (Fin m → Fin Q) → K
  | _, 0, _, _, _ => 1
  | 0, _ + 1, _, _, _ => 1
  | T + 1, m + 1, P, y₀, qs =>
    P ⟨0, Nat.zero_lt_succ T⟩ (qs ⟨0, Nat.zero_lt_succ m⟩) y₀ *
      prefixProb m (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (qs ⟨0, Nat.zero_lt_succ m⟩)
        (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem listSum_finRange_ind_mul {Q : Nat} (q₀ : Fin Q) (f : Fin Q → K) :
    listSum ((List.finRange Q).map (fun q => ind q q₀ * f q)) = f q₀ := by
  have hnodup : (List.finRange Q).Nodup := List.nodup_finRange Q
  have hmem : q₀ ∈ List.finRange Q := List.mem_finRange q₀
  generalize List.finRange Q = l at hnodup hmem
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, listSum]
    by_cases hxq : x = q₀
    · subst hxq
      simp only [ind, ite_true, OrderedField.one_mul]
      have hrest : listSum (xs.map (fun q => (if q = x then (1 : K) else 0) * f q)) = 0 := by
        have hzero : xs.map (fun q => (if q = x then (1 : K) else 0) * f q) =
            xs.map (fun _ => (0 : K)) := by
          apply List.map_congr_left
          intro q hq
          have hne : q ≠ x := fun heq => hnodup.1 (heq ▸ hq)
          simp [hne, zero_mul]
        rw [hzero, listSum_map_zero]
      rw [hrest, add_zero]
    · simp only [ind, hxq, ite_false, zero_mul, OrderedField.zero_add]
      have hmem' : q₀ ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hxq
        | tail _ hm => exact hm
      exact ih hnodup.2 hmem'

/-- Summing a prefix-conditioned Markov chain telescopes the suffix to `1`,
    leaving `prefixProb m P y₀ qs`, which depends only on `P_0, ..., P_{m-1}`. -/
theorem seqSum_prefixInd_markovProd {Q T : Nat} (m : Nat) (hm : m ≤ T)
    (P : Fin T → Fin Q → Fin Q → K) (hP : ∀ t r, finSum (fun q => P t q r) = 1)
    (y₀ : Fin Q) (qs : Fin m → Fin Q) :
    seqSum (fun y => prefixInd m qs y * markovProd P y₀ y) = prefixProb m P y₀ qs := by
  induction m generalizing T y₀ with
  | zero =>
    simp only [prefixInd, prefixProb]
    rw [seqSum_congr (fun y => OrderedField.one_mul _)]
    exact seqSum_markovProd P hP y₀
  | succ m ih =>
    match T with
    | 0 => omega
    | T + 1 =>
      unfold seqSum allSeqs
      rw [listSum_flatMap]
      have hstep : ∀ q ∈ List.finRange Q,
          listSum (((allSeqs Q T).map (consSeq q)).map
            (fun y => prefixInd (m + 1) qs y * markovProd P y₀ y)) =
          ind q (qs ⟨0, Nat.zero_lt_succ m⟩) *
            (P ⟨0, Nat.zero_lt_succ T⟩ q y₀ *
              prefixProb m (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                q (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
        intro q _
        simp only [List.map_map, Function.comp_def]
        have hcongr :
            (allSeqs Q T).map (fun y =>
              prefixInd (m + 1) qs (consSeq q y) * markovProd P y₀ (consSeq q y)) =
            (allSeqs Q T).map (fun y =>
              (ind q (qs ⟨0, Nat.zero_lt_succ m⟩) * P ⟨0, Nat.zero_lt_succ T⟩ q y₀) *
                (prefixInd m (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) y *
                  markovProd (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) q y)) := by
          apply List.map_congr_left
          intro y _
          simp only [prefixInd, markovProd, consSeq_zero, consSeq_succ]
          rw [OrderedField.mul_assoc (ind q (qs ⟨0, Nat.zero_lt_succ m⟩)),
              OrderedField.mul_assoc (ind q (qs ⟨0, Nat.zero_lt_succ m⟩)),
              ← OrderedField.mul_assoc (prefixInd m _ y),
              OrderedField.mul_comm (prefixInd m _ y) (P ⟨0, Nat.zero_lt_succ T⟩ q y₀),
              OrderedField.mul_assoc (P ⟨0, Nat.zero_lt_succ T⟩ q y₀)]
        rw [hcongr, listSum_map_mul_left]
        have hih := ih (Nat.le_of_succ_le_succ hm)
          (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i r => hP ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ r)
          q (fun i => qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        unfold seqSum at hih
        rw [hih, OrderedField.mul_assoc]
      rw [List.map_congr_left hstep, listSum_finRange_ind_mul]
      rfl

theorem prefixProb_congr {Q T : Nat} (m : Nat) (hm : m ≤ T)
    (P₁ P₂ : Fin T → Fin Q → Fin Q → K)
    (hagree : ∀ (j : Fin T), j.val < m → P₁ j = P₂ j)
    (y₀ : Fin Q) (qs : Fin m → Fin Q) :
    prefixProb m P₁ y₀ qs = prefixProb m P₂ y₀ qs := by
  induction m generalizing T y₀ with
  | zero => cases T <;> rfl
  | succ m ih =>
    match T with
    | 0 => omega
    | T + 1 =>
      simp only [prefixProb]
      have h0 : P₁ ⟨0, Nat.zero_lt_succ T⟩ = P₂ ⟨0, Nat.zero_lt_succ T⟩ :=
        hagree ⟨0, Nat.zero_lt_succ T⟩ (Nat.zero_lt_succ m)
      rw [h0]
      congr 1
      exact ih (Nat.le_of_succ_le_succ hm)
        (fun i => P₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => P₂ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun j hj => hagree ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hj))
        _ _

end MarkovSum

/-- **Lemma 1 (`lemma:cyclic`)**: For any cyclic permutation `σ`,
    `∑_y p^σ(y | y₀, α) = 1`. -/
theorem lemma_cyclic {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
    (M : MNLWeights K Q T) (y₀ : Fin Q) (c : CyclicPerm T hT) (α : FixedEffect K Q) :
    seqSum (fun y => transformedProb M y₀ c.σ α y) = 1 := by
  rw [seqSum_congr (fun y => transformedProb_markov hT M y₀ c α y)]
  rw [← seqSum_reindex c.τ]
  have hcongr : ∀ y : OutcomeSeq Q T,
      finProd (fun k =>
        stepProb M α (chainPeriod hT c k) (y (c.τ.invFun (c.τ.toFun k)))
          (prevChoice y₀ (fun i => y (c.τ.invFun (c.τ.toFun i))) k)) =
      markovProd (fun k => stepProb M α (chainPeriod hT c k)) y₀ y := by
    intro y
    rw [← finProd_eq_markovProd]
    apply finProd_congr
    intro k
    simp [c.τ.left_inv]
  rw [seqSum_congr hcongr]
  exact seqSum_markovProd _ (fun k r => stepProb_sum_one hQ M α (chainPeriod hT c k) r) y₀

/-! ## Section 8: Permutation-Differencing Moment Construction (Theorem 1, eqs. (17)-(19)) -/

/-- Append one choice `q` to a prefix vector `qs : Fin k → Fin Q`. -/
def snocChoice {Q k : Nat} (qs : Fin k → Fin Q) (q : Fin Q) : Fin (k + 1) → Fin Q :=
  fun i => if h : i.val < k then qs ⟨i.val, h⟩ else q

/-- Indicator for the first `k` positions of `τ` matching `qs` AND position `k` matching `q`. -/
def prefixChoiceInd {K : Type} [OrderedField K] {Q T : Nat} (hT : 0 < T)
    (c : CyclicPerm T hT) (k : Nat) (_hk : k < T)
    (qs : Fin k → Fin Q) (q : Fin Q) (y : OutcomeSeq Q T) : K :=
  prefixInd (k + 1) (snocChoice qs q) (fun i => y (c.τ.toFun i))

/-- Theorem 1 weighted moment function (eqs. (17) & (19)):
    `m(y) = (∏_{j<k} 1{y_{τ₁(j)} = qs_j}) * (1{y_{τ₁(k)} = q} S^{σ₁}(y) - 1{y_{τ₂(k)} = q} S^{σ₂}(y))`. -/
def mainMoment {K : Type} [OrderedField K] {Q T : Nat} (hT : 0 < T)
    (M : MNLWeights K Q T) (y₀ : Fin Q)
    (c₁ c₂ : CyclicPerm T hT) (k : Nat) (hk : k < T)
    (qs : Fin k → Fin Q) (q : Fin Q) (y : OutcomeSeq Q T) : K :=
  prefixChoiceInd hT c₁ k hk qs q y * ratioS M y₀ c₁.σ y -
    prefixChoiceInd hT c₂ k hk qs q y * ratioS M y₀ c₂.σ y

/-- **Theorem 1 (`th:MainTheorem`)**: If two cyclic permutations `c₁, c₂` agree on the first `k`
    entries of their generation orders (`τ₁(j) = τ₂(j)` for all `j < k`), then for any
    prefix values `qs : Fin k → Fin Q` and target choice `q : Fin Q`, `mainMoment` is a
    valid fixed-effect-free moment function in `M(Q, T)`. -/
theorem theorem_MainTheorem {K : Type} [OrderedField K] {Q T : Nat} (hQ : 0 < Q) (hT : 0 < T)
    (M : MNLWeights K Q T) (y₀ : Fin Q)
    (c₁ c₂ : CyclicPerm T hT) (k : Nat) (hk : k < T)
    (hagree : ∀ (j : Fin T), j.val < k → c₁.τ.toFun j = c₂.τ.toFun j)
    (qs : Fin k → Fin Q) (q : Fin Q) :
    IsValidMoment M y₀ (mainMoment hT M y₀ c₁ c₂ k hk qs q) := by
  intro α
  unfold mainMoment
  rw [seqSum_congr (fun y => sub_mul _ _ (jointProb M y₀ α y)), seqSum_sub]
  -- Evaluate each of the two terms using Lemma 2 + Markov factorization + prefix telescoping
  have heval : ∀ (c : CyclicPerm T hT),
      seqSum (fun y => prefixChoiceInd hT c k hk qs q y * ratioS M y₀ c.σ y * jointProb M y₀ α y) =
      prefixProb (k + 1) (fun m => stepProb M α (chainPeriod hT c m)) y₀ (snocChoice qs q) := by
    intro c
    have h1 : ∀ y : OutcomeSeq Q T,
        prefixChoiceInd hT c k hk qs q y * ratioS M y₀ c.σ y * jointProb M y₀ α y =
        prefixInd (k + 1) (snocChoice qs q) (fun i => y (c.τ.toFun i)) *
          finProd (fun m =>
            stepProb M α (chainPeriod hT c m) (y (c.τ.toFun m))
              (prevChoice y₀ (fun i => y (c.τ.toFun i)) m)) := by
      intro y
      rw [OrderedField.mul_assoc, ← lemma_SnoAlpha hQ M y₀ c.σ α y,
          transformedProb_markov hT M y₀ c α y]
      rfl
    rw [seqSum_congr h1, ← seqSum_reindex c.τ]
    have h2 : ∀ y : OutcomeSeq Q T,
        prefixInd (k + 1) (snocChoice qs q) (fun i => y (c.τ.invFun (c.τ.toFun i))) *
          finProd (fun m =>
            stepProb M α (chainPeriod hT c m) (y (c.τ.invFun (c.τ.toFun m)))
              (prevChoice y₀ (fun i => y (c.τ.invFun (c.τ.toFun i))) m)) =
        prefixInd (k + 1) (snocChoice qs q) y *
          markovProd (fun m => stepProb M α (chainPeriod hT c m)) y₀ y := by
      intro y
      have hsimp : (fun i => y (c.τ.invFun (c.τ.toFun i))) = y := by
        funext i; exact congrArg y (c.τ.left_inv i)
      rw [hsimp]
      congr 1
      rw [← finProd_eq_markovProd]
      apply finProd_congr
      intro m
      simp [c.τ.left_inv]
    rw [seqSum_congr h2]
    exact seqSum_prefixInd_markovProd (k + 1) hk _
      (fun m r => stepProb_sum_one hQ M α (chainPeriod hT c m) r) y₀ (snocChoice qs q)
  rw [heval c₁, heval c₂]
  -- Show chainPeriod agrees for all m < k + 1
  have hP_agree : ∀ (m : Fin T), m.val < k + 1 →
      stepProb M α (chainPeriod hT c₁ m) = stepProb M α (chainPeriod hT c₂ m) := by
    intro m hm
    unfold chainPeriod
    by_cases hm0 : m.val = 0
    · simp [hm0]
    · simp only [hm0, dite_false]
      have hlt : (⟨m.val - 1, by omega⟩ : Fin T).val < k := by simp; omega
      rw [hagree ⟨m.val - 1, by omega⟩ hlt]
  rw [prefixProb_congr (k + 1) hk _ _ hP_agree y₀ (snocChoice qs q)]
  exact sub_self _

/-! ## Section 9: Exact Counting Formula ℓ(Q, T) and Conjecture 1 (Section 3.4, eqs. (22)-(23)) -/

/-- Binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Exact conjectured dimension `ℓ(Q, T)` of the valid moment space `M(Q, T)` (eq. (23)):
    `ℓ(Q, T) = ∑_{j=0}^{T-3} C(T - 1 - max(j - (Q - 2), 0), min(Q - 2, j)) * (T - 2 - j) * Q^{j+1}`. -/
def ell (Q T : Nat) : Nat :=
  if T < 3 then 0
  else
    ((List.range (T - 2)).map (fun j =>
      choose (T - 1 - (j - (Q - 2))) (min (Q - 2) j) * (T - 2 - j) * Q ^ (j + 1))).foldl (· + ·) 0

/-! ### Verification of Table 1 values from arXiv:2610.17104 -/

theorem ell_T1 (Q : Nat) : ell Q 1 = 0 := rfl
theorem ell_T2 (Q : Nat) : ell Q 2 = 0 := rfl

theorem ell_T3 (Q : Nat) : ell Q 3 = Q := by
  simp [ell, List.range, List.range.loop, choose]

theorem ell_table_Q2 :
    ell 2 3 = 2 ∧ ell 2 4 = 8 ∧ ell 2 5 = 22 ∧ ell 2 6 = 52 ∧ ell 2 7 = 114 ∧ ell 2 8 = 240 := by
  decide

theorem ell_table_Q3 :
    ell 3 3 = 3 ∧ ell 3 4 = 33 ∧ ell 3 5 = 162 ∧ ell 3 6 = 606 ∧ ell 3 7 = 2013 ∧ ell 3 8 = 6327 := by
  decide

theorem ell_table_Q4 :
    ell 4 3 = 4 ∧ ell 4 4 = 56 ∧ ell 4 5 = 524 ∧ ell 4 6 = 3072 ∧ ell 4 7 = 14548 := by
  decide

theorem ell_table_Q5 :
    ell 5 3 = 5 ∧ ell 5 4 = 85 ∧ ell 5 5 = 965 ∧ ell 5 6 = 9145 := by
  decide

/-! ### Parameterized Index Tuples & Moment Family (Section 3.4, eq. (22)) -/

/-- Valid index tuple `(j, t, s₁, s₂, q)` parameterizing the `ℓ(Q, T)` moment functions
    in Section 3.4 (eq. (22)) of `arXiv:2610.17104`. -/
structure MomentIndex (Q T : Nat) where
  j : Nat
  hj : j + 3 ≤ T
  t : List (Fin T)
  ht_len : t.length = j
  ht_lt : ∀ x ∈ t, x.val < T - 1
  ht_sorted : t.Pairwise (fun a b => a.val < b.val)
  /-- Redundancy-elimination constraint: `t_r = r` for `r < max(0, j - (Q - 2))`. -/
  ht_prefix : ∀ (r : Nat) (_hr : r < j - (Q - 2)) (hlt : r < t.length),
    (t[r]'hlt).val = r
  s₁ : Fin T
  hs₁_lt : s₁.val < T - 1
  hs₁_not_mem : s₁ ∉ t
  hs₁_min : ∀ x : Fin T, x.val < T - 1 → x ∉ t → s₁.val ≤ x.val
  s₂ : Fin T
  hs₂_lt : s₂.val < T - 1
  hs₂_not_mem : s₂ ∉ t
  hs₂_ne : s₂ ≠ s₁
  qs : Fin j → Fin Q
  q₀ : Fin Q

/-- Remaining elements of `{0, ..., T-2} \ (t ∪ {s₁, s₂})` in increasing order. -/
def remainingIndices {Q T : Nat} (idx : MomentIndex Q T) : List (Fin T) :=
  (List.finRange T).filter (fun x => x.val < T - 1 ∧ x ∉ idx.t ∧ x ≠ idx.s₁ ∧ x ≠ idx.s₂)

/-- Generation order list `τ₁ = (t₁, ..., t_j, s₁, s₂, r₁, ..., r_{T-j-3}, T-1)`. -/
def genOrderList₁ {Q T : Nat} (hT : 0 < T) (idx : MomentIndex Q T) : List (Fin T) :=
  idx.t ++ [idx.s₁, idx.s₂] ++ remainingIndices idx ++ [lastIdx hT]

/-- Generation order list `τ₂ = (t₁, ..., t_j, s₂, s₁, r₁, ..., r_{T-j-3}, T-1)`. -/
def genOrderList₂ {Q T : Nat} (hT : 0 < T) (idx : MomentIndex Q T) : List (Fin T) :=
  idx.t ++ [idx.s₂, idx.s₁] ++ remainingIndices idx ++ [lastIdx hT]

/-- Abstract linear independence of a finite family of functions `OutcomeSeq Q T → K`. -/
def LinearlyIndependent {K : Type} [OrderedField K] {Q T : Nat}
    (ms : List (OutcomeSeq Q T → K)) : Prop :=
  ∀ cs : List K, cs.length = ms.length →
    (∀ y : OutcomeSeq Q T, listSum ((cs.zip ms).map (fun p => p.1 * p.2 y)) = 0) →
    ∀ c ∈ cs, c = 0

/-- Abstract spanning of the valid moment space `M(Q, T)` by a finite family `ms`. -/
def SpansValidMoments {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (ms : List (OutcomeSeq Q T → K)) : Prop :=
  ∀ m : OutcomeSeq Q T → K, IsValidMoment M y₀ m →
    ∃ cs : List K, cs.length = ms.length ∧
      ∀ y : OutcomeSeq Q T, m y = listSum ((cs.zip ms).map (fun p => p.1 * p.2 y))

/-- **Conjecture 1 (`conj:counting`, arXiv:2610.17104)**:
    For a given model `(M, y₀)` with `Q ≥ 2`, `T ≥ 3`, a list `ms` of `ℓ(Q, T)` valid
    moment functions is a basis of `M(Q, T)` (both linearly independent and spanning). -/
def Conjecture1At {K : Type} [OrderedField K] {Q T : Nat}
    (M : MNLWeights K Q T) (y₀ : Fin Q) (ms : List (OutcomeSeq Q T → K)) : Prop :=
  ms.length = ell Q T ∧
  (∀ m ∈ ms, IsValidMoment M y₀ m) ∧
  LinearlyIndependent ms ∧
  SpansValidMoments M y₀ ms

end PanelMNL
