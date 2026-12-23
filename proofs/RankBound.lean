/-
Claim C06, part 1: the closed form of the counting formula `ℓ(Q, T)`.

This file is pure arithmetic about `PanelMNL.ell`. It says nothing about the dimension of the moment
space or of the span of the likelihoods: the rank lower bound of C06 is NOT proved or stated here.
-/
import PanelMNL
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace PanelMNL.RankBound

open Finset

/-- `PanelMNL.choose` is Mathlib's binomial coefficient. -/
theorem choose_eq_natChoose (n k : ℕ) : PanelMNL.choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [PanelMNL.choose]
  | succ n ih => cases k <;> simp [PanelMNL.choose, Nat.choose_succ_succ, ih]

/-- `PanelMNL.ell` as a `Finset` sum with Mathlib's binomial coefficients, for `T ≥ 3`. -/
theorem ell_eq_sum (Q T : ℕ) (hT : 3 ≤ T) :
    ell Q T = ∑ j ∈ range (T - 2),
      (T - 1 - (j - (Q - 2))).choose (min (Q - 2) j) * (T - 2 - j) * Q ^ (j + 1) := by
  have hfold : ∀ (F : ℕ → ℕ) (n : ℕ),
      ((List.range n).map F).foldl (· + ·) 0 = ∑ j ∈ range n, F j := by
    intro F n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih, sum_range_succ]
      rfl
  rw [ell, if_neg (by omega), hfold]
  simp only [choose_eq_natChoose]

/-- **Recursion for `ℓ(Q, T)`**: for `Q ≥ 2` and `T ≥ 3`,
    `ℓ(Q, T) = Q ℓ(Q, T-1) + ∑_{j ≤ min(Q-2, T-3)} C(T-2, j) (T-2-j) Q^{j+1}`. -/
theorem ell_recursion (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 3 ≤ T) :
    ell Q T = Q * ell Q (T - 1) +
      ∑ j ∈ range (min (Q - 2) (T - 3) + 1),
        (T - 2).choose j * (T - 2 - j) * Q ^ (j + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 2 := ⟨Q - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 3 := ⟨T - 3, by omega⟩
  rcases n with _ | n
  · simp [ell_T3, ell_T2]
  rw [ell_eq_sum _ _ hT, ell_eq_sum _ _ (by omega)]
  simp only [show n + 1 + 3 - 2 = n + 2 by omega, show n + 1 + 3 - 1 = n + 3 by omega,
    show n + 1 + 3 - 3 = n + 1 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 1 = n + 2 by omega, show q + 2 - 2 = q by omega]
  -- the correction terms, written over the full range with an indicator
  have hrange : (range (n + 1)).filter (fun i => i < q) = range (min q (n + 1)) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [sum_range_succ' _ (n + 1), sum_range_succ' _ (min q (n + 1)), ← hrange, sum_filter,
    mul_sum, ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [show n + 2 - (i + 1) = n + 1 - i by omega]
    by_cases hi : i < q
    · -- low levels: Pascal's rule
      rw [if_pos hi, show n + 3 - (i + 1 - q) = n + 2 + 1 by omega,
        show n + 2 - (i - q) = n + 2 by omega, show min q (i + 1) = i + 1 by omega,
        show min q i = i by omega, Nat.choose_succ_succ]
      ring
    · -- high levels: the binomials agree
      rw [if_neg hi, show n + 3 - (i + 1 - q) = n + 2 - (i - q) by omega,
        show min q (i + 1) = q by omega, show min q i = q by omega]
      ring
  · simp

/-- Partial-sum identity behind the closed form. At `K = Q - 1` the last term vanishes. -/
theorem partial_sum_identity (Q N K : ℕ) (hK : K + 1 ≤ Q) :
    Q * ∑ k ∈ range (K + 1), N.choose k * Q ^ k * (Q - k) =
      ∑ k ∈ range (K + 1), (N + 1).choose k * Q ^ k * (Q - k) +
      ∑ j ∈ range K, N.choose j * (N - j) * Q ^ (j + 1) +
      N.choose K * Q ^ (K + 1) * (Q - (K + 1)) := by
  induction K with
  | zero =>
    obtain ⟨d, rfl⟩ : ∃ d, Q = d + 1 := ⟨Q - 1, by omega⟩
    simp
    ring
  | succ K ih =>
    have ih := ih (by omega)
    rw [sum_range_succ _ (K + 1), mul_add, ih, sum_range_succ _ (K + 1),
      sum_range_succ (fun j => N.choose j * (N - j) * Q ^ (j + 1)) K,
      ← Nat.choose_succ_right_eq N K, Nat.choose_succ_succ N K]
    obtain ⟨d, rfl⟩ : ∃ d, Q = K + 2 + d := ⟨Q - (K + 2), by omega⟩
    rw [show K + 2 + d - (K + 1) = d + 1 by omega, show K + 2 + d - (K + 1 + 1) = d by omega]
    ring

/-- The subtracted sum `r(Q, T) = ∑_{k<Q} C(T-1, k) Q^k (Q-k)` satisfies the recursion
    complementary to `ell_recursion` (stated with `N = T - 2`). -/
theorem closedSum_recursion (Q N : ℕ) (hQ : 2 ≤ Q) :
    Q * ∑ k ∈ range Q, N.choose k * Q ^ k * (Q - k) =
      ∑ k ∈ range Q, (N + 1).choose k * Q ^ k * (Q - k) +
      ∑ j ∈ range (min (Q - 2) (N - 1) + 1), N.choose j * (N - j) * Q ^ (j + 1) := by
  have h := partial_sum_identity Q N (Q - 1) (by omega)
  rw [show Q - 1 + 1 = Q by omega, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h
  rw [h]
  congr 1
  symm
  apply sum_subset
  · intro j; simp only [mem_range]; omega
  · intro j h1 h2
    simp only [mem_range] at h1 h2
    rw [show N - j = 0 by omega]
    simp

/-- **Closed form of the counting formula**, stated without subtraction: for `Q ≥ 2`, `T ≥ 1`,
    `ℓ(Q, T) + ∑_{k=0}^{Q-1} C(T-1, k) Q^k (Q-k) = Q^T`. (In `Q - k` one has `k < Q`, and in
    `T - 1` one has `T ≥ 1`, so neither subtraction truncates.) -/
theorem ell_add_closedSum (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 1 ≤ T) :
    ell Q T + ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) = Q ^ T := by
  induction T, hT using Nat.le_induction with
  | base =>
    obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
    rw [ell_T1, sum_range_succ']
    simp
  | succ T hT ih =>
    obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by omega⟩
    have hr := closedSum_recursion Q N hQ
    have hl : ell Q (N + 1 + 1) = Q * ell Q (N + 1) +
        ∑ j ∈ range (min (Q - 2) (N - 1) + 1), N.choose j * (N - j) * Q ^ (j + 1) := by
      rcases N with _ | N
      · simp [ell_T1, ell_T2]
      · exact ell_recursion Q (N + 3) hQ (by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ← ih, hl, Nat.mul_comm _ Q, Nat.mul_add, hr]
    ring

/-- The subtracted sum never exceeds `Q^T`, so the subtraction in `ell_closed_form` is exact. -/
theorem closedSum_le (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 1 ≤ T) :
    ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) ≤ Q ^ T :=
  ell_add_closedSum Q T hQ hT ▸ Nat.le_add_left _ _

/-- **Closed form, subtraction version**: `ℓ(Q, T) = Q^T - ∑_{k=0}^{Q-1} C(T-1, k) Q^k (Q-k)`. -/
theorem ell_closed_form (Q T : ℕ) (hQ : 2 ≤ Q) (hT : 1 ≤ T) :
    ell Q T = Q ^ T - ∑ k ∈ range Q, (T - 1).choose k * Q ^ k * (Q - k) :=
  Nat.eq_sub_of_add_eq (ell_add_closedSum Q T hQ hT)

end PanelMNL.RankBound

#print axioms PanelMNL.RankBound.ell_recursion
#print axioms PanelMNL.RankBound.ell_add_closedSum
#print axioms PanelMNL.RankBound.ell_closed_form
