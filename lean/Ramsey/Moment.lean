import Ramsey.Basic

/-! Dyadic control of higher moments from a bound on the upper tail. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V]

private theorem high_squares (x : V → ℝ) {a b : ℝ} (ha : 0 < a)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (ht : ∀ w : ℝ, b ≤ w → w ≤ 2 → ((univ.filter fun i => w ≤ x i).card : ℝ)*w ≤ 4*a)
    (S : Finset V) :
    ∀ u : ℝ, 0 ≤ u → (∀ i ∈ S, b ≤ x i ∧ x i ≤ u) → (∑ i ∈ S, x i ^ 2) ≤ 16*a*u := by
  refine S.strongInductionOn ?_
  intro A ih u hu hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    positivity
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image x hne
  have hhalf : 0 ≤ x i / 2 := div_nonneg (hx i).1 (by norm_num)
  let w := max b (x i / 2)
  have hwi : w ≤ x i := max_le (hA i hi).1 (half_le_self (hx i).1)
  have hw := ht w (le_max_left _ _) (hwi.trans (hx i).2)
  have htail : ((A.filter fun j => w ≤ x j).card : ℝ) * (x i / 2) ≤ 4*a := by
    refine le_trans ?_ hw
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card fun j hj =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)) (le_max_right _ _)
      hhalf (Nat.cast_nonneg _)
  have hlarge : (∑ j ∈ A with w ≤ x j, x j ^ 2) ≤ 8*a*x i := by
    have h := sum_le_card_nsmul (A.filter fun j => w ≤ x j) (fun j => x j ^ 2) (x i ^ 2)
      fun j hj => pow_le_pow_left₀ (hx j).1 (hmax j (mem_filter.mp hj).1) _
    rw [nsmul_eq_mul] at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_right htail (hx i).1])
  have hsub : (A.filter fun j => ¬ w ≤ x j) ⊂ A :=
    filter_ssubset.mpr ⟨i, hi, not_not.mpr hwi⟩
  have hsmall : (∑ j ∈ A with ¬ w ≤ x j, x j ^ 2) ≤ 16*a*(x i / 2) := by
    refine ih _ hsub _ hhalf ?_
    intro j hj
    obtain ⟨hjA, hjw⟩ := mem_filter.mp hj
    have hb := (hA j hjA).1
    exact ⟨hb, ((lt_max_iff.mp (lt_of_not_ge hjw)).resolve_left (not_lt.mpr hb)).le⟩
  rw [← sum_filter_add_sum_filter_not A (fun j => w ≤ x j)]
  refine (add_le_add hlarge hsmall).trans ?_
  rw [show 8*a*x i + 16*a*(x i / 2) = 16*a*x i by ring]
  exact mul_le_mul_of_nonneg_left (hA i hi).2 (by positivity)

theorem tail_moment (x : V → ℝ) {a b : ℝ} {r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hr : 2 ≤ r) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (ht : ∀ w : ℝ, b ≤ w → w ≤ 2 → ((univ.filter fun i => w ≤ x i).card : ℝ)*w ≤ 4*a) :
    (∑ i, x i ^ r) ≤ (Fintype.card V : ℝ)*b^r + 2^(r+4)*a := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => b ≤ x i), add_comm]
  refine add_le_add ?_ ?_
  · have h := sum_le_card_nsmul (univ.filter fun i => ¬ b ≤ x i) (fun i => x i ^ r) (b^r)
      fun i hi => pow_le_pow_left₀ (hx i).1 (le_of_not_ge (mem_filter.mp hi).2) _
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity))
  · let S := univ.filter fun i => b ≤ x i
    have h := high_squares x ha hx ht S 2 (by norm_num)
      (fun i hi => ⟨(mem_filter.mp hi).2, (hx i).2⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    calc
      _ ≤ ∑ i ∈ S, x i ^ 2 * 2^k := by
        refine sum_le_sum fun i _ => ?_
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i).1 (hx i).2 _) (sq_nonneg _)
      _ ≤ 16*a*2 * 2^k := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ 2^(2+k+4) * a := by
        rw [pow_add, pow_add]
        linarith only [show 0 ≤ a * 2^k by positivity]

end Ramsey
