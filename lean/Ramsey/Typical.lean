import Ramsey.Tests
import Ramsey.Moment

/-! Summing the covariance of one typical row using the overlap tail. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

def typicalCost (A : ℝ) (r : ℕ) : ℝ :=
  (2^(r-1) + 1) + 4^(r-1) * (1 + 2^(r+4)*A + 4^r)

theorem typicalCost_pos {A : ℝ} (ha : 0 < A) (r : ℕ) : 0 < typicalCost A r := by
  unfold typicalCost
  positivity

private theorem typical_le_two {T y : ℝ} (ht : 1 ≤ T) (hy : |y-1| ≤ 1/T) : y ≤ 2 := by
  have h : 1/T ≤ 1 := (div_le_one (zero_lt_one.trans_le ht)).mpr ht
  linarith only [(abs_le.mp hy).2, h]

private theorem typical_cell {T Q t w u v x : ℝ} (r : ℕ)
    (ht : 1 ≤ T) (hq : T ≤ Q) (ht0 : 0 ≤ t) (ht1 : t ≤ w)
    (hu : 0 ≤ u) (h1 : |u-1| ≤ 1/T) (hv : 0 ≤ v ∧ |v-1| ≤ 1/T) (hx : 0 ≤ x) :
    covTerm Q t r u v x ≤
      (2^(r-1) + 1)*(1/T)^r + 4^(r-1)*w^r*(x^r + 4^r*(1/T)^r) := by
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hQ : 0 < Q := hT.trans_le hq
  have hw0 : 0 ≤ w := ht0.trans ht1
  have hg : |(1-u)*(1-v)| ≤ 1/T := by
    rw [abs_mul, abs_sub_comm 1 u, abs_sub_comm 1 v]
    have h2 := hv.2.trans ((div_le_one hT).mpr ht)
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (mul_one _).le
  have hc : |u*v/Q| ≤ 4*(1/T) := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hu hv.1) hQ.le), mul_one_div]
    refine div_le_div₀ (by norm_num) ?_ hT hq
    have h := mul_le_mul (typical_le_two ht h1) (typical_le_two ht hv.2) hv.1 (by norm_num)
    exact h.trans (by norm_num)
  have hcp := pow_le_pow_left₀ (abs_nonneg _) hc r
  rw [mul_pow] at hcp
  have h := covariance_power_bound ((1-u)*(1-v)) t x (u*v/Q) r
  rw [abs_of_nonneg ht0, abs_of_nonneg hx] at h
  refine ((le_abs_self _).trans h).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hg r) (by positivity)
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht1 r) (by positivity))
      (add_le_add le_rfl hcp) (by positivity) (by positivity)

theorem typical_row {V : Type} [Fintype V] (x v : V → ℝ) (W : Finset V)
    {A T Q t w u : ℝ} {r : ℕ} (ha : 0 < A) (ht : 1 ≤ T) (hq : T ≤ Q)
    (hw : 1 ≤ w) (ht0 : 0 ≤ t) (ht1 : t ≤ w) (hr : 2 ≤ r)
    (hm : (Fintype.card V : ℝ) ≤ T^r) (hu : 0 ≤ u) (h1 : |u-1| ≤ 1/T)
    (hv : ∀ z ∈ W, 0 ≤ v z ∧ |v z-1| ≤ 1/T)
    (hx : ∀ z, 0 ≤ x z ∧ x z ≤ u) (htail : Tail x A u (1/T^20)) :
    (∑ z ∈ W, covTerm Q t r u (v z) (x z)) ≤ typicalCost A r * w^r := by
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hu2 := typical_le_two ht h1
  have hmass : (Fintype.card V : ℝ)*(1/T)^r ≤ 1 := by
    rw [div_pow, one_pow, mul_one_div]
    exact (div_le_one (by positivity)).mpr hm
  have hW : (W.card : ℝ)*(1/T)^r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ W)) (by positivity)).trans hmass
  have hmoment : (∑ z ∈ W, x z ^ r) ≤ 1 + 2^(r+4)*A := by
    have hb : 1/T^20 ≤ 1/T := one_div_le_one_div_of_le hT (le_self_pow₀ ht (by decide))
    have h := tail_moment x (b := 1/T) ha (by positivity) hr
      (fun z => ⟨(hx z).1, (hx z).2.trans hu2⟩) (fun y hy _ =>
        (htail y (hb.trans hy)).trans (by linarith only [mul_le_mul_of_nonneg_left hu2 ha.le]))
    refine le_trans ?_ (h.trans (add_le_add hmass le_rfl))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ W) fun z _ _ => pow_nonneg (hx z).1 _
  calc
    _ ≤ ∑ z ∈ W, (((2:ℝ)^(r-1) + 1)*(1/T)^r + 4^(r-1)*w^r*((x z)^r + 4^r*(1/T)^r)) :=
      sum_le_sum fun z hz => typical_cell r ht hq ht0 ht1 hu h1 (hv z hz) (hx z).1
    _ = (2^(r-1) + 1)*(W.card*(1/T)^r) +
        4^(r-1)*w^r*((∑ z ∈ W, x z ^ r) + 4^r*(W.card*(1/T)^r)) := by
      rw [sum_add_distrib, sum_const, ← mul_sum, sum_add_distrib, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    _ ≤ (2^(r-1) + 1)*w^r + 4^(r-1)*w^r*(1 + 2^(r+4)*A + 4^r*1) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hW.trans (one_le_pow₀ hw)) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hmoment ?_) (by positivity))
      exact mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by unfold typicalCost; ring

end Ramsey
