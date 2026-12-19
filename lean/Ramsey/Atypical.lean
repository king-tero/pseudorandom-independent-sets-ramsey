import Ramsey.Tests

/-! Bounding a covariance row by the overlap tail at the atypical threshold. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

def atypicalCost (A : ℝ) (r : ℕ) : ℝ :=
  ((r : ℝ) + 1) * 3^(r-1) * (2*A + 2)

theorem atypicalCost_pos {A : ℝ} (ha : 0 < A) (r : ℕ) : 0 < atypicalCost A r := by
  unfold atypicalCost
  positivity

private theorem overlap_sum {V : Type} [Fintype V] (x : V → ℝ) (W : Finset V)
    {A S Q u L : ℝ} (ha : 0 < A) (hs : 0 < S) (hq : S ≤ Q)
    (hl : 1 ≤ L) (h1 : u ≤ L) (hx : ∀ z, x z ≤ u) (htail : Tail x A u (1/S)) :
    ∑ z ∈ W, (x z + 1/Q) ≤ (2*A+2)*L^2*(S + (W.card : ℝ)/S) := by
  have ht := htail (1/S) le_rfl
  rw [← mul_div_assoc, mul_one] at ht
  have hc : ((W.filter fun z => 1/S ≤ x z).card : ℝ) ≤ 2*A*L*S := by
    refine le_trans ?_ (((div_le_iff₀ hs).mp ht).trans ?_)
    · exact Nat.cast_le.mpr (card_le_card fun z hz =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)
    · gcongr
  have hq' : 1/Q ≤ 1/S := one_div_le_one_div_of_le hs hq
  have hl' : 1 ≤ L^2 := one_le_pow₀ hl
  calc
    _ ≤ ∑ z ∈ W, ((if 1/S ≤ x z then L else 0) + 2/S) := by
      refine sum_le_sum fun z _ => ?_
      rw [show 2/S = 1/S + 1/S by ring]
      split
      · linarith only [(hx z).trans h1, hq', show 0 < 1/S by positivity]
      · rename_i h
        linarith only [not_le.mp h, hq']
    _ = ((W.filter fun z => 1/S ≤ x z).card : ℝ) * L + W.card * (2/S) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (2*A+2)*L^2*S + (2*A+2)*L^2*((W.card : ℝ)/S) := by
      refine add_le_add ?_ ?_
      · refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L)).trans ?_
        linarith only [show 0 ≤ L^2*S by positivity]
      · rw [show (W.card : ℝ) * (2/S) = 2 * (W.card / S) by ring]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by linarith : 2 ≤ 2*A+2) (le_mul_of_one_le_right (by positivity) hl')
    _ = _ := by rw [mul_add]

private theorem cov_bound {Q t w u v x L : ℝ} {r : ℕ}
    (hq : 1 ≤ Q) (hw : 1 ≤ w) (ht0 : 0 ≤ t) (ht1 : t ≤ w) (hr : 2 ≤ r)
    (hl : 1 ≤ L) (hu : 0 ≤ u) (h1 : u ≤ L) (hv : 0 ≤ v ∧ v ≤ L)
    (hx : 0 ≤ x ∧ x ≤ u) :
    covTerm Q t r u v x ≤ ((r : ℝ)+1) * 3^(r-1) * w^r * L^(2*r) * (x + 1/Q) := by
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hx0,hx1⟩ := hx
  have hl' : 1 ≤ L^2 := one_le_pow₀ hl
  have hq' : 0 < Q := lt_of_lt_of_le zero_lt_one hq
  have hd : |t*(x-u*v/Q)| ≤ w*(x+L^2/Q) := by
    rw [abs_mul, abs_of_nonneg ht0]
    refine mul_le_mul ht1 ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg hx0, abs_of_nonneg (by positivity : 0 ≤ u*v/Q), sq]
    gcongr
  have hd' : |t*(x-u*v/Q)| ≤ w*L^2*(x+1/Q) := by
    refine hd.trans ?_
    rw [mul_assoc, mul_add (L^2), ← mul_div_assoc, mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hx0 hl') le_rfl)
      (by positivity)
  have hs : |(1-u)*(1-v)| + |t*(x-u*v/Q)| ≤ 3*w*L^2 := by
    have hbase : |(1-u)*(1-v)| ≤ L^2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    have hz : x + L^2/Q ≤ L^2 + L^2 :=
      add_le_add ((hx1.trans h1).trans (by nlinarith)) (div_le_self (sq_nonneg _) hq)
    linarith only [hbase, hd, mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ w),
      le_mul_of_one_le_left (sq_nonneg L) hw]
  unfold covTerm
  refine (le_abs_self _).trans ((covariance_linear_bound _ _ r).trans ?_)
  calc
    _ ≤ w*L^2*(x+1/Q)*((r:ℝ)+1)*(3*w*L^2)^(r-1) :=
      mul_le_mul (mul_le_mul hd' (by linarith) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hs _) (by positivity) (by positivity)
    _ = _ := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Nat.succ_sub_one, mul_pow, mul_pow, pow_mul, pow_succ w, pow_succ (L^2)]
      ring

theorem atypical_row {V : Type} [Fintype V] (x v : V → ℝ) (W : Finset V)
    {A T Q t w u L : ℝ} {r : ℕ}
    (ha : 0 < A) (ht : 1 ≤ T) (hq : T^20 ≤ Q) (hw : 1 ≤ w)
    (ht0 : 0 ≤ t) (ht1 : t ≤ w) (hr : 2 ≤ r) (hl : 1 ≤ L) (hu : 0 ≤ u) (h1 : u ≤ L)
    (hv : ∀ z ∈ W, 0 ≤ v z ∧ v z ≤ L) (hx : ∀ z, 0 ≤ x z ∧ x z ≤ u)
    (htail : Tail x A u (1/T^20)) :
    (∑ z ∈ W, covTerm Q t r u (v z) (x z)) ≤
      atypicalCost A r * w^r * L^(2*r+2) * (T^20 + (W.card:ℝ)/T^20) := by
  have ht' : 1 ≤ T^20 := one_le_pow₀ ht
  have h := overlap_sum x W ha (zero_lt_one.trans_le ht') hq hl h1 (fun z => (hx z).2) htail
  calc
    _ ≤ ∑ z ∈ W, ((r : ℝ)+1) * 3^(r-1) * w^r * L^(2*r) * (x z + 1/Q) :=
      sum_le_sum fun z hz => cov_bound (ht'.trans hq) hw ht0 ht1 hr hl hu h1 (hv z hz) (hx z)
    _ ≤ ((r : ℝ)+1) * 3^(r-1) * w^r * L^(2*r) *
        ((2*A+2)*L^2*(T^20 + (W.card : ℝ)/T^20)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [atypicalCost, pow_add]; ring

end Ramsey
