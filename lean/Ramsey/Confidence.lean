import Ramsey.Parameters

/-! Scalar estimates converting a Chebyshev bound to the required confidence. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Real

namespace Ramsey

private theorem confidence_scale {Q D b u z : ℝ} (hq : 0 < Q) (hd : 0 < D)
    (hu : Q*D ≤ u * exp b) (hz : 9/10 * u ≤ z) :
    D^2 ≤ 25 * (z/(4*Q))^2 * exp (2*b) := by
  have hu' : 0 < u := pos_of_mul_pos_left ((mul_pos hq hd).trans_le hu) (exp_pos b).le
  have h : D ≤ 5 * (z/(4*Q)) * exp b := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4*Q)]
    linarith only [hu, mul_le_mul_of_nonneg_right hz (exp_pos b).le, mul_pos hu' (exp_pos b)]
  refine (pow_le_pow_left₀ hd.le h 2).trans_eq ?_
  rw [two_mul b, exp_add]
  ring

private theorem confidence_exponent {K E b h : ℝ} {r : ℕ}
    (he : 0 < E) (hb : 0 ≤ b) (hh : 1 ≤ h) (hr : 0 < (r:ℝ))
    (hk : r*(r+2+200*E) ≤ K) :
    200*E + (r:ℝ)*h + 2*b ≤ h*(K*(b+1))/r := by
  have h₁ : (r:ℝ)*h + 2 + 200*E ≤ h*(r+2+200*E) := by
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2+200*E)]
  calc
    _ ≤ ((r:ℝ)*h+2+200*E)*(b+1) := by
      linarith only [show 0 ≤ (r:ℝ)*h*b by positivity, mul_nonneg he.le hb]
    _ ≤ h*(r+2+200*E)*(b+1) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ hr]
      calc
        _ = h * ((r*(r+2+200*E))*(b+1)) := by ring
        _ ≤ _ := by gcongr

private theorem confidence_tail {D T A y : ℝ} {r : ℕ} (ht : 2 ≤ T)
    (hr : 4 ≤ r) (hA : 0 ≤ A) (ha : A ≤ r * log T)
    (hy : y ≤ 2 * D^2 * exp (-A)) :
    y + D^2 / T^10 ≤ 3*D^2 * exp (-3*(A/r)) := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith only [hr']
  have hq : 0 ≤ A/r := by positivity
  have hq' : A/r ≤ log T := (div_le_iff₀ hr0).mpr (by rwa [mul_comm (log T)])
  have he : exp (-A) ≤ exp (-3*(A/r)) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hr' hq, div_mul_cancel₀ A hr0.ne', hq]
  have ht' : 0 < T := by linarith only [ht]
  have ht10 : T^10 = exp (10 * log T) := by
    simpa only [Nat.cast_ofNat, exp_log ht'] using (exp_nat_mul (log T) 10).symm
  have hD : D^2 / T^10 ≤ D^2 * exp (-3*(A/r)) := by
    rw [ht10, div_eq_mul_inv, ← exp_neg]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hq', hq])) (sq_nonneg _)
  linarith only [hy, hD, mul_le_mul_of_nonneg_left he (sq_nonneg D)]

theorem confidence {Q C D T Z E ε τ K P b u z y p : ℝ} {r i : ℕ}
    (c : Controls C E Z ε τ K P r) (hq : 0 < Q) (hd : 0 < D) (ht : 2 ≤ T)
    (hb : 0 ≤ b) (hu : Q*D ≤ u * exp b) (hz : 9/10 * u ≤ z) (hy : 0 ≤ y) (hp : 0 ≤ p)
    (ha : (2:ℝ)^i * (K*(b+1)) ≤ r * log T)
    (hy' : y ≤ 2 * D^2 * exp (-((2:ℝ)^i * (K*(b+1)))))
    (hc : p * (z/(4*Q))^2 ≤ E * ((2:ℝ)^i)^r * (y + D^2 / T^10)) :
    p ≤ exp (-2 * ((2:ℝ)^i * (K*(b+1)) / r)) := by
  let h := (2:ℝ)^i
  let q := h * (K*(b+1)) / r
  have he := c.err
  have hh : 1 ≤ h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hk : 0 < K := by linarith only [c.k]
  have ht0 : 0 < T := by linarith only [ht]
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (by have := c.r4; omega : 0 < r)
  have hq' : 200*E + (r:ℝ)*h + 2*b ≤ q := confidence_exponent he hb hh hr0 c.k1
  have htail := confidence_tail ht c.r4 (by positivity) ha hy'
  have hh' : h ≤ exp h := by linarith only [add_one_le_exp h]
  have hcov : p * (z/(4*Q))^2 ≤ E * (exp h)^r * (3*D^2 * exp (-3*q)) := by
    refine hc.trans (mul_le_mul ?_ htail (by positivity) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh' _) he.le
  have hE : 75*E ≤ exp (200*E) := by linarith only [he, add_one_le_exp (200*E)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < D^2)
  calc
    _ ≤ p * (25 * (z/(4*Q))^2 * exp (2*b)) :=
      mul_le_mul_of_nonneg_left (confidence_scale hq hd hu hz) hp
    _ = 25 * (p * (z/(4*Q))^2) * exp (2*b) := by ring
    _ ≤ 25 * (E * (exp h)^r * (3*D^2 * exp (-3*q))) * exp (2*b) := by gcongr
    _ = 75*E * (exp h)^r * exp (2*b) * exp (-3*q) * D^2 := by ring
    _ ≤ exp (200*E) * (exp h)^r * exp (2*b) * exp (-3*q) * D^2 := by gcongr
    _ ≤ exp (-2*q) * D^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith only [hq']

end Ramsey
