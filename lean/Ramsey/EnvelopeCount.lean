import Ramsey.Setup

/-! A common exponential budget for records from large and small remainders. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Real

namespace Ramsey

def budget (K C B L P : ℝ) : ℝ :=
  K + 2 + L * (K+3) + B * (5*C + 1) + P * B

private theorem pow_scale {x y a b L H : ℝ} {l : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ exp (a*(b+1)) * y) (hl : (l:ℝ) ≤ L*H) :
    x^l ≤ exp (L*a*H*(b+1)) * y^l := by
  refine (pow_le_pow_left₀ hx h l).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (pow_nonneg hy _)
  calc
    _ ≤ L*H*(a*(b+1)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

theorem large_record {H R K C B L P : ℝ} {l u f : ℕ}
    (hh : 1 ≤ H) (hr : 0 < R) (hu : 0 < u) (hk : 0 < K) (hc : 0 < C) (hb : 0 < B)
    (_hL : 0 < L) (hp : 0 < P) (hl : (l:ℝ) ≤ L*H) (hf : (f:ℝ) ≤ B*H) :
    exp (K*H*(margin R u + 1)) *
      (2 * (R * exp (K * (margin R u + 1)) / ((9:ℝ)/10 * u))^l *
        (4*C*R^2 / ((9:ℝ)/10 * u))^f) ≤
      exp (budget K C B L P*H*(margin R u+1)) * R^f := by
  let b := margin R u
  have hb0 : 0 ≤ b := le_max_left _ _
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hh
  have hratio : R / u ≤ exp b := (log_le_iff_le_exp (by positivity)).mp (le_max_right _ _)
  have htwo : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hs : R * exp (K*(b+1)) / ((9:ℝ)/10 * u) ≤ exp ((K+3)*(b+1)) * 1 := by
    calc
      _ = 10/9 * (R / u) * exp (K*(b+1)) := by ring
      _ ≤ exp 1 * exp b * exp (K*(b+1)) := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [htwo]) hratio (by positivity) (by positivity)) (by positivity)
      _ ≤ _ := by rw [← exp_add, ← exp_add, mul_one, exp_le_exp]; linarith
  have ht : 4*C*R^2 / ((9:ℝ)/10 * u) ≤ exp ((5*C+1)*(b+1)) * R := by
    calc
      _ = 40/9 * C * (R / u) * R := by ring
      _ ≤ exp (5*C) * exp b * R := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [add_one_le_exp (5*C)]) hratio (by positivity) (by positivity)) hr.le
      _ ≤ _ := by
        rw [← exp_add]
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) hr.le
  have hs' := pow_scale (by positivity) zero_le_one (by positivity) hb0 hs hl
  rw [one_pow, mul_one] at hs'
  have ht' := pow_scale (by positivity) hr.le (by positivity) hb0 ht hf
  calc
    _ ≤ exp (K*H*(b+1)) * (exp 1 * exp (L*(K+3)*H*(b+1)) *
          (exp (B*(5*C+1)*H*(b+1)) * R^f)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul htwo hs' (by positivity) (by positivity)) ht'
          (by positivity) (by positivity)) (by positivity)
    _ = exp (K*H*(b+1) + 1 + L*(K+3)*H*(b+1) + B*(5*C+1)*H*(b+1)) * R^f := by
      simp only [exp_add]
      ring
    _ ≤ exp (budget K C B L P*H*(b+1)) * R^f := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [exp_le_exp, budget]
      linarith only [hh, mul_nonneg hH.le hb0, show 0 ≤ P*B*H*(b+1) by positivity]

theorem small_record {H R K C B L P M : ℝ} {u f : ℕ}
    (hh : 1 ≤ H) (hr : 1 ≤ R) (_hu : 0 < u) (hk : 0 < K) (hc : 0 < C) (hb : 0 < B)
    (hL : 0 < L) (hp : 0 < P) (hf : (f:ℝ) ≤ B*H) (hm : 0 < M) (hM : log M ≤ P * margin R u) :
    M^f ≤ exp (budget K C B L P*H*(margin R u+1)) * R^f := by
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hh
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hmargin : 0 ≤ margin R u := le_max_left _ _
  have h : M ≤ exp (P*(margin R u+1)) * R :=
    ((log_le_iff_le_exp hm).mp (hM.trans (by linarith))).trans
      (le_mul_of_one_le_right (exp_pos _).le hr)
  refine (pow_scale hm.le hR.le hp.le hmargin h hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  have hcost : B * P ≤ budget K C B L P := by
    rw [mul_comm B, budget]
    exact le_add_of_nonneg_left (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hH.le) (by positivity)

end Ramsey
