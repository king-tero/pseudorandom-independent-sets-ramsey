import Ramsey.Setup

/-! Absorbing the cost of records and summing the final counting estimate. -/

open Real
namespace Ramsey

theorem absorb {m u f : ℕ} {H R B K C Z : ℝ}
    (hh : 0 < H) (hr : 0 < R) (hb : 0 < B) (hk : 0 < K)
    (hc : 1 ≤ C) (hz : 0 ≤ Z) (hf : (f : ℝ) ≤ B * H)
    (hm : (B+K+1) * H ≤ (m : ℝ)) (hu : 0 < u) (hU : (u : ℝ) ≤ C*R)
    (hZ : Z ≤ exp (K*H*(margin R u+1)) * R^f) :
    Z*(u : ℝ)^(m-f) ≤ exp (K*H) * (C*R)^m := by
  have hfm : f ≤ m := by
    have hB : B ≤ B+K+1 := by linarith
    have hscale := mul_le_mul hB (le_refl H) hh.le (hb.le.trans hB)
    exact_mod_cast hf.trans (hscale.trans hm)
  have hgap : K*H ≤ ((m-f : ℕ) : ℝ) := by
    rw [Nat.cast_sub hfm]
    nlinarith
  have hR : R ≤ C*R := le_mul_of_one_le_left hr.le hc
  have hu' : exp (margin R u) * u ≤ C*R := by
    unfold margin
    rcases le_total (log (R/u)) 0 with h | h
    · rw [max_eq_left h, exp_zero, one_mul]
      exact hU
    · rw [max_eq_right h, exp_log (by positivity), div_mul_cancel₀ _ (by positivity)]
      exact hR
  have hcost : K*H*(margin R u+1) ≤ K*H + ((m-f : ℕ) : ℝ) * margin R u := by
    rw [mul_add, mul_one, add_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hgap (le_max_left _ _)) _
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos (margin R u)) (m-f))
  calc
    _ = Z * (exp (margin R u) * u)^(m-f) := by rw [mul_pow]; ring
    _ ≤ Z * (C*R)^(m-f) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' _) hz
    _ ≤ exp (K*H + ((m-f : ℕ) : ℝ) * margin R u) * (C*R)^f * (C*R)^(m-f) :=
      mul_le_mul_of_nonneg_right
        (hZ.trans (mul_le_mul (exp_le_exp.mpr hcost) (pow_le_pow_left₀ hr.le hR f)
          (by positivity) (by positivity))) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hfm, exp_add, exp_nat_mul]
      ring

theorem final_count {m M : ℕ} {H K C R I : ℝ}
    (hm : 0 < m) (hc : 1 ≤ C) (hr : 0 < R)
    (hl : log (M+1 : ℝ) + K*H ≤ m)
    (hi : (m.factorial : ℝ)*I ≤ (M+1 : ℝ) * (2 : ℝ)^m * exp (K*H) * (C*R)^m) :
    I ≤ (2 * exp 1 ^ 2 * C * R / m)^m := by
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have he : exp (m : ℝ) = exp 1 ^ m := by simp
  have hlogs := exp_le_exp.mpr hl
  rw [exp_add, exp_log (by positivity), he] at hlogs
  have hbound := pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  rw [he, div_le_iff₀ hfac] at hbound
  apply le_of_mul_le_mul_left _ hfac
  refine hi.trans ?_
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ((M+1 : ℝ) * exp (K*H) * (m : ℝ)^m) * (2^m * (C*R)^m) := by ring
    _ ≤ (exp 1 ^ m * (exp 1 ^ m * m.factorial)) * (2^m * (C*R)^m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hlogs hbound (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

end Ramsey
