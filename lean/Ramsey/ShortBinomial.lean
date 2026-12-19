import Ramsey.ShortModel

/-! The finite cost of passing from ordered samples to binomial coefficients. -/

set_option autoImplicit false
set_option warningAsError true
open Real

namespace Ramsey

private theorem single_factor {M x : ℝ} (hm : 0 < M) (hx : 0 ≤ x) (h : 2*x ≤ M) :
    M ≤ (M-x) * exp (2*x/M) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith : 0 ≤ M-x))
  field_simp
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr h)]

private theorem falling_bound {M n : ℕ} (hm : 0 < (M : ℝ)) (hn : 2*n ≤ M) :
    (M : ℝ)^n ≤ (M.descFactorial n : ℝ) * exp ((n : ℝ)*(n-1)/M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : 2*(n : ℝ) ≤ M := by exact_mod_cast (show 2*n ≤ M by omega)
    rw [pow_succ', Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : n ≤ M),
      Nat.cast_succ]
    refine (mul_le_mul (single_factor hm (Nat.cast_nonneg n) hx) (ih (by omega))
      (by positivity) (mul_nonneg (by linarith) (exp_pos _).le)).trans_eq ?_
    rw [show ((n : ℝ)+1)*(n+1-1)/M = 2*n/M + (n : ℝ)*(n-1)/M by ring, exp_add]
    ring

theorem short_binomial {M n : ℕ} {Q : ℝ} (hn : 2 ≤ n) (hnM : 2*n ≤ M) (hq : 0 < Q)
    (hM : 16*Q ≤ M) :
    (M : ℝ)^n * shortCost Q n ≤
      (n.factorial : ℝ) * (M.choose n : ℝ) * exp (-((n : ℝ)^2)/(32*Q)) := by
  have hm : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ (n : ℝ)*(n-1) := mul_nonneg (by positivity) (by linarith)
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, shortCost]
  refine (mul_le_mul_of_nonneg_right (falling_bound hm hnM) (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  refine (add_le_add_left (div_le_div_of_nonneg_left ha (by positivity) hM) _).trans ?_
  field_simp
  linarith only [hn']

end Ramsey
