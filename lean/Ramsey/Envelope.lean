import Ramsey.Coeff

/-! A weighted binomial bound for ordered independent sets. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset

namespace Ramsey

def envelope (M h q : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (m.choose j : ℝ) * h^(m-j) * (M-h)^j * q^(j.choose 2)

private def weighted (x y : ℝ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (m.choose j : ℝ) * x^(m-j) * y^j * w j

private theorem weighted_succ (x y : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    weighted x y w (m+1) =
      x * weighted x y w m + y * weighted x y (fun j => w (j+1)) m := by
  have hx : x * weighted x y w m =
      ∑ j ∈ range (m+2), (m.choose j : ℝ) * x^(m+1-j) * y^j * w j := by
    rw [weighted, sum_range_succ (n := m+1), Nat.choose_succ_self, Nat.cast_zero,
      zero_mul, zero_mul, zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show m+1-j = m-j+1 by omega, pow_succ]
    ring
  rw [hx]
  unfold weighted
  rw [sum_range_succ' (n := m+1), sum_range_succ' (n := m+1), add_right_comm, mul_sum,
    ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (by simp)
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ]
  ring

private theorem weighted_mono {M x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M)
    (m : ℕ) (w : ℕ → ℝ) (hw : ∀ j, w (j+1) ≤ w j) :
    weighted x (M-x) w m ≤ weighted y (M-y) w m := by
  induction m generalizing w with
  | zero => simp [weighted]
  | succ m ih =>
    have hs : weighted y (M-y) (fun j => w (j+1)) m ≤ weighted y (M-y) w m := by
      have hy₀ := hx.trans hxy
      have hy₁ := sub_nonneg.mpr hy
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (by positivity)
    rw [weighted_succ, weighted_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih w hw) hx)
      (mul_le_mul_of_nonneg_left (ih (fun j => w (j+1)) (fun j => hw (j+1)))
        (sub_nonneg.mpr (hxy.trans hy)))).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hs)]

theorem envelope_mono {M x y q p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (m : ℕ) :
    envelope M x q m ≤ envelope M y p m := by
  calc
    _ ≤ envelope M x p m := by
      have hmx := sub_nonneg.mpr (hxy.trans hy)
      exact sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqp (j.choose 2)) (by positivity)
    _ ≤ _ := weighted_mono hx hxy hy m (fun j => p^(j.choose 2))
      (fun j => pow_le_pow_of_le_one (hq.trans hqp) hp (Nat.choose_le_choose 2 (Nat.le_succ j)))

private theorem ordered_term (h l : ℕ) {j m : ℕ} (hj : j ≤ m) :
    m.factorial * (h.choose (m-j) * l.choose j) ≤ m.choose j * h^(m-j) * l^j := by
  calc
    _ = m.choose j * h.descFactorial (m-j) * l.descFactorial j := by
      rw [← Nat.choose_mul_factorial_mul_factorial hj,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..))
      (Nat.descFactorial_le_pow ..)

theorem envelope_bound {M h : ℕ} (hl : h ≤ M) {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    (m.factorial : ℝ) * coeff q h (M-h) m ≤ envelope M h q m := by
  unfold coeff envelope
  rw [mul_sum, ← Nat.cast_sub hl]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
  exact_mod_cast ordered_term h (M-h) (Nat.le_of_lt_succ (mem_range.mp hj))

end Ramsey
