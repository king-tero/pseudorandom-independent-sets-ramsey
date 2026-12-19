import Ramsey.ShortModel

/-! One step of the moving floor and the weighted extension estimate. -/

open Real
namespace Ramsey

theorem floor_step {M Q : ℝ} (hq : 0 < Q) (n k : ℕ) :
    shortFloor M Q n k = shortFloor M Q n (k+1) * exp (-1/(2*Q)) := by
  unfold shortFloor
  rw [mul_assoc, ← exp_add, Nat.cast_add, Nat.cast_one]
  congr 2
  field_simp
  ring

theorem short_step {Q W e : ℝ} {k : ℕ} (hq : 0 < Q) (hw : 0 < W) (he : 0 ≤ e)
    (he' : e * (2*exp ((k : ℝ)/(4*Q))) ≤ W) :
    (W-e) * ((W * exp (-1/(2*Q)))^k * shortCost Q k) + e * (W^k * shortCost Q k) ≤
      W^(k+1) * shortCost Q (k+1) := by
  let x := exp ((k : ℝ)/(4*Q))
  have hx : 1 ≤ x := one_le_exp_iff.mpr (by positivity)
  have hstep : W - e + e*x^2 ≤ W*x := by
    have h : e * (1+x) ≤ W :=
      (mul_le_mul_of_nonneg_left (show 1+x ≤ 2*x by linarith) he).trans he'
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)]
  have hcancel : exp (-1/(2*Q))^k * x^2 = 1 := by
    unfold x
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_eq_one_iff]
    push_cast
    field_simp
    ring
  have hcost : shortCost Q (k+1) * x = shortCost Q k := by
    unfold shortCost x
    rw [← exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (show 0 < x^2 by unfold x; positivity)
  calc
    _ = ((W-e) * (exp (-1/(2*Q))^k * x^2) + e*x^2) * (W^k * shortCost Q k) := by
      rw [mul_pow W]
      ring
    _ = (W-e + e*x^2) * (W^k * shortCost Q k) := by rw [hcancel, mul_one]
    _ ≤ W*x * (W^k * shortCost Q k) :=
      mul_le_mul_of_nonneg_right hstep (by unfold shortCost; positivity)
    _ = _ := by rw [← hcost, pow_succ]; ring

end Ramsey
