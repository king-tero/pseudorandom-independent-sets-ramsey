import Ramsey.ThinScale

/-! The exact relation between the degree and the order. -/

set_option autoImplicit false
set_option warningAsError true

namespace Ramsey.Thin

theorem ratio {b : ℕ} (hb : 1 ≤ b) : d b * q b = M b + 1 := by
  have hq : 2 ≤ q b := Nat.le_self_pow (by omega : b ≠ 0) 2
  have hr : b ≤ r b := Nat.le_mul_of_pos_right _ (by unfold h; positivity)
  unfold d q M Binary.M
  rw [← pow_add, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (Nat.one_le_pow (2*r b) 2 (by decide))]

end Ramsey.Thin
