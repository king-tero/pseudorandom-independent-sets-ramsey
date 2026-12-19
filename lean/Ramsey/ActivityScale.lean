import Ramsey.Colours

/-! Choice of activity and threshold in the occupancy bound. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Real

namespace Ramsey

theorem activity_scale {M : ℝ} (hm : exp 300 ≤ M) :
    ∃ l t : ℝ, 0 < l ∧ 0 ≤ t ∧ ∀ U I : ℝ, M / 2 ≤ U → 0 ≤ I →
      U * (activity l * t - (activity l)^2 * (4 * (8 * √M) * √(8 * √M))) ≤
        (t * exp (l*t) + 8 * √M) * I → √M * log M / 2048 ≤ I := by
  let D := 8 * √M
  let w := log D / 4
  let l := exp (-(3*w))
  let t := exp (3*w) * (w/2)
  have hM := (exp_pos 300).trans_le hm
  have hD : 0 < D := by unfold D; positivity
  have hlog : 300 ≤ log M := by simpa using log_le_log (exp_pos 300) hm
  have hw : log M / 8 ≤ w := by
    unfold w D
    rw [log_mul (by norm_num) (by positivity), log_sqrt hM.le]
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 8)]
  have hw32 : 32 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hexp : exp (4*w) = D := by
    rw [show 4*w = log D by unfold w; ring, exp_log hD]
  have hsqrt : √D = exp (2*w) := by
    have hs : exp (2*w)^2 = D := by
      rw [sq, ← exp_add, show 2*w+2*w = 4*w by ring, hexp]
    exact (congrArg Real.sqrt hs).symm.trans (sqrt_sq (exp_pos _).le)
  have hl : 0 < l := exp_pos _
  have hl1 : l ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ht : 0 ≤ t := by unfold t; positivity
  have hlt : l*t = w/2 := by
    unfold l t
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hcost : t * exp (l*t) ≤ D := by
    rw [hlt]
    calc
      _ ≤ (exp (3*w) * exp (w/2)) * exp (w/2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith only [add_one_le_exp (w/2)]) (exp_pos _).le) (exp_pos _).le
      _ = D := by
        rw [← exp_add, ← exp_add, show 3*w + w/2 + w/2 = 4*w by ring, hexp]
  have hmain : w/4 ≤ activity l * t := by
    have hlow : l/2 ≤ activity l := by
      rw [activity, le_div_iff₀ (by positivity)]
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right hlow ht, hlt]
  have hpenalty : (activity l)^2 * (4*D*√D) ≤ 4 := by
    have hhigh : activity l ≤ l := div_le_self hl.le (by linarith)
    have hact : 0 ≤ activity l := by unfold activity; positivity
    calc
      _ ≤ l^2 * (4*D*√D) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hact hhigh _) (by positivity)
      _ = 4 * (l*l * (D*√D)) := by ring
      _ = 4 := by
        rw [hsqrt, ← hexp]
        unfold l
        rw [← exp_add, ← exp_add, ← exp_add,
          show -(3*w) + -(3*w) + (4*w + 2*w) = 0 by ring, exp_zero, mul_one]
  have hgain : log M / 64 ≤ activity l * t - (activity l)^2 * (4*D*√D) := by
    linarith only [hmain, hpenalty, hw, hw32]
  refine ⟨l, t, hl, ht, ?_⟩
  intro U I hU hI h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * D)
  calc
    _ = M / 2 * (log M / 64) := by
      unfold D
      rw [show 2 * (8 * √M) * (√M * log M / 2048) = √M^2 / 2 * (log M / 64) by ring,
        sq_sqrt hM.le]
    _ ≤ U * (activity l * t - (activity l)^2 * (4*D*√D)) :=
      mul_le_mul hU hgain (by linarith) (by linarith)
    _ ≤ (t * exp (l*t) + D) * I := h
    _ ≤ 2*D*I := mul_le_mul_of_nonneg_right (by linarith only [hcost]) hI

end Ramsey
