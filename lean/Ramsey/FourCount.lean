import Ramsey.Affine
import Mathlib.FieldTheory.Finite.Basic
import Ramsey.MainCount

/-! Specialization of the single-logarithm bound to the affine graph. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey



theorem affine_count :
    ∃ A C P : ℝ, 0 < A ∧ 1 ≤ C ∧ 3 ≤ P ∧
    ∀ p : ℕ, ∀ [Fact p.Prime] {n : ℕ}, P ≤ (p:ℝ) → A*p*log p ≤ (n:ℝ) →
      (iSets (affine (ZMod p)) n : ℝ) ≤ (C * (p * √(p:ℝ)) / n)^n := by
  obtain ⟨A,P,ha,hp,h⟩ := counting (B := 2) (η := 1/2) (C := 4) (a := 2)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  refine ⟨A,2 * exp 1 ^ 2 * (1+2*√4),P,ha,?_,hp,?_⟩
  · have h1 : 1 ≤ exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp (by norm_num))
    nlinarith [Real.sqrt_nonneg 4, mul_nonneg (sq_nonneg (exp 1)) (Real.sqrt_nonneg 4)]
  intro p inst n hpP hn
  have hp0 : 0 < (p:ℝ) := by linarith

  have hM : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p:ℝ)^2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hd : (Fintype.card (ZMod p × ZMod p) : ℝ) / p = (p:ℝ) := by
    rw [hM, sq, mul_div_cancel_right₀ _ hp0.ne']
  have hv := affine_variance (ZMod p)
  rw [ZMod.card] at hv
  refine h (affine (ZMod p)) hpP ?_ ?_ ?_ hv ?_ hn
  · rw [hM, Real.rpow_ofNat]
  · rw [hd, ← Real.sqrt_eq_rpow, max_self]
  · rw [hd, Real.sqrt_le_left hp0.le]
    nlinarith
  · intro T ht
    have he : √(p:ℝ) * (p:ℝ)^(-(1/2:ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hp0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hp0 _).ne']
    rw [he]
    exact_mod_cast four_common (affine_free (ZMod p)) T ht

end Ramsey

