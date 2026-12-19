import Ramsey.Binary

/-! Orthogonality of the binary characters and the spectrum on nonzero vectors. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Binary

variable {r : ℕ}

private theorem bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem nondegenerate (x : Space r) (hx : x ≠ 0) :
    ∃ y, form x y = 1 := by
  by_contra! h
  apply hx
  ext i
  · have hi := h (0, Pi.single i 1)
    simp [form, Pi.single_apply, mul_ite] at hi
    exact (bit _).resolve_right hi
  · have hi := h (Pi.single i 1, 0)
    simp [form, Pi.single_apply, mul_ite] at hi
    exact (bit _).resolve_right hi

private theorem form_sub (x y z : Space r) : form x (y-z) = form x y - form x z := by
  simp only [form, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private def sign (a : ZMod 2) : ℝ := if a = 1 then -1 else 1

private theorem sign_zero (x : Space r) : sign (form x 0) = 1 := by simp [sign, form]

private theorem sign_sub (a b : ZMod 2) : sign (a-b) = sign a * sign b := by
  have h0 : sign 0 = 1 := by simp [sign]
  have h1 : sign 1 = -1 := by simp [sign]
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;>
    simp only [show (0 : ZMod 2) - 1 = 1 by decide, sub_self, sub_zero, h0, h1] <;> norm_num

private theorem sign_sum (x : Space r) (hx : x ≠ 0) :
    (∑ z : Space r, sign (form x z)) = 0 := by
  obtain ⟨y, hy⟩ := nondegenerate x hx
  have h := (Equiv.subRight y).sum_comp (fun z => sign (form x z))
  change (∑ z, sign (form x (z-y))) = ∑ z, sign (form x z) at h
  simp_rw [form_sub, sign_sub, hy, ← sum_mul] at h
  rw [show sign 1 = -1 by simp [sign]] at h
  linarith

private theorem space_size (r : ℕ) : (Fintype.card (Space r) : ℝ) = 2^(2*r) := by
  simp [Space, Vec, ZMod.card, two_mul, pow_add]

private theorem orthogonal (x y : Point r) :
    (∑ z : Space r, sign (form x.val z) * sign (form y.val z)) =
      if x = y then (2:ℝ)^(2*r) else 0 := by
  have h (z : Space r) : form x.val z - form y.val z = form (x.val - y.val) z := by
    rw [form_comm _ z, form_comm y.val z, ← form_sub, form_comm]
  simp_rw [← sign_sub, h]
  by_cases hxy : x = y
  · subst y
    simp [form, sign, two_mul, pow_add]
  rw [ite_eq_right hxy]
  exact sign_sum _ (sub_ne_zero.mpr fun e => hxy (Subtype.ext e))

private theorem sum_points (f : Space r → ℝ) :
    (∑ y : Point r, f y.val) + f 0 = ∑ y, f y := by
  have h : ∀ y : Space r, y ∈ univ.erase (0 : Space r) ↔ y ≠ 0 := by simp
  rw [← sum_subtype _ h f]
  exact sum_erase_add _ _ (mem_univ _)

private theorem sign_action (f : Point r → ℝ) (x : Point r) :
    (∑ y : Point r, sign (form y.val x.val) * f y) =
      (∑ y, f y) - 2 * action (graph r) f x := by
  rw [action, nbr, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [form_comm]
  by_cases h : form x.val y.val = 1
  · simp [sign, graph, h]
    ring
  · simp [sign, graph, h]

theorem degree (r : ℕ) (hr : 1 ≤ r) : regular (graph r) (2^(2*r-1)) := by
  intro x
  have hp := sum_points (r := r) (fun _ => (1:ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, space_size] at hp
  have hh := sum_points (r := r) (fun y => sign (form x.val y))
  rw [sign_sum _ x.property, sign_zero] at hh
  have ha := sign_action (fun _ => 1) x
  simp only [form_comm _ x.val, mul_one, action, sum_const, card_univ, nsmul_eq_mul] at ha
  have hpow : (2:ℝ)^(2*r) = 2^(2*r-1) * 2 := by
    conv_lhs => rw [show 2*r = 2*r-1+1 by omega, pow_succ]
  apply Nat.cast_injective (R := ℝ)
  push_cast
  linarith

private theorem energy (f : Point r → ℝ) :
    (∑ z : Space r, (∑ x : Point r, sign (form x.val z) * f x)^2) =
      (2:ℝ)^(2*r) * ∑ x, (f x)^2 := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ y : Point r, (if x = y then (2:ℝ)^(2*r) else 0) * (f x * f y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← orthogonal x y, sum_mul]
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by simp only [ite_mul, zero_mul, Fintype.sum_ite_eq]

theorem spectrum (r : ℕ) (hr : 1 ≤ r) : spectral (graph r) ((2:ℝ)^(r-1)) := by
  intro f hf
  have h := energy f
  rw [← sum_points] at h
  simp only [sign_action, sign_zero, one_mul, hf, zero_sub, neg_sq, mul_pow, ← mul_sum,
    show (0:ℝ)^2 = 0 by norm_num, add_zero] at h
  have hpow : (2:ℝ)^(2*r) = 4 * (2^(r-1))^2 := by
    rw [← pow_mul, show 2*r = (r-1)*2+2 by omega, pow_add]
    ring
  rw [hpow] at h
  linarith

end Ramsey.Binary
