import Ramsey.DenseRows
import Ramsey.BlockSpectrum

/-! The norm of the symplectic graph with all nonzero pairings as edges. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey.Dense

open Symplectic

variable {K : Type} [Field K] {r : ℕ}

private theorem aligned_scalar {x y : Point K r} (h : aligned x y) :
    ∃ a : K, a ≠ 0 ∧ y.val = a • x.val := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_, ha⟩
  rintro rfl
  exact y.property (ha.trans (zero_smul _ _))

private theorem aligned_symm {x y : Point K r} (h : aligned x y) : aligned y x := by
  obtain ⟨a, hne, ha⟩ := aligned_scalar h
  exact ⟨a⁻¹, by rw [ha, inv_smul_smul₀ hne]⟩

variable [Fintype K]

private theorem aligned_count (x : Point K r) :
    (univ.filter (aligned x)).card ≤ Fintype.card K - 1 := by
  let A := univ.filter (aligned x)
  let scalars := univ.erase (0 : K)
  have hs : A.image Subtype.val ⊆ scalars.image (fun a => a • x.val) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨a, hne, ha⟩ := aligned_scalar (mem_filter.mp hy).2
    exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hne, mem_univ _⟩, ha.symm⟩
  calc
    A.card = (A.image Subtype.val).card := (card_image_of_injective A Subtype.val_injective).symm
    _ ≤ scalars.card := (card_le_card hs).trans card_image_le
    _ = _ := by simp [scalars]

private theorem aligned_energy (f : Point K r → ℝ) :
    (∑ x, f x * ∑ y, if aligned x y then f y else 0) ≤
      ((Fintype.card K - 1 : ℕ) : ℝ) * ∑ x, (f x)^2 := by
  let g (x y : Point K r) := if aligned x y then (f x)^2 else 0
  have hrow : (∑ x, ∑ y, g x y) ≤ ((Fintype.card K - 1 : ℕ) : ℝ) * ∑ x, (f x)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (aligned_count x)) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ ∑ x, ∑ y, (g x y + g y x) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases h : aligned x y
      · simp only [g, h, aligned_symm h, ↓reduceIte]
        nlinarith [sq_nonneg (f x - f y)]
      · simp [g, h, mt aligned_symm h]
    _ = 2 * ∑ x, ∑ y, g x y := by
      simp only [sum_add_distrib, two_mul]
      rw [sum_comm (f := fun x y => g y x)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hrow (by norm_num)

theorem spectrum_density {K : Type} [Field K] [Fintype K] {r : ℕ} (hr : 1 ≤ r) :
    spectral (graph K r) (p (Fintype.card K) * (Fintype.card K : ℝ)^r) := by
  have hp := (rows (K := K) hr).2
  let s := Fintype.card K
  let c := (s-1)^2 * s^(2*r-2)
  let t := (s-1) * s^(2*r-2)
  have hs : 1 ≤ s := Fintype.card_pos
  have hdensity : p s * (s : ℝ)^r = ((s-1 : ℕ) : ℝ) * (s : ℝ)^(r-1) := by
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    conv_lhs => rw [show r = r-1+1 by omega, pow_succ]
    rw [p, Nat.cast_sub hs, Nat.cast_one]
    field_simp
  rw [hdensity]
  have hd : d s r = c + t := by
    unfold d c t
    rw [show 2*r-1 = (2*r-2)+1 by omega, pow_succ]
    calc
      _ = (s-1)*s^(2*r-2)*((s-1)+1) := by rw [Nat.sub_add_cancel hs]; ring
      _ = _ := by ring
  intro f hf
  have entry (x y : Point K r) :
      ((nbr (graph K r) univ x ∩ nbr (graph K r) univ y).card : ℝ) * f y =
        c * f y + t * (if aligned x y then f y else 0) := by
    rw [hp]
    by_cases h : aligned x y
    · rw [ite_eq_left h, ite_eq_left h, hd, Nat.cast_add, add_mul]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, add_zero]
  have row (x : Point K r) :
      (∑ y, ((nbr (graph K r) univ x ∩ nbr (graph K r) univ y).card : ℝ) * f y) =
        t * ∑ y, if aligned x y then f y else 0 := by
    simp only [entry, sum_add_distrib, ← mul_sum, hf, mul_zero, zero_add]
  rw [action_energy]
  calc
    _ = t * ∑ x, f x * ∑ y, if aligned x y then f y else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [row, mul_left_comm]
    _ ≤ t * (((s-1 : ℕ) : ℝ) * ∑ x, (f x)^2) :=
      mul_le_mul_of_nonneg_left (aligned_energy f) (Nat.cast_nonneg _)
    _ = _ := by
      unfold t s
      rw [Nat.cast_mul, Nat.cast_pow, show 2*r-2 = (r-1)*2 by omega, pow_mul]
      ring

theorem spectrum {K : Type} [Field K] [Fintype K] {r : ℕ} (hr : 1 ≤ r) :
    spectral (graph K r) ((Fintype.card K : ℝ)^r) := by
  let s := Fintype.card K
  have hs : (1:ℝ) ≤ s := by exact_mod_cast Fintype.card_pos (α := K)
  have hp : 0 ≤ p s := sub_nonneg.mpr (div_le_self zero_le_one hs)
  have hle : p s ≤ 1 := sub_le_self _ (by positivity)
  intro f hf
  refine (spectrum_density hr f hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg hp (by positivity))
    (mul_le_of_le_one_left (by positivity) hle) _

end Ramsey.Dense
