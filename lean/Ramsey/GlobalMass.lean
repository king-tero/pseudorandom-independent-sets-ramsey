import Ramsey.Fibres
import Ramsey.Unblocked
import Ramsey.MassSums

/-! Sum the local occupancy inequalities and select a large independent set. -/

open Finset Real
namespace Ramsey

variable {V : Type}

private theorem vertex_mass (G : SimpleGraph V) (U : Finset V) {l t E : ℝ}
    (hl : 0 < l) (ht : 0 ≤ t) (hpos : 0 < total G U l)
    (x : V) (hx : x ∈ U) (ha : arcs G (nbr G U x) ≤ E) :
    (activity l * t - (activity l)^2 * E) * total G U l ≤
      t * exp (l*t) * occupied G U l x + ∑ y ∈ nbr G U x, occupied G U l y := by
  have hf := mul_le_mul_of_nonneg_left (fibres G U (x := x) hl ht)
    (show 0 ≤ activity l by unfold activity; positivity)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (sq_nonneg (activity l))) hpos.le
  rw [occupancy G U hl hx]
  linarith only [hf, he, available G U hx hl]

theorem large_set (G : SimpleGraph V) (U : Finset V) {l t D E : ℝ}
    (hl : 0 < l) (ht : 0 ≤ t) (hd : 0 < D)
    (hn : ∀ x ∈ U, ((nbr G U x).card : ℝ) ≤ D)
    (ha : ∀ x ∈ U, arcs G (nbr G U x) ≤ E) :
    ∃ I ∈ family G U, (U.card : ℝ) * (activity l * t - (activity l)^2 * E) ≤
      (t * exp (l*t) + D) * I.card := by
  obtain ⟨hdeg, hsum, hpos⟩ := mass_sums G U hl hn
  have hlocal := sum_le_sum fun x hx => vertex_mass G U hl ht hpos x hx (ha x hx)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hlocal
  have hne : (family G U).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    simp [total, h] at hpos
  obtain ⟨I, hI, hmax⟩ := exists_max_image (family G U) card hne
  have hbound : (∑ x ∈ U, occupied G U l x) ≤ (I.card : ℝ) * total G U l := by
    rw [hsum, mul_comm, total, sum_mul]
    exact sum_le_sum fun J hJ =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmax J hJ)) (by positivity)
  refine ⟨I, hI, le_of_mul_le_mul_right ?_ hpos⟩
  calc
    _ ≤ (t * exp (l*t) + D) * (∑ x ∈ U, occupied G U l x) := by
      rw [mul_assoc (U.card : ℝ), add_mul]
      exact hlocal.trans (add_le_add le_rfl hdeg)
    _ ≤ _ := by
      rw [mul_assoc (t * exp (l*t) + D)]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)

end Ramsey
