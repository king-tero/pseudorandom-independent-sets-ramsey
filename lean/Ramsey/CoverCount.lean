import Ramsey.Words
import Ramsey.Deviation

/-! Counting records over a family of covers. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V]

theorem trivial_count (A : Finset (Finset V)) {f : ℕ} (ha : ∀ F ∈ A, F.card = f) :
    (A.card : ℝ) * f.factorial ≤ (Fintype.card V : ℝ)^f := by
  have hsub : A ⊆ univ.powersetCard f :=
    fun F hF => mem_powersetCard.mpr ⟨subset_univ _, ha F hF⟩
  have hc := card_le_card hsub
  rw [card_powersetCard, card_univ] at hc
  rw [mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left f.factorial hc).trans
    ((Nat.descFactorial_eq_factorial_mul_choose _ _).symm.le.trans (Nat.descFactorial_le_pow ..))

theorem cover_count (G : SimpleGraph V) {Q C D τ K : ℝ} {l u f : ℕ}
    (hv : Variance G Q C D) (hq : 0 < Q) (hc : 0 < C) (hd : 0 < D) (hu : 0 < u)
    (hl : (Fintype.card V : ℝ) * exp (-(l : ℝ)/(2*Q)) ≤ 1/2)
    (W : Finset (Finset V)) (hw : Covers G Q τ (Q*D) K u W)
    (A : Finset (Finset V)) (remn : Finset V → Finset V)
    (ha : ∀ F ∈ A, F.card = f ∧ Avoid G F (remn F) ∧ (remn F).card = u ∧
      Sparse G Q τ (remn F)) :
    (A.card : ℝ) * f.factorial ≤ exp (K*(Q*log Q)*(margin (Q*D) u + 1)) *
      (2 * ((Q*D) * exp (K * (margin (Q*D) u + 1)) / ((9:ℝ)/10 * u))^l *
        (4*C*(Q*D)^2 / ((9:ℝ)/10 * u))^f) := by
  let U := (9:ℝ)/10 * u
  let B := (Q*D) * exp (K * (margin (Q*D) u + 1))
  let H := 4*C*(Q*D)^2 / U
  have hU : 0 < U := by unfold U; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  let batch (w : Finset V) := A.filter fun F => U ≤ ((remn F ∩ w).card : ℝ)
  obtain ⟨hnum, hsize, hcover⟩ := hw
  have hsub : A ⊆ W.biUnion batch := by
    intro F hF
    obtain ⟨_, _, heq, hs⟩ := ha F hF
    obtain ⟨w, hw, hwF⟩ := hcover (remn F) heq hs
    exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hF, hwF⟩⟩
  have hbatch (w : Finset V) (hw : w ∈ W) :
      ((batch w).card : ℝ) * f.factorial ≤ 2 * (B/U)^l * H^f := by
    refine (words_bound G w (batch w) remn (f := f) hU hH hq hl ?_).trans ?_
    · intro F hF
      obtain ⟨hFA, hFw⟩ := mem_filter.mp hF
      obtain ⟨hf, hav, _, _⟩ := ha F hFA
      have hne := card_pos.mp (Nat.cast_pos.mp (hU.trans_le hFw))
      exact ⟨hf, hav, hFw, (light_bound hv hq _ hne).trans
        (div_le_div_of_nonneg_left (by positivity) hU hFw)⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hsize w hw) hU.le) l)
        (by norm_num)) (pow_nonneg hH _)
  calc
    _ ≤ (∑ w ∈ W, ((batch w).card : ℝ)) * f.factorial := by
      rw [← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)) (Nat.cast_nonneg _)
    _ ≤ (W.card : ℝ) * (2 * (B/U)^l * H^f) := by
      rw [sum_mul]
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul W _ _ hbatch
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by unfold B; positivity)

end Ramsey
