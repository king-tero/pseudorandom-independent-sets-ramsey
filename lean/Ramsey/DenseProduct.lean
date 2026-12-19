import Ramsey.ShortModel
import Ramsey.Ordered
import Ramsey.DenseExtension

/-! A product lower bound from consecutive extensions of ordered independent sets. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey.Dense

private def exponent (s r m : ℕ) : ℝ :=
  m * ((r:ℝ)*log s - log 2) +
    (↑(min m r):ℝ) * (((r:ℝ) - ((↑(min m r):ℝ)-1)/2) * log s)

private theorem exponent_step (s r k : ℕ) :
    exponent s r (k+1) = exponent s r k + (↑(2*r-min k r) * log (s:ℝ) - log 2) := by
  unfold exponent
  rw [Nat.cast_sub (by omega : min k r ≤ 2*r)]
  rcases lt_or_ge k r with hk | hk
  · rw [min_eq_left hk, min_eq_left hk.le]
    push_cast
    ring
  · rw [min_eq_right (by omega : r ≤ k+1), min_eq_right hk]
    push_cast
    ring

private theorem at_least_half {s r k n : ℕ} (hs : 2 ≤ s) (hm : 2*(k+1) ≤ s^r)
    (hn : s^(2*r-min k r) ≤ n+k+1) : (s:ℝ)^(2*r-min k r)/2 ≤ n := by
  have hpow : s^r ≤ s^(2*r-min k r) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : s^(2*r-min k r) ≤ n*2 := by omega
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact_mod_cast h

private theorem ordered_step {V : Type} (G : SimpleGraph V) (U : Finset V) {s r k : ℕ}
    (hs : 2 ≤ s) (hm : 2*(k+1) ≤ s^r) (hprev : exp (exponent s r k) ≤ ordered G U k)
    (he : ∀ I ∈ independent G U k, s^(2*r-min k r) ≤ (extensions G U I).card + k + 1) :
    exp (exponent s r (k+1)) ≤
      (k.factorial:ℝ) * ∑ I ∈ independent G U k, ((extensions G U I).card:ℝ) := by
  have hs' : 0 < (s:ℝ) := by positivity
  calc
    _ = exp (exponent s r k) * ((s:ℝ)^(2*r-min k r)/2) := by
      rw [exponent_step, exp_add, exp_sub, exp_nat_mul, exp_log hs', exp_log (by norm_num)]
    _ ≤ ordered G U k * ((s:ℝ)^(2*r-min k r)/2) :=
      mul_le_mul_of_nonneg_right hprev (by positivity)
    _ ≤ _ := by
      rw [ordered, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [count, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun I hI => at_least_half hs hm (he I hI)

theorem product_lower (K : Type) [Field K] [Fintype K] {s r m : ℕ}
    (hk : Fintype.card K = s) (hs : 2 ≤ s) (hm : 2*m ≤ s^r) :
    exp (m * ((r:ℝ)*log s - log 2) +
      (↑(min m r):ℝ) * (((r:ℝ) - ((↑(min m r):ℝ)-1)/2) * log s)) ≤
      ordered (graph K r) univ m := by
  change exp (exponent s r m) ≤ _
  induction m with
  | zero =>
    simp [exponent, ordered, count, independent, SimpleGraph.isIndepSet_iff]
    exact ⟨∅, by simp⟩
  | succ k ih =>
    rw [ordered_last]
    refine ordered_step _ _ hs hm (ih (by omega)) ?_
    intro I hI
    rw [← hk]
    exact extend hI

end Ramsey.Dense
