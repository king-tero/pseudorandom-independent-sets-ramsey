import Ramsey.Setup

/-! Degree deviations, the light vertices, and an upper bound for sparse sets. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type}

def normDeg (G : SimpleGraph V) (Q : ℝ) (S : Finset V) (x : V) : ℝ :=
  Q * (nbr G S x).card / S.card

variable [Fintype V] {G : SimpleGraph V} {Q C D : ℝ}

theorem sq_tail (f : V → ℝ) (W : Finset V) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ y ∈ W, t ≤ |f y|) : (W.card : ℝ) * t^2 ≤ ∑ y, (f y)^2 := by
  calc
    _ = ∑ _y ∈ W, t^2 := by simp
    _ ≤ ∑ y ∈ W, (f y)^2 := sum_le_sum fun y hy =>
      sq_le_sq.mpr ((abs_of_nonneg ht).trans_le (hw y hy))
    _ ≤ ∑ y, (f y)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ W)
      (fun _ _ _ => sq_nonneg _)

theorem deviation_of_ne_zero (hv : Variance G Q C D) (hq : Q ≠ 0)
    (S : Finset V) (hs : S.Nonempty) :
    (∑ y, (normDeg G Q S y - 1)^2) ≤ C * (Q*D)^2 / S.card := by
  have hu : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  calc
    _ = (Q / S.card)^2 * ∑ y, ((nbr G S y).card - (S.card : ℝ)/Q)^2 := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [normDeg, ← mul_pow]
      congr 1
      field_simp
    _ ≤ (Q / S.card)^2 * (C * D^2 * S.card) :=
      mul_le_mul_of_nonneg_left (hv S) (sq_nonneg _)
    _ = C * (Q*D)^2 / S.card := by field_simp

theorem deviation (hv : Variance G Q C D) (hq : 0 < Q) (S : Finset V) (hs : S.Nonempty) :
    (∑ y, (normDeg G Q S y - 1)^2) ≤ C * (Q*D)^2 / S.card :=
  deviation_of_ne_zero hv hq.ne' S hs

theorem light_bound (hv : Variance G Q C D) (hq : 0 < Q) (S : Finset V) (hs : S.Nonempty) :
    ((light G Q S).card : ℝ) ≤ 4*C*(Q*D)^2 / S.card := by
  have hu : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hlight (y : V) (hy : y ∈ light G Q S) : 1/2 ≤ |normDeg G Q S y - 1| := by
    have hy' := (lt_div_iff₀ (by positivity : 0 < 2 * Q)).mp (mem_filter.mp hy).2
    apply le_trans _ (neg_le_abs _)
    have hdeg : normDeg G Q S y < 1/2 := (div_lt_iff₀ hu).mpr (by linarith)
    linarith
  have h := (sq_tail _ _ (by norm_num : (0:ℝ) ≤ 1/2) hlight).trans (deviation hv hq S hs)
  apply (le_div_iff₀ hu).mpr
  linarith [(le_div_iff₀ hu).mp h]

theorem sparse_bound (hv : Variance G Q C D) (hq : 0 < Q) (hc : 0 < C) (hd : 0 < D)
    {τ : ℝ} (ht : τ < 1/2) (S : Finset V) (hs : Sparse G Q τ S) :
    (S.card : ℝ) ≤ (1+2*Real.sqrt C)*(Q*D) := by
  rcases S.eq_empty_or_nonempty with he | he
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hu : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr he
  have hsub : S ⊆ light G Q S := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, (hs x hx).trans_lt ?_⟩
    calc
      _ < (1/2 : ℝ) * S.card / Q :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ht hu) hq
      _ = (S.card : ℝ) / (2*Q) := by ring
  have hcard := (Nat.cast_le.mpr (card_le_card hsub)).trans (light_bound hv hq S he)
  calc
    _ ≤ 2 * Real.sqrt C * (Q*D) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow 2, Real.sq_sqrt hc.le]
      linarith [(le_div_iff₀ hu).mp hcard]
    _ ≤ (1 + 2 * Real.sqrt C) * (Q*D) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Ramsey
