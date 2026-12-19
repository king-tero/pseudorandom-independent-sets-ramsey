import Ramsey.Setup

/-! Counting records via words that meet every large neighbourhood. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type}

private def words (l : ℕ) (T : Finset V) : Finset (Fin l → V) :=
  Fintype.piFinset fun _ => T

private theorem words_card (l : ℕ) (T : Finset V) :
    ((words l T).card : ℝ) = (T.card : ℝ)^l := by
  rw [words, Fintype.card_piFinset_const, Nat.cast_pow]

private theorem record_bound (A : Finset (Finset V)) (U : Finset V) {f : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : ∀ F ∈ A, F.card = f) :
    ((A.filter fun F => F ⊆ U ∧ (U.card : ℝ) ≤ H).card : ℝ) * f.factorial ≤ H^f := by
  by_cases hU : (U.card : ℝ) ≤ H
  · have hsub : (A.filter fun F => F ⊆ U ∧ (U.card : ℝ) ≤ H) ⊆ U.powersetCard f := by
      intro F hF
      obtain ⟨hFA, hFU, _⟩ := mem_filter.mp hF
      exact mem_powersetCard.mpr ⟨hFU, hf F hFA⟩
    have hc := card_le_card hsub
    rw [card_powersetCard] at hc
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hU f)
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left f.factorial hc).trans
      ((Nat.descFactorial_eq_factorial_mul_choose U.card f).symm.le.trans
        (Nat.descFactorial_le_pow ..))
  · simp only [hU, and_false, filter_false, card_empty, Nat.cast_zero, zero_mul]
    exact pow_nonneg hH _

variable [Fintype V]

private theorem miss_bound (G : SimpleGraph V) (l : ℕ) (T : Finset V) {Q : ℝ} {x : V}
    (hq : 0 < Q) (hx : x ∉ light G Q T) :
    ((words l (T \ nbr G T x)).card : ℝ) ≤ (T.card : ℝ)^l * exp (-(l : ℝ)/(2*Q)) := by
  have hdeg : (T.card : ℝ)/(2*Q) ≤ (nbr G T x).card :=
    le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hsub : nbr G T x ⊆ T := filter_subset _ _
  rw [words_card, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
    show -(l : ℝ)/(2*Q) = l * (-1/(2*Q)) by field_simp, Real.exp_nat_mul, ← mul_pow]
  refine pow_le_pow_left₀ (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hsub))) ?_ _
  calc
    _ ≤ (T.card : ℝ) * (-1/(2*Q)+1) := by
      rw [mul_add, mul_div_assoc', mul_neg_one, mul_one, neg_div]
      linarith only [hdeg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

private theorem good_words (G : SimpleGraph V) (T : Finset V) {l : ℕ} {Q : ℝ}
    (hq : 0 < Q) (hl : (Fintype.card V : ℝ)*exp (-(l : ℝ)/(2*Q)) ≤ 1/2) :
    (T.card : ℝ)^l / 2 ≤
      (((words l T).filter fun w => untouched G w ⊆ light G Q T).card : ℝ) := by
  let good (w : Fin l → V) := untouched G w ⊆ light G Q T
  let bad := (words l T).filter fun w => ¬ good w
  let large := univ \ light G Q T
  have hsub : bad ⊆ large.biUnion (fun x => words l (T \ nbr G T x)) := by
    intro w hw
    obtain ⟨hwT, hbad⟩ := mem_filter.mp hw
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hbad
    refine mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx'⟩, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hwT i,
      fun h => (mem_filter.mp hx).2 i (mem_filter.mp h).2⟩
  have hb : (bad.card : ℝ) ≤ (T.card : ℝ)^l / 2 := by
    calc
      _ ≤ ∑ x ∈ large, ((words l (T \ nbr G T x)).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ ∑ _x ∈ large, (T.card : ℝ)^l * exp (-(l : ℝ)/(2*Q)) :=
        sum_le_sum fun x hx => miss_bound G l T hq (mem_sdiff.mp hx).2
      _ ≤ (Fintype.card V : ℝ) * ((T.card : ℝ)^l * exp (-(l : ℝ)/(2*Q))) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm, div_eq_mul_one_div ((T.card : ℝ)^l) 2]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
  have htotal : (((words l T).filter good).card : ℝ) + bad.card = (T.card : ℝ)^l := by
    rw [← Nat.cast_add, ← words_card]
    exact congrArg Nat.cast (card_filter_add_card_filter_not good)
  change _ ≤ (((words l T).filter good).card : ℝ)
  linarith only [hb, htotal]

theorem words_bound (G : SimpleGraph V) (W : Finset V) (A : Finset (Finset V))
    (remn : Finset V → Finset V) {f l : ℕ} {u H Q : ℝ} (hu : 0 < u) (hH : 0 ≤ H)
    (hq : 0 < Q) (hl : (Fintype.card V : ℝ)*Real.exp (-(l : ℝ)/(2*Q)) ≤ 1/2)
    (ha : ∀ F ∈ A, F.card = f ∧ Avoid G F (remn F) ∧ u ≤ ((remn F ∩ W).card : ℝ) ∧
      ((light G Q (remn F ∩ W)).card : ℝ) ≤ H) :
    (A.card : ℝ) * f.factorial ≤ 2 * ((W.card : ℝ)/u)^l * H^f := by
  let R (F : Finset V) (w : Fin l → V) :=
    F ⊆ untouched G w ∧ ((untouched G w).card : ℝ) ≤ H
  have hrow (F : Finset V) (hF : F ∈ A) :
      u^l / 2 ≤ (((words l W).filter (R F)).card : ℝ) := by
    obtain ⟨_, hav, huT, hlight⟩ := ha F hF
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.le huT l) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((good_words G (remn F ∩ W) hq hl).trans (Nat.cast_le.mpr (card_le_card ?_)))
    intro w hw
    obtain ⟨hwT, hhit⟩ := mem_filter.mp hw
    have hw' (i : Fin l) := mem_inter.mp (Fintype.mem_piFinset.mp hwT i)
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (hw' i).2, ?_,
      (Nat.cast_le.mpr (card_le_card hhit)).trans hlight⟩
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun i => hav x hx _ (hw' i).1⟩
  have hdouble :
      ∑ F ∈ A, (((words l W).filter (R F)).card : ℝ) =
        ∑ w ∈ words l W, ((A.filter fun F => R F w).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    rw [sum_comm]
  have hcount : (A.card : ℝ) * (u^l / 2) * f.factorial ≤ (W.card : ℝ)^l * H^f := by
    calc
      _ = (∑ _F ∈ A, u^l/2) * f.factorial := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (∑ F ∈ A, (((words l W).filter (R F)).card : ℝ)) * f.factorial :=
        mul_le_mul_of_nonneg_right (sum_le_sum hrow) (Nat.cast_nonneg _)
      _ ≤ ∑ _w ∈ words l W, H^f := by
        rw [hdouble, sum_mul]
        exact sum_le_sum fun w _ => record_bound A (untouched G w) hH fun F hF => (ha F hF).1
      _ = _ := by rw [sum_const, nsmul_eq_mul, words_card]
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hcount]

end Ramsey
