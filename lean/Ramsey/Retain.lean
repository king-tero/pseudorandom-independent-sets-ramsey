import Ramsey.Model
import Ramsey.Selection

/-! Choosing a sample with both high retention and controlled total size. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V Ω : Type}

private theorem avg_except [Fintype Ω] [Nonempty Ω] (X E F H : Finset V)
    (P : Ω → V → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x ∈ X, x ∉ E → x ∉ F → x ∉ H → chance (fun s => P s x) ≤ p) :
    avg (fun s => ((X.filter (P s)).card : ℝ)) ≤
      (E.card:ℝ) + F.card + H.card + X.card*p := by
  let B := E ∪ F ∪ H
  have hb : B.card ≤ E.card + F.card + H.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le E F) _)
  rw [avg_card]
  calc
    _ ≤ ∑ x ∈ X, ((if x ∈ B then (1:ℝ) else 0) + p) := by
      refine sum_le_sum fun x hx => ?_
      by_cases hB : x ∈ B
      · rw [ite_eq_left hB]
        exact (chance_one _).trans (le_add_of_nonneg_right hp)
      · rw [ite_eq_right hB, zero_add]
        simp only [B, mem_union, not_or] at hB
        exact h x hx hB.1.1 hB.1.2 hB.2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
      refine add_le_add ?_ le_rfl
      have hs : (X.filter fun x => x ∈ B).card ≤ B.card :=
        card_le_card fun x hx => (mem_filter.mp hx).2
      exact_mod_cast hs.trans hb

theorem retain [Fintype V] [Fintype Ω] [Nonempty Ω] (S O E F H J : Finset V)
    (W : Ω → Finset V) {p N : ℝ}
    (hs : 0 < (S.card:ℝ)) (ho : 99/100 * (S.card:ℝ) ≤ (S ∩ O).card)
    (he : (E.card:ℝ) ≤ S.card/1000) (hf : (F.card:ℝ) ≤ S.card/1000)
    (hh : (H.card:ℝ) ≤ S.card/1000) (hj : (J.card:ℝ) ≤ N/100)
    (hu : (S.card:ℝ) ≤ N) (hp : 0 ≤ p) (hp1 : p ≤ 1/1000)
    (hp2 : (Fintype.card V : ℝ)*p ≤ N/100)
    (hl : ∀ x ∈ S ∩ O, x ∉ E → x ∉ F → x ∉ H → chance (fun s => x ∉ W s) ≤ p)
    (hk : ∀ x, x ∉ E → x ∉ F → x ∉ J → chance (fun s => x ∈ W s) ≤ p) :
    ∃ s, keep S (W s) ∧ ((W s).card:ℝ) ≤ N := by
  have hN := hs.trans_le hu
  have hcut : 0 < (S.card:ℝ)/20 := by positivity
  have hlose : avg (fun s => (((S ∩ O) \ W s).card : ℝ)) / (S.card/20) ≤ 1/4 := by
    have h := avg_except (S ∩ O) E F H (fun s x => x ∉ W s) hp hl
    simp only [filter_notMem_eq_sdiff] at h
    have hsize : ((S ∩ O).card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
    have hsmall := mul_le_mul hsize hp1 hp hs.le
    exact (div_le_iff₀ hcut).mpr (by linarith only [h, he, hf, hh, hsmall, hs])
  have hsize : avg (fun s => ((W s).card : ℝ)) / N ≤ 1/4 := by
    have h := avg_except univ E F J (fun s x => x ∈ W s) hp (fun x _ => hk x)
    simp only [filter_mem_eq_inter, univ_inter, card_univ] at h
    exact (div_le_iff₀ hN).mpr (by linarith only [h, he, hf, hj, hu, hp2, hN])
  obtain ⟨s, hlost, htotal⟩ := pick_two
    (f := fun s => (((S ∩ O) \ W s).card : ℝ)) (g := fun s => ((W s).card : ℝ))
    hcut hN (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (by linarith only [hlose, hsize])
  refine ⟨s, ?_, htotal⟩
  have hsplit := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter (S ∩ O) (W s))
  rw [Nat.cast_add] at hsplit
  have hsub : (((S ∩ O) ∩ W s).card : ℝ) ≤ (S ∩ W s).card := by
    refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
    obtain ⟨hso, hw⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hso).1, hw⟩
  unfold keep
  linarith only [hlost, hsplit, hsub, ho, hs]

end Ramsey
