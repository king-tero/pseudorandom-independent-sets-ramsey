import Ramsey.Setup

/-! A deterministic deletion scheme. At each branch the record alone identifies
the next branch, so the remainder can be recovered without the independent set. -/

open Finset Real
open scoped Classical
namespace Ramsey

private theorem log_card_mono {m n : ℕ} (h : m ≤ n) : log (m : ℝ) ≤ log n := by
  by_cases hm : m = 0
  · simpa [hm] using log_natCast_nonneg n
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem record_step {Q τ : ℝ} (ht : 0 < τ) (hQ : 0 < Q)
    {n m d f : ℕ} (hn : 0 < n) (hd : τ * n / Q < d) (hmd : m + d ≤ n)
    (hfm : f ≤ m) (hf : (f : ℝ) ≤ 1 + Q / τ * log m) :
    (f : ℝ) + 1 ≤ 1 + Q / τ * log n := by
  rcases eq_or_ne m 0 with hm | hm
  · have hz : f = 0 := by omega
    simpa [hz] using mul_nonneg (div_pos hQ ht).le (log_natCast_nonneg n)
  have hn' : 0 < (n : ℝ) := by positivity
  have hm' : 0 < (m : ℝ) := by positivity
  have hr : (m : ℝ) / n ≤ 1 - τ / Q := by
    rw [div_le_iff₀ hn', sub_mul, one_mul, div_mul_eq_mul_div]
    have h : (m : ℝ) + d ≤ n := by exact_mod_cast hmd
    linarith
  have hl := log_le_sub_one_of_pos (div_pos hm' hn')
  rw [log_div hm'.ne' hn'.ne'] at hl
  have hs : log (m : ℝ) + τ / Q ≤ log n := by linarith
  have h := mul_le_mul_of_nonneg_left hs (div_pos hQ ht).le
  rw [mul_add, show Q / τ * (τ / Q) = 1 by field_simp] at h
  linarith

variable {V : Type}

private theorem records (G : SimpleGraph V) {Q τ Y : ℝ} (ht : 0 < τ) (hQ : 0 < Q)
    (hY : 0 < Y) (S : Finset V) :
    ∃ code remn : Finset V → Finset V, ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      let F := code I
      let R := remn F
      F ⊆ I ∩ S ∧ R ⊆ S ∧ (I ∩ S) \ F ⊆ R ∧ Avoid G F R ∧
        ((R.card : ℝ) < Y ∨ Sparse G Q τ R) ∧
        (F.card : ℝ) ≤ 1 + Q / τ * log S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases stop : (S.card : ℝ) < Y ∨ Sparse G Q τ S
    · refine ⟨fun _ => ∅, fun _ => S, fun I _ => ?_⟩
      have h := mul_nonneg (div_pos hQ ht).le (log_natCast_nonneg S.card)
      refine ⟨empty_subset _, Subset.rfl, sdiff_subset.trans inter_subset_right,
        fun _ hx => (notMem_empty _ hx).elim, stop, ?_⟩
      simp only [card_empty, Nat.cast_zero]
      linarith
    have hpos : 0 < S.card :=
      Nat.cast_pos.mp (hY.trans_le (le_of_not_gt (fun h => stop (.inl h))))
    have hns : ¬ Sparse G Q τ S := fun h => stop (.inr h)
    unfold Sparse at hns
    push Not at hns
    obtain ⟨x, hx, hd⟩ := hns
    let T := (S \ nbr G S x).erase x
    have hT : T ⊆ S := (erase_subset _ _).trans sdiff_subset
    have ht' : T ⊂ S := (ssubset_iff_of_subset hT).mpr ⟨x, hx, notMem_erase x _⟩
    obtain ⟨c₀, r₀, h₀⟩ := ih (S.erase x) (erase_ssubset hx)
    obtain ⟨c₁, r₁, h₁⟩ := ih T ht'
    refine ⟨fun I => if x ∈ I then insert x (c₁ I) else c₀ I,
      fun F => if x ∈ F then r₁ (F.erase x) else r₀ F, ?_⟩
    intro I hi
    by_cases hix : x ∈ I
    · obtain ⟨hc, hr, hrem, hav, hstop, hbound⟩ := h₁ I hi
      have hxc : x ∉ c₁ I := fun h => notMem_erase x _ (mem_inter.mp (hc h)).2
      simp only [ite_eq_left hix, mem_insert_self, ite_true, erase_insert hxc]
      refine ⟨?_, hr.trans hT, ?_, ?_, hstop, ?_⟩
      · refine insert_subset (mem_inter.mpr ⟨hix, hx⟩) ?_
        exact hc.trans (inter_subset_inter (Subset.refl _) hT)
      · intro y hy
        obtain ⟨hyS, hyc⟩ := mem_sdiff.mp hy
        obtain ⟨hyi, hys⟩ := mem_inter.mp hyS
        have hyx : y ≠ x := fun h => hyc (mem_insert.mpr (.inl h))
        have hyt : y ∈ T := mem_erase.mpr ⟨hyx, mem_sdiff.mpr ⟨hys,
          fun hn => hi hix hyi hyx.symm (mem_filter.mp hn).2⟩⟩
        exact hrem (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyi, hyt⟩,
          fun h => hyc (mem_insert.mpr (.inr h))⟩)
      · intro z hz y hy
        rcases mem_insert.mp hz with rfl | hz
        · obtain ⟨hys, hyn⟩ := mem_sdiff.mp (mem_erase.mp (hr hy)).2
          exact fun h => hyn (mem_filter.mpr ⟨hys, h⟩)
        exact hav z hz y hy
      · rw [card_insert_of_notMem hxc, Nat.cast_add, Nat.cast_one]
        have hd' : T.card + (nbr G S x).card ≤ S.card :=
          (Nat.add_le_add_right (card_le_card (erase_subset _ _)) _).trans_eq
            (card_sdiff_add_card_eq_card (filter_subset _ _))
        exact record_step ht hQ hpos hd hd'
          (card_le_card (hc.trans inter_subset_right)) hbound
    · obtain ⟨hc, hr, hrem, hav, hstop, hbound⟩ := h₀ I hi
      have hxc : x ∉ c₀ I := fun h => hix (mem_inter.mp (hc h)).1
      simp only [ite_eq_right hix, ite_eq_right hxc]
      refine ⟨hc.trans (inter_subset_inter (Subset.refl _) (erase_subset x S)),
        hr.trans (erase_subset x S), ?_, hav, hstop, ?_⟩
      · intro y hy
        obtain ⟨hyS, hyc⟩ := mem_sdiff.mp hy
        obtain ⟨hyi, hys⟩ := mem_inter.mp hyS
        have hyx : y ≠ x := by rintro rfl; exact hix hyi
        exact hrem (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyi, mem_erase.mpr ⟨hyx, hys⟩⟩, hyc⟩)
      · exact hbound.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (log_card_mono (card_le_card (erase_subset x S)))
            (div_pos hQ ht).le) _)

theorem deletion {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Q τ Y : ℝ} (ht : 0 < τ) (htq : τ < Q) (hY : 0 < Y) :
    ∃ code remn : Finset V → Finset V, ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      let F := code I
      let S := remn F
      F ⊆ I ∧ I \ F ⊆ S ∧ Avoid G F S ∧ ((S.card : ℝ) < Y ∨ Sparse G Q τ S) ∧
        (F.card : ℝ) ≤ 1 + Q / τ * log (Fintype.card V) := by
  obtain ⟨c, r, h⟩ := records G ht (ht.trans htq) hY univ
  refine ⟨c, r, fun I hi => ?_⟩
  specialize h I hi
  simp only [inter_univ, card_univ] at h
  exact ⟨h.1, h.2.2⟩

end Ramsey
