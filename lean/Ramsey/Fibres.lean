import Ramsey.Colours

/-! The weight of independent sets grouped by their restriction outside a neighbourhood. -/

open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type} (G : SimpleGraph V) {l t : ℝ}

private theorem fibre_weight (N J : Finset V) (F : Finset (Finset V))
    (hl : 0 < l) (hF : ∀ I ∈ F, G.IsIndepSet (I : Set V))
    (hJ : ∀ I ∈ F, I \ N = J) :
    ∑ I ∈ F, l^I.card ≤ l^J.card * (l+1)^(N.filter (free G J)).card := by
  let A := N.filter (free G J)
  have inject : Set.InjOn (fun I => I ∩ N) (F : Set (Finset V)) := by
    intro I hI K hK e
    change I ∩ N = K ∩ N at e
    calc
      I = I \ N ∪ I ∩ N := (sdiff_union_inter I N).symm
      _ = K \ N ∪ K ∩ N := by rw [hJ I hI, hJ K hK, e]
      _ = K := sdiff_union_inter K N
  have sub : F.image (fun I => I ∩ N) ⊆ A.powerset := by
    intro K hK
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hK
    refine mem_powerset.mpr fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2, ?_⟩
    intro z hz hadj
    rw [← hJ I hI] at hz
    exact (G.isIndepSet_iff.mp (hF I hI)) (mem_inter.mp hy).1
      (mem_sdiff.mp hz).1 hadj.ne hadj
  calc
    _ ≤ ∑ K ∈ A.powerset, l^J.card * l^K.card := by
      refine sum_le_sum_of_injOn _ inject sub (fun I hI => ?_) (fun _ _ _ => by positivity)
      rw [← pow_add, ← hJ I hI, card_sdiff_add_card_inter]
    _ = _ := by
      have he := prod_add_one (f := fun _ : V => l) A
      simp only [prod_const] at he
      rw [← mul_sum, ← he]

private theorem small_fibres (U : Finset V) (x : V) (hl : 0 < l) (t : ℝ) :
    (∑ I ∈ (family G U).filter fun I => ((avail G U x I).card : ℝ) < t, l^I.card) ≤
      exp (l*t) * unblocked G U l x := by
  let N := nbr G U x
  let F := (family G U).filter fun I => ((avail G U x I).card : ℝ) < t
  let D := (family G U).filter fun J => free G J x ∧ ((N.filter (free G J)).card : ℝ) < t
  have hmap (I : Finset V) (hI : I ∈ F) : I \ N ∈ D := by
    obtain ⟨hi, hs⟩ := mem_filter.mp hI
    obtain ⟨hu, hind⟩ := (mem_family G).mp hi
    refine mem_filter.mpr ⟨(mem_family G).mpr ⟨sdiff_subset.trans hu, ?_⟩, ?_, hs⟩
    · exact G.isIndepSet_iff.mpr
        ((G.isIndepSet_iff.mp hind).mono (coe_subset.mpr sdiff_subset))
    · intro y hy hadj
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hu (mem_sdiff.mp hy).1, hadj⟩)
  rw [← sum_fiberwise_of_maps_to (g := fun I => I \ N) hmap, unblocked, mass, mul_sum]
  calc
    _ ≤ ∑ J ∈ D, exp (l*t) * l^J.card := by
      refine sum_le_sum fun J hJ => ?_
      have hs : ((N.filter (free G J)).card : ℝ) < t := (mem_filter.mp hJ).2.2
      refine (fibre_weight G N J _ hl ?_ (fun _ hi => (mem_filter.mp hi).2)).trans ?_
      · exact fun I hi => ((mem_family G).mp (mem_filter.mp (mem_filter.mp hi).1).1).2
      · rw [mul_comm (exp _)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp l) _).trans ?_
        rw [← exp_nat_mul, exp_le_exp, mul_comm]
        exact mul_le_mul_of_nonneg_left hs.le hl.le
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact fun _ hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.1⟩

theorem fibres (U : Finset V) {x : V} {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) :
    t * total G U l ≤ t * exp (l*t) * unblocked G U l x +
      ∑ I ∈ family G U, l^I.card * ((avail G U x I).card : ℝ) := by
  let P := fun I => ((avail G U x I).card : ℝ) < t
  rw [total, ← sum_filter_add_sum_filter_not (family G U) P, mul_add, mul_assoc t]
  refine add_le_add (mul_le_mul_of_nonneg_left (small_fibres G U x hl t) ht) ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ I ∈ (family G U).filter (fun I => ¬P I),
          l^I.card * ((avail G U x I).card : ℝ) := by
      refine sum_le_sum fun I hi => ?_
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (mem_filter.mp hi).2) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

end Ramsey
