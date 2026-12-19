import Ramsey.Colours

/-! The hard-core insertion identity and the cost of blocking inside a neighbourhood. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V : Type} (G : SimpleGraph V) (U : Finset V) {l : ℝ}

private theorem free_of_mem {I : Finset V} (hI : I ∈ family G U) {x : V} (hx : x ∈ I) :
    free G I x := by
  intro y hy h
  exact (G.isIndepSet_iff.mp ((mem_family G).mp hI).2) hx hy h.ne h

private theorem insert_free {I : Finset V} (hI : I ∈ family G U) {x : V}
    (hx : x ∈ U) (hf : free G I x) : insert x I ∈ family G U := by
  obtain ⟨hs, hi⟩ := (mem_family G).mp hI
  refine (mem_family G).mpr ⟨insert_subset hx hs, ?_⟩
  rw [G.isIndepSet_iff, coe_insert]
  exact (G.isIndepSet_iff.mp hi).insert fun y hy _ =>
    ⟨hf y hy, fun h => hf y hy h.symm⟩

private theorem occupied_eq (l : ℝ) (x : V) :
    occupied G U l x = ∑ I ∈ (family G U).filter (fun I => x ∈ I), l^I.card := by
  unfold occupied mass
  refine sum_congr ?_ fun _ _ => rfl
  ext I
  simp only [mem_filter]

theorem balance (l : ℝ) {x : V} (hx : x ∈ U) :
    occupied G U l x * (1+l) = l * unblocked G U l x := by
  let F := (family G U).filter fun I => free G I x
  have he : F.filter (fun I => x ∈ I) = (family G U).filter (fun I => x ∈ I) := by
    ext I
    simp only [F, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,free_of_mem G U h.1 h.2⟩,h.2⟩⟩
  have hins : l * (∑ I ∈ F.filter (fun I => x ∉ I), l^I.card) = occupied G U l x := by
    rw [mul_sum, occupied_eq]
    refine sum_bij' (fun I _ => insert x I) (fun I _ => I.erase x) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨h, hf⟩ := mem_filter.mp (mem_filter.mp hI).1
      exact mem_filter.mpr ⟨insert_free G U h hx hf, mem_insert_self ..⟩
    · intro I hI
      obtain ⟨h, hxI⟩ := mem_filter.mp hI
      obtain ⟨hs, hi⟩ := (mem_family G).mp h
      have heI : I.erase x ∈ family G U := by
        refine (mem_family G).mpr ⟨(erase_subset x I).trans hs, G.isIndepSet_iff.mpr ?_⟩
        exact (G.isIndepSet_iff.mp hi).mono (coe_subset.mpr (erase_subset x I))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨heI, fun y hy =>
        free_of_mem G U h hxI y (erase_subset x I hy)⟩, notMem_erase x I⟩
    · exact fun I hI => erase_insert (mem_filter.mp hI).2
    · exact fun I hI => insert_erase (mem_filter.mp hI).2
    · intro I hI
      rw [card_insert_of_notMem (mem_filter.mp hI).2, pow_succ']
  have hsplit := sum_filter_add_sum_filter_not F (fun I => x ∈ I) (fun I => l^I.card)
  rw [he, ← occupied_eq] at hsplit
  change occupied G U l x + _ = unblocked G U l x at hsplit
  rw [← hsplit, mul_add l, hins]
  ring

theorem occupancy (hl : 0 < l) {x : V} (hx : x ∈ U) :
    occupied G U l x = activity l * unblocked G U l x := by
  rw [activity, div_mul_eq_mul_div, eq_div_iff (by positivity : 1+l ≠ 0)]
  exact balance G U l hx

private theorem occupied_le (hl : 0 < l) {x : V} (hx : x ∈ U) :
    occupied G U l x ≤ activity l * total G U l := by
  rw [occupancy G U hl hx]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold activity; positivity)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private theorem charge_blocked (hl : 0 < l) (N : Finset V) (y : V) :
    mass G U l (fun I => free G (I \ N) y) ≤
      unblocked G U l y + ∑ z ∈ nbr G N y, occupied G U l z := by
  simp only [unblocked, occupied_eq, mass, sum_filter]
  rw [sum_comm (s := nbr G N y), ← sum_add_distrib]
  refine sum_le_sum fun I _ => ?_
  have hn (z : V) (_hz : z ∈ nbr G N y) : 0 ≤ (if z ∈ I then l^I.card else 0) := by
    split <;> positivity
  by_cases hf : free G I y
  · rw [ite_eq_left hf]
    split <;> exact le_add_of_le_of_nonneg (by first | exact le_rfl | positivity) (sum_nonneg hn)
  rw [ite_eq_right hf, zero_add]
  split
  · rename_i hav
    obtain ⟨z,hz,hyz⟩ : ∃ z ∈ I, G.Adj y z := by
      by_contra! h
      exact hf h
    have hzN : z ∈ N := by
      by_contra h
      exact hav z (mem_sdiff.mpr ⟨hz,h⟩) hyz
    have h := single_le_sum hn (mem_filter.mpr ⟨hzN,hyz⟩ : z ∈ nbr G N y)
    rwa [ite_eq_left hz] at h
  · exact sum_nonneg hn

private theorem avail_sum (x : U) (l : ℝ) :
    (∑ I ∈ family G U, l^I.card * ((avail G U x I).card:ℝ)) =
      ∑ y ∈ nbr G U x, mass G U l (fun I => free G (I \ nbr G U x) y) := by
  simp only [mass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem available {x : V} (hx : x ∈ U) (hl : 0 < l) :
    activity l * (∑ I ∈ family G U, l^I.card * ((avail G U x I).card:ℝ)) ≤
      (∑ y ∈ nbr G U x, occupied G U l y) + (activity l)^2 * arcs G (nbr G U x) * total G U l := by
  let N := nbr G U x
  have ha : 0 ≤ activity l := by unfold activity; positivity
  have hrow (y : V) (hy : y ∈ N) :
      activity l * mass G U l (fun I => free G (I \ N) y) ≤
        occupied G U l y + (activity l)^2 * ((nbr G N y).card:ℝ) * total G U l := by
    refine (mul_le_mul_of_nonneg_left (charge_blocked G U hl N y) ha).trans ?_
    rw [mul_add, ← occupancy G U hl (mem_filter.mp hy).1]
    apply add_le_add_right
    have h : (∑ z ∈ nbr G N y, occupied G U l z) ≤ ∑ _z ∈ nbr G N y, activity l * total G U l :=
      sum_le_sum fun _ hz => occupied_le G U hl (mem_filter.mp (mem_filter.mp hz).1).1
    rw [sum_const, nsmul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left h ha).trans_eq (by ring)
  rw [avail_sum G U ⟨x,hx⟩ l, mul_sum]
  refine (sum_le_sum hrow).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum]
  rfl

end Ramsey
