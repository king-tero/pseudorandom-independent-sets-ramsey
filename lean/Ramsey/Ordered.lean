import Ramsey.ShortModel
import Ramsey.Finite

/-! Counting ordered independent sets by their first or last vertex. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V : Type} (G : SimpleGraph V) (U : Finset V) (k : ℕ)

private theorem through_vertex {v : V} (hv : v ∈ U) :
    ((independent G U (k+1)).filter fun I => v ∈ I).card = count G (residual G U v) k := by
  have hno : (independent G U (k+1)).filter (fun I => v ∉ I) =
      independent G (U.erase v) (k+1) := by
    ext I
    simp only [mem_filter, mem_independent, subset_erase]
    tauto
  have h := card_filter_add_card_filter_not (s := independent G U (k+1))
    (fun I => v ∈ I)
  rw [hno, add_comm] at h
  exact Nat.add_left_cancel (h.trans (count_delete G hv k))

theorem ordered_first :
    ordered G U (k+1) = ∑ v ∈ U, ordered G (residual G U v) k := by
  have hsum : (∑ v ∈ U, (count G (residual G U v) k : ℝ)) =
      (count G U (k+1) : ℝ) * (k+1) := by
    calc
      _ = ∑ v ∈ U, ∑ I ∈ independent G U (k+1), if v ∈ I then (1:ℝ) else 0 := by
        refine sum_congr rfl fun v hv => ?_
        rw [sum_boole, through_vertex G U k hv]
      _ = ∑ _I ∈ independent G U (k+1), ((k:ℝ)+1) := by
        rw [sum_comm]
        refine sum_congr rfl fun I hI => ?_
        obtain ⟨hsub, hcard, _⟩ := (mem_independent G).mp hI
        rw [sum_ite_mem, inter_eq_right.mpr hsub, sum_const, hcard]
        simp
      _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl
  unfold ordered
  rw [← mul_sum, hsum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem extend_vertex {v : V} (hv : v ∈ U) :
    (independent G U k).filter (fun I => v ∈ extensions G U I) =
      independent G (residual G U v) k := by
  ext I
  simp only [mem_filter, mem_independent, extensions, residual]
  constructor
  · rintro ⟨⟨hIU, hc, hi⟩, _, hvI, hna⟩
    refine ⟨?_, hc, hi⟩
    intro x hx
    exact mem_sdiff.mpr ⟨subset_erase.mpr ⟨hIU, hvI⟩ hx,
      fun h => hna x hx (mem_filter.mp h).2⟩
  · rintro ⟨hsub, hc, hi⟩
    obtain ⟨hIU, hvI⟩ := subset_erase.mp (hsub.trans sdiff_subset)
    refine ⟨⟨hIU, hc, hi⟩, hv, hvI, ?_⟩
    exact fun x hx ha => (mem_sdiff.mp (hsub hx)).2 (mem_filter.mpr ⟨hIU hx, ha⟩)

theorem ordered_last :
    ordered G U (k+1) = (k.factorial : ℝ) *
      ∑ I ∈ independent G U k, ((extensions G U I).card : ℝ) := by
  rw [ordered_first]
  unfold ordered count
  rw [← mul_sum]
  congr 1
  calc
    _ = ∑ v ∈ U, ∑ I ∈ independent G U k, if v ∈ extensions G U I then (1:ℝ) else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [sum_boole, extend_vertex G U k hv]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun I _ => ?_
      have hsub : extensions G U I ⊆ U := filter_subset _ _
      rw [sum_ite_mem, inter_eq_right.mpr hsub]
      simp

end Ramsey
