import Ramsey.Colours

/-! Weighted double counts of incident vertices and independent sets. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

theorem mass_sums {V : Type} (G : SimpleGraph V) (U : Finset V) {l D : ℝ} (hl : 0 < l)
    (hn : ∀ x ∈ U, ((nbr G U x).card:ℝ) ≤ D) :
    (∑ x ∈ U, ∑ y ∈ nbr G U x, occupied G U l y) ≤ D * (∑ x ∈ U, occupied G U l x) ∧
    (∑ x ∈ U, occupied G U l x) = ∑ I ∈ family G U, l^I.card * (I.card:ℝ) ∧
    0 < total G U l := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [nbr, sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have he : (U.filter fun x => G.Adj x y) = nbr G U y := by
      ext x
      simp only [nbr, mem_filter, G.adj_comm x y]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hn y hy) (sum_nonneg fun _ _ => by positivity)
  · simp only [occupied, mass, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun I hI => ?_
    rw [← @sum_filter V ℝ U _ (fun x => x ∈ I) (fun _ => Classical.propDecidable _)
      (fun _ => l^I.card), sum_const, nsmul_eq_mul, mul_comm]
    apply congrArg (fun s : Finset V => l^I.card * (s.card:ℝ))
    ext x
    simp only [mem_filter]
    exact ⟨And.right, fun hx => ⟨((mem_family G).mp hI).1 hx, hx⟩⟩
  · have he : ∅ ∈ family G U := by simp [mem_family, G.isIndepSet_iff]
    exact sum_pos (fun _ _ => by positivity) ⟨∅, he⟩

end Ramsey
