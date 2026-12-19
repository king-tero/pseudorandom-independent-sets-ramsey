import Ramsey.Setup

/-! Reconstructing the original set from its record and a subset of the remainder. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V : Type}

def records (code remn : Finset V → Finset V) (J : Finset (Finset V)) (u f : ℕ) :
    Finset (Finset V) :=
  (J.image code).filter fun F => (remn F).card = u ∧ F.card = f

private theorem fiber_bound (code remn : Finset V → Finset V) (J : Finset (Finset V))
    (m : ℕ) (hJ : ∀ I ∈ J, I.card = m ∧ code I ⊆ I ∧ I \ code I ⊆ remn (code I))
    (F : Finset V) :
    (J.filter fun I => code I = F).card ≤ (remn F).card.choose (m-F.card) := by
  have hs {I : Finset V} (hi : I ∈ J.filter fun I => code I = F) : F ⊆ I := by
    obtain ⟨hmem, rfl⟩ := mem_filter.mp hi
    exact (hJ I hmem).2.1
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun I => I \ F) ?_ ?_
  · intro I hi
    obtain ⟨hmem, rfl⟩ := mem_filter.mp hi
    obtain ⟨hm, hsub, hrem⟩ := hJ I hmem
    exact mem_powersetCard.mpr ⟨hrem, by rw [card_sdiff_of_subset hsub, hm]⟩
  · intro I hi I' hi' he
    exact (sdiff_union_of_subset (hs hi)).symm.trans
      ((congrArg (fun R => R ∪ F) he).trans (sdiff_union_of_subset (hs hi')))

private theorem choose_bound {m f : ℕ} (hf : f ≤ m) (u : ℕ) :
    m.factorial * u.choose (m-f) ≤ m.choose f * f.factorial * u^(m-f) := by
  calc
    _ = m.choose f * f.factorial * u.descFactorial (m-f) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc,
        Nat.choose_mul_factorial_mul_factorial hf]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

theorem per_size [Fintype V] (code remn : Finset V → Finset V)
    (J : Finset (Finset V)) (m : ℕ)
    (hJ : ∀ I ∈ J, I.card = m ∧ code I ⊆ I ∧ I \ code I ⊆ remn (code I)) :
    (m.factorial:ℝ) * J.card ≤
      ∑ u ∈ range (Fintype.card V + 1), ∑ f ∈ range (m+1),
        (m.choose f : ℝ) * (f.factorial:ℝ) * (records code remn J u f).card * (u:ℝ)^(m-f) := by
  have hf (F : Finset V) (hF : F ∈ J.image code) : F.card ≤ m := by
    obtain ⟨I, hi, rfl⟩ := mem_image.mp hF
    exact (card_le_card (hJ I hi).2.1).trans_eq (hJ I hi).1
  have hu (F : Finset V) (_ : F ∈ J.image code) :
      (remn F).card ∈ range (Fintype.card V + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have hcard : J.card = ∑ F ∈ J.image code, (J.filter fun I => code I = F).card :=
    card_eq_sum_card_fiberwise (fun I hi => mem_image_of_mem code hi)
  have hnat : m.factorial * J.card ≤
      ∑ u ∈ range (Fintype.card V + 1), ∑ f ∈ range (m+1),
        m.choose f * f.factorial * (records code remn J u f).card * u^(m-f) := by
    rw [hcard, mul_sum, ← sum_fiberwise_of_maps_to (g := fun F => (remn F).card) hu]
    refine sum_le_sum fun u _ => ?_
    have hfu (F : Finset V) (hF : F ∈ (J.image code).filter fun F => (remn F).card = u) :
        F.card ∈ range (m+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (hf F (mem_filter.mp hF).1))
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) hfu]
    refine sum_le_sum fun f _ => ?_
    rw [filter_filter]
    calc
      _ ≤ ∑ _F ∈ records code remn J u f, m.choose f * f.factorial * u^(m-f) := by
        refine sum_le_sum fun F hF => ?_
        obtain ⟨hmem, rfl, rfl⟩ := mem_filter.mp hF
        exact (Nat.mul_le_mul_left _ (fiber_bound code remn J m hJ F)).trans
          (choose_bound (hf F hmem) _)
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  exact_mod_cast hnat

end Ramsey
