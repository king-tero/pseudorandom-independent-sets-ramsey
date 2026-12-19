import Ramsey.ShortModel
import Ramsey.Universal
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! The perpendicular of the span of an independent set supplies its extensions. -/

open Finset Module
open scoped Classical
namespace Ramsey.Dense
open Symplectic

variable {K : Type} [Field K] {r : ℕ}

private def pairing : LinearMap.BilinForm K (Space K r) :=
  LinearMap.mk₂ K (fun x y => orth y x)
    (by
      intro x y z
      simp only [orth, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul,
        sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [orth, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        mul_sub, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ => by ring)
    (by
      intro x y z
      simp only [orth, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul,
        sum_add_distrib]
      ring)
    (by
      intro c x y
      simp only [orth, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        mul_sub, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ => by ring)

private theorem isotropic (I : Finset (Point K r)) (hi : (graph K r).IsIndepSet (I : Set _)) :
    let W := Submodule.span K ((I.image Subtype.val) : Set (Space K r))
    W ≤ pairing.orthogonal W := by
  intro W
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have hker : W ≤ LinearMap.ker (pairing.flip x.val) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    apply LinearMap.mem_ker.mpr
    change orth x.val y.val = 0
    by_cases he : x = y
    · subst y
      exact sub_self _
    exact not_ne_iff.mp (hi hx hy he)
  exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun v hv => LinearMap.mem_ker.mp (hker hv)

private theorem perpendicular_size (I : Finset (Point K r))
    (hi : (graph K r).IsIndepSet (I : Set _)) :
    let W := Submodule.span K ((I.image Subtype.val) : Set (Space K r))
    2*r - min I.card r ≤ finrank K (pairing.orthogonal W) := by
  intro W
  have hw : finrank K W ≤ I.card :=
    (finrank_span_finset_le_card (R := K) (I.image Subtype.val)).trans card_image_le
  have hiso : finrank K W ≤ finrank K (pairing.orthogonal W) :=
    Submodule.finrank_mono (isotropic I hi)
  have he := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := pairing) W
  have hd : finrank K (Space K r) = 2*r := by
    simp [Space, Vec, finrank_prod, two_mul]
  rw [hd] at he
  omega

private theorem extension_of {V : Type} (G : SimpleGraph V) {U I : Finset V} {v : V}
    (hu : v ∈ U) (hi : v ∉ I) (hn : ∀ x ∈ I, ¬ G.Adj v x) : v ∈ extensions G U I :=
  mem_filter.mpr ⟨hu, hi, hn⟩

theorem extend {K : Type} [Field K] [Fintype K] {r k : ℕ} {I : Finset (Point K r)}
    (hi : I ∈ independent (graph K r) univ k) :
    (Fintype.card K)^(2*r - min k r) ≤ (extensions (graph K r) univ I).card + k + 1 := by
  obtain ⟨_, rfl, hind⟩ := (mem_independent _).mp hi
  let W := Submodule.span K ((I.image Subtype.val) : Set (Space K r))
  let Z := pairing.orthogonal W
  let E := extensions (graph K r) univ I
  have hsub : (univ : Finset Z).image Subtype.val ⊆
      insert 0 ((E ∪ I).image Subtype.val) := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    by_cases hv : v.val = 0
    · exact mem_insert.mpr (.inl hv)
    let y : Point K r := ⟨v.val, hv⟩
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨y, ?_, rfl⟩))
    by_cases hy : y ∈ I
    · exact mem_union_right _ hy
    refine mem_union_left _ (extension_of _ (mem_univ _) hy ?_)
    intro x hx
    have hxw : x.val ∈ W := Submodule.subset_span (mem_image_of_mem Subtype.val hx)
    have horth := LinearMap.BilinForm.mem_orthogonal_iff.mp v.property x.val hxw
    exact fun hadj => hadj horth
  calc
    _ ≤ (Fintype.card K)^finrank K Z :=
      Nat.pow_le_pow_right Fintype.card_pos (perpendicular_size I hind)
    _ = Fintype.card Z := (Module.card_eq_pow_finrank (K := K) (V := Z)).symm
    _ = ((univ : Finset Z).image Subtype.val).card := by
      rw [card_image_of_injective _ Subtype.val_injective, card_univ]
    _ ≤ (insert 0 ((E ∪ I).image Subtype.val)).card := card_le_card hsub
    _ ≤ _ := (card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_union_le E I)) 1)

end Ramsey.Dense
