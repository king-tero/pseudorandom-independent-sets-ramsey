import Ramsey.Relabel
import Ramsey.Colours

/-! Relabelling and restriction for the two-colour and one-colour applications. -/

set_option autoImplicit false
set_option warningAsError true
open Finset
open scoped Classical

namespace Ramsey

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem pull_four (f : W ↪ V) (hf : FourFree G) (h : H ≤ G.comap f) : FourFree H := by
  intro x y hxy z t hxz hyz hxt hyt
  exact f.injective (hf (f x) (f y) (f.injective.ne hxy) (f z) (f t)
    (h hxz) (h hyz) (h hxt) (h hyt))

variable [Fintype V]

private theorem map_independent [Fintype W] (f : W ↪ V) (h : G.comap f ≤ H)
    {n : ℕ} {S : Finset W} (hs : S ∈ independent H univ n) :
    S.map f ∈ independent G univ n := by
  obtain ⟨_, hcard, hind⟩ := (mem_independent H).mp hs
  refine (mem_independent G).mpr ⟨subset_univ _, (card_map _).trans hcard, ?_⟩
  intro x hx y hy hxy hG
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact hind hu hv (fun he => hxy (congrArg f he)) (h hG)

theorem two_lift {G : SimpleGraph V} {n : ℕ} (hf : FourFree G)
    (h : iSets G n * iSets G n < (Fintype.card V).choose n) :
    ∃ H : SimpleGraph V, AvoidsTwo G H n := by
  have hc := fun (T : Finset V) (ht : T ∈ independent G univ n) =>
    ((mem_independent G).mp ht).2.1
  obtain ⟨e, he⟩ := relabel _ _ hc hc h
  refine ⟨G.comap e \ G, hf, pull_four e.toEmbedding hf sdiff_le, disjoint_sdiff_self_right, ?_⟩
  rw [sup_sdiff_self, iSets, count, card_eq_zero, eq_empty_iff_forall_notMem]
  intro S hs
  obtain ⟨hsub, hcard, hind⟩ := (mem_independent _).mp hs
  have hi : S ∈ independent G univ n := (mem_independent G).mpr
    ⟨hsub, hcard, fun _ hx _ hy hxy hx' => hind hx hy hxy (Or.inl hx')⟩
  exact he S hi (map_independent e.toEmbedding le_sup_right hs)

theorem one_lift {G : SimpleGraph V} {N n : ℕ} (hf : FourFree G) (hN : N ≤ Fintype.card V)
    (h : N.choose n * iSets G n < (Fintype.card V).choose n) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      Fintype.card W = N ∧ FourFree H ∧ iSets H n = 0 := by
  obtain ⟨U, _, hu⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hN)
  obtain ⟨e, he⟩ := relabel (U.powersetCard n) (independent G univ n)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht => ((mem_independent G).mp ht).2.1)
    (by rw [card_powersetCard, hu]; exact h)
  let f : U ↪ V := Function.Embedding.subtype (· ∈ U)
  let k := f.trans e.toEmbedding
  refine ⟨↥U, inferInstance, G.comap k, (Fintype.card_coe _).trans hu, pull_four k hf le_rfl, ?_⟩
  rw [iSets, count, card_eq_zero, eq_empty_iff_forall_notMem]
  intro S hs
  have hU : S.map f ⊆ U := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact u.property
  apply he (S.map f) (mem_powersetCard.mpr ⟨hU, (card_map f).trans
    ((mem_independent _).mp hs).2.1⟩)
  rw [map_map]
  exact map_independent k le_rfl hs

end Ramsey
