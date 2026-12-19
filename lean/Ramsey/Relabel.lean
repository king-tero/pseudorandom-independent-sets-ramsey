import Ramsey.Colours
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm

/-! Avoiding a second family of sets by a uniform random relabelling. -/

set_option autoImplicit false
set_option warningAsError true
open Finset Equiv
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V]

private theorem fibre_count (T : Finset V) (U : Finset (Finset V))
    (hu : ∀ S ∈ U, T.card = S.card) :
    (univ.filter fun e : Perm V => T.map e.toEmbedding ∈ U).card =
      U.card * (univ.filter fun e : Perm V => T.map e.toEmbedding = T).card := by
  rw [← sum_card_fiberwise_eq_card_filter univ U (fun e : Perm V => T.map e.toEmbedding)]
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨p, hp⟩ := Perm.exists_map_finset_eq S T (hu S hS).symm
  refine card_equiv (Equiv.mulLeft p) fun e => ?_
  have he : T.map ((Equiv.mulLeft p) e).toEmbedding = (T.map e.toEmbedding).map p.toEmbedding := by
    rw [map_map]
    rfl
  simp only [mem_filter, mem_univ, true_and, he]
  constructor
  · intro h
    rw [h, hp]
  · exact fun h => map_injective p.toEmbedding (h.trans hp.symm)

private theorem uniform_count (T : Finset V) (B : Finset (Finset V)) {n : ℕ}
    (ht : T.card = n) (hb : ∀ S ∈ B, S.card = n) :
    (univ.filter fun e : Perm V => T.map e.toEmbedding ∈ B).card *
      (Fintype.card V).choose n = B.card * Fintype.card (Perm V) := by
  have h := fibre_count T (univ.powersetCard n) fun S hS =>
    ht.trans (mem_powersetCard.mp hS).2.symm
  have ha : (univ.filter fun e : Perm V => T.map e.toEmbedding ∈ univ.powersetCard n) = univ := by
    ext e
    simp [mem_powersetCard, ht]
  rw [ha, card_powersetCard, card_univ, card_univ] at h
  rw [fibre_count T B (fun S hS => ht.trans (hb S hS).symm), h]
  ac_rfl

theorem relabel (A B : Finset (Finset V)) {n : ℕ}
    (ha : ∀ T ∈ A, T.card = n) (hb : ∀ T ∈ B, T.card = n)
    (h : A.card * B.card < (Fintype.card V).choose n) :
    ∃ e : Perm V, ∀ T ∈ A, T.map e.toEmbedding ∉ B := by
  let bad (T : Finset V) := univ.filter fun e : Perm V => T.map e.toEmbedding ∈ B
  have hlt : (A.biUnion bad).card < (univ : Finset (Perm V)).card := by
    rw [card_univ]
    apply Nat.lt_of_mul_lt_mul_right (a := (Fintype.card V).choose n)
    calc
      _ ≤ (∑ T ∈ A, (bad T).card) * (Fintype.card V).choose n :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = A.card * B.card * Fintype.card (Perm V) := by
        rw [sum_mul, mul_assoc]
        simpa only [sum_const, smul_eq_mul] using
          sum_congr (s₁ := A) rfl (fun T hT => uniform_count T B (ha T hT) hb)
      _ < _ := by
        rw [mul_comm (Fintype.card (Perm V))]
        exact Nat.mul_lt_mul_of_pos_right h Fintype.card_pos
  obtain ⟨e, _, he⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨e, fun T hT hbad => he (mem_biUnion.mpr ⟨T, hT, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩)⟩

end Ramsey
