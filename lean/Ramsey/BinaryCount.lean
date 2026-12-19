import Ramsey.Spanning

/-! Distinct independent sets from graphs of symmetric binary matrices. -/

noncomputable section
open Finset
open scoped Classical

namespace Ramsey.Binary

variable {r m : ℕ}

private abbrev Mat (r : ℕ) := Sym2 (Fin r) → ZMod 2

private def mv (A : Mat r) (x : Vec r) : Vec r :=
  fun i => ∑ j, A s(i, j) * x j

private theorem isotropic (A : Mat r) (x y : Vec r) :
    form (x, mv A x) (y, mv A y) = 0 := by
  have h : (∑ i, x i * mv A y i) = ∑ i, mv A x i * y i := by
    simp only [mv, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Sym2.eq_swap (a := j) (b := i)]
    ring
  simp only [form, sum_add_distrib, h, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private def liftSet (A : Mat r) (S : Finset (Vec r)) : Finset (Point r) :=
  univ.filter fun p => p.val.1 ∈ S ∧ p.val.2 = mv A p.val.1

private theorem mem_lift {A : Mat r} {S : Finset (Vec r)} {p : Point r} :
    p ∈ liftSet A S ↔ p.val.1 ∈ S ∧ p.val.2 = mv A p.val.1 := by
  simp [liftSet]

private def liftPoint (A : Mat r) {x : Vec r} (hx : x ≠ 0) : Point r :=
  ⟨(x, mv A x), fun e => hx (congrArg Prod.fst e)⟩

private theorem lift_counted (A : Mat r) {S : Finset (Vec r)} (hS : S ∈ spanning r m) :
    liftSet A S ∈ independent (graph r) univ m := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
  refine (mem_independent (graph r)).mpr ⟨subset_univ _, ?_, ?_⟩
  · rw [← hcard]
    refine card_bij (fun p _ => p.val.1) (fun p hp => (mem_lift.mp hp).1) ?_ ?_
    · intro p hp q hq e
      exact Subtype.ext (Prod.ext e (by rw [(mem_lift.mp hp).2, (mem_lift.mp hq).2, e]))
    · intro x hx
      exact ⟨liftPoint A (mem_erase.mp (hsub hx)).1, mem_lift.mpr ⟨hx, rfl⟩, rfl⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro p hp q hq _ hadj
    change form (p.val.1, p.val.2) (q.val.1, q.val.2) = 1 at hadj
    rw [(mem_lift.mp hp).2, (mem_lift.mp hq).2, isotropic] at hadj
    exact zero_ne_one hadj

private theorem project_lift {A B : Mat r} {S T : Finset (Vec r)}
    (hS : S ∈ spanning r m) (e : liftSet A S = liftSet B T) {x : Vec r} (hx : x ∈ S) :
    x ∈ T ∧ mv A x = mv B x := by
  have hsub := (mem_powersetCard.mp (mem_filter.mp hS).1).1
  have hp : liftPoint A (mem_erase.mp (hsub hx)).1 ∈ liftSet A S := mem_lift.mpr ⟨hx, rfl⟩
  rw [e] at hp
  exact mem_lift.mp hp

private theorem recover {A B : Mat r} {S T : Finset (Vec r)}
    (hS : S ∈ spanning r m) (e : liftSet A S = liftSet B T) : A = B := by
  funext p
  refine Sym2.inductionOn p fun i j => ?_
  have hs : Spans S := (mem_filter.mp hS).2
  have row := hs (fun k => A s(i, k) - B s(i, k)) (by
    intro x hx
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (project_lift hS e hx).2 i))
  exact sub_eq_zero.mp (congrFun row j)

theorem independent_lower (r m : ℕ) :
    2^(r*(r+1)/2) * (spanning r m).card ≤ iSets (graph r) m := by
  have hcard : (univ : Finset (Mat r)).card = 2^(r*(r+1)/2) := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Sym2.card, Fintype.card_fin,
      Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (r+1)]
  rw [← hcard, ← card_product]
  unfold iSets count
  refine card_le_card_of_injOn (fun p => liftSet p.1 p.2) ?_ ?_
  · rintro ⟨A, S⟩ h
    exact lift_counted A (mem_product.mp h).2
  · rintro ⟨A, S⟩ h ⟨B, T⟩ k e
    have hS : S ∈ spanning r m := (mem_product.mp h).2
    have hT : T ∈ spanning r m := (mem_product.mp k).2
    change liftSet A S = liftSet B T at e
    exact Prod.ext (recover hS e) (Subset.antisymm
      (fun _ hx => (project_lift hS e hx).1)
      (fun _ hx => (project_lift hT e.symm hx).1))

end Ramsey.Binary
