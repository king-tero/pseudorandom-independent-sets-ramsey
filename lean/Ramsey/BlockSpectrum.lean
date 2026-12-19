import Ramsey.Basic

/-! A spectral bound from the common-neighbour counts of an equivalence relation. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V]

private theorem block_nonneg (r : V → V → Prop) [DecidableRel r] (he : Equivalence r) (f : V → ℝ) :
    0 ≤ ∑ x, f x * ∑ y, if r x y then f y else 0 := by
  let S : Setoid V := ⟨r, he⟩
  let q := Quotient.mk S
  let _ : Fintype (Quotient S) := Fintype.ofSurjective q Quotient.mk_surjective
  have hq (x y : V) : q y = q x ↔ r x y := by
    rw [eq_comm]
    exact Quotient.eq
  rw [← sum_fiberwise univ q]
  refine sum_nonneg fun a _ => ?_
  refine (sq_nonneg (∑ x with q x = a, f x)).trans_eq ?_
  rw [sq, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' : q x = a := (mem_filter.mp hx).2
  simp only [sum_filter, ← hx', hq]

theorem action_energy [DecidableEq V] (G : SimpleGraph V) (f : V → ℝ) :
    (∑ z, (action G f z)^2) =
      ∑ x, f x * ∑ y, ((nbr G univ x ∩ nbr G univ y).card : ℝ) * f y := by
  simp only [action, nbr, sum_filter, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← filter_and, ← sum_boole, sum_mul, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [G.adj_comm z x, G.adj_comm z y]
  by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [hx, hy]

theorem block_spectrum [DecidableEq V] {G : SimpleGraph V} {d c : ℕ} (r : V → V → Prop)
    [DecidableRel r] (he : Equivalence r) (hd : regular G d)
    (hp : ∀ x y : V, x ≠ y → (nbr G univ x ∩ nbr G univ y).card = if r x y then 0 else c) :
    spectral G (Real.sqrt d) := by
  intro f hf
  have entry (x y : V) :
      ((nbr G univ x ∩ nbr G univ y).card : ℝ) * f y =
        (if x = y then (d:ℝ) * f y else 0) + c * f y -
          c * (if r x y then f y else 0) := by
    by_cases hxy : x = y
    · subst y
      simp [hd x, he.refl]
    by_cases h : r x y <;> simp [hp x y hxy, hxy, h]
  have row (x : V) :
      (∑ y, ((nbr G univ x ∩ nbr G univ y).card : ℝ) * f y) =
        d * f x - c * ∑ y, if r x y then f y else 0 := by
    simp only [entry, sum_sub_distrib, sum_add_distrib, Fintype.sum_ite_eq, ← mul_sum,
      hf, mul_zero, add_zero]
  rw [action_energy, Real.sq_sqrt (by positivity)]
  calc
    _ = (d : ℝ) * (∑ x, (f x)^2) -
        c * ∑ x, f x * ∑ y, if r x y then f y else 0 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [row]
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (block_nonneg r he f))

end Ramsey
