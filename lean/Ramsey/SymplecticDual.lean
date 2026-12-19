import Ramsey.Symplectic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.ZMod

/-! Binary coordinates for the symplectic form, using dual coordinates in the second half. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Module
open scoped Classical

namespace Ramsey.Symplectic

private theorem separate {K : Type} [Field K] [Algebra (ZMod 2) K] {h : ℕ}
    (f : K →ₗ[ZMod 2] ZMod 2) (hf : f 1 = 1) {y z : Vec K h}
    (he : ∀ x, f (dot x y) = f (dot x z)) : y = z := by
  have hzero (x : Vec K h) : f (dotProduct x (y-z)) = 0 := by
    rw [dotProduct_sub, map_sub, sub_eq_zero]
    exact he x
  funext i
  by_contra hne
  have hi : (y-z) i ≠ 0 := sub_ne_zero.mpr hne
  have ht := hzero (Pi.single i ((y-z) i)⁻¹)
  rw [single_dotProduct, inv_mul_cancel₀ hi, hf] at ht
  exact one_ne_zero ht

private theorem coordinates {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K] {h n : ℕ}
    (B : Basis (Fin n) (ZMod 2) (Vec K h)) (f : K →ₗ[ZMod 2] ZMod 2) (hf : f 1 = 1) :
    ∃ d : Vec K h ≃ Binary.Vec n, d 0 = 0 ∧
      ∀ x y, (∑ i, B.equivFun x i * d y i) = f (dot x y) := by
  let d (y : Vec K h) : Binary.Vec n := fun i => f (dot (B i) y)
  have he (x y : Vec K h) : (∑ i, B.equivFun x i * d y i) = f (dot x y) := by
    calc
      _ = f (dotProduct (∑ i, B.equivFun x i • B i) y) := by
        rw [sum_dotProduct, map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, map_smul, smul_eq_mul]
        rfl
      _ = _ := by rw [B.sum_equivFun]; rfl
  have hd : Function.Injective d := by
    intro y z hyz
    apply separate f hf
    intro x
    rw [← he, ← he, hyz]
  have hb : Function.Bijective d := (Fintype.bijective_iff_injective_and_card d).mpr
    ⟨hd, Fintype.card_congr B.equivFun.toEquiv⟩
  refine ⟨Equiv.ofBijective d hb, ?_, he⟩
  funext i
  change f (dotProduct (B i) 0) = 0
  rw [dotProduct_zero, map_zero]

theorem dual (K : Type) [Field K] [Fintype K] [CharP K 2] {b : ℕ}
    (hk : Fintype.card K = 2^b) (h : ℕ) :
    ∃ e : Point K h ≃ Binary.Point (b*h), ∀ x y,
      (graph K h).Adj x y → (Binary.graph (b*h)).Adj (e x) (e y) := by
  let _ := ZMod.algebra K 2
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1:K) ≠ 0)
  have hn : finrank (ZMod 2) (Vec K h) = b*h := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := Vec K h)
    unfold Vec at hc
    rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, hk, ← pow_mul] at hc
    exact hc.symm
  let B := finBasisOfFinrankEq (ZMod 2) (Vec K h) hn
  obtain ⟨d, hd, he⟩ := coordinates B f hf
  let E := Equiv.prodCongr B.equivFun.toEquiv d
  have h0 : E 0 = 0 := Prod.ext (map_zero B.equivFun) hd
  have hnz (x : Space K h) : x ≠ 0 ↔ E x ≠ 0 := by
    rw [← h0, E.injective.ne_iff]
  refine ⟨E.subtypeEquiv hnz, ?_⟩
  intro x y hxy
  change Binary.form (B.equivFun x.val.1, d x.val.2) (B.equivFun y.val.1, d y.val.2) = 1
  change dot x.val.1 y.val.2 + dot y.val.1 x.val.2 = 1 at hxy
  simp only [Binary.form, sum_add_distrib, mul_comm (d x.val.2 _), he, ← map_add, hxy, hf]

end Ramsey.Symplectic
