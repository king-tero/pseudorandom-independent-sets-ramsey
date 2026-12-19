import Ramsey.Colours
import Ramsey.Setup
import Ramsey.Overlap

/-! The affine polarity graph, its common neighbours and its degree variance. -/

open Finset Real
open scoped Classical
namespace Ramsey

def affine (F : Type) [Field F] : SimpleGraph (F × F) where
  Adj x y := x ≠ y ∧ x.1 * y.1 = x.2 + y.2
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by rw [mul_comm, h.2, add_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem affine_free (F : Type) [Field F] : FourFree (affine F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ hxy ⟨e, f⟩ ⟨g, h⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨_, h₃⟩ ⟨_, h₄⟩
  change a * e = b + f at h₁
  change c * e = d + f at h₂
  change a * g = b + h at h₃
  change c * g = d + h at h₄
  have hac : a ≠ c := by
    rintro rfl
    exact hxy (Prod.ext rfl (add_right_cancel (h₁.symm.trans h₂)))
  have heg : e = g := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hac)
    rw [sub_mul, sub_mul, h₁, h₂, h₃, h₄]
    ring
  rw [heg] at h₁
  exact Prod.ext heg (add_left_cancel (h₁.symm.trans h₃))

theorem four_common {V : Type} [Fintype V] {G : SimpleGraph V} (hf : FourFree G)
    (A : Finset V) (ha : A.card = 2) : (common G A).card ≤ 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp ha
  refine card_le_one.mpr fun z hz t ht => ?_
  have h₁ := (mem_filter.mp hz).2
  have h₂ := (mem_filter.mp ht).2
  exact hf x y hxy z t (h₁ x (by simp)) (h₁ y (by simp)) (h₂ x (by simp)) (h₂ y (by simp))

private theorem affine_degree {F : Type} [Field F] [Fintype F] (x : F × F) :
    (Fintype.card F : ℝ) - 1 ≤ (nbr (affine F) univ x).card ∧
    ((nbr (affine F) univ x).card : ℝ) ≤ Fintype.card F := by
  let W := univ.filter fun y : F × F => x.1 * y.1 = x.2 + y.2
  have hw : W.card = Fintype.card F := by
    rw [← card_univ]
    refine card_bij (fun y _ => y.1) (fun _ _ => mem_univ _) ?_ ?_
    · intro y hy z hz he
      have h := (mem_filter.mp hy).2
      rw [he] at h
      exact Prod.ext he (add_left_cancel (h.symm.trans (mem_filter.mp hz).2))
    · intro c _
      refine ⟨(c, x.1*c - x.2), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      dsimp
      ring
  have he : nbr (affine F) univ x = W.erase x := by
    ext y
    simp only [nbr, W, mem_filter, mem_erase, mem_univ, true_and]
    exact and_congr (ne_comm : x ≠ y ↔ y ≠ x) Iff.rfl
  rw [he, ← hw]
  refine ⟨?_, Nat.cast_le.mpr card_erase_le⟩
  by_cases hx : x ∈ W
  · have hh := card_erase_add_one hx
    rw [sub_le_iff_le_add]
    exact_mod_cast hh.ge
  · rw [erase_eq_of_notMem hx]
    linarith

variable {V : Type} [Fintype V]

private theorem incidence_sum (G : SimpleGraph V) (U : Finset V) :
    ∑ y, ((nbr G U y).card : ℝ) = ∑ x ∈ U, ((nbr G univ x).card : ℝ) := by
  simp only [nbr, ← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm y x]

private theorem incidence_sq (G : SimpleGraph V) (U : Finset V) :
    ∑ y, ((nbr G U y).card : ℝ)^2 =
      ∑ x ∈ U, ∑ z ∈ U, ((common G {x,z}).card : ℝ) := by
  simp only [nbr, common, ← sum_boole, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  simp [G.adj_comm y x, G.adj_comm y z, ite_and]

private theorem second_bound {G : SimpleGraph V} (hf : FourFree G) {q : ℝ}
    (hd : ∀ x, ((nbr G univ x).card : ℝ) ≤ q) (U : Finset V) :
    ∑ y, ((nbr G U y).card : ℝ)^2 ≤ q * U.card + (U.card : ℝ)^2 := by
  rw [incidence_sq]
  calc
    _ ≤ ∑ _x ∈ U, (q + (U.card : ℝ)) := by
      refine sum_le_sum fun x hx => ?_
      calc
        _ ≤ ∑ z ∈ U, ((if x = z then q else 0) + 1) := by
          refine sum_le_sum fun z _ => ?_
          by_cases h : x = z
          · subst z
            have he : common G {x, x} = nbr G univ x := by
              ext v
              simp [common, nbr]
            rw [he, ite_eq_left rfl]
            exact (hd x).trans (le_add_of_nonneg_right zero_le_one)
          · rw [ite_eq_right h, zero_add]
            exact_mod_cast four_common hf {x, z} (by simp [h])
        _ = _ := by simp [sum_add_distrib, hx]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private theorem moment_bound {q u A B : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (hu' : u ≤ q^2)
    (ha : (q-1)*u ≤ A) (hb : B ≤ q*u + u^2) :
    B - A * (2*(u/q)) + q^2 * (u/q)^2 ≤ 4*q*u := by
  have hc : u^2/q ≤ q*u := by
    rw [div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_right hu' hu]
  calc
    _ ≤ (q*u + u^2) - (q-1)*u * (2*(u/q)) + q^2 * (u/q)^2 := by
      have hm := mul_le_mul_of_nonneg_right ha (show 0 ≤ 2*(u/q) by positivity)
      linarith
    _ = q*u + 2*(u^2/q) := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_nonneg hq.le hu]

theorem affine_variance (F : Type) [Field F] [Fintype F] :
    Variance (affine F) (Fintype.card F) 4 (Real.sqrt (Fintype.card F)) := by
  intro U
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q; positivity
  have hN : (Fintype.card (F × F) : ℝ) = q^2 := by
    rw [Fintype.card_prod, Nat.cast_mul, pow_two]
  have hu : (U.card : ℝ) ≤ q^2 := (Nat.cast_le.mpr (card_le_univ U)).trans_eq hN
  have h₁ : (q-1) * U.card ≤ ∑ y, ((nbr (affine F) U y).card : ℝ) := by
    rw [incidence_sum]
    calc
      _ = ∑ _x ∈ U, (q - 1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun x _ => (affine_degree x).1
  have h₂ := second_bound (q := q) (affine_free F) (fun x => (affine_degree x).2) U
  rw [Real.sq_sqrt hq.le]
  change (∑ y, (((nbr (affine F) U y).card : ℝ) - U.card/q)^2) ≤ 4*q*U.card
  simp_rw [show ∀ x : ℝ, (x - U.card/q)^2 =
    x^2 - x * (2*(U.card/q)) + (U.card/q)^2 from fun x => by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, card_univ, hN]
  exact moment_bound hq (Nat.cast_nonneg _) hu h₁ h₂

end Ramsey
