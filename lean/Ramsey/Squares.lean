import Ramsey.Colours

/-! Induced edge bounds and pruning for two graphs without four-cycles. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type} {G H : SimpleGraph V}

private theorem degree_squares (hf : FourFree G) (U : Finset V) :
    (∑ x ∈ U, ((nbr G U x).card : ℝ)^2) ≤ 2 * (U.card : ℝ)^2 := by
  let f (x y : V) : ℝ := if G.Adj x y then 1 else 0
  have hpair (y z : V) :
      (∑ x ∈ U, f x y * f x z) ≤ 1 + if y = z then (U.card : ℝ) else 0 := by
    let I := U.filter fun x => G.Adj x y ∧ G.Adj x z
    have hcount : (∑ x ∈ U, f x y * f x z) = (I.card : ℝ) := by
      unfold I
      rw [← sum_boole]
      refine sum_congr rfl fun x _ => ?_
      by_cases hy : G.Adj x y <;> by_cases hz : G.Adj x z <;> simp [f, hy, hz]
    rw [hcount]
    by_cases h : y = z
    · have hi : (I.card : ℝ) ≤ U.card := Nat.cast_le.mpr (card_filter_le _ _)
      simp only [h, ↓reduceIte]
      linarith
    have hi : I.card ≤ 1 := by
      refine card_le_one.mpr fun x hx t ht => ?_
      obtain ⟨_, hxy, hxz⟩ := mem_filter.mp hx
      obtain ⟨_, hty, htz⟩ := mem_filter.mp ht
      exact hf y z h x t hxy.symm hxz.symm hty.symm htz.symm
    simp only [h, ↓reduceIte, add_zero]
    exact_mod_cast hi
  have hdeg (x : V) : ((nbr G U x).card : ℝ) = ∑ y ∈ U, f x y := by
    simp only [nbr, f, sum_boole]
  simp only [hdeg, sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ U, 2 * (U.card : ℝ) := by
      refine sum_le_sum fun y hy => ?_
      rw [sum_comm]
      refine (sum_le_sum (fun z _ => hpair y z)).trans_eq ?_
      rw [sum_add_distrib, sum_ite_eq]
      simp [hy, two_mul]
    _ = _ := by simp; ring

theorem square_arcs (hf : FourFree G) (U : Finset V) :
    arcs G U ≤ 2 * U.card * Real.sqrt U.card := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) (fun x => ((nbr G U x).card : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (degree_squares hf U) (by positivity)).trans ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) U.card) 3]

private theorem in_nbr {U : Finset V} {x y : V} :
    y ∈ nbr G U x ↔ y ∈ U ∧ G.Adj x y := mem_filter

theorem two_arcs (hf : FourFree G) (hh : FourFree H) (U : Finset V) :
    arcs (G ⊔ H) U ≤ 4 * U.card * Real.sqrt U.card := by
  calc
    _ ≤ arcs G U + arcs H U := by
      unfold arcs
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have hsub : nbr (G ⊔ H) U x ⊆ nbr G U x ∪ nbr H U x := by
        intro y hy
        obtain ⟨hyU, hxy⟩ := in_nbr.mp hy
        exact mem_union.mpr ((SimpleGraph.sup_adj G H x y).mp hxy |>.imp
          (fun h => in_nbr.mpr ⟨hyU, h⟩) (fun h => in_nbr.mpr ⟨hyU, h⟩))
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by linarith [square_arcs hf U, square_arcs hh U]

theorem prune [Fintype V] [Nonempty V] (hf : FourFree G) (hh : FourFree H) :
    ∃ U : Finset V, (Fintype.card V : ℝ)/2 ≤ U.card ∧
      ∀ x ∈ U, ((nbr (G ⊔ H) U x).card : ℝ) ≤ 8 * Real.sqrt (Fintype.card V) := by
  let n : ℝ := Fintype.card V
  let W := univ.filter fun x => 8 * Real.sqrt n < ((nbr (G ⊔ H) univ x).card : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α := V)
  have hw : (W.card : ℝ) ≤ n/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 8 * Real.sqrt n)
    calc
      _ = ∑ _x ∈ W, 8 * Real.sqrt n := by simp
      _ ≤ ∑ x ∈ W, ((nbr (G ⊔ H) univ x).card : ℝ) :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ arcs (G ⊔ H) univ := sum_le_sum_of_subset_of_nonneg (subset_univ W)
        (fun _ _ _ => by positivity)
      _ ≤ 4 * n * Real.sqrt n := by simpa only [card_univ] using two_arcs hf hh univ
      _ = _ := by ring
  refine ⟨univ \ W, ?_, ?_⟩
  · have htot : ((univ \ W).card : ℝ) + W.card = n := by
      unfold n
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ W)).trans card_univ
    change n/2 ≤ _
    linarith
  · intro x hx
    have hdeg : ((nbr (G ⊔ H) univ x).card : ℝ) ≤ 8 * Real.sqrt n := by
      exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hdeg
    exact fun y hy => in_nbr.mpr ⟨mem_univ _, (in_nbr.mp hy).2⟩

end Ramsey
