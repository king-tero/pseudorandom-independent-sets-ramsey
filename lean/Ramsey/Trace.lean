import Ramsey.Basic

/-! A column of the centred adjacency matrix bounds the spectral parameter from below. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} {lam : ℝ}

theorem degree_lt (hd : regular G d) : d < Fintype.card V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← hd x, ← card_univ]
  apply card_lt_card
  exact (Finset.ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨x,mem_univ _,by simp [nbr]⟩

omit [Nonempty V] in
private theorem indicator_square (S : Finset V) (a : ℝ) :
    (∑ x, ((if x ∈ S then (1:ℝ) else 0) - a)^2) =
       S.card * (1 - 2*a) + Fintype.card V * a^2 := by
  calc
    _ = ∑ x, ((if x ∈ S then 1-2*a else 0)+a^2) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
        card_univ, nsmul_eq_mul, nsmul_eq_mul]

theorem trace_bound (hd : regular G d) (hs : spectral G lam) :
    (d:ℝ)*(1 - (d:ℝ)/Fintype.card V) ≤ lam^2 := by
  obtain ⟨x⟩ := ‹Nonempty V›
  let M := (Fintype.card V:ℝ)
  have hm : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let f (y : V) : ℝ := (if y ∈ ({x}:Finset V) then 1 else 0) - 1/M
  have hz : ∑ y, f y = 0 := by
    unfold f
    rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_singleton,
      sum_const, nsmul_eq_mul, card_univ]
    change 1 - M*(1/M) = 0
    field_simp
    ring
  have he (y : V) :
      action G f y = (if y ∈ nbr G univ x then (1:ℝ) else 0) - (d:ℝ)/M := by
    unfold action f
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hd]
    simp [nbr, G.adj_comm x y, div_eq_mul_inv]
  have hb := hs f hz
  simp_rw [he] at hb
  rw [indicator_square, hd] at hb
  have h₁ : ∑ y, (f y)^2 ≤ 1 := by
    unfold f
    rw [indicator_square, card_singleton, Nat.cast_one]
    change 1 * (1 - 2*(1/M)) + M*(1/M)^2 ≤ 1
    field_simp
    linarith
  have h₂ := hb.trans (mul_le_of_le_one_right (sq_nonneg lam) h₁)
  refine le_trans (le_of_eq ?_) h₂
  change (d:ℝ)*(1-d/M) = d*(1 - 2*(d/M)) + M*((d:ℝ)/M)^2
  field_simp
  ring

end Ramsey

