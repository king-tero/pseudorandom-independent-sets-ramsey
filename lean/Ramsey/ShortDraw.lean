import Ramsey.ShortStep
import Ramsey.Deviation

/-! Light vertices and the loss in one draw. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} {G : SimpleGraph V} {M Q C W : ℝ} {n k : ℕ}


def exceptionalDraws (G : SimpleGraph V) (U : Finset V) (Q W : ℝ) : Finset V :=
  U.filter fun x => W * exp (-1/(2*Q)) < ((residual G U x).card:ℝ)

theorem residual_le (G : SimpleGraph V) (U : Finset V) (x : V) :
    (residual G U x).card + (nbr G U x).card ≤ U.card := by
  have hs : residual G U x ⊆ U \ nbr G U x :=
    sdiff_subset_sdiff (erase_subset x U) (subset_refl _)
  exact (Nat.add_le_add_right (card_le_card hs) _).trans_eq
    (card_sdiff_add_card_eq_card (filter_subset _ _))

private theorem exceptional_light [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (hu : (U.card:ℝ) ≤ W) : exceptionalDraws G U Q W ⊆ light G Q U := by
  intro x hx
  have he := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hd : ((residual G U x).card:ℝ) + (nbr G U x).card ≤ U.card := by
    exact_mod_cast residual_le G U x
  have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/(2*Q)))
    (Nat.cast_nonneg (α:=ℝ) U.card)
  have hh := (mul_le_mul_of_nonneg_right hu (exp_pos (-1/(2*Q))).le).trans_lt he
  rw [show (U.card:ℝ) * (-1/(2*Q) + 1) = U.card - (U.card:ℝ)/(2*Q) by ring] at hl
  linarith


private theorem fraction {u : ℝ} (hm : 0 < M) (hq : 0 < Q) (hC : 0 < C)
    (hw : M * exp ((-n:ℝ)/(2*Q)) ≤ W) (hu : M * exp ((-n:ℝ)/(2*Q)) ≤ u)
    (hc : 8*C*Q*exp (5*(n:ℝ)/(4*Q)) ≤ M) (hk : k+1 ≤ n) :
    4*C*(Q*√(M/Q))^2 / u * (2*exp ((k:ℝ)/(4*Q))) ≤ W := by
  have hW := lt_of_lt_of_le (by positivity) hw
  have huu := lt_of_lt_of_le (by positivity) hu
  have he : 8*C*Q*exp ((k:ℝ)/(4*Q)) ≤ M*exp ((-n:ℝ)/Q) := by
    rw [← div_le_iff₀ (exp_pos _), mul_div_assoc, ← exp_sub]
    refine le_trans ?_ hc
    gcongr
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    field_simp
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ huu]
  refine le_trans ?_ (mul_le_mul hw hu (by positivity) hW.le)
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ M/Q)]
  have hr : exp ((-n:ℝ)/(2*Q))*exp ((-n:ℝ)/(2*Q)) = exp ((-n:ℝ)/Q) := by
    rw [← exp_add]
    congr 1
    ring
  convert mul_le_mul_of_nonneg_left he hm.le using 1
  · field_simp; ring
  · rw [← hr]; ring


private theorem floor_lower (hm : 0 < M) (hq : 0 < Q) (n k : ℕ) :
    M * exp ((-n:ℝ)/(2*Q)) ≤ shortFloor M Q n k := by
  unfold shortFloor
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem few_exceptions [Fintype V] (hv : Variance G Q C (√(M/Q))) (U : Finset V)
    (hm : 0 < M) (hq : 0 < Q) (hC : 0 < C) (hw : shortFloor M Q n (k+1) ≤ W)
    (hs : (U.card:ℝ) ≤ W) (hc : 8*C*Q*exp (5*(n:ℝ)/(4*Q)) ≤ M) (hk : k+1 ≤ n) :
    ((exceptionalDraws G U Q W).card:ℝ) * (2*exp ((k:ℝ)/(4*Q))) ≤ W := by
  have hW := (floor_lower hm hq n (k+1)).trans hw
  rcases (exceptionalDraws G U Q W).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    exact (by positivity : 0 ≤ M * exp ((-n:ℝ)/(2*Q))).trans hW
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have hu : M*exp ((-n:ℝ)/(2*Q)) ≤ U.card := by
    have hr : ((residual G U x).card:ℝ) ≤ U.card := by
      exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) (residual_le G U x))
    refine le_trans ?_ (hx'.le.trans hr)
    apply le_trans (floor_lower hm hq n k)
    rw [floor_step hq n k]
    gcongr
  have h1 : ((exceptionalDraws G U Q W).card:ℝ) ≤ (light G Q U).card :=
    Nat.cast_le.mpr (card_le_card (exceptional_light G U hs))
  refine le_trans ?_ (fraction hm hq hC hW hu hc hk)
  exact mul_le_mul_of_nonneg_right (h1.trans (light_bound hv hq U ⟨x,hx⟩)) (by positivity)

end Ramsey

