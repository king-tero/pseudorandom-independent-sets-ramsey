import Ramsey.Trace
import Ramsey.LeastEigen
import Ramsey.ExponentBound
import Ramsey.Gaussian
import Ramsey.Absorb
import Ramsey.CoverCount

/-! An explicit comparison at the log-squared scale. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d m : ℕ}
    {lam c t a : ℝ}


private theorem big_degree_bound (hd : regular G d) (hs : spectral G lam)
    (h₁ : 1 < log (Fintype.card V)) (ha : a < t) (ht : 0 < t) (hc : t < c)
    (hlarge : 2/(t-a) ≤ log (Fintype.card V)) (hl : log (Fintype.card V)^2 < lam)
    (hld : lam < d) (hcost : transitionConstant ((d:ℝ)/Fintype.card V) ≤ a)
    (hm : c * ((Fintype.card V:ℝ)/(d+1)) * log (Fintype.card V)^2 / log (log (Fintype.card V)) ≤ m) :
    (m.factorial:ℝ) * iSets G m ≤
      2^m * ((Fintype.card V * lam / (d+1)) * log (Fintype.card V)^(t/c))^m := by
  let M : ℝ := Fintype.card V
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hl₁ : 1 < lam := by nlinarith
  have hlp : 0 < lam := by linarith
  have hp : 0 < d := Nat.cast_pos.mp (hlp.trans hld)
  have hlt := degree_lt hd
  have hdm : (d:ℝ)+1 ≤ M := by unfold M; exact_mod_cast Nat.succ_le_of_lt hlt
  obtain ⟨μ,hμ,hμ'⟩ := least_exists hd hp hlp hs
  have hg := gaussian hd hp hμ hμ' hlt m 0
  dsimp only at hg
  rw [neg_zero, Real.exp_zero, one_add_one_eq_two, add_zero] at hg
  have hE := exponent_bound h₁ ha ht hc hlarge hdm hl hld (trace_bound hd hs)
    hcost rfl rfl rfl hm
  have hR : M*lam/(d+lam) ≤ M*lam/(d+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hpos := zero_lt_one.trans h₁
  refine ((div_le_iff₀ (by positivity)).mp hg).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (2:ℝ)^m))
    (pow_le_pow_left₀ (by positivity) hR m) (by positivity) (by positivity)).trans_eq ?_
  unfold M
  rw [mul_pow (_ / _)]
  ring


private theorem small_degree_bound (G : SimpleGraph V) (m : ℕ)
    (h₁ : 1 < log (Fintype.card V)) (ht : 0 < t) (hc : t < c)
    (hl : log (Fintype.card V)^2 < lam) (hld : (d:ℝ) ≤ lam) :
    (m.factorial:ℝ) * iSets G m ≤
      2^m * ((Fintype.card V * lam / (d+1)) * log (Fintype.card V)^(t/c))^m := by
  have hlp : 1 < lam := by nlinarith
  have htriv := trivial_count (independent G univ m)
    (fun _ h => ((mem_independent G).mp h).2.1)
  rw [mul_comm] at htriv
  rw [← mul_pow]
  refine htriv.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hcp : 0 < c := ht.trans hc
  have hr := Real.one_le_rpow h₁.le (show 0 ≤ t/c by positivity)
  rw [← mul_assoc]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hr)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show (d:ℝ)+1 ≤ 2*lam by linarith)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

private theorem ratio_bound {L M : ℝ} (hL : 1 < L) (hM : 0 < M) (hlam : 0 < lam)
    (hc : 0 < c) (hm0 : 0 < m)
    (hm : c * (M/(d+1)) * L^2 / log L ≤ m) :
    2 * exp 1 ^ 2 * 1 * ((M*lam/(d+1)) * L^(t/c)) / m / (lam/L) ≤
      (2 * exp 1 ^ 2/c) * (log L / L^(1-t/c)) := by
  have hL0 := zero_lt_one.trans hL
  have hlog := log_pos hL
  rw [Real.rpow_sub hL0, Real.rpow_one]
  have hx := (div_le_iff₀ hlog).mp hm
  calc
    _ = (2 * exp 1 ^ 2/c) * (L^(t/c)/L) *
        (c * (M/(d+1)) * L^2 / m) := by field_simp
    _ ≤ (2 * exp 1 ^ 2/c) * (L^(t/c)/L) * log L := by
      refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
      exact hx.trans_eq (mul_comm _ _)
    _ = _ := by field_simp

theorem transition_bound (hd : regular G d) (hs : spectral G lam)
    (h₁ : 1 < log (Fintype.card V)) (ha : a < t) (ht : 0 < t) (hc : t < c)
    (hlarge : 2/(t-a) ≤ log (Fintype.card V)) (hl : log (Fintype.card V)^2 < lam)
    (hcost : lam < d → transitionConstant ((d:ℝ)/Fintype.card V) ≤ a)
    (hm : m = testSize c (Fintype.card V) d) :
    (iSets G m:ℝ)^((m:ℝ)⁻¹) / (lam / log (Fintype.card V)) ≤
      (2 * exp 1 ^ 2/c) * (log (log (Fintype.card V)) / log (Fintype.card V)^(1-t/c)) := by
  have hL0 := zero_lt_one.trans h₁
  have hlog := log_pos h₁
  have hM : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam := (sq_nonneg _).trans_lt hl
  have hcp := ht.trans hc
  have hsz : c * ((Fintype.card V:ℝ)/(d+1)) * log (Fintype.card V)^2 /
      log (log (Fintype.card V)) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm0 : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hsz)
  let R := ((Fintype.card V:ℝ)*lam/(d+1))*log (Fintype.card V)^(t/c)
  have hbound : (m.factorial:ℝ) * iSets G m ≤ 2^m * R^m := by
    rcases lt_or_ge lam d with hld | hld
    · exact big_degree_bound hd hs h₁ ha ht hc hlarge hl hld (hcost hld) hsz
    exact small_degree_bound G m h₁ ht hc hl hld
  have hr : 0 < R := by unfold R; positivity
  have hu := final_count (M:=0) (K:=0) (H:=0) (C:=1) hm0 le_rfl hr
    (by simp) (I := iSets G m) (by simpa using hbound)
  have hv := Real.rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ (m:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) hm0.ne'] at hv
  exact (div_le_div_of_nonneg_right hv (by positivity)).trans
    (ratio_bound h₁ hM hlam hcp hm0 hsz)

end Ramsey

