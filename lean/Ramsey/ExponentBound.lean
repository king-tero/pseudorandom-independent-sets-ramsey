import Ramsey.Universal

/-! A uniform estimate for the cost of the Gaussian term. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {D M L b H lam : ℝ}


theorem transition_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    transitionConstant p ≤ 1/8 := by
  have he := Real.log_le_sub_one_of_pos (sub_pos.mpr hp')
  have hb : 0 < -log (1-p) := by linarith
  rw [transitionConstant, div_le_iff₀ (by positivity)]
  linarith

private theorem log_parameters (hd : 0 < D) (hdm : D+1 ≤ M) (hl : 0 < lam)
    (hld : lam < D) (htr : D*(1-D/M) ≤ lam^2)
    (hb : b = -log (1-D/M)) (hlm : L = log M) (hh : H = log (D/lam)) :
    0 < D/M ∧ D/M ≤ b ∧ b ≤ L ∧ 0 ≤ H ∧ H ≤ (L+b)/2 := by
  have hm : 0 < M := by linarith
  have hp : 0 < D/M := by positivity
  have hq : 0 < 1-D/M := sub_pos.mpr ((div_lt_one hm).mpr (by linarith))
  have hlog := log_le_sub_one_of_pos hq

  have hmin : M⁻¹ ≤ 1-D/M := by
    rw [← one_div]
    field_simp
    linarith
  have hlb := log_le_log (inv_pos.mpr hm) hmin
  rw [log_inv] at hlb
  have hτ := log_le_log (mul_pos hd hq) htr
  rw [log_mul hd.ne' hq.ne', log_pow, Nat.cast_ofNat] at hτ
  have hD := log_le_log hd (show D ≤ M by linarith)
  rw [log_div hd.ne' hl.ne'] at hh
  have h₀ := log_le_log hl hld.le
  exact ⟨hp,by linarith,by linarith,by linarith,by linarith⟩


private theorem cost_bound (hdm : D+1 ≤ M) (hl : 1 ≤ L) (hD : L^2 ≤ D)
    (h₀ : 0 < D/M) (hp : D/M ≤ b) (hb : b ≤ L)
    (hh : 0 ≤ H) (hh' : H ≤ (L+b)/2) :
    ((D+1)/M)*((H+b/2)^2/(2*b)) ≤ (D/M)/(8*b)*L^2 + 2*L := by
  have hL : 0 < L := by linarith
  have hdp : 0 < D := by nlinarith
  have hm : 0 < M := by linarith
  have hbp := h₀.trans_le hp
  have he : (H+b/2)^2/(2*b) ≤ L^2/(8*b)+L := by
    have hw := pow_le_pow_left₀ (by positivity : 0 ≤ H+b/2)
      (show H+b/2 ≤ L/2+b by linarith) 2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hb hbp.le]
  have he1 : L^2/(8*b)/M ≤ 1 := by
    field_simp
    linarith [(div_le_iff₀ hm).mp hp]
  have he2 : (D+1)/M * L ≤ L := mul_le_of_le_one_left hL.le ((div_le_one hm).mpr hdm)
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ (D+1)/M by positivity)).trans ?_
  rw [mul_add, show (D+1)/M * (L^2/(8*b)) =
    (D/M)/(8*b)*L^2 + L^2/(8*b)/M by ring]
  linarith


theorem exponent_bound {c a t : ℝ} {m : ℕ}
    (h₁ : 1 < L) (ha : a < t) (ht : 0 < t) (hc : t < c)
    (hlarge : 2/(t-a) ≤ L) (hdm : D+1 ≤ M) (hl : L^2 < lam) (hld : lam < D)
    (htr : D*(1-D/M) ≤ lam^2) (hcost : transitionConstant (D/M) ≤ a)
    (hb : b = -log (1-D/M)) (hlm : L = log M) (hh : H = log (D/lam))
    (hm : c * (M/(D+1)) * L^2 / log L ≤ m) :
    exp ((H+b/2)^2/(2*b)) ≤ (L^(t/c))^m := by
  have hL := zero_lt_one.trans h₁
  have hlam := lt_trans (by positivity : 0 < L^2) hl
  have hdp := hlam.trans hld
  have hM : 0 < M := by linarith
  have hcp := ht.trans hc
  have hlog := log_pos h₁
  obtain ⟨h₀,hp,hbL,hH,hH'⟩ := log_parameters hdp hdm hlam hld htr hb hlm hh
  have he := cost_bound hdm h₁.le (hl.trans hld).le h₀ hp hbL hH hH'
  rw [transitionConstant, ← hb] at hcost
  have he' : (D+1)/M*((H+b/2)^2/(2*b)) ≤ t*L^2 := by
    have h₂ := (div_le_iff₀ (sub_pos.mpr ha)).mp hlarge
    linarith only [he, mul_le_mul_of_nonneg_right h₂ hL.le,
      mul_le_mul_of_nonneg_right hcost (sq_nonneg L)]
  rw [Real.rpow_def_of_pos hL, ← Real.exp_nat_mul, Real.exp_le_exp]
  apply (mul_le_mul_iff_right₀ (show 0 < (D+1)/M by positivity)).mp
  refine he'.trans ?_
  have hscaled := mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog).mp hm)
    (show 0 ≤ (D+1)/M * (t/c) by positivity)
  convert hscaled using 1
  · field_simp
  · ring

end Ramsey

