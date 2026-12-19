import Ramsey.DenseSharp
import Ramsey.DenseProduct
import Ramsey.Profile

/-! Sharpness of both branches of the ordered logarithmic profile. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter
open scoped Topology
namespace Dense
variable {s : ℕ}


theorem rank_fraction (hs : 2 ≤ s) :
    Tendsto (fun r : ℕ => (r:ℝ)/log (M s r)) atTop (𝓝 (1/(2*log s))) := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hlog := log_pos hs'
  have ht : Tendsto (fun r => (M s r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (unbounded_order hs)
  have he := (ht.inv_tendsto_atTop.const_add 1).log (by norm_num)
  rw [add_zero,log_one] at he
  have hu := ((he.div_atTop (tendsto_log_atTop.comp ht)).const_add 1).div_const (2*log s)
  rw [add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with r hr
  have hp := zero_lt_one.trans hr
  have hl := log_pos hr
  have hx : (M s r:ℝ)+1 = (s:ℝ)^(2*r) := by
    exact_mod_cast (show M s r+1 = s^(2*r) by
      rw [M,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))])
  have hq : 1 + (M s r:ℝ)⁻¹ = (s:ℝ)^(2*r) / M s r := by rw [← hx]; field_simp
  change (1 + log (1+(M s r:ℝ)⁻¹)/log (M s r)) / (2*log s) = _
  rw [hq,log_div (by positivity) hp.ne',log_pow,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem lambda_exponent (hs : 2 ≤ s) :
    Tendsto (fun r : ℕ => log (lam s r) / log (M s r)) atTop (𝓝 (1/2)) := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hsp := log_pos hs'
  have hp : 0 < p s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs')
  have ht : Tendsto (fun r => log (M s r)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (unbounded_order hs))
  have h := ((tendsto_const_nhds (x := log (p s))).div_atTop ht).add
    ((rank_fraction hs).mul_const (log s))
  rw [zero_add, show 1/(2*log s)*log s = 1/2 by field_simp] at h
  refine h.congr (fun r => ?_)
  rw [lam, log_mul hp.ne' (by positivity),log_pow]
  ring

private theorem sample_room (hs : 2 ≤ s) {m : ℕ → ℕ} {τ : ℝ}
    (hm : Tendsto (fun r => (m r:ℝ) / log (M s r)) atTop (𝓝 τ)) :
    ∀ᶠ r in atTop, 2 * m r ≤ s^r := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hsp := log_pos hs'
  have hratio := (tendsto_pow_const_div_const_pow_of_one_lt 1 hs').const_mul
    (4*(|τ|+1)*log s)
  rw [mul_zero] at hratio
  filter_upwards [eventually_ge_atTop 1, hratio.eventually (gt_mem_nhds zero_lt_one),
    hm.eventually (gt_mem_nhds (show τ < |τ|+1 by linarith [le_abs_self τ]))] with r hr he hu
  obtain ⟨hl,hL⟩ := log_scale hs hr
  have hp := lt_of_lt_of_le (by positivity : 0 < (r:ℝ)*log s) hl
  rw [pow_one, ← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at he
  have hx := ((div_lt_iff₀ hp).mp hu).trans_le
    (mul_le_mul_of_nonneg_left hL (show 0 ≤ |τ|+1 by positivity))
  have : 2*(m r:ℝ) ≤ (s:ℝ)^r := by linarith
  exact_mod_cast this


private def lowerRate (σ x y z : ℝ) :=
  x*(y*σ-log 2*z) + min x y * ((y-(min x y - z)/2)*σ)

private theorem lower_eval {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    lowerRate σ τ (1/(2*σ)) 0 = profile σ τ := by
  unfold lowerRate profile
  split
  · rename_i h
    rw [min_eq_left h]
    field_simp
    ring
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    field_simp
    ring

private theorem lower_limit (hs : 2 ≤ s) {m : ℕ → ℕ} {τ : ℝ}
    (hm : Tendsto (fun r => (m r:ℝ)/log (M s r)) atTop (𝓝 τ)) :
    Tendsto (fun r => lowerRate (log s) (m r/log (M s r)) (r/log (M s r)) (1/log (M s r)))
      atTop (𝓝 (profile (log s) τ)) := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have ht : Tendsto (fun r => log (M s r)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (unbounded_order hs))
  have hL := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop ht
  have h := rank_fraction hs
  have hmin := hm.min h
  rw [← lower_eval (log_pos hs') τ]
  exact (hm.mul ((h.mul_const (log s)).sub (hL.const_mul (log 2)))).add
    (hmin.mul ((h.sub ((hmin.sub hL).div_const 2)).mul_const (log s)))

theorem profile_lower (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = s)
    (hs : 2 ≤ s) {m : ℕ → ℕ} {τ : ℝ}
    (hm : Tendsto (fun r => (m r:ℝ)/log (M s r)) atTop (𝓝 τ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, exp ((profile (log s) τ - ε)*log (M s r)^2) ≤
      ordered (graph K r) univ (m r) := by
  have ht : Tendsto (fun r => log (M s r)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (unbounded_order hs))
  filter_upwards [sample_room hs hm, ht.eventually (eventually_gt_atTop 0),
    (lower_limit hs hm).eventually (lt_mem_nhds (sub_lt_self _ hε))] with r hn hL hx
  refine le_trans ?_ (product_lower K hk hs hn)
  rw [Real.exp_le_exp]
  refine le_trans (mul_le_mul_of_nonneg_right hx.le (sq_nonneg _)) (le_of_eq ?_)
  unfold lowerRate
  rw [min_div_div_right hL.le,Nat.cast_min]
  field_simp

theorem profile_exact (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = s)
    (hs : 2 ≤ s) {m : ℕ → ℕ} {τ : ℝ}
    (hm : Tendsto (fun r => (m r:ℝ)/log (M s r)) atTop (𝓝 τ)) :
    Tendsto (fun r => log (ordered (graph K r) univ (m r))/log (M s r)^2)
      atTop (𝓝 (profile (log s) τ)) := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hp : 0 < p s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs')
  have hp' : p s < 1 := sub_lt_self _ (by positivity)
  have ht : Tendsto (fun r => log (M s r)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (unbounded_order hs))
  have he (r : ℕ) : Fintype.card (Symplectic.Point K r) = M s r := by
    rw [Symplectic.order,hk]; rfl
  have hdata : ∀ᶠ r in atTop, regular (graph K r) (d s r) ∧
      0 < lam s r ∧ spectral (graph K r) (lam s r) := by
    filter_upwards [data K hk hs] with r h
    exact ⟨h.2.1,(sq_nonneg _).trans_lt h.2.2.2,h.2.2.1⟩
  have hb : -log (1-p s) = log s := by rw [p,sub_sub_cancel,one_div,log_inv,neg_neg]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := profile_upper (graph K) hp hp' hdata (m:=m)
    (by simp_rw [he]; exact unbounded_order hs)
    (by simp_rw [he]; exact density hs) (by simp_rw [he]; exact lambda_exponent hs)
    (by simp_rw [he]; exact hm) (half_pos hε)
  simp_rw [he,hb] at hu
  filter_upwards [profile_lower K hk hs hm (half_pos hε),hu,
    ht.eventually (eventually_gt_atTop 0)] with r h1 h2 hl
  have hl2 : 0 < log (M s r)^2 := by positivity
  have hpos := (exp_pos _).trans_le h1
  have hlower := log_le_log (exp_pos _) h1
  have hupper := log_le_log hpos h2
  rw [log_exp] at hlower hupper
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [hε, (le_div_iff₀ hl2).mpr hlower]
  · linarith only [hε, (div_le_iff₀ hl2).mpr hupper]

end Dense
end Ramsey

