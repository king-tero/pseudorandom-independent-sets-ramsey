import Ramsey.Universal

/-! Room for the symmetric-matrix lower bound at the exact transition constant. -/

open Filter Real
open scoped Topology
namespace Ramsey.Dense

theorem log_scale {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r) :
    (r : ℝ)*log s ≤ log (M s r) ∧ log (M s r) ≤ 2*(r : ℝ)*log s := by
  have hs' : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hl : (s : ℝ)^r ≤ M s r := by
    exact_mod_cast Nat.le_sub_one_of_lt
      (Nat.pow_lt_pow_right (by omega : 1 < s) (by omega : r < 2*r))
  have hu : (M s r : ℝ) ≤ (s : ℝ)^(2*r) := by exact_mod_cast (Nat.sub_le (s^(2*r)) 1)
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log (lt_of_lt_of_le (by positivity) hl) hu
  rw [log_pow] at h₁ h₂
  push_cast at h₂
  exact ⟨h₁, h₂⟩

private theorem scale {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r) :
    1 ≤ (M s r : ℝ)/(d s r + 1) ∧ p s * ((M s r : ℝ)/(d s r + 1)) ≤ 1 := by
  have hp : 0 < s := by omega
  have hx : M s r + 1 = s*s^(2*r-1) := by
    rw [M, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp), ← pow_succ',
      Nat.sub_add_cancel (by omega)]
  have hsum : d s r + s^(2*r-1) = M s r + 1 := by
    rw [hx, d, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hd : (d s r : ℝ)+1 ≤ M s r := by
    have hpow := Nat.le_self_pow (by omega : 2*r-1 ≠ 0) s
    exact_mod_cast (show d s r + 1 ≤ M s r by omega)
  refine ⟨(one_le_div (by positivity)).mpr hd, ?_⟩
  have hx' : (M s r : ℝ) + 1 = s*(s : ℝ)^(2*r-1) := by exact_mod_cast hx
  have hp' : p s * ((M s r : ℝ)+1) = d s r := by
    rw [hx', p, d, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow]
    field_simp
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hn : 0 ≤ p s := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hs')
  linarith only [hp', hn]

private theorem log_room {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, log x + log 2 < δ*x := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_gt_atTop ((log 2 - log (δ/2))*2/δ)] with x hx hh
  have hl := log_le_sub_one_of_pos (show 0 < δ/2*x by positivity)
  rw [log_mul (by positivity) hx.ne'] at hl
  linarith only [hl, (div_lt_iff₀ hδ).mp hh]

private theorem sample_window {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r) {c : ℝ}
    (hc : 0 < c) (hu : c ≤ p s / (8 * log s)) (hpos : 0 < log (log (M s r))) :
    c * log (M s r)^2 ≤ (sample c s r : ℝ) * log (log (M s r)) ∧
    (sample c s r : ℝ) * log (log (M s r)) ≤ (r : ℝ)^2 * log s / 2 + log (log (M s r)) := by
  have hs' : 0 < log s := log_pos (by exact_mod_cast (show 1 < s by omega))
  obtain ⟨hlo, hhi⟩ := scale hs hr
  have hcoef : c * ((M s r : ℝ)/(d s r + 1)) ≤ 1 / (8 * log s) := by
    rw [le_div_iff₀ (by positivity), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hu)
      (by positivity)).trans hhi
  unfold sample testSize
  constructor
  · refine (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hlo) (sq_nonneg _)).trans ?_
    exact (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  · refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hpos.le).trans ?_
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    refine add_le_add_left ?_ _
    have hl := log_scale hs hr
    have hlog := (by positivity : (0 : ℝ) ≤ r * log s).trans hl.1
    refine (mul_le_mul hcoef (pow_le_pow_left₀ hlog hl.2 2) (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring

private theorem exp_room {s : ℕ} (hs : 1 < (s : ℝ)) :
    ∀ᶠ r : ℕ in atTop, (r : ℝ)^2 * log s < (s : ℝ)^r := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 hs).mul_const (log s)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with r hr
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul] at hr
  exact hr

theorem room {s : ℕ} (hs : 2 ≤ s) {c K : ℝ} (hc : 0 < c)
    (hu : c ≤ p s / (8 * log s)) (hk : 0 < K) :
    ∀ᶠ r in atTop, 1 ≤ r ∧ r < sample c s r ∧ sample c s r ≤ s^r-1 ∧
    K * sample c s r < log (M s r)^2 ∧
    (sample c s r : ℝ) * log (log (M s r)) + log 2 ≤
      ((r*(r+1)/2 : ℕ) : ℝ) * log s := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hls := log_pos hs'
  have hL : Tendsto (fun r => log (M s r)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hls)
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact (log_scale hs hr).1
  filter_upwards [eventually_ge_atTop 1, exp_room hs',
    hL.eventually (log_room (mul_pos hc hls)),
    hL.eventually (log_room (by norm_num : (0 : ℝ) < 1/4)),
    (tendsto_log_atTop.comp hL).eventually (eventually_gt_atTop (max 1 (K/log s)))]
    with r hr hexp hlower hround hlarge
  change max 1 (K/log s) < log (log (M s r)) at hlarge
  obtain ⟨hone, hK⟩ := max_lt_iff.mp hlarge
  have hpos : 0 < log (log (M s r)) := (div_pos hk hls).trans hK
  have htwo := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog := log_scale hs hr
  have hlogpos := lt_of_lt_of_le (by positivity : (0 : ℝ) < r * log s) hlog.1
  obtain ⟨hlo, hhi⟩ := sample_window hs hr hc hu hpos
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm : r < sample c s r := by
    have hlt : log (log (M s r)) < c * log s * log (M s r) := by
      linarith only [hlower, htwo]
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ hpos.le
    refine lt_of_lt_of_le ?_ hlo
    linarith only [mul_lt_mul_of_pos_left hlt (by positivity : 0 < (r : ℝ)),
      mul_le_mul_of_nonneg_right hlog.1 (by positivity : 0 ≤ c * log (M s r))]
  have hroom : (sample c s r : ℝ) * log (log (M s r)) + log 2 ≤
      (r : ℝ) * (r+1) / 2 * log s := by
    linarith only [hhi, hround, hlog.2]
  have hsmall : (sample c s r : ℝ) * log (log (M s r)) ≤ (r : ℝ)^2 * log s := by
    have hr2 : (r : ℝ) ≤ (r : ℝ)^2 := by nlinarith
    linarith only [hroom, htwo, mul_le_mul_of_nonneg_right hr2 hls.le]
  have hmp : 0 < (sample c s r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hr, hm, ?_, ?_, ?_⟩
  · have hlt := (le_mul_of_one_le_right hmp.le hone.le).trans_lt (hsmall.trans_lt hexp)
    exact Nat.le_sub_one_of_lt (by exact_mod_cast hlt)
  · have hscale := mul_lt_mul_of_pos_right ((div_lt_iff₀ hls).mp hK) hmp
    linarith only [hscale, mul_le_mul_of_nonneg_right hsmall hls.le,
      pow_le_pow_left₀ (by positivity) hlog.1 2]
  · have he : ((r*(r+1)/2 : ℕ) : ℝ) = (r : ℝ) * (r+1)/2 := by
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      exact_mod_cast Nat.div_mul_cancel (Nat.two_dvd_mul_add_one r)
    rwa [he]

end Ramsey.Dense
