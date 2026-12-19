import Ramsey.ThinRatio
import Ramsey.BinaryBound

/-! The binary independent-set construction at the sparse sample size. -/

open Filter Real

namespace Ramsey.Thin

private theorem sample_range {C : ℝ} (hc : 0 < C) {b : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r b) :
    C * q b * r b / 8 ≤ (sample C b : ℝ) ∧
    (sample C b : ℝ) ≤ (2*C+1) * q b * r b := by
  have he : (d b : ℝ) * q b = (M b : ℝ) + 1 := by exact_mod_cast ratio hb
  have hd : (1 : ℝ) ≤ d b := by exact_mod_cast (show 1 ≤ d b from Nat.one_le_pow _ _ (by decide))
  have hm : (1 : ℝ) ≤ M b := by
    exact_mod_cast (Nat.le_add_left 1 _).trans (Binary.scale (r b) hr).1
  have hq : (1 : ℝ) ≤ q b := by exact_mod_cast (show 1 ≤ q b from Nat.one_le_pow _ _ (by decide))
  have hr' : (1 : ℝ) ≤ r b := by exact_mod_cast (show 1 ≤ r b by omega)
  have hlog : (r b : ℝ)/2 ≤ log (M b) ∧ log (M b) ≤ 2*r b := Binary.log_scale (r b) hr
  have hpos : 0 ≤ log (M b) := (by positivity : (0 : ℝ) ≤ r b/2).trans hlog.1
  unfold sample sizeAt
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ (by positivity)]
    have hscale : (q b : ℝ)/4 * (d b+1) ≤ M b := by
      linarith only [he, hm, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (q b))]
    calc
      _ = C * ((q b : ℝ)/4 * (d b+1)) * ((r b : ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hscale hc.le) hlog.1
        (by positivity) (by positivity)
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have hu : C * M b * log (M b) / (d b+1) ≤ 2*C*q b*r b := by
      rw [div_le_iff₀ (by positivity)]
      have hscale : (M b : ℝ) ≤ q b * ((d b : ℝ)+1) := by linarith only [he, hq]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hscale hc.le) hlog.2 hpos
        (by positivity)).trans_eq ?_
      ring
    linarith only [hu, one_le_mul_of_one_le_of_one_le hq hr']

private theorem lambda_le (b : ℕ) : lam b ≤ (2 : ℝ)^(r b) := by
  unfold lam d
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm (r b)]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

private theorem room {b m : ℕ} {A : ℝ} (ha : 0 < A) (hb : 1 ≤ b) (hr : 2 ≤ r b)
    (hq : 4*A ≤ q b) (hu : (m : ℝ) ≤ A * q b * r b)
    (hg : A * (r b : ℝ)^2 < (2 : ℝ)^(r b)) :
    m ≤ 2^(r b)-1 ∧ 2*b*m+1 ≤ r b * (r b+1) / 2 := by
  constructor
  · have hqr : (q b : ℝ) ≤ r b := by
      exact_mod_cast (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (q b)).trans
        (Nat.le_mul_of_pos_left _ hb)
    have hlt : (m : ℝ) < 2^(r b) := by
      refine hu.trans_lt (lt_of_le_of_lt ?_ hg)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqr ha.le) (by positivity)
    exact Nat.le_sub_one_of_lt (by exact_mod_cast hlt)
  · have he : (r b : ℝ) = b * (q b : ℝ)^2 := by simp [r, h]
    have hr' : (2 : ℝ) ≤ r b := by exact_mod_cast hr
    have h : 2 * (2 * (b : ℝ) * m + 1) ≤ (r b : ℝ) * (r b + 1) := by
      linarith only [hr', mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b),
        mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ b * (q b : ℝ) * r b by positivity),
        congrArg (fun x : ℝ => x * r b) he]
    rw [Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ)), Nat.mul_comm]
    exact_mod_cast h

theorem large {C K : ℝ} (hc : 0 < C) (hk : 0 < K) :
    ∀ᶠ b in atTop, (K * lam b / log (M b)) ^ (sample C b) <
      (iSets (Binary.graph (r b)) (sample C b) : ℝ) := by
  have hq : Tendsto (fun b => (q b : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_mul_of_pos_right b
      (show 0 < h b by unfold h q; positivity)) tendsto_id
  let A := 2*C+1
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop 1, hr.eventually (eventually_ge_atTop 2),
    hq.eventually (eventually_gt_atTop (8/C)), hq.eventually (eventually_ge_atTop (4*A)),
    hq.eventually (eventually_gt_atTop (4*K*A)), hr.eventually (Binary.growth A)]
      with b hb hrb hlo hroom hgain hg
  have hq' : 0 < (q b : ℝ) := by unfold q; positivity
  have hr' : 0 < (r b : ℝ) := by positivity
  obtain ⟨hmin, hmax⟩ := sample_range hc hb hrb
  have hm : r b < sample C b := by
    have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hlo) hr'
    exact Nat.cast_lt (α := ℝ) |>.mp (by linarith only [hmin, hlt])
  have hmp : 0 < sample C b := by omega
  obtain ⟨hsize, hbudget⟩ := room ha hb hrb hroom hmax hg
  have hlog : (r b : ℝ)/2 ≤ log (M b) := (Binary.log_scale (r b) hrb).1
  have hpos := lt_of_lt_of_le (by positivity : (0 : ℝ) < r b/2) hlog
  have hfactor : 2 * K * sample C b < (2 : ℝ)^(2*b) * log (M b) := by
    have hq2 : (2 : ℝ)^(2*b) = (q b : ℝ)^2 := by
      rw [Nat.mul_comm 2, pow_mul]
      simp [q]
    rw [hq2]
    have hu : (sample C b : ℝ) ≤ A * q b * r b := hmax
    linarith only [mul_le_mul_of_nonneg_left hu hk.le,
      mul_lt_mul_of_pos_right hgain (mul_pos hq' hr'),
      mul_le_mul_of_nonneg_left hlog (sq_nonneg (q b : ℝ))]
  refine lt_of_lt_of_le ?_ (Binary.gain (b := 2*b) (k := 1) (by omega : 1 ≤ r b)
    (by decide) hmp (by simpa) (by simpa) (by simpa))
  apply pow_lt_pow_left₀ _ (by unfold lam; positivity) hmp.ne'
  rw [Nat.cast_one, one_mul, ← mul_div_assoc, div_lt_div_iff₀ hpos (by positivity)]
  have hexp : (2 : ℝ)^(r b) = 2 * 2^(r b-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (lambda_le b) hk.le) (by positivity)) ?_
  rw [hexp]
  convert mul_lt_mul_of_pos_right hfactor (by positivity : 0 < (2 : ℝ)^(r b-1)) using 1 <;> ring

end Ramsey.Thin
