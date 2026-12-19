import Ramsey.ThinRatio
import Ramsey.Obstruction

/-! Order, density and spectral scale for the sparse sequence. -/

set_option autoImplicit false
set_option warningAsError true
open Filter Real
open scoped Topology

namespace Ramsey.Thin

private theorem rank_lower (b : ℕ) : b ≤ r b :=
  Nat.le_mul_of_pos_right _ (by unfold h q; positivity)

private theorem fourth_power : ∀ᶠ j : ℕ in atTop, (2 * (j : ℝ))^4 < (2 : ℝ)^j := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with j hj
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hj
  linarith only [hj]

theorem limits : Tendsto M atTop atTop ∧
    Tendsto (fun b => (d b : ℝ) / M b) atTop (𝓝 0) ∧
    ∀ᶠ b in atTop, log (M b)^2 < lam b := by
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono rank_lower tendsto_id
  have hM : Tendsto M atTop atTop := Binary.unbounded_order.comp hr
  refine ⟨hM, ?_, ?_⟩
  · have hm : Tendsto (fun b => (M b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
    have hq : Tendsto (fun b => (q b : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    have ht := (hm.inv_tendsto_atTop.const_add 1).mul hq.inv_tendsto_atTop
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hM.eventually (eventually_ge_atTop 1)] with b hb hbM
    have hM₀ : (0 : ℝ) < M b := Nat.cast_pos.mpr hbM
    have hq₀ : (0 : ℝ) < q b := by unfold q; positivity
    have he : (d b : ℝ) * q b = M b + (1 : ℝ) := by exact_mod_cast ratio hb
    change (1 + (M b : ℝ)⁻¹) * (q b : ℝ)⁻¹ = (d b : ℝ)/M b
    field_simp
    linarith only [he]
  · filter_upwards [hr.eventually fourth_power, hr.eventually (eventually_ge_atTop 2)]
      with b hpow hb
    have hl := Binary.log_scale (r b) hb
    have hlog : 0 ≤ log (M b) := (by positivity : (0:ℝ) ≤ r b/2).trans hl.1
    apply Real.lt_sqrt_of_sq_lt
    rw [← pow_mul, d, Nat.cast_pow, Nat.cast_ofNat]
    exact ((pow_le_pow_left₀ hlog hl.2 4).trans_lt hpow).trans_le
      (pow_le_pow_right₀ (by norm_num) (by have := rank_lower b; omega))

end Ramsey.Thin
