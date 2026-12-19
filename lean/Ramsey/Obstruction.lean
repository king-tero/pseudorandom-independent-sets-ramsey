import Ramsey.BinaryBound
import Ramsey.BinarySpectrum
import Ramsey.Scale

/-! Every choice of the constant in the sample size fails. The coefficient
in the proposed exponential bound can be any fixed positive real number. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Real
open scoped Topology
namespace Ramsey.Binary

private theorem blocks {C : ℝ} (hC : 0 < C) :
    ∃ k : ℕ, 0 < k ∧ ∀ r : ℕ, 2 ≤ r → r < k * sample C r := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/C)
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨k, Nat.cast_pos.mp hk', fun r hr => ?_⟩
  have ha := mul_le_mul_of_nonneg_left (sample_scale hC r hr).1 hk'.le
  have hb := mul_lt_mul_of_pos_right ((div_lt_iff₀ hC).mp hk) (by positivity : 0 < (r:ℝ))
  have h : (r:ℝ) < k * (sample C r:ℝ) := by linarith only [ha, hb]
  exact_mod_cast h

private theorem room {C : ℝ} (hC : 0 < C) (k b : ℕ) :
    ∀ᶠ r : ℕ in atTop, k * sample C r ≤ 2^r-1 ∧
      b * (k * sample C r) + 1 ≤ r * (r+1) / 2 := by
  let A := (k:ℝ) * (4*C+1)
  have hA : 0 ≤ A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop 2, growth A,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(b:ℝ)*A+2))] with r hr he hb
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hu : ((k * sample C r:ℕ):ℝ) ≤ A*r := by
    rw [Nat.cast_mul]
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sample_scale hC r hr).2 (by positivity)
  constructor
  · have hx : (r:ℝ) ≤ (r:ℝ)^2 := by nlinarith
    have hh := hu.trans_lt ((mul_le_mul_of_nonneg_left hx hA).trans_lt he)
    exact Nat.le_sub_one_of_lt (by exact_mod_cast hh)
  · have h : 2*((b:ℝ)*((k * sample C r:ℕ):ℝ)+1) ≤ r*((r:ℝ)+1) := by
      have hmul := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (r:ℝ))
      linarith only [hmul, hr', mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (b:ℝ))]
    rw [Nat.le_div_iff_mul_le (by decide : (0:ℕ) < 2), Nat.mul_comm]
    exact_mod_cast h


theorem large {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    ∀ᶠ r in atTop, (K * lam r / log (M r))^(sample C r) <
      (iSets (graph r) (sample C r) : ℝ) := by
  obtain ⟨k,hk,hl⟩ := blocks hC
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (2 * K * k * (4*C + 1)) (by norm_num : (1:ℝ) < 2)
  filter_upwards [room hC k b, eventually_ge_atTop 2] with r hu hr
  have hlo := hl r hr
  have hm : 0 < sample C r := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hlo; omega
  have hlog := (log_scale r hr).1
  have hlog' := lt_of_lt_of_le (by positivity : (0:ℝ) < r/2) hlog
  have hfactor : K * ((k:ℝ) * sample C r) < 2^b * log (M r) := by
    have hc := mul_le_mul_of_nonneg_left (sample_scale hC r hr).2 (by positivity : 0 ≤ K * k)
    have he := mul_lt_mul_of_pos_right hb (by positivity : 0 < (r:ℝ))
    have hg := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2:ℝ)^b)
    linarith only [hc, he, hg]
  refine lt_of_lt_of_le ?_ (gain (by omega : 1 ≤ r) hk hm hlo hu.1 hu.2)
  unfold lam
  apply pow_lt_pow_left₀ _ (by positivity) hm.ne'
  rw [← mul_div_assoc, div_lt_div_iff₀ hlog' (by positivity)]
  convert mul_lt_mul_of_pos_right hfactor (by positivity : 0 < (2:ℝ)^(r-1)) using 1 <;> ring


theorem divergence {C : ℝ} (hC : 0 < C) :
    Tendsto (fun r => (iSets (graph r) (sample C r) : ℝ)^((sample C r : ℝ)⁻¹) /
      (lam r / log (M r))) atTop atTop := by
  refine tendsto_atTop.mpr fun K => ?_
  let A := max K 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [large hC hA, eventually_ge_atTop 2] with r h hr
  have hm : 0 < sample C r := Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) (sample_scale hC r hr).1)
  have hl := lt_of_lt_of_le (by positivity : (0:ℝ) < r/2) (log_scale r hr).1
  have hd : 0 < lam r := by unfold lam; positivity
  refine (le_max_left K 1).trans ?_
  rw [le_div_iff₀ (div_pos hd hl), ← mul_div_assoc]
  have hx := Real.rpow_le_rpow (by positivity) h.le (by positivity : 0 ≤ (sample C r : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hm.ne'] at hx


theorem unbounded_order : Tendsto M atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 2] with r hr ht
  have h : r+1 ≤ 2^r := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  have hs : 2^r ≤ (2:ℕ)^(2*r) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold M
  omega

theorem limiting_density :
    Tendsto (fun r => (d r:ℝ) / M r) atTop (𝓝 (1/2:ℝ)) := by
  have h : Tendsto (fun r => (M r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp unbounded_order
  have hc := (tendsto_const_nhds (x := (1:ℝ)/2)).add (h.inv_tendsto_atTop.const_mul (1/2))
  rw [mul_zero, add_zero] at hc
  refine hc.congr' ?_
  · filter_upwards [eventually_ge_atTop 2] with r hr
    have hp : 0 < (M r:ℝ) := Nat.cast_pos.mpr (by have := scale r hr; omega)
    have he : (M r:ℝ)+1 = (d r:ℝ)*2 := by exact_mod_cast twice r (by omega)
    change (1:ℝ)/2 + 1/2 * (M r:ℝ)⁻¹ = _
    field_simp
    linarith


theorem spectral_data : ∀ᶠ r in atTop, Fintype.card (Point r) = M r ∧
    regular (graph r) (d r) ∧ spectral (graph r) (lam r) ∧
    2 * (lam r)^2 = (d r:ℝ) ∧ log (M r)^2 < lam r := by
  filter_upwards [lambda_size, eventually_ge_atTop 2] with r hl hr
  refine ⟨order r, degree r (by omega), spectrum r (by omega), ?_, hl⟩
  unfold lam d
  rw [← pow_mul, ← pow_succ', Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  omega

end Binary

def Question16 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ (V : Type) [Fintype V], Fintype.card V = M →
    ∀ (G : SimpleGraph V) (d : ℕ) (lam : ℝ), regular G d → spectral G lam →
    log M ^ 2 < lam → (iSets G (sizeAt C M d) : ℝ) ≤
      (4 * Real.exp 1 ^ 2 * lam / log M) ^ (sizeAt C M d)

theorem negative : ¬Question16 := by
  rintro ⟨C,hC,h⟩
  obtain ⟨r, hdata, hl, hu⟩ := (Binary.spectral_data.and
    ((Binary.large hC (by positivity : 0 < 4 * Real.exp 1 ^ 2)).and
    (Binary.unbounded_order.eventually h))).exists
  exact (not_lt_of_ge (hu (Binary.Point r) hdata.1 _ _ _ hdata.2.1 hdata.2.2.1 hdata.2.2.2.2)) hl


def SurveyConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ (V : Type) [Fintype V], Fintype.card V = M →
    ∀ (G : SimpleGraph V) (d : ℕ) (lam : ℝ), regular G d → 0 < d → spectral G lam → 0 < lam →
    ∀ m : ℕ, C * M * log M / d ≤ m → (iSets G m : ℝ) ≤ (C * lam / log M)^m

theorem survey_negative : ¬SurveyConjecture := by
  rintro ⟨C,hC,h⟩
  obtain ⟨r, hr, hdata, hl, hu⟩ := ((eventually_ge_atTop 2).and (Binary.spectral_data.and
    ((Binary.large (by positivity : 0 < 2*C) hC).and (Binary.unbounded_order.eventually h)))).exists
  have hd : 0 < Binary.d r := by unfold Binary.d; positivity
  have hp : 0 < Binary.lam r := by unfold Binary.lam; positivity
  have hs : C * Binary.M r * log (Binary.M r) / Binary.d r ≤ Binary.sample (2*C) r := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : (1:ℝ) ≤ Binary.d r := by exact_mod_cast hd
    have hlog := lt_of_lt_of_le (by positivity) (Binary.log_scale r hr).1
    linarith only [mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ C * Binary.M r * log (Binary.M r))]
  exact (not_lt_of_ge (hu (Binary.Point r) hdata.1 _ _ _ hdata.2.1 hd hdata.2.2.1 hp _ hs)) hl

end Ramsey

