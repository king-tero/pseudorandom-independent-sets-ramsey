import Ramsey.DenseScale
import Ramsey.DenseCount
import Ramsey.DenseSpectrum
import Ramsey.Split

/-! Sharpness including equality at all finite-field limiting densities. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter
open scoped Topology
namespace Dense
variable {s r m : ℕ}


def lam (s r : ℕ) : ℝ := p s * (s:ℝ)^r

theorem unbounded_order (hs : 2 ≤ s) : Tendsto (M s) atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by omega : (1:ℕ) < s)
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (n+1))] with r hr
  exact Nat.le_sub_one_of_lt (hr.trans (Nat.pow_le_pow_right (by omega : 0 < s) (by omega)))

theorem density (hs : 2 ≤ s) :
    Tendsto (fun r => (d s r:ℝ) / M s r) atTop (𝓝 (p s)) := by
  have ht : Tendsto (fun r => (M s r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (unbounded_order hs)
  have h := (ht.inv_tendsto_atTop.const_add 1).const_mul (p s)
  rw [add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop 0)] with r hr hm
  have hs0 : 0 < s := by omega
  have hx : M s r + 1 = s*s^(2*r-1) := by
    rw [M, Nat.sub_add_cancel (Nat.one_le_pow _ _ hs0), ← pow_succ',
      Nat.sub_add_cancel (by omega)]
  have hx' : (M s r : ℝ) + 1 = s*(s:ℝ)^(2*r-1) := by exact_mod_cast hx
  have hh : p s * ((M s r:ℝ)+1) = d s r := by
    rw [hx', p, d, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow]
    field_simp
  change p s * (1 + (M s r:ℝ)⁻¹) = _
  rw [← hh]
  field_simp

theorem lambda_size (hs : 2 ≤ s) : ∀ᶠ r : ℕ in atTop, log (M s r)^2 < lam s r := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hp : 0 < p s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs')
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 2 hs').mul_const (4 * log s ^ 2)
  rw [zero_mul] at he
  filter_upwards [he.eventually (gt_mem_nhds hp), eventually_ge_atTop 1] with r hh hr
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hh
  obtain ⟨hl,hu⟩ := log_scale hs hr
  have h₀ : 0 ≤ log (M s r) := (mul_nonneg (Nat.cast_nonneg _) (log_pos hs').le).trans hl
  exact (pow_le_pow_left₀ h₀ hu 2).trans_lt ((by ring : (2*(r:ℝ)*log s)^2 =
    (r:ℝ)^2*(4*log s^2)).trans_lt hh)


private theorem gain (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = s)
    (hs : 2 ≤ s) (hr : 1 ≤ r) (hm : r < m) (hm' : m ≤ s^r-1)
    (hl : 0 < log (M s r))
    (h : (m:ℝ) * log (log (M s r)) + log 2 ≤ ((r*(r+1)/2:ℕ):ℝ) * log s) :
    (log (M s r) * ((s:ℝ)^r / (2*m)))^m ≤ (iSets (graph K r) m:ℝ) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : 0 < (s:ℝ) := by linarith
  have hm0 : 0 < m := by omega
  have hhalf : (1:ℝ)/2 ≤ 1 - (s:ℝ)^r / s^m := by
    have hpow := pow_le_pow_right₀ (show 1 ≤ (s:ℝ) by linarith) hm
    rw [pow_succ] at hpow
    rw [le_sub_comm, show (1:ℝ)-1/2 = 1/2 by norm_num, div_le_div_iff₀
      (by positivity) (by norm_num), one_mul]
    exact (mul_le_mul_of_nonneg_left hs' (by positivity)).trans hpow
  have hc : log (M s r)^m ≤ (1 - (s:ℝ)^r / s^m) * (s:ℝ)^(r*(r+1)/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hhalf (by positivity))
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by norm_num)]
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by norm_num), log_pow, log_pow]
    exact h
  have hx : 2 ≤ (s:ℝ)^r := hs'.trans (le_self_pow₀ (by linarith) (by omega))
  have hs1 : (s:ℝ)^r / 2 ≤ ((s^r-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_one, Nat.cast_pow]
    linarith
  have hb := (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hs1 (Nat.cast_nonneg m : (0:ℝ) ≤ m)) m).trans
      (choose_large hm0 hm')
  have hv := many K r m hr
  rw [hk] at hv
  rw [mul_pow, show (s:ℝ)^r / (2 * (m:ℝ)) = (s:ℝ)^r / 2 / (m:ℝ) by ring]
  exact (mul_le_mul hc hb (by positivity) ((by positivity : 0 ≤ log (M s r)^m).trans hc)).trans hv


theorem data (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = s) (hs : 2 ≤ s) :
    ∀ᶠ r in atTop, Fintype.card (Symplectic.Point K r) = M s r ∧
      regular (graph K r) (d s r) ∧ spectral (graph K r) (lam s r) ∧
      log (M s r)^2 < lam s r := by
  subst s
  filter_upwards [eventually_ge_atTop 1, lambda_size hs] with r hr hl
  exact ⟨Symplectic.order K r, (rows hr).1, spectrum_density hr, hl⟩

theorem divergence (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = s)
    (hs : 2 ≤ s) {c : ℝ} (hc : 0 < c) (hu : c ≤ p s / (8 * log s)) :
    Tendsto (fun r => (iSets (graph K r) (sample c s r) : ℝ)^((sample c s r:ℝ)⁻¹) /
      (lam s r / log (M s r))) atTop atTop := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hp : 0 < p s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs')
  have hp1 : p s ≤ 1 := sub_le_self _ (by positivity)
  have hL : Tendsto (fun r => log (M s r)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (unbounded_order hs))
  refine tendsto_atTop.mpr fun B => ?_
  let A := max B 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [room hs hc hu (show 0 < 2*A by positivity), hL.eventually
    (eventually_gt_atTop 0)] with r hw hl
  obtain ⟨hr,hlo,hhi,ha,hb⟩ := hw
  have hm : 0 < sample c s r := by omega
  have hg := Real.rpow_le_rpow (by positivity) (gain K hk hs hr hlo hhi hl hb)
    (by positivity : 0 ≤ (sample c s r : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) hm.ne'] at hg
  have hlam : 0 < lam s r := by unfold lam; positivity
  refine (le_max_left B 1).trans ((le_div_iff₀ (div_pos hlam hl)).mpr (le_trans ?_ hg))
  calc
    _ ≤ A * ((s:ℝ)^r / log (M s r)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) hp1) hl.le) hA.le
    _ ≤ _ := by
      field_simp
      linarith

end Dense
end Ramsey

