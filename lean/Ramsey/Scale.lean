import Ramsey.Binary

/-! Order, degree and parameter estimates in the binary symplectic graphs. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Real
open scoped Topology

namespace Ramsey

def sizeAt (C : ℝ) (M d : ℕ) : ℕ :=
  ⌈C * M * log M / (d+1)⌉₊

namespace Binary

def M (r : ℕ) : ℕ := 2^(2*r)-1
def d (r : ℕ) : ℕ := 2^(2*r-1)
def lam (r : ℕ) : ℝ := 2^(r-1)
def sample (C : ℝ) (r : ℕ) := sizeAt C (M r) (d r)

theorem twice (r : ℕ) (hr : 1 ≤ r) : M r + 1 = d r * 2 := by
  unfold M d
  rw [Nat.sub_add_cancel (Nat.one_le_pow (2*r) 2 (by decide)), ← pow_succ, Nat.sub_add_cancel (by omega)]

theorem scale (r : ℕ) (hr : 2 ≤ r) : d r + 1 ≤ M r ∧ M r ≤ 2 * (d r + 1) := by
  have h : 2 ≤ d r := Nat.le_self_pow (by omega : 2*r-1 ≠ 0) 2
  have := twice r (by omega)
  omega

theorem log_scale (r : ℕ) (hr : 2 ≤ r) : (r:ℝ)/2 ≤ log (M r) ∧ log (M r) ≤ 2*r := by
  have h : (2:ℝ)^r ≤ (M r:ℝ) := by
    have h : 2^r < (2:ℕ)^(2*r) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast (show 2^r ≤ M r by unfold M; omega)
  have h' : (M r:ℝ) ≤ (2:ℝ)^(2*r) := by
    exact_mod_cast (Nat.sub_le (2^(2*r)) 1)
  have hl := log_le_log (by positivity) h
  have hu := log_le_log (lt_of_lt_of_le (by positivity) h) h'
  rw [log_pow] at hl hu
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at h₁
  push_cast at hu
  have hr' : 0 ≤ (r:ℝ) := by positivity
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith) hr']
  · linarith only [hu,mul_le_mul_of_nonneg_left h₂ hr']

theorem growth (A : ℝ) : ∀ᶠ r : ℕ in atTop, A * (r:ℝ)^2 < (2:ℝ)^r := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with r hr
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hr
  exact hr

theorem lambda_size : ∀ᶠ r in atTop, (log (M r))^2 < lam r := by
  filter_upwards [growth 8, eventually_ge_atTop 2] with r h hr
  have hl := log_scale r hr
  have hp : (0:ℝ) ≤ log (M r) := (by positivity : 0 ≤ (r:ℝ)/2).trans hl.1
  have hL : lam r * 2 = (2:ℝ)^r := by
    rw [lam, ← pow_succ, Nat.sub_add_cancel (by omega)]
  linarith only [pow_le_pow_left₀ hp hl.2 2, hL, h]


theorem sample_scale {C : ℝ} (hC : 0 < C) (r : ℕ) (hr : 2 ≤ r) :
    C * r / 2 ≤ sample C r ∧ (sample C r:ℝ) ≤ (4*C+1)*r := by
  have hl := log_scale r hr
  have hs : (d r:ℝ)+1 ≤ M r ∧ (M r:ℝ) ≤ 2*((d r:ℝ)+1) := by exact_mod_cast scale r hr
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp : 0 ≤ log (M r) := by linarith
  unfold sample sizeAt
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = C * ((d r:ℝ)+1) * (r/2:ℝ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs.1 hC.le) hl.1 (by positivity) (by positivity)
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have h : C * M r * log (M r) / ((d r:ℝ)+1) ≤ 4*C*r := by
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hC.le) hl.2 hp (by positivity)).trans_eq ?_
      ring
    linarith
end Binary
end Ramsey

