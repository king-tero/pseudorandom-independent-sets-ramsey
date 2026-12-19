import Ramsey.BinaryCount
import Ramsey.SpanningCount
import Ramsey.Split

/-! Independent sets from spanning subsets, followed by a split into smaller blocks. -/

namespace Ramsey.Binary

theorem many (r m : ℕ) (hr : 1 ≤ r) :
    (1 - (2 : ℝ)^r / 2^m) * 2^(r*(r+1)/2) * ((2^r-1 : ℕ).choose m : ℝ)
      ≤ (iSets (graph r) m : ℝ) := by
  rw [mul_comm (1 - _), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (spanning_bound r m hr) (by positivity)).trans ?_
  exact_mod_cast independent_lower r m

theorem gain {r k m b : ℕ} (hr : 1 ≤ r) (hk : 0 < k) (hm : 0 < m)
    (hlo : r < k*m) (hhi : k*m ≤ 2^r-1) (hb : b*(k*m)+1 ≤ r*(r+1)/2) :
    ((2 : ℝ)^b * (2^(r-1)/(k*m : ℝ)))^m ≤ (iSets (graph r) m : ℝ) := by
  have hhalf : (1 : ℝ)/2 ≤ 1 - 2^r / 2^(k*m) := by
    have h : (2 : ℝ)^r / 2^(k*m) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hlo
    linarith
  have hfactor : ((2 : ℝ)^b)^(k*m) ≤ (1 - (2 : ℝ)^r / 2^(k*m)) * 2^(r*(r+1)/2) := by
    rw [← pow_mul]
    calc
      _ = (1 : ℝ)/2 * 2^(b*(k*m)+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul hhalf (pow_le_pow_right₀ (by norm_num) hb)
        (by positivity) ((by norm_num : (0 : ℝ) ≤ 1/2).trans hhalf)
  have hnum : (2 : ℝ)^(r-1) ≤ ((2^r-1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right
      (by decide : 1 < (2 : ℕ)) (show r - 1 < r by omega))
  have hchoose := choose_large (Nat.mul_pos hk hm) hhi
  rw [Nat.cast_mul] at hchoose
  have hpow := (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ k*m by positivity)) (k*m)).trans hchoose
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [← pow_mul, Nat.mul_comm m k, mul_pow]
  refine (mul_le_mul hfactor hpow (by positivity) ((show (0 : ℝ) ≤ (2^b)^(k*m) by positivity).trans hfactor)).trans ?_
  refine (many r (k*m) hr).trans ?_
  exact_mod_cast iSets_split (graph r) k m

end Ramsey.Binary
