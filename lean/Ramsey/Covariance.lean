import Ramsey.Batches

/-! Variances of the signed batch statistics under uniform finite sampling. -/

noncomputable section
open Finset
namespace Ramsey

variable {Ω ι : Type} [Fintype Ω]

def variance (X : Ω → ℝ) : ℝ :=
  avg (fun s => (X s - avg X)^2)

theorem variance_add_le (X Y : Ω → ℝ) :
    variance (fun s => X s + Y s) ≤ 2 * (variance X + variance Y) := by
  have hmean : avg (fun s => X s + Y s) = avg X + avg Y := by
    simp only [avg, sum_add_distrib, add_div]
  have h (s : Ω) :
      (X s + Y s - (avg X + avg Y))^2 ≤ 2 * ((X s - avg X)^2 + (Y s - avg Y)^2) := by
    nlinarith only [sq_nonneg ((X s - avg X) - (Y s - avg Y))]
  have hs := sum_le_sum (s := univ) fun s _ => h s
  rw [← mul_sum, sum_add_distrib] at hs
  unfold variance
  rw [hmean]
  have hd := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Fintype.card Ω) : (0 : ℝ) ≤ _)
  rw [mul_div_assoc, add_div] at hd
  exact hd

private theorem avg_finset (W : Finset ι) (X : ι → Ω → ℝ) :
    avg (fun s => ∑ i ∈ W, X i s) = ∑ i ∈ W, avg (X i) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem variance_eq [Nonempty Ω] (X : Ω → ℝ) :
    variance X = avg (fun s => X s * X s) - avg X * avg X := by
  simp only [variance, avg, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ, ← sum_mul, ← mul_sum]
  simp only [sq]
  field_simp
  ring

theorem variance_sum [Nonempty Ω] (W : Finset ι) (X : ι → Ω → ℝ) :
    variance (fun s => ∑ i ∈ W, X i s) =
      ∑ i ∈ W, ∑ j ∈ W, (avg (fun s => X i s * X j s) - avg (X i) * avg (X j)) := by
  simp only [variance_eq, sum_mul_sum, avg_finset, sum_sub_distrib]

theorem variance_statistic {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (W : Finset ι) (P : ι → Finset V) (r : ℕ) {Q : ℝ} (hQ : 0 < Q) {l : ℕ} (hl : 0 < l) :
    variance (fun s : Fin r → Fin l → V => ∑ i ∈ W, statistic Q (P i) s) =
      ∑ i ∈ W, ∑ j ∈ W,
        (((1 - rate Q (P i)) * (1 - rate Q (P j)) +
          Q / l * (rate Q (P i ∩ P j) - rate Q (P i) * rate Q (P j) / Q))^r -
         ((1 - rate Q (P i)) * (1 - rate Q (P j)))^r) := by
  rw [variance_sum W (fun i (s : Fin r → Fin l → V) => statistic Q (P i) s)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    covariance_statistic (P i) (P j) r hQ hl

/-- Separate the powers of the overlap and the correction in the covariance. -/
theorem covariance_power_bound (x t y z : ℝ) (r : ℕ) :
    |(x + t * (y-z))^r - x^r| ≤
      (2^(r-1) + 1) * |x|^r + 4^(r-1) * |t|^r * (|y|^r + |z|^r) := by
  have hs := (pow_le_pow_left₀ (abs_nonneg _) (abs_sub y z) r).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) r)
  have hp := (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x (t * (y-z))) r).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) r)
  rw [abs_mul, mul_pow] at hp
  refine (abs_sub _ _).trans ?_
  rw [abs_pow, abs_pow, show (4 : ℝ) = 2*2 by norm_num, mul_pow (2 : ℝ)]
  linarith only [hp, mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (2 : ℝ)^(r-1) * |t|^r by positivity)]

/-- Preserve a linear factor in the one-batch covariance even for signed inputs. -/
theorem covariance_linear_bound (x c : ℝ) (r : ℕ) :
    |(x+c)^r - x^r| ≤ |c| * r * (|x| + |c|)^(r-1) := by
  have h := abs_pow_sub_pow_le (x+c) x r
  rw [add_sub_cancel_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le (abs_add_le x c) (le_add_of_nonneg_right (abs_nonneg c))) _) (by positivity))

end Ramsey
