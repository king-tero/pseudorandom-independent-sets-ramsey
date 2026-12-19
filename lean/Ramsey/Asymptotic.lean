import Ramsey.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform thresholds converting the asymptotic hypotheses into the finite bounds. -/

open Real Filter
namespace Ramsey

private theorem eventual_log_power {B t : ℝ} (hb : 1 < B) (ht : 0 < t) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, (2 + B * log x)^n ≤ x^t := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ht).const_mul_left ((2+B)^n)
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1]
    with x hx hl hx1
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < log x := by linarith
  have hb0 : 0 < B := by linarith
  simp only [norm_eq_abs, one_mul, rpow_natCast, abs_of_pos (rpow_pos_of_pos hx0 t)] at hx
  calc
    _ ≤ ((2+B) * log x)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by rw [mul_pow]; exact (le_abs_self _).trans hx

private theorem exponents (B : ℝ) {η : ℝ} (he : 0 < η) (a : ℕ) :
    ∃ (t : ℝ) (r : ℕ), 0 < t ∧ 4 ≤ r ∧ Even r ∧ B ≤ t*r ∧
      t*20 ≤ 1 ∧ t*40 ≤ η ∧ t*((100*(a+1) : ℕ) : ℝ) ≤ η := by
  let n := 100*(a+1)
  have hn : (40 : ℝ) ≤ n := by exact_mod_cast (show 40 ≤ n by unfold n; omega)
  have hn0 : (0 : ℝ) < n := by linarith
  let t := min 1 η / (n : ℝ)
  have ht : 0 < t := div_pos (lt_min zero_lt_one he) hn0
  have htn : t*n = min 1 η := div_mul_cancel₀ _ hn0.ne'
  obtain ⟨k, hk⟩ := exists_nat_gt (B/t)
  refine ⟨t, 2*(k+2), ht, by omega, even_two_mul _, ?_, ?_, ?_, ?_⟩
  · have h := (div_lt_iff₀ ht).mp hk
    rw [mul_comm] at h
    exact h.le.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show k ≤ 2*(k+2) by omega)) ht.le)
  · exact (mul_le_mul_of_nonneg_left (show (20 : ℝ) ≤ n by linarith) ht.le).trans
      (htn.trans_le (min_le_left _ _))
  · exact (mul_le_mul_of_nonneg_left hn ht.le).trans (htn.trans_le (min_le_right _ _))
  · exact htn.trans_le (min_le_right _ _)

theorem thresholds {B η C : ℝ} {a : ℕ} (hb : 1 < B) (he : 0 < η) (hc : 0 < C)
    (ha : 2 ≤ a) :
    ∃ (δ : ℝ) (r : ℕ) (Q₀ : ℝ), 0 < δ ∧ 4 ≤ r ∧ Even r ∧ 3 ≤ Q₀ ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) {Q D : ℝ},
        Q₀ ≤ Q → (Fintype.card V : ℝ) ≤ Q^B →
        max (Real.sqrt (Fintype.card V / Q)) (Q^η) ≤ D →
        D ≤ (Fintype.card V : ℝ) / Q → Variance G Q C D →
        (∀ F : Finset V, F.card = a → ((common G F).card : ℝ) ≤ D*Q^(-η)) →
        Bounds G Q C D (Q^(δ/10)) (2+log (Fintype.card V)) a r ∧
          log (Fintype.card V) ≤ B*log Q := by
  obtain ⟨t, r, ht, hr, hev, hB, h20, h40, ha'⟩ := exponents B he a
  have hbig := (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop (1000*(C+1)))
  obtain ⟨q, hq⟩ := eventually_atTop.mp (hbig.and (eventual_log_power hb ht (2*r+2)))
  refine ⟨10*t, r, max 3 q, by positivity, hr, hev, le_max_left _ _, ?_⟩
  intro V _ _ G Q D hlo hcard hmin hmax hv hcommon
  obtain ⟨h3, hq'⟩ := max_le_iff.mp hlo
  obtain ⟨hlarge, hlog⟩ := hq Q hq'
  have hQ : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hV : 0 < (Fintype.card V : ℝ) := by positivity
  have hl := (log_le_log hV hcard).trans_eq (log_rpow hQ0 B)
  obtain ⟨hsq, hD⟩ := max_le_iff.mp hmin
  obtain ⟨hd, hscale⟩ := sqrt_le_iff.mp hsq
  rw [show 10*t/10 = t by ring]
  refine ⟨⟨hv, ?_, ?_, hc, ?_, hlarge, ha, hr, hev, ?_, le_rfl, ?_, ?_, hscale⟩, hl⟩
  · intro F hf
    refine (hcommon F hf).trans ?_
    rw [rpow_neg hQ0.le, ← div_eq_mul_inv, ← rpow_mul_natCast hQ0.le]
    exact div_le_div_of_nonneg_left hd (by positivity) (rpow_le_rpow_of_exponent_le hQ ha')
  · rw [← rpow_mul_natCast hQ0.le]
    exact (rpow_le_rpow_of_exponent_le hQ (by simpa using h20 :
      t * ((20 : ℕ) : ℝ) ≤ 1)).trans_eq (rpow_one Q)
  · rw [← rpow_mul_natCast hQ0.le]
    exact (rpow_le_rpow_of_exponent_le hQ (by simpa using h40)).trans hD
  · rw [← rpow_mul_natCast hQ0.le]
    exact hcard.trans (rpow_le_rpow_of_exponent_le hQ hB)
  · have h0 := log_natCast_nonneg (Fintype.card V)
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hl 2) _).trans hlog
  · rw [mul_comm]
    exact (le_div_iff₀ hQ0).mp hmax

end Ramsey
