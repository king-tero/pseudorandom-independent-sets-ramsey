import Ramsey.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choosing the field size uniformly for every sufficiently large clique order. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Real
namespace Ramsey

private theorem prime_window {x : ℝ} (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ≤ (p:ℝ) ∧ (p:ℝ) ≤ 4*x := by
  have hceil := Nat.le_ceil x
  have hp : 0 < (⌈x⌉₊:ℝ) := by linarith
  obtain ⟨p,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.cast_pos.mp hp).ne'
  refine ⟨p,hq,hceil.trans (Nat.cast_le.mpr hl.le), ?_⟩
  have hu' : (p:ℝ) ≤ 2 * (⌈x⌉₊:ℝ) := by exact_mod_cast hu
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

private theorem prime_room {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ log n ∧ 1 ≤ c * ((n:ℝ) / log n) ∧
      (2 * (n:ℝ))^2 ≤ (c * ((n:ℝ) / log n))^3 := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ) < 1))
    |>.const_mul_left (4/c^3)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    hn.eventually (h.bound (by norm_num : (0:ℝ) < 1)),
    hn.eventually (eventually_ge_atTop 1)] with n hl h₀ h1
  have hlog : 0 < log n := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  simp only [norm_eq_abs, one_mul, Real.rpow_one, abs_of_pos hn0,
    show log n ^ (3:ℝ) = log n ^ (3:ℕ) from Real.rpow_ofNat _ _] at h₀
  have h₂ : (2 * (n:ℝ))^2 ≤ (c * ((n:ℝ) / log n))^3 := by
    have hs := (le_abs_self _).trans h₀
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hs
    rw [mul_pow c, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right hs (sq_nonneg (n:ℝ)) using 1 <;> ring
  refine ⟨hl, ?_, h₂⟩
  by_contra! ht
  have hl1 := pow_lt_pow_left₀ ht (by positivity) (by decide : (3:ℕ) ≠ 0)
  nlinarith

theorem prime_scale {A C : ℝ} (ha : 0 < A) (hc : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ c * ((n:ℝ) / log n) ≤ (p:ℝ) ∧
        A*p*log p ≤ (n:ℝ) ∧ 4*C^2*(p:ℝ) < n ∧ 2*n ≤ p^2 ∧
        (n:ℝ) ≤ p * √(p:ℝ) := by
  let c := 1 / (32 * (A+C^2+1))
  have hc0 : 0 < C := by linarith
  have hpos : 0 < c := by unfold c; positivity
  have he : c * (32*(A+C^2+1)) = 1 := by unfold c; field_simp
  have hca : 4*A*c ≤ 1 := by nlinarith [mul_nonneg hpos.le (sq_nonneg C)]
  have hcc : 16*C^2*c < 1 := by nlinarith [mul_pos hpos ha, mul_nonneg hpos.le (sq_nonneg C)]
  have hc1 : 4*c ≤ 1 := by nlinarith [mul_pos hpos ha, mul_nonneg hpos.le (sq_nonneg C)]
  refine ⟨c,hpos,?_⟩
  filter_upwards [prime_room hpos, eventually_ge_atTop 1] with n hr hn
  obtain ⟨hl,hx,h2⟩ := hr
  obtain ⟨p,hp,hpx,hp4⟩ := prime_window hx
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : 1 ≤ (p:ℝ) := hx.trans hpx
  have hlog : 0 < log n := by linarith
  have hu : (p:ℝ) * log n ≤ 4 * c * n := by
    rw [← mul_assoc, ← mul_div_assoc] at hp4
    exact (le_div_iff₀ hlog).mp hp4
  have hu' : (p:ℝ) ≤ 4*c*n := by nlinarith
  have hpn : (p:ℝ) ≤ n := by nlinarith
  have hs : 2*(n:ℝ) ≤ p*√(p:ℝ) := by
    have hw := h2.trans (pow_le_pow_left₀ (by positivity) hpx 3)
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow (p:ℝ), Real.sq_sqrt hp0.le]
    exact hw.trans_eq (by ring)
  refine ⟨p,hp,hpx,?_,?_,?_,by linarith⟩
  · calc
      _ ≤ A*p*log n := mul_le_mul_of_nonneg_left (log_le_log hp0 hpn) (by positivity)
      _ ≤ n := by linarith only [mul_le_mul_of_nonneg_left hu ha.le,
        mul_le_mul_of_nonneg_right hca hn0.le]
  · linarith only [mul_lt_mul_of_pos_right hcc hn0,
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ 4*C^2 by positivity)]
  · have hsq := (Real.sqrt_le_left hp0.le).mpr (show (p:ℝ) ≤ (p:ℝ)^2 by nlinarith)
    have : 2*(n:ℝ) ≤ (p:ℝ)^2 := by nlinarith
    exact_mod_cast this

end Ramsey

