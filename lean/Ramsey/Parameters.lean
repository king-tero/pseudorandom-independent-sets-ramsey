import Ramsey.Model
import Ramsey.FirstDraw

/-! The constants in the finite covering argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {Q C D T L Z E ε τ K P : ℝ} {a r : ℕ}

structure Controls (C E Z ε τ K P : ℝ) (r : ℕ) : Prop where
  c : 0 < C
  err : 0 < E
  z : 0 < Z
  r4 : 4 ≤ r
  eps : 0 < ε
  small : ε ≤ (1:ℝ)/10^6
  power : 99/100 ≤ (1-ε)^r
  tau : 0 < τ
  sparse : 10^7 * τ ≤ ε
  k0 : 10000*(C+1) ≤ K
  k1 : r*(r+2+200*E) ≤ K
  p0 : 16*(K+100) ≤ P
  p1 : 10^8*Z*C+2 ≤ P*ε/16
  tail : ∀ w t : ℝ, ε < w → 1 ≤ t →
    w * |1-w|^r * exp (-t*w / 8) ≤ Z * exp (-t*ε / 16) * (w-1)^2

theorem Controls.k (c : Controls C E Z ε τ K P r) : 1000 ≤ K := by
  linarith [c.c,c.k0]

theorem Controls.p (c : Controls C E Z ε τ K P r) : 100 ≤ P := by
  linarith [c.k,c.p0]

theorem Bounds.t (h : Bounds G Q C D T L a r) : 2 ≤ T := by
  linarith [h.big,h.c]

theorem Bounds.q3 (h : Bounds G Q C D T L a r) : 3 ≤ Q := by
  have ht : 1 ≤ T := by linarith [h.big,h.c]
  exact le_trans (by linarith [h.big,h.c] : 3 ≤ T)
    ((le_self_pow₀ ht (by norm_num : (20:ℕ) ≠ 0)).trans h.q)

theorem Bounds.d1 (h : Bounds G Q C D T L a r) : 1 ≤ D :=
  (one_le_pow₀ (by linarith [h.big,h.c] : 1 ≤ T)).trans h.d

variable [Nonempty V]

theorem Bounds.l2 (h : Bounds G Q C D T L a r) : 2 ≤ L := by
  have hm : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  linarith [log_nonneg hm,h.ceiling]

theorem Bounds.ltQ (h : Bounds G Q C D T L a r) : log (Fintype.card V) ≤ Q := by
  have htl := le_self_pow₀ (by linarith [h.l2] : 1 ≤ L) (by omega : 2*r+2 ≠ 0)
  have htq := le_self_pow₀ (by linarith [h.t] : 1 ≤ T) (by norm_num : (20:ℕ) ≠ 0)
  linarith [h.ceiling,h.lpow,h.q]

theorem controls (hc : 0 < C) (he : 0 < E) (hr : 4 ≤ r) :
    ∃ Z ε τ K P, Controls C E Z ε τ K P r := by
  obtain ⟨Z, hz, hz'⟩ := weighted_tail (show 2 ≤ r by omega)
  let ε : ℝ := 1 / (10^6 * (r+1:ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hmul : ε * (10^6 * (r+1:ℝ)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hsmall : ε ≤ 1 / 10^6 := by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) r)]
  have hpow := one_add_mul_le_pow (show -2 ≤ -ε by linarith) r
  rw [← sub_eq_add_neg] at hpow
  let K : ℝ := max (10000*(C+1)) (r*(r+2+200*E))
  let P : ℝ := max (16*(K+100)) ((10^8*Z*C+2)*16/ε)
  refine ⟨Z, ε, ε / 10^7, K, P, hc, he, hz, hr, hε, hsmall, ?_, by positivity,
    by linarith, le_max_left _ _, le_max_right _ _, le_max_left _ _, ?_, ?_⟩
  · linarith
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16), ← div_le_iff₀ hε]
    exact le_max_right _ _
  · exact fun w t hw ht => hz' w t ε hε hw ht

end Ramsey
