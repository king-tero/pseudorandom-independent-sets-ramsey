import Ramsey.Parameters

/-! Scalar budgets for the initial sample and the successive tests. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {Q C D T M R Z E ε τ K P b u X Y z : ℝ} {r i : ℕ}

theorem Controls.room (c : Controls C E Z ε τ K P r) (hb : 0 ≤ b) :
    10000*(C+1)*exp b ≤ exp (K*(b+1)) := by
  rw [← le_div_iff₀ (exp_pos b), ← exp_sub]
  have hk : 1 ≤ K := by linarith [c.k]
  linarith [c.k0, add_one_le_exp (K*(b+1)-b), mul_le_mul_of_nonneg_right hk hb]

theorem Controls.reserve (c : Controls C E Z ε τ K P r)
    (hb : 0 ≤ b) (hu : 0 < u) (hr : 0 < R) (hR : R ≤ u * exp b)
    (hx : R * exp (K*(b+1)) ≤ X) :
    10000*C*R^2 ≤ X*u := by
  have hc := c.c
  have h1 := mul_le_mul_of_nonneg_right
    (show 10000*C*exp b ≤ exp (K*(b+1)) by linarith [c.room hb, exp_pos b]) hu.le
  have h2 : 10000*C*R ≤ u*exp (K*(b+1)) := by
    linarith [mul_le_mul_of_nonneg_left hR (show 0 ≤ 10000*C by positivity)]
  linarith [mul_le_mul_of_nonneg_right h2 hr.le, mul_le_mul_of_nonneg_right hx hu.le]

theorem first_budget (c : Controls C E Z ε τ K P r)
    (hb : 0 ≤ b) (hu : 0 < u) (hr : 0 < R) (hR : R ≤ u * exp b)
    (hx : R * exp (K*(b+1)) ≤ X) :
    100 ≤ P*(b+1) ∧ 4*C*R^2/u ≤ X/2 ∧
    exp (-(P*(b+1))/16) ≤ exp (-(K*(b+1)))/100 ∧
    Z * exp (-(P*(b+1))*ε/16) * (C*R^2/u) ≤ u/10^8 := by
  have hc := c.c
  have hz := c.z
  have h1 : 0 < X := lt_of_lt_of_le (by positivity) hx
  refine ⟨by nlinarith [c.p], (div_le_iff₀ hu).mpr ?_, ?_, ?_⟩
  · linarith [c.reserve hb hu hr hR hx, mul_pos h1 hu]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<100), mul_comm, ← le_div_iff₀ (exp_pos _),
      ← exp_sub]
    apply le_trans _ (add_one_le_exp _)
    nlinarith [c.p0]
  · have hex : 10^8*Z*C ≤ exp (P*(b+1)*ε/16 - 2*b) := by
      apply le_trans _ (add_one_le_exp _)
      linarith [c.p1, mul_le_mul_of_nonneg_right c.p1 hb,
        mul_nonneg (mul_nonneg hz.le hc.le) hb]
    rw [exp_sub, le_div_iff₀ (exp_pos _), two_mul, exp_add] at hex
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR 2)
      (show 0 ≤ 10^8*Z*C by positivity)
    rw [neg_mul, neg_div, exp_neg]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hex (sq_nonneg u)]


def votes (r : ℕ) := 8*r+1

theorem next_budget (c : Controls C E Z ε τ K P r)
    (hb : 0 ≤ b) (hu : 0 < u) (hr : 0 < R) (hR : R ≤ u * exp b)
    (hu' : u ≤ (1+2*√C)*R) (hz : 9/10 * u ≤ z)
    (hx : R * exp (K*(b+1)) ≤ X) (hy : R * exp (K*(b+1)) ≤ Y) :
    C*R^2 / X ≤ u/1000 ∧ 25*C*R^2 / z ≤ Y/100 ∧ u ≤ Y := by
  have hc := c.c
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hy' : 0 < Y := lt_of_lt_of_le (by positivity) hy
  refine ⟨(div_le_iff₀ hx').mpr ?_, (div_le_iff₀ (by linarith : 0 < z)).mpr ?_, ?_⟩
  · linarith [c.reserve hb hu hr hR hx, mul_pos hx' hu]
  · linarith [c.reserve hb hu hr hR hy, mul_le_mul_of_nonneg_left hz hy'.le, mul_pos hy' hu]
  · have h1 : 1+2*√C ≤ 10000*(C+1)*exp b := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_exp hb))
      nlinarith [sq_sqrt hc.le,sq_nonneg (√C-1)]
    exact hu'.trans ((mul_comm _ R).le.trans
      ((mul_le_mul_of_nonneg_left (h1.trans (c.room hb)) hr.le).trans hy))

theorem votes_budget (c : Controls C E Z ε τ K P r)
    (hb : 0 ≤ b) (hm : 0 < M) {A H : ℝ} (ha : K*(b+1) ≤ A) :
    let q := A/r
    let p := exp ((votes r:ℝ)*(1-q))
    0 ≤ q ∧ p ≤ 1/1000 ∧ M*p ≤ M * exp (-min (2*A) H)/100 := by
  intro q p
  have hr : (4:ℝ) ≤ r := by exact_mod_cast c.r4
  have hr0 : 0 < (r:ℝ) := by linarith
  have ha' : K ≤ A := le_trans (le_mul_of_one_le_right (by linarith [c.k])
    (by linarith)) ha
  have ha1 : 1000 ≤ A := c.k.trans ha'
  have hq : 2 ≤ q := by
    rw [show q = A/r from rfl, le_div_iff₀ hr0]
    nlinarith [c.k1,c.err]
  have hbound : (votes r : ℝ)*(1-q) ≤ -4*A := by
    have ht : (r:ℝ)*q = A := mul_div_cancel₀ _ hr0.ne' |>.trans rfl
    unfold votes
    push_cast
    nlinarith
  have hp : p ≤ exp (-4*A) := exp_le_exp.mpr hbound
  refine ⟨by linarith, hp.trans ?_, (mul_le_mul_of_nonneg_left hp hm.le).trans ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm,
      ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
    linarith [add_one_le_exp (-(-4*A))]
  · rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hm.le
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<100), mul_comm, ← le_div_iff₀ (exp_pos _),
      ← exp_sub]
    linarith [min_le_left (2*A) H, add_one_le_exp (-min (2*A) H- -4*A)]

end Ramsey
