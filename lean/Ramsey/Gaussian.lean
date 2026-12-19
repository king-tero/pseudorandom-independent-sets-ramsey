import Ramsey.Envelope
import Ramsey.Finite

/-! A finite exponential bound for independent sets by completing the square. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset

namespace Ramsey

private theorem cut_le_ratio {M d : ℕ} {μ lam : ℝ} (hM : 0 < M)
    (hμ : 0 < μ) (hl : μ ≤ lam) : (cut M d μ : ℝ) ≤ (M : ℝ) * lam / (d + lam) := by
  have hlam := hμ.trans_le hl
  have h : 0 < μ / (((d : ℝ) + μ) / M) := by positivity
  calc
    _ ≤ μ / (((d : ℝ) + μ) / M) := by
      rw [cut, Nat.cast_sub (Nat.ceil_pos.mpr h), Nat.cast_one]
      exact (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one h.le)).le
    _ ≤ _ := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (M : ℝ) * d)]

private theorem normalize {M R ρ H b : ℝ} (hr : 0 < R) (ha : M - R = R * Real.exp H)
    (hb : ρ = Real.exp (-b)) (m : ℕ) :
    envelope M R ρ m / R^m =
      ∑ j ∈ range (m+1), (m.choose j : ℝ) * Real.exp (H*j - b*(j.choose 2 : ℝ)) := by
  rw [envelope, div_eq_iff (by positivity), sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : H*j - b*(j.choose 2 : ℝ) = j*H + (j.choose 2 : ℝ)*(-b) := by ring
  rw [ha, hb, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, he, Real.exp_add,
    show R^m = R^(m-j)*R^j by rw [← pow_add, Nat.sub_add_cancel hj']]
  ring

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} {μ lam : ℝ}

theorem gaussian_sum (hd : regular G d) (hp : 0 < d) (hm : least G μ)
    (hl : μ ≤ lam) (hM : d < Fintype.card V) (m : ℕ) :
    let M : ℝ := Fintype.card V
    let H := Real.log ((d : ℝ) / lam)
    let R := M * lam / (d + lam)
    let b := -Real.log (1 - (d : ℝ) / M)
    (m.factorial : ℝ) * iSets G m / R^m ≤
      ∑ j ∈ range (m+1), (m.choose j : ℝ) * Real.exp (H*j - b*(j.choose 2 : ℝ)) := by
  intro M H R b
  obtain ⟨hμ, hdμ⟩ := least_range hd hp hm
  have hM₀ : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hlam := hμ.trans_le hl
  have hR : 0 < R := by unfold R; positivity
  have hRM : R ≤ M := by
    rw [show R = M * lam / (d + lam) from rfl, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hM₀.le
  let q := 1 - ((d : ℝ) + μ) / M
  let ρ := 1 - (d : ℝ) / M
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hM₀).mpr hdμ)
  have hqρ : q ≤ ρ := sub_le_sub_left (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hμ.le) hM₀.le) _
  have hρ : ρ ≤ 1 := sub_le_self _ (by positivity)
  have hh := cut_lt Fintype.card_pos hp hμ (M := Fintype.card V)
  have hs := envelope_mono (Nat.cast_nonneg _)
    (cut_le_ratio (M := Fintype.card V) (d := d) Fintype.card_pos hμ hl) hRM hq hqρ hρ m
  have hcount := (mul_le_mul_of_nonneg_left (finite_bound hd hp hm m)
    (Nat.cast_nonneg m.factorial)).trans ((envelope_bound hh.le hq m).trans hs)
  refine (div_le_div_of_nonneg_right hcount (pow_nonneg hR.le m)).trans_eq
    (normalize hR ?_ ?_ m)
  · unfold H R
    rw [Real.exp_log (by positivity)]
    field_simp
    ring
  · have hlt : (d : ℝ) < M := Nat.cast_lt.mpr hM
    unfold b ρ
    rw [neg_neg, Real.exp_log (sub_pos.mpr ((div_lt_one hM₀).mpr hlt))]

private theorem choose_two_real (j : ℕ) : (j.choose 2 : ℝ) = (j : ℝ) * (j - 1 : ℝ) / 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.choose_succ_succ j 1, Nat.cast_add, Nat.choose_one_right, ih, Nat.cast_succ]
    ring

theorem gaussian_term (H v : ℝ) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Real.exp (H*j - b*(j.choose 2 : ℝ)) ≤
      Real.exp (-v)^j * Real.exp ((H+v+b/2)^2/(2*b)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, choose_two_real,
    ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (H + v + b/2 - b*j)]

theorem gaussian (hd : regular G d) (hp : 0 < d) (hm : least G μ)
    (hl : μ ≤ lam) (hM : d < Fintype.card V) (m : ℕ) (v : ℝ) :
    let M : ℝ := Fintype.card V
    let H := Real.log ((d : ℝ) / lam)
    let R := M * lam / (d + lam)
    let b := -Real.log (1 - (d : ℝ) / M)
    (m.factorial : ℝ) * iSets G m / R^m ≤
      (1 + Real.exp (-v))^m * Real.exp ((H+v+b/2)^2/(2*b)) := by
  intro M H R b
  have hM₀ : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : (d : ℝ) < M := Nat.cast_lt.mpr hM
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr ((div_lt_one hM₀).mpr hlt))
    (sub_lt_self _ (by positivity)))
  refine (gaussian_sum hd hp hm hl hM m).trans ?_
  rw [add_comm 1, add_pow, sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (gaussian_term H v hb j)
    (Nat.cast_nonneg (m.choose j))).trans_eq ?_
  rw [one_pow]
  ring

end Ramsey
