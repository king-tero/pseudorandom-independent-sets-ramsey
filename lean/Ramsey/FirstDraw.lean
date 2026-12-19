import Ramsey.Tests

/-! Loss, retention, and the weighted error for the initial sample. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

private theorem chance_mul_le {Ω : Type} [Fintype Ω] (E : Ω → Prop) (a : ℝ) (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, E x → a ≤ f x) : chance E * a ≤ avg f := by
  rw [chance, avg, avg, div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  by_cases h : E x
  · rw [ite_eq_left h, one_mul]
    exact he x h
  · rw [ite_eq_right h, zero_mul]
    exact hf x

private theorem exp_neg_one : exp (-1) ≤ 3/8 := by
  have h := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [h]

variable {V : Type}

private def draw (F : Finset V) (x : V) : ℝ := if x ∈ F then 1 else 0

private theorem hits_sum (F : Finset V) {l : ℕ} (s : Fin l → V) :
    (hits F s : ℝ) = ∑ i, draw F (s i) := by
  simp only [hits, draw, sum_boole]

variable [Fintype V] [Nonempty V]

private theorem avg_draw (F : Finset V) {Q : ℝ} (hq : 0 < Q) :
    avg (draw F) = rate Q F / Q := by
  simp only [avg, draw, sum_boole, rate]
  rw [show univ.filter (fun x => x ∈ F) = F by ext; simp]
  field_simp

theorem first_loss (F : Finset V) {Q P ε τ : ℝ} {l : ℕ} (hq : 0 < Q) (hp : 0 < P)
    (he : 0 < ε) (hl : (l : ℝ) ≤ 2*P*Q) (hf : rate Q F ≤ τ) :
    chance (fun s : Fin l → V => ε*P/2 < (hits F s : ℝ)) ≤ 4*τ/ε := by
  have hrate : 0 ≤ rate Q F := by unfold rate; positivity
  have h : avg (fun s : Fin l → V => (hits F s : ℝ)) ≤ 2*P*τ := by
    simp only [hits_sum, avg_sum, avg_apply, avg_draw F hq, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    calc
      _ ≤ (2*P*Q) * (rate Q F / Q) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = 2*P * rate Q F := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
  have hm := (chance_mul_le (fun s : Fin l → V => ε*P/2 < (hits F s : ℝ)) (ε*P/2)
    (fun s => (hits F s : ℝ)) (fun _ => Nat.cast_nonneg _) (fun _ h => h.le)).trans h
  rw [le_div_iff₀ he]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hm]

private theorem avg_exp_draw (F : Finset V) {Q : ℝ} (hq : 0 < Q) :
    avg (fun x => exp (-draw F x)) ≤ exp (-(5/8) * (rate Q F / Q)) := by
  have hx (x : V) : exp (-draw F x) = (exp (-1) - 1) * draw F x + 1 := by
    by_cases h : x ∈ F <;> simp [draw, h]
  have ha : avg (fun x => exp (-draw F x)) = (exp (-1) - 1) * avg (draw F) + 1 := by
    simp only [avg, hx, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [add_div, div_self (by positivity), mul_div_assoc]
  rw [ha, avg_draw F hq]
  refine le_trans (add_le_add_left ?_ 1) (Real.add_one_le_exp _)
  exact mul_le_mul_of_nonneg_right (by linarith only [exp_neg_one]) (by unfold rate; positivity)

theorem first_keep (F : Finset V) {Q P ε : ℝ} {l : ℕ} (hq : 0 < Q) (hp : 0 < P)
    (he : 0 < ε) (hl : P*Q ≤ (l : ℝ)) (hf : ε < rate Q F) :
    chance (fun s : Fin l → V => (hits F s : ℝ) ≤ ε*P/2) ≤ exp (-P * rate Q F / 8) := by
  have hrate := he.trans hf
  have hmean : P * rate Q F ≤ l * (rate Q F / Q) := by
    calc
      _ = P*Q * (rate Q F / Q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  have hprod : avg (fun s : Fin l → V => exp (-(hits F s : ℝ))) =
      avg (fun x => exp (-draw F x))^l := by
    simp only [hits_sum, ← sum_neg_distrib, exp_sum]
    rw [avg_prod_apply (fun _ : Fin l => fun x => exp (-draw F x)), prod_const,
      card_univ, Fintype.card_fin]
  apply le_of_mul_le_mul_right _ (exp_pos (-(ε*P/2)))
  refine (chance_mul_le _ _ (fun s : Fin l → V => exp (-(hits F s : ℝ)))
    (fun _ => (exp_pos _).le) (fun _ h => exp_le_exp.mpr (neg_le_neg h))).trans ?_
  rw [hprod]
  have hnn : 0 ≤ avg (fun x => exp (-draw F x)) := by
    unfold avg
    positivity
  refine (pow_le_pow_left₀ hnn (avg_exp_draw F hq) l).trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  linarith only [hmean, mul_le_mul_of_nonneg_left hf.le hp.le]

private theorem weighted_power (n : ℕ) {w : ℝ} (hw : 0 < w) :
    w * |1-w|^n ≤ (1 + 16^(n+1) * (n+1).factorial) * exp (w/16) := by
  rcases le_total w 1 with h | h
  · have habs : |1-w| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    exact ((mul_le_of_le_one_right hw.le (pow_le_one₀ (abs_nonneg _) habs)).trans h).trans
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (Real.one_le_exp (by positivity)))
  · have habs : |1-w| ≤ w := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    have hpow := Real.pow_div_factorial_le_exp (w/16) (by positivity) (n+1)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hpow
    calc
      _ ≤ w * w^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs n) hw.le
      _ = w^(n+1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := hpow.trans (by
        rw [mul_comm (exp _)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)

theorem weighted_tail {r : ℕ} (hr : 2 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ w P ε : ℝ, 0 < ε → ε < w → 1 ≤ P →
      w * |1-w|^r * exp (-P*w / 8) ≤ K * exp (-P*ε / 16) * (w-1)^2 := by
  let n := r-2
  let K : ℝ := 1 + 16^(n+1) * (n+1).factorial
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro w P ε he hw hp
  have hw₀ := he.trans hw
  have hp₀ : 0 < P := by linarith
  have hexp : exp (w/16) * exp (-P*w/8) ≤ exp (-P*ε/16) := by
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hp hw₀.le, mul_le_mul_of_nonneg_left hw.le hp₀.le]
  have hs : |1-w|^r = |1-w|^n * (w-1)^2 := by
    rw [show r = n+2 from (Nat.sub_add_cancel hr).symm, pow_add, sq_abs, sub_sq_comm]
  rw [hs, ← mul_assoc, mul_right_comm _ ((w-1)^2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ K * exp (w/16) * exp (-P*w/8) :=
      mul_le_mul_of_nonneg_right (weighted_power n hw₀) (exp_pos _).le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp hK.le

end Ramsey
