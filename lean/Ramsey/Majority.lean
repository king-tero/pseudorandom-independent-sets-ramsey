import Ramsey.Tests

/-! Chebyshev's inequality and error amplification by strict majority. -/

noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {Ω : Type} [Fintype Ω]

private theorem chance_mul_le_avg (E : Ω → Prop) (X : Ω → ℝ) (t : ℝ)
    (hn : ∀ s, 0 ≤ X s) (ht : ∀ s, E s → t ≤ X s) :
    chance E * t ≤ avg X := by
  unfold chance avg
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (by positivity)
  by_cases he : E s
  · rw [ite_eq_left he, one_mul]
    exact ht s he
  · rw [ite_eq_right he, zero_mul]
    exact hn s

theorem chance_chebyshev (X : Ω → ℝ) {a : ℝ} (ha : 0 < a) :
    chance (fun s => a ≤ |X s - avg X|) * a^2 ≤ variance X := by
  unfold variance
  refine chance_mul_le_avg _ _ _ (fun s => sq_nonneg _) ?_
  intro s hs
  simpa only [sq_abs] using pow_le_pow_left₀ ha.le hs 2

def majority {h : ℕ} (p : Fin h → Prop) : Prop :=
  h < 2 * (univ.filter p).card

private theorem many_errors {h : ℕ} (p : Fin h → Prop) (b : Prop)
    (he : ¬ (majority p ↔ b)) : h ≤ 2 * (univ.filter fun j => ¬ (p j ↔ b)).card := by
  have hc := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ, Fintype.card_fin] at hc
  by_cases hb : b
  · simp [majority, hb] at he ⊢
    omega
  · simp [majority, hb] at he ⊢
    exact he.le

private def weight (E : Ω → Prop) (q : ℝ) (s : Ω) : ℝ :=
  if E s then exp (2*q) else 1

omit [Fintype Ω] in
private theorem weight_product {h : ℕ} (E : Ω → Prop) (q : ℝ) (f : Fin h → Ω) :
    (∏ j, weight E q (f j)) = exp (((univ.filter fun j => E (f j)).card : ℝ) * (2*q)) := by
  rw [exp_nat_mul, ← prod_const, prod_filter]
  rfl

private theorem weight_mean [Nonempty Ω] (E : Ω → Prop) {q : ℝ}
    (hp : chance E ≤ exp (-2*q)) : avg (weight E q) ≤ exp 1 := by
  have h := mul_le_mul_of_nonneg_right hp (exp_pos (2*q)).le
  rw [← exp_add, show -2*q + 2*q = 0 by ring, exp_zero] at h
  calc
    _ ≤ avg (fun s => 1 + (if E s then (1 : ℝ) else 0) * exp (2*q)) := by
      unfold avg
      refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (by positivity)
      by_cases hs : E s <;> simp [weight, hs]
    _ = 1 + chance E * exp (2*q) := by
      unfold chance avg
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_mul,
        add_div, div_self (by positivity), div_mul_eq_mul_div]
    _ ≤ exp 1 := by linarith [add_one_le_exp 1]

theorem majority_bound [Nonempty Ω] (P : Ω → Prop) (b : Prop) {h : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hp : chance (fun s => ¬ (P s ↔ b)) ≤ exp (-2*q)) :
    chance (fun f : Fin h → Ω => ¬ (majority (fun j => P (f j)) ↔ b)) ≤
      exp ((h : ℝ)*(1-q)) := by
  let E := fun s => ¬ (P s ↔ b)
  have hw (s : Ω) : 0 ≤ weight E q s := by unfold weight; split <;> positivity
  rw [mul_sub, exp_sub, le_div_iff₀ (exp_pos _)]
  refine (chance_mul_le_avg _ (fun f : Fin h → Ω => ∏ j, weight E q (f j)) _
    (fun f => prod_nonneg fun j _ => hw (f j)) ?_).trans ?_
  · intro f hf
    have hcount : (h : ℝ) ≤ 2 * ((univ.filter fun j => E (f j)).card : ℝ) := by
      exact_mod_cast many_errors (fun j => P (f j)) b hf
    rw [weight_product, exp_le_exp]
    rw [← mul_assoc, mul_comm _ (2 : ℝ)]
    convert mul_le_mul_of_nonneg_right hcount hq using 1
    congr 5
  · rw [avg_prod_apply (fun _ : Fin h => weight E q), prod_const, card_univ,
      Fintype.card_fin, exp_nat_mul]
    have hnonneg : 0 ≤ avg (weight E q) :=
      div_nonneg (sum_nonneg fun s _ => hw s) (by positivity)
    exact pow_le_pow_left₀ hnonneg (weight_mean E hp) h

end Ramsey
