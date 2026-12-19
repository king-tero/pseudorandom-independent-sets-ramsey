import Ramsey.Basic

/-! Uniform finite averages and independent draws with replacement. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

variable {I V : Type} [Fintype I] [Fintype V]

theorem avg_sum (f : V → I → ℝ) :
    avg (fun v => ∑ i, f v i) = ∑ i, avg (fun v => f v i) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem avg_div (f : V → ℝ) (d : ℝ) :
    avg (fun v => f v / d) = avg f / d := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  ring

theorem avg_prod_apply [DecidableEq I] (f : I → V → ℝ) :
    avg (fun s : I → V => ∏ i, f i (s i)) = ∏ i, avg (f i) := by
  simp only [avg, prod_div_distrib, ← Fintype.prod_sum f, Fintype.card_fun,
    Nat.cast_pow, prod_const, card_univ]

variable [Nonempty V]

theorem avg_const (c : ℝ) : avg (fun _ : V => c) = c := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀ _ h]

theorem avg_apply [DecidableEq I] (f : V → ℝ) (i : I) :
    avg (fun s : I → V => f (s i)) = avg f := by
  have h := avg_prod_apply (fun j : I => fun x : V => if i = j then f x else 1)
  have he (j : I) :
      avg (fun x : V => if i = j then f x else 1) = if i = j then avg f else 1 := by
    by_cases h' : i = j <;> simp [h', avg_const]
  simpa only [Fintype.prod_ite_eq, he] using h

theorem avg_apply_mul_apply [DecidableEq I] (f g : V → ℝ) (i j : I) :
    avg (fun s : I → V => f (s i) * g (s j)) =
      avg f * avg g + if i = j then avg (fun x => f x * g x) - avg f * avg g else 0 := by
  by_cases hij : i = j
  · subst j
    rw [avg_apply (fun x => f x * g x) i]
    simp only [↓reduceIte]
    ring
  let F (k : I) (x : V) := (if i = k then f x else 1) * (if j = k then g x else 1)
  have he (k : I) : avg (F k) =
      (if i = k then avg f else 1) * (if j = k then avg g else 1) := by
    by_cases hi : i = k
    · subst k
      simp [F, Ne.symm hij]
    by_cases hj : j = k <;> simp [F, hi, hj, avg_const]
  have h := avg_prod_apply F
  simp only [he, F, prod_mul_distrib, Fintype.prod_ite_eq] at h
  simpa only [hij, ↓reduceIte, add_zero] using h

theorem avg_sample (f : V → ℝ) {l : ℕ} (hl : 0 < l) :
    avg (fun s : Fin l → V => (∑ i, f (s i)) / l) = avg f := by
  rw [avg_div, avg_sum]
  simp [avg_apply, mul_div_cancel_left₀ _ (show (l : ℝ) ≠ 0 by positivity)]

theorem avg_sample_mul (f g : V → ℝ) {l : ℕ} (hl : 0 < l) :
    avg (fun s : Fin l → V => ((∑ i, f (s i)) / l) * ((∑ j, g (s j)) / l)) =
      avg f * avg g + (avg (fun x => f x * g x) - avg f * avg g) / l := by
  simp only [div_mul_div_comm, sum_mul_sum, avg_div, avg_sum, avg_apply_mul_apply,
    sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Ramsey
