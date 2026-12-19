import Ramsey.Expectation

/-! Moments of the signed statistic on independent batches. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V : Type}

def hits (P : Finset V) {l : ℕ} (s : Fin l → V) : ℕ :=
  (univ.filter fun j => s j ∈ P).card

def statistic (Q : ℝ) (P : Finset V) {r l : ℕ} (s : Fin r → Fin l → V) : ℝ :=
  ∏ j, (1 - Q * hits P (s j) / l)

private def singleDraw (Q : ℝ) (P : Finset V) (x : V) : ℝ :=
  1 - Q * (if x ∈ P then 1 else 0)

private theorem single_batch (Q : ℝ) (P : Finset V) {l : ℕ} (hl : 0 < l) (s : Fin l → V) :
    1 - Q * hits P s / l = (∑ i, singleDraw Q P (s i)) / l := by
  simp only [singleDraw, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, sum_boole, hits]
  rw [sub_div, div_self (by positivity)]

variable [Fintype V]

def rate (Q : ℝ) (P : Finset V) : ℝ := Q * P.card / Fintype.card V

private theorem sum_single (Q : ℝ) (P : Finset V) :
    ∑ x, singleDraw Q P x = (Fintype.card V : ℝ) - Q * P.card := by
  simp [singleDraw, sum_sub_distrib, sum_ite_mem, mul_comm]

variable [Nonempty V]

private theorem avg_single (Q : ℝ) (P : Finset V) :
    avg (singleDraw Q P) = 1 - rate Q P := by
  rw [avg, sum_single, sub_div, div_self (by positivity), rate]

private theorem avg_single_mul [DecidableEq V] (Q : ℝ) (P T : Finset V) :
    avg (fun x => singleDraw Q P x * singleDraw Q T x) =
      (1 - rate Q P) * (1 - rate Q T) + Q * rate Q (P ∩ T) - rate Q P * rate Q T := by
  have expand (x : V) : singleDraw Q P x * singleDraw Q T x =
      singleDraw Q P x + singleDraw Q T x - 1 + Q^2 * (if x ∈ P ∩ T then 1 else 0) := by
    by_cases hp : x ∈ P <;> by_cases ht : x ∈ T <;> simp [singleDraw, hp, ht]
    ring
  simp only [avg, expand, sum_add_distrib, sum_sub_distrib, sum_single, sum_const,
    nsmul_eq_mul, mul_one, card_univ, ← mul_sum, sum_ite_mem, univ_inter, rate]
  field_simp
  ring

theorem avg_statistic (Q : ℝ) (P : Finset V) (r : ℕ) {l : ℕ} (hl : 0 < l) :
    avg (fun s : Fin r → Fin l → V => statistic Q P s) = (1 - rate Q P)^r := by
  simp only [statistic, single_batch Q P hl]
  rw [avg_prod_apply (fun _ : Fin r => fun s : Fin l → V => (∑ i, singleDraw Q P (s i)) / l)]
  simp [avg_sample _ hl, avg_single]

theorem avg_statistic_mul [DecidableEq V] (P T : Finset V) (r : ℕ) {Q : ℝ} (hQ : 0 < Q) {l : ℕ} (hl : 0 < l) :
    avg (fun s : Fin r → Fin l → V => statistic Q P s * statistic Q T s) =
      ((1 - rate Q P) * (1 - rate Q T) +
        Q / l * (rate Q (P ∩ T) - rate Q P * rate Q T / Q))^r := by
  simp only [statistic, single_batch Q P hl, single_batch Q T hl, ← prod_mul_distrib]
  rw [avg_prod_apply (fun _ : Fin r => fun s : Fin l → V =>
    ((∑ i, singleDraw Q P (s i)) / l) * ((∑ i, singleDraw Q T (s i)) / l))]
  rw [prod_const, card_univ, Fintype.card_fin, avg_sample_mul _ _ hl,
    avg_single_mul, avg_single, avg_single]
  congr 1
  field_simp
  ring

theorem covariance_statistic [DecidableEq V] (P T : Finset V) (r : ℕ) {Q : ℝ} (hQ : 0 < Q) {l : ℕ} (hl : 0 < l) :
    avg (fun s : Fin r → Fin l → V => statistic Q P s * statistic Q T s) -
      avg (fun s : Fin r → Fin l → V => statistic Q P s) *
        avg (fun s : Fin r → Fin l → V => statistic Q T s) =
    ((1 - rate Q P) * (1 - rate Q T) + Q / l * (rate Q (P ∩ T) - rate Q P * rate Q T / Q))^r -
      ((1 - rate Q P) * (1 - rate Q T))^r := by
  rw [avg_statistic_mul P T r hQ hl, avg_statistic Q P r hl, avg_statistic Q T r hl, ← mul_pow]

end Ramsey
