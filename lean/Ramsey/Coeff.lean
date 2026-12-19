import Ramsey.Basic

/-! Coefficients in the independent set recurrence for Proposition 7. -/

noncomputable section
open Finset
namespace Ramsey

def coeff (q : ℝ) (h l m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (h.choose (m-j) : ℝ) * (l.choose j : ℝ) * q^(j.choose 2)

theorem coeff_base (q : ℝ) (h m : ℕ) : coeff q h 0 m = (h.choose m : ℝ) := by
  simp [coeff, sum_range_succ']

theorem coeff_zero (q : ℝ) (h l : ℕ) : coeff q h l 0 = 1 := by
  simp [coeff]

private theorem choose_scale {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {l l' : ℕ}
    (ht : (l' : ℝ) ≤ q*l) (j : ℕ) :
    (l'.choose j : ℝ) ≤ q^j * (l.choose j : ℝ) := by
  have hh : l' ≤ l := Nat.cast_le (α := ℝ) |>.mp
    (ht.trans (mul_le_of_le_one_left (Nat.cast_nonneg l) hq'))
  have step (i : ℕ) : ((l'-i : ℕ) : ℝ) ≤ q * ((l-i : ℕ) : ℝ) := by
    by_cases hi : i ≤ l'
    · rw [Nat.cast_sub hi, Nat.cast_sub (hi.trans hh)]
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hq']
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hi), Nat.cast_zero]
      positivity
  have fac (i : ℕ) : (l'.descFactorial i : ℝ) ≤ q^i * (l.descFactorial i : ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul]
      calc
        _ ≤ (q * ((l-i : ℕ) : ℝ)) * (q^i * (l.descFactorial i : ℝ)) :=
          mul_le_mul (step i) ih (by positivity) (by positivity)
        _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < (j.factorial : ℝ) by exact_mod_cast j.factorial_pos)
  rw [mul_left_comm (j.factorial : ℝ) (q^j), ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact fac j

theorem coeff_step {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (h l l' m : ℕ)
    (ht : (l' : ℝ) ≤ q*l) :
    coeff q h l (m+1) + coeff q h l' m ≤ coeff q h (l+1) (m+1) := by
  unfold coeff
  rw [sum_range_succ' (n := m+1), sum_range_succ' (n := m+1),
    add_right_comm, ← sum_add_distrib]
  refine add_le_add (sum_le_sum fun j _ => ?_) (by simp)
  simp only [Nat.succ_sub_succ_eq_sub]
  rw [Nat.choose_succ_succ l j, Nat.cast_add, mul_add, add_mul]
  rw [add_comm _ ((h.choose (m-j) : ℝ) * (l.choose (j+1) : ℝ) * q^((j+1).choose 2))]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (h.choose (m-j) : ℝ) * (q^j * (l.choose j : ℝ)) * q^(j.choose 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (choose_scale hq hq' ht j)
        (by positivity)) (by positivity)
    _ = _ := by rw [Nat.choose_succ_succ j 1, Nat.choose_one_right, pow_add]; ring

end Ramsey
