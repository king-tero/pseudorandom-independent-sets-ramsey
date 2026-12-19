import Ramsey.Basic

/-! Two strict binomial tests, using a common bound after multiplying by a factorial. -/

open Real
namespace Ramsey

private theorem product_test {n M J I : ℕ} {A B : ℝ}
    (hn : 0 < n) (hm : 2*n ≤ M) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hj : (n.factorial : ℝ) * J ≤ A^n) (hi : (I : ℝ) ≤ B^n)
    (hab : A*B < (M : ℝ)/2) : J * I < M.choose n := by
  have hhalf : (M : ℝ)/2 ≤ ((M+1-n : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show M ≤ (M+1-n)*2 by omega)
  have h : (n.factorial : ℝ) * ((J : ℝ) * I) < n.factorial * (M.choose n : ℝ) := by
    rw [← mul_assoc]
    calc
      _ ≤ A^n * B^n := mul_le_mul hj hi (by positivity) (by positivity)
      _ = (A*B)^n := (mul_pow A B n).symm
      _ < ((M+1-n : ℕ) : ℝ)^n :=
        pow_lt_pow_left₀ (hab.trans_le hhalf) (mul_nonneg ha hb) hn.ne'
      _ ≤ _ := by
        exact_mod_cast (Nat.pow_sub_le_descFactorial M n).trans_eq
          (Nat.descFactorial_eq_factorial_mul_choose M n)
  exact Nat.lt_of_mul_lt_mul_left (a := n.factorial) (by exact_mod_cast h)

theorem choose_test {n p I N : ℕ} {C : ℝ} (hn : 0 < n) (hc : 1 ≤ C)
    (hp : 4*C^2*(p : ℝ) < n) (hM : 2*n ≤ p^2)
    (hi : (I : ℝ) ≤ (C * (p * √(p : ℝ)) / n)^n)
    (hN : (N : ℝ) ≤ n * √(p : ℝ) / (4*C)) :
    I * I < (p^2).choose n ∧ N.choose n * I < (p^2).choose n := by
  have hc' : 0 < C := by linarith
  have hp' : 0 < p := by
    by_contra! h
    have : p = 0 := by omega
    subst p
    simp at hM
    omega
  let A := (n : ℝ) * √(p : ℝ) / (4*C)
  have hprod : A * (C * (p * √(p : ℝ)) / n) < ((p^2 : ℕ) : ℝ) / 2 := by
    calc
      _ = (p : ℝ)^2 / 4 := by
        unfold A
        field_simp
        ring_nf
        rw [Real.sq_sqrt (Nat.cast_nonneg p)]
      _ < _ := by
        rw [Nat.cast_pow]
        exact div_lt_div_of_pos_left (by positivity) (by norm_num) (by norm_num)
  have hu : C * (p * √(p : ℝ)) ≤ A := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 4*C^2*p * √(p : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp.le (sqrt_nonneg _)
  have hj : (n.factorial : ℝ) * I ≤ A^n := by
    calc
      _ ≤ (n : ℝ)^n * (C * (p * √(p : ℝ)) / n)^n :=
        mul_le_mul (by exact_mod_cast Nat.factorial_le_pow n) hi (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hu _
  have hk : (n.factorial : ℝ) * N.choose n ≤ A^n := by
    calc
      _ ≤ (N : ℝ)^n := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N n).symm.trans_le
          (Nat.descFactorial_le_pow N n)
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
  have ha : 0 ≤ A := by unfold A; positivity
  exact ⟨product_test hn hM ha (by positivity) hj hi hprod,
    product_test hn hM ha (by positivity) hk hi hprod⟩

end Ramsey
