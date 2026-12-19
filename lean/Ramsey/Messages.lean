import Ramsey.Encoding
import Ramsey.Model

/-! The initial and transition messages for the successive sparse-set tests. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

def expense (B P Q : ℝ) (h r : ℕ) : ℝ :=
  (2*B+2) * (1 + (h:ℝ)*r) * P * (Q*log Q)

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def basePairs (Q ε P : ℝ) : Finset (Finset V × Finset V) :=
  univ.image fun s : Fin ⌈P*Q⌉₊ → V => (first G ε P s, first G ε P s)

def nextPairs (Q : ℝ) (h r i : ℕ) (W : Finset V × Finset V) : Finset (Finset V × Finset V) :=
  univ.image fun p : Fin (Fintype.card V + 1) × (Fin h → Fin r → Fin ⌈Q/2^i⌉₊ → V) =>
    (W.1, select G Q W.1 W.2 p.1.val p.2)

theorem mem_basePairs (Q ε P : ℝ) (s : Fin ⌈P*Q⌉₊ → V) :
    (first G ε P s, first G ε P s) ∈ basePairs G Q ε P :=
  mem_image.mpr ⟨s, mem_univ _, rfl⟩

theorem mem_nextPairs (Q : ℝ) (h r i : ℕ) (W : Finset V × Finset V)
    {z : ℕ} (hz : z ≤ Fintype.card V) (s : Fin h → Fin r → Fin ⌈Q/2^i⌉₊ → V) :
    (W.1, select G Q W.1 W.2 z s) ∈ nextPairs G Q h r i W :=
  mem_image.mpr ⟨(⟨z, Nat.lt_succ_of_le hz⟩, s), mem_univ _, rfl⟩

variable [Nonempty V] {Q B P : ℝ}

private theorem code_bound (h r n : ℕ) {x : ℝ} (hQ : 3 ≤ Q) (hB : 1 < B)
    (hM : log (Fintype.card V) ≤ B*log Q) (hx : 1 ≤ x) (hn : n ≤ (1+h*r)*⌈x⌉₊) :
    ((Fintype.card V : ℝ) + 1)^n ≤ exp ((2*B+2)*(1+(h:ℝ)*r)*(x*log Q)) := by
  have hV : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hq : 0 < Q := by linarith
  have hlog : log ((Fintype.card V:ℝ) + 1) ≤ (B+1)*log Q := by
    calc
      _ ≤ log ((Fintype.card V:ℝ) * Q) := log_le_log (by positivity) (by nlinarith)
      _ ≤ _ := by rw [log_mul (by positivity) hq.ne']; linarith
  have hlen : (n:ℝ) ≤ (1+(h:ℝ)*r)*(2*x) := by
    have hcast : (n:ℝ) ≤ (1+(h:ℝ)*r)*⌈x⌉₊ := by exact_mod_cast hn
    exact hcast.trans (mul_le_mul_of_nonneg_left
      (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]) (by positivity))
  calc
    _ = exp ((n:ℝ) * log ((Fintype.card V:ℝ) + 1)) := by
      rw [exp_nat_mul, exp_log (by positivity)]
    _ ≤ exp (((B+1)*log Q)*((1+(h:ℝ)*r)*(2*x))) := by
      rw [mul_comm (n:ℝ)]
      exact exp_le_exp.mpr (mul_le_mul hlog hlen (by positivity)
        (mul_nonneg (by linarith only [hB]) (log_nonneg (by linarith))))
    _ = _ := by congr 1; ring

theorem basePairs_size (ε : ℝ) (h r : ℕ) (hQ : 3 ≤ Q) (hB : 1 < B)
    (hM : log (Fintype.card V) ≤ B*log Q) (hP : 1 ≤ P) :
    ((basePairs G Q ε P).card : ℝ) ≤ exp (expense B P Q h r) := by
  have hcard : (basePairs G Q ε P).card ≤ Fintype.card V ^ ⌈P*Q⌉₊ := by
    unfold basePairs
    exact card_image_le.trans (by simp)
  have hx := one_le_mul_of_one_le_of_one_le hP (by linarith : 1 ≤ Q)
  calc
    _ ≤ (Fintype.card V : ℝ) ^ ⌈P*Q⌉₊ := by exact_mod_cast hcard
    _ ≤ ((Fintype.card V : ℝ)+1) ^ ⌈P*Q⌉₊ := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ exp ((2*B+2)*(1+(h:ℝ)*r)*(P*Q*log Q)) :=
      code_bound h r _ hQ hB hM hx (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by unfold expense; congr 1; ring

theorem nextPairs_size (h r i : ℕ) (hQ : 3 ≤ Q) (hB : 1 < B)
    (hM : log (Fintype.card V) ≤ B*log Q) (hP : 1 ≤ P) (hi : (2:ℝ)^i ≤ Q)
    (W : Finset V × Finset V) :
    ((nextPairs G Q h r i W).card : ℝ) ≤ exp (expense B P Q h r / 2^i) := by
  let l := ⌈Q/2^i⌉₊
  have hcard : (nextPairs G Q h r i W).card ≤
      (Fintype.card V + 1) * Fintype.card V ^ (l*r*h) := by
    unfold nextPairs
    exact card_image_le.trans (by simp [l, Fintype.card_prod, pow_mul])
  have hq : 1 ≤ Q/2^i := (one_le_div (by positivity)).mpr hi
  have hx := one_le_mul_of_one_le_of_one_le hP hq
  have hn : 1+l*r*h ≤ (1+h*r)*⌈P*(Q/2^i)⌉₊ := by
    have hl : 1 ≤ l := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hq)
    calc
      _ ≤ l+l*r*h := Nat.add_le_add_right hl _
      _ = (1+h*r)*l := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.ceil_mono (le_mul_of_one_le_left
        (zero_le_one.trans hq) hP))
  calc
    _ ≤ ((Fintype.card V : ℝ)+1) * (Fintype.card V : ℝ) ^ (l*r*h) := by exact_mod_cast hcard
    _ ≤ ((Fintype.card V : ℝ)+1) ^ (1+l*r*h) := by
      rw [pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity)
    _ ≤ exp ((2*B+2)*(1+(h:ℝ)*r)*(P*(Q/2^i)*log Q)) := code_bound h r _ hQ hB hM hx hn
    _ = _ := by unfold expense; congr 1; ring

end Ramsey
