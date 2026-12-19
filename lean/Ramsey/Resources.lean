import Ramsey.Setup

/-! Finite budgets for word length and the small-remainder threshold. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Real

namespace Ramsey

variable {M Q τ B δ : ℝ}

private theorem word_length (hm : 0 < M) (hq : 0 < Q)
    (hu : log (M*2) ≤ (B+1) * log Q) {l : ℕ} (hl : 4*(B+1)*(Q*log Q) ≤ (l : ℝ)) :
    M * exp (-(l : ℝ)/(2*Q)) ≤ 1/2 := by
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul, ← log_le_iff_le_exp (by positivity)]
  refine hu.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [hl, Nat.cast_nonneg (α := ℝ) l]

private theorem small_margin (hq : 0 < Q) (hb : 0 < B) (hd : 0 < δ)
    (hu : log M ≤ B * log Q) {R : ℝ} (hR : 0 < R) {u : ℕ} (hu' : 0 < u)
    (hsmall : (u : ℝ) < R * Q^(-δ/10)) :
    log M ≤ (10*B/δ) * margin R u := by
  have hu₀ : 0 < (u : ℝ) := Nat.cast_pos.mpr hu'
  have hlog := log_le_log hu₀ hsmall.le
  rw [log_mul hR.ne' (by positivity), log_rpow hq] at hlog
  have hgap : δ/10 * log Q ≤ margin R u := by
    refine le_trans ?_ (le_max_right _ _)
    rw [log_div hR.ne' hu₀.ne']
    linarith only [hlog]
  calc
    _ ≤ B * log Q := hu
    _ = (10*B/δ) * (δ/10 * log Q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

theorem resources (hm : 1 ≤ M) (hq : 3 ≤ Q) (ht : 0 < τ) (hb : 1 < B)
    (hd : 0 < δ) (hu : log M ≤ B * log Q) :
    let H := Q*log Q
    let l := ⌈4*(B+1)*H⌉₊
    1 ≤ H ∧ 1+Q/τ*log M ≤ (1+B/τ)*H ∧ log (M+1) ≤ (B+1)*H ∧
      M*exp (-(l : ℝ)/(2*Q)) ≤ 1/2 ∧ (l : ℝ) ≤ (4*B+5)*H ∧
      ∀ R : ℝ, 0 < R → 0 < R*Q^(-δ/10) ∧ R*Q^(-δ/10) ≤ R ∧
        (∀ u : ℕ, 0 < u → (u : ℝ) < R*Q^(-δ/10) → log M ≤ (10*B/δ)*margin R u) := by
  intro H l
  have hM : 0 < M := by linarith
  have hQ : 1 ≤ Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hB : 0 < B := by linarith
  have hl₂ : log 2 ≤ log Q := log_le_log (by norm_num) (by linarith)
  have hlog : 1/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hH : 1 ≤ H := by unfold H; nlinarith
  have hbound : log (M*2) ≤ (B+1)*log Q := by
    rw [log_mul hM.ne' (by norm_num), add_mul, one_mul]
    exact add_le_add hu hl₂
  refine ⟨hH, ?_, ?_, word_length hM hQ₀ hbound (Nat.le_ceil _), ?_, ?_⟩
  · calc
      _ ≤ H + Q/τ * (B * log Q) :=
        add_le_add hH (mul_le_mul_of_nonneg_left hu (by positivity))
      _ = _ := by unfold H; ring
  · have hlogH : log Q ≤ H := le_mul_of_one_le_left (log_nonneg hQ) hQ
    calc
      _ ≤ log (M*2) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := hbound.trans (mul_le_mul_of_nonneg_left hlogH (by positivity))
  · have hH₀ : 0 < H := by linarith
    have hl : (l : ℝ) < 4*(B+1)*H + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hl, hH]
  · intro R hR
    refine ⟨by positivity, ?_, fun u hu' hs => small_margin hQ₀ hB hd hu hR hu' hs⟩
    exact mul_le_of_le_one_right hR.le (rpow_le_one_of_one_le_of_nonpos hQ (by linarith))

end Ramsey
