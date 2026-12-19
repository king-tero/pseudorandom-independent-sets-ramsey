import Ramsey.Tests

/-! Encoding the possible outputs of successive tests up to a doubling threshold. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

theorem encode {V E : Type} (A : Finset V → Prop) (P : ℕ → Finset V → E → Prop)
    (base : Finset E) (next : ℕ → E → Finset E)
    {a H L : ℝ} (ha : 0 < a) (_hH : 0 ≤ H) (h0 : (base.card : ℝ) ≤ exp L)
    (p0 : ∀ S, A S → ∃ W ∈ base, P 0 S W)
    (hs : ∀ (i : ℕ) (W : E), 2^i*a < H → ((next i W).card : ℝ) ≤ exp (L / 2^i))
    (ps : ∀ (i : ℕ) S W, 2^i*a < H → A S → P i S W → ∃ W' ∈ next i W, P (i+1) S W') :
    ∃ (n : ℕ) (F : Finset E), H ≤ 2^n*a ∧ (F.card : ℝ) ≤ exp (3*L) ∧
      ∀ S, A S → ∃ W ∈ F, P n S W := by
  have hex : ∃ n : ℕ, H ≤ 2^n*a := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (H/a) (by norm_num : (1:ℝ) < 2)
    exact ⟨n, ((div_lt_iff₀ ha).mp hn).le⟩
  let n := Nat.find hex
  have hstop : H ≤ 2^n*a := Nat.find_spec hex
  rcases base.eq_empty_or_nonempty with he | hne
  · refine ⟨n, ∅, hstop, by simp [exp_nonneg], ?_⟩
    intro S hS
    obtain ⟨W, hW, _⟩ := p0 S hS
    simp [he] at hW
  have hL : 0 ≤ L := by
    have hc : (1:ℝ) ≤ base.card := by exact_mod_cast card_pos.mpr hne
    exact exp_le_exp.mp (exp_zero.trans_le (hc.trans h0))
  have level (i : ℕ) (hi : i ≤ n) : ∃ F : Finset E,
      (F.card : ℝ) ≤ exp ((3 - 2/2^i)*L) ∧ ∀ S, A S → ∃ W ∈ F, P i S W := by
    induction i with
    | zero => exact ⟨base, by norm_num; exact h0, p0⟩
    | succ i ih =>
      have hstep : 2^i*a < H := lt_of_not_ge (Nat.find_min hex hi)
      obtain ⟨F, hF, hP⟩ := ih (Nat.le_of_succ_le hi)
      refine ⟨F.biUnion (next i), ?_, ?_⟩
      · calc
          _ ≤ ((∑ W ∈ F, (next i W).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
          _ ≤ ∑ _W ∈ F, exp (L / 2^i) := by
            rw [Nat.cast_sum]
            exact sum_le_sum fun W _ => hs i W hstep
          _ = F.card * exp (L / 2^i) := by simp
          _ ≤ exp ((3 - 2/2^i)*L) * exp (L / 2^i) :=
            mul_le_mul_of_nonneg_right hF (exp_nonneg _)
          _ = exp ((3 - 2/2^(i+1))*L) := by
            rw [← exp_add, pow_succ]
            congr 1
            ring
      · intro S hS
        obtain ⟨W, hW, hPW⟩ := hP S hS
        obtain ⟨W', hW', hPW'⟩ := ps i S W hstep hS hPW
        exact ⟨W', mem_biUnion.mpr ⟨W, hW, hW'⟩, hPW'⟩
  obtain ⟨F, hF, hP⟩ := level n le_rfl
  exact ⟨n, F, hstop, hF.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hL)), hP⟩

end Ramsey
