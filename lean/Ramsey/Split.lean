import Ramsey.Basic

/-! Splitting independent sets into equal blocks and bounding binomial coefficients. -/

set_option autoImplicit false
set_option warningAsError true

open Finset
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private theorem iSets_add (m l : ℕ) : iSets G (m + l) ≤ iSets G m * iSets G l := by
  let A := independent G univ m
  let B := independent G univ l
  have hs : independent G univ (m + l) ⊆ (A ×ˢ B).image (fun p => p.1 ∪ p.2) := by
    intro S hS
    obtain ⟨_, hc, hi⟩ := (mem_independent G).mp hS
    obtain ⟨T, ht, htc⟩ := exists_subset_card_eq (show m ≤ S.card by omega)
    have h₁ : T ∈ A := (mem_independent G).mpr
      ⟨subset_univ _, htc, hi.mono (coe_subset.mpr ht)⟩
    have h₂ : S \ T ∈ B := (mem_independent G).mpr
      ⟨subset_univ _, by rw [card_sdiff_of_subset ht, hc, htc, Nat.add_sub_cancel_left],
        hi.mono (coe_subset.mpr sdiff_subset)⟩
    exact mem_image.mpr ⟨(T, S \ T), mem_product.mpr ⟨h₁, h₂⟩, union_sdiff_of_subset ht⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product A B))

theorem iSets_split (k m : ℕ) : iSets G (k * m) ≤ iSets G m ^ k := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    apply card_le_one.mpr
    intro A hA B hB
    exact (card_eq_zero.mp ((mem_independent G).mp hA).2.1).trans
      (card_eq_zero.mp ((mem_independent G).mp hB).2.1).symm
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (iSets_add G (k * m) m).trans (Nat.mul_le_mul_right _ ih)

private theorem pow_le_choose {c : ℝ} (hc : 1 ≤ c) {m n : ℕ} (h : c * m ≤ n) :
    c ^ m ≤ (n.choose m : ℝ) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero =>
      have : (0 : ℝ) < c * (m.succ : ℝ) := by positivity
      exact absurd h (by simpa using this.not_ge)
    | succ n =>
      have h' : c * m ≤ n := by
        simp only [Nat.cast_succ] at h
        linarith
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (m.succ : ℝ) by positivity)
      calc
        c ^ m.succ * (m.succ : ℝ) = (c * (m.succ : ℝ)) * c ^ m := by
          rw [pow_succ]; ring
        _ ≤ (n.succ : ℝ) * (n.choose m : ℝ) :=
          mul_le_mul h (ih h') (by positivity) (by positivity)
        _ = (n.succ.choose m.succ : ℝ) * (m.succ : ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n m

theorem choose_large {n m : ℕ} (hm : 0 < m) (h : m ≤ n) :
    ((n : ℝ) / m) ^ m ≤ (n.choose m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact pow_le_choose ((one_le_div hm').mpr (by exact_mod_cast h))
    (div_mul_cancel₀ _ hm'.ne').le

end Ramsey
