import Ramsey.Spanning

/-! Counting spanning subsets of the nonzero binary vectors. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey.Binary

private theorem choose_half {x y : ℕ} (h : 2 * x ≤ y) (m : ℕ) :
    2^m * x.choose m ≤ y.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    rw [mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, pow_succ]
    calc
      _ = (2^m * x.choose m) * (2 * (x - m)) := by ring
      _ ≤ y.choose m * (y - m) := Nat.mul_le_mul ih (by omega)

variable {r : ℕ}

private def zeros (u : Vec r) : Finset (Vec r) :=
  (univ.erase 0).filter fun x => ∑ i, u i * x i = 0

private theorem zeros_half {u : Vec r} (hu : u ≠ 0) :
    2 * (zeros u).card ≤ (univ.erase (0 : Vec r)).card := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let e : Vec r := fun i => if j = i then 1 else 0
  have hinj : (zeros u).card ≤ ((univ.erase 0) \ zeros u).card := by
    refine card_le_card_of_injOn (fun x => x + e) ?_ (fun _ _ _ _ h => add_right_cancel h)
    intro x hx
    have hx0 := (mem_filter.mp hx).2
    have hne : ∑ i, u i * (x + e) i ≠ 0 := by
      simp only [Pi.add_apply, mul_add, sum_add_distrib, hx0, zero_add]
      simpa [e, sum_mul_boole] using hj
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, fun h => hne (mem_filter.mp h).2⟩
    intro h
    apply hne
    rw [show x + e = 0 from h]
    simp
  rw [two_mul]
  exact (Nat.add_le_add_right hinj _).trans_eq
    (card_sdiff_add_card_eq_card (filter_subset _ _))

theorem spanning_bound (r m : ℕ) (hr : 1 ≤ r) :
    (1 - (2 : ℝ)^r / 2^m) * ((2^r-1 : ℕ).choose m : ℝ) ≤ ((spanning r m).card : ℝ) := by
  let V := univ.erase (0 : Vec r)
  let bad := (V.powersetCard m).filter fun S => ¬ Spans S
  have hV : V.card = 2^r - 1 := by simp [V, Vec, ZMod.card]
  have hlt : V.card < 2^r := by
    rw [hV]
    exact Nat.sub_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hr)).le one_pos
  have hsub : bad ⊆ V.biUnion (fun u => (zeros u).powersetCard m) := by
    intro S hS
    obtain ⟨hmem, hn⟩ := mem_filter.mp hS
    obtain ⟨hSV, hcard⟩ := mem_powersetCard.mp hmem
    by_contra hh
    apply hn
    intro u hu
    by_contra hne
    apply hh
    refine mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hne, mem_univ _⟩, mem_powersetCard.mpr ⟨?_, hcard⟩⟩
    exact fun x hx => mem_filter.mpr ⟨hSV hx, hu x hx⟩
  have hb : 2^m * bad.card ≤ 2^r * (2^r - 1 : ℕ).choose m := by
    calc
      _ ≤ 2^m * ∑ u ∈ V, ((zeros u).powersetCard m).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ ∑ _u ∈ V, V.card.choose m := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun u hu => ?_
        rw [card_powersetCard]
        exact choose_half (zeros_half (mem_erase.mp hu).1) m
      _ = V.card * V.card.choose m := by simp
      _ ≤ 2^r * (2^r - 1 : ℕ).choose m := Nat.mul_le_mul hlt.le (by rw [hV])
  have htot : (spanning r m).card + bad.card = (2^r - 1 : ℕ).choose m := by
    change ((V.powersetCard m).filter Spans).card + _ = _
    rw [← hV, ← card_powersetCard]
    exact card_filter_add_card_filter_not _
  have ht : ((spanning r m).card : ℝ) + bad.card = ((2^r - 1 : ℕ).choose m : ℝ) := by
    exact_mod_cast htot
  have hl : (bad.card : ℝ) ≤ (2 : ℝ)^r * ((2^r - 1 : ℕ).choose m : ℝ) / 2^m := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast hb
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  linarith

end Ramsey.Binary
