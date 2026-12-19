import Ramsey.Tests

/-! Finite expectations and simultaneous selection by normalized costs. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V Ω : Type} [Fintype Ω]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_add (f g : Ω → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_fin (W : Finset V) (f : Ω → V → ℝ) :
    avg (fun x => ∑ y ∈ W, f x y) = ∑ y ∈ W, avg (fun x => f x y) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem avg_weight (W : Finset V) (P : Ω → V → Prop) (w : V → ℝ) :
    avg (fun x => ∑ y ∈ W.filter (P x), w y) =
      ∑ y ∈ W, chance (fun x => P x y) * w y := by
  simp only [sum_filter, avg_fin]
  refine sum_congr rfl fun y _ => ?_
  simp only [chance, avg, div_mul_eq_mul_div, sum_mul, ite_mul, zero_mul, one_mul]

theorem avg_card (W : Finset V) (P : Ω → V → Prop) :
    avg (fun x => ((W.filter (P x)).card : ℝ)) = ∑ y ∈ W, chance (fun x => P x y) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using avg_weight W P (fun _ => 1)

theorem chance_mono {P T : Ω → Prop} (h : ∀ x, P x → T x) : chance P ≤ chance T := by
  unfold chance
  refine avg_mono fun x => ?_
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases ht : T x <;> simp [hp, ht]

theorem chance_nonneg (P : Ω → Prop) : 0 ≤ chance P := by
  unfold chance avg
  refine div_nonneg (sum_nonneg fun x _ => ?_) (Nat.cast_nonneg _)
  by_cases hp : P x <;> simp [hp]

private theorem pair_bounds {u v a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u/a + v/b ≤ 1) : u ≤ a ∧ v ≤ b :=
  ⟨(div_le_one ha).mp ((le_add_of_nonneg_right (div_nonneg hv hb.le)).trans h),
   (div_le_one hb).mp ((le_add_of_nonneg_left (div_nonneg hu ha.le)).trans h)⟩

variable [Nonempty Ω]

theorem chance_one (P : Ω → Prop) : chance P ≤ 1 := by
  have h : chance P ≤ avg (fun _ : Ω => (1 : ℝ)) := by
    unfold chance
    refine avg_mono fun x => ?_
    by_cases hp : P x <;> simp [hp]
  simpa only [avg_const] using h

theorem pick_two {f g : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (h : avg f/a + avg g/b < 1) :
    ∃ x, f x ≤ a ∧ g x ≤ b := by
  have hex : ∃ x, f x/a + g x/b ≤ 1 := by
    by_contra! hn
    have hle := avg_mono (f := fun _ => 1) (g := fun x => f x/a + g x/b) fun x => (hn x).le
    rw [avg_const, avg_add, avg_div, avg_div] at hle
    exact h.not_ge hle
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, pair_bounds ha hb (hf x) (hg x) hx⟩

theorem pick_four {f g j k : Ω → ℝ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hj : ∀ x, 0 ≤ j x) (hk : ∀ x, 0 ≤ k x)
    (h : avg f/a + avg g/b + (avg j/c + avg k/d) < 1) :
    ∃ x, f x ≤ a ∧ g x ≤ b ∧ j x ≤ c ∧ k x ≤ d := by
  obtain ⟨x, hfg, hjk⟩ := pick_two
    (f := fun x => f x/a + g x/b) (g := fun x => j x/c + k x/d)
    zero_lt_one zero_lt_one
    (fun x => add_nonneg (div_nonneg (hf x) ha.le) (div_nonneg (hg x) hb.le))
    (fun x => add_nonneg (div_nonneg (hj x) hc.le) (div_nonneg (hk x) hd.le))
    (by simpa only [avg_add, avg_div, div_one] using h)
  obtain ⟨hf', hg'⟩ := pair_bounds ha hb (hf x) (hg x) hfg
  exact ⟨x, hf', hg', pair_bounds hc hd (hj x) (hk x) hjk⟩

end Ramsey
