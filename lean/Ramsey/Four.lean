import Ramsey.FourUpper
import Ramsey.FourLower

/-! Ramsey thresholds for one or two copies of the four-cycle against a clique. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter

/-- Least order from which no avoiding colouring is possible. -/
def thresholdOrder (exampleAt : ℕ → ℝ → Prop) (n : ℕ) :=
  sInf {N : ℕ | ¬exampleAt n N}

def rFour (n : ℕ) := thresholdOrder oneExample n
def rFourTwo (n : ℕ) := thresholdOrder twoExample n

private theorem both_upper {n : ℕ} (hn : exp 300 ≤ (n:ℝ)) :
    ¬twoExample n ⌈(2048 * (n / log n))^2⌉₊ ∧ ¬oneExample n ⌈(2048 * (n / log n))^2⌉₊ := by
  have hu : ¬twoExample n ⌈(2048 * (n / log n))^2⌉₊ := by
    rintro ⟨V,inst,G,H,hm,h⟩
    exact (four_upper hn h).not_ge ((Nat.le_ceil _).trans hm)
  refine ⟨hu,?_⟩
  rintro ⟨V,inst,G,hm,hf,hi⟩
  refine hu ⟨V,inst,G,⊥,hm,hf,?_,disjoint_bot_right,by simpa using hi⟩
  intro x y _ z t hx
  exact ((SimpleGraph.bot_adj x z).mp hx).elim

theorem four_cycle : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
    c₁*n*√((n:ℝ) / log n) < (rFour n:ℝ) ∧
    c₂*((n:ℝ) / log n)^2 < (rFourTwo n:ℝ) ∧
    (rFourTwo n:ℝ) ≤ 4194305 * ((n:ℝ) / log n)^2 := by
  obtain ⟨c₁,c₂,h1,h2,h⟩ := four_lower
  refine ⟨c₁,c₂,h1,h2,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_ge_atTop (exp 300)),
    ht.eventually (eventually_ge_atTop 2)] with n hl hn hn2
  obtain ⟨hu₂,hu₁⟩ := both_upper hn
  let M := ⌈(2048 * (n / log n))^2⌉₊
  have hx : ¬oneExample n (rFour n) :=
    Nat.sInf_mem (s := {N : ℕ | ¬oneExample n N}) ⟨M,hu₁⟩
  have hy : ¬twoExample n (rFourTwo n) :=
    Nat.sInf_mem (s := {N : ℕ | ¬twoExample n N}) ⟨M,hu₂⟩
  obtain ⟨⟨V,i,G,hv,hf,hi⟩,W,j,H,J,hw,hj⟩ := hl
  refine ⟨lt_of_not_ge (fun he => hx ⟨V,i,G,he.trans hv,hf,hi⟩),
    lt_of_not_ge (fun he => hy ⟨W,j,H,J,he.trans hw,hj⟩),?_⟩
  have hub : rFourTwo n ≤ M := Nat.sInf_le (s := {N : ℕ | ¬twoExample n N}) hu₂
  have hlog : 0 < log n := log_pos (by linarith)
  have hl1 : 1 ≤ (n:ℝ)/log n :=
    (one_le_div hlog).mpr (by linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ) by linarith)])
  refine (Nat.cast_le.mpr hub).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  linarith [one_le_pow₀ (n := 2) hl1]

end Ramsey

