import Ramsey.FourCount
import Ramsey.ChooseTest
import Ramsey.ColourLift
import Ramsey.PrimeScale

/-! One or two forbidden colours from the same field order. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter

def twoExample (n : ℕ) (x : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V), x ≤ (Fintype.card V : ℝ) ∧
    AvoidsTwo G H n

def oneExample (n : ℕ) (x : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), x ≤ (Fintype.card V : ℝ) ∧
    FourFree G ∧ iSets G n = 0

private theorem lift_square {C : ℝ} {n p : ℕ} [Fact p.Prime] (hc : 1 ≤ C)
    (hn : 8*C ≤ n) (hp : 4*C^2*(p:ℝ) < n) (hM : 2*n ≤ p^2) (hs : (n:ℝ) ≤ p * √(p:ℝ))
    (hi : (iSets (affine (ZMod p)) n : ℝ) ≤ (C * (p * √(p:ℝ)) / n)^n) :
    twoExample n ((p:ℝ)^2) ∧ oneExample n (n * √(p:ℝ) / (8*C)) := by
  have hcp : 0 < C := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hs1 : 1 ≤ √(p:ℝ) := by simpa using sqrt_le_sqrt hp1
  let N := ⌊n * √(p:ℝ) / (4*C)⌋₊
  have hN : (N:ℝ) ≤ n * √(p:ℝ) / (4*C) := Nat.floor_le (by positivity)
  have hsize : Fintype.card (ZMod p × ZMod p) = p^2 := by
    rw [Fintype.card_prod,ZMod.card,sq]
  obtain ⟨h2,h1⟩ := choose_test (Nat.cast_pos.mp hn0) hc hp hM hi hN
  rw [← hsize] at h2 h1
  have hle : N ≤ Fintype.card (ZMod p × ZMod p) := by
    rw [hsize, ← Nat.cast_le (α := ℝ), Nat.cast_pow]
    refine hN.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ (p * √(p:ℝ)) * √(p:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (p:ℝ)^2 := by rw [mul_assoc, Real.mul_self_sqrt (by positivity), sq]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hf := affine_free (ZMod p)
  obtain ⟨H,hh⟩ := two_lift hf h2
  obtain ⟨V,f,G,hg,hf',hi'⟩ := one_lift hf hle h1
  refine ⟨⟨_,inferInstance,_,H,?_,hh⟩, V,f,G,?_,hf',hi'⟩
  · rw [hsize, Nat.cast_pow]
  · rw [hg]
    have hlt : n * √(p:ℝ) / (4*C) < (N:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_mul_of_one_le_right hn0.le hs1]

theorem four_lower : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
    oneExample n (c₁*n*√((n:ℝ) / log n)) ∧ twoExample n (c₂*((n:ℝ) / log n)^2) := by
  obtain ⟨A,C,P,ha,hc,hp,hi⟩ := affine_count
  obtain ⟨c,hc0,h⟩ := prime_scale ha hc
  have hc' : 0 < C := by linarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨√c/(8*C),c^2,by positivity,by positivity,?_⟩
  filter_upwards [h, ht.eventually (eventually_ge_atTop (8*C)),
    ht.eventually (eventually_ge_atTop (P^2 + 1)), ht.eventually (eventually_ge_atTop 2)]
    with n hs hn hnP hn2
  obtain ⟨p,hprime,hl,hu,hp',hM,hnp⟩ := hs
  have : Fact p.Prime := ⟨hprime⟩
  have hP : P ≤ p := by
    by_contra! hv
    have hex : 2*(n:ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast hM
    nlinarith [show 0 ≤ (p:ℝ) by positivity]
  obtain ⟨⟨V,f,G,H,hN,hGH⟩,W,g,J,hj,hf,hj'⟩ := lift_square hc hn hp' hM hnp (hi p hP hu)
  have hlog : 0 < log n := log_pos (by linarith)
  refine ⟨⟨W,g,J,?_,hf,hj'⟩,V,f,G,H,?_,hGH⟩
  · refine le_trans ?_ hj
    have he := sqrt_le_sqrt hl
    rw [Real.sqrt_mul hc0.le] at he
    convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (show 0 ≤ (n:ℝ) by positivity)) (show 0 ≤ 8*C by positivity) using 1
    ring
  · rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hl 2).trans hN

end Ramsey

