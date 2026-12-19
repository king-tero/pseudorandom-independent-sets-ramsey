import Ramsey.Means
import Ramsey.Selection
import Ramsey.Majority

/-! The decision made by the encoded selector agrees with a strict majority
of the scores of samples in the sparse set. -/

open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V]

theorem scores_coe (G : SimpleGraph V) (Q : ℝ) (S W : Finset V) (x : V)
    {r l : ℕ} (s : Fin r → Fin l → S) :
    scores G Q W x (fun j t => (s j t).val) = sampleScore G Q S W x s := by
  simp [scores, sampleScore, statistic, hits, near]

theorem vote (G : SimpleGraph V) {Q q : ℝ} (S O W : Finset V) [Nonempty S]
    (x : V) {r l h z : ℕ} (hq : 0 < Q) (hl : 0 < l) (hqq : 0 ≤ q) (b : Prop)
    (hb : (b → valence G Q r S W x ≤ z/(4*Q)) ∧
      (¬ b → 3*z/(4*Q) ≤ valence G Q r S W x))
    (hp : chance (fun s : Fin r → Fin l → S =>
      z/(4*Q) ≤ |sampleScore G Q S W x s - valence G Q r S W x|) ≤ exp (-2*q)) :
    chance (fun s : Fin h → Fin r → Fin l → S =>
      ¬ (x ∈ select G Q O W z (fun k j t => (s k j t).val) ↔ (x ∈ O ∧ b))) ≤
      exp ((h : ℝ)*(1-q)) := by
  let X := fun s : Fin r → Fin l → S => sampleScore G Q S W x s
  let P := fun s => X s < z/(2*Q)
  have hmean : avg X = valence G Q r S W x := expected_score G S W x r hl
  rw [← hmean] at hb hp
  have hsingle : chance (fun s => ¬ (P s ↔ b)) ≤ exp (-2*q) := by
    refine (chance_mono ?_).trans hp
    intro s herr
    change (z : ℝ)/(4*Q) ≤ |X s - avg X|
    apply le_of_not_gt
    intro hs
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hs
    have hmid : (z : ℝ)/(2*Q) = 2*(z/(4*Q)) := by field_simp; ring
    apply herr
    unfold P
    constructor
    · intro hlt
      by_contra hn
      have hneg := hb.2 hn
      rw [mul_div_assoc] at hneg
      linarith only [hlo, hneg, hlt, hmid]
    · intro hy
      linarith only [hhi, hb.1 hy, hmid]
  refine (chance_mono ?_).trans (majority_bound P b hqq hsingle)
  intro s herr hmaj
  apply herr
  rw [select, mem_filter]
  simp only [scores_coe]
  exact and_congr Iff.rfl hmaj

end Ramsey
