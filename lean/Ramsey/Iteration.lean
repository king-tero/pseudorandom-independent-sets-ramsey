import Ramsey.Slack
import Ramsey.RowSum
import Ramsey.Vote
import Ramsey.Retain
import Ramsey.Exceptional
import Ramsey.Confidence

/-! A vote at a single vertex, followed by a simultaneous choice for all vertices. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
  {Q C D T L Z ε τ K P b B δ : ℝ} {a r i : ℕ}

private theorem reliable (h : Bounds G Q C D T L a r)
    (c : Controls C (rowCost a r) Z ε τ K P r)
    (S W : Finset V) [Nonempty S] (hs : Q*D/T ≤ (S.card:ℝ))
    (hw : ∀ y ∈ W, normDeg G Q S y ≤ L)
    (hb : 0 ≤ b) (hR : Q*D ≤ S.card * exp b)
    (hi : (2:ℝ)^i * (K*(b+1)) ≤ r * log T)
    {z : ℕ} (hz : 9/10 * (S.card:ℝ) ≤ z) (x : V)
    (hx : ((nbr G (atypical G Q T S) x).card:ℝ) ≤ D*T^4)
    (hy : ((nbr G W x).card:ℝ) ≤ 2*((Fintype.card V:ℝ)/Q)*
      exp (-((2:ℝ)^i * (K*(b+1))))) :
    chance (fun s : Fin r → Fin ⌈Q/2^i⌉₊ → S =>
      z/(4*Q) ≤ |sampleScore G Q S W x s - valence G Q r S W x|) ≤
        exp (-2 * ((2:ℝ)^i * (K*(b+1)) / r)) := by
  have hq : 0 < Q := by linarith [h.q3]
  have hd : 0 < D := by linarith [h.d1]
  have hsc : 0 < (S.card:ℝ) := by
    rw [← Fintype.card_coe]
    positivity
  have hz0 : 0 < (z:ℝ) := by linarith
  let l := ⌈Q/2^i⌉₊
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hw1 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have htl : Q/l ≤ (2:ℝ)^i := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hv := row_variance G h S W hs hw x hx hl hw1 htl
  have he := chance_chebyshev (fun s : Fin r → Fin l → S => sampleScore G Q S W x s)
    (by positivity : 0 < z/(4*Q))
  rw [expected_score G S W x r hl] at he
  have hy' := hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.scale (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le)
  exact confidence c hq hd h.t hb hR hz (by positivity) (chance_nonneg _) hi hy' (he.trans hv)


theorem next_choice (h : Bounds G Q C D T L a r)
    (c : Controls C (rowCost a r) Z ε τ K P r)
    (S O W : Finset V) [Nonempty S] (hs : Q*D/T ≤ (S.card:ℝ))
    (hs' : (S.card:ℝ) ≤ (1+2*√C)*(Q*D)) (hsp : Sparse G Q τ S)
    (hb : 0 ≤ b) (hR : Q*D ≤ S.card * exp b)
    (ho : Initial G Q ε L (K*(b+1)) r S O) (hw : W ⊆ O) (hm : keep S W)
    {H : ℝ} (hi : (2:ℝ)^i * (K*(b+1)) < H)
    (hH : H ≤ r * log T)
    (hM : Q*D * exp (K*(b+1)) ≤ Fintype.card V * exp (-H))
    (hw' : (W.card:ℝ) ≤ Fintype.card V * exp (-((2:ℝ)^i * (K*(b+1))))) :
    ∃ (z : ℕ) (s : Fin (votes r) → Fin r → Fin ⌈Q/2^i⌉₊ → V),
      z ≤ Fintype.card V ∧ keep S (select G Q O W z s) ∧
      ((select G Q O W z s).card:ℝ) ≤
        Fintype.card V * exp (-min (2^(i+1)*(K*(b+1))) H) := by
  let A := (2:ℝ)^i * (K*(b+1))
  let q := A/r
  let p := exp ((votes r:ℝ)*(1-q))
  let N := (Fintype.card V:ℝ)*exp (-min (2*A) H)
  let z := (target G Q ε S W).card
  let l := ⌈Q/2^i⌉₊
  let out (s : Fin (votes r) → Fin r → Fin l → S) :=
    select G Q O W z (fun k j t => (s k j t).val)
  have hq : 0 < Q := by linarith [h.q3]
  have hd : 0 < D := by linarith [h.d1]
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hs0 : 0 < (S.card:ℝ) := by
    rw [← Fintype.card_coe]
    positivity
  obtain ⟨hz,h1,h2⟩ := mean_bounds G h S O W ho hw hm hsp c.eps c.small c.power
    (by linarith [c.sparse,c.tau])
  obtain ⟨E,he,he'⟩ := exceptional G h S hs
  obtain ⟨F,hf,hf'⟩ := degree_exceptions G h W hw'
  have hnk : Q*D * exp (K*(b+1)) ≤ N :=
    hM.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))
      (Nat.cast_nonneg _))
  obtain ⟨hf0,hj,hu⟩ := next_budget c hb hs0 (by positivity) hR hs' hz
    (hM.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hi.le))
      (Nat.cast_nonneg _))) hnk
  have ha : K*(b+1) ≤ A := le_mul_of_one_le_left
    (mul_nonneg (by linarith [c.k]) (by linarith)) (one_le_pow₀ (by norm_num))
  obtain ⟨hqq,hp1,hp2⟩ := votes_budget (H := H) c hb
    (by positivity : 0 < (Fintype.card V:ℝ)) ha
  have accuracy (x : V) (xe : x ∉ E) (xf : x ∉ F) (j : Prop)
      (bounds : (j → valence G Q r S W x ≤ z/(4*Q)) ∧
        (¬ j → 3*z/(4*Q) ≤ valence G Q r S W x)) :
      chance (fun s => ¬(x ∈ out s ↔ (x ∈ O ∧ j))) ≤ p := by
    apply vote G S O W x hq hl hqq j bounds
    exact reliable G h c S W hs (fun y hy => ho.degrees y (hw hy)) hb hR
      (hi.le.trans hH) hz x (he' x xe) (hf' x xf)
  suffices ∃ s, keep S (out s) ∧ ((out s).card:ℝ) ≤ N by
    obtain ⟨s,hkeep,hsize⟩ := this
    refine ⟨z, fun k j t => (s k j t).val, card_le_univ _, hkeep, ?_⟩
    rw [show (2:ℝ)^(i+1)*(K*(b+1)) = 2*A by unfold A; ring]
    exact hsize
  refine retain S O E F _ _ out hs0 ho.retain he (hf.trans hf0) h1 (h2.trans hj) hu
    (exp_pos _).le hp1 hp2 ?_ ?_
  · intro x hx xe xf xn
    obtain ⟨xs,xo⟩ := mem_inter.mp hx
    have hx' : valence G Q r S W x ≤ z/(4*Q) :=
      le_of_not_gt fun hn => xn (mem_filter.mpr ⟨xs,hn⟩)
    simpa only [xo, and_self, iff_true] using accuracy x xe xf True
      ⟨fun _ => hx', fun hn => (hn trivial).elim⟩
  · intro x xe xf xn
    have hx' : 3*z/(4*Q) ≤ valence G Q r S W x :=
      le_of_not_gt fun hn => xn (mem_filter.mpr ⟨mem_univ _,hn⟩)
    simpa only [and_false, iff_false, not_not] using accuracy x xe xf False
      ⟨fun hn => hn.elim, fun _ => hx'⟩

end Ramsey
