import Ramsey.Model
import Ramsey.Neighbours
import Ramsey.Typical
import Ramsey.Atypical

/-! Sum the two covariance estimates separately on the two classes of neighbours. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

def rowCost (a r : ℕ) : ℝ := 2 * (2 * atypicalCost a r + typicalCost a r)

theorem rowCost_pos {a : ℕ} (ha : 2 ≤ a) (r : ℕ) : 0 < rowCost a r := by
  have hA : 0 < (a : ℝ) := by positivity
  have := atypicalCost_pos hA r
  have := typicalCost_pos hA r
  unfold rowCost
  positivity

private theorem small_class {T D L n : ℝ} {k : ℕ} (ht : 1 ≤ T)
    (hd : T^40 ≤ D) (hl : L^k ≤ T) (hn : 0 ≤ n) (hn' : n ≤ D*T^4) :
    L^k*n*(T^20 + n/T^20) ≤ 2*(D^2/T^10) := by
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  have hd0 : 0 < D := (pow_pos ht0 _).trans_le hd
  calc
    _ ≤ T*(D*T^4)*(T^20 + D*T^4/T^20) := by gcongr
    _ = D*T^25 + D^2/T^11 := by field_simp
    _ ≤ D^2/T^10 + D^2/T^10 := by
      refine add_le_add ((le_div_iff₀ (by positivity)).mpr ?_)
        (div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) (pow_le_pow_right₀ ht (by decide)))
      rw [mul_assoc, ← pow_add, sq D]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ht (by decide : 25+10 ≤ 40)).trans hd)
        hd0.le
    _ = _ := (two_mul _).symm

private theorem sum_rows {V : Type} (G : SimpleGraph V) (S U : Finset V) [Nonempty S]
    {Q B : ℝ} {r l : ℕ} (hq : 0 < Q) (hl : 0 < l)
    (h : ∀ y ∈ U, (∑ z ∈ U, covTerm Q (Q/l) r (normDeg G Q S y)
      (normDeg G Q S z) (theta G Q S y z)) ≤ B) :
    variance (fun s : Fin r → Fin l → S => ∑ y ∈ U, statistic Q (near G S y) s) ≤
      (U.card : ℝ) * B := by
  rw [variance_statistic U (near G S) r hq hl]
  simp only [rate_near, rate_inter_near]
  exact (sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul])

theorem row_variance {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Q C D T L : ℝ} {a r : ℕ} (h : Bounds G Q C D T L a r)
    (S W : Finset V) [Nonempty S] (hs : Q*D/T ≤ (S.card:ℝ))
    (hw : ∀ y ∈ W, normDeg G Q S y ≤ L) (x : V)
    (hx : ((nbr G (atypical G Q T S) x).card:ℝ) ≤ D*T^4)
    {l : ℕ} {w : ℝ} (hl : 0 < l) (hw1 : 1 ≤ w) (ht : Q/l ≤ w) :
    variance (fun s : Fin r → Fin l → S => sampleScore G Q S W x s) ≤
      rowCost a r * w^r * (((nbr G W x).card:ℝ) + D^2/T^10) := by
  have hT : 2 ≤ T := by linarith only [h.c, h.big]
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hQ : T ≤ Q := (le_self_pow₀ hT1 (by decide : 20 ≠ 0)).trans h.q
  have hQ0 : 0 < Q := (zero_lt_one.trans_le hT1).trans_le hQ
  have hD : 0 < D := (pow_pos (zero_lt_one.trans_le hT1) 40).trans_le h.d
  have hL : 1 ≤ L := by
    have hV : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
    linarith only [h.ceiling, Real.log_nonneg hV]
  have hLT : L ≤ T := (le_self_pow₀ hL (by omega : 2*r+2 ≠ 0)).trans h.lpow
  have ha : 0 < (a:ℝ) := by exact_mod_cast (by have := h.a2; omega : 0 < a)
  have hr : 2 ≤ r := le_trans (by decide : 2 ≤ 4) h.r4
  have ht0 : 0 ≤ Q/l := by positivity
  let Y := nbr G W x
  let p (y : V) := 1/T < |normDeg G Q S y - 1|
  let B := Y.filter p
  let U := Y.filter fun y => ¬ p y
  let score (Z : Finset V) (s : Fin r → Fin l → S) := ∑ y ∈ Z, statistic Q (near G S y) s
  have hsplit : (fun s : Fin r → Fin l → S => sampleScore G Q S W x s) =
      fun s => score B s + score U s := by
    funext s
    exact (sum_filter_add_sum_filter_not Y p (fun y => statistic Q (near G S y) s)).symm
  have hdeg (y : V) : 0 ≤ normDeg G Q S y := by unfold normDeg; positivity
  have hupper (y : V) (hy : y ∈ Y) := hw y (mem_filter.mp hy).1
  have htail (y : V) (hy : y ∈ Y) :=
    theta_tail G h.a2 hD hQ0 hT h.cn S hs y ((hupper y hy).trans hLT)
  have hB : (B.card : ℝ) ≤ D*T^4 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hx
    intro y hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩,
      (mem_filter.mp (mem_filter.mp hy).1).2⟩
  have hU : (U.card : ℝ) ≤ Y.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hposB := atypicalCost_pos ha r
  have hposU := typicalCost_pos ha r
  have vB : variance (score B) ≤ 2 * atypicalCost a r * w^r * (D^2/T^10) := by
    calc
      _ ≤ (B.card:ℝ) * (atypicalCost a r * w^r * L^(2*r+2) *
          (T^20 + (B.card:ℝ)/T^20)) := by
        refine sum_rows G S B hQ0 hl fun y hy => ?_
        have hy' := (mem_filter.mp hy).1
        exact atypical_row (theta G Q S y) (normDeg G Q S) B ha hT1 h.q hw1 ht0 ht hr hL
          (hdeg y) (hupper y hy') (fun z hz => ⟨hdeg z, hupper z (mem_filter.mp hz).1⟩)
          (theta_range G hQ0 S y) (htail y hy')
      _ = atypicalCost a r * w^r * (L^(2*r+2) * B.card * (T^20 + (B.card:ℝ)/T^20)) := by ring
      _ ≤ atypicalCost a r * w^r * (2 * (D^2/T^10)) :=
        mul_le_mul_of_nonneg_left (small_class hT1 h.d h.lpow (Nat.cast_nonneg _) hB) (by positivity)
      _ = _ := by ring
  have vU : variance (score U) ≤ typicalCost a r * w^r * Y.card := by
    calc
      _ ≤ (U.card:ℝ) * (typicalCost a r * w^r) := by
        refine sum_rows G S U hQ0 hl fun y hy => ?_
        exact typical_row (theta G Q S y) (normDeg G Q S) U ha hT1 hQ hw1 ht0 ht hr h.m
          (hdeg y) (le_of_not_gt (mem_filter.mp hy).2)
          (fun z hz => ⟨hdeg z, le_of_not_gt (mem_filter.mp hz).2⟩)
          (theta_range G hQ0 S y) (htail y (mem_filter.mp hy).1)
      _ ≤ (Y.card:ℝ) * (typicalCost a r * w^r) := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = _ := mul_comm _ _
  rw [hsplit]
  refine (variance_add_le (score B) (score U)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add vB vU) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold rowCost
  rw [mul_assoc 2 (2*atypicalCost a r + typicalCost a r),
    mul_assoc 2 ((2*atypicalCost a r + typicalCost a r)*w^r), add_mul, add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg Y.card)) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

end Ramsey
