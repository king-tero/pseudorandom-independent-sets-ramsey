import Ramsey.Basic

/-! Counting tuples of heavy neighbours through a common-neighbour bound. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V]

def common (G : SimpleGraph V) (T : Finset V) : Finset V :=
  univ.filter fun v => ∀ t ∈ T, G.Adj t v

private theorem weighted_step (d k : ℕ) {s : ℝ} (hk : (k : ℝ) ≤ s) :
    s * (d.descFactorial k : ℝ) + (d - 2*s) * (⌊2*s⌋₊.descFactorial k : ℝ) ≤
      (d.descFactorial (k+1) : ℝ) := by
  have hw : ((d : ℝ) - 2*s) * (⌊2*s⌋₊.descFactorial k : ℝ) ≤
      (d - 2*s) * (d.descFactorial k : ℝ) := by
    rcases le_total (2*s) (d : ℝ) with h | h
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.descFactorial_le k (Nat.floor_le_of_le h))) (sub_nonneg.mpr h)
    · exact mul_le_mul_of_nonpos_left
        (Nat.cast_le.mpr (Nat.descFactorial_le k (Nat.le_floor h))) (sub_nonpos.mpr h)
  have hd : (d:ℝ) - k ≤ ((d-k : ℕ) : ℝ) := by
    rcases le_total k d with h | h
    · exact (Nat.cast_sub h).symm.le
    · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  refine (add_le_add_right hw _).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd, hk]) (Nat.cast_nonneg _)

private theorem tuples_lower {U : Type} (X : Finset U) (d : U → ℕ)
    {a : ℕ} {s : ℝ} (ha : (a : ℝ) ≤ s)
    (hm : (X.card : ℝ) * (2*s) ≤ ∑ x ∈ X, (d x : ℝ)) :
    (X.card : ℝ) * s^a ≤ ∑ x ∈ X, ((d x).descFactorial a : ℝ) := by
  induction a with
  | zero => simp
  | succ k ih =>
    have hk : (k : ℝ) ≤ s := (Nat.cast_le.mpr k.le_succ).trans ha
    have hs : 0 ≤ s := (Nat.cast_nonneg k).trans hk
    have h : 0 ≤ ∑ x ∈ X, ((d x : ℝ) - 2*s) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      exact sub_nonneg.mpr hm
    have hw := mul_nonneg h (Nat.cast_nonneg (α := ℝ) (⌊2*s⌋₊.descFactorial k))
    rw [pow_succ', mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (ih hk) hs).trans ?_
    refine (le_add_of_nonneg_right hw).trans ?_
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun x _ => weighted_step (d x) k hk

private theorem tuples_upper (G : SimpleGraph V) {a : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hc : ∀ T : Finset V, T.card = a → ((common G T).card : ℝ) ≤ H)
    (X Z : Finset V) :
    (∑ x ∈ X, ((nbr G Z x).card.descFactorial a : ℝ)) ≤ (Z.card : ℝ)^a * H := by
  have hsub (x : V) : (nbr G Z x).powersetCard a =
      (Z.powersetCard a).filter fun T => x ∈ common G T := by
    ext T
    simp only [mem_powersetCard, mem_filter, common, mem_univ, true_and]
    constructor
    · rintro ⟨h, ha⟩
      exact ⟨⟨fun z hz => (mem_filter.mp (h hz)).1, ha⟩,
        fun z hz => G.adj_symm (mem_filter.mp (h hz)).2⟩
    · rintro ⟨⟨hz, ha⟩, h⟩
      exact ⟨fun z hz' => mem_filter.mpr ⟨hz hz', G.adj_symm (h z hz')⟩, ha⟩
  have pairs : (∑ x ∈ X, ((nbr G Z x).card.choose a : ℝ)) ≤ (Z.card.choose a : ℝ) * H := by
    calc
      _ = ∑ x ∈ X, ∑ T ∈ Z.powersetCard a, if x ∈ common G T then (1:ℝ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_boole, ← card_powersetCard, hsub]
      _ ≤ ∑ _T ∈ Z.powersetCard a, H := by
        rw [sum_comm]
        refine sum_le_sum fun T hT => ?_
        rw [sum_boole]
        refine le_trans ?_ (hc T (mem_powersetCard.mp hT).2)
        exact Nat.cast_le.mpr (card_le_card fun x hx => (mem_filter.mp hx).2)
      _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left pairs (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow Z.card a) hH

theorem overlap (G : SimpleGraph V) {a : ℕ} (ha : 2 ≤ a) {H : ℝ} (hH : 0 ≤ H)
    (hc : ∀ T : Finset V, T.card = a → ((common G T).card : ℝ) ≤ H)
    (X : Finset V) {p : ℝ} (hp : 0 < p) (ht : H < (X.card : ℝ) * (p/2)^a) :
    ((univ.filter fun z => (X.card : ℝ) * p ≤ ((nbr G X z).card : ℝ)).card : ℝ) * p ≤
      2 * a := by
  let Z := univ.filter fun z => (X.card : ℝ) * p ≤ ((nbr G X z).card : ℝ)
  change (Z.card : ℝ) * p ≤ 2 * a
  by_contra! h
  have hz : 0 < (Z.card : ℝ) :=
    pos_of_mul_pos_left (lt_trans (by positivity : (0:ℝ) < 2 * a) h) hp.le
  have hs : (a:ℝ) ≤ Z.card * (p/2) := by linarith
  have hm : (X.card:ℝ) * (2 * (Z.card * (p/2))) ≤
      ∑ x ∈ X, ((nbr G Z x).card : ℝ) := by
    calc
      _ = ∑ _z ∈ Z, (X.card : ℝ) * p := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ z ∈ Z, ((nbr G X z).card : ℝ) := sum_le_sum fun z hz' => (mem_filter.mp hz').2
      _ = _ := by
        simp only [nbr, ← sum_boole]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
        simp only [G.adj_comm z x]
  have hl := tuples_lower X (fun x => (nbr G Z x).card) hs hm
  have hu := tuples_upper G hH hc X Z
  rw [mul_pow] at hl
  linarith only [hl.trans hu, mul_lt_mul_of_pos_left ht (pow_pos hz a)]

end Ramsey
