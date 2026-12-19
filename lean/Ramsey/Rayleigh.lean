import Ramsey.Basic

/-! Centring the indicator gives a lower bound for the average induced degree. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {μ : ℝ}

private theorem sum_action (hd : regular G d) (f : V → ℝ) :
    ∑ x, action G f x = (d : ℝ) * ∑ y, f y := by
  simp only [action, nbr, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ _x ∈ nbr G univ y, f y := by
      rw [nbr, sum_filter]
      exact sum_congr rfl fun x _ => by rw [G.adj_comm x y]
    _ = _ := by rw [sum_const, nsmul_eq_mul, hd]

private theorem centered (hd : regular G d) (hm : lowerSpectrum G μ) (f : V → ℝ) (r : ℝ)
    (hr : ∑ x, f x = Fintype.card V * r) :
    ((d : ℝ) + μ) * r * (∑ x, f x) - μ * (∑ x, (f x)^2) ≤ ∑ x, f x * action G f x := by
  have ha (x : V) : action G (fun y => f y - r) x = action G f x - d * r := by
    rw [action, sum_sub_distrib, sum_const, hd, nsmul_eq_mul]
    rfl
  have h := hm (fun x => f x - r)
  simp only [ha, sub_sq, sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_action hd, hr] at h
  rw [hr]
  linarith only [h]

theorem high_degree (hd : regular G d) (hm : lowerSpectrum G μ) (S : Finset V)
    (hs : S.Nonempty) :
    ∃ v ∈ S, ((d : ℝ) + μ) / (Fintype.card V : ℝ) * S.card - μ ≤ ((nbr G S v).card : ℝ) := by
  let f : V → ℝ := fun x => if x ∈ S then 1 else 0
  have h₁ : ∑ x, f x = (S.card : ℝ) := by simp [f]
  have h₂ : ∑ x, (f x)^2 = (S.card : ℝ) := by simp [f, ite_pow]
  have ha (x : V) : action G f x = ((nbr G S x).card : ℝ) := by
    simp only [action, f, sum_boole, nbr, filter_filter]
    congr 2
    ext y
    simp [and_comm]
  have hq : ∑ x, f x * action G f x = ∑ x ∈ S, ((nbr G S x).card : ℝ) := by
    simp [ha, f, ite_mul]
  have hn : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hs.choose⟩)
  have h := centered hd hm f (S.card / (Fintype.card V : ℝ))
    (by rw [h₁, mul_div_cancel₀ _ hn.ne'])
  rw [h₁, h₂, hq] at h
  refine exists_le_of_sum_le (f := fun _ => ((d : ℝ) + μ) / Fintype.card V * S.card - μ)
    (g := fun v => ((nbr G S v).card : ℝ)) hs ?_
  rw [sum_const, nsmul_eq_mul]
  exact (le_of_eq (by ring)).trans h

theorem least_range {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} {μ : ℝ}
    (hd : regular G d) (hp : 0 < d) (hm : least G μ) :
    0 < μ ∧ (d : ℝ) + μ ≤ Fintype.card V := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hp
  have hμ : 0 < μ := by
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨v, hv, h⟩ := high_degree hd hm.1 {x} (singleton_nonempty x)
    obtain rfl := mem_singleton.mp hv
    have he : nbr G {v} v = ∅ := by simp [nbr]
    rw [he, card_singleton, card_empty, Nat.cast_one, Nat.cast_zero, mul_one, sub_nonpos,
      div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at h
    have hn : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    by_contra! h'
    linarith only [h, hd', mul_nonpos_of_nonpos_of_nonneg h' (sub_nonneg.mpr hn)]
  refine ⟨hμ, ?_⟩
  obtain ⟨f, hf, he⟩ := hm.2
  have hz : ∑ x, f x = 0 := by
    have h := sum_action hd f
    simp_rw [he, ← mul_sum] at h
    have h' : ((d : ℝ) + μ) * ∑ x, f x = 0 := by linarith only [h]
    exact (mul_eq_zero.mp h').resolve_left (by positivity)
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun x => |f x|) univ_nonempty
  have hpv : 0 < |f v| := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact (abs_pos.mpr hx).trans_le (hv x (mem_univ x))
  let T := univ \ nbr G univ v
  have hc : (T.card : ℝ) + d = Fintype.card V := by
    have h := card_sdiff_add_card_eq_card (subset_univ (nbr G univ v))
    rw [hd, card_univ] at h
    exact_mod_cast h
  have ht : ∑ x ∈ T, f x = μ * f v := by
    unfold T
    rw [sum_sdiff_eq_sub (subset_univ _), hz, ← action, he]
    ring
  have hle : μ * |f v| ≤ T.card * |f v| := by
    calc
      _ = |∑ x ∈ T, f x| := by rw [ht, abs_mul, abs_of_pos hμ]
      _ ≤ ∑ x ∈ T, |f x| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _x ∈ T, |f v| := sum_le_sum fun x _ => hv x (mem_univ x)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  linarith only [hc, (mul_le_mul_iff_of_pos_right hpv).mp hle]

end Ramsey
