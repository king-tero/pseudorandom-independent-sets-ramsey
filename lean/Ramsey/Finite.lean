import Ramsey.Coeff
import Ramsey.Rayleigh

/-! Deleting a vertex of high induced degree and bounding each coefficient. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey

def cut (M d : ℕ) (μ : ℝ) : ℕ := ⌈μ / (((d : ℝ) + μ) / M)⌉₊ - 1

theorem cut_lt {M d : ℕ} {μ : ℝ} (hM : 0 < M) (hd : 0 < d) (hm : 0 < μ) :
    cut M d μ < M := by
  have h : ⌈μ / (((d : ℝ) + μ) / M)⌉₊ ≤ M := by
    rw [Nat.ceil_le, div_le_iff₀ (by positivity), mul_div_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  unfold cut
  omega

private theorem cut_lower {M d : ℕ} {μ : ℝ} (hM : 0 < M) (hm : 0 < μ) :
    μ ≤ (((d : ℝ) + μ) / M) * ((cut M d μ : ℝ) + 1) := by
  rw [← div_le_iff₀' (by positivity)]
  refine (Nat.le_ceil _).trans ?_
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
  unfold cut
  omega

theorem count_delete {V : Type} (G : SimpleGraph V) {S : Finset V} {v : V}
    (hv : v ∈ S) (m : ℕ) :
    count G S (m+1) = count G (S.erase v) (m+1) + count G (S.erase v \ nbr G S v) m := by
  have hno : (independent G S (m+1)).filter (fun T => v ∉ T) =
      independent G (S.erase v) (m+1) := by
    ext T
    simp only [mem_filter, mem_independent, subset_erase]
    tauto
  have hrest {T : Finset V} (ht : T ∈ independent G (S.erase v \ nbr G S v) m) :
      T ⊆ S ∧ v ∉ T := subset_erase.mp
    (((mem_independent G).mp ht).1.trans sdiff_subset)
  unfold count
  rw [← card_filter_add_card_filter_not (fun T => v ∈ T), hno, add_comm]
  congr 1
  refine card_bij' (fun T _ => T.erase v) (fun T _ => insert v T) ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨hT, hvT⟩ := mem_filter.mp ht
    obtain ⟨hsub, hcard, hind⟩ := (mem_independent G).mp hT
    refine (mem_independent G).mpr ⟨?_, by rw [card_erase_of_mem hvT, hcard]; omega,
      hind.mono (coe_subset.mpr (erase_subset ..))⟩
    intro y hy
    obtain ⟨hyv, hyT⟩ := mem_erase.mp hy
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyv, hsub hyT⟩,
      fun ha => hind hvT hyT hyv.symm (mem_filter.mp ha).2⟩
  · intro T ht
    obtain ⟨hTS, hvT⟩ := hrest ht
    obtain ⟨hsub, hcard, hind⟩ := (mem_independent G).mp ht
    refine mem_filter.mpr ⟨(mem_independent G).mpr ⟨insert_subset hv hTS,
      by rw [card_insert_of_notMem hvT, hcard], ?_⟩, mem_insert_self ..⟩
    rw [coe_insert]
    refine hind.insert fun y hy _ => ?_
    have hna : ¬G.Adj v y := fun ha => (mem_sdiff.mp (hsub hy)).2
      (mem_filter.mpr ⟨hTS hy, ha⟩)
    exact ⟨hna, fun ha => hna ha.symm⟩
  · exact fun _ ht => insert_erase (mem_filter.mp ht).2
  · exact fun _ ht => erase_insert (hrest ht).2

theorem count_bound {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} {μ : ℝ}
    (hd : regular G d) (hp : 0 < d) (hm : least G μ) (S : Finset V) (m : ℕ) :
    (count G S m : ℝ) ≤ coeff (1 - ((d : ℝ) + μ) / Fintype.card V)
      (cut (Fintype.card V) d μ) (S.card - cut (Fintype.card V) d μ) m := by
  let β := ((d : ℝ) + μ) / Fintype.card V
  let h := cut (Fintype.card V) d μ
  obtain ⟨hμ, hdμ⟩ := least_range hd hp hm
  have hβ : 0 < β := by unfold β; positivity
  have hq : 0 ≤ 1 - β := sub_nonneg.mpr
    ((div_le_one (by positivity : 0 < (Fintype.card V : ℝ))).mpr hdμ)
  have hq' : 1 - β ≤ 1 := sub_le_self _ hβ.le
  have hh : μ ≤ β * ((h : ℝ) + 1) := cut_lower Fintype.card_pos hμ
  change (count G S m : ℝ) ≤ coeff (1-β) h (S.card - h) m
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    have htriv : count G S m ≤ S.card.choose m := by
      rw [← card_powersetCard]
      exact card_filter_le ..
    by_cases hsmall : S.card ≤ h
    · rw [Nat.sub_eq_zero_of_le hsmall, coeff_base]
      exact Nat.cast_le.mpr (htriv.trans (Nat.choose_le_choose _ hsmall))
    cases m with
    | zero =>
      rw [coeff_zero]
      exact_mod_cast (htriv.trans_eq (Nat.choose_zero_right _))
    | succ m =>
      obtain ⟨v, hv, hdeg⟩ := high_degree hd hm.1 S (card_pos.mp (by omega))
      let T := S.erase v \ nbr G S v
      let l := (S.erase v).card - h
      have he := card_erase_add_one hv
      have hn : nbr G S v ⊆ S.erase v := by
        intro y hy
        obtain ⟨hyS, ha⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨ha.ne.symm, hyS⟩
      have hc : (T.card : ℝ) + (nbr G S v).card + 1 = S.card := by
        have hcard : T.card + (nbr G S v).card = (S.erase v).card :=
          card_sdiff_add_card_eq_card hn
        exact_mod_cast (congrArg Nat.succ hcard).trans he
      have hsize : S.card = h + l + 1 := by unfold l; omega
      have ht : ((T.card - h : ℕ) : ℝ) ≤ (1-β) * l := by
        by_cases hT : h ≤ T.card
        · rw [Nat.cast_sub hT]
          change β * S.card - μ ≤ ((nbr G S v).card : ℝ) at hdeg
          rw [hsize, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hdeg hc
          linarith only [hdeg, hc, hh]
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hT), Nat.cast_zero]
          exact mul_nonneg hq (Nat.cast_nonneg _)
      have hT : T ⊂ S := Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hv)
      rw [count_delete G hv, Nat.cast_add, show S.card - h = l+1 by omega]
      exact (add_le_add (ih _ (erase_ssubset hv) (m+1)) (ih T hT m)).trans
        (coeff_step hq hq' h l (T.card - h) m ht)

theorem finite_bound {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ} {μ : ℝ}
    (hd : regular G d) (hp : 0 < d) (hm : least G μ) (m : ℕ) :
    (iSets G m : ℝ) ≤ coeff (1 - ((d : ℝ) + μ) / Fintype.card V)
      (cut (Fintype.card V) d μ) (Fintype.card V - cut (Fintype.card V) d μ) m := by
  simpa only [iSets, card_univ] using count_bound hd hp hm univ m

end Ramsey
