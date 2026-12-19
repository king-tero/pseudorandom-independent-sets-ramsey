import Ramsey.Model
import Ramsey.FirstDraw
import Ramsey.Selection
import Ramsey.Neighbours

/-! Selecting the first sample with four simultaneous bounds. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

private theorem high_tail {M P L : ℝ} (hm : 1 ≤ M) (hp : 100 ≤ P)
    (hl : 2 + log M ≤ L) : M * exp (-P*L/8) ≤ 1/100 := by
  have hm₀ : 0 < M := by linarith
  have hlog := log_nonneg hm
  have hL : 0 < L := by linarith
  have h20 := Real.pow_div_factorial_le_exp 20 (by norm_num) 2
  norm_num [Nat.factorial] at h20
  calc
    _ = exp (log M + -P*L/8) := by rw [exp_add, exp_log hm₀]
    _ ≤ exp (-20) := exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hp hL.le, hl, hlog])
    _ ≤ _ := by rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; linarith only [h20]

private theorem tenth {x a : ℝ} (ha : 0 < a) (h : x ≤ a/10) : x/a ≤ 1/10 :=
  (div_le_iff₀ ha).mpr (by linarith only [h])

variable {V Ω : Type} [Fintype Ω] {G : SimpleGraph V} {Q C D ε P Z : ℝ} {r : ℕ}

private theorem avg_number (U : Finset V) (p : Ω → V → Prop) {t : ℝ}
    (h : ∀ y ∈ U, chance (fun s => p s y) ≤ t) :
    avg (fun s => ((U.filter (p s)).card : ℝ)) ≤ U.card * t := by
  rw [avg_card]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul U _ _ h

variable [Fintype V]

private theorem first_mem (G : SimpleGraph V) (ε P : ℝ) (S : Finset V) {l : ℕ}
    (s : Fin l → S) (y : V) :
    y ∈ first G ε P (fun i => (s i).val) ↔ (hits (near G S y) s : ℝ) ≤ ε*P/2 := by
  simp [first, hits, near]

private theorem retained_mean (S U : Finset V) (O : Ω → Finset V)
    (hk : ∀ y, ε < normDeg G Q S y →
      chance (fun s => y ∈ O s) ≤ exp (-P * normDeg G Q S y / 8))
    (hp : 0 < P) {b : ℝ} (hb : ε < b) (hu : ∀ y ∈ U, b ≤ normDeg G Q S y) :
    avg (fun s => ((U.filter fun y => y ∈ O s).card : ℝ)) ≤
      Fintype.card V * exp (-P*b/8) := by
  have ht (y : V) (hy : y ∈ U) : chance (fun s => y ∈ O s) ≤ exp (-P*b/8) :=
    (hk y (hb.trans_le (hu y hy))).trans
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (hu y hy) hp.le]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ U)) (exp_pos _).le)
  convert avg_number U (fun s y => y ∈ O s) ht using 1
  congr!

private theorem mean_cost (S : Finset V) (hs : S.Nonempty) (O : Ω → Finset V)
    (hv : Variance G Q C D) (hq : 0 < Q) (he : 0 < ε) (hz : 0 < Z)
    (hk : ∀ y, ε < normDeg G Q S y →
      chance (fun s => y ∈ O s) ≤ exp (-P * normDeg G Q S y / 8))
    (hh : ∀ w : ℝ, ε < w → w * |1-w|^r * exp (-P*w/8) ≤ Z * exp (-P*ε/16) * (w-1)^2) :
    avg (fun s => cost G Q ε r S (O s)) ≤ Z * exp (-P*ε/16) * (C*(Q*D)^2/S.card) := by
  let U := univ.filter fun y => ε < normDeg G Q S y
  let w (y : V) := normDeg G Q S y
  have hcost (s : Ω) : cost G Q ε r S (O s) =
      ∑ y ∈ U.filter (fun y => y ∈ O s), w y * |1-w y|^r := by
    have hf : (O s).filter (fun y => ε < normDeg G Q S y) = U.filter (fun y => y ∈ O s) := by
      ext y
      simp [U, and_comm]
    rw [cost, hf]
  simp only [hcost]
  calc
    _ = ∑ y ∈ U, chance (fun s => y ∈ O s) * (w y * |1-w y|^r) := by
      convert avg_weight U (fun s y => y ∈ O s) (fun y => w y * |1-w y|^r) using 1
      congr!
    _ ≤ ∑ y ∈ U, Z * exp (-P*ε/16) * (w y - 1)^2 := by
      refine sum_le_sum fun y hy => ?_
      have hw : ε < w y := (mem_filter.mp hy).2
      have hw₀ := he.trans hw
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (hk y hw) (by positivity)).trans (hh (w y) hw)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)).trans
          (deviation hv hq S hs)) (by positivity)

private theorem light_complement (S : Finset V) (hs : S.Nonempty) (hq : 0 < Q) (y : V)
    (hy : y ∉ light G Q S) : 1/2 ≤ normDeg G Q S y := by
  have hdeg : (S.card : ℝ)/(2*Q) ≤ (nbr G S y).card :=
    le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hS : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [normDeg, le_div_iff₀ hS]
  linarith only [(div_le_iff₀ (by positivity : 0 < 2*Q)).mp hdeg]

private theorem sparse_loss (G : SimpleGraph V) (S : Finset V) [Nonempty S]
    {l : ℕ} {τ : ℝ} (hsp : Sparse G Q τ S) (hq : 0 < Q) (hp : 0 < P)
    (he : 0 < ε) (ht : 0 < τ) (hte : 10^7 * τ ≤ ε) (hl : (l : ℝ) ≤ 2*P*Q) :
    avg (fun s : Fin l → S =>
      ((S.filter fun y => y ∉ first G ε P (fun i => (s i).val)).card : ℝ)) ≤
      (S.card : ℝ) / 100 / 10 := by
  have hs : (0 : ℝ) < S.card :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_coe_sort.mp inferInstance))
  have hrate (y : V) (hy : y ∈ S) : rate Q (near G S y) ≤ τ := by
    rw [rate_near, normDeg, div_le_iff₀ hs]
    linarith only [(le_div_iff₀ hq).mp (hsp y hy)]
  have hm (y : V) (hy : y ∈ S) :
      chance (fun s : Fin l → S => y ∉ first G ε P (fun i => (s i).val)) ≤ 1/1000 := by
    simp only [first_mem, not_le]
    refine (first_loss _ hq hp he hl (hrate y hy)).trans ?_
    rw [div_le_iff₀ he]
    linarith only [ht, hte]
  have hh := avg_number S (fun (s : Fin l → S) y => y ∉ first G ε P (fun i => (s i).val)) hm
  convert hh using 1
  · congr!
  · ring

variable [Nonempty V]

theorem first_choice (G : SimpleGraph V) {Q C D T L : ℝ} {a r : ℕ}
    (h : Bounds G Q C D T L a r) (S : Finset V) [Nonempty S] {ε τ P A Z : ℝ}
    (he : 0 < ε) (he1 : ε < 1/2) (ht : 0 < τ) (hte : 10^7 * τ ≤ ε)
    (hsp : Sparse G Q τ S) (hp : 100 ≤ P)
    (hh : ∀ w : ℝ, ε < w → w * |1-w|^r * exp (-P*w/8) ≤ Z * exp (-P*ε/16) * (w-1)^2)
    (hz : 0 < Z) (h1 : 4*C*(Q*D)^2/S.card ≤ (Fintype.card V : ℝ)*exp (-A)/2)
    (h2 : exp (-P/16) ≤ exp (-A)/100)
    (h3 : Z*exp (-P*ε/16)*(C*(Q*D)^2/S.card) ≤ (S.card : ℝ)/10^8) :
    ∃ s : Fin ⌈P*Q⌉₊ → V, Initial G Q ε L A r S (first G ε P s) := by
  let l := ⌈P*Q⌉₊
  let O (s : Fin l → S) := first G ε P (fun i => (s i).val)
  let M : ℝ := Fintype.card V
  have hM : 1 ≤ M := Nat.one_le_cast.mpr Fintype.card_pos
  have hM₀ : 0 < M := by linarith only [hM]
  have hL : ε < L := by linarith only [he1, h.ceiling, log_nonneg hM]
  have hs : S.Nonempty := nonempty_coe_sort.mp inferInstance
  have hS : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hP : 0 < P := by linarith only [hp]
  have hQ : 1 ≤ Q := (one_le_pow₀ (show 1 ≤ T by linarith only [h.c, h.big])).trans h.q
  have hq : 0 < Q := by linarith only [hQ]
  have hl : (l : ℝ) ≤ 2*P*Q := by
    have hceil : (l : ℝ) < P*Q+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hceil, one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ P) hQ]
  have hk (y : V) (hy : ε < normDeg G Q S y) :
      chance (fun s => y ∈ O s) ≤ exp (-P * normDeg G Q S y / 8) := by
    simp only [O, first_mem]
    rw [← rate_near] at hy ⊢
    exact first_keep _ hq hP he (Nat.le_ceil _) hy
  let U := univ \ light G Q S
  let X := univ.filter fun y => L < normDeg G Q S y
  let f (s : Fin l → S) : ℝ := (S.filter fun y => y ∉ O s).card
  let g (s : Fin l → S) : ℝ := (U.filter fun y => y ∈ O s).card
  let j (s : Fin l → S) := cost G Q ε r S (O s)
  let k (s : Fin l → S) : ℝ := (X.filter fun y => y ∈ O s).card
  have hf : avg f ≤ (S.card : ℝ)/100/10 := sparse_loss G S hsp hq hP he ht hte hl
  have hg : avg g ≤ M*exp (-A)/2/10 := by
    refine (retained_mean S U O hk hP he1
      (fun y hy => light_complement S hs hq y (mem_sdiff.mp hy).2)).trans ?_
    rw [show -P*(1/2)/8 = -P/16 by ring]
    change M * exp (-P/16) ≤ _
    linarith only [mul_le_mul_of_nonneg_left h2 hM₀.le, mul_pos hM₀ (exp_pos (-A))]
  have hj : avg j ≤ (S.card : ℝ)/10^6/10 := by
    refine (mean_cost S hs O h.variance hq he hz hk hh).trans (h3.trans ?_)
    linarith only [hS]
  have hk' : avg k ≤ (1/2)/10 := by
    refine (retained_mean S X O hk hP hL (fun _ hy => (mem_filter.mp hy).2.le)).trans ?_
    exact (high_tail hM hp h.ceiling).trans (by norm_num)
  have hj₀ (s : Fin l → S) : 0 ≤ j s := by
    unfold j cost
    exact sum_nonneg fun y hy => mul_nonneg (he.trans (mem_filter.mp hy).2).le (by positivity)
  obtain ⟨s, hfs, hgs, hjs, hks⟩ := pick_four (f := f) (g := g) (j := j) (k := k)
    (a := (S.card : ℝ)/100) (b := M*exp (-A)/2) (c := (S.card : ℝ)/10^6) (d := 1/2)
    (by positivity) (by positivity) (by positivity) (by norm_num)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hj₀ (fun _ => Nat.cast_nonneg _)
    (by linarith only [tenth (by positivity) hf, tenth (by positivity) hg,
      tenth (by positivity) hj, tenth (by norm_num) hk'])
  refine ⟨fun i => (s i).val, ?_, ?_, ?_, hjs⟩
  · have hsub : O s ⊆ light G Q S ∪ U.filter (fun y => y ∈ O s) := by
      intro y hy
      by_cases hy' : y ∈ light G Q S
      · exact mem_union_left _ hy'
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hy'⟩, hy⟩)
    have hc : ((O s).card : ℝ) ≤ ((light G Q S).card : ℝ) + g s := by
      unfold g
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    change ((O s).card : ℝ) ≤ M * exp (-A)
    have hlit : ((light G Q S).card : ℝ) ≤ M*exp (-A)/2 :=
      (light_bound h.variance hq S hs).trans h1
    linarith only [hc, hgs, hlit]
  · have hc : f s + ((S ∩ O s).card : ℝ) = S.card := by
      rw [show f s = ((S \ O s).card : ℝ) by unfold f; rw [filter_notMem_eq_sdiff],
        ← Nat.cast_add, card_sdiff_add_card_inter]
    change 99/100 * (S.card : ℝ) ≤ ((S ∩ O s).card : ℝ)
    linarith only [hc, hfs]
  · intro y hy
    by_contra! hbad
    have hmem : y ∈ X.filter (fun z => z ∈ O s) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbad⟩, hy⟩
    have hpos : 1 ≤ k s := Nat.one_le_cast.mpr (card_pos.mpr ⟨_, hmem⟩)
    linarith only [hpos, hks]

end Ramsey
