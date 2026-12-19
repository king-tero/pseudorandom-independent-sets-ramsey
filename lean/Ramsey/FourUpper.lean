import Ramsey.ActivityScale
import Ramsey.GlobalMass
import Ramsey.Squares

/-! A direct upper bound for two four-cycle colours, with no spectral hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] {G H : SimpleGraph V}


theorem square_independent (hf : FourFree G) (hh : FourFree H)
    (hm : exp 300 ≤ (Fintype.card V : ℝ)) :
    ∃ I : Finset V, (G ⊔ H).IsIndepSet (I : Set V) ∧
      √(Fintype.card V) * log (Fintype.card V) / 2048 ≤ (I.card : ℝ) := by
  have hm0 : 0 < (Fintype.card V : ℝ) := (exp_pos _).trans_le hm
  have : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hm0)
  obtain ⟨U,hu,hn⟩ := prune hf hh
  obtain ⟨l,t,hl,ht,hscale⟩ := activity_scale hm
  let D : ℝ := 8 * √(Fintype.card V)
  have hd : 0 < D := by unfold D; positivity
  have ha (x : V) (hx : x ∈ U) : arcs (G ⊔ H) (nbr (G ⊔ H) U x) ≤ 4 * D * √D := by
    refine (two_arcs hf hh _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hn x hx) (by norm_num))
      (sqrt_le_sqrt (hn x hx)) (by positivity) (by positivity)
  obtain ⟨I,hi,hmass⟩ := large_set (G ⊔ H) U hl ht hd hn ha
  exact ⟨I, ((mem_family _).mp hi).2, hscale _ _ hu (by positivity) hmass⟩

private theorem scale_upper {M n : ℝ} (hn : exp 300 ≤ n)
    (hM : (2048 * (n / log n))^2 ≤ M) :
    exp 300 ≤ M ∧ n ≤ √M * log M / 2048 := by
  have hn0 := (exp_pos _).trans_le hn
  have hl : 300 ≤ log n := by simpa using log_le_log (exp_pos _) hn
  have hp : 0 < log n := by linarith
  have hs : 0 < √n := by positivity
  have hls := log_le_sub_one_of_pos hs
  rw [log_sqrt hn0.le] at hls
  have h1 : √n ≤ 2048 * (n / log n) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith [Real.sq_sqrt hn0.le, mul_le_mul_of_nonneg_left
      (show log n ≤ 2 * √n by linarith) hs.le]
  have h2 : n ≤ M := by
    simpa only [Real.sq_sqrt hn0.le] using (pow_le_pow_left₀ hs.le h1 2).trans hM
  have h3 : 2048 * (n / log n) ≤ √M :=
    (Real.le_sqrt (by positivity) (hn0.le.trans h2)).mpr hM
  refine ⟨hn.trans h2, ?_⟩
  have h4 := mul_le_mul h3 (log_le_log hn0 h2) hp.le (Real.sqrt_nonneg _)
  rw [mul_assoc, div_mul_cancel₀ _ hp.ne'] at h4
  linarith

theorem four_upper {n : ℕ} (hn : exp 300 ≤ (n:ℝ)) (h : AvoidsTwo G H n) :
    (Fintype.card V:ℝ) < (2048 * (n / log n))^2 := by
  by_contra! hM
  obtain ⟨hm,hs⟩ := scale_upper hn hM
  obtain ⟨I,hi,hc⟩ := square_independent h.1 h.2.1 hm
  obtain ⟨T,ht,htn⟩ := exists_subset_card_eq (show n ≤ I.card by exact_mod_cast hs.trans hc)
  have hT : T ∈ independent (G ⊔ H) univ n :=
    (mem_independent _).mpr ⟨subset_univ _, htn, hi.mono (coe_subset.mpr ht)⟩
  have hp : 0 < iSets (G ⊔ H) n := card_pos.mpr ⟨T,hT⟩
  exact hp.ne' h.2.2.2

end Ramsey

