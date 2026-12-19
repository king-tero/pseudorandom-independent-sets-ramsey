import Ramsey.Assemble
import Ramsey.CoverCount
import Ramsey.Resources
import Ramsey.EnvelopeCount

/-! Finite counting theorem. The only hypothesis beyond variance and the
scalar ranges is the covering conclusion of Lemma 11. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

def threshold (B C K τ δ : ℝ) : ℝ :=
  (1+B/τ) + budget K C (1+B/τ) (4*B+5) (10*B/δ) + (B+1)

variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {B C D Q K τ δ : ℝ}

def HasCovers (Q C D K τ δ : ℝ) : Prop :=
  ∀ u : ℕ, Q*D*Q^(-δ/10) ≤ (u:ℝ) → (u:ℝ) ≤ (1+2*√C)*(Q*D) →
    ∃ W, Covers G Q τ (Q*D) K u W

theorem count_of_covers {m : ℕ} (hv : Variance G Q C D) (hq : 3 ≤ Q)
    (hc : 0 < C) (hd : 1 ≤ D) (ht : 0 < τ) (ht' : τ < 1/2) (hb : 1 < B)
    (hk : 0 < K) (hδ : 0 < δ) (hM : log (Fintype.card V) ≤ B * log Q)
    (hw : HasCovers G Q C D K τ δ)
    (hm : threshold B C K τ δ * (Q * log Q) ≤ (m:ℝ)) :
    (iSets G m : ℝ) ≤ (2 * exp 1 ^ 2 * (1+2*√C) * (Q*D) / m)^m := by
  have hv1 : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hh, hf0, hm0, hl, hl', hy⟩ := resources hv1 hq ht hb hδ hM
  have hq0 : 0 < Q := by linarith
  have hd0 : 0 < D := by linarith
  have hr : 1 ≤ Q*D := one_le_mul_of_one_le_of_one_le (by linarith) hd
  have hr0 : 0 < Q*D := by positivity
  obtain ⟨hy0, hy1, hy2⟩ := hy (Q*D) hr0
  have hb0 : 0 < B := by linarith
  have hb1 : 0 < 1 + B/τ := by positivity
  have hu : 0 < 4*B+5 := by positivity
  have hp : 0 < 10*B/δ := by positivity
  have hK : 0 < budget K C (1+B/τ) (4*B+5) (10*B/δ) := by unfold budget; positivity
  refine assemble G hv (by linarith) hc hd0 ht ht' hy0 hy1 hb1 hK hf0 ?_ ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ Q*log Q)) hm
    unfold threshold
    linarith
  · refine (add_le_add_left hm0 _).trans ?_
    rw [← add_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ Q*log Q)) hm
    unfold threshold
    linarith
  intro A remn u f hpos hf ha
  by_cases hs : (u:ℝ) < Q*D*Q^(-δ/10)
  · exact (trivial_count A (f := f) (fun F hF => (ha F hF).1)).trans
      (small_record hh hr hpos hk hc hb1 hu hp hf (by linarith) (hy2 u hpos hs))
  rcases A.eq_empty_or_nonempty with he | ⟨F, hF⟩
  · rw [he, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hsp : ∀ T ∈ A, Sparse G Q τ (remn T) :=
    fun T hT => (ha T hT).2.2.2.resolve_left hs
  have hs' := sparse_bound hv hq0 hc hd0 ht' (remn F) (hsp F hF)
  rw [(ha F hF).2.2.1] at hs'
  obtain ⟨W, hW⟩ := hw u (le_of_not_gt hs) hs'
  refine (cover_count G hv hq0 hc hd0 hpos hl W hW A remn (f := f) ?_).trans
    (large_record hh hr0 hpos hk hc hb1 hu hp hl' hf)
  intro T hT
  obtain ⟨h1, h2, h3, _⟩ := ha T hT
  exact ⟨h1, h2, h3, hsp T hT⟩

end Ramsey
