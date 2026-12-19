import Ramsey.Covering
import Ramsey.Asymptotic

/-! Theorem 4, with explicit coefficient and uniform constants. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey



theorem counting {B η C : ℝ} {a : ℕ} (hb : 1 < B) (he : 0 < η) (hc : 0 < C)
    (ha : 2 ≤ a) :
    ∃ A Q₀ : ℝ, 0 < A ∧ 3 ≤ Q₀ ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) {Q D : ℝ} {m : ℕ},
        Q₀ ≤ Q → (Fintype.card V:ℝ) ≤ Q^B →
        max (√(Fintype.card V / Q)) (Q^η) ≤ D →
        D ≤ (Fintype.card V:ℝ) / Q → Variance G Q C D →
        (∀ F : Finset V, F.card = a → ((common G F).card:ℝ) ≤ D*Q^(-η)) →
        A*Q*log Q ≤ (m:ℝ) →
        (iSets G m:ℝ) ≤ (2 * exp 1 ^ 2 * (1+2*√C) * (Q*D) / m)^m := by
  obtain ⟨δ,r,Q₀,hδ,hr,_,hq0,h⟩ := thresholds hb he hc ha
  obtain ⟨Z,ε,τ,K,P,c⟩ := controls hc (rowCost_pos ha r) hr
  let J := coverCost B K P r
  have hj : 0 < J := lt_of_lt_of_le (by linarith [c.k] : 0 < 2*K) (le_max_left _ _)
  have ht := c.tau
  have ht' : τ < 1/2 := by linarith [c.sparse,c.small]
  refine ⟨threshold B C J τ δ, Q₀, ?_, hq0, ?_⟩
  · have : 0 < B := by linarith
    unfold threshold budget
    positivity
  intro V inst ne G Q D m hq hM hd hd' hv hcn hm
  obtain ⟨facts,hlog⟩ := h G hq hM hd hd' hv hcn
  rw [mul_assoc] at hm
  exact count_of_covers G hv facts.q3 hc facts.d1 ht ht' hb hj hδ hlog
    (cover_lemma G facts c hb hlog rfl) hm

end Ramsey
