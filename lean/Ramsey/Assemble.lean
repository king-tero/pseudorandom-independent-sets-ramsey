import Ramsey.Records
import Ramsey.PerSize
import Ramsey.Absorb
import Ramsey.Deviation

/-! From the envelope for records of a given size to the independent-set count. -/

open Finset Real
open scoped Classical
namespace Ramsey

private theorem contribution {X : Type} (A : Finset X) {m u f : ℕ} {H R B K L : ℝ}
    (hh : 0 < H) (hr : 0 < R) (hb : 0 < B) (hk : 0 < K) (hL : 1 ≤ L)
    (hm : (B+K+1) * H ≤ (m : ℝ))
    (hA : ∀ x ∈ A, (f : ℝ) ≤ B * H ∧ (u : ℝ) ≤ L*R)
    (henv : 0 < u → (f : ℝ) ≤ B * H →
      (A.card : ℝ) * f.factorial ≤ exp (K*H*(margin R u + 1)) * R^f) :
    (A.card : ℝ) * f.factorial * (u : ℝ)^(m-f) ≤ exp (K*H) * (L*R)^m := by
  rcases A.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    positivity
  obtain ⟨hf, hU⟩ := hA x hx
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · have hfm : (f : ℝ) < m :=
      hf.trans_lt ((mul_lt_mul_of_pos_right (show B < B+K+1 by linarith) hh).trans_le hm)
    have hlt : f < m := by exact_mod_cast hfm
    rw [Nat.cast_zero, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
    positivity
  exact absorb hh hr hb hk hL (by positivity) hf hm hu hU (henv hu hf)

private theorem sum_records {V : Type} [Fintype V] (code remn : Finset V → Finset V)
    (J : Finset (Finset V)) (m : ℕ)
    (hJ : ∀ I ∈ J, I.card = m ∧ code I ⊆ I ∧ I \ code I ⊆ remn (code I))
    {Z : ℝ} (h : ∀ u f : ℕ, ((records code remn J u f).card : ℝ) * f.factorial *
      (u : ℝ)^(m-f) ≤ Z) :
    (m.factorial : ℝ) * J.card ≤ (Fintype.card V + 1 : ℝ) * 2^m * Z := by
  refine (per_size code remn J m hJ).trans ?_
  calc
    _ ≤ ∑ _u ∈ range (Fintype.card V + 1), ∑ f ∈ range (m+1), (m.choose f : ℝ) * Z := by
      refine sum_le_sum fun u _ => sum_le_sum fun f _ => ?_
      calc
        _ = (m.choose f : ℝ) * (((records code remn J u f).card : ℝ) * f.factorial *
            (u : ℝ)^(m-f)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h u f) (by positivity)
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring

theorem assemble {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Q C D τ Y B K : ℝ} {m : ℕ} (hv : Variance G Q C D) (hq : 1 < Q)
    (hc : 0 < C) (hd : 0 < D) (ht : 0 < τ) (ht' : τ < 1/2) (hy : 0 < Y)
    (hy' : Y ≤ Q*D) (hb : 0 < B) (hk : 0 < K)
    (hB : 1 + Q/τ * log (Fintype.card V) ≤ B * (Q * log Q))
    (hm : (B+K+1) * (Q*log Q) ≤ (m : ℝ))
    (hl : log (Fintype.card V + 1 : ℝ) + K*(Q*log Q) ≤ m)
    (henv : ∀ (A : Finset (Finset V)) (remn : Finset V → Finset V) (u f : ℕ),
      0 < u → (f : ℝ) ≤ B * (Q*log Q) →
      (∀ F ∈ A, F.card = f ∧ Avoid G F (remn F) ∧ (remn F).card = u ∧
        ((u : ℝ) < Y ∨ Sparse G Q τ (remn F))) →
      (A.card : ℝ) * f.factorial ≤ exp (K*(Q*log Q)*(margin (Q*D) u + 1)) * (Q*D)^f) :
    (iSets G m : ℝ) ≤ (2 * exp 1 ^ 2 * (1+2*Real.sqrt C) * (Q*D) / m)^m := by
  have hq0 : 0 < Q := by linarith
  have hh : 0 < Q * log Q := mul_pos hq0 (log_pos hq)
  have hr := mul_pos hq0 hd
  have hL : 1 ≤ 1 + 2*Real.sqrt C := by linarith [Real.sqrt_nonneg C]
  have hm0 : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  obtain ⟨code, remn, hdel⟩ := deletion G ht (by linarith : τ < Q) hy
  let J := independent G univ m
  have hJ (I : Finset V) (hi : I ∈ J) :
      I.card = m ∧ code I ⊆ I ∧ I \ code I ⊆ remn (code I) := by
    obtain ⟨_, hcard, hind⟩ := (mem_independent G).mp hi
    obtain ⟨hsub, hrem, _⟩ := hdel I hind
    exact ⟨hcard, hsub, hrem⟩
  refine final_count hm0 hL hr hl ?_
  rw [mul_assoc (_ * (2 : ℝ)^m)]
  refine sum_records code remn J m hJ ?_
  intro u f
  let A := records code remn J u f
  have hA (F : Finset V) (hF : F ∈ A) :
      (f : ℝ) ≤ B * (Q*log Q) ∧ F.card = f ∧ Avoid G F (remn F) ∧ (remn F).card = u ∧
        ((u : ℝ) < Y ∨ Sparse G Q τ (remn F)) := by
    obtain ⟨hmem, hu, hf⟩ := mem_filter.mp hF
    obtain ⟨I, hi, rfl⟩ := mem_image.mp hmem
    obtain ⟨_, _, hav, hs, hsize⟩ := hdel I ((mem_independent G).mp hi).2.2
    refine ⟨?_, hf, hav, hu, ?_⟩
    · rw [← hf]
      exact hsize.trans hB
    · simpa only [hu] using hs
  refine contribution A hh hr hb hk hL hm ?_ (fun hu hf =>
    henv A remn u f hu hf fun F hF => (hA F hF).2)
  intro F hF
  obtain ⟨hf, _, _, hu, hs⟩ := hA F hF
  refine ⟨hf, ?_⟩
  rcases hs with hsmall | hsparse
  · exact hsmall.le.trans (hy'.trans (le_mul_of_one_le_left hr.le hL))
  rw [← hu]
  exact sparse_bound hv hq0 hc hd ht' (remn F) hsparse

end Ramsey
