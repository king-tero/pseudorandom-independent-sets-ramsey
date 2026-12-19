import Ramsey.Model

/-! Exceptional degrees into a small set and into the atypical vertices. -/

open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] (G : SimpleGraph V) {Q C D T L : ℝ} {a r : ℕ}

private theorem excess (hv : Variance G Q C D) (hq : 0 < Q)
    (hc : 0 < C) (W : Finset V) {U : ℝ} (hu : 0 < U) (hw : (W.card : ℝ) ≤ U) :
    ∃ F : Finset V, (F.card : ℝ) ≤ C * (Q*D)^2 / U ∧
      ∀ x, x ∉ F → ((nbr G W x).card : ℝ) ≤ 2 * (U/Q) := by
  let F := univ.filter fun x => 2 * (U/Q) < ((nbr G W x).card : ℝ)
  refine ⟨F, ?_, fun x hx => le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  have hdeg (x : V) (hx : x ∈ F) :
      U/Q ≤ |((nbr G W x).card : ℝ) - (W.card : ℝ)/Q| := by
    refine le_trans ?_ (le_abs_self _)
    linarith only [(mem_filter.mp hx).2, div_le_div_of_nonneg_right hw hq.le]
  apply le_of_mul_le_mul_right _ (pow_pos (div_pos hu hq) 2)
  calc
    _ ≤ C * D^2 * W.card := (sq_tail _ F (div_pos hu hq).le hdeg).trans (hv W)
    _ ≤ C * D^2 * U := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by field_simp

private theorem positive (h : Bounds G Q C D T L a r) :
    0 < T ∧ 0 < Q ∧ 0 < D := by
  have ht : 0 < T := by linarith [h.c, h.big]
  exact ⟨ht, (pow_pos ht 20).trans_le h.q, (pow_pos ht 40).trans_le h.d⟩

theorem degree_exceptions (h : Bounds G Q C D T L a r)
    (W : Finset V) {b : ℝ} (hw : (W.card : ℝ) ≤ Fintype.card V * exp (-b)) :
    ∃ F : Finset V, (F.card : ℝ) ≤ C * (Q*D)^2 / (Fintype.card V * exp (-b)) ∧
      ∀ x, x ∉ F → ((nbr G W x).card : ℝ) ≤ 2*((Fintype.card V : ℝ)/Q)*exp (-b) := by
  obtain ⟨_, hq, hd⟩ := positive G h
  have hn : 0 < (Fintype.card V : ℝ) := (mul_pos hq hd).trans_le h.order
  obtain ⟨F, hsize, hdeg⟩ := excess G h.variance hq h.c W (mul_pos hn (exp_pos _)) hw
  refine ⟨F, hsize, fun x hx => (hdeg x hx).trans_eq ?_⟩
  ring

theorem exceptional (h : Bounds G Q C D T L a r)
    (S : Finset V) (hs : Q*D/T ≤ (S.card : ℝ)) :
    ∃ E : Finset V, (E.card : ℝ) ≤ (S.card : ℝ)/1000 ∧
      ∀ x, x ∉ E → ((nbr G (atypical G Q T S) x).card : ℝ) ≤ D*T^4 := by
  obtain ⟨ht, hq, hd⟩ := positive G h
  have hc := h.c
  have hs' : S.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) hs))
  let P := atypical G Q T S
  have hp : (P.card : ℝ) ≤ C*(Q*D)*T^3 := by
    have hlarge (y : V) (hy : y ∈ P) : 1/T ≤ |normDeg G Q S y - 1| :=
      (mem_filter.mp hy).2.le
    apply le_of_mul_le_mul_right _ (pow_pos (by positivity : 0 < 1/T) 2)
    calc
      _ ≤ C * (Q*D)^2 / S.card :=
        (sq_tail _ P (by positivity) hlarge).trans (deviation h.variance hq S hs')
      _ ≤ C * (Q*D)^2 / (Q*D/T) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hs
      _ = _ := by field_simp
  have hu : (P.card : ℝ) ≤ (Q*D)*T^4/2 := by
    calc
      _ ≤ (2*C)*((Q*D)*T^3/2) := hp.trans_eq (by ring)
      _ ≤ T*((Q*D)*T^3/2) :=
        mul_le_mul_of_nonneg_right (by linarith [h.big]) (by positivity)
      _ = _ := by ring
  obtain ⟨E, hsize, hdeg⟩ := excess G h.variance hq hc P (by positivity) hu
  refine ⟨E, ?_, fun x hx => (hdeg x hx).trans_eq ?_⟩
  · have ht3 : 2000*C ≤ T^3 := by
      have ht2 : 2 ≤ T^2 := by nlinarith [h.big]
      calc
        _ ≤ 2*T := by linarith [h.big]
        _ ≤ T^2*T := mul_le_mul_of_nonneg_right ht2 ht.le
        _ = _ := by ring
    calc
      _ ≤ 2000*C * ((Q*D)/(1000*T^4)) := hsize.trans_eq (by field_simp; norm_num)
      _ ≤ T^3 * ((Q*D)/(1000*T^4)) := mul_le_mul_of_nonneg_right ht3 (by positivity)
      _ = Q*D/T/1000 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hs (by norm_num)
  · field_simp

end Ramsey
