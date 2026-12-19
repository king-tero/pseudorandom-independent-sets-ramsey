import Ramsey.Tests

/-! Normalized overlaps of neighbourhoods and their upper tails. -/

open Finset
open scoped Classical
namespace Ramsey

variable {V : Type}

private theorem count_in (S : Finset V) (P : V → Prop) [DecidablePred P] :
    (univ.filter fun v : S => P v.val).card = (S.filter P).card := by
  refine card_bij (fun v _ => v.val) (fun v hv => mem_filter.mpr ⟨v.property,
    (mem_filter.mp hv).2⟩) (fun _ _ _ _ h => Subtype.ext h) ?_
  intro x hx
  obtain ⟨hs, hp⟩ := mem_filter.mp hx
  exact ⟨⟨x, hs⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

theorem rate_near (G : SimpleGraph V) (Q : ℝ) (S : Finset V) (y : V) :
    rate Q (near G S y) = normDeg G Q S y := by
  rw [rate, Fintype.card_coe, near, count_in S (G.Adj y)]
  rfl

theorem rate_inter_near (G : SimpleGraph V) (Q : ℝ) (S : Finset V) (y z : V) :
    rate Q (near G S y ∩ near G S z) = theta G Q S y z := by
  have he : near G S y ∩ near G S z =
      univ.filter fun v : S => G.Adj y v.val ∧ G.Adj z v.val := by
    ext v
    simp [near]
  rw [rate, Fintype.card_coe, he, count_in S (fun x => G.Adj y x ∧ G.Adj z x),
    theta, nbr, nbr, filter_filter]

theorem theta_range (G : SimpleGraph V) {Q : ℝ} (hq : 0 < Q) (S : Finset V) (y z : V) :
    0 ≤ theta G Q S y z ∧ theta G Q S y z ≤ normDeg G Q S y := by
  unfold theta normDeg
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hq.le)
    (Nat.cast_nonneg _)⟩

private theorem tail_scale {a : ℕ} {D T w u x : ℝ} (hd : 0 < D) (ht : 2 ≤ T)
    (hw : 1/T^20 ≤ w) (hwu : w ≤ u) (hu : u ≤ T) (hx : D/T * u ≤ x) :
    D/T^(100*(a+1)) < x * (w/u/2)^a := by
  have ht' : 0 < T := by linarith
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu' := hw'.trans_le hwu
  have h₁ : D/T^21 ≤ x := by
    calc
      D/T^21 = D/T * (1/T^20) := by rw [div_mul_div_comm, mul_one, ← pow_succ']
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hw.trans hwu) (by positivity)).trans hx
  have h₂ : 1/T^22 ≤ w/u/2 := by
    calc
      1/T^22 = 1/T^20/T/T := by rw [div_div, div_div, ← mul_assoc, ← pow_succ, ← pow_succ]
      _ ≤ _ := div_le_div₀ (by positivity) (div_le_div₀ hw'.le hw hu' hu) (by norm_num) ht
  calc
    _ < D/T^(21+22*a) := div_lt_div_of_pos_left hd (by positivity)
      (pow_lt_pow_right₀ (by linarith : 1 < T) (by omega))
    _ = D/T^21 * (1/T^22)^a := by
      rw [pow_add, pow_mul, div_pow, one_pow, div_mul_div_comm, mul_one]
    _ ≤ _ := mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
      (lt_of_lt_of_le (by positivity) h₁).le

theorem theta_tail {V : Type} [Fintype V] (G : SimpleGraph V) {a : ℕ} {D Q T : ℝ}
    (ha : 2 ≤ a) (hd : 0 < D) (hq : 0 < Q) (ht : 2 ≤ T)
    (hcommon : ∀ F : Finset V, F.card = a → ((common G F).card : ℝ) ≤ D/T^(100*(a+1)))
    (S : Finset V) (hs : Q*D/T ≤ (S.card : ℝ)) (y : V) (hy : normDeg G Q S y ≤ T) :
    Tail (theta G Q S y) a (normDeg G Q S y) (1/T^20) := by
  intro w hw
  let X := nbr G S y
  let u := normDeg G Q S y
  have ht' : 0 < T := by linarith
  have hs' : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hs
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  by_cases hwu : w ≤ u
  · have hu := hw'.trans_le hwu
    have hx : D/T * u ≤ (X.card : ℝ) := by
      calc
        D/T * u ≤ (S.card : ℝ)/Q * u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          rw [le_div_iff₀ hq, div_mul_eq_mul_div, mul_comm D Q]
          exact hs
        _ = _ := by unfold u normDeg X; field_simp
    have htail := overlap G ha (by positivity) hcommon X (div_pos hw' hu)
      (tail_scale hd ht hw hwu hy hx)
    have hsub : (univ.filter fun z => w ≤ theta G Q S y z) ⊆
        univ.filter fun z => (X.card : ℝ) * (w/u) ≤ ((nbr G X z).card : ℝ) := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← mul_div_assoc, div_le_iff₀ hu]
      refine (mul_le_mul_of_nonneg_left (mem_filter.mp hz).2 (Nat.cast_nonneg X.card)).trans_eq ?_
      unfold theta u normDeg X
      ring
    apply (div_le_iff₀ hu).mp
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (div_pos hw' hu).le).trans htail
  · have he : (univ.filter fun z => w ≤ theta G Q S y z) = ∅ :=
      filter_eq_empty_iff.mpr fun z _ h => hwu (h.trans (theta_range G hq S y z).2)
    rw [he, card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (by unfold normDeg; positivity)

end Ramsey
