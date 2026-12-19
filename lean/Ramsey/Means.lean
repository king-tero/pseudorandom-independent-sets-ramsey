import Ramsey.Model
import Ramsey.Neighbours
import Ramsey.Selection

/-! Mean scores on a sparse set and on the full vertex set. -/

open Finset
open scoped Classical

namespace Ramsey

variable {V : Type}

theorem expected_score [Fintype V] (G : SimpleGraph V) {Q : ℝ}
    (S W : Finset V) [Nonempty S] (x : V) (r : ℕ) {l : ℕ} (hl : 0 < l) :
    avg (fun s : Fin r → Fin l → S => sampleScore G Q S W x s) =
      valence G Q r S W x := by
  unfold sampleScore valence
  rw [avg_fin _ (fun (s : Fin r → Fin l → S) y => statistic Q (near G S y) s)]
  exact sum_congr rfl fun y _ => by rw [avg_statistic Q _ r hl, rate_near]

variable {G : SimpleGraph V} {Q ε : ℝ} {r : ℕ} {S W : Finset V}

private theorem sum_valence (hq : 0 < Q) (hu : 0 < (S.card : ℝ)) (hr : Even r) :
    (∑ x ∈ S, valence G Q r S W x) =
      (S.card : ℝ)/Q * ∑ y ∈ W, normDeg G Q S y * |1 - normDeg G Q S y|^r := by
  simp only [valence, nbr, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [fun x => G.adj_comm x y]
  rw [← sum_filter, sum_const, nsmul_eq_mul, hr.pow_abs]
  unfold normDeg nbr
  field_simp

private theorem initial_sum {O : Finset V} (hq : 0 < Q)
    (he : 0 < ε) (he' : ε ≤ 1) (hw : W ⊆ O) :
    (∑ y ∈ W, normDeg G Q S y * |1 - normDeg G Q S y|^r) ≤
      ε * (target G Q ε S W).card + cost G Q ε r S O := by
  rw [← sum_filter_add_sum_filter_not W (fun y => normDeg G Q S y ≤ ε)]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _y ∈ target G Q ε S W, ε := by
        refine sum_le_sum fun y hy => ?_
        have hy' : normDeg G Q S y ≤ ε := (mem_filter.mp hy).2
        have hn : 0 ≤ normDeg G Q S y := by unfold normDeg; positivity
        rw [abs_of_nonneg (sub_nonneg.mpr (hy'.trans he'))]
        exact (mul_le_mul hy' (pow_le_one₀ (sub_nonneg.mpr (hy'.trans he'))
          (sub_le_self _ hn)) (pow_nonneg (sub_nonneg.mpr (hy'.trans he')) _) he.le).trans_eq (mul_one _)
      _ = _ := by simp [mul_comm]
  · simp only [not_le, cost]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hw)
      (fun _ _ _ => by unfold normDeg; positivity)

private theorem valence_lower (hr : Even r) (he : ε ≤ 1) (hp : 99/100 ≤ (1-ε)^r)
    (x : V) :
    99/100 * ((nbr G (target G Q ε S W) x).card : ℝ) ≤ valence G Q r S W x := by
  calc
    _ = ∑ _y ∈ nbr G (target G Q ε S W) x, (99/100 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ y ∈ nbr G (target G Q ε S W) x, (1 - normDeg G Q S y)^r := by
      refine sum_le_sum fun y hy => hp.trans (pow_le_pow_left₀ (sub_nonneg.mpr he) ?_ _)
      exact sub_le_sub_left (mem_filter.mp (mem_filter.mp hy).1).2 _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ W))
      (fun _ _ _ => hr.pow_nonneg _)

theorem mean_bounds [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {Q C D T L A ε τ : ℝ} {a r : ℕ} (h : Bounds G Q C D T L a r)
    (S O W : Finset V) [Nonempty S] (ho : Initial G Q ε L A r S O)
    (hw : W ⊆ O) (hm : keep S W) (hs : Sparse G Q τ S)
    (he : 0 < ε) (he' : ε ≤ (1 : ℝ)/10^6) (he'' : 99/100 ≤ (1-ε)^r) (ht : τ ≤ ε) :
    let Z := target G Q ε S W
    let z := (Z.card : ℝ)
    9/10 * (S.card : ℝ) ≤ z ∧
    ((S.filter fun x => z/(4*Q) < valence G Q r S W x).card : ℝ) ≤ (S.card : ℝ)/1000 ∧
    ((univ.filter fun x => valence G Q r S W x < 3*z/(4*Q)).card : ℝ) ≤ 25*C*(Q*D)^2/z := by
  intro Z z
  have ht' : 0 < T := by linarith [h.big, h.c]
  have hq : 0 < Q := (pow_pos ht' _).trans_le h.q
  have hu : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_coe_sort.mp inferInstance : S.Nonempty)
  have he1 : ε ≤ 1 := by linarith
  have hz0 : 9/10 * (S.card : ℝ) ≤ z := by
    refine hm.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro y hy
    obtain ⟨hyS, hyW⟩ := mem_inter.mp hy
    refine mem_filter.mpr ⟨hyW, ?_⟩
    rw [normDeg, div_le_iff₀ hu, mul_comm]
    exact ((le_div_iff₀ hq).mp (hs y hyS)).trans (mul_le_mul_of_nonneg_right ht hu.le)
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hz0
  refine ⟨hz0, ?_, ?_⟩
  · let U := S.filter fun x => z/(4*Q) < valence G Q r S W x
    have hwgt : ε*z + cost G Q ε r S O ≤ z/4000 := by
      linarith only [ho.weight, hz0, hz, mul_le_mul_of_nonneg_right he' hz.le]
    apply le_of_mul_le_mul_right _ (show 0 < z/(4*Q) by positivity)
    calc
      _ = ∑ _x ∈ U, z/(4*Q) := by simp [U]
      _ ≤ ∑ x ∈ U, valence G Q r S W x := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ ∑ x ∈ S, valence G Q r S W x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ S) fun _ _ _ =>
          sum_nonneg fun _ _ => h.even.pow_nonneg _
      _ ≤ (S.card : ℝ)/Q * (z/4000) := by
        rw [sum_valence hq hu h.even]
        exact mul_le_mul_of_nonneg_left ((initial_sum hq he he1 hw).trans hwgt) (by positivity)
      _ = _ := by ring
  · let U := univ.filter fun x => valence G Q r S W x < 3*z/(4*Q)
    have hsmall (x : V) (hx : x ∈ U) : 1/5 ≤ |normDeg G Q Z x - 1| := by
      have hx' := (lt_div_iff₀ (show 0 < 4*Q by positivity)).mp (mem_filter.mp hx).2
      have hl : 99/100 * ((nbr G Z x).card : ℝ) ≤ valence G Q r S W x :=
        valence_lower h.even he1 he'' x
      have hd : normDeg G Q Z x < 4/5 := by
        apply (div_lt_iff₀ hz).mpr
        linarith only [hx', mul_le_mul_of_nonneg_right hl hq.le, hz]
      exact le_trans (by linarith only [hd]) (neg_le_abs _)
    have hz' : Z.Nonempty := card_pos.mp (Nat.cast_pos.mp hz)
    have htail := (sq_tail _ U (by norm_num : (0 : ℝ) ≤ 1/5) hsmall).trans
      (deviation h.variance hq Z hz')
    apply (le_div_iff₀ hz).mpr
    linarith only [(le_div_iff₀ hz).mp htail]

end Ramsey
