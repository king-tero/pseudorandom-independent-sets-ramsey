import Ramsey.Iteration
import Ramsey.Messages
import Ramsey.FirstChoice
import Ramsey.Counting

/-! Construction of a family of covers by decoding the initial and successive samples. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
  {Q C D T L Z ε τ K P b B δ : ℝ} {a r i : ℕ}

def coverCost (B K P : ℝ) (r : ℕ) : ℝ :=
  max (2*K) (3 * (2*B+2) * (1 + (votes r:ℝ)*r) * P)

private theorem at_level (h : Bounds G Q C D T L a r)
    (c : Controls C (rowCost a r) Z ε τ K P r)
    (hB : 1 < B) (hM : log (Fintype.card V) ≤ B*log Q)
    {u : ℕ} (hu : Q*D/T ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ (1+2*√C)*(Q*D))
    (hb : 0 ≤ b) (hr : Q*D ≤ u * exp b)
    {H : ℝ} (ha : K*(b+1) < H) (hh : H ≤ log (Fintype.card V))
    (hx : Q*D * exp (K*(b+1)) = Fintype.card V * exp (-H)) :
    ∃ F : Finset (Finset V),
      (F.card:ℝ) ≤ exp (3 * expense B (P*(b+1)) Q (votes r) r) ∧
      (∀ W ∈ F, (W.card:ℝ) ≤ Q*D * exp (K*(b+1))) ∧
      ∀ S : Finset V, S.card = u → Sparse G Q τ S → ∃ W ∈ F, keep S W := by
  let A := K*(b+1)
  let M := (Fintype.card V:ℝ)
  let R := Q*D
  let U := P*(b+1)
  let Test (S : Finset V) := S.card = u ∧ Sparse G Q τ S
  let State (i : ℕ) (S : Finset V) (W : Finset V × Finset V) :=
    Initial G Q ε L A r S W.1 ∧ W.2 ⊆ W.1 ∧ keep S W.2 ∧
      (W.2.card:ℝ) ≤ M*exp (-min (2^i*A) H)
  have hm : 0 < M := by unfold M; positivity
  have ha1 : 1 ≤ A := by unfold A; nlinarith [c.k]
  have hP : 1 ≤ U := by unfold U; nlinarith [c.p]
  have hp : 0 < A := by linarith
  have hH : 0 ≤ H := by linarith
  have hq : 0 < Q := by linarith [h.q3]
  have hd : 0 < D := by linarith [h.d1]
  have ht : 0 < T := by linarith [h.t]
  have hr' : 0 < R := by unfold R; positivity
  have hu0 : 0 < (u:ℝ) := lt_of_lt_of_le (by positivity) hu
  have hlog : H ≤ r * log T := by
    have := log_le_log hm h.m
    rw [log_pow] at this
    exact hh.trans this
  have start : ∀ S, Test S → ∃ W ∈ basePairs G Q ε U, State 0 S W := by
    rintro S ⟨hs,hsp⟩
    have hs0 : 0 < S.card := by rw [hs]; exact_mod_cast hu0
    have : Nonempty S := (card_pos.mp hs0).to_subtype
    have hx' : R * exp A ≤ M * exp (-A) :=
      hx.le.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ha.le)) hm.le)
    obtain ⟨h1,h2,h3,h4⟩ := first_budget c hb hu0 hr' hr hx'
    rw [← hs] at h2 h4
    obtain ⟨s,hinit⟩ := first_choice G h S c.eps (by linarith [c.small]) c.tau c.sparse
      hsp h1 (fun w he => c.tail w _ he hP) c.z h2 h3 h4
    refine ⟨_,mem_basePairs G Q ε U s,hinit,Subset.rfl,?_,?_⟩
    · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ)/10 ≤ 99/100)
        (Nat.cast_nonneg _)) hinit.retain
    · rw [pow_zero, one_mul, min_eq_left ha.le]
      exact hinit.size
  have size (j : ℕ) (W : Finset V × Finset V) (hj : 2^j*A < H) :
      ((nextPairs G Q (votes r) r j W).card:ℝ) ≤ exp (expense B U Q (votes r) r / 2^j) := by
    have hj' : (2:ℝ)^j ≤ Q :=
      (le_mul_of_one_le_right (by positivity) ha1).trans (hj.le.trans (hh.trans h.ltQ))
    exact nextPairs_size G (votes r) r j h.q3 hB hM hP hj' W


  have step : ∀ (j:ℕ) S W, 2^j*A < H → Test S → State j S W →
      ∃ W' ∈ nextPairs G Q (votes r) r j W, State (j+1) S W' := by
    rintro j S W hj ⟨hs,hsp⟩ ⟨ho,hw,hkeep,hsize⟩
    rw [min_eq_left hj.le] at hsize
    have hs0 : 0 < S.card := by rw [hs]; exact_mod_cast hu0
    have : Nonempty S := (card_pos.mp hs0).to_subtype
    obtain ⟨z,s,hz,h1,h2⟩ := next_choice G h c S W.1 W.2
      (by rw [hs]; exact hu) (by rw [hs]; exact hu') hsp hb (by rw [hs]; exact hr)
      ho hw hkeep hj hlog hx.le hsize
    exact ⟨_,mem_nextPairs G Q (votes r) r j W hz s,ho,filter_subset _ _,h1,h2⟩
  obtain ⟨n,F,hn,hF,hmeet⟩ := encode Test State _ _ hp hH
    (basePairs_size G ε (votes r) r h.q3 hB hM hP) start size step
  let family := (F.image Prod.snd).filter fun W => (W.card:ℝ) ≤ R * exp A
  refine ⟨family, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)).trans hF
  · exact fun W hW => (mem_filter.mp hW).2
  intro S hs hsp
  obtain ⟨W,hw,_,_,hkeep,hsize⟩ := hmeet S ⟨hs,hsp⟩
  rw [min_eq_right hn] at hsize
  exact ⟨W.2, mem_filter.mpr ⟨mem_image_of_mem _ hw,hsize.trans_eq hx.symm⟩, hkeep⟩


theorem cover_lemma (h : Bounds G Q C D T L a r)
    (c : Controls C (rowCost a r) Z ε τ K P r)
    (hB : 1 < B) (hM : log (Fintype.card V) ≤ B*log Q)
    (hδ : T = Q^(δ/10)) :
    HasCovers G Q C D (coverCost B K P r) τ δ := by
  intro u hu hu'
  let M := (Fintype.card V:ℝ)
  let R := Q*D
  let b := margin R u
  let A := K*(b+1)
  let H := log (M/R) - A
  let J := coverCost B K P r
  have hm : 0 < M := by unfold M; positivity
  have hq : 1 < Q := by linarith [h.q3]
  have hr1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hq.le h.d1
  have hr : 0 < R := by linarith
  have ht : 0 < T := by linarith [h.t]
  have hu0 : R/T ≤ (u:ℝ) := by
    rw [hδ, div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ Q), ← neg_div]
    exact hu
  have hu1 : 0 < (u:ℝ) := lt_of_lt_of_le (by positivity) hu0
  have hb : 0 ≤ b := le_max_left _ _
  have hR : R ≤ u * exp b := by
    rw [mul_comm, ← div_le_iff₀ hu1]
    exact (log_le_iff_le_exp (by positivity)).mp (le_max_right _ _)
  have hA : 0 < A := mul_pos (by linarith [c.k]) (by linarith)
  have hx : R * exp A = M * exp (-H) := by
    unfold H
    rw [neg_sub, exp_sub, exp_log (by positivity)]
    field_simp
  have hj : 2*K ≤ J := le_max_left _ _
  have hkj : 2*A ≤ J*(b+1) := by
    unfold A
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hj (by linarith)
  rcases le_or_gt H A with htriv | ha
  · refine ⟨{univ}, ?_, ?_, ?_⟩
    · rw [card_singleton, Nat.cast_one]
      have h1 : 0 ≤ J := by linarith [c.k]
      have h2 := log_pos hq
      have : 0 < Q := by linarith
      exact one_le_exp (by change 0 ≤ J * (Q * log Q) * (b+1); positivity)
    · intro W hw
      rw [mem_singleton.mp hw, card_univ]
      change M ≤ R * exp (J*(b+1))
      rw [mul_comm, ← div_le_iff₀ hr, ← log_le_iff_le_exp (by positivity)]
      unfold H at htriv
      linarith
    · intro S hs _
      exact ⟨univ,mem_singleton_self _,by rw [inter_univ, hs]; linarith [Nat.cast_nonneg (α:=ℝ) u]⟩
  have hh : H ≤ log M :=
    (sub_le_self _ hA.le).trans (log_le_log (by positivity) (div_le_self hm.le hr1))
  obtain ⟨F,hF,hsize,hmeet⟩ := at_level G h c hB hM hu0 hu' hb hR ha hh hx
  refine ⟨F,hF.trans (exp_le_exp.mpr ?_),?_,?_⟩
  · calc
      _ = (3 * (2*B+2) * (1 + (votes r:ℝ)*r) * P) * ((Q*log Q)*(b+1)) := by
        unfold expense
        ring
      _ ≤ J * ((Q*log Q)*(b+1)) := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (mul_nonneg (by linarith) (log_nonneg hq.le)) (by linarith))
      _ = _ := (mul_assoc _ _ _).symm
  · exact fun W hw => (hsize W hw).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by change A ≤ J*(b+1); linarith)) hr.le)
  · intro S hs hsp
    obtain ⟨W,hw,hk⟩ := hmeet S hs hsp
    unfold keep at hk
    rw [hs] at hk
    exact ⟨W,hw,hk⟩

end Ramsey
