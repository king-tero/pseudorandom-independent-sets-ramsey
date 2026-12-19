import Ramsey.ShortDraw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Ramsey.Ordered
import Ramsey.ShortBinomial

/-! A single induction for all short sample sizes, including pairs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M Q C : ℝ} {n : ℕ}


theorem short_ordered (hv : Variance G Q C (√(M/Q))) (hm : 0 < M) (hq : 0 < Q) (hC : 0 < C)
    (hc : 8*C*Q*exp (5*(n:ℝ)/(4*Q)) ≤ M) (k : ℕ) (hk : k ≤ n) (U : Finset V) :
    ordered G U k ≤ shortPotential M Q n k U.card := by
  induction k generalizing U with
  | zero =>
    have h : count G U 0 ≤ 1 := card_le_one.mpr fun A hA B hB =>
      (card_eq_zero.mp ((mem_independent _).mp hA).2.1).trans
        (card_eq_zero.mp ((mem_independent _).mp hB).2.1).symm
    simpa [ordered, shortPotential, shortCost] using (show (count G U 0:ℝ) ≤ 1 by exact_mod_cast h)
  | succ k ih =>
    let W := max (U.card:ℝ) (shortFloor M Q n (k+1))
    let X := exceptionalDraws G U Q W
    let Z := W * exp (-1/(2*Q))
    have hu : (U.card:ℝ) ≤ W := le_max_left _ _
    have hw : shortFloor M Q n (k+1) ≤ W := le_max_right _ _
    have hw₀ : 0 < W := (show 0 < shortFloor M Q n (k+1) by unfold shortFloor; positivity).trans_le hw
    have hz : shortFloor M Q n k ≤ Z := by
      rw [floor_step hq]
      exact mul_le_mul_of_nonneg_right hw (exp_pos _).le
    have hzw : Z ≤ W := mul_le_of_le_one_right hw₀.le
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
    have hcost : 0 < shortCost Q k := exp_pos _
    have hxs : X ⊆ U := filter_subset _ _
    have bound (x : V) (w : ℝ) (hw : Z ≤ w) (hr : ((residual G U x).card:ℝ) ≤ w) :
        ordered G (residual G U x) k ≤ w^k * shortCost Q k := by
      apply (ih (by omega) _).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (le_max_of_le_left (Nat.cast_nonneg _)) (max_le hr (hz.trans hw)) _) hcost.le
    have hgood (x : V) (hx : x ∈ U \ X) :
        ordered G (residual G U x) k ≤ Z^k * shortCost Q k := by
      apply bound x _ le_rfl
      by_contra! he
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
    have hbad (x : V) (_hx : x ∈ X) :
        ordered G (residual G U x) k ≤ W^k * shortCost Q k := by
      apply bound x _ hzw
      refine le_trans ?_ hu
      exact_mod_cast (Nat.le_add_right _ _).trans (residual_le G U x)
    have he := few_exceptions hv U hm hq hC hw hu hc hk
    rw [ordered_first, ← sum_sdiff hxs]
    refine le_trans (add_le_add (sum_le_sum hgood) (sum_le_sum hbad)) ?_
    rw [sum_const, sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset hxs,
        Nat.cast_sub (card_le_card hxs)]
    refine le_trans ?_ (short_step hq hw₀ (Nat.cast_nonneg _) he)
    exact add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub hu le_rfl)
      (by unfold Z; positivity)) _


theorem short_finite (hv : Variance G Q C (√(Fintype.card V/Q))) (hq : 0 < Q) (hC : 0 < C)
    (hn : 2 ≤ n) (hnM : 2*n ≤ Fintype.card V) (hM : 16*Q ≤ Fintype.card V)
    (hc : 8*C*Q*exp (5*(n:ℝ)/(4*Q)) ≤ Fintype.card V) :
    (iSets G n:ℝ) ≤ ((Fintype.card V).choose n:ℝ) * exp (-((n:ℝ)^2)/(32*Q)) := by
  have hm : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hM
  have h := short_ordered hv hm hq hC hc n le_rfl univ
  simp only [shortPotential,shortFloor,sub_self,zero_div,exp_zero,mul_one,card_univ,max_self] at h
  have hfac := h.trans (short_binomial hn hnM hq hM)
  rw [ordered,mul_assoc] at hfac
  exact (mul_le_mul_iff_right₀ (show 0 < (n.factorial:ℝ) by positivity)).mp hfac

theorem short_sample {η θ : ℝ} (he : 0 < η) (hC : 0 < C) (ht : 0 < θ) (hte : 5*θ < 4*η) :
    ∀ᶠ Q : ℝ in atTop, ∀ {U : Type} [Fintype U] (H : SimpleGraph U),
      Q^(1+η) ≤ (Fintype.card U : ℝ) →
      Variance H Q C (√(Fintype.card U/Q)) →
      ∀ n : ℕ, 2 ≤ n → (n:ℝ) ≤ θ*Q*log Q →
        2*n ≤ Fintype.card U ∧
        (iSets H n:ℝ) / (Fintype.card U).choose n ≤ exp (-((n:ℝ)^2)/(32*Q)) := by
  have hlog := (isLittleO_log_rpow_atTop he).const_mul_left (2*θ)
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 16),
    (tendsto_rpow_atTop (show 0 < η-5*θ/4 by linarith)).eventually (eventually_ge_atTop (8*C)),
    hlog.bound (by norm_num : (0:ℝ) < 1)] with Q hq1 h16 h8 hl
  intro U inst H hM hv k hk h₁
  have hq := zero_lt_one.trans hq1
  have hqη := rpow_pos_of_pos hq η
  rw [Real.rpow_add hq,Real.rpow_one] at hM
  simp only [norm_eq_abs,one_mul,abs_of_pos hqη,abs_of_pos
    (mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) ht) (log_pos hq1))] at hl
  have h₂ : 2*k ≤ Fintype.card U := by
    have h3 := mul_le_mul_of_nonneg_left hl hq.le
    have ht' : 2*(k:ℝ) ≤ Fintype.card U := by linarith only [h₁,h3,hM]
    exact_mod_cast ht'
  have h₃ : 16*Q ≤ Fintype.card U := by nlinarith [mul_le_mul_of_nonneg_left h16 hq.le]
  have h₄ : 8*C*Q*exp (5*(k:ℝ)/(4*Q)) ≤ Fintype.card U := by
    rw [Real.rpow_sub hq,le_div_iff₀ (by positivity)] at h8
    have ha : exp (5*(k:ℝ)/(4*Q)) ≤ Q^(5*θ/4) := by
      rw [rpow_def_of_pos hq,exp_le_exp,div_le_iff₀ (by positivity)]
      linarith only [h₁]
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8*C*Q),
      mul_le_mul_of_nonneg_left h8 hq.le,hM]
  have hpos := Nat.choose_pos (show k ≤ Fintype.card U by omega)
  refine ⟨h₂, (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr ?_⟩
  exact (short_finite hv hq hC hk h₂ h₃ h₄).trans_eq (mul_comm _ _)

end Ramsey

