import Ramsey.Transition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform little-o estimates in Theorem 6, including a neighbourhood of each limiting density. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter
open scoped Topology


def SufficesAt (c : ℝ) (P : ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, ∀ {V : Type} [Fintype V], Fintype.card V = M →
    ∀ {G : SimpleGraph V} {d : ℕ} {lam : ℝ}, regular G d → spectral G lam →
    log M ^ 2 < lam → P ((d:ℝ)/M) →
    let m := testSize c M d
    (iSets G m:ℝ)^((m:ℝ)⁻¹) < ε * (lam / log M)

private theorem sufficient {P : ℝ → Prop} {a c : ℝ} (ha : 0 < a) (hc : a < c)
    (hP : ∀ p, 0 < p → p < 1 → P p → transitionConstant p ≤ a) :
    SufficesAt c P := by
  obtain ⟨t,ht,hct⟩ := exists_between hc
  have h₀ := ha.trans ht
  have h₁ := ha.trans hc
  have he : 0 < 1-t/c := sub_pos.mpr ((div_lt_one h₁).mpr hct)
  have hu := ((isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero).const_mul
    (2 * exp 1 ^ 2 / c)
  rw [mul_zero] at hu
  have hm : Tendsto (fun M : ℕ => log M) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  intro ε hε
  filter_upwards [hm.eventually (hu.eventually (gt_mem_nhds hε)),
    hm.eventually (eventually_ge_atTop (2/(t-a))), hm.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 0] with M hsmall hlarge hl hM
  intro V inst heq G d lam hd hs hlm hp
  subst M
  have : Nonempty V := Fintype.card_pos_iff.mp hM
  have hlp := zero_lt_one.trans hl
  have hlam := (sq_nonneg _).trans_lt hlm
  have hcst (hld : lam < d) : transitionConstant ((d:ℝ) / Fintype.card V) ≤ a :=
    hP _ (div_pos (hlam.trans hld) (by positivity))
      ((div_lt_one (by positivity : 0 < (Fintype.card V:ℝ))).mpr
        (Nat.cast_lt.mpr (degree_lt hd))) hp
  exact (div_lt_iff₀ (div_pos hlam hlp)).mp
    ((transition_bound hd hs hl ht h₀ hct hlarge hlm hcst rfl).trans_lt hsmall)

theorem universal_upper {c : ℝ} (hc : 1/8 < c) : SufficesAt c (fun _ => True) :=
  sufficient (by norm_num) hc (fun _ hp hp' _ => transition_le hp hp')

theorem density_upper {p c : ℝ} (hp : 0 < p) (hp' : p < 1) (hc : transitionConstant p < c) :
    ∃ δ : ℝ, 0 < δ ∧ SufficesAt c (fun x => |x-p| < δ) := by
  have hb : 0 < -log (1-p) := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp') (by linarith))
  have hpos : 0 < transitionConstant p := by unfold transitionConstant; positivity
  have hcon : ContinuousAt transitionConstant p := by
    unfold transitionConstant
    exact continuousAt_id.div (continuousAt_const.mul
      ((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hp').ne').neg)
        (mul_pos (by norm_num : (0:ℝ)<8) hb).ne'
  obtain ⟨a,hpa,hac⟩ := exists_between hc
  have he : ∀ᶠ x in 𝓝 p, transitionConstant x < a := hcon.eventually (gt_mem_nhds hpa)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ,hδ,sufficient (hpos.trans hpa) hac (fun x _ _ hx =>
    (h (y:=x) (by rwa [Real.dist_eq])).le)⟩

end Ramsey

