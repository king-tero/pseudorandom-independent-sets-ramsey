import Ramsey.Trace
import Ramsey.ShortModel
import Ramsey.LeastEigen
import Ramsey.Gaussian

/-! The profile of the logarithm of the ordered count at linear-logarithmic sizes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter
open scoped Topology


def profile (σ τ : ℝ) :=
  if τ ≤ 1/(2*σ) then τ - σ*τ^2/2 else τ/2 + 1/(8*σ)

def tilt (σ τ : ℝ) := max 0 (1/2 - σ*τ)

def upperRate (a z p x y : ℝ) :=
  let b := -log (1-p)
  y*(x-log p*z + log 2*z + a) + (log p*z+1-x-a+b*z/2)^2/(2*b)

private theorem tilt_value {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    let a := tilt σ τ
    τ*(1/2+a)+(1/2-a)^2/(2*σ) = profile σ τ := by
  simp only [profile,tilt]
  split
  · rename_i h
    rw [max_eq_right (by linarith [(le_div_iff₀ (by positivity)).mp h] :
      (0:ℝ) ≤ 1/2 - σ*τ)]
    field_simp
    ring
  · rename_i h
    rw [max_eq_left (by linarith [(div_lt_iff₀ (by positivity)).mp (lt_of_not_ge h)] :
      1/2 - σ*τ ≤ 0)]
    field_simp
    ring

private theorem rate_eval {p : ℝ} (hp : 0 < p) (hp' : p < 1) (τ : ℝ) :
    upperRate (tilt (-log (1-p)) τ) 0 p (1/2) τ = profile (-log (1-p)) τ := by
  have hσ : 0 < -log (1-p) := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp') (by linarith))
  simp only [upperRate, mul_zero, zero_div, sub_zero, add_zero, zero_add]
  convert tilt_value hσ τ using 1
  ring

private theorem exp_cost {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (m : ℕ) :
    (1 + exp (-(-a*L))) ^ m ≤ exp (m*(log 2 + a*L)) := by
  rw [neg_mul,neg_neg,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [exp_add,exp_log (by norm_num)]
  linarith [Real.one_le_exp_iff.mpr (mul_nonneg ha hL.le)]

private theorem normalize_rate {M d lam a : ℝ} (hm : 1 < M)
    (hD : 0 < d) (hl : 0 < lam) (hd : d < M) (m : ℕ) :
    let L := log M
    let b := -log (1-d/M)
    (m:ℝ)*(log (M*lam/(d+lam))) + m*(log 2+a*L) + (log (d/lam)+ -a*L+b/2)^2/(2*b)
      ≤ upperRate a (1/L) (d/M) (log lam/L) (m/L) * L^2 := by
  intro L b
  have hm₀ := zero_lt_one.trans hm
  have hL := log_pos hm
  have hb : 0 < b := neg_pos.mpr (Real.log_neg
    (sub_pos.mpr ((div_lt_one hm₀).mpr hd)) (sub_lt_self _ (by positivity)))
  have hr : log (M*lam/(d+lam)) ≤ log lam - log (d/M) := by
    rw [log_div (by positivity) (by positivity), log_mul hm₀.ne' hl.ne',
      log_div hD.ne' hm₀.ne']
    linarith only [log_le_log hD (show d ≤ d + lam by linarith)]
  refine le_trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) _) _) ?_
  unfold upperRate
  dsimp only
  rw [log_div hD.ne' hl.ne', log_div hD.ne' hm₀.ne']
  change _ ≤ (_ + (_:ℝ)^2 / (2*b)) * L^2
  apply le_of_eq
  unfold L b at *
  field_simp
  ring


theorem profile_upper_finite {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    {lam a : ℝ} (hd : regular G d) (hs : spectral G lam) (hp : 0 < d) (hl : 0 < lam)
    (ha : 0 ≤ a) (m : ℕ) :
    let M := (Fintype.card V:ℝ)
    let L := log M
    ordered G univ m ≤
      exp (upperRate a (1/L) (d/M) (log lam/L) (m/L) * L^2) := by
  intro M L
  have hlt := degree_lt hd
  have hm : 1 < M := by unfold M; exact_mod_cast (show 1 < Fintype.card V by omega)
  have hm₀ := zero_lt_one.trans hm
  have hL := log_pos hm
  have hD : 0 < (d:ℝ) := by positivity
  obtain ⟨μ,hμ,hμ'⟩ := least_exists hd hp hl hs
  have hg := gaussian hd hp hμ hμ' hlt m (-a*L)
  have ho := (div_le_iff₀ (by positivity)).mp hg
  refine ho.trans ?_
  have hne := normalize_rate (a:=a) hm hD hl (by unfold M; exact_mod_cast hlt) m
  refine le_trans ?_ (Real.exp_le_exp.mpr hne)
  rw [exp_add,exp_add,exp_nat_mul, exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_cost hL ha m) (by positivity)) (by positivity)).trans_eq ?_
  unfold L M
  ring

private theorem rate_limit {p τ : ℝ} (hp : 0 < p) (hp' : p < 1)
    {z x u y : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 (1/2)))
    (hu : Tendsto u atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 τ)) :
    Tendsto (fun i => upperRate (tilt (-log (1-p)) τ) (z i) (u i) (x i) (y i))
      atTop (𝓝 (profile (-log (1-p)) τ)) := by
  rw [← rate_eval hp hp' τ]
  have hb := ((tendsto_const_nhds (x:=(1:ℝ))).sub hu).log (sub_pos.mpr hp').ne'
  have hlog := hu.log hp.ne'
  have hb0 : 0 < -log (1-p) := neg_pos.mpr (log_neg (by linarith) (by linarith))
  let a := tilt (-log (1-p)) τ
  have hnum := (((((hlog.mul hz).add_const 1).sub hx).sub_const a).add
    ((hb.neg.mul hz).div_const 2)).pow 2
  exact (hy.mul (((hx.sub (hlog.mul hz)).add (hz.const_mul (log 2))).add_const a)).add
    (hnum.div (hb.neg.const_mul 2) (by positivity : (2:ℝ)* -log (1-p) ≠ 0))

theorem profile_upper {V : ℕ → Type} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    {d m : ℕ → ℕ} {lam : ℕ → ℝ} {p τ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : ∀ᶠ i in atTop, regular (G i) (d i) ∧ 0 < lam i ∧ spectral (G i) (lam i))
    (hM : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (hden : Tendsto (fun i => (d i:ℝ)/Fintype.card (V i)) atTop (𝓝 p))
    (hlam : Tendsto (fun i => log (lam i)/log (Fintype.card (V i))) atTop (𝓝 (1/2)))
    (hm : Tendsto (fun i => (m i:ℝ)/log (Fintype.card (V i))) atTop (𝓝 τ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ordered (G i) univ (m i) ≤
      exp ((profile (-log (1-p)) τ + ε)*log (Fintype.card (V i))^2) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hM)
  have hr := rate_limit hp hp' hL.inv_tendsto_atTop hlam hden hm
  filter_upwards [hd, hM.eventually (eventually_gt_atTop 0), hden.eventually (lt_mem_nhds hp),
    hr.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with i hi hv hpos hu
  have : Nonempty (V i) := Fintype.card_pos_iff.mp hv
  obtain ⟨hreg,hpl,hsp⟩ := hi
  have hd0 : 0 < d i := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpos
  apply le_trans (profile_upper_finite (a := tilt (-log (1-p)) τ) hreg hsp hd0 hpl
    (le_max_left 0 _) (m i))
  rw [one_div]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.le (sq_nonneg _))

end Ramsey

