import Ramsey.Basic
import Ramsey.Rayleigh
import Mathlib.Algebra.QuadraticDiscriminant

/-! A least adjacency eigenvector by minimization on the Euclidean unit sphere. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type} [Fintype V]

private theorem action_swap (G : SimpleGraph V) (f g : V → ℝ) :
    ∑ x, f x * action G g x = ∑ y, g y * action G f y := by
  simp only [action, nbr, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [G.adj_comm x y]
  split <;> ring

private theorem sphere_compact :
    IsCompact {f : V → ℝ | ∑ x, (f x)^2 = 1} := by
  have hclosed : IsClosed {f : V → ℝ | ∑ x, (f x)^2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_pi_infinite (s := fun _ : V => Set.Icc (-1:ℝ) 1)
    fun _ => isCompact_Icc).of_isClosed_subset hclosed ?_
  intro f hf x
  have hx : (f x)^2 ≤ 1 :=
    (single_le_sum (f := fun y => (f y)^2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans_eq hf
  exact abs_le.mp (le_of_sq_le_sq (by simpa using hx : |f x|^2 ≤ (1:ℝ)^2) zero_le_one)

private theorem minimize [Nonempty V] (G : SimpleGraph V) :
    ∃ f : V → ℝ, (∑ x, (f x)^2) = 1 ∧ lowerSpectrum G (-(∑ x, f x * action G f x)) := by
  let E (f : V → ℝ) := ∑ x, f x * action G f x
  have hne : {f : V → ℝ | ∑ x, (f x)^2 = 1}.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨fun x => if x = v then 1 else 0, by simp [ite_pow]⟩
  have hcont : Continuous E := by unfold E action; fun_prop
  obtain ⟨f, hf, hmin⟩ := sphere_compact.exists_isMinOn hne hcont.continuousOn
  refine ⟨f, hf, ?_⟩
  intro g
  rw [neg_neg]
  by_cases hg : g = 0
  · simp [hg]
  let R := ∑ x, (g x)^2
  have hR : 0 < R := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hg
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_ne_zero hx⟩
  let c := (√R)⁻¹
  have hc : c^2 = R⁻¹ := by rw [show c = (√R)⁻¹ from rfl, inv_pow, sq_sqrt hR.le]
  have hg' : ∑ x, (c * g x)^2 = 1 := by
    simp only [mul_pow, ← mul_sum, hc]
    exact inv_mul_cancel₀ hR.ne'
  have ha (x : V) : action G (fun y => c * g y) x = c * action G g x := by
    rw [action, action, mul_sum]
  have he : E (fun y => c * g y) = E g / R := by
    unfold E
    rw [div_eq_mul_inv, mul_comm, ← hc, mul_sum]
    exact sum_congr rfl fun x _ => by rw [ha]; ring
  exact (le_div_iff₀ hR).mp ((hmin (show (fun x => c * g x) ∈
    {f : V → ℝ | ∑ x, (f x)^2 = 1} from hg')).trans_eq he)

private theorem attained_eigen {G : SimpleGraph V} {μ : ℝ} {f : V → ℝ}
    (h : lowerSpectrum G μ) (ht : -μ * (∑ x, (f x)^2) = ∑ x, f x * action G f x)
    (i : V) : action G f i = -μ * f i := by
  have hd : discrim μ (2 * (action G f i + μ * f i)) 0 ≤ 0 := by
    apply discrim_le_zero
    intro t
    let z (x : V) := if x = i then t else 0
    have hz (g : V → ℝ) : ∑ x, z x * g x = t * g i := by simp [z, ite_mul]
    have hzz : action G z i = 0 := by simp [action, z, nbr]
    have ha (x : V) :
        action G (fun y => z y + f y) x = action G z x + action G f x := by
      simp only [action, sum_add_distrib]
    have hn : ∑ x, (z x + f x)^2 = t^2 + 2 * (t * f i) + ∑ x, (f x)^2 := by
      simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum, hz]
      simp [z, ite_pow]
    have hq := h (fun x => z x + f x)
    rw [hn] at hq
    simp only [ha, add_mul, mul_add, sum_add_distrib] at hq
    rw [action_swap G f z, hz, hz, hzz] at hq
    linarith only [hq, ht]
  rw [discrim, mul_zero, sub_zero, sq_nonpos_iff] at hd
  linarith only [hd]

theorem least_exists {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {d : ℕ} {lam : ℝ} (hd : regular G d) (hp : 0 < d) (hl : 0 < lam)
    (hs : spectral G lam) : ∃ μ : ℝ, least G μ ∧ μ ≤ lam := by
  obtain ⟨f, hn, hmin⟩ := minimize G
  let μ := -(∑ x, f x * action G f x)
  have hf : f ≠ 0 := by intro h; simp [h] at hn
  have he : ∀ x, action G f x = -μ * f x :=
    attained_eigen hmin (by rw [hn, mul_one, neg_neg])
  have hm : least G μ := ⟨hmin, f, hf, he⟩
  refine ⟨μ, hm, ?_⟩
  have hμ := (least_range hd hp hm).1
  have hz : ∑ x, f x = 0 := by
    have h := action_swap G f (fun _ => 1)
    have hc (x : V) : action G (fun _ => 1) x = d := by simp [action, hd x]
    simp only [hc, he, one_mul, ← sum_mul, ← mul_sum] at h
    have hzero : ((d : ℝ) + μ) * (∑ x, f x) = 0 := by linarith only [h]
    exact (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have ha := hs f hz
  simp only [he, mul_pow, neg_sq, ← mul_sum, hn, mul_one] at ha
  exact le_of_sq_le_sq ha hl.le

end Ramsey
