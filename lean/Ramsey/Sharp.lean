import Ramsey.DenseSharp
import Ramsey.Sufficiency
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Prime.Pow

/-! The sharp threshold at limiting densities 1 − 1/s, including every prime power s. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

open Filter
open scoped Topology


theorem prime_power_sharp {s : ℕ} (hs : IsPrimePow s) :
    let p₀ : ℝ := 1 - 1/(s:ℝ)
    Tendsto (Dense.M s) atTop atTop ∧
    Tendsto (fun r => (Dense.d s r:ℝ) / Dense.M s r) atTop (𝓝 p₀) ∧
    (∀ c : ℝ, p₀/(8*log s) < c → ∃ δ : ℝ, 0 < δ ∧ SufficesAt c (fun x => |x-p₀| < δ)) ∧
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = s ∧
      (∀ᶠ r in atTop, Fintype.card (Symplectic.Point K r) = Dense.M s r ∧
        regular (Dense.graph K r) (Dense.d s r) ∧
        spectral (Dense.graph K r) (Dense.lam s r) ∧
        log (Dense.M s r)^2 < Dense.lam s r) ∧
      ∀ c : ℝ, 0 < c → c ≤ p₀/(8*log s) →
        Tendsto (fun r => (iSets (Dense.graph K r) (Dense.sample c s r):ℝ)^
          ((Dense.sample c s r:ℝ)⁻¹) / (Dense.lam s r / log (Dense.M s r))) atTop atTop := by
  intro p₀
  have hs1 := hs.one_lt
  have hs' : (1:ℝ) < s := by exact_mod_cast hs1
  have hp : 0 < p₀ := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs')
  have hp' : p₀ < 1 := sub_lt_self _ (by positivity)
  have he : transitionConstant p₀ = p₀/(8*log s) := by
    unfold transitionConstant p₀
    rw [sub_sub_cancel, one_div, log_inv, neg_neg]
  refine ⟨Dense.unbounded_order hs1, Dense.density hs1, ?_, ?_⟩
  · intro c h
    exact density_upper hp hp' (he.trans_lt h)
  obtain ⟨p,k,hp,hn,hk⟩ := (isPrimePow_nat_iff s).mp hs
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let : Fintype K := Fintype.ofFinite _
  have hcard : Fintype.card K = s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hn.ne', hk]
  exact ⟨K, inferInstance, inferInstance, hcard, Dense.data K hcard hs1,
    fun _ hc h => Dense.divergence K hcard hs1 hc h⟩

end Ramsey

