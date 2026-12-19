import Ramsey.BlockSpectrum
import Ramsey.SymplecticRows

import Ramsey.SymplecticDual
import Ramsey.ThinLimits
import Ramsey.ThinGain
import Mathlib.FieldTheory.Finite.GaloisField

/-! A single sparse sequence works for every positive size constant. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Finset Real
open scoped Topology
namespace Ramsey
namespace Symplectic
open scoped Classical

theorem spectrum {K : Type} [Field K] [CharP K 2] [Fintype K] {h : ℕ} (hh : 1 ≤ h) :
    spectral (graph K h) (Real.sqrt ((Fintype.card K)^(2*h-1) : ℕ)) := by
  have he : Equivalence (aligned (K := K) (h := h)) := by
    constructor
    · exact fun x => ⟨1, (one_smul K x.val).symm⟩
    · rintro x y ⟨a, ha⟩
      have hne : a ≠ 0 := by
        rintro rfl
        exact y.property (ha.trans (zero_smul _ _))
      exact ⟨a⁻¹, by rw [ha, inv_smul_smul₀ hne]⟩
    · rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨b*a, by rw [hb, ha, mul_smul]⟩
  obtain ⟨hd, hp⟩ := rows (K := K) hh
  exact block_spectrum aligned he hd hp

theorem compare (K : Type) [Field K] [Fintype K] [CharP K 2] {b : ℕ}
    (hk : Fintype.card K = 2^b) (h m : ℕ) :
    iSets (Binary.graph (b*h)) m ≤ iSets (graph K h) m := by
  obtain ⟨e,he⟩ := dual K hk h
  refine card_le_card_of_injOn (fun t => t.map e.symm.toEmbedding) ?_
    (Finset.map_injective _).injOn
  intro T ht
  obtain ⟨_,hc,hi⟩ := (mem_independent _).mp ht
  refine (mem_independent _).mpr ⟨subset_univ _, (card_map _).trans hc, ?_⟩
  intro x hx y hy hn ha
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  apply hi hu hv (fun h => hn (congrArg e.symm h))
  simpa using he _ _ ha

end Symplectic
namespace Thin
open scoped Classical

local instance elements (b : ℕ) : Fintype (GaloisField 2 b) := Fintype.ofFinite _

abbrev V (b : ℕ) := Symplectic.Point (GaloisField 2 b) (h b)

def graph (b : ℕ) : SimpleGraph (V b) := Symplectic.graph (GaloisField 2 b) (h b)

private theorem field_order {b : ℕ} (hb : 1 ≤ b) :
    Fintype.card (GaloisField 2 b) = 2^b := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by omega)]

theorem data : ∀ᶠ b in atTop, Fintype.card (V b) = M b ∧ regular (graph b) (d b) ∧
    spectral (graph b) (lam b) ∧ (lam b)^2 = (d b:ℝ) ∧ log (M b)^2 < lam b := by
  filter_upwards [limits.2.2, eventually_ge_atTop 1] with b hl hb
  have hh : 1 ≤ h b := Nat.one_le_iff_ne_zero.mpr (by unfold h q; positivity)
  have hk := field_order hb
  have he : d b = (Fintype.card (GaloisField 2 b))^(2*h b-1) := by
    rw [hk, ← pow_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
    unfold d r
    rw [show b * (2*h b) = 2*(b*h b) by ring]
  refine ⟨?_, ?_, ?_, Real.sq_sqrt (by positivity), hl⟩
  · unfold V M Binary.M r
    rw [Symplectic.order, hk, ← pow_mul, show b*(2*h b) = 2*(b*h b) by ring]
  · rw [he]
    exact (Symplectic.rows hh).1
  · unfold lam
    rw [he]
    exact Symplectic.spectrum hh

theorem divergence {C : ℝ} (hc : 0 < C) :
    Tendsto (fun b => (iSets (graph b) (sample C b) : ℝ)^((sample C b : ℝ)⁻¹) /
      (lam b / log (M b))) atTop atTop := by
  refine tendsto_atTop.mpr fun K => ?_
  let A := max K 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [large hc hA, eventually_ge_atTop 1,
    limits.1.eventually (eventually_ge_atTop 2)] with b hx hb hM
  have hp : 1 < (M b:ℝ) := by exact_mod_cast hM
  have hl := Real.log_pos hp
  have hm0 : 0 < (M b:ℝ) := by linarith
  have hm : 0 < sample C b := Nat.ceil_pos.mpr (by positivity)
  have hd : 0 < lam b := by unfold lam d; positivity
  have hu : iSets (Binary.graph (r b)) (sample C b) ≤ iSets (graph b) (sample C b) :=
    Symplectic.compare _ (field_order hb) _ _
  refine (le_max_left K 1).trans ?_
  rw [le_div_iff₀ (div_pos hd hl), ← mul_div_assoc]
  have hy := Real.rpow_le_rpow (by positivity) (hx.le.trans (Nat.cast_le.mpr hu))
    (by positivity : 0 ≤ (sample C b : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hm.ne'] at hy

end Thin
end Ramsey

