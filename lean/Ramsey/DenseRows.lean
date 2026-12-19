import Ramsey.Universal
import Ramsey.SymplecticRows

/-! Neighbourhood sizes for the nonorthogonality graph in arbitrary characteristic. -/

open Finset
open scoped Classical
namespace Ramsey.Dense
open Symplectic

variable {K : Type} [Field K] {r : ℕ}

private theorem orth_flip (x y : Space K r) : orth x y = -orth y x := (neg_sub _ _).symm

private theorem orth_add (x y z : Space K r) :
    orth x (y+z) = orth x y + orth x z := by
  simp only [orth, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul,
    sum_add_distrib]
  ring

private theorem orth_sub (x y z : Space K r) :
    orth x (y-z) = orth x y - orth x z := by
  rw [eq_sub_iff_add_eq, ← orth_add, sub_add_cancel]

private theorem orth_smul (x y : Space K r) (a : K) :
    orth x (a • y) = a * orth x y := by
  simp only [orth, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_sub, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

private theorem dual_point (x : Space K r) (hx : x ≠ 0) : ∃ z, orth x z = 1 := by
  have hne : ∃ z, orth x z ≠ 0 := by
    by_contra! hh
    apply hx
    ext i
    · simpa [orth, dot, Pi.single_apply, mul_ite] using hh (0, Pi.single i 1)
    · simpa [orth, dot, Pi.single_apply, ite_mul] using hh (Pi.single i 1, 0)
  obtain ⟨z, hz⟩ := hne
  exact ⟨(orth x z)⁻¹ • z, by rw [orth_smul, inv_mul_cancel₀ hz]⟩

private theorem pair_onto (x y : Point K r) (hne : ¬ aligned x y) :
    Function.Surjective (fun z => (orth x.val z, orth y.val z)) := by
  obtain ⟨u, hu⟩ := dual_point _ x.property
  have hn : y.val - orth y.val u • x.val ≠ 0 :=
    sub_ne_zero.mpr fun e => hne ⟨_, e⟩
  obtain ⟨v, hv⟩ := dual_point _ hn
  let w := v - orth x.val v • u
  have hx : orth x.val w = 0 := by
    unfold w
    rw [orth_sub, orth_smul, hu, mul_one, sub_self]
  have hy : orth y.val w = 1 := by
    unfold w
    rw [← hv, orth_flip (_ - _) v, orth_sub, orth_sub, orth_smul, orth_smul,
      orth_flip v y.val, orth_flip v x.val]
    ring
  rintro ⟨a, b⟩
  refine ⟨a • u + (b - a * orth y.val u) • w, ?_⟩
  simp only [orth_add, orth_smul, hu, hx, hy]
  apply Prod.ext <;> dsimp <;> ring

private theorem fibres [Fintype K] {Y : Type} [AddCommGroup Y] [Fintype Y]
    (S : Finset (Point K r)) (g : Space K r → Y) (T : Finset Y)
    (hadd : ∀ x y, g (x + y) = g x + g y) (hsur : Function.Surjective g)
    (h0 : g 0 ∉ T) (hs : ∀ z : Point K r, z ∈ S ↔ g z.val ∈ T)
    {k : ℕ} (hk : k ≤ 2*r) (hY : Fintype.card Y = (Fintype.card K)^k) :
    S.card = T.card * (Fintype.card K)^(2*r-k) := by
  have hm : Set.MapsTo (fun z : Point K r => g z.val) S T := fun z hz => (hs z).mp hz
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _c ∈ T, (Fintype.card K)^(2*r-k) := by
      refine sum_congr rfl fun c hc => fibre_count _ g c hadd hsur
        (fun he => h0 (he.symm ▸ hc)) ?_ hk hY
      intro z
      rw [mem_filter]
      exact ⟨And.right, fun he => ⟨(hs z).mpr (he.symm ▸ hc), he⟩⟩
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem rows {K : Type} [Field K] [Fintype K] {r : ℕ} (hr : 1 ≤ r) :
    regular (graph K r) (d (Fintype.card K) r) ∧
    ∀ x y : Point K r, (nbr (graph K r) univ x ∩ nbr (graph K r) univ y).card =
      if aligned x y then d (Fintype.card K) r
      else (Fintype.card K-1)^2*(Fintype.card K)^(2*r-2) := by
  let T := univ.erase (0 : K)
  have hT : T.card = Fintype.card K - 1 := by simp [T]
  have hreg : regular (graph K r) (d (Fintype.card K) r) := by
    intro x
    unfold d
    rw [← hT]
    refine fibres _ (orth x.val) T (orth_add x.val) ?_ (by simp [T, orth, dot]) ?_
      (by omega) (pow_one _).symm
    · obtain ⟨u, hu⟩ := dual_point _ x.property
      exact fun b => ⟨b • u, by rw [orth_smul, hu, mul_one]⟩
    · intro z
      simp only [nbr, mem_filter, mem_univ, true_and, T, mem_erase, and_true]
      rfl
  refine ⟨hreg, ?_⟩
  intro x y
  by_cases hal : aligned x y
  · rw [ite_eq_left hal, ← hreg x]
    apply congrArg Finset.card
    apply inter_eq_left.mpr
    obtain ⟨a, ha⟩ := hal
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact y.property (ha.trans (zero_smul _ _))
    intro z hz
    have hxz : orth x.val z.val ≠ 0 := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change orth y.val z.val ≠ 0
    rw [ha, orth_flip, orth_smul, orth_flip z.val x.val]
    exact neg_ne_zero.mpr (mul_ne_zero ha0 (neg_ne_zero.mpr hxz))
  rw [ite_eq_right hal, ← hT, pow_two, ← card_product]
  refine fibres _ (fun z => (orth x.val z, orth y.val z)) (T ×ˢ T)
    (fun u v => by simp only [orth_add]; rfl) (pair_onto x y hal)
    (by simp [orth, dot, T]) ?_ (by omega) (by rw [Fintype.card_prod, pow_two])
  intro z
  simp only [mem_inter, nbr, mem_filter, mem_univ, true_and, mem_product, T, mem_erase, and_true]
  rfl

end Ramsey.Dense
