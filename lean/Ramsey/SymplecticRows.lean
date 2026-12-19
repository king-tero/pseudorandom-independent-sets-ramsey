import Ramsey.Symplectic

/-! Degrees and common neighbourhoods by translation of affine fibres. -/

open Finset
open scoped Classical
namespace Ramsey.Symplectic

variable {K : Type} [Field K] {h : ℕ}

private theorem form_comm (x y : Space K h) : form x y = form y x := add_comm _ _

private theorem form_add (x y z : Space K h) : form x (y+z) = form x y + form x z := by
  simp only [form, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul,
    sum_add_distrib]
  ring

private theorem form_sub (x y z : Space K h) : form x (y-z) = form x y - form x z := by
  rw [eq_sub_iff_add_eq, ← form_add, sub_add_cancel]

private theorem form_smul (x y : Space K h) (a : K) : form x (a • y) = a * form x y := by
  simp only [form, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_add, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

private theorem dual_point (x : Space K h) (hx : x ≠ 0) : ∃ z, form x z = 1 := by
  have hne : ∃ z, form x z ≠ 0 := by
    by_contra! hh
    apply hx
    ext i
    · simpa [form, dot, Pi.single_apply, mul_ite] using hh (0, Pi.single i 1)
    · simpa [form, dot, Pi.single_apply, ite_mul] using hh (Pi.single i 1, 0)
  obtain ⟨z, hz⟩ := hne
  exact ⟨(form x z)⁻¹ • z, by rw [form_smul, inv_mul_cancel₀ hz]⟩

private theorem pair_onto (x y : Point K h) (hne : ¬ aligned x y) :
    Function.Surjective (fun z => (form x.val z, form y.val z)) := by
  obtain ⟨u, hu⟩ := dual_point _ x.property
  have hn : y.val - form y.val u • x.val ≠ 0 :=
    sub_ne_zero.mpr fun e => hne ⟨_, e⟩
  obtain ⟨v, hv⟩ := dual_point _ hn
  let w := v - form x.val v • u
  have hx : form x.val w = 0 := by
    unfold w
    rw [form_sub, form_smul, hu, mul_one, sub_self]
  have hy : form y.val w = 1 := by
    rw [form_comm _ v, form_sub, form_smul, form_comm v y.val, form_comm v x.val] at hv
    unfold w
    rw [form_sub, form_smul, mul_comm]
    exact hv
  rintro ⟨a, b⟩
  refine ⟨a • u + (b - a * form y.val u) • w, ?_⟩
  simp only [form_add, form_smul, hu, hx, hy]
  apply Prod.ext <;> dsimp <;> ring

variable [Fintype K]

theorem fibre_count {Y : Type} [AddCommGroup Y] [Fintype Y]
    (S : Finset (Point K h)) (g : Space K h → Y) (c : Y)
    (hadd : ∀ x y, g (x + y) = g x + g y) (hsur : Function.Surjective g)
    (hc : g 0 ≠ c) (hs : ∀ z : Point K h, z ∈ S ↔ g z.val = c)
    {d : ℕ} (hd : d ≤ 2*h) (hY : Fintype.card Y = (Fintype.card K)^d) :
    S.card = (Fintype.card K)^(2*h-d) := by
  have hf (b : Y) : (univ.filter fun z => g z = b).card = S.card := by
    obtain ⟨u, hu⟩ := hsur (b-c)
    symm
    refine card_bij (fun z _ => z.val + u) ?_ ?_ ?_
    · intro z hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hadd, (hs z).mp hz, hu, add_comm, sub_add_cancel]
    · intro z _ w _ he
      exact Subtype.ext (add_right_cancel he)
    · intro z hz
      have he : g (z-u) = c := by
        suffices g (z-u) + g u = c + g u from add_right_cancel this
        rw [← hadd, sub_add_cancel, (mem_filter.mp hz).2, hu, add_comm c, sub_add_cancel]
      have hn : z-u ≠ 0 := fun e => hc (e ▸ he)
      exact ⟨⟨z-u, hn⟩, (hs _).mpr he, sub_add_cancel _ _⟩
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y))
  calc
    _ = ∑ _b : Y, S.card := by rw [sum_const, card_univ, smul_eq_mul]
    _ = ∑ b : Y, (univ.filter fun z => g z = b).card :=
      sum_congr rfl fun b _ => (hf b).symm
    _ = (univ : Finset (Space K h)).card :=
      (card_eq_sum_card_fiberwise (f := g) (fun _ _ => mem_univ _)).symm
    _ = (Fintype.card K)^(2*h) := by simp [Space, Vec, two_mul, pow_add]
    _ = _ := by rw [hY, ← pow_add, Nat.add_sub_of_le hd]

theorem rows {K : Type} [Field K] [CharP K 2] [Fintype K] {h : ℕ} (hh : 1 ≤ h) :
    regular (graph K h) ((Fintype.card K)^(2*h-1)) ∧
    ∀ x y : Point K h, x ≠ y →
      (nbr (graph K h) univ x ∩ nbr (graph K h) univ y).card =
        if aligned x y then 0 else (Fintype.card K)^(2*h-2) := by
  constructor
  · intro x
    refine fibre_count _ (form x.val) 1 (form_add x.val) ?_ (by simp [form, dot])
      (fun z => by rw [nbr, mem_filter, and_iff_right (mem_univ _)]; rfl)
      (by omega) (pow_one _).symm
    obtain ⟨u, hu⟩ := dual_point _ x.property
    exact fun b => ⟨b • u, by rw [form_smul, hu, mul_one]⟩
  intro x y hxy
  by_cases hal : aligned x y
  · rw [ite_eq_left hal, card_eq_zero]
    obtain ⟨a, ha⟩ := hal
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨hx, hy⟩ := mem_inter.mp hz
    have hx' : form x.val z.val = 1 := (mem_filter.mp hx).2
    have hy' : form y.val z.val = 1 := (mem_filter.mp hy).2
    rw [ha, form_comm, form_smul, form_comm, hx', mul_one] at hy'
    rw [hy', one_smul] at ha
    exact hxy (Subtype.ext ha.symm)
  rw [ite_eq_right hal]
  refine fibre_count _ (fun z => (form x.val z, form y.val z)) (1, 1)
    (fun u v => by simp only [form_add]; rfl) (pair_onto x y hal)
    (by simp [form, dot]) ?_ (by omega) (by rw [Fintype.card_prod, pow_two])
  intro z
  simp only [mem_inter, nbr, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  rfl

end Ramsey.Symplectic
