import Ramsey.Universal

/-! Independent sets obtained by lifting spanning sets along symmetric matrices. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey.Dense
open Symplectic

private theorem choose_scale {s x y : ℕ} (hs : 0 < s) (h : s*x ≤ y) (m : ℕ) :
    s^m * x.choose m ≤ y.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    rw [mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, pow_succ]
    calc
      _ = (s^m * x.choose m) * (s * (x-m)) := by ring
      _ ≤ y.choose m * (y-m) := by
        apply Nat.mul_le_mul ih
        rw [Nat.mul_sub]
        have := Nat.le_mul_of_pos_left m hs
        omega

private abbrev NZ (K : Type) [Field K] (r : ℕ) := {x : Vec K r // x ≠ 0}

variable {K : Type} [Field K] {r m : ℕ}

private def Spans (S : Finset (NZ K r)) : Prop :=
  ∀ u : Vec K r, (∀ x ∈ S, dot u x.val = 0) → u = 0

private def spanning (K : Type) [Field K] [Fintype K] (r m : ℕ) : Finset (Finset (NZ K r)) :=
  (univ.powersetCard m).filter Spans

private def zeros [Fintype K] (u : NZ K r) : Finset (NZ K r) :=
  univ.filter fun x => dot u.val x.val = 0

private theorem zeros_small [Fintype K] (u : NZ K r) :
    Fintype.card K * (zeros u).card ≤ (univ : Finset (NZ K r)).card := by
  obtain ⟨j, hj⟩ : ∃ j, u.val j ≠ 0 := by
    by_contra! h
    exact u.property (funext h)
  let e (a : K) : Vec K r := fun i => if j = i then a else 0
  have eval (a : K) (x : NZ K r) (hx : x ∈ zeros u) :
      dot u.val (x.val + e a) = u.val j * a := by
    have hz := (mem_filter.mp hx).2
    unfold dot at hz ⊢
    simp [Pi.add_apply, mul_add, sum_add_distrib, hz, e, mul_ite]
  have hinj : ((univ : Finset K) ×ˢ zeros u).card ≤ (univ.erase (0 : Vec K r)).card := by
    refine card_le_card_of_injOn (fun p => p.2.val + e p.1) ?_ ?_
    · rintro ⟨a,x⟩ hx
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro h
      have hz := eval a x (mem_product.mp hx).2
      change x.val + e a = 0 at h
      rw [h, show dot u.val 0 = 0 by simp [dot]] at hz
      have ha := (mul_eq_zero.mp hz.symm).resolve_left hj
      have he : e a = 0 := by ext i; simp [e, ha]
      exact x.property (by rwa [he, add_zero] at h)
    · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy h
      change x.val + e a = y.val + e b at h
      have hd := congrArg (dot u.val) h
      rw [eval a x (mem_product.mp hx).2, eval b y (mem_product.mp hy).2] at hd
      have hab := mul_left_cancel₀ hj hd
      subst b
      exact Prod.ext rfl (Subtype.ext (add_right_cancel h))
  simpa [NZ, Fintype.card_subtype_compl] using hinj

private theorem spanning_bound (K : Type) [Field K] [Fintype K] (r m : ℕ) (hr : 1 ≤ r) :
    (1 - (Fintype.card K:ℝ)^r / (Fintype.card K:ℝ)^m) *
      (((Fintype.card K)^r-1:ℕ).choose m:ℝ) ≤ ((spanning K r m).card:ℝ) := by
  let V := (univ : Finset (NZ K r))
  let bad := (V.powersetCard m).filter fun S => ¬ Spans S
  have hV : V.card = (Fintype.card K)^r-1 := by
    simp [V, NZ, Vec, Fintype.card_subtype_compl]
  have hlt : V.card < (Fintype.card K)^r := by
    rw [hV]
    exact Nat.sub_lt (Nat.one_lt_pow (Nat.ne_of_gt hr) Fintype.one_lt_card).le one_pos
  have hsub : bad ⊆ V.biUnion fun u => (zeros u).powersetCard m := by
    intro S hS
    obtain ⟨hmem, hn⟩ := mem_filter.mp hS
    by_contra hh
    apply hn
    intro u hu
    by_contra hne
    apply hh
    refine mem_biUnion.mpr ⟨⟨u,hne⟩, mem_univ _, mem_powersetCard.mpr
      ⟨?_, (mem_powersetCard.mp hmem).2⟩⟩
    exact fun x hx => mem_filter.mpr ⟨mem_univ _, hu x hx⟩
  have hb : (Fintype.card K)^m * bad.card ≤ (Fintype.card K)^r * V.card.choose m := by
    calc
      _ ≤ (Fintype.card K)^m * ∑ u ∈ V, ((zeros u).powersetCard m).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ ∑ _u ∈ V, V.card.choose m := by
        rw [mul_sum]
        refine sum_le_sum fun u _ => ?_
        rw [card_powersetCard]
        exact choose_scale Fintype.card_pos (zeros_small u) m
      _ = V.card * V.card.choose m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hlt.le
  have htot : (spanning K r m).card + bad.card = V.card.choose m := by
    rw [← card_powersetCard]
    exact card_filter_add_card_filter_not _
  have ht : ((spanning K r m).card:ℝ) + bad.card = (V.card.choose m:ℝ) := by
    exact_mod_cast htot
  have hl : (bad.card:ℝ) ≤ (Fintype.card K:ℝ)^r * (V.card.choose m:ℝ) / (Fintype.card K:ℝ)^m := by
    have hs : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast hb
  rw [← hV, sub_mul, one_mul, div_mul_eq_mul_div]
  linarith only [hl, ht]

private abbrev Mat (K : Type) (r : ℕ) := Sym2 (Fin r) → K

private def mv (A : Mat K r) (x : Vec K r) : Vec K r :=
  fun i => ∑ j, A s(i, j) * x j

private theorem isotropic (A : Mat K r) (x y : Vec K r) :
    orth (x, mv A x) (y, mv A y) = 0 := by
  apply sub_eq_zero.mpr
  simp only [dot, mv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Sym2.eq_swap (a := j) (b := i)]
  ring

private def lift (A : Mat K r) : NZ K r ↪ Point K r where
  toFun x := ⟨(x.val, mv A x.val), fun e => x.property (congrArg Prod.fst e)⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun p : Point K r => p.val.1) h)

private theorem project {A B : Mat K r} {S T : Finset (NZ K r)}
    (e : S.map (lift A) = T.map (lift B)) {x : NZ K r} (hx : x ∈ S) :
    x ∈ T ∧ mv A x.val = mv B x.val := by
  have hp : lift A x ∈ T.map (lift B) := e ▸ mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,hy,h⟩ := mem_map.mp hp
  have hyx : y = x := Subtype.ext (congrArg (fun p : Point K r => p.val.1) h)
  subst y
  exact ⟨hy, congrArg (fun p : Point K r => p.val.2) h.symm⟩

private theorem recover {A B : Mat K r} {S T : Finset (NZ K r)}
    (hS : Spans S) (e : S.map (lift A) = T.map (lift B)) : A = B := by
  funext p
  refine Sym2.inductionOn p fun i j => ?_
  have row := hS (fun k => A s(i,k) - B s(i,k)) (by
    intro x hx
    simp only [dot, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (project e hx).2 i))
  exact sub_eq_zero.mp (congrFun row j)

private theorem independent_lower (K : Type) [Field K] [Fintype K] (r m : ℕ) :
    (Fintype.card K)^(r*(r+1)/2) * (spanning K r m).card ≤ iSets (graph K r) m := by
  have hcard : (univ : Finset (Mat K r)).card = (Fintype.card K)^(r*(r+1)/2) := by
    rw [card_univ, Fintype.card_fun, Sym2.card, Fintype.card_fin,
      Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (r+1)]
  rw [← hcard, ← card_product]
  unfold iSets count
  refine card_le_card_of_injOn (fun p => p.2.map (lift p.1)) ?_ ?_
  · rintro ⟨A,S⟩ h
    have hS : S ∈ spanning K r m := (mem_product.mp h).2
    refine (mem_independent (graph K r)).mpr ⟨subset_univ _, ?_, ?_⟩
    · exact (card_map _).trans (mem_powersetCard.mp (mem_filter.mp hS).1).2
    · rw [SimpleGraph.isIndepSet_iff]
      intro p hp q hq _ hadj
      obtain ⟨x,_,rfl⟩ := mem_map.mp hp
      obtain ⟨y,_,rfl⟩ := mem_map.mp hq
      exact hadj (isotropic A x.val y.val)
  · rintro ⟨A,S⟩ h ⟨B,T⟩ _ e
    have hS : S ∈ spanning K r m := (mem_product.mp h).2
    change S.map (lift A) = T.map (lift B) at e
    exact Prod.ext (recover (mem_filter.mp hS).2 e) (Subset.antisymm
      (fun _ hx => (project e hx).1) (fun _ hx => (project e.symm hx).1))

theorem many (K : Type) [Field K] [Fintype K] (r m : ℕ) (hr : 1 ≤ r) :
    (1 - (Fintype.card K:ℝ)^r / (Fintype.card K:ℝ)^m) * (Fintype.card K:ℝ)^(r*(r+1)/2) *
      (((Fintype.card K)^r-1:ℕ).choose m:ℝ) ≤ (iSets (graph K r) m:ℝ) := by
  rw [mul_comm (1 - _), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (spanning_bound K r m hr) (by positivity)).trans ?_
  exact_mod_cast independent_lower K r m

end Ramsey.Dense
