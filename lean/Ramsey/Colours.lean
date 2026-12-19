import Ramsey.Basic

/-! Two descriptions of a forbidden four-cycle and the finite weighted count. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} (G : SimpleGraph V)

def FourFree : Prop :=
  ∀ x y : V, x ≠ y → ∀ z t : V, G.Adj x z → G.Adj y z → G.Adj x t → G.Adj y t → z = t

def arcs (S : Finset V) : ℝ := ∑ x ∈ S, ((nbr G S x).card:ℝ)

def AvoidsTwo [Fintype V] (H : SimpleGraph V) (n : ℕ) : Prop :=
  FourFree G ∧ FourFree H ∧ Disjoint G H ∧ iSets (G ⊔ H) n = 0

def family (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter fun I => G.IsIndepSet (I : Set V)

def free (I : Finset V) (x : V) : Prop := ∀ y ∈ I, ¬ G.Adj x y

def avail (U : Finset V) (x : V) (I : Finset V) : Finset V :=
  (nbr G U x).filter fun y => free G (I \ nbr G U x) y

def mass (U : Finset V) (l : ℝ) (P : Finset V → Prop) : ℝ :=
  ∑ I ∈ (family G U).filter P, l^I.card

def total (U : Finset V) (l : ℝ) : ℝ := ∑ I ∈ family G U, l^I.card

def occupied (U : Finset V) (l : ℝ) (x : V) : ℝ :=
  mass G U l fun I => x ∈ I

def unblocked (U : Finset V) (l : ℝ) (x : V) : ℝ :=
  mass G U l fun I => free G I x

def activity (l : ℝ) : ℝ := l/(1+l)

theorem mem_family {U I : Finset V} :
    I ∈ family G U ↔ I ⊆ U ∧ G.IsIndepSet (I : Set V) := by
  simp [family]

end Ramsey
