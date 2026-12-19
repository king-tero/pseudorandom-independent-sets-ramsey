import Ramsey.Binary

/-! Symplectic graphs over finite fields of characteristic two. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

namespace Symplectic

abbrev Vec (K : Type) (h : ℕ) := Fin h → K
abbrev Space (K : Type) (h : ℕ) := Vec K h × Vec K h
abbrev Point (K : Type) [Field K] (h : ℕ) := {x : Space K h // x ≠ 0}

variable {K : Type} [Field K] {h : ℕ}

def dot (x y : Vec K h) : K := ∑ i, x i * y i

def form (x y : Space K h) : K := dot x.1 y.2 + dot y.1 x.2

def graph (K : Type) [Field K] [CharP K 2] (h : ℕ) : SimpleGraph (Point K h) where
  Adj x y := form x.val y.val = 1
  symm := ⟨fun _ _ h => (add_comm _ _).trans h⟩
  loopless := ⟨by
    intro x he
    unfold form at he
    rw [← two_mul, show (2:K) = 0 from by exact_mod_cast CharP.cast_eq_zero K 2, zero_mul] at he
    exact zero_ne_one he⟩

def aligned (x y : Point K h) : Prop := ∃ a : K, y.val = a • x.val

theorem order (K : Type) [Field K] [Fintype K] (h : ℕ) :
    Fintype.card (Point K h) = (Fintype.card K)^(2*h)-1 := by
  simp [Point, Space, Vec, Fintype.card_subtype_compl, two_mul, pow_add]

end Symplectic
end Ramsey

