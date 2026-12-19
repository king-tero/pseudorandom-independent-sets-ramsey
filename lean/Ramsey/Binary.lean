import Ramsey.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The alternating form on the direct sum of two binary coordinate spaces. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Binary

abbrev Vec (r : ℕ) := Fin r → ZMod 2
abbrev Space (r : ℕ) := Vec r × Vec r
abbrev Point (r : ℕ) := {x : Space r // x ≠ 0}

variable {r : ℕ}

def form (x y : Space r) : ZMod 2 :=
  ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)

theorem form_self (x : Space r) : form x x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [mul_comm (x.2 i), ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem form_comm (x y : Space r) : form x y = form y x := by
  exact sum_congr rfl fun i _ => by ring

def graph (r : ℕ) : SimpleGraph (Point r) where
  Adj x y := form x.val y.val = 1
  symm := ⟨fun x y h => (form_comm y.val x.val).trans h⟩
  loopless := ⟨fun x h => zero_ne_one ((form_self x.val).symm.trans h)⟩

theorem order (r : ℕ) : Fintype.card (Point r) = 2^(2*r)-1 := by
  simp [Point, Space, Vec, Fintype.card_subtype_compl, ZMod.card, two_mul, pow_add]

end Ramsey.Binary

