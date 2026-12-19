import Ramsey.Symplectic

/-! The size prescribed in Theorem 6 and the comparison family at fixed density. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey



def testSize (c : ℝ) (M d : ℕ) : ℕ :=
  ⌈c * (M / ((d:ℝ)+1)) * log M ^ 2 / log (log M)⌉₊

def transitionConstant (p : ℝ) : ℝ := p / (8 * (-log (1-p)))

namespace Dense

open Symplectic
variable {K : Type} [Field K] {r : ℕ}

def orth (x y : Space K r) : K := dot x.1 y.2 - dot y.1 x.2

def graph (K : Type) [Field K] (r : ℕ) : SimpleGraph (Point K r) where
  Adj x y := orth x.val y.val ≠ 0
  symm := ⟨fun _ _ h h' => h (sub_eq_zero.mpr (sub_eq_zero.mp h').symm)⟩
  loopless := ⟨fun _ he => he (sub_self _)⟩

def M (s r : ℕ) := s^(2*r)-1
def d (s r : ℕ) := (s-1)*s^(2*r-1)
def p (s : ℕ) : ℝ := 1 - 1/(s:ℝ)
def sample (c : ℝ) (s r : ℕ) := testSize c (M s r) (d s r)

end Dense
end Ramsey

