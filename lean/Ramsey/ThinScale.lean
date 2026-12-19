import Ramsey.Scale

/-! Sizes in the characteristic-two sequence with density tending to zero. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

namespace Thin

def q (b : ℕ) : ℕ := 2^b
def h (b : ℕ) : ℕ := (q b)^2
def r (b : ℕ) : ℕ := b * h b
def M (b : ℕ) : ℕ := Binary.M (r b)
def d (b : ℕ) : ℕ := 2^(2*r b - b)
def lam (b : ℕ) : ℝ := √(d b)
def sample (C : ℝ) (b : ℕ) : ℕ := sizeAt C (M b) (d b)

end Thin
end Ramsey

