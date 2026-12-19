import Ramsey.Binary

/-! First coordinates that determine every linear functional. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Ramsey.Binary

variable {r : ℕ}

def Spans (S : Finset (Vec r)) : Prop :=
  ∀ u : Vec r, (∀ x ∈ S, ∑ i, u i * x i = 0) → u = 0

def spanning (r m : ℕ) : Finset (Finset (Vec r)) :=
  ((univ.erase (0 : Vec r)).powersetCard m).filter Spans

end Ramsey.Binary

