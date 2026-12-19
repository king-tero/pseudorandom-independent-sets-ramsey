import Ramsey.Covariance
import Ramsey.Deviation
import Ramsey.Overlap

/-! The distribution on samples, their one-vertex marginals, and their overlaps. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

def chance {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  avg (fun s => if E s then (1:ℝ) else 0)

variable {V : Type}

def near (G : SimpleGraph V) (S : Finset V) (y : V) : Finset S :=
  univ.filter fun v : S => G.Adj y v.val

def theta (G : SimpleGraph V) (Q : ℝ) (S : Finset V) (y z : V) : ℝ :=
  Q * (nbr G (nbr G S y) z).card / S.card

def covTerm (Q t : ℝ) (r : ℕ) (u v x : ℝ) : ℝ :=
  ((1-u)*(1-v) + t*(x-u*v/Q))^r - ((1-u)*(1-v))^r

def Tail [Fintype V] (x : V → ℝ) (A u b : ℝ) : Prop :=
  ∀ w : ℝ, b ≤ w → ((univ.filter fun i => w ≤ x i).card : ℝ)*w ≤ 2*A*u

def atypical [Fintype V] (G : SimpleGraph V) (Q T : ℝ) (S : Finset V) : Finset V :=
  univ.filter fun y => 1/T < |normDeg G Q S y - 1|

end Ramsey
