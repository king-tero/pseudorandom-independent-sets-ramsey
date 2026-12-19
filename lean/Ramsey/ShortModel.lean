import Ramsey.Setup

/-! Counting ordered extensions and the moving lower bound in the short-sample estimate. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type}

def ordered (G : SimpleGraph V) (U : Finset V) (k : ℕ) : ℝ :=
  (k.factorial:ℝ) * count G U k

def residual (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  U.erase v \ nbr G U v

def extensions (G : SimpleGraph V) (U I : Finset V) : Finset V :=
  U.filter (fun v => v ∉ I ∧ ∀ x ∈ I, ¬G.Adj v x)

def shortFloor (M Q : ℝ) (n k : ℕ) : ℝ :=
  M * exp (((k:ℝ)-n)/(2*Q))

def shortCost (Q : ℝ) (k : ℕ) : ℝ :=
  exp (-((k:ℝ)*(k-1))/(8*Q))

def shortPotential (M Q : ℝ) (n k : ℕ) (u : ℝ) : ℝ :=
  (max u (shortFloor M Q n k))^k * shortCost Q k

end Ramsey

