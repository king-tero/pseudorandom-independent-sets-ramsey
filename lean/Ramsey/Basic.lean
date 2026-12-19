import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simple graphs and independent subsets. The spectral conditions use real functions. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Ramsey

variable {V : Type} (G : SimpleGraph V)

def nbr (S : Finset V) (x : V) : Finset V := S.filter (G.Adj x)

def independent (S : Finset V) (m : ℕ) : Finset (Finset V) :=
  (S.powersetCard m).filter fun T => G.IsIndepSet (T : Set V)

def count (S : Finset V) (m : ℕ) : ℕ := (independent G S m).card

theorem mem_independent {T S : Finset V} {m : ℕ} :
    T ∈ independent G S m ↔ T ⊆ S ∧ T.card = m ∧ G.IsIndepSet (T : Set V) := by
  simp only [independent, mem_filter, mem_powersetCard, and_assoc]

variable [Fintype V]

def iSets (m : ℕ) : ℕ := count G univ m

def regular (d : ℕ) : Prop := ∀ x, (nbr G univ x).card = d

def action (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ nbr G univ x, f y

def lowerSpectrum (μ : ℝ) : Prop :=
  ∀ f : V → ℝ, -μ * (∑ x, (f x)^2) ≤ ∑ x, f x * action G f x

def least (μ : ℝ) : Prop :=
  lowerSpectrum G μ ∧ ∃ f : V → ℝ, f ≠ 0 ∧ ∀ x, action G f x = -μ * f x

def spectral (lam : ℝ) : Prop :=
  ∀ f : V → ℝ, (∑ x, f x) = 0 → (∑ x, (action G f x)^2) ≤ lam^2 * ∑ x, (f x)^2

end Ramsey

