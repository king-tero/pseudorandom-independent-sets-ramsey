import Ramsey.Basic

/-! Assumptions and deterministic objects for the counting argument. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical

namespace Ramsey

variable {V : Type} (G : SimpleGraph V)

def Sparse (Q τ : ℝ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ((nbr G S x).card : ℝ) ≤ τ * S.card / Q

def Avoid (F S : Finset V) : Prop :=
  ∀ x ∈ F, ∀ y ∈ S, ¬ G.Adj x y

def margin (R : ℝ) (u : ℕ) : ℝ := max 0 (log (R / u))

def Covers (Q τ R K : ℝ) (u : ℕ) (W : Finset (Finset V)) : Prop :=
  (W.card : ℝ) ≤ exp (K * (Q * log Q) * (margin R u + 1)) ∧
  (∀ w ∈ W, (w.card : ℝ) ≤ R * exp (K * (margin R u + 1))) ∧
  ∀ S : Finset V, S.card = u → Sparse G Q τ S →
    ∃ w ∈ W, (9:ℝ)/10 * u ≤ ((S ∩ w).card : ℝ)

variable [Fintype V]

def Variance (Q C D : ℝ) : Prop :=
  ∀ U : Finset V, (∑ y, (((nbr G U y).card:ℝ) - (U.card:ℝ)/Q)^2) ≤ C * D^2 * U.card

def light (Q : ℝ) (U : Finset V) : Finset V :=
  univ.filter fun y => ((nbr G U y).card:ℝ) < (U.card:ℝ)/(2*Q)

def untouched {l : ℕ} (w : Fin l → V) : Finset V :=
  univ.filter fun x => ∀ j, ¬ G.Adj x (w j)

end Ramsey

