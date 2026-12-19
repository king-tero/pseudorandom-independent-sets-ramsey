import Ramsey.Tests
import Ramsey.Majority

/-! Parameters, deterministic tests, and the state of the sparse-set covering algorithm. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey

variable {V : Type} (G : SimpleGraph V)

def valence (Q : ℝ) (r : ℕ) (S W : Finset V) (x : V) : ℝ :=
  ∑ y ∈ nbr G W x, (1 - normDeg G Q S y)^r

def scores [Fintype V] (Q : ℝ) (W : Finset V) (x : V) {r l : ℕ} (s : Fin r → Fin l → V) : ℝ :=
  ∑ y ∈ nbr G W x, statistic Q (univ.filter (G.Adj y)) s

def sampleScore (Q : ℝ) (S W : Finset V) (x : V) {r l : ℕ} (s : Fin r → Fin l → S) : ℝ :=
  ∑ y ∈ nbr G W x, statistic Q (near G S y) s

def target (Q ε : ℝ) (S W : Finset V) : Finset V :=
  W.filter fun y => normDeg G Q S y ≤ ε

def cost (Q ε : ℝ) (r : ℕ) (S W : Finset V) : ℝ :=
  ∑ y ∈ W.filter (fun y => ε < normDeg G Q S y),
    normDeg G Q S y * |1 - normDeg G Q S y|^r

def keep (S W : Finset V) : Prop := 9/10 * (S.card:ℝ) ≤ (S ∩ W).card

variable [Fintype V]

def first (ε P : ℝ) {l : ℕ} (s : Fin l → V) : Finset V :=
  univ.filter fun y => (hits (univ.filter (G.Adj y)) s:ℝ) ≤ ε*P/2

def select (Q : ℝ) (O W : Finset V) (z : ℕ) {h r l : ℕ}
    (s : Fin h → Fin r → Fin l → V) : Finset V :=
  O.filter fun x => majority (fun j => scores G Q W x (s j) < z/(2*Q))

structure Initial (Q ε L a : ℝ) (r : ℕ) (S O : Finset V) : Prop where
  size : (O.card:ℝ) ≤ Fintype.card V * exp (-a)
  retain : 99/100 * (S.card:ℝ) ≤ (S ∩ O).card
  degrees : ∀ y ∈ O, normDeg G Q S y ≤ L
  weight : cost G Q ε r S O ≤ (S.card:ℝ) / 10^6

structure Bounds (Q C D T L : ℝ) (a r : ℕ) : Prop where
  variance : Variance G Q C D
  cn : ∀ F : Finset V, F.card = a → ((common G F).card:ℝ) ≤ D/T^(100*(a+1))
  q : T^20 ≤ Q
  c : 0 < C
  d : T^40 ≤ D
  big : 1000*(C+1) ≤ T
  a2 : 2 ≤ a
  r4 : 4 ≤ r
  even : Even r
  m : (Fintype.card V : ℝ) ≤ T^r
  ceiling : 2 + log (Fintype.card V) ≤ L
  lpow : L^(2*r+2) ≤ T
  order : Q*D ≤ Fintype.card V
  scale : (Fintype.card V:ℝ) / Q ≤ D^2
end Ramsey
