import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The two theorems: statements

This file has definitions only. It was committed before the proofs. All logarithms are natural.
-/

open Filter

namespace ErdosHajnal

/-! ## Directed graphs and tournaments -/

/-- A directed graph without loops. Two points may be joined by an arc in each direction. -/
structure DiGraph (V : Type*) where
  Arc : V → V → Prop
  irrefl : ∀ x, ¬ Arc x x

namespace DiGraph

variable {V W : Type*}

/-- An oriented graph: no two points are joined by arcs in both directions. -/
def IsOriented (D : DiGraph V) : Prop :=
  ∀ x y, D.Arc x y → ¬ D.Arc y x

/-- A tournament: every two points are joined by exactly one arc. -/
def IsTournament (H : DiGraph W) : Prop :=
  H.IsOriented ∧ ∀ x y, x ≠ y → H.Arc x y ∨ H.Arc y x

/-- The arcs form a transitive relation. -/
def IsTransitive (H : DiGraph W) : Prop :=
  ∀ x y z, H.Arc x y → H.Arc y z → H.Arc x z

/-- `D` contains `H`: some injective map takes every arc of `H` to an arc of `D`. -/
def Contains (D : DiGraph V) (H : DiGraph W) : Prop :=
  ∃ φ : W ↪ V, ∀ x y, H.Arc x y → D.Arc (φ x) (φ y)

/-- `A` induces no directed cycle: no point of `A` can be reached from itself along arcs
inside `A`. -/
def IsAcyclicOn (D : DiGraph V) (A : Finset V) : Prop :=
  ∀ x, ¬ Relation.TransGen (fun u v => u ∈ A ∧ v ∈ A ∧ D.Arc u v) x x

end DiGraph

/-- **The directed theorem.** There is a constant `C` such that for every finite tournament `H` that is not
transitive there is `c > 0` with the following two properties for all large `N`.
Every directed graph on `N` points that does not contain `H` has an acyclic set of at least
`exp (c √(log N))` points. Some oriented graph on `N` points does not contain `H`, and all its acyclic
sets have at most `exp (C √(log N log log N))` points. -/
def DirectedTheorem : Prop :=
  ∃ C : ℝ, ∀ (W : Type) [Finite W] (H : DiGraph W), H.IsTournament → ¬ H.IsTransitive →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (∀ D : DiGraph (Fin N), ¬ D.Contains H →
        ∃ A, D.IsAcyclicOn A ∧ Real.exp (c * √(Real.log N)) ≤ A.card) ∧
      ∃ D : DiGraph (Fin N), D.IsOriented ∧ ¬ D.Contains H ∧
        ∀ A, D.IsAcyclicOn A → A.card ≤ Real.exp (C * √(Real.log N * Real.log (Real.log N)))

/-! ## Edge colourings -/

/-- A colouring of the pairs of points with `k` colours. The values `colour x x` mean nothing. -/
structure EdgeColouring (k : ℕ) (V : Type*) where
  colour : V → V → Fin k
  symm : ∀ x y, colour x y = colour y x

namespace EdgeColouring

variable {k : ℕ} {V W : Type*}

/-- `G` contains `H`: some injective map preserves the colour of every pair. -/
def Contains (G : EdgeColouring k V) (H : EdgeColouring k W) : Prop :=
  ∃ φ : W ↪ V, ∀ x y, x ≠ y → G.colour (φ x) (φ y) = H.colour x y

/-- Some colour does not occur on the pairs in `A`. -/
def MissesColour (G : EdgeColouring k V) (A : Finset V) : Prop :=
  ∃ i, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.colour x y ≠ i

/-- Three points whose pairs have three different colours. -/
def HasRainbowTriangle (H : EdgeColouring k W) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ H.colour x y ≠ H.colour y z ∧ H.colour y z ≠ H.colour x z ∧
    H.colour x y ≠ H.colour x z

/-- Four points on which two colours `i` and `j` each form a path: `w x y z` has colour `i` and
`y w z x` has colour `j`. -/
def HasDoublePath (H : EdgeColouring k W) : Prop :=
  ∃ w x y z i j, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ i ≠ j ∧
    H.colour w x = i ∧ H.colour x y = i ∧ H.colour y z = i ∧
    H.colour y w = j ∧ H.colour w z = j ∧ H.colour z x = j

end EdgeColouring

/-- **The multicolour theorem.** Let `H` be a colouring with `k` colours of the pairs of a finite set.
Suppose that `k ≥ 4` and `H` has a rainbow triangle, or that `k ≥ 3` and `H` has a double path. Then
for some `c > 0` the following holds for all large `N`, where `C` depends only on `k`.
Every colouring of `N` points that does not contain `H` has a set of at least `exp (c √(log N))` points
that misses a colour. In some colouring of `N` points that does not contain `H`, all sets that miss a
colour have at most `exp (C √(log N log log N))` points. -/
def MulticolourTheorem : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ (W : Type) [Finite W] (H : EdgeColouring k W),
    (4 ≤ k ∧ H.HasRainbowTriangle) ∨ (3 ≤ k ∧ H.HasDoublePath) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (∀ G : EdgeColouring k (Fin N), ¬ G.Contains H →
        ∃ A, G.MissesColour A ∧ Real.exp (c * √(Real.log N)) ≤ A.card) ∧
      ∃ G : EdgeColouring k (Fin N), ¬ G.Contains H ∧
        ∀ A, G.MissesColour A → A.card ≤ Real.exp (C * √(Real.log N * Real.log (Real.log N)))

end ErdosHajnal
