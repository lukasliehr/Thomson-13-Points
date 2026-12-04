import Mathlib

/-!
# The Thomson problem for 13 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 13`: a minimizer exists, it is unique up to orthogonal
transformations and relabelling of the points, and its coordinates are given up to `10⁻¹⁰`.

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase_WithProofs.lean`.
-/

noncomputable section

namespace Thomson13

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Thirteen distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 13 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 78 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 13 → Point) : ℝ :=
  ∑ i : Fin 13, ∑ j : Fin 13 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 13)` is the type of the permutations of the
labels `0, …, 12`. -/
def Congruent (Y Z : Fin 13 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 13)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 13 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## The coordinates of the minimizer -/

/-- Thirteen points with explicit decimal coordinates, which approximate the minimizer. The
coordinates are exact rational numbers, not floating-point numbers.
Here `!₂[x, y, z]` is the Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₂]` is the
family with the entries `x₀, …, x₁₂`. -/
def X₀ : Fin 13 → Point :=
  ![!₂[ 0,                  0,                  1                ],
    !₂[ 0,                 -0.791404137640406,  0.611293293702495],
    !₂[ 0,                  0.791404137640406,  0.611293293702495],
    !₂[ 0,                 -0.505243430298976, -0.862976868832371],
    !₂[ 0,                  0.505243430298976, -0.862976868832371],
    !₂[-0.838675765549953,  0,                 -0.544631031322307],
    !₂[ 0.838675765549953,  0,                 -0.544631031322307],
    !₂[-0.865675724589267,  0,                  0.500605173621734],
    !₂[ 0.865675724589267,  0,                  0.500605173621734],
    !₂[-0.580142644525496, -0.807802891283757, -0.104350375354223],
    !₂[-0.580142644525496,  0.807802891283757, -0.104350375354223],
    !₂[ 0.580142644525496, -0.807802891283757, -0.104350375354223],
    !₂[ 0.580142644525496,  0.807802891283757, -0.104350375354223]]

/-! ## The main theorem -/

/-- **The Thomson problem for 13 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 13 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X` by an orthogonal
  transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹⁰`.
  Here `i` runs through the labels `0, …, 12` of the points and `k` through the coordinates
  `0, 1, 2`.
* The minimal energy `E(X)` lies in the interval `(58.853230512, 58.853230612]`. -/
theorem thomson_13_points :
    ∃ X : Fin 13 → Point,
      IsUniqueMinimizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 10) ∧
      58.853230512 < E X ∧ E X ≤ 58.853230612 := by
  sorry

end Thomson13
