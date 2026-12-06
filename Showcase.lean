import Mathlib

/-!
# The Thomson problem for 13 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 13`: a minimizer exists, it is unique up to orthogonal
transformations and relabelling of the points, its symmetry group is `C₂ᵥ`, its convex hull is a
polyhedron with 33 edges and 22 triangular faces, and its coordinates are given up to `10⁻¹⁰`.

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

/-! ## The symmetry group -/

/-- The reflection of `ℝ³` in the plane `x = 0`. -/
def mirrorX (p : Point) : Point := !₂[-p 0, p 1, p 2]

/-- The reflection of `ℝ³` in the plane `y = 0`. -/
def mirrorY (p : Point) : Point := !₂[p 0, -p 1, p 2]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of `Z`
onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 12}` of the points of `Z`, and `f '' S` is
the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 13 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `C₂ᵥ` with the mirror planes `x = 0` and `y = 0`: the
reflections in these two planes are symmetries of `Z`, and every orthogonal transformation that is a
symmetry of `Z` is one of four maps, namely the identity, one of the two reflections, or their
composition, which is the rotation by `π` about the `z`-axis. Here `⇑U` is the orthogonal
transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupC2v (Z : Fin 13 → Point) : Prop :=
  IsSymmetry mirrorX Z ∧ IsSymmetry mirrorY Z ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z →
      ⇑U = id ∨ ⇑U = mirrorX ∨ ⇑U = mirrorY ∨ ⇑U = mirrorX ∘ mirrorY

/-! ## The polyhedron -/

/-- The 33 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (1, 11), (2, 7), (2, 8), (2, 10),
   (2, 12), (3, 4), (3, 5), (3, 6), (3, 9), (3, 11), (4, 5), (4, 6), (4, 10), (4, 12), (5, 7),
   (5, 9), (5, 10), (6, 8), (6, 11), (6, 12), (7, 9), (7, 10), (8, 11), (8, 12), (9, 11), (10, 12)]

/-- The 22 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 13 × Fin 13 × Fin 13) :=
  [(0, 1, 7), (0, 1, 8), (0, 2, 7), (0, 2, 8), (1, 7, 9), (1, 8, 11), (1, 9, 11), (2, 7, 10),
   (2, 8, 12), (2, 10, 12), (3, 4, 5), (3, 4, 6), (3, 5, 9), (3, 6, 11), (3, 9, 11), (4, 5, 10),
   (4, 6, 12), (4, 10, 12), (5, 7, 9), (5, 7, 10), (6, 8, 11), (6, 8, 12)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 13 → Point) (S : Set (Fin 13)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 13 vertices `Z 0, …, Z 12`, the 33 edges of the
list `edges` and the 22 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 13 → Point) : Prop :=
  ∀ S : Set (Fin 13), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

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
* The symmetry group of `X` is `C₂ᵥ`: the reflections in the planes `x = 0` and `y = 0` map the set
  of the points of `X` onto itself, and the only orthogonal transformations with this property are
  the identity, these two reflections and their composition.
* The convex hull of `X` is a polyhedron with 13 vertices, 33 edges and 22 triangular faces: a
  plane that has all points of `X` on one side and contains a point of `X` contains exactly one
  point of `X`, or the two points of one of the 33 edges, or the three points of one of the 22
  triangles, and each of these sets occurs.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹⁰`.
  Here `i` runs through the labels `0, …, 12` of the points and `k` through the coordinates
  `0, 1, 2`.
* The minimal energy `E(X)` lies in the interval `(58.853230512, 58.853230612]`.

Every minimizer arises from `X` by an orthogonal transformation and a relabelling of the points, so
that its symmetry group arises from that of `X` by the same orthogonal transformation. -/
theorem thomson_13_points :
    ∃ X : Fin 13 → Point,
      IsUniqueMinimizer X ∧
      HasSymmetryGroupC2v X ∧
      IsPolyhedron X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 10) ∧
      58.853230512 < E X ∧ E X ≤ 58.853230612 := by
  sorry

end Thomson13
