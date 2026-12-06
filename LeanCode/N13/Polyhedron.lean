module

public import N13.Statement

/-!
# The Thomson problem for 13 points: the polyhedron of the minimizer (statements)

This file contains statements and nothing else. They describe the convex hull of a configuration `x` of thirteen
points of `ℝ³`.

**Faces** (`IsFace`). A set `S` of labels is a *face* of `x` if there is a plane `⟨u, p⟩ = c` with `u ≠ 0` such that
all points of `x` lie in the half-space `⟨u, p⟩ ≤ c` and the points of `x` in the plane are exactly those with a label
in `S`, and if `S` is not empty. The faces of `x` in this sense are the vertex sets of the proper faces of the convex
hull of `x`: the intersections of the convex hull with its supporting planes.

**The polyhedron** (`Polyhedron`). The faces of `x` are the thirteen single points, the 33 pairs of `polyEdges` and
the 22 triples of `polyTriangles`, and no other sets. So the convex hull of `x` is a polyhedron whose vertices are
the thirteen points, with 33 edges and 22 faces, all of which are triangles.

**The inner products** (`EdgeAngles`). The inner products of the two points of an edge lie in `[0.305, 0.612]`, and
those of the other pairs of points are at most `-0.104`. For points of the unit sphere these are angular distances
between `52°` and `73°` for the edges and of more than `95°` for the other pairs.

The pairs of `polyEdges` are the pairs of `edges` (`N13/Statement.lean`), the pattern of the candidate.

The theorems `N13.Analytic.polyhedron_of_close` and `N13.Analytic.edgeAngles_of_close` of
`N13/Analytic/Polyhedron.lean` prove both statements for every configuration whose coordinates differ from those of
the candidate `Xdec` by at most `10⁻¹⁰`, hence for the minimizer of `N13.Thomson13`.
-/

@[expose] public section

namespace N13

open Finset

/-- The 33 edges of the polyhedron: pairs `i < j` of labels. -/
def polyEdges : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (1, 11), (2, 7), (2, 8), (2, 10), (2, 12), (3, 4), (3, 5),
   (3, 6), (3, 9), (3, 11), (4, 5), (4, 6), (4, 10), (4, 12), (5, 7), (5, 9), (5, 10), (6, 8), (6, 11), (6, 12),
   (7, 9), (7, 10), (8, 11), (8, 12), (9, 11), (10, 12)]

/-- The 22 triangular faces of the polyhedron: triples `i < j < k` of labels. -/
def polyTriangles : List (Fin 13 × Fin 13 × Fin 13) :=
  [(0, 1, 7), (0, 1, 8), (0, 2, 7), (0, 2, 8), (1, 7, 9), (1, 8, 11), (1, 9, 11), (2, 7, 10), (2, 8, 12), (2, 10, 12),
   (3, 4, 5), (3, 4, 6), (3, 5, 9), (3, 6, 11), (3, 9, 11), (4, 5, 10), (4, 6, 12), (4, 10, 12), (5, 7, 9), (5, 7, 10),
   (6, 8, 11), (6, 8, 12)]

/-- The points of `x` with a label in `S` form a face of the convex hull of `x`: a plane `⟨u, p⟩ = c` has all points
of `x` on one side, and it contains the points with a label in `S` and no other point of `x`. -/
def IsFace (x : Fin 13 → Fin 3 → ℝ) (S : Set (Fin 13)) : Prop :=
  S.Nonempty ∧ ∃ (u : Fin 3 → ℝ) (c : ℝ), u ≠ 0 ∧ ∀ i, ∑ k, u k * x i k ≤ c ∧ (∑ k, u k * x i k = c ↔ i ∈ S)

/-- **The polyhedron**: the faces of `x` are its thirteen points, the 33 pairs of `polyEdges` and the 22 triples of
`polyTriangles`. -/
def Polyhedron (x : Fin 13 → Fin 3 → ℝ) : Prop :=
  ∀ S : Set (Fin 13), IsFace x S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ polyEdges ∧ S = {i, j}) ∨ (∃ i j k, (i, j, k) ∈ polyTriangles ∧ S = {i, j, k})

/-- **The inner products of the pairs of points**: at least `0.305` and at most `0.612` for the two points of an
edge, at most `-0.104` for every other pair. -/
def EdgeAngles (x : Fin 13 → Fin 3 → ℝ) : Prop :=
  ∀ i j : Fin 13, i < j →
    ((i, j) ∈ polyEdges → (305 : ℝ) / 1000 ≤ ∑ k, x i k * x j k ∧ ∑ k, x i k * x j k ≤ 612 / 1000)
      ∧ ((i, j) ∉ polyEdges → ∑ k, x i k * x j k ≤ -(104 / 1000))

end N13
