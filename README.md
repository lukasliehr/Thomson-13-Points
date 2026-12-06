# The Thomson problem for 13 points

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=13$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
its symmetry group is $C_{2v}$, that its convex hull is a polyhedron with 33 edges and 22
triangular faces, and where it lies: its coordinates are given up to $10^{-10}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$C_{2v}$, which consists of four orthogonal transformations: the identity, the reflections in two
perpendicular planes, and the rotation by $\pi$ about the line in which the planes meet. These
four map the minimizer onto itself, and no other orthogonal transformation does. One point of the
minimizer lies on the axis of the rotation, eight points lie in the two planes, four in each, and
the other four are the corners of a rectangle. The second part is the polyhedron: the points are
the vertices of a convex polyhedron with 33 edges and 22 faces, all of which are triangles, and
the theorem lists the edges and the faces. The vertex on the axis has four neighbours, ten
vertices have five and two have six. The Lean code proves one more statement, which is not part
of the main theorem: the edges join the pairs of points whose inner product lies between $0.305$
and $0.612$, an angular distance of 52° to 73°, and every other pair has an inner product of at
most $-0.104$ and is more than 95° apart.

![The minimizer for 13 points on the unit sphere, rotating about its axis of symmetry.](Visualization/thomson-13-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_1,\ldots,y_{13})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{1\le i\lt j\le 13}\frac{1}{\lVert y_i-y_j\rVert}.
```

Let $X_0=(x^0_1,\ldots,x^0_{13})$ be the following thirteen points of $\mathbb{R}^3$: row $i$ of the
table contains the three coordinates $(x^0_{i,1},x^0_{i,2},x^0_{i,3})$ of the point $x^0_i$.

```math
X_0=\left(\begin{array}{rrr}
0 & 0 & 1\\
0 & -0.791404137640406 & 0.611293293702495\\
0 & 0.791404137640406 & 0.611293293702495\\
0 & -0.505243430298976 & -0.862976868832371\\
0 & 0.505243430298976 & -0.862976868832371\\
-0.838675765549953 & 0 & -0.544631031322307\\
0.838675765549953 & 0 & -0.544631031322307\\
-0.865675724589267 & 0 & 0.500605173621734\\
0.865675724589267 & 0 & 0.500605173621734\\
-0.580142644525496 & -0.807802891283757 & -0.104350375354223\\
-0.580142644525496 & 0.807802891283757 & -0.104350375354223\\
0.580142644525496 & -0.807802891283757 & -0.104350375354223\\
0.580142644525496 & 0.807802891283757 & -0.104350375354223
\end{array}\right)
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_1,\ldots,x_{13})$ of 13 distinct points on $S^2$
such that the following holds:

1. Every configuration $Y$ of 13 distinct points on $S^2$ satisfies $E(Y)\ge E(X)$, with equality
   if and only if $Y$ arises from $X$ by an orthogonal transformation and a relabelling of the
   points.
2. The symmetry group of $X$ is $C_{2v}$: the reflections $(a,b,c)\mapsto(-a,b,c)$ and
   $(a,b,c)\mapsto(a,-b,c)$ of $\mathbb{R}^3$ map the set
   $\lbrace x_1,\ldots,x_{13}\rbrace$ onto itself, and the only orthogonal transformations of
   $\mathbb{R}^3$ with this property are the identity, these two reflections and their
   composition, the rotation $(a,b,c)\mapsto(-a,-b,c)$.
3. The convex hull of $X$ is a polyhedron with 13 vertices, 33 edges and 22 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 22 triples $(i,j,k)$ below, and
   its edges are the 33 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
4. If $x_{i,k}$ denotes the $k$-th coordinate of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\le 10^{-10}$ for all $i=1,\ldots,13$ and $k=1,2,3$.
5. The minimal energy satisfies $58.853230512\lt E(X)\le 58.853230612$.

The 22 triples of the faces are

```math
\begin{gathered}
(1,2,8),\ (1,2,9),\ (1,3,8),\ (1,3,9),\ (2,8,10),\ (2,9,12),\\
(2,10,12),\ (3,8,11),\ (3,9,13),\ (3,11,13),\ (4,5,6),\ (4,5,7),\\
(4,6,10),\ (4,7,12),\ (4,10,12),\ (5,6,11),\ (5,7,13),\ (5,11,13),\\
(6,8,10),\ (6,8,11),\ (7,9,12),\ (7,9,13).
\end{gathered}
```

By the first property every minimizer arises from $X$ by an orthogonal transformation $U$ and a
relabelling. So its symmetry group consists of the four transformations $USU^{-1}$, where $S$ runs
through the symmetry group of $X$, and its convex hull is a polyhedron with the same edges and
faces after the relabelling.

`thomson_13_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_13_points :
    ∃ X : Fin 13 → Point,
      IsUniqueMinimizer X ∧
      HasSymmetryGroupC2v X ∧
      IsPolyhedron X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 10) ∧
      58.853230512 < E X ∧ E X ≤ 58.853230612
```

The second and the third property are the following definitions of the same file. In the first
one `mirrorX` and `mirrorY` are the two reflections, and `IsSymmetry f Z` says that `f` maps the set
of the points of `Z` onto itself. In the others `edges` and `triangles` are the lists of the 33
pairs and of the 22 triples, and `inner ℝ u p` is the inner product. Lean numbers the points from
0 to 12.

```lean
def HasSymmetryGroupC2v (Z : Fin 13 → Point) : Prop :=
  IsSymmetry mirrorX Z ∧ IsSymmetry mirrorY Z ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z →
      ⇑U = id ∨ ⇑U = mirrorX ∨ ⇑U = mirrorY ∨ ⇑U = mirrorX ∘ mirrorY

def IsFace (Z : Fin 13 → Point) (S : Set (Fin 13)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 13 → Point) : Prop :=
  ∀ S : Set (Fin 13), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_13_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N13/Thomson.lean](LeanCode/N13/Thomson.lean) and
  [LeanCode/N13/Symmetry.lean](LeanCode/N13/Symmetry.lean): the theorem in the coordinates of the
  proof, `N13.Thomson13`, and the same theorem with the two mirror symmetries of the minimizer,
  `N13.Thomson13Sym`.
- [Certificates/Route/N13R.lean](Certificates/Route/N13R.lean) and
  [Certificates/G7_LocalConstants/N13L_G7.lean](Certificates/G7_LocalConstants/N13L_G7.lean): the
  statements that the proof takes from its certificates, `N13R.route` and `N13L.g7`. The first
  says that every configuration of low energy has, after a relabelling, the pattern of inner
  products of the minimizer.
- [Certificates/Theorem/N13T.lean](Certificates/Theorem/N13T.lean): the theorem for the
  configurations with this pattern, `N13T.cellThomson13 : N13.CellThomson13`.
- [Certificates/Theorem/T17A.lean](Certificates/Theorem/T17A.lean) and
  [Certificates/Theorem/T17S.lean](Certificates/Theorem/T17S.lean): the theorems
  `N13.T17A.thomson13 : N13.Thomson13` and `N13.T17S.thomson13Sym : N13.Thomson13Sym`.
- [LeanCode/N13/Analytic/Main.lean](LeanCode/N13/Analytic/Main.lean) and
  [LeanCode/N13/Analytic/Global.lean](LeanCode/N13/Analytic/Global.lean): the analytic part,
  `N13.cellThomson13_of` and `N13.thomson13_of`.
- [LeanCode/N13/Analytic/Symmetry.lean](LeanCode/N13/Analytic/Symmetry.lean) and
  [LeanCode/N13/Analytic/Group.lean](LeanCode/N13/Analytic/Group.lean): the symmetry group. The
  two reflections map the minimizer to itself because the minimizer is unique
  (`N13.cellThomson13Sym_of`, `N13.thomson13Sym_of`), and no further orthogonal transformation
  does (`N13.Analytic.sym_exact`).
- [LeanCode/N13/Polyhedron.lean](LeanCode/N13/Polyhedron.lean) and
  [LeanCode/N13/Analytic/Polyhedron.lean](LeanCode/N13/Analytic/Polyhedron.lean): the polyhedron.
  `N13.Analytic.polyhedron_of_close` proves the statement on the faces for every configuration
  whose coordinates differ from those of the table by at most $10^{-10}$, and
  `N13.Analytic.edgeAngles_of_close` proves the bounds for the inner products. Both rest on facts
  about the table that the kernel decides in integers, and on no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates: 3,101 Lean modules with exact data, the kernel checks and the statements that follow from them. The 2,955 modules with data are stored compressed. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the statements that Lean takes from the certificates, and the analytic arguments. |
| [LeanCode](LeanCode) | The Lean code of the verification: statement, checkers, soundness theorems, analytic part. |
| [Visualization](Visualization) | The animation above, an SVG file of 106 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile the library,
the certificates and both showcase files, run

```sh
python3 Certificates/unpack.py
lake exe cache get
export GLIBC_TUNABLES=glibc.malloc.hugetlb=1:glibc.malloc.top_pad=67108864:glibc.malloc.mmap_threshold=33554432
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` unpacks the
compressed modules of the certificates and compares all modules with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3 only.
`GLIBC_TUNABLES` configures the memory allocator; the figures of this section were measured with
this setting. `LEAN_NUM_THREADS` is the number of modules compiled at a time. The memory decides
how many these can be: 276 modules, the certificates of the degree 10 and the certificates of the
degree 8 for all thirteen points, need between 10 and 16 GB each, every other module of the
certificates needs at most 7 GB, and the last module, `Showcase_WithProofs`, needs 10 GB. A
complete build on Linux compiles 3,227 modules of this repository on top of Mathlib in 22 hours
of CPU time, which were 2.3 hours with 2 to 30 modules at a time on a server that ran other jobs.
The unpacked modules need 14.7 GB of disk space and the `.lake` directory about 17 GB.
