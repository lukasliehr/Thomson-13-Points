# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the analytic arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two halves. Both rest on certificates, and the first one also on analytic arguments.

* Section 2 states the two halves: a theorem about the cell $K$ of the configurations that have the
  pattern of inner products of the minimizer, and the route, which says that every configuration of
  low energy lies in $K$ after a relabelling of its points. It derives existence, uniqueness, the
  coordinates and the energy of the main theorem from them.
* Sections 3 and 4 state the seven statements (G1) to (G7) of the computational part, the proof of
  the route, and the two theorems that collect what the theorem about the cell needs. Each
  statement is established by the certificates of [Certificates](../Certificates).
* Section 5 contains the analytic arguments for the theorem about the cell: a minimizer of the cell
  exists and is a critical point; a configuration is aligned with a reference configuration by an
  orthogonal transformation; the inner products of a configuration determine its distance from the
  reference configuration; the energy grows quadratically near the reference configuration; the
  minimizer is unique. The Lean files are those of
  [LeanCode/N13/Analytic](../LeanCode/N13/Analytic).
* Section 6 proves that the symmetry group of the minimizer is $C_{2v}$. The reference
  configuration is mapped to itself by two reflections; the mirror image of the minimizer is then a
  minimizer near the reference configuration, and by the uniqueness it is the minimizer itself. An
  argument with the coordinates shows that an orthogonal transformation that maps the points of
  the minimizer to points of the minimizer is one of four maps. The Lean files are
  [Symmetry.lean](../LeanCode/N13/Analytic/Symmetry.lean) and
  [Group.lean](../LeanCode/N13/Analytic/Group.lean) of the same folder.
* Section 7 proves that the convex hull of the minimizer is a polyhedron with 33 edges and 22
  triangular faces. The statement holds for every configuration within $10^{-10}$ of the table of
  the theorem: the signs of finitely many determinants of the table decide which planes through
  three points have all other points on one side. The Lean file is
  [Polyhedron.lean](../LeanCode/N13/Analytic/Polyhedron.lean) of the same folder.
* Section 8 lists the parts of the proof in Lean.
