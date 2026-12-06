# LeanCode

The Lean code of the verification: the statement, the checkers with their soundness theorems, and
the analytic part of the proof. The certificates on which the checkers run are the Lean modules of
[Certificates](../Certificates). The folder is the source directory of five Lake libraries; the
module `N13.Analytic.Main` is the file `N13/Analytic/Main.lean`. It contains 124 files with 29,570
lines.

| Path | Contents |
| --- | --- |
| [N13/Thomson.lean](N13/Thomson.lean) | The theorem in coordinates, as the proposition `N13.Thomson13`. It uses Mathlib and the definitions of the next file only. |
| [N13/Statement.lean](N13/Statement.lean) | The energy, the table of the candidate, and the theorem about the cell of the pattern of the candidate, as the proposition `N13.CellThomson13`. It uses Mathlib only. |
| [N13/Symmetry.lean](N13/Symmetry.lean) | The two theorems with one more property of the minimizer, as the propositions `N13.Thomson13Sym` and `N13.CellThomson13Sym`: the reflections `x ↦ -x` and `y ↦ -y` map the minimizer to itself, with explicit relabellings of its points. |
| [N13/Polyhedron.lean](N13/Polyhedron.lean) | The statements on the convex hull of a configuration: `N13.Polyhedron` says that its faces are the thirteen points, 33 edges and 22 triangles of two lists, and `N13.EdgeAngles` bounds the inner products of the pairs of points. |
| [N13/Analytic](N13/Analytic) | The analytic part: existence and criticality of a minimizer of the cell, the alignment, rigidity, the lower bound near the reference configuration, uniqueness, and the assembly `N13.cellThomson13_of`. The file [Global.lean](N13/Analytic/Global.lean) states the route `N13.Route` and proves `N13.thomson13_of`: the route and the theorem of the cell give the theorem for 13 points. The file [Symmetry.lean](N13/Analytic/Symmetry.lean) proves the two mirror symmetries of the minimizer from its uniqueness (`N13.cellThomson13Sym_of`, `N13.thomson13Sym_of`), and the file [Group.lean](N13/Analytic/Group.lean) proves that the minimizer has no further symmetry (`N13.Analytic.sym_exact`). The file [Polyhedron.lean](N13/Analytic/Polyhedron.lean) proves the two statements of `N13/Polyhedron.lean` for every configuration within `10⁻¹⁰` of the candidate (`N13.Analytic.polyhedron_of_close`, `N13.Analytic.edgeAngles_of_close`); it uses the table of the candidate and no certificate. |
| [N13/Local](N13/Local) | The local constants, statement (G7): the checks for the kernel and the theorem `N13.Local.g7_of` that derives the statement from them. |
| [N13/Enum](N13/Enum) | The enumeration of contact graphs for 13 points: certificates of the degrees 6, 8 and 10, patterns with the threshold `1/10` and their exclusion, the table of the enumeration whose rows are trees, and the bound by linear programming for the inner products. |
| [N13/Cell](N13/Cell) | Cells of inner products for 13 points: the cell of the pattern of the candidate, the check that a configuration lies in a cell, containments of cells under a relabelling of the points, and the theorems of a certificate for distinct unit vectors. |
| [N11/ParallelResearch1/Circ](N11/ParallelResearch1/Circ) | The typed three-point bound on the two-sphere with the kernels of the circle, patterns and exclusions, the enumeration, cells and covers, the upper bound of the energy, the bound by linear programming. These files do not depend on the number of points; they are shared with the verification for 11 points. Files named `…Kernel.lean` are the checkers that the Lean kernel evaluates; the other files prove their soundness. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to thirteen points: packed arithmetic, positive definiteness, the sign of a polynomial on an interval, the three-point bound and its typed form. |
| [N14](N14) | Three files of checks that the local constants share with a verification for 14 points. |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers. It is an elaborator that Lake compiles to native code; it only produces `Nat` literals, and the kernel checks every statement about them. |

The proof of the theorem in coordinates is `N13.T17A.thomson13` in
[Certificates/Theorem/T17A.lean](../Certificates/Theorem/T17A.lean): it applies `N13.thomson13_of` to the
route `N13R.route` and to the theorem of the cell `N13T.cellThomson13`, which are theorems of the
certificates. In the same way `N13.T17S.thomson13Sym` in
[Certificates/Theorem/T17S.lean](../Certificates/Theorem/T17S.lean) proves the theorem with the two mirror
symmetries, the proposition `N13.Thomson13Sym`.
[Showcase_WithProofs.lean](../Showcase_WithProofs.lean) passes from it to points of the Euclidean space
and to linear isometries. It obtains the symmetry group with `N13.Analytic.sym_exact_E` and the
polyhedron with `N13.Analytic.polyhedron_of_close`.

A checker is a function with values in `Bool` that computes with natural numbers. A certificate is accepted
by a theorem `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating the
checker; the soundness theorem of the checker turns this into a mathematical statement. No file uses
`native_decide`, `sorry` or an additional axiom.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `T17` | The theorem for 13 points. |
| `T6`, route G, `N11/Analytic`, `N11/Local` | The theorem for 11 points, its proof by contact graphs, and the files of its analytic part and of its local constants, from which those for 13 points were made. They are published in the repository [Thomson-11-Points](https://github.com/lukasliehr/Thomson-11-Points). |
| `T7` | The theorem for 14 points, published in the repository [Thomson-14-Points](https://github.com/lukasliehr/Thomson-14-Points). |
| `G7`, rows A1 to A12 | The statement on the local constants and the statements of the analytic part; see [AnalyticArguments](../AnalyticArguments). |
| `E2`, `E3`, `E11`, `E14` | Kinds of checkers of the library, for example `E2` for positive semidefiniteness. |
| generated modules, `N13R`, `N13T`, `N13L`, `T17A`, … | The modules of [Certificates](../Certificates). |
| `certgen/…`, `N13/enum/ref13.py`, `N13/local/port.py` and other programs | The programs that computed the certificates and wrote the modules of [Certificates](../Certificates). They are not part of this repository, and nothing in the verification depends on them. |
| the source | In the files of `CAP/Wsos`: the form in which a certificate of the typed three-point bound states its domain and its claims; the files define it in Lean (`CAP.Wsos.InSource`). In the files of `N14`: the paper on 14 points of the repository [Thomson-14-Points](https://github.com/lukasliehr/Thomson-14-Points). |
