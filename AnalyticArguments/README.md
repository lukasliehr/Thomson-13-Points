# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the analytic arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two halves. Both rest on certificates, and the first one also on analytic arguments.

* Section 2 states the two halves: a theorem about the cell $K$ of the configurations that have the
  pattern of inner products of the minimizer, and the route, which says that every configuration of
  low energy lies in $K$ after a relabelling of its points. It derives the main theorem from them.
* Sections 3 and 4 state the seven statements (G1) to (G7) of the computational part, the proof of
  the route, and the two theorems that collect what the theorem about the cell needs. Each
  statement is established by the certificates of [Certificates](../Certificates).
* Section 5 contains the analytic arguments for the theorem about the cell: a minimizer of the cell
  exists and is a critical point; a configuration is aligned with a reference configuration by an
  orthogonal transformation; the inner products of a configuration determine its distance from the
  reference configuration; the energy grows quadratically near the reference configuration; the
  minimizer is unique. The Lean files are those of
  [LeanCode/N13/Analytic](../LeanCode/N13/Analytic).
* Section 6 lists the parts of the proof in Lean.
