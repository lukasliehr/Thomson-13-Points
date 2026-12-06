# Certificates

The computational part of the proof consists of seven statements, (G1) to (G7); they are stated in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), Sections 3 and 4.
Each of them is established by certificates: exact data on which the Lean kernel evaluates a checker.
The checkers and the theorems that derive a mathematical statement from an accepted check are in
[LeanCode](../LeanCode). This folder holds the data: 3,101 Lean modules.

| Folder | Statement | Modules | Main theorems |
| --- | --- | ---: | --- |
| [G1_UpperBound](G1_UpperBound) | (G1): an explicit rational configuration lies in the cell $K$ of the pattern of the minimizer and has energy at most $\tilde E = 58.853230612$ | 2 | `N13U.in_cell`, `N13U.energy_le` |
| [G2_LinearProgramming](G2_LinearProgramming) | (G2): a configuration with energy at most $\tilde E$ has all inner products below $773/1000$ | 2 | `N13LP.top` |
| [G3_Exclusions](G3_Exclusions) | (G3): 2,504 patterns on 7, 8, 9 and 13 vertices do not occur in a configuration with energy at most $\tilde E$ (folders `X07`, `X08`, `X09`, `X13`) | 2,605 | `N13G.<certificate>.excl` |
| [G4_Enumeration](G4_Enumeration) | (G4): the points of such a configuration have one of nine patterns on thirteen vertices | 221 | `N13E.enum` |
| [G5_Cells](G5_Cells) | (G5): a configuration with energy at most $\tilde E$ in one of two extended cells, which contain the cells of the nine patterns, lies in $K$; a configuration of $K$ outside a box around the minimizer has energy above $\tilde E$ | 222 | `N13CX.inA`, `N13CX.inB`, `N13C.cellC` |
| [G6_InnerBox](G6_InnerBox) | (G6): inside the box the energy minus a quadratic penalty exceeds $\tilde E - 10^{-7}$ | 2 | `N13G.C13_inner_d100_D6_c00300_v1.conf` |
| [G7_LocalConstants](G7_LocalConstants) | (G7): bounds for a polynomial below the energy at a reference configuration | 43 | `N13L.g7`, `N13L.link_0` |
| [Route](Route) | (G2) to (G5) as one theorem: every configuration of thirteen distinct points of the sphere with energy at most $\tilde E$ lies in $K$ with some numbering | 1 | `N13R.route` |
| [Theorem](Theorem) | the theorem about the cell $K$, the theorem in coordinates, and both with the two mirror symmetries of the minimizer | 3 | `N13T.cellThomson13`, `N13.T17A.thomson13`, `N13.T17S.thomson13Sym` |

The folder `G5_Cells` has six parts: `Shell` and `Outer` (the certificates of the cell $K$ around the
box), `ExtendedA`, `ExtendedB` and `ExtendedDeg8` (the certificates of the two extended cells, of the
degrees 6 and 8), and `Covers` (the tables of the cells and the theorems that assemble the certificates).

## Data modules and statement modules

A **data module** contains natural numbers in hexadecimal notation (`hex% "…"`), a few definitions that
arrange them, and theorems of the form `check data = true := by decide +kernel`: the Lean kernel evaluates
the checker on the data. There are 2,955 data modules with 14.7 GB of source. They are stored compressed, as
`<name>.lean.xz` (4.8 GB in total).

A **statement module** applies the soundness theorems of the library to the checks of data modules and
obtains statements about configurations of points. The statement modules of a theorem end with a test
that it depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only
(`#guard_msgs in #print axioms …`). The 146 statement modules are stored as they are; they are the files
to read. Start with [Route/N13R.lean](Route/N13R.lean), [Theorem/N13T.lean](Theorem/N13T.lean),
[Theorem/T17A.lean](Theorem/T17A.lean) and [Theorem/T17S.lean](Theorem/T17S.lean).

Every Lean file below this folder is a module of the Lake library `Certificates`; the module
`Certificates.G3_Exclusions.X07.SX13_L07_0000` is the file `G3_Exclusions/X07/SX13_L07_0000.lean`. The
modules were written by programs, and the header of a module names its program; the one module without
such a line is [Theorem/T17S.lean](Theorem/T17S.lean). The programs are not part of this repository, and
nothing in the verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes `<name>.lean` next to every `<name>.lean.xz` (14.7 GB) and then compares all 3,101 modules with
[MANIFEST.sha256](MANIFEST.sha256), which lists the SHA-256 of every module in its unpacked form. The
program needs Python 3 only. Without Python the same is done by

```sh
find Certificates -name '*.lean.xz' -exec xz -dk {} +
```

and, on Linux, the comparison by `cd Certificates && sha256sum --quiet -c MANIFEST.sha256`.
`python3 Certificates/unpack.py --clean` removes the unpacked files again.
