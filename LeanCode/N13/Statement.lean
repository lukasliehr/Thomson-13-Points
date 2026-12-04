module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Thomson problem for 13 points in the cell of the pattern of the candidate: the statement

This file contains the statement of a theorem and nothing else. It uses the real numbers, finite sums, the square
root and the orthogonal group of Mathlib, and no file of the library `CAP`.

**The candidate.** The minimizer of the Coulomb energy of thirteen points on the unit sphere of `ℝ³` is, by all
numerical evidence, a configuration with the symmetry group `C2v`. `Xdec` is this configuration with decimal
coordinates of fifteen places. Its points lie on the unit sphere up to `10⁻¹⁵`.

**The pattern.** The 78 inner products of the candidate form two groups: 33 pairs have an inner product of at least
`0.306` (`edges`; they are the edges of a triangulation of the sphere), and 45 pairs have one of at most `-0.104`.
The *cell of the pattern* (`InCell`) consists of the configurations of thirteen points of the unit sphere whose
inner products lie in `[1/10, 773/1000]` for the 33 pairs and are at most `1/10` for the other pairs. The points
of such a configuration are distinct.

**The theorem** (`CellThomson13`). There is a configuration `X` of the cell with the following properties. Every
coordinate of `X` differs from that of `Xdec` by at most `10⁻¹⁰`. The energy of `X` lies in the interval
`(Elo, Ehi]`. Every configuration `x` of the cell satisfies `energy X ≤ energy x`, and if equality holds, then `x`
arises from `X` by an orthogonal map. Here `energy x = ∑_{i < j} 1 / |x i - x j|` is the Coulomb energy.

So the theorem states that the energy has a minimizer in the cell of the pattern of the candidate, that it is
unique up to orthogonal maps, and where it lies. **It is not the theorem for 13 points**: it says nothing about
the configurations outside this cell. The full theorem needs in addition that every minimizer has, with some
numbering of its points, this pattern (an enumeration of contact graphs), and the bound `773/1000` for the inner
products of a minimizer; this is the statement `N13.Route` of `N13/Analytic/Global.lean`. The theorem for 13 points is
`N13.Thomson13` in `N13/Thomson.lean`. The file states the theorem of the cell as a proposition. Its proof is
`N13T.cellThomson13` in `Certificates/Theorem/N13T.lean`.
-/

@[expose] public section

namespace N13

open Finset

/-- The Coulomb energy of `N` points of `ℝ³` that are given by their coordinates. -/
noncomputable def energy {N : ℕ} (x : Fin N → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / Real.sqrt (∑ k, (x i k - x j k) ^ 2)

/-- All points lie on the unit sphere. -/
def OnSphere {N : ℕ} (x : Fin N → Fin 3 → ℝ) : Prop := ∀ i, ∑ k, x i k ^ 2 = 1

/-- The 33 pairs `i < j` of the pattern of the candidate with a large inner product. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (1, 11), (2, 7), (2, 8), (2, 10), (2, 12), (3, 4), (3, 5),
   (3, 6), (3, 9), (3, 11), (4, 5), (4, 6), (4, 10), (4, 12), (5, 7), (5, 9), (5, 10), (6, 8), (6, 11), (6, 12),
   (7, 9), (7, 10), (8, 11), (8, 12), (9, 11), (10, 12)]

/-- **The cell of the pattern of the candidate**: the inner products of the 33 pairs of `edges` lie in
`[1/10, 773/1000]`, and those of the other pairs are at most `1/10`. -/
def InCell (x : Fin 13 → Fin 3 → ℝ) : Prop :=
  ∀ i j : Fin 13, i < j →
    (((i : ℕ), (j : ℕ)) ∈ edges → (1 : ℝ) / 10 ≤ ∑ k, x i k * x j k ∧ ∑ k, x i k * x j k ≤ 773 / 1000)
      ∧ (((i : ℕ), (j : ℕ)) ∉ edges → ∑ k, x i k * x j k ≤ 1 / 10)

/-- The coordinates of the candidate in units of `10⁻¹⁵`. -/
def XdecZ : Fin 13 → Fin 3 → ℤ :=
  ![![0, 0, 1000000000000000],
    ![0, -791404137640406, 611293293702495],
    ![0, 791404137640406, 611293293702495],
    ![0, -505243430298976, -862976868832371],
    ![0, 505243430298976, -862976868832371],
    ![-838675765549953, 0, -544631031322307],
    ![838675765549953, 0, -544631031322307],
    ![-865675724589267, 0, 500605173621734],
    ![865675724589267, 0, 500605173621734],
    ![-580142644525496, -807802891283757, -104350375354223],
    ![-580142644525496, 807802891283757, -104350375354223],
    ![580142644525496, -807802891283757, -104350375354223],
    ![580142644525496, 807802891283757, -104350375354223]]

/-- **The candidate**, with decimal coordinates of fifteen places. -/
noncomputable def Xdec (i : Fin 13) (k : Fin 3) : ℝ := (XdecZ i k : ℝ) / 10 ^ 15

/-- The lower end of the interval of the least energy of the cell. -/
noncomputable def Elo : ℝ := 58853230512 / 10 ^ 9

/-- The upper end of the interval of the least energy of the cell. -/
noncomputable def Ehi : ℝ := 58853230612 / 10 ^ 9

/-- **The Thomson problem for 13 points in the cell of the pattern of the candidate**, as a proposition: the
Coulomb energy has a minimizer in the cell within `10⁻¹⁰` of the candidate, its energy lies in the interval
`(Elo, Ehi]`, and it is the only minimizer of the cell up to orthogonal maps. -/
def CellThomson13 : Prop :=
  ∃ X : Fin 13 → Fin 3 → ℝ,
    OnSphere X ∧ InCell X ∧ (∀ i k, |X i k - Xdec i k| ≤ 1 / 10 ^ 10) ∧ Elo < energy X ∧ energy X ≤ Ehi ∧
      ∀ x : Fin 13 → Fin 3 → ℝ, OnSphere x → InCell x →
        energy X ≤ energy x ∧
          (energy x = energy X → ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, x i = U.mulVec (X i))

end N13
