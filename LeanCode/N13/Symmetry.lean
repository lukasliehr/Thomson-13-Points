module

public import N13.Thomson

/-!
# The Thomson problem for 13 points: the statements with the symmetry of the minimizer

This file contains statements and nothing else. It adds the symmetry of the minimizer to the theorems of
`N13/Statement.lean` and `N13/Thomson.lean`.

**The symmetry of the candidate.** The table `Xdec` is mapped to itself by the reflections `x ↦ -x` and `y ↦ -y` of
`ℝ³`, together with relabellings of its points: `Xdec (sigX i) = (-x, y, z)` and `Xdec (sigY i) = (x, -y, z)` for
`Xdec i = (x, y, z)`. The two reflections generate a group of four orthogonal maps, the group `C2v`.

**The theorems** (`CellThomson13Sym`, `Thomson13Sym`). They are `CellThomson13` and `Thomson13` with one more
property of the configuration `X` (`Mirror X`): `X` is mapped to itself by the two reflections, with the same
relabellings of its points. So the minimizer has the symmetries of the candidate. The property holds for the
minimizer in the position that the bound `10⁻¹⁰` for its coordinates describes; every other minimizer arises from it
by an orthogonal map and a relabelling.

The proofs are `N13.T17S.cellThomson13Sym` and `N13.T17S.thomson13Sym` in `Certificates/Theorem/T17S.lean`. That the
minimizer has no further symmetry is the theorem `N13.Analytic.sym_exact` of `N13/Analytic/Group.lean`, and
`Showcase_WithProofs.lean` states both for points of the Euclidean space.
-/

@[expose] public section

namespace N13

/-- The relabelling of the points under the reflection `x ↦ -x`. -/
def sigX : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 6, 5, 8, 7, 11, 12, 9, 10]

/-- The relabelling of the points under the reflection `y ↦ -y`. -/
def sigY : Fin 13 → Fin 13 := ![0, 2, 1, 4, 3, 5, 6, 7, 8, 10, 9, 12, 11]

/-- The signs of the three coordinates under the reflection `x ↦ -x`. -/
noncomputable def sgnX : Fin 3 → ℝ := ![-1, 1, 1]

/-- The signs of the three coordinates under the reflection `y ↦ -y`. -/
noncomputable def sgnY : Fin 3 → ℝ := ![1, -1, 1]

/-- The configuration is mapped to itself by the reflections `x ↦ -x` and `y ↦ -y`, with the relabellings `sigX`
and `sigY` of its points. -/
def Mirror (X : Fin 13 → Fin 3 → ℝ) : Prop :=
  (∀ i k, X (sigX i) k = sgnX k * X i k) ∧ (∀ i k, X (sigY i) k = sgnY k * X i k)

/-- **The Thomson problem for 13 points in the cell of the pattern of the candidate, with the symmetry**: the
statement `CellThomson13`, and the minimizer of the cell is mapped to itself by the two reflections. -/
def CellThomson13Sym : Prop :=
  ∃ X : Fin 13 → Fin 3 → ℝ,
    OnSphere X ∧ InCell X ∧ (∀ i k, |X i k - Xdec i k| ≤ 1 / 10 ^ 10) ∧ Elo < energy X ∧ energy X ≤ Ehi ∧
      (∀ x : Fin 13 → Fin 3 → ℝ, OnSphere x → InCell x →
        energy X ≤ energy x ∧
          (energy x = energy X → ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, x i = U.mulVec (X i))) ∧
      Mirror X

/-- **The theorem for 13 points with the symmetry**: the statement `Thomson13`, and the minimizer is mapped to
itself by the two reflections. -/
def Thomson13Sym : Prop :=
  ∃ X : Fin 13 → Fin 3 → ℝ,
    OnSphere X ∧ Function.Injective X ∧ (∀ i k, |X i k - Xdec i k| ≤ 1 / 10 ^ 10) ∧ Elo < energy X ∧ energy X ≤ Ehi ∧
      (∀ x : Fin 13 → Fin 3 → ℝ, OnSphere x → Function.Injective x →
        energy X ≤ energy x ∧ (energy x = energy X → Congruent X x)) ∧
      Mirror X

end N13
