module

public import N13.Statement

/-!
# The Thomson problem for 13 points: the statement

This file contains the statement of the theorem and nothing else. It uses the definitions of `N13/Statement.lean`
(the energy, the sphere, the candidate with decimal coordinates `Xdec`, the numbers `Elo` and `Ehi`), the real
numbers, finite sums, the square root and the orthogonal group of Mathlib, and no file of the library `CAP`.

**The theorem** (`Thomson13`). There is a configuration `X` of thirteen distinct points of the unit sphere with the
following properties. Every coordinate of `X` differs from that of `Xdec` by at most `10⁻¹⁰`. The energy of `X` lies
in the interval `(58.853230512, 58.853230612]`. Every configuration `x` of thirteen distinct points of the unit
sphere satisfies `energy X ≤ energy x`, and if equality holds, then `x` arises from `X` by an orthogonal map and a
relabelling of the points. Here `energy x = ∑_{i < j} 1 / |x i - x j|` is the Coulomb energy.

So the theorem states that a minimizer exists, that it is unique up to orthogonal maps and relabelling, and where it
lies. The hypothesis that the points of `x` are distinct is needed in this form: for two equal points Lean evaluates
`1 / 0` to `0`, whereas the energy of such a configuration is infinite.

Numerically the least energy is `58.8532306117…`, and the minimizer has the symmetry group `C2v`. The symmetry and a
sharper enclosure of the least energy are not parts of the statement below. The proof has three parts: the theorem of
the cell of the pattern of the candidate (`N13.CellThomson13`), an enumeration of contact graphs with certificates, and
a bound by linear programming for the inner products. The file states the theorem as a proposition. Its proof is
`N13.T17A.thomson13` in `Certificates/Theorem/T17A.lean`, and `Showcase_WithProofs.lean` restates the theorem for
points of the Euclidean space.
-/

@[expose] public section

namespace N13

/-- The configuration `y` arises from `x` by an orthogonal map and a relabelling of the points. -/
def Congruent {N : ℕ} (x y : Fin N → Fin 3 → ℝ) : Prop :=
  ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ σ : Equiv.Perm (Fin N), ∀ i, y i = U.mulVec (x (σ i))

/-- **The theorem for 13 points** (`T17`), as a proposition: the Coulomb energy of thirteen points on the unit
sphere has a minimizer within `10⁻¹⁰` of the candidate, its energy lies in the interval `(Elo, Ehi]`, and it is the
only minimizer up to orthogonal maps and relabelling. -/
def Thomson13 : Prop :=
  ∃ X : Fin 13 → Fin 3 → ℝ,
    OnSphere X ∧ Function.Injective X ∧ (∀ i k, |X i k - Xdec i k| ≤ 1 / 10 ^ 10) ∧ Elo < energy X ∧ energy X ≤ Ehi ∧
      ∀ x : Fin 13 → Fin 3 → ℝ, OnSphere x → Function.Injective x →
        energy X ≤ energy x ∧ (energy x = energy X → Congruent X x)

end N13
