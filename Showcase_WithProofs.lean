import Mathlib
import Certificates.Theorem.T17A

/-!
# The Thomson problem for 13 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 13`: a minimizer exists, it is unique up to orthogonal
transformations and relabelling of the points, and its coordinates are given up to `10⁻¹⁰`.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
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

/-! ## Translation to the coordinates of the proof

The proof in `LeanCode` describes a configuration by its coordinates `Fin 13 → Fin 3 → ℝ` and an
orthogonal transformation by its matrix. The lemmas of this section translate its statements to
the definitions above. -/

/-- The coordinates of a configuration. -/
private def coords (Y : Fin 13 → Point) : Fin 13 → Fin 3 → ℝ := N13.Analytic.ofE Y

private theorem toE_coords (Y : Fin 13 → Point) : N13.Analytic.toE (coords Y) = Y :=
  N13.Analytic.toE_ofE Y

private theorem isConfiguration_toE {x : Fin 13 → Fin 3 → ℝ} (hs : N13.OnSphere x)
    (hi : Function.Injective x) : IsConfiguration (N13.Analytic.toE x) :=
  ⟨N13.Analytic.norm_toE x hs, N13.Analytic.injective_toE x hi⟩

private theorem coords_of_isConfiguration {Y : Fin 13 → Point} (h : IsConfiguration Y) :
    N13.OnSphere (coords Y) ∧ Function.Injective (coords Y) := by
  refine ⟨N13.Analytic.onSphere_of_norm _ (by rw [toE_coords]; exact h.1), fun i j hij => h.2 ?_⟩
  rw [← toE_coords Y]
  unfold N13.Analytic.toE
  rw [hij]

private theorem E_toE (x : Fin 13 → Fin 3 → ℝ) : E (N13.Analytic.toE x) = N13.energy x :=
  N13.Analytic.circ_energy_toE x

private theorem E_eq (Y : Fin 13 → Point) : E Y = N13.energy (coords Y) := by
  rw [← E_toE, toE_coords]

/-- The table `X₀` is the candidate of the proof. -/
private theorem X₀_eq (i : Fin 13) (k : Fin 3) : X₀ i k = N13.Xdec i k := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N13.Xdec, N13.XdecZ]

/-- The orthogonal transformation with a given orthogonal matrix. -/
private def isometryOfMatrix (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨Matrix.toEuclideanLin U, fun v => by
      have h := N13.Analytic.dot_mulVec U hU v.ofLp v.ofLp
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simpa [sq] using h⟩ rfl

private theorem isometryOfMatrix_apply (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Point) :
    isometryOfMatrix U hU v = WithLp.toLp 2 (U.mulVec v.ofLp) := rfl

private theorem congruent_of_coords {x : Fin 13 → Fin 3 → ℝ} {Y : Fin 13 → Point}
    (h : N13.Congruent x (coords Y)) : Congruent Y (N13.Analytic.toE x) := by
  obtain ⟨U, hU, σ, hY⟩ := h
  refine ⟨isometryOfMatrix U hU, σ, fun i => ?_⟩
  rw [isometryOfMatrix_apply]
  exact congrArg (WithLp.toLp 2) (hY i)

/-- Congruent configurations have the same energy. -/
private theorem E_eq_of_congruent {Y Z : Fin 13 → Point} (h : Congruent Y Z) : E Y = E Z := by
  obtain ⟨U, σ, hY⟩ := h
  have hd : ∀ i j, ‖Y i - Y j‖ = ‖Z (σ i) - Z (σ j)‖ := fun i j => by
    rw [hY i, hY j, ← map_sub, LinearIsometryEquiv.norm_map]
  simp only [E, hd]
  exact N13.Analytic.pairsum_comp_perm (fun i j => 1 / ‖Z i - Z j‖)
    (fun i j => by rw [norm_sub_rev]) (fun i => by simp) σ

/-- **The Thomson problem for 13 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 13 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X` by an orthogonal
  transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹⁰`.
  Here `i` runs through the labels `0, …, 12` of the points and `k` through the coordinates
  `0, 1, 2`.
* The minimal energy `E(X)` lies in the interval `(58.853230512, 58.853230612]`. -/
theorem thomson_13_points :
    ∃ X : Fin 13 → Point,
      IsUniqueMinimizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 10) ∧
      58.853230512 < E X ∧ E X ≤ 58.853230612 := by
  -- The theorem in the coordinates of the proof (`Certificates/Theorem/T17A.lean`), for a
  -- configuration `x` with coordinates `Fin 13 → Fin 3 → ℝ`.
  obtain ⟨x, hs, hi, hdec, hlo, hhi, hmin⟩ : N13.Thomson13 := N13.T17A.thomson13
  refine ⟨N13.Analytic.toE x, ⟨isConfiguration_toE hs hi, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_⟩
  · -- minimality and the case of equality
    obtain ⟨hYs, hYi⟩ := coords_of_isConfiguration hY
    obtain ⟨hle, heq⟩ := hmin (coords Y) hYs hYi
    rw [E_toE, E_eq Y]
    refine ⟨hle, fun h => congruent_of_coords (heq h), fun h => ?_⟩
    rw [← E_eq Y, ← E_toE]
    exact E_eq_of_congruent h
  · -- the coordinates
    rw [X₀_eq]
    exact hdec i k
  · -- the lower bound of the minimal energy
    rw [E_toE]
    norm_num [N13.Elo] at hlo ⊢
    exact hlo
  · -- the upper bound of the minimal energy
    rw [E_toE]
    norm_num [N13.Ehi] at hhi ⊢
    exact hhi

end Thomson13

/-- info: 'Thomson13.thomson_13_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson13.thomson_13_points
