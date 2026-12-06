import Mathlib
import Certificates.Theorem.T17S
import N13.Analytic.Group
import N13.Analytic.Polyhedron

/-!
# The Thomson problem for 13 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 13`: a minimizer exists, it is unique up to orthogonal
transformations and relabelling of the points, its symmetry group is `C₂ᵥ`, its convex hull is a
polyhedron with 33 edges and 22 triangular faces, and its coordinates are given up to `10⁻¹⁰`.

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

/-! ## The symmetry group -/

/-- The reflection of `ℝ³` in the plane `x = 0`. -/
def mirrorX (p : Point) : Point := !₂[-p 0, p 1, p 2]

/-- The reflection of `ℝ³` in the plane `y = 0`. -/
def mirrorY (p : Point) : Point := !₂[p 0, -p 1, p 2]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of `Z`
onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 12}` of the points of `Z`, and `f '' S` is
the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 13 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `C₂ᵥ` with the mirror planes `x = 0` and `y = 0`: the
reflections in these two planes are symmetries of `Z`, and every orthogonal transformation that is a
symmetry of `Z` is one of four maps, namely the identity, one of the two reflections, or their
composition, which is the rotation by `π` about the `z`-axis. Here `⇑U` is the orthogonal
transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupC2v (Z : Fin 13 → Point) : Prop :=
  IsSymmetry mirrorX Z ∧ IsSymmetry mirrorY Z ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z →
      ⇑U = id ∨ ⇑U = mirrorX ∨ ⇑U = mirrorY ∨ ⇑U = mirrorX ∘ mirrorY

/-! ## The polyhedron -/

/-- The 33 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (1, 11), (2, 7), (2, 8), (2, 10),
   (2, 12), (3, 4), (3, 5), (3, 6), (3, 9), (3, 11), (4, 5), (4, 6), (4, 10), (4, 12), (5, 7),
   (5, 9), (5, 10), (6, 8), (6, 11), (6, 12), (7, 9), (7, 10), (8, 11), (8, 12), (9, 11), (10, 12)]

/-- The 22 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 13 × Fin 13 × Fin 13) :=
  [(0, 1, 7), (0, 1, 8), (0, 2, 7), (0, 2, 8), (1, 7, 9), (1, 8, 11), (1, 9, 11), (2, 7, 10),
   (2, 8, 12), (2, 10, 12), (3, 4, 5), (3, 4, 6), (3, 5, 9), (3, 6, 11), (3, 9, 11), (4, 5, 10),
   (4, 6, 12), (4, 10, 12), (5, 7, 9), (5, 7, 10), (6, 8, 11), (6, 8, 12)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 13 → Point) (S : Set (Fin 13)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 13 vertices `Z 0, …, Z 12`, the 33 edges of the
list `edges` and the 22 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 13 → Point) : Prop :=
  ∀ S : Set (Fin 13), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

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

/-- The reflection in the plane `x = 0` maps the points of a configuration with the mirror symmetry
of the proof to its points. -/
private theorem mirrorX_toE {x : Fin 13 → Fin 3 → ℝ}
    (h : ∀ i k, x (N13.sigX i) k = N13.sgnX k * x i k) (i : Fin 13) :
    mirrorX (N13.Analytic.toE x i) = N13.Analytic.toE x (N13.sigX i) := by
  ext k
  fin_cases k <;> simp [mirrorX, N13.Analytic.toE, h, N13.sgnX]

/-- The same for the reflection in the plane `y = 0`. -/
private theorem mirrorY_toE {x : Fin 13 → Fin 3 → ℝ}
    (h : ∀ i k, x (N13.sigY i) k = N13.sgnY k * x i k) (i : Fin 13) :
    mirrorY (N13.Analytic.toE x i) = N13.Analytic.toE x (N13.sigY i) := by
  ext k
  fin_cases k <;> simp [mirrorY, N13.Analytic.toE, h, N13.sgnY]

/-- A map that permutes the points of a configuration by an involution of the labels is a symmetry
of the configuration. -/
private theorem isSymmetry_of_involutive {f : Point → Point} {X : Fin 13 → Point} {σ : Fin 13 → Fin 13}
    (hσ : Function.Involutive σ) (h : ∀ i, f (X i) = X (σ i)) : IsSymmetry f X := by
  unfold IsSymmetry
  ext q
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨σ i, (h i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨X (σ i), ⟨σ i, rfl⟩, by rw [h, hσ i]⟩

/-- An orthogonal transformation that is a symmetry of the minimizer of the proof is one of the four
maps of the group `C₂ᵥ`. -/
private theorem c2v_only {x : Fin 13 → Fin 3 → ℝ} (hi : Function.Injective x)
    (hdec : ∀ i k, |x i k - N13.Xdec i k| ≤ 1 / 10 ^ 10) (hmir : N13.Mirror x)
    (U : Point ≃ₗᵢ[ℝ] Point) (hU : IsSymmetry U (N13.Analytic.toE x)) :
    ⇑U = id ∨ ⇑U = mirrorX ∨ ⇑U = mirrorY ∨ ⇑U = mirrorX ∘ mirrorY := by
  have h : ∀ i, ∃ j, U (N13.Analytic.toE x i) = N13.Analytic.toE x j := by
    intro i
    have hmem : U (N13.Analytic.toE x i) ∈ U '' Set.range (N13.Analytic.toE x) := ⟨_, ⟨i, rfl⟩, rfl⟩
    unfold IsSymmetry at hU
    rw [hU] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj.symm⟩
  obtain ⟨a, b, ha, hb, hab⟩ := N13.Analytic.sym_exact_E hi hdec hmir U h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left
    funext v
    rw [hab v]
    ext k
    fin_cases k <;> simp
  · right; right; left
    funext v
    rw [hab v]
    ext k
    fin_cases k <;> simp [mirrorY]
  · right; left
    funext v
    rw [hab v]
    ext k
    fin_cases k <;> simp [mirrorX]
  · right; right; right
    funext v
    rw [hab v]
    ext k
    fin_cases k <;> simp [mirrorX, mirrorY]

/-- A face in the coordinates of the proof. -/
private theorem isFace_toE (x : Fin 13 → Fin 3 → ℝ) (S : Set (Fin 13)) :
    IsFace (N13.Analytic.toE x) S ↔ N13.IsFace x S := by
  have key : ∀ (u : Point) (i : Fin 13), inner ℝ u (N13.Analytic.toE x i) = ∑ k, u k * x i k := by
    intro u i
    simp [N13.Analytic.toE, PiLp.inner_apply, mul_comm]
  constructor
  · rintro ⟨hne, u, c, hu, h⟩
    refine ⟨hne, u.ofLp, c, fun h0 => hu ?_, fun i => ?_⟩
    · exact WithLp.ofLp_injective 2 h0
    · rw [← key u i]
      exact h i
  · rintro ⟨hne, u, c, hu, h⟩
    refine ⟨hne, WithLp.toLp 2 u, c, fun h0 => hu ?_, fun i => ?_⟩
    · exact WithLp.toLp_injective 2 h0
    · rw [key]
      exact h i

/-- **The Thomson problem for 13 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 13 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X` by an orthogonal
  transformation and a relabelling of the points.
* The symmetry group of `X` is `C₂ᵥ`: the reflections in the planes `x = 0` and `y = 0` map the set
  of the points of `X` onto itself, and the only orthogonal transformations with this property are
  the identity, these two reflections and their composition.
* The convex hull of `X` is a polyhedron with 13 vertices, 33 edges and 22 triangular faces: a
  plane that has all points of `X` on one side and contains a point of `X` contains exactly one
  point of `X`, or the two points of one of the 33 edges, or the three points of one of the 22
  triangles, and each of these sets occurs.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹⁰`.
  Here `i` runs through the labels `0, …, 12` of the points and `k` through the coordinates
  `0, 1, 2`.
* The minimal energy `E(X)` lies in the interval `(58.853230512, 58.853230612]`.

Every minimizer arises from `X` by an orthogonal transformation and a relabelling of the points, so
that its symmetry group arises from that of `X` by the same orthogonal transformation. -/
theorem thomson_13_points :
    ∃ X : Fin 13 → Point,
      IsUniqueMinimizer X ∧
      HasSymmetryGroupC2v X ∧
      IsPolyhedron X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 10) ∧
      58.853230512 < E X ∧ E X ≤ 58.853230612 := by
  -- The theorem in the coordinates of the proof (`Certificates/Theorem/T17S.lean`), for a
  -- configuration `x` with coordinates `Fin 13 → Fin 3 → ℝ`.
  obtain ⟨x, hs, hi, hdec, hlo, hhi, hmin, hmir⟩ : N13.Thomson13Sym := N13.T17S.thomson13Sym
  refine ⟨N13.Analytic.toE x, ⟨isConfiguration_toE hs hi, fun Y hY => ?_⟩, ⟨?_, ?_, ?_⟩,
    fun S => ?_, fun i k => ?_, ?_, ?_⟩
  · -- minimality and the case of equality
    obtain ⟨hYs, hYi⟩ := coords_of_isConfiguration hY
    obtain ⟨hle, heq⟩ := hmin (coords Y) hYs hYi
    rw [E_toE, E_eq Y]
    refine ⟨hle, fun h => congruent_of_coords (heq h), fun h => ?_⟩
    rw [← E_eq Y, ← E_toE]
    exact E_eq_of_congruent h
  · -- the reflection in the plane `x = 0`
    exact isSymmetry_of_involutive N13.Analytic.sigX_invol (mirrorX_toE hmir.1)
  · -- the reflection in the plane `y = 0`
    exact isSymmetry_of_involutive N13.Analytic.sigY_invol (mirrorY_toE hmir.2)
  · -- no further symmetry
    exact fun U hU => c2v_only hi hdec hmir U hU
  · -- the polyhedron: a statement about every configuration within `10⁻¹⁰` of the table
    rw [isFace_toE]
    exact N13.Analytic.polyhedron_of_close hdec S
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
