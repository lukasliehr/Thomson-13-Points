module

public import N13.Analytic.Symmetry

/-!
# The theorem for 13 points: the minimizer has no further symmetry

Let `x` be a configuration of thirteen distinct points of `ℝ³` whose coordinates differ from those of the candidate
`Xdec` by at most `10⁻¹⁰`, and which is mapped to itself by the reflections `x ↦ -x` and `y ↦ -y` with the
relabellings `sigX` and `sigY` (`N13.Mirror`). This file shows that an orthogonal map that maps the set of the
points of `x` into itself changes the signs of the first two coordinates and nothing else (`sym_exact`). So the
symmetry group of `x` consists of four maps: the identity, the two reflections and their composition.

The proof. Let `M` be the matrix of such a map, and let `M x_i = x_{τ i}`. The map `τ` is a permutation of the
points, hence `M` fixes their sum `S`. The first two coordinates of `S` vanish by the two reflections, and the
third one is negative: the third coordinates of the candidate add up to `-0.0088…`. So `M` fixes the third
coordinate axis, and it preserves the third coordinate of every vector. The points `1` and `2` are the only ones
with a third coordinate near `0.6113`, and the points `7` and `8` the only ones near `0.5006`; hence
`M x_1 ∈ {x_1, x_2}` and `M x_7 ∈ {x_7, x_8}`. By the reflections `x_1 = (0, y, z)`, `x_2 = (0, -y, z)`,
`x_7 = (w, 0, z')` and `x_8 = (-w, 0, z')` with `y, w ≠ 0`, which determines all entries of `M`.

`sym_exact_E` is the same statement for a linear isometry of the Euclidean space.
-/

@[expose] public section

namespace N13.Analytic

open Finset

/-- The product of a `3 × 3` matrix and a vector, written out. -/
theorem mulVec3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (k : Fin 3) :
    M.mulVec v k = M k 0 * v 0 + M k 1 * v 1 + M k 2 * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## The table of the candidate -/

/-- The third coordinates of the points other than `1` and `2` differ from that of the point `1` by at least
`1/10`: in units of `10⁻¹⁵`. -/
theorem zsep1 : ∀ j : Fin 13, j ≠ 1 → j ≠ 2 →
    XdecZ j 2 - XdecZ 1 2 ≤ -100000000000000 ∨ 100000000000000 ≤ XdecZ j 2 - XdecZ 1 2 := by
  decide

/-- The third coordinates of the points other than `7` and `8` differ from that of the point `7` by at least
`1/10`. -/
theorem zsep7 : ∀ j : Fin 13, j ≠ 7 → j ≠ 8 →
    XdecZ j 2 - XdecZ 7 2 ≤ -100000000000000 ∨ 100000000000000 ≤ XdecZ j 2 - XdecZ 7 2 := by
  decide

/-- The third coordinates of the candidate add up to `-8820367077790 · 10⁻¹⁵`. -/
theorem sumZ : ∑ i : Fin 13, XdecZ i 2 = -8820367077790 := by
  decide

section Exact

variable {x : Fin 13 → Fin 3 → ℝ}

/-- Two points whose third coordinates differ by `1/10` in the candidate have different third coordinates. -/
theorem z_ne (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) {i j : Fin 13}
    (h : XdecZ j 2 - XdecZ i 2 ≤ -100000000000000 ∨ 100000000000000 ≤ XdecZ j 2 - XdecZ i 2) :
    x j 2 ≠ x i 2 := by
  intro e
  have a := abs_le.mp (hd j 2)
  have b := abs_le.mp (hd i 2)
  have e1 : Xdec j 2 - Xdec i 2 = ((XdecZ j 2 : ℝ) - (XdecZ i 2 : ℝ)) / 10 ^ 15 := by
    unfold Xdec
    ring
  have h15 : (0 : ℝ) < 10 ^ 15 := by positivity
  rcases h with h | h
  · have h' : (XdecZ j 2 : ℝ) - (XdecZ i 2 : ℝ) ≤ -100000000000000 := by exact_mod_cast h
    have h2 : Xdec j 2 - Xdec i 2 ≤ -(1 / 10) := by
      rw [e1, div_le_iff₀ h15]
      norm_num
      linarith
    norm_num at a b
    linarith [a.1, a.2, b.1, b.2]
  · have h' : (100000000000000 : ℝ) ≤ (XdecZ j 2 : ℝ) - (XdecZ i 2 : ℝ) := by exact_mod_cast h
    have h2 : 1 / 10 ≤ Xdec j 2 - Xdec i 2 := by
      rw [e1, le_div_iff₀ h15]
      norm_num
      linarith
    norm_num at a b
    linarith [a.1, a.2, b.1, b.2]

/-- A coordinate that is at most `-1/10` in the candidate is negative. -/
theorem coord_neg (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) {i : Fin 13} {k : Fin 3}
    (h : XdecZ i k ≤ -100000000000000) : x i k < 0 := by
  have a := abs_le.mp (hd i k)
  have h' : (XdecZ i k : ℝ) ≤ -100000000000000 := by exact_mod_cast h
  have h15 : (0 : ℝ) < 10 ^ 15 := by positivity
  have h2 : Xdec i k ≤ -(1 / 10) := by
    unfold Xdec
    rw [div_le_iff₀ h15]
    norm_num
    linarith
  norm_num at a
  linarith [a.2]

/-- The third coordinates of the points add up to a negative number. -/
theorem sum_z_neg (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) : ∑ i, x i 2 < 0 := by
  have h1 : ∑ i, x i 2 ≤ ∑ i : Fin 13, (Xdec i 2 + 1 / 10 ^ 10) :=
    Finset.sum_le_sum fun i _ => by
      have := (abs_le.mp (hd i 2)).2
      linarith
  have h2 : ∑ i : Fin 13, Xdec i 2 = ((∑ i : Fin 13, XdecZ i 2 : ℤ) : ℝ) / 10 ^ 15 := by
    rw [Int.cast_sum, Finset.sum_div]
    rfl
  have h3 : ∑ i : Fin 13, (Xdec i 2 + 1 / 10 ^ 10) = ∑ i : Fin 13, Xdec i 2 + 13 * (1 / 10 ^ 10) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [h3, h2, sumZ] at h1
  norm_num at h1
  linarith

/-- **The minimizer has no further symmetry.** A matrix that preserves the inner product of `ℝ³` and maps the set
of the points of `x` into itself changes the signs of the first two coordinates and nothing else. -/
theorem sym_exact (hinj : Function.Injective x) (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) (hm : Mirror x)
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ v w : Fin 3 → ℝ, ∑ k, M.mulVec v k * M.mulVec w k = ∑ k, v k * w k)
    (h : ∀ i, ∃ j, M.mulVec (x i) = x j) :
    ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ ∀ v : Fin 3 → ℝ, M.mulVec v = ![a * v 0, b * v 1, v 2] := by
  obtain ⟨hx, hy⟩ := hm
  choose τ hτ using h
  -- the map `τ` is a permutation
  have hMinj : ∀ v w : Fin 3 → ℝ, M.mulVec v = M.mulVec w → v = w := by
    intro v w e
    have h1 := hM (v - w) (v - w)
    rw [Matrix.mulVec_sub, e, sub_self] at h1
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, Pi.sub_apply, Fin.sum_univ_three] at h1
    have e0 : v 0 = w 0 := by nlinarith [sq_nonneg (v 0 - w 0), sq_nonneg (v 1 - w 1), sq_nonneg (v 2 - w 2)]
    have e1 : v 1 = w 1 := by nlinarith [sq_nonneg (v 0 - w 0), sq_nonneg (v 1 - w 1), sq_nonneg (v 2 - w 2)]
    have e2 : v 2 = w 2 := by nlinarith [sq_nonneg (v 0 - w 0), sq_nonneg (v 1 - w 1), sq_nonneg (v 2 - w 2)]
    funext k
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
  have hτinj : Function.Injective τ := by
    intro i j e
    apply hinj
    apply hMinj
    rw [hτ i, hτ j, e]
  let τe : Equiv.Perm (Fin 13) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
  -- the sum of the points
  have hsum : ∀ k : Fin 3, M k 0 * ∑ i, x i 0 + M k 1 * ∑ i, x i 1 + M k 2 * ∑ i, x i 2 = ∑ i, x i k := by
    intro k
    have h1 : ∑ i, M.mulVec (x i) k = ∑ i, x i k := by
      have e : ∑ i, M.mulVec (x i) k = ∑ i, x (τ i) k := sum_congr rfl fun i _ => by rw [hτ i]
      rw [e]
      exact Equiv.sum_comp τe (fun i => x i k)
    have h2 : ∑ i, M.mulVec (x i) k = M k 0 * ∑ i, x i 0 + M k 1 * ∑ i, x i 1 + M k 2 * ∑ i, x i 2 := by
      simp only [mulVec3, Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  have hS0 : ∑ i, x i 0 = 0 := by
    have h1 : ∑ i, x (sigX i) 0 = ∑ i, x i 0 := Equiv.sum_comp sigXe (fun i => x i 0)
    have h2 : ∑ i, x (sigX i) 0 = -∑ i, x i 0 := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hx i 0]
      simp [sgnX]
    linarith
  have hS1 : ∑ i, x i 1 = 0 := by
    have h1 : ∑ i, x (sigY i) 1 = ∑ i, x i 1 := Equiv.sum_comp sigYe (fun i => x i 1)
    have h2 : ∑ i, x (sigY i) 1 = -∑ i, x i 1 := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hy i 1]
      simp [sgnY]
    linarith
  have hS2 := sum_z_neg hd
  -- the third column of `M`
  have m02 : M 0 2 = 0 := by
    have := hsum 0
    rw [hS0, hS1] at this
    have h' : M 0 2 * ∑ i, x i 2 = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 (ne_of_lt hS2)
  have m12 : M 1 2 = 0 := by
    have := hsum 1
    rw [hS0, hS1] at this
    have h' : M 1 2 * ∑ i, x i 2 = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 (ne_of_lt hS2)
  have m22 : M 2 2 = 1 := by
    have := hsum 2
    rw [hS0, hS1] at this
    have h' : (M 2 2 - 1) * ∑ i, x i 2 = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · linarith
    · exact absurd h0 (ne_of_lt hS2)
  -- the third row of `M`
  have m20 : M 2 0 = 0 := by
    have r := hM ![1, 0, 0] ![0, 0, 1]
    simp [mulVec3, Fin.sum_univ_three] at r
    rw [m02, m12, m22] at r
    linarith
  have m21 : M 2 1 = 0 := by
    have r := hM ![0, 1, 0] ![0, 0, 1]
    simp [mulVec3, Fin.sum_univ_three] at r
    rw [m02, m12, m22] at r
    linarith
  have hz : ∀ v : Fin 3 → ℝ, M.mulVec v 2 = v 2 := by
    intro v
    rw [mulVec3, m20, m21, m22]
    ring
  -- the images of the points `1` and `7`
  have t1 : τ 1 = 1 ∨ τ 1 = 2 := by
    by_contra hc
    have e : x (τ 1) 2 = x 1 2 := by rw [← hτ 1]; exact hz (x 1)
    exact z_ne hd (zsep1 (τ 1) (fun e1 => hc (Or.inl e1)) (fun e2 => hc (Or.inr e2))) e
  have t7 : τ 7 = 7 ∨ τ 7 = 8 := by
    by_contra hc
    have e : x (τ 7) 2 = x 7 2 := by rw [← hτ 7]; exact hz (x 7)
    exact z_ne hd (zsep7 (τ 7) (fun e1 => hc (Or.inl e1)) (fun e2 => hc (Or.inr e2))) e
  -- the coordinates of the points `1`, `2`, `7`, `8`
  have x10 : x 1 0 = 0 := by
    have := hx 1 0
    simp [sigX, sgnX] at this
    linarith
  have x71 : x 7 1 = 0 := by
    have := hy 7 1
    simp [sigY, sgnY] at this
    linarith
  have x20 : x 2 0 = 0 := by
    have := hy 1 0
    simp [sigY, sgnY] at this
    linarith
  have x21 : x 2 1 = -x 1 1 := by
    have := hy 1 1
    simp [sigY, sgnY] at this
    linarith
  have x80 : x 8 0 = -x 7 0 := by
    have := hx 7 0
    simp [sigX, sgnX] at this
    linarith
  have x81 : x 8 1 = 0 := by
    have := hx 7 1
    simp [sigX, sgnX] at this
    linarith
  have y1 : x 1 1 < 0 := coord_neg hd (by decide)
  have w7 : x 7 0 < 0 := coord_neg hd (by decide)
  -- the equations for the entries of `M`
  have q10 : M 0 1 * x 1 1 = x (τ 1) 0 := by
    have := congrFun (hτ 1) 0
    rw [mulVec3, x10, m02] at this
    linarith
  have q11 : M 1 1 * x 1 1 = x (τ 1) 1 := by
    have := congrFun (hτ 1) 1
    rw [mulVec3, x10, m12] at this
    linarith
  have q70 : M 0 0 * x 7 0 = x (τ 7) 0 := by
    have := congrFun (hτ 7) 0
    rw [mulVec3, x71, m02] at this
    linarith
  have q71 : M 1 0 * x 7 0 = x (τ 7) 1 := by
    have := congrFun (hτ 7) 1
    rw [mulVec3, x71, m12] at this
    linarith
  have m01 : M 0 1 = 0 := by
    have h' : M 0 1 * x 1 1 = 0 := by
      rcases t1 with e | e
      · rw [q10, e, x10]
      · rw [q10, e, x20]
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 (ne_of_lt y1)
  have m10 : M 1 0 = 0 := by
    have h' : M 1 0 * x 7 0 = 0 := by
      rcases t7 with e | e
      · rw [q71, e, x71]
      · rw [q71, e, x81]
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 (ne_of_lt w7)
  have hb : M 1 1 = 1 ∨ M 1 1 = -1 := by
    rcases t1 with e | e
    · left
      rw [e] at q11
      have h' : (M 1 1 - 1) * x 1 1 = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · exact absurd h0 (ne_of_lt y1)
    · right
      rw [e, x21] at q11
      have h' : (M 1 1 + 1) * x 1 1 = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · exact absurd h0 (ne_of_lt y1)
  have ha : M 0 0 = 1 ∨ M 0 0 = -1 := by
    rcases t7 with e | e
    · left
      rw [e] at q70
      have h' : (M 0 0 - 1) * x 7 0 = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · exact absurd h0 (ne_of_lt w7)
    · right
      rw [e, x80] at q70
      have h' : (M 0 0 + 1) * x 7 0 = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · exact absurd h0 (ne_of_lt w7)
  refine ⟨M 0 0, M 1 1, ha, hb, fun v => ?_⟩
  funext k
  fin_cases k
  · show M.mulVec v 0 = M 0 0 * v 0
    rw [mulVec3, m01, m02]
    ring
  · show M.mulVec v 1 = M 1 1 * v 1
    rw [mulVec3, m10, m12]
    ring
  · show M.mulVec v 2 = v 2
    exact hz v

/-- **The minimizer has no further symmetry**, for a linear isometry of the Euclidean space: if it maps the set
of the points of `x` into itself, it changes the signs of the first two coordinates and nothing else. -/
theorem sym_exact_E (hinj : Function.Injective x) (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10) (hm : Mirror x)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (h : ∀ i, ∃ j, U (toE x i) = toE x j) :
    ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), U v = WithLp.toLp 2 ![a * v 0, b * v 1, v 2] := by
  -- the matrix of the isometry
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M = Matrix.toEuclideanLin.symm
      (U.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := ⟨_, rfl⟩
  have hMU : ∀ v : EuclideanSpace ℝ (Fin 3), U v = WithLp.toLp 2 (M.mulVec v.ofLp) := by
    intro v
    have e : Matrix.toEuclideanLin M
        = (U.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [hMdef]
      exact LinearEquiv.apply_symm_apply _ _
    have e' : Matrix.toEuclideanLin M v = U v := by rw [e]; rfl
    rw [← e']
    rfl
  have hM : ∀ v w : Fin 3 → ℝ, ∑ k, M.mulVec v k * M.mulVec w k = ∑ k, v k * w k := by
    intro v w
    have h1 := U.inner_map_map (WithLp.toLp 2 v) (WithLp.toLp 2 w)
    rw [hMU, hMU] at h1
    have e1 : inner ℝ (WithLp.toLp 2 (M.mulVec v) : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (M.mulVec w))
        = ∑ k, M.mulVec v k * M.mulVec w k := by
      simp [PiLp.inner_apply, mul_comm]
    have e2 : inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 w) = ∑ k, v k * w k := by
      simp [PiLp.inner_apply, mul_comm]
    rw [← e1, ← e2]
    exact h1
  have hMx : ∀ i, ∃ j, M.mulVec (x i) = x j := by
    intro i
    obtain ⟨j, hj⟩ := h i
    refine ⟨j, ?_⟩
    rw [hMU] at hj
    exact WithLp.toLp_injective 2 hj
  obtain ⟨a, b, ha, hb, hab⟩ := sym_exact hinj hd hm hM hMx
  refine ⟨a, b, ha, hb, fun v => ?_⟩
  rw [hMU v, hab v.ofLp]

end Exact

end N13.Analytic
