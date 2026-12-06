module

public import N13.Symmetry
public import N13.Analytic.Main
public import N13.Analytic.Global

/-!
# The theorem for 13 points, analytic part: the symmetry of the minimizer

The reference configuration `p` of the local statement is mapped to itself by the reflections `x ↦ -x` and
`y ↦ -y` of `ℝ³`, with relabellings of its points. This file shows that the minimizer has the same symmetries.

Let `s` be a change of the signs of the coordinates and `σ` a permutation of the points with
`p (σ i) = s p_i` for all `i`, and let `Z` be a configuration of the sphere near `p` in the gauge (`NearP p Z`).
The configuration `Z' = s Z ∘ σ⁻¹` (`signPerm`) is again a configuration of the sphere near `p` in the gauge
(`nearP_signPerm`): its points have the same distances from those of `p`, and the matrix `∑_i |p_i| Z'_i p_iᵀ` of the
gauge is the matrix of `Z`, conjugated with `s`, hence symmetric. It has the energy of `Z` (`energy_signPerm`). If
`Z` is critical, the uniqueness of `N13/Analytic/Unique.lean` gives `Z' = Z` (`mirror_of_unique`): `Z` is mapped to
itself by `s` with the relabelling `σ`. No new estimate occurs.

* `cell_core`: the proof of `cellThomson13_of` (`Main.lean`), with the properties of the aligned minimizer `Z` of
  the cell that this file needs in its conclusion: `Z` is near `p` in the gauge, and it is critical.
* `cellThomson13Sym_of`: the theorem `N13.CellThomson13Sym` from the hypotheses of `cellThomson13_of` and the two
  symmetries of `p`.
* `thomson13Sym_of`: `Route` and `CellThomson13Sym` give `Thomson13Sym`; this is the proof of `thomson13_of`
  (`Global.lean`) for the same configuration.
-/

@[expose] public section

namespace N13.Analytic

open Finset Matrix N13.Local

/-! ## The relabellings and the signs of the two reflections -/

theorem sigX_invol : Function.Involutive sigX := by
  intro i
  fin_cases i <;> rfl

theorem sigY_invol : Function.Involutive sigY := by
  intro i
  fin_cases i <;> rfl

/-- The relabelling `sigX` as a permutation. -/
def sigXe : Equiv.Perm (Fin 13) := Function.Involutive.toPerm sigX sigX_invol

/-- The relabelling `sigY` as a permutation. -/
def sigYe : Equiv.Perm (Fin 13) := Function.Involutive.toPerm sigY sigY_invol

theorem sgnX_sq : ∀ k, sgnX k * sgnX k = 1 := by
  intro k
  fin_cases k <;> simp [sgnX]

theorem sgnY_sq : ∀ k, sgnY k * sgnY k = 1 := by
  intro k
  fin_cases k <;> simp [sgnY]

/-! ## The image of a configuration under a change of signs and a relabelling -/

/-- The configuration `i ↦ (s_k Z_{σ⁻¹ i, k})_k`: the image of `Z` under the change of signs `s`, with the
relabelling `σ` of the points. -/
def signPerm (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 13)) (Z : Fin 13 → Fin 3 → ℝ) : Fin 13 → Fin 3 → ℝ :=
  fun i k => s k * Z (σ.symm i) k

theorem onSphere_signPerm {s : Fin 3 → ℝ} (hs : ∀ k, s k * s k = 1) (σ : Equiv.Perm (Fin 13))
    {Z : Fin 13 → Fin 3 → ℝ} (hZ : OnSphere Z) : OnSphere (signPerm s σ Z) := by
  intro i
  rw [← hZ (σ.symm i)]
  refine sum_congr rfl fun k _ => ?_
  have e : signPerm s σ Z i k ^ 2 = s k * s k * Z (σ.symm i) k ^ 2 := by
    unfold signPerm
    ring
  rw [e, hs k, one_mul]

/-- The image has the energy of the configuration. -/
theorem energy_signPerm {s : Fin 3 → ℝ} (hs : ∀ k, s k * s k = 1) (σ : Equiv.Perm (Fin 13))
    (Z : Fin 13 → Fin 3 → ℝ) : energy (signPerm s σ Z) = energy Z := by
  have e : energy (signPerm s σ Z) = energy (fun i => Z (σ.symm i)) := by
    unfold energy
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have e1 : ∑ k, (signPerm s σ Z i k - signPerm s σ Z j k) ^ 2
        = ∑ k, (Z (σ.symm i) k - Z (σ.symm j) k) ^ 2 := by
      refine sum_congr rfl fun k _ => ?_
      have e2 : (signPerm s σ Z i k - signPerm s σ Z j k) ^ 2
          = s k * s k * (Z (σ.symm i) k - Z (σ.symm j) k) ^ 2 := by
        unfold signPerm
        ring
      rw [e2, hs k, one_mul]
    rw [e1]
  rw [e]
  exact energy_comp_perm Z σ.symm

section Sym

variable {p a b c : ℕ → ℕ → ℝ} {K : Consts}

/-- A symmetry of `p` preserves the norms of its points. -/
theorem nrm_perm {s : Fin 3 → ℝ} (hs : ∀ k, s k * s k = 1) {σ : Equiv.Perm (Fin 13)}
    (hp : ∀ (i : Fin 13) (k : Fin 3), p (σ i) k = s k * p i k) (i : Fin 13) : nrm p (σ i) = nrm p i := by
  have h0 : p (σ i) 0 = s 0 * p i 0 := hp i 0
  have h1 : p (σ i) 1 = s 1 * p i 1 := hp i 1
  have h2 : p (σ i) 2 = s 2 * p i 2 := hp i 2
  have e : dot (p (σ i)) (p (σ i)) = dot (p i) (p i) := by
    rw [dot_eq, dot_eq, h0, h1, h2]
    have e' : s 0 * p i 0 * (s 0 * p i 0) + s 1 * p i 1 * (s 1 * p i 1) + s 2 * p i 2 * (s 2 * p i 2)
        = s 0 * s 0 * (p i 0 * p i 0) + s 1 * s 1 * (p i 1 * p i 1) + s 2 * s 2 * (p i 2 * p i 2) := by ring
    rw [e', hs 0, hs 1, hs 2]
    ring
  unfold nrm
  rw [e]

/-- **The image of a configuration near `p` in the gauge under a symmetry of `p` is near `p` in the gauge.** -/
theorem nearP_signPerm {s : Fin 3 → ℝ} (hs : ∀ k, s k * s k = 1) {σ : Equiv.Perm (Fin 13)}
    (hp : ∀ (i : Fin 13) (k : Fin 3), p (σ i) k = s k * p i k)
    {Z : Fin 13 → Fin 3 → ℝ} (hZ : OnSphere Z) (hN : NearP p (toN Z)) : NearP p (toN (signPerm s σ Z)) := by
  refine ⟨(onSphere_iff_dot _).mp (onSphere_signPerm hs σ hZ), fun i hi => ?_, fun k l hk hl => ?_⟩
  · -- the distances from the points of `p`
    obtain ⟨J, hJ⟩ : ∃ J : Fin 13, J = σ.symm ⟨i, hi⟩ := ⟨_, rfl⟩
    have hσJ : σ J = ⟨i, hi⟩ := by
      rw [hJ]
      exact σ.apply_symm_apply _
    have h := hN.close J J.isLt
    have h03 : (0 : ℕ) < 3 := by norm_num
    have h13 : (1 : ℕ) < 3 := by norm_num
    have h23 : (2 : ℕ) < 3 := by norm_num
    have key : ∀ (c : ℕ) (hc : c < 3),
        toN (signPerm s σ Z) i c - p i c = s ⟨c, hc⟩ * (toN Z J c - p J c) := by
      intro c hc
      have e1 : toN (signPerm s σ Z) i c = signPerm s σ Z ⟨i, hi⟩ ⟨c, hc⟩ :=
        toN_apply (signPerm s σ Z) ⟨i, hi⟩ ⟨c, hc⟩
      have e2 : toN Z J c = Z J ⟨c, hc⟩ := toN_apply Z J ⟨c, hc⟩
      have e3 : p i c = s ⟨c, hc⟩ * p J c := by
        have h' := hp J ⟨c, hc⟩
        rw [hσJ] at h'
        exact h'
      have e4 : signPerm s σ Z ⟨i, hi⟩ ⟨c, hc⟩ = s ⟨c, hc⟩ * Z J ⟨c, hc⟩ := by
        unfold signPerm
        rw [← hJ]
      rw [e1, e2, e3, e4]
      ring
    simp only [dot_eq] at h ⊢
    rw [key 0 h03, key 1 h13, key 2 h23]
    have e : s ⟨0, h03⟩ * (toN Z J 0 - p J 0) * (s ⟨0, h03⟩ * (toN Z J 0 - p J 0))
          + s ⟨1, h13⟩ * (toN Z J 1 - p J 1) * (s ⟨1, h13⟩ * (toN Z J 1 - p J 1))
          + s ⟨2, h23⟩ * (toN Z J 2 - p J 2) * (s ⟨2, h23⟩ * (toN Z J 2 - p J 2))
        = s ⟨0, h03⟩ * s ⟨0, h03⟩ * ((toN Z J 0 - p J 0) * (toN Z J 0 - p J 0))
          + s ⟨1, h13⟩ * s ⟨1, h13⟩ * ((toN Z J 1 - p J 1) * (toN Z J 1 - p J 1))
          + s ⟨2, h23⟩ * s ⟨2, h23⟩ * ((toN Z J 2 - p J 2) * (toN Z J 2 - p J 2)) := by ring
    rw [e, hs ⟨0, h03⟩, hs ⟨1, h13⟩, hs ⟨2, h23⟩]
    linarith
  · -- the gauge
    have red : ∀ (k l : ℕ) (hk : k < 3) (hl : l < 3),
        ∑ i ∈ range 13, scl p (toN (signPerm s σ Z)) i k * p i l
          = s ⟨k, hk⟩ * s ⟨l, hl⟩ * ∑ i ∈ range 13, scl p (toN Z) i k * p i l := by
      intro k l hk hl
      rw [← sum_fin13 (fun i => scl p (toN (signPerm s σ Z)) i k * p i l),
        ← sum_fin13 (fun i => scl p (toN Z) i k * p i l),
        ← Equiv.sum_comp σ (fun i : Fin 13 => scl p (toN (signPerm s σ Z)) i k * p i l), Finset.mul_sum]
      refine sum_congr rfl fun J _ => ?_
      have e1 : toN (signPerm s σ Z) (σ J) k = s ⟨k, hk⟩ * toN Z J k := by
        have a1 : toN (signPerm s σ Z) (σ J) k = signPerm s σ Z (σ J) ⟨k, hk⟩ :=
          toN_apply (signPerm s σ Z) (σ J) ⟨k, hk⟩
        have a2 : toN Z J k = Z J ⟨k, hk⟩ := toN_apply Z J ⟨k, hk⟩
        rw [a1, a2]
        unfold signPerm
        rw [Equiv.symm_apply_apply]
      have e2 : p (σ J) l = s ⟨l, hl⟩ * p J l := hp J ⟨l, hl⟩
      show scl p (toN (signPerm s σ Z)) (σ J) k * p (σ J) l
        = s ⟨k, hk⟩ * s ⟨l, hl⟩ * (scl p (toN Z) J k * p J l)
      simp only [scl]
      rw [e1, e2, nrm_perm hs hp J]
      ring
    rw [red k l hk hl, red l k hl hk, hN.gauge k l hk hl]
    ring

/-- **A critical configuration near `p` in the gauge is mapped to itself by every symmetry of `p`.** -/
theorem mirror_of_unique (G : G7 p a b c K) (hK : CK K) {s : Fin 3 → ℝ} (hs : ∀ k, s k * s k = 1)
    {σ : Equiv.Perm (Fin 13)} (hp : ∀ (i : Fin 13) (k : Fin 3), p (σ i) k = s k * p i k)
    {Z : Fin 13 → Fin 3 → ℝ} (hZ : OnSphere Z) (hN : NearP p (toN Z))
    (hcrit : ∀ i, i < 13 → ∀ k, k < 3 →
      frc (toN Z) (alpha (toN Z)) i k = dot (frc (toN Z) (alpha (toN Z)) i) (toN Z i) * toN Z i k) :
    ∀ i k, Z (σ i) k = s k * Z i k := by
  have hN' := nearP_signPerm hs hp hZ hN
  have hEn : En (toN (signPerm s σ Z)) ≤ En (toN Z) := by
    rw [← energy_eq_En _ (onSphere_signPerm hs σ hZ), ← energy_eq_En Z hZ, energy_signPerm hs]
  have hu := unique G hK hN hN' hcrit hEn
  intro i k
  have h := hu (σ i) (σ i).isLt k k.isLt
  rw [toN_apply, toN_apply] at h
  unfold signPerm at h
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- **The aligned minimizer of the cell**: the proof of `cellThomson13_of`, with the properties of the minimizer
that the symmetry needs. There is a configuration `Z` of the cell that is near `p` in the gauge, critical, with
energy in `(Elo, Ehi]`, that minimizes the energy on the cell, and from which every minimizer of the cell arises by
an orthogonal map. -/
theorem cell_core (G : G7 p a b c K) (hK : CK K) {τ : ℕ → ℕ → ℝ} (hR : CellHyp τ)
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 44)
    (hτ : ∀ i j, i < j → j < 13 →
      ((i, j) ∈ edges → 201 / 1000 ≤ τ i j ∧ τ i j ≤ 672 / 1000) ∧ ((i, j) ∉ edges → τ i j ≤ -1 / 1000))
    (hne : ∃ x : Fin 13 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) ∧ N11.Circ.InCell 13 N13.Cell.patIv x idP ∧
      N11.Circ.energy x ≤ 58853230612 / 1000000000) :
    ∃ Z : Fin 13 → Fin 3 → ℝ, OnSphere Z ∧ InCell Z ∧ NearP p (toN Z) ∧
      (∀ i, i < 13 → ∀ k, k < 3 →
        frc (toN Z) (alpha (toN Z)) i k = dot (frc (toN Z) (alpha (toN Z)) i) (toN Z i) * toN Z i k) ∧
      Elo < energy Z ∧ energy Z ≤ Ehi ∧
      ∀ x : Fin 13 → Fin 3 → ℝ, OnSphere x → InCell x →
        energy Z ≤ energy x ∧
          (energy x = energy Z → ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, x i = U.mulVec (Z i)) := by
  have hM := margin_of_link hτ hlink
  -- a minimizer of the cell
  obtain ⟨x0, hx0u, hx0c, hx0E⟩ := hne
  have hx0s : OnSphere (ofE x0) := onSphere_of_norm _ (by rw [toE_ofE]; exact hx0u)
  have hx0c' : InCell (ofE x0) := inCell_of_pat (by rw [toE_ofE]; exact hx0c)
  have hx0E' : energy (ofE x0) ≤ Ehi := by rw [← circ_energy_toE, toE_ofE, Ehi_eq]; exact hx0E
  obtain ⟨X1, hX1s, hX1c, hX1E, hX1min⟩ := exists_minimizer hx0s hx0c'
  have hX1E' : energy X1 ≤ Ehi := le_trans hX1E hx0E'
  -- its aligned form
  obtain ⟨U, hU, hN, hlow⟩ := aligned_near G hK hR hlink hM hX1s hX1c hX1E' hX1min
  set Z := alignC U X1 with hZ
  have hZs : OnSphere Z := onSphere_mulVec U hU X1 hX1s
  have hZc : InCell Z := inCell_alignC hU hX1c
  have hZE : energy Z = energy X1 := energy_mulVec U hU X1
  -- `Z` is critical: it is a local minimizer among all configurations of the sphere
  have hcrit : ∀ i, i < 13 → ∀ k, k < 3 →
      frc (toN Z) (alpha (toN Z)) i k = dot (frc (toN Z) (alpha (toN Z)) i) (toN Z i) * toN Z i k := by
    have hsph := (onSphere_iff_dot Z).mp hZs
    have hsep : ∀ i j, i < 13 → j < 13 → i ≠ j → 227 / 500 ≤ 2 - 2 * dot (toN Z i) (toN Z j) := by
      intro i j hi hj hij
      have h1 := cell_sep hZs hZc (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h => hij (Fin.mk.inj h))
      rw [dist_sq_eq hZs] at h1
      have e : dot (toN Z i) (toN Z j) = ∑ k, Z ⟨i, hi⟩ k * Z ⟨j, hj⟩ k := dot_toN Z ⟨i, hi⟩ ⟨j, hj⟩
      linarith
    have hmin : IsLocMin (toN Z) (1 / 50) := by
      intro z' hz' hd' hnear
      obtain ⟨h1, h2⟩ := ofN_valid hz' hd'
      have hc' : InCell (ofN z') := by
        refine near_cell G hK hM hz' fun i hi => ?_
        have h := dot_add_self_le (fun k => z' i k - toN Z i k) (fun k => toN Z i k - p i k)
        have e1 : (fun k => z' i k - toN Z i k + (toN Z i k - p i k)) = fun k => z' i k - p i k := by
          funext k
          ring
        rw [e1] at h
        have h3 := hnear i hi
        have h4 := hN.close i hi
        have h5 : ((1 : ℝ) / 50) ^ 2 = 1 / 2500 := by norm_num
        rw [h5] at h3
        have h6 : (25 : ℝ) / 10 ^ 22 ≤ 1 / 10 ^ 6 := by norm_num
        linarith
      have h3 := hX1min (ofN z') h1 hc'
      rw [← hZE, energy_eq_En Z hZs, energy_ofN z' h1] at h3
      exact h3
    exact critical hsph (by norm_num) hsep (by norm_num) hmin
  refine ⟨Z, hZs, hZc, hN, hcrit, ?_, ?_, ?_⟩
  · rw [hZE]
    exact hlow
  · rw [hZE]
    exact hX1E'
  · intro x hx hc
    have hZx : energy Z ≤ energy x := by rw [hZE]; exact hX1min x hx hc
    refine ⟨hZx, fun heq => ?_⟩
    -- `x` is a minimizer of the cell; its aligned form is `Z`
    have hxE : energy x ≤ Ehi := by rw [heq, hZE]; exact hX1E'
    have hxmin : ∀ x' : Fin 13 → Fin 3 → ℝ, OnSphere x' → InCell x' → energy x ≤ energy x' := by
      intro x' h1 h2
      rw [heq, hZE]
      exact hX1min x' h1 h2
    obtain ⟨U', hU', hN', _⟩ := aligned_near G hK hR hlink hM hx hc hxE hxmin
    have hEn : En (toN (alignC U' x)) ≤ En (toN Z) := by
      have e : energy (alignC U' x) = energy x := energy_mulVec U' hU' x
      have hs' : OnSphere (alignC U' x) := onSphere_mulVec U' hU' x hx
      rw [← energy_eq_En (alignC U' x) hs', ← energy_eq_En Z hZs]
      exact le_of_eq (e.trans heq)
    have hu := unique G hK hN hN' hcrit hEn
    have hZ' : alignC U' x = Z := by
      funext i k
      have := hu i i.isLt k k.isLt
      rw [toN_apply, toN_apply] at this
      exact this
    -- the inverse of the orthogonal map
    have hUt : U'ᵀ * U' = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hU'
    have hUt' : U'ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact hUt
    refine ⟨U'ᵀ, hUt', fun i => ?_⟩
    have h1 : U'.mulVec (x i) = Z i := by
      rw [← hZ']
      rfl
    rw [← h1, Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec]

/-- **The cell theorem for 13 points with the symmetry, from its computational statements**: the hypotheses of
`cellThomson13_of`, and the reference configuration `p` is mapped to itself by the two reflections with the
relabellings `sigX` and `sigY`. -/
theorem cellThomson13Sym_of (G : G7 p a b c K) (hK : CK K) {τ : ℕ → ℕ → ℝ} (hR : CellHyp τ)
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 44)
    (hτ : ∀ i j, i < j → j < 13 →
      ((i, j) ∈ edges → 201 / 1000 ≤ τ i j ∧ τ i j ≤ 672 / 1000) ∧ ((i, j) ∉ edges → τ i j ≤ -1 / 1000))
    (hne : ∃ x : Fin 13 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) ∧ N11.Circ.InCell 13 N13.Cell.patIv x idP ∧
      N11.Circ.energy x ≤ 58853230612 / 1000000000)
    (hdec : ∀ (i : Fin 13) (k : Fin 3), |p i k - Xdec i k| ≤ 5 / 10 ^ 16)
    (hpx : ∀ (i : Fin 13) (k : Fin 3), p (sigX i) k = sgnX k * p i k)
    (hpy : ∀ (i : Fin 13) (k : Fin 3), p (sigY i) k = sgnY k * p i k) :
    CellThomson13Sym := by
  obtain ⟨Z, hZs, hZc, hN, hcrit, hlo, hhi, hmin⟩ := cell_core G hK hR hlink hτ hne
  refine ⟨Z, hZs, hZc, ?_, hlo, hhi, hmin, ?_, ?_⟩
  · -- the coordinates
    intro i k
    have h1 := hN.close i i.isLt
    have h2 := sq_le_dot_self (fun k => toN Z i k - p i k) k.isLt
    rw [toN_apply] at h2
    have h3 : |Z i k - p i k| ≤ 5 / 10 ^ 11 := abs_le_of_sq_le_sq (by norm_num at h1 ⊢; linarith) (by norm_num)
    have h4 := hdec i k
    have h5 := abs_sub_le (Z i k) (p i k) (Xdec i k)
    have h6 : (5 : ℝ) / 10 ^ 11 + 5 / 10 ^ 16 ≤ 1 / 10 ^ 10 := by norm_num
    linarith
  · exact mirror_of_unique G hK sgnX_sq (σ := sigXe) hpx hZs hN hcrit
  · exact mirror_of_unique G hK sgnY_sq (σ := sigYe) hpy hZs hN hcrit

end Sym

end N13.Analytic

namespace N13

open N13.Local N13.Analytic

/-- **The cell theorem for 13 points with the symmetry, from its computational statements.** -/
theorem cellThomson13Sym_of {p a b c : ℕ → ℕ → ℝ} {K : Consts} (G : G7 p a b c K) (hK : N13.Analytic.CK K)
    {τ : ℕ → ℕ → ℝ} (hR : N13.Analytic.CellHyp τ)
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 44)
    (hτ : ∀ i j, i < j → j < 13 →
      ((i, j) ∈ edges → 201 / 1000 ≤ τ i j ∧ τ i j ≤ 672 / 1000) ∧ ((i, j) ∉ edges → τ i j ≤ -1 / 1000))
    (hne : ∃ x : Fin 13 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) ∧
      N11.Circ.InCell 13 N13.Cell.patIv x N13.Analytic.idP ∧ N11.Circ.energy x ≤ 58853230612 / 1000000000)
    (hdec : ∀ (i : Fin 13) (k : Fin 3), |p i k - Xdec i k| ≤ 5 / 10 ^ 16)
    (hpx : ∀ (i : Fin 13) (k : Fin 3), p (sigX i) k = sgnX k * p i k)
    (hpy : ∀ (i : Fin 13) (k : Fin 3), p (sigY i) k = sgnY k * p i k) :
    CellThomson13Sym :=
  N13.Analytic.cellThomson13Sym_of G hK hR hlink hτ hne hdec hpx hpy

/-- **The theorem for 13 points with the symmetry, from the theorem of the cell with the symmetry and the route.**
The proof is that of `thomson13_of`; the configuration is the minimizer of the cell, so that it keeps its
symmetry. -/
theorem thomson13Sym_of (hR : Route) (hC : CellThomson13Sym) : Thomson13Sym := by
  obtain ⟨X, hXs, hXc, hXd, hlo, hhi, hmin, hmir⟩ := hC
  refine ⟨X, hXs, injective_of_inCell hXs hXc, hXd, hlo, hhi, ?_, hmir⟩
  intro x hx hinj
  by_cases hE : energy x ≤ Ehi
  · -- the configuration lies in the cell with some numbering
    have hE' : N11.Circ.energy (toE x) ≤ 58853230612 / 1000000000 := by
      rw [circ_energy_toE, ← Ehi_eq]
      exact hE
    obtain ⟨q, hq, hin⟩ := hR (toE x) (norm_toE x hx) (injective_toE x hinj) hE'
    -- the numbering as a permutation
    have hqinj : Function.Injective (fun i : Fin 13 => q i.val) := by
      intro i j e
      exact Fin.ext (hq i.val j.val i.isLt j.isLt e)
    have hqbij : Function.Bijective (fun i : Fin 13 => q i.val) := Finite.injective_iff_bijective.mp hqinj
    let σ : Equiv.Perm (Fin 13) := Equiv.ofBijective _ hqbij
    have hσ : ∀ i : Fin 13, σ i = q i.val := fun i => rfl
    let y : Fin 13 → Fin 3 → ℝ := fun i => x (σ i)
    have hy : OnSphere y := fun i => hx (σ i)
    have hyc : InCell y := by
      refine inCell_of_pat ?_
      intro a b hab hb
      have ha : a < 13 := lt_trans hab hb
      have h := hin a b hab hb
      have ea : toE y (idP a) = toE x (q a) := by
        show WithLp.toLp 2 (x (σ (idP a))) = WithLp.toLp 2 (x (q a))
        rw [hσ, idP_val ha]
      have eb : toE y (idP b) = toE x (q b) := by
        show WithLp.toLp 2 (x (σ (idP b))) = WithLp.toLp 2 (x (q b))
        rw [hσ, idP_val hb]
      rw [ea, eb]
      exact h
    have hEy : energy y = energy x := energy_comp_perm x σ
    obtain ⟨h1, h2⟩ := hmin y hy hyc
    refine ⟨by rw [← hEy]; exact h1, fun heq => ?_⟩
    obtain ⟨U, hU, hUy⟩ := h2 (by rw [hEy]; exact heq)
    refine ⟨U, hU, σ.symm, fun i => ?_⟩
    have := hUy (σ.symm i)
    show x i = U.mulVec (X (σ.symm i))
    rw [← this]
    show x i = x (σ (σ.symm i))
    rw [Equiv.apply_symm_apply]
  · -- more energy than the upper end of the interval
    have hgt : Ehi < energy x := not_le.mp hE
    exact ⟨by linarith, fun heq => by linarith⟩

end N13
