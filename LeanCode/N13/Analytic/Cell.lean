module

public import N13.Analytic.Exist
public import N13.Analytic.Close
public import N13.Cell.Pat

/-!
# The cell theorem for 13 points, analytic part: the theorem of the cover in the form of the statement (row A11)

The certificates of the cover are stated for configurations `x : Fin 13 → EuclideanSpace ℝ (Fin 3)` with the energy
`N11.Circ.energy`, a numbering `q : ℕ → Fin 13` of the points and the cell as a table of intervals
(`N11.Circ.InCell 13 iv x q`). The statement uses coordinates, the list `N13.edges` and no numbering.

* `toE`, `ofE`: the points of Euclidean space with the coordinates of a configuration, and back; `inner_toE`,
  `norm_toE`, `injective_toE`, `circ_energy_toE`: the hypotheses and the energy in the two forms;
* `idP`: the numbering of the points by themselves; `clsOf_idP`: the class of a point is its number;
* `inCell_pat`, `inCell_of_pat`: the cell of the statement (`N13.InCell`) is the cell `N13.Cell.patIv` of the
  kernel with the numbering `idP`;
* `CellHyp τ`: the theorem of the cover with the inner certificate, as a hypothesis about a table of centres `τ`:
  on the cell and for energy at most `Ehi`, the energy minus `(3/1000) ∑ (t_ij - τ_ij)²` exceeds `Elo`;
* `cell_confine`: a configuration of the cell with energy at most `Ehi` has energy above `Elo` and
  `∑_{a<b} (<x_a, x_b> - τ_ab)² < 1/30000`;
* `Margin p`: the inner products of the reference configuration keep a distance of `1/10` from the ends of the
  cell; `margin_of_link`: this follows from the same property of the centres and the link;
* `near_cell`: a configuration of the sphere whose points lie within `√(81/100000)` of those of the reference
  configuration is in the cell. So the normalized reference configuration is in the cell (`phat_near`), and a
  minimizer of the cell near the reference configuration is a local minimizer among all configurations.

The file takes the place of `N11/Analytic/Route.lean`: there the theorem of the route gives a relabelling, and here
the cell fixes the numbering.
-/

@[expose] public section

namespace N13.Analytic

open Finset N13.Local

/-! ## Euclidean space -/

/-- The points of Euclidean space with the coordinates of a configuration. -/
noncomputable def toE (x : Fin 13 → Fin 3 → ℝ) (i : Fin 13) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (x i)

theorem inner_toE (x : Fin 13 → Fin 3 → ℝ) (i j : Fin 13) : inner ℝ (toE x i) (toE x j) = ∑ k, x i k * x j k := by
  unfold toE
  simp [PiLp.inner_apply, mul_comm]

theorem norm_toE_sq (x : Fin 13 → Fin 3 → ℝ) (i : Fin 13) : ‖toE x i‖ ^ 2 = ∑ k, x i k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem norm_toE_sub_sq (x : Fin 13 → Fin 3 → ℝ) (i j : Fin 13) :
    ‖toE x i - toE x j‖ ^ 2 = ∑ k, (x i k - x j k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem norm_toE (x : Fin 13 → Fin 3 → ℝ) (hx : OnSphere x) (i : Fin 13) : ‖toE x i‖ = 1 := by
  have h := norm_toE_sq x i
  rw [hx i] at h
  have h0 := norm_nonneg (toE x i)
  nlinarith [sq_nonneg (‖toE x i‖ - 1)]

theorem onSphere_of_norm (x : Fin 13 → Fin 3 → ℝ) (h : ∀ i, ‖toE x i‖ = 1) : OnSphere x := by
  intro i
  rw [← norm_toE_sq, h i]
  norm_num

theorem injective_toE (x : Fin 13 → Fin 3 → ℝ) (hx : Function.Injective x) : Function.Injective (toE x) := by
  intro i j hij
  exact hx (WithLp.toLp_injective 2 hij)

theorem circ_energy_toE (x : Fin 13 → Fin 3 → ℝ) : N11.Circ.energy (toE x) = energy x := by
  unfold N11.Circ.energy energy
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← norm_toE_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The configuration of the statement with the coordinates of points of Euclidean space. -/
noncomputable def ofE (x : Fin 13 → EuclideanSpace ℝ (Fin 3)) : Fin 13 → Fin 3 → ℝ := fun i k => x i k

theorem toE_ofE (x : Fin 13 → EuclideanSpace ℝ (Fin 3)) : toE (ofE x) = x := by
  funext i
  unfold toE ofE
  rfl

/-! ## The numbering of the points by themselves -/

/-- The point with the number `a`. -/
def idP (a : ℕ) : Fin 13 := ⟨a % 13, Nat.mod_lt a (by norm_num)⟩

theorem idP_val {a : ℕ} (ha : a < 13) : ((idP a : Fin 13) : ℕ) = a := Nat.mod_eq_of_lt ha

theorem idP_fin (i : Fin 13) : idP i.val = i := Fin.ext (idP_val i.isLt)

theorem idP_inj : N11.Circ.InjOn' idP 13 := by
  intro a b ha hb h
  have h' := congrArg Fin.val h
  rw [idP_val ha, idP_val hb] at h'
  exact h'

theorem clsOf_idP (i : Fin 13) : N11.Circ.clsOf idP 13 i = i.val := by
  have h := N11.Circ.clsOf_chosen idP_inj i.isLt
  rw [idP_fin] at h
  exact h

/-! ## The cell in its two forms -/

theorem inner_ge_neg_one {x : Fin 13 → Fin 3 → ℝ} (hx : OnSphere x) (i j : Fin 13) : -1 ≤ ∑ k, x i k * x j k := by
  have h0 : 0 ≤ ∑ k, (x i k + x j k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have e : ∀ k, (x i k + x j k) ^ 2 = x i k ^ 2 + x j k ^ 2 + 2 * (x i k * x j k) := fun k => by ring
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_add_distrib, hx i, hx j, ← mul_sum] at h0
  linarith

/-- A configuration of the sphere in the cell of the statement is in the cell `patIv` with the numbering `idP`. -/
theorem inCell_pat {x : Fin 13 → Fin 3 → ℝ} (hx : OnSphere x) (hc : InCell x) :
    N11.Circ.InCell 13 N13.Cell.patIv (toE x) idP := by
  intro a b hab hb
  have ha : a < 13 := lt_trans hab hb
  have hlt : idP a < idP b := by
    rw [Fin.lt_def, idP_val ha, idP_val hb]
    exact hab
  have h := hc (idP a) (idP b) hlt
  rw [idP_val ha, idP_val hb] at h
  rw [inner_toE]
  by_cases he : (a, b) ∈ edges
  · rw [N13.Cell.patIv_edge hab hb he, N13.Cell.ivE_lo, N13.Cell.ivE_hi]
    exact h.1 he
  · rw [N13.Cell.patIv_far hab hb he, N13.Cell.ivF_lo, N13.Cell.ivF_hi]
    exact ⟨inner_ge_neg_one hx _ _, h.2 he⟩

/-- A configuration in the cell `patIv` with the numbering `idP` is in the cell of the statement. -/
theorem inCell_of_pat {x : Fin 13 → Fin 3 → ℝ} (h : N11.Circ.InCell 13 N13.Cell.patIv (toE x) idP) : InCell x := by
  intro i j hij
  have h1 := h i.val j.val hij j.isLt
  rw [idP_fin, idP_fin, inner_toE] at h1
  constructor
  · intro he
    rw [N13.Cell.patIv_edge hij j.isLt he, N13.Cell.ivE_lo, N13.Cell.ivE_hi] at h1
    exact h1
  · intro he
    rw [N13.Cell.patIv_far hij j.isLt he, N13.Cell.ivF_hi] at h1
    exact h1.2

/-! ## The theorem of the cover as a hypothesis -/

/-- **The theorem of the cover with the inner certificate**, for a table of centres `τ`: for a configuration of the
cell of the pattern with energy at most `58.853230612`, the energy minus `(3/1000) ∑ (t_ij - τ_ij)²` exceeds
`58.853230512`. -/
def CellHyp (τ : ℕ → ℕ → ℝ) : Prop :=
  ∀ x : Fin 13 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) → Function.Injective x →
    N11.Circ.InCell 13 N13.Cell.patIv x idP → N11.Circ.energy x ≤ 58853230612 / 1000000000 →
      (58853230512 : ℝ) / 1000000000 < N11.Circ.energy x
        - 3 / 1000 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (x i) (x j)
          - τ (min (N11.Circ.clsOf idP 13 i) (N11.Circ.clsOf idP 13 j))
              (max (N11.Circ.clsOf idP 13 i) (N11.Circ.clsOf idP 13 j))) ^ 2

theorem Elo_eq : Elo = 58853230512 / 1000000000 := by
  unfold Elo
  norm_num

theorem Ehi_eq : Ehi = 58853230612 / 1000000000 := by
  unfold Ehi
  norm_num

/-- **The confinement from the theorem of the cover.** -/
theorem cell_confine {τ : ℕ → ℕ → ℝ} (hR : CellHyp τ) {x : Fin 13 → Fin 3 → ℝ} (hx : OnSphere x) (hc : InCell x)
    (hE : energy x ≤ Ehi) :
    Elo < energy x ∧ sumP (fun a b => (dot (toN x a) (toN x b) - τ a b) ^ 2) < 1 / 30000 := by
  have hinj := cell_injective hx hc
  rw [Ehi_eq] at hE
  have hE' : N11.Circ.energy (toE x) ≤ 58853230612 / 1000000000 := by rw [circ_energy_toE]; exact hE
  have h := hR (toE x) (norm_toE x hx) (injective_toE x hinj) (inCell_pat hx hc) hE'
  rw [circ_energy_toE] at h
  have h3 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (inner ℝ (toE x i) (toE x j)
        - τ (min (N11.Circ.clsOf idP 13 i) (N11.Circ.clsOf idP 13 j))
            (max (N11.Circ.clsOf idP 13 i) (N11.Circ.clsOf idP 13 j))) ^ 2
      = sumP (fun a b => (dot (toN x a) (toN x b) - τ a b) ^ 2) := by
    rw [← sumP_eq_fin]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    have hab : a < b := (mem_filter.mp hb).2
    rw [clsOf_idP a, clsOf_idP b, min_eq_left (show (a : ℕ) ≤ b from le_of_lt hab),
      max_eq_right (show (a : ℕ) ≤ b from le_of_lt hab), inner_toE, dot_toN]
  rw [h3] at h
  have h0 : 0 ≤ sumP (fun a b => (dot (toN x a) (toN x b) - τ a b) ^ 2) := sumP_nonneg fun i j _ _ => sq_nonneg _
  rw [Elo_eq]
  constructor <;> linarith

/-! ## The margin of the reference configuration in the cell -/

/-- The inner products of the reference configuration keep a distance of `1/10` from the ends of the cell. -/
def Margin (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, i < j → j < 13 →
    ((i, j) ∈ edges → 1 / 5 ≤ dot (p i) (p j) ∧ dot (p i) (p j) ≤ 673 / 1000)
      ∧ ((i, j) ∉ edges → dot (p i) (p j) ≤ 0)

theorem term_le_sumP {F : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j < 13 → 0 ≤ F i j) {i j : ℕ} (hij : i < j) (hj : j < 13) :
    F i j ≤ sumP F := by
  unfold sumP
  have hi : i < 13 := lt_trans hij hj
  have h0 : ∀ a ∈ range 13, ∀ b ∈ range 13, 0 ≤ (if a < b then F a b else 0) := by
    intro a _ b hb
    by_cases hab : a < b
    · rw [if_pos hab]
      exact h a b hab (mem_range.mp hb)
    · rw [if_neg hab]
  have h1 : (if i < j then F i j else 0) ≤ ∑ b ∈ range 13, if i < b then F i b else 0 :=
    single_le_sum (f := fun b => if i < b then F i b else 0) (fun b hb => h0 i (mem_range.mpr hi) b hb)
      (mem_range.mpr hj)
  have h2 : (∑ b ∈ range 13, if i < b then F i b else 0)
      ≤ ∑ a ∈ range 13, ∑ b ∈ range 13, if a < b then F a b else 0 :=
    single_le_sum (f := fun a => ∑ b ∈ range 13, if a < b then F a b else 0)
      (fun a ha => sum_nonneg fun b hb => h0 a ha b hb) (mem_range.mpr hi)
  rw [if_pos hij] at h1
  exact le_trans h1 h2

/-- **The margin of the reference configuration** from that of the centres and the link. -/
theorem margin_of_link {p τ : ℕ → ℕ → ℝ}
    (hτ : ∀ i j, i < j → j < 13 →
      ((i, j) ∈ edges → 201 / 1000 ≤ τ i j ∧ τ i j ≤ 672 / 1000) ∧ ((i, j) ∉ edges → τ i j ≤ -1 / 1000))
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 44) : Margin p := by
  intro i j hij hj
  have h1 := term_le_sumP (F := fun a b => (dot (p a) (p b) - τ a b) ^ 2) (fun _ _ _ _ => sq_nonneg _) hij hj
  have h2 : |dot (p i) (p j) - τ i j| ≤ 1 / 1000 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 44 ≤ (1 / 1000) ^ 2 := by norm_num
    exact le_trans (le_trans h1 hlink) h3
  obtain ⟨h4, h5⟩ := abs_le.mp h2
  obtain ⟨m1, m2⟩ := hτ i j hij hj
  constructor
  · intro he
    obtain ⟨m3, m4⟩ := m1 he
    constructor <;> linarith
  · intro he
    have := m2 he
    linarith

section Near

variable {p a b c : ℕ → ℕ → ℝ} {K : Consts}

/-- **A configuration of the sphere near the reference configuration lies in the cell.** -/
theorem near_cell (G : G7 p a b c K) (hK : CK K) (hM : Margin p) {w : ℕ → ℕ → ℝ}
    (hw : ∀ i, i < 13 → dot (w i) (w i) = 1)
    (hn : ∀ i, i < 13 → dot (fun k => w i k - p i k) (fun k => w i k - p i k) ≤ 81 / 100000) : InCell (ofN w) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  rw [dot_ofN w i j]
  have ed : dot (w i) (w j) - dot (p i) (p j)
      = dot (fun k => w i k - p i k) (w j) + dot (p i) (fun k => w j k - p j k) := by
    simp only [dot_eq]
    ring
  have h1 := dot_sq_le (fun k => w i k - p i k) (w j)
  rw [hw j hj, mul_one] at h1
  have h2 := dot_sq_le (p i) (fun k => w j k - p j k)
  have h3 := norm_hi G hK hi
  have h4 : dot (p i) (p i) * dot (fun k => w j k - p j k) (fun k => w j k - p j k) ≤ 101 / 100 * (81 / 100000) :=
    mul_le_mul h3 (hn j hj) (dot_self_nonneg _) (by norm_num)
  have e29 : ((29 : ℝ) / 1000) ^ 2 = 841 / 1000000 := by norm_num
  have a1 : |dot (fun k => w i k - p i k) (w j)| ≤ 29 / 1000 :=
    abs_le_of_sq_le_sq (by rw [e29]; linarith [hn i hi]) (by norm_num)
  have a2 : |dot (p i) (fun k => w j k - p j k)| ≤ 29 / 1000 :=
    abs_le_of_sq_le_sq (by rw [e29]; linarith) (by norm_num)
  have hd : |dot (w i) (w j) - dot (p i) (p j)| ≤ 58 / 1000 := by
    rw [ed]
    have := abs_add_le (dot (fun k => w i k - p i k) (w j)) (dot (p i) (fun k => w j k - p j k))
    linarith
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  obtain ⟨m1, m2⟩ := hM i j hij hj
  constructor
  · intro he
    obtain ⟨m3, m4⟩ := m1 he
    constructor <;> linarith
  · intro he
    have := m2 he
    linarith

/-- The normalized reference configuration is near the reference configuration. -/
theorem phat_near (G : G7 p a b c K) (hK : CK K) {i : ℕ} (hi : i < 13) :
    dot (fun k => phat p i k - p i k) (fun k => phat p i k - p i k) ≤ 81 / 100000 := by
  have hn := nrm_pos G hK hi
  have hn2 := nrm_sq G hK hi
  have hn1 := nrm_sub_one G hK hi
  have hnu := hK.nu1
  have e1 : (fun k => phat p i k - p i k) = fun k => (1 / nrm p i - 1) * p i k := by
    funext k
    unfold phat
    field_simp
  rw [e1, dot_smul_smul, ← hn2]
  have e2 : (1 / nrm p i - 1) * (1 / nrm p i - 1) * nrm p i ^ 2 = (1 - nrm p i) ^ 2 := by
    field_simp
  rw [e2]
  have h5 : (1 - nrm p i) ^ 2 ≤ (1 / 10 ^ 17) ^ 2 := by
    rw [← sq_abs, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hn1 hnu) 2
  exact le_trans h5 (by norm_num)

end Near

end N13.Analytic
