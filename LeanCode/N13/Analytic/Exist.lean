module

public import N13.Analytic.Potential
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The cell theorem for 13 points, analytic part: a minimizer exists in the cell (row A3)

`Cset` is the set of the configurations of the unit sphere in the cell of the pattern (`N13.InCell`). It is closed
and contained in a product of intervals, hence compact. In the cell every inner product of two points is at most
`773/1000` (`cell_top`), so the squared distance of two points is at least `227/500` (`cell_sep`) and the energy is
continuous on `Cset` (`continuousOn_energy`).

`exists_minimizer`: if the cell contains a configuration of the sphere, then the energy has a minimizer among the
configurations of the sphere in the cell.

The file takes the place of `N11/Analytic/Exist.lean`: there the minimizer is one among all configurations of
distinct points, and the compact set is a sublevel set of the smallest distance.
-/

@[expose] public section

namespace N13.Analytic

open Finset

/-- In the cell every inner product of two points is at most `773/1000`. -/
theorem cell_top {x : Fin 13 → Fin 3 → ℝ} (hc : InCell x) {i j : Fin 13} (hij : i < j) :
    ∑ k, x i k * x j k ≤ 773 / 1000 := by
  by_cases he : ((i : ℕ), (j : ℕ)) ∈ edges
  · exact ((hc i j hij).1 he).2
  · have := (hc i j hij).2 he
    linarith

/-- The squared distance of two points of the unit sphere. -/
theorem dist_sq_eq {x : Fin 13 → Fin 3 → ℝ} (hx : OnSphere x) (i j : Fin 13) :
    ∑ k, (x i k - x j k) ^ 2 = 2 - 2 * ∑ k, x i k * x j k := by
  have e : ∀ k, (x i k - x j k) ^ 2 = x i k ^ 2 + x j k ^ 2 - 2 * (x i k * x j k) := fun k => by ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_add_distrib, hx i, hx j, ← mul_sum]
  ring

/-- Two points of a configuration of the cell have a squared distance of at least `227/500`. -/
theorem cell_sep {x : Fin 13 → Fin 3 → ℝ} (hx : OnSphere x) (hc : InCell x) {i j : Fin 13} (hij : i ≠ j) :
    (227 : ℝ) / 500 ≤ ∑ k, (x i k - x j k) ^ 2 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [dist_sq_eq hx]
    have := cell_top hc h
    linarith
  · have e : ∑ k, (x i k - x j k) ^ 2 = ∑ k, (x j k - x i k) ^ 2 := sum_congr rfl fun k _ => by ring
    rw [e, dist_sq_eq hx]
    have := cell_top hc h
    linarith

/-- The points of a configuration of the cell are distinct. -/
theorem cell_injective {x : Fin 13 → Fin 3 → ℝ} (hx : OnSphere x) (hc : InCell x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have h1 := cell_sep hx hc hne
  rw [hij] at h1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h1
  linarith

/-- The configurations of the unit sphere in the cell of the pattern. -/
def Cset : Set (Fin 13 → Fin 3 → ℝ) := {x | OnSphere x ∧ InCell x}

theorem isClosed_Cset : IsClosed Cset := by
  have e : Cset = (⋂ i : Fin 13, {x : Fin 13 → Fin 3 → ℝ | ∑ k, x i k ^ 2 = 1}) ∩
      ⋂ i : Fin 13, ⋂ j : Fin 13, {x : Fin 13 → Fin 3 → ℝ | i < j →
        (((i : ℕ), (j : ℕ)) ∈ edges → (1 : ℝ) / 10 ≤ ∑ k, x i k * x j k ∧ ∑ k, x i k * x j k ≤ 773 / 1000)
          ∧ (((i : ℕ), (j : ℕ)) ∉ edges → ∑ k, x i k * x j k ≤ 1 / 10)} := by
    ext x
    simp only [Cset, OnSphere, InCell, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_iInter fun (i : Fin 13) => isClosed_iInter fun (j : Fin 13) => ?_)
  by_cases h : i < j
  · by_cases he : ((i : ℕ), (j : ℕ)) ∈ edges
    · have e2 : {x : Fin 13 → Fin 3 → ℝ | i < j →
          (((i : ℕ), (j : ℕ)) ∈ edges → (1 : ℝ) / 10 ≤ ∑ k, x i k * x j k ∧ ∑ k, x i k * x j k ≤ 773 / 1000)
            ∧ (((i : ℕ), (j : ℕ)) ∉ edges → ∑ k, x i k * x j k ≤ 1 / 10)}
          = {x : Fin 13 → Fin 3 → ℝ | (1 : ℝ) / 10 ≤ ∑ k, x i k * x j k} ∩
            {x : Fin 13 → Fin 3 → ℝ | ∑ k, x i k * x j k ≤ 773 / 1000} := by
        ext x
        simp [h, he]
      rw [e2]
      exact IsClosed.inter (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const)
    · have e2 : {x : Fin 13 → Fin 3 → ℝ | i < j →
          (((i : ℕ), (j : ℕ)) ∈ edges → (1 : ℝ) / 10 ≤ ∑ k, x i k * x j k ∧ ∑ k, x i k * x j k ≤ 773 / 1000)
            ∧ (((i : ℕ), (j : ℕ)) ∉ edges → ∑ k, x i k * x j k ≤ 1 / 10)}
          = {x : Fin 13 → Fin 3 → ℝ | ∑ k, x i k * x j k ≤ 1 / 10} := by
        ext x
        simp [h, he]
      rw [e2]
      exact isClosed_le (by fun_prop) continuous_const
  · have e2 : {x : Fin 13 → Fin 3 → ℝ | i < j →
        (((i : ℕ), (j : ℕ)) ∈ edges → (1 : ℝ) / 10 ≤ ∑ k, x i k * x j k ∧ ∑ k, x i k * x j k ≤ 773 / 1000)
          ∧ (((i : ℕ), (j : ℕ)) ∉ edges → ∑ k, x i k * x j k ≤ 1 / 10)} = Set.univ := by
      ext x
      simp [h]
    rw [e2]
    exact isClosed_univ

theorem isCompact_Cset : IsCompact Cset := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 13 => Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_Cset ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i k
  have h1 := hx.1 i
  have h2 : x i k ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← h1]
    exact single_le_sum (f := fun k => x i k ^ 2) (fun k _ => sq_nonneg _) (mem_univ k)
  exact abs_le.mp (abs_le_of_sq_le_sq h2 zero_le_one)

theorem continuousOn_energy : ContinuousOn (energy (N := 13)) Cset := by
  unfold energy
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj => ?_
  have hij : i ≠ j := ne_of_lt (mem_filter.mp hj).2
  refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (cell_sep hx.1 hx.2 hij))).ne'

/-- **A minimizer of the energy exists in the cell.** -/
theorem exists_minimizer {x0 : Fin 13 → Fin 3 → ℝ} (h0 : OnSphere x0) (hc0 : InCell x0) :
    ∃ X : Fin 13 → Fin 3 → ℝ, OnSphere X ∧ InCell X ∧ energy X ≤ energy x0 ∧
      ∀ x : Fin 13 → Fin 3 → ℝ, OnSphere x → InCell x → energy X ≤ energy x := by
  obtain ⟨X, hX, hmin⟩ := isCompact_Cset.exists_isMinOn ⟨x0, ⟨h0, hc0⟩⟩ continuousOn_energy
  have hmin' := isMinOn_iff.mp hmin
  exact ⟨X, hX.1, hX.2, hmin' x0 ⟨h0, hc0⟩, fun x hx hc => hmin' x ⟨hx, hc⟩⟩

end N13.Analytic
