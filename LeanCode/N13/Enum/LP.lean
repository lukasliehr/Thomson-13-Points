module

public import N11.ParallelResearch1.Circ.LP

/-!
# The linear programming bound with a slack, for a threshold

`lp_top` is `N11.Circ.lp_top` with a threshold `T0` in place of the number `73/100` of eleven points; the proof is
the same. Let `H` be a function with `0 ≤ ∑ i j, (H ⟨x_i, x_j⟩ - h0)` for the unit vectors `x` (for an expansion in
the kernels of the circle this is `N11.Circ.lp_psd`), with `H ≤ (2 - 2 t) ^ (-1/2)` on `[-1, T1]` and
`H + c ≤ (2 - 2 t) ^ (-1/2)` on `[T0, T1]`. If a pair with inner product above `T1` alone has an energy above `Et`,
and `Et < (N² h0 - N H(1)) / 2 + c`, then every configuration of `N` distinct unit vectors with Coulomb energy at
most `Et` has all inner products below `T0`: the sum of `H` over the pairs is at least `(N² h0 - N H(1)) / 2`, every
pair has a slack `(2 - 2 t) ^ (-1/2) - H ≥ 0`, and a pair in `[T0, T1]` has a slack of at least `c`.
-/

@[expose] public section

namespace N13.Enum

open Finset CAP CAP.Wsos N11.Circ

section Points

variable {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)}

/-- **The linear programming bound with a slack: the inner products of a configuration of small energy are below
`T0`.** -/
theorem lp_top (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) {H : ℝ → ℝ} {h0 c T0 T1 Et : ℝ}
    (hpsd : 0 ≤ ∑ i, ∑ j, (H (inner ℝ (x i) (x j)) - h0))
    (hS1 : ∀ t, -1 ≤ t → t ≤ T1 → H t ≤ 1 / Real.sqrt (2 - 2 * t))
    (hS2 : ∀ t, T0 ≤ t → t ≤ T1 → H t + c ≤ 1 / Real.sqrt (2 - 2 * t))
    (hT1 : T1 < 1) (hfT : Et < 1 / Real.sqrt (2 - 2 * T1))
    (hbud : Et < ((N : ℝ) ^ 2 * h0 - N * H 1) / 2 + c) (hE : energy x ≤ Et) :
    ∀ i j, i ≠ j → inner ℝ (x i) (x j) < T0 := by
  -- the terms of the energy
  have hpos : ∀ i j : Fin N, i ≠ j → 0 < ‖x i - x j‖ := fun i j hij =>
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hij (hinj e))
  have hterm : ∀ i j : Fin N, i < j → 1 / ‖x i - x j‖ ≤ energy x := by
    intro i j hij
    unfold energy
    have h1 : 1 / ‖x i - x j‖ ≤ ∑ j' ∈ univ.filter (fun j' => i < j'), 1 / ‖x i - x j'‖ :=
      single_le_sum (f := fun j' => 1 / ‖x i - x j'‖) (fun j' _ => by positivity) (mem_filter.mpr ⟨mem_univ j, hij⟩)
    have h2 : ∑ j' ∈ univ.filter (fun j' => i < j'), 1 / ‖x i - x j'‖
        ≤ ∑ i', ∑ j' ∈ univ.filter (fun j' => i' < j'), 1 / ‖x i' - x j'‖ :=
      single_le_sum (f := fun i' => ∑ j' ∈ univ.filter (fun j' => i' < j'), 1 / ‖x i' - x j'‖)
        (fun i' _ => sum_nonneg fun j' _ => by positivity) (mem_univ i)
    exact le_trans h1 h2
  have hlt1 : ∀ i j : Fin N, i ≠ j → inner ℝ (x i) (x j) < 1 := by
    intro i j hij
    have h1 := hpos i j hij
    have h2 : ‖x i - x j‖ ^ 2 = 2 - 2 * inner ℝ (x i) (x j) := by
      rw [@norm_sub_sq_real, hx i, hx j]
      ring
    have h3 : 0 < ‖x i - x j‖ ^ 2 := by positivity
    linarith
  -- every inner product is at most `T1`
  have hT : ∀ i j : Fin N, i < j → inner ℝ (x i) (x j) ≤ T1 := by
    intro i j hij
    by_contra hno
    have hgt : T1 < inner ℝ (x i) (x j) := not_le.mp hno
    have h1 := hlt1 i j hij.ne
    have hs : Real.sqrt (2 - 2 * inner ℝ (x i) (x j)) < Real.sqrt (2 - 2 * T1) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hs0 : 0 < Real.sqrt (2 - 2 * inner ℝ (x i) (x j)) := Real.sqrt_pos.mpr (by linarith)
    have hf : 1 / Real.sqrt (2 - 2 * T1) < 1 / Real.sqrt (2 - 2 * inner ℝ (x i) (x j)) :=
      one_div_lt_one_div_of_lt hs0 hs
    have := hterm i j hij
    rw [← one_div_dist (hx i) (hx j)] at this
    linarith
  have hlow : ∀ i j : Fin N, -1 ≤ inner ℝ (x i) (x j) := fun i j => inner_ge_neg_one (hx i) (hx j)
  -- the sum of `H` over the pairs
  have hsym : ∀ i j : Fin N, H (inner ℝ (x i) (x j)) = H (inner ℝ (x j) (x i)) := fun i j => by
    rw [real_inner_comm]
  have hdiag : ∀ i : Fin N, H (inner ℝ (x i) (x i)) = H 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i]
    norm_num
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, H (inner ℝ (x i) (x j))
      = (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then H (inner ℝ (x i) (x j)) else 0) + N * H 1 := by
    have e : ∀ i : Fin N, ∑ j : Fin N, H (inner ℝ (x i) (x j))
        = (∑ j : Fin N, if i ≠ j then H (inner ℝ (x i) (x j)) else 0) + H 1 := by
      intro i
      rw [← hdiag i, ← add_sum_erase univ (fun j => H (inner ℝ (x i) (x j))) (mem_univ i),
        ← add_sum_erase univ (fun j => if i ≠ j then H (inner ℝ (x i) (x j)) else 0) (mem_univ i)]
      have : ∀ j ∈ univ.erase i, (if i ≠ j then H (inner ℝ (x i) (x j)) else 0) = H (inner ℝ (x i) (x j)) :=
        fun j hj => if_pos (ne_of_mem_erase hj).symm
      rw [sum_congr rfl this]
      simp
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib]
    simp
  have hpairs : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then H (inner ℝ (x i) (x j)) else 0)
      = 2 * ∑ i : Fin N, ∑ j ∈ univ.filter (fun j => i < j), H (inner ℝ (x i) (x j)) :=
    CAP.ThreePoint.sum_ne_eq_two_mul_sum_lt (fun i j => H (inner ℝ (x i) (x j))) hsym
  have hconst : ∑ _i : Fin N, ∑ _j : Fin N, h0 = (N : ℝ) ^ 2 * h0 := by
    simp
    ring
  have hHsum : ((N : ℝ) ^ 2 * h0 - N * H 1) / 2
      ≤ ∑ i : Fin N, ∑ j ∈ univ.filter (fun j => i < j), H (inner ℝ (x i) (x j)) := by
    have h1 : ∑ i : Fin N, ∑ j : Fin N, (H (inner ℝ (x i) (x j)) - h0)
        = (∑ i : Fin N, ∑ j : Fin N, H (inner ℝ (x i) (x j))) - (N : ℝ) ^ 2 * h0 := by
      rw [← hconst, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_sub_distrib]
    rw [h1, hsplit, hpairs] at hpsd
    linarith
  -- the slack of the pairs
  have hslack : ∀ i j : Fin N, i < j → H (inner ℝ (x i) (x j)) ≤ 1 / ‖x i - x j‖ := by
    intro i j hij
    rw [← one_div_dist (hx i) (hx j)]
    exact hS1 _ (hlow i j) (hT i j hij)
  intro a b hab
  by_contra hno
  have hge : T0 ≤ inner ℝ (x a) (x b) := not_lt.mp hno
  -- a pair `i < j` with inner product at least `73/100`
  obtain ⟨i, j, hij, hge'⟩ : ∃ i j : Fin N, i < j ∧ T0 ≤ inner ℝ (x i) (x j) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hge⟩
    · exact ⟨b, a, h, by rw [real_inner_comm]; exact hge⟩
  have hbig : H (inner ℝ (x i) (x j)) + c ≤ 1 / ‖x i - x j‖ := by
    rw [← one_div_dist (hx i) (hx j)]
    exact hS2 _ hge' (hT i j hij)
  have hEge : (∑ i' : Fin N, ∑ j' ∈ univ.filter (fun j' => i' < j'), H (inner ℝ (x i') (x j'))) + c ≤ energy x := by
    unfold energy
    have hd : ∀ i' : Fin N, ∀ j' ∈ univ.filter (fun j' => i' < j'),
        0 ≤ 1 / ‖x i' - x j'‖ - H (inner ℝ (x i') (x j')) := fun i' j' hj' =>
      sub_nonneg.mpr (hslack i' j' (mem_filter.mp hj').2)
    have h1 : c ≤ ∑ j' ∈ univ.filter (fun j' => i < j'), (1 / ‖x i - x j'‖ - H (inner ℝ (x i) (x j'))) := by
      have := single_le_sum (f := fun j' => 1 / ‖x i - x j'‖ - H (inner ℝ (x i) (x j'))) (hd i)
        (mem_filter.mpr ⟨mem_univ j, hij⟩)
      linarith
    have h2 : ∑ j' ∈ univ.filter (fun j' => i < j'), (1 / ‖x i - x j'‖ - H (inner ℝ (x i) (x j')))
        ≤ ∑ i' : Fin N, ∑ j' ∈ univ.filter (fun j' => i' < j'), (1 / ‖x i' - x j'‖ - H (inner ℝ (x i') (x j'))) :=
      single_le_sum (f := fun i' => ∑ j' ∈ univ.filter (fun j' => i' < j'), (1 / ‖x i' - x j'‖ - H (inner ℝ (x i') (x j'))))
        (fun i' _ => sum_nonneg (hd i')) (mem_univ i)
    have h3 : ∑ i' : Fin N, ∑ j' ∈ univ.filter (fun j' => i' < j'), (1 / ‖x i' - x j'‖ - H (inner ℝ (x i') (x j')))
        = (∑ i' : Fin N, ∑ j' ∈ univ.filter (fun j' => i' < j'), 1 / ‖x i' - x j'‖)
          - ∑ i' : Fin N, ∑ j' ∈ univ.filter (fun j' => i' < j'), H (inner ℝ (x i') (x j')) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_sub_distrib]
    linarith
  linarith

end Points

end N13.Enum
