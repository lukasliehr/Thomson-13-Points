module

public import N13.Cell.PatKernel
public import N13.Statement
public import N11.ParallelResearch1.Circ.Cell

/-!
# The cell of the pattern of the candidate for 13 points: the table of intervals and the list of the statement

* `patG_edges`: the bits of `patG` are the pairs of the list `N13.edges` of the statement.
* `patIv_edge`, `patIv_far`: the intervals of the cell `patIv`; `ivE_lo`, `ivE_hi`, `ivF_lo`, `ivF_hi`: their ends.
* `tauMargin_sound`: the centres of a table that passes `tauMarginB` lie in `[201/1000, 672/1000]` on the pairs of
  the pattern and are at most `-1/1000` on the other pairs.
-/

@[expose] public section

namespace N13.Cell

open Finset CAP CAP.Wsos N11.Circ

/-- The bits of `patG` are the pairs of the list of the statement. -/
theorem patG_edges : ∀ b, b < 13 → ∀ a, a < b → (tbit patG (Nat.add (pairs b) a) = true ↔ (a, b) ∈ N13.edges) := by
  decide +kernel

theorem patIv_edge {a b : ℕ} (hab : a < b) (hb : b < 13) (he : (a, b) ∈ N13.edges) : patIv a b = ivE := by
  unfold patIv
  rw [(patG_edges b hb a hab).mpr he]
  rfl

theorem patIv_far {a b : ℕ} (hab : a < b) (hb : b < 13) (he : (a, b) ∉ N13.edges) : patIv a b = ivF := by
  unfold patIv
  have h : tbit patG (Nat.add (pairs b) a) = false := Bool.eq_false_iff.mpr (mt (patG_edges b hb a hab).mp he)
  rw [h]
  rfl

theorem ivE_lo : ivE.lo = 1 / 10 := by
  unfold Ival.lo ivE
  norm_num

theorem ivE_hi : ivE.hi = 773 / 1000 := by
  unfold Ival.hi ivE
  norm_num

theorem ivF_lo : ivF.lo = -1 := by
  unfold Ival.lo ivF
  norm_num

theorem ivF_hi : ivF.hi = 1 / 10 := by
  unfold Ival.hi ivF
  norm_num

/-- **The margins of the centres.** -/
theorem tauMargin_sound {T : ℕ} (h : tauMarginB T = true) {a b : ℕ} (hab : a < b) (hb : b < 13) :
    ((a, b) ∈ N13.edges → (201 : ℝ) / 1000 ≤ tauV T 24 a b ∧ tauV T 24 a b ≤ 672 / 1000)
      ∧ ((a, b) ∉ N13.edges → tauV T 24 a b ≤ -1 / 1000) := by
  have h1 := (allN_iff _ _).mp ((allN_iff _ _).mp h b hb) a hab
  have h24 : ((16777216 : ℕ) : ℝ) = 2 ^ 24 := by norm_num
  constructor
  · intro he
    rw [(patG_edges b hb a hab).mpr he, cond_true, Bool.and_eq_true] at h1
    have r2 := qle_sound h1.1 (by norm_num) (by norm_num)
    have r3 := qle_sound h1.2 (by norm_num) (by norm_num)
    rw [h24] at r2 r3
    unfold tauV
    constructor
    · refine le_trans (le_of_eq ?_) r2
      norm_num
    · refine le_trans r3 (le_of_eq ?_)
      norm_num
  · intro he
    have hf : tbit patG (Nat.add (pairs b) a) = false := Bool.eq_false_iff.mpr (mt (patG_edges b hb a hab).mp he)
    rw [hf, cond_false] at h1
    have r2 := qle_sound h1 (by norm_num) (by norm_num)
    rw [h24] at r2
    unfold tauV
    refine le_trans r2 (le_of_eq ?_)
    norm_num

end N13.Cell
