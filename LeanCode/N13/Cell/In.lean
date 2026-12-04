module

public import N11.ParallelResearch1.Circ.Upper
public import N11.ParallelResearch1.Circ.Cell
public import N13.Cell.InKernel

/-!
# An explicit configuration in a cell: soundness

`cellOk_sound`: if the points of a list are on the unit sphere (`unitOk`) and `cellOk N pts iv` holds, then the
configuration `confOf pts N`, with its points numbered in their order, lies in the cell `iv`.
-/

@[expose] public section

namespace N13.Cell

open Finset CAP CAP.Wsos N11.Circ

theorem ptInIv_sound {p q : Pt} {I : Ival} (hp : 0 < p.d) (hq : 0 < q.d) (h : ptInIv p q I = true) :
    I.lo ≤ inner ℝ p.vec q.vec ∧ inner ℝ p.vec q.vec ≤ I.hi := by
  unfold ptInIv at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hld, hhd⟩, h1⟩, h2⟩ := h
  have h1' : I.ld * wPos p q + I.lp * (p.d * q.d) ≤ (I.ld + I.ln) * (p.d * q.d) + I.ld * wNeg p q := h1
  have h2' : (I.hd + I.hn) * (p.d * q.d) + I.hd * wNeg p q ≤ I.hd * wPos p q + I.hp * (p.d * q.d) := h2
  have h1r : (I.ld : ℝ) * wPos p q + I.lp * ((p.d : ℝ) * q.d) ≤ ((I.ld : ℝ) + I.ln) * ((p.d : ℝ) * q.d) + I.ld * wNeg p q := by
    exact_mod_cast h1'
  have h2r : ((I.hd : ℝ) + I.hn) * ((p.d : ℝ) * q.d) + I.hd * wNeg p q ≤ (I.hd : ℝ) * wPos p q + I.hp * ((p.d : ℝ) * q.d) := by
    exact_mod_cast h2'
  have hp' : (0 : ℝ) < p.d := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q.d := by exact_mod_cast hq
  have hl' : (0 : ℝ) < I.ld := by exact_mod_cast hld
  have hh' : (0 : ℝ) < I.hd := by exact_mod_cast hhd
  have hdd : (0 : ℝ) < p.d * q.d := by positivity
  have hw := one_sub_inner hp hq
  set W : ℝ := (wPos p q : ℝ) - wNeg p q with hW
  have hin : inner ℝ p.vec q.vec = 1 - W / (p.d * q.d) := by linarith
  have hWd : W / (p.d * q.d) * (p.d * q.d) = W := div_mul_cancel₀ W (ne_of_gt hdd)
  set t : ℝ := W / (p.d * q.d) with ht
  constructor
  · rw [hin]
    unfold Ival.lo
    rw [div_le_iff₀ hl']
    nlinarith [h1r, hWd, hdd, hl']
  · rw [hin]
    unfold Ival.hi
    rw [le_div_iff₀ hh']
    nlinarith [h2r, hWd, hdd, hh']

/-- **An explicit configuration in a cell.** -/
theorem cellOk_sound {N : ℕ} {pts : List Pt} {iv : ℕ → ℕ → Ival} (hu : ∀ i, i < N → unitOk (nthPt pts i) = true)
    (h : cellOk N pts iv = true) {p : ℕ → Fin N} (hp : ∀ a, a < N → ((p a : Fin N) : ℕ) = a) :
    InCell N iv (confOf pts N) p := by
  intro a b hab hb
  have ha : a < N := lt_trans hab hb
  have hc := (allN_iff _ _).mp ((allN_iff _ _).mp h b hb) a hab
  have hda : 0 < (nthPt pts a).d := by
    have := hu a ha
    unfold unitOk at this
    rw [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1
  have hdb : 0 < (nthPt pts b).d := by
    have := hu b hb
    unfold unitOk at this
    rw [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1
  have := ptInIv_sound hda hdb hc
  unfold confOf
  rw [hp a ha, hp b hb]
  exact this

end N13.Cell
