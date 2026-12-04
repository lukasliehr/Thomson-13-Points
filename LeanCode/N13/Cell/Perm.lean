module

public import N11.ParallelResearch1.Circ.Cell
public import N13.Cell.PermKernel

/-!
# Cells of labelled points under a relabelling: soundness of the checks

* `permOk_sound`: the list maps the labels below `N` to distinct labels below `N`;
* `injOn_perm`: a numbering of distinct points, read with the labels `g`, numbers distinct points;
* `inCell_perm`: if the points numbered by `p` lie in the cell `f` and `ivsSubPerm N f d g` holds, then the points
  numbered by `a ↦ p (g a)` lie in the cell `d`.

So a certificate for the cell `d`, whose theorem holds for every numbering, gives its bound on the cell `f`.
-/

@[expose] public section

namespace N13.Cell

open Finset CAP CAP.Wsos N11.Circ

theorem permOk_sound {N : ℕ} {g : List ℕ} (h : permOk N g = true) :
    (∀ a, a < N → gAt g a < N) ∧ (∀ a b, a < b → b < N → gAt g a ≠ gAt g b) := by
  unfold permOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a ha => ?_, fun a b hab hb => ?_⟩
  · have := (allN_iff _ _).mp h1 a ha
    rw [Nat.blt_eq] at this
    exact this
  · have := (allN_iff _ _).mp ((allN_iff _ _).mp h2 b hb) a hab
    intro e
    have e' : Nat.beq (gAt g a) (gAt g b) = true := by
      rw [e]
      exact Nat.beq_refl _
    rw [e'] at this
    exact absurd this (by decide)

theorem perm_ne {N : ℕ} {g : List ℕ} (h : permOk N g = true) {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    gAt g a ≠ gAt g b := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1
  · exact (permOk_sound h).2 a b h1 hb
  · exact fun e => (permOk_sound h).2 b a h1 ha e.symm

section

variable {M : ℕ} {x : Fin M → EuclideanSpace ℝ (Fin 3)} {p : ℕ → Fin M}

/-- A numbering of distinct points, read with the labels of a relabelling, numbers distinct points. -/
theorem injOn_perm {N : ℕ} {g : List ℕ} (h : permOk N g = true) (hp : InjOn' p N) :
    InjOn' (fun a => p (gAt g a)) N := by
  intro a b ha hb e
  by_contra hab
  exact perm_ne h ha hb hab (hp _ _ ((permOk_sound h).1 a ha) ((permOk_sound h).1 b hb) e)

/-- **A cell under a relabelling.** -/
theorem inCell_perm {N : ℕ} {f d : ℕ → ℕ → Ival} {g : List ℕ} (hg : permOk N g = true)
    (h : ivsSubPerm N f d g = true) (hf : InCell N f x p) : InCell N d x (fun a => p (gAt g a)) := by
  intro a b hab hb
  have ha : a < N := lt_trans hab hb
  have hga := (permOk_sound hg).1 a ha
  have hgb := (permOk_sound hg).1 b hb
  have hne := perm_ne hg ha hb (ne_of_lt hab)
  have hc := (allN_iff _ _).mp ((allN_iff _ _).mp h b hb) a hab
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have e : Nat.blt (gAt g a) (gAt g b) = true := by rw [Nat.blt_eq]; exact hlt
    rw [e] at hc
    have hs := subIv_sound hc
    have hin := hf _ _ hlt hgb
    exact ⟨le_trans hs.1 hin.1, le_trans hin.2 hs.2⟩
  · have e : Nat.blt (gAt g a) (gAt g b) = false := by
      cases hb' : Nat.blt (gAt g a) (gAt g b) with
      | false => rfl
      | true => rw [Nat.blt_eq] at hb'; omega
    rw [e] at hc
    have hs := subIv_sound hc
    have hin := hf _ _ hgt hga
    rw [real_inner_comm] at hin
    exact ⟨le_trans hs.1 hin.1, le_trans hin.2 hs.2⟩

end

end N13.Cell
