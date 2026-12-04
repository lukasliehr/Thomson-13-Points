module

public import N13.Thomson
public import N13.Analytic.Cell

/-!
# The theorem for 13 points from the theorem of the cell and the route

`Route`: every configuration of thirteen distinct unit vectors of `ℝ³` with Coulomb energy at most
`58853230612 / 10⁹` lies, with some numbering of its points, in the cell of the pattern of the candidate
(`N13.Cell.patIv`). This is the statement of the computer-assisted part outside the cell: the bound of linear
programming for the inner products, the enumeration of contact graphs, and the covers of the cells next to that of
the candidate.

`thomson13_of`: `Route` and the theorem of the cell (`N13.CellThomson13`) give `N13.Thomson13`. The minimizer `X`
of the cell is the minimizer among all configurations: a configuration `x` with energy above `Ehi` has more energy
than `X`; a configuration with energy at most `Ehi` lies in the cell after a relabelling, the relabelled
configuration has the same energy, and the theorem of the cell applies to it. No compactness argument is needed:
the theorem of the cell contains the existence of its minimizer.
-/

@[expose] public section

namespace N13

open Finset N13.Analytic

/-- **The route**: a configuration with small energy lies in the cell of the pattern with some numbering. -/
def Route : Prop :=
  ∀ x : Fin 13 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) → Function.Injective x →
    N11.Circ.energy x ≤ 58853230612 / 1000000000 →
      ∃ p : ℕ → Fin 13, N11.Circ.InjOn' p 13 ∧ N11.Circ.InCell 13 N13.Cell.patIv x p

/-- The points of a configuration of the sphere in the cell are distinct. -/
theorem injective_of_inCell {x : Fin 13 → Fin 3 → ℝ} (hx : OnSphere x) (hc : InCell x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have key : ∀ a b : Fin 13, a < b → x a = x b → False := by
    intro a b hab e
    have h1 : ∑ k, x a k * x b k = 1 := by
      rw [← hx a, e]
      exact sum_congr rfl fun k _ => by ring
    have h := hc a b hab
    by_cases he : ((a : ℕ), (b : ℕ)) ∈ edges
    · have := (h.1 he).2
      rw [h1] at this
      norm_num at this
    · have := h.2 he
      rw [h1] at this
      norm_num at this
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h hij
  · exact key j i h hij.symm

/-- **The theorem for 13 points from the theorem of the cell and the route.** -/
theorem thomson13_of (hR : Route) (hC : CellThomson13) : Thomson13 := by
  obtain ⟨X, hXs, hXc, hXd, hlo, hhi, hmin⟩ := hC
  refine ⟨X, hXs, injective_of_inCell hXs hXc, hXd, hlo, hhi, ?_⟩
  intro x hx hinj
  by_cases hE : energy x ≤ Ehi
  · -- the configuration lies in the cell with some numbering
    have hE' : N11.Circ.energy (toE x) ≤ 58853230612 / 1000000000 := by
      rw [circ_energy_toE, ← Ehi_eq]
      exact hE
    obtain ⟨p, hp, hin⟩ := hR (toE x) (norm_toE x hx) (injective_toE x hinj) hE'
    -- the numbering as a permutation
    have hpinj : Function.Injective (fun i : Fin 13 => p i.val) := by
      intro i j e
      exact Fin.ext (hp i.val j.val i.isLt j.isLt e)
    have hpbij : Function.Bijective (fun i : Fin 13 => p i.val) := Finite.injective_iff_bijective.mp hpinj
    let σ : Equiv.Perm (Fin 13) := Equiv.ofBijective _ hpbij
    have hσ : ∀ i : Fin 13, σ i = p i.val := fun i => rfl
    let y : Fin 13 → Fin 3 → ℝ := fun i => x (σ i)
    have hy : OnSphere y := fun i => hx (σ i)
    have hyc : InCell y := by
      refine inCell_of_pat ?_
      intro a b hab hb
      have ha : a < 13 := lt_trans hab hb
      have h := hin a b hab hb
      have ea : toE y (idP a) = toE x (p a) := by
        show WithLp.toLp 2 (x (σ (idP a))) = WithLp.toLp 2 (x (p a))
        rw [hσ, idP_val ha]
      have eb : toE y (idP b) = toE x (p b) := by
        show WithLp.toLp 2 (x (σ (idP b))) = WithLp.toLp 2 (x (p b))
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
