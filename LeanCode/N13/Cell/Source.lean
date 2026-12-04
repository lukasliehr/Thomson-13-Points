module

public import N11.ParallelResearch1.Circ.Cell

/-!
# The theorems of a certificate on a cell, for distinct unit vectors

`N11.Circ.cell_of_rows` and `conf_of_rows` are stated for configurations with all inner products at most `73/100`
(`N11.Circ.Sep`), the bound of linear programming for eleven points. Their proofs use only that the points are
distinct unit vectors. The cell of the pattern of the candidate for 13 points reaches up to `773/1000`, so the
theorems are stated here with these two hypotheses; the proofs are those of `N11/ParallelResearch1/Circ/Cell.lean`.

* `cell_of_rows`: the Coulomb energy exceeds the target on the cell of a certificate with `N` classes of one point;
* `conf_of_rows`: for a certificate with the polynomials `pen = (cn / cd) (t - τ)²`, the energy minus
  `(cn / cd) ∑ (t_ij - τ_ij)²` exceeds the target on its cell.
-/

@[expose] public section

namespace N13.Cell

open Finset CAP CAP.Wsos N11.Circ

variable {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)} {p : ℕ → Fin N}

/-- A configuration of distinct unit vectors in the cell of a certificate with `N` classes of one point is in its
domain. -/
theorem inSource2_of_cell {q : ℕ} {C : Cert} {Dm : Dom} (h : onesOk N q C Dm = true) (hu : ∀ i, ‖x i‖ = 1)
    (hinj : Function.Injective x) (hp : InjOn' p N) (hin : InCell N Dm.iv x p) :
    InSource2 q C Dm (clsOf p N) x := by
  obtain ⟨hq, h1, h0, hcuts⟩ := onesOk_sound h
  have hN0 : C.n N = 0 := h0 N le_rfl hq
  have L := labelling_of hp hq h1 (by rw [hN0, Nat.zero_add]) (fun c hc hc' => h0 c hc.le hc')
  have hlt := clsOf_lt_all L hq hN0
  refine ⟨L, hu, hinj, ?_, ?_⟩
  · intro i j hij hle
    have ei := clsOf_lt (hlt i)
    have ej := clsOf_lt (hlt j)
    have hne : clsOf p N i ≠ clsOf p N j := fun e => hij (by rw [← ei, ← ej, e])
    have hl : clsOf p N i < clsOf p N j := lt_of_le_of_ne hle hne
    have := hin _ _ hl (hlt j)
    rw [ei, ej] at this
    exact this
  · intro i j l _ _ _ g' hg'
    rw [hcuts] at hg'
    simp [findCuts] at hg'

/-- **The energy on the cell of a certificate.** -/
theorem cell_of_rows {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq : ℕ}
    {l : List (List Sign2)} (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hmin : Minorant2 P C Dm sP (signOfRows l)) (hpen : pensZeroR l = true)
    (hb : boundOk2 P C xs sP M tp tq = true) (hones : onesOk N P.q C Dm = true) (hu : ∀ i, ‖x i‖ = 1)
    (hinj : Function.Injective x) (hp : InjOn' p N) (hin : InCell N Dm.iv x p) : EnergyGt tp tq x :=
  coulomb2_gt_rows H hdom hmin hpen hb (inSource2_of_cell hones hu hinj hp hin)

/-- **The penalized energy on the cell of a certificate.** With the polynomials `pen = (cn / cd) (t - τ)²`, the
energy minus `(cn / cd) ∑ (t_ij - τ_ij)²` exceeds `tp / tq`; the centre `τ_ij` is that of the numbers of the two
points. -/
theorem conf_of_rows {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq cn cd tb T : ℕ}
    {l : List (List Sign2)} (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hmin : Minorant2 P C Dm sP (signOfRows l)) (hb : boundOk2 P C xs sP M tp tq = true)
    (hones : onesOk N P.q C Dm = true) (hpens : pensAre N cn cd tb T sP l = true) (hu : ∀ i, ‖x i‖ = 1)
    (hinj : Function.Injective x) (hp : InjOn' p N) (hin : InCell N Dm.iv x p) :
    (tp : ℝ) / tq < energy x - (cn : ℝ) / cd * ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      (inner ℝ (x i) (x j)
        - tauV T tb (min (clsOf p N i) (clsOf p N j)) (max (clsOf p N i) (clsOf p N j))) ^ 2 := by
  have hS := inSource2_of_cell hones hu hinj hp hin
  have h := energy2_gt_fin H hdom hmin hb hS
  obtain ⟨hq, h1, h0, hcuts⟩ := onesOk_sound hones
  have hN0 : C.n N = 0 := h0 N le_rfl hq
  have hlt := clsOf_lt_all hS.lab hq hN0
  have e : ∀ i j : Fin N, i < j →
      potV sP (signOfRows l) (clsOf p N i) (clsOf p N j) (inner ℝ (x i) (x j))
        = 1 / ‖x i - x j‖ - (cn : ℝ) / cd * (inner ℝ (x i) (x j)
          - tauV T tb (min (clsOf p N i) (clsOf p N j)) (max (clsOf p N i) (clsOf p N j))) ^ 2 := by
    intro i j hij
    have ei := clsOf_lt (hlt i)
    have ej := clsOf_lt (hlt j)
    have hne : clsOf p N i ≠ clsOf p N j := fun e => (ne_of_lt hij) (by rw [← ei, ← ej, e])
    have hmm : min (clsOf p N i) (clsOf p N j) < max (clsOf p N i) (clsOf p N j) := by
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · rw [min_eq_left h'.le, max_eq_right h'.le]
        exact h'
      · rw [min_eq_right h'.le, max_eq_left h'.le]
        exact h'
    have hmax : max (clsOf p N i) (clsOf p N j) < N := max_lt (hlt i) (hlt j)
    have hpen := (allN_iff _ _).mp ((allN_iff _ _).mp hpens _ hmax) _ hmm
    unfold potV
    rw [penIs_val hpen, one_div_dist (hu i) (hu j)]
    rfl
  have hsum : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        potV sP (signOfRows l) (clsOf p N i) (clsOf p N j) (inner ℝ (x i) (x j))
      = energy x - (cn : ℝ) / cd * ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        (inner ℝ (x i) (x j)
          - tauV T tb (min (clsOf p N i) (clsOf p N j)) (max (clsOf p N i) (clsOf p N j))) ^ 2 := by
    unfold energy
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    exact e i j (mem_filter.mp hj).2
  rw [hsum] at h
  exact h

end N13.Cell
