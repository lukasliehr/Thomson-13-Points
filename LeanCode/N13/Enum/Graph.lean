module

public import N11.ParallelResearch1.Circ.Graph
public import N13.Enum.GraphKernel
public import N13.Cell.Pat

/-!
# Contact graphs of points of a configuration of 13 points, and the exclusion of a graph by a certificate

The notions of `N11/ParallelResearch1/Circ/Graph.lean` with the threshold and the upper end of 13 points. Let `x`
be a configuration of `N` points of the unit sphere of `ℝ³`, and let `p : ℕ → Fin N` choose distinct points
`p 0, …, p (k - 1)` (`N11.Circ.InjOn'`). These points *have the pattern* `g` (`HasPat x p k g`) if for all `a ≠ b`
below `k` the inner product of `x (p a)` and `x (p b)` is at least `1/10` when the pair is an edge of `g` and at most
`1/10` otherwise. (At the inner product `1/10` both hold.) The energy is `N11.Circ.energy`, the Coulomb energy of
points of the Euclidean space; inside the namespace `N13` the name `energy` alone is that of the statement
(`N13/Statement.lean`, for points given by their coordinates).

* `Sep x`: distinct unit vectors with all inner products at most `773/1000`.
* `excl_of_cert`: let a typed certificate satisfy the check `patOk N k g q C Dm`, and let its theorem bound a quantity
  `F x` from below by `τ` on its domain. Then `τ < F x` for every configuration `x` with `Sep x` that has `k` points
  with the pattern `g`.
* `Excl τ N k g`: no configuration `x` of `N` points with `Sep x` and with Coulomb energy at most `τ` has `k` points
  with the pattern `g`. `excl_of_rows` proves it from the checks of a certificate; `ExclQ` is `Excl` with a rational
  bound.
* `inCell_of_hasPat`: points with a pattern lie in the cell of the pattern (`patCell`).

The proofs are those of the file for 11 points; the lemmas that do not depend on the threshold are used from there.
-/

@[expose] public section

namespace N13.Enum

open Finset CAP CAP.Wsos N11.Circ N13.Cell

/-- The threshold of the contact graph. -/
noncomputable def theta : ℝ := 1 / 10

section Pat

variable {N : ℕ}

/-- Distinct unit vectors with all inner products at most `773/1000`. -/
structure Sep (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop where
  unit : ∀ i, ‖x i‖ = 1
  inj : Function.Injective x
  top : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 773 / 1000

/-- The points `p 0, …, p (k - 1)` of the configuration have the pattern `g`. -/
def HasPat (x : Fin N → EuclideanSpace ℝ (Fin 3)) (p : ℕ → Fin N) (k g : ℕ) : Prop :=
  ∀ a b, a < k → b < k → a ≠ b →
    (adjG g a b = true → theta ≤ inner ℝ (x (p a)) (x (p b)))
      ∧ (adjG g a b = false → inner ℝ (x (p a)) (x (p b)) ≤ theta)

end Pat

/-! ## The intervals of the check -/

theorem ivE_lo' : ivE.lo = theta := by
  rw [ivE_lo]
  rfl

theorem ivF_hi' : ivF.hi = theta := by
  rw [ivF_hi]
  rfl

theorem ivFree_lo : ivFree.lo = -1 := by
  unfold Ival.lo ivFree
  norm_num

theorem ivFree_hi : ivFree.hi = 773 / 1000 := by
  unfold Ival.hi ivFree
  norm_num

/-! ## The exclusion of a pattern -/

theorem patOk_sound {N k g q : ℕ} {C : Cert} {Dm : Dom} (h : patOk N k g q C Dm = true) :
    k < q ∧ C.n k + k = N ∧ (∀ c, k < c → c < q → C.n c = 0) ∧ (∀ a < k, C.n a = 1)
      ∧ (∀ b < k, ∀ a < b, Dm.iv a b = if tbit g (pairs b + a) = true then ivE else ivF)
      ∧ (∀ a < k, C.n k = 0 ∨ Dm.iv a k = ivFree) ∧ (C.n k ≤ 1 ∨ Dm.iv k k = ivFree) ∧ Dm.cuts = [] := by
  unfold patOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨by rw [Nat.blt_eq] at hq; exact hq, Nat.eq_of_beq_eq_true hk, ?_,
    fun a ha => Nat.eq_of_beq_eq_true ((allN_iff _ _).mp h1 a ha), ?_, ?_, ?_, List.isEmpty_iff.mp h5⟩
  · intro c hkc hc
    have e := (allN_iff _ _).mp h0 c hc
    rw [Bool.or_eq_true] at e
    rcases e with e | e
    · rw [Nat.ble_eq] at e
      omega
    · exact Nat.eq_of_beq_eq_true e
  · intro b hb a ha
    have e := ivalBeq_eq ((allN_iff _ _).mp ((allN_iff _ _).mp h2 b hb) a ha)
    rw [e]
    cases tbit g (Nat.add (pairs b) a) <;> rfl
  · intro a ha
    have e := (allN_iff _ _).mp h3 a ha
    rw [Bool.or_eq_true] at e
    rcases e with e | e
    · exact Or.inl (Nat.eq_of_beq_eq_true e)
    · exact Or.inr (ivalBeq_eq e)
  · rw [Bool.or_eq_true] at h4
    rcases h4 with e | e
    · left
      rw [Nat.ble_eq] at e
      exact e
    · exact Or.inr (ivalBeq_eq e)

/-- **The exclusion of a pattern by a certificate.** -/
theorem excl_of_cert {N k g q : ℕ} {C : Cert} {Dm : Dom} {F : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ} {τ : ℝ}
    (hpat : patOk N k g q C Dm = true)
    (hF : ∀ {cls : Fin N → ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)}, InSource2 q C Dm cls x → τ < F x)
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} (hx : Sep x) {p : ℕ → Fin N} (hp : InjOn' p k) (hg : HasPat x p k g) :
    τ < F x := by
  obtain ⟨hq, hk, h0, h1, h2, h3, h4, hcuts⟩ := patOk_sound hpat
  have L := labelling_of hp hq h1 hk h0
  refine hF (cls := clsOf p k) ⟨L, hx.unit, hx.inj, ?_, ?_⟩
  · intro i j hij hle
    have hlow := inner_ge_neg_one (hx.unit i) (hx.unit j)
    have htop := hx.top i j hij
    rcases Nat.lt_or_ge (clsOf p k j) k with hj | hj
    · -- both points are chosen
      have hi : clsOf p k i < k := lt_of_le_of_lt hle hj
      have ei := clsOf_lt hi
      have ej := clsOf_lt hj
      have hne : clsOf p k i ≠ clsOf p k j := fun e => hij (by rw [← ei, ← ej, e])
      have hlt : clsOf p k i < clsOf p k j := lt_of_le_of_ne hle hne
      have hpair := hg _ _ hi hj hne
      rw [ei, ej, adjG_lt hlt] at hpair
      rw [h2 _ hj _ hlt]
      cases hb : tbit g (pairs (clsOf p k j) + clsOf p k i) with
      | true =>
        rw [if_pos rfl, ivE_lo', ivE_hi]
        exact ⟨hpair.1 hb, htop⟩
      | false =>
        rw [if_neg (by simp), ivF_lo, ivF_hi']
        exact ⟨hlow, hpair.2 hb⟩
    · have ej : clsOf p k j = k := le_antisymm (clsOf_le j) hj
      have hnk : 0 < C.n k := by
        rw [← L.card k hq]
        exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, ej⟩⟩
      rcases Nat.lt_or_ge (clsOf p k i) k with hi | hi
      · rcases h3 _ hi with e | e
        · omega
        · rw [ej, e, ivFree_lo, ivFree_hi]
          exact ⟨hlow, htop⟩
      · have ei : clsOf p k i = k := le_antisymm (clsOf_le i) hi
        have hnk2 : 1 < C.n k := by
          rw [← L.card k hq]
          exact one_lt_card.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, ei⟩, j, mem_filter.mpr ⟨mem_univ j, ej⟩, hij⟩
        rcases h4 with e | e
        · omega
        · rw [ei, ej, e, ivFree_lo, ivFree_hi]
          exact ⟨hlow, htop⟩
  · intro i j l _ _ _ g' hg'
    rw [hcuts] at hg'
    simp [findCuts] at hg'

/-! ## The exclusion of a pattern below an energy -/

/-- No configuration of `N` distinct unit vectors with all inner products at most `773/1000` and with energy at most
`τ` has `k` points with the pattern `g`. -/
def Excl (τ : ℝ) (N k g : ℕ) : Prop :=
  ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), Sep x → N11.Circ.energy x ≤ τ → ∀ p : ℕ → Fin N, InjOn' p k → ¬ HasPat x p k g

/-- **The exclusion of a pattern from the checks of a certificate.** -/
theorem excl_of_rows {P : Params} {Q : ℕ} {C : Cert} {xs : List TyX} {Dm : Dom} {sP M tp tq N k g : ℕ}
    {l : List (List Sign2)} (H : CertHolds2 P Q C xs) (hdom : domOk P C Dm xs = true)
    (hmin : Minorant2 P C Dm sP (signOfRows l)) (hpen : pensZeroR l = true)
    (hb : boundOk2 P C xs sP M tp tq = true) (hpat : patOk N k g P.q C Dm = true) :
    Excl ((tp : ℝ) / tq) N k g := by
  intro x hx hE p hp hg
  have h := excl_of_cert (F := N11.Circ.energy) (τ := (tp : ℝ) / tq) hpat
    (fun {cls} {x} hS => coulomb2_gt_rows H hdom hmin hpen hb hS) hx hp hg
  exact absurd hE (not_le.mpr h)

/-- `Excl` with the bound `tp / tq`. -/
def ExclQ (tp tq N k g : ℕ) : Prop := Excl ((tp : ℝ) / tq) N k g

/-! ## The cell of a pattern -/

/-- Points with a pattern lie in the cell of the pattern. -/
theorem inCell_of_hasPat {M : ℕ} {x : Fin M → EuclideanSpace ℝ (Fin 3)} {p : ℕ → Fin M} {N g : ℕ} (hx : Sep x)
    (hp : InjOn' p N) (hg : HasPat x p N g) : N11.Circ.InCell N (patCell g) x p := by
  intro a b hab hb
  have ha : a < N := lt_trans hab hb
  have hne : a ≠ b := ne_of_lt hab
  have hpne : p a ≠ p b := fun e => hne (hp a b ha hb e)
  have hlow := inner_ge_neg_one (hx.unit (p a)) (hx.unit (p b))
  have htop := hx.top _ _ hpne
  have hpair := hg a b ha hb hne
  rw [adjG_lt hab] at hpair
  cases hbit : tbit g (pairs b + a) with
  | true =>
    have e : patCell g a b = ivE := by
      show cond (tbit g (pairs b + a)) ivE ivF = ivE
      rw [hbit]
      rfl
    rw [e, ivE_lo', ivE_hi]
    exact ⟨hpair.1 hbit, htop⟩
  | false =>
    have e : patCell g a b = ivF := by
      show cond (tbit g (pairs b + a)) ivE ivF = ivF
      rw [hbit]
      rfl
    rw [e, ivF_lo, ivF_hi']
    exact ⟨hlow, hpair.2 hbit⟩

end N13.Enum
