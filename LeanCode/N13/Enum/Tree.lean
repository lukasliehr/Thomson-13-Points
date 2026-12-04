module

public import N11.ParallelResearch1.Circ.Enum
public import N13.Enum.Graph
public import N13.Enum.TreeKernel

/-!
# The enumeration of contact graphs for 13 points: soundness of the check of a row that is a tree

Let `x` be a configuration of `N` points of the unit sphere of `ℝ³`; the patterns are those of `Graph.lean`, with
the threshold `1/10`.

* `Bad x m h`: no `m` points of `x` have the pattern `h`.
* `Open x F c k`: some `k` points of `x` have a pattern of the table `F` (with `c` entries).

`rowOk_sound`: if the row of a pattern `g` on `k` vertices is accepted, then every set `S` of vertices has a leaf: a
depth `d ≤ k`, the set `I = S mod 2 ^ d` and a number `e` with `leafOk … d I e`. The proof follows the fold. An entry
`I * 16 + d` of the stack *stands for* the sets `S` with `S mod 2 ^ d = I` (`Cov`). When a leaf of the depth `d` is
read with the entry `(d0, I)` on top, a set of this entry either has no vertex among `d0, …, d - 1`, and the leaf
stands for it, or it has a first such vertex `u`, and the entry `(u + 1, I + 2 ^ u)` that is pushed stands for it
(`cover_split`).

`step`: let every pattern of the tables `B m` be bad for `x`, and let every pattern of the table `F` of the level `k`
have an accepted row. If some `k` points of `x` have a pattern of `F` and `k < N`, then some `k + 1` points have a
pattern of the table `F1`. The proof adds a point of `x` that is not among the `k` points; the set `S` of the points
with inner product at least `1/10` with it gives an extension of the pattern, and the leaf of `S` says that the
extension is a pattern of `F1` with other labels, or that it contains a bad pattern. In the second case the embedding
of the leaf uses only vertices below `d` and the new vertex, and on these the extension by `S` and the extension by
`I` have the same adjacencies (`adjG_ext_agree`).

The lemmas on bits, on embeddings of patterns and on lists are those of the file for 11 points
(`N11/ParallelResearch1/Circ/Enum.lean`).
-/

@[expose] public section

namespace N13.Enum

open Finset CAP CAP.Wsos N11.Circ

/-! ## Bits -/

theorem land15 (t : ℕ) : Nat.land t 15 = t % 16 := by
  show t &&& (2 ^ 4 - 1) = t % 2 ^ 4
  exact Nat.and_two_pow_sub_one_eq_mod t 4

theorem shr4 (t : ℕ) : Nat.shiftRight t 4 = t / 16 := by
  show t >>> 4 = t / 2 ^ 4
  exact Nat.shiftRight_eq_div_pow t 4

/-- The bits below `d` of `S mod 2 ^ d` are those of `S`. -/
theorem tbit_mod {S d u : ℕ} (hu : u < d) : tbit (S % 2 ^ d) u = tbit S u := by
  rw [tbit_eq_testBit, tbit_eq_testBit, Nat.testBit_mod_two_pow]
  simp [hu]

/-! ## The stack -/

/-- The entry `t = I * 16 + d` of the stack stands for the set `S`: `S mod 2 ^ d = I`. -/
def Cov (t S : ℕ) : Prop := S % 2 ^ (t % 16) = t / 16

theorem mem_pushGo_of_mem {I : ℕ} : ∀ (n t : ℕ) (st : List ℕ) {y : ℕ}, y ∈ st → y ∈ pushGo I n t st
  | 0, _, _, _, h => h
  | n + 1, t, st, _, h => by
    show _ ∈ pushGo I n (t + 1) (((I + 2 ^ t) * 16 + (t + 1)) :: st)
    exact mem_pushGo_of_mem n (t + 1) _ (List.mem_cons_of_mem _ h)

theorem mem_pushGo_new {I : ℕ} : ∀ (n t : ℕ) (st : List ℕ) (u : ℕ), t ≤ u → u < t + n →
    (I + 2 ^ u) * 16 + (u + 1) ∈ pushGo I n t st
  | 0, t, _, u, h1, h2 => by omega
  | n + 1, t, st, u, h1, h2 => by
    show _ ∈ pushGo I n (t + 1) (((I + 2 ^ t) * 16 + (t + 1)) :: st)
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      exact mem_pushGo_of_mem n _ _ (List.mem_cons_self ..)
    · exact mem_pushGo_new n (t + 1) _ u e (by omega)

/-- A set that agrees with `I` below `d0` agrees with `I` below `d0 + n`, or it has a first vertex `u` from `d0` on
below `d0 + n`. -/
theorem cover_split {S I d0 : ℕ} (h : S % 2 ^ d0 = I) :
    ∀ n, S % 2 ^ (d0 + n) = I ∨ ∃ u, d0 ≤ u ∧ u < d0 + n ∧ S % 2 ^ (u + 1) = I + 2 ^ u
  | 0 => Or.inl h
  | n + 1 => by
    rcases cover_split h n with h1 | ⟨u, hu1, hu2, hu3⟩
    · have e : S % 2 ^ (d0 + n + 1) = S % 2 ^ (d0 + n) + 2 ^ (d0 + n) * (S / 2 ^ (d0 + n) % 2) := by
        rw [pow_succ, Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ (d0 + n)) with e2 | e2
      · left
        show S % 2 ^ (d0 + n + 1) = I
        rw [e, e2, h1]
        simp
      · right
        refine ⟨d0 + n, by omega, by omega, ?_⟩
        rw [e, e2, h1]
        simp
    · exact Or.inr ⟨u, hu1, by omega, hu3⟩

/-! ## The fold over the leaves -/

theorem rowGo_sound {k g F1 c1 : ℕ} {B Bc : List ℕ} {pk lv : ℕ} (hk : k < 16) :
    ∀ (n i : ℕ) (st : List ℕ), rowGo k g F1 c1 B Bc pk lv n i st = true →
      ∀ S, (∃ t ∈ st, Cov t S) → ∃ d I e, d ≤ k ∧ S % 2 ^ d = I ∧ leafOk k g F1 c1 B Bc pk d I e = true := by
  intro n
  induction n with
  | zero =>
    intro i st h S hS
    obtain ⟨t, ht, _⟩ := hS
    have h' : List.isEmpty st = true := h
    rw [List.isEmpty_iff.mp h'] at ht
    exact absurd ht List.not_mem_nil
  | succ n ih =>
    intro i st h S hS
    obtain ⟨t, ht, hcov⟩ := hS
    cases st with
    | nil => exact absurd ht List.not_mem_nil
    | cons top rest =>
      have h' : (Nat.ble (Nat.land top 15) (leafD (Nat.land (Nat.shiftRight lv (Nat.mul 80 i)) 1208925819614629174706175))
          && Nat.ble (leafD (Nat.land (Nat.shiftRight lv (Nat.mul 80 i)) 1208925819614629174706175)) k
          && leafOk k g F1 c1 B Bc pk (leafD (Nat.land (Nat.shiftRight lv (Nat.mul 80 i)) 1208925819614629174706175))
              (Nat.shiftRight top 4) (Nat.land (Nat.shiftRight lv (Nat.mul 80 i)) 1208925819614629174706175)
          && rowGo k g F1 c1 B Bc pk lv n (Nat.succ i)
              (pushGo (Nat.shiftRight top 4)
                (Nat.sub (leafD (Nat.land (Nat.shiftRight lv (Nat.mul 80 i)) 1208925819614629174706175)) (Nat.land top 15))
                (Nat.land top 15) rest)) = true := h
      generalize Nat.land (Nat.shiftRight lv (Nat.mul 80 i)) 1208925819614629174706175 = e at h'
      rw [land15, shr4] at h'
      simp only [Bool.and_eq_true] at h'
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
      rw [Nat.ble_eq] at h1 h2
      rcases List.mem_cons.mp ht with et | hmem
      · subst et
        have hcov' : S % 2 ^ (t % 16) = t / 16 := hcov
        have hd : t % 16 + (leafD e - t % 16) = leafD e := by omega
        rcases cover_split hcov' (leafD e - t % 16) with hc | ⟨u, hu1, hu2, hu3⟩
        · rw [hd] at hc
          exact ⟨leafD e, t / 16, e, h2, hc, h3⟩
        · have hnew := mem_pushGo_new (I := t / 16) (leafD e - t % 16) (t % 16) rest u hu1 hu2
          refine ih (i + 1) _ h4 S ⟨_, hnew, ?_⟩
          have hu16 : u + 1 < 16 := by omega
          show S % 2 ^ (((t / 16 + 2 ^ u) * 16 + (u + 1)) % 16) = ((t / 16 + 2 ^ u) * 16 + (u + 1)) / 16
          generalize t / 16 + 2 ^ u = X at hu3 ⊢
          have a1 : (X * 16 + (u + 1)) % 16 = u + 1 := by omega
          have a2 : (X * 16 + (u + 1)) / 16 = X := by omega
          rw [a1, a2]
          exact hu3
      · exact ih (i + 1) _ h4 S ⟨t, mem_pushGo_of_mem _ _ _ hmem, hcov⟩

/-- **The leaves of an accepted row.** Every set of vertices has a leaf that stands for it. -/
theorem rowOk_sound {k g F1 c1 : ℕ} {B Bc : List ℕ} {row : ℕ} (hk : k < 16) (h : rowOk k g F1 c1 B Bc row = true) :
    g < 2 ^ pairs k
      ∧ ∀ S, ∃ d I e, d ≤ k ∧ S % 2 ^ d = I ∧ leafOk k g F1 c1 B Bc (2 ^ pairs k) d I e = true := by
  have h' : (Nat.blt g (2 ^ pairs k)
      && rowGo k g F1 c1 B Bc (2 ^ pairs k) (Nat.shiftRight row 16) (Nat.land row 65535) 0 [0]) = true := h
  rw [Bool.and_eq_true, Nat.blt_eq] at h'
  refine ⟨h'.1, fun S => ?_⟩
  refine rowGo_sound hk _ _ _ h'.2 S ⟨0, List.mem_cons_self .., ?_⟩
  show S % 2 ^ (0 % 16) = 0 / 16
  simp [Nat.mod_one]

/-- The two kinds of an accepted leaf. -/
theorem leafOk_cases {k g F1 c1 : ℕ} {B Bc : List ℕ} {pk d I e : ℕ} (h : leafOk k g F1 c1 B Bc pk d I e = true) :
    (d = k ∧ leafJ e < c1 ∧ embOk (k + 1) (tabAt F1 (leafJ e)) (k + 1) (g + I * pk) (leafS e) = true)
      ∨ (leafJ e < nth Bc (leafM e) ∧ below (leafM e) (leafS e) k d = true
          ∧ embOk (leafM e) (tabAt (nth B (leafM e)) (leafJ e)) (k + 1) (g + I * pk) (leafS e) = true) := by
  unfold leafOk at h
  simp only [strict_eq] at h
  cases hkind : Nat.beq (leafKind e) 1 with
  | true =>
    rw [hkind] at h
    simp only [cond_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := h
    rw [Nat.blt_eq] at h3
    exact Or.inl ⟨Nat.eq_of_beq_eq_true h1, h3, h4⟩
  | false =>
    rw [hkind] at h
    simp only [cond_false, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ := h
    rw [Nat.blt_eq] at h2
    exact Or.inr ⟨h2, h3, h4⟩

theorem below_sound {m s k d : ℕ} (h : below m s k d = true) : ∀ a < m, dig s a < d ∨ dig s a = k := by
  intro a ha
  have h1 := (allN_iff _ _).mp h a ha
  simp only [strict_eq, Bool.or_eq_true] at h1
  rcases h1 with e | e
  · rw [Nat.blt_eq] at e
    exact Or.inl e
  · exact Or.inr (Nat.eq_of_beq_eq_true e)

/-! ## The extensions by two sets that agree below `d` -/

theorem adjG_ext_lt {g S I k d u v : ℕ} (hg : g < 2 ^ pairs k) (hd : d ≤ k) (hSI : S % 2 ^ d = I)
    (hu : u < d ∨ u = k) (hv : v < d ∨ v = k) (huv : u < v) :
    adjG (g + I * 2 ^ pairs k) u v = adjG (g + S * 2 ^ pairs k) u v := by
  rw [adjG_lt huv, adjG_lt huv]
  rcases hv with hv | hv
  · -- two old vertices
    have hvk : v < k := lt_of_lt_of_le hv hd
    rw [tbit_ext_lo hg (pairs_add_lt huv hvk), tbit_ext_lo hg (pairs_add_lt huv hvk)]
  · subst hv
    have hud : u < d := by
      rcases hu with hu | hu
      · exact hu
      · omega
    rw [tbit_ext_hi hg, tbit_ext_hi hg, ← hSI, tbit_mod hud]

/-- The adjacency of two vertices that are below `d` or equal to `k` is the same in the extensions by two sets that
agree below `d`. -/
theorem adjG_ext_agree {g S I k d u v : ℕ} (hg : g < 2 ^ pairs k) (hd : d ≤ k) (hSI : S % 2 ^ d = I)
    (hu : u < d ∨ u = k) (hv : v < d ∨ v = k) (huv : u ≠ v) :
    adjG (g + I * 2 ^ pairs k) u v = adjG (g + S * 2 ^ pairs k) u v := by
  rcases Nat.lt_or_gt_of_ne huv with h1 | h1
  · exact adjG_ext_lt hg hd hSI hu hv h1
  · rw [adjG_symm _ huv, adjG_symm _ huv]
    exact adjG_ext_lt hg hd hSI hv hu h1

section Config

variable {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin 3)}

/-! ## Embeddings -/

/-- An embedding of patterns carries points with the larger pattern to points with the smaller one. -/
theorem hasPat_comp {p : ℕ → Fin N} {m h n g s : ℕ} (hlt : ∀ b < m, dig s b < n)
    (hpair : ∀ b < m, ∀ a < b, dig s a ≠ dig s b ∧ adjG h a b = adjG g (dig s a) (dig s b))
    (hp : InjOn' p n) (hg : HasPat x p n g) :
    InjOn' (fun a => p (dig s a)) m ∧ HasPat x (fun a => p (dig s a)) m h := by
  have hne : ∀ a b, a < m → b < m → a ≠ b → dig s a ≠ dig s b := by
    intro a b ha hb hab
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1
    · exact (hpair b hb a h1).1
    · exact fun e => (hpair a ha b h1).1 e.symm
  constructor
  · intro a b ha hb e
    by_contra hab
    exact hne a b ha hb hab (hp _ _ (hlt a ha) (hlt b hb) e)
  · intro a b ha hb hab
    have hd := hne a b ha hb hab
    have key : adjG h a b = adjG g (dig s a) (dig s b) := by
      rcases Nat.lt_or_gt_of_ne hab with h1 | h1
      · exact (hpair b hb a h1).2
      · rw [adjG_symm h hab, adjG_symm g hd]
        exact (hpair a ha b h1).2
    rw [key]
    exact hg _ _ (hlt a ha) (hlt b hb) hd

/-! ## The step of the enumeration -/

/-- No `m` points of the configuration have the pattern `h`. -/
def Bad (x : Fin N → EuclideanSpace ℝ (Fin 3)) (m h : ℕ) : Prop :=
  ∀ p : ℕ → Fin N, InjOn' p m → ¬ HasPat x p m h

/-- Some `k` points of the configuration have a pattern of the table `F` with `c` entries. -/
def Open (x : Fin N → EuclideanSpace ℝ (Fin 3)) (F c k : ℕ) : Prop :=
  ∃ j < c, ∃ p : ℕ → Fin N, InjOn' p k ∧ HasPat x p k (tabAt F j)

/-- The pattern of `k` points and a further point: the extension by the set of the points with inner product at
least `1/10` with the further point. -/
theorem hasPat_extend {p : ℕ → Fin N} {k g : ℕ} (hg : HasPat x p k g) (hlt : g < 2 ^ pairs k) (i0 : Fin N) :
    HasPat x (fun a => if a < k then p a else i0) (k + 1)
      (g + nbCode (fun a => theta ≤ inner ℝ (x (p a)) (x i0)) k * 2 ^ pairs k) := by
  set S := nbCode (fun a => theta ≤ inner ℝ (x (p a)) (x i0)) k with hS
  -- a pair of an old point `a` and the new point
  have hnew : ∀ a, a < k →
      (adjG (g + S * 2 ^ pairs k) a k = true → theta ≤ inner ℝ (x (p a)) (x i0))
        ∧ (adjG (g + S * 2 ^ pairs k) a k = false → inner ℝ (x (p a)) (x i0) ≤ theta) := by
    intro a ha
    rw [adjG_lt ha, tbit_ext_hi hlt]
    have hb := nbCode_bit (fun a => theta ≤ inner ℝ (x (p a)) (x i0)) k a ha
    constructor
    · intro e
      exact hb.mp e
    · intro e
      have : ¬ theta ≤ inner ℝ (x (p a)) (x i0) := fun hc => by
        rw [hb.mpr hc] at e
        exact absurd e (by simp)
      exact le_of_lt (not_le.mp this)
  intro a b ha hb hab
  beta_reduce
  rcases Nat.lt_or_ge a k with hak | hak
  · rcases Nat.lt_or_ge b k with hbk | hbk
    · -- two old points
      have e : adjG (g + S * 2 ^ pairs k) a b = adjG g a b := by
        rcases Nat.lt_or_gt_of_ne hab with h1 | h1
        · rw [adjG_lt h1, adjG_lt h1, tbit_ext_lo hlt (pairs_add_lt h1 hbk)]
        · rw [adjG_symm _ hab, adjG_symm g hab, adjG_lt h1, adjG_lt h1, tbit_ext_lo hlt (pairs_add_lt h1 hak)]
      rw [e, if_pos hak, if_pos hbk]
      exact hg a b hak hbk hab
    · have ebk : b = k := by omega
      subst ebk
      rw [if_pos hak, if_neg (lt_irrefl b)]
      exact hnew a hak
  · have eak : a = k := by omega
    subst eak
    have hbk : b < a := by omega
    rw [if_neg (lt_irrefl a), if_pos hbk, adjG_symm _ hab, real_inner_comm]
    exact hnew b hbk

/-- **The step of the enumeration.** -/
theorem step {k F c F1 c1 : ℕ} {B Bc : List ℕ} (hk : k < N) (hk16 : k < 16)
    (hbad : ∀ m j, j < nth Bc m → Bad x m (tabAt (nth B m) j))
    (hrows : ∀ i < c, ∃ row, rowOk k (tabAt F i) F1 c1 B Bc row = true)
    (ho : Open x F c k) : Open x F1 c1 (k + 1) := by
  obtain ⟨j, hj, p, hp, hg⟩ := ho
  obtain ⟨row, hrow⟩ := hrows j hj
  obtain ⟨hlt, hall⟩ := rowOk_sound hk16 hrow
  obtain ⟨i0, hi0⟩ := exists_fresh p hk
  set S := nbCode (fun a => theta ≤ inner ℝ (x (p a)) (x i0)) k with hS
  have hSlt : S < 2 ^ k := nbCode_lt _ k
  obtain ⟨d, I, e, hdk, hSI, hleaf⟩ := hall S
  -- the `k + 1` points and their pattern
  have hp' : InjOn' (fun a => if a < k then p a else i0) (k + 1) := by
    intro a b ha hb e
    beta_reduce at e
    by_cases hak : a < k
    · by_cases hbk : b < k
      · rw [if_pos hak, if_pos hbk] at e
        exact hp a b hak hbk e
      · rw [if_pos hak, if_neg hbk] at e
        exact absurd e (hi0 a hak)
    · by_cases hbk : b < k
      · rw [if_neg hak, if_pos hbk] at e
        exact absurd e.symm (hi0 b hbk)
      · omega
  have hg' := hasPat_extend hg hlt i0
  rw [← hS] at hg'
  rcases leafOk_cases hleaf with ⟨hd, hj1, hemb⟩ | ⟨hj1, hbel, hemb⟩
  · -- the extension is a kept pattern with other labels
    have eI : I = S := by
      rw [← hSI, hd]
      exact Nat.mod_eq_of_lt hSlt
    rw [eI] at hemb
    obtain ⟨hl, hpair⟩ := embOk_sound hemb
    obtain ⟨hinj, hpat⟩ := hasPat_comp hl hpair hp' hg'
    exact ⟨leafJ e, hj1, _, hinj, hpat⟩
  · -- the extension contains a bad pattern
    obtain ⟨hl, hpair⟩ := embOk_sound hemb
    have hb := below_sound hbel
    have hpair' : ∀ b < leafM e, ∀ a < b, dig (leafS e) a ≠ dig (leafS e) b
        ∧ adjG (tabAt (nth B (leafM e)) (leafJ e)) a b
          = adjG (tabAt F j + S * 2 ^ pairs k) (dig (leafS e) a) (dig (leafS e) b) := by
      intro b hb' a ha
      obtain ⟨hne, hadj⟩ := hpair b hb' a ha
      refine ⟨hne, ?_⟩
      rw [hadj]
      exact adjG_ext_agree hlt hdk hSI (hb a (lt_trans ha hb')) (hb b hb') hne
    obtain ⟨hinj, hpat⟩ := hasPat_comp hl hpair' hp' hg'
    exact absurd hpat (hbad _ _ hj1 _ hinj)

/-- The start of the enumeration: no points, the empty pattern. -/
theorem open_zero (F : ℕ) {c : ℕ} (hc : 0 < c) (hN : 0 < N) : Open x F c 0 :=
  ⟨0, hc, fun _ => ⟨0, hN⟩, fun a _ ha => absurd ha (Nat.not_lt_zero a), fun a _ ha => absurd ha (Nat.not_lt_zero a)⟩

end Config

/-! ## Lists of rows and lists of certificates -/

theorem rowsOk_sound {k F F1 c1 : ℕ} {B Bc : List ℕ} :
    ∀ (rows : List ℕ) (i0 : ℕ), rowsOk k F F1 c1 B Bc rows i0 = true →
      ∀ i, i0 ≤ i → i < i0 + rows.length → ∃ row, rowOk k (tabAt F i) F1 c1 B Bc row = true
  | [], i0, _, i, h1, h2 => by simp at h2; omega
  | row :: rest, i0, h, i, h1, h2 => by
    have h' : ((strict (tabAt F i0) fun g => rowOk k g F1 c1 B Bc row) && rowsOk k F F1 c1 B Bc rest (Nat.succ i0)) = true := h
    rw [Bool.and_eq_true, strict_eq] at h'
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      exact ⟨row, h'.1⟩
    · refine rowsOk_sound rest (i0 + 1) h'.2 i e ?_
      simp only [List.length_cons] at h2
      omega

/-- `rowsOk_sound` with the end of the range as a number. -/
theorem rowsOk_range {k F F1 c1 : ℕ} {B Bc : List ℕ} (rows : List ℕ) (i0 n : ℕ)
    (h : rowsOk k F F1 c1 B Bc rows i0 = true) (hn : Nat.add i0 rows.length = n) :
    ∀ i, i0 ≤ i → i < n → ∃ row, rowOk k (tabAt F i) F1 c1 B Bc row = true := by
  subst hn
  exact rowsOk_sound rows i0 h

theorem patsAt_sound {T : ℕ} {P : ℕ → Prop} :
    ∀ (l : List ℕ) (i0 : ℕ), patsAt T l i0 = true → (∀ g ∈ l, P g) →
      ∀ i, i0 ≤ i → i < i0 + l.length → P (tabAt T i)
  | [], i0, _, _, i, h1, h2 => by simp at h2; omega
  | g :: rest, i0, h, hP, i, h1, h2 => by
    have h' : (Nat.beq (tabAt T i0) g && patsAt T rest (Nat.succ i0)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rw [Nat.eq_of_beq_eq_true h'.1]
      exact hP g (List.mem_cons_self ..)
    · refine patsAt_sound rest (i0 + 1) h'.2 (fun g' hg' => hP g' (List.mem_cons_of_mem _ hg')) i e ?_
      simp only [List.length_cons] at h2
      omega

/-- `patsAt_sound` with the end of the range as a number. -/
theorem patsAt_range {T : ℕ} {P : ℕ → Prop} (l : List ℕ) (i0 n : ℕ) (h : patsAt T l i0 = true)
    (hn : Nat.add i0 l.length = n) (hP : ∀ g ∈ l, P g) : ∀ i, i0 ≤ i → i < n → P (tabAt T i) := by
  subst hn
  exact patsAt_sound l i0 h hP

end N13.Enum
