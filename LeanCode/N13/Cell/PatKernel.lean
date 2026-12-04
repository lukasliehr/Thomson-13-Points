module

public import N11.ParallelResearch1.Circ.CellKernel

/-!
# The cell of the pattern of the candidate for 13 points: the cell and a check of margins (`Init` and kernel modules only)

* `patG`: the 33 pairs of the pattern of the candidate as a number: the bit `pairs b + a` is the pair `a < b`
  (`N11.Circ.tbit`, `N11.Circ.pairs`).
* `patIv`: the cell of the pattern as a table of intervals: `[1/10, 773/1000]` on the 33 pairs and `[-1, 1/10]` on
  the other pairs.
* `tauMarginB T`: the centres of the table `T` (`N11.Circ.tauP`, `tauN`, at the scale `2^24`) keep a distance of
  about `1/10` from the ends of the cell: they lie in `[201/1000, 672/1000]` on the 33 pairs and are at most
  `-1/1000` on the other pairs.

The use is in `N13/Cell/Pat.lean`. The checks are bit-exact with `N13/cell/cover13.py`.
-/

@[expose] public section

namespace N13.Cell

open CAP CAP.Wsos N11.Circ

/-- The 33 pairs of the pattern of the candidate: the bit `pairs b + a` is the pair `a < b`. -/
def patG : Nat := 100675778258137709830659

/-- The interval `[1/10, 773/1000]` of a pair of the pattern. -/
def ivE : Ival := ⟨1, 0, 10, 773, 0, 1000⟩

/-- The interval `[-1, 1/10]` of another pair. -/
def ivF : Ival := ⟨0, 1, 1, 1, 0, 10⟩

/-- The cell of the pattern of the candidate. -/
noncomputable def patIv : Nat → Nat → Ival := fun a b => cond (tbit patG (Nat.add (pairs b) a)) ivE ivF

/-- The centres of the table `T`, at the scale `2^24 = 16777216`, lie in `[201/1000, 672/1000]` on the pairs of the
pattern and are at most `-1/1000` on the other pairs (comparisons of fractions, `N11.Circ.qle`). -/
noncomputable def tauMarginB (T : Nat) : Bool :=
  allN (fun b => allN (fun a =>
    cond (tbit patG (Nat.add (pairs b) a))
      (qle 201 0 1000 (tauP T a b) (tauN T a b) 16777216 && qle (tauP T a b) (tauN T a b) 16777216 672 0 1000)
      (qle (tauP T a b) (tauN T a b) 16777216 0 1 1000)) b) 13

end N13.Cell
