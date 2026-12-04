module

public import N11.ParallelResearch1.Circ.Kernel
public import N11.ParallelResearch1.Circ.GraphKernel
public import N13.Cell.PatKernel

/-!
# Certificates of exclusion for 13 points: the weights of an even degree and the patterns (`Init` and kernel modules only)

Two functions that the kernel files of the route for 11 points have for the degree 6 and for the thresholds of 11
points only. They are bit-exact with `N13/enum/ref13.py`, which was written first.

* `stdWD`: the eight weights of a box certificate of an even degree. A triple type has the weights `1`, the two end
  points of the interval of each of its three variables, and the Gram determinant; a weight of degree `g` carries a
  sum of squares of polynomials of degree `(D - g) / 2`, rounded down: `3, 2, 1` for the degree 6
  (`N11.Circ.stdW`), `4, 3, 2` for the degree 8, `5, 4, 3` for the degree 10. The three degrees of the squares are
  arguments. Nothing has to be proved about this function: the checks read the weights that it returns.
* `patOk N k g q C Dm`: the certificate `C` with `q` classes and the domain `Dm` has the classes `0, …, k - 1` with
  one point each and the class `k` with the `N - k` further points; the classes above `k` are empty; the interval of
  the pair type `(a, b)`, `a < b < k`, is `[1/10, 773/1000]` if the pair is an edge of the pattern `g` and
  `[-1, 1/10]` otherwise (`N13.Cell.ivE`, `ivF`); the intervals of the pair types with the class `k` are
  `[-1, 773/1000]`; the domain has no further inequalities. This is `N11.Circ.patOk` with the intervals of 13
  points. Its use is `N13.Enum.excl_of_rows` (`Graph.lean`).
* `patCell g`: the cell of the pattern `g` as a table of intervals (`N11.Circ.patCell` with the intervals of 13
  points).
-/

@[expose] public section

namespace N13.Enum

open CAP CAP.Wsos N11.Circ N13.Cell

/-- The eight weights of the triple type `a ≤ b ≤ c` for squares of the degrees `dA` (weight `1`), `dB` (the end
points of the intervals) and `dC` (the Gram determinant); `cd` and `mul` hold their packed columns and multipliers. -/
noncomputable def stdWD (Dm : Dom) (w0 dA dB dC : Nat) (spA spB spC : Nat → Nat) (bnA bnB bnC rA rB rC : Nat)
    (a b c : Nat) (cd mul : List Nat) : List Weight :=
  [wOf [] dA rA spA w0 bnA (nth cd 0) (nth mul 0),
    wOf [loGen (Dm.iv a b) 1 0 0] dB rB spB w0 bnB (nth cd 1) (nth mul 1),
    wOf [hiGen (Dm.iv a b) 1 0 0] dB rB spB w0 bnB (nth cd 2) (nth mul 2),
    wOf [loGen (Dm.iv a c) 0 1 0] dB rB spB w0 bnB (nth cd 3) (nth mul 3),
    wOf [hiGen (Dm.iv a c) 0 1 0] dB rB spB w0 bnB (nth cd 4) (nth mul 4),
    wOf [loGen (Dm.iv b c) 0 0 1] dB rB spB w0 bnB (nth cd 5) (nth mul 5),
    wOf [hiGen (Dm.iv b c) 0 0 1] dB rB spB w0 bnB (nth cd 6) (nth mul 6),
    wOf [detGen] dC rC spC w0 bnC (nth cd 7) (nth mul 7)]

/-- The interval `[-1, 773/1000]` of a pair with a point without a label. -/
def ivFree : Ival := ⟨0, 1, 1, 773, 0, 1000⟩

/-- The certificate has the domain of the pattern `g` on `k` labelled points among `N` points, with the threshold
`1/10` and the upper end `773/1000`. -/
noncomputable def patOk (N k g q : Nat) (C : Cert) (Dm : Dom) : Bool :=
  Nat.blt k q && Nat.beq (Nat.add (C.n k) k) N
    && allN (fun c => Nat.ble c k || Nat.beq (C.n c) 0) q
    && allN (fun a => Nat.beq (C.n a) 1) k
    && allN (fun b => allN (fun a => ivalBeq (Dm.iv a b) (cond (tbit g (Nat.add (pairs b) a)) ivE ivF)) b) k
    && allN (fun a => Nat.beq (C.n k) 0 || ivalBeq (Dm.iv a k) ivFree) k
    && (Nat.ble (C.n k) 1 || ivalBeq (Dm.iv k k) ivFree)
    && List.isEmpty Dm.cuts

/-- The cell of a pattern: the interval `[1/10, 773/1000]` on its edges and `[-1, 1/10]` on the other pairs. The cell
`N13.Cell.patIv` of the pattern of the candidate is `patCell N13.Cell.patG`. -/
noncomputable def patCell (g : Nat) : Nat → Nat → Ival :=
  fun a b => cond (tbit g (Nat.add (pairs b) a)) ivE ivF

end N13.Enum
