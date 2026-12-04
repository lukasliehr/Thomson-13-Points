module

public import N11.ParallelResearch1.Circ.UpperKernel
public import N11.ParallelResearch1.Circ.CellKernel

/-!
# An explicit configuration in a cell: the check (`Init` and kernel modules only)

`ptInIv p q I`: the inner product of the rational points `p`, `q` lies in the interval `I`, in integers: with
`1 - ⟨p, q⟩ = (wPos - wNeg) / (d_p d_q)` and the ends `(lp - ln) / ld`, `(hp - hn) / hd` of `I`,

    ld wPos + lp d_p d_q ≤ (ld + ln) d_p d_q + ld wNeg,      (hd + hn) d_p d_q + hd wNeg ≤ hd wPos + hp d_p d_q.

`cellOk N pts iv`: this holds for all pairs `a < b < N` of the points of a list. Soundness: `N13/Cell/In.lean`.
-/

@[expose] public section

namespace N13.Cell

open CAP CAP.Wsos N11.Circ

/-- The inner product of two rational points lies in an interval. -/
noncomputable def ptInIv (p q : Pt) (I : Ival) : Bool :=
  Nat.blt 0 I.ld && Nat.blt 0 I.hd
    && Nat.ble (Nat.add (Nat.mul I.ld (wPos p q)) (Nat.mul I.lp (Nat.mul p.d q.d)))
        (Nat.add (Nat.mul (Nat.add I.ld I.ln) (Nat.mul p.d q.d)) (Nat.mul I.ld (wNeg p q)))
    && Nat.ble (Nat.add (Nat.mul (Nat.add I.hd I.hn) (Nat.mul p.d q.d)) (Nat.mul I.hd (wNeg p q)))
        (Nat.add (Nat.mul I.hd (wPos p q)) (Nat.mul I.hp (Nat.mul p.d q.d)))

/-- The first `N` points of a list lie in a cell. -/
noncomputable def cellOk (N : Nat) (pts : List Pt) (iv : Nat → Nat → Ival) : Bool :=
  allN (fun b => allN (fun a => ptInIv (nthPt pts a) (nthPt pts b) (iv a b)) b) N

end N13.Cell
