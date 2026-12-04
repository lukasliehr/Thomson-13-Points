module

public import N11.ParallelResearch1.Circ.CellKernel

/-!
# Cells of labelled points under a relabelling: the checks (`Init` and kernel modules only)

A relabelling is a list `g` of numbers: the label `a` becomes `gAt g a`.

* `permOk N g`: `g` maps the labels below `N` to labels below `N`, and no two of them to the same label.
* `ivsSubPerm N f d g`: for every pair `a < b < N` the interval of the cell `f` at the pair of the images of `a` and
  `b` is contained in the interval of the cell `d` at `(a, b)`. So the points of a configuration in `f`, read with
  the labels `g`, lie in `d` (`N13/Cell/Perm.lean`).

The cover of the cell of the pattern of the candidate for 13 points uses them: the slabs of an orbit of pairs under
the symmetries of the candidate are the images of one slab, and one certificate serves the orbit. The checks are
bit-exact with `N13/cell/cover13.py`.
-/

@[expose] public section

namespace N13.Cell

open CAP CAP.Wsos N11.Circ

/-- The entry `a` of a list of numbers (zero beyond the list). -/
noncomputable def gAt : List Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun t _ ih a => Nat.rec (motive := fun _ => Nat) t (fun j _ => ih j) a)

/-- The list maps the labels below `N` to labels below `N`, injectively. -/
noncomputable def permOk (N : Nat) (g : List Nat) : Bool :=
  allN (fun a => Nat.blt (gAt g a) N) N
    && allN (fun b => allN (fun a => cond (Nat.beq (gAt g a) (gAt g b)) false true) b) N

/-- The interval of `f` at the images of a pair is contained in the interval of `d` at the pair. -/
noncomputable def ivsSubPerm (N : Nat) (f d : Nat → Nat → Ival) (g : List Nat) : Bool :=
  allN (fun b => allN (fun a =>
    cond (Nat.blt (gAt g a) (gAt g b)) (subIv (f (gAt g a) (gAt g b)) (d a b))
      (subIv (f (gAt g b) (gAt g a)) (d a b))) b) N

end N13.Cell
