module

public import N11.ParallelResearch1.Circ.EnumKernel

/-!
# The enumeration of contact graphs for 13 points: the check of a row that is a tree (`Init` and kernel modules only)

A *table* of patterns is a natural number with 80 bits for every pattern (`tabAt`; thirteen vertices have 78 pairs).
A map of vertices has four bits for every vertex (`N11.Circ.dig`), and `N11.Circ.embOk m h n g s` says that the map
`s` embeds the pattern `h` on `m` vertices into the pattern `g` on `n` vertices.

A level `k` has the table `F` of the patterns on `k` vertices that are kept, the table `F1` of those on `k + 1`
vertices, and for every size `m` a table `B m` of patterns that are excluded (with `Bc m` entries). For a pattern `g`
of `F` and a set `S` of vertices below `k`, the *extension* is the pattern `g + S * 2 ^ pairs k` on `k + 1` vertices.
In the table for 11 points a row holds one entry for every `S < 2 ^ k` (`N11.Circ.rowOk`). Here a row is the list of
the leaves of a binary tree in preorder. The tree decides the vertices `0, 1, 2, …` in this order: first "not in
`S`", then "in `S`". A leaf of the depth `d` belongs to a set `I` of vertices below `d` and stands for all `S` with
`S mod 2 ^ d = I`. It is accepted (`leafOk`) if

* its kind is `1`, `d = k`, and the map embeds the pattern `j < c1` of `F1` into the extension by `I` (the extension
  is that pattern with other labels), or
* its kind is `2`, and the map embeds the pattern `j < Bc m` of `B m` into the extension by `I` with all images
  among the vertices below `d` and the new vertex `k` (`below`). The adjacencies of these vertices are the same in
  the extension by every `S` of the leaf, so that each of these extensions contains the excluded pattern.

A leaf is a number: the kind in the bits 0 and 1, the depth in the bits 2 to 5, the size `m` in the bits 6 to 9, the
index `j` in the bits 10 to 25, the map from the bit 26 on. A row is a number: the number `n` of its leaves in the
bits 0 to 15, then 80 bits for every leaf.

`rowOk`: a fold over the leaves with a stack of the subtrees that are still to come; an entry of the stack is
`I * 16 + d`. The leaf that is read when the subtree `(d0, I)` is on top has a depth `d ≥ d0` and stands for the
leftmost leaf of this subtree (the vertices `d0, …, d - 1` are not in `S`); the subtrees in which one of these
vertices is in `S` are pushed, the deepest on top (`pushGo`). At the end the stack is empty.

The checks are bit-exact with `N13/enum/enumref13.py`, which was written first; their use is `N13.Enum.step`
(`Tree.lean`).
-/

@[expose] public section

namespace N13.Enum

open CAP CAP.Wsos N11.Circ

/-- The entry `j` of a table of patterns: 80 bits each. -/
noncomputable def tabAt (T j : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 80 j)) 1208925819614629174706175

/-- The kind, the depth, the size, the index and the map of a leaf. -/
noncomputable def leafKind (e : Nat) : Nat := Nat.land e 3

noncomputable def leafD (e : Nat) : Nat := Nat.land (Nat.shiftRight e 2) 15

noncomputable def leafM (e : Nat) : Nat := Nat.land (Nat.shiftRight e 6) 15

noncomputable def leafJ (e : Nat) : Nat := Nat.land (Nat.shiftRight e 10) 65535

noncomputable def leafS (e : Nat) : Nat := Nat.shiftRight e 26

/-- Every image of the map `s` on `0, …, m - 1` is a vertex below `d` or the vertex `k`. -/
noncomputable def below (m s k d : Nat) : Bool :=
  allN (fun a => strict (dig s a) fun sa => Nat.blt sa d || Nat.beq sa k) m

/-- The leaf `e` of the depth `d` with the set `I` of vertices below `d` is accepted for the pattern `g` on `k`
vertices; `pk = 2 ^ pairs k`. -/
noncomputable def leafOk (k g F1 c1 : Nat) (B Bc : List Nat) (pk d I e : Nat) : Bool :=
  strict (Nat.add g (Nat.mul I pk)) fun gx => strict (leafM e) fun m => strict (leafJ e) fun j =>
    strict (leafS e) fun s => strict (leafKind e) fun kind =>
      cond (Nat.beq kind 1)
        (Nat.beq d k && Nat.beq m (Nat.succ k) && Nat.blt j c1
          && strict (tabAt F1 j) fun h => embOk (Nat.succ k) h (Nat.succ k) gx s)
        (Nat.beq kind 2 && Nat.blt j (nth Bc m) && below m s k d
          && strict (tabAt (nth B m) j) fun h => embOk m h (Nat.succ k) gx s)

/-- The subtrees next to the leftmost path: for the `n` vertices `t, t + 1, …` the entry of the subtree in which
the vertex is in `S` and the vertices before it are not; the deepest comes on top. -/
noncomputable def pushGo (I : Nat) : Nat → Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ st => st)
    (fun _ ih t st => ih (Nat.succ t) (List.cons (Nat.add (Nat.mul (Nat.add I (Nat.pow 2 t)) 16) (Nat.succ t)) st))

/-- The fold over `n` leaves of the packed list `lv`, from the leaf `i` on, with the stack `st`. -/
noncomputable def rowGo (k g F1 c1 : Nat) (B Bc : List Nat) (pk lv : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ st => List.isEmpty st)
    (fun _ ih i st =>
      List.rec (motive := fun _ => Bool) false
        (fun top rest _ =>
          strict (Nat.land top 15) fun d0 => strict (Nat.shiftRight top 4) fun I =>
            strict (Nat.land (Nat.shiftRight lv (Nat.mul 80 i)) 1208925819614629174706175) fun e =>
              strict (leafD e) fun d =>
                Nat.ble d0 d && Nat.ble d k && leafOk k g F1 c1 B Bc pk d I e
                  && ih (Nat.succ i) (pushGo I (Nat.sub d d0) d0 rest))
        st)

/-- The row of the pattern `g` on `k` vertices is accepted. -/
noncomputable def rowOk (k g F1 c1 : Nat) (B Bc : List Nat) (row : Nat) : Bool :=
  strict (Nat.pow 2 (pairs k)) fun pk => Nat.blt g pk
    && rowGo k g F1 c1 B Bc pk (Nat.shiftRight row 16) (Nat.land row 65535) 0 [0]

/-- The rows of a list are accepted for the patterns `i, i + 1, …` of the table `F`. -/
noncomputable def rowsOk (k F F1 c1 : Nat) (B Bc : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun row _ ih i => (strict (tabAt F i) fun g => rowOk k g F1 c1 B Bc row) && ih (Nat.succ i))

/-- The entries `i0, i0 + 1, …` of the table `T` are the numbers of the list. -/
noncomputable def patsAt (T : Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun g _ ih i => Nat.beq (tabAt T i) g && ih (Nat.succ i))

end N13.Enum
