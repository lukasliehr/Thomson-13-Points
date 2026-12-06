module

public import N13.Analytic.Symmetry
public import Certificates.Route.N13R
public import Certificates.Theorem.N13T

/-!
# The Thomson problem for 13 points, with the symmetry of the minimizer

`thomson13Sym : N13.Thomson13Sym`: the theorem `N13.T17A.thomson13`, and the minimizer is mapped to itself by the
reflections `x ↦ -x` and `y ↦ -y` of `ℝ³`, with the relabellings `N13.sigX` and `N13.sigY` of its points.

The library theorem `N13.cellThomson13Sym_of` needs one more computational statement than `N13.cellThomson13_of`:
the reference configuration `rp N13L.dat` of the local statement is mapped to itself by the two reflections with
these relabellings (`symX`, `symY`). The coordinates of the reference configuration are multiples of `2^-60`; the
module `N13T` reads each of them from the data by an evaluation of the kernel (`N13T.gp_i_k`). The 78 identities
below compare these values: `px_i_k` is the identity for the point `i` and the coordinate `k` under `x ↦ -x`, and
`py_i_k` under `y ↦ -y`.

`N13R.route` and the theorem of the cell with the symmetry then give the theorem (`N13.thomson13Sym_of`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

@[expose] public section

namespace N13.T17S

open N13 N13.Local N13.Analytic

theorem px_0_0 : rp N13L.dat 0 0 = -1 * rp N13L.dat 0 0 := by
  rw [N13T.rp_val N13T.gp_0_0]
  norm_num

theorem px_0_1 : rp N13L.dat 0 1 = 1 * rp N13L.dat 0 1 := by
  rw [N13T.rp_val N13T.gp_0_1]
  norm_num

theorem px_0_2 : rp N13L.dat 0 2 = 1 * rp N13L.dat 0 2 := by
  rw [N13T.rp_val N13T.gp_0_2]
  norm_num

theorem px_1_0 : rp N13L.dat 1 0 = -1 * rp N13L.dat 1 0 := by
  rw [N13T.rp_val N13T.gp_1_0]
  norm_num

theorem px_1_1 : rp N13L.dat 1 1 = 1 * rp N13L.dat 1 1 := by
  rw [N13T.rp_val N13T.gp_1_1]
  norm_num

theorem px_1_2 : rp N13L.dat 1 2 = 1 * rp N13L.dat 1 2 := by
  rw [N13T.rp_val N13T.gp_1_2]
  norm_num

theorem px_2_0 : rp N13L.dat 2 0 = -1 * rp N13L.dat 2 0 := by
  rw [N13T.rp_val N13T.gp_2_0]
  norm_num

theorem px_2_1 : rp N13L.dat 2 1 = 1 * rp N13L.dat 2 1 := by
  rw [N13T.rp_val N13T.gp_2_1]
  norm_num

theorem px_2_2 : rp N13L.dat 2 2 = 1 * rp N13L.dat 2 2 := by
  rw [N13T.rp_val N13T.gp_2_2]
  norm_num

theorem px_3_0 : rp N13L.dat 3 0 = -1 * rp N13L.dat 3 0 := by
  rw [N13T.rp_val N13T.gp_3_0]
  norm_num

theorem px_3_1 : rp N13L.dat 3 1 = 1 * rp N13L.dat 3 1 := by
  rw [N13T.rp_val N13T.gp_3_1]
  norm_num

theorem px_3_2 : rp N13L.dat 3 2 = 1 * rp N13L.dat 3 2 := by
  rw [N13T.rp_val N13T.gp_3_2]
  norm_num

theorem px_4_0 : rp N13L.dat 4 0 = -1 * rp N13L.dat 4 0 := by
  rw [N13T.rp_val N13T.gp_4_0]
  norm_num

theorem px_4_1 : rp N13L.dat 4 1 = 1 * rp N13L.dat 4 1 := by
  rw [N13T.rp_val N13T.gp_4_1]
  norm_num

theorem px_4_2 : rp N13L.dat 4 2 = 1 * rp N13L.dat 4 2 := by
  rw [N13T.rp_val N13T.gp_4_2]
  norm_num

theorem px_5_0 : rp N13L.dat 6 0 = -1 * rp N13L.dat 5 0 := by
  rw [N13T.rp_val N13T.gp_6_0, N13T.rp_val N13T.gp_5_0]
  norm_num

theorem px_5_1 : rp N13L.dat 6 1 = 1 * rp N13L.dat 5 1 := by
  rw [N13T.rp_val N13T.gp_6_1, N13T.rp_val N13T.gp_5_1]
  norm_num

theorem px_5_2 : rp N13L.dat 6 2 = 1 * rp N13L.dat 5 2 := by
  rw [N13T.rp_val N13T.gp_6_2, N13T.rp_val N13T.gp_5_2]
  norm_num

theorem px_6_0 : rp N13L.dat 5 0 = -1 * rp N13L.dat 6 0 := by
  rw [N13T.rp_val N13T.gp_5_0, N13T.rp_val N13T.gp_6_0]
  norm_num

theorem px_6_1 : rp N13L.dat 5 1 = 1 * rp N13L.dat 6 1 := by
  rw [N13T.rp_val N13T.gp_5_1, N13T.rp_val N13T.gp_6_1]
  norm_num

theorem px_6_2 : rp N13L.dat 5 2 = 1 * rp N13L.dat 6 2 := by
  rw [N13T.rp_val N13T.gp_5_2, N13T.rp_val N13T.gp_6_2]
  norm_num

theorem px_7_0 : rp N13L.dat 8 0 = -1 * rp N13L.dat 7 0 := by
  rw [N13T.rp_val N13T.gp_8_0, N13T.rp_val N13T.gp_7_0]
  norm_num

theorem px_7_1 : rp N13L.dat 8 1 = 1 * rp N13L.dat 7 1 := by
  rw [N13T.rp_val N13T.gp_8_1, N13T.rp_val N13T.gp_7_1]
  norm_num

theorem px_7_2 : rp N13L.dat 8 2 = 1 * rp N13L.dat 7 2 := by
  rw [N13T.rp_val N13T.gp_8_2, N13T.rp_val N13T.gp_7_2]
  norm_num

theorem px_8_0 : rp N13L.dat 7 0 = -1 * rp N13L.dat 8 0 := by
  rw [N13T.rp_val N13T.gp_7_0, N13T.rp_val N13T.gp_8_0]
  norm_num

theorem px_8_1 : rp N13L.dat 7 1 = 1 * rp N13L.dat 8 1 := by
  rw [N13T.rp_val N13T.gp_7_1, N13T.rp_val N13T.gp_8_1]
  norm_num

theorem px_8_2 : rp N13L.dat 7 2 = 1 * rp N13L.dat 8 2 := by
  rw [N13T.rp_val N13T.gp_7_2, N13T.rp_val N13T.gp_8_2]
  norm_num

theorem px_9_0 : rp N13L.dat 11 0 = -1 * rp N13L.dat 9 0 := by
  rw [N13T.rp_val N13T.gp_11_0, N13T.rp_val N13T.gp_9_0]
  norm_num

theorem px_9_1 : rp N13L.dat 11 1 = 1 * rp N13L.dat 9 1 := by
  rw [N13T.rp_val N13T.gp_11_1, N13T.rp_val N13T.gp_9_1]
  norm_num

theorem px_9_2 : rp N13L.dat 11 2 = 1 * rp N13L.dat 9 2 := by
  rw [N13T.rp_val N13T.gp_11_2, N13T.rp_val N13T.gp_9_2]
  norm_num

theorem px_10_0 : rp N13L.dat 12 0 = -1 * rp N13L.dat 10 0 := by
  rw [N13T.rp_val N13T.gp_12_0, N13T.rp_val N13T.gp_10_0]
  norm_num

theorem px_10_1 : rp N13L.dat 12 1 = 1 * rp N13L.dat 10 1 := by
  rw [N13T.rp_val N13T.gp_12_1, N13T.rp_val N13T.gp_10_1]
  norm_num

theorem px_10_2 : rp N13L.dat 12 2 = 1 * rp N13L.dat 10 2 := by
  rw [N13T.rp_val N13T.gp_12_2, N13T.rp_val N13T.gp_10_2]
  norm_num

theorem px_11_0 : rp N13L.dat 9 0 = -1 * rp N13L.dat 11 0 := by
  rw [N13T.rp_val N13T.gp_9_0, N13T.rp_val N13T.gp_11_0]
  norm_num

theorem px_11_1 : rp N13L.dat 9 1 = 1 * rp N13L.dat 11 1 := by
  rw [N13T.rp_val N13T.gp_9_1, N13T.rp_val N13T.gp_11_1]
  norm_num

theorem px_11_2 : rp N13L.dat 9 2 = 1 * rp N13L.dat 11 2 := by
  rw [N13T.rp_val N13T.gp_9_2, N13T.rp_val N13T.gp_11_2]
  norm_num

theorem px_12_0 : rp N13L.dat 10 0 = -1 * rp N13L.dat 12 0 := by
  rw [N13T.rp_val N13T.gp_10_0, N13T.rp_val N13T.gp_12_0]
  norm_num

theorem px_12_1 : rp N13L.dat 10 1 = 1 * rp N13L.dat 12 1 := by
  rw [N13T.rp_val N13T.gp_10_1, N13T.rp_val N13T.gp_12_1]
  norm_num

theorem px_12_2 : rp N13L.dat 10 2 = 1 * rp N13L.dat 12 2 := by
  rw [N13T.rp_val N13T.gp_10_2, N13T.rp_val N13T.gp_12_2]
  norm_num

/-- The reference configuration is mapped to itself by the reflection `x ↦ -x`, with the relabelling
`sigX` of its points. -/
theorem symX : ∀ (i : Fin 13) (k : Fin 3), rp N13L.dat (sigX i) k = sgnX k * rp N13L.dat i k := by
  intro i k
  fin_cases i <;> fin_cases k
  · exact px_0_0
  · exact px_0_1
  · exact px_0_2
  · exact px_1_0
  · exact px_1_1
  · exact px_1_2
  · exact px_2_0
  · exact px_2_1
  · exact px_2_2
  · exact px_3_0
  · exact px_3_1
  · exact px_3_2
  · exact px_4_0
  · exact px_4_1
  · exact px_4_2
  · exact px_5_0
  · exact px_5_1
  · exact px_5_2
  · exact px_6_0
  · exact px_6_1
  · exact px_6_2
  · exact px_7_0
  · exact px_7_1
  · exact px_7_2
  · exact px_8_0
  · exact px_8_1
  · exact px_8_2
  · exact px_9_0
  · exact px_9_1
  · exact px_9_2
  · exact px_10_0
  · exact px_10_1
  · exact px_10_2
  · exact px_11_0
  · exact px_11_1
  · exact px_11_2
  · exact px_12_0
  · exact px_12_1
  · exact px_12_2

theorem py_0_0 : rp N13L.dat 0 0 = 1 * rp N13L.dat 0 0 := by
  rw [N13T.rp_val N13T.gp_0_0]
  norm_num

theorem py_0_1 : rp N13L.dat 0 1 = -1 * rp N13L.dat 0 1 := by
  rw [N13T.rp_val N13T.gp_0_1]
  norm_num

theorem py_0_2 : rp N13L.dat 0 2 = 1 * rp N13L.dat 0 2 := by
  rw [N13T.rp_val N13T.gp_0_2]
  norm_num

theorem py_1_0 : rp N13L.dat 2 0 = 1 * rp N13L.dat 1 0 := by
  rw [N13T.rp_val N13T.gp_2_0, N13T.rp_val N13T.gp_1_0]
  norm_num

theorem py_1_1 : rp N13L.dat 2 1 = -1 * rp N13L.dat 1 1 := by
  rw [N13T.rp_val N13T.gp_2_1, N13T.rp_val N13T.gp_1_1]
  norm_num

theorem py_1_2 : rp N13L.dat 2 2 = 1 * rp N13L.dat 1 2 := by
  rw [N13T.rp_val N13T.gp_2_2, N13T.rp_val N13T.gp_1_2]
  norm_num

theorem py_2_0 : rp N13L.dat 1 0 = 1 * rp N13L.dat 2 0 := by
  rw [N13T.rp_val N13T.gp_1_0, N13T.rp_val N13T.gp_2_0]
  norm_num

theorem py_2_1 : rp N13L.dat 1 1 = -1 * rp N13L.dat 2 1 := by
  rw [N13T.rp_val N13T.gp_1_1, N13T.rp_val N13T.gp_2_1]
  norm_num

theorem py_2_2 : rp N13L.dat 1 2 = 1 * rp N13L.dat 2 2 := by
  rw [N13T.rp_val N13T.gp_1_2, N13T.rp_val N13T.gp_2_2]
  norm_num

theorem py_3_0 : rp N13L.dat 4 0 = 1 * rp N13L.dat 3 0 := by
  rw [N13T.rp_val N13T.gp_4_0, N13T.rp_val N13T.gp_3_0]
  norm_num

theorem py_3_1 : rp N13L.dat 4 1 = -1 * rp N13L.dat 3 1 := by
  rw [N13T.rp_val N13T.gp_4_1, N13T.rp_val N13T.gp_3_1]
  norm_num

theorem py_3_2 : rp N13L.dat 4 2 = 1 * rp N13L.dat 3 2 := by
  rw [N13T.rp_val N13T.gp_4_2, N13T.rp_val N13T.gp_3_2]
  norm_num

theorem py_4_0 : rp N13L.dat 3 0 = 1 * rp N13L.dat 4 0 := by
  rw [N13T.rp_val N13T.gp_3_0, N13T.rp_val N13T.gp_4_0]
  norm_num

theorem py_4_1 : rp N13L.dat 3 1 = -1 * rp N13L.dat 4 1 := by
  rw [N13T.rp_val N13T.gp_3_1, N13T.rp_val N13T.gp_4_1]
  norm_num

theorem py_4_2 : rp N13L.dat 3 2 = 1 * rp N13L.dat 4 2 := by
  rw [N13T.rp_val N13T.gp_3_2, N13T.rp_val N13T.gp_4_2]
  norm_num

theorem py_5_0 : rp N13L.dat 5 0 = 1 * rp N13L.dat 5 0 := by
  rw [N13T.rp_val N13T.gp_5_0]
  norm_num

theorem py_5_1 : rp N13L.dat 5 1 = -1 * rp N13L.dat 5 1 := by
  rw [N13T.rp_val N13T.gp_5_1]
  norm_num

theorem py_5_2 : rp N13L.dat 5 2 = 1 * rp N13L.dat 5 2 := by
  rw [N13T.rp_val N13T.gp_5_2]
  norm_num

theorem py_6_0 : rp N13L.dat 6 0 = 1 * rp N13L.dat 6 0 := by
  rw [N13T.rp_val N13T.gp_6_0]
  norm_num

theorem py_6_1 : rp N13L.dat 6 1 = -1 * rp N13L.dat 6 1 := by
  rw [N13T.rp_val N13T.gp_6_1]
  norm_num

theorem py_6_2 : rp N13L.dat 6 2 = 1 * rp N13L.dat 6 2 := by
  rw [N13T.rp_val N13T.gp_6_2]
  norm_num

theorem py_7_0 : rp N13L.dat 7 0 = 1 * rp N13L.dat 7 0 := by
  rw [N13T.rp_val N13T.gp_7_0]
  norm_num

theorem py_7_1 : rp N13L.dat 7 1 = -1 * rp N13L.dat 7 1 := by
  rw [N13T.rp_val N13T.gp_7_1]
  norm_num

theorem py_7_2 : rp N13L.dat 7 2 = 1 * rp N13L.dat 7 2 := by
  rw [N13T.rp_val N13T.gp_7_2]
  norm_num

theorem py_8_0 : rp N13L.dat 8 0 = 1 * rp N13L.dat 8 0 := by
  rw [N13T.rp_val N13T.gp_8_0]
  norm_num

theorem py_8_1 : rp N13L.dat 8 1 = -1 * rp N13L.dat 8 1 := by
  rw [N13T.rp_val N13T.gp_8_1]
  norm_num

theorem py_8_2 : rp N13L.dat 8 2 = 1 * rp N13L.dat 8 2 := by
  rw [N13T.rp_val N13T.gp_8_2]
  norm_num

theorem py_9_0 : rp N13L.dat 10 0 = 1 * rp N13L.dat 9 0 := by
  rw [N13T.rp_val N13T.gp_10_0, N13T.rp_val N13T.gp_9_0]
  norm_num

theorem py_9_1 : rp N13L.dat 10 1 = -1 * rp N13L.dat 9 1 := by
  rw [N13T.rp_val N13T.gp_10_1, N13T.rp_val N13T.gp_9_1]
  norm_num

theorem py_9_2 : rp N13L.dat 10 2 = 1 * rp N13L.dat 9 2 := by
  rw [N13T.rp_val N13T.gp_10_2, N13T.rp_val N13T.gp_9_2]
  norm_num

theorem py_10_0 : rp N13L.dat 9 0 = 1 * rp N13L.dat 10 0 := by
  rw [N13T.rp_val N13T.gp_9_0, N13T.rp_val N13T.gp_10_0]
  norm_num

theorem py_10_1 : rp N13L.dat 9 1 = -1 * rp N13L.dat 10 1 := by
  rw [N13T.rp_val N13T.gp_9_1, N13T.rp_val N13T.gp_10_1]
  norm_num

theorem py_10_2 : rp N13L.dat 9 2 = 1 * rp N13L.dat 10 2 := by
  rw [N13T.rp_val N13T.gp_9_2, N13T.rp_val N13T.gp_10_2]
  norm_num

theorem py_11_0 : rp N13L.dat 12 0 = 1 * rp N13L.dat 11 0 := by
  rw [N13T.rp_val N13T.gp_12_0, N13T.rp_val N13T.gp_11_0]
  norm_num

theorem py_11_1 : rp N13L.dat 12 1 = -1 * rp N13L.dat 11 1 := by
  rw [N13T.rp_val N13T.gp_12_1, N13T.rp_val N13T.gp_11_1]
  norm_num

theorem py_11_2 : rp N13L.dat 12 2 = 1 * rp N13L.dat 11 2 := by
  rw [N13T.rp_val N13T.gp_12_2, N13T.rp_val N13T.gp_11_2]
  norm_num

theorem py_12_0 : rp N13L.dat 11 0 = 1 * rp N13L.dat 12 0 := by
  rw [N13T.rp_val N13T.gp_11_0, N13T.rp_val N13T.gp_12_0]
  norm_num

theorem py_12_1 : rp N13L.dat 11 1 = -1 * rp N13L.dat 12 1 := by
  rw [N13T.rp_val N13T.gp_11_1, N13T.rp_val N13T.gp_12_1]
  norm_num

theorem py_12_2 : rp N13L.dat 11 2 = 1 * rp N13L.dat 12 2 := by
  rw [N13T.rp_val N13T.gp_11_2, N13T.rp_val N13T.gp_12_2]
  norm_num

/-- The reference configuration is mapped to itself by the reflection `y ↦ -y`, with the relabelling
`sigY` of its points. -/
theorem symY : ∀ (i : Fin 13) (k : Fin 3), rp N13L.dat (sigY i) k = sgnY k * rp N13L.dat i k := by
  intro i k
  fin_cases i <;> fin_cases k
  · exact py_0_0
  · exact py_0_1
  · exact py_0_2
  · exact py_1_0
  · exact py_1_1
  · exact py_1_2
  · exact py_2_0
  · exact py_2_1
  · exact py_2_2
  · exact py_3_0
  · exact py_3_1
  · exact py_3_2
  · exact py_4_0
  · exact py_4_1
  · exact py_4_2
  · exact py_5_0
  · exact py_5_1
  · exact py_5_2
  · exact py_6_0
  · exact py_6_1
  · exact py_6_2
  · exact py_7_0
  · exact py_7_1
  · exact py_7_2
  · exact py_8_0
  · exact py_8_1
  · exact py_8_2
  · exact py_9_0
  · exact py_9_1
  · exact py_9_2
  · exact py_10_0
  · exact py_10_1
  · exact py_10_2
  · exact py_11_0
  · exact py_11_1
  · exact py_11_2
  · exact py_12_0
  · exact py_12_1
  · exact py_12_2

/-- **The Thomson problem for 13 points in the cell of the pattern of the candidate, with the symmetry**: the
theorem `N13T.cellThomson13`, and the minimizer of the cell is mapped to itself by the two reflections. -/
theorem cellThomson13Sym : N13.CellThomson13Sym :=
  N13.cellThomson13Sym_of N13L.g7 N13T.consts_ok N13T.cell_hyp N13T.link_le N13T.tau_margin N13T.nonempty
    N13T.dec_ok symX symY

/-- **The Thomson problem for 13 points, with the symmetry.** The Coulomb energy of thirteen distinct points of the
unit sphere of `ℝ³` has a minimizer within `10⁻¹⁰` of the decimal candidate; its energy lies in
`(58.853230512, 58.853230612]`; every configuration with this energy is the image of the minimizer under an
orthogonal map and a relabelling; and the minimizer is mapped to itself by the reflections `x ↦ -x` and `y ↦ -y`. -/
theorem thomson13Sym : N13.Thomson13Sym :=
  N13.thomson13Sym_of N13R.route cellThomson13Sym

end N13.T17S

/-- info: 'N13.T17S.cellThomson13Sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N13.T17S.cellThomson13Sym

/-- info: 'N13.T17S.thomson13Sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N13.T17S.thomson13Sym
