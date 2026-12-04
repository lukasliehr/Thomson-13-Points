module

public import N13.Local.Cubic
public import N13.Local.Small

/-!
# The local constants for thirteen points: the statement from the checks of the kernel

`g7_of`: if the kernel accepts the nine checks of `N13/Local/Kernel.lean` for the data `D` (for the cubic form: the
39 blocks of the table and the 780 entries of the Gram matrix), then the statement `G7` of `N13/Local/Forms.lean`
holds for the reference configuration `rp D`, the coefficients `ra D`, `rb D`, `rc D` and the constants of the
checks. The constants `kappa = nk / dk`, `sigma² = ns / ds` and `c3 = nc / dc` enter the checks as integers at the
scales `2^181`, `2^120` and `36 * 2^1200`.

This file is `N11/Local/Main.lean` with thirteen points in place of eleven (39 coordinates in place of 33), written by
`N13/local/port.py`; it is not edited by hand. The statement that it serves is called G7 in the route for eleven
points; here it is the local statement of the cell theorem for 13 points.
-/

set_option exponentiation.threshold 100000

@[expose] public section

namespace N13.Local

open Finset CAP

/-- **The statement G7 from the checks of the kernel.** -/
theorem g7_of (D : Dat) (E Gam Ra Rb Rc ne tmax kap K sig KR off c3s : ℕ) (tab : List (List (List ℕ)))
    (PQ : PSD.Params) (rowsQ colsQ : ℕ) (PR : PSD.Params) (rowsR colsR : ℕ) (PC : PSD.Params) (rowsC colsC : ℕ)
    (nk dk Kp ns ds nc dc : ℕ)
    (henc : encOk D E = true) (hsym : symOk D = true) (hgrad : gradOk D Gam = true)
    (hrows : rowsOk D Ra Rb Rc = true) (hnorm : normOk D ne = true) (htop : topOk D tmax = true)
    (hhess : hessOk D kap K PQ rowsQ colsQ = true) (hrig : rigOk D sig KR PR rowsR colsR = true)
    (htab : ∀ a, a < 39 → tabOk D off (getLLN tab a) a = true) (hcub : cubOk tab PC rowsC colsC = true)
    (hw : ∀ k s, k < 39 → s < 39 - k → wEntOk off c3s tab PC rowsC k s = true)
    (hk : kap * dk = nk * 2 ^ 181) (hdk : 0 < dk) (hK : K = Kp * 2 ^ 61)
    (hs : sig * ds = ns * 2 ^ 120) (hds : 0 < ds)
    (hc : c3s * dc ^ 2 = 36 * nc ^ 2 * 2 ^ 1200) (hdc : 0 < dc) :
    G7 (rp D) (ra D) (rb D) (rc D)
      { eps := (E : ℝ) / 2 ^ 60, gam := (Gam : ℝ) / 2 ^ 240, ra := (Ra : ℝ) / 2 ^ 60, rb := (Rb : ℝ) / 2 ^ 60,
        rc := (Rc : ℝ) / 2 ^ 60, nu := (ne : ℝ) / 2 ^ 120, tmax := (tmax : ℝ) / 2 ^ 120,
        kappa := (nk : ℝ) / (dk : ℝ), penQ := (Kp : ℝ), sigma2 := (ns : ℝ) / (ds : ℝ), penR := (KR : ℝ),
        c3 := (nc : ℝ) / (dc : ℝ) } where
  norm := norm D ne hnorm
  top := top D tmax htop
  sym := sym D hsym
  enc := enc D E henc
  grad := grad D Gam hgrad
  rows := rows D Ra Rb Rc hrows
  hess := hess D kap K PQ rowsQ colsQ hhess nk dk Kp hk hdk hK
  rig := rig D sig KR PR rowsR colsR hrig ns ds hs hds
  cub := cub D off c3s tab PC rowsC colsC htab hcub hw nc dc hdc hc

end N13.Local
