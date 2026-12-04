module

public import CAP.Wsos.Layout

/-!
# The layouts of the degrees 8 and 10

A certificate of degree `D` stores the coefficient of the monomial `x ^ a * y ^ b * z ^ c` of a polynomial of total
degree at most `D` in the slot `a + k1 * b + k2 * c` of a packed number. The map has to be injective on these
monomials (`CAP.Wsos.LayoutInj`); the theorem of soundness of the checker of a triple type
(`N11.Circ.checkTy2_sound`) has this as its only hypothesis on the degree.

`certgen/s3n9_box.py` chooses, for every degree, the pair `(k1, k2)` with the smallest `k2`: `(22, 28)` for the
degree 6 (`N11.Circ.layoutInj_6`), `(37, 45)` for the degree 8 and `(56, 66)` for the degree 10. The kernel
evaluates the test `CAP.Wsos.layoutOk`.
-/

@[expose] public section

namespace N13.Enum

open CAP.Wsos

set_option maxRecDepth 1000000 in
theorem layoutInj_8 : LayoutInj 8 37 45 := layoutInj_of_ok (by decide +kernel)

set_option maxRecDepth 1000000 in
theorem layoutInj_10 : LayoutInj 10 56 66 := layoutInj_of_ok (by decide +kernel)

end N13.Enum
