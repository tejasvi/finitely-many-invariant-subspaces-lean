import FinInv.RieszD
import FinInv.ThmBMain

/-!
# The Riesz decomposition, and the necessity in Theorem B without a premise

* `riesz_split : stmt_riesz_split`: the Riesz decomposition as stated in `FinInv/SpecThmB.lean`. It is
  `FinInv.Riesz.exists_riesz_projection` (`FinInv/RieszD.lean`), which does not need `K₁` and `K₂` to be nonempty. The
  proof uses area integrals of `∂̄φ` against the resolvent, and no contour integrals.
* `thmB_nec : stmt_thmB_nec`: the necessity in **Theorem B** (`thmB`). It is `thmB_nec_rel` (`FinInv/ThmBMain.lean`)
  applied to `riesz_split`.
-/

namespace FinInv
namespace ThmB

/-- **The Riesz decomposition** for a splitting of the spectrum into two nonempty disjoint closed sets. -/
theorem riesz_split : stmt_riesz_split :=
  fun _ _ _ _ T _ _ _ _ hc₁ hc₂ hd hs => Riesz.exists_riesz_projection T hc₁ hc₂ hd hs

/-- **Theorem B** (`thmB`), necessity. -/
theorem thmB_nec : stmt_thmB_nec :=
  thmB_nec_rel riesz_split

end ThmB
end FinInv
