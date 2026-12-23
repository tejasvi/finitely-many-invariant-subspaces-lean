import FinInv.ThmBSuffA
import FinInv.ThmBSuffB
import FinInv.ThmBSuffFC
import FinInv.AsmFinal

/-!
# Theorem B, sufficiency with at most one factor (a), and the finite-dimensional case

* `thmB_suff_one_rel : stmt_thm_base0 → stmt_thmB_suff_one`: Theorem B's sufficiency when (a) holds for at most one
  factor, relative to Theorem 4.1 for `ℋ' = 0` (through Theorem A's sufficiency, `thmA_suff_of_base0`). It is the
  induction `thmB_suff_one_of` (`FinInv/ThmBSuffA.lean`) with the Jordan blocks (`jordan_hyp`,
  `FinInv/ThmBSuffFA.lean`) and Case (b) (`prodB_hyp`, `FinInv/ThmBSuffB.lean`).
* `thmB_fd : stmt_thmB_fd`: the finite-dimensional case [BF67], both directions, with no premise. The "if" is the same
  induction without a factor (a); the "only if" is `fd_nec` (`FinInv/ThmBSuffFC.lean`).

The premise `stmt_thm_base0` is proved as `thm_base0` (`FinInv/Base0Main.lean`), which gives `thmB_suff_one` without a
premise (`FinInv/Base0Use.lean`). The sufficiency for any number of factors (a) is `ThmB.thmB_suff`, and Theorem B as an
equivalence is `ThmB.thmB_iff` (`FinInv/ThmBGen.lean`).
-/

namespace FinInv
namespace ThmB

/-- **Theorem B**, sufficiency, when (a) holds for at most one factor, relative to Theorem 4.1 for `ℋ' = 0`. -/
theorem thmB_suff_one_rel (h : stmt_thm_base0) : stmt_thmB_suff_one :=
  ThmBSuffA.thmB_suff_one_of jordan_hyp prodB_hyp (thmA_suff_of_base0 h)

/-- **The finite-dimensional case** of Theorem B [BF67], both directions. -/
theorem thmB_fd : stmt_thmB_fd :=
  ThmBSuffA.thmB_fd_of jordan_hyp prodB_hyp fd_nec

end ThmB
end FinInv
