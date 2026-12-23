import FinInv.ThmBA
import FinInv.ThmBSplit
import FinInv.ThmBFin

/-!
# Theorem B, necessity, relative to the Riesz decomposition

`thmB_nec_rel : stmt_riesz_split → stmt_thmB_nec`: `thmB_nec_of` (`FinInv/ThmBA.lean`) with the product decomposition
along an idempotent (`split_hyp : SplitHyp`, `FinInv/ThmBSplit.lean`) and the finite-dimensional factors
(`finDimHyp : FinDimHyp`, `FinInv/ThmBFin.lean`).

At the step "every `N ∈ Lat T` is invariant under the Riesz projections", the paper argues via the resolvent and
(2.1) (`eq:res`). The formal proof uses Remark 2.3 (`rem_hyper`, `FinInv/MoreB.lean`) instead: `Lat T` is finite and
the idempotent `P` of `stmt_riesz_split` commutes with `T`, so every `N ∈ Lat T` is invariant under `P`.
-/

namespace FinInv
namespace ThmB

/-- **Theorem B** (`thmB`), necessity, relative to the Riesz decomposition `stmt_riesz_split`. -/
theorem thmB_nec_rel (hR : stmt_riesz_split) : stmt_thmB_nec :=
  thmB_nec_of hR split_hyp finDimHyp

end ThmB
end FinInv
