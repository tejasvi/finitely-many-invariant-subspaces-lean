import FinInv.Base0Main
import FinInv.AsmFinal
import FinInv.ThmBSuffMain
import FinInv.NecC

/-!
# Consequences of Theorem 4.1 for `ℋ' = 0`

The following results are proved elsewhere in this record from Theorem 4.1 for `ℋ' = 0` (`stmt_thm_base0`), which is
`FinInv.thm_base0` (`FinInv/Base0Main.lean`). So they hold without a hypothesis on the existence of operators.

* `thmA_suff`: the sufficiency in Theorem A. With the necessity (`thmA_nec`) this gives Theorem A as an equivalence
  (`thmA_iff`).
* `cor_posets_suff`: the sufficiency of (i)–(iii) in Corollary 1.2. With `cor_posets_form` and `cor_posets_nec`
  (`FinInv/Wire.lean`) this is all of Corollary 1.2.
* `chain_op`: the example of chains in the introduction, both directions.
* `thmB_suff_one`: the sufficiency in Theorem B, if (a) holds for at most one factor. The general case and Theorem B as
  an equivalence are `ThmB.thmB_suff` and `ThmB.thmB_iff` (`FinInv/ThmBGen.lean`); the necessity is `ThmB.thmB_nec`.
-/

namespace FinInv

/-- **Theorem A**, sufficiency. -/
theorem thmA_suff : stmt_thmA_suff := thmA_suff_of_base0 thm_base0

/-- **Theorem A**: let `(L, t)` be a finite labelled lattice and `Σ` a nonempty, compact and connected set. There is a
bounded operator `T` on `ℓ²` with `σ(T) = Σ` and `LatL T ≅ (L, t)` if and only if `t` is admissible and all finite
labels of `t` belong to `Σ`. -/
theorem thmA_iff (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ)
    (hc : IsCompact Sig) (hS : IsConnected Sig) :
    (∃ T : ISP.ell2 →L[ℂ] ISP.ell2, spectrum ℂ T = Sig ∧ IsLatL T L t) ↔ Admissible L t ∧ FinLabelsIn t Sig :=
  ⟨thmA_nec L t Sig, fun h => thmA_suff L t Sig hc hS h.1 h.2⟩

/-- **Corollary 1.2**, sufficiency of (i)–(iii). -/
theorem cor_posets_suff : stmt_cor_posets_suff := cor_posets_suff_of_base0 thm_base0

/-- **The example of chains** (introduction) for operators: which labellings of a finite chain occur. -/
theorem chain_op : stmt_chain_op := chain_op_of_base0 thm_base0

/-- **Theorem B**, sufficiency, when (a) holds for at most one factor. -/
theorem thmB_suff_one : stmt_thmB_suff_one := ThmB.thmB_suff_one_rel thm_base0

end FinInv
