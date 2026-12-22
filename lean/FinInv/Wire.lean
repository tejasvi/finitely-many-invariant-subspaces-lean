import FinInv.NecC
import FinInv.PosD
import FinInv.ChainB

/-!
# Corollary 1.2 (first sentence and necessity) and the example of chains

* `cor_posets_form`, `cor_posets_nec`: the first sentence of Corollary 1.2 and the necessity of (i)–(iii), from
  Proposition 2.2 (`prop_nec`), which makes the labelling of `LatL T` admissible.
* `chain_op_of_suff`: the example of chains in the introduction, from the necessity in Theorem A (`thmA_nec`) and its
  sufficiency (`stmt_thmA_suff`, a premise).
-/

namespace FinInv

/-- **Corollary 1.2** (`cor:posets`), first sentence. -/
theorem cor_posets_form : stmt_cor_posets_form := cor_posets_form_of prop_nec

/-- **Corollary 1.2** (`cor:posets`), necessity of (i)–(iii). -/
theorem cor_posets_nec : stmt_cor_posets_nec := cor_posets_nec_of prop_nec

/-- **The example of chains** (introduction), given the sufficiency in Theorem A. -/
theorem chain_op_of_suff (hS : stmt_thmA_suff) : stmt_chain_op := chain_op_of thmA_nec hS

end FinInv
