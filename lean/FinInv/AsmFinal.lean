import FinInv.AsmM
import FinInv.SevMain
import FinInv.OpF
import FinInv.PosEA
import FinInv.Wire

/-!
# Theorem A, sufficiency, and its consequences, relative to Theorem 4.1 for `ℋ' = 0`

* `thmA_suff_of_base0`: the sufficiency in Theorem A (`stmt_thmA_suff`) from Theorem 4.1 for `ℋ' = 0`
  (`stmt_thm_base0`), by the assembly `Asm.thmA_suff_of_several` with Theorem 6.1 (`Sev.thm_several`) and the
  compression to `𝓛₀^⊥` identified with `ℓ²` (`compress_ell2`).
* `cor_posets_suff_of_base0`: the sufficiency of (i)–(iii) in Corollary 1.2 (`cor_posets_suff_of`).
* `chain_op_of_base0`: the example of chains for operators (`chain_op_of_suff`).

The premise `stmt_thm_base0` is proved as `thm_base0` (`FinInv/Base0Main.lean`). The results without a premise are
`thmA_suff`, `cor_posets_suff` and `chain_op` (`FinInv/Base0Use.lean`).
-/

namespace FinInv

/-- **Theorem A**, sufficiency, relative to Theorem 4.1 for `ℋ' = 0`. -/
theorem thmA_suff_of_base0 (h : stmt_thm_base0) : stmt_thmA_suff :=
  Asm.thmA_suff_of_several Sev.thm_several compress_ell2 h

/-- **Corollary 1.2**, sufficiency of (i)–(iii), relative to Theorem 4.1 for `ℋ' = 0`. -/
theorem cor_posets_suff_of_base0 (h : stmt_thm_base0) : stmt_cor_posets_suff :=
  cor_posets_suff_of (thmA_suff_of_base0 h)

/-- **The example of chains** for operators, relative to Theorem 4.1 for `ℋ' = 0`. -/
theorem chain_op_of_base0 (h : stmt_thm_base0) : stmt_chain_op :=
  chain_op_of_suff (thmA_suff_of_base0 h)

end FinInv
