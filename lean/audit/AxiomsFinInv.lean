import FinInv.Wire
import FinInv.AsmFinal
import FinInv.MoreA
import FinInv.MoreB
import FinInv.Struct8
import FinInv.ExB
import FinInv.ExD
import FinInv.Base0
import FinInv.SevMainC
import FinInv.ThmBMain
import FinInv.RieszMain
import FinInv.ThmBSuffMain
/-! `#print axioms` for the stated results (expected: propext, Classical.choice, Quot.sound). -/
#print axioms FinInv.base0_genpos
#print axioms FinInv.lem_gaps
#print axioms FinInv.latl_exists
#print axioms FinInv.prop_nec
#print axioms FinInv.thmA_nec
#print axioms FinInv.cor_posets_adm
#print axioms FinInv.cor_posets_form
#print axioms FinInv.cor_posets_nec
#print axioms FinInv.cor_posets_suff_of
#print axioms FinInv.chain_adm
#print axioms FinInv.chain_op_of_suff
#print axioms FinInv.Sev.thm_several
#print axioms FinInv.thmA_suff_of_base0
#print axioms FinInv.cor_posets_suff_of_base0
#print axioms FinInv.chain_op_of_base0
#print axioms FinInv.gapdata_lattice
#print axioms FinInv.thm_structure
#print axioms FinInv.thm_structure_if
#print axioms FinInv.thm_structure_onlyif
#print axioms FinInv.thm_structure_quot
#print axioms FinInv.ex_Mk_adm
#print axioms FinInv.ex_Mk_op
#print axioms FinInv.ex_pentagon
#print axioms FinInv.eq_res
#print axioms FinInv.rem_hyper
#print axioms FinInv.eq_TinvH
#print axioms FinInv.TinvH_inj
#print axioms FinInv.lem_genposeq_iff
#print axioms FinInv.lem_codim_ops
#print axioms FinInv.Sev.thm_several_b
#print axioms FinInv.Sev.thm_several_c
#print axioms FinInv.thm_functor_single
#print axioms FinInv.thm_several_of_b
#print axioms FinInv.thm_several_b_of_c
#print axioms FinInv.ThmB.thmB_nec_rel
#print axioms FinInv.ThmB.riesz_split
#print axioms FinInv.ThmB.thmB_nec
#print axioms FinInv.ThmB.thmB_suff_one_rel
#print axioms FinInv.ThmB.thmB_fd
universe w
example : FinInv.stmt_thm_base0 → ISP.stmt_genpos_exists := FinInv.base0_genpos
example : FinInv.stmt_lem_gaps.{w} := FinInv.lem_gaps.{w}
example : FinInv.stmt_latl_exists.{w} := FinInv.latl_exists.{w}
example : FinInv.stmt_prop_nec.{w} := FinInv.prop_nec.{w}
example : FinInv.stmt_thmA_nec := FinInv.thmA_nec
example : FinInv.stmt_cor_posets_adm := FinInv.cor_posets_adm
example : FinInv.stmt_cor_posets_form := FinInv.cor_posets_form
example : FinInv.stmt_cor_posets_nec := FinInv.cor_posets_nec
example : FinInv.stmt_thmA_suff → FinInv.stmt_cor_posets_suff := FinInv.cor_posets_suff_of
example : FinInv.stmt_chain_adm := FinInv.chain_adm
example : FinInv.stmt_thmA_suff → FinInv.stmt_chain_op := FinInv.chain_op_of_suff
example : FinInv.stmt_thm_several := FinInv.Sev.thm_several
example : FinInv.stmt_thm_base0 → FinInv.stmt_thmA_suff := FinInv.thmA_suff_of_base0
example : FinInv.stmt_thm_base0 → FinInv.stmt_cor_posets_suff := FinInv.cor_posets_suff_of_base0
example : FinInv.stmt_thm_base0 → FinInv.stmt_chain_op := FinInv.chain_op_of_base0
example : FinInv.stmt_gapdata_lattice := FinInv.gapdata_lattice
example : FinInv.stmt_thm_structure := FinInv.thm_structure
example : FinInv.stmt_thm_structure_quot := FinInv.thm_structure_quot
example : FinInv.stmt_ex_Mk_adm := FinInv.ex_Mk_adm
example : FinInv.stmt_ex_Mk_op := FinInv.ex_Mk_op
example : FinInv.stmt_ex_pentagon := FinInv.ex_pentagon
example : FinInv.stmt_eq_res.{w} := FinInv.eq_res.{w}
example : FinInv.stmt_rem_hyper.{w} := FinInv.rem_hyper.{w}
example : FinInv.stmt_eq_TinvH.{w} := FinInv.eq_TinvH.{w}
example : FinInv.stmt_TinvH_inj.{w} := FinInv.TinvH_inj.{w}
example : FinInv.stmt_lem_genposeq_iff.{w} := FinInv.lem_genposeq_iff.{w}
example : FinInv.stmt_lem_codim_ops.{w} := FinInv.lem_codim_ops.{w}
example : FinInv.stmt_thm_several_b := FinInv.Sev.thm_several_b
example : FinInv.stmt_thm_several_c := FinInv.Sev.thm_several_c
example : FinInv.stmt_thm_functor_single := FinInv.thm_functor_single
example : FinInv.stmt_thm_several_b → FinInv.stmt_thm_several := FinInv.thm_several_of_b
example : FinInv.stmt_thm_several_c → FinInv.stmt_thm_several_b := FinInv.thm_several_b_of_c
example : FinInv.stmt_riesz_split → FinInv.stmt_thmB_nec := FinInv.ThmB.thmB_nec_rel
example : FinInv.stmt_riesz_split := FinInv.ThmB.riesz_split
example : FinInv.stmt_thmB_nec := FinInv.ThmB.thmB_nec
example : FinInv.stmt_thm_base0 → FinInv.stmt_thmB_suff_one := FinInv.ThmB.thmB_suff_one_rel
example : FinInv.stmt_thmB_fd := FinInv.ThmB.thmB_fd
