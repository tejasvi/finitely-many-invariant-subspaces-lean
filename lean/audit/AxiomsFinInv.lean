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
import ISP.FunctorAll
import FinInv.Base0Use
import FinInv.ThmBGen
import FinInv.ThmBSpace
import FinInv.Conseq
import FinInv.ExRepl
import FinInv.Xi
import FinInv.GapSpec
import FinInv.GapSpecB
import FinInv.FunLatA
import FinInv.GapFun
import FinInv.FunSevMain
import FinInv.GapQuot
import FinInv.NonQnIff
import FinInv.Q81Main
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
#print axioms FinInv.thm_base
#print axioms FinInv.thm_base0
#print axioms FinInv.thmA_suff
#print axioms FinInv.thmA_iff
#print axioms FinInv.const_adm
#print axioms FinInv.all_lattices
#print axioms FinInv.transitive_spectrum
#print axioms FinInv.hyperinvariant
#print axioms FinInv.cor_posets_suff
#print axioms FinInv.gap_sets
#print axioms FinInv.chain_op
#print axioms FinInv.ex_pentagon_last
#print axioms FinInv.ex_M3_one
#print axioms FinInv.ex_M3_two
#print axioms ISP.thm_functor_all
#print axioms FinInv.thmB_suff_one
#print axioms FinInv.ThmB.thmB_suff
#print axioms FinInv.ThmB.thmB_iff
#print axioms FinInv.ThmB.thmA_split
#print axioms FinInv.ThmB.splits_of_lift
#print axioms FinInv.ThmB.splits_of_onto
#print axioms FinInv.ThmB.thmB_separable
#print axioms FinInv.ThmB.thmB_ell2
#print axioms FinInv.ThmB.thmB_fin_dim
#print axioms FinInv.split_fd
#print axioms FinInv.gapspec_chain
#print axioms FinInv.gapspec_constructed
#print axioms FinInv.gapspec_three
#print axioms FinInv.funLat_lattice
#print axioms FinInv.gapFun_iso
#print axioms FinInv.thm_several_all
#print axioms FinInv.nonqn_iff
#print axioms FinInv.Q81.chain_spectra
#print axioms FinInv.Q81.small_of_peak
#print axioms FinInv.Q81.chain_spectra_peak
#print axioms FinInv.Q81.peak_of_disc
#print axioms FinInv.Q81.real_spectra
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
universe u v
example : FinInv.stmt_thm_base.{u} := FinInv.thm_base
example : FinInv.stmt_thm_base0 := FinInv.thm_base0
example : FinInv.stmt_thmA_suff := FinInv.thmA_suff
example : FinInv.stmt_const_adm := FinInv.const_adm
example : FinInv.stmt_all_lattices := FinInv.all_lattices
example : FinInv.stmt_transitive_spectrum := FinInv.transitive_spectrum
example : FinInv.stmt_hyperinvariant.{u} := FinInv.hyperinvariant
example : FinInv.stmt_cor_posets_suff := FinInv.cor_posets_suff
example : FinInv.stmt_gap_sets := FinInv.gap_sets
example : FinInv.stmt_chain_op := FinInv.chain_op
example : FinInv.stmt_ex_pentagon_last := FinInv.ex_pentagon_last
example : FinInv.stmt_ex_M3_one := FinInv.ex_M3_one
example : FinInv.stmt_ex_M3_two := FinInv.ex_M3_two
example : ISP.stmt_thm_functor_all.{u, v, w} := ISP.thm_functor_all
example : FinInv.stmt_thmB_suff_one := FinInv.thmB_suff_one
example : FinInv.stmt_thmB_suff := FinInv.ThmB.thmB_suff
example : FinInv.ThmB.stmt_thmB_separable.{u} := FinInv.ThmB.thmB_separable
example : FinInv.ThmB.stmt_thmB_ell2 := FinInv.ThmB.thmB_ell2
example : FinInv.ThmB.stmt_thmB_fin_dim.{u} := FinInv.ThmB.thmB_fin_dim
example : FinInv.stmt_split_fd.{u, v} := FinInv.split_fd
example : FinInv.stmt_gapspec_chain.{u} := FinInv.gapspec_chain
example : FinInv.stmt_gapspec_constructed := FinInv.gapspec_constructed
example : FinInv.stmt_gapspec_three.{u} := FinInv.gapspec_three

example : FinInv.stmt_funLat_lattice.{v, w} := FinInv.funLat_lattice
example : FinInv.stmt_gapFun_iso := FinInv.gapFun_iso
example : FinInv.stmt_thm_several_all.{u, v, w} := FinInv.thm_several_all
example : FinInv.stmt_nonqn_iff := FinInv.nonqn_iff

example : FinInv.Q81.stmt_chain_spectra := FinInv.Q81.chain_spectra
example : FinInv.Q81.stmt_small_of_peak := FinInv.Q81.small_of_peak
example : FinInv.Q81.stmt_chain_spectra_peak := FinInv.Q81.chain_spectra_peak
example : FinInv.Q81.stmt_peak_of_disc := FinInv.Q81.peak_of_disc
example : FinInv.Q81.stmt_real_spectra := FinInv.Q81.real_spectra

/-! Theorems A and B as equivalences; their statements are repeated here. -/

namespace FinInv

example (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ)
    (hc : IsCompact Sig) (hS : IsConnected Sig) :
    (∃ T : ISP.ell2 →L[ℂ] ISP.ell2, spectrum ℂ T = Sig ∧ IsLatL T L t) ↔ Admissible L t ∧ FinLabelsIn t Sig :=
  thmA_iff L t Sig hc hS

example (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ)
    (hne : Sig.Nonempty) (hc : IsCompact Sig) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (T : H →L[ℂ] H),
      spectrum ℂ T = Sig ∧ IsLatL T L t) ↔
    ∃ (c : ℕ) (Sg : Fin c → Set ℂ),
      Function.Injective Sg ∧ (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) ∧
      (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) ∧
      ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
        ∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
          ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ) :=
  ThmB.thmB_iff L t Sig hne hc

end FinInv
