import FinInv.SevMain
import FinInv.SevK
import FinInv.SevL
import FinInv.SevBImp
import ISP.FunctorB3

/-!
# Theorem 6.1 for the functors of gap data, with part (b) in full (`stmt_thm_several_b`), and Theorem 5.3 for a
single-label gap datum
(`stmt_thm_functor_single`)

* `thm_several_b`: the proof of `thm_several` (`FinInv/SevMain.lean`), with two more conjuncts.
  * The module isomorphisms `L'/L ≅ ⊕_μ ℂ[z]/((z − μ)^{i'_μ − i_μ})` for `L ≤ L'` with the same first coordinate
    (`module_clause`). Each `𝓡_μ` satisfies the Jordan condition (`jordanAt`).
  * The infinite dimension of `L'/L` for `L ≤ L'` with different first coordinates (`not_fd_of_ne`).
* `thm_functor_single`: from `ISP.thm_functor_gap_b` by dropping part (a) (`thm_functor_single_of_gap_b`).
-/

namespace FinInv
namespace Sev

open ISP Polynomial

/-- **Theorem 6.1** for the functors of gap data, with part (b) in full. -/
theorem thm_several_b : stmt_thm_several_b := by
  intro H _ _ _ _ D T Hm Sig hD hk0 hΛ hb hσ hgp
  obtain ⟨r, hr1, hkr⟩ := exists_r D
  obtain ⟨E⟩ : Nonempty (∀ μ : D.Λ, EigData T D Hm μ.1 r) :=
    ⟨fun μ => (exists_eigData hD hb μ.2 (hk0 μ.1 μ.2) (hgp μ.1 (hΛ μ.2)) hr1 (hkr μ.1 μ.2)).some⟩
  have hL : LiftHyp E := fun V _ _ _ ν A hA =>
    Op.exists_lift (E ν).X (E ν).inj A fun v => LinearMap.mem_range.1 (hA v)
  obtain ⟨e, he⟩ := exists_crtHyp D r
  have := Asm.finite_glat D
  have : Finite ↥(LatC E) := Finite.of_equiv (GLat D) (phiIso E hL hb he).toEquiv.symm
  have hfin : (LatC E).Finite := Set.toFinite _
  have hJ : ∀ μ : D.Λ, JordanAt (E μ) := fun μ => jordanAt (E μ) (hD μ.1 μ.2).1 hb
  exact ⟨↥(CombR E), inferInstance, inferInstance, inferInstance, XC E, SC E, separableSpace_combR' E,
    XC_injective E, XC_comp_SC E, phiIso E hL hb he, fun L => phiIso_clos E hL hb he L,
    fun L L' hcov μ => cov_iff E hL hb he hD hcov μ, fun L L' hcov hne => cov_ne E hL hb he hcov hne,
    fun ζ hζ L => res_of_poly (XC_injective E) (XC_SC E) (Qp D r) (fun x => ⟨gQ E hL x, XC_gQ E hL x⟩) hfin
      (by rw [hσ]; exact hζ) (eval_Qp_ne_zero' hΛ hζ) L.val L.2,
    fun ζ hζ L L' hLL' hne => sev_not_onto E hL hb hgp hζ L L' hLL' hne,
    fun L L' hLL' hm => module_clause E hL hb he hJ hLL' hm,
    fun L L' hLL' hne => not_fd_of_ne E hL hb hLL' hne⟩

end Sev

/-- **Theorem 5.3** for the functor of a single-label gap datum. -/
theorem thm_functor_single : stmt_thm_functor_single :=
  thm_functor_single_of_gap_b ISP.thm_functor_gap_b

end FinInv
