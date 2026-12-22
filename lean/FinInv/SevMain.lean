import FinInv.SevI
import FinInv.SevJ
import FinInv.AsmM
import ISP.FunctorMain

/-!
# Theorem 6.1 (`stmt_thm_several`)

Take `r ≥ 1` with `r ≥ k_μ(m)` for all `μ ∈ Λ` and `m` (`exists_r`). For each `μ ∈ Λ`, Theorem 5.3 applied to
`T − μ` gives `𝓡_μ` (`exists_eigData`). The bounded lifts come from the closed graph theorem (`Op.exists_lift`), and
the polynomials `e_μ` from the Chinese remainder theorem (`exists_crtHyp`). Then `𝓡 = ⋂_μ 𝓡_μ` is separable
(`separableSpace_combR'`), and `S = T|_𝓡` has `Lat S ≅ L(M; (k_μ, κ_μ)_{μ ∈ Λ})` (`phiIso`), with the closure clause
(`phiIso_clos`) and the covers (`cov_iff`, `cov_ne`). For `ζ ∉ Σ`, `Q(ζ) ≠ 0`, so `ζ ∉ σ(S)`, and `(S − ζ) L = L`
because `Lat S` is finite (`res_of_poly`). For `ζ ∈ Σ` the operator `S − ζ` is not onto `L'/L` when the indices
differ (`sev_not_onto`).
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

theorem exists_r (D : GapData) : ∃ r : ℕ, 1 ≤ r ∧ ∀ μ ∈ D.Λ, ∀ m, D.k μ m ≤ r := by
  refine ⟨1 + ∑ μ ∈ D.Λ, ∑ m : D.M, D.k μ m, by omega, fun μ hμ m => ?_⟩
  have h1 : D.k μ m ≤ ∑ m' : D.M, D.k μ m' :=
    Finset.single_le_sum (f := fun m' : D.M => D.k μ m') (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  have h2 : ∑ m' : D.M, D.k μ m' ≤ ∑ μ' ∈ D.Λ, ∑ m' : D.M, D.k μ' m' :=
    Finset.single_le_sum (f := fun μ' : ℂ => ∑ m' : D.M, D.k μ' m') (fun _ _ => Nat.zero_le _) hμ
  omega

/-- The polynomials `e_μ` of the Chinese remainder theorem exist. -/
theorem exists_crtHyp (D : GapData) (r : ℕ) : ∃ e : D.Λ → ℂ[X], CRTHyp D r e := by
  classical
  obtain ⟨e, he⟩ := Op.exists_crt (fun μ : D.Λ => μ.1) Subtype.val_injective r
  refine ⟨e, fun μ ν hne => ?_, fun μ => (he μ).1⟩
  exact dvd_trans (Finset.dvd_prod_of_mem (fun k : D.Λ => (X - C k.1) ^ r)
    (Finset.mem_erase.2 ⟨hne, Finset.mem_univ ν⟩)) (he μ).2

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

/-- `𝓡` is separable if `H` is. -/
theorem separableSpace_combR' [TopologicalSpace.SeparableSpace H] (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r) :
    TopologicalSpace.SeparableSpace ↥(CombR E) := by
  have : ∀ μ : D.Λ, TopologicalSpace.SeparableSpace (E μ).R := fun μ => (E μ).sep
  have : TopologicalSpace.SeparableSpace (Comp E) := Functor.separableSpace_piLp
  have : TopologicalSpace.SeparableSpace (Big E) := Functor.separableSpace_withLp_prod
  exact (TopologicalSpace.IsSeparable.of_separableSpace (CombR E : Set (Big E))).separableSpace

theorem eval_Qp_ne_zero' {Sig : Set ℂ} (hΛ : (↑D.Λ : Set ℂ) ⊆ Sig) {ζ : ℂ} (hζ : ζ ∉ Sig) :
    (Qp D r).eval ζ ≠ 0 := by
  unfold Qp
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun μ _ => ?_
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun h => hζ (by rw [h]; exact hΛ μ.2))

/-- The `Q(ζ)` trick and `eq:res`: if `V : R → H` is injective with `V S = T V`, `Q(T) H ⊆ V R`, `Lat S` is finite,
`ζ ∉ σ(T)` and `Q(ζ) ≠ 0`, then `(S − ζ) N = N` for every `N ∈ Lat S`. -/
theorem res_of_poly [CompleteSpace H] {R : Type u} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    {V : R →L[ℂ] H} {S : R →L[ℂ] R} (hV : Function.Injective V) (hVS : ∀ x, V (S x) = T (V x)) (Q : ℂ[X])
    (hQ : ∀ x, ∃ y, V y = aeval T Q x) (hfin : (Lat S).Finite) {ζ : ℂ} (hζT : ζ ∉ spectrum ℂ T)
    (hQζ : Q.eval ζ ≠ 0) (N : Submodule ℂ R) (hN : N ∈ Lat S) :
    N.map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = N :=
  eq_res R S hfin ζ (Op.notMem_spectrum_of_poly hV hVS Q hQ hζT hQζ) N hN

/-- **Theorem 6.1.** -/
theorem thm_several : stmt_thm_several := by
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
  exact ⟨↥(CombR E), inferInstance, inferInstance, inferInstance, XC E, SC E, separableSpace_combR' E,
    XC_injective E, XC_comp_SC E, phiIso E hL hb he, fun L => phiIso_clos E hL hb he L,
    fun L L' hcov μ => cov_iff E hL hb he hD hcov μ, fun L L' hcov hne => cov_ne E hL hb he hcov hne,
    fun ζ hζ L => res_of_poly (XC_injective E) (XC_SC E) (Qp D r) (fun x => ⟨gQ E hL x, XC_gQ E hL x⟩) hfin
      (by rw [hσ]; exact hζ) (eval_Qp_ne_zero' hΛ hζ) L.val L.2,
    fun ζ hζ L L' hLL' hne => sev_not_onto E hL hb hgp hζ L L' hLL' hne⟩

end Sev
end FinInv
