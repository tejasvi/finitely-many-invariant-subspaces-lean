import FinInv.OpD

/-!
# Transport along a unitary equivalence, and the operator on `ℓ²`

For a unitary `U : K ≃ F` and `T₀` on `K`, the operator `U T₀ U^{-1}` (`ISP.DistG1.conjOp`) has the same spectrum
(`spectrum_conjOp`), `N ↦ U N` is an isomorphism `Lat T₀ ≅ Lat (U T₀ U^{-1})` that preserves the labels
(`isGapLabel_conjOp_iff`), and hence `LatL T₀ ≅ (L, t)` passes to `U T₀ U^{-1}` (`isLatL_conjOp`). A separable
infinite-dimensional Hilbert space is unitarily equivalent to `ℓ²` (`ISP.FunctorIII.exists_unitary_ell2`), which gives
`exists_ell2_of`: an operator on such a space with `LatL ≅ (L, t)` and spectrum `Σ` yields one on `ℓ²`.
-/

namespace FinInv

open ISP ISP.FunctorIII

namespace Op

variable {K F : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

theorem spectrum_conjOp (U : K ≃ₗᵢ[ℂ] F) (T₀ : K →L[ℂ] K) :
    spectrum ℂ (DistG1.conjOp U T₀) = spectrum ℂ T₀ :=
  AlgEquiv.spectrum_eq (DistG1.conjAlgEquiv U) T₀

/-- `N' ⊖ N` is one-dimensional with `(T₀ − μ) N' ⊆ N` iff the same holds for `U T₀ U^{-1}`, `U N`, `U N'`. -/
theorem gapCond_conjOp_iff (U : K ≃ₗᵢ[ℂ] F) (T₀ : K →L[ℂ] K) (N N' : Submodule ℂ K) (μ : ℂ) :
    (Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1 ∧ ∀ x ∈ N', T₀ x - μ • x ∈ N) ↔
      (Module.finrank ℂ ↥(DistG1.mapSub U N' ⊓ (DistG1.mapSub U N)ᗮ) = 1 ∧
        ∀ y ∈ DistG1.mapSub U N', DistG1.conjOp U T₀ y - μ • y ∈ DistG1.mapSub U N) := by
  have hfin : Module.finrank ℂ ↥(N' ⊓ Nᗮ) =
      Module.finrank ℂ ↥(DistG1.mapSub U N' ⊓ (DistG1.mapSub U N)ᗮ) := by
    rw [← mapSub_orthogonal, ← mapSub_inf]
    exact (LinearEquiv.finrank_map_eq U.toLinearEquiv _).symm
  have heig : ∀ μ : ℂ, (∀ x ∈ N', T₀ x - μ • x ∈ N) ↔
      ∀ y ∈ DistG1.mapSub U N', DistG1.conjOp U T₀ y - μ • y ∈ DistG1.mapSub U N := by
    intro μ
    constructor
    · intro h y hy
      rw [DistG1.mem_mapSub] at hy ⊢
      rw [map_sub, map_smul, DistG1.conjOp_apply, LinearIsometryEquiv.symm_apply_apply]
      exact h _ hy
    · intro h x hx
      have hx' : U x ∈ DistG1.mapSub U N' := by
        rw [DistG1.mem_mapSub, LinearIsometryEquiv.symm_apply_apply]
        exact hx
      have h1 := h _ hx'
      rw [DistG1.mem_mapSub, map_sub, map_smul, DistG1.conjOp_apply, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.symm_apply_apply] at h1
      exact h1
  rw [hfin, heig μ]

theorem isGapLabel_conjOp_iff (U : K ≃ₗᵢ[ℂ] F) (T₀ : K →L[ℂ] K) (N N' : Submodule ℂ K) (l : WithTop ℂ) :
    IsGapLabel T₀ N N' l ↔ IsGapLabel (DistG1.conjOp U T₀) (DistG1.mapSub U N) (DistG1.mapSub U N') l := by
  unfold IsGapLabel
  exact forall_congr' fun μ => by rw [gapCond_conjOp_iff U T₀ N N' μ]

/-- `N ↦ U N`, `Lat T₀ ≅ Lat (U T₀ U^{-1})`. -/
noncomputable def latConj (U : K ≃ₗᵢ[ℂ] F) (T₀ : K →L[ℂ] K) : ↥(Lat T₀) ≃o ↥(Lat (DistG1.conjOp U T₀)) where
  toFun N := ⟨DistG1.mapSub U N.1, (DistG1.mem_Lat_conjOp U T₀ _).2 (by rw [DistG1.mapSub_symm_mapSub]; exact N.2)⟩
  invFun N := ⟨DistG1.mapSub U.symm N.1, (DistG1.mem_Lat_conjOp U T₀ N.1).1 N.2⟩
  left_inv N := Subtype.ext (DistG1.mapSub_symm_mapSub U N.1)
  right_inv N := Subtype.ext (DistG1.mapSub_mapSub_symm U N.1)
  map_rel_iff' := fun {N N'} => mapSub_le_mapSub_iff U N.1 N'.1

/-- `LatL T₀ ≅ (L, t)` passes to `U T₀ U^{-1}`. -/
theorem isLatL_conjOp (U : K ≃ₗᵢ[ℂ] F) {T₀ : K →L[ℂ] K} {L : Type*} [PartialOrder L] {t : L → L → WithTop ℂ}
    (h : IsLatL T₀ L t) : IsLatL (DistG1.conjOp U T₀) L t := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.trans (latConj U T₀), fun x y hxy => (isGapLabel_conjOp_iff U T₀ _ _ _).1 (he x y hxy)⟩

/-- An operator on a separable infinite-dimensional Hilbert space with `LatL ≅ (L, t)` and spectrum `Σ` gives such an
operator on `ℓ²`. -/
theorem exists_ell2_of [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (hinf : ¬ FiniteDimensional ℂ K)
    {T₀ : K →L[ℂ] K} {L : Type*} [PartialOrder L] {t : L → L → WithTop ℂ} {Sig : Set ℂ}
    (hL : IsLatL T₀ L t) (hS : spectrum ℂ T₀ = Sig) :
    ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ IsLatL T L t := by
  obtain ⟨U⟩ := exists_unitary_ell2 K hinf
  exact ⟨DistG1.conjOp U T₀, (spectrum_conjOp U T₀).trans hS, isLatL_conjOp U hL⟩

end Op

end FinInv
