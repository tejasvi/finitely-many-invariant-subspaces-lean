import ISP.Spec5

/-!
# Douglas' range inclusion

If `‖X^* h‖ ≤ c ‖Y^* h‖` for every `h`, then `ran X ⊆ ran Y`.

Proof. Let `x = X e`. The functional `Y^* h ↦ ⟪e, X^* h⟫` on `ran Y^*` is well defined (if
`Y^* h = 0` then `X^* h = 0`) and bounded by `c ‖e‖`. A Hahn–Banach extension to the whole space is
represented by a vector `v` (Riesz): `⟪v, Y^* h⟫ = ⟪e, X^* h⟫` for every `h`, that is,
`⟪h, Y v⟫ = ⟪h, X e⟫`, so `Y v = X e`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace HotelDouglas

/-- A linear map vanishing on `ker T` factors through `ran T`. -/
theorem exists_factor {F G : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (T : F →ₗ[ℂ] G) (ℓ : F →ₗ[ℂ] ℂ) (hker : LinearMap.ker T ≤ LinearMap.ker ℓ) :
    ∃ f : LinearMap.range T →ₗ[ℂ] ℂ, ∀ h : F, f ⟨T h, LinearMap.mem_range_self T h⟩ = ℓ h := by
  refine ⟨(LinearMap.ker T).liftQ ℓ hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap, fun h => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image,
    Submodule.mkQ_apply, Submodule.liftQ_apply]

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Under `‖X^* h‖ ≤ c ‖Y^* h‖`, every `X e` has a preimage under `Y`. -/
theorem exists_preimage (X : E →L[ℂ] F) (Y : G →L[ℂ] F) (c : ℝ)
    (hXY : ∀ h : F, ‖ContinuousLinearMap.adjoint X h‖ ≤ c * ‖ContinuousLinearMap.adjoint Y h‖)
    (e : E) : ∃ v : G, Y v = X e := by
  -- the functional `ℓ h = ⟪e, X^* h⟫` vanishes on `ker Y^*`
  let ℓ : F →L[ℂ] ℂ := (innerSL ℂ e).comp (ContinuousLinearMap.adjoint X)
  have hℓ : ∀ h : F, ℓ h = ⟪e, ContinuousLinearMap.adjoint X h⟫_ℂ := fun h => rfl
  have hker : LinearMap.ker (ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G) ≤
      LinearMap.ker (ℓ : F →ₗ[ℂ] ℂ) := by
    intro h hh
    rw [LinearMap.mem_ker] at hh ⊢
    have hh' : ContinuousLinearMap.adjoint Y h = 0 := hh
    have h1 : ‖ContinuousLinearMap.adjoint X h‖ ≤ 0 := by
      have h2 := hXY h
      rwa [hh', norm_zero, mul_zero] at h2
    show ℓ h = 0
    rw [hℓ, norm_le_zero_iff.1 h1, inner_zero_right]
  obtain ⟨f, hf⟩ := exists_factor (ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G) (ℓ : F →ₗ[ℂ] ℂ) hker
  -- `f` is bounded by `c ‖e‖`
  have hbound : ∀ r : LinearMap.range (ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G),
      ‖f r‖ ≤ c * ‖e‖ * ‖r‖ := by
    rintro ⟨_, h, rfl⟩
    have h1 : f ⟨(ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G) h, LinearMap.mem_range_self _ h⟩ =
        ⟪e, ContinuousLinearMap.adjoint X h⟫_ℂ := hf h
    rw [h1]
    have h2 : ‖(⟨(ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G) h, LinearMap.mem_range_self _ h⟩ :
        LinearMap.range (ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G))‖ =
        ‖ContinuousLinearMap.adjoint Y h‖ := rfl
    rw [h2]
    calc ‖⟪e, ContinuousLinearMap.adjoint X h⟫_ℂ‖ ≤ ‖e‖ * ‖ContinuousLinearMap.adjoint X h‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖e‖ * (c * ‖ContinuousLinearMap.adjoint Y h‖) :=
          mul_le_mul_of_nonneg_left (hXY h) (norm_nonneg e)
      _ = c * ‖e‖ * ‖ContinuousLinearMap.adjoint Y h‖ := by ring
  -- Hahn–Banach extension and Riesz representation
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq
    (LinearMap.range (ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G)) (f.mkContinuous _ hbound)
  refine ⟨(InnerProductSpace.toDual ℂ G).symm g, ext_inner_left ℂ fun h => ?_⟩
  have hgf : g (ContinuousLinearMap.adjoint Y h) = ⟪e, ContinuousLinearMap.adjoint X h⟫_ℂ := by
    have h1 := hg ⟨(ContinuousLinearMap.adjoint Y : F →ₗ[ℂ] G) h, LinearMap.mem_range_self _ h⟩
    rw [LinearMap.mkContinuous_apply, hf h] at h1
    exact h1
  calc ⟪h, Y ((InnerProductSpace.toDual ℂ G).symm g)⟫_ℂ
      = ⟪ContinuousLinearMap.adjoint Y h, (InnerProductSpace.toDual ℂ G).symm g⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left Y _ h).symm
    _ = starRingEnd ℂ ⟪(InnerProductSpace.toDual ℂ G).symm g, ContinuousLinearMap.adjoint Y h⟫_ℂ :=
        (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪e, ContinuousLinearMap.adjoint X h⟫_ℂ := by
        rw [InnerProductSpace.toDual_symm_apply, hgf]
    _ = ⟪ContinuousLinearMap.adjoint X h, e⟫_ℂ := inner_conj_symm _ _
    _ = ⟪h, X e⟫_ℂ := ContinuousLinearMap.adjoint_inner_left X e h

end HotelDouglas

/-- **Douglas' range inclusion**: `‖X^* h‖ ≤ c ‖Y^* h‖` for all `h` implies `ran X ⊆ ran Y`. -/
theorem douglas : douglasStmt.{u} := by
  intro E F G _ _ _ _ _ _ _ _ _ X Y c hXY
  rintro _ ⟨e, rfl⟩
  obtain ⟨v, hv⟩ := HotelDouglas.exists_preimage X Y c hXY e
  exact LinearMap.mem_range.2 ⟨v, hv⟩

end ISP
