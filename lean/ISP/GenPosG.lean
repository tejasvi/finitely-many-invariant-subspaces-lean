import ISP.GenPosA

/-!
# General position: `T` and `T_m^*` are injective

In the setting `GPBase T Hm` (consequences of the display `eq:TinvH` used in the proof of `thm:functor`):

* `hm_bot`: `H_⊥ = 0` (the least element of `Lat T` is `0`).
* `injective_T`: `T` is injective (`T^{-1} H_⊥ = H_⊥ = 0`).
* `adjoint_restrict_injective`: `T_m^*` is injective on `H_m`: if `g ∈ H_m` and `T_m^* g = P_m T^* g = 0`, that is,
  `T^* g ∈ H_m^⊥`, then `g ⊥ T H_m`, which is dense in `H_m`, so `g = 0`.
* `compression_adjoint_injective`: the same for the operator `(P_m T|_{H_m})^*` on `H_m`.
-/

namespace ISP
namespace GenPos

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {M : Type*} [Lattice M] [BoundedOrder M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

/-- `H_⊥ = 0`. -/
theorem hm_bot (S : GPBase T Hm) : Hm ⊥ = ⊥ := by
  have hbot : (⊥ : Submodule ℂ H) ∈ Lat T := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Submodule.bot_coe]
      exact isClosed_singleton
    · rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
      exact Submodule.zero_mem _
  obtain ⟨m₀, hm₀⟩ := exists_eq S hbot
  apply le_bot_iff.mp
  rw [← hm₀]
  exact (le_iff S ⊥ m₀).mpr bot_le

/-- `T` is injective. -/
theorem injective_T [Finite M] (S : GPBase T Hm) : Function.Injective T := by
  refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
  have h1 : x ∈ (Hm ⊥).comap (T : H →ₗ[ℂ] H) := by
    show T x ∈ Hm ⊥
    rw [hx]
    exact Submodule.zero_mem _
  rw [comap_eq S ⊥, hm_bot S] at h1
  exact (Submodule.mem_bot ℂ).mp h1

variable [CompleteSpace H]

/-- `T_m^*` is injective on `H_m`: `g ∈ H_m` with `T^* g ∈ H_m^⊥` (that is, `T_m^* g = P_m T^* g = 0`) is `0`. -/
theorem adjoint_restrict_injective [Finite M] (S : GPBase T Hm) (m : M) {g : H} (hg : g ∈ Hm m)
    (h : ContinuousLinearMap.adjoint T g ∈ (Hm m)ᗮ) : g = 0 := by
  have hperp : (Hm m).map (T : H →ₗ[ℂ] H) ≤ (ℂ ∙ g)ᗮ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    show ⟪g, T x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_left_of_mem_orthogonal hx h
  have hle : Hm m ≤ (ℂ ∙ g)ᗮ :=
    (closure_map_eq S m).ge.trans
      (Submodule.topologicalClosure_minimal _ hperp (Submodule.isClosed_orthogonal _))
  have hgg := hle hg
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hgg
  exact hgg

/-- `(P_m T|_{H_m})^*` is injective on `H_m`. -/
theorem compression_adjoint_injective [Finite M] (S : GPBase T Hm) (m : M) [CompleteSpace ↥(Hm m)] :
    Function.Injective (ContinuousLinearMap.adjoint (compression T (Hm m))) := by
  refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
  apply Subtype.ext
  apply adjoint_restrict_injective S m g.2
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hTx : T x ∈ Hm m := (mem_lat S m).2 x hx
  have e1 : compression T (Hm m) ⟨x, hx⟩ = ⟨T x, hTx⟩ := by
    show (Hm m).orthogonalProjectionOnto (T x) = ⟨T x, hTx⟩
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨T x, hTx⟩ : ↥(Hm m))
  have h2 := ContinuousLinearMap.adjoint_inner_right (compression T (Hm m)) (⟨x, hx⟩ : ↥(Hm m)) g
  rw [hg, inner_zero_right, e1, Submodule.coe_inner] at h2
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact h2.symm

end GenPos
end ISP
