import FinInv.ThmBFinA

/-!
# Operators on a finite-dimensional space with a single eigenvalue

Let `T` be an operator on a finite-dimensional Hilbert space `H`.
* If `H ≠ 0` and `σ(T)` is preconnected, then `σ(T) = {ω}` for some `ω` (`spectrum_eq_singleton`): `σ(T)` is the
  finite nonempty set of eigenvalues.
* If `σ(T) = {ω}`, then every vector is annihilated by a power of `N = T − ω` (`nOp_nil`): `H` is the sum of the
  generalized eigenspaces.
* If `σ(T) = {ω}` and `U ⋖ W` in `Lat T`, then `W = U + ℂw` with `Nw ∈ U` for some `w ∈ W ∖ U`, so `W ⊖ U` is
  one-dimensional and `(T − ω)W ⊆ U` (`cover_label`).
* If `Lat T` is finite, then `dim ker (T − ω) ≤ 1` (`finrank_ker_le_one`): otherwise the lines `ℂ(u + cv)`,
  `c ∈ ℂ`, for independent `u, v ∈ ker (T − ω)` are infinitely many distinct invariant subspaces.
-/

namespace FinInv
namespace ThmBFin

open Module ISP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]

/-- `N = T − ω` as a linear map. -/
noncomputable def nOp (T : H →L[ℂ] H) (ω : ℂ) : Module.End ℂ H := (T : H →ₗ[ℂ] H) - ω • 1

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem nOp_apply (T : H →L[ℂ] H) (ω : ℂ) (x : H) : nOp T ω x = T x - ω • x := by
  simp [nOp]

omit [CompleteSpace H] in
/-- In finite dimension, `Lat T` consists of the `T`-invariant subspaces. -/
theorem mem_lat_iff (T : H →L[ℂ] H) (U : Submodule ℂ H) : U ∈ Lat T ↔ ∀ x ∈ U, T x ∈ U :=
  ⟨fun h => h.2, fun h => ⟨Submodule.closed_of_finiteDimensional U, h⟩⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem nOp_mem {T : H →L[ℂ] H} {U : Submodule ℂ H} (hU : ∀ x ∈ U, T x ∈ U) (ω : ℂ) :
    ∀ x ∈ U, nOp T ω x ∈ U := fun x hx => by
  rw [nOp_apply]
  exact U.sub_mem (hU x hx) (U.smul_mem ω hx)

/-- A preconnected spectrum on a nonzero finite-dimensional space is a single point. -/
theorem spectrum_eq_singleton [Nontrivial H] (T : H →L[ℂ] H) (hc : IsPreconnected (spectrum ℂ T)) :
    ∃ ω : ℂ, spectrum ℂ T = {ω} := by
  rw [ContinuousLinearMap.spectrum_eq] at hc ⊢
  have hfin := Module.End.finite_spectrum (T : H →ₗ[ℂ] H)
  obtain ⟨ω, hω⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  have hmem : ω ∈ spectrum ℂ (T : H →ₗ[ℂ] H) := Module.End.hasEigenvalue_iff_mem_spectrum.1 hω
  exact ⟨ω, (hc.isDiscrete_iff_subsingleton.1 hfin.isDiscrete).eq_singleton_of_mem hmem⟩

/-- If `σ(T) = {ω}`, every vector is annihilated by a power of `T − ω`. -/
theorem nOp_nil (T : H →L[ℂ] H) {ω : ℂ} (hω : spectrum ℂ T = {ω}) (x : H) :
    ∃ k : ℕ, (nOp T ω ^ k) x = 0 := by
  have hbot : ∀ μ, μ ≠ ω → Module.End.maxGenEigenspace (T : H →ₗ[ℂ] H) μ = ⊥ := by
    intro μ hμ
    by_contra hne
    have hg : Module.End.HasGenEigenvalue (T : H →ₗ[ℂ] H) μ (finrank ℂ H) := by
      rw [Module.End.hasGenEigenvalue_iff, ← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
      exact hne
    have hs : μ ∈ spectrum ℂ T := by
      rw [ContinuousLinearMap.spectrum_eq]
      exact Module.End.hasEigenvalue_iff_mem_spectrum.1 (Module.End.hasEigenvalue_of_hasGenEigenvalue hg)
    rw [hω] at hs
    exact hμ hs
  have htop : Module.End.maxGenEigenspace (T : H →ₗ[ℂ] H) ω = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (T : H →ₗ[ℂ] H)]
    refine iSup_le fun μ => ?_
    by_cases h : μ = ω
    · exact le_of_eq (congrArg (fun ν => Module.End.maxGenEigenspace (T : H →ₗ[ℂ] H) ν) h)
    · rw [hbot μ h]
      exact bot_le
  have hx : x ∈ Module.End.maxGenEigenspace (T : H →ₗ[ℂ] H) ω := by
    rw [htop]
    exact Submodule.mem_top
  exact (Module.End.mem_maxGenEigenspace (T : H →ₗ[ℂ] H) ω x).1 hx

/-- If `σ(T) = {ω}` and `U ⋖ W` in `Lat T`, then `W ⊖ U` is one-dimensional and `(T − ω)W ⊆ U`. -/
theorem cover_label (T : H →L[ℂ] H) {ω : ℂ} (hω : spectrum ℂ T = {ω}) {U W : Submodule ℂ H}
    (hU : U ∈ Lat T) (hW : W ∈ Lat T) (hlt : U < W) (hcov : ∀ V ∈ Lat T, U < V → ¬ V < W) :
    finrank ℂ ↥(W ⊓ Uᗮ) = 1 ∧ ∀ x ∈ W, T x - ω • x ∈ U := by
  classical
  have hNU := nOp_mem hU.2 ω
  have hNW := nOp_mem hW.2 ω
  -- a vector `w ∈ W ∖ U` with `N w ∈ U`
  obtain ⟨w0, hw0W, hw0U⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨k, hk⟩ := nOp_nil T hω w0
  have hex : ∃ k, (nOp T ω ^ k) w0 ∈ U := ⟨k, by rw [hk]; exact U.zero_mem⟩
  have hm : (nOp T ω ^ Nat.find hex) w0 ∈ U := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Module.End.one_apply] at hm
    exact hw0U hm
  have hwU : (nOp T ω ^ (Nat.find hex - 1)) w0 ∉ U := Nat.find_min hex (by omega)
  have hNw : nOp T ω ((nOp T ω ^ (Nat.find hex - 1)) w0) ∈ U := by
    have he : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
    rw [he, pow_succ', Module.End.mul_apply] at hm
    exact hm
  have hwW : (nOp T ω ^ (Nat.find hex - 1)) w0 ∈ W :=
    Module.End.pow_apply_mem_of_forall_mem _ hNW w0 hw0W
  obtain ⟨w, hwW, hwU, hNw⟩ : ∃ w ∈ W, w ∉ U ∧ nOp T ω w ∈ U := ⟨_, hwW, hwU, hNw⟩
  have hw0 : w ≠ 0 := fun h => hwU (by rw [h]; exact U.zero_mem)
  -- `V = U + ℂw` is invariant, hence `V = W`
  have hmemV : ∀ x ∈ U ⊔ ℂ ∙ w, ∃ y ∈ U, ∃ a : ℂ, y + a • w = x := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨y, hy, a, rfl⟩
  have hNV : ∀ x ∈ U ⊔ ℂ ∙ w, nOp T ω x ∈ U := by
    intro x hx
    obtain ⟨y, hy, a, rfl⟩ := hmemV x hx
    rw [map_add, map_smul]
    exact U.add_mem (hNU y hy) (U.smul_mem a hNw)
  have hVlat : U ⊔ ℂ ∙ w ∈ Lat T := by
    rw [mem_lat_iff]
    intro x hx
    have h1 : T x = nOp T ω x + ω • x := by rw [nOp_apply]; abel
    rw [h1]
    exact (U ⊔ ℂ ∙ w).add_mem ((le_sup_left : U ≤ U ⊔ ℂ ∙ w) (hNV x hx)) ((U ⊔ ℂ ∙ w).smul_mem ω hx)
  have hUV : U < U ⊔ ℂ ∙ w := by
    refine lt_of_le_of_ne le_sup_left fun h => hwU ?_
    rw [h]
    exact (le_sup_right : ℂ ∙ w ≤ U ⊔ ℂ ∙ w) (Submodule.mem_span_singleton_self w)
  have hVW : U ⊔ ℂ ∙ w ≤ W := sup_le hlt.le ((Submodule.span_singleton_le_iff_mem w W).2 hwW)
  have hV : U ⊔ ℂ ∙ w = W := by
    by_contra hne
    exact hcov _ hVlat hUV (lt_of_le_of_ne hVW hne)
  refine ⟨?_, fun x hx => ?_⟩
  · have hsum := Submodule.finrank_add_inf_finrank_orthogonal hlt.le
    have hle := Submodule.finrank_add_le_finrank_add_finrank U (ℂ ∙ w)
    rw [hV, finrank_span_singleton hw0] at hle
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    rw [inf_comm]
    omega
  · rw [← nOp_apply]
    rw [← hV] at hx
    exact hNV x hx

omit [CompleteSpace H] in
/-- If `Lat T` is finite, then `dim ker (T − ω) ≤ 1`. -/
theorem finrank_ker_le_one (T : H →L[ℂ] H) (ω : ℂ) (hfin : (Lat T).Finite) :
    finrank ℂ (LinearMap.ker (nOp T ω)) ≤ 1 := by
  by_contra h
  have h1 : 1 < finrank ℂ (LinearMap.ker (nOp T ω)) := not_le.1 h
  have : Nontrivial ↥(LinearMap.ker (nOp T ω)) := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : ↥(LinearMap.ker (nOp T ω)))
  obtain ⟨v, hli⟩ := exists_linearIndependent_pair_of_one_lt_finrank h1 hu
  have hTz : ∀ c : ℂ, T ((u : H) + c • (v : H)) = ω • ((u : H) + c • (v : H)) := by
    intro c
    have hz : nOp T ω ((u : H) + c • (v : H)) = 0 := by
      rw [map_add, map_smul, LinearMap.mem_ker.1 u.2, LinearMap.mem_ker.1 v.2, smul_zero, add_zero]
    rw [nOp_apply, sub_eq_zero] at hz
    exact hz
  have hf : ∀ c : ℂ, (ℂ ∙ ((u : H) + c • (v : H))) ∈ Lat T := by
    intro c
    rw [mem_lat_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hTz c, smul_comm]
    exact Submodule.smul_mem _ ω (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))
  have hinj : Function.Injective fun c : ℂ => ℂ ∙ ((u : H) + c • (v : H)) := by
    intro c d hcd
    have hcd' : ℂ ∙ ((u : H) + c • (v : H)) = ℂ ∙ ((u : H) + d • (v : H)) := hcd
    have hd : (u : H) + d • (v : H) ∈ ℂ ∙ ((u : H) + c • (v : H)) := by
      rw [hcd']
      exact Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hd
    have hK : (a - 1) • u + (a * c - d) • v = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero]
      rw [← sub_eq_zero] at ha
      calc (a - 1) • (u : H) + (a * c - d) • (v : H)
          = a • ((u : H) + c • (v : H)) - ((u : H) + d • (v : H)) := by
            rw [sub_smul, sub_smul, one_smul, mul_smul, smul_add]
            abel
        _ = 0 := ha
    obtain ⟨ha1, hac⟩ := LinearIndependent.pair_iff.1 hli _ _ hK
    have ha' : a = 1 := sub_eq_zero.1 ha1
    rw [ha', one_mul, sub_eq_zero] at hac
    exact hac
  exact Set.infinite_of_injective_forall_mem hinj hf hfin

end ThmBFin
end FinInv
