import ISP.GenPosB

/-!
# Lemma `lem:genposeq`

Setting `GPBase T Hm`, `c ≰ d`, `R = I - P_d`, `q = R|_{H_c}`.

* `exists_Z_of_adj`: if `P_c a ∈ ran T_c^*` for every `a ∈ H_d^⊥`, then `q^* = T_c^* Z'` with `Z'` bounded (closed
  graph theorem; `T_c^* = P_c T^*|_{H_c}` is injective because `T H_c` is dense in `H_c`), and `Z = Z'^*` satisfies
  `Z T_c = q`: `⟨a, Z T x⟩ = ⟨Z' a, T x⟩ = ⟨P_c T^* Z' a, x⟩ = ⟨P_c a, x⟩ = ⟨a, x⟩` for `a ∈ H_d^⊥`, `x ∈ H_c`.
* `genposeq_of_Z`: from `Z T_c = q`: `T̄ Z = q` on `H_c` (both sides agree on the dense subspace `T H_c`), which gives
  `H_c ⊆ T H + H_d`; `P_c a = T_c^* (P_c Z^* a)` gives the second condition; and
  `⟨x, y⟩ = ⟨R T Z x, y⟩ = ⟨Z x, T^* y⟩` for `y ∈ H_d^⊥` gives `‖P_c y‖ ≤ ‖Z‖ ‖T^* y‖`.
* `lem_genposeq : stmt_lem_genposeq`.
-/

namespace ISP
namespace GenPos

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

omit [CompleteSpace H] in
/-- `P_K z = 0` for `z ∈ K^⊥`. -/
theorem starProjection_eq_zero_of_mem_orthogonal (K : Submodule ℂ H) [K.HasOrthogonalProjection] {z : H}
    (hz : z ∈ Kᗮ) : K.starProjection z = 0 := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero K.zero_mem
  intro w hw
  rw [sub_zero]
  exact Submodule.inner_left_of_mem_orthogonal hw hz

/-- **The adjoint direction of `lem:genposeq`.** -/
theorem exists_Z_of_adj [Finite M] (S : GPBase T Hm) {c d : M}
    (h : (Hm d)ᗮ ≤ adjRangeIn T (Hm c) (Hm d)) :
    ∃ Z : H →L[ℂ] H, (∀ x, Z x ∈ (Hm d)ᗮ) ∧ ∀ x ∈ Hm c, x - Z (T x) ∈ Hm d := by
  have : CompleteSpace ↥(Hm d) := (mem_lat S d).1.completeSpace_coe
  have : CompleteSpace ↥(Hm c) := (mem_lat S c).1.completeSpace_coe
  let Pc : H →L[ℂ] H := (Hm c).starProjection
  have hPc_self : ∀ x ∈ Hm c, Pc x = x := fun x hx => Submodule.starProjection_eq_self_iff.mpr hx
  have hPc_inner : ∀ v x, x ∈ Hm c → ⟪Pc v, x⟫_ℂ = ⟪v, x⟫_ℂ := fun v x hx => by
    rw [Submodule.inner_starProjection_left_eq_right, hPc_self x hx]
  let A' : ↥(Hm c) →L[ℂ] H := Pc ∘L ContinuousLinearMap.adjoint T ∘L (Hm c).subtypeL
  have hA' : Function.Injective A' := by
    refine (injective_iff_map_eq_zero A').mpr fun g hg => ?_
    have hg' : Pc (ContinuousLinearMap.adjoint T g) = 0 := hg
    have hperp : (Hm c).map (T : H →ₗ[ℂ] H) ≤ (ℂ ∙ (g : H))ᗮ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      show ⟪(g : H), T x⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hPc_inner _ x hx, hg', inner_zero_left]
    have hle : Hm c ≤ (ℂ ∙ (g : H))ᗮ :=
      (closure_map_eq S c).ge.trans
        (Submodule.topologicalClosure_minimal _ hperp (Submodule.isClosed_orthogonal _))
    have hgg := hle g.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hgg
    exact Subtype.ext hgg
  let Q' : ↥(Hm d)ᗮ →L[ℂ] H := Pc ∘L (Hm d)ᗮ.subtypeL
  have hran : ∀ a : ↥(Hm d)ᗮ, Q' a ∈ LinearMap.range (A' : ↥(Hm c) →ₗ[ℂ] H) := by
    rintro ⟨a, ha⟩
    obtain ⟨-, g, hg, hga⟩ := h ha
    refine ⟨⟨g, hg⟩, ?_⟩
    show Pc (ContinuousLinearMap.adjoint T g) = Pc a
    have h0 := starProjection_eq_zero_of_mem_orthogonal (Hm c) hga
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  obtain ⟨Z', hZ'⟩ := factor_of_range hA' hran
  refine ⟨(Hm d)ᗮ.subtypeL ∘L ContinuousLinearMap.adjoint Z' ∘L (Hm c).orthogonalProjectionOnto,
    fun x => (ContinuousLinearMap.adjoint Z' _).2, fun x hx => ?_⟩
  have hTx : T x ∈ Hm c := (mem_lat S c).2 x hx
  apply (Submodule.orthogonal_orthogonal (Hm d)).le
  rw [Submodule.mem_orthogonal]
  intro a ha
  have e1 : (Hm c).orthogonalProjectionOnto (T x) = ⟨T x, hTx⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨T x, hTx⟩ : ↥(Hm c))
  have key : ⟪a, ((Hm d)ᗮ.subtypeL ∘L ContinuousLinearMap.adjoint Z' ∘L
      (Hm c).orthogonalProjectionOnto) (T x)⟫_ℂ = ⟪a, x⟫_ℂ := by
    show ⟪a, ((ContinuousLinearMap.adjoint Z' ((Hm c).orthogonalProjectionOnto (T x)) : ↥(Hm d)ᗮ) : H)⟫_ℂ = _
    rw [e1]
    have h1 : ⟪a, ((ContinuousLinearMap.adjoint Z' ⟨T x, hTx⟩ : ↥(Hm d)ᗮ) : H)⟫_ℂ =
        ⟪((Z' ⟨a, ha⟩ : ↥(Hm c)) : H), T x⟫_ℂ := by
      have h3 := ContinuousLinearMap.adjoint_inner_right Z' (⟨a, ha⟩ : ↥(Hm d)ᗮ) (⟨T x, hTx⟩ : ↥(Hm c))
      rw [Submodule.coe_inner, Submodule.coe_inner] at h3
      exact h3
    rw [h1, ← ContinuousLinearMap.adjoint_inner_left, ← hPc_inner _ x hx]
    have h2 : Pc (ContinuousLinearMap.adjoint T (Z' ⟨a, ha⟩ : H)) = Pc a := hZ' ⟨a, ha⟩
    rw [h2, hPc_inner _ x hx]
  rw [inner_sub_right, key, sub_self]

/-- **From `Z T_c = (I - P_d)|_{H_c}`**: the two conditions of `lem:genposeq` and the constant `C = ‖Z‖`. -/
theorem genposeq_of_Z [Finite M] (S : GPBase T Hm) {c d : M} {Z : H →L[ℂ] H}
    (hZd : ∀ x, Z x ∈ (Hm d)ᗮ) (hZ : ∀ x ∈ Hm c, x - Z (T x) ∈ Hm d) :
    Hm c ≤ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d ∧ (Hm d)ᗮ ≤ adjRangeIn T (Hm c) (Hm d) ∧
      ∃ C : ℝ, ∀ y ∈ (Hm d)ᗮ, ∀ x ∈ Hm c, ‖⟪x, y⟫_ℂ‖ ≤ C * ‖x‖ * ‖ContinuousLinearMap.adjoint T y‖ := by
  have : CompleteSpace ↥(Hm d) := (mem_lat S d).1.completeSpace_coe
  have : CompleteSpace ↥(Hm c) := (mem_lat S c).1.completeSpace_coe
  let R : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - (Hm d).starProjection
  have hR_mem : ∀ z, R z ∈ (Hm d)ᗮ := fun z => (Hm d).sub_starProjection_mem_orthogonal z
  have hR_D : ∀ z, z - R z ∈ Hm d := fun z => by
    show z - (z - (Hm d).starProjection z) ∈ Hm d
    rw [sub_sub_cancel]
    exact (Hm d).starProjection_apply_mem z
  have hR_zero : ∀ z ∈ Hm d, R z = 0 := fun z hz => by
    show z - (Hm d).starProjection z = 0
    rw [Submodule.starProjection_eq_self_iff.mpr hz, sub_self]
  have hDinv : ∀ z ∈ Hm d, T z ∈ Hm d := (mem_lat S d).2
  have hsplit : ∀ z, T z = T (R z) + T (z - R z) := fun z => by
    rw [← map_add]
    congr 1
    abel
  have hperp : ∀ z ∈ Hm d, ∀ y ∈ (Hm d)ᗮ, ⟪z, y⟫_ℂ = 0 := fun z hz y hy =>
    Submodule.inner_right_of_mem_orthogonal hz hy
  -- `Z T x = R x` on `H_c`
  have hRZ : ∀ x ∈ Hm c, Z (T x) = R x := by
    intro x hx
    have h1 : Z (T x) - R x ∈ Hm d := by
      have h2 := (Hm d).sub_mem (hR_D x) (hZ x hx)
      have e : x - R x - (x - Z (T x)) = Z (T x) - R x := by abel
      rwa [e] at h2
    have h3 : Z (T x) - R x ∈ Hm d ⊓ (Hm d)ᗮ := ⟨h1, (Hm d)ᗮ.sub_mem (hZd _) (hR_mem x)⟩
    rw [Submodule.inf_orthogonal_eq_bot] at h3
    exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp h3)
  -- `T̄ Z = R` on `H_c`
  have hTbar : ∀ x ∈ Hm c, R (T (Z x)) = R x := by
    let F : H →L[ℂ] H := R ∘L T ∘L Z - R
    have hker : (Hm c).map (T : H →ₗ[ℂ] H) ≤ LinearMap.ker (F : H →ₗ[ℂ] H) := by
      rintro _ ⟨y, hy, rfl⟩
      show R (T (Z (T y))) - R (T y) = 0
      rw [hRZ y hy, sub_eq_zero]
      conv_rhs => rw [hsplit y]
      rw [map_add, hR_zero _ (hDinv _ (hR_D y)), add_zero]
    have hle : Hm c ≤ LinearMap.ker (F : H →ₗ[ℂ] H) :=
      (closure_map_eq S c).ge.trans
        (Submodule.topologicalClosure_minimal _ hker (ContinuousLinearMap.isClosed_ker F))
    intro x hx
    have h1 : F x = 0 := hle hx
    exact sub_eq_zero.mp h1
  refine ⟨fun x hx => ?_, fun a ha => ?_, ⟨‖Z‖, fun y hy x hx => ?_⟩⟩
  · -- `H_c ⊆ T H + H_d`
    have hD : x - T (Z x) ∈ Hm d := by
      have h1 := (Hm d).sub_mem (hR_D x) (hR_D (T (Z x)))
      have e : x - R x - (T (Z x) - R (T (Z x))) = x - T (Z x) := by
        rw [hTbar x hx]
        abel
      rwa [e] at h1
    exact Submodule.mem_sup.mpr ⟨T (Z x), LinearMap.mem_range_self _ _, x - T (Z x), hD, by abel⟩
  · -- `P_c a ∈ ran T_c^*`
    refine ⟨ha, (Hm c).starProjection (ContinuousLinearMap.adjoint Z a),
      (Hm c).starProjection_apply_mem _, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hTx : T x ∈ Hm c := (mem_lat S c).2 x hx
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hTx, ContinuousLinearMap.adjoint_inner_right, hRZ x hx]
    have e : ⟪x - R x, a⟫_ℂ = 0 := hperp _ (hR_D x) a ha
    rw [inner_sub_left, sub_eq_zero] at e
    rw [← e, sub_self]
  · -- `‖P_c y‖ ≤ ‖Z‖ ‖T^* y‖`
    have e1 : ⟪x, y⟫_ℂ = ⟪Z x, ContinuousLinearMap.adjoint T y⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      have h1 : ⟪x - R x, y⟫_ℂ = 0 := hperp _ (hR_D x) y hy
      have h2 : ⟪T (Z x) - R (T (Z x)), y⟫_ℂ = 0 := hperp _ (hR_D _) y hy
      rw [inner_sub_left, sub_eq_zero] at h1 h2
      rw [h1, h2, hTbar x hx]
    rw [e1]
    calc ‖⟪Z x, ContinuousLinearMap.adjoint T y⟫_ℂ‖ ≤ ‖Z x‖ * ‖ContinuousLinearMap.adjoint T y‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖Z‖ * ‖x‖ * ‖ContinuousLinearMap.adjoint T y‖ :=
          mul_le_mul_of_nonneg_right (Z.le_opNorm x) (norm_nonneg _)

end GenPos

/-- **Lemma `lem:genposeq`.** -/
theorem lem_genposeq : stmt_lem_genposeq := by
  intro H _ _ _ M _ _ _ T Hm S c d _ hor
  obtain ⟨Z, hZd, hZ⟩ : ∃ Z : H →L[ℂ] H, (∀ x, Z x ∈ (Hm d)ᗮ) ∧ ∀ x ∈ Hm c, x - Z (T x) ∈ Hm d :=
    hor.elim (fun h1 => GenPos.exists_Z S h1) (fun h2 => GenPos.exists_Z_of_adj S h2)
  obtain ⟨h1, h2, hC⟩ := GenPos.genposeq_of_Z S hZd hZ
  exact ⟨h1, h2, ⟨Z, hZd, hZ⟩, hC⟩

end ISP
