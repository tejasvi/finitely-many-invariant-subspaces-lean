import ISP.Spec11
import ISP.PentagonAux
import ISP.JordanAux

/-!
# Theorem 6.7, last sentence (general form)

In the setting of Theorem 6.7, with `T = [[S₁, 2V − J U], [0, 2A]]` on `K ⊕ H`, `K = H ⊕ ℂ`,
`M = [A, x₁]` and `M V = U A`, the compressions of `T` to `𝒜 = H ⊕ 0 ⊕ 0`, `ℬ ⊖ 𝒜 = 0 ⊕ ℂ ⊕ 0`,
`ℬ^⊥ = 0 ⊕ 0 ⊕ H`, `𝒞 = {(k, U^* M k)}` and `𝒞^⊥` are similar to `A`, `0`, `2A`, `2A` and `A`.

* `𝒜`: `T (a, 0, 0) = (A a, 0, 0)`, so the compression is `A` under `𝒜 ≅ H`, `(a, 0, 0) ↦ a`.
* `ℬ ⊖ 𝒜`: `T` maps `ℬ` into `𝒜 ⊆ (ℬ ⊖ 𝒜)^⊥`, so the compression is `0`.
* `ℬ^⊥`: the vectors of `ℬ^⊥` are those with first coordinate `0`, the projection onto `ℬ^⊥` is
  `(k, h) ↦ (0, h)`, and the last coordinate of `T (k, h)` is `2 A h`.
* `𝒞`: `Φ h = (V h, A h)` is a bounded bijection of `H` onto `𝒞` (`V` is onto `K`) with
  `T Φ h = Φ (2 A h)`, since `S₁ V = J M V = J U A`.
* `𝒞^⊥`: `Ψ̃ (k, h) = h − U^* M k` vanishes on `𝒞` and satisfies `Ψ̃ T = (U^* A U) Ψ̃`. Since `𝒞` is
  closed, `Ψ̃ P_{𝒞^⊥} = Ψ̃`; so the restriction `Ψ` of `Ψ̃` to `𝒞^⊥` intertwines the compression with
  `U^* A U`. It is injective (`𝒞 ∩ 𝒞^⊥ = 0`) and onto (`Ψ (P_{𝒞^⊥} (0, h)) = h`), hence an
  isomorphism by the open mapping theorem, and `U Ψ` is the similarity with `A`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace PentagonLastProof

open PentagonProof

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The compression `P_K T w`, as a vector of the whole space. -/
theorem compression_coe {T : E →L[ℂ] E} {K : Submodule ℂ E} [K.HasOrthogonalProjection] (w : K) :
    (compression T K w : E) = K.starProjection (T w) :=
  Submodule.coe_orthogonalProjectionOnto_apply K (T w)

/-- The compression to an invariant subspace is the restriction. -/
theorem compression_coe_of_mem {T : E →L[ℂ] E} {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    (w : K) (h : T w ∈ K) : (compression T K w : E) = T w :=
  (compression_coe w).trans (Submodule.starProjection_eq_self_iff.mpr h)

/-- If `T` maps `K` into `K^⊥`, the compression of `T` to `K` is `0`. -/
theorem compression_eq_zero {T : E →L[ℂ] E} {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    (h : ∀ w ∈ K, T w ∈ Kᗮ) : compression T K = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 : compression T K w = K.orthogonalProjectionOnto (T w) := rfl
  rw [zero_apply, h1]
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (h w w.2)

end General

section Coords

variable {α β : Type*} [NormedAddCommGroup α] [InnerProductSpace ℂ α] [NormedAddCommGroup β]
  [InnerProductSpace ℂ β]

/-- `z ↦ z.fst`. -/
noncomputable def fstL₂ : WithLp 2 (α × β) →L[ℂ] α :=
  ContinuousLinearMap.fst ℂ α β ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ α β).toContinuousLinearMap

/-- `z ↦ z.snd`. -/
noncomputable def sndL₂ : WithLp 2 (α × β) →L[ℂ] β :=
  ContinuousLinearMap.snd ℂ α β ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ α β).toContinuousLinearMap

end Coords

section Parts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (A : H →L[ℂ] H) (x₁ : H) (U : H ≃ₗᵢ[ℂ] H) (V : H →L[ℂ] WithLp 2 (H × ℂ))

/-- On `𝒜 = H ⊕ 0 ⊕ 0` the compression of `T` is `A`, via the first coordinate. -/
theorem part_A {K : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))} [K.HasOrthogonalProjection]
    (hK : K = subA) : IsSimilar (compression (pentOp A x₁ U V) K) A := by
  subst hK
  let f : ↥(subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) →L[ℂ] H :=
    fstL₂ ∘L fstL₂ ∘L (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))).subtypeL
  let g : H →L[ℂ] ↥(subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :=
    ((GraphCrit.incl₁ : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)) ∘L
      (GraphCrit.incl₁ : H →L[ℂ] WithLp 2 (H × ℂ))).codRestrict _
        fun _ => (mem_subA).2 ⟨rfl, rfl⟩
  have hfg : Function.LeftInverse g f := by
    intro w
    have hw := (mem_subA).1 w.2
    exact Subtype.ext (GraphCrit.ext_fst_snd (GraphCrit.ext_fst_snd rfl hw.1.symm) hw.2.symm)
  have hgf : Function.RightInverse g f := fun _ => rfl
  refine ⟨ContinuousLinearEquiv.equivOfInverse f g hfg hgf, ?_⟩
  ext w
  have hw := (mem_subA).1 w.2
  have hTw : pentOp A x₁ U V w ∈ (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :=
    (subA_mem_Lat A x₁ U V).2 w w.2
  show (compression (pentOp A x₁ U V) (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) w :
      WithLp 2 (WithLp 2 (H × ℂ) × H)).fst.fst = A (w : WithLp 2 (WithLp 2 (H × ℂ) × H)).fst.fst
  rw [compression_coe_of_mem w hTw, pentOp_fst, hw.2]
  simp only [map_zero, smul_zero, sub_zero, add_zero]
  show A (w : WithLp 2 (WithLp 2 (H × ℂ) × H)).fst.fst +
      ContinuousLinearMap.toSpanSingleton ℂ x₁ (w : WithLp 2 (WithLp 2 (H × ℂ) × H)).fst.snd =
    A (w : WithLp 2 (WithLp 2 (H × ℂ) × H)).fst.fst
  rw [hw.1, map_zero, add_zero]

/-- On a subspace of `ℬ ∩ 𝒜^⊥`, such as `ℬ ⊖ 𝒜 = 0 ⊕ ℂ ⊕ 0`, the compression of `T` is `0`:
`T` maps `ℬ` into `𝒜`. -/
theorem part_BA {K : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))} [K.HasOrthogonalProjection]
    (hKB : ∀ z ∈ K, z ∈ (subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))))
    (hKA : ∀ z ∈ K, z ∈ (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ) :
    compression (pentOp A x₁ U V) K = 0 := by
  apply compression_eq_zero
  intro w hw
  have hwB : w.snd = 0 := (mem_subB).1 (hKB w hw)
  have hTw : pentOp A x₁ U V w ∈ (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) := by
    refine (mem_subA).2 ⟨?_, ?_⟩
    · rw [pentOp_fst, hwB]
      simp only [map_zero, smul_zero, sub_zero, add_zero]
      show (0 : ℂ →L[ℂ] ℂ) w.fst.snd = 0
      exact zero_apply _
    · rw [pentOp_snd, hwB, map_zero, smul_zero]
  rw [Submodule.mem_orthogonal]
  intro u hu
  exact Submodule.inner_left_of_mem_orthogonal hTw (hKA u hu)

theorem mem_Bperp {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ (subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ ↔ z.fst = 0 := by
  constructor
  · intro hz
    have h := Submodule.inner_right_of_mem_orthogonal
      ((mem_subB).2 rfl : (WithLp.toLp 2 (z.fst, (0 : H)) : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈
        (subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))) hz
    have h' : ⟪z.fst, z.fst⟫_ℂ + ⟪(0 : H), z.snd⟫_ℂ = 0 := h
    rw [inner_zero_left, add_zero] at h'
    exact inner_self_eq_zero.mp h'
  · intro hz
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu2 : u.snd = 0 := (mem_subB).1 hu
    show ⟪u.fst, z.fst⟫_ℂ + ⟪u.snd, z.snd⟫_ℂ = 0
    rw [hz, hu2, inner_zero_right, inner_zero_left, add_zero]

/-- The projection onto `ℬ^⊥` is `(k, h) ↦ (0, h)`. -/
theorem proj_Bperp [(subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ.HasOrthogonalProjection]
    (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ.starProjection z =
      WithLp.toLp 2 (0, z.snd) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact mem_Bperp.2 rfl
  · apply Submodule.le_orthogonal_orthogonal
    refine (mem_subB).2 ?_
    show z.snd - z.snd = 0
    exact sub_self _

/-- On `ℬ^⊥ = 0 ⊕ 0 ⊕ H` the compression of `T` is `2A`, via the last coordinate. -/
theorem part_Bperp {K : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))} [K.HasOrthogonalProjection]
    (hK : K = subBᗮ) : IsSimilar (compression (pentOp A x₁ U V) K) ((2 : ℂ) • A) := by
  subst hK
  let f : ↥(subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ →L[ℂ] H :=
    sndL₂ ∘L (subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ.subtypeL
  let g : H →L[ℂ] ↥(subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ :=
    (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)).codRestrict _
      fun _ => mem_Bperp.2 rfl
  have hfg : Function.LeftInverse g f := fun w =>
    Subtype.ext (GraphCrit.ext_fst_snd (mem_Bperp.1 w.2).symm rfl)
  have hgf : Function.RightInverse g f := fun _ => rfl
  refine ⟨ContinuousLinearEquiv.equivOfInverse f g hfg hgf, ?_⟩
  ext w
  show (compression (pentOp A x₁ U V) (subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)))ᗮ w :
      WithLp 2 (WithLp 2 (H × ℂ) × H)).snd = (2 : ℂ) • A (w : WithLp 2 (WithLp 2 (H × ℂ) × H)).snd
  rw [compression_coe, proj_Bperp]
  exact pentOp_snd A x₁ U V _

/-- On `𝒞 = {(V h, A h)}` the compression of `T` is `2A`, via `h ↦ (V h, A h)`. -/
theorem part_C (hMV : ∀ h, Mop A x₁ (V h) = U (A h)) (hAinj : Function.Injective A)
    (hVsurj : Function.Surjective V) [CompleteSpace H]
    {K : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))} [K.HasOrthogonalProjection]
    (hK : K = subC A x₁ U) : IsSimilar (compression (pentOp A x₁ U V) K) ((2 : ℂ) • A) := by
  subst hK
  let Φ₀ : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × ℂ)) H).symm.toContinuousLinearMap ∘L
      V.prod A
  have hΦmem : ∀ h, Φ₀ h ∈ subC A x₁ U := fun h => (mem_subC A x₁ U).2 (by
    show A h = U.symm (Mop A x₁ (V h))
    rw [hMV, LinearIsometryEquiv.symm_apply_apply])
  let Φ : H →L[ℂ] ↥(subC A x₁ U) := Φ₀.codRestrict _ hΦmem
  have hinj : Function.Injective Φ := by
    intro h₁ h₂ heq
    apply hAinj
    exact congrArg (fun z : ↥(subC A x₁ U) => (z : WithLp 2 (WithLp 2 (H × ℂ) × H)).snd) heq
  have hsurj : Function.Surjective Φ := by
    intro z
    obtain ⟨h, hh⟩ := hVsurj (z : WithLp 2 (WithLp 2 (H × ℂ) × H)).fst
    refine ⟨h, Subtype.ext (GraphCrit.ext_fst_snd hh ?_)⟩
    show A h = (z : WithLp 2 (WithLp 2 (H × ℂ) × H)).snd
    rw [(mem_subC A x₁ U).1 z.2, ← hh, hMV, LinearIsometryEquiv.symm_apply_apply]
  have hinv : ∀ h, pentOp A x₁ U V (Φ h) ∈ subC A x₁ U := fun h =>
    (subC_mem_Lat A x₁ U V hMV).2 _ (hΦmem h)
  have hkey : ∀ h : H,
      compression (pentOp A x₁ U V) (subC A x₁ U) (Φ h) = Φ (((2 : ℂ) • A) h) := by
    intro h
    apply Subtype.ext
    rw [compression_coe_of_mem _ (hinv h)]
    show pentOp A x₁ U V (WithLp.toLp 2 (V h, A h)) =
      WithLp.toLp 2 (V (((2 : ℂ) • A) h), A (((2 : ℂ) • A) h))
    have e1 : (WithLp.toLp 2 (V h, A h) : WithLp 2 (WithLp 2 (H × ℂ) × H)) =
        psiOp A V (WithLp.toLp 2 (0, h)) := by
      rw [psiOp_toLp, zero_add]
    have e2 : (WithLp.toLp 2 (V (((2 : ℂ) • A) h), A (((2 : ℂ) • A) h)) :
        WithLp 2 (WithLp 2 (H × ℂ) × H)) = psiOp A V (WithLp.toLp 2 (0, ((2 : ℂ) • A) h)) := by
      rw [psiOp_toLp, zero_add]
    have e3 : blockOp (S1op A x₁) 0 ((2 : ℂ) • A) (WithLp.toLp 2 (0, h)) =
        WithLp.toLp 2 (0, ((2 : ℂ) • A) h) := by
      rw [GraphCrit.blockOp_toLp, map_zero, zero_apply, add_zero]
    rw [e1, e2, ← psiOp_intertwine A x₁ U V hMV, e3]
  have : CompleteSpace ↥(subC A x₁ U) := (subC_mem_Lat A x₁ U V hMV).1.completeSpace_coe
  let e := ContinuousLinearEquiv.ofBijective Φ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have he : ∀ y, e.symm (Φ y) = y := fun y => (ContinuousLinearEquiv.symm_apply_eq e).mpr rfl
  refine ⟨e.symm, ?_⟩
  ext z
  obtain ⟨h, rfl⟩ := hsurj z
  show e.symm (compression (pentOp A x₁ U V) (subC A x₁ U) (Φ h)) = ((2 : ℂ) • A) (e.symm (Φ h))
  rw [hkey h, he, he]

/-- On `𝒞^⊥` the compression of `T` is similar to `A`, via `z ↦ U (z₂ − U^* M z₁)`. -/
theorem part_Cperp (hMV : ∀ h, Mop A x₁ (V h) = U (A h)) [CompleteSpace H]
    {K : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))} [K.HasOrthogonalProjection]
    (hK : K = (subC A x₁ U)ᗮ) : IsSimilar (compression (pentOp A x₁ U V) K) A := by
  subst hK
  let Ψ₀ : WithLp 2 (WithLp 2 (H × ℂ) × H) →L[ℂ] H :=
    sndL₂ - ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁) ∘L fstL₂
  have hΨ₀ : ∀ z, Ψ₀ z = z.snd - U.symm (Mop A x₁ z.fst) := fun _ => rfl
  have hker : ∀ z ∈ subC A x₁ U, Ψ₀ z = 0 := by
    intro z hz
    rw [hΨ₀, (mem_subC A x₁ U).1 hz, sub_self]
  have hcomm : ∀ z, Ψ₀ (pentOp A x₁ U V z) = U.symm (A (U (Ψ₀ z))) := by
    intro z
    rw [hΨ₀, hΨ₀, pentOp_fst, pentOp_snd]
    simp only [map_add, map_sub, map_smul, Mop_S1op, hMV, Mop_Jop,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
    abel
  have hCC : (subC A x₁ U)ᗮᗮ = subC A x₁ U := by
    rw [Submodule.orthogonal_orthogonal_eq_closure,
      (subC_mem_Lat A x₁ U V hMV).1.submodule_topologicalClosure_eq]
  have hproj : ∀ u, Ψ₀ ((subC A x₁ U)ᗮ.starProjection u) = Ψ₀ u := by
    intro u
    have h1 : u - (subC A x₁ U)ᗮ.starProjection u ∈ subC A x₁ U :=
      hCC.le (Submodule.sub_starProjection_mem_orthogonal u)
    have h2 := hker _ h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  let Ψ : ↥(subC A x₁ U)ᗮ →L[ℂ] H := Ψ₀ ∘L (subC A x₁ U)ᗮ.subtypeL
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : (w : WithLp 2 (WithLp 2 (H × ℂ) × H)).snd =
        U.symm (Mop A x₁ (w : WithLp 2 (WithLp 2 (H × ℂ) × H)).fst) := sub_eq_zero.mp hw
    have h3 : (w : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ subC A x₁ U ⊓ (subC A x₁ U)ᗮ :=
      Submodule.mem_inf.mpr ⟨(mem_subC A x₁ U).2 h1, w.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h3
    exact Subtype.ext h3
  have hsurj : Function.Surjective Ψ := by
    intro h₀
    refine ⟨(subC A x₁ U)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (0, h₀)), ?_⟩
    show Ψ₀ (((subC A x₁ U)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (0, h₀)) :
      WithLp 2 (WithLp 2 (H × ℂ) × H))) = h₀
    rw [Submodule.coe_orthogonalProjectionOnto_apply, hproj, hΨ₀]
    show h₀ - U.symm (Mop A x₁ 0) = h₀
    rw [map_zero, map_zero, sub_zero]
  refine ⟨(ContinuousLinearEquiv.ofBijective Ψ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)).trans U.toContinuousLinearEquiv, ?_⟩
  ext w
  show U (Ψ₀ ((compression (pentOp A x₁ U V) (subC A x₁ U)ᗮ w : WithLp 2 (WithLp 2 (H × ℂ) × H)))) =
    A (U (Ψ₀ (w : WithLp 2 (WithLp 2 (H × ℂ) × H))))
  rw [compression_coe, hproj, hcomm, LinearIsometryEquiv.apply_symm_apply]

end Parts

end PentagonLastProof

open PentagonProof PentagonLastProof in
/-- **Theorem 6.7**, last sentence, general form. -/
theorem thm_pentagon_last : stmt_thm_pentagon_last.{u} := by
  intro H _ _ _ _ A m x₁ U hinf hA _ _ _ hx₁ hran V hV
  have hMV : ∀ h, Mop A x₁ (V h) = U (A h) := fun h => congrArg (fun F : H →L[ℂ] H => F h) hV
  have hAinj : Function.Injective A := JordanProof.injective_of_transitive hA hinf
  have hVsurj : Function.Surjective V := V_surjective (Mop_injective hAinj hx₁) hran hMV
  intro 𝒜 ℬ 𝒞 _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply part_A A x₁ U V
    rfl
  · apply part_BA A x₁ U V
    · intro z hz
      exact (Submodule.mem_inf.mp hz).1
    · intro z hz
      exact (Submodule.mem_inf.mp hz).2
  · apply part_Bperp A x₁ U V
    rfl
  · apply part_C A x₁ U V hMV hAinj hVsurj
    rfl
  · apply part_Cperp A x₁ U V hMV
    rfl

end ISP
