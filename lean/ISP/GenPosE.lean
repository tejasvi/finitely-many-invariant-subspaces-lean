import ISP.GenPosD

/-!
# The [FW71] fact

* `fw71_main` (`stmt_fw71`): let `A : E → F` be bounded between Hilbert spaces and `G` finite-dimensional with
  `ran A + G = F`. Let `G₁ ⊆ G` be a complement of `ran A ∩ G` in `G`; then `(e, g) ↦ A e + g` from
  `(ker A)^⊥ × G₁` to `F` is a continuous linear bijection, hence an isomorphism (open mapping theorem), and `ran A`
  is the image of the closed set `(ker A)^⊥ × 0`.
* `fw71_in`: the same inside a closed subspace `K ⊇ ran A`, with `K ⊆ ran A + G`.
* `fw71_in` (which uses `fw71_main`) is used for Lemma `lem:codim` in `ISP/GenPosF.lean`.
-/

namespace ISP
namespace GenPos

open scoped InnerProductSpace

/-- **[FW71]**: an operator range of finite codimension is closed. -/
theorem fw71_main {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (A : E →L[ℂ] F) (G : Submodule ℂ F)
    [FiniteDimensional ℂ ↥G] (hG : LinearMap.range (A : E →ₗ[ℂ] F) ⊔ G = ⊤) :
    IsClosed (LinearMap.range (A : E →ₗ[ℂ] F) : Set F) := by
  -- a complement `G₁` of `ran A ∩ G` in `G`
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl ((LinearMap.range (A : E →ₗ[ℂ] F) ⊓ G).comap G.subtype)
  set G₁ : Submodule ℂ F := q.map G.subtype with hG₁
  have hG₁G : G₁ ≤ G := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have : FiniteDimensional ℂ ↥G₁ := Submodule.finiteDimensional_of_le hG₁G
  have hdisj : ∀ z ∈ LinearMap.range (A : E →ₗ[ℂ] F), z ∈ G₁ → z = 0 := by
    rintro z hzA ⟨w, hwq, rfl⟩
    have hwp : w ∈ (LinearMap.range (A : E →ₗ[ℂ] F) ⊓ G).comap G.subtype := ⟨hzA, w.2⟩
    have hw0 : w ∈ (LinearMap.range (A : E →ₗ[ℂ] F) ⊓ G).comap G.subtype ⊓ q := ⟨hwp, hwq⟩
    rw [hq.inf_eq_bot] at hw0
    rw [(Submodule.mem_bot ℂ).mp hw0]
    rfl
  have hspan : ∀ f : F, ∃ r ∈ LinearMap.range (A : E →ₗ[ℂ] F), ∃ g ∈ G₁, r + g = f := by
    intro f
    have hf : f ∈ LinearMap.range (A : E →ₗ[ℂ] F) ⊔ G := by rw [hG]; exact Submodule.mem_top
    obtain ⟨r, hr, g, hg, rfl⟩ := Submodule.mem_sup.mp hf
    have hw : (⟨g, hg⟩ : ↥G) ∈ (LinearMap.range (A : E →ₗ[ℂ] F) ⊓ G).comap G.subtype ⊔ q := by
      rw [hq.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨wp, hwp, wq, hwq, hsum⟩ := Submodule.mem_sup.mp hw
    refine ⟨r + (wp : F), (LinearMap.range (A : E →ₗ[ℂ] F)).add_mem hr hwp.1, (wq : F), ⟨wq, hwq, rfl⟩, ?_⟩
    have h1 : (wp : F) + (wq : F) = g := by
      have := congrArg Subtype.val hsum
      simpa using this
    rw [add_assoc, h1]
  -- the isomorphism `(ker A)^⊥ × G₁ → F`
  set K₀ := LinearMap.ker (A : E →ₗ[ℂ] F) with hK₀
  have hK₀closed : IsClosed (K₀ : Set E) := ContinuousLinearMap.isClosed_ker A
  have : CompleteSpace ↥K₀ := hK₀closed.completeSpace_coe
  let Φ : ↥K₀ᗮ × ↥G₁ →L[ℂ] F := (A ∘L K₀ᗮ.subtypeL).coprod G₁.subtypeL
  have hΦ : ∀ v : ↥K₀ᗮ × ↥G₁, Φ v = A (v.1 : E) + (v.2 : F) := fun v => rfl
  have hinj : LinearMap.ker (Φ : ↥K₀ᗮ × ↥G₁ →ₗ[ℂ] F) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨e, g⟩ h0
    have h0' : A (e : E) + (g : F) = 0 := h0
    have hg0 : (g : F) = 0 := by
      have h1 : (g : F) = -A (e : E) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0'
      have h2 : (g : F) ∈ LinearMap.range (A : E →ₗ[ℂ] F) := by
        rw [h1]; exact (LinearMap.range (A : E →ₗ[ℂ] F)).neg_mem (LinearMap.mem_range_self _ _)
      exact hdisj _ h2 g.2
    have he0 : A (e : E) = 0 := by rw [hg0, add_zero] at h0'; exact h0'
    have he : (e : E) ∈ K₀ ⊓ K₀ᗮ := ⟨he0, e.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at he
    exact Prod.ext (Subtype.ext ((Submodule.mem_bot ℂ).mp he)) (Subtype.ext hg0)
  have hreach : ∀ x : E, A x = A (K₀ᗮ.starProjection x) := by
    intro x
    have h1 : x - K₀ᗮ.starProjection x ∈ K₀ := by
      have h2 := K₀ᗮ.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal] at h2
    have h3 : A (x - K₀ᗮ.starProjection x) = 0 := h1
    rw [map_sub, sub_eq_zero] at h3
    exact h3
  have hsurj : LinearMap.range (Φ : ↥K₀ᗮ × ↥G₁ →ₗ[ℂ] F) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro f
    obtain ⟨r, ⟨x, rfl⟩, g, hg, rfl⟩ := hspan f
    refine ⟨(⟨K₀ᗮ.starProjection x, K₀ᗮ.starProjection_apply_mem x⟩, ⟨g, hg⟩), ?_⟩
    show A (K₀ᗮ.starProjection x) + g = A x + g
    rw [← hreach x]
  let e : (↥K₀ᗮ × ↥G₁) ≃L[ℂ] F := ContinuousLinearEquiv.ofBijective Φ hinj hsurj
  have himage : (LinearMap.range (A : E →ₗ[ℂ] F) : Set F) =
      e '' (Set.univ ×ˢ {(0 : ↥G₁)}) := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(⟨K₀ᗮ.starProjection x, K₀ᗮ.starProjection_apply_mem x⟩, 0), ⟨Set.mem_univ _, rfl⟩, ?_⟩
      show Φ _ = A x
      rw [hΦ, ← hreach x]
      simp
    · rintro ⟨⟨v, g⟩, ⟨-, hg⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at hg
      subst hg
      refine ⟨(v : E), ?_⟩
      show A (v : E) = Φ (v, 0)
      rw [hΦ]
      simp
  rw [himage]
  exact (e.toHomeomorph.isClosed_image).mpr (isClosed_univ.prod isClosed_singleton)

/-- [FW71] inside a closed subspace: if `ran A ⊆ K ⊆ ran A + G` with `K` closed and `G` finite-dimensional, then
`ran A` is closed. -/
theorem fw71_in {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (A : E →L[ℂ] F) (K G : Submodule ℂ F)
    (hK : IsClosed (K : Set F)) [FiniteDimensional ℂ ↥G] (hAK : ∀ e, A e ∈ K)
    (hKG : K ≤ LinearMap.range (A : E →ₗ[ℂ] F) ⊔ G) : IsClosed (LinearMap.range (A : E →ₗ[ℂ] F) : Set F) := by
  have : CompleteSpace ↥K := hK.completeSpace_coe
  let A' : E →L[ℂ] ↥K := A.codRestrict K hAK
  let G' : Submodule ℂ ↥K := G.comap K.subtype
  have hinjG : Function.Injective (fun x : ↥G' => (⟨(x : ↥K), x.2⟩ : ↥G)) := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this
  have : FiniteDimensional ℂ ↥G' :=
    Module.Finite.of_injective ({ toFun := fun x : ↥G' => (⟨(x : ↥K), x.2⟩ : ↥G)
                                  map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : ↥G' →ₗ[ℂ] ↥G)
      hinjG
  have hsup : LinearMap.range (A' : E →ₗ[ℂ] ↥K) ⊔ G' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    obtain ⟨r, ⟨x, rfl⟩, g, hg, hsum⟩ := Submodule.mem_sup.mp (hKG hz)
    have hgK : g ∈ K := by
      have : g = z - A x := by
        rw [← hsum]
        show g = A x + g - A x
        abel
      rw [this]
      exact K.sub_mem hz (hAK x)
    refine Submodule.mem_sup.mpr ⟨A' x, LinearMap.mem_range_self _ _, ⟨g, hgK⟩, hg, ?_⟩
    apply Subtype.ext
    exact hsum
  have hcl := fw71_main A' G' hsup
  have himage : (LinearMap.range (A : E →ₗ[ℂ] F) : Set F) =
      Subtype.val '' (LinearMap.range (A' : E →ₗ[ℂ] ↥K) : Set ↥K) := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨A' x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  rw [himage]
  exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ hcl

end GenPos

/-- **[FW71]**, as stated in `stmt_fw71`. -/
theorem fw71 : stmt_fw71 := by
  intro E F _ _ _ _ _ _ A G hG hsup
  exact GenPos.fw71_main A G hsup

end ISP
