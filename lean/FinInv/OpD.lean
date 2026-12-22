import FinInv.OpC
import ISP.FunctorIIIA

/-!
# The compression to `𝓛₀^⊥` (proof of Theorem A: the operator `T₀` induced on `𝓡/𝓛₀`)

Let `S` be bounded on a Hilbert space `R`, `𝓛₀ ∈ Lat S`, and `S₀` the compression of `S` to `K = 𝓛₀^⊥` (the operator
induced on `R/𝓛₀`). By `ISP.FunctorIII.compIso`, `Lat S₀ ≅ [𝓛₀, R]` via `N ↦ P_K^{-1}(N)` and `M ↦ M ∩ K`.

* `isGapLabel_compression_iff`: for `𝓛₀ ⊆ M ⊆ M'`, the labels of `M ⋖ M'` for `S` and of `M ∩ K ⋖ M' ∩ K` for `S₀`
  agree: the gaps correspond isometrically (`ISP.FunctorIII.map_gap_eq`), and `(S − μ) M' ⊆ M` iff
  `(S₀ − μ)(M' ∩ K) ⊆ M ∩ K`, because `P_K M ⊆ M` and `y − P_K y ∈ 𝓛₀ ⊆ M`.
* `isLatL_compression`: an isomorphism of `(L, t)` onto `[𝓛₀, R]` carrying `t` to the labels of `S` gives
  `LatL S₀ ≅ (L, t)`.
* Spectrum: if `ζ ∉ σ(S)` and `(S − ζ) 𝓛₀ = 𝓛₀`, then `ζ ∉ σ(S₀)` (`notMem_spectrum_compression`); if `S₀ − ζ` is
  onto, then `R = (S − ζ) R + 𝓛₀` (`le_map_sup_of_surjective`), so `ζ ∈ σ(S₀)` whenever `R ⊄ (S − ζ) R + 𝓛₀`
  (`mem_spectrum_compression`).
-/

namespace FinInv

open ISP ISP.FunctorIII

namespace Op

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {S : R →L[ℂ] R} {L₀ : Submodule ℂ R}

theorem compression_coe (y : L₀ᗮ) : (compression S L₀ᗮ y : R) = L₀ᗮ.orthogonalProjectionOnto (S y) := rfl

theorem proj_self (y : L₀ᗮ) : L₀ᗮ.orthogonalProjectionOnto (y : R) = y :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y

theorem mem_of_proj_eq_zero (hL₀ : IsClosed (L₀ : Set R)) {z : R} (hz : L₀ᗮ.orthogonalProjectionOnto z = 0) :
    z ∈ L₀ := by
  have h := sub_proj_mem hL₀ z
  rwa [hz, Submodule.coe_zero, sub_zero] at h

/-- For `𝓛₀ ⊆ M ⊆ M'`: `M' ⊖ M` is one-dimensional with `(S − μ) M' ⊆ M` iff the same holds for the compression and
`M ∩ K ⊆ M' ∩ K`. -/
theorem gapCond_compression_iff (hL₀ : L₀ ∈ Lat S) {M M' : Submodule ℂ R} (hLM : L₀ ≤ M) (hMM' : M ≤ M') (μ : ℂ) :
    (Module.finrank ℂ ↥(M' ⊓ Mᗮ) = 1 ∧ ∀ x ∈ M', S x - μ • x ∈ M) ↔
      (Module.finrank ℂ ↥(downSub L₀ᗮ M' ⊓ (downSub L₀ᗮ M)ᗮ) = 1 ∧
        ∀ y ∈ downSub L₀ᗮ M', compression S L₀ᗮ y - μ • y ∈ downSub L₀ᗮ M) := by
  have hfin : Module.finrank ℂ ↥(M' ⊓ Mᗮ) =
      Module.finrank ℂ ↥(downSub L₀ᗮ M' ⊓ (downSub L₀ᗮ M)ᗮ) := by
    rw [← map_gap_eq hL₀.1 hLM]
    exact (Submodule.equivMapOfInjective L₀ᗮ.subtype Subtype.val_injective _).finrank_eq.symm
  have heig : ∀ μ : ℂ, (∀ x ∈ M', S x - μ • x ∈ M) ↔
      ∀ y ∈ downSub L₀ᗮ M', compression S L₀ᗮ y - μ • y ∈ downSub L₀ᗮ M := by
    intro μ
    constructor
    · intro h y hy
      show ((compression S L₀ᗮ y - μ • y : L₀ᗮ) : R) ∈ M
      have e : ((compression S L₀ᗮ y - μ • y : L₀ᗮ) : R) =
          (L₀ᗮ.orthogonalProjectionOnto (S y - μ • (y : R)) : R) := by
        rw [map_sub, map_smul, proj_self]
        rfl
      rw [e]
      exact proj_mem_of_mem hL₀.1 hLM (h y hy)
    · intro h x hx
      have hxp : L₀ᗮ.orthogonalProjectionOnto x ∈ downSub L₀ᗮ M' := proj_mem_of_mem hL₀.1 (hLM.trans hMM') hx
      have h1 : ((compression S L₀ᗮ (L₀ᗮ.orthogonalProjectionOnto x) -
          μ • L₀ᗮ.orthogonalProjectionOnto x : L₀ᗮ) : R) ∈ M := h _ hxp
      have hl : x - (L₀ᗮ.orthogonalProjectionOnto x : R) ∈ L₀ := sub_proj_mem hL₀.1 x
      have hl2 : S (L₀ᗮ.orthogonalProjectionOnto x : R) -
          (L₀ᗮ.orthogonalProjectionOnto (S (L₀ᗮ.orthogonalProjectionOnto x : R)) : R) ∈ L₀ :=
        sub_proj_mem hL₀.1 _
      have e : S x - μ • x = (S (x - (L₀ᗮ.orthogonalProjectionOnto x : R)) -
          μ • (x - (L₀ᗮ.orthogonalProjectionOnto x : R))) +
          (S (L₀ᗮ.orthogonalProjectionOnto x : R) -
            (L₀ᗮ.orthogonalProjectionOnto (S (L₀ᗮ.orthogonalProjectionOnto x : R)) : R)) +
          ((compression S L₀ᗮ (L₀ᗮ.orthogonalProjectionOnto x) -
            μ • L₀ᗮ.orthogonalProjectionOnto x : L₀ᗮ) : R) := by
        rw [Submodule.coe_sub, compression_coe, Submodule.coe_smul, map_sub, smul_sub]
        abel
      rw [e]
      refine M.add_mem (M.add_mem (hLM ?_) (hLM hl2)) h1
      exact L₀.sub_mem (hL₀.2 _ hl) (L₀.smul_mem μ hl)
  rw [hfin, heig μ]

/-- The labels of `M ⋖ M'` for `S` and of `M ∩ K ⋖ M' ∩ K` for the compression agree. -/
theorem isGapLabel_compression_iff (hL₀ : L₀ ∈ Lat S) {M M' : Submodule ℂ R} (hLM : L₀ ≤ M) (hMM' : M ≤ M')
    (l : WithTop ℂ) :
    IsGapLabel S M M' l ↔ IsGapLabel (compression S L₀ᗮ) (downSub L₀ᗮ M) (downSub L₀ᗮ M') l := by
  unfold IsGapLabel
  exact forall_congr' fun μ => by rw [gapCond_compression_iff hL₀ hLM hMM' μ]

/-- An isomorphism of `(L, t)` onto `[𝓛₀, R]` that carries `t` to the labels of `S` gives `LatL S₀ ≅ (L, t)`. -/
theorem isLatL_compression (hL₀ : L₀ ∈ Lat S) {L : Type*} [PartialOrder L] {t : L → L → WithTop ℂ}
    (e : L ≃o {M : ↥(Lat S) // L₀ ≤ (M : Submodule ℂ R)})
    (he : ∀ x y : L, x ⋖ y → IsGapLabel S ((e x).1 : Submodule ℂ R) ((e y).1 : Submodule ℂ R) (t x y)) :
    IsLatL (compression S L₀ᗮ) L t := by
  refine ⟨e.trans (compIso hL₀).symm, fun x y hxy => ?_⟩
  have hle : ((e x).1 : Submodule ℂ R) ≤ (e y).1 := e.monotone hxy.le
  exact (isGapLabel_compression_iff hL₀ (e x).2 hle (t x y)).1 (he x y hxy)

theorem compression_sub_coe (ζ : ℂ) (y : L₀ᗮ) :
    ((compression S L₀ᗮ - ζ • (1 : L₀ᗮ →L[ℂ] L₀ᗮ)) y : R) =
      L₀ᗮ.orthogonalProjectionOnto ((S - ζ • (1 : R →L[ℂ] R)) y) := by
  simp [compression_coe]

/-- If `ζ ∉ σ(S)` and `(S − ζ) 𝓛₀ = 𝓛₀`, then `ζ ∉ σ(S₀)`. -/
theorem notMem_spectrum_compression (hL₀ : L₀ ∈ Lat S) {ζ : ℂ} (hζ : ζ ∉ spectrum ℂ S)
    (hres : L₀.map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = L₀) :
    ζ ∉ spectrum ℂ (compression S L₀ᗮ) := by
  rw [notMem_spectrum_iff] at hζ ⊢
  obtain ⟨hSi, hSs⟩ := ContinuousLinearMap.isUnit_iff_bijective.1 hζ
  have hSL : ∀ l ∈ L₀, (S - ζ • (1 : R →L[ℂ] R)) l ∈ L₀ := fun l hl => by
    rw [← hres]
    exact ⟨l, hl, rfl⟩
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨fun y y' hyy => ?_, fun w => ?_⟩
  · have hz : (compression S L₀ᗮ - ζ • (1 : L₀ᗮ →L[ℂ] L₀ᗮ)) (y - y') = 0 := by
      rw [map_sub, hyy, sub_self]
    have h1 : (S - ζ • (1 : R →L[ℂ] R)) ((y - y' : L₀ᗮ) : R) ∈ L₀ := by
      refine mem_of_proj_eq_zero hL₀.1 ?_
      apply Subtype.ext
      rw [← compression_sub_coe, hz]
    have h2 : (S - ζ • (1 : R →L[ℂ] R)) ((y - y' : L₀ᗮ) : R) ∈
        L₀.map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) := by
      rw [hres]
      exact h1
    obtain ⟨l, hl, hlz⟩ := h2
    have hlz' : l = ((y - y' : L₀ᗮ) : R) := hSi hlz
    have hmem : ((y - y' : L₀ᗮ) : R) ∈ L₀ ⊓ L₀ᗮ := Submodule.mem_inf.2 ⟨hlz' ▸ hl, (y - y').2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.1 (Subtype.ext hmem)
  · obtain ⟨z, hz⟩ := hSs (w : R)
    refine ⟨L₀ᗮ.orthogonalProjectionOnto z, Subtype.ext ?_⟩
    rw [compression_sub_coe]
    have hl := sub_proj_mem hL₀.1 z
    have e : (S - ζ • (1 : R →L[ℂ] R)) (L₀ᗮ.orthogonalProjectionOnto z : R) =
        (w : R) - (S - ζ • (1 : R →L[ℂ] R)) (z - (L₀ᗮ.orthogonalProjectionOnto z : R)) := by
      rw [map_sub, hz]
      abel
    rw [e, map_sub, proj_eq_zero_of_mem (hSL _ hl), sub_zero, proj_self]

/-- If `S₀ − ζ` is onto, then `R = (S − ζ) R + 𝓛₀`. -/
theorem le_map_sup_of_surjective (hL₀ : L₀ ∈ Lat S) {ζ : ℂ}
    (hs : Function.Surjective (compression S L₀ᗮ - ζ • (1 : L₀ᗮ →L[ℂ] L₀ᗮ))) :
    (⊤ : Submodule ℂ R) ≤
      (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ L₀ := by
  intro y _
  obtain ⟨w, hw⟩ := hs (L₀ᗮ.orthogonalProjectionOnto y)
  have hl : y - (S - ζ • (1 : R →L[ℂ] R)) w ∈ L₀ := by
    refine mem_of_proj_eq_zero hL₀.1 ?_
    rw [map_sub, ← hw, sub_eq_zero]
    apply Subtype.ext
    exact compression_sub_coe ζ w
  refine Submodule.mem_sup.2 ⟨(S - ζ • (1 : R →L[ℂ] R)) w, ⟨w, Submodule.mem_top, rfl⟩, _, hl, ?_⟩
  abel

/-- `ζ ∈ σ(S₀)` if `R ⊄ (S − ζ) R + 𝓛₀`. -/
theorem mem_spectrum_compression (hL₀ : L₀ ∈ Lat S) {ζ : ℂ}
    (h : ¬ (⊤ : Submodule ℂ R) ≤
      (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ L₀) :
    ζ ∈ spectrum ℂ (compression S L₀ᗮ) := by
  by_contra hζ
  rw [notMem_spectrum_iff] at hζ
  exact h (le_map_sup_of_surjective hL₀ (ContinuousLinearMap.isUnit_iff_bijective.1 hζ).2)

end Op

end FinInv
