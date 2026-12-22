import ISP.SpecFunctor
import ISP.DistTransport
import ISP.AddTopAux

/-!
# Theorem 9.1 (iii) ⇒ (i): tools

* Dimensions are preserved by injective linear maps (`hasDim_map_iff`), in particular by unitaries.
* A separable infinite-dimensional Hilbert space is unitarily equivalent to `ℓ²` (`exists_unitary_ell2`).
* For `L₀ ∈ Lat S`, the compression `S'` of `S` to `K = L₀^⊥` satisfies `P_K S = S' P_K`; `N ↦ P_K⁻¹(N)` is an
  isomorphism of `Lat S'` onto the interval `[L₀, R]` of `Lat S`, with inverse `M ↦ M ∩ K` (`compIso`), and for
  `L₀ ⊆ M` the gap `M' ⊖ M` is the image in `R` of the gap `(M' ∩ K) ⊖ (M ∩ K)` of `K` (`map_gap_eq`). If `S` is
  quasinilpotent, so is `S'` (`spectralRadius_compression_eq_zero`).
-/

namespace ISP

open scoped InnerProductSpace

namespace FunctorIII

/-! ### Dimensions and unitaries -/

section Dim

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

theorem hasDim_map_iff (f : E →ₗ[ℂ] F) (hf : Function.Injective f) (K : Submodule ℂ E) (d : ℕ∞) :
    HasDim (K.map f) d ↔ HasDim K d := by
  let e := Submodule.equivMapOfInjective f hf K
  unfold HasDim
  constructor
  · rintro (⟨hd, hfin⟩ | ⟨n, hd, hfin, hr⟩)
    · exact Or.inl ⟨hd, fun h => hfin (by have := h; exact e.finiteDimensional)⟩
    · exact Or.inr ⟨n, hd, by have := hfin; exact e.symm.finiteDimensional, by rw [e.finrank_eq]; exact hr⟩
  · rintro (⟨hd, hfin⟩ | ⟨n, hd, hfin, hr⟩)
    · exact Or.inl ⟨hd, fun h => hfin (by have := h; exact e.symm.finiteDimensional)⟩
    · exact Or.inr ⟨n, hd, by have := hfin; exact e.finiteDimensional, by rw [← e.finrank_eq]; exact hr⟩

theorem mapSub_inf (U : E ≃ₗᵢ[ℂ] F) (A B : Submodule ℂ E) :
    DistG1.mapSub U (A ⊓ B) = DistG1.mapSub U A ⊓ DistG1.mapSub U B := by
  ext y
  simp only [DistG1.mem_mapSub, Submodule.mem_inf]

theorem mapSub_orthogonal (U : E ≃ₗᵢ[ℂ] F) (A : Submodule ℂ E) :
    DistG1.mapSub U Aᗮ = (DistG1.mapSub U A)ᗮ := by
  ext y
  rw [DistG1.mem_mapSub, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    rw [DistG1.mem_mapSub] at hu
    rw [← U.symm.inner_map_map u y]
    exact h _ hu
  · intro h a ha
    rw [← U.inner_map_map a (U.symm y), U.apply_symm_apply]
    refine h _ ?_
    rw [DistG1.mem_mapSub, U.symm_apply_apply]
    exact ha

theorem hasDim_mapSub_iff (U : E ≃ₗᵢ[ℂ] F) (K : Submodule ℂ E) (d : ℕ∞) :
    HasDim (DistG1.mapSub U K) d ↔ HasDim K d :=
  hasDim_map_iff _ U.toLinearEquiv.injective K d

theorem mapSub_le_mapSub_iff (U : E ≃ₗᵢ[ℂ] F) (A B : Submodule ℂ E) :
    DistG1.mapSub U A ≤ DistG1.mapSub U B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective U.toLinearEquiv.injective A B

end Dim

/-! ### Separable infinite-dimensional Hilbert spaces -/

section Ell2

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A separable infinite-dimensional Hilbert space is unitarily equivalent to `ℓ²`. -/
theorem exists_unitary_ell2 [TopologicalSpace.SeparableSpace K] (hinf : ¬ FiniteDimensional ℂ K) :
    Nonempty (K ≃ₗᵢ[ℂ] ell2) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hon := b.orthonormal
  have hsep : ∀ i j : w, i ≠ j → 1 ≤ dist (b i) (b j) := by
    intro i j hij
    rw [dist_eq_norm]
    have h1 := hon.1 i
    have h2 := hon.1 j
    have h3 := hon.2 hij
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, h1, h2, h3]
      simp only [map_zero]
      norm_num
    nlinarith [norm_nonneg (b i - b j)]
  have hcount : Countable w := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
    have hpt : ∀ i : w, ∃ y ∈ D, dist (b i) y < 1 / 2 := fun i => hDd.exists_dist_lt (b i) (by norm_num)
    choose f hfD hfd using hpt
    have : Countable D := hDc.to_subtype
    refine Function.Injective.countable (f := fun i : w => (⟨f i, hfD i⟩ : D)) fun i j hij => ?_
    by_contra hne
    have hfij : f i = f j := congrArg Subtype.val hij
    have h1 := hsep i j hne
    have h2 := dist_triangle (b i) (f i) (b j)
    have h3 : dist (f i) (b j) < 1 / 2 := by
      rw [hfij, dist_comm]
      exact hfd j
    linarith [hfd i]
  have hinfw : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    apply hinf
    have hfd : FiniteDimensional ℂ ↥(Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hcl : (Submodule.span ℂ (Set.range b)).topologicalClosure = Submodule.span ℂ (Set.range b) :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have htop : Submodule.span ℂ (Set.range b) = ⊤ := by
      rw [← hcl]
      exact b.dense_span
    rw [htop] at hfd
    exact LinearEquiv.finiteDimensional Submodule.topEquiv
  obtain ⟨hden⟩ := nonempty_denumerable w
  let e : w ≃ ℕ := @Denumerable.eqv w hden
  let v : ℕ → K := (⇑b) ∘ e.symm
  have hv : Orthonormal ℂ v := hon.comp e.symm e.symm.injective
  have hr : Set.range v = Set.range b := by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [hr]
    exact Submodule.topologicalClosure_eq_top_iff.1 b.dense_span
  exact ⟨(HilbertBasis.mkOfOrthogonalEqBot hv hsp).repr⟩

end Ell2

/-! ### Compression to the orthocomplement of an invariant subspace -/

section Compress

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

/-- `M ∩ K`, as a subspace of `K`. -/
noncomputable def downSub (K M : Submodule ℂ R) : Submodule ℂ K := M.comap K.subtype

/-- `P_K⁻¹(N)` for a subspace `N` of `K`. -/
noncomputable def upSub (K : Submodule ℂ R) [K.HasOrthogonalProjection] (N : Submodule ℂ K) : Submodule ℂ R :=
  N.comap (K.orthogonalProjectionOnto : R →ₗ[ℂ] K)

omit [CompleteSpace R] in
theorem mem_downSub {K M : Submodule ℂ R} {x : K} : x ∈ downSub K M ↔ (x : R) ∈ M := Iff.rfl

omit [CompleteSpace R] in
theorem mem_upSub {K : Submodule ℂ R} [K.HasOrthogonalProjection] {N : Submodule ℂ K} {y : R} :
    y ∈ upSub K N ↔ K.orthogonalProjectionOnto y ∈ N := Iff.rfl

variable {S : R →L[ℂ] R} {L₀ : Submodule ℂ R}

/-- For closed `L₀`, `y - P_{L₀^⊥} y ∈ L₀`. -/
theorem sub_proj_mem (hL₀ : IsClosed (L₀ : Set R)) (y : R) :
    y - (L₀ᗮ.orthogonalProjectionOnto y : R) ∈ L₀ := by
  have : CompleteSpace L₀ := hL₀.completeSpace_coe
  have h := L₀ᗮ.sub_starProjection_mem_orthogonal y
  rw [Submodule.starProjection_apply, Submodule.orthogonal_orthogonal] at h
  exact h

theorem proj_eq_zero_of_mem {l : R} (hl : l ∈ L₀) : L₀ᗮ.orthogonalProjectionOnto l = 0 :=
  (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 (Submodule.le_orthogonal_orthogonal L₀ hl)

/-- `P_K S = S' P_K` for `K = L₀^⊥`, `L₀ ∈ Lat S`. -/
theorem proj_S_eq (hL₀ : L₀ ∈ Lat S) (y : R) :
    L₀ᗮ.orthogonalProjectionOnto (S y) = compression S L₀ᗮ (L₀ᗮ.orthogonalProjectionOnto y) := by
  have hl := sub_proj_mem hL₀.1 y
  have hSl : L₀ᗮ.orthogonalProjectionOnto (S (y - (L₀ᗮ.orthogonalProjectionOnto y : R))) = 0 :=
    proj_eq_zero_of_mem (hL₀.2 _ hl)
  rw [map_sub, map_sub, sub_eq_zero] at hSl
  rw [hSl]
  rfl

/-- For `M ⊇ L₀` closed, `P_K M ⊆ M`. -/
theorem proj_mem_of_mem (hL₀ : IsClosed (L₀ : Set R)) {M : Submodule ℂ R} (hLM : L₀ ≤ M) {y : R}
    (hy : y ∈ M) : (L₀ᗮ.orthogonalProjectionOnto y : R) ∈ M := by
  have h := M.sub_mem hy (hLM (sub_proj_mem hL₀ y))
  rwa [sub_sub_cancel] at h

theorem downSub_mem_Lat (hL₀ : L₀ ∈ Lat S) {M : Submodule ℂ R} (hM : M ∈ Lat S) (hLM : L₀ ≤ M) :
    downSub L₀ᗮ M ∈ Lat (compression S L₀ᗮ) := by
  refine ⟨hM.1.preimage continuous_subtype_val, fun x hx => ?_⟩
  show (L₀ᗮ.orthogonalProjectionOnto (S x) : R) ∈ M
  exact proj_mem_of_mem hL₀.1 hLM (hM.2 _ hx)

theorem upSub_mem_Lat (hL₀ : L₀ ∈ Lat S) {N : Submodule ℂ L₀ᗮ} (hN : N ∈ Lat (compression S L₀ᗮ)) :
    upSub L₀ᗮ N ∈ Lat S := by
  refine ⟨hN.1.preimage L₀ᗮ.orthogonalProjectionOnto.continuous, fun y hy => ?_⟩
  rw [mem_upSub, proj_S_eq hL₀]
  exact hN.2 _ hy

theorem le_upSub (N : Submodule ℂ L₀ᗮ) : L₀ ≤ upSub L₀ᗮ N := fun l hl => by
  rw [mem_upSub, proj_eq_zero_of_mem hl]
  exact N.zero_mem

theorem downSub_upSub (N : Submodule ℂ L₀ᗮ) : downSub L₀ᗮ (upSub L₀ᗮ N) = N := by
  ext x
  rw [mem_downSub, mem_upSub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem upSub_downSub (hL₀ : IsClosed (L₀ : Set R)) {M : Submodule ℂ R} (hLM : L₀ ≤ M) :
    upSub L₀ᗮ (downSub L₀ᗮ M) = M := by
  ext y
  rw [mem_upSub, mem_downSub]
  constructor
  · intro h
    have h2 := M.add_mem h (hLM (sub_proj_mem hL₀ y))
    rwa [add_sub_cancel] at h2
  · exact proj_mem_of_mem hL₀ hLM

/-- `Lat S' ≅ [L₀, R]` for the compression `S'` of `S` to `L₀^⊥`. -/
noncomputable def compIso (hL₀ : L₀ ∈ Lat S) :
    ↥(Lat (compression S L₀ᗮ)) ≃o {M : ↥(Lat S) // L₀ ≤ (M : Submodule ℂ R)} where
  toFun N := ⟨⟨upSub L₀ᗮ N.1, upSub_mem_Lat hL₀ N.2⟩, le_upSub N.1⟩
  invFun M := ⟨downSub L₀ᗮ M.1.1, downSub_mem_Lat hL₀ M.1.2 M.2⟩
  left_inv N := Subtype.ext (downSub_upSub N.1)
  right_inv M := Subtype.ext (Subtype.ext (upSub_downSub hL₀.1 M.2))
  map_rel_iff' {N N'} := by
    show upSub L₀ᗮ N.1 ≤ upSub L₀ᗮ N'.1 ↔ N ≤ N'
    constructor
    · intro h
      have h2 : downSub L₀ᗮ (upSub L₀ᗮ N.1) ≤ downSub L₀ᗮ (upSub L₀ᗮ N'.1) := Submodule.comap_mono h
      rwa [downSub_upSub, downSub_upSub] at h2
    · intro h
      exact Submodule.comap_mono h

theorem compIso_symm_val (hL₀ : L₀ ∈ Lat S) (M : {M : ↥(Lat S) // L₀ ≤ (M : Submodule ℂ R)}) :
    ((compIso hL₀).symm M : Submodule ℂ L₀ᗮ) = downSub L₀ᗮ M.1.1 := rfl

/-- For `L₀ ⊆ M`, `M' ⊖ M` is the image of the gap `(M' ∩ K) ⊖ (M ∩ K)` of `K = L₀^⊥`. -/
theorem map_gap_eq (hL₀ : IsClosed (L₀ : Set R)) {M M' : Submodule ℂ R} (hLM : L₀ ≤ M) :
    (downSub L₀ᗮ M' ⊓ (downSub L₀ᗮ M)ᗮ).map L₀ᗮ.subtype = M' ⊓ Mᗮ := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨hx1, ?_⟩
    show (x : R) ∈ Mᗮ
    rw [Submodule.mem_orthogonal]
    intro m hm
    have hdec : m = (m - (L₀ᗮ.orthogonalProjectionOnto m : R)) + (L₀ᗮ.orthogonalProjectionOnto m : R) := by
      abel
    have hpm : L₀ᗮ.orthogonalProjectionOnto m ∈ downSub L₀ᗮ M := proj_mem_of_mem hL₀ hLM hm
    have h1 : ⟪m - (L₀ᗮ.orthogonalProjectionOnto m : R), (x : R)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (sub_proj_mem hL₀ m) x.2
    have h2 : ⟪L₀ᗮ.orthogonalProjectionOnto m, x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hpm hx2
    rw [Submodule.coe_inner] at h2
    show ⟪m, (x : R)⟫_ℂ = 0
    rw [hdec, inner_add_left, h1, h2, add_zero]
  · rintro ⟨hy1, hy2⟩
    have hyK : y ∈ L₀ᗮ := Submodule.orthogonal_le hLM hy2
    refine ⟨⟨y, hyK⟩, ⟨hy1, ?_⟩, rfl⟩
    show (⟨y, hyK⟩ : L₀ᗮ) ∈ (downSub L₀ᗮ M)ᗮ
    rw [Submodule.mem_orthogonal]
    intro n hn
    rw [Submodule.coe_inner]
    exact Submodule.inner_right_of_mem_orthogonal (mem_downSub.1 hn) hy2

/-- The compression of a quasinilpotent `S` to the orthocomplement of an invariant subspace is quasinilpotent. -/
theorem spectralRadius_compression_eq_zero (hL₀ : L₀ ∈ Lat S) (hS : spectralRadius ℂ S = 0) :
    spectralRadius ℂ (compression S L₀ᗮ) = 0 := by
  have hpow : ∀ (n : ℕ) (x : L₀ᗮ), (compression S L₀ᗮ ^ n) x = L₀ᗮ.orthogonalProjectionOnto ((S ^ n) x) := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, pow_zero]
      exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x).symm
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ']
      show compression S L₀ᗮ ((compression S L₀ᗮ ^ n) x) = L₀ᗮ.orthogonalProjectionOnto (S ((S ^ n) x))
      rw [ih, ← proj_S_eq hL₀]
  refine AddTopAux.spectralRadius_eq_zero_of_pow_succ_le (compression S L₀ᗮ) S (norm_nonneg S) (fun m => ?_) hS
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [hpow]
  calc ‖L₀ᗮ.orthogonalProjectionOnto ((S ^ (m + 1)) x)‖ ≤ ‖(S ^ (m + 1)) x‖ :=
        Submodule.norm_orthogonalProjectionOnto_apply_le _ _
    _ ≤ ‖S ^ (m + 1)‖ * ‖(x : R)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖S‖ * ‖S ^ m‖ * ‖(x : R)‖ := by
        gcongr
        rw [pow_succ']
        exact ContinuousLinearMap.opNorm_comp_le _ _

end Compress

end FunctorIII

end ISP
