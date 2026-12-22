import ISP.Spec16

/-!
# Transport from the block space `DistSp κ` to `ℓ²` and the down-set isomorphism of a realization

Two auxiliary results for Theorem 8.4 (sufficiency of Theorem D):
* `realizes_downsetIso`: if `T` realizes a poset `P` through subspaces `K_p`, then `S ↦ K_S = ⊕_{q ∈ S} K_q` is a
  lattice isomorphism of the down-sets `𝒪(P)` onto `Lat T`, and for `p ∉ S` the gap `K_{S ∪ {p}} ⊖ K_S` is `K_p`.
* `dist_transport`: for a finite poset `P` and `κ : P → Bool` with at least one infinite block (`κ p = true`), the
  block space `DistSp κ = ⊕_{p ∈ P} H_p` (`H_p = ℂ` or `ℓ²`) admits a countable orthonormal basis, hence a unitary
  equivalence `U : DistSp κ ≃ₗᵢ[ℂ] ℓ²`. Conjugating by `U` transports a quasinilpotent realization of `P` through
  `blockSub κ` to a quasinilpotent realization on `ℓ²` with the same block dimensions (`∞` or `1`).
-/

namespace ISP

open scoped InnerProductSpace ENNReal

namespace DistG1

/-! ### Realizations, down-set isomorphisms and gaps -/

section Downset

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isOrtho_sumSub (K : P → Submodule ℂ H) (hO : Pairwise fun a b => K a ⟂ K b)
    {S : Set P} {p : P} (hp : p ∉ S) : K p ⟂ sumSub K S :=
  Submodule.isOrtho_iSup_right.2 fun _ => Submodule.isOrtho_iSup_right.2 fun hq =>
    hO fun h => hp (h ▸ hq)

theorem sumSub_mono (K : P → Submodule ℂ H) {S S' : Set P} (h : S ⊆ S') :
    sumSub K S ≤ sumSub K S' :=
  iSup₂_le fun q hq => le_iSup₂ (f := fun r (_ : r ∈ S') => K r) q (h hq)

theorem sumSub_insert (K : P → Submodule ℂ H) (p : P) (S : Set P) :
    sumSub K (insert p S) = K p ⊔ sumSub K S := by
  apply le_antisymm
  · refine iSup₂_le fun q hq => ?_
    rcases Set.mem_insert_iff.1 hq with rfl | hqS
    · exact le_sup_left
    · exact (le_iSup₂ (f := fun r (_ : r ∈ S) => K r) q hqS).trans le_sup_right
  · exact sup_le (le_iSup₂ (f := fun r (_ : r ∈ insert p S) => K r) p (Set.mem_insert p S))
      (sumSub_mono K (Set.subset_insert p S))

theorem isDownsetIso_of_realizes [PartialOrder P] {T : H →L[ℂ] H} {K : P → Submodule ℂ H}
    (hR : Realizes T K) : IsDownsetIso T (sumSub K) := by
  obtain ⟨hne, -, hO, -, hLat⟩ := hR
  refine ⟨fun S hS => by rw [hLat]; exact ⟨S, hS, rfl⟩, fun N hN => ?_, fun S S' _ _ => ?_⟩
  · rw [hLat] at hN
    obtain ⟨S, hS, rfl⟩ := hN
    exact ⟨S, hS, rfl⟩
  · refine ⟨sumSub_mono K, fun hle p hpS => ?_⟩
    by_contra hpS'
    apply hne p
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hx' : x ∈ sumSub K S' :=
      hle (le_iSup₂ (f := fun r (_ : r ∈ S) => K r) p hpS hx)
    exact inner_self_eq_zero.1 ((isOrtho_sumSub K hO hpS').inner_eq hx hx')

theorem sumSub_insert_inf_perp (K : P → Submodule ℂ H) (hO : Pairwise fun a b => K a ⟂ K b)
    {p : P} {S : Set P} (hp : p ∉ S) : sumSub K (insert p S) ⊓ (sumSub K S)ᗮ = K p := by
  have hor : K p ⟂ sumSub K S := isOrtho_sumSub K hO hp
  rw [sumSub_insert]
  apply le_antisymm
  · intro z hz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz1
    have h1 : ⟪b, a + b⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hb hz2
    have h2 : ⟪b, a⟫_ℂ = 0 := hor.symm.inner_eq hb ha
    rw [inner_add_right, h2, zero_add] at h1
    have hb0 : b = 0 := inner_self_eq_zero.1 h1
    rw [hb0, add_zero]
    exact ha
  · refine le_inf le_sup_left fun x hx => ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    exact hor.symm.inner_eq hv hx

end Downset

/-! ### Unitary equivalence `DistSp κ ≃ₗᵢ[ℂ] ell2` -/

section Basis

theorem piIncl_apply_same {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) (x : E i) :
    piIncl E i x i = x := by
  classical
  simp [piIncl]

theorem piIncl_apply_ne {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] {i j : ι} (hij : j ≠ i)
    (x : E i) : piIncl E i x j = 0 := by
  classical
  simp [piIncl, Pi.single_eq_of_ne hij]

theorem piIncl_injective {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) :
    Function.Injective (piIncl E i) := fun x y h => by
  have h1 := congrArg (fun z : PiLp 2 E => z i) h
  rwa [piIncl_apply_same, piIncl_apply_same] at h1

theorem inner_piIncl_left {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) (x : E i)
    (z : PiLp 2 E) : ⟪piIncl E i x, z⟫_ℂ = ⟪x, z i⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_eq_single i]
  · rw [piIncl_apply_same]
  · intro j hji
    rw [piIncl_apply_ne E hji, inner_zero_left]

theorem inner_piIncl_piIncl_same {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) (x y : E i) :
    ⟪piIncl E i x, piIncl E i y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_piIncl_left, piIncl_apply_same]

theorem inner_piIncl_piIncl_ne {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] {i j : ι} (hij : i ≠ j)
    (x : E i) (y : E j) : ⟪piIncl E i x, piIncl E j y⟫_ℂ = 0 := by
  rw [inner_piIncl_left, piIncl_apply_ne E hij, inner_zero_right]

theorem norm_piIncl {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) (x : E i) :
    ‖piIncl E i x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, Fintype.sum_eq_single i]
  · rw [piIncl_apply_same, Real.sqrt_sq (norm_nonneg x)]
  · intro j hji
    rw [piIncl_apply_ne E hji, norm_zero, zero_pow two_ne_zero]

/-- Index set of the standard orthonormal basis of `BlockSp b`: `Unit` for `ℂ`, `ℕ` for `ℓ²`. -/
def idxFiber : Bool → Type
  | false => Unit
  | true => ℕ

instance instCountableIdxFiber : ∀ b, Countable (idxFiber b)
  | false => inferInstanceAs (Countable Unit)
  | true => inferInstanceAs (Countable ℕ)

/-- The standard orthonormal basis vectors of `BlockSp b`. -/
noncomputable def basisVec : (b : Bool) → idxFiber b → BlockSp b
  | false, _ => (1 : ℂ)
  | true, n => (default : HilbertBasis ℕ ℂ ell2) n

theorem norm_basisVec (b : Bool) (i : idxFiber b) : ‖basisVec b i‖ = 1 := by
  cases b
  · show ‖(1 : ℂ)‖ = 1
    exact norm_one
  · exact (default : HilbertBasis ℕ ℂ ell2).orthonormal.1 i

theorem inner_basisVec_ne (b : Bool) {i j : idxFiber b} (hij : i ≠ j) :
    ⟪basisVec b i, basisVec b j⟫_ℂ = 0 := by
  cases b
  · exact (hij (Subsingleton.elim (α := Unit) i j)).elim
  · exact (default : HilbertBasis ℕ ℂ ell2).orthonormal.2 hij

theorem eq_zero_of_inner_basisVec (b : Bool) (x : BlockSp b)
    (h : ∀ i : idxFiber b, ⟪basisVec b i, x⟫_ℂ = 0) : x = 0 := by
  cases b
  · let x' : ℂ := x
    change x' = 0
    have h0 : ⟪(1 : ℂ), x'⟫_ℂ = 0 := h ()
    simpa [RCLike.inner_apply] using h0
  · let x' : ell2 := x
    change x' = 0
    let hb : HilbertBasis ℕ ℂ ell2 := default
    apply hb.repr.injective
    rw [map_zero]
    ext n
    rw [hb.repr_apply_apply]
    exact h n

/-- Index set of the combined orthonormal basis of `DistSp κ`. -/
abbrev Idx {P : Type} (κ : P → Bool) : Type := Σ p : P, idxFiber (κ p)

/-- The combined orthonormal basis vectors of `DistSp κ`. -/
noncomputable def distVec {P : Type} [Fintype P] (κ : P → Bool) : Idx κ → DistSp κ
  | ⟨p, i⟩ => piIncl (blk κ) p (basisVec (κ p) i)

theorem orthonormal_distVec {P : Type} [Fintype P] (κ : P → Bool) :
    Orthonormal ℂ (distVec κ) := by
  refine ⟨fun ⟨p, i⟩ => ?_, ?_⟩
  · rw [distVec, norm_piIncl, norm_basisVec]
  · rintro ⟨p, i⟩ ⟨q, j⟩ hne
    by_cases hpq : p = q
    · subst hpq
      have hij : i ≠ j := fun h => hne (by rw [h])
      rw [distVec, distVec, inner_piIncl_piIncl_same, inner_basisVec_ne (κ p) hij]
    · exact inner_piIncl_piIncl_ne (blk κ) hpq _ _

theorem span_distVec_perp {P : Type} [Fintype P] (κ : P → Bool) :
    (Submodule.span ℂ (Set.range (distVec κ)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
  ext p
  refine eq_zero_of_inner_basisVec (κ p) (z p) fun i => ?_
  have hmem : distVec κ ⟨p, i⟩ ∈ Submodule.span ℂ (Set.range (distVec κ)) :=
    Submodule.subset_span ⟨⟨p, i⟩, rfl⟩
  have h0 : ⟪distVec κ ⟨p, i⟩, z⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hz
  rwa [distVec, inner_piIncl_left] at h0

/-- If `κ p = true` for some `p`, then `DistSp κ` is unitarily equivalent to `ℓ²`. -/
theorem exists_unitary_ell2 {P : Type} [Fintype P] (κ : P → Bool) (hinf : ∃ p, κ p = true) :
    Nonempty (DistSp κ ≃ₗᵢ[ℂ] ell2) := by
  obtain ⟨p₀, hp₀⟩ := hinf
  have hinfF : Infinite (idxFiber (κ p₀)) := by
    rw [hp₀]
    exact inferInstanceAs (Infinite ℕ)
  have hinfI : Infinite (Idx κ) :=
    Infinite.of_injective (fun i => (⟨p₀, i⟩ : Idx κ))
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨hden⟩ := @nonempty_denumerable (Idx κ) inferInstance hinfI
  let e : Idx κ ≃ ℕ := @Denumerable.eqv (Idx κ) hden
  let v : ℕ → DistSp κ := distVec κ ∘ e.symm
  have hv : Orthonormal ℂ v := (orthonormal_distVec κ).comp e.symm e.symm.injective
  have hr : Set.range v = Set.range (distVec κ) := by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [hr]
    exact span_distVec_perp κ
  exact ⟨(HilbertBasis.mkOfOrthogonalEqBot hv hsp).repr⟩

end Basis

/-! ### Unitary transport of spectral radius, realizations and dimensions -/

section Transport

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Conjugation of an operator by a unitary equivalence `U`. -/
noncomputable def conjOp (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem conjOp_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) (y : H₂) :
    conjOp U T y = U (T (U.symm y)) := rfl

/-- Conjugation by `U` as an algebra equivalence `B(H₁) ≃ₐ[ℂ] B(H₂)`. -/
noncomputable def conjAlgEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) ≃ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun := conjOp U
  invFun := conjOp U.symm
  left_inv T := ContinuousLinearMap.ext fun x => by
    simp only [conjOp_apply, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv S := ContinuousLinearMap.ext fun y => by
    simp only [conjOp_apply, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
  map_mul' S T := ContinuousLinearMap.ext fun y => by
    simp only [conjOp_apply, mul_apply_eq_comp, LinearIsometryEquiv.symm_apply_apply]
  map_add' S T := ContinuousLinearMap.ext fun y => by
    simp only [conjOp_apply, add_apply, map_add]
  commutes' μ := ContinuousLinearMap.ext fun y => by
    simp only [conjOp_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      map_smul, LinearIsometryEquiv.apply_symm_apply]

theorem spectralRadius_conjOp (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) :
    spectralRadius ℂ (conjOp U T) = spectralRadius ℂ T := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  show (⨆ k ∈ spectrum ℂ (conjAlgEquiv U T), (‖k‖₊ : ℝ≥0∞)) = _
  rw [AlgEquiv.spectrum_eq]

/-- Image of a subspace under `U`. -/
def mapSub (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : Submodule ℂ H₁) : Submodule ℂ H₂ :=
  M.map U.toLinearEquiv.toLinearMap

theorem mem_mapSub (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : Submodule ℂ H₁) {y : H₂} :
    y ∈ mapSub U M ↔ U.symm y ∈ M := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change U.symm (U x) ∈ M
    rwa [LinearIsometryEquiv.symm_apply_apply]
  · intro hy
    exact ⟨U.symm y, hy, U.apply_symm_apply y⟩

theorem mapSub_symm_mapSub (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : Submodule ℂ H₁) :
    mapSub U.symm (mapSub U M) = M := by
  ext x
  simp only [mem_mapSub, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

theorem mapSub_mapSub_symm (U : H₁ ≃ₗᵢ[ℂ] H₂) (N : Submodule ℂ H₂) :
    mapSub U (mapSub U.symm N) = N := by
  ext y
  simp only [mem_mapSub, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

theorem isClosed_mapSub (U : H₁ ≃ₗᵢ[ℂ] H₂) {M : Submodule ℂ H₁} (hM : IsClosed (M : Set H₁)) :
    IsClosed (mapSub U M : Set H₂) := by
  have h : (mapSub U M : Set H₂) = U.symm ⁻¹' (M : Set H₁) :=
    Set.ext fun _ => mem_mapSub U M
  rw [h]
  exact hM.preimage U.symm.continuous

theorem mem_Lat_conjOp (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) (N : Submodule ℂ H₂) :
    N ∈ Lat (conjOp U T) ↔ mapSub U.symm N ∈ Lat T := by
  constructor
  · intro hN
    refine ⟨isClosed_mapSub U.symm hN.1, fun x hx => ?_⟩
    rw [mem_mapSub, LinearIsometryEquiv.symm_symm] at hx ⊢
    have h1 := hN.2 (U x) hx
    rwa [conjOp_apply, LinearIsometryEquiv.symm_apply_apply] at h1
  · intro hM
    refine ⟨?_, fun y hy => ?_⟩
    · rw [← mapSub_mapSub_symm U N]
      exact isClosed_mapSub U hM.1
    · have hy' : U.symm y ∈ mapSub U.symm N := by
        rw [mem_mapSub, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
        exact hy
      have h1 := hM.2 (U.symm y) hy'
      rwa [mem_mapSub, LinearIsometryEquiv.symm_symm] at h1

theorem mapSub_sumSub {P : Type*} (U : H₁ ≃ₗᵢ[ℂ] H₂) (Kp : P → Submodule ℂ H₁) (S : Set P) :
    mapSub U (sumSub Kp S) = sumSub (fun q => mapSub U (Kp q)) S := by
  simp only [mapSub, sumSub, Submodule.map_iSup]

theorem realizes_conjOp {P : Type*} [PartialOrder P] (U : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁}
    {Kp : P → Submodule ℂ H₁} (hR : Realizes T Kp) :
    Realizes (conjOp U T) (fun q => mapSub U (Kp q)) := by
  obtain ⟨hne, hCl, hO, hTop, hLat⟩ := hR
  refine ⟨fun q hq => hne q ?_, fun q => isClosed_mapSub U (hCl q), fun p q hpq => ?_, ?_, ?_⟩
  · have h := congrArg (mapSub U.symm) hq
    rw [mapSub_symm_mapSub, mapSub, Submodule.map_bot] at h
    exact h
  · dsimp only
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    rw [← U.symm.inner_map_map u v]
    exact (hO hpq).inner_eq ((mem_mapSub U (Kp p)).1 hu) ((mem_mapSub U (Kp q)).1 hv)
  · have h1 : (⨆ q, mapSub U (Kp q)) = mapSub U (⨆ q, Kp q) := by
      simp only [mapSub, Submodule.map_iSup]
    rw [h1, hTop]
    exact eq_top_iff.2 fun y _ => (mem_mapSub U ⊤).2 Submodule.mem_top
  · ext N
    rw [mem_Lat_conjOp, hLat]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, hN⟩
      refine ⟨S, hS, ?_⟩
      rw [← mapSub_sumSub, ← hN, mapSub_mapSub_symm]
    · rintro ⟨S, hS, rfl⟩
      refine ⟨S, hS, ?_⟩
      rw [← mapSub_sumSub, mapSub_symm_mapSub]

theorem hasDim_of_equiv_blockSp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Bool) (L : Submodule ℂ H) (e : BlockSp b ≃ₗ[ℂ] L) :
    HasDim L (if b then ⊤ else 1) := by
  cases b
  · let e' : ℂ ≃ₗ[ℂ] L := e
    exact Or.inr ⟨1, Nat.cast_one.symm, e'.finiteDimensional,
      e'.finrank_eq.symm.trans (Module.finrank_self ℂ)⟩
  · let e' : ell2 ≃ₗ[ℂ] L := e
    refine Or.inl ⟨rfl, fun h => ?_⟩
    have : FiniteDimensional ℂ ell2 := e'.symm.finiteDimensional
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
      (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent

end Transport

end DistG1

/-- A realization gives a lattice isomorphism `S ↦ K_S` of `𝒪(P)` onto `Lat T`, under which the gap of
`S ⋖ S ∪ {p}` is `K_p`. -/
theorem realizes_downsetIso : stmt_realizes_downsetIso := by
  intro H _ _ _ P _ _ T K hR
  exact ⟨DistG1.isDownsetIso_of_realizes hR,
    fun p S _ hp _ => DistG1.sumSub_insert_inf_perp K hR.2.2.1 hp⟩

/-- Transport from `DistSp κ` (with an infinite block) to `ℓ²` by unitary equivalence. -/
theorem dist_transport : stmt_dist_transport := by
  intro P _ _ κ T hinf hqn hR
  obtain ⟨U⟩ := DistG1.exists_unitary_ell2 κ hinf
  refine ⟨DistG1.conjOp U T, fun p => DistG1.mapSub U (blockSub κ p), ?_,
    DistG1.realizes_conjOp U hR, fun p => ?_⟩
  · rw [DistG1.spectralRadius_conjOp, hqn]
  · let e1 : BlockSp (κ p) ≃ₗ[ℂ] blockSub κ p :=
      LinearEquiv.ofInjective (piIncl (blk κ) p : blk κ p →ₗ[ℂ] DistSp κ)
        (DistG1.piIncl_injective (blk κ) p)
    let e2 : blockSub κ p ≃ₗ[ℂ] DistG1.mapSub U (blockSub κ p) :=
      U.toLinearEquiv.submoduleMap (blockSub κ p)
    exact DistG1.hasDim_of_equiv_blockSp (κ p) _ (e1.trans e2)

end ISP
