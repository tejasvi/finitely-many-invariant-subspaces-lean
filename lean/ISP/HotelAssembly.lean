import ISP.HotelForm
import ISP.ThmD

/-!
# Lemma 6.3 (a Hilbert hotel for operator ranges) from the auxiliary facts

Let `A` be injective with dense, non-closed range (injectivity is not used: the dense range makes `P`
injective) and `P = A A^*`, so `⟨P h, h⟩ = ‖A^* h‖²`.
1. `A^*` is not bounded below: otherwise Douglas' inclusion with `X = 1`, `Y = A` gives `ran A = H`.
   Hence `P` is positive, injective (as `ran A` is dense) and not bounded below.
2. The spectral bands of `P` with `ρ_k = 4^{-(k+1)}` give `F_k`, `λ_k`; pick unit vectors `e_k ∈ F_k`
   and let `K` be their closed span, with Hilbert basis `b_k = e_k`.
3. The secular estimate on `K` gives `x`, an orthonormal basis `(φ_k)` and `c > 0`. Put `x₁ = x` and
   `U = (V₀ ⊕ id)^{-1}` on `K ⊕ Kᗮ`, where `V₀` maps `v` to the vector with coordinates `⟨φ_k, v⟩`
   in the basis `b`.
4. For `h = v + w` (`v ∈ K`, `w ∈ Kᗮ`), the comparison with the diagonal form
   (`HotelForm.key_bounds`) gives `Q ≥ 0` with
   `‖A^* h‖² ≍ Q + ∑ λ_k |⟨b_k, v⟩|²` and `‖A^* U^* h‖² ≍ Q + ∑ λ_k |⟨φ_k, v⟩|²`; with the secular
   estimate, `‖M^* h‖² = ‖A^* h‖² + |⟨x₁, h⟩|² ≍ ‖(U A)^* h‖²`, where `M = [A, x₁]`.
5. Douglas' inclusion in both directions gives `ran M = ran (U A) = U (ran A)`.
6. If `x₁ = A v₀`, then `|⟨x₁, h⟩| ≤ ‖v₀‖ ‖A^* h‖`; for `h_N = ∑_{k<N} (t_k/λ_k)^{1/2} e_k` this
   reads `S_N ≤ ‖v₀‖ S_N^{1/2}` with `S_N = ∑_{k<N} t_k ≥ N`, which is impossible for large `N`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace HotelAsm

theorem le_sqrt_mul_of_sq_le {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (h : a ^ 2 ≤ C * b ^ 2) : a ≤ Real.sqrt C * b := by
  have h1 : Real.sqrt (a ^ 2) ≤ Real.sqrt (C * b ^ 2) := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_mul hC, Real.sqrt_sq hb] at h1

/-! ### The unitary `W ⊕ id` on `K ⊕ Kᗮ` -/

section Iso

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (K : Submodule ℂ H) [K.HasOrthogonalProjection]

/-- `W ⊕ id` on `K ⊕ Kᗮ`, as a linear map. -/
noncomputable def extLin (W : K ≃ₗᵢ[ℂ] K) : H →ₗ[ℂ] H :=
  K.subtype ∘ₗ (W.toLinearEquiv : K →ₗ[ℂ] K) ∘ₗ (K.orthogonalProjectionOnto : H →ₗ[ℂ] K) +
    (LinearMap.id - K.subtype ∘ₗ (K.orthogonalProjectionOnto : H →ₗ[ℂ] K))

theorem extLin_apply (W : K ≃ₗᵢ[ℂ] K) (h : H) :
    extLin K W h =
      (W (K.orthogonalProjectionOnto h) : H) + (h - (K.orthogonalProjectionOnto h : H)) :=
  rfl

theorem norm_extLin (W : K ≃ₗᵢ[ℂ] K) (h : H) : ‖extLin K W h‖ = ‖h‖ := by
  rw [extLin_apply]
  have hperp : ∀ y : K, ⟪(y : H), h - (K.orthogonalProjectionOnto h : H)⟫_ℂ = 0 := fun y =>
    (Submodule.mem_orthogonal K _).1 (Submodule.sub_starProjection_mem_orthogonal (K := K) h)
      (y : H) y.2
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (hperp (W (K.orthogonalProjectionOnto h)))
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (hperp (K.orthogonalProjectionOnto h))
  rw [add_sub_cancel] at h2
  have h3 : ‖((W (K.orthogonalProjectionOnto h) : K) : H)‖ =
      ‖((K.orthogonalProjectionOnto h : K) : H)‖ :=
    W.norm_map (K.orthogonalProjectionOnto h)
  rw [h3, ← h2] at h1
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h1

theorem extLin_extLin_symm (W : K ≃ₗᵢ[ℂ] K) (h : H) : extLin K W (extLin K W.symm h) = h := by
  have hP : K.orthogonalProjectionOnto (extLin K W.symm h) =
      W.symm (K.orthogonalProjectionOnto h) := by
    rw [extLin_apply, map_add, map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_self, add_zero]
  rw [extLin_apply, hP, LinearIsometryEquiv.apply_symm_apply, extLin_apply]
  abel

/-- `W ⊕ id` on `K ⊕ Kᗮ`, a unitary. -/
noncomputable def extIso (W : K ≃ₗᵢ[ℂ] K) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective ⟨extLin K W, norm_extLin K W⟩ fun h =>
    ⟨extLin K W.symm h, extLin_extLin_symm K W h⟩

theorem extIso_apply (W : K ≃ₗᵢ[ℂ] K) (h : H) :
    extIso K W h =
      (W (K.orthogonalProjectionOnto h) : H) + (h - (K.orthogonalProjectionOnto h : H)) :=
  rfl

end Iso

/-! ### Adjoints of `U A` and of `M = [A, x₁]` -/

section Adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_comp_iso_apply (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (h : H) :
    ContinuousLinearMap.adjoint ((U.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A) h =
      ContinuousLinearMap.adjoint A (U.symm h) := by
  apply ext_inner_right ℂ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  show ⟪h, U (A a)⟫_ℂ = ⟪U.symm h, A a⟫_ℂ
  rw [U.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]

/-- `M^* h = (A^* h, ⟨h, x₁⟩)` (the second coordinate is Mathlib's `⟪x₁, h⟫`). -/
theorem adjoint_Mop_apply (A : H →L[ℂ] H) (x₁ h : H) :
    ContinuousLinearMap.adjoint (Mop A x₁) h =
      WithLp.toLp 2 (ContinuousLinearMap.adjoint A h, ⟪x₁, h⟫_ℂ) := by
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  show ⟪h, A w.fst + w.snd • x₁⟫_ℂ =
    ⟪ContinuousLinearMap.adjoint A h, w.fst⟫_ℂ + ⟪⟪x₁, h⟫_ℂ, w.snd⟫_ℂ
  rw [inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    RCLike.inner_apply, inner_conj_symm]

theorem norm_sq_adjoint_Mop (A : H →L[ℂ] H) (x₁ h : H) :
    ‖ContinuousLinearMap.adjoint (Mop A x₁) h‖ ^ 2 =
      ‖ContinuousLinearMap.adjoint A h‖ ^ 2 + ‖⟪x₁, h⟫_ℂ‖ ^ 2 := by
  rw [adjoint_Mop_apply]
  exact WithLp.prod_norm_sq_eq_of_L2 _

end Adjoint

end HotelAsm

open HotelAsm in
/-- **Lemma 6.3** (a Hilbert hotel for operator ranges), deduced from Douglas' range inclusion,
the spectral bands and the secular estimate. -/
theorem hotel_assembly : hotelAssemblyStmt.{u} := by
  intro hD hB hS H _ _ _ A _hinj hdense hncl
  -- Step 1: `A^*` is not bounded below
  have hnbb : ∀ δ : ℝ, 0 < δ → ∃ h : H,
      RCLike.re ⟪(A ∘L ContinuousLinearMap.adjoint A) h, h⟫_ℂ < δ * ‖h‖ ^ 2 := by
    intro δ hδ
    by_contra hcon
    have hge : ∀ h : H, δ * ‖h‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A h‖ ^ 2 := by
      intro h
      rw [← HotelForm.re_inner_comp_adjoint]
      exact not_lt.1 fun hlt => hcon ⟨h, hlt⟩
    have hle := hD H H H (ContinuousLinearMap.id ℂ H) A (Real.sqrt δ⁻¹) fun h => by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      refine le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) (inv_nonneg.2 hδ.le) ?_
      rw [inv_mul_eq_div, le_div_iff₀' hδ]
      exact hge h
    apply hncl
    have htop : LinearMap.range (A : H →ₗ[ℂ] H) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      exact hle (LinearMap.mem_range_self _ y)
    rw [htop, Submodule.top_coe]
    exact isClosed_univ
  -- `P = A A^*` is positive and injective
  have hPpos : (A ∘L ContinuousLinearMap.adjoint A).IsPositive :=
    ContinuousLinearMap.isPositive_self_comp_adjoint A
  have hPinj : Function.Injective (A ∘L ContinuousLinearMap.adjoint A) := by
    intro h₁ h₂ h12
    have hAs : ContinuousLinearMap.adjoint A (h₁ - h₂) = 0 := by
      have h1 := HotelForm.re_inner_comp_adjoint A (h₁ - h₂)
      rw [map_sub, h12, sub_self, inner_zero_left, map_zero] at h1
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1.symm)
    have h0 : h₁ - h₂ = 0 := by
      refine hdense.eq_zero_of_inner_left ℂ fun v hv => ?_
      obtain ⟨a, rfl⟩ := hv
      show ⟪h₁ - h₂, A a⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, hAs, inner_zero_left]
    exact sub_eq_zero.1 h0
  -- Step 2: the spectral bands
  obtain ⟨F, lam, hFcl, hFne, hFortho, hFinv, hlam, hlamdec, hband⟩ :=
    hB H (A ∘L ContinuousLinearMap.adjoint A) hPpos hPinj hnbb (fun k => (1 / 4 : ℝ) ^ (k + 1))
      fun k => pow_pos (by norm_num) _
  have hband' : ∀ k, ∀ v ∈ F k, lam k / 2 * ‖v‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A v‖ ^ 2 ∧
      ‖ContinuousLinearMap.adjoint A v‖ ^ 2 ≤ lam k * ‖v‖ ^ 2 := by
    intro k v hv
    rw [← HotelForm.re_inner_comp_adjoint]
    exact hband k v hv
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => (hlam k).le
  have hFproj : ∀ k, (F k).HasOrthogonalProjection := fun k =>
    hasOrthogonalProjection_of_isClosed (hFcl k)
  -- unit vectors `e_k ∈ F_k`
  obtain ⟨e, heF, he1⟩ : ∃ e : ℕ → H, (∀ k, e k ∈ F k) ∧ ∀ k, ‖e k‖ = 1 := by
    have hex : ∀ k, ∃ v ∈ F k, v ≠ 0 := fun k => (Submodule.ne_bot_iff _).1 (hFne k)
    choose v hvF hv0 using hex
    exact ⟨fun k => (‖v k‖⁻¹ : ℂ) • v k, fun k => (F k).smul_mem _ (hvF k),
      fun k => norm_smul_inv_norm (hv0 k)⟩
  have hon : Orthonormal ℂ e :=
    ⟨he1, fun i j hij => Submodule.IsOrtho.inner_eq (hFortho hij) (heF i) (heF j)⟩
  -- the closed span `K` of the `e_k`
  obtain ⟨K, hKdef⟩ : ∃ K : Submodule ℂ H,
      K = (Submodule.span ℂ (Set.range e)).topologicalClosure := ⟨_, rfl⟩
  have hKcl : IsClosed (K : Set H) := by
    rw [hKdef]
    exact Submodule.isClosed_topologicalClosure _
  have hKc : CompleteSpace K := hKcl.completeSpace_coe
  have heK : ∀ k, e k ∈ K := fun k => by
    rw [hKdef]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  have hsp : (Submodule.span ℂ (Set.range fun k => (⟨e k, heK k⟩ : K)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz' : ∀ k, ⟪e k, (z : H)⟫_ℂ = 0 := fun k =>
      (Submodule.mem_orthogonal _ z).1 hz _ (Submodule.subset_span ⟨k, rfl⟩)
    have hspan : ∀ y ∈ Submodule.span ℂ (Set.range e), ⟪y, (z : H)⟫_ℂ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact hz' k
      | zero => exact inner_zero_left _
      | add y₁ y₂ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
      | smul c y _ h₁ => rw [inner_smul_left, h₁, mul_zero]
    have hcl : IsClosed {y : H | ⟪y, (z : H)⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hzK : (z : H) ∈ closure (Submodule.span ℂ (Set.range e) : Set H) := by
      rw [← Submodule.topologicalClosure_coe, ← hKdef]
      exact z.2
    have h0 : ⟪(z : H), (z : H)⟫_ℂ = 0 := closure_minimal (fun y hy => hspan y hy) hcl hzK
    exact Subtype.ext (inner_self_eq_zero.1 h0)
  -- a Hilbert basis `b` of `K` with `b_k = e_k`
  obtain ⟨b, hb⟩ : ∃ b : HilbertBasis ℕ ℂ K, ∀ k, (b k : H) = e k :=
    ⟨HilbertBasis.mkOfOrthogonalEqBot (hon.codRestrict K heK) hsp, fun k =>
      congrArg Subtype.val
        (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (hon.codRestrict K heK) hsp) k)⟩
  -- Step 3: the secular estimate on `K`
  obtain ⟨x, φ, c, hx, hc, hform⟩ := hS K b lam hlam hlamdec
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : K ≃ₗᵢ[ℂ] K, ∀ (v : K) (k : ℕ), ⟪b k, V₀ v⟫_ℂ = ⟪φ k, v⟫_ℂ :=
    ⟨φ.repr.trans b.repr.symm, fun v k => by
      rw [← b.repr_apply_apply, ← φ.repr_apply_apply, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]⟩
  obtain ⟨V, hV⟩ : ∃ V : H ≃ₗᵢ[ℂ] H, ∀ h : H,
      V h = (V₀ (K.orthogonalProjectionOnto h) : H) + (h - (K.orthogonalProjectionOnto h : H)) :=
    ⟨extIso K V₀, fun h => rfl⟩
  -- coordinates in `K`
  have hexp : ∀ y : K, HasSum (fun k => ⟪b k, y⟫_ℂ • e k) (y : H) := by
    intro y
    have h1 := (b.hasSum_repr y).mapL K.subtypeL
    simpa only [b.repr_apply_apply, map_smul, Submodule.subtypeL_apply, hb] using h1
  -- Step 4: the two-sided estimate
  have hest : ∀ h : H,
      ‖ContinuousLinearMap.adjoint A h‖ ^ 2 + ‖⟪(x : H), h⟫_ℂ‖ ^ 2 ≤
        2 * (1 + c) * ‖ContinuousLinearMap.adjoint A (V h)‖ ^ 2 ∧
      ‖ContinuousLinearMap.adjoint A (V h)‖ ^ 2 ≤
        2 * (‖ContinuousLinearMap.adjoint A h‖ ^ 2 + ‖⟪(x : H), h⟫_ℂ‖ ^ 2) := by
    intro h
    obtain ⟨p, hp⟩ : ∃ p : K, p = K.orthogonalProjectionOnto h := ⟨_, rfl⟩
    have hw : ∀ k, ⟪e k, h - (p : H)⟫_ℂ = 0 := by
      intro k
      rw [hp]
      exact (Submodule.mem_orthogonal K _).1
        (Submodule.sub_starProjection_mem_orthogonal (K := K) h) _ (heK k)
    obtain ⟨Q, hQ0, hQ⟩ :=
      HotelForm.key_bounds hFortho hFinv hlam0 hband' heF he1 (h - (p : H)) hw
    have h1 : 1 / 2 * (Q + ∑' k, lam k * ‖⟪b k, p⟫_ℂ‖ ^ 2) ≤
          ‖ContinuousLinearMap.adjoint A ((p : H) + (h - (p : H)))‖ ^ 2 ∧
        ‖ContinuousLinearMap.adjoint A ((p : H) + (h - (p : H)))‖ ^ 2 ≤
          Q + ∑' k, lam k * ‖⟪b k, p⟫_ℂ‖ ^ 2 := hQ _ _ (hexp p)
    have h2 : 1 / 2 * (Q + ∑' k, lam k * ‖⟪b k, V₀ p⟫_ℂ‖ ^ 2) ≤
          ‖ContinuousLinearMap.adjoint A ((V₀ p : H) + (h - (p : H)))‖ ^ 2 ∧
        ‖ContinuousLinearMap.adjoint A ((V₀ p : H) + (h - (p : H)))‖ ^ 2 ≤
          Q + ∑' k, lam k * ‖⟪b k, V₀ p⟫_ℂ‖ ^ 2 := hQ _ _ (hexp (V₀ p))
    rw [add_sub_cancel] at h1
    simp only [hV₀] at h2
    have hVh : V h = (V₀ p : H) + (h - (p : H)) := by rw [hV h, hp]
    have hxp : ⟪(x : H), h⟫_ℂ = ⟪x, p⟫_ℂ := by
      rw [hp, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [hVh, hxp]
    obtain ⟨hs1, hs2⟩ := hform p
    have hSφ : 0 ≤ ∑' k, lam k * ‖⟪φ k, p⟫_ℂ‖ ^ 2 :=
      tsum_nonneg fun k => mul_nonneg (hlam0 k) (sq_nonneg _)
    have hX : 0 ≤ ‖⟪x, p⟫_ℂ‖ ^ 2 := sq_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left h2.1 (by linarith : (0 : ℝ) ≤ 1 + c)
    have hcQ : 0 ≤ c * Q := mul_nonneg hc.le hQ0
    constructor
    · linarith [h1.2, hs2, hA1, hcQ, hSφ]
    · linarith [h2.2, hs1, h1.1, hX]
  -- Step 5: Douglas' inclusion in both directions
  have hMU : LinearMap.range (Mop A (x : H) : WithLp 2 (H × ℂ) →ₗ[ℂ] H) ≤
      LinearMap.range (((V.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A : H →L[ℂ] H) :
        H →ₗ[ℂ] H) := by
    refine hD (WithLp 2 (H × ℂ)) H H (Mop A (x : H)) _ (Real.sqrt (2 * (1 + c))) fun h => ?_
    rw [adjoint_comp_iso_apply, LinearIsometryEquiv.symm_symm]
    refine le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) (by linarith) ?_
    rw [norm_sq_adjoint_Mop]
    exact (hest h).1
  have hUM : LinearMap.range (((V.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A : H →L[ℂ] H) :
        H →ₗ[ℂ] H) ≤ LinearMap.range (Mop A (x : H) : WithLp 2 (H × ℂ) →ₗ[ℂ] H) := by
    refine hD H H (WithLp 2 (H × ℂ)) _ (Mop A (x : H)) (Real.sqrt 2) fun h => ?_
    rw [adjoint_comp_iso_apply, LinearIsometryEquiv.symm_symm]
    refine le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) (by norm_num) ?_
    rw [norm_sq_adjoint_Mop]
    exact (hest h).2
  have hrange : (LinearMap.range (A : H →ₗ[ℂ] H)).map (V.symm.toLinearEquiv : H →ₗ[ℂ] H) =
      LinearMap.range (((V.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A : H →L[ℂ] H) :
        H →ₗ[ℂ] H) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hz
      exact LinearMap.mem_range.2 ⟨a, rfl⟩
    · intro hy
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hy
      exact Submodule.mem_map.2 ⟨A a, LinearMap.mem_range.2 ⟨a, rfl⟩, rfl⟩
  -- Step 6: `x ∉ ran A`
  have hnot : (x : H) ∉ LinearMap.range (A : H →ₗ[ℂ] H) := by
    intro hxA
    obtain ⟨v₀, hv₀⟩ := LinearMap.mem_range.1 hxA
    have hbound : ∀ h : H, ‖⟪(x : H), h⟫_ℂ‖ ≤ ‖v₀‖ * ‖ContinuousLinearMap.adjoint A h‖ := by
      intro h
      have hAv : (A : H →ₗ[ℂ] H) v₀ = A v₀ := rfl
      rw [← hv₀, hAv, ← ContinuousLinearMap.adjoint_inner_right]
      exact norm_inner_le_norm _ _
    have hT1 : ∀ k, 1 ≤ hotelT k := by
      intro k
      unfold hotelT
      split_ifs
      · exact le_rfl
      · exact one_le_pow₀ (by norm_num)
    have hT0 : ∀ k, 0 ≤ hotelT k := fun k => zero_le_one.trans (hT1 k)
    obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℂ, ∀ k, β k = (Real.sqrt (hotelT k / lam k) : ℂ) :=
      ⟨_, fun k => rfl⟩
    -- `⟨x₁, β_k e_k⟩ = t_k`
    have hxe : ∀ k, ⟪(x : H), β k • e k⟫_ℂ = (hotelT k : ℂ) := by
      intro k
      have h1 : ⟪(x : H), e k⟫_ℂ = (Real.sqrt (lam k * hotelT k) : ℂ) := by
        rw [← hb k, ← Submodule.coe_inner, ← inner_conj_symm, hx k, Complex.conj_ofReal]
      have h2 : Real.sqrt (hotelT k / lam k) * Real.sqrt (lam k * hotelT k) = hotelT k := by
        rw [← Real.sqrt_mul (div_nonneg (hT0 k) (hlam k).le)]
        have h3 : hotelT k / lam k * (lam k * hotelT k) = hotelT k * hotelT k := by
          rw [div_mul_eq_mul_div, div_eq_iff (hlam k).ne']
          ring
        rw [h3, Real.sqrt_mul_self (hT0 k)]
      rw [inner_smul_right, h1, hβ k, ← Complex.ofReal_mul, h2]
    -- `‖A^* (β_k e_k)‖² ≤ t_k`
    have hq : ∀ k, ‖ContinuousLinearMap.adjoint A (β k • e k)‖ ^ 2 ≤ hotelT k := by
      intro k
      have h1 := (hband' k _ ((F k).smul_mem (β k) (heF k))).2
      have h2 : ‖β k • e k‖ ^ 2 = hotelT k / lam k := by
        rw [norm_smul, he1 k, mul_one, hβ k, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (hT0 k) (hlam k).le)]
      rw [h2, mul_div_cancel₀ _ (hlam k).ne'] at h1
      exact h1
    obtain ⟨N, hN⟩ := exists_nat_gt (‖v₀‖ ^ 2)
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ k ∈ Finset.range N, hotelT k := ⟨_, rfl⟩
    have hsumq : ‖ContinuousLinearMap.adjoint A (∑ k ∈ Finset.range N, β k • e k)‖ ^ 2 ≤ S := by
      rw [HotelForm.norm_sq_adjoint_sum hFortho hFinv (Finset.range N) (fun k => β k • e k)
        (fun k => (F k).smul_mem _ (heF k)), hSdef]
      exact Finset.sum_le_sum fun k _ => hq k
    have hsumx : ⟪(x : H), ∑ k ∈ Finset.range N, β k • e k⟫_ℂ = (S : ℂ) := by
      rw [inner_sum, hSdef, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => hxe k
    have hNS : (N : ℝ) ≤ S := by
      have h1 : ∑ k ∈ Finset.range N, (1 : ℝ) ≤ ∑ k ∈ Finset.range N, hotelT k :=
        Finset.sum_le_sum fun k _ => hT1 k
      rw [← hSdef] at h1
      simpa using h1
    have hS0 : 0 < S := lt_of_lt_of_le (lt_of_le_of_lt (sq_nonneg _) hN) hNS
    have hb' := hbound (∑ k ∈ Finset.range N, β k • e k)
    rw [hsumx, Complex.norm_of_nonneg hS0.le] at hb'
    have h1 : S ^ 2 ≤ ‖v₀‖ ^ 2 * S := by
      calc S ^ 2 ≤ (‖v₀‖ * ‖ContinuousLinearMap.adjoint A
              (∑ k ∈ Finset.range N, β k • e k)‖) ^ 2 := pow_le_pow_left₀ hS0.le hb' 2
        _ = ‖v₀‖ ^ 2 * ‖ContinuousLinearMap.adjoint A
              (∑ k ∈ Finset.range N, β k • e k)‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖v₀‖ ^ 2 * S := mul_le_mul_of_nonneg_left hsumq (sq_nonneg _)
    have h2 : S ≤ ‖v₀‖ ^ 2 := by nlinarith
    linarith
  refine ⟨(x : H), V.symm, hnot, ?_⟩
  rw [hrange]
  exact le_antisymm hUM hMU

end ISP
