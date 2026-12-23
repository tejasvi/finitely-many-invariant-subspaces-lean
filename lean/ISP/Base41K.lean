import ISP.Spec6

/-!
# Extending isometries into an infinite-dimensional Hilbert space

* `exists_subspace`: an infinite-dimensional subspace contains subspaces of every finite dimension `k ≥ 1` through a
  given vector.
* `exists_extension`: let `J : E → E'` be an isometry of finite-dimensional spaces with `dim E < dim E'`, `ι : E → H` an
  isometry into an infinite-dimensional Hilbert space, and `e ∈ H`. There is an isometry `ι' : E' → H` with `ι' ∘ J = ι`
  and `e ∈ ran ι'`.
* `exists_embedding`: for a sequence of finite-dimensional spaces with isometries `J_n : E_n → E_{n+1}` and strictly
  increasing dimensions there are isometries `ι_n : E_n → ℓ²` with `ι_{n+1} ∘ J_n = ι_n`, and the union of their ranges
  is dense. The `n`-th vector of an orthonormal basis of `ℓ²` is put into the range of `ι_{n+1}`.
-/

namespace ISP.Base41

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exists_subspace {X : Submodule ℂ H} (hX : ¬ FiniteDimensional ℂ X) {p : H} (hp : p ∈ X) (k : ℕ) :
    ∃ U : Submodule ℂ H, U ≤ X ∧ FiniteDimensional ℂ U ∧ Module.finrank ℂ U = k + 1 ∧ p ∈ U := by
  have hstep : ∀ U : Submodule ℂ H, FiniteDimensional ℂ U → U ≤ X → ∃ x ∈ X, x ∉ U := fun U hU hUX => by
    by_contra hcon
    push Not at hcon
    exact hX (Submodule.finiteDimensional_of_le hcon)
  induction k with
  | zero =>
    by_cases hp0 : p = 0
    · obtain ⟨x, hx, hx0⟩ := hstep ⊥ inferInstance bot_le
      have hx' : x ≠ 0 := fun h => hx0 (h ▸ Submodule.zero_mem _)
      exact ⟨Submodule.span ℂ {x}, (Submodule.span_singleton_le_iff_mem _ _).2 hx, inferInstance,
        finrank_span_singleton hx', hp0 ▸ Submodule.zero_mem _⟩
    · exact ⟨Submodule.span ℂ {p}, (Submodule.span_singleton_le_iff_mem _ _).2 hp, inferInstance,
        finrank_span_singleton hp0, Submodule.mem_span_singleton_self p⟩
  | succ k ih =>
    obtain ⟨U, h1, h2, h3, h4⟩ := ih
    obtain ⟨x, hx, hxU⟩ := hstep U h2 h1
    have hx' : x ≠ 0 := fun h => hxU (h ▸ Submodule.zero_mem _)
    refine ⟨U ⊔ Submodule.span ℂ {x}, sup_le h1 ((Submodule.span_singleton_le_iff_mem _ _).2 hx), inferInstance, ?_,
      Submodule.mem_sup_left h4⟩
    have h5 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {x})
    have h6 : U ⊓ Submodule.span ℂ {x} = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy.2
      by_cases ha : a = 0
      · rw [ha, zero_smul]
      · exact absurd ((U.smul_mem_iff ha).1 hy.1) hxU
    rw [h6, finrank_bot, h3, finrank_span_singleton hx'] at h5
    omega

theorem exists_extension (hH : ¬ FiniteDimensional ℂ H) {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (J : E →ₗᵢ[ℂ] E') (ι : E →ₗᵢ[ℂ] H) (hd : Module.finrank ℂ E < Module.finrank ℂ E') (e : H) :
    ∃ ι' : E' →ₗᵢ[ℂ] H, (∀ x, ι' (J x) = ι x) ∧ ∃ y, ι' y = e := by
  set A : Submodule ℂ E' := LinearMap.range J.toLinearMap with hA
  set R : Submodule ℂ H := LinearMap.range ι.toLinearMap with hR
  have hAf : Module.finrank ℂ A = Module.finrank ℂ E := LinearMap.finrank_range_of_inj J.injective
  have hAo := A.finrank_add_finrank_orthogonal
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℂ Aᗮ = k + 1 := ⟨Module.finrank ℂ Aᗮ - 1, by omega⟩
  have hRo : ¬ FiniteDimensional ℂ Rᗮ := fun hf => by
    refine hH ?_
    have h1 : R ⊔ Rᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have h2 : FiniteDimensional ℂ (R ⊔ Rᗮ : Submodule ℂ H) := inferInstance
    rw [h1] at h2
    exact (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H).finiteDimensional
  -- `e = ι a + p` with `p ⊥ ran ι`
  obtain ⟨r, hr, p, hp, hrp⟩ := Submodule.exists_add_mem_mem_orthogonal (K := R) e
  obtain ⟨a, ha⟩ := hr
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ := exists_subspace hRo hp k
  let φ : Aᗮ ≃ₗᵢ[ℂ] U := (stdOrthonormalBasis ℂ Aᗮ).repr.trans
    ((stdOrthonormalBasis ℂ U).reindex (finCongr (hU3.trans hk.symm))).repr.symm
  -- the inverse of `J` on its range, after the orthogonal projection
  let ψ : A ≃ₗ[ℂ] E := (LinearEquiv.ofInjective J.toLinearMap J.injective).symm
  have hψ : ∀ x : A, J (ψ x) = x := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective J.toLinearMap J.injective).apply_symm_apply x)
  let f : E' →ₗ[ℂ] H := ι.toLinearMap ∘ₗ ψ.toLinearMap ∘ₗ (A.orthogonalProjectionOnto : E' →ₗ[ℂ] A) +
    U.subtype ∘ₗ φ.toLinearEquiv.toLinearMap ∘ₗ (Aᗮ.orthogonalProjectionOnto : E' →ₗ[ℂ] Aᗮ)
  have hf : ∀ x, f x = ι (ψ (A.orthogonalProjectionOnto x)) + (φ (Aᗮ.orthogonalProjectionOnto x) : H) := fun _ => rfl
  have hfn : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
    have h1 : inner ℂ (ι (ψ (A.orthogonalProjectionOnto x))) ((φ (Aᗮ.orthogonalProjectionOnto x) : U) : H) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (K := R) ⟨_, rfl⟩ (hU1 (φ (Aᗮ.orthogonalProjectionOnto x)).2)
    have h3 : ‖ι (ψ (A.orthogonalProjectionOnto x))‖ = ‖A.orthogonalProjectionOnto x‖ := by
      rw [ι.norm_map, ← J.norm_map, hψ]
      rfl
    have h4 : ‖((φ (Aᗮ.orthogonalProjectionOnto x) : U) : H)‖ = ‖Aᗮ.orthogonalProjectionOnto x‖ :=
      φ.norm_map (Aᗮ.orthogonalProjectionOnto x)
    have h2 : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hf, norm_add_sq (𝕜 := ℂ), h1, A.norm_sq_eq_add_norm_sq_projection x, h3, h4]
      simp
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  refine ⟨⟨f, hfn⟩, fun x => ?_, J a + φ.symm ⟨p, hU4⟩, ?_⟩
  · change f (J x) = ι x
    have hx : J x ∈ A := ⟨x, rfl⟩
    have h1 : A.orthogonalProjectionOnto (J x) = ⟨J x, hx⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨J x, hx⟩ : A)
    have h2 : Aᗮ.orthogonalProjectionOnto (J x) = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 (Submodule.le_orthogonal_orthogonal A hx)
    have h3 : ψ ⟨J x, hx⟩ = x := J.injective (hψ _)
    rw [hf, h1, h2, h3, map_zero, Submodule.coe_zero, add_zero]
  · change f (J a + φ.symm ⟨p, hU4⟩) = e
    have hx : J a ∈ A := ⟨a, rfl⟩
    set w : Aᗮ := φ.symm ⟨p, hU4⟩ with hw
    have h1 : A.orthogonalProjectionOnto (J a) = ⟨J a, hx⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨J a, hx⟩ : A)
    have h2 : Aᗮ.orthogonalProjectionOnto (J a) = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 (Submodule.le_orthogonal_orthogonal A hx)
    have h3 : ψ ⟨J a, hx⟩ = a := J.injective (hψ _)
    have h4 : A.orthogonalProjectionOnto (w : E') = 0 := (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 w.2
    have h5 : Aᗮ.orthogonalProjectionOnto (w : E') = w := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
    have ha' : ι a = r := ha
    have h6 : A.orthogonalProjectionOnto (J a + w) = ⟨J a, hx⟩ := by rw [map_add, h1, h4, add_zero]
    have h7 : Aᗮ.orthogonalProjectionOnto (J a + w) = w := by rw [map_add, h2, h5, zero_add]
    rw [hf, h6, h7, h3, hw, LinearIsometryEquiv.apply_symm_apply, ha', hrp]

theorem not_finiteDimensional_ell2 : ¬ FiniteDimensional ℂ ell2 := fun h => by
  have h1 := (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent
  have h2 := h1.finite
  exact not_finite ℕ

theorem exists_embedding (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    [∀ n, FiniteDimensional ℂ (E n)] (J : ∀ n, E n →ₗᵢ[ℂ] E (n + 1))
    (hd : ∀ n, Module.finrank ℂ (E n) < Module.finrank ℂ (E (n + 1))) (h0 : 0 < Module.finrank ℂ (E 0)) :
    ∃ ι : ∀ n, E n →ₗᵢ[ℂ] ell2, (∀ n x, ι (n + 1) (J n x) = ι n x) ∧
      ∀ (x : ell2) (ε : ℝ), 0 < ε → ∃ n, ∀ m ≥ n, ∃ y, ‖ι m y - x‖ < ε := by
  have hH := not_finiteDimensional_ell2
  let b : HilbertBasis ℕ ℂ ell2 := default
  let Z := EuclideanSpace ℂ (Fin 0)
  have hZ : ∀ x : Z, x = 0 := fun x => Subsingleton.elim _ _
  let z : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F], Z →ₗᵢ[ℂ] F := fun F _ _ =>
    ⟨0, fun x => by rw [hZ x, map_zero, norm_zero, norm_zero]⟩
  obtain ⟨ι₀, -, -⟩ := exists_extension hH (z (E 0)) (z ell2) (by simpa [Z] using h0) 0
  choose nx h1 h2 using fun (n : ℕ) (ι : E n →ₗᵢ[ℂ] ell2) => exists_extension hH (J n) ι (hd n) (b n)
  let ι : ∀ n, E n →ₗᵢ[ℂ] ell2 := fun n => Nat.rec (motive := fun n => E n →ₗᵢ[ℂ] ell2) ι₀ (fun n ι => nx n ι) n
  have hJ : ∀ n x, ι (n + 1) (J n x) = ι n x := fun n x => h1 n (ι n) x
  have hb : ∀ n, ∃ y, ι (n + 1) y = b n := fun n => h2 n (ι n)
  have hmono : ∀ n m, n ≤ m → ∀ y, ∃ y', ι m y' = ι n y := fun n m hnm y => by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨y, rfl⟩
    | succ m _ ih =>
      obtain ⟨y', hy'⟩ := ih
      exact ⟨J m y', (hJ m y').trans hy'⟩
  refine ⟨ι, hJ, fun x ε hε => ?_⟩
  have h3 : x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
    rw [b.dense_span]
    exact Submodule.mem_top
  obtain ⟨u, hu, hux⟩ := Metric.mem_closure_iff.1 h3 ε hε
  have h4 : ∃ n, ∃ y, ι n y = u := by
    have hu' : u ∈ Submodule.span ℂ (Set.range b) := hu
    clear hux hu
    induction hu' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact ⟨n + 1, hb n⟩
    | zero => exact ⟨0, 0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, rfl⟩ := hx
      obtain ⟨n', a', rfl⟩ := hy
      obtain ⟨c, hc⟩ := hmono n (max n n') (le_max_left _ _) a
      obtain ⟨c', hc'⟩ := hmono n' (max n n') (le_max_right _ _) a'
      exact ⟨max n n', c + c', by rw [map_add, hc, hc']⟩
    | smul s x _ hx =>
      obtain ⟨n, a, rfl⟩ := hx
      exact ⟨n, s • a, map_smul _ _ _⟩
  obtain ⟨n, y, rfl⟩ := h4
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨y', hy'⟩ := hmono n m hm y
  refine ⟨y', ?_⟩
  rw [hy', ← dist_eq_norm, dist_comm]
  exact hux

end ISP.Base41
