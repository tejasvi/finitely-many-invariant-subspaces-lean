import ISP.Spec9

/-!
# WOT cluster points of bounded sequences, and Corollary 3.2 in general form

* **WOT compactness of balls, sequential form.** Let `‖F_n‖ ≤ r` and let `𝒰` be an ultrafilter on `ℕ`.
  For all `v, w`, the scalars `⟪F_n v, w⟫` lie in the compact disc of radius `r ‖v‖ ‖w‖`, so they
  converge along `𝒰` to some `L(v, w)`. By uniqueness of limits, `L` is conjugate-linear in `v` and
  linear in `w`, with `|L(v, w)| ≤ r ‖v‖ ‖w‖`; by the Riesz representation (Lax–Milgram form),
  `L(v, w) = ⟪W v, w⟫` for an operator `W` with `‖W‖ ≤ r`. Then `F_n → W` along `𝒰` in the weak
  operator topology; taking `𝒰` finer than the cofinite filter, `W` is a WOT cluster point of `(F_n)`.
* **Corollary 3.2.** Let `F_n = A^{m_n} / ‖A^{m_n}‖`, so `‖F_n‖ = 1` and `Re ⟨F_n ξ, ζ⟩ ≥ 1/2`. A WOT
  cluster point exists by the above. For any WOT cluster point `W`, choose an ultrafilter along which
  `F_n → W`: the condition `Re ⟨F_n ξ, ζ⟩ ≥ 1/2` passes to the limit; `⟨y, A F_n x⟩ = ⟨A^* y, F_n x⟩`
  and `F_n A = A F_n` give `A W = W A`. If `A` is transitive, `ker W` and the closure of `ran W` are
  closed `A`-invariant subspaces, `W ξ ≠ 0`, hence `ker W = 0` and `ran W` is dense.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology Metric

universe u

namespace WotCluster

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Along an ultrafilter, a bounded sequence of operators converges in the weak operator topology to
an operator of norm at most the bound. -/
theorem exists_wot_lim (F : ℕ → H →L[ℂ] H) {r : ℝ} (hr0 : 0 ≤ r) (hF : ∀ n, ‖F n‖ ≤ r)
    (𝒰 : Ultrafilter ℕ) : ∃ W : H →L[ℂ] H, ‖W‖ ≤ r ∧
      Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM (F n) : H →WOT[ℂ] H)) (𝒰 : Filter ℕ)
        (𝓝 (ContinuousLinearMapWOT.ofCLM W)) := by
  have hbd : ∀ v w n, ‖⟪F n v, w⟫_ℂ‖ ≤ r * ‖v‖ * ‖w‖ := fun v w n => by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖F n v‖ ≤ r * ‖v‖ :=
      ((F n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hF n) (norm_nonneg v))
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
  have hex : ∀ v w : H, ∃ a : ℂ, Tendsto (fun n => ⟪F n v, w⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 a) := by
    intro v w
    have hle : ((𝒰.map fun n => ⟪F n v, w⟫_ℂ : Ultrafilter ℂ) : Filter ℂ) ≤
        𝓟 (closedBall (0 : ℂ) (r * ‖v‖ * ‖w‖)) := by
      rw [Ultrafilter.coe_map]
      exact tendsto_principal.2 (Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hbd v w n))
    obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (r * ‖v‖ * ‖w‖)).ultrafilter_le_nhds _ hle
    refine ⟨a, ?_⟩
    rw [Ultrafilter.coe_map] at ha
    exact ha
  choose L hL using hex
  have huniq : ∀ {g : ℕ → ℂ} {a b : ℂ}, Tendsto g (𝒰 : Filter ℕ) (𝓝 a) →
      Tendsto g (𝒰 : Filter ℕ) (𝓝 b) → a = b := fun ha hb => tendsto_nhds_unique ha hb
  have hLbd : ∀ v w, ‖L v w‖ ≤ r * ‖v‖ * ‖w‖ := fun v w => by
    have h1 := isClosed_closedBall.mem_of_tendsto (hL v w)
      (Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hbd v w n))
    exact mem_closedBall_zero_iff.1 h1
  have h1 : ∀ v₁ v₂ w, L (v₁ + v₂) w = L v₁ w + L v₂ w := fun v₁ v₂ w =>
    huniq (hL (v₁ + v₂) w) (by simpa [map_add, inner_add_left] using (hL v₁ w).add (hL v₂ w))
  have h2 : ∀ (c : ℂ) v w, L (c • v) w = (starRingEnd ℂ) c • L v w := fun c v w => by
    refine huniq (hL (c • v) w) ?_
    refine ((hL v w).const_mul ((starRingEnd ℂ) c)).congr fun n => ?_
    rw [map_smul, inner_smul_left]
  have h3 : ∀ v w₁ w₂, L v (w₁ + w₂) = L v w₁ + L v w₂ := fun v w₁ w₂ =>
    huniq (hL v (w₁ + w₂)) (by simpa [inner_add_right] using (hL v w₁).add (hL v w₂))
  have h4 : ∀ (c : ℂ) v w, L v (c • w) = (RingHom.id ℂ) c • L v w := fun c v w =>
    huniq (hL v (c • w)) (by simpa [inner_smul_right] using (hL v w).const_mul c)
  let B₀ : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) L h1 h2 h3 h4
  have hB₀ : ∀ v w, B₀ v w = L v w := fun v w => rfl
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ := B₀.mkContinuous₂ r (fun v w => by rw [hB₀]; exact hLbd v w)
  let W : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin B
  have hW : ∀ v w, ⟪W v, w⟫_ℂ = L v w := fun v w => by
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl
  refine ⟨W, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun v => ?_
    have hB : ‖B‖ ≤ r := LinearMap.mkContinuous₂_norm_le _ hr0 _
    calc ‖W v‖ = ‖B v‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map (B v)
      _ ≤ ‖B‖ * ‖v‖ := B.le_opNorm v
      _ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg v)
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    show ∀ x y, Tendsto (fun n => ⟪y, F n x⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪y, W x⟫_ℂ)
    intro x y
    have h5 := (Complex.continuous_conj.tendsto (L x y)).comp (hL x y)
    have e1 : (starRingEnd ℂ) (L x y) = ⟪y, W x⟫_ℂ := by
      rw [← hW x y, inner_conj_symm]
    rw [e1] at h5
    refine h5.congr fun n => ?_
    show (starRingEnd ℂ) ⟪F n x, y⟫_ℂ = ⟪y, F n x⟫_ℂ
    exact inner_conj_symm _ _

end WotCluster

open WotCluster

/-- Bounded sequences of operators have WOT cluster points, of norm at most the bound. -/
theorem wot_cluster : stmt_wot_cluster.{u} := by
  intro H _ _ _ F r hF
  have hr0 : 0 ≤ r := (norm_nonneg (F 0)).trans (hF 0)
  obtain ⟨W, hWr, hW⟩ := exists_wot_lim F hr0 hF (Ultrafilter.of (atTop : Filter ℕ))
  exact ⟨W, hWr, mapClusterPt_iff_ultrafilter.2 ⟨_, Ultrafilter.of_le _, hW⟩⟩

/-- **Corollary 3.2**, general form. -/
theorem cor_W_gen : stmt_cor_W_gen.{u} := by
  intro H _ _ _ A m ξ ζ hA
  have hF1 : ∀ n, ‖‖A ^ m n‖⁻¹ • A ^ m n‖ ≤ 1 := fun n =>
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hA n).1.ne'] :
      ‖‖A ^ m n‖⁻¹ • A ^ m n‖ = 1).le
  refine ⟨?_, fun W hW => ?_⟩
  · obtain ⟨W, -, hW⟩ := wot_cluster H (fun n => ‖A ^ m n‖⁻¹ • A ^ m n) 1 hF1
    exact ⟨W, hW⟩
  obtain ⟨𝒰, -, hT⟩ := mapClusterPt_iff_ultrafilter.1 hW
  have hconv : ∀ x y, Tendsto (fun n => ⟪y, (‖A ^ m n‖⁻¹ • A ^ m n) x⟫_ℂ) (𝒰 : Filter ℕ)
      (𝓝 ⟪y, W x⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hT
  -- the condition `Re ⟨W ξ, ζ⟩ ≥ 1/2`
  have ha : 1 / 2 ≤ RCLike.re ⟪ζ, W ξ⟫_ℂ := by
    have h1 : Tendsto (fun n => RCLike.re ⟪ζ, (‖A ^ m n‖⁻¹ • A ^ m n) ξ⟫_ℂ) (𝒰 : Filter ℕ)
        (𝓝 (RCLike.re ⟪ζ, W ξ⟫_ℂ)) :=
      (RCLike.continuous_re.tendsto _).comp (hconv ξ ζ)
    refine ge_of_tendsto h1 (Eventually.of_forall fun n => ?_)
    have hpos := (hA n).1
    have hge := (hA n).2
    have e : RCLike.re ⟪ζ, (‖A ^ m n‖⁻¹ • A ^ m n) ξ⟫_ℂ =
        ‖A ^ m n‖⁻¹ * RCLike.re ⟪ζ, (A ^ m n) ξ⟫_ℂ := by
      show RCLike.re ⟪ζ, ‖A ^ m n‖⁻¹ • (A ^ m n) ξ⟫_ℂ = _
      rw [inner_smul_right_eq_smul, RCLike.smul_re]
    rw [e]
    calc (1 : ℝ) / 2 = ‖A ^ m n‖⁻¹ * (‖A ^ m n‖ / 2) := by
          rw [← mul_div_assoc, inv_mul_cancel₀ hpos.ne']
      _ ≤ ‖A ^ m n‖⁻¹ * RCLike.re ⟪ζ, (A ^ m n) ξ⟫_ℂ :=
          mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hpos.le)
  -- commutation
  have hb : A * W = W * A := by
    ext x
    refine ext_inner_left ℂ fun y => ?_
    have hcomm : ∀ n, A ((‖A ^ m n‖⁻¹ • A ^ m n) x) = (‖A ^ m n‖⁻¹ • A ^ m n) (A x) := fun n => by
      have hk : A ((A ^ m n) x) = (A ^ m n) (A x) := by
        show (A * A ^ m n) x = (A ^ m n * A) x
        rw [(Commute.self_pow A (m n)).eq]
      show A (‖A ^ m n‖⁻¹ • (A ^ m n) x) = ‖A ^ m n‖⁻¹ • (A ^ m n) (A x)
      rw [ContinuousLinearMap.map_smul_of_tower, hk]
    have h1 : Tendsto (fun n => ⟪y, A ((‖A ^ m n‖⁻¹ • A ^ m n) x)⟫_ℂ) (𝒰 : Filter ℕ)
        (𝓝 ⟪y, A (W x)⟫_ℂ) := by
      have h2 := hconv x (ContinuousLinearMap.adjoint A y)
      simpa only [ContinuousLinearMap.adjoint_inner_left] using h2
    have h3 : Tendsto (fun n => ⟪y, A ((‖A ^ m n‖⁻¹ • A ^ m n) x)⟫_ℂ) (𝒰 : Filter ℕ)
        (𝓝 ⟪y, W (A x)⟫_ℂ) := by
      refine (hconv (A x) y).congr fun n => ?_
      show ⟪y, (‖A ^ m n‖⁻¹ • A ^ m n) (A x)⟫_ℂ = ⟪y, A ((‖A ^ m n‖⁻¹ • A ^ m n) x)⟫_ℂ
      rw [hcomm n]
    exact tendsto_nhds_unique h1 h3
  refine ⟨ha, hb, fun htr => ?_⟩
  have hWξ : W ξ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right, map_zero] at ha
    norm_num at ha
  have hAW : ∀ x, W (A x) = A (W x) := fun x =>
    (congrArg (fun T : H →L[ℂ] H => T x) hb).symm
  -- the kernel and the closure of the range are closed and invariant
  have hker : LinearMap.ker (W : H →ₗ[ℂ] H) ∈ Lat A := by
    refine ⟨W.isClosed_ker, fun x hx => ?_⟩
    rw [LinearMap.mem_ker] at hx ⊢
    change W (A x) = 0
    change W x = 0 at hx
    rw [hAW, hx, map_zero]
  have hrange : (LinearMap.range (W : H →ₗ[ℂ] H)).topologicalClosure ∈ Lat A := by
    refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
    have h1 : LinearMap.range (W : H →ₗ[ℂ] H) ≤
        (LinearMap.range (W : H →ₗ[ℂ] H)).topologicalClosure.comap (A : H →ₗ[ℂ] H) := by
      rintro _ ⟨x, rfl⟩
      apply Submodule.le_topologicalClosure
      exact ⟨A x, hAW x⟩
    have h2 := Submodule.topologicalClosure_minimal _ h1
      ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)
    exact fun v hv => h2 hv
  unfold IsTransitive at htr
  rw [htr] at hker hrange
  refine ⟨?_, ?_⟩
  · rcases hker with h | h
    · exact h
    · exfalso
      apply hWξ
      have hξ : ξ ∈ LinearMap.ker (W : H →ₗ[ℂ] H) := by
        rw [h]
        exact Submodule.mem_top
      exact LinearMap.mem_ker.1 hξ
  · rcases hrange with h | h
    · exfalso
      apply hWξ
      have hξ : W ξ ∈ (LinearMap.range (W : H →ₗ[ℂ] H)).topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨ξ, rfl⟩
      rw [h] at hξ
      exact (Submodule.mem_bot ℂ).1 hξ
    · exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

end ISP
