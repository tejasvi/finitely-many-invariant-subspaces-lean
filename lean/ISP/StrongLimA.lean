import ISP.SpecStrongLim

/-!
# The strong limit of Step 3 of `thm:functor`

Let `A = Λ^*Λ`, `s > 0`, `B = A + s` and (for `t = s^{-1}`) `G = B^{-1} A`. Everything follows from
`⟨B x, x⟩_ℝ = ‖Λ x‖² + s ‖x‖²` (real parts of inner products):

* `B` is invertible: `s ‖x‖ ≤ ‖B x‖` (injective, closed range) and `B x ⊥ v` for all `x` forces `v = 0` (dense range).
* `‖G ξ‖ ≤ ‖ξ‖`: with `y = B^{-1} ξ`, `G ξ = ξ - s y = A y` and `‖A y‖ ≤ ‖A y + s y‖` (as `⟨A y, y⟩_ℝ ≥ 0`).
* `‖G ξ‖ ≤ t^{1/2} ‖Λ ξ‖`: with `x = G ξ`, `‖Λ x‖² + s ‖x‖² = ⟨B x, x⟩_ℝ = ⟨Λ ξ, Λ x⟩_ℝ ≤ ‖Λ ξ‖ ‖Λ x‖`, so
  `s ‖x‖² ≤ ‖Λ ξ‖²`.
* `G (A η) - A η = -s G η`, of norm `≤ s ‖η‖`; `G = 0` on `ker Λ`; and `(ker Λ)^⊥ ⊆` the closure of `ran A` (if
  `u ⊥ ran A` then `‖Λ u‖² = ⟨A u, u⟩_ℝ = 0`). An `ε/3` argument gives `G ξ → P_{(ker Λ)^⊥} ξ` as `s → 0`.
-/

namespace ISP
namespace StrongLim

open scoped InnerProductSpace
open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (Λ : E →L[ℂ] F)

omit [CompleteSpace E] [CompleteSpace F] in
theorem re_inner_rsmul_left (s : ℝ) (x y : E) : RCLike.re ⟪s • x, y⟫_ℂ = s * RCLike.re ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]

omit [CompleteSpace E] [CompleteSpace F] in
theorem re_inner_rsmul_right (s : ℝ) (x y : E) : RCLike.re ⟪x, s • y⟫_ℂ = s * RCLike.re ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, RCLike.re_ofReal_mul]

theorem inner_A (x y : E) : ⟪(ContinuousLinearMap.adjoint Λ ∘L Λ) x, y⟫_ℂ = ⟪Λ x, Λ y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left Λ y (Λ x)

theorem B_apply (s : ℝ) (x : E) :
    (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) s) x =
      (ContinuousLinearMap.adjoint Λ ∘L Λ) x + s • x := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

theorem inner_B_self (s : ℝ) (x : E) :
    RCLike.re ⟪(ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) s) x, x⟫_ℂ =
      ‖Λ x‖ ^ 2 + s * ‖x‖ ^ 2 := by
  rw [B_apply, inner_add_left, map_add, inner_A, inner_self_eq_norm_sq, re_inner_rsmul_left,
    inner_self_eq_norm_sq]

theorem B_lower (s : ℝ) (x : E) :
    ‖Λ x‖ ^ 2 + s * ‖x‖ ^ 2 ≤ ‖(ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) s) x‖ * ‖x‖ := by
  rw [← inner_B_self]
  exact re_inner_le_norm _ _

/-- `Λ^*Λ + s` is invertible for `s > 0`. -/
theorem B_isUnit {s : ℝ} (hs : 0 < s) :
    IsUnit (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) s) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  set B := ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) s with hB
  have hbound : ∀ x, s * ‖x‖ ≤ ‖B x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have h := B_lower Λ s x
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h2 : s * ‖x‖ * ‖x‖ ≤ ‖B x‖ * ‖x‖ := by nlinarith [sq_nonneg ‖Λ x‖]
    exact le_of_mul_le_mul_right h2 hx0
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun x hx => ?_
    have h1 := hbound x
    rw [hx, norm_zero] at h1
    have h2 : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x]
    exact norm_le_zero_iff.mp h2
  have hclosed : IsClosed (Set.range B) := by
    have hanti : AntilipschitzWith ⟨s⁻¹, (inv_pos.mpr hs).le⟩ B := B.antilipschitz_of_bound fun x => by
      show ‖x‖ ≤ s⁻¹ * ‖B x‖
      rw [show s⁻¹ * ‖B x‖ = ‖B x‖ / s by ring, le_div_iff₀ hs]
      linarith [hbound x]
    exact hanti.isClosed_range B.uniformContinuous
  have hdense : ∀ v, (∀ x, ⟪B x, v⟫_ℂ = 0) → v = 0 := by
    intro v hv
    have h1 : RCLike.re ⟪B v, v⟫_ℂ = 0 := by
      rw [hv v, map_zero]
    rw [hB, inner_B_self] at h1
    have h2 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Λ v‖, sq_nonneg ‖v‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have hrange : LinearMap.range (B : E →ₗ[ℂ] E) = ⊤ := by
    have hcl : IsClosed ((LinearMap.range (B : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) := by
      rw [LinearMap.coe_range]
      exact hclosed
    have : CompleteSpace ↥(LinearMap.range (B : E →ₗ[ℂ] E)) := hcl.completeSpace_coe
    have horth : (LinearMap.range (B : E →ₗ[ℂ] E))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      exact hdense v fun x => Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ x) hv
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (B : E →ₗ[ℂ] E)), horth,
      Submodule.bot_orthogonal_eq_top]
  refine ⟨hinj, fun y => ?_⟩
  have hy : y ∈ LinearMap.range (B : E →ₗ[ℂ] E) := by
    rw [hrange]
    exact Submodule.mem_top
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

section G

variable {t : ℝ}

theorem B_inv_left (ht : 0 < t) (y : E) :
    (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹)
      (Ring.inverse (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹) y) = y := by
  have h := Ring.mul_inverse_cancel _ (B_isUnit Λ (inv_pos.mpr ht))
  exact congrArg (fun f : E →L[ℂ] E => f y) h

theorem B_inv_right (ht : 0 < t) (y : E) :
    Ring.inverse (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹)
      ((ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹) y) = y := by
  have h := Ring.inverse_mul_cancel _ (B_isUnit Λ (inv_pos.mpr ht))
  exact congrArg (fun f : E →L[ℂ] E => f y) h

theorem G_apply (ξ : E) :
    strongLimG Λ t ξ = Ring.inverse (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹)
      ((ContinuousLinearMap.adjoint Λ ∘L Λ) ξ) := rfl

/-- `G ξ = ξ - s B^{-1} ξ`. -/
theorem G_eq (ht : 0 < t) (ξ : E) :
    strongLimG Λ t ξ = ξ - t⁻¹ • Ring.inverse (ContinuousLinearMap.adjoint Λ ∘L Λ +
      algebraMap ℝ (E →L[ℂ] E) t⁻¹) ξ := by
  rw [G_apply]
  have e : (ContinuousLinearMap.adjoint Λ ∘L Λ) ξ =
      (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹) ξ - t⁻¹ • ξ := by
    rw [B_apply]
    abel
  rw [e, map_sub, ContinuousLinearMap.map_smul_of_tower, B_inv_right Λ ht]

/-- `‖G ξ‖ ≤ ‖ξ‖`. -/
theorem G_norm_le (ht : 0 < t) (ξ : E) : ‖strongLimG Λ t ξ‖ ≤ ‖ξ‖ := by
  set y := Ring.inverse (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹) ξ with hy
  have hBy : (ContinuousLinearMap.adjoint Λ ∘L Λ) y + t⁻¹ • y = ξ := by
    rw [← B_apply, hy, B_inv_left Λ ht]
  have hG : strongLimG Λ t ξ = (ContinuousLinearMap.adjoint Λ ∘L Λ) y := by
    rw [G_eq Λ ht, ← hy, ← hBy]
    abel
  rw [hG, ← hBy]
  have h1 := norm_add_sq (𝕜 := ℂ) ((ContinuousLinearMap.adjoint Λ ∘L Λ) y) (t⁻¹ • y)
  have h2 : 0 ≤ RCLike.re ⟪(ContinuousLinearMap.adjoint Λ ∘L Λ) y, t⁻¹ • y⟫_ℂ := by
    rw [re_inner_rsmul_right, inner_A, inner_self_eq_norm_sq]
    exact mul_nonneg (inv_pos.mpr ht).le (sq_nonneg _)
  have h3 : ‖(ContinuousLinearMap.adjoint Λ ∘L Λ) y‖ ^ 2 ≤
      ‖(ContinuousLinearMap.adjoint Λ ∘L Λ) y + t⁻¹ • y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖t⁻¹ • y‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

/-- `‖G ξ‖ ≤ t^{1/2} ‖Λ ξ‖`. -/
theorem G_bound (ht : 0 < t) (ξ : E) : ‖strongLimG Λ t ξ‖ ≤ Real.sqrt t * ‖Λ ξ‖ := by
  set x := strongLimG Λ t ξ with hx
  have hBx : (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹) x =
      (ContinuousLinearMap.adjoint Λ ∘L Λ) ξ := by
    rw [hx, G_apply, B_inv_left Λ ht]
  have h1 := inner_B_self Λ t⁻¹ x
  rw [hBx, inner_A] at h1
  have h2 : RCLike.re ⟪Λ ξ, Λ x⟫_ℂ ≤ ‖Λ ξ‖ * ‖Λ x‖ := re_inner_le_norm _ _
  have h3 : t⁻¹ * ‖x‖ ^ 2 ≤ ‖Λ ξ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖Λ ξ‖ - ‖Λ x‖), norm_nonneg (Λ x), norm_nonneg (Λ ξ)]
  have h4 : ‖x‖ ^ 2 ≤ t * ‖Λ ξ‖ ^ 2 := by
    have h5 : ‖x‖ ^ 2 = t * (t⁻¹ * ‖x‖ ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [h5]
    exact mul_le_mul_of_nonneg_left h3 ht.le
  have h6 : (Real.sqrt t * ‖Λ ξ‖) ^ 2 = t * ‖Λ ξ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le]
  rw [← h6] at h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    two_ne_zero).mp h4

/-- `G (A η) - A η = -s G η`. -/
theorem G_A (ht : 0 < t) (η : E) :
    strongLimG Λ t ((ContinuousLinearMap.adjoint Λ ∘L Λ) η) - (ContinuousLinearMap.adjoint Λ ∘L Λ) η =
      -(t⁻¹ • strongLimG Λ t η) := by
  rw [G_eq Λ ht ((ContinuousLinearMap.adjoint Λ ∘L Λ) η), G_apply Λ (t := t) η]
  abel

/-- `G = 0` on `ker Λ`. -/
theorem G_ker {ξ : E} (hξ : Λ ξ = 0) : strongLimG Λ t ξ = 0 := by
  rw [G_apply]
  show Ring.inverse (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹)
    (ContinuousLinearMap.adjoint Λ (Λ ξ)) = 0
  rw [hξ, map_zero, map_zero]

end G

/-- `(ker Λ)^⊥` lies in the closure of `ran Λ^*Λ`. -/
theorem ker_orth_le_closure :
    (LinearMap.ker (Λ : E →ₗ[ℂ] F))ᗮ ≤
      (LinearMap.range ((ContinuousLinearMap.adjoint Λ ∘L Λ : E →L[ℂ] E) : E →ₗ[ℂ] E)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply Submodule.orthogonal_le
  intro u hu
  have h1 : ⟪(ContinuousLinearMap.adjoint Λ ∘L Λ) u, u⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u) hu
  have h2 : RCLike.re ⟪(ContinuousLinearMap.adjoint Λ ∘L Λ) u, u⟫_ℂ = 0 := by
    rw [h1, map_zero]
  rw [inner_A, inner_self_eq_norm_sq] at h2
  have h3 : ‖Λ u‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
  exact norm_eq_zero.mp h3

/-- **`G_t → P_{(ker Λ)^⊥}` strongly as `t → ∞`.** -/
theorem tendsto_G (ξ : E) :
    Tendsto (fun t : ℝ => strongLimG Λ t ξ) atTop
      (𝓝 ((LinearMap.ker (Λ : E →ₗ[ℂ] F))ᗮ.starProjection ξ)) := by
  have : CompleteSpace ↥(LinearMap.ker (Λ : E →ₗ[ℂ] F)) :=
    (ContinuousLinearMap.isClosed_ker Λ).completeSpace_coe
  set v := (LinearMap.ker (Λ : E →ₗ[ℂ] F))ᗮ.starProjection ξ with hv
  have hvmem : v ∈ (LinearMap.ker (Λ : E →ₗ[ℂ] F))ᗮ := Submodule.starProjection_apply_mem _ ξ
  have hξv : Λ (ξ - v) = 0 := by
    have h1 := (LinearMap.ker (Λ : E →ₗ[ℂ] F))ᗮ.sub_starProjection_mem_orthogonal ξ
    rw [Submodule.orthogonal_orthogonal] at h1
    exact h1
  have hGv : ∀ t : ℝ, 0 < t → strongLimG Λ t ξ = strongLimG Λ t v := by
    intro t ht
    have h1 := G_ker Λ (t := t) hξv
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  have hcl : v ∈ closure (Set.range ((ContinuousLinearMap.adjoint Λ ∘L Λ : E →L[ℂ] E))) := by
    have h1 := ker_orth_le_closure Λ hvmem
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at h1
    exact h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨η, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 3) (by positivity)
  refine ⟨max 1 (3 * (‖η‖ + 1) / ε), fun t htN => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) htN
  have ht : 0 < t := by linarith
  have htN' : 3 * (‖η‖ + 1) / ε ≤ t := le_trans (le_max_right _ _) htN
  have hs : t⁻¹ * ‖η‖ < ε / 3 := by
    have h1 : 3 * (‖η‖ + 1) ≤ t * ε := by
      rwa [div_le_iff₀ hε] at htN'
    rw [inv_mul_eq_div, div_lt_div_iff₀ ht (by norm_num : (0 : ℝ) < 3)]
    nlinarith [norm_nonneg η]
  rw [hGv t ht, dist_eq_norm]
  have hsplit : strongLimG Λ t v - v = strongLimG Λ t (v - (ContinuousLinearMap.adjoint Λ ∘L Λ) η) +
      (strongLimG Λ t ((ContinuousLinearMap.adjoint Λ ∘L Λ) η) - (ContinuousLinearMap.adjoint Λ ∘L Λ) η) +
      ((ContinuousLinearMap.adjoint Λ ∘L Λ) η - v) := by
    rw [map_sub]
    abel
  rw [hsplit, G_A Λ ht η]
  have hd : ‖v - (ContinuousLinearMap.adjoint Λ ∘L Λ) η‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact hdist
  have hd' : ‖(ContinuousLinearMap.adjoint Λ ∘L Λ) η - v‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact hd
  have hG1 := G_norm_le Λ ht (v - (ContinuousLinearMap.adjoint Λ ∘L Λ) η)
  have hG2 : ‖-(t⁻¹ • strongLimG Λ t η)‖ ≤ t⁻¹ * ‖η‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
    exact mul_le_mul_of_nonneg_left (G_norm_le Λ ht η) (inv_pos.mpr ht).le
  calc ‖strongLimG Λ t (v - (ContinuousLinearMap.adjoint Λ ∘L Λ) η) + -(t⁻¹ • strongLimG Λ t η) +
        ((ContinuousLinearMap.adjoint Λ ∘L Λ) η - v)‖
      ≤ ‖strongLimG Λ t (v - (ContinuousLinearMap.adjoint Λ ∘L Λ) η) + -(t⁻¹ • strongLimG Λ t η)‖ +
        ‖(ContinuousLinearMap.adjoint Λ ∘L Λ) η - v‖ := norm_add_le _ _
    _ ≤ ‖strongLimG Λ t (v - (ContinuousLinearMap.adjoint Λ ∘L Λ) η)‖ + ‖-(t⁻¹ • strongLimG Λ t η)‖ +
        ‖(ContinuousLinearMap.adjoint Λ ∘L Λ) η - v‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

end StrongLim

/-- **The strong limit of Step 3 of `thm:functor`.** -/
theorem strong_lim : stmt_strong_lim := by
  intro E F _ _ _ _ _ _ Λ
  exact ⟨fun t ht => StrongLim.B_isUnit Λ (inv_pos.mpr ht), fun ξ => StrongLim.tendsto_G Λ ξ,
    fun t ht ξ => StrongLim.G_bound Λ ht ξ⟩

end ISP
