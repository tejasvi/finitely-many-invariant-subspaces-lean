import ISP.Spec

/-!
# Lean statement: the strong limit used in Step 3 of `thm:functor`

Paper: version 4, Section 9 "Finite lattices", proof of Theorem 9.8 (`thm:functor`), Step 3: for `Λ = Λ_m`, `Q` the
orthogonal projection onto `(ker Λ)^⊥` and `G_t = (Λ^*Λ + t^{-1})^{-1} Λ^*Λ` (`t > 0`), "`G_t → Q` strongly as `t → ∞`,
and `‖G_t ξ‖ ≤ t^{1/2} ‖Λ ξ‖`, because `‖(Λ^*Λ + t^{-1})^{-1} Λ^*‖ ≤ t^{1/2}`". The statement below is this fact for an
arbitrary bounded operator `Λ` between Hilbert spaces.

Encoding choices.
* `Λ^*` is `ContinuousLinearMap.adjoint Λ`, and the scalar `t^{-1}` as an operator is `algebraMap ℝ (E →L[ℂ] E) t⁻¹`.
* `(·)^{-1}` is `Ring.inverse`; the statement also asserts that `Λ^*Λ + t^{-1}` is invertible for `t > 0`, so that
  `strongLimG Λ t` is the paper's `G_t`.
* `Q` is `(ker Λ)ᗮ.starProjection`, and "strongly as `t → ∞`" is pointwise convergence along `Filter.atTop` on `ℝ`.
-/

namespace ISP

universe u

/-- `G_t = (Λ^*Λ + t^{-1})^{-1} Λ^*Λ`. -/
noncomputable def strongLimG {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (Λ : E →L[ℂ] F) (t : ℝ) : E →L[ℂ] E :=
  Ring.inverse (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹) *
    (ContinuousLinearMap.adjoint Λ ∘L Λ)

/-- **The strong limit of Step 3 of `thm:functor`**: for a bounded `Λ : E → F` between Hilbert spaces and `t > 0`,
`Λ^*Λ + t^{-1}` is invertible; `G_t = (Λ^*Λ + t^{-1})^{-1} Λ^*Λ` converges strongly, as `t → ∞`, to the orthogonal
projection onto `(ker Λ)^⊥`; and `‖G_t ξ‖ ≤ t^{1/2} ‖Λ ξ‖` for every `ξ`. -/
def stmt_strong_lim : Prop :=
  ∀ (E F : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (Λ : E →L[ℂ] F),
    (∀ t : ℝ, 0 < t → IsUnit (ContinuousLinearMap.adjoint Λ ∘L Λ + algebraMap ℝ (E →L[ℂ] E) t⁻¹)) ∧
    (∀ ξ : E, Filter.Tendsto (fun t : ℝ => strongLimG Λ t ξ) Filter.atTop
      (nhds ((LinearMap.ker (Λ : E →ₗ[ℂ] F))ᗮ.starProjection ξ))) ∧
    ∀ t : ℝ, 0 < t → ∀ ξ : E, ‖strongLimG Λ t ξ‖ ≤ Real.sqrt t * ‖Λ ξ‖

end ISP
