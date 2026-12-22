import ISP.Spec4

/-!
# Lean statement: the last sentence of Theorem 6.7, general form (no proof)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1, Theorem 6.7
(l.854–873; the same in version 2). Its last sentence says that the restrictions and compressions of `T` to the five
intervals of the pentagon are similar to `A` (on `𝒜`), `0` (on `ℬ ⊖ 𝒜`), `2A` (on `ℬ^⊥`), `2A` (on `𝒞`) and `A`
(on `𝒞^⊥`). As in `stmt_thm_pentagon` (`ISP/Spec4.lean`), the statement is in the general form of Remark 6.8(ii):
the properties of `A` used by the proof of Theorem 6.7 and the conclusion of Lemma 6.3 for `x₁`, `U` are hypotheses,
and `V` is the operator `Ŵ⁻¹` (`M V = U A`).

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec4.lean`).
* `X` is similar to `Y` (`IsSimilar X Y`): `S X = Y S` for an invertible bounded operator `S` (a continuous linear
  equivalence).
* The restriction of `T` to the invariant subspaces `𝒜` and `𝒞` is the compression to them (`ISP/Spec.lean`); the
  orthogonal projections onto the five subspaces are quantified as instance arguments, as in `stmt_lem_gaps_b`.
* "Similar to `0`" on the one-dimensional `ℬ ⊖ 𝒜` is stated as: the compression is `0`.
-/

namespace ISP

universe u

/-- `X` is similar to `Y`: `S X = Y S` for a continuous linear equivalence `S`. -/
def IsSimilar {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (X : E →L[ℂ] E) (Y : F →L[ℂ] F) : Prop :=
  ∃ S : E ≃L[ℂ] F, (S : E →L[ℂ] F) ∘L X = Y ∘L (S : E →L[ℂ] F)

/-- **Theorem 6.7**, last sentence, general form: in the setting of `stmt_thm_pentagon`, for `V` with `M V = U A`,
the compressions of `T = pentOp A x₁ U V` to `𝒜`, `ℬ ⊖ 𝒜`, `ℬ^⊥`, `𝒞` and `𝒞^⊥` are similar to `A`, `0`, `2A`,
`2A` and `A`. -/
def stmt_thm_pentagon_last : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H) (m : ℕ → ℕ) (x₁ : H) (U : H ≃ₗᵢ[ℂ] H),
    ¬ FiniteDimensional ℂ H → IsTransitive A → Filter.Tendsto m Filter.atTop Filter.atTop →
    (∃ W : H →L[ℂ] H, W ≠ 0 ∧
      MapClusterPt (ContinuousLinearMapWOT.ofCLM W : H →WOT[ℂ] H) Filter.atTop
        (fun n => (ContinuousLinearMapWOT.ofCLM (‖A ^ m n‖⁻¹ • A ^ m n) : H →WOT[ℂ] H))) →
    BddAbove (Set.range fun n => ‖A ^ (m n - 1)‖ / ‖A ^ m n‖) →
    x₁ ∉ LinearMap.range (A : H →ₗ[ℂ] H) →
    (LinearMap.range (A : H →ₗ[ℂ] H)).map (U.toLinearEquiv : H →ₗ[ℂ] H) =
      LinearMap.range (Mop A x₁ : WithLp 2 (H × ℂ) →ₗ[ℂ] H) →
    ∀ V : H →L[ℂ] WithLp 2 (H × ℂ),
      Mop A x₁ ∘L V = (U.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A →
      let 𝒜 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) := prodSub firstSummand ⊥
      let ℬ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) := firstSummand
      let 𝒞 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
        LinearMap.range (graphMap ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁) :
          WithLp 2 (H × ℂ) →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))
      ∀ [𝒜.HasOrthogonalProjection] [(ℬ ⊓ 𝒜ᗮ).HasOrthogonalProjection] [ℬᗮ.HasOrthogonalProjection]
        [𝒞.HasOrthogonalProjection] [𝒞ᗮ.HasOrthogonalProjection],
        IsSimilar (compression (pentOp A x₁ U V) 𝒜) A ∧
        compression (pentOp A x₁ U V) (ℬ ⊓ 𝒜ᗮ) = 0 ∧
        IsSimilar (compression (pentOp A x₁ U V) ℬᗮ) ((2 : ℂ) • A) ∧
        IsSimilar (compression (pentOp A x₁ U V) 𝒞) ((2 : ℂ) • A) ∧
        IsSimilar (compression (pentOp A x₁ U V) 𝒞ᗮ) A

end ISP
