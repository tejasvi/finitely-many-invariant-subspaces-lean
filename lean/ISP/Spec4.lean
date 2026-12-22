import ISP.Spec3

/-!
# Lean statement: the pentagon construction (Theorem 6.7, general form; no proof)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem"
(version 1). In Theorem 6.7, `A` is the operator of the preprint built under (S), and `x₁`, `U` are
given by Lemma 6.3. As Remark 6.8(ii) notes, the construction uses only the properties of `A` listed
in Lemma 6.5 (and `0 ∈ σ(A)`, which is needed to apply Lemma 6.3; here it follows from
`x₁ ∉ ran A`). The statement below takes these
properties of `A`, and the conclusion of Lemma 6.3 for `x₁` and `U`, as hypotheses; it does not use
the operator of the preprint. The last sentence of Theorem 6.7 (the operators on the five intervals)
is not stated.

Encoding choices (in addition to `ISP/Spec.lean`, `ISP/Spec2.lean`, `ISP/Spec3.lean`).
* `K = H₀ ⊕ ℂ` is `WithLp 2 (H₀ × ℂ)` and `H = K ⊕ H₀` is `WithLp 2 (K × H₀)`.
* `M = [A, x₁] : K → H₀`, `M (a, s) = A a + s x₁`, is `Mop A x₁`; `J : H₀ → K`, `a ↦ (a, 0)`, is `Jop`.
* `U` is a unitary, `U : H₀ ≃ₗᵢ[ℂ] H₀`; `U(ran A) = ran A ∔ ℂ x₁ = ran M` is stated as
  `x₁ ∉ ran A` and `U(ran A) = ran M` (`ran M = ran A + ℂ x₁` by definition of `M`).
* `Ŵ = A⁻¹ U^* M` enters `T` through its inverse `V = Ŵ⁻¹ : H₀ → K`, which is the bounded operator
  with `M V = U A` (unique, as `M` is injective). The statement asserts that such a `V` exists and is
  a bounded invertible operator, and that for it `T = [[S₁, 2V − J U], [0, 2A]]` (`pentOp A x₁ U V`)
  has the stated lattice.
* `𝒜 = H₀ ⊕ 0 ⊕ 0` is `prodSub firstSummand ⊥`, `ℬ = H₀ ⊕ ℂ ⊕ 0` is `firstSummand`, and
  `𝒞 = {(k, U^* M k) : k ∈ K}` is the range of `graphMap (U^* M)`, `k ↦ (k, U^* M k)`.
* "`dim = ∞`" is `¬ FiniteDimensional`; `ℬ ⊖ 𝒜` is `ℬ ⊓ 𝒜ᗮ`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `M = [A, x₁] : H ⊕ ℂ → H`, `M (a, s) = A a + s x₁`. -/
noncomputable def Mop (A : H →L[ℂ] H) (x₁ : H) : WithLp 2 (H × ℂ) →L[ℂ] H :=
  (A ∘L ContinuousLinearMap.fst ℂ H ℂ +
      ContinuousLinearMap.toSpanSingleton ℂ x₁ ∘L ContinuousLinearMap.snd ℂ H ℂ) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).toContinuousLinearMap

/-- The inclusion `J : H → H ⊕ ℂ`, `a ↦ (a, 0)`. -/
noncomputable def Jop : H →L[ℂ] WithLp 2 (H × ℂ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ H ℂ

/-- `k ↦ (k, G k)`, from `E` to `E ⊕ F`; its range is the graph of `G`. -/
noncomputable def graphMap {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (G : E →L[ℂ] F) : E →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.id ℂ E).prod G

/-- The operator `T = [[S₁, 2V − J U], [0, 2A]]` on `(H ⊕ ℂ) ⊕ H` of Theorem 6.7, with `V = Ŵ⁻¹`. -/
noncomputable def pentOp (A : H →L[ℂ] H) (x₁ : H) (U : H ≃ₗᵢ[ℂ] H)
    (V : H →L[ℂ] WithLp 2 (H × ℂ)) :
    WithLp 2 (WithLp 2 (H × ℂ) × H) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  blockOp (S1op A x₁)
    ((2 : ℂ) • V - Jop ∘L (U.toContinuousLinearEquiv : H →L[ℂ] H)) ((2 : ℂ) • A)

end Defs

/-- **Theorem 6.7** (the pentagon), general form: let `A` be transitive on `H₀ ≅ ℓ²`, with `m_n → ∞`
such that `(A^{m_n} / ‖A^{m_n}‖)` has a nonzero WOT cluster point and
`sup_n ‖A^{m_n − 1}‖ / ‖A^{m_n}‖ < ∞` (the hypotheses of Lemma 6.5); let `x₁ ∉ ran A` and let `U` be a
unitary with `U(ran A) = ran M`, `M = [A, x₁]` (the conclusion of Lemma 6.3). Then `Ŵ = A⁻¹ U^* M` is
bounded and invertible with `M Ŵ⁻¹ = U A`, and for `T = [[S₁, 2Ŵ⁻¹ − J U], [0, 2A]]`,
`Lat T = {0, 𝒜, ℬ, 𝒞, H}` is a pentagon, with `𝒜 = H₀ ⊕ 0 ⊕ 0`, `ℬ = H₀ ⊕ ℂ ⊕ 0`,
`𝒞 = {(k, U^* M k) : k ∈ H₀ ⊕ ℂ}`, and `dim 𝒜 = ∞`, `dim(ℬ ⊖ 𝒜) = 1`, `dim ℬ^⊥ = ∞`,
`dim 𝒞 = dim 𝒞^⊥ = ∞`. -/
def stmt_thm_pentagon : Prop :=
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
    (∃ V : H ≃L[ℂ] WithLp 2 (H × ℂ),
      Mop A x₁ ∘L (V : H →L[ℂ] WithLp 2 (H × ℂ)) = (U.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A) ∧
    ∀ V : H →L[ℂ] WithLp 2 (H × ℂ),
      Mop A x₁ ∘L V = (U.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A →
      let 𝒜 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) := prodSub firstSummand ⊥
      let ℬ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) := firstSummand
      let 𝒞 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
        LinearMap.range (graphMap ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁) :
          WithLp 2 (H × ℂ) →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))
      IsPentagon (pentOp A x₁ U V) 𝒜 ℬ 𝒞 ∧
        ¬ FiniteDimensional ℂ 𝒜 ∧ Module.finrank ℂ ↥(ℬ ⊓ 𝒜ᗮ) = 1 ∧
        ¬ FiniteDimensional ℂ ℬᗮ ∧ ¬ FiniteDimensional ℂ 𝒞 ∧ ¬ FiniteDimensional ℂ 𝒞ᗮ

end ISP
