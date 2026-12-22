import ISP.Spec10
import ISP.Spec11

/-!
# Lean statements: Proposition 5.1 (last sentence), Lemma 6.5 (its example) and Theorem 6.7 for the operators of
# the construction of [10] (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1 (the same in
version 2): the last sentence of Proposition 5.1 (l.517–518), the parenthetical example in Lemma 6.5 (l.814–822) and
Theorem 6.7 (l.854–873), for the operator `A` of data satisfying the facts (P1)–(P4) and condition (S)
(`IsA5Construction`, `ISP/Spec10.lean`), when `A` is transitive ([10, Theorem 1.1]). Their general forms are
`stmt_prop_V`, `stmt_lem_disjoint` (`ISP/Spec3.lean`), `stmt_thm_pentagon` (`ISP/Spec4.lean`) and
`stmt_thm_pentagon_last` (`ISP/Spec11.lean`).

Encoding choices: as in these files. In Proposition 5.1, the gaps of `a`, `b`, `c` are `ℂ_a`, `(ℂ_a ⊕ ℂ_b) ⊖ ℂ_a` and
`(ℂ_a ⊕ H_c) ⊖ ℂ_a`.
-/

namespace ISP

open scoped InnerProductSpace

/-- **Proposition 5.1**, last sentence, for the operator `A` of the construction (transitive): there is
`y ∉ ran A^*` (Lemma 3.4), and for every such `y` the operator `T(w, s, z) = (s + ⟨z, y⟩, 0, A z)` on
`ℂ_a ⊕ ℂ_b ⊕ ℓ²` realizes `V = {a < b, a < c}`, with gap dimensions `1, 1, ∞` for `a, b, c`. -/
def stmt_prop_V_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → IsTransitive c.A →
    (∃ y : ell2, y ∉ LinearMap.range (ContinuousLinearMap.adjoint c.A : ell2 →ₗ[ℂ] ell2)) ∧
    ∀ y : ell2, y ∉ LinearMap.range (ContinuousLinearMap.adjoint c.A : ell2 →ₗ[ℂ] ell2) →
      IsOneTwoSq (opV 0 1 y c.A) firstSummand (prodSub ⊤ firstSummand) (prodSub ⊤ (prodSub ⊥ ⊤)) ∧
      Module.finrank ℂ (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2)))) = 1 ∧
      Module.finrank ℂ ↥((prodSub ⊤ firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2)))) ⊓
        (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2))))ᗮ) = 1 ∧
      ¬ FiniteDimensional ℂ ↥((prodSub ⊤ (prodSub ⊥ ⊤) : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2)))) ⊓
        (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2))))ᗮ)

/-- **Lemma 6.5** for the operator `A` of the construction (transitive), its parenthetical example: for
`x₁ ∉ ran A` and `|κ| > 1`, `Lat S₁ = {0, H₀ ⊕ 0, K}` and `Lat (S₁ ⊕ κA) = {L₁ ⊕ L₂ : L₁ ∈ Lat S₁, L₂ ∈ {0, H₀}}`. -/
def stmt_lem_disjoint_construction : Prop :=
  ∀ (c : A5Data) (x₁ : ell2) (κ : ℂ), IsA5Construction c → IsTransitive c.A →
    x₁ ∉ LinearMap.range (c.A : ell2 →ₗ[ℂ] ell2) → 1 < ‖κ‖ →
    Lat (S1op c.A x₁) = {⊥, firstSummand, ⊤} ∧
    Lat (blockOp (S1op c.A x₁) 0 (κ • c.A)) =
      {L | ∃ L₁ ∈ Lat (S1op c.A x₁), ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ ell2)), L = prodSub L₁ L₂}

/-- **Theorem 6.7** for the operator `A` of the construction (transitive), including its last sentence: for `x₁` and
`U` as in Lemma 6.3, `Ŵ = A⁻¹ U^* M` is bounded and invertible with `M Ŵ⁻¹ = U A` (some `V : ℓ² ≃ K` with
`M V = U A`), and for `V` with `M V = U A`, `T = pentOp A x₁ U V` has `Lat T = {0, 𝒜, ℬ, 𝒞, ℓ²}`, a pentagon, with the
gap dimensions of Theorem 6.7, and its compressions to `𝒜`, `ℬ ⊖ 𝒜`, `ℬ^⊥`, `𝒞`, `𝒞^⊥` are similar to `A`, `0`,
`2A`, `2A`, `A`. -/
def stmt_thm_pentagon_construction : Prop :=
  ∀ (c : A5Data) (x₁ : ell2) (U : ell2 ≃ₗᵢ[ℂ] ell2), IsA5Construction c → IsTransitive c.A →
    x₁ ∉ LinearMap.range (c.A : ell2 →ₗ[ℂ] ell2) →
    (LinearMap.range (c.A : ell2 →ₗ[ℂ] ell2)).map (U.toLinearEquiv : ell2 →ₗ[ℂ] ell2) =
      LinearMap.range (Mop c.A x₁ : WithLp 2 (ell2 × ℂ) →ₗ[ℂ] ell2) →
    (∃ V : ell2 ≃L[ℂ] WithLp 2 (ell2 × ℂ),
      Mop c.A x₁ ∘L (V : ell2 →L[ℂ] WithLp 2 (ell2 × ℂ)) = (U.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L c.A) ∧
    ∀ V : ell2 →L[ℂ] WithLp 2 (ell2 × ℂ),
      Mop c.A x₁ ∘L V = (U.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L c.A →
      let 𝒜 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := prodSub firstSummand ⊥
      let ℬ : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := firstSummand
      let 𝒞 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) :=
        LinearMap.range (graphMap ((U.symm.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L Mop c.A x₁) :
          WithLp 2 (ell2 × ℂ) →ₗ[ℂ] WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2))
      (IsPentagon (pentOp c.A x₁ U V) 𝒜 ℬ 𝒞 ∧
        ¬ FiniteDimensional ℂ 𝒜 ∧ Module.finrank ℂ ↥(ℬ ⊓ 𝒜ᗮ) = 1 ∧
        ¬ FiniteDimensional ℂ ℬᗮ ∧ ¬ FiniteDimensional ℂ 𝒞 ∧ ¬ FiniteDimensional ℂ 𝒞ᗮ) ∧
      ∀ [𝒜.HasOrthogonalProjection] [(ℬ ⊓ 𝒜ᗮ).HasOrthogonalProjection] [ℬᗮ.HasOrthogonalProjection]
        [𝒞.HasOrthogonalProjection] [𝒞ᗮ.HasOrthogonalProjection],
        IsSimilar (compression (pentOp c.A x₁ U V) 𝒜) c.A ∧
        compression (pentOp c.A x₁ U V) (ℬ ⊓ 𝒜ᗮ) = 0 ∧
        IsSimilar (compression (pentOp c.A x₁ U V) ℬᗮ) ((2 : ℂ) • c.A) ∧
        IsSimilar (compression (pentOp c.A x₁ U V) 𝒞) ((2 : ℂ) • c.A) ∧
        IsSimilar (compression (pentOp c.A x₁ U V) 𝒞ᗮ) c.A

end ISP
