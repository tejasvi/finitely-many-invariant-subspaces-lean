import ISP.Spec5

/-!
# Lean statements: Theorem A (first part) and Theorem B for an operator with the properties of §3 (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem"
(version 1). Theorems A and B concern the operator `A` of the preprint [10] (Claude (Anthropic), "A counterexample to
the invariant subspace problem on ℓ²", Hexagon 2612.00240) built under (S) on `ℓ²`.
The facts about `A` that their proofs use are proved in the paper from [A5, Theorem 1.1] and the
construction of [10] (§2.3, (P1)–(P5), (S)): transitivity, persistent powers (Lemma 3.1), a nonzero
WOT cluster point of the normalized powers (Corollary 3.2), bounded ratios (Lemma 3.3 with `s = 1`)
and `0 ∈ σ(A)` (Lemma 3.4). These facts are not formalized; `PropsA5S A` collects them, and the
statements below derive Theorem A (first part) and Theorem B for every operator `A` on `ℓ²` with
these properties.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec5.lean`).
* `ℓ²` is `ell2 = lp (fun _ : ℕ => ℂ) 2`.
* Persistent powers (Lemma 3.1): unit vectors `ξ`, `ζ` and `m_n → ∞` with
  `Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖ / 2 > 0` for all `n` (the paper's `⟨A^{m_n} ξ, ζ⟩` is
  `⟪ζ, A^{m_n} ξ⟫_ℂ`, and the real part is the same for both orders).
* `0 ∈ σ(A)` is `¬ IsUnit A`.
* In Theorem A, `H ⊗ span(e_1, …, e_k) ⊆ H ⊗ ℂ^n` is `jordanSub ell2 n k` (as in `ISP/Spec2.lean`); the gap
  between consecutive members is `jordanSub ell2 n (k+1) ⊓ (jordanSub ell2 n k)ᗮ`. The second part of
  Theorem A (`A` quasinilpotent, `N` cyclic) is not stated.
* In Theorem B, `ℓ² = H₀ ⊕ ℂ ⊕ H₀` is `WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)` and `T` is the operator of
  Theorem 6.7 (`pentOp A x₁ U V`, with `x₁`, `U` as in Lemma 6.3 and `V = Ŵ⁻¹`); `𝒞` is the graph of
  `G = U^* [A, x₁]`.
-/

namespace ISP

open scoped InnerProductSpace

/-- `ℓ²`. -/
abbrev ell2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The properties of the operator `A` of the preprint built under (S) from which Theorems A and B are
derived (proved in the paper, §3, from [10]): transitive, persistent powers (Lemma 3.1), a nonzero WOT cluster
point of `A^{m_n} / ‖A^{m_n}‖` (Corollary 3.2), `sup_n ‖A^{m_n − 1}‖ / ‖A^{m_n}‖ < ∞` (Lemma 3.3,
`s = 1`), and `0 ∈ σ(A)` (Lemma 3.4). -/
def PropsA5S (A : ell2 →L[ℂ] ell2) : Prop :=
  IsTransitive A ∧
  ∃ (m : ℕ → ℕ) (ξ ζ : ell2), Filter.Tendsto m Filter.atTop Filter.atTop ∧ ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧
    (∀ n, 0 < ‖A ^ m n‖ ∧ ‖A ^ m n‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m n) ξ⟫_ℂ) ∧
    (∃ W : ell2 →L[ℂ] ell2, W ≠ 0 ∧
      MapClusterPt (ContinuousLinearMapWOT.ofCLM W : ell2 →WOT[ℂ] ell2) Filter.atTop
        (fun n => (ContinuousLinearMapWOT.ofCLM (‖A ^ m n‖⁻¹ • A ^ m n) : ell2 →WOT[ℂ] ell2))) ∧
    BddAbove (Set.range fun n => ‖A ^ (m n - 1)‖ / ‖A ^ m n‖) ∧
    ¬ IsUnit A

/-- **Theorem A**, first part, for an operator with the properties of §3: for every `n ≥ 1`,
`Lat 𝒥_n(A)` is the `(n+1)`-element chain `{H ⊗ span(e_1, …, e_k) : 0 ≤ k ≤ n}`, all of whose gaps
are infinite-dimensional. -/
def stmt_thmA_first : Prop :=
  ∀ A : ell2 →L[ℂ] ell2, PropsA5S A →
    ∀ n : ℕ, 1 ≤ n →
      Lat (jordanOp A n) = Set.range (fun k : Fin (n + 1) => jordanSub ell2 n k) ∧
      ∀ k : ℕ, k < n →
        ¬ FiniteDimensional ℂ ↥(jordanSub ell2 n (k + 1) ⊓ (jordanSub ell2 n k)ᗮ)

/-- **Theorem B** (the pentagon), for an operator with the properties of §3: there are `x₁ ∉ ran A`
and a unitary `U` with `U(ran A) = ran [A, x₁]` (Lemma 6.3), and `V = Ŵ⁻¹` with `[A, x₁] V = U A`, such
that `T = [[S₁, 2V − J U], [0, 2A]]` on `ℓ² = H₀ ⊕ ℂ ⊕ H₀` has `Lat T = {0, 𝒜, ℬ, 𝒞, ℓ²} ≅ N₅`, where
`𝒜 = H₀ ⊕ 0 ⊕ 0`, `ℬ = H₀ ⊕ ℂ ⊕ 0` and `𝒞` is the graph of the bounded operator `G = U^* [A, x₁]`;
the gaps along `0 ⊂ 𝒜 ⊂ ℬ ⊂ ℓ²` have dimensions `(∞, 1, ∞)` and along `0 ⊂ 𝒞 ⊂ ℓ²` dimensions
`(∞, ∞)`. -/
def stmt_thmB : Prop :=
  ∀ A : ell2 →L[ℂ] ell2, PropsA5S A →
    ∃ (x₁ : ell2) (U : ell2 ≃ₗᵢ[ℂ] ell2) (V : ell2 →L[ℂ] WithLp 2 (ell2 × ℂ)),
      x₁ ∉ LinearMap.range (A : ell2 →ₗ[ℂ] ell2) ∧
      (LinearMap.range (A : ell2 →ₗ[ℂ] ell2)).map (U.toLinearEquiv : ell2 →ₗ[ℂ] ell2) =
        LinearMap.range (Mop A x₁ : WithLp 2 (ell2 × ℂ) →ₗ[ℂ] ell2) ∧
      Mop A x₁ ∘L V = (U.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L A ∧
      let 𝒜 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := prodSub firstSummand ⊥
      let ℬ : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := firstSummand
      let 𝒞 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) :=
        LinearMap.range (graphMap ((U.symm.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L Mop A x₁) :
          WithLp 2 (ell2 × ℂ) →ₗ[ℂ] WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2))
      IsPentagon (pentOp A x₁ U V) 𝒜 ℬ 𝒞 ∧
        ¬ FiniteDimensional ℂ 𝒜 ∧ Module.finrank ℂ ↥(ℬ ⊓ 𝒜ᗮ) = 1 ∧
        ¬ FiniteDimensional ℂ ℬᗮ ∧ ¬ FiniteDimensional ℂ 𝒞 ∧ ¬ FiniteDimensional ℂ 𝒞ᗮ

end ISP
