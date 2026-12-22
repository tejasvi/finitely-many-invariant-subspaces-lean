import ISP.Spec8

/-!
# Lean statements: Corollary 3.2 and Lemma 3.4 in general form, and the properties `PropsA5S` from more
# primitive ones (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1
(§3; the same in version 2). For the operator `A` of the preprint [10] (Claude (Anthropic), "A counterexample to
the invariant subspace problem on ℓ²", Hexagon 2612.00240; [7] in version 1), Corollary 3.2 derives a nonzero WOT
cluster point of `A^{m_n}/‖A^{m_n}‖` from Lemma 3.1, and Lemma 3.4 derives `0 ∈ σ(A)` (and, under (Q),
quasinilpotence) from the fact that `A` is a norm limit of the nilpotent operators `T̂_n`. The statements below take
the hypotheses of these arguments as hypotheses.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec8.lean`).
* A WOT cluster point is a `MapClusterPt` in `H →WOT[ℂ] H`, as in `ISP/Spec3.lean`.
* "`A` is a norm limit of nilpotent operators": for every `ε > 0` there is `N` with `N ^ k = 0` for some `k` and
  `‖A − N‖ < ε`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

/-- Bounded sequences of operators have WOT cluster points: if `‖F_n‖ ≤ r` for all `n`, some `W` with
`‖W‖ ≤ r` is a WOT cluster point of `(F_n)`. -/
def stmt_wot_cluster : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : ℕ → H →L[ℂ] H) (r : ℝ), (∀ n, ‖F n‖ ≤ r) →
    ∃ W : H →L[ℂ] H, ‖W‖ ≤ r ∧
      MapClusterPt (ContinuousLinearMapWOT.ofCLM W : H →WOT[ℂ] H) Filter.atTop
        (fun n => (ContinuousLinearMapWOT.ofCLM (F n) : H →WOT[ℂ] H))

/-- **Corollary 3.2**, general form: if `Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖/2 > 0` for all `n` (the conclusion of
Lemma 3.1), then `(A^{m_n}/‖A^{m_n}‖)` has a WOT cluster point, and every WOT cluster point `W` satisfies
`Re ⟨W ξ, ζ⟩ ≥ 1/2` (so `W ≠ 0`) and `A W = W A`; if moreover `A` is transitive, `ker W = 0` and `ran W` is
dense. -/
def stmt_cor_W_gen : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (m : ℕ → ℕ) (ξ ζ : H),
    (∀ n, 0 < ‖A ^ m n‖ ∧ ‖A ^ m n‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m n) ξ⟫_ℂ) →
    (∃ W : H →L[ℂ] H, MapClusterPt (ContinuousLinearMapWOT.ofCLM W : H →WOT[ℂ] H) Filter.atTop
        (fun n => (ContinuousLinearMapWOT.ofCLM (‖A ^ m n‖⁻¹ • A ^ m n) : H →WOT[ℂ] H))) ∧
    ∀ W : H →L[ℂ] H, MapClusterPt (ContinuousLinearMapWOT.ofCLM W : H →WOT[ℂ] H) Filter.atTop
        (fun n => (ContinuousLinearMapWOT.ofCLM (‖A ^ m n‖⁻¹ • A ^ m n) : H →WOT[ℂ] H)) →
      1 / 2 ≤ RCLike.re ⟪ζ, W ξ⟫_ℂ ∧ A * W = W * A ∧
      (IsTransitive A → LinearMap.ker (W : H →ₗ[ℂ] H) = ⊥ ∧
        Dense (LinearMap.range (W : H →ₗ[ℂ] H) : Set H))

/-- **Lemma 3.4**, general form (first sentence): let `A` be transitive on an infinite-dimensional `H` and a
norm limit of nilpotent operators. Then `A` is injective with dense range, `ran A` is not closed, `0 ∈ σ(A)`,
`A^*` is not surjective, and `A` and `A^*` have no eigenvectors. -/
def stmt_abasic_gen : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H),
    ¬ FiniteDimensional ℂ H → IsTransitive A →
    (∀ ε : ℝ, 0 < ε → ∃ (N : H →L[ℂ] H) (k : ℕ), N ^ k = 0 ∧ ‖A - N‖ < ε) →
    Function.Injective A ∧ Dense (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) ∧
    ¬ IsClosed (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) ∧ ¬ IsUnit A ∧
    ¬ Function.Surjective (ContinuousLinearMap.adjoint A) ∧
    (∀ (μ : ℂ) (v : H), A v = μ • v → v = 0) ∧
    ∀ (μ : ℂ) (v : H), ContinuousLinearMap.adjoint A v = μ • v → v = 0

/-- **Lemma 3.4**, general form (second sentence, the argument under (Q)): if for every `n ≥ 1` there are an
operator `N_n` with `N_n^{d_n} = 0` and a number `R_n > 0` with `R_n ≥ ∑_{k < d_n} n^{k+1} ‖N_n^k‖` and
`‖A − N_n‖ ≤ 1/(2 R_n)`, then `A` is quasinilpotent. -/
def stmt_abasic_qn_gen : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H),
    (∀ n : ℕ, 1 ≤ n → ∃ (N : H →L[ℂ] H) (d : ℕ) (R : ℝ), N ^ d = 0 ∧
      (∑ k ∈ Finset.range d, (n : ℝ) ^ (k + 1) * ‖N ^ k‖) ≤ R ∧ 0 < R ∧ ‖A - N‖ ≤ 1 / (2 * R)) →
    spectralRadius ℂ A = 0

/-- The properties `PropsA5S` (`ISP/Spec6.lean`) follow from more primitive ones: transitivity, the conclusion of
Lemma 3.1, the bounded ratio of Lemma 3.3 for `s = 1`, and the approximation by nilpotent operators of (P4). -/
def stmt_props_of_primitive : Prop :=
  ∀ A : ell2 →L[ℂ] ell2, IsTransitive A →
    (∃ (m : ℕ → ℕ) (ξ ζ : ell2), Filter.Tendsto m Filter.atTop Filter.atTop ∧ ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧
      (∀ n, 0 < ‖A ^ m n‖ ∧ ‖A ^ m n‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m n) ξ⟫_ℂ) ∧
      BddAbove (Set.range fun n => ‖A ^ (m n - 1)‖ / ‖A ^ m n‖)) →
    (∀ ε : ℝ, 0 < ε → ∃ (N : ell2 →L[ℂ] ell2) (k : ℕ), N ^ k = 0 ∧ ‖A - N‖ < ε) →
    PropsA5S A

end ISP
