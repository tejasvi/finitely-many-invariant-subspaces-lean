import ISP.Spec4

/-!
# Lean statement: Lemma 6.3 (a Hilbert hotel for operator ranges; no proof)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem"
(version 1), Lemma 6.3. It belongs to the theory of operator ranges; the paper includes a proof.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec4.lean`).
* `U(ran A) = ran A ∔ ℂ x₁ = ran M` is stated as `x₁ ∉ ran A` and `U(ran A) = ran M`, with
  `M = [A, x₁] = Mop A x₁`; then `ran M = ran A + ℂ x₁`, and the sum is direct because `x₁ ∉ ran A`.
* A unitary is a linear isometry equivalence `H ≃ₗᵢ[ℂ] H`.

The second part of this file states three auxiliary facts used in the proof (a range inclusion of
Douglas type, spectral bands of a positive operator, and the eigenvalues of a rank-one perturbation
of a diagonal operator), and the deduction of Lemma 6.3 from them.
-/

namespace ISP

open scoped InnerProductSpace

universe u

/-- **Lemma 6.3** (a Hilbert hotel for operator ranges): let `A` be injective with dense, non-closed
range. Then there are `x₁ ∉ ran A` and a unitary `U` with `U(ran A) = ran A ∔ ℂ x₁ = ran M`, where
`M = [A, x₁] : H ⊕ ℂ → H`, `M (a, s) = A a + s x₁`. -/
def stmt_lem_hotel : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H),
    Function.Injective A → Dense (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) →
    ¬ IsClosed (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) →
    ∃ (x₁ : H) (U : H ≃ₗᵢ[ℂ] H), x₁ ∉ LinearMap.range (A : H →ₗ[ℂ] H) ∧
      (LinearMap.range (A : H →ₗ[ℂ] H)).map (U.toLinearEquiv : H →ₗ[ℂ] H) =
        LinearMap.range (Mop A x₁ : WithLp 2 (H × ℂ) →ₗ[ℂ] H)

/-! ### Auxiliary facts for the proof of Lemma 6.3 -/

/-- Range inclusion (one direction of Douglas' lemma): if `‖X^* h‖ ≤ c ‖Y^* h‖` for all `h`, then
`ran X ⊆ ran Y`. -/
def douglasStmt : Prop :=
  ∀ (E F G : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (X : E →L[ℂ] F) (Y : G →L[ℂ] F) (c : ℝ),
    (∀ h : F, ‖ContinuousLinearMap.adjoint X h‖ ≤ c * ‖ContinuousLinearMap.adjoint Y h‖) →
    LinearMap.range (X : E →ₗ[ℂ] F) ≤ LinearMap.range (Y : G →ₗ[ℂ] F)

/-- Spectral bands: a positive injective operator `P` that is not bounded below has nonzero,
closed, pairwise orthogonal, `P`-invariant subspaces `F_k` and numbers `λ_k > 0` decreasing as fast as
prescribed (`λ_{k+1} ≤ ρ_k λ_k`) with `λ_k/2 ‖v‖² ≤ ⟨P v, v⟩ ≤ λ_k ‖v‖²` on `F_k`. -/
def bandsStmt : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : H →L[ℂ] H),
    P.IsPositive → Function.Injective P →
    (∀ δ : ℝ, 0 < δ → ∃ h : H, RCLike.re ⟪P h, h⟫_ℂ < δ * ‖h‖ ^ 2) →
    ∀ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) →
    ∃ (F : ℕ → Submodule ℂ H) (lam : ℕ → ℝ),
      (∀ k, IsClosed (F k : Set H)) ∧ (∀ k, F k ≠ ⊥) ∧ Pairwise (fun i j => F i ⟂ F j) ∧
      (∀ k, ∀ v ∈ F k, P v ∈ F k) ∧ (∀ k, 0 < lam k) ∧ (∀ k, lam (k + 1) ≤ ρ k * lam k) ∧
      ∀ k, ∀ v ∈ F k, lam k / 2 * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ ∧
        RCLike.re ⟪P v, v⟫_ℂ ≤ lam k * ‖v‖ ^ 2

/-- The weights `t_0 = 1`, `t_k = 2^{k-1}` (`k ≥ 1`) of the proof of Lemma 6.3. -/
noncomputable def hotelT (k : ℕ) : ℝ := if k = 0 then 1 else 2 ^ (k - 1)

/-- Rank-one perturbation of a diagonal operator: let `(b_k)` be an orthonormal basis of `E` and
`λ_k > 0` with `λ_{k+1} ≤ 4^{-(k+1)} λ_k`. For `x = ∑_k (λ_k t_k)^{1/2} b_k`, the operator
`Λ + x ⊗ x` (with `Λ b_k = λ_k b_k`) has an orthonormal eigenbasis `(φ_k)` with eigenvalues
`λ_k ≤ μ_k ≤ c λ_k`; stated through the quadratic forms
`∑ λ_k |⟨φ_k, v⟩|² ≤ ∑ λ_k |⟨b_k, v⟩|² + |⟨x, v⟩|² ≤ c ∑ λ_k |⟨φ_k, v⟩|²`. -/
def secularStmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ),
    (∀ k, 0 < lam k) → (∀ k, lam (k + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) * lam k) →
    ∃ (x : E) (φ : HilbertBasis ℕ ℂ E) (c : ℝ),
      (∀ k, ⟪b k, x⟫_ℂ = (Real.sqrt (lam k * hotelT k) : ℂ)) ∧ 0 < c ∧
      ∀ v : E, (∑' k, lam k * ‖⟪φ k, v⟫_ℂ‖ ^ 2) ≤ (∑' k, lam k * ‖⟪b k, v⟫_ℂ‖ ^ 2) + ‖⟪x, v⟫_ℂ‖ ^ 2 ∧
        (∑' k, lam k * ‖⟪b k, v⟫_ℂ‖ ^ 2) + ‖⟪x, v⟫_ℂ‖ ^ 2 ≤ c * ∑' k, lam k * ‖⟪φ k, v⟫_ℂ‖ ^ 2

/-- The deduction of Lemma 6.3 from the three auxiliary facts. -/
def hotelAssemblyStmt : Prop :=
  douglasStmt.{u} → bandsStmt.{u} → secularStmt.{u} → stmt_lem_hotel.{u}

end ISP
