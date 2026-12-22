import ISP.Spec

/-!
# Lean statements: general results of §§4, 6, 7 with explicit hypotheses (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem"
(version 1). These results are stated in the paper for arbitrary operators satisfying explicit
hypotheses (transitivity, persistent powers, …); they do not use the operator of the preprint.

Encoding choices (in addition to `ISP/Spec.lean`).
* `H₁ ⊕ H₂` is the Hilbert direct sum `WithLp 2 (H₁ × H₂)`; `blockOp B₁ X B₂` is the block operator
  `[[B₁, X], [0, B₂]]`; `firstSummand` is `H₁ ⊕ 0`.
* A linear operator `Γ : D(Γ) ⊆ H₂ → H₁` is a `LinearPMap` `H₂ →ₗ.[ℂ] H₁`; "closed" is
  `LinearPMap.IsClosed`; its graph in the paper's orientation `{(Γ y, y)} ⊆ H₁ ⊕ H₂` is `grOp Γ`.
* `L₁ ⊕ L₂ ⊆ H₁ ⊕ H₂` for subspaces `L₁`, `L₂` is `prodSub L₁ L₂`.
* `𝒥_n(B) = B ⊗ I + I ⊗ J_n` on `H^n = H ⊗ ℂ^n` is `jordanOp B n` on `PiLp 2 (fun _ : Fin n => H)`, with
  `(𝒥_n(B) z)_i = B z_i + z_{i+1}` (and `z_{n} = 0`, indices from `0`); `H^{(k)}` is `jordanSub H n k`,
  the vectors whose coordinates `i ≥ k` vanish.
* A polynomial `q` of an operator is `Polynomial.aeval`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The block operator `[[B₁, X], [0, B₂]]` on `H₁ ⊕ H₂`. -/
noncomputable def blockOp (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    ((B₁ ∘L ContinuousLinearMap.fst ℂ H₁ H₂ + X ∘L ContinuousLinearMap.snd ℂ H₁ H₂).prod
      (B₂ ∘L ContinuousLinearMap.snd ℂ H₁ H₂)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toContinuousLinearMap

/-- The subspace `H₁ ⊕ 0` of `H₁ ⊕ H₂`. -/
def firstSummand : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
  LinearMap.ker (WithLp.sndₗ 2 ℂ H₁ H₂)

/-- The graph `{(Γ y, y) : y ∈ D(Γ)} ⊆ H₁ ⊕ H₂` of a linear operator `Γ : D(Γ) ⊆ H₂ → H₁`. -/
def grOp (Γ : H₂ →ₗ.[ℂ] H₁) : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
  Γ.graph.map ((WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.toLinearMap ∘ₗ
    (LinearEquiv.prodComm ℂ H₂ H₁).toLinearMap)

/-- `L₁ ⊕ L₂ ⊆ H₁ ⊕ H₂`. -/
def prodSub (L₁ : Submodule ℂ H₁) (L₂ : Submodule ℂ H₂) : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
  (L₁.prod L₂).comap (WithLp.linearEquiv 2 ℂ (H₁ × H₂)).toLinearMap

/-- The `(1,2)` entry `P_{H₁} S|_{H₂}` of an operator `S` on `H₁ ⊕ H₂`. -/
noncomputable def entry12 (S : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) : H₂ →L[ℂ] H₁ :=
  ContinuousLinearMap.fst ℂ H₁ H₂ ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toContinuousLinearMap
    ∘L S ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ H₁ H₂

end Defs

section Jordan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `(z_i)_i ↦ (B z_i + z_{i+1})_i` on `Fin n → H` (with `z_n = 0`). -/
noncomputable def jordanCLM (B : H →L[ℂ] H) (n : ℕ) : (Fin n → H) →L[ℂ] (Fin n → H) :=
  ContinuousLinearMap.pi fun i =>
    B ∘L ContinuousLinearMap.proj i +
      if h : i.val + 1 < n then ContinuousLinearMap.proj ⟨i.val + 1, h⟩ else 0

/-- `𝒥_n(B) = B ⊗ I + I ⊗ J_n` on `H^n = PiLp 2 (Fin n → H)`. -/
noncomputable def jordanOp (B : H →L[ℂ] H) (n : ℕ) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    jordanCLM B n ∘L (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).toContinuousLinearMap

variable (H) in
/-- `H^{(k)} = H ⊗ span(e_1, …, e_k)`: the vectors of `H^n` whose coordinates `i ≥ k` vanish. -/
def jordanSub (n k : ℕ) : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) :=
  (⨅ (i : Fin n) (_ : k ≤ i.val), LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) i)).comap
    (WithLp.linearEquiv 2 ℂ (∀ _ : Fin n, H)).toLinearMap

end Jordan

/-- **Lemma 4.1** (graph criterion): for transitive `B₁`, `B₂`, `Lat [[B₁, X], [0, B₂]]` consists of
`0`, `H₁ ⊕ 0`, `H₁ ⊕ H₂` and the graphs of the closed operators `Γ` with dense domain in `H₂`,
`B₂ D(Γ) ⊆ D(Γ)` and `Γ B₂ y − B₁ Γ y = X y` for `y ∈ D(Γ)`. -/
def stmt_lem_graph : Prop :=
  ∀ (H₁ H₂ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (B₁ : H₁ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) (X : H₂ →L[ℂ] H₁),
    IsTransitive B₁ → IsTransitive B₂ →
      Lat (blockOp B₁ X B₂) = {⊥, firstSummand, ⊤} ∪
        {M | ∃ Γ : H₂ →ₗ.[ℂ] H₁, Γ.IsClosed ∧ Dense (Γ.domain : Set H₂) ∧
          (∀ y ∈ Γ.domain, B₂ y ∈ Γ.domain) ∧
          (∀ (y : Γ.domain) (hy : B₂ y ∈ Γ.domain), Γ ⟨B₂ y, hy⟩ - B₁ (Γ y) = X y) ∧
          M = grOp Γ}

/-- **Proposition 4.3** (Jordan blocks): if `B` is transitive on a separable infinite-dimensional `H`
and has persistent powers (`|⟨B^{m_k} ξ, ζ⟩| ≥ c ‖B^{m_k}‖` along `m_k → ∞`, unit `ξ`, `ζ`, `c > 0`),
then `Lat 𝒥_n(B) = {H^{(k)} : 0 ≤ k ≤ n}` for every `n ≥ 1`. -/
def stmt_prop_jordan : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (B : H →L[ℂ] H),
    ¬ FiniteDimensional ℂ H → IsTransitive B →
    (∃ (m : ℕ → ℕ) (ξ ζ : H) (c : ℝ), Filter.Tendsto m Filter.atTop Filter.atTop ∧ ‖ξ‖ = 1 ∧
      ‖ζ‖ = 1 ∧ 0 < c ∧ ∀ k, c * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖) →
    ∀ n : ℕ, 1 ≤ n → Lat (jordanOp B n) = Set.range (fun k : Fin (n + 1) => jordanSub H n k)

/-- **Theorem 6.2** (visibility criterion). -/
def stmt_thm_visibility : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (A B C : Submodule ℂ H),
    A ∈ Lat T → B ∈ Lat T → C ∈ Lat T → A < B → B ⊓ C = ⊥ →
    Dense ((A ⊔ C : Submodule ℂ H) : Set H) →
    LinearMap.ker (T : H →ₗ[ℂ] H) = ⊥ →
    LinearMap.range (T : H →ₗ[ℂ] H) ≤ B ⊔ C →
    B.comap (T : H →ₗ[ℂ] H) = B → C.comap (T : H →ₗ[ℂ] H) = C →
    (∀ [B.HasOrthogonalProjection] [C.HasOrthogonalProjection],
      Lat (blockOp (compression T B) 0 (compression T C)) =
        {L | ∃ L₁ ∈ ({⊥, A.comap B.subtype, ⊤} : Set (Submodule ℂ B)),
          ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ C)), L = prodSub L₁ L₂}) →
    IsPentagon T A B C

/-- **Proposition 7.1** (commuting couplings split). -/
def stmt_prop_split : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (B : H →L[ℂ] H) (c : ℂ), Function.Injective B → c ≠ 0 → c ≠ 1 →
    ∃ Γ : H →ₗ.[ℂ] H, Γ.domain = LinearMap.range (B : H →ₗ[ℂ] H) ∧
      (∀ (x : H) (hx : B x ∈ Γ.domain), Γ ⟨B x, hx⟩ = (c - 1)⁻¹ • x) ∧
      Γ.IsClosed ∧ (∀ y ∈ Γ.domain, (c • B) y ∈ Γ.domain) ∧
      (∀ (y : Γ.domain) (hy : (c • B) y ∈ Γ.domain), Γ ⟨(c • B) y, hy⟩ - B (Γ y) = y) ∧
      grOp Γ ∈ Lat (blockOp B (ContinuousLinearMap.id ℂ H) (c • B)) ∧
      grOp Γ ≠ ⊥ ∧ grOp Γ ≠ firstSummand ∧ grOp Γ ≠ ⊤

/-- **Proposition 7.2** (normalized polynomial sequences produce bounded intertwiners). -/
def stmt_prop_certificate : Prop :=
  ∀ (H₁ H₂ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (B₁ : H₁ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) (X : H₂ →L[ℂ] H₁) (q : ℕ → Polynomial ℂ)
    (W : H₂ →L[ℂ] H₁),
    (∀ x : H₁, Filter.Tendsto (fun k => Polynomial.aeval B₁ (q k) x) Filter.atTop (nhds 0)) →
    (∀ y : H₂, Filter.Tendsto (fun k => Polynomial.aeval B₂ (q k) y) Filter.atTop (nhds 0)) →
    (∀ (y : H₂) (x : H₁), Filter.Tendsto
        (fun k => ⟪entry12 (Polynomial.aeval (blockOp B₁ X B₂) (q k)) y, x⟫_ℂ) Filter.atTop
        (nhds ⟪W y, x⟫_ℂ)) →
    B₁ ∘L W = W ∘L B₂

end ISP
