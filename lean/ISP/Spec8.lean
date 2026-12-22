import ISP.Spec7

/-!
# Lean statements: Corollary 4.5 (products of chains) in general form, and the second part of Theorem A
# for an operator with the properties of §3 (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1
(Corollary 4.5 and Theorem A; the same in version 2). In the paper, Corollary 4.5 concerns the operator `A`
of the preprint [10] (Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²", Hexagon
2612.00240; [7] in version 1) built under (S) and (Q); its proof uses only that `A` is transitive with persistent
powers (Proposition 4.3) and quasinilpotent. The general form below takes these properties as hypotheses.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec7.lean`).
* `H ⊗ ℂⁿ` is `H^n = PiLp 2 (fun _ : Fin n => H)`, as for `𝒥_n(B)` in `ISP/Spec2.lean`; for an
  `n × n` matrix `N`, `B ⊗ I + I ⊗ N` is `tensorOp B N`, `(tensorOp B N z)_i = B z_i + ∑_j N_{ij} z_j`.
  (For `N = J_n`, the Jordan block with `J_n e_1 = 0`, `J_n e_{k+1} = e_k`, this is `jordanOp B n`.)
* For a subspace `V ⊆ ℂⁿ`, `H ⊗ V` is `tensorSub H n V`, the span of the vectors `h ⊗ v = (v_i h)_i` with
  `h ∈ H`, `v ∈ V`. `Lat N` is `matLat N`, the `N`-invariant subspaces of `ℂⁿ`. `N` is cyclic if some `v`
  has `span{N^k v : k ≥ 0} = ℂⁿ`.
* "Quasinilpotent" is `spectralRadius ℂ B = 0`. Persistent powers are as in Proposition 4.3.
* "The finite product of finite chains `∏_i C_{n_i + 1}` is attainable on `ℓ²` with all gaps
  infinite-dimensional": there is an operator `T` on `ℓ² ⊗ ℂᵐ` (isometric to `ℓ²` for `m ≥ 1`, which holds unless
  the product has one element) with
  `↥(Lat T) ≃o (∀ i, Fin (n_i + 1))` (pointwise order) and every cover of `Lat T` an `∞`-cover.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `(z_i)_i ↦ (B z_i + ∑_j N_{ij} z_j)_i` on `Fin n → H`. -/
noncomputable def tensorCLM (B : H →L[ℂ] H) {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → H) →L[ℂ] (Fin n → H) :=
  ContinuousLinearMap.pi fun i =>
    B ∘L ContinuousLinearMap.proj i + ∑ j, N i j • ContinuousLinearMap.proj j

/-- `B ⊗ I + I ⊗ N` on `H ⊗ ℂⁿ = PiLp 2 (Fin n → H)`. -/
noncomputable def tensorOp (B : H →L[ℂ] H) {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    tensorCLM B N ∘L (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).toContinuousLinearMap

variable (H) in
/-- `H ⊗ V ⊆ H ⊗ ℂⁿ`: the span of the vectors `h ⊗ v = (v_i h)_i`, `h ∈ H`, `v ∈ V`. -/
def tensorSub (n : ℕ) (V : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) :=
  Submodule.span ℂ {z | ∃ (h : H) (v : Fin n → ℂ), v ∈ V ∧ z = WithLp.toLp 2 (fun i => v i • h)}

/-- `Lat N`: the `N`-invariant subspaces of `ℂⁿ`. -/
def matLat {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) : Set (Submodule ℂ (Fin n → ℂ)) :=
  {V | ∀ v ∈ V, N.mulVec v ∈ V}

/-- `N` is cyclic: `span{N^k v : k ≥ 0} = ℂⁿ` for some `v`. -/
def IsCyclicMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ v : Fin n → ℂ, Submodule.span ℂ (Set.range fun k : ℕ => (N ^ k).mulVec v) = ⊤

end Defs

/-- **Corollary 4.5**, general form: let `B` be transitive on a separable infinite-dimensional `H`, with
persistent powers (as in Proposition 4.3), and quasinilpotent. Then for every cyclic matrix `N` on `ℂⁿ`,
`Lat (B ⊗ I + I ⊗ N) = {H ⊗ V : V ∈ Lat N}`; and every finite product of finite chains `∏_i C_{n_i + 1}` is
attained, on some `H ⊗ ℂᵐ`, by an operator `B ⊗ I + I ⊗ N` all of whose gaps are infinite-dimensional. -/
def stmt_cor_products_gen : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (B : H →L[ℂ] H),
    ¬ FiniteDimensional ℂ H → IsTransitive B →
    (∃ (m : ℕ → ℕ) (ξ ζ : H) (c : ℝ), Filter.Tendsto m Filter.atTop Filter.atTop ∧ ‖ξ‖ = 1 ∧
      ‖ζ‖ = 1 ∧ 0 < c ∧ ∀ k, c * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖) →
    spectralRadius ℂ B = 0 →
    (∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ), IsCyclicMatrix N →
      Lat (tensorOp B N) = tensorSub H n '' matLat N) ∧
    ∀ (r : ℕ) (ns : Fin r → ℕ), ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ),
      Nonempty (↥(Lat (tensorOp B N)) ≃o (∀ i : Fin r, Fin (ns i + 1))) ∧
      ∀ a b, IsCoverIn (tensorOp B N) a b → IsInfCover (tensorOp B N) a b

/-! ### Auxiliary statements for the proof of Corollary 4.5 -/

/-- Spectral separation: let `E = E_1 ⊕ ⋯ ⊕ E_r` be an internal direct sum of closed `T`-invariant subspaces
such that `T − λ_j` is quasinilpotent on `E_j` (`‖((T − λ_j)|_{E_j})^k‖^{1/k} → 0`), with the `λ_j`
distinct. Then every closed `T`-invariant subspace `M` is the sum of its intersections with the `E_j`. -/
def stmt_spec_sep : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (r : ℕ) (Es : Fin r → Submodule ℂ E) (lam : Fin r → ℂ),
    (∀ j, IsClosed (Es j : Set E)) → (∀ j, ∀ v ∈ Es j, T v ∈ Es j) → iSupIndep Es → (⨆ j, Es j) = ⊤ →
    Function.Injective lam →
    (∀ j, Filter.Tendsto (fun k : ℕ => ‖((T - lam j • (1 : E →L[ℂ] E)) ^ k) ∘L (Es j).subtypeL‖ ^ (1 / (k : ℝ)))
      Filter.atTop (nhds 0)) →
    ∀ M ∈ Lat T, M = ⨆ j, M ⊓ Es j

/-- The first part of Corollary 4.5 (general form), alone. -/
def stmt_cor_products_lat : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (B : H →L[ℂ] H),
    ¬ FiniteDimensional ℂ H → IsTransitive B →
    (∃ (m : ℕ → ℕ) (ξ ζ : H) (c : ℝ), Filter.Tendsto m Filter.atTop Filter.atTop ∧ ‖ξ‖ = 1 ∧
      ‖ζ‖ = 1 ∧ 0 < c ∧ ∀ k, c * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖) →
    spectralRadius ℂ B = 0 →
    ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ), IsCyclicMatrix N →
      Lat (tensorOp B N) = tensorSub H n '' matLat N

/-- **Theorem A**, second part, for an operator with the properties of §3: if `A` on `ℓ²` has the
properties `PropsA5S` and is quasinilpotent (as (Q) ensures, Lemma 3.4), then
`Lat (A ⊗ I + I ⊗ N) = {ℓ² ⊗ V : V ∈ Lat N}` for every cyclic matrix `N`; hence every finite product of
finite chains is attainable on `ℓ² ⊗ ℂᵐ ≅ ℓ²` with all gaps infinite-dimensional. -/
def stmt_thmA_second : Prop :=
  ∀ A : ell2 →L[ℂ] ell2, PropsA5S A → spectralRadius ℂ A = 0 →
    (∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ), IsCyclicMatrix N →
      Lat (tensorOp A N) = tensorSub ell2 n '' matLat N) ∧
    ∀ (r : ℕ) (ns : Fin r → ℕ), ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ),
      Nonempty (↥(Lat (tensorOp A N)) ≃o (∀ i : Fin r, Fin (ns i + 1))) ∧
      ∀ a b, IsCoverIn (tensorOp A N) a b → IsInfCover (tensorOp A N) a b

end ISP
