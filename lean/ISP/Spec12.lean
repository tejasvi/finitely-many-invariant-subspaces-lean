import ISP.Spec3

/-!
# Lean statement: Proposition 5.6 (adjoining a disjoint chain), general form (no proof)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1, §5.3,
Proposition 5.6 (l.618–622; the same in version 2). The paper states it for `(P₁, T₁, c_*)` in the class `𝒦` of
Definition 5.4 and the operator `A` of [10] built under (S). Its proof uses, about `T₁`, only the power growth bound of
Lemma 5.5, `‖T₁^m‖ ≤ C m^N c_*^m max_{0 ≤ s ≤ N} ‖A^{m−s}‖` for `m ≥ N` (with `N = |P₁|`), and, about `A`: transitivity
on a separable infinite-dimensional space, `‖A‖ ≤ 1` (P4), persistent powers (Lemma 3.1), whence Proposition 4.3 and
Corollary 3.2, and the bounded ratios of Lemma 3.3 for every `s`. The statement below takes these as hypotheses.

Encoding choices (in addition to `ISP/Spec.lean`, `ISP/Spec2.lean`, `ISP/Spec3.lean`).
* `K₂ = ℓ² ⊗ ℂⁿ` is `PiLp 2 (Fin n → H)` and `T₂ = 𝒥_n(cA)` is `jordanOp (c • A) n` (`ISP/Spec2.lean`), for real
  `c > c_* ≥ 0`; `T₁ ⊕ T₂` is `blockOp T₁ 0 T₂` on `K₁ ⊕ K₂`.
* `M ∩ K₁` and `M ∩ K₂` are `interFst M` and `interSnd M`, the preimages of `M` under `k ↦ (k, 0)` and
  `k ↦ (0, k)`; `(M ∩ K₁) ⊕ (M ∩ K₂)` is their `prodSub`.
* The power growth bound is assumed with `∑_{0 ≤ s ≤ N}` in place of `max_{0 ≤ s ≤ N}` (a weaker hypothesis).
* `P₁ ⊔ C_n` is the disjoint union `Q ⊕ Fin n` (Mathlib's order on `Sum` is the disjoint union order), with the
  chain `C_n = {p_1 < ⋯ < p_n}` as `Fin n` (`p_k` is `k − 1`); its summands are `K_q ⊕ 0` for `q ∈ Q` and
  `0 ⊕ (ℓ² ⊗ ℂ e_k)` for `p_k` (`sumFam`, `coordSub`).
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- `M ∩ H₁` as a subspace of `H₁`: the preimage of `M` under `h ↦ (h, 0)`. -/
def interFst (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Submodule ℂ H₁ :=
  M.comap ((WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.toLinearMap ∘ₗ LinearMap.inl ℂ H₁ H₂)

/-- `M ∩ H₂` as a subspace of `H₂`: the preimage of `M` under `h ↦ (0, h)`. -/
def interSnd (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Submodule ℂ H₂ :=
  M.comap ((WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.toLinearMap ∘ₗ LinearMap.inr ℂ H₁ H₂)

/-- The summands of `H₁ ⊕ H₂` indexed by the disjoint union `Q ⊕ R`: `K_q ⊕ 0` and `0 ⊕ L_r`. -/
def sumFam {Q R : Type*} (Kq : Q → Submodule ℂ H₁) (Lr : R → Submodule ℂ H₂) :
    Q ⊕ R → Submodule ℂ (WithLp 2 (H₁ × H₂))
  | Sum.inl q => prodSub (Kq q) ⊥
  | Sum.inr r => prodSub ⊥ (Lr r)

end Defs

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
/-- `H ⊗ ℂ e_{j+1} ⊆ H^n`: the vectors of `H^n` whose coordinates `i ≠ j` vanish. -/
def coordSub (n : ℕ) (j : Fin n) : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) :=
  (⨅ (i : Fin n) (_ : i ≠ j), LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) i)).comap
    (WithLp.linearEquiv 2 ℂ (∀ _ : Fin n, H)).toLinearMap

/-- **Proposition 5.6**, general form: let `A` be transitive on a separable infinite-dimensional `H`, with `‖A‖ ≤ 1`,
persistent powers along `m_ℓ → ∞` (`Re ⟨A^{m_ℓ} ξ, ζ⟩ ≥ ‖A^{m_ℓ}‖/2 > 0` for unit vectors `ξ`, `ζ`) and
`sup {‖A^{m_ℓ − s}‖/‖A^{m_ℓ}‖ : m_ℓ ≥ s} < ∞` for every `s`. Let `T₁` on `K₁` satisfy
`‖T₁^k‖ ≤ C k^N c_*^k ∑_{0 ≤ s ≤ N} ‖A^{k−s}‖` for `k ≥ N`, where `c_* ≥ 0`, and let `c > c_*`, `n ≥ 1`,
`T₂ = 𝒥_n(cA)`. Then every `M ∈ Lat (T₁ ⊕ T₂)` equals `(M ∩ K₁) ⊕ (M ∩ K₂)`. Hence, if `T₁` realizes `Q`, then
`T₁ ⊕ T₂` realizes `Q ⊔ C_n`. -/
def stmt_prop_disjoint_gen : Prop :=
  ∀ (H K₁ : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    (A : H →L[ℂ] H) (m : ℕ → ℕ) (ξ ζ : H) (T₁ : K₁ →L[ℂ] K₁) (C cs c : ℝ) (N n : ℕ),
    ¬ FiniteDimensional ℂ H → IsTransitive A → ‖A‖ ≤ 1 → Filter.Tendsto m Filter.atTop Filter.atTop →
    ‖ξ‖ = 1 → ‖ζ‖ = 1 → (∀ ℓ, 0 < ‖A ^ m ℓ‖ ∧ ‖A ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ) →
    (∀ s : ℕ, BddAbove {r : ℝ | ∃ ℓ, s ≤ m ℓ ∧ r = ‖A ^ (m ℓ - s)‖ / ‖A ^ m ℓ‖}) →
    0 ≤ cs →
    (∀ k : ℕ, N ≤ k → ‖T₁ ^ k‖ ≤ C * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖) →
    cs < c → 1 ≤ n →
    (∀ M ∈ Lat (blockOp T₁ 0 (jordanOp ((c : ℂ) • A) n)), M = prodSub (interFst M) (interSnd M)) ∧
    ∀ (Q : Type u) [PartialOrder Q] [Finite Q] (Kq : Q → Submodule ℂ K₁), Realizes T₁ Kq →
      Realizes (blockOp T₁ 0 (jordanOp ((c : ℂ) • A) n)) (sumFam Kq (coordSub H n))

end ISP
