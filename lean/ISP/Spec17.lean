import ISP.Spec14

/-!
# Lean statements: Corollary 3.2 and Proposition 5.6 for the operators of the construction of [10] (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1 (the same in
version 2): Corollary 3.2 (l.361–364), for the vectors `ξ`, `ζ` and exponents `m_n` of Lemma 3.1, and Proposition 5.6
(l.618–622), for triples of the class `𝒦` built from the operator `A` of data satisfying the description of the
construction in §2.3, the facts (P1)–(P4) and condition (S) (`IsA5Construction`, `ISP/Spec10.lean`), (Q) for §5.3, when
`A` is transitive. Their general forms are `stmt_cor_W_gen` (`ISP/Spec9.lean`) and `stmt_prop_disjoint_gen`
(`ISP/Spec12.lean`).

Encoding choices: as in these files; the exponents of Lemma 3.1 along `n ≥ 1` are `mSeq c.D (n + 1)`, `n : ℕ`.
-/

namespace ISP

open scoped InnerProductSpace

/-- **Corollary 3.2** for the operator `A` of the construction (transitive): there are unit vectors `ξ`, `ζ ∈ K_1`
as in Lemma 3.1 such that `(A^{m_n}/‖A^{m_n}‖)_n` has a WOT cluster point, and every WOT cluster point `W` satisfies
`Re ⟨W ξ, ζ⟩ ≥ 1/2` (so `W ≠ 0`), `A W = W A`, `ker W = 0` and `ran W` dense. -/
def stmt_cor_W_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → IsTransitive c.A →
    ∃ ξ ζ : Blk c.D 1, ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧
      (∀ n, 0 < ‖c.A ^ mSeq c.D (n + 1)‖ ∧
        ‖c.A ^ mSeq c.D (n + 1)‖ / 2 ≤ RCLike.re ⟪c.J 1 ζ, (c.A ^ mSeq c.D (n + 1)) (c.J 1 ξ)⟫_ℂ) ∧
      (∃ W : ell2 →L[ℂ] ell2, MapClusterPt (ContinuousLinearMapWOT.ofCLM W : ell2 →WOT[ℂ] ell2) Filter.atTop
        (fun n => (ContinuousLinearMapWOT.ofCLM (‖c.A ^ mSeq c.D (n + 1)‖⁻¹ • c.A ^ mSeq c.D (n + 1)) :
          ell2 →WOT[ℂ] ell2))) ∧
      ∀ W : ell2 →L[ℂ] ell2, MapClusterPt (ContinuousLinearMapWOT.ofCLM W : ell2 →WOT[ℂ] ell2) Filter.atTop
          (fun n => (ContinuousLinearMapWOT.ofCLM (‖c.A ^ mSeq c.D (n + 1)‖⁻¹ • c.A ^ mSeq c.D (n + 1)) :
            ell2 →WOT[ℂ] ell2)) →
        1 / 2 ≤ RCLike.re ⟪c.J 1 ζ, W (c.J 1 ξ)⟫_ℂ ∧ c.A * W = W * c.A ∧
          LinearMap.ker (W : ell2 →ₗ[ℂ] ell2) = ⊥ ∧ Dense (LinearMap.range (W : ell2 →ₗ[ℂ] ell2) : Set ell2)

/-- **Proposition 5.6** for the operator `A` of the construction (under (Q), transitive): for `(P₁, T₁, c_*) ∈ 𝒦`
built from `A`, `n ≥ 1` and `c > c_*`, every `M ∈ Lat (T₁ ⊕ 𝒥_n(cA))` equals `(M ∩ K₁) ⊕ (M ∩ K₂)`, and
`T₁ ⊕ 𝒥_n(cA)` realizes `P₁ ⊔ C_n`. -/
def stmt_prop_disjoint_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    ∀ (t : KTriple) (κ : ℝ) (n : ℕ), InK c.A t → t.cstar < κ → 1 ≤ n →
      (∀ M ∈ Lat (blockOp t.T 0 (jordanOp ((κ : ℂ) • c.A) n)), M = prodSub (interFst M) (interSnd M)) ∧
      Realizes (blockOp t.T 0 (jordanOp ((κ : ℂ) • c.A) n)) (sumFam t.Kp (coordSub ell2 n))

end ISP
