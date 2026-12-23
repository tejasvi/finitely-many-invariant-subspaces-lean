import FinInv.Spec
import ISP.Spec2

/-!
# Lean statement: Theorem 4.1 (`thm:base`) in full (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Section 4,
Theorem 4.1 (`thm:base`).

* `stmt_thm_base`: let `M` be a finite lattice with at least two elements and `Σ ⊂ ℂ` nonempty, compact and connected.
  Let `T'` be a bounded operator on a Hilbert space `ℋ'` with `σ(T') ∩ Σ = ∅`, and let `z₀ ∈ ℂ` and `a ∈ Σ` satisfy
  `|a - z₀| = max {|z - z₀| : z ∈ Σ ∪ σ(T')} > 0`. Then there are an operator `T` on `ℓ²` with `σ(T) = Σ` and an
  isomorphism `m ↦ H_m` of `M` onto `Lat T` such that all gaps are infinite-dimensional, `H_c ⊄ (T - z) ℋ + H_d`
  whenever `c ≰ d` and `z ∈ Σ` ((4.1), `eq:gp`), and `Lat (T' ⊕ T) = {N' ⊕ H_m : N' ∈ Lat T', m ∈ M}` ((4.2),
  `eq:split-sum`).

Encoding choices (in addition to `FinInv/Spec.lean`).
* `ℋ'` is an arbitrary complex Hilbert space in an arbitrary universe `u`, not necessarily separable. `ℋ' = 0` is
  allowed; then `σ(T') = ∅`, and the statement gives `stmt_thm_base0`, since suitable `z₀` and `a` exist for every `Σ`.
* The maximum is attained at `a ∈ Σ`, so the condition on `z₀` and `a` is `0 < |a - z₀|` and `|z - z₀| ≤ |a - z₀|` for
  all `z ∈ Σ ∪ σ(T')`.
* `T' ⊕ T` is `ISP.blockOp T' 0 T` on the Hilbert sum `WithLp 2 (ℋ' × ℓ²)`, and `N' ⊕ K = {(x, y) : x ∈ N', y ∈ K}` is
  `ISP.prodSub N' K`.
-/

namespace FinInv

open ISP

universe u

/-- **Theorem 4.1** (`thm:base`). -/
def stmt_thm_base : Prop :=
  ∀ (M : Type) [Lattice M] [BoundedOrder M] [Fintype M], (⊥ : M) ≠ ⊤ →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
    ∀ (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] (T' : H' →L[ℂ] H'),
      Disjoint (spectrum ℂ T') Sig →
      ∀ z₀ a : ℂ, a ∈ Sig → 0 < ‖a - z₀‖ → (∀ z ∈ Sig ∪ spectrum ℂ T', ‖z - z₀‖ ≤ ‖a - z₀‖) →
        ∃ (T : ell2 →L[ℂ] ell2) (Hm : M → Submodule ℂ ell2), GPBase T Hm ∧ spectrum ℂ T = Sig ∧
          (∀ z ∈ Sig, InGenPos (T - z • (1 : ell2 →L[ℂ] ell2)) Hm) ∧
          Lat (blockOp T' 0 T) = {N | ∃ N' ∈ Lat T', ∃ m : M, N = prodSub N' (Hm m)}

end FinInv
