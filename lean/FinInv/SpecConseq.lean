import FinInv.Spec
import ISP.Spec2

/-!
# Lean statements: consequences of Theorem A, Remark 2.3, and a remark in Question 8.5 (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295).

* `stmt_const_adm`: the first sentence after Theorem A: "By (L1) a lattice with an admissible labelling has at least two
  elements, and on such a lattice the labelling with the constant value `∞` is admissible."
* `stmt_all_lattices`: the second sentence after Theorem A: "So every finite lattice with at least two elements occurs
  together with every nonempty compact connected set `Σ`, with infinite-dimensional gaps only." The paper adds that for
  `Σ = {0}` this is the theorem of Liu and Guo ([LG26] there); Yuan and Ren ([YR26] there) also realize every such
  lattice by quasinilpotent operators.
* `stmt_transitive_spectrum`: "every such `Σ` is the spectrum of an operator on `ℓ²` without nontrivial closed invariant
  subspaces" (the sentence on lattices with two elements after Theorem A). This is not new. The paper
  says that it is also proved by Lin ([CoolRmal] there, `github.com/CoolRmal/transitive-operators`) and, if `Σ` is
  contained in the closed unit disc and does not contain the unit circle, in [NK26] there, where the operators are
  contractions. An operator on `ℓ²` without nontrivial closed invariant subspaces was constructed by Claude (Anthropic)
  in [A5].
* `stmt_hyperinvariant`: the consequence in the first sentence of **Remark 2.3** (`rem:hyper`): if `Lat T` is finite,
  the lattice of the hyperinvariant subspaces of `T` is `Lat T`. The paper says: "so Theorems A and B also describe the
  lattices of hyperinvariant subspaces of these operators". The statement here is the equality of the two lattices, by
  which `Lat T` can be replaced in Theorems A and B.
* `stmt_split_fd`: a remark in Question 8.5 (`q:split`). The question is whether every closed invariant subspace of
  `T' ⊕ S` has the form `N' ⊕ K` if `Lat T'` and `Lat S` are finite and `σ(T') ∩ σ(S) = ∅`. The paper says: "This is
  true if one of the two operators acts on a finite-dimensional space". Only this case is stated. The
  paper also calls the case true in which the polynomially convex hulls of the two spectra are disjoint; that case is
  not stated here. The question is open.

Encoding choices (in addition to `FinInv/Spec.lean`).
* "At least two elements" is `(⊥ : L) ≠ ⊤`. "Infinite-dimensional gaps only" is that the labelled lattice of `T` is `L`
  with the constant labelling `∞` (by Lemma 2.1 a gap with the label `∞` is infinite-dimensional).
* "Without nontrivial closed invariant subspaces" is `ISP.IsTransitive T`, that is, `Lat T = {0, ℓ²}`.
* A hyperinvariant subspace of `T` is a closed subspace that is invariant under every bounded operator that commutes
  with `T` (`HypLat T`).
* `T' ⊕ S` is `ISP.blockOp T' 0 S` and `N' ⊕ K` is `ISP.prodSub N' K`, as in `FinInv/SpecBase1.lean`.
-/

namespace FinInv

open ISP

universe u v

/-- The hyperinvariant subspaces of `T`: the closed subspaces that are invariant under all bounded operators that
commute with `T`. -/
def HypLat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Set (Submodule ℂ H) :=
  {N | IsClosed (N : Set H) ∧ ∀ A : H →L[ℂ] H, A * T = T * A → ∀ x ∈ N, A x ∈ N}

/-- A finite lattice with an admissible labelling has at least two elements, and on such a lattice the constant
labelling `∞` is admissible. -/
def stmt_const_adm : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L],
    ((∃ t : L → L → WithTop ℂ, Admissible L t) → (⊥ : L) ≠ ⊤) ∧
      ((⊥ : L) ≠ ⊤ → Admissible L (fun _ _ => (⊤ : WithTop ℂ)))

/-- Every finite lattice with at least two elements occurs together with every nonempty compact connected set `Σ`, with
infinite-dimensional gaps only. -/
def stmt_all_lattices : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L], (⊥ : L) ≠ ⊤ →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ IsLatL T L (fun _ _ => (⊤ : WithTop ℂ))

/-- Every nonempty compact connected set is the spectrum of an operator on `ℓ²` without nontrivial closed invariant
subspaces. -/
def stmt_transitive_spectrum : Prop :=
  ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
    ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ IsTransitive T

/-- **Remark 2.3** (`rem:hyper`), consequence: if `Lat T` is finite, the hyperinvariant subspaces of `T` are the
elements of `Lat T`. -/
def stmt_hyperinvariant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite → HypLat T = Lat T

/-- The remark in Question 8.5 (`q:split`) on operators on finite-dimensional spaces: if `Lat T'` and `Lat S` are
finite, `σ(T') ∩ σ(S) = ∅`, and one of the two spaces is finite-dimensional, then the closed invariant subspaces of `T'
⊕ S` are the `N' ⊕ K` with `N' ∈ Lat T'` and `K ∈ Lat S`. -/
def stmt_split_fd : Prop :=
  ∀ (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T' : H' →L[ℂ] H') (S : K →L[ℂ] K), (Lat T').Finite → (Lat S).Finite →
    Disjoint (spectrum ℂ T') (spectrum ℂ S) → (FiniteDimensional ℂ H' ∨ FiniteDimensional ℂ K) →
      Lat (blockOp T' 0 S) = {N | ∃ N' ∈ Lat T', ∃ K' ∈ Lat S, N = prodSub N' K'}

end FinInv
