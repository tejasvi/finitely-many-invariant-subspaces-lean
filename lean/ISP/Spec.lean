import Mathlib

/-!
# Lean statements for the paper on attainable lattices: some results whose proofs do not use the preprint (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem" (version 1, 2026-12-12,
`main.tex`). Conventions of the paper (§2.1): Hilbert spaces are complex, operators are bounded, and
`Lat T` is the set of closed `T`-invariant subspaces, ordered by inclusion. A *gap* is `N ⊖ M` for a
covering pair `M ⊂ N` of `Lat T`; the *compression* of `T` to a closed subspace `K` is `P_K T|_K`.

Encoding choices.
* `Lat T` is a `Set (Submodule ℂ H)`, ordered as a subtype of `Submodule ℂ H`; a statement
  "`Lat T ≅ L`" is an order isomorphism `↥(Lat T) ≃o L` (an order isomorphism of lattices is a
  lattice isomorphism).
* "`Lat T` is a pentagon `{0, A, B, C, H}` with `A ⊂ B`" is `IsPentagon T A B C`; "`Lat T ≅ N₅`" is
  equivalent to `∃ A B C, IsPentagon T A B C`. "`Lat T ≅ 1 ⊕ 2²`" is `∃ D X Y, IsOneTwoSq T D X Y`.
* `T|_A` for an invariant closed subspace `A` is `compression T A` (which equals the restriction).
* `N ⊖ M` is `N ⊓ Mᗮ`. "Infinite-dimensional" is `¬ FiniteDimensional`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `Lat T`: the closed `T`-invariant subspaces of `H`. -/
def Lat (T : H →L[ℂ] H) : Set (Submodule ℂ H) :=
  {M | IsClosed (M : Set H) ∧ ∀ x ∈ M, T x ∈ M}

/-- `T` is transitive: `0` and `H` are its only closed invariant subspaces. -/
def IsTransitive (T : H →L[ℂ] H) : Prop := Lat T = {⊥, ⊤}

/-- `M ⊂ N` is a covering pair of `Lat T`: nothing in `Lat T` lies strictly between. -/
def IsCoverIn (T : H →L[ℂ] H) (M N : Submodule ℂ H) : Prop :=
  M ∈ Lat T ∧ N ∈ Lat T ∧ M < N ∧ ∀ L ∈ Lat T, M ≤ L → L ≤ N → L = M ∨ L = N

/-- The compression `P_K T|_K` of `T` to a subspace `K` admitting an orthogonal projection. -/
noncomputable def compression (T : H →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    K →L[ℂ] K :=
  K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL

/-- `Lat T` is a pentagon: `Lat T = {0, A, B, C, H}` with `A ⊊ B` and `C` incomparable to `A` and `B`
(paper §6, first paragraph). -/
def IsPentagon (T : H →L[ℂ] H) (A B C : Submodule ℂ H) : Prop :=
  Lat T = {⊥, A, B, C, ⊤} ∧ A < B ∧ ¬ A ≤ C ∧ ¬ C ≤ A ∧ ¬ B ≤ C ∧ ¬ C ≤ B

/-- `Lat T ≅ 1 ⊕ 2²` (the ordinal sum of a point and the four-element Boolean lattice):
`Lat T = {0, D, X, Y, H}` with `0 ⊊ D ⊊ X`, `D ⊊ Y`, and `X`, `Y` incomparable. -/
def IsOneTwoSq (T : H →L[ℂ] H) (D X Y : Submodule ℂ H) : Prop :=
  Lat T = {⊥, D, X, Y, ⊤} ∧ ⊥ < D ∧ D < X ∧ D < Y ∧ ¬ X ≤ Y ∧ ¬ Y ≤ X

end Defs

/-- **Lemma 2.1(a)**: a transitive operator on a space of dimension at least two is injective with
dense range, `T` and `T*` have no eigenvectors, and the space is separable. -/
def stmt_lem_gaps_a : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), IsTransitive T → 2 ≤ Module.rank ℂ H →
      Function.Injective T ∧ Dense (Set.range T) ∧
      (∀ (μ : ℂ) (x : H), T x = μ • x → x = 0) ∧
      (∀ (μ : ℂ) (x : H), (ContinuousLinearMap.adjoint T) x = μ • x → x = 0) ∧
      TopologicalSpace.SeparableSpace H

/-- **Lemma 2.1(b)**: the compression of `T` to a gap `N ⊖ M` is transitive, and the gap has
dimension `1` or is infinite-dimensional. -/
def stmt_lem_gaps_b : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (M N : Submodule ℂ H), IsCoverIn T M N →
      ∀ [(N ⊓ Mᗮ).HasOrthogonalProjection],
        IsTransitive (compression T (N ⊓ Mᗮ)) ∧
          (Module.finrank ℂ ↥(N ⊓ Mᗮ) = 1 ∨ ¬ FiniteDimensional ℂ ↥(N ⊓ Mᗮ))

/-- **Theorem C** (constraints; = Proposition 6.1; LaTeX label `thmD`, hence the Lean name): for a pentagon `Lat T = {0, A, B, C, H} ≅ N₅`
with `A ⊂ B`, the spaces `A`, `B^⊥`, `C`, `C^⊥` are infinite-dimensional, `dim (B ⊖ A) ∈ {1, ∞}`,
`A + C` and `B + C` are dense and not closed, and `T|_A` is a transitive operator on an
infinite-dimensional separable space. -/
def stmt_thmD : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (A B C : Submodule ℂ H), IsPentagon T A B C →
      ¬ FiniteDimensional ℂ ↥A ∧ ¬ FiniteDimensional ℂ ↥Bᗮ ∧ ¬ FiniteDimensional ℂ ↥C ∧
      ¬ FiniteDimensional ℂ ↥Cᗮ ∧
      (Module.finrank ℂ ↥(B ⊓ Aᗮ) = 1 ∨ ¬ FiniteDimensional ℂ ↥(B ⊓ Aᗮ)) ∧
      Dense ((A ⊔ C : Submodule ℂ H) : Set H) ∧ ¬ IsClosed ((A ⊔ C : Submodule ℂ H) : Set H) ∧
      Dense ((B ⊔ C : Submodule ℂ H) : Set H) ∧ ¬ IsClosed ((B ⊔ C : Submodule ℂ H) : Set H) ∧
      (∀ [A.HasOrthogonalProjection], IsTransitive (compression T A)) ∧
      TopologicalSpace.SeparableSpace ↥A

/-- **Theorem C**, last sentence: `N₅` is not the invariant subspace lattice of an operator on a
finite-dimensional space. -/
def stmt_thmD_fin : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) (A B C : Submodule ℂ H), ¬ IsPentagon T A B C

/-- **Proposition 2.2** (finite dimensions): if `Lat T` is finite then `T` is cyclic and
`Lat T ≅ ∏_λ C_{n_λ+1}` (`λ` over the eigenvalues, `n_λ` the algebraic multiplicity, `C_k` the
`k`-element chain); every finite product of finite chains arises; `Lat T` is distributive, and it is
neither `N₅` nor `1 ⊕ 2²`. -/
def stmt_prop_matrices : Prop :=
  (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (T : V →L[ℂ] V), (Lat T).Finite →
      (∃ v : V, Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) v) = ⊤) ∧
      Nonempty (↥(Lat T) ≃o
        ((μ : {μ : ℂ // Module.End.HasEigenvalue (T : V →ₗ[ℂ] V) μ}) →
          Fin (Module.finrank ℂ ↥(Module.End.maxGenEigenspace (T : V →ₗ[ℂ] V) μ.1) + 1)))) ∧
  (∀ (r : ℕ) (n : Fin r → ℕ), ∃ (V : Type u) (_ : NormedAddCommGroup V)
      (_ : InnerProductSpace ℂ V) (_ : FiniteDimensional ℂ V) (T : V →L[ℂ] V),
      Nonempty (↥(Lat T) ≃o ((i : Fin r) → Fin (n i + 1)))) ∧
  (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (T : V →L[ℂ] V), (Lat T).Finite →
      (∀ X ∈ Lat T, ∀ Y ∈ Lat T, ∀ Z ∈ Lat T, X ⊓ (Y ⊔ Z) = (X ⊓ Y) ⊔ (X ⊓ Z)) ∧
      (∀ A B C : Submodule ℂ V, ¬ IsPentagon T A B C) ∧
      (∀ D X Y : Submodule ℂ V, ¬ IsOneTwoSq T D X Y))

/-- **Proposition 2.3** (dichotomy): if `Lat T` is finite, then either `dim H < ∞` and `Lat T` is a
finite product of finite chains, or some gap of `Lat T` is infinite-dimensional and separable and the
compression of `T` to it is transitive. -/
def stmt_prop_dichotomy : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), (Lat T).Finite →
      (FiniteDimensional ℂ H ∧
        ∃ (r : ℕ) (n : Fin r → ℕ), Nonempty (↥(Lat T) ≃o ((i : Fin r) → Fin (n i + 1)))) ∨
      (∃ M N : Submodule ℂ H, IsCoverIn T M N ∧ ¬ FiniteDimensional ℂ ↥(N ⊓ Mᗮ) ∧
        TopologicalSpace.SeparableSpace ↥(N ⊓ Mᗮ) ∧
        ∃ _ : (N ⊓ Mᗮ).HasOrthogonalProjection, IsTransitive (compression T (N ⊓ Mᗮ)))

/-- **Corollary 2.4**: if `Lat T ≅ N₅` or `Lat T ≅ 1 ⊕ 2²`, then `T` has a gap carrying a transitive
operator on an infinite-dimensional separable Hilbert space. -/
def stmt_cor_needtransitive : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
      ((∃ A B C : Submodule ℂ H, IsPentagon T A B C) ∨ (∃ D X Y : Submodule ℂ H, IsOneTwoSq T D X Y)) →
      ∃ M N : Submodule ℂ H, IsCoverIn T M N ∧ ¬ FiniteDimensional ℂ ↥(N ⊓ Mᗮ) ∧
        TopologicalSpace.SeparableSpace ↥(N ⊓ Mᗮ) ∧
        ∃ _ : (N ⊓ Mᗮ).HasOrthogonalProjection, IsTransitive (compression T (N ⊓ Mᗮ))

end ISP
