import ISP.SpecFunctor

/-!
# Lean statements: Lemma 9.7(a) and Theorem 9.1 (iii) ⇒ (i) for distributive lattices

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4, Section 9 "Finite
lattices": Lemma 9.7(a) (`lem:genpos`) with its second sentence ("Such `T` exist by Theorem 8.4"), and the proof of
(iii) ⇒ (i) in Theorem 9.1 (`thm:gappatterns`), whose sentence "if `M ≅ 𝒪(P)` is distributive, the enlarged lattice is
`𝒪(1 ⊕ P)` and part (a) of the lemma applies" covers distributive `M` without Lemma 9.7(b).

* `stmt_genpos_exists_dist`: `stmt_genpos_exists` (`ISP/SpecFunctor.lean`) for the finite lattices `M` isomorphic to
  the lattice `𝒪(P)` of down-sets of a finite poset `P` (the finite distributive lattices, by Birkhoff's theorem), with
  the same conclusion: there are a quasinilpotent operator `T` on `ℓ²` and an isomorphism `m ↦ H_m` of `M` onto
  `Lat T` with only infinite-dimensional gaps, for which `T` is in general position.
* `stmt_thm_gap_iii_i_dist`: `stmt_thm_gap_iii_i` (`ISP/SpecFunctor.lean`) for the gap data `(M; k, κ)` whose lattice
  `M` is isomorphic to `𝒪(P)` for a finite poset `P`, with the same conclusion.

Encoding choices (in addition to `ISP/SpecFunctor.lean` and `ISP/SpecGenPos.lean`).
* "`M ≅ 𝒪(P)` for a finite poset `P`" is an order isomorphism `M ≃o LowerSet P` (Mathlib's lattice of lower sets,
  ordered by inclusion) for some `P : Type` with `[PartialOrder P] [Finite P]`. The poset `P` is then nonempty, since
  `⊥ ≠ ⊤` in `M` (`|M| ≥ 2` for a gap datum), so "nonempty" is not stated as a hypothesis.
-/

namespace ISP

/-- **Lemma 9.7(a)** with Theorem 8.4, as the input to the proof of Theorem 9.1 (iii) ⇒ (i) for distributive `M`: for
every finite lattice `M` with at least two elements that is isomorphic to `𝒪(P)` for a finite poset `P`, there are a
quasinilpotent operator `T` on `ℓ²` and an isomorphism `m ↦ H_m` of `M` onto `Lat T` with only infinite-dimensional
gaps, for which `T` is in general position. -/
def stmt_genpos_exists_dist : Prop :=
  ∀ (M : Type) [Lattice M] [BoundedOrder M] [Fintype M], (⊥ : M) ≠ ⊤ →
    (∃ (P : Type) (_ : PartialOrder P) (_ : Finite P), Nonempty (M ≃o LowerSet P)) →
    ∃ (T : ell2 →L[ℂ] ell2) (Hm : M → Submodule ℂ ell2), GPSetting T Hm ∧ InGenPos T Hm

/-- **Theorem 9.1** (`thm:gappatterns`), **(iii) ⇒ (i), for distributive `M`**: if `(L, δ)` is isomorphic to
`L(M; k, κ)` for a gap datum `(M; k, κ)` with `M ≅ 𝒪(P)` for a finite poset `P`, then there are a quasinilpotent
operator `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions. -/
def stmt_thm_gap_iii_i_dist : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (δ : L → L → Bool),
    (∃ D : GapDatum, IsGapDatum D ∧
      (∃ (P : Type) (_ : PartialOrder P) (_ : Finite P), Nonempty (D.M ≃o LowerSet P)) ∧
      ∃ instL : Lattice (GapLat D), IsGapLat D instL ∧ IsGapIso L δ D instL) →
    GapRealizable L δ

end ISP
