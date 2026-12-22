import FinInv.Spec

/-!
# Lean statement: Theorem 6.1 (`thm:several`) for the functor of gap data (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Section 6,
Theorem 6.1 (`thm:several`), for the functor `F` of gap data `(k_μ, κ_μ)_{μ ∈ Λ}` ((3.2), `eq:F`); by (3.3)
(`eq:LF`), `L(F) ≅ L(M; (k_μ, κ_μ)_{μ ∈ Λ})`.

* `stmt_thm_several`: let `T` be a bounded operator on a separable Hilbert space `H` with `σ(T) = Σ`, `m ↦ H_m` an
  isomorphism of the finite lattice `M` onto `Lat T` with infinite-dimensional gaps, and `T − λ` in general position
  for every `λ ∈ Σ` (the conclusions of Theorem 4.1 for `ℋ' = 0`). Let `(k_μ, κ_μ)_{μ ∈ Λ}` be gap data on `M` with
  `k_μ(0) = 0` (so `F(0) = 0`) and `Λ ⊆ Σ` (so all eigenvalues of `z` on the modules `F(m)` lie in `Σ`). Then there is a
  separable Hilbert space `𝓡 ⊆ H`, continuously included, with `T 𝓡 ⊆ 𝓡`, such that `T|_𝓡` is bounded and
  (a) there is an isomorphism of `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` onto `Lat(T|_𝓡)` under which `𝓛` with first coordinate
  `m` has the closure `H_m` in `H`;
  (b) a cover `𝓛 ⋖ 𝓛'` of `Lat(T|_𝓡)` has a one-dimensional gap on which `T` acts as `μ` exactly when it is a unit
  step `(m, i) ⋖ (m, i + 1_μ)`, and an infinite-dimensional gap when the first coordinates differ; for `ζ ∉ Σ` every
  `𝓛 ∈ Lat(T|_𝓡)` has `(T − ζ)𝓛 = 𝓛`, and for `ζ ∈ Σ` and `𝓛 ⊂ 𝓛'` with different closures in `H` the operator
  induced by `T − ζ` on `𝓛'/𝓛` is not surjective.

Encoding choices (in addition to `FinInv/Spec.lean` and `ISP/SpecFunctor.lean`).
* As in `ISP.stmt_thm_functor_gap`, "a Hilbert space `𝓡 ⊆ H`, continuously included, with `T 𝓡 ⊆ 𝓡`" is a Hilbert
  space `R` with a bounded injective `X : R → H` (the inclusion) and a bounded `S : R → R` with `X S = T X`
  (so `S = T|_𝓡`).
* `L(F)` is replaced by `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` (`GLat D`, ordered by `gLE`, `FinInv/Spec.lean`), and the
  isomorphism is an order isomorphism `φ : Lat S ≃o GLat D`.
* (b), gaps: for a cover `L ⋖ L'` of `Lat S` and `μ ∈ ℂ`, "the gap `L' ⊖ L` is one-dimensional and `(S − μ)L' ⊆ L`"
  holds iff `φ L'` arises from `φ L` by adding `1` at the coordinate `μ ∈ Λ` (the form of `IsGapLabel` and
  `IsGLatIso`); if the first coordinates of `φ L` and `φ L'` differ, the gap is infinite-dimensional.
* (b), spectrum: "`T − ζ` is invertible on every quotient `𝓛'/𝓛`" for `ζ ∉ Σ` is stated as `(S − ζ)L = L` for every
  `L ∈ Lat S` (from which the paper derives it, `S − ζ` being injective); for `ζ ∈ Σ`, "the operator induced on
  `𝓛'/𝓛` is not surjective" is `L' ⊄ (S − ζ)L' + L`, for `L ≤ L'` with different first coordinates.
* "`T|_𝓡` is bounded" is built into `S : R →L[ℂ] R`; `𝓡` separable is `SeparableSpace R`. Part (c) of the theorem
  (the polynomial `Q`) is not stated; the proof of Theorem A does not use it (it is used for Theorem B).
* "`k_μ(0) = 0`" is `D.k μ ⊥ = 0` for `μ ∈ Λ`; "`Λ ⊆ Σ`" is `↑D.Λ ⊆ Sig`. This is slightly stronger than the
  condition of the paper (a `μ ∈ Λ` with `k_μ ≡ 0` gives no eigenvalue and can be deleted from `Λ` without changing
  `F`). Compactness and connectedness of `Σ` are not assumed (Section 6 does not use them), and `H` is any separable
  Hilbert space.
* The module isomorphism `𝓛(m, U')/𝓛(m, U) ≅ U'/U` of (b) is stated for covers (where `U'/U` is one-dimensional), and
  the infinite dimension of `𝓛'/𝓛` for different closures is stated for covers; this is what the proof of Theorem A
  uses.
* `H` and `R` are in `Type` (as `ℓ²` and the lattice `M`), as in Theorem A.
-/

namespace FinInv

open ISP

/-- **Theorem 6.1** (`thm:several`) **for the functor of gap data**: for `T` as in Theorem 4.1 (with `ℋ' = 0`) on a
separable Hilbert space and gap data `(k_μ, κ_μ)_{μ ∈ Λ}` on `M` with `k_μ(0) = 0` and `Λ ⊆ Σ`, there is a Hilbert space
`𝓡 ⊆ H`, continuously included and invariant under `T`, with `Lat(T|_𝓡) ≅ L(M; (k_μ, κ_μ)_{μ ∈ Λ})` such that
`𝓛 ↦ (m, i)` has closure `H_m`, the gaps are one-dimensional with eigenvalue `μ` for the unit steps at `μ` and
infinite-dimensional between different first coordinates, `(T − ζ)𝓛 = 𝓛` for `ζ ∉ Σ`, and `T − ζ` is not surjective
on `𝓛'/𝓛` for `ζ ∈ Σ` when `𝓛, 𝓛'` have different closures. -/
def stmt_thm_several : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (D : GapData) (T : H →L[ℂ] H) (Hm : D.M → Submodule ℂ H) (Sig : Set ℂ),
    IsGapData D → (∀ μ ∈ D.Λ, D.k μ ⊥ = 0) → (↑D.Λ : Set ℂ) ⊆ Sig →
    GPBase T Hm → spectrum ℂ T = Sig → (∀ z ∈ Sig, InGenPos (T - z • (1 : H →L[ℂ] H)) Hm) →
    ∃ (R : Type) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R)
      (X : R →L[ℂ] H) (S : R →L[ℂ] R),
      TopologicalSpace.SeparableSpace R ∧ Function.Injective X ∧ X ∘L S = T ∘L X ∧
      ∃ φ : ↥(Lat S) ≃o GLat D,
        (∀ L : ↥(Lat S),
          ((L : Submodule ℂ R).map (X : R →ₗ[ℂ] H)).topologicalClosure = Hm (φ L).val.1) ∧
        (∀ L L' : ↥(Lat S), L ⋖ L' → ∀ μ : ℂ,
          (Module.finrank ℂ ↥((L' : Submodule ℂ R) ⊓ (L : Submodule ℂ R)ᗮ) = 1 ∧
              ∀ x ∈ (L' : Submodule ℂ R), S x - μ • x ∈ (L : Submodule ℂ R)) ↔
            ∃ h : μ ∈ D.Λ, (φ L).val.1 = (φ L').val.1 ∧ (φ L').val.2 ⟨μ, h⟩ = (φ L).val.2 ⟨μ, h⟩ + 1 ∧
              ∀ ν : D.Λ, ν ≠ ⟨μ, h⟩ → (φ L').val.2 ν = (φ L).val.2 ν) ∧
        (∀ L L' : ↥(Lat S), L ⋖ L' → (φ L).val.1 ≠ (φ L').val.1 →
          ¬ FiniteDimensional ℂ ↥((L' : Submodule ℂ R) ⊓ (L : Submodule ℂ R)ᗮ)) ∧
        (∀ ζ ∉ Sig, ∀ L : ↥(Lat S),
          (L : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = L) ∧
        ∀ ζ ∈ Sig, ∀ L L' : ↥(Lat S), L ≤ L' → (φ L).val.1 ≠ (φ L').val.1 →
          ¬ (L' : Submodule ℂ R) ≤
            (L' : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ (L : Submodule ℂ R)

end FinInv
