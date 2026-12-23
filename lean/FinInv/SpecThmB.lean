import FinInv.Spec

/-!
# Lean statements: the necessity in Theorem B (`thmB`), and the Riesz decomposition (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Theorem B
(`thmB`, arbitrary spectrum) in the introduction, and the proof of its necessity in Section 7 (`sec:spec`).

* `stmt_thmB_nec`: **Theorem B** (`thmB`), necessity. Let `T` be a bounded operator on a Hilbert space with
  `σ(T) = Σ`, where `Σ` is nonempty and compact, and let `LatL T ≅ (L, t)` for a finite labelled lattice `(L, t)`.
  Then `Σ` has finitely many connected components `Σ_1, …, Σ_c` and `(L, t) ≅ ∏_{i=1}^c (L_i, t_i)`, where for each `i`
  (a) `t_i` is admissible and all its finite labels belong to `Σ_i`, or
  (b) `Σ_i = {ω_i}`, and `L_i` is a chain with at least two elements all of whose covers are `ω_i`-covers.
* `stmt_riesz_split`: the **Riesz decomposition** for a splitting of the spectrum. If `σ(T) = K₁ ∪ K₂` with `K₁`, `K₂`
  nonempty, closed and disjoint, there is a bounded idempotent `P` commuting with `T` such that the restriction of `T`
  to `ran P` has spectrum `K₁` and the restriction of `T` to `ker P` has spectrum `K₂`.
  * This is a textbook theorem of operator theory: `P` is the Riesz projection `(2πi)⁻¹ ∫_Γ (ζ − T)⁻¹ dζ` for a cycle
    `Γ` around `K₁` that separates it from `K₂` (the holomorphic, or Riesz–Dunford, functional calculus).
    Reference: I. Gohberg, S. Goldberg, M. A. Kaashoek, *Classes of Linear Operators*, Vol. I (Operator Theory:
    Advances and Applications 49, Birkhäuser, 1990), chapter "Riesz Projections and Functional Calculus",
    Theorem 2.2 (doi:10.1007/978-3-0348-7509-7_2).
  * It is not in the pinned Mathlib, which has neither the holomorphic functional calculus nor Riesz projections.
    It is proved in `FinInv/RieszMain.lean` (`ThmB.riesz_split`), by area integrals in place of contour integrals.
  * It is not one of the inputs that the paper takes from the literature (such as the construction of Liu and Guo
    behind `ISP.stmt_genpos_exists`). The paper uses it as standard background in the proof of the necessity in
    Theorem B ("Riesz projections").
* The sufficiency in Theorem B is stated in `FinInv/SpecThmBSuff.lean`. It is proved as `ThmB.thmB_suff`, and Theorem B
  as an equivalence is `ThmB.thmB_iff` (`FinInv/ThmBGen.lean`).
* Not stated in this file: the three statements after Theorem B (the space of `T` is separable; `T` can
  be taken on `ℓ²` iff (a) holds for at least one `i`; the case where (b) holds for all `i`).

Encoding choices (in addition to `FinInv/Spec.lean`).
* `H`, `L` and the factors `L_i` are in `Type`, as in Theorem A. "A Hilbert space" is any complex Hilbert space `H`.
* The connected components of `Σ` are listed by `Sg : Fin c → Set ℂ`, injective, such that each `Sg i` is a connected
  component of `Σ` (`connectedComponentIn Sig z` for some `z ∈ Σ`) and every connected component of `Σ` is some `Sg i`.
  So `c` is the number of components, and "finitely many components" is part of the conclusion.
* The product `∏_i (L_i, t_i)` of labelled lattices is the lattice `∀ i : Fin c, L_i` (product order). By
  `Pi.covBy_iff`, a cover of the product changes exactly one coordinate `i`, by a cover `x_i ⋖ x'_i` of `L_i`, and its
  label is `t_i(x_i ⋖ x'_i)`. So `(L, t) ≅ ∏_i (L_i, t_i)` is an order isomorphism `e : L ≃o ∀ i, L_i` such that for
  every cover `x ⋖ y` of `L` and every `i` with `e x i ≠ e y i`, `t x y = t_i (e x i) (e y i)`.
* (a) is `Admissible L_i t_i ∧ FinLabelsIn t_i Σ_i`. (b) is `Σ_i = {ω}`, `L_i` totally ordered, `Nontrivial L_i` (at
  least two elements), and `t_i x y = ω` for every cover `x ⋖ y` of `L_i`.
* In `stmt_riesz_split`, `ran P` and `ker P` are `LinearMap.range P` and `LinearMap.ker P` with the induced norms, and
  "the restriction of `T` to `ran P`" is a bounded operator `T₁` on `ran P` with `T₁ x = T x` for `x ∈ ran P`.
  `T` maps `ran P` and `ker P` into themselves because `P T = T P`. The spectra are taken in the algebras of bounded
  operators on these spaces.
-/

namespace FinInv

open ISP

/-- **Theorem B** (`thmB`), necessity: if `T` is a bounded operator on a Hilbert space with `σ(T) = Σ` (nonempty and
compact) and `LatL T ≅ (L, t)` for a finite labelled lattice `(L, t)`, then `Σ` has finitely many components
`Σ_1, …, Σ_c` and `(L, t) ≅ ∏_i (L_i, t_i)`, where each `(L_i, t_i)` satisfies (a) or (b). -/
def stmt_thmB_nec : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
    Sig.Nonempty → IsCompact Sig → spectrum ℂ T = Sig → IsLatL T L t →
    ∃ (c : ℕ) (Sg : Fin c → Set ℂ),
      Function.Injective Sg ∧ (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) ∧
      (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) ∧
      ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
        ∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
          ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)

/-- **The Riesz decomposition** (textbook): if `σ(T) = K₁ ∪ K₂` with `K₁`, `K₂` nonempty, closed and
disjoint, there is a bounded idempotent `P` commuting with `T` such that `T|_{ran P}` has spectrum `K₁` and
`T|_{ker P}` has spectrum `K₂`. -/
def stmt_riesz_split : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (K₁ K₂ : Set ℂ),
    K₁.Nonempty → K₂.Nonempty → IsClosed K₁ → IsClosed K₂ → Disjoint K₁ K₂ → spectrum ℂ T = K₁ ∪ K₂ →
    ∃ P : H →L[ℂ] H, P * P = P ∧ P * T = T * P ∧
      (∃ T₁ : ↥(LinearMap.range (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.range (P : H →ₗ[ℂ] H)),
        (∀ x : ↥(LinearMap.range (P : H →ₗ[ℂ] H)), (T₁ x : H) = T (x : H)) ∧ spectrum ℂ T₁ = K₁) ∧
      ∃ T₂ : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.ker (P : H →ₗ[ℂ] H)),
        (∀ x : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)), (T₂ x : H) = T (x : H)) ∧ spectrum ℂ T₂ = K₂

end FinInv
