import FinInv.SpecThmB

/-!
# Lean statements: the sufficiency in Theorem B (`thmB`), and the finite-dimensional case (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Theorem B
(`thmB`, arbitrary spectrum) and the paragraph after it, and the proof of the sufficiency in Section 7 (`sec:spec`).

* `stmt_thmB_suff`: **Theorem B**, sufficiency. Let `Σ` be nonempty and compact with finitely many connected
  components `Σ_1, …, Σ_c`, and let `(L, t) ≅ ∏_i (L_i, t_i)`, where for each `i`
  (a) `t_i` is admissible and all its finite labels belong to `Σ_i`, or
  (b) `Σ_i = {ω_i}`, and `L_i` is a chain with at least two elements all of whose covers are `ω_i`-covers.
  Then there is a bounded operator `T` on a Hilbert space with `σ(T) = Σ` and `LatL T ≅ (L, t)`.
* `stmt_thmB_suff_one`: the same, under the additional hypothesis that (a) holds for at most one `i` and (b) for all
  other `i`. This is the case of the paper's induction in which no factor (a) is added to an operator `T' ≠ 0`: the
  induction can start from the factor (a) (Theorem A) and add the factors (b) one at a time, since the paper's
  Case (b) uses only `ω_i ∉ σ(T')` and not the choice of the component containing the farthest point `a`.
* `stmt_thmB_fd`: the **finite-dimensional case**, both directions. This is the result of Brickman and Fillmore
  [BF67] (L. Brickman and P. A. Fillmore, The invariant subspace lattice of a linear transformation, Canad. J. Math.
  19 (1967), 810–822), to which the paragraph after Theorem B reduces Theorem B when (b) holds for all `i`.
  Let `Σ` be nonempty and finite and `(L, t)` a finite labelled lattice. There are a finite-dimensional Hilbert space
  `H` and an operator `T` on `H` with `σ(T) = Σ` and `LatL T ≅ (L, t)` if and only if `(L, t)` is the product of
  chains, one for each `ω ∈ Σ`, each with at least two elements, all of whose covers are `ω`-covers.
* Proved: `stmt_thmB_suff` is `ThmB.thmB_suff`, and Theorem B as an equivalence is `ThmB.thmB_iff`
  (`FinInv/ThmBGen.lean`), by Theorem 4.1 in full (`thm_base`, `FinInv/Base0Main.lean`). `stmt_thmB_suff_one` is
  `thmB_suff_one` (`FinInv/Base0Use.lean`), and `stmt_thmB_fd` is `ThmB.thmB_fd` (`FinInv/ThmBSuffMain.lean`).
* Not stated in this file: the three statements after Theorem B (the space of `T` is separable; `T` can be taken on `ℓ²`
  iff (a) holds for at least one `i`; the space is finite-dimensional if (b) holds for all `i`). The necessity in
  Theorem B is `stmt_thmB_nec` (`FinInv/SpecThmB.lean`).

Encoding choices (in addition to `FinInv/Spec.lean` and `FinInv/SpecThmB.lean`).
* The hypothesis of `stmt_thmB_suff` is the conclusion of `stmt_thmB_nec`, with the same encoding.
  * The components of `Σ` are listed by an injective `Sg : Fin c → Set ℂ` of sets `connectedComponentIn Sig z`,
    `z ∈ Σ`, that contains every component.
  * `(L, t) ≅ ∏_i (L_i, t_i)` is an order isomorphism `e : L ≃o ∀ i, L_i` under which a cover of `L` whose image
    changes the coordinate `i` has the label `t_i` of that coordinate's cover.
  * (a) is `Admissible L_i t_i ∧ FinLabelsIn t_i Σ_i`. (b) is `Σ_i = {ω}`, `L_i` totally ordered, `Nontrivial L_i`,
    and every cover of `L_i` has the label `ω`.
* "There is a bounded operator `T` on a Hilbert space" is `∃ H : Type` (a complex Hilbert space) and `T : H →L[ℂ] H`.
* In `stmt_thmB_suff_one`, "(a) holds for at most one `i` and (b) for all other `i`" is: (a) or (b) holds for every
  `i`, and (b) holds for `i` or for `j` whenever `i ≠ j`. (a) and (b) exclude each other, since a chain all of whose
  covers have finite labels violates (L1).
* In `stmt_thmB_fd`, the eigenvalues are listed by an injective `ω : Fin c → ℂ` with range `Σ`, and the `i`-th factor
  is a chain of `ω i`-covers. "A finite-dimensional Hilbert space" is `∃ H : Type` with `FiniteDimensional ℂ H`.
-/

namespace FinInv

open ISP

/-- **Theorem B** (`thmB`), sufficiency: if `Σ` (nonempty and compact) has finitely many components `Σ_1, …, Σ_c` and
`(L, t) ≅ ∏_i (L_i, t_i)`, where each `(L_i, t_i)` satisfies (a) or (b), then there is a bounded operator `T` on a
Hilbert space with `σ(T) = Σ` and `LatL T ≅ (L, t)`. -/
def stmt_thmB_suff : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
    Sig.Nonempty → IsCompact Sig →
    (∃ (c : ℕ) (Sg : Fin c → Set ℂ),
      Function.Injective Sg ∧ (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) ∧
      (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) ∧
      ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
        ∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
          ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (T : H →L[ℂ] H),
      spectrum ℂ T = Sig ∧ IsLatL T L t

/-- **Theorem B**, sufficiency, when (a) holds for at most one factor and (b) for all other factors. -/
def stmt_thmB_suff_one : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
    Sig.Nonempty → IsCompact Sig →
    (∃ (c : ℕ) (Sg : Fin c → Set ℂ),
      Function.Injective Sg ∧ (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) ∧
      (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) ∧
      ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
        (∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
          ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) ∧
        ∀ i j, i ≠ j →
          (∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) ∨
          (∃ ω : ℂ, Sg j = {ω} ∧ (∀ x y : Li j, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li j) ∧
            ∀ x y : Li j, x ⋖ y → ti j x y = (ω : WithTop ℂ))) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (T : H →L[ℂ] H),
      spectrum ℂ T = Sig ∧ IsLatL T L t

/-- **The finite-dimensional case** [BF67]: for `Σ` nonempty and finite and a finite labelled lattice `(L, t)`, there
are a finite-dimensional Hilbert space `H` and `T` on `H` with `σ(T) = Σ` and `LatL T ≅ (L, t)` if and only if
`(L, t)` is the product of chains, one for each `ω ∈ Σ`, with at least two elements and only `ω`-covers. -/
def stmt_thmB_fd : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
    Sig.Nonempty → Sig.Finite →
    ((∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (_ : FiniteDimensional ℂ H) (T : H →L[ℂ] H), spectrum ℂ T = Sig ∧ IsLatL T L t) ↔
      ∃ (c : ℕ) (ω : Fin c → ℂ), Function.Injective ω ∧ Set.range ω = Sig ∧
        ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
          (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
          (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
          ∀ i, (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω i : WithTop ℂ))

end FinInv
