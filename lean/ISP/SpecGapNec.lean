import ISP.SpecFunctor

/-!
# Lean statements: Theorem 9.1 (i) ⇒ (ii) (`thm:gappatterns`, version 4; no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4, Section 9 "Finite
lattices", Theorem 9.1 (`thm:gappatterns`): for a finite lattice `L` and an assignment `δ` of `1` or `∞` to its covers,
(i) there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ` to
the gap dimensions; (ii) `δ` is admissible; (iii) `(L, δ) ≅ L(M; k, κ)` for a gap datum. The paper: "The implication
(i) ⇒ (ii) is contained in Theorem 8.1 and Corollary 8.2(a)".

* `stmt_thm_gap_i_ii` (**Theorem 9.1, (i) ⇒ (ii)**): if `(L, δ)` is realized by a quasinilpotent operator on `ℓ²`, then
  `δ` is admissible in the three-condition sense of version 4 (`IsAdmissible3`).

Encoding choices (in addition to `ISP/SpecFunctor.lean` and `ISP/SpecGap.lean`).
* "Realized by a quasinilpotent operator on `ℓ²`" is `GapRealizable L δ` (`ISP/SpecFunctor.lean`): a quasinilpotent
  `T` on `ℓ²` and an order isomorphism `L ≃o Lat T` carrying `δ` to the gap dimensions (`1` or `∞`).
* Admissibility is `IsAdmissible3 L δ` (`ISP/SpecGap.lean`), the conditions (A1)–(A3) of version 4; by
  `stmt_adm_iff_three` it is equivalent to the four conditions `IsAdmissible` of `ISP/Spec18.lean`.
-/

namespace ISP

/-- **Theorem 9.1** (`thm:gappatterns`), **(i) ⇒ (ii)**: if there are a quasinilpotent operator `T` on `ℓ²` and a
lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions, then `δ` is admissible. -/
def stmt_thm_gap_i_ii : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (δ : L → L → Bool),
    GapRealizable L δ → IsAdmissible3 L δ

end ISP
