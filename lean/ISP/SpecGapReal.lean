import ISP.SpecFunctor
import ISP.SpecGapEx
import ISP.Spec16

/-!
# Lean statements: realization of the gap assignments of Corollary 9.2(a), (b) and Examples 9.3, 9.4

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4, Section 9 "Finite
lattices": Corollary 9.2 (`cor:gapcases`), "The following assignments are realized by quasinilpotent operators on
`ℓ²`", items (a) and the first assignment of (b), and the sentence after Example 9.4 (`ex:sixteen`): "By Theorem 9.1
both assignments are realized by quasinilpotent operators, and as `2³` is distributive the proof does not use [LG26]".

These are the cases whose gap data have a distributive lattice `M` (`M = 2²` for Corollary 9.2(a) and the first
assignment of (b), `M = 2³` for Examples 9.3 and 9.4), so they follow from Theorem 9.1 (iii) ⇒ (i) for gap data whose
lattice `M` is distributive (`stmt_thm_gap_iii_i_dist`, `ISP/SpecGenPosDist.lean`). They are stated relative to the
named premise `stmt_A5_exists` of the record (the construction of [10], `ISP/Spec16.lean`).

* `stmt_gapcases_a_real` (**Corollary 9.2(a)**): the pentagon `N₅` with `b ⊖ a` one-dimensional and the other gaps
  infinite-dimensional (`n5Assign`).
* `stmt_gapcases_b_real` (**Corollary 9.2(b)**, first assignment): the lattice `Lat6` of two incomparable two-element
  chains with both middle gaps one-dimensional and the other gaps infinite-dimensional (`lat6Both`).
* `stmt_ex_H2_real` (**Example 9.3**): `H₂ = L(M; k, κ)` for the datum `gapH2` on `2³`, with its assignment.
* `stmt_ex_sixteen_real` (**Example 9.4**): `L(M; k, κ)` for the datum `gap16` on `2³`, with its assignment.

Encoding choices (in addition to `ISP/SpecFunctor.lean` and `ISP/SpecGapEx.lean`).
* "Realized by a quasinilpotent operator on `ℓ²`" is `GapRealizable L δ` (`ISP/SpecFunctor.lean`): a quasinilpotent
  `T` on `ℓ²` and an order isomorphism `L ≃o Lat T` carrying `δ` to the gap dimensions (`1` or `∞`).
* For Examples 9.3 and 9.4 the lattice is `L(M; k, κ)` itself (`GapLat D` with any lattice structure whose order is
  `gapLE D`, `IsGapLat`) with its assignment `gapAssign`, as in `ISP/SpecGapEx.lean`; by `stmt_ex_H2_gap`, `H₂` is
  also the twisted doubling `2³[h2C; h2R]` of `ISP/Spec18.lean`.
-/

namespace ISP

/-- **Corollary 9.2(a)** (`cor:gapcases`), relative to `stmt_A5_exists`: the pentagon `{0 < a < b < 1, 0 < c < 1}`
with the gap `b ⊖ a` one-dimensional and all other gaps infinite-dimensional is realized by a quasinilpotent operator
on `ℓ²`. -/
def stmt_gapcases_a_real : Prop :=
  stmt_A5_exists → GapRealizable N5 n5Assign

/-- **Corollary 9.2(b)** (`cor:gapcases`), first assignment, relative to `stmt_A5_exists`: the lattice
`{0 < a < b < 1, 0 < c < d < 1}` (`a, b` incomparable to `c, d`) with `b ⊖ a` and `d ⊖ c` one-dimensional and all other
gaps infinite-dimensional is realized by a quasinilpotent operator on `ℓ²`. -/
def stmt_gapcases_b_real : Prop :=
  stmt_A5_exists → GapRealizable Lat6 lat6Both

/-- **Example 9.3** (`ex:H2`), relative to `stmt_A5_exists`: `H₂ = L(M; k, κ)`, with its assignment, is realized by a
quasinilpotent operator on `ℓ²`. -/
def stmt_ex_H2_real : Prop :=
  stmt_A5_exists → ∀ instL : Lattice (GapLat gapH2), IsGapLat gapH2 instL →
    @GapRealizable (GapLat gapH2) instL gapAssign

/-- **Example 9.4** (`ex:sixteen`), relative to `stmt_A5_exists`: the sixteen-element lattice `L(M; k, κ)`, with its
assignment, is realized by a quasinilpotent operator on `ℓ²`. -/
def stmt_ex_sixteen_real : Prop :=
  stmt_A5_exists → ∀ instL : Lattice (GapLat gap16), IsGapLat gap16 instL →
    @GapRealizable (GapLat gap16) instL gapAssign

end ISP
