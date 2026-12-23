import ISP.SpecGenPos
import ISP.SpecGap

/-!
# Lean statements: Theorem 9.8 (`thm:functor`) for the functor of a gap datum, and Theorem 9.1 (iii) ⇒ (i)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
10.5281/zenodo.25511091), Section 9 "Finite lattices": the subsection "Realizing functors" (Theorem 9.8,
`thm:functor`), and the proof of (iii) ⇒ (i) in Theorem 9.1 (`thm:gappatterns`) after it.

* `stmt_thm_functor_gap` (**Theorem 9.8 for the functor of a gap datum with `k(0) = 0`**): part (a), and the last
  two sentences of the theorem ("Hence `Lat(T|_𝓡) ≅ L(F)`", with the gap dimensions for uniserial values), where
  `L(F) ≅ L(M; k, κ)` as stated after `eq:gapdatum` (`stmt_gap_functor`). It is stated for a bounded `T` (`GPBase`),
  with "`T|_𝓡` is quasinilpotent" in the form "if `T` is quasinilpotent, so is `T|_𝓡`": quasinilpotence of `T` is
  used in the proof only for this clause (Step 3), and the theorem as stated in the paper follows at once.
* `stmt_genpos_exists`: the input of the proof of (iii) ⇒ (i) taken from Lemma 9.7: for every finite lattice `M`
  with at least two elements there is a quasinilpotent operator on `ℓ²` in general position, with lattice isomorphic
  to `M` and only infinite-dimensional gaps. Lemma 9.7(b) proves this by the construction of [LG26] with one more
  bound on its parameters. It is proved in `ISP/GenPosExists.lean` (`ISP.genpos_exists`), by a different argument. Some
  statements of this record have it as an explicit hypothesis.
* `stmt_thm_gap_iii_i` (**Theorem 9.1, (iii) ⇒ (i)**): if `(L, δ) ≅ L(M; k, κ)` for a gap datum, then there are a
  quasinilpotent `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` carrying `δ` to the gap dimensions.

Encoding choices (in addition to `ISP/SpecGenPos.lean` and `ISP/SpecGap.lean`).
* The functor `F` of the datum is not encoded separately: `L(F)` is replaced by `L(M; k, κ)` (`GapLat D` with the
  order `gapLE D`) through the correspondence `(m, U) ↦ (m, dim U)` of `stmt_gap_functor`.
* "A Hilbert space `𝓡 ⊆ H`, continuously included, with `T 𝓡 ⊆ 𝓡`" is a Hilbert space `R` with a bounded injective
  `X : R → H` (the inclusion) and a bounded `S : R → R` with `X S = T X` (so `S = T|_𝓡`); "`T^r H ⊆ 𝓡`" is
  `ran T^r ⊆ ran X`.
* `𝒴_m = 𝓡 ∩ H_m` is `funY X H_m = X⁻¹(H_m)`, and `𝒳_m`, the closure of `T^r H_m` in `𝓡`, is `funX X T r H_m`, the
  closure in `R` of `X⁻¹(T^r H_m)`.
* "`F(0) = 0`" is `D.k ⊥ = 0`; "`z^r F(m) = 0` for all `m`" is `D.k m ≤ r` for all `m`.
* The paper's standing hypotheses of the subsection "General position" are `GPSetting T Hm` (`T` quasinilpotent,
  `m ↦ H_m` an isomorphism of `M` onto `Lat T`, all gaps infinite-dimensional, `|M| ≥ 2`), on a separable `H`;
  `stmt_thm_functor_gap` assumes `GPBase T Hm` (the same without quasinilpotence).
* "`Lat(T|_𝓡) ≅ L(M; k, κ)`" is a bijection `φ : Lat S ≃ GapLat D` with `L ≤ L' ↔ gapLE D (φ L) (φ L')`; the closed
  invariant subspace `L` with `φ L = (m, i)` lies between `𝒳_m` and `𝒴_m`, and `L ⊖ 𝒳_m` has dimension `i` (the
  submodule `L / 𝒳_m` of `𝒴_m / 𝒳_m ≅ F(m)` has dimension `i`).
* "The gaps `(m, U) ⋖ (m, U')` are one-dimensional and all other gaps are infinite-dimensional" is: for a covering
  pair `L ⊂ L'` of `Lat S`, `L' ⊖ L` has dimension `1` if `φ L` and `φ L'` have the same first coordinate and
  dimension `∞` otherwise (`HasDim`, `ISP/Spec7.lean`).
* In Theorem 9.1 (i), "a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions" is an order
  isomorphism `e : L ≃o Lat T` such that for every cover `a ⋖ b` of `L`, `e b ⊖ e a` has dimension `1` if
  `δ a b = true` and `∞` otherwise.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- `𝒴 = 𝓡 ∩ N` for `𝓡 ⊆ H` included by `X`, as a subspace of `R`: `X⁻¹(N)`. -/
def funY (X : R →L[ℂ] H) (N : Submodule ℂ H) : Submodule ℂ R :=
  N.comap (X : R →ₗ[ℂ] H)

/-- `𝒳`, the closure of `T^r N` in `𝓡` (for `𝓡 ⊆ H` included by `X`), as a subspace of `R`: the closure in `R` of
`X⁻¹(T^r N)`. -/
noncomputable def funX (X : R →L[ℂ] H) (T : H →L[ℂ] H) (r : ℕ) (N : Submodule ℂ H) : Submodule ℂ R :=
  ((N.map ((T ^ r : H →L[ℂ] H) : H →ₗ[ℂ] H)).comap (X : R →ₗ[ℂ] H)).topologicalClosure

end Defs

/-- **Theorem 9.8** (`thm:functor`) **for the functor `F` of a gap datum `(M; k, κ)` with `k(0) = 0`**: let `T` be an
operator on a separable Hilbert space `H` in general position for an isomorphism `m ↦ H_m` of `M` onto `Lat T` with
only infinite-dimensional gaps, and let `r ≥ 1` with `z^r F(m) = 0` for all `m`. There is a Hilbert space `𝓡 ⊆ H`,
continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, such that `T|_𝓡` is quasinilpotent if `T` is, and:
(a) `Lat(T|_𝓡)` is the disjoint union over `m ∈ M` of the sets of closed invariant `𝓛` with `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m`, and
the closure of such an `𝓛` in `H` is `H_m`;
hence `Lat(T|_𝓡) ≅ L(F) ≅ L(M; k, κ)`, the gaps `(m, U) ⋖ (m, U')` are one-dimensional and all other gaps are
infinite-dimensional. (`𝓡` is separable.) Part (b) of the theorem (the natural isomorphisms `𝒴_m / 𝒳_m ≅ F(m)` under
which `T` acts as `z`) is not stated as such; its content enters through `dim (𝓛 ⊖ 𝒳_m) = i` for the subspace
`𝓛` with `φ 𝓛 = (m, i)`. -/
def stmt_thm_functor_gap : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (D : GapDatum) (T : H →L[ℂ] H) (Hm : D.M → Submodule ℂ H) (r : ℕ),
    IsGapDatum D → D.k ⊥ = 0 → GPBase T Hm → InGenPos T Hm → 1 ≤ r → (∀ m, D.k m ≤ r) →
    ∃ (R : Type u) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R)
      (X : R →L[ℂ] H) (S : R →L[ℂ] R),
      TopologicalSpace.SeparableSpace R ∧ Function.Injective X ∧ X ∘L S = T ∘L X ∧
      LinearMap.range ((T ^ r : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ LinearMap.range (X : R →ₗ[ℂ] H) ∧
      (spectralRadius ℂ T = 0 → spectralRadius ℂ S = 0) ∧
      (∀ L ∈ Lat S, ∃! m : D.M, funX X T r (Hm m) ≤ L ∧ L ≤ funY X (Hm m)) ∧
      (∀ (m : D.M) (L : Submodule ℂ R), L ∈ Lat S → funX X T r (Hm m) ≤ L → L ≤ funY X (Hm m) →
        (L.map (X : R →ₗ[ℂ] H)).topologicalClosure = Hm m) ∧
      ∃ φ : ↥(Lat S) ≃ GapLat D,
        (∀ L L' : ↥(Lat S), L ≤ L' ↔ gapLE D (φ L) (φ L')) ∧
        (∀ L : ↥(Lat S), funX X T r (Hm (φ L).val.1) ≤ L.val ∧ L.val ≤ funY X (Hm (φ L).val.1) ∧
          HasDim (L.val ⊓ (funX X T r (Hm (φ L).val.1))ᗮ) ((φ L).val.2 : ℕ∞)) ∧
        ∀ L L' : ↥(Lat S), IsCoverIn S L.val L'.val →
          ((φ L).val.1 = (φ L').val.1 → HasDim (L'.val ⊓ L.valᗮ) 1) ∧
          ((φ L).val.1 ≠ (φ L').val.1 → HasDim (L'.val ⊓ L.valᗮ) ⊤)

/-- The input from Lemma 9.7 used in the proof of Theorem 9.1 (iii) ⇒ (i) (proved in `ISP/GenPosExists.lean`): for
every finite lattice `M` with at least two elements there are a quasinilpotent operator `T` on `ℓ²` and an isomorphism
`m ↦ H_m` of `M` onto `Lat T` with only infinite-dimensional gaps, for which `T` is in general position. -/
def stmt_genpos_exists : Prop :=
  ∀ (M : Type) [Lattice M] [BoundedOrder M] [Fintype M], (⊥ : M) ≠ ⊤ →
    ∃ (T : ell2 →L[ℂ] ell2) (Hm : M → Submodule ℂ ell2), GPSetting T Hm ∧ InGenPos T Hm

/-- Item (i) of Theorem 9.1 for `(L, δ)`: there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism
of `L` onto `Lat T` that carries `δ` to the gap dimensions. -/
def GapRealizable (L : Type) [Lattice L] (δ : L → L → Bool) : Prop :=
  ∃ (T : ell2 →L[ℂ] ell2) (e : L ≃o ↥(Lat T)), spectralRadius ℂ T = 0 ∧
    ∀ a b : L, a ⋖ b →
      HasDim ((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ) (if δ a b then 1 else ⊤)

/-- **Theorem 9.1** (`thm:gappatterns`), **(iii) ⇒ (i)**: if `(L, δ)` is isomorphic to `L(M; k, κ)` for a gap
datum `(M; k, κ)`, then there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism of `L` onto
`Lat T` that carries `δ` to the gap dimensions. -/
def stmt_thm_gap_iii_i : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (δ : L → L → Bool),
    (∃ D : GapDatum, IsGapDatum D ∧ ∃ instL : Lattice (GapLat D), IsGapLat D instL ∧ IsGapIso L δ D instL) →
    GapRealizable L δ

end ISP
