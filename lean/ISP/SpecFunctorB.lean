import ISP.SpecFunctor

/-!
# Lean statement: Theorem 9.8 (`thm:functor`) for the functor of a gap datum, with part (b)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
10.5281/zenodo.25511091), Section 9 "Finite lattices", subsection "Realizing functors", Theorem 9.8 (`thm:functor`).

* `stmt_thm_functor_gap_b`: Theorem 9.8 for the functor `F` of a gap datum `(M; k, κ)` with `k(0) = 0`, including
  part (b): there are isomorphisms `𝒴_m / 𝒳_m ≅ F(m)` of `ℂ[z]`-modules, natural in `m ∈ M`, under which `T` acts as
  `z`. Its conclusion is the conclusion of `stmt_thm_functor_gap` (`ISP/SpecFunctor.lean`) with one more conjunct,
  so it implies `stmt_thm_functor_gap`.

Encoding choices (in addition to those of `ISP/SpecFunctor.lean`).
* The functor of the gap datum is `F(m) = ℂ[z]/(z^{k(m)})`, and for `m ≤ m'` the map `F(m → m')` is multiplication by
  `z^{e(m, m')}`, `e(m, m') = k(m') − k(m) + κ(m, m')` (`gapE`, `ISP/SpecGap.lean`). The exponent is written
  `(gapE D m m').toNat`; for `m ≤ m'`, `0 ≤ gapE D m m'` (`stmt_gap_functor`).
* `T` acts on `𝒴_m / 𝒳_m` through `S = T|_𝓡`. `S` leaves `𝒴_m` and `𝒳_m` invariant (from `X S = T X`; they are also
  the elements of `Lat S` with coordinates `(m, k(m))` and `(m, 0)`).
* Part (b) is stated through generators. There are `g_m ∈ 𝒴_m` (`m ∈ M`) such that
  1. `𝒴_m ⊆ 𝒳_m + span {S^a g_m : a < k(m)}`;
  2. `S^{k(m)} g_m ∈ 𝒳_m`;
  3. the vectors `S^a g_m`, `a < k(m)`, are linearly independent modulo `𝒳_m`;
  4. `g_m − S^{e(m, m')} g_{m'} ∈ 𝒳_{m'}` for `m ≤ m'`.

  This is equivalent to the existence of `ℂ[z]`-module isomorphisms `Φ_m : 𝒴_m / 𝒳_m → F(m)`, with `z` acting on the
  left side as `S`, natural in `m`. Write `[y]` for the class of `y ∈ 𝒴_m` in `𝒴_m / 𝒳_m`.
  * From the generators to `Φ`. By 1 and 3 the classes `[S^a g_m]`, `a < k(m)`, form a basis of `𝒴_m / 𝒳_m`, and
    `Φ_m [S^a g_m] = z^a` defines a linear isomorphism onto `F(m)`, whose basis is `1, z, …, z^{k(m)−1}`.
    * `Φ_m` intertwines `S` and `z`: for `a + 1 < k(m)` both sides send `[S^a g_m]` to `z^{a+1}`, and for
      `a + 1 = k(m)` both give `0`, by 2.
    * Naturality. Let `m ≤ m'`, `e = e(m, m')`, and `a < k(m)`. Applying `S^a`, which preserves `𝒳_{m'}`, to 4 shows
      that `S^a g_m − S^{a+e} g_{m'} ∈ 𝒳_{m'}`.
    * So the map `𝒴_m / 𝒳_m → 𝒴_{m'} / 𝒳_{m'}` induced by the inclusion sends `[S^a g_m]` to `[S^{a+e} g_{m'}]`.
      `Φ_{m'}` sends this to `z^{a+e}`: if `a + e ≥ k(m')`, then `S^{a+e} g_{m'} ∈ 𝒳_{m'}` by 2 and the `S`-invariance
      of `𝒳_{m'}`, and `z^{a+e} = 0` in `F(m')`. And `F(m → m')` sends `z^a` to `z^{a+e}` as well.
  * From `Φ` to the generators. Let `g_m ∈ 𝒴_m` represent `Φ_m⁻¹(1)`.
    * Then `[S^a g_m] = Φ_m⁻¹(z^a)`, which gives 1, 2 (as `z^{k(m)} = 0` in `F(m)`) and 3.
    * Naturality applied to `1 ∈ F(m)` gives `[g_m] = Φ_{m'}⁻¹(z^e) = [S^e g_{m'}]` in `𝒴_{m'} / 𝒳_{m'}`, which is 4.
  * The isomorphism `φ` and the `Φ_m` are given by separate existential statements, but nothing is lost: the second
    coordinate of `φ L` is `dim (L ⊖ 𝒳_m)`, a submodule of `F(m)` is determined by its dimension, and so `φ` is the
    map induced by the `Φ_m`.
* A dimension-and-cyclicity form ("`𝒴_m / 𝒳_m` is `S`-cyclic of dimension `k(m)`") would determine each `F(m)` only
  up to isomorphism, and not the maps `F(m → m')`; clause 4 records the naturality.
-/

namespace ISP

universe u

/-- **Theorem 9.8** (`thm:functor`) **for the functor `F` of a gap datum `(M; k, κ)` with `k(0) = 0`, including part
(b)**. The conclusion of `stmt_thm_functor_gap`, and in addition generators `g_m ∈ 𝒴_m` that give isomorphisms
`𝒴_m / 𝒳_m ≅ F(m) = ℂ[z]/(z^{k(m)})`, natural in `m`, under which `T` acts as `z`: the classes of `S^a g_m`,
`a < k(m)`, form a basis of `𝒴_m / 𝒳_m`, `S^{k(m)} g_m ∈ 𝒳_m`, and `g_m ≡ S^{e(m, m')} g_{m'}` modulo `𝒳_{m'}` for
`m ≤ m'` (see the module docstring for the equivalence with natural isomorphisms). -/
def stmt_thm_functor_gap_b : Prop :=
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
      (∃ φ : ↥(Lat S) ≃ GapLat D,
        (∀ L L' : ↥(Lat S), L ≤ L' ↔ gapLE D (φ L) (φ L')) ∧
        (∀ L : ↥(Lat S), funX X T r (Hm (φ L).val.1) ≤ L.val ∧ L.val ≤ funY X (Hm (φ L).val.1) ∧
          HasDim (L.val ⊓ (funX X T r (Hm (φ L).val.1))ᗮ) ((φ L).val.2 : ℕ∞)) ∧
        ∀ L L' : ↥(Lat S), IsCoverIn S L.val L'.val →
          ((φ L).val.1 = (φ L').val.1 → HasDim (L'.val ⊓ L.valᗮ) 1) ∧
          ((φ L).val.1 ≠ (φ L').val.1 → HasDim (L'.val ⊓ L.valᗮ) ⊤)) ∧
      ∃ g : D.M → R, ∀ m : D.M,
        g m ∈ funY X (Hm m) ∧
        funY X (Hm m) ≤
          funX X T r (Hm m) ⊔ Submodule.span ℂ (Set.range fun a : Fin (D.k m) => (S ^ (a : ℕ)) (g m)) ∧
        (S ^ D.k m) (g m) ∈ funX X T r (Hm m) ∧
        (∀ c : Fin (D.k m) → ℂ, ∑ a, c a • (S ^ (a : ℕ)) (g m) ∈ funX X T r (Hm m) → c = 0) ∧
        ∀ m' : D.M, m ≤ m' → g m - (S ^ (gapE D m m').toNat) (g m') ∈ funX X T r (Hm m')

end ISP
