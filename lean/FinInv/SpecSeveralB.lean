import FinInv.SpecSeveral
import ISP.SpecFunctorB

/-!
# Lean statements: Theorem 6.1 (`thm:several`) with part (b) in full, and Theorem 5.3 (`thm:functor`)
for a single-label gap datum (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Section 5,
Theorem 5.3 (`thm:functor`), and Section 6, Theorem 6.1 (`thm:several`).

* `stmt_thm_several_b`: the conclusion of `stmt_thm_several` (`FinInv/SpecSeveral.lean`) with two more conjuncts, so it
  implies `stmt_thm_several`.
  * The module isomorphisms of (b) for all `𝓛(m, U) ⊆ 𝓛(m, U')`, not only for covers:
    `𝓛(m, U')/𝓛(m, U) ≅ U'/U` as `ℂ[z]`-modules, with `z` acting on the left side as `T`.
  * The infinite dimension of `𝓛'/𝓛` for all `𝓛 ⊆ 𝓛'` in `Lat(T|_𝓡)` with different closures in `H`, not only for
    covers.
  * Part (c) of Theorem 6.1 (the polynomial `Q`) is not stated here; it is in `FinInv/SpecSeveralC.lean`.
* `stmt_thm_functor_single`: Theorem 5.3 for the functor `F` of a single-label gap datum `(M; k, κ)` with `k(0) = 0`
  (`F(m) = ℂ[z]/(z^{k(m)})`, `F(m → m')` multiplication by `z^{e(m, m')}`). For `T` in general position there is a
  separable Hilbert space `𝓡 ⊆ H`, continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, and isomorphisms
  `𝒴_m / 𝒳_m ≅ F(m)`, natural in `m`, under which `T` acts as `z`.
* The paper states Theorems 5.3 and 6.1 for every functor `F : M → Mod` with `F(0) = 0` (in 6.1 with all eigenvalues
  of `z` in `Σ`); the Lean statements cover the functors of gap data only.

Encoding choices (in addition to `FinInv/SpecSeveral.lean`, `ISP/SpecFunctor.lean` and `ISP/SpecFunctorB.lean`).
* `stmt_thm_functor_single` is phrased with the first four conjuncts of `ISP.stmt_thm_functor_gap_b` (`R`, `X`, `S`,
  separability, injectivity, `X S = T X`, `ran T^r ⊆ ran X`) and its generator clause; Theorem 5.3 here has no part
  (a) and no clause on quasinilpotence. The hypotheses are the same:
  `T` in general position for an isomorphism `m ↦ H_m` of `M` onto `Lat T` with infinite-dimensional gaps
  (`GPBase`, `InGenPos`), and `z^r F(m) = 0`, that is `k(m) ≤ r`. The natural isomorphisms are given by generators,
  as in `ISP/SpecFunctorB.lean`, whose module docstring proves the equivalence with natural isomorphisms.
* The submodules `U` of `F(m) = ⊕_{μ ∈ Λ} ℂ[z]/((z − μ)^{k_μ(m)})` correspond to the `(m, i)` of
  `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` by `U = ⊕_μ (z − μ)^{k_μ(m) − i_μ} ℂ[z]/((z − μ)^{k_μ(m)})` ((3.3), `eq:LF`).
  * For `(m, i) ≤ (m, i')`, `i_μ ≤ i'_μ` since `κ_μ(m, m) = 0`, and `U'/U ≅ ⊕_μ ℂ[z]/((z − μ)^{d_μ})` with
    `d_μ = i'_μ − i_μ`.
  * So for `L ≤ L'` in `Lat S` with `φ L = (m, i)` and `φ L' = (m, i')`, the module isomorphism of (b) says that
    `L'/L ≅ ⊕_μ ℂ[z]/((z − μ)^{d_μ})` with `S` acting as `z`.
* This isomorphism is stated through generators `g_μ ∈ L'` (`μ ∈ Λ`):
  1. `L' ⊆ L + Σ_μ span {(S − μ)^a g_μ : a < d_μ}`;
  2. `(S − μ)^{d_μ} g_μ ∈ L`;
  3. the vectors `(S − μ)^a g_μ` (`μ ∈ Λ`, `a < d_μ`) are linearly independent modulo `L`.

  This is equivalent to the existence of a `ℂ[z]`-module isomorphism `Φ : L'/L → ⊕_μ ℂ[z]/((z − μ)^{d_μ})` with `z`
  acting on `L'/L` as `S`.
  * From the generators to `Φ`. By 1 and 3 the classes of the `(S − μ)^a g_μ` form a basis of `L'/L`, and
    `Φ` sends the class of `(S − μ)^a g_μ` to `(z − μ)^a` in the summand `μ`. This defines a linear isomorphism, whose
    image basis is `(z − μ)^a`, `a < d_μ`.
  * `Φ` is `ℂ[z]`-linear. `S (S − μ)^a g_μ = (S − μ)^{a+1} g_μ + μ (S − μ)^a g_μ` corresponds to
    `z (z − μ)^a = (z − μ)^{a+1} + μ (z − μ)^a`, and for `a + 1 = d_μ` both sides of the first term are `0`, by 2.
  * Conversely, let `g_μ ∈ L'` represent `Φ⁻¹` of the unit of the summand `μ`. The classes of the `(S − μ)^a g_μ`
    are then `Φ⁻¹((z − μ)^a)`, which gives 1, 2 and 3.
* The infinite dimension for different closures is `¬ FiniteDimensional (L' ⊖ L)` for `L ≤ L'` in `Lat S` whose
  first coordinates under `φ` differ (by (a), the closures in `H` are `H_m` and `H_{m'}`, and `m ↦ H_m` is injective).
-/

namespace FinInv

open ISP

/-- **Theorem 6.1** (`thm:several`) **for the functor of gap data, with part (b) in full**. The conclusion of
`stmt_thm_several`, and in addition the following.
* For `L ≤ L'` in `Lat(T|_𝓡)` with the same first coordinate `m`, there are generators `g_μ ∈ L'` (`μ ∈ Λ`) that give
  an isomorphism `L'/L ≅ ⊕_μ ℂ[z]/((z − μ)^{i'_μ − i_μ})` of `ℂ[z]`-modules, with `z` acting on `L'/L` as `T`, where
  `φ L = (m, i)` and `φ L' = (m, i')`. This is `𝓛(m, U')/𝓛(m, U) ≅ U'/U`.
* For `L ≤ L'` with different first coordinates, `L'/L` is infinite-dimensional. -/
def stmt_thm_several_b : Prop :=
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
        (∀ ζ ∈ Sig, ∀ L L' : ↥(Lat S), L ≤ L' → (φ L).val.1 ≠ (φ L').val.1 →
          ¬ (L' : Submodule ℂ R) ≤
            (L' : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ (L : Submodule ℂ R)) ∧
        (∀ L L' : ↥(Lat S), L ≤ L' → (φ L).val.1 = (φ L').val.1 →
          ∃ g : D.Λ → R, (∀ μ, g μ ∈ (L' : Submodule ℂ R)) ∧
            (L' : Submodule ℂ R) ≤ (L : Submodule ℂ R) ⊔
              ⨆ μ : D.Λ, Submodule.span ℂ (Set.range fun a : Fin ((φ L').val.2 μ - (φ L).val.2 μ) =>
                ((S - μ.1 • (1 : R →L[ℂ] R)) ^ (a : ℕ)) (g μ)) ∧
            (∀ μ : D.Λ, ((S - μ.1 • (1 : R →L[ℂ] R)) ^ ((φ L').val.2 μ - (φ L).val.2 μ)) (g μ) ∈
              (L : Submodule ℂ R)) ∧
            ∀ coef : ∀ μ : D.Λ, Fin ((φ L').val.2 μ - (φ L).val.2 μ) → ℂ,
              (∑ μ, ∑ a, coef μ a • ((S - μ.1 • (1 : R →L[ℂ] R)) ^ (a : ℕ)) (g μ)) ∈ (L : Submodule ℂ R) →
                coef = 0) ∧
        ∀ L L' : ↥(Lat S), L ≤ L' → (φ L).val.1 ≠ (φ L').val.1 →
          ¬ FiniteDimensional ℂ ↥((L' : Submodule ℂ R) ⊓ (L : Submodule ℂ R)ᗮ)

/-- **Theorem 5.3** (`thm:functor`) **for the functor `F` of a single-label gap datum `(M; k, κ)` with `k(0) = 0`**:
for `T` in general position and `r ≥ 1` with `k(m) ≤ r`, there is a separable Hilbert space `𝓡 ⊆ H`, continuously
included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, and generators `g_m ∈ 𝒴_m` that give isomorphisms
`𝒴_m / 𝒳_m ≅ F(m) = ℂ[z]/(z^{k(m)})`, natural in `m`, under which `T` acts as `z`. Here `𝒳_m` is the closure of
`T^r H_m` in `𝓡` and `𝒴_m = 𝓡 ∩ H_m`. -/
def stmt_thm_functor_single : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (D : GapDatum) (T : H →L[ℂ] H) (Hm : D.M → Submodule ℂ H) (r : ℕ),
    IsGapDatum D → D.k ⊥ = 0 → GPBase T Hm → InGenPos T Hm → 1 ≤ r → (∀ m, D.k m ≤ r) →
    ∃ (R : Type) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R)
      (X : R →L[ℂ] H) (S : R →L[ℂ] R),
      TopologicalSpace.SeparableSpace R ∧ Function.Injective X ∧ X ∘L S = T ∘L X ∧
      LinearMap.range ((T ^ r : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ LinearMap.range (X : R →ₗ[ℂ] H) ∧
      ∃ g : D.M → R, ∀ m : D.M,
        g m ∈ funY X (Hm m) ∧
        funY X (Hm m) ≤
          funX X T r (Hm m) ⊔ Submodule.span ℂ (Set.range fun a : Fin (D.k m) => (S ^ (a : ℕ)) (g m)) ∧
        (S ^ D.k m) (g m) ∈ funX X T r (Hm m) ∧
        (∀ c : Fin (D.k m) → ℂ, ∑ a, c a • (S ^ (a : ℕ)) (g m) ∈ funX X T r (Hm m) → c = 0) ∧
        ∀ m' : D.M, m ≤ m' → g m - (S ^ (gapE D m m').toNat) (g m') ∈ funX X T r (Hm m')

end FinInv
