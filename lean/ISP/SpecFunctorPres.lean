import ISP.FunctorStep1
import ISP.SpecGap

/-!
# A presentation lemma for Theorem 9.8 (`thm:functor`): the functor of a gap datum

Step 1 of the proof of Theorem 9.8 presents `F` as a quotient of a free module: `V` has the basis `z^a X_i`
(`i < p`, `a ≤ n`, the paper's `r` being `n + 1`) with `z^{n+1} = 0` (`Vsp p n`, `zop`), `X_i` is placed at
`c_i ∈ M \ {0}`, `V_m` is spanned by the `z^a X_i` with `c_i ≤ m` (`Vm c m`), and `F(m) = V_m / N_m` for
`z`-invariant subspaces `N_m ⊆ V_m`, increasing in `m`. The construction of Steps 2–6 uses only these properties and
gives `Lat(T|_𝓡) ≅ {(m, W) : W z-invariant, N_m ⊆ W ⊆ V_m}`, ordered by `m ≤ m'` and `W ⊆ W'` (`PresLat`, `presLE`);
the closed invariant subspace belonging to `(m, W)` has `dim (L ⊖ 𝒳_m) = dim W - dim N_m`.

`stmt_gap_presentation`: for a gap datum `(M; k, κ)` with `k(0) = 0` and `k ≤ n + 1` there is such a presentation
whose `PresLat` is isomorphic to `L(M; k, κ)` (`GapLat`, `gapLE`) over `M`, with `(m, W) ↦ (m, dim W - dim N_m)`
(for the functor of the datum, `V_m / N_m ≅ ℂ[z]/(z^{k(m)})` and the `z`-invariant `W` correspond to the submodules
`(z^{k(m) - i})`, `0 ≤ i ≤ k(m)`). It is proved as `ISP.gap_presentation` (`ISP/FunctorGlueA.lean`–`FunctorGlueC.lean`),
and `ISP.Functor.thm_functor_gap_of_pres` (`ISP/FunctorMain.lean`) derives `stmt_thm_functor_gap` from it.

The definitions `Vsp`, `zop` and `Vm` used here are those of `ISP/FunctorStep1.lean`.
-/

namespace ISP
namespace Functor

/-- `{(m, W)}`: `W` a `z`-invariant subspace of `V` with `N_m ⊆ W ⊆ V_m`. -/
def PresLat {M : Type*} [LE M] {p n : ℕ} (c : Fin p → M) (N : M → Submodule ℂ (Vsp p n)) : Type _ :=
  {mW : M × Submodule ℂ (Vsp p n) // N mW.1 ≤ mW.2 ∧ mW.2 ≤ Vm c mW.1 ∧ ∀ s ∈ mW.2, zop p n s ∈ mW.2}

/-- The order of `PresLat`: `(m, W) ≤ (m', W')` iff `m ≤ m'` and `W ⊆ W'`. -/
def presLE {M : Type*} [LE M] {p n : ℕ} (c : Fin p → M) (N : M → Submodule ℂ (Vsp p n))
    (u v : PresLat c N) : Prop :=
  u.val.1 ≤ v.val.1 ∧ u.val.2 ≤ v.val.2

/-- **A presentation of the functor of a gap datum**: for a gap datum `(M; k, κ)` with `k(0) = 0` and `k ≤ n + 1`
there are generators `c_i ≠ 0` (`i < p`) and `z`-invariant subspaces `N_m ⊆ V_m`, increasing in `m`, and an
isomorphism `ψ` of `PresLat` onto `L(M; k, κ)` over `M` with `ψ (m, W) = (m, dim W - dim N_m)`. -/
def stmt_gap_presentation : Prop :=
  ∀ (D : GapDatum), IsGapDatum D → D.k ⊥ = 0 → ∀ n : ℕ, (∀ m, D.k m ≤ n + 1) →
    ∃ (p : ℕ) (c : Fin p → D.M) (N : D.M → Submodule ℂ (Vsp p n)),
      (∀ i, c i ≠ ⊥) ∧ (∀ m, N m ≤ Vm c m) ∧ (∀ m, ∀ s ∈ N m, zop p n s ∈ N m) ∧ Monotone N ∧
      ∃ ψ : PresLat c N ≃ GapLat D,
        (∀ u v, presLE c N u v ↔ gapLE D (ψ u) (ψ v)) ∧
        ∀ u, (ψ u).val.1 = u.val.1 ∧
          Module.finrank ℂ ↥u.val.2 = Module.finrank ℂ ↥(N u.val.1) + (ψ u).val.2

end Functor
end ISP
