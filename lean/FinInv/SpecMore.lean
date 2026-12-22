import FinInv.Spec

/-!
# Lean statements: `eq:res`, Remark 2.3, and the general position facts of §5 (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295). Numbers and
LaTeX labels refer to that paper.

* `stmt_eq_res`: the display `eq:res` (2.1): if `Lat T` is finite, `ζ ∉ σ(T)` and `N ∈ Lat T`, then `(T − ζ)N = N`.
* `stmt_rem_hyper`: **Remark 2.3** (`rem:hyper`): if `Lat T` is finite, every `N ∈ Lat T` is invariant under every
  bounded operator `A` that commutes with `T`.
* `stmt_eq_TinvH`: the display `eq:TinvH` (5.1), together with the sentence after it that it holds for the powers of
  `T`: `T^{-n} ℋ_m = ℋ_m` and `\overline{T^n ℋ_m} = ℋ_m`.
* `stmt_TinvH_inj`: the sentence after `eq:TinvH`: `T` and `T_m^*` are injective.
* `stmt_lem_genposeq_iff`: **Lemma 5.1** (`lem:genposeq`).
* `stmt_lem_codim_ops`: **Lemma 5.2** (`lem:codim`).

Encoding choices (in addition to those of `FinInv/Spec.lean`).
* `T − ζ` is `T - ζ • 1`; `(T − ζ)N` is `N.map (T - ζ • 1)`. "`A` commutes with `T`" is `A * T = T * A`.
* The setting of §5 (first paragraph): `M` is a finite lattice with at least two elements, `m ↦ ℋ_m` is an
  isomorphism of `M` onto `Lat T`, and all gaps are infinite-dimensional. This is `ISP.GPBase T Hm` (with
  `Hm m = ℋ_m`), as in `stmt_thm_base0`. The paper also assumes that `ℋ` is separable; this follows from the other
  assumptions (Lemma 2.1 and Proposition 2.2), and it is omitted.
* `T^{-n} ℋ_m` is `(Hm m).comap (T ^ n)`; "`\overline{T^n ℋ_m} = ℋ_m`" is
  `((Hm m).map (T ^ n)).topologicalClosure = Hm m`. `T ℋ + ℋ_d` is `range T ⊔ Hm d`.
* `P_m` is the orthogonal projection onto `ℋ_m` and `T_m = T|_{ℋ_m}`, so `T_m^* g = P_m T^* g` for `g ∈ ℋ_m`.
  "`T_m^*` is injective" is: `g ∈ ℋ_m` and `T^* g ∈ ℋ_m^⊥` imply `g = 0`. "`P_c a ∈ ran T_c^*`" is: some `g ∈ ℋ_c`
  has `T^* g - a ∈ ℋ_c^⊥`; the set `{a ∈ ℋ_d^⊥ : P_c a ∈ ran T_c^*}` is `ISP.adjRangeIn T (Hm c) (Hm d)`.
* "`T` is in general position" is `ISP.InGenPos T Hm` (`ℋ_c ⊄ T ℋ + ℋ_d` whenever `c ≰ d`), and "`W` has infinite
  codimension in `K`" is `ISP.InfCodimIn W K` (no finite-dimensional `G` has `K ⊆ W + G`), as in the Lean record of
  "Attainable lattices after a counterexample to the invariant subspace problem".
-/

namespace FinInv

open ISP

universe u

/-- The display `eq:res` (2.1): if `Lat T` is finite, `ζ ∉ σ(T)` and `N ∈ Lat T`, then `(T − ζ)N = N`. -/
def stmt_eq_res : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite → ∀ ζ : ℂ, ζ ∉ spectrum ℂ T → ∀ N ∈ Lat T,
      N.map ((T - ζ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) = N

/-- **Remark 2.3** (`rem:hyper`): if `Lat T` is finite, then every `N ∈ Lat T` is invariant under every bounded operator
`A` that commutes with `T`. -/
def stmt_rem_hyper : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite → ∀ A : H →L[ℂ] H, A * T = T * A → ∀ N ∈ Lat T, ∀ x ∈ N, A x ∈ N

/-- The display `eq:TinvH` (5.1), also for the powers of `T`: in the setting of §5, `T^{-n} ℋ_m = ℋ_m` and
`\overline{T^n ℋ_m} = ℋ_m` for every `m ∈ M` and `n ≥ 0`. -/
def stmt_eq_TinvH : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H),
    GPBase T Hm → ∀ (m : M) (n : ℕ),
      (Hm m).comap ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) = Hm m ∧
      ((Hm m).map ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m

/-- After `eq:TinvH`: in the setting of §5, `T` is injective, and `T_m^*` is injective for every `m ∈ M`
(`g ∈ ℋ_m` and `T_m^* g = P_m T^* g = 0` imply `g = 0`). -/
def stmt_TinvH_inj : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H),
    GPBase T Hm →
      Function.Injective T ∧ ∀ m : M, ∀ g ∈ Hm m, ContinuousLinearMap.adjoint T g ∈ (Hm m)ᗮ → g = 0

/-- **Lemma 5.1** (`lem:genposeq`): in the setting of §5, let `c, d ∈ M`. Then `ℋ_c ⊆ T ℋ + ℋ_d` if and only if
`P_c a ∈ ran T_c^*` for all `a ∈ ℋ_d^⊥`. -/
def stmt_lem_genposeq_iff : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H),
    GPBase T Hm → ∀ c d : M,
      (Hm c ≤ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d ↔
        ∀ a ∈ (Hm d)ᗮ, ∃ g ∈ Hm c, ContinuousLinearMap.adjoint T g - a ∈ (Hm c)ᗮ)

/-- **Lemma 5.2** (`lem:codim`): in the setting of §5, let `T` be in general position and `c ≰ d`. Then
`{x ∈ ℋ_c : x ∈ T ℋ + ℋ_d}` has infinite codimension in `ℋ_c`, and `{a ∈ ℋ_d^⊥ : P_c a ∈ ran T_c^*}` has infinite
codimension in `ℋ_d^⊥`. -/
def stmt_lem_codim_ops : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H),
    GPBase T Hm → InGenPos T Hm → ∀ c d : M, ¬ c ≤ d →
      InfCodimIn (Hm c ⊓ (LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d)) (Hm c) ∧
      InfCodimIn (adjRangeIn T (Hm c) (Hm d)) (Hm d)ᗮ

end FinInv
