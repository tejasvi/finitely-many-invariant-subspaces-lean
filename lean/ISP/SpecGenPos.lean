import ISP.Spec3

/-!
# Lean statements: general position (the section "Finite lattices", first part)

Paper: version 4, Section 9 "Finite lattices", the subsection "General position". Standing hypotheses there: `T` is a
quasinilpotent operator, `M` is a finite lattice with at least two elements, `m ↦ H_m` is an isomorphism of `M` onto
`Lat T`, and all gaps of `Lat T` are infinite-dimensional (`GPSetting`). The display `eq:TinvH` and Lemmas
`lem:genposeq` and `lem:codim` do not use quasinilpotence, and they are stated for a bounded `T` under the remaining
hypotheses (`GPBase`). `P_m` is the orthogonal projection onto `H_m` and `T_m = T|_{H_m}`.

* `stmt_genpos_TinvH` (the display `eq:TinvH`, for the powers of `T` as well): `T^{-n} H_m = H_m` and `T^n H_m` is
  dense in `H_m`.
* `stmt_lem_genposeq` (**Lemma** `lem:genposeq`).
* `stmt_fw71` (the fact from [FW71] used in the proof of `lem:codim`): an operator range of finite codimension is
  closed.
* `stmt_lem_codim` (**Lemma** `lem:codim`).
* `stmt_lem_genpos_a` (**Lemma** `lem:genpos`(a), first sentence): a quasinilpotent operator realizing a finite
  nonempty poset `P`, with only infinite-dimensional gaps, is in general position (for `M = O(P)`, the down-sets of
  `P`, and `H_S = K_S`).

Encoding choices (in addition to `ISP/Spec.lean`, `ISP/Spec2.lean`, `ISP/Spec3.lean`).
* `M` is a type with `[Lattice M] [BoundedOrder M] [Finite M]`; "`m ↦ H_m` is an isomorphism of `M` onto `Lat T`" is
  an order isomorphism `e : M ≃o ↥(Lat T)` with `e m = H_m`. "All gaps are infinite-dimensional" is: for every covering
  pair `L ⊂ L'` of `Lat T` (`IsCoverIn`), `L' ⊖ L` is infinite-dimensional.
* `T H + H_d` is `range T ⊔ H_d`; `T^{-1} H_m` is `H_m.comap T`; "`T H_m` is dense in `H_m`" is
  `(H_m.map T).topologicalClosure = H_m`.
* As in `ISP/Spec3.lean`, `P_c a ∈ ran T_c^*` is stated as: some `g ∈ H_c` has `T^* g - a ∈ H_c^⊥` (for `g ∈ H_c`,
  `T_c^* g = P_c T^* g`). The set `{a ∈ H_d^⊥ : P_c a ∈ ran T_c^*}` is `adjRangeIn T H_c H_d`.
* "A bounded `Z : H_c → H_d^⊥` with `(I - P_d)|_{H_c} = Z T_c`" is stated with a bounded `Z` on `H` (for instance
  `Z P_c`) whose values lie in `H_d^⊥` and with `x - Z (T x) ∈ H_d` for `x ∈ H_c`; together these say
  `Z (T x) = (I - P_d) x`. "`‖P_c y‖ ≤ C ‖T^* y‖`" is stated as `|⟨x, y⟩| ≤ C ‖x‖ ‖T^* y‖` for all `x ∈ H_c`
  (the supremum over unit vectors `x ∈ H_c` of `|⟨x, y⟩|` is `‖P_c y‖`).
* "`W` has infinite codimension in `K`" (`InfCodimIn W K`): no finite-dimensional `G` has `K ⊆ W + G`.
* `Realizes`, `sumSub` (`K_S`) are those of `ISP/Spec3.lean`; the down-sets of `P` form Mathlib's `LowerSet P`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T` is in general position for `m ↦ H_m`: `H_c ⊄ T H + H_d` whenever `c ≰ d`. -/
def InGenPos {M : Type*} [PartialOrder M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) : Prop :=
  ∀ c d : M, ¬ c ≤ d → ¬ Hm c ≤ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d

/-- The standing hypotheses of the subsection "General position" without quasinilpotence: `m ↦ H_m` is an isomorphism
of the lattice `M` onto `Lat T` (for a bounded `T`), all gaps of `Lat T` are infinite-dimensional, and `M` has at least
two elements. -/
structure GPBase {M : Type*} [Lattice M] [BoundedOrder M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) : Prop where
  iso : ∃ e : M ≃o ↥(Lat T), ∀ m, ((e m : ↥(Lat T)) : Submodule ℂ H) = Hm m
  gaps : ∀ L L' : Submodule ℂ H, IsCoverIn T L L' → ¬ FiniteDimensional ℂ ↥(L' ⊓ Lᗮ)
  nontriv : (⊥ : M) ≠ ⊤

/-- The standing hypotheses of the subsection "General position": `GPBase` and `T` quasinilpotent. -/
structure GPSetting {M : Type*} [Lattice M] [BoundedOrder M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) : Prop
    extends GPBase T Hm where
  qn : spectralRadius ℂ T = 0

/-- `W` has infinite codimension in `K`: there is no finite-dimensional `G` with `K ⊆ W + G`. -/
def InfCodimIn (W K : Submodule ℂ H) : Prop :=
  ∀ G : Submodule ℂ H, FiniteDimensional ℂ ↥G → ¬ K ≤ W ⊔ G

variable [CompleteSpace H]

/-- `{a ∈ H_d^⊥ : P_c a ∈ ran T_c^*}`, with `P_c a ∈ ran T_c^*` stated as: some `g ∈ H_c` has `T^* g - a ∈ H_c^⊥`. -/
def adjRangeIn (T : H →L[ℂ] H) (Hc Hd : Submodule ℂ H) : Submodule ℂ H where
  carrier := {a | a ∈ Hdᗮ ∧ ∃ g ∈ Hc, ContinuousLinearMap.adjoint T g - a ∈ Hcᗮ}
  zero_mem' := ⟨Hdᗮ.zero_mem, 0, Hc.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, g, hg, hga⟩ ⟨hb, g', hg', hgb⟩
    refine ⟨Hdᗮ.add_mem ha hb, g + g', Hc.add_mem hg hg', ?_⟩
    have e : ContinuousLinearMap.adjoint T (g + g') - (a + b) =
        (ContinuousLinearMap.adjoint T g - a) + (ContinuousLinearMap.adjoint T g' - b) := by
      rw [map_add]; abel
    rw [e]
    exact Hcᗮ.add_mem hga hgb
  smul_mem' := by
    rintro c a ⟨ha, g, hg, hga⟩
    refine ⟨Hdᗮ.smul_mem c ha, c • g, Hc.smul_mem c hg, ?_⟩
    rw [map_smul, ← smul_sub]
    exact Hcᗮ.smul_mem c hga

end Defs

/-- The display `eq:TinvH`, for all powers of `T`: under the hypotheses of the subsection other than quasinilpotence
(`GPBase`), `T^{-n} H_m = H_m` and `T^n H_m` is dense in `H_m`, for every `m ∈ M` and `n ≥ 0`. -/
def stmt_genpos_TinvH : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type u) [Lattice M] [BoundedOrder M] [Finite M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H),
    GPBase T Hm → ∀ (m : M) (n : ℕ),
      (Hm m).comap ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) = Hm m ∧
      ((Hm m).map ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m

/-- **Lemma** `lem:genposeq` (under `GPBase`): let `c ≰ d`, and suppose that `H_c ⊆ T H + H_d` or that
`P_c a ∈ ran T_c^*` for all `a ∈ H_d^⊥`. Then both hold, there is a bounded `Z : H_c → H_d^⊥` with
`(I - P_d)|_{H_c} = Z T_c`, and there is a constant `C` with `‖P_c y‖ ≤ C ‖T^* y‖` for all `y ∈ H_d^⊥`. -/
def stmt_lem_genposeq : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type u) [Lattice M] [BoundedOrder M] [Finite M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H),
    GPBase T Hm → ∀ c d : M, ¬ c ≤ d →
      (Hm c ≤ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d ∨ (Hm d)ᗮ ≤ adjRangeIn T (Hm c) (Hm d)) →
      Hm c ≤ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d ∧ (Hm d)ᗮ ≤ adjRangeIn T (Hm c) (Hm d) ∧
      (∃ Z : H →L[ℂ] H, (∀ x, Z x ∈ (Hm d)ᗮ) ∧ ∀ x ∈ Hm c, x - Z (T x) ∈ Hm d) ∧
      ∃ C : ℝ, ∀ y ∈ (Hm d)ᗮ, ∀ x ∈ Hm c, ‖⟪x, y⟫_ℂ‖ ≤ C * ‖x‖ * ‖ContinuousLinearMap.adjoint T y‖

/-- The fact from [FW71] used in the proof of `lem:codim`: an operator range of finite codimension is closed. For a
bounded `A : E → F` between Hilbert spaces and a finite-dimensional `G ⊆ F` with `ran A + G = F`, `ran A` is closed. -/
def stmt_fw71 : Prop :=
  ∀ (E F : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (A : E →L[ℂ] F) (G : Submodule ℂ F),
    FiniteDimensional ℂ ↥G → LinearMap.range (A : E →ₗ[ℂ] F) ⊔ G = ⊤ →
      IsClosed (LinearMap.range (A : E →ₗ[ℂ] F) : Set F)

/-- **Lemma** `lem:codim` (under `GPBase`): let `T` be in general position and `c ≰ d`. Then
`{x ∈ H_c : x ∈ T H + H_d}` has infinite codimension in `H_c`, and `{a ∈ H_d^⊥ : P_c a ∈ ran T_c^*}` has infinite
codimension in `H_d^⊥`. -/
def stmt_lem_codim : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type u) [Lattice M] [BoundedOrder M] [Finite M] (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H),
    GPBase T Hm → InGenPos T Hm → ∀ c d : M, ¬ c ≤ d →
      InfCodimIn (Hm c ⊓ (LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d)) (Hm c) ∧
      InfCodimIn (adjRangeIn T (Hm c) (Hm d)) (Hm d)ᗮ

/-- **Lemma** `lem:genpos`(a), first sentence: let `P` be a finite nonempty poset. If `T` realizes `P` (through
subspaces `K_q`), is quasinilpotent and has only infinite-dimensional gaps, then `T` is in general position for the
isomorphism `S ↦ K_S` of the lattice of down-sets of `P` onto `Lat T`. -/
def stmt_lem_genpos_a : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Type u) [PartialOrder P] [Finite P] [Nonempty P] (T : H →L[ℂ] H) (K : P → Submodule ℂ H),
    Realizes T K → spectralRadius ℂ T = 0 →
    (∀ L L' : Submodule ℂ H, IsCoverIn T L L' → ¬ FiniteDimensional ℂ ↥(L' ⊓ Lᗮ)) →
      InGenPos T (fun S : LowerSet P => sumSub K (S : Set P))

end ISP
