import ISP.SpecFunctor

/-!
# Lean statements: the realization of functors `F : M → Mod`, for every functor with `F(0) = 0` (no proofs)

Papers.
* [Ops] T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Section 5
  `sec:ranges`, Theorem 5.3 (`thm:functor`).
* [Att] "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
  10.5281/zenodo.25511091), Section 9 "Finite lattices", subsection "Realizing functors", Theorem 9.8 (`thm:functor`).

What is stated.
* `stmt_thm_functor_all`: **Theorem 5.3 of [Ops]**. Let `T` be in general position on a separable `H` for an isomorphism
  `m ↦ H_m` of the finite lattice `M`, which has at least two elements, onto `Lat T`, with only infinite-dimensional
  gaps. Let `F : M → Mod` be a functor with `F(0) = 0`, and let `r ≥ 1` satisfy `z^r F(m) = 0` for all `m`. Then there
  is a separable Hilbert space `𝓡 ⊆ H`, continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, and there are
  isomorphisms `𝒴_m / 𝒳_m ≅ F(m)`, natural in `m`, under which `T` acts as `z`. Here `𝒳_m` is the closure of `T^r H_m`
  in `𝓡`, and `𝒴_m = 𝓡 ∩ H_m`.
* `stmt_thm_functor_all_lat`: **Theorem 9.8 of [Att]** in full, for `T` as in Theorem 5.3 of [Ops]. The conclusion is
  that of `stmt_thm_functor_all` for one space `𝓡` and one family of isomorphisms, and in addition:
  * `T|_𝓡` is quasinilpotent if `T` is;
  * part (a): each `𝓛 ∈ Lat(T|_𝓡)` satisfies `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m` for exactly one `m`, and the closure of such an `𝓛` in
    `H` is `H_m`;
  * `Lat(T|_𝓡) ≅ L(F)`, where `𝓛` corresponds to `(m, U)` if `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m` and `U ⊆ F(m)` is the image of `𝓛 / 𝒳_m`;
  * the gap dimensions.

  It implies `stmt_thm_functor_all`, by omitting conjuncts.

Encoding choices (in addition to those of `ISP/SpecGenPos.lean` and `ISP/SpecFunctor.lean`).
* `Mod` is the category of finite-dimensional `ℂ[z]`-modules, and `M` is a category with one morphism `m → m'` for each
  pair `m ≤ m'`. A functor `F : M → Mod` is a `ModFunctor M`: finite-dimensional complex vector spaces `F.obj m` with
  linear operators `F.z m`, and linear maps `F.map h : F.obj m → F.obj m'` for `h : m ≤ m'` that commute with `z`, with
  the two functor laws. The spaces `F.obj m` are types in a fixed universe with their own instances, which are fields of
  the structure. No module structure over the polynomial ring is used: a `ℂ[z]`-module is a complex vector space with
  an operator, a submodule is a `z`-invariant subspace, and a module map is a linear map that commutes with `z`.
* "`F(0) = 0`" is the hypothesis `Subsingleton (F.obj ⊥)`. It is a hypothesis of the theorems, as in the papers, and
  not a field of `ModFunctor`, because the papers define `L(F)` for every functor `F`.
* "`z^r F(m) = 0`" is `F.z m ^ r = 0`, a power in the ring of endomorphisms of `F.obj m`.
* `𝓡`, `X`, `S` are as in `ISP/SpecFunctor.lean`: `R` is a Hilbert space, `X : R → H` is bounded and injective (the
  inclusion), and `S : R → R` is bounded with `X S = T X` (the restriction `T|_𝓡`). `funY X H_m` is `𝒴_m` and
  `funX X T r H_m` is `𝒳_m`, both as subspaces of `R`. These facts about `R`, `X`, `S` are bundled in `IsRangeOf`.
* `𝒴_m / 𝒳_m` is the quotient `FunQuot X T r (H_m)` of the vector space `𝒴_m` by its subspace `𝒳_m ∩ 𝒴_m`, which is
  `𝒳_m`, because the conclusion contains `𝒳_m ⊆ 𝒴_m`. `funCls X T r (H_m) y hy` is the class of `y`, where `hy` is the
  proof of `y ∈ 𝒴_m`. The isomorphisms are a family of linear equivalences `Φ m : 𝒴_m / 𝒳_m ≃ F(m)`.
* `IsFunctorIso` says on representatives that `Φ` is an isomorphism of functors:
  1. `Φ_m [S y] = z Φ_m [y]` for `y ∈ 𝒴_m`;
  2. `Φ_{m'} [y] = F(m → m') Φ_m [y]` for `m ≤ m'` and `y ∈ 𝒴_m`.

  In these formulas the memberships `S y ∈ 𝒴_m` and `y ∈ 𝒴_{m'}` are hypotheses. The conclusion contains that they
  always hold: `𝒳_m, 𝒴_m ∈ Lat S`, and `𝒴_m ⊆ 𝒴_{m'}` for `m ≤ m'`. The operator induced by `S` on `𝒴_m / 𝒳_m` and
  the map `𝒴_m / 𝒳_m → 𝒴_{m'} / 𝒳_{m'}` induced by the inclusion are not given names. By 1 and 2 they are carried to `z`
  and to `F(m → m')`.
* `L(F) = {(m, U) : m ∈ M, U a submodule of F(m)}` is the type `FunLat F` of pairs, and its order
  "`(m, U) ≤ (m', U')` if and only if `m ≤ m'` and `F(m → m') U ⊆ U'`" is the relation `funLatLE F`.
  "`Lat(T|_𝓡) ≅ L(F)`" is a bijection `φ` from `Lat S` onto `FunLat F` with `L ≤ L'` if and only if
  `funLatLE F (φ L) (φ L')`. So `funLatLE F` is a lattice order whenever the theorem applies; that `L(F)` is a lattice
  for every `F` is not stated here.
* The dimension of a gap `L ⊆ L'` is the dimension of `L' ⊖ L`, as in the other files (`HasDim`, `ISP/Spec7.lean`).

Differences from the papers. All of them make the statements stronger, or are choices of form.
* [Att] assumes that `T` is quasinilpotent, from the subsection "General position" to the end of Section 9. [Ops] does
  not. As in `stmt_thm_functor_gap`, `T` is any bounded operator with `GPBase T Hm`, and quasinilpotence occurs only in
  "if `T` is quasinilpotent, so is `T|_𝓡`".
* In [Att] the modules in `mod` are those on which `z` is nilpotent; in [Ops] `Mod` contains all finite-dimensional
  `ℂ[z]`-modules. The hypothesis `z^r F(m) = 0` makes `z` nilpotent, so both give the same functors here.
* [Att] does not say that `𝓡` is separable in the theorem, but only after it. [Ops] does.
* The isomorphism of `Lat(T|_𝓡)` with `L(F)` is stated with its description by the maps `Φ_m`. In [Att] the theorem says
  only that the two lattices are isomorphic, and the description is in the proof (Step 6).
* [Att] states the gap dimensions for uniserial `F(m)`. Here they are stated for every `F`: for `L ⊆ L'` in `Lat S` that
  belong to `(m, U)` and `(m', U')`, the dimension of `L' ⊖ L` is `dim U' - dim U` if `m = m'`, and it is infinite if
  `m ≠ m'`. If `L ⊂ L'` is a covering pair with `m = m'`, the dimension is `1`. This holds without "uniserial", because
  `z` has an eigenvector in every nonzero quotient of submodules of `F(m)`.

What is not stated.
* The construction of `𝓡` (the map `Θ` and the quotient norm), and the remark that the rates in it depend on the choices
  made before.
* The existence of operators `T` in general position, and Theorem 6.1 of [Ops] (several eigenvalues).
* The relation of `L(F)` to the lattices `L(M; k, κ)` of gap data; see `stmt_gap_functor` (`ISP/SpecGap.lean`) and
  `stmt_thm_functor_gap_b` (`ISP/SpecFunctorB.lean`) for the functors of gap data.
-/

namespace ISP

universe u v w

/-- A functor from the poset `M` to finite-dimensional `ℂ[z]`-modules: spaces `F(m)` with an operator `z`, and linear
maps `F(m → m')` for `m ≤ m'` that commute with `z`, with `F(m → m) = 1` and
`F(m' → m'') F(m → m') = F(m → m'')`. -/
structure ModFunctor (M : Type w) [PartialOrder M] where
  /-- The space `F(m)`. -/
  obj : M → Type v
  [grp : ∀ m, AddCommGroup (obj m)]
  [mod : ∀ m, Module ℂ (obj m)]
  [fin : ∀ m, FiniteDimensional ℂ (obj m)]
  /-- The action of `z` on `F(m)`. -/
  z : ∀ m, Module.End ℂ (obj m)
  /-- The map `F(m → m')`. -/
  map : ∀ {m m' : M}, m ≤ m' → obj m →ₗ[ℂ] obj m'
  map_z : ∀ {m m' : M} (h : m ≤ m') (v : obj m), map h (z m v) = z m' (map h v)
  map_id : ∀ (m : M) (v : obj m), map (le_refl m) v = v
  map_comp : ∀ {m m' m'' : M} (h : m ≤ m') (h' : m' ≤ m'') (v : obj m), map h' (map h v) = map (h.trans h') v

attribute [instance] ModFunctor.grp ModFunctor.mod ModFunctor.fin

/-- `L(F)`: the pairs `(m, U)` of an element `m` of `M` and a submodule `U` of `F(m)`. -/
def FunLat {M : Type w} [PartialOrder M] (F : ModFunctor.{v} M) : Type (max v w) :=
  Σ m : M, {U : Submodule ℂ (F.obj m) // ∀ v ∈ U, F.z m v ∈ U}

/-- The order of `L(F)`: `(m, U) ≤ (m', U')` if and only if `m ≤ m'` and `F(m → m') U ⊆ U'`. -/
def funLatLE {M : Type w} [PartialOrder M] (F : ModFunctor.{v} M) (p q : FunLat F) : Prop :=
  ∃ h : p.1 ≤ q.1, p.2.val.map (F.map h) ≤ q.2.val

section Defs

variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The quotient `𝒴 / 𝒳` for the subspace `N` of `H`: `𝒴 = 𝓡 ∩ N`, and `𝒳` is the closure of `T^r N` in `𝓡`. -/
abbrev FunQuot (X : R →L[ℂ] H) (T : H →L[ℂ] H) (r : ℕ) (N : Submodule ℂ H) : Type _ :=
  ↥(funY X N) ⧸ (funX X T r N).submoduleOf (funY X N)

/-- The class in `𝒴 / 𝒳` of a vector `y ∈ 𝒴`. -/
noncomputable def funCls (X : R →L[ℂ] H) (T : H →L[ℂ] H) (r : ℕ) (N : Submodule ℂ H) (y : R) (hy : y ∈ funY X N) :
    FunQuot X T r N :=
  Submodule.Quotient.mk ⟨y, hy⟩

/-- `𝓡 ⊆ H`, included by the bounded map `X`, contains `T^r H` and is invariant under `T`, with `S = T|_𝓡`; the spaces
`𝒳_m ⊆ 𝒴_m` are closed and invariant under `S`, and `𝒴_m` increases with `m`. -/
structure IsRangeOf {M : Type*} [PartialOrder M] (X : R →L[ℂ] H) (S : R →L[ℂ] R) (T : H →L[ℂ] H)
    (Hm : M → Submodule ℂ H) (r : ℕ) : Prop where
  inj : Function.Injective X
  comm : X ∘L S = T ∘L X
  range_le : LinearMap.range ((T ^ r : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ LinearMap.range (X : R →ₗ[ℂ] H)
  funX_le : ∀ m, funX X T r (Hm m) ≤ funY X (Hm m)
  funX_mem : ∀ m, funX X T r (Hm m) ∈ Lat S
  funY_mem : ∀ m, funY X (Hm m) ∈ Lat S
  funY_mono : ∀ m m' : M, m ≤ m' → funY X (Hm m) ≤ funY X (Hm m')

/-- The linear isomorphisms `Φ_m : 𝒴_m / 𝒳_m ≅ F(m)` carry the action of `S` to `z`, and they are natural in `m`. -/
structure IsFunctorIso {M : Type*} [PartialOrder M] (F : ModFunctor M) (X : R →L[ℂ] H) (S : R →L[ℂ] R)
    (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (r : ℕ) (Φ : ∀ m, FunQuot X T r (Hm m) ≃ₗ[ℂ] F.obj m) : Prop where
  map_z : ∀ (m : M) (y : R) (hy : y ∈ funY X (Hm m)) (hSy : S y ∈ funY X (Hm m)),
    Φ m (funCls X T r (Hm m) (S y) hSy) = F.z m (Φ m (funCls X T r (Hm m) y hy))
  natural : ∀ (m m' : M) (h : m ≤ m') (y : R) (hy : y ∈ funY X (Hm m)) (hy' : y ∈ funY X (Hm m')),
    Φ m' (funCls X T r (Hm m') y hy') = F.map h (Φ m (funCls X T r (Hm m) y hy))

end Defs

/-- **Theorem 5.3** (`thm:functor`) of "Operators with finitely many invariant subspaces": let `T` be in general
position, let `F : M → Mod` be a functor with `F(0) = 0`, and let `r ≥ 1` satisfy `z^r F(m) = 0` for all `m`. There is a
separable Hilbert space `𝓡 ⊆ H`, continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, and there are isomorphisms
`𝒴_m / 𝒳_m ≅ F(m)`, natural in `m ∈ M`, under which `T` acts as `z`. -/
def stmt_thm_functor_all : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (M : Type w) [Lattice M] [BoundedOrder M] [Fintype M]
    (F : ModFunctor.{v} M) (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (r : ℕ),
    GPBase T Hm → InGenPos T Hm → Subsingleton (F.obj ⊥) → 1 ≤ r → (∀ m, F.z m ^ r = 0) →
    ∃ (R : Type u) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R)
      (X : R →L[ℂ] H) (S : R →L[ℂ] R) (Φ : ∀ m, FunQuot X T r (Hm m) ≃ₗ[ℂ] F.obj m),
      TopologicalSpace.SeparableSpace R ∧ IsRangeOf X S T Hm r ∧ IsFunctorIso F X S T Hm r Φ

/-- **Theorem 9.8** (`thm:functor`) of "Attainable lattices after a counterexample to the invariant subspace problem",
for every functor `F : M → Mod` with `F(0) = 0`: the space `𝓡` and the isomorphisms `Φ_m : 𝒴_m / 𝒳_m ≅ F(m)` of
`stmt_thm_functor_all` can be chosen such that `T|_𝓡` is quasinilpotent if `T` is, and:
1. (part (a) of the theorem) for each `𝓛 ∈ Lat(T|_𝓡)` there is exactly one `m` with `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m`, and the closure
of `𝓛` in `H` is `H_m`;
2. there is an isomorphism `φ` of `Lat(T|_𝓡)` onto `L(F)` such that, if `φ 𝓛 = (m, U)`, then `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m`, and
`y ∈ 𝒴_m` is in `𝓛` if and only if `Φ_m [y] ∈ U`;
3. if `𝓛 ⊆ 𝓛'` belong to `(m, U)` and `(m', U')`, then `𝓛' ⊖ 𝓛` has dimension `dim U' - dim U` if `m = m'`, and it is
infinite-dimensional if `m ≠ m'`; if `𝓛'` covers `𝓛` and `m = m'`, the dimension is `1`. -/
def stmt_thm_functor_all_lat : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (M : Type w) [Lattice M] [BoundedOrder M] [Fintype M]
    (F : ModFunctor.{v} M) (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (r : ℕ),
    GPBase T Hm → InGenPos T Hm → Subsingleton (F.obj ⊥) → 1 ≤ r → (∀ m, F.z m ^ r = 0) →
    ∃ (R : Type u) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R)
      (X : R →L[ℂ] H) (S : R →L[ℂ] R) (Φ : ∀ m, FunQuot X T r (Hm m) ≃ₗ[ℂ] F.obj m),
      TopologicalSpace.SeparableSpace R ∧ IsRangeOf X S T Hm r ∧ IsFunctorIso F X S T Hm r Φ ∧
      (spectralRadius ℂ T = 0 → spectralRadius ℂ S = 0) ∧
      (∀ L ∈ Lat S, ∃! m : M, funX X T r (Hm m) ≤ L ∧ L ≤ funY X (Hm m)) ∧
      (∀ (m : M) (L : Submodule ℂ R), L ∈ Lat S → funX X T r (Hm m) ≤ L → L ≤ funY X (Hm m) →
        (L.map (X : R →ₗ[ℂ] H)).topologicalClosure = Hm m) ∧
      ∃ φ : ↥(Lat S) ≃ FunLat F,
        (∀ L L' : ↥(Lat S), L ≤ L' ↔ funLatLE F (φ L) (φ L')) ∧
        (∀ L : ↥(Lat S), funX X T r (Hm (φ L).1) ≤ L.val ∧ L.val ≤ funY X (Hm (φ L).1) ∧
          ∀ (y : R) (hy : y ∈ funY X (Hm (φ L).1)),
            y ∈ L.val ↔ Φ (φ L).1 (funCls X T r (Hm (φ L).1) y hy) ∈ (φ L).2.val) ∧
        (∀ L L' : ↥(Lat S), L ≤ L' →
          ((φ L).1 = (φ L').1 → HasDim (L'.val ⊓ L.valᗮ)
            ((Module.finrank ℂ ↥(φ L').2.val - Module.finrank ℂ ↥(φ L).2.val : ℕ) : ℕ∞)) ∧
          ((φ L).1 ≠ (φ L').1 → HasDim (L'.val ⊓ L.valᗮ) ⊤)) ∧
        ∀ L L' : ↥(Lat S), IsCoverIn S L.val L'.val → (φ L).1 = (φ L').1 → HasDim (L'.val ⊓ L.valᗮ) 1

end ISP
