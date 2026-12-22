import ISP.Spec6

/-!
# Lean statements: one-dimensional gaps (Theorem 8.1, Corollary 8.2, Theorem E) and the necessity part of
# Theorem 8.4 (Theorem D) of version 2 of the paper (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 2
(§8, "Gap dimensions"; Theorems D and E of the introduction). These results hold for all operators with
finite `Lat T`; they do not use the operator of the preprint.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec6.lean`).
* The interval `[a, b]` of `Lat T` is `latIcc T a b = {w ∈ Lat T : a ≤ w ≤ b}`. The join `a ∨ b` in
  `Lat T` is the closed linear span `latSup a b` (the closure of `a ⊔ b`); the meet is `a ⊓ b`.
* A cover `a ⋖ b` of `Lat T` is `IsCoverIn T a b`; its gap is `b ⊓ aᗮ`. It is a `1`-cover if
  `finrank (b ⊓ aᗮ) = 1` (`IsDimOneCover`) and an `∞`-cover if `b ⊓ aᗮ` is infinite-dimensional
  (`IsInfCover`). A `1`-cover has eigenvalue `λ` if `(T − λ) b ⊆ a` (`IsOneCover T a b λ`); the paper
  defines the eigenvalue through the compression of `T` to the line `b ⊖ a` and notes this equivalent form.
* "`[x, y] × 2 ≅ [x, x' ∨ y]` via `(w, 0) ↦ w`, `(w, 1) ↦ w ∨ x'`" is an order isomorphism
  `↥(latIcc T x y) × Bool ≃o ↥(latIcc T x (latSup x' y))` with these values (`Bool` ordered by
  `false < true`, the product ordered componentwise); an order isomorphism of lattices is a lattice
  isomorphism.
* A maximal chain of an interval `[a, b]` of the finite lattice `Lat T` is a sequence
  `a = c_0 ⋖ c_1 ⋖ ⋯ ⋖ c_n = b` of covers.
* "`[a, b] ≅ M_k`" (`IsMkInterval`): the members of `[a, b]` other than `a`, `b` are `k ≥ 3` pairwise
  incomparable subspaces.
* "`Lat T ≅ 𝒪(P)` via `S ↦ M_S`" (`IsDownsetIso`): `M` maps the down-sets of the finite poset `P` onto
  `Lat T`, and `S ⊆ S' ↔ M S ≤ M S'` for down-sets. The gap of the cover `S ⋖ S ∪ {p}` is
  `M (S ∪ {p}) ⊓ (M S)ᗮ`. "Dimension `1` or `∞`" is recorded by `δ : P → ℕ∞` with values `1`, `⊤`.
* "Quasinilpotent" is `spectralRadius ℂ T = 0`; `ℓ²` is `ell2`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The interval `[a, b] = {w ∈ Lat T : a ≤ w ≤ b}` of `Lat T`. -/
def latIcc (T : H →L[ℂ] H) (a b : Submodule ℂ H) : Set (Submodule ℂ H) :=
  {w | w ∈ Lat T ∧ a ≤ w ∧ w ≤ b}

/-- The join `a ∨ b` in `Lat T`: the closed linear span of `a` and `b`. -/
def latSup (a b : Submodule ℂ H) : Submodule ℂ H := (a ⊔ b).topologicalClosure

/-- `a ⋖ b` is a `1`-cover of `Lat T`: a cover whose gap `b ⊖ a` is one-dimensional. -/
def IsDimOneCover (T : H →L[ℂ] H) (a b : Submodule ℂ H) : Prop :=
  IsCoverIn T a b ∧ Module.finrank ℂ ↥(b ⊓ aᗮ) = 1

/-- `a ⋖ b` is a `1`-cover of `Lat T` with eigenvalue `μ`: `(T − μ) b ⊆ a`. -/
def IsOneCover (T : H →L[ℂ] H) (a b : Submodule ℂ H) (μ : ℂ) : Prop :=
  IsDimOneCover T a b ∧ ∀ v ∈ b, T v - μ • v ∈ a

/-- `a ⋖ b` is an `∞`-cover of `Lat T`: a cover whose gap `b ⊖ a` is infinite-dimensional. -/
def IsInfCover (T : H →L[ℂ] H) (a b : Submodule ℂ H) : Prop :=
  IsCoverIn T a b ∧ ¬ FiniteDimensional ℂ ↥(b ⊓ aᗮ)

/-- `c_0 ⋖ c_1 ⋖ ⋯ ⋖ c_n` is a chain of covers of `Lat T` from `a = c_0` to `b = c_n` (a maximal chain of
the interval `[a, b]`). -/
def IsCoverChain (T : H →L[ℂ] H) (a b : Submodule ℂ H) (n : ℕ) (c : ℕ → Submodule ℂ H) : Prop :=
  c 0 = a ∧ c n = b ∧ ∀ i < n, IsCoverIn T (c i) (c (i + 1))

/-- The interval `[a, b]` of `Lat T` is isomorphic to `M_k` for some `k ≥ 3`: its members other than `a`
and `b` are `k ≥ 3` pairwise incomparable subspaces. -/
def IsMkInterval (T : H →L[ℂ] H) (a b : Submodule ℂ H) : Prop :=
  ∃ (k : ℕ) (m : Fin k → Submodule ℂ H), 3 ≤ k ∧ Function.Injective m ∧
    latIcc T a b = {a, b} ∪ Set.range m ∧ (∀ i, a < m i ∧ m i < b) ∧
    ∀ i j, i ≠ j → ¬ m i ≤ m j

/-- `S ↦ M S` is a lattice isomorphism of the down-sets `𝒪(P)` of `P` onto `Lat T`. -/
def IsDownsetIso {P : Type*} [PartialOrder P] (T : H →L[ℂ] H) (M : Set P → Submodule ℂ H) : Prop :=
  (∀ S, IsLowerSet S → M S ∈ Lat T) ∧ (∀ N ∈ Lat T, ∃ S, IsLowerSet S ∧ M S = N) ∧
    ∀ S S', IsLowerSet S → IsLowerSet S' → (S ⊆ S' ↔ M S ≤ M S')

/-- The closed subspace `K` has dimension `d ∈ ℕ∞`. -/
def HasDim (K : Submodule ℂ H) (d : ℕ∞) : Prop :=
  (d = ⊤ ∧ ¬ FiniteDimensional ℂ K) ∨ (∃ n : ℕ, d = n ∧ FiniteDimensional ℂ K ∧ Module.finrank ℂ K = n)

end Defs

/-- **Theorem 8.1** (version 2): let `Lat T` be finite and `x ⋖ x'` a `1`-cover with eigenvalue `λ`.
(a) If `y ∈ Lat T`, `x ≤ y` and `x' ≰ y`, then no `1`-cover in `[x, y]` has eigenvalue `λ`, and
`(w, 0) ↦ w`, `(w, 1) ↦ w ∨ x'` is a lattice isomorphism of `[x, y] × 2` onto `[x, x' ∨ y]`, in which every
`w ⋖ w ∨ x'` is a `1`-cover with eigenvalue `λ`. (b) If `z ∈ Lat T`, `z ≤ x'` and `z ≰ x`, then no
`1`-cover in `[z, x']` has eigenvalue `λ`, and `(w, 1) ↦ w`, `(w, 0) ↦ w ∧ x` is a lattice isomorphism of
`[z, x'] × 2` onto `[x ∧ z, x']`, in which every `w ∧ x ⋖ w` is a `1`-cover with eigenvalue `λ`. In
particular, if `T` is quasinilpotent, every cover in `[x, y]` and in `[z, x']` is an `∞`-cover. -/
def stmt_thm_nec : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite → ∀ (x x' : Submodule ℂ H) (μ : ℂ), IsOneCover T x x' μ →
      (∀ y ∈ Lat T, x ≤ y → ¬ x' ≤ y →
        (∀ a ∈ latIcc T x y, ∀ b ∈ latIcc T x y, ¬ IsOneCover T a b μ) ∧
        (∃ e : (↥(latIcc T x y) × Bool) ≃o ↥(latIcc T x (latSup x' y)),
          ∀ w : ↥(latIcc T x y),
            (e (w, false) : Submodule ℂ H) = w ∧ (e (w, true) : Submodule ℂ H) = latSup (w : Submodule ℂ H) x') ∧
        (∀ w ∈ latIcc T x y, IsOneCover T w (latSup w x') μ)) ∧
      (∀ z ∈ Lat T, z ≤ x' → ¬ z ≤ x →
        (∀ a ∈ latIcc T z x', ∀ b ∈ latIcc T z x', ¬ IsOneCover T a b μ) ∧
        (∃ e : (↥(latIcc T z x') × Bool) ≃o ↥(latIcc T (x ⊓ z) x'),
          ∀ w : ↥(latIcc T z x'),
            (e (w, true) : Submodule ℂ H) = w ∧ (e (w, false) : Submodule ℂ H) = (w : Submodule ℂ H) ⊓ x) ∧
        (∀ w ∈ latIcc T z x', IsOneCover T (w ⊓ x) w μ)) ∧
      (spectralRadius ℂ T = 0 →
        (∀ y ∈ Lat T, x ≤ y → ¬ x' ≤ y →
          ∀ a ∈ latIcc T x y, ∀ b ∈ latIcc T x y, IsCoverIn T a b → IsInfCover T a b) ∧
        (∀ z ∈ Lat T, z ≤ x' → ¬ z ≤ x →
          ∀ a ∈ latIcc T z x', ∀ b ∈ latIcc T z x', IsCoverIn T a b → IsInfCover T a b))

/-- Part (a) of Theorem 8.1, alone (used to organize the proof). -/
def stmt_thm_nec_a : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite → ∀ (x x' : Submodule ℂ H) (μ : ℂ), IsOneCover T x x' μ →
      ∀ y ∈ Lat T, x ≤ y → ¬ x' ≤ y →
        (∀ a ∈ latIcc T x y, ∀ b ∈ latIcc T x y, ¬ IsOneCover T a b μ) ∧
        (∃ e : (↥(latIcc T x y) × Bool) ≃o ↥(latIcc T x (latSup x' y)),
          ∀ w : ↥(latIcc T x y),
            (e (w, false) : Submodule ℂ H) = w ∧ (e (w, true) : Submodule ℂ H) = latSup (w : Submodule ℂ H) x') ∧
        (∀ w ∈ latIcc T x y, IsOneCover T w (latSup w x') μ)

/-- Part (b) of Theorem 8.1, alone (used to organize the proof). -/
def stmt_thm_nec_b : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite → ∀ (x x' : Submodule ℂ H) (μ : ℂ), IsOneCover T x x' μ →
      ∀ z ∈ Lat T, z ≤ x' → ¬ z ≤ x →
        (∀ a ∈ latIcc T z x', ∀ b ∈ latIcc T z x', ¬ IsOneCover T a b μ) ∧
        (∃ e : (↥(latIcc T z x') × Bool) ≃o ↥(latIcc T (x ⊓ z) x'),
          ∀ w : ↥(latIcc T z x'),
            (e (w, true) : Submodule ℂ H) = w ∧ (e (w, false) : Submodule ℂ H) = (w : Submodule ℂ H) ⊓ x) ∧
        (∀ w ∈ latIcc T z x', IsOneCover T (w ⊓ x) w μ)

/-- **Corollary 8.2** (version 2), parts (a)–(d): let `dim H = ∞` and `Lat T` finite. (a) Every maximal
chain of `Lat T` contains an `∞`-cover; if one maximal chain of an interval `[a, b]` consists of `1`-covers,
so do all maximal chains of `[a, b]`. (b) No member of `Lat T` has two distinct upper covers, or two
distinct lower covers, that are `1`-covers with the same eigenvalue. (c) If `Lat T ≅ N₅`, only the middle
cover `A ⋖ B` of the long side can be a `1`-cover. (d) In an interval of `Lat T` isomorphic to `M_k`,
`k ≥ 3`, every cover is an `∞`-cover. -/
def stmt_cor_nec_abcd : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    ¬ FiniteDimensional ℂ H → (Lat T).Finite →
      (∀ (n : ℕ) (c : ℕ → Submodule ℂ H), IsCoverChain T ⊥ ⊤ n c →
        ∃ i < n, IsInfCover T (c i) (c (i + 1))) ∧
      (∀ a b (n m : ℕ) (c d : ℕ → Submodule ℂ H), IsCoverChain T a b n c → IsCoverChain T a b m d →
        (∀ i < n, IsDimOneCover T (c i) (c (i + 1))) → ∀ i < m, IsDimOneCover T (d i) (d (i + 1))) ∧
      (∀ (x x' x'' : Submodule ℂ H) (μ : ℂ), IsOneCover T x x' μ → IsOneCover T x x'' μ → x' = x'') ∧
      (∀ (x x'' x' : Submodule ℂ H) (μ : ℂ), IsOneCover T x x' μ → IsOneCover T x'' x' μ → x = x'') ∧
      (∀ A B C : Submodule ℂ H, IsPentagon T A B C →
        IsInfCover T ⊥ A ∧ IsInfCover T B ⊤ ∧ IsInfCover T ⊥ C ∧ IsInfCover T C ⊤) ∧
      (∀ a b, IsMkInterval T a b →
        ∀ c ∈ latIcc T a b, ∀ d ∈ latIcc T a b, IsCoverIn T c d → IsInfCover T c d)

/-- **Corollary 8.2(e)** (version 2): let `dim H = ∞` and `Lat T ≅ 𝒪(P)` via `S ↦ M_S` for a finite poset
`P`. Then the dimension of the gap of a cover `S ⋖ S ∪ {p}`, and its eigenvalue if it is one-dimensional,
depend only on `p`; and incomparable elements of `P` with one-dimensional gaps have different
eigenvalues. -/
def stmt_cor_nec_e : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (P : Type u) [PartialOrder P] [Finite P] (M : Set P → Submodule ℂ H),
    ¬ FiniteDimensional ℂ H → IsDownsetIso T M →
      (∀ (p : P) (S S' : Set P), IsLowerSet S → IsLowerSet S' → p ∉ S → p ∉ S' →
        IsLowerSet (insert p S) → IsLowerSet (insert p S') →
        (FiniteDimensional ℂ ↥(M (insert p S) ⊓ (M S)ᗮ) ↔
          FiniteDimensional ℂ ↥(M (insert p S') ⊓ (M S')ᗮ)) ∧
        Module.finrank ℂ ↥(M (insert p S) ⊓ (M S)ᗮ) = Module.finrank ℂ ↥(M (insert p S') ⊓ (M S')ᗮ) ∧
        ∀ μ : ℂ, IsOneCover T (M S) (M (insert p S)) μ ↔ IsOneCover T (M S') (M (insert p S')) μ) ∧
      ∀ (p q : P) (S S' : Set P) (μ : ℂ), ¬ p ≤ q → ¬ q ≤ p →
        IsLowerSet S → IsLowerSet S' → p ∉ S → q ∉ S' →
        IsLowerSet (insert p S) → IsLowerSet (insert q S') →
        IsOneCover T (M S) (M (insert p S)) μ → ¬ IsOneCover T (M S') (M (insert q S')) μ

/-- **Corollary 8.2**, last sentence (version 2): let `dim H = ∞`, `Lat T` finite and `T` quasinilpotent.
Then no member of `Lat T` has two distinct `1`-covers above it or below it, every interval all of whose
covers are `1`-covers is a chain, and if `Lat T ≅ 𝒪(P)` via `S ↦ M_S`, the elements of `P` with
one-dimensional gaps form a chain. -/
def stmt_cor_nec_qn : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    ¬ FiniteDimensional ℂ H → (Lat T).Finite → spectralRadius ℂ T = 0 →
      (∀ x x' x'' : Submodule ℂ H, IsDimOneCover T x x' → IsDimOneCover T x x'' → x' = x'') ∧
      (∀ x x'' x' : Submodule ℂ H, IsDimOneCover T x x' → IsDimOneCover T x'' x' → x = x'') ∧
      (∀ a b, (∀ c ∈ latIcc T a b, ∀ d ∈ latIcc T a b, IsCoverIn T c d → IsDimOneCover T c d) →
        ∀ c ∈ latIcc T a b, ∀ d ∈ latIcc T a b, c ≤ d ∨ d ≤ c) ∧
      ∀ (P : Type u) [PartialOrder P] [Finite P] (M : Set P → Submodule ℂ H), IsDownsetIso T M →
        ∀ (p q : P) (S S' : Set P), IsLowerSet S → IsLowerSet S' → p ∉ S → q ∉ S' →
          IsLowerSet (insert p S) → IsLowerSet (insert q S') →
          IsDimOneCover T (M S) (M (insert p S)) → IsDimOneCover T (M S') (M (insert q S')) →
          p ≤ q ∨ q ≤ p

/-- **Theorem E** (one-dimensional gaps; version 2): let `Lat T` be finite and `x ⋖ x'` a cover with
`dim(x' ⊖ x) = 1` and eigenvalue `λ`. If `y ∈ Lat T`, `x ≤ y` and `x' ≰ y`, then `[x, x' ∨ y] ≅ [x, y] × 2`
via `w ↦ w` and `w ↦ w ∨ x'`, and no one-dimensional gap of `[x, y]` has eigenvalue `λ`; dually for
`z ≤ x'` with `z ≰ x`. Consequently, all gaps in an interval of `Lat T` isomorphic to `M_k`, `k ≥ 3`, are
infinite-dimensional, and if `T` is quasinilpotent, no member of `Lat T` has two distinct upper covers with
one-dimensional gaps, and none has two distinct lower covers with one-dimensional gaps. -/
def stmt_thmE : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite →
      (∀ (x x' : Submodule ℂ H) (μ : ℂ), IsOneCover T x x' μ →
        (∀ y ∈ Lat T, x ≤ y → ¬ x' ≤ y →
          (∃ e : (↥(latIcc T x y) × Bool) ≃o ↥(latIcc T x (latSup x' y)),
            ∀ w : ↥(latIcc T x y),
              (e (w, false) : Submodule ℂ H) = w ∧ (e (w, true) : Submodule ℂ H) = latSup (w : Submodule ℂ H) x') ∧
          ∀ a ∈ latIcc T x y, ∀ b ∈ latIcc T x y, ¬ IsOneCover T a b μ) ∧
        (∀ z ∈ Lat T, z ≤ x' → ¬ z ≤ x →
          (∃ e : (↥(latIcc T z x') × Bool) ≃o ↥(latIcc T (x ⊓ z) x'),
            ∀ w : ↥(latIcc T z x'),
              (e (w, true) : Submodule ℂ H) = w ∧ (e (w, false) : Submodule ℂ H) = (w : Submodule ℂ H) ⊓ x) ∧
          ∀ a ∈ latIcc T z x', ∀ b ∈ latIcc T z x', ¬ IsOneCover T a b μ)) ∧
      (∀ a b, IsMkInterval T a b →
        ∀ c ∈ latIcc T a b, ∀ d ∈ latIcc T a b, IsCoverIn T c d → IsInfCover T c d) ∧
      (spectralRadius ℂ T = 0 →
        (∀ x x' x'' : Submodule ℂ H, IsDimOneCover T x x' → IsDimOneCover T x x'' → x' = x'') ∧
        (∀ x x'' x' : Submodule ℂ H, IsDimOneCover T x x' → IsDimOneCover T x'' x' → x = x''))

/-- **Theorem 8.4** (version 2; Theorem D), necessity: let `P` be a finite poset and `δ : P → {1, ∞}`. If
there are a quasinilpotent `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with
`dim(M_{S ∪ {p}} ⊖ M_S) = δ(p)` whenever `p ∉ S` and `S`, `S ∪ {p}` are down-sets, then `δ⁻¹(1)` is a chain
in `P` and `δ⁻¹(∞) ≠ ∅`. -/
def stmt_thmD_nec : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ∀ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 → IsDownsetIso T M →
      (∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
        HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)) →
      (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ ∃ p, δ p = ⊤

end ISP
