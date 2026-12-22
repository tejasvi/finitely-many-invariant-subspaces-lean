import ISP.Spec2

/-!
# Lean statements: Propositions 5.1, 5.2 and Lemma 6.5 (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem"
(version 1). These are general results with explicit hypotheses; they do not use the operator of the
preprint. (The last sentence of Proposition 5.1 and the parenthetical example of Lemma 6.5, which do,
are not stated.)

Encoding choices (in addition to `ISP/Spec.lean` and `ISP/Spec2.lean`).
* `ℂ_a ⊕ ℂ_b ⊕ H_c` is `WithLp 2 (ℂ × WithLp 2 (ℂ × H_c))`; its subspaces `ℂ_a`, `ℂ_a ⊕ ℂ_b` and
  `ℂ_a ⊕ H_c` are `firstSummand`, `prodSub ⊤ firstSummand` and `prodSub ⊤ (prodSub ⊥ ⊤)`.
* The paper's inner product is linear in the first argument and Mathlib's `⟪·, ·⟫_ℂ` in the second:
  the paper's `⟨z, y⟩` is `⟪y, z⟫_ℂ`, and `y^* : u ↦ ⟨u, y⟩` is `innerSL ℂ y`.
* A finite poset `Q` is a type with `[PartialOrder Q] [Finite Q]`; its down-sets are the sets
  `S : Set Q` with `IsLowerSet S`; `1 ⊕ Q` and `Q ⊕ 1` are `WithBot Q` and `WithTop Q`. "`T` realizes
  `Q`" is `Realizes T Kq` for the family `Kq` of the subspaces `K_q`; `K_S` is `sumSub Kq S`.
* "Quasinilpotent" is `spectralRadius ℂ T = 0`.
* `P_{K_S} y ∉ ran T_S^*`, where `T_S = T_Q|_{K_S}`, is stated as: there is no `g ∈ K_S` with
  `T_Q^* g - y ∈ K_S^⊥` (for `g ∈ K_S`, `T_S^* g = P_{K_S} T_Q^* g`). Likewise
  `P_{K ⊖ K_S} x ∉ ran T^S`, where `T^S` is the compression of `T_Q` to `K ⊖ K_S = K_S^⊥`, is stated
  as: there is no `g ∈ K_S^⊥` with `x - T_Q g ∈ K_S^⊥⊥` (for `g ∈ K_S^⊥`, `T^S g = P_{K_S^⊥} T_Q g`).
* `S₁ = [[A, x₁], [0, 0]]` on `H₀ ⊕ ℂ` is `S1op A x₁ = blockOp A (toSpanSingleton ℂ x₁) 0`, and
  `S₁ ⊕ cA` is `blockOp (S1op A x₁) 0 (c • A)` on `(H₀ ⊕ ℂ) ⊕ H₀`. "`H₀ ≅ ℓ²`" is: separable and
  infinite-dimensional. A WOT cluster point is a `MapClusterPt` in `H₀ →WOT[ℂ] H₀` (Mathlib's weak
  operator topology).
-/

namespace ISP

open scoped InnerProductSpace

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `T(w, s, z) = (α w + x s + ⟨z, y⟩, α s, C z)` on `ℂ_a ⊕ ℂ_b ⊕ H_c`, as the block
operator `[[α, X], [0, α ⊕ C]]` on `ℂ_a ⊕ (ℂ_b ⊕ H_c)` with `X (s, z) = x s + ⟨z, y⟩`. -/
noncomputable def opV (α x : ℂ) (y : H) (C : H →L[ℂ] H) :
    WithLp 2 (ℂ × WithLp 2 (ℂ × H)) →L[ℂ] WithLp 2 (ℂ × WithLp 2 (ℂ × H)) :=
  blockOp (α • ContinuousLinearMap.id ℂ ℂ)
    ((x • ContinuousLinearMap.fst ℂ ℂ H + innerSL ℂ y ∘L ContinuousLinearMap.snd ℂ ℂ H) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H).toContinuousLinearMap)
    (blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C)

/-- `S₁ = [[A, x₁], [0, 0]]` on `H ⊕ ℂ`: `S₁ (a, s) = (A a + s x₁, 0)`. -/
noncomputable def S1op (A : H →L[ℂ] H) (x₁ : H) : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
  blockOp A (ContinuousLinearMap.toSpanSingleton ℂ x₁) (0 : ℂ →L[ℂ] ℂ)

variable {Q : Type*}

/-- `K_S = ⊕_{q ∈ S} K_q`. -/
def sumSub (Kq : Q → Submodule ℂ H) (S : Set Q) : Submodule ℂ H := ⨆ q ∈ S, Kq q

/-- `T` realizes the poset `Q` (finite in the statements below) through the subspaces `K_q`: the
`K_q` are nonzero, closed, pairwise orthogonal and span the space (so the space is their orthogonal
direct sum), and `Lat T` consists of the subspaces `K_S` for the down-sets `S` of `Q` (in particular
they are `T`-invariant). -/
def Realizes [PartialOrder Q] (T : H →L[ℂ] H) (Kq : Q → Submodule ℂ H) : Prop :=
  (∀ q, Kq q ≠ ⊥) ∧ (∀ q, IsClosed (Kq q : Set H)) ∧ Pairwise (fun p q => Kq p ⟂ Kq q) ∧
    (⨆ q, Kq q) = ⊤ ∧ Lat T = {M | ∃ S : Set Q, IsLowerSet S ∧ M = sumSub Kq S}

/-- The decomposition of `ℂ ⊕ K` indexed by `1 ⊕ Q = WithBot Q`: `ℂ ⊕ 0` for the new least
element and `0 ⊕ K_q` for `q ∈ Q`. -/
noncomputable def botFam (Kq : Q → Submodule ℂ H) : WithBot Q → Submodule ℂ (WithLp 2 (ℂ × H))
  | ⊥ => firstSummand
  | (q : Q) => prodSub ⊥ (Kq q)

/-- The decomposition of `K ⊕ ℂ` indexed by `Q ⊕ 1 = WithTop Q`: `K_q ⊕ 0` for `q ∈ Q` and `0 ⊕ ℂ`
for the new greatest element. -/
noncomputable def topFam (Kq : Q → Submodule ℂ H) : WithTop Q → Submodule ℂ (WithLp 2 (H × ℂ))
  | ⊤ => prodSub ⊥ ⊤
  | (q : Q) => prodSub (Kq q) ⊥

/-- The condition of Proposition 5.2(a) on `y`: `P_{K_S} y ∉ ran T_S^*` for every nonempty down-set
`S`, where `T_S = T_Q|_{K_S}` (stated as: no `g ∈ K_S` has `T_Q^* g - y ∈ K_S^⊥`). -/
def AddBotCond [CompleteSpace H] [PartialOrder Q] (TQ : H →L[ℂ] H) (Kq : Q → Submodule ℂ H)
    (y : H) : Prop :=
  ∀ S : Set Q, IsLowerSet S → S.Nonempty →
    ¬ ∃ g ∈ sumSub Kq S, ContinuousLinearMap.adjoint TQ g - y ∈ (sumSub Kq S)ᗮ

/-- The condition of Proposition 5.2(b) on `x`: `P_{K ⊖ K_S} x ∉ ran T^S` for every down-set
`S ≠ Q`, where `T^S` is the compression of `T_Q` to `K ⊖ K_S` (stated as: no `g ∈ K_S^⊥` has
`x - T_Q g ∈ K_S^⊥⊥`). -/
def AddTopCond [PartialOrder Q] (TQ : H →L[ℂ] H) (Kq : Q → Submodule ℂ H) (x : H) : Prop :=
  ∀ S : Set Q, IsLowerSet S → S ≠ Set.univ →
    ¬ ∃ g ∈ (sumSub Kq S)ᗮ, x - TQ g ∈ (sumSub Kq S)ᗮᗮ

end Defs

/-- **Proposition 5.1** (the lattice `1 ⊕ 2²`): let `C` be transitive on an infinite-dimensional
space `H_c`, `α ∈ ℂ`, `x ∈ ℂ ∖ {0}` and `y ∈ H_c` with `y ∉ ran(C^* - ᾱ)`. Then
`T(w, s, z) = (α w + x s + ⟨z, y⟩, α s, C z)` on `ℂ_a ⊕ ℂ_b ⊕ H_c` realizes `V = {a < b, a < c}`:
`Lat T = {0, ℂ_a, ℂ_a ⊕ ℂ_b, ℂ_a ⊕ H_c, H} ≅ 1 ⊕ 2²`. -/
def stmt_prop_V : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : H →L[ℂ] H) (α x : ℂ) (y : H),
    ¬ FiniteDimensional ℂ H → IsTransitive C → x ≠ 0 →
    y ∉ LinearMap.range
      ((ContinuousLinearMap.adjoint C - starRingEnd ℂ α • (1 : H →L[ℂ] H) : H →L[ℂ] H) :
        H →ₗ[ℂ] H) →
    IsOneTwoSq (opV α x y C) firstSummand (prodSub ⊤ firstSummand) (prodSub ⊤ (prodSub ⊥ ⊤))

/-- **Proposition 5.2(a)** (adding a least element): let `T_Q` be quasinilpotent and realize the
finite poset `Q` with `K = ⊕_{q ∈ Q} K_q`. There is `y ∈ K` with `P_{K_S} y ∉ ran T_S^*` for every
nonempty down-set `S`; for any such `y`, `T = [[0, y^*], [0, T_Q]]` on `ℂ ⊕ K` is quasinilpotent and
realizes `1 ⊕ Q`. -/
def stmt_prop_addtop_a : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : Type u) [PartialOrder Q] [Finite Q] (TQ : K →L[ℂ] K) (Kq : Q → Submodule ℂ K),
    spectralRadius ℂ TQ = 0 → Realizes TQ Kq →
    (∃ y : K, AddBotCond TQ Kq y) ∧
    ∀ y : K, AddBotCond TQ Kq y →
      spectralRadius ℂ (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ) = 0 ∧
      Realizes (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ) (botFam Kq)

/-- **Proposition 5.2(b)** (adding a greatest element): let `T_Q` be quasinilpotent and realize the
finite poset `Q` with `K = ⊕_{q ∈ Q} K_q`. There is `x ∈ K` with `P_{K ⊖ K_S} x ∉ ran T^S` for every
down-set `S ≠ Q`; for any such `x`, `T = [[T_Q, x], [0, 0]]` on `K ⊕ ℂ` is quasinilpotent and
realizes `Q ⊕ 1`. -/
def stmt_prop_addtop_b : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : Type u) [PartialOrder Q] [Finite Q] (TQ : K →L[ℂ] K) (Kq : Q → Submodule ℂ K),
    spectralRadius ℂ TQ = 0 → Realizes TQ Kq →
    (∃ x : K, AddTopCond TQ Kq x) ∧
    ∀ x : K, AddTopCond TQ Kq x →
      spectralRadius ℂ (blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)) = 0 ∧
      Realizes (blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)) (topFam Kq)

/-- **Lemma 6.5** (disjointness of `S₁` and `cA`): let `A` be transitive on `H₀ ≅ ℓ²`, and let
`m_n → ∞` be such that `(A^{m_n} / ‖A^{m_n}‖)` has a nonzero WOT cluster point and
`sup_n ‖A^{m_n - 1}‖ / ‖A^{m_n}‖ < ∞`. Let `x₁ ∉ ran A`, `S₁ = [[A, x₁], [0, 0]]` on `K = H₀ ⊕ ℂ`,
and `|c| > 1`. Then `Lat S₁ = {0, H₀ ⊕ 0, K}` and
`Lat (S₁ ⊕ cA) = {L₁ ⊕ L₂ : L₁ ∈ Lat S₁, L₂ ∈ {0, H₀}}`. -/
def stmt_lem_disjoint : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H) (m : ℕ → ℕ) (x₁ : H) (c : ℂ),
    ¬ FiniteDimensional ℂ H → IsTransitive A → Filter.Tendsto m Filter.atTop Filter.atTop →
    (∃ W : H →L[ℂ] H, W ≠ 0 ∧
      MapClusterPt (ContinuousLinearMapWOT.ofCLM W : H →WOT[ℂ] H) Filter.atTop
        (fun n => (ContinuousLinearMapWOT.ofCLM (‖A ^ m n‖⁻¹ • A ^ m n) : H →WOT[ℂ] H))) →
    BddAbove (Set.range fun n => ‖A ^ (m n - 1)‖ / ‖A ^ m n‖) →
    x₁ ∉ LinearMap.range (A : H →ₗ[ℂ] H) → 1 < ‖c‖ →
    Lat (S1op A x₁) = {⊥, firstSummand, ⊤} ∧
    Lat (blockOp (S1op A x₁) 0 (c • A)) =
      {L | ∃ L₁ ∈ Lat (S1op A x₁), ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ H)), L = prodSub L₁ L₂}

end ISP
