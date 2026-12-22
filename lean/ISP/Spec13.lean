import ISP.Spec12

/-!
# Lean statements: the class `𝒦` (Definition 5.4), Lemma 5.5 and Theorem 5.7, general form (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1, §5.3
(Definition 5.4, Lemma 5.5 and Theorem 5.7, l.580–665; the same in version 2). In §5 the operator `A` of [10] is
built under (S) and (Q) (l.510). The proofs of
Lemma 5.5, Proposition 5.6 and Theorem 5.7 use, about `A`, only: transitivity on a separable infinite-dimensional
space, `‖A‖ ≤ 1` (P4), quasinilpotence (Lemma 3.4), persistent powers (Lemma 3.1) and the bounded ratios of Lemma 3.3
for every `s` (`IsKBase A`). The statements below are for every such `A`.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec3.lean` and `ISP/Spec12.lean`).
* A triple `(P, T, c_*)` with its decomposition `⊕_{p ∈ P} H_p` is a `KTriple`: a finite poset `P`, a Hilbert space
  `K`, subspaces `K_p` (`p ∈ P`), an operator `T` on `K` and `c_*`, together with a predicate `chain` marking the points
  of the chains introduced by (K2) and (K4) (used only to state the last sentence of Theorem 5.7).
* The triples of (K1)–(K4) are `kOne`, `kChain A c n`, `kBot t y`, `kTop t x` and `kUnion A t c n`, with the encodings
  of `ISP/Spec3.lean` (`1 ⊕ Q = WithBot Q`, `Q ⊕ 1 = WithTop Q`, `botFam`, `topFam`, the conditions `AddBotCond`,
  `AddTopCond` of Proposition 5.2) and of `ISP/Spec12.lean` (`P₁ ⊔ C_n = P₁ ⊕ Fin n`, `sumFam`, `coordSub`); `𝒦`
  (for the operator `A`) is the inductive predicate `InK A`, the smallest class containing the triples of (K1) and
  (K2) and closed under (K3) and (K4).
* "`T` realizes `P`" is `Realizes T K_p` (`ISP/Spec3.lean`); it includes that every `K_S`, `S ∈ 𝒪(P)`, is invariant.
* The bound of Lemma 5.5 is stated with `∑_{0 ≤ s ≤ |P|}` in place of `max_{0 ≤ s ≤ |P|}` (equivalent, since the
  constant is existential); `|P|` is `Nat.card P`.
* The Hilbert spaces are in `Type` (as `ℓ²`).
-/

namespace ISP

open scoped InnerProductSpace

/-- The properties of `A` used in §5.3: transitive on an infinite-dimensional space, `‖A‖ ≤ 1`, quasinilpotent,
persistent powers along some `m_ℓ → ∞` (`Re ⟨A^{m_ℓ} ξ, ζ⟩ ≥ ‖A^{m_ℓ}‖/2 > 0` for unit vectors `ξ`, `ζ`), and
`sup {‖A^{m_ℓ − s}‖/‖A^{m_ℓ}‖ : m_ℓ ≥ s} < ∞` for every `s` (separability is a separate hypothesis). -/
def IsKBase {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) : Prop :=
  ¬ FiniteDimensional ℂ H ∧ IsTransitive A ∧ ‖A‖ ≤ 1 ∧ spectralRadius ℂ A = 0 ∧
    ∃ (m : ℕ → ℕ) (ξ ζ : H), Filter.Tendsto m Filter.atTop Filter.atTop ∧ ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧
      (∀ ℓ, 0 < ‖A ^ m ℓ‖ ∧ ‖A ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ) ∧
      ∀ s : ℕ, BddAbove {r : ℝ | ∃ ℓ, s ≤ m ℓ ∧ r = ‖A ^ (m ℓ - s)‖ / ‖A ^ m ℓ‖}

/-- The main conclusions of Lemma 5.5 and Theorem 5.7 for an operator `T` with subspaces `K_p` (`p ∈ P`) and scale
`c_*`: `T` is quasinilpotent, realizes `P`, and `‖T^k‖ ≤ C k^{|P|} c_*^k ∑_{0 ≤ s ≤ |P|} ‖A^{k−s}‖` for `k ≥ |P|`. -/
def KProps {H K P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [PartialOrder P] (A : H →L[ℂ] H) (T : K →L[ℂ] K) (Kp : P → Submodule ℂ K)
    (cs : ℝ) : Prop :=
  spectralRadius ℂ T = 0 ∧ Realizes T Kp ∧
    ∃ C : ℝ, ∀ k : ℕ, Nat.card P ≤ k →
      ‖T ^ k‖ ≤ C * (k : ℝ) ^ Nat.card P * cs ^ k * ∑ s ∈ Finset.range (Nat.card P + 1), ‖A ^ (k - s)‖

/-- A triple `(P, T, c_*)` of Definition 5.4 with its decomposition `K = ⊕_{p ∈ P} K_p`; `chain p` marks the points
of the chains introduced by (K2) and (K4). -/
structure KTriple where
  /-- The finite poset. -/
  P : Type
  [instPO : PartialOrder P]
  [instFin : Finite P]
  /-- The Hilbert space. -/
  K : Type
  [instNACG : NormedAddCommGroup K]
  [instIPS : InnerProductSpace ℂ K]
  [instCS : CompleteSpace K]
  /-- The subspaces `K_p`. -/
  Kp : P → Submodule ℂ K
  /-- The operator. -/
  T : K →L[ℂ] K
  /-- The scale `c_*`. -/
  cstar : ℝ
  /-- The points of the chains of (K2) and (K4). -/
  chain : P → Prop

attribute [instance] KTriple.instPO KTriple.instFin KTriple.instNACG KTriple.instIPS KTriple.instCS

/-- (K1): `({p}, 0, 0)` with `K_p = ℂ`. -/
noncomputable def kOne : KTriple where
  P := Unit
  K := ℂ
  Kp := fun _ => ⊤
  T := 0
  cstar := 0
  chain := fun _ => False

/-- (K2): `(C_n, 𝒥_n(cA), c)` with `C_n = Fin n` and `K_{p_k} = H ⊗ ℂ e_k`. -/
noncomputable def kChain {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (c : ℝ) (n : ℕ) : KTriple where
  P := Fin n
  K := PiLp 2 (fun _ : Fin n => H)
  Kp := coordSub H n
  T := jordanOp ((c : ℂ) • A) n
  cstar := c
  chain := fun _ => True

/-- (K3), first part: `(1 ⊕ Q, [[0, y^*], [0, T_Q]], c_*)`, the new least element carrying `ℂ`. -/
noncomputable def kBot (t : KTriple) (y : t.K) : KTriple where
  P := WithBot t.P
  K := WithLp 2 (ℂ × t.K)
  Kp := botFam t.Kp
  T := blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) t.T
  cstar := t.cstar
  chain := fun p => ∃ q : t.P, p = (q : WithBot t.P) ∧ t.chain q

/-- (K3), second part: `(Q ⊕ 1, [[T_Q, x], [0, 0]], c_*)`, the new greatest element carrying `ℂ`. -/
noncomputable def kTop (t : KTriple) (x : t.K) : KTriple where
  P := WithTop t.P
  K := WithLp 2 (t.K × ℂ)
  Kp := topFam t.Kp
  T := blockOp t.T (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)
  cstar := t.cstar
  chain := fun p => ∃ q : t.P, p = (q : WithTop t.P) ∧ t.chain q

/-- (K4): `(P₁ ⊔ C_n, T₁ ⊕ 𝒥_n(cA), c)`, with the decomposition of `T₁` together with that of (K2). -/
noncomputable def kUnion {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (t : KTriple) (c : ℝ) (n : ℕ) : KTriple where
  P := t.P ⊕ Fin n
  K := WithLp 2 (t.K × PiLp 2 (fun _ : Fin n => H))
  Kp := sumFam t.Kp (coordSub H n)
  T := blockOp t.T 0 (jordanOp ((c : ℂ) • A) n)
  cstar := c
  chain := Sum.elim t.chain (fun _ => True)

/-- **Definition 5.4**: the class `𝒦` (for the operator `A`): the smallest class of triples containing the triples of
(K1) and (K2) (`c > 0`, `n ≥ 1`) and closed under (K3) and (K4) (`c > c_*`, `n ≥ 1`). -/
inductive InK {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    KTriple → Prop
  | one : InK A kOne
  | chain (c : ℝ) (n : ℕ) : 0 < c → 1 ≤ n → InK A (kChain A c n)
  | bot (t : KTriple) (y : t.K) : InK A t → AddBotCond t.T t.Kp y → InK A (kBot t y)
  | top (t : KTriple) (x : t.K) : InK A t → AddTopCond t.T t.Kp x → InK A (kTop t x)
  | union (t : KTriple) (c : ℝ) (n : ℕ) : InK A t → t.cstar < c → 1 ≤ n → InK A (kUnion A t c n)

/-- The conclusions of Lemma 5.5 and Theorem 5.7 for one triple (without the existence of the vectors of (K3)):
`c_* ≥ 0`, `KProps`, and the gap `K_p` is infinite-dimensional for the chain points and one-dimensional otherwise. -/
def KGood {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (t : KTriple) : Prop :=
  0 ≤ t.cstar ∧ KProps A t.T t.Kp t.cstar ∧
    (∀ p, t.chain p → ¬ FiniteDimensional ℂ (t.Kp p)) ∧ (∀ p, ¬ t.chain p → Module.finrank ℂ (t.Kp p) = 1)

/-- The induction step (K1) of Lemma 5.5 and Theorem 5.7. -/
def stmt_K_one : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H), KGood A kOne

/-- The induction step (K2) of Lemma 5.5 and Theorem 5.7. -/
def stmt_K_chain : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H) (c : ℝ) (n : ℕ),
    IsKBase A → 0 < c → 1 ≤ n → KGood A (kChain A c n)

/-- The induction step (K3), first part, of Lemma 5.5 and Theorem 5.7. -/
def stmt_K_bot : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (t : KTriple) (y : t.K),
    KGood A t → AddBotCond t.T t.Kp y → KGood A (kBot t y)

/-- The induction step (K3), second part, of Lemma 5.5 and Theorem 5.7. -/
def stmt_K_top : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (t : KTriple) (x : t.K),
    KGood A t → AddTopCond t.T t.Kp x → KGood A (kTop t x)

/-- The induction step (K4) of Lemma 5.5 and Theorem 5.7. -/
def stmt_K_union : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H) (t : KTriple) (c : ℝ) (n : ℕ),
    IsKBase A → KGood A t → t.cstar < c → 1 ≤ n → KGood A (kUnion A t c n)

/-- **Lemma 5.5** and **Theorem 5.7**: for `(P, T, c_*) ∈ 𝒦`, `‖T^m‖ ≤ C m^{|P|} c_*^m ∑_{s ≤ |P|} ‖A^{m−s}‖` for
`m ≥ |P|`; `T` is quasinilpotent, every `K_S` (`S ∈ 𝒪(P)`) is invariant and `T` realizes `P`; vectors `y` and `x` as
in (K3) exist; the gap `K_p` is one-dimensional for the points introduced by (K1) and (K3) and infinite-dimensional for
the points of the chains introduced by (K2) and (K4). -/
def stmt_thm_K : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H), IsKBase A →
    ∀ t : KTriple, InK A t →
      KGood A t ∧ (∃ y : t.K, AddBotCond t.T t.Kp y) ∧ (∃ x : t.K, AddTopCond t.T t.Kp x)

end ISP
