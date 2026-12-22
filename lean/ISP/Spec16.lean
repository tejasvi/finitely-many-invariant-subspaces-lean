import ISP.Spec10

/-!
# Lean statements: Theorem D, sufficiency (Theorem 8.4), with §7 (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 2; line numbers
refer to its `main.tex`. Theorem D (l.180–184) is Theorem 8.4 (l.1250–1258). The proof of sufficiency (construction
l.1266–1298, proof l.1300–1377) uses §7: Lemma 7.1 (l.1013–1027), Lemma 7.2 (l.1037–1054), condition `(S_u)`
(l.1056–1064), Lemma 7.3 (l.1066–1097) and Remark 7.4 (l.1099–1106). About the construction of [10] it uses (P1)–(P7)
(l.360–380), the paragraph after them (l.381–385), Definition 2.6 (l.387–401) and the transitivity theorem of [10]; see
the paragraph "Dependence on [10]" (l.225–236).

Organization.
* General form. `TVProps` and `TVBase` list what the proof of Theorem 8.4 uses about an operator `B'` of Lemma 7.1 and
  its vector `u`: Lemmas 3.1, 3.3, 3.4 and, at finite stages, Lemmas 7.2 and 7.3. `stmt_tv_supply` says that such
  operators exist with `‖(β B')^a‖ ≤ ρ_a` for every prescribed `ρ > 0` (Lemma 7.1). The sufficiency part of Theorem D
  is `stmt_thmDist_suff`; Theorem D is `stmt_thmDist`, whose forward direction is `stmt_thmD_nec` (`ISP/Spec7.lean`).
* The construction of [10]. `stmt_A5_exists` is the input from [10]. `HasP7`, `testSet`, `SatisfiesSu` and
  `DecayParams` encode (P7), the test vectors of Lemma 7.2, condition `(S_u)` and the bounds in the proof of Lemma 7.1.
  Auxiliary statements: Lemma 7.1 (`stmt_decay_construction`), Lemma 7.2 (`stmt_testvectors`), the compatibility of
  `B ↦ B̂` with adjoints (`stmt_hat_star`), the level estimate of `ISP/Spec10.lean` with exact identities on embedded
  vectors (`stmt_level_estimate_adj`), Lemma 7.3 at finite stages (`stmt_W2_construction`) and
  `stmt_tvbase_construction`.
* The proof of Theorem 8.4. The block space `DistSp κ`, the data `DistData P` of the construction with its operator
  `DistData.op` and its conditions `DistData.Good` (including (2) and (3), l.1270 and l.1277), the setting
  `DistData.IsStep` of the inductive step and its conclusion `DistData.StepDone`; statements for the case `p_N ∈ Ξ`,
  Step 1 and Step 2, the power bound for block upper triangular operators used in Step 1, the limits of Lemma 7.3 and
  Remark 7.4, weak limits, quasinilpotence and realization by `DistData.op`, the choice of the data, and the
  transport to `ℓ²`.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec10.lean`).
* The paper's inner product `⟨x, y⟩` is linear in `x`; it is `⟪y, x⟫_ℂ`. Real scalars act on operators as complex
  scalars: `β B'` is `(β : ℂ) • B'`.
* Gap dimensions `δ : P → {1, ∞}` take values in `ℕ∞`; "`T` realizes `P` with `dim H_p = δ(p)`" is `Realizes T K`
  (`ISP/Spec3.lean`) with `HasDim (K p) (δ p)` (`ISP/Spec7.lean`); statement (i) of Theorem 8.4 is encoded as in
  `stmt_thmD_nec` (a lattice isomorphism `S ↦ M_S`, `IsDownsetIso`, with the gap `M_{S ∪ {p}} ⊓ M_Sᗮ`).
* The exponents of `B'` are a sequence `m : ℕ → ℕ`, and conditions indexed by `n` are required for every `n` (for the
  construction `m = mSeq`, and `m_0 = m_1`). The limits `W_(s)` of `A^{m_n − s}/‖A^{m_n}‖` are taken along an
  ultrafilter finer than `atTop` instead of along a diagonal subsequence; `C_s` is `ratioConst A m s`.
* Lemma 7.3 (a), (b) enter `TVProps` and `stmt_W2_construction` at finite stages: (a) for every stage `k ≥ n`, and (b)
  up to an error that tends to `0` with `k`; for the limits `W_(s)` they are stated in `stmt_tv_limits`. Lemma 7.3(c)
  follows from `‖W_(s)‖ ≤ C_s` and `‖ψ_n^{(t)}‖ ≤ ‖ψ_n^{(1)}‖`.
* (P7) enters through `HasP7`, the three of its consequences that the proof of Lemma 7.2 uses. `(S_u)` is stated with
  `η'_k` existential (`SatisfiesSu`), equivalent to the paper's form since the test vectors are unique (Lemma 7.2).
* For the construction, the vector `ξ^{(k+1)} ∈ K_{k+1}` of `ξ ∈ K_1` is `iterEmbed k ξ`, and the test vector
  `ψ_n^{(t)}` (`n = k + 1`) is an element of `testSet u k t`.
* Block space: `H_p = BlockSp (κ p)` with `BlockSp false = ℂ` and `BlockSp true = ℓ²`, where `κ p` holds iff
  `δ(p) = ∞`; `DistSp κ = ⊕_p H_p` is `PiLp 2`. The linear extension is a rank function `rk : P → ℕ`, injective and
  strictly monotone; the paper's comparisons of block indices are comparisons of ranks.
* `DistData.op` is `(T x)_p = D_p x_p + ∑_{p ⋖ q} c_{pq} x_q`, with `D_p = β_p B_p'` on infinite blocks, `D_p = 0` on
  one-dimensional ones, and the couplings `c_{pq}` of l.1284–1290 (`u ⊗ v^*` is `z ↦ ⟨z, v⟩ u`).
* (3) is stated for all `s ≥ 0` (the value at `s = 0` is not used); `C̄_{s+N}` and the maximum in (3) are expressed by
  quantifying over `r ≤ s + N` and over the `n ≥ 2` with `m_n ≤ s + 2` (the empty maximum `0` is the term `M = 0`).
* The induction of the proof runs over the initial segments `{q : rk q < k}` of one space (no restricted operators);
  `IsStep` records the paper's situation with `M' = M ⊖ H_S ⊆ H_U ⊕ H_{p_N}`.
-/

namespace ISP

open scoped InnerProductSpace

/-! ### General form -/

/-- The constants `C_s = sup {‖B^{m_n − s}‖/‖B^{m_n}‖ : m_n ≥ s}` of Lemma 3.3 for `B` along the exponents `m`. -/
noncomputable def ratioConst (B : ell2 →L[ℂ] ell2) (m : ℕ → ℕ) (s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖}

/-- The properties of an operator `B'` of Lemma 7.1 and a vector `u` along exponents `m` with test vectors
`ψ n t = ψ_n^{(t)}`, as used in the proof of Theorem 8.4: `m_n → ∞`; persistent powers (Lemma 3.1:
`Re ⟨B'^{m_n} ξ, ζ⟩ ≥ ‖B'^{m_n}‖/2 > 0` for unit vectors `ξ`, `ζ`); bounded ratios (Lemma 3.3);
`‖ψ_n^{(t)}‖ ≤ ‖ψ_n^{(1)}‖` (Lemma 7.2); and, for `n ≥ 2`, Lemma 7.3(a) at every stage `k ≥ n`, `‖(B'^{m_k})^* ψ_n^{(t)}‖ ≤ 2^{3−n} ‖B'^{m_k}‖` for
`1 ≤ t ≤ m_n − 1`, and Lemma 7.3(b) for large stages, `|⟨B'^{m_k − s} u, ψ_n^{(t)}⟩ − δ_st ‖B'^{m_k}‖| ≤
(4 · 2^{−n} + e) ‖B'^{m_k}‖` for `1 ≤ s, t ≤ m_n − 2`, every `e > 0` and all large `k`. -/
def TVProps (B : ell2 →L[ℂ] ell2) (u : ell2) (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2) : Prop :=
  Filter.Tendsto m Filter.atTop Filter.atTop ∧
  (∃ ξ ζ : ell2, ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧
    ∀ n, 0 < ‖B ^ m n‖ ∧ ‖B ^ m n‖ / 2 ≤ RCLike.re ⟪ζ, (B ^ m n) ξ⟫_ℂ) ∧
  (∀ s : ℕ, BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖}) ∧
  (∀ n t, 1 ≤ t → ‖ψ n t‖ ≤ ‖ψ n 1‖) ∧
  (∀ n t k, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n → n ≤ k →
    ‖ContinuousLinearMap.adjoint (B ^ m k) (ψ n t)‖ ≤ 8 / 2 ^ n * ‖B ^ m k‖) ∧
  ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n → ∀ e : ℝ, 0 < e →
    ∀ᶠ k in Filter.atTop,
      ‖⟪ψ n t, (B ^ (m k - s)) u⟫_ℂ - (if s = t then (‖B ^ m k‖ : ℂ) else 0)‖ ≤
        (4 / 2 ^ n + e) * ‖B ^ m k‖

/-- The properties of an operator `B'` of Lemma 7.1 with the vector `u` used in the proof of Theorem 8.4: `B'` is
transitive, `‖B'‖ ≤ 1`, quasinilpotent, `B'^*` is not surjective (Lemma 3.4), and `TVProps` holds along some exponents
with some test vectors. -/
def TVBase (B : ell2 →L[ℂ] ell2) (u : ell2) : Prop :=
  IsTransitive B ∧ ‖B‖ ≤ 1 ∧ spectralRadius ℂ B = 0 ∧
    ¬ Function.Surjective (ContinuousLinearMap.adjoint B) ∧ ∃ (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2), TVProps B u m ψ

/-- Lemma 7.1, in the form used by Theorem 8.4: for every positive sequence `ρ` there are `B'`, `u` with the properties
`TVBase` and `0 < β ≤ 1` with `‖(β B')^a‖ ≤ ρ_a` for all `a ≥ 1`. -/
def stmt_tv_supply : Prop :=
  ∀ ρ : ℕ → ℝ, (∀ a, 0 < ρ a) → ∃ (B : ell2 →L[ℂ] ell2) (u : ell2) (β : ℝ),
    TVBase B u ∧ 0 < β ∧ β ≤ 1 ∧ ∀ a, 1 ≤ a → ‖((β : ℂ) • B) ^ a‖ ≤ ρ a

/-- **Theorem 8.4** (Theorem D), sufficiency, with its last sentence: if `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅`, then a
quasinilpotent operator on `ℓ²` realizes `P` with `dim H_p = δ(p)` for all `p`. -/
def stmt_thmDist_suff : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) → (∃ p, δ p = ⊤) →
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ Realizes T K ∧ ∀ p, HasDim (K p) (δ p)

/-- **Theorem D** (Theorem 8.4): for a finite poset `P` and `δ : P → {1, ∞}`, there are a quasinilpotent `T` on `ℓ²`
and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` whenever
`S ⋖ S ∪ {p}` in `𝒪(P)`, if and only if `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅`. -/
def stmt_thmDist : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ((∃ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 ∧ IsDownsetIso T M ∧
        ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
          HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)) ↔
      (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ ∃ p, δ p = ⊤)

/-! ### The construction of [10] -/

namespace A5Data

variable (c : A5Data)

/-- The vector of `K_{n+1}` with `b ∈ K_n` in slot `k` and `0` in the other slots (`0` if `k ≥ D_{n+1}`). -/
noncomputable def slotVec (n k : ℕ) (b : Blk c.D n) : Blk c.D (n + 1) :=
  (c.slot n).symm (WithLp.toLp 2 fun j : Fin (c.D (n + 1)) => if j.val = k then b else 0)

/-- The image `ξ^{(k+1)} ∈ K_{k+1}` of `ξ ∈ K_1` under the embeddings of (P4). -/
noncomputable def iterEmbed : ∀ k : ℕ, Blk c.D 1 → Blk c.D (k + 1)
  | 0 => fun ξ => ξ
  | k + 1 => fun ξ => c.embedBlk (k + 1) (iterEmbed k ξ)

/-- The consequences of (P7) used in the proof of Lemma 7.2, at the levels `n + 1 ≥ 2`: the last slot of `K_{n+1}`
lies in `ran T_{n+1}`; the slot-`0` copy of `ran T_n` lies in `ran T_{n+1}`; the slot-`0` copy of `K_n` does not. They
follow from (P7): the basis `g_{ij} = x^i y^j [e]_0` with `T g_{ij} = g_{i+1,j}`, `T g_{d−1,j} = ε g_{0,j+1}` gives
`ran T_{n+1} = span {g_{ij} : (i, j) ≠ (0, 0)}`, `[T_n^a e]_0 = g_{a0}` and `[e]_0 = g_{00}`, with `e` cyclic for `T_n`;
the first fact is the last sentence of (P7). -/
def HasP7 : Prop :=
  ∀ n, 1 ≤ n →
    (∀ b : Blk c.D n, c.slotVec n (c.D (n + 1) - 1) b ∈ Set.range (c.T (n + 1))) ∧
    (∀ w ∈ Set.range (c.T n), c.slotVec n 0 w ∈ Set.range (c.T (n + 1))) ∧
    ∃ w : Blk c.D n, c.slotVec n 0 w ∉ Set.range (c.T (n + 1))

/-- The test vectors of Lemma 7.2 at the level `n = k + 1`: the `ψ ∈ K_n` with `ψ ⊥ ran T_n^{m_n}` and
`⟨T_n^j u^{(n)}, ψ⟩ = δ_{j, m_n − t} b_n` for `0 ≤ j < m_n`, where `b_n = ‖T_n^{m_n}‖`. -/
def testSet (u : Blk c.D 1) (k t : ℕ) : Set (Blk c.D (k + 1)) :=
  {ψ | (∀ w, ⟪ψ, (c.T (k + 1) ^ mSeq c.D (k + 1)) w⟫_ℂ = 0) ∧
    ∀ j < mSeq c.D (k + 1), ⟪ψ, (c.T (k + 1) ^ j) (c.iterEmbed k u)⟫_ℂ =
      if j = mSeq c.D (k + 1) - t then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0}

/-- Condition `(S_u)` (l.1056–1061): for `k ≥ 3`, `τ_k (4 d_{k−1} + 6) ≤ η'_k ‖T_{k−1}^j‖` for `1 ≤ j < d_{k−1}`, for
some `0 < η'_k ≤ η_k` with `η'_k (1 + (1 + ‖u‖) ‖ψ‖) ≤ 2^{−k}` for the test vectors `ψ = ψ_n^{(1)}`, `2 ≤ n < k`.
(The paper takes `η'_k = min (η_k, 2^{−k}/(1 + (1 + ‖u‖) max_{2 ≤ n < k} ‖ψ_n^{(1)}‖))`; for `k = 2` the condition
is (S).) -/
def SatisfiesSu (u : Blk c.D 1) : Prop :=
  ∀ k, 3 ≤ k → ∃ η' : ℝ, 0 < η' ∧ η' ≤ c.η k ∧
    (∀ n, 2 ≤ n → n < k → ∀ ψ ∈ c.testSet u (n - 1) 1, η' * (1 + (1 + ‖u‖) * ‖ψ‖) ≤ (2 ^ k : ℝ)⁻¹) ∧
    ∀ j, 1 ≤ j → j < blockDim c.D (k - 1) →
      c.τ k * (4 * blockDim c.D (k - 1) + 6) ≤ η' * ‖c.T (k - 1) ^ j‖

/-- The bounds imposed in the proof of Lemma 7.1 (l.1019–1027), for `ρ > 0` and the scaling `β`: `β^j ≤ ρ_j` for
`1 ≤ j < d_1`; and, for `n ≥ 2`, `ε_n ≤ ρ_j β^{−j}/4` for `d_{n−1} ≤ j < d_n` and `τ_{n+1} ≤ ρ_j β^{−j}/(4j)` for
`1 ≤ j < d_n`. -/
def DecayParams (β : ℝ) (ρ : ℕ → ℝ) : Prop :=
  (∀ j, 1 ≤ j → j < blockDim c.D 1 → β ^ j ≤ ρ j) ∧
  (∀ n, 1 ≤ n → ∀ j, blockDim c.D n ≤ j → j < blockDim c.D (n + 1) → 4 * c.ε (n + 1) * β ^ j ≤ ρ j) ∧
  (∀ n, 2 ≤ n → ∀ j, 1 ≤ j → j < blockDim c.D n → 4 * j * c.τ (n + 1) * β ^ j ≤ ρ j)

end A5Data

/-- **The input from [10]** for Theorem 8.4 (the paragraph "Dependence on [10]", l.225–236): for every positive
sequence `ρ` there are data of the construction of [10] satisfying (P1)–(P4) and (S) (`IsA5Construction`), (Q) and
(P7) (through `HasP7`), whose operator `A` is transitive, a vector `u ∈ K_1 \ ran T_1` with `(S_u)`, and a scaling
`0 < β ≤ 1` with the bounds `DecayParams` of the proof of Lemma 7.1.

This is the paper's use of [10], specialized to the bounds the proof imposes. Each of (S), (Q), `(S_u)` and the bounds
on `τ_{n+1}` in `DecayParams` is an upper bound on `τ_{n+1}` computed from data built before `τ_{n+1}` is chosen
(from `(K_n, T_n)`, `u` and `β`), as allowed by (P5) (l.368–370) and the paragraph after (P7) (l.381–385). The bounds on
`ε_{n+1}` in `DecayParams` are computed from `d_{n+1}` and `β` before `ε_{n+1}` is chosen, as allowed by (P6)
(l.371–374) and the same paragraph. As in the proof of Lemma 7.1 (l.1020–1022), `β` and `u` are chosen after the first
block `(K_1, T_1)`, which they depend on, and `u` before `τ_3`, the first parameter that `(S_u)` bounds. Every
admissible choice of the parameters yields a transitive operator (l.368–370, [10, Theorem 1.1]). -/
def stmt_A5_exists : Prop :=
  ∀ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) →
    ∃ (c : A5Data) (u : Blk c.D 1) (β : ℝ), IsA5Construction c ∧ c.SatisfiesQ ∧ IsTransitive c.A ∧
      c.HasP7 ∧ u ∉ Set.range (c.T 1) ∧ c.SatisfiesSu u ∧ 0 < β ∧ β ≤ 1 ∧ c.DecayParams β ρ

/-- **Lemma 7.1** for the construction: under the bounds `DecayParams`, `‖(β A)^a‖ ≤ ρ_a` for all `a ≥ 1`. -/
def stmt_decay_construction : Prop :=
  ∀ (c : A5Data) (β : ℝ) (ρ : ℕ → ℝ), IsA5Construction c → 0 < β → β ≤ 1 → c.DecayParams β ρ →
    ∀ a, 1 ≤ a → ‖((β : ℂ) • c.A) ^ a‖ ≤ ρ a

/-- **Lemma 7.2** for the construction: for `u ∈ K_1 \ ran T_1`, `u^{(n)} ∉ ran T_n` for every `n ≥ 1`; and for
`n = k + 1 ≥ 2` and `1 ≤ t ≤ m_n − 1` there is a unique test vector `ψ_n^{(t)}`, `ψ_n^{(t)} = (T_n^*)^{t−1} ψ_n^{(1)}`
and `‖ψ_n^{(t)}‖ ≤ ‖ψ_n^{(1)}‖`. -/
def stmt_testvectors : Prop :=
  ∀ (c : A5Data) (u : Blk c.D 1), IsA5Construction c → c.HasP7 → u ∉ Set.range (c.T 1) →
    (∀ k, c.iterEmbed k u ∉ Set.range (c.T (k + 1))) ∧
    ∀ k, 1 ≤ k → ∃ ψ₁ : Blk c.D (k + 1), c.testSet u k 1 = {ψ₁} ∧
      ∀ t, 1 ≤ t → t + 1 ≤ mSeq c.D (k + 1) →
        c.testSet u k t = {(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) ψ₁} ∧
        ‖(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) ψ₁‖ ≤ ‖ψ₁‖

/-- The extensions `B ↦ B̂` of (P4) are compatible with adjoints on `K_n`: `K_n` reduces `B̂`, so that `B̂^*` acts on
`K_n` as `B^*` (used in the proof of Lemma 7.3(a), l.1085–1086). This follows from (P4), as an isometric unital
homomorphism of `B(K_n)` maps projections to contractive idempotents, which are orthogonal projections. -/
def stmt_hat_star : Prop :=
  ∀ c : A5Data, IsA5Construction c → ∀ n, 1 ≤ n → ∀ (B : Blk c.D n →L[ℂ] Blk c.D n) (b : Blk c.D n),
    ContinuousLinearMap.adjoint (c.hat n B) (c.J n b) = c.J n (ContinuousLinearMap.adjoint B b)

/-- The level estimate of `ISP/Spec10.lean` with exact identities on embedded vectors: at the level `n + 1 ≥ 2`, for
every `p`, the operator `Q = x^p Z²` satisfies `‖ε_{n+1}^{−2} T_{n+1}^{p + 2 d_n} − Q‖ ≤ (4p + 6) τ_{n+1}`,
`‖Q‖ = ‖T_n^{p+2}‖`, and maps the image `b^{(n+1)}` of `b ∈ K_n` to the image of `T_n^{p+2} b`, while
`Q^* = (E_+ + E_−)(x^*)^{p+2}` maps it to the image of `(T_n^*)^{p+2} b` (used in the proof of Lemma 7.3(a),
l.1077–1079). -/
def stmt_level_estimate_adj : Prop :=
  ∀ c : A5Data, IsA5Construction c → ∀ n, 1 ≤ n → ∀ p : ℕ,
    ∃ Q : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1),
      ‖((c.ε (n + 1) : ℂ) ^ 2)⁻¹ • c.T (n + 1) ^ (p + 2 * blockDim c.D n) - Q‖ ≤
        (4 * p + 6) * c.τ (n + 1) ∧
      ‖Q‖ = ‖c.T n ^ (p + 2)‖ ∧
      (∀ b, Q (c.embedBlk n b) = c.embedBlk n ((c.T n ^ (p + 2)) b)) ∧
      ∀ b, ContinuousLinearMap.adjoint Q (c.embedBlk n b) =
        c.embedBlk n ((ContinuousLinearMap.adjoint (c.T n) ^ (p + 2)) b)

/-- **Lemma 7.3** (a), (b) for the construction under `(S_u)`, at finite stages: for `n = k + 1 ≥ 2` and a test vector
`ψ ∈ testSet u k t` (viewed in `ℓ²`), (a) `‖(A^{m_{k'}})^* ψ‖ ≤ 2^{3−n} ‖A^{m_{k'}}‖` for every stage `k' ≥ n` if
`t ≤ m_n − 1`, and (b) `|⟨A^{m_{k'} − s} u, ψ⟩ − δ_st ‖A^{m_{k'}}‖| ≤ (4 · 2^{−n} + e) ‖A^{m_{k'}}‖` for
`1 ≤ s, t ≤ m_n − 2`, every `e > 0` and all large `k'`. -/
def stmt_W2_construction : Prop :=
  ∀ (c : A5Data) (u : Blk c.D 1), IsA5Construction c → c.HasP7 → u ∉ Set.range (c.T 1) →
    c.SatisfiesSu u → ∀ (k t : ℕ) (ψ : Blk c.D (k + 1)), 1 ≤ k → 1 ≤ t → ψ ∈ c.testSet u k t →
      (t + 1 ≤ mSeq c.D (k + 1) → ∀ k', k + 1 ≤ k' →
        ‖ContinuousLinearMap.adjoint (c.A ^ mSeq c.D k') (c.J (k + 1) ψ)‖ ≤
          8 / 2 ^ (k + 1) * ‖c.A ^ mSeq c.D k'‖) ∧
      (t + 2 ≤ mSeq c.D (k + 1) → ∀ s, 1 ≤ s → s + 2 ≤ mSeq c.D (k + 1) → ∀ e : ℝ, 0 < e →
        ∀ᶠ k' in Filter.atTop,
          ‖⟪c.J (k + 1) ψ, (c.A ^ (mSeq c.D k' - s)) (c.J 1 u)⟫_ℂ -
              (if s = t then (‖c.A ^ mSeq c.D k'‖ : ℂ) else 0)‖ ≤
            (4 / 2 ^ (k + 1) + e) * ‖c.A ^ mSeq c.D k'‖)

/-- The operator of the construction under (Q) and `(S_u)`, if it is transitive, has the properties `TVBase` with the
vector `u` (viewed in `ℓ²`): Lemmas 3.1, 3.3, 3.4, 7.2 and 7.3. -/
def stmt_tvbase_construction : Prop :=
  ∀ (c : A5Data) (u : Blk c.D 1), IsA5Construction c → c.SatisfiesQ → IsTransitive c.A → c.HasP7 →
    u ∉ Set.range (c.T 1) → c.SatisfiesSu u → TVBase c.A (c.J 1 u)

/-! ### The proof of Theorem 8.4 -/

/-- The space of a block: `ℂ` for a one-dimensional gap, `ℓ²` for an infinite-dimensional one. -/
def BlockSp : Bool → Type
  | false => ℂ
  | true => ell2

noncomputable instance instNormedAddCommGroupBlockSp : (b : Bool) → NormedAddCommGroup (BlockSp b)
  | false => inferInstanceAs (NormedAddCommGroup ℂ)
  | true => inferInstanceAs (NormedAddCommGroup ell2)

noncomputable instance instInnerProductSpaceBlockSp : (b : Bool) → InnerProductSpace ℂ (BlockSp b)
  | false => inferInstanceAs (InnerProductSpace ℂ ℂ)
  | true => inferInstanceAs (InnerProductSpace ℂ ell2)

instance instCompleteSpaceBlockSp : (b : Bool) → CompleteSpace (BlockSp b)
  | false => inferInstanceAs (CompleteSpace ℂ)
  | true => inferInstanceAs (CompleteSpace ell2)

/-- The block spaces `H_p = BlockSp (κ p)`. -/
abbrev blk {P : Type} (κ : P → Bool) : P → Type := fun p => BlockSp (κ p)

/-- The space `⊕_{p ∈ P} H_p` of the construction of Theorem 8.4. -/
abbrev DistSp {P : Type} (κ : P → Bool) : Type := PiLp 2 (blk κ)

section Pi

variable {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

/-- The inclusion `E_i → ⊕_j E_j`. -/
noncomputable def piIncl (i : ι) : E i →L[ℂ] PiLp 2 E := by
  classical exact
    (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℂ E i

/-- The coordinate projection `⊕_j E_j → E_i`. -/
noncomputable def piProj (i : ι) : PiLp 2 E →L[ℂ] E i :=
  ContinuousLinearMap.proj i ∘L (PiLp.continuousLinearEquiv 2 ℂ E).toContinuousLinearMap

/-- The diagonal block `P_i X|_{E_i}` of an operator `X` on `⊕_j E_j`. -/
noncomputable def diagBlock (X : PiLp 2 E →L[ℂ] PiLp 2 E) (i : ι) : E i →L[ℂ] E i :=
  piProj E i ∘L X ∘L piIncl E i

/-- The coordinate projection of `⊕_j E_j` onto `⊕_{j ∈ A} E_j`. -/
noncomputable def piProjOn (A : Set ι) : PiLp 2 E →L[ℂ] PiLp 2 E := by
  classical exact ∑ i, if i ∈ A then piIncl E i ∘L piProj E i else 0

end Pi

/-- The block `H_q ⊆ DistSp κ`. -/
noncomputable def blockSub {P : Type} [Fintype P] (κ : P → Bool) (q : P) : Submodule ℂ (DistSp κ) :=
  LinearMap.range (piIncl (blk κ) q : blk κ q →ₗ[ℂ] DistSp κ)

/-- The diagonal block of the construction: `A = β B'` on an infinite block, `0` on a one-dimensional one. -/
noncomputable def diagOp : (b : Bool) → (ell2 →L[ℂ] ell2) → (BlockSp b →L[ℂ] BlockSp b)
  | true, A => A
  | false, _ => 0

/-- The coupling `c_{pq} : H_q → H_p` of a cover `p ⋖ q` (l.1284–1290): `z ↦ ⟨z, v⟩ u` between infinite blocks,
`t ↦ t u` from a one-dimensional into an infinite block, `h ↦ ⟨h, v⟩` from an infinite into a one-dimensional block,
and `t ↦ t` between one-dimensional blocks. -/
noncomputable def coupOp : (a b : Bool) → ell2 → ell2 → (BlockSp b →L[ℂ] BlockSp a)
  | true, true, u, v => (innerSL ℂ v).smulRight u
  | true, false, u, _ => ContinuousLinearMap.toSpanSingleton ℂ u
  | false, true, _, v => innerSL ℂ v
  | false, false, _, _ => ContinuousLinearMap.id ℂ ℂ

/-- The data of the construction of Theorem 8.4 (l.1266–1290) on a finite poset `P`. -/
structure DistData (P : Type) where
  /-- `κ p` holds iff the block of `p` is infinite-dimensional (`δ(p) = ∞`). -/
  κ : P → Bool
  /-- The position of `p` in a linear extension. -/
  rk : P → ℕ
  /-- The operators `B_p'` of the infinite blocks. -/
  B : P → ell2 →L[ℂ] ell2
  /-- The scalings `β_p`, with `A_p = β_p B_p'`. -/
  β : P → ℝ
  /-- The vectors `u_p`, spanning the range of the couplings into an infinite block `p`. -/
  u : P → ell2
  /-- The exponents `m^{(p)}_n` of `B_p'`. -/
  m : P → ℕ → ℕ
  /-- The test vectors `ψ^{(t)}_n` of `B_p'`. -/
  ψ : P → ℕ → ℕ → ell2
  /-- The vectors `v_{pq}` of the couplings. -/
  v : P → P → ell2
  /-- The sequences `ζ^{(p)}` of (3). -/
  ζ : P → ℕ → ℝ

namespace DistData

variable {P : Type} [PartialOrder P] [Fintype P]

/-- The operator `T` of Theorem 8.4: `(T x)_p = D_p x_p + ∑_{p ⋖ q} c_{pq} x_q`. -/
noncomputable def op (d : DistData P) : DistSp d.κ →L[ℂ] DistSp d.κ := by
  classical exact
    (∑ p, piIncl (blk d.κ) p ∘L diagOp (d.κ p) ((d.β p : ℂ) • d.B p) ∘L piProj (blk d.κ) p) +
      ∑ p, ∑ q, if p ⋖ q then
        piIncl (blk d.κ) p ∘L coupOp (d.κ p) (d.κ q) (d.u p) (d.v p q) ∘L piProj (blk d.κ) q else 0

/-- The conditions of the construction of Theorem 8.4 (l.1266–1290), with `N = |P|`: `rk` is a linear extension;
the one-dimensional blocks form a chain; on each infinite block `p`, `B_p'` and `u_p` have the properties `TVBase`
along `m^{(p)}` with the test vectors `ψ^{(p)}`, and `0 < β_p ≤ 1`; `v_{pq} ≠ 0` for covers `p ⋖ q` of infinite blocks
and `v_{pq} ∉ ran A_q^*` for covers `p ⋖ q` with `p` one-dimensional and `q` infinite; the decay (2):
`‖A_j^a‖ ≤ ζ^{(i)}_{Na}` for infinite `i`, `j` with `rk i < rk j` and `a ≥ 1`; and (3): `ζ^{(i)}` is nonincreasing and
positive, `ζ^{(i)}_s ≤ 2^{−s} ‖A_i^s‖`, and `ζ^{(i)}_s C^{(i)}_r (1 + M) ≤ 2^{−s}` for `r ≤ s + N` and `M = 0` or
`M = ‖ψ^{(i)}_n‖` with `n ≥ 2`, `m^{(i)}_n ≤ s + 2`, where `C^{(i)}_r` are the constants of Lemma 3.3 for `A_i`. -/
def Good (d : DistData P) : Prop :=
  Function.Injective d.rk ∧ (∀ p q, p < q → d.rk p < d.rk q) ∧
  (∀ p q, d.κ p = false → d.κ q = false → p ≤ q ∨ q ≤ p) ∧
  (∀ p, d.κ p = true →
    IsTransitive (d.B p) ∧ ‖d.B p‖ ≤ 1 ∧ spectralRadius ℂ (d.B p) = 0 ∧
    ¬ Function.Surjective (ContinuousLinearMap.adjoint (d.B p)) ∧
    TVProps (d.B p) (d.u p) (d.m p) (d.ψ p) ∧ 0 < d.β p ∧ d.β p ≤ 1) ∧
  (∀ p q, p ⋖ q → d.κ p = true → d.κ q = true → d.v p q ≠ 0) ∧
  (∀ p q, p ⋖ q → d.κ p = false → d.κ q = true →
    d.v p q ∉ Set.range (ContinuousLinearMap.adjoint ((d.β q : ℂ) • d.B q))) ∧
  (∀ i j, d.κ i = true → d.κ j = true → d.rk i < d.rk j → ∀ a, 1 ≤ a →
    ‖((d.β j : ℂ) • d.B j) ^ a‖ ≤ d.ζ i (Fintype.card P * a)) ∧
  ∀ i, d.κ i = true → Antitone (d.ζ i) ∧ (∀ s, 0 < d.ζ i s) ∧
    ∀ s, d.ζ i s * 2 ^ s ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
      ∀ r, r ≤ s + Fintype.card P → ∀ M : ℝ,
        (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
        d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * (1 + M) * 2 ^ s ≤ 1

/-- The setting of the inductive step in the proof of sufficiency (l.1305–1312) for the element `p`, with the paper's
`M ⊖ H_S` as `M'`: `S` is a down-set of elements of rank `< rk p`; with `U` the other elements of rank `< rk p`, `M'`
is a closed subspace of `H_{U ∪ {p}}`, invariant under the compression of `T` to `H_{U ∪ {p}}`, with `M' ∩ H_U = 0`. -/
def IsStep (d : DistData P) (p : P) (S : Set P) (M' : Submodule ℂ (DistSp d.κ)) : Prop :=
  IsLowerSet S ∧ (∀ q ∈ S, d.rk q < d.rk p) ∧ IsClosed (M' : Set (DistSp d.κ)) ∧
  (∀ x ∈ M', ∀ q, (q ∈ S ∨ d.rk p < d.rk q) → x q = 0) ∧
  (∀ x ∈ M', piProjOn (blk d.κ) {q | q ∉ S ∧ d.rk q ≤ d.rk p} (d.op x) ∈ M') ∧
  ∀ x ∈ M', x p = 0 → x = 0

/-- The conclusion of the inductive step: `M' = 0`, or `M' = H_p` and every lower cover of `p` lies in `S` (so that
`M = H_S ⊕ H_p = H_{S ∪ {p}}` with `S ∪ {p}` a down-set). -/
def StepDone (d : DistData P) (p : P) (S : Set P) (M' : Submodule ℂ (DistSp d.κ)) : Prop :=
  M' = ⊥ ∨ (M' = blockSub d.κ p ∧ ∀ q, q ⋖ p → q ∈ S)

end DistData

/-- The case `p_N ∈ Ξ` of the proof of sufficiency (l.1313–1320). -/
def stmt_dist_case_one : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (d : DistData P) (p : P) (S : Set P)
    (M' : Submodule ℂ (DistSp d.κ)), d.Good → d.IsStep p S M' → d.κ p = false → d.StepDone p S M'

/-- Step 1 of the proof of sufficiency (l.1329–1366): in the case `p_N ∉ Ξ`, if the components of `M'` in the
infinite blocks of `U` of rank smaller than that of an infinite block `i ∈ U` vanish, so do its components in `H_i`. -/
def stmt_dist_step1 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (d : DistData P) (p : P) (S : Set P)
    (M' : Submodule ℂ (DistSp d.κ)), d.Good → d.IsStep p S M' → d.κ p = true →
    ∀ i, i ∉ S → d.rk i < d.rk p → d.κ i = true →
      (∀ i', i' ∉ S → d.rk i' < d.rk i → d.κ i' = true → ∀ x ∈ M', x i' = 0) →
      ∀ x ∈ M', x i = 0

/-- Step 2 of the proof of sufficiency and the end of the case `p_N ∉ Ξ` (l.1321–1328, l.1368–1377): if the
components of `M'` in all infinite blocks of `U` vanish, the inductive step is complete. -/
def stmt_dist_step2 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (d : DistData P) (p : P) (S : Set P)
    (M' : Submodule ℂ (DistSp d.κ)), d.Good → d.IsStep p S M' → d.κ p = true →
    (∀ i, i ∉ S → d.rk i < d.rk p → d.κ i = true → ∀ x ∈ M', x i = 0) → d.StepDone p S M'

/-- A power bound for block upper triangular operators (used in Step 1, l.1338–1347): let `X` act on `⊕_{q ∈ P} E_q`,
vanish on the vectors without components in the blocks of a finite set `F`, map into these blocks, and be block upper
triangular on `F` with respect to an injective rank `rk`; if the diagonal blocks satisfy `‖X_{qq}^e‖ ≤ g e` with `g`
nonincreasing, then `‖X^m‖ ≤ K (m + 1)^{|F|} g e` whenever `m ≥ 1` and `|F| (e + 1) ≤ m + 1`. -/
def stmt_triangular_pow : Prop :=
  ∀ (P : Type) [Fintype P] (E : P → Type) [∀ q, NormedAddCommGroup (E q)] [∀ q, InnerProductSpace ℂ (E q)]
    [∀ q, CompleteSpace (E q)] (rk : P → ℕ) (F : Finset P) (X : PiLp 2 E →L[ℂ] PiLp 2 E) (g : ℕ → ℝ),
    Function.Injective rk →
    (∀ x : PiLp 2 E, (∀ q ∈ F, x q = 0) → X x = 0) →
    (∀ (x : PiLp 2 E) (q : P), q ∉ F → X x q = 0) →
    (∀ (x : PiLp 2 E) (q : P), q ∈ F → (∀ j ∈ F, rk q ≤ rk j → x j = 0) → X x q = 0) →
    Antitone g → (∀ q ∈ F, ∀ e, ‖diagBlock E X q ^ e‖ ≤ g e) →
    ∃ K : ℝ, ∀ m e : ℕ, 1 ≤ m → F.card * (e + 1) ≤ m + 1 → ‖X ^ m‖ ≤ K * ((m : ℝ) + 1) ^ F.card * g e

/-- **Lemma 7.3** and **Remark 7.4**, limit form: let `B'` be transitive with `‖B'‖ ≤ 1`, let `B'`, `u` have the
properties `TVProps` along `m` with test vectors `ψ`, and let `A = β B'` with `0 < β ≤ 1`. Along every ultrafilter
finer than `atTop`, `A^{m_n − s}/‖A^{m_n}‖ → W_(s)` in the weak operator topology for every `s`, with
`A W_(s+1) = W_(s+1) A = W_(s)`; `‖W_(s)‖ ≤ C_s` and `β^{−s} ≤ C_s` (the constants of Lemma 3.3 for `A` along `m`);
`W_(0)` injective; `‖W_(0)^* ψ_n^{(t)}‖ ≤ 2^{3−n}` for `n ≥ 2`, `1 ≤ t ≤ m_n − 1`;
`|β^s ⟨W_(s) u, ψ_n^{(t)}⟩ − δ_st| ≤ 4 · 2^{−n}` for `n ≥ 2`, `1 ≤ s, t ≤ m_n − 2`; and `u ∉ ran A`. -/
def stmt_tv_limits : Prop :=
  ∀ (B : ell2 →L[ℂ] ell2) (u : ell2) (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2) (β : ℝ),
    IsTransitive B → ‖B‖ ≤ 1 → TVProps B u m ψ → 0 < β → β ≤ 1 →
    ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.atTop →
    ∃ W : ℕ → ell2 →L[ℂ] ell2,
      (∀ s, Filter.Tendsto
        (fun n => (ContinuousLinearMapWOT.ofCLM
          (‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - s)) : ell2 →WOT[ℂ] ell2))
        (𝒰 : Filter ℕ) (nhds (ContinuousLinearMapWOT.ofCLM (W s)))) ∧
      (∀ s, (β : ℂ) • B * W (s + 1) = W s ∧ W (s + 1) * ((β : ℂ) • B) = W s) ∧
      (∀ s, ‖W s‖ ≤ ratioConst ((β : ℂ) • B) m s ∧ (β ^ s)⁻¹ ≤ ratioConst ((β : ℂ) • B) m s) ∧
      LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) = ⊥ ∧
      (∀ n t, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n → ‖ContinuousLinearMap.adjoint (W 0) (ψ n t)‖ ≤ 8 / 2 ^ n) ∧
      (∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n →
        ‖(β : ℂ) ^ s * ⟪ψ n t, W s u⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n) ∧
      u ∉ Set.range ((β : ℂ) • B)

/-- Weak limits along ultrafilters: a bounded sequence in a Hilbert space converges weakly along every ultrafilter. -/
def stmt_weak_lim : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (x : ℕ → H) (r : ℝ),
    (∀ n, ‖x n‖ ≤ r) → ∀ 𝒰 : Ultrafilter ℕ, ∃ y : H, ‖y‖ ≤ r ∧
      ∀ w : H, Filter.Tendsto (fun n => ⟪w, x n⟫_ℂ) (𝒰 : Filter ℕ) (nhds ⟪w, y⟫_ℂ)

/-- The operator of the construction is quasinilpotent (l.1290–1291). -/
def stmt_dist_qn : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (d : DistData P), d.Good → spectralRadius ℂ d.op = 0

/-- The proof of sufficiency (l.1300–1377): the operator of the construction realizes `P` through the blocks. -/
def stmt_dist_realizes : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (d : DistData P), d.Good → Realizes d.op (blockSub d.κ)

/-- The choices of the construction (l.1266–1290): given operators as in Lemma 7.1 for every decay rate, data with
the conditions `DistData.Good` exist on every finite poset whose prescribed one-dimensional blocks form a chain. -/
def stmt_dist_data_exists : Prop :=
  stmt_tv_supply → ∀ (P : Type) [PartialOrder P] [Fintype P] (κ : P → Bool),
    (∀ p q, κ p = false → κ q = false → p ≤ q ∨ q ≤ p) → ∃ d : DistData P, d.κ = κ ∧ d.Good

/-- Transport to `ℓ²`: a quasinilpotent operator on `DistSp κ` with an infinite block that realizes `P` through the
blocks is unitarily equivalent to a quasinilpotent operator on `ℓ²` realizing `P` through subspaces of the same
dimensions (`∞` for infinite blocks, `1` for the others). -/
def stmt_dist_transport : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (κ : P → Bool) (T : DistSp κ →L[ℂ] DistSp κ),
    (∃ p, κ p = true) → spectralRadius ℂ T = 0 → Realizes T (blockSub κ) →
    ∃ (T' : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2), spectralRadius ℂ T' = 0 ∧ Realizes T' K ∧
      ∀ p, HasDim (K p) (if κ p then ⊤ else 1)

/-- A realization gives a lattice isomorphism `S ↦ K_S` of `𝒪(P)` onto `Lat T`, under which the gap of
`S ⋖ S ∪ {p}` is `K_p`. -/
def stmt_realizes_downsetIso : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Type) [PartialOrder P]
    [Finite P] (T : H →L[ℂ] H) (K : P → Submodule ℂ H), Realizes T K →
    IsDownsetIso T (sumSub K) ∧ ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
      sumSub K (insert p S) ⊓ (sumSub K S)ᗮ = K p

end ISP
