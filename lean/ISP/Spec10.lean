import ISP.Spec9

/-!
# Lean statements: Lemmas 3.1, 3.3, 3.4 and Theorems A and B for the operators of the construction of [10], from the
# facts (P1)–(P4) and condition (S) (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1, §2.3
(l.288–323) and §3 (l.324–400). In version 2, (P1)–(P4), Definition 2.6 and §3 are unchanged; there §2.3 also lists
facts (P6) and (P7), which are not used here. The paper uses the following facts about the construction of the preprint
[10] (Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²", Hexagon 2612.00240; [7] in
version 1), "all established in [10, Sections 3–4]": blocks `(K_n, T_n)`, `K_0 = ℂ`, `K_n = K_{n−1}^{D_n}` (`D_n ≥ 3`
slots), `T_n` nilpotent with a cyclic vector, and (P1)–(P4). For the operator `A` built under condition (S) of
Definition 2.6 (and (Q)), §3 proves Lemmas 3.1–3.4, which give Theorems A and B when `A` is transitive
([10, Theorem 1.1]). `IsA5Construction` below collects the facts used in §3 as hypotheses; nothing about [10] is proved
here.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec9.lean`).
* `d_n = D_1 ⋯ D_n` is `blockDim D n`, and `K_n` is `Blk D n = EuclideanSpace ℂ (Fin d_n)`; `K_{n+1} = K_n^{D_{n+1}}` is
  a linear isometry `slot n` of `K_{n+1}` onto `PiLp 2 (Fin D_{n+1} → K_n)` (slot `j` is the `j`-th copy).
* `xOp n`, `yOp n`, `slotProj n k` and `zOp n` act on `K_{n+1}`: they are the paper's `x`, `y_{n+1}`, the slot
  projections and `Z_{n+1}` at level `n + 1` (indices shifted by one to avoid subtraction). Thus `x = T_n ⊗ 1` acts in
  every slot; `(y v)_j = u_j T_n v_j + τ_{n+1} v_{j−1}` (`v_{−1} = 0`); `E_−` and `E_+`, the projections onto slots
  `0` and `D_{n+1} − 1`, are `slotProj n 0` and `slotProj n (D_{n+1} − 1)`; `σ = E_+ − E_−` and `Z = x σ`. The
  embedding `K_n → K_{n+1}`, `b ↦ ([b]_0 + [b]_{D_{n+1}−1})/√2`, is `embedBlk n`.
* The identification `K_1 ⊂ K_2 ⊂ ⋯ ⊂ ℓ²` is a family of linear isometries `J n : K_n → ℓ²` compatible with
  `embedBlk`; `B ↦ B̂` is a family of unital algebra homomorphisms `hat n` that are isometric and extend `B`
  (`B̂ (J n b) = J n (B b)`).
* `T_n` nilpotent with a cyclic vector is used through `T_n^{d_n} = 0` and `T_n^k ≠ 0` for `k < d_n`.
* (S) `τ_n ≤ η_n κ_{n−1}/(4 d_{n−1} + 6)`, `κ_m = min_{1 ≤ k < d_m} ‖T_m^k‖`, is stated for every `k` in that range;
  (Q) is `2 τ_{n+1} R_n ≤ 1/2`, `R_n = ∑_{k < d_n} n^{k+1} ‖T_n^k‖`.
* Only what §3 uses is assumed: (P1)–(P3) at the levels `n ≥ 2`, (P4) for `n ≥ 1`; the conditions
  `u_0 = −1`, `u_{D_n−1} = 1`, `|u_j| ≤ τ_n` on the multipliers and `T_0 = 0` are not needed. The identity
  `Z_n² = x² (E_+ + E_−)` of (P3), `‖x‖ ≤ 1` of (P2), and the isometry of the embedding in (P4) follow from the
  definitions.
* The exponents of Lemma 3.1 are `m_1 = 2`, `m_{n+1} = m_n − 2 + 2 d_n` (`mSeq`).
-/

namespace ISP

open scoped InnerProductSpace

/-- `d_n = D_1 ⋯ D_n` (`d_0 = 1`). -/
def blockDim (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => blockDim D n * D (n + 1)

/-- The block space `K_n = ℂ^{d_n}`. -/
abbrev Blk (D : ℕ → ℕ) (n : ℕ) : Type := EuclideanSpace ℂ (Fin (blockDim D n))

/-- The exponents `m_1 = 2`, `m_{n+1} = m_n − 2 + 2 d_n` of Lemma 3.1 (the value `m_0 = 2` is not used). -/
def mSeq (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n + 2 => mSeq D (n + 1) - 2 + 2 * blockDim D (n + 1)

/-- The data of the construction of [10] (§2.3): slot counts `D`, the slot structure `K_{n+1} = K_n^{D_{n+1}}`, the
operators `T_n`, the parameters `τ_n`, `ε_n`, `η_n`, the multipliers `u_j` of `y_n`, the identifications `J n`, the
extensions `B ↦ B̂`, and the operator `A`. -/
structure A5Data where
  D : ℕ → ℕ
  slot : ∀ n, Blk D (n + 1) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin (D (n + 1)) => Blk D n)
  T : ∀ n, Blk D n →L[ℂ] Blk D n
  τ : ℕ → ℝ
  ε : ℕ → ℝ
  η : ℕ → ℝ
  u : ∀ n, Fin (D n) → ℂ
  J : ∀ n, Blk D n →ₗᵢ[ℂ] ell2
  hat : ∀ n, (Blk D n →L[ℂ] Blk D n) →ₐ[ℂ] (ell2 →L[ℂ] ell2)
  A : ell2 →L[ℂ] ell2

/-- The projection of `PiLp 2 (Fin D → K)` onto the slots `j` with `j = k` (zero if `k ≥ D`). -/
noncomputable def piSlotProj {D : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (k : ℕ) :
    PiLp 2 (fun _ : Fin D => K) →L[ℂ] PiLp 2 (fun _ : Fin D => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => K)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => if i.val = k then ContinuousLinearMap.proj i else 0) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => K)).toContinuousLinearMap

namespace A5Data

variable (c : A5Data)

/-- Transport of an operator on `PiLp 2 (Fin D_{n+1} → K_n)` to `K_{n+1}` along `slot n`. -/
noncomputable def viaSlot (n : ℕ) (S : PiLp 2 (fun _ : Fin (c.D (n + 1)) => Blk c.D n) →L[ℂ]
    PiLp 2 (fun _ : Fin (c.D (n + 1)) => Blk c.D n)) : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1) :=
  (c.slot n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
    (c.slot n).toContinuousLinearEquiv.toContinuousLinearMap

/-- `x = T_n ⊗ 1` on `K_{n+1}`: `T_n` acting in every slot. -/
noncomputable def xOp (n : ℕ) : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1) :=
  c.viaSlot n <|
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (c.D (n + 1)) => Blk c.D n)).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.pi fun i => c.T n ∘L ContinuousLinearMap.proj i) ∘L
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (c.D (n + 1)) => Blk c.D n)).toContinuousLinearMap

/-- `y_{n+1}` on `K_{n+1}`: `(y v)_j = u_j T_n v_j + τ_{n+1} v_{j−1}` (with `v_{−1} = 0`). -/
noncomputable def yOp (n : ℕ) : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1) :=
  c.viaSlot n <|
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (c.D (n + 1)) => Blk c.D n)).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.pi fun i =>
        c.u (n + 1) i • (c.T n ∘L ContinuousLinearMap.proj i) +
          if h : 1 ≤ i.val then (c.τ (n + 1) : ℂ) • ContinuousLinearMap.proj ⟨i.val - 1, by omega⟩ else 0) ∘L
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (c.D (n + 1)) => Blk c.D n)).toContinuousLinearMap

/-- The projection of `K_{n+1}` onto slot `k`. -/
noncomputable def slotProj (n k : ℕ) : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1) :=
  c.viaSlot n (piSlotProj k)

/-- `Z_{n+1} = x σ` on `K_{n+1}`, with `σ = E_+ − E_−`, `E_−` and `E_+` the projections onto the first and the last
slot. -/
noncomputable def zOp (n : ℕ) : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1) :=
  c.xOp n ∘L (c.slotProj n (c.D (n + 1) - 1) - c.slotProj n 0)

/-- The embedding `K_n → K_{n+1}`, `b ↦ ([b]_0 + [b]_{D_{n+1}−1})/√2`. -/
noncomputable def embedBlk (n : ℕ) (b : Blk c.D n) : Blk c.D (n + 1) :=
  (c.slot n).symm (WithLp.toLp 2 fun j : Fin (c.D (n + 1)) =>
    if j.val = 0 ∨ j.val = c.D (n + 1) - 1 then ((Real.sqrt 2)⁻¹ : ℂ) • b else 0)

/-- Condition (Q) of Definition 2.6: `2 τ_{n+1} R_n ≤ 1/2` with `R_n = ∑_{k < d_n} n^{k+1} ‖T_n^k‖` (`n ≥ 1`). -/
def SatisfiesQ : Prop :=
  ∀ n, 1 ≤ n → 2 * c.τ (n + 1) * (∑ k ∈ Finset.range (blockDim c.D n), (n : ℝ) ^ (k + 1) * ‖c.T n ^ k‖) ≤ 1 / 2

end A5Data

/-- The facts about the construction of [10] used in §3 (§2.3: the blocks and (P1)–(P4)), together with condition (S)
of Definition 2.6. -/
def IsA5Construction (c : A5Data) : Prop :=
  -- the blocks: `D_n ≥ 3` slots, `T_n` nilpotent with a cyclic vector
  (∀ n, 1 ≤ n → 3 ≤ c.D n) ∧
  (∀ n, 1 ≤ n → c.T n ^ blockDim c.D n = 0 ∧ ∀ k < blockDim c.D n, c.T n ^ k ≠ 0) ∧
  -- (P1) at the levels `n + 1 ≥ 2`
  (∀ n, 1 ≤ n → 0 < c.ε (n + 1) ∧ c.T (n + 1) ^ blockDim c.D n = (c.ε (n + 1) : ℂ) • c.yOp n) ∧
  -- (P2)
  (∀ n, 1 ≤ n → ‖c.T (n + 1) - c.xOp n‖ ≤ c.τ (n + 1)) ∧ (∀ n, 1 ≤ n → ‖c.T n‖ ≤ 1) ∧
  -- (P3) at the levels `n + 1 ≥ 2`
  (∀ n, 1 ≤ n → ‖c.yOp n‖ ≤ 2 ∧ ‖c.yOp n ^ 2 - c.zOp n ^ 2‖ ≤ 6 * c.τ (n + 1)) ∧
  -- (P4)
  (∀ n, 1 ≤ n → ∀ b, c.J (n + 1) (c.embedBlk n b) = c.J n b) ∧
  (∀ n, 1 ≤ n → ∀ B : Blk c.D n →L[ℂ] Blk c.D n, ‖c.hat n B‖ = ‖B‖ ∧ ∀ b, c.hat n B (c.J n b) = c.J n (B b)) ∧
  ‖c.A‖ ≤ 1 ∧ (∀ n, 1 ≤ n → ‖c.A - c.hat n (c.T n)‖ ≤ 2 * c.τ (n + 1)) ∧
  -- (S), with `η_n > 0` and `∑_{n ≥ 2} η_n ≤ 1/8`
  (∀ n, 2 ≤ n → 0 < c.η n) ∧ Summable (fun n => c.η (n + 2)) ∧ ∑' n, c.η (n + 2) ≤ 1 / 8 ∧
  ∀ n k, 2 ≤ n → 1 ≤ k → k < blockDim c.D (n - 1) →
    c.τ n * (4 * blockDim c.D (n - 1) + 6) ≤ c.η n * ‖c.T (n - 1) ^ k‖

/-- The estimate behind Lemmas 3.1 and 3.3 at one level (the paper's level `n + 1 ≥ 2`): for every `p`, an operator
`Q` on `K_{n+1}` (namely `Q = x^p Z²`) satisfies `‖ε_{n+1}^{−2} T_{n+1}^{p + 2 d_n} − Q‖ ≤ (4p + 6) τ_{n+1}`,
`‖Q‖ = ‖T_n^{p+2}‖` and `⟨Q b̃, b̃'⟩ = ⟨T_n^{p+2} b, b'⟩` for the embedded vectors `b̃`, `b̃'` of `b`, `b'`. -/
def stmt_level_estimate : Prop :=
  ∀ c : A5Data, IsA5Construction c → ∀ n, 1 ≤ n → ∀ p : ℕ,
    ∃ Q : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1),
      ‖((c.ε (n + 1) : ℂ) ^ 2)⁻¹ • c.T (n + 1) ^ (p + 2 * blockDim c.D n) - Q‖ ≤ (4 * p + 6) * c.τ (n + 1) ∧
      ‖Q‖ = ‖c.T n ^ (p + 2)‖ ∧
      ∀ b b' : Blk c.D n, ⟪c.embedBlk n b', Q (c.embedBlk n b)⟫_ℂ = ⟪b', (c.T n ^ (p + 2)) b⟫_ℂ

/-- **Lemma 3.1** (persistent powers), for the construction: `m_n → ∞`, and there are unit vectors `ξ, ζ ∈ K_1 ⊂ ℓ²`
with `Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖/2 > 0` for all `n ≥ 1`. -/
def stmt_lem_persistent : Prop :=
  ∀ c : A5Data, IsA5Construction c →
    Filter.Tendsto (mSeq c.D) Filter.atTop Filter.atTop ∧
    ∃ ξ ζ : Blk c.D 1, ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧
      ∀ n, 1 ≤ n → 0 < ‖c.A ^ mSeq c.D n‖ ∧
        ‖c.A ^ mSeq c.D n‖ / 2 ≤ RCLike.re ⟪c.J 1 ζ, (c.A ^ mSeq c.D n) (c.J 1 ξ)⟫_ℂ

/-- **Lemma 3.3** (bounded ratios), for the construction: for each `s`,
`sup {‖A^{m_n − s}‖/‖A^{m_n}‖ : n ≥ 1, m_n ≥ s} < ∞`. -/
def stmt_lem_ratios : Prop :=
  ∀ c : A5Data, IsA5Construction c → ∀ s : ℕ,
    BddAbove {r : ℝ | ∃ n, 1 ≤ n ∧ s ≤ mSeq c.D n ∧ r = ‖c.A ^ (mSeq c.D n - s)‖ / ‖c.A ^ mSeq c.D n‖}

/-- **Lemma 3.4**, for the construction, if `A` is transitive: `A` is injective with dense range, `ran A` is not
closed, `0 ∈ σ(A)`, `A^*` is not surjective, and `A` and `A^*` have no eigenvectors; under (Q), `A` is
quasinilpotent. -/
def stmt_abasic_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → IsTransitive c.A →
    Function.Injective c.A ∧ Dense (LinearMap.range (c.A : ell2 →ₗ[ℂ] ell2) : Set ell2) ∧
    ¬ IsClosed (LinearMap.range (c.A : ell2 →ₗ[ℂ] ell2) : Set ell2) ∧ ¬ IsUnit c.A ∧
    ¬ Function.Surjective (ContinuousLinearMap.adjoint c.A) ∧
    (∀ (μ : ℂ) (v : ell2), c.A v = μ • v → v = 0) ∧
    (∀ (μ : ℂ) (v : ell2), ContinuousLinearMap.adjoint c.A v = μ • v → v = 0) ∧
    (c.SatisfiesQ → spectralRadius ℂ c.A = 0)

/-- The operator of the construction has the properties `PropsA5S` (`ISP/Spec6.lean`) used by Theorems A and B, if
it is transitive. -/
def stmt_propsA5S_of_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → IsTransitive c.A → PropsA5S c.A

/-- **Theorem A**, first part, for the operator `A` of the construction, if it is transitive: for every `n ≥ 1`,
`Lat 𝒥_n(A)` is the `(n+1)`-element chain `{H ⊗ span(e_1, …, e_k) : 0 ≤ k ≤ n}`, all of whose gaps are
infinite-dimensional. -/
def stmt_thmA_first_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → IsTransitive c.A →
    ∀ n : ℕ, 1 ≤ n →
      Lat (jordanOp c.A n) = Set.range (fun k : Fin (n + 1) => jordanSub ell2 n k) ∧
      ∀ k : ℕ, k < n →
        ¬ FiniteDimensional ℂ ↥(jordanSub ell2 n (k + 1) ⊓ (jordanSub ell2 n k)ᗮ)

/-- **Theorem A**, second part, for the operator `A` of the construction under (S) and (Q), if it is transitive:
`Lat (A ⊗ I + I ⊗ N) = {ℓ² ⊗ V : V ∈ Lat N}` for every cyclic matrix `N`; hence every finite product of finite chains
is attainable on `ℓ² ⊗ ℂᵐ ≅ ℓ²` with all gaps infinite-dimensional. -/
def stmt_thmA_second_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    (∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ), IsCyclicMatrix N →
      Lat (tensorOp c.A N) = tensorSub ell2 n '' matLat N) ∧
    ∀ (r : ℕ) (ns : Fin r → ℕ), ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ),
      Nonempty (↥(Lat (tensorOp c.A N)) ≃o (∀ i : Fin r, Fin (ns i + 1))) ∧
      ∀ a b, IsCoverIn (tensorOp c.A N) a b → IsInfCover (tensorOp c.A N) a b

/-- **Theorem B** (the pentagon), for the operator `A` of the construction, if it is transitive: the conclusion of
`stmt_thmB` (`ISP/Spec6.lean`) for `A`. -/
def stmt_thmB_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → IsTransitive c.A →
    ∃ (x₁ : ell2) (U : ell2 ≃ₗᵢ[ℂ] ell2) (V : ell2 →L[ℂ] WithLp 2 (ell2 × ℂ)),
      x₁ ∉ LinearMap.range (c.A : ell2 →ₗ[ℂ] ell2) ∧
      (LinearMap.range (c.A : ell2 →ₗ[ℂ] ell2)).map (U.toLinearEquiv : ell2 →ₗ[ℂ] ell2) =
        LinearMap.range (Mop c.A x₁ : WithLp 2 (ell2 × ℂ) →ₗ[ℂ] ell2) ∧
      Mop c.A x₁ ∘L V = (U.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L c.A ∧
      let 𝒜 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := prodSub firstSummand ⊥
      let ℬ : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := firstSummand
      let 𝒞 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) :=
        LinearMap.range (graphMap ((U.symm.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L Mop c.A x₁) :
          WithLp 2 (ell2 × ℂ) →ₗ[ℂ] WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2))
      IsPentagon (pentOp c.A x₁ U V) 𝒜 ℬ 𝒞 ∧
        ¬ FiniteDimensional ℂ 𝒜 ∧ Module.finrank ℂ ↥(ℬ ⊓ 𝒜ᗮ) = 1 ∧
        ¬ FiniteDimensional ℂ ℬᗮ ∧ ¬ FiniteDimensional ℂ 𝒞 ∧ ¬ FiniteDimensional ℂ 𝒞ᗮ

end ISP
