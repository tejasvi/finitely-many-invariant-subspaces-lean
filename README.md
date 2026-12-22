# Lean 4 formalization of part of "Operators with finitely many invariant subspaces"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of part of T. S. Tomar, "Operators with finitely many invariant subspaces",
version 1 (Zenodo 10.5281/zenodo.25516295; `main.tex` sha256
`4b5ec77eb56f24f832acf3dc0e27924675ff0c3f5af6418d4aab76fcff69d5e1`, `main.pdf` sha256
`1491b21d08e80535ec5210e1d4d3d02007b4ca87cef8948213028a5f9a84adc5`). Numbers and LaTeX labels refer to that paper. The
folder `lean/ISP/` contains the part of version 9 of the Lean record of "Attainable lattices after a counterexample to
the invariant subspace problem" (Zenodo 10.5281/zenodo.25533729) on which the formalization depends. The formalized
results are:
- Lemma 2.1, the display (2.1), Proposition 2.2 and Remark 2.3, and the existence of the labelled lattice `Lat_* T` when
  `Lat T` is finite;
- the necessity in **Theorem A**: the labelled lattice of an operator on `ℓ²` with finite `Lat T` is admissible, and its
  finite labels belong to the spectrum;
- **Corollary 1.2**, apart from the sufficiency of (i)–(iii): the form `t(S ⋖ S ∪ {p}) = τ(p)` of the labels, the
  necessity of (i)–(iii), and the equivalence of (i)–(iii) with the admissibility of this labelling;
- **Theorem 3.1** (the structure of admissible labellings) with its last sentence and the remark after it, and the claim
  after (3.3) that `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` is a lattice;
- the display (5.1) with the sentence after it, and Lemmas 5.1 and 5.2;
- **Theorem 6.1** for the functor of gap data with `k_μ(0) = 0` (parts (a) and (b); the module isomorphisms of (b) for
  covers);
- the examples of the introduction (chains, combinatorial part; `M_k`, both for labellings and for operators) and
  Example 3.3 apart from its last sentence;
- relative to `stmt_thm_base0` (Theorem 4.1 for `ℋ' = 0`) as the only named premise: the sufficiency in **Theorem A**,
  the sufficiency in Corollary 1.2, and the example of chains for operators.

The named premise `stmt_thm_base0` is Theorem 4.1 (`thm:base`) for `ℋ' = 0`: for every finite lattice `M` with at least
two elements and every nonempty, compact and connected `Σ ⊂ ℂ`, an operator `T` on `ℓ²` with `σ(T) = Σ` and an
isomorphism of `M` onto `Lat T` with infinite-dimensional gaps such that `T − λ` is in general position (4.1) for every
`λ ∈ Σ`. It is proved in the paper (Theorem 4.1) but not formalized here. Its case `Σ = {0}` implies the named premise
`stmt_genpos_exists` of the Lean record cited above (`FinInv.base0_genpos`). Not formalized are Theorem B, Theorem 4.1
(for any `ℋ'`) with (4.2) and the lemmas and propositions of Section 4, Theorem 5.3 (for single-label gap data the
lattice part of the same construction, Theorem 9.8 of the Lean record cited above, is used here, but not the
isomorphisms `𝒴_m/𝒳_m ≅ F(m)` that Theorem 5.3 states), Theorem 6.1 for functors other than those of gap data, part (c)
of Theorem 6.1 and the module isomorphisms of its part (b) for pairs that are not covers, Example 3.2, the last sentence
of Example 3.3, the paragraph after Corollary 1.2, the consequence drawn in Remark 2.3 for hyperinvariant subspaces,
Remark 6.2, Section 7, the questions of Section 8, and the isomorphism (3.3) as a separate statement. All theorems use
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`. The
inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/FinInv/Spec.lean`, `SpecMore.lean`, `SpecChain.lean`, `SpecEx.lean`, `SpecSeveral.lean`: definitions and the
  statements `stmt_*` (no proofs).
- `lean/FinInv/NecA.lean`, `NecB.lean`, `NecC.lean`: Lemma 2.1, the labelled lattice `Lat_* T`, Proposition 2.2 and the
  necessity in Theorem A; `lean/FinInv/MoreA.lean`: the display (2.1), the display (5.1) with the sentence after it, and
  Lemmas 5.1 and 5.2; `lean/FinInv/MoreB.lean`: Remark 2.3.
- `lean/FinInv/Struct1.lean`: `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` is a lattice; `lean/FinInv/Struct2.lean`: Theorem 3.1, "if";
  `lean/FinInv/Struct3.lean`: its last sentence; `lean/FinInv/Struct4.lean`–`Struct8.lean`: Theorem 3.1, "only if" (the
  congruences `θ_μ` and the finite covers; their independence; the classes of `θ`; the gap data; the isomorphism), and
  Theorem 3.1 (`Struct8.lean`).
- `lean/FinInv/PosA.lean`, `PosB.lean`, `PosC.lean`, `PosD.lean`: Corollary 1.2 (covers of `𝒪(P)`, the combinatorial
  equivalence, the form of the labels and the necessity); `lean/FinInv/PosEA.lean`: its sufficiency, relative to the
  sufficiency in Theorem A.
- `lean/FinInv/ChainA.lean`, `ChainB.lean`: the example of chains; `lean/FinInv/ExA.lean`, `ExB.lean`: the example of
  `M_k`; `lean/FinInv/ExC.lean`, `ExD.lean`: Example 3.3.
- `lean/FinInv/Base0.lean`: Theorem 4.1 for `ℋ' = 0` and `Σ = {0}` gives the premise `stmt_genpos_exists` of the Lean
  record cited above.
- `lean/FinInv/Wire.lean`: the first sentence and the necessity in Corollary 1.2, and the example of chains for
  operators relative to the sufficiency in Theorem A, assembled from the results above.
- `lean/FinInv/Sev*.lean`, `lean/FinInv/OpA.lean`, `lean/FinInv/OpC.lean`: Theorem 6.1 for the functor of gap data (per
  eigenvalue through Theorem 9.8 of the Lean record cited above; the intersection space; the lattice isomorphism; the
  covers; the spectrum).
- `lean/FinInv/AsmA.lean`, `AsmI.lean`, `AsmM.lean`, `OpD.lean`–`OpF.lean`: the sufficiency in Theorem A relative to
  Theorem 4.1 for `ℋ' = 0` (gap data with a new least element, the compression to `𝓛₀^⊥` and the identification with
  `ℓ²`); `lean/FinInv/AsmFinal.lean`: the sufficiency in Theorem A, the sufficiency in Corollary 1.2 and the example of
  chains for operators, relative to Theorem 4.1 for `ℋ' = 0`.
- `lean/ISP/`: the 155 modules of the Lean record cited above on which these files depend (definitions of `Lat T`,
  covers, general position, and the theorems used in the proofs).
- `lean/FinInv.lean`: the root module, importing all of the above.
- `lean/audit/AxiomsFinInv.lean`: axioms of the 29 theorems and identity checks for the 27 stated
  results.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsFinInv.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 204 modules of `lean/FinInv/` and `lean/ISP/` and the root
  `lean/FinInv.lean`) was compiled from source with `lean` in dependency order (same toolchain, options and pinned
  Mathlib), and `audit/AxiomsFinInv.lean` was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
