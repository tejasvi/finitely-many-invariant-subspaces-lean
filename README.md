# Lean 4 formalization of part of "Operators with finitely many invariant subspaces"

**License:** Apache-2.0 (see `LICENSE`).

**Changes from version 2** (Zenodo 10.5281/zenodo.25565872). The necessity in Theorem B is now formalized without
premises (`FinInv.ThmB.thmB_nec`). In version 2 it was formalized relative to the Riesz decomposition for a splitting of
the spectrum (`stmt_riesz_split`), a textbook theorem that is not in the pinned Mathlib. This version proves that
theorem (`FinInv.ThmB.riesz_split`; files `lean/FinInv/RieszA.lean`–`RieszD.lean`, `RieszMain.lean`), by area integrals
in place of contour integrals. The other modules are unchanged, except for comments in `lean/FinInv/SpecThmB.lean`.

This folder contains a Lean 4 formalization of part of T. S. Tomar, "Operators with finitely many invariant subspaces",
version 1 (Zenodo 10.5281/zenodo.25516295; `main.tex` sha256
`4b5ec77eb56f24f832acf3dc0e27924675ff0c3f5af6418d4aab76fcff69d5e1`, `main.pdf` sha256
`1491b21d08e80535ec5210e1d4d3d02007b4ca87cef8948213028a5f9a84adc5`). Numbers and LaTeX labels refer to that paper. The
folder `lean/ISP/` contains the part of version 10 of the Lean record of "Attainable lattices after a counterexample to
the invariant subspace problem" (Zenodo 10.5281/zenodo.25563011) on which the formalization depends. The formalized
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
- **Theorem 6.1** for the functor of gap data with `k_μ(0) = 0`, parts (a), (b) and (c);
- **Theorem 5.3** for the functor of a single-label gap datum with `k(0) = 0`;
- the necessity in **Theorem B**: if `σ(T) = Σ` and the labelled lattice of `T` is a finite labelled lattice `(L, t)`,
  then `Σ` has finitely many components, and `(L, t)` is a product with one factor for each component, each satisfying
  (a) or (b);
- the **Riesz decomposition**, which is used for this and is not in the pinned Mathlib: if `σ(T) = K₁ ∪ K₂` with `K₁`,
  `K₂` nonempty, closed and disjoint, there is a bounded idempotent `P` commuting with `T` such that the restrictions of
  `T` to `ran P` and `ker P` have the spectra `K₁` and `K₂` (I. Gohberg, S. Goldberg and M. A. Kaashoek, *Classes of
  Linear Operators*, Vol. I (Operator Theory: Advances and Applications 49, Birkhäuser, 1990), chapter "Riesz
  Projections and Functional Calculus", Theorem 2.2 (doi:10.1007/978-3-0348-7509-7_2)). It is standard background in the
  paper ("Riesz projections");
- the **finite-dimensional case of Theorem B** (reference [2] of the paper), in both directions: for `Σ` nonempty and
  finite, `(L, t)` is the labelled lattice of an operator with spectrum `Σ` on a finite-dimensional space iff it is a
  product of chains, one for each `ω ∈ Σ`, each with at least two elements and only `ω`-covers;
- the examples of the introduction (chains, combinatorial part; `M_k`, both for labellings and for operators) and
  Example 3.3 apart from its last sentence;
- relative to `stmt_thm_base0` (Theorem 4.1 for `ℋ' = 0`) as the only named premise: the sufficiency in **Theorem A**,
  the sufficiency in Corollary 1.2, the example of chains for operators, and the sufficiency in **Theorem B** when (a)
  holds for at most one factor and (b) for all others.

The named premise `stmt_thm_base0` is Theorem 4.1 (`thm:base`) for `ℋ' = 0`: for every finite lattice `M` with at least
two elements and every nonempty, compact and connected `Σ ⊂ ℂ`, an operator `T` on `ℓ²` with `σ(T) = Σ` and an
isomorphism of `M` onto `Lat T` with infinite-dimensional gaps such that `T − λ` is in general position (4.1) for every
`λ ∈ Σ`. It is proved in the paper (Theorem 4.1) but not formalized here. Its case `Σ = {0}` implies the named premise
`stmt_genpos_exists` of the Lean record cited above (`FinInv.base0_genpos`). Cases of Theorem 4.1 for `ℋ' = 0` have been
formalized in Lean 4 by others, according to their manuscripts and repository pages: H. Liu and Q. Guo
(`github.com/liushanshan999/invariant-subspace-lattices`) for `Σ = {0}`, that is, every finite lattice with at least two
elements is `Lat T` for a quasinilpotent operator `T` on `ℓ²` with infinite-dimensional gaps, without the general
position (4.1); and Y. Lin (`github.com/CoolRmal/transitive-operators`) for the lattice with two elements, that is,
every nonempty compact connected subset of `ℂ` is the spectrum of an operator on `ℓ²` without nontrivial closed
invariant subspaces. For contractions, and for `Σ` in the closed unit disc that omits a point of the unit circle, this
is also formalized in `github.com/nkya12585-ux/spectra-of-transitive-contractions`, where no author is named. Two
further formalizations make no statement on the spectrum: Claude (Anthropic) (`github.com/anthropics/formal-math`,
project `isp-hilbert-spaces`) for an operator on `ℓ²` without nontrivial closed invariant subspaces, and H. Liu, Q. Guo
and K. Deng (in the repository of Liu and Guo) for a single matrix that realizes a given finite lattice with at least
two elements, with infinite-dimensional gaps, on every `ℓ^p`, `1 ≤ p < ∞`, and on `c_0`. We have not built these files,
and nothing in this record uses them.

Not formalized are the sufficiency in Theorem B when (a) holds for two or more factors (the full sufficiency is stated
as `stmt_thmB_suff`, not proved), the sentences after Theorem B (separability, `ℓ²`, and finite dimension when (b) holds
for all `i`), Theorem 4.1 (for any `ℋ'`) with (4.2) and the lemmas and propositions of Section 4, Theorems 5.3 and 6.1
for functors other than those of gap data, Example 3.2, the last sentence of Example 3.3, the paragraph after Corollary
1.2, the consequence drawn in Remark 2.3 for hyperinvariant subspaces, Remark 6.2, the questions of Section 8, and the
isomorphism (3.3) as a separate statement. All theorems use only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no `native_decide`. The inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/FinInv/Spec.lean`, `SpecMore.lean`, `SpecChain.lean`, `SpecEx.lean`, `SpecSeveral.lean`, `SpecSeveralB.lean`,
  `SpecSeveralC.lean`, `SpecThmB.lean`, `SpecThmBSuff.lean`: definitions and the statements `stmt_*` (no proofs).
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
  covers; the spectrum), assembled in `SevMain.lean`; the module isomorphisms of part (b) for all pairs and Theorem 5.3
  for a single-label gap datum in `SevK0.lean`, `SevK.lean`, `SevL.lean`, `SevBImp.lean`, `SevMainB.lean`; part (c) in
  `SevCImp.lean`, `SevMainC.lean`.
- `lean/FinInv/AsmA.lean`, `AsmI.lean`, `AsmM.lean`, `OpD.lean`–`OpF.lean`: the sufficiency in Theorem A relative to
  Theorem 4.1 for `ℋ' = 0` (gap data with a new least element, the compression to `𝓛₀^⊥` and the identification with
  `ℓ²`); `lean/FinInv/AsmFinal.lean`: the sufficiency in Theorem A, the sufficiency in Corollary 1.2 and the example of
  chains for operators, relative to Theorem 4.1 for `ℋ' = 0`.
- `lean/FinInv/ThmB0.lean`, `ThmBA.lean`, `ThmBSplitA.lean`, `ThmBSplitB.lean`, `ThmBSplit.lean`, `ThmBFinA.lean`,
  `ThmBFinB.lean`, `ThmBFin.lean`, `ThmBMain.lean`: the necessity in Theorem B from the Riesz decomposition (the
  induction; the product decomposition along an idempotent; the finite-dimensional factors; the assembly).
- `lean/FinInv/RieszA.lean`, `RieszB.lean`, `RieszC.lean`, `RieszD.lean`: the Riesz decomposition (`∂̄` and its area
  integrals; integrals against the resolvent; the idempotent, in a Banach algebra; the restrictions of `T` and their
  spectra); `lean/FinInv/RieszMain.lean`: the Riesz decomposition and the necessity in Theorem B as stated.
- `lean/FinInv/ThmBSuff*.lean`: the sufficiency in Theorem B with at most one factor (a), and the finite-dimensional
  case (`ThmBSuffA.lean` the induction, `ThmBSuffB1.lean`, `ThmBSuffB2.lean`, `ThmBSuffB.lean` the paper's Case (b),
  `ThmBSuffFA.lean` Jordan blocks, `ThmBSuffFB.lean`, `ThmBSuffFC.lean` the necessity in finite dimension,
  `ThmBSuffMain.lean` the assembly).
- `lean/ISP/`: the 160 modules of the Lean record cited above on which these files depend (definitions of `Lat T`,
  covers, general position, and the theorems used in the proofs).
- `lean/FinInv.lean`: the root module, importing all of the above.
- `lean/audit/AxiomsFinInv.lean`: axioms of 39 theorems, and checks that 37 of them prove their statements.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsFinInv.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 243 modules of `lean/FinInv/` and `lean/ISP/` and the root
  `lean/FinInv.lean`) was compiled from source with `lean` in dependency order (same toolchain, options and pinned
  Mathlib), and `audit/AxiomsFinInv.lean` was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
