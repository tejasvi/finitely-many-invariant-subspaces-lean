# Lean 4 formalization of part of "Operators with finitely many invariant subspaces"

**License:** Apache-2.0 (see `LICENSE`).

**Changes from version 5** (Zenodo 10.5281/zenodo.25592516). New is a partial answer to **Question 8.1** of the paper,
on the spectra of the compressions to the gaps, for chains (`FinInv.Q81.chain_spectra`, `FinInv.Q81.chain_spectra_peak`,
`FinInv.Q81.real_spectra`); see the list below. It does not depend on a premise. The modules of version 5 are unchanged;
a comment in `FinInv/SpecGapSpec.lean` still says that the question is open, without mentioning the partial answer, and
comments in `FinInv/Spec.lean`, `SpecSeveralB.lean`, `SpecSeveralC.lean` and `ISP/SpecFunctorAll.lean` still say that
Theorem 6.1 for general functors, the isomorphism (3.3) or that `L(F)` is a lattice is not stated; these results are
formalized since version 5. The folder `lean/ISP/` is now taken from version 13 of the Lean record cited below; the
modules used in version 5 are the same there, and comments in `lean/ISP/` that call statements premises are explained in
the README of that record.

This folder contains a Lean 4 formalization of part of T. S. Tomar, "Operators with finitely many invariant subspaces",
version 1 (Zenodo 10.5281/zenodo.25516295; `main.tex` sha256
`4b5ec77eb56f24f832acf3dc0e27924675ff0c3f5af6418d4aab76fcff69d5e1`, `main.pdf` sha256
`1491b21d08e80535ec5210e1d4d3d02007b4ca87cef8948213028a5f9a84adc5`). Numbers and LaTeX labels refer to that paper. The
folder `lean/ISP/` contains the part of version 13 of the Lean record of "Attainable lattices after a counterexample to
the invariant subspace problem" (Zenodo 10.5281/zenodo.25593921) on which the formalization depends. The formalized
results are:
- Lemma 2.1, the display (2.1), Proposition 2.2 and Remark 2.3 with the consequence for hyperinvariant subspaces (if
  `Lat T` is finite, the hyperinvariant subspaces of `T` are the members of `Lat T`), and the existence of the labelled
  lattice `Lat_* T` when `Lat T` is finite;
- **Theorem A**: for `Σ ⊂ ℂ` nonempty, compact and connected and a finite labelled lattice `(L, t)`, there is a bounded
  operator `T` on `ℓ²` with `σ(T) = Σ` and labelled lattice `(L, t)` iff `t` is admissible and its finite labels belong
  to `Σ`; and the sentences after it: every finite lattice with at least two elements occurs with every such `Σ`, with
  infinite-dimensional gaps only, and every such `Σ` is the spectrum of an operator on `ℓ²` without nontrivial closed
  invariant subspaces;
- **Theorem 4.1** in full: for a finite lattice `M` with at least two elements, a nonempty, compact and connected `Σ ⊂
  ℂ` and a bounded operator `T'` on a Hilbert space `ℋ'` with `σ(T') ∩ Σ = ∅` and the condition on `z_0` and `a`, there
  are an operator `T` on `ℓ²` with `σ(T) = Σ` and an isomorphism `m ↦ ℋ_m` of `M` onto `Lat T` with infinite-dimensional
  gaps such that `T − λ` is in general position (4.1) for every `λ ∈ Σ` and `Lat(T' ⊕ T) = {N' ⊕ ℋ_m}` (4.2);
- **Corollary 1.2**: the form `t(S ⋖ S ∪ {p}) = τ(p)` of the labels, the necessity and the sufficiency of (i)–(iii), and
  the equivalence of (i)–(iii) with the admissibility of this labelling; and the first sentence of the paragraph after
  it, on the sets `Ξ ⊆ P` that belong to the one-dimensional gaps, and the conclusion drawn from it: the condition that
  is necessary by Proposition 8.5(i) of "Attainable lattices after a counterexample to the invariant subspace problem"
  (version 4, Zenodo 10.5281/zenodo.25511091) is also sufficient;
- **Theorem 3.1** (the structure of admissible labellings) with its last sentence and the remark after it, and the claim
  after (3.3) that `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` is a lattice; from Section 3 also: `L(F)` is a lattice for every functor
  `F`, with the joins and meets given in the paper; (3.2) defines a functor; and the isomorphism (3.3), `L(M; (k_μ,
  κ_μ)_{μ ∈ Λ}) ≅ L(F)`, with the description of the labels after it;
- the display (5.1) with the sentence after it, and Lemmas 5.1 and 5.2;
- **Theorem 6.1** for every functor `F : M → Mod` with `F(0) = 0` such that all eigenvalues of `z` on the modules `F(m)`
  belong to `Σ`, parts (a), (b) and (c) (`FinInv.thm_several_all`); and, in separate forms, for the functor of gap data
  with `k_μ(0) = 0`;
- **Theorem 5.3** for every functor `F` with `F(0) = 0` (`ISP.thm_functor_all`, in the Lean record cited above), and in
  a separate form for the functor of a single-label gap datum with `k(0) = 0`;
- **Theorem B**: for `Σ ⊂ ℂ` nonempty and compact and a finite labelled lattice `(L, t)`, there is a bounded operator
  `T` on a Hilbert space with `σ(T) = Σ` and labelled lattice `(L, t)` iff `Σ` has finitely many components and `(L, t)`
  is a product with one factor for each component, each satisfying (a) or (b); and the three statements after it: the
  space of `T` is separable; `T` can be taken on `ℓ²` iff (a) holds for at least one `i`, and iff `(L, t)` has an
  `∞`-cover; if (b) holds for all `i`, the space is finite-dimensional;
- the **Riesz decomposition**, which is used for the necessity in Theorem B and is not in the pinned Mathlib: if `σ(T) =
  K₁ ∪ K₂` with `K₁`, `K₂` nonempty, closed and disjoint, there is a bounded idempotent `P` commuting with `T` such that
  the restrictions of `T` to `ran P` and `ker P` have the spectra `K₁` and `K₂` (I. Gohberg, S. Goldberg and M. A.
  Kaashoek, *Classes of Linear Operators*, Vol. I (Operator Theory: Advances and Applications 49, Birkhäuser, 1990),
  chapter "Riesz Projections and Functional Calculus", Theorem 2.2 (doi:10.1007/978-3-0348-7509-7_2)). It is standard
  background in the paper ("Riesz projections");
- the **finite-dimensional case of Theorem B** (reference [2] of the paper), in both directions: for `Σ` nonempty and
  finite, `(L, t)` is the labelled lattice of an operator with spectrum `Σ` on a finite-dimensional space iff it is a
  product of chains, one for each `ω ∈ Σ`, each with at least two elements and only `ω`-covers;
- the examples of the introduction (chains and `M_k`, both for labellings and for operators), Example 3.2 and Example
  3.3;
- **Remark 6.2**: if `Lat T` is finite, `σ(T)` is the union of the spectra of the compressions of `T` to the gaps of a
  maximal chain, and these spectra are connected; and the operator in Theorem A can be chosen such that the compression
  to every infinite-dimensional gap has the spectrum `Σ`; with the remark in Question 8.1 that for a chain with three
  elements and two infinite-dimensional gaps the two spectra intersect;
- **Question 8.1**, a partial answer for chains (it is not in version 1 of the paper): let `K_1, …, K_n`, `n ≥ 1`, be
  compact connected sets with a common point `a`, and suppose that some polynomial `h` has `h(a) = 1` and `|h| < 1` at
  the other points of `K_1 ∪ ⋯ ∪ K_n`; for example, that a closed disc of positive radius contains all `K_i` and has `a`
  on its boundary. Then there is a bounded operator on `ℓ²` whose lattice is a chain with `n + 1` elements, with
  infinite-dimensional gaps, such that the compression to the `i`-th gap has the spectrum `K_i`
  (`FinInv.Q81.chain_spectra_peak`; `FinInv.Q81.chain_spectra` has a weaker hypothesis on `K_1 ∪ ⋯ ∪ K_n` and `a`,
  `SmallPoly`, see `FORMALIZATION.md`, §3). For a chain with three elements, two infinite-dimensional gaps and spectra
  in `ℝ`, nonempty compact connected sets `K_1`, `K_2` occur if and only if they intersect (`FinInv.Q81.real_spectra`).
  The question is not answered in general, also not for chains: common points at which the weaker condition of
  `FinInv.Q81.chain_spectra` fails are not covered (for example, if `K_1` is a closed disc of positive radius and `K_2`
  consists of its centre), for `n ≥ 3` a point common to all `K_i` is assumed, and all gaps are infinite-dimensional.
  `PROOF_Q81.md` is a readable account of the theorems and their proof, with a table of the Lean names;
- the case of Question 8.5 that the paper states as known: `Lat(T' ⊕ S) = {N' ⊕ K}` if `Lat T'` and `Lat S` are finite,
  `σ(T') ∩ σ(S) = ∅` and one of the two spaces is finite-dimensional (the question itself is open).

None of these results depends on a named premise. The formal proof of Theorem 4.1
(`lean/FinInv/Base0A.lean`–`Base0J.lean`, `Base0Main.lean`) differs from the proof printed in Section 4 of the paper;
`PROOF_THM41.md` is a readable account of it, with a table of the Lean names. The construction follows Liu and Guo,
whose work develops the construction of Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²"
(Hexagon 2612.00240); see the credits in Section 4.1 of the paper. The existence of an operator on `ℓ²` without
nontrivial closed invariant subspaces is a result of that preprint; the case `Σ = {0}`, that every finite lattice with
at least two elements is realized by a quasinilpotent operator, is a theorem of Liu and Guo, also proved by Yuan and Ren
(Hexagon 2612.04896); and transitive operators with prescribed spectrum are also in the work of Lin and, for
contractions, in the draft "Spectra of transitive contractions and Halmos's third problem" cited in the paper. Cases of
Theorem 4.1 for `ℋ' = 0` have been formalized in Lean 4 by others, according to their manuscripts and repository pages:
H. Liu and Q. Guo (`github.com/liushanshan999/invariant-subspace-lattices`) for `Σ = {0}`, that is, every finite lattice
with at least two elements is `Lat T` for a quasinilpotent operator `T` on `ℓ²` with infinite-dimensional gaps, without
the general position (4.1); and Y. Lin (`github.com/CoolRmal/transitive-operators`) for the lattice with two elements,
that is, every nonempty compact connected subset of `ℂ` is the spectrum of an operator on `ℓ²` without nontrivial closed
invariant subspaces. For contractions, and for `Σ` in the closed unit disc that omits a point of the unit circle, this
is also formalized in `github.com/nkya12585-ux/spectra-of-transitive-contractions`, where no author is named. Two
further formalizations make no statement on the spectrum: Claude (Anthropic) (`github.com/anthropics/formal-math`,
project `isp-hilbert-spaces`) for an operator on `ℓ²` without nontrivial closed invariant subspaces, and H. Liu, Q. Guo
and K. Deng (in the repository of Liu and Guo) for a single matrix that realizes a given finite lattice with at least
two elements, with infinite-dimensional gaps, on every `ℓ^p`, `1 ≤ p < ∞`, and on `c_0`. We have not built these files,
and nothing in this record uses them. Parts of the project `isp-hilbert-spaces`, statements and some of the proofs, were
read as text; no text or code was copied from it.

Not formalized are the lemmas and propositions of Section 4 in their printed form (the formal proof has its own
versions), the questions of Section 8 apart from the results on Questions 8.1 and 8.5 above, and the remarks and
discussions listed in `FORMALIZATION.md`, §4. All theorems use only the standard axioms `propext`, `Classical.choice`
and `Quot.sound`; there is no `sorry` and no `native_decide`. The inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/FinInv/Spec.lean`, `SpecMore.lean`, `SpecChain.lean`, `SpecEx.lean`, `SpecSeveral.lean`, `SpecSeveralB.lean`,
  `SpecSeveralC.lean`, `SpecThmB.lean`, `SpecThmBSuff.lean`, `SpecBase1.lean`, `SpecConseq.lean`, `SpecExRepl.lean`,
  `SpecXi.lean`, `SpecGapSpec.lean`, `SpecFunSev.lean`, `SpecNonQnIff.lean`, `SpecQ81.lean`: definitions and the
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
- `lean/FinInv/Base0A.lean`–`Base0J.lean`, `Base0Main.lean`: Theorem 4.1 (polynomials that are small on `Σ` and at `T'`:
  A; nilpotent operators close to normal ones: B, C; the step that adds the diagonal part: D; the joining lemma and one
  step of the recursion: E; the limit operator: F; its subspaces: G; pairs of vectors: H; the lattice, general position
  and the spectrum: I; the lattice of `T' ⊕ T`: J; normal position and the theorem: `Base0Main`). They use the modules
  `lean/ISP/Base41*.lean`. `lean/FinInv/Base0Use.lean`: the consequences for Theorem A, Corollary 1.2 and the example of
  chains. `lean/FinInv/Base0.lean`: Theorem 4.1 for `ℋ' = 0` and `Σ = {0}` gives the statement `stmt_genpos_exists` of
  the Lean record cited above.
- `lean/FinInv/Wire.lean`: the first sentence and the necessity in Corollary 1.2, and the example of chains for
  operators relative to the sufficiency in Theorem A, assembled from the results above.
- `lean/FinInv/Sev*.lean`, `lean/FinInv/OpA.lean`, `lean/FinInv/OpC.lean`: Theorem 6.1 for the functor of gap data (per
  eigenvalue through Theorem 9.8 of the Lean record cited above; the intersection space; the lattice isomorphism; the
  covers; the spectrum), assembled in `SevMain.lean`; the module isomorphisms of part (b) for all pairs and Theorem 5.3
  for a single-label gap datum in `SevK0.lean`, `SevK.lean`, `SevL.lean`, `SevBImp.lean`, `SevMainB.lean`; part (c) in
  `SevCImp.lean`, `SevMainC.lean`.
- `lean/FinInv/FunLatA.lean`: `L(F)` is a lattice; `lean/FinInv/GapFun.lean`: (3.3); `lean/FinInv/FunSevA.lean`,
  `FunSevB.lean`, `FunSevC.lean`, `FunSevMain.lean`: Theorem 6.1 for every functor (the lattice of `T|_𝓡` from the maps
  `𝒴_m → F(m)`; the primary parts of `F` and the spaces `𝓡_μ`; the maps for their intersection; the theorem);
  `lean/FinInv/GapQuot.lean`: the compression to a gap and the operator on the quotient.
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
- `lean/FinInv/ThmBTransfer.lean`, `ThmBGen.lean`: the sufficiency in Theorem B in general, and Theorem B as an
  equivalence; `lean/FinInv/ThmBSpace.lean`: the three statements after it.
- `lean/FinInv/Conseq.lean`: the sentences after Theorem A, the consequence in Remark 2.3, and the case of Question 8.5;
  `lean/FinInv/ExRepl.lean`: Example 3.2 and the last sentence of Example 3.3; `lean/FinInv/Xi.lean`: the sets `Ξ` after
  Corollary 1.2; `lean/FinInv/NonQnIff.lean`: the converse of Proposition 8.5(i) of "Attainable lattices after a
  counterexample to the invariant subspace problem"; `lean/FinInv/GapSpec.lean`, `GapSpecB.lean`: Remark 6.2 and the
  remark in Question 8.1.
- `lean/FinInv/Q81Small.lean`, `Q81Join.lean`, `Q81Nil.lean`, `Q81Append.lean`, `Q81Graph.lean`, `Q81Step.lean`,
  `Q81Tower.lean`, `Q81Gap.lean`, `Q81Main.lean`: the partial answer to Question 8.1 (small polynomials; the joining
  lemma; nilpotent operators close to diagonal ones for several sets; the step that adds the diagonal part; the step for
  one relation; one step of the recursion; the limit operator and its lattice; the spectra of the gaps; the theorems).
  They use the modules `Base0*.lean`, `GapSpec.lean` and `lean/ISP/Base41*.lean`.
- `lean/ISP/`: the 185 modules of the Lean record cited above on which these files depend (definitions of `Lat T`,
  covers, general position, and the theorems used in the proofs).
- `lean/FinInv.lean`: the root module, importing all of the above.
- `lean/audit/AxiomsFinInv.lean`: axioms of 76 theorems, and checks that 71 of them prove their statements.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsFinInv.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 313 modules of `lean/FinInv/` and `lean/ISP/` and the root
  `lean/FinInv.lean`) was compiled from source with `lean` in dependency order (same toolchain, options and pinned
  Mathlib), and `audit/AxiomsFinInv.lean` was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
