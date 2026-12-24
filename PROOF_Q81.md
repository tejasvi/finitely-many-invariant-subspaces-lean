# Chains with prescribed spectra of the gaps

This note is a readable companion to the formal proofs of `FinInv.Q81.chain_spectra`, `FinInv.Q81.chain_spectra_peak` and
`FinInv.Q81.real_spectra`. They give a partial answer to Question 8.1 of T. S. Tomar, *Operators with finitely many invariant
subspaces* (Zenodo 10.5281/zenodo.25516295, version 1). The result is not in version 1 of the paper.

The proof is a variant of the formal proof of Theorem 4.1 of the paper. That proof is described in the note `PROOF_THM41.md`, and only
the changes are explained here. The construction follows Section 4 of the paper, with the credits given there: it goes back to Liu and Guo,
whose work develops the construction of Claude (Anthropic), Hexagon 2612.00240. The sources of the small polynomials, of the nilpotent operators
close to normal ones and of the argument with pairs of vectors are named at the beginning of `PROOF_THM41.md`. Anthropic has published a Lean 4 development of its theorem
(github.com/anthropics/formal-math, folder `isp-hilbert-spaces`); it is related work, and no text or code of it was copied. For `n = 1` the
theorem below gives only the known statement that nonempty compact connected sets are spectra of operators without nontrivial closed invariant
subspaces (a suitable point `a` always exists); see the credits in the README.

## 1. The theorem

A *gap* of `Lat T` is a space `N' ⊖ N` with `N ⊂ N'` adjacent in `Lat T`; its *spectrum* is the spectrum of the compression of `T` to it.
Let `Σ ⊂ ℂ` and `a ∈ ℂ`. The condition `SmallPoly Σ a` says:

> For every polynomial `p` with `p(a) = 0`, every `m` and every `ε > 0` there is a polynomial `q` such that `(z − a)^m` divides
> `q − p` and `|q| ≤ ε` on `Σ`.

**Theorem.** Let `K_1, …, K_n`, `n ≥ 1`, be compact connected sets with a common point `a`, let `Σ = K_1 ∪ ⋯ ∪ K_n`, and suppose that
`SmallPoly Σ a` holds. Then there is a bounded operator `T` on `ℓ²` with `Lat T = {H_0 ⊂ H_1 ⊂ ⋯ ⊂ H_n}`, `H_0 = 0`, `H_n = ℓ²`, such that all
gaps are infinite-dimensional and the gap `H_i ⊖ H_{i−1}` has the spectrum `K_i` for `i = 1, …, n`.

**When the condition holds.** Suppose that `Σ` is compact and that some polynomial `h` has `h(a) = 1` and `|h| < 1` at all other points of `Σ`.
For `p` with `p(a) = 0` let `q = p (1 − (1 − h^j)^m)`. As `z − a` divides `1 − h^j`, `(z − a)^m` divides `q − p`. Near `a` the factor of `p` has
modulus at most `1 + 2^m` and `p` is small; on the rest of `Σ` we have `|h| ≤ ϑ < 1`, and the factor is at most `(1 + ϑ^j)^m − 1`, which is small for
large `j`. So `SmallPoly Σ a` holds. There is such an `h` in two cases:

- a closed disc with centre `z_0 ≠ a` contains `Σ` and has `a` on its boundary: `h = 1 − (z − a)/(2(z_0 − a))`;
- `Σ` is a bounded subset of `ℝ` and `a ∈ ℝ`: `h = 1 − c(z − a)²` with a small `c > 0`.

**Corollary (real spectra).** Let `K_1, K_2 ⊂ ℝ` be nonempty, compact and connected. There is a bounded operator on `ℓ²` whose lattice is a
chain with three elements, with two infinite-dimensional gaps that have the spectra `K_1` and `K_2`, if and only if `K_1` and `K_2` intersect.

The condition is necessary for all operators with such a lattice, also if the spectra are not real (`FinInv.gapspec_three`): if the spectra
of the two gaps were disjoint, the range and the kernel of a Riesz projection would be two closed invariant subspaces, neither of which contains
the other.

**What is not answered.** Question 8.1 is not answered in general, also not for chains. Common points at which `SmallPoly` fails are not covered,
for example if `K_1` is a closed disc of positive radius and `K_2` consists of its centre (there `SmallPoly` fails by Cauchy's estimates; this is not
formalized). For `n ≥ 3` a point common to all `K_i` is assumed.
Chains that also have one-dimensional gaps, and lattices that are not chains, are not treated.

## 2. The changes in the construction

After an affine change of the variable `a = 0` and `Σ ⊂ {|z| ≤ 1/8}`. The notation is that of `PROOF_THM41.md` for the chain
`0 < 1 < ⋯ < n` in place of `M`; so `I = {1, …, n}`. There is no `T'`. As an index of
`E`, `S`, `S̃`, `λ`, `ζ` and in "odd `n`" the letter `n` is the number of a level, as in that note; otherwise it is the number of the sets `K_i`. For a set `P ⊆ I` let `E[P]` be the sum of the blocks `A_j`, `j ∈ P`, of a level `E`.

**(a) Small polynomials.** In Lemma 1 of that note Lemma P is replaced by the following statement. *For given `m`, `c` and `ε > 0` there is `C` such
that for every `p` with `p(0) = 0`, degree less than `m` and coefficients of modulus at most `c` there is `q ≡ p` modulo `z^m` with `|q|₁ ≤ C` and
`|q| ≤ ε` on `Σ`.* To see this, apply `SmallPoly Σ 0` to the finitely many polynomials `z, z², …, z^{m−1}` and take linear combinations.
In part (v) of the proof of Lemma 1 the statement is used with `m = dD`. The polynomials `q_0` are first cut off at the degree `dD`; as `W^{dD} = 0`,
this does not change `q_0(W)`, and the passage from `p` to `q` does not change it either. As `dD ≥ B`, `z^B` still divides `q`.

**(b) One nilpotent operator for each `K_j`.** *Let `ζ_j ∈ K_j` and `ε > 0`. There are `n'`, cyclic nilpotent operators `V_j` on `ℂ^{n'}` and operators
`N_j`, `j ∈ I`, that are diagonal in one and the same orthonormal basis `f_1, f_2, …`, such that `N_j` has its eigenvalues in `K_j`,
`N_j f_1 = ζ_j f_1` and `‖V_j − N_j‖ < ε`.* In the proof of Lemma N the operators `V` and `Q` do not depend on the set; one takes them for the
smallest of the finitely many `η` and puts `V_j = p_j(V)` with the polynomial `p_j` that belongs to `K_j` and `ζ_j`.

**(c) The step.** It treats one relation `i ≤ i + 1`, that is, `b = c = i + 1` in Lemma 3, and one point `ζ_j` of every `K_j`. (For `n = 1` there is
no such relation, and the trivial one, `i = b = c = 1`, is used; then every set `P` below is closed.) In the second part of its
proof the copy `Z_j` of `ℂ^{n'}` gets the operators `V_j` and `N_j`. So the space `R` has an orthonormal basis of eigenvectors of `N` of two kinds. The
vectors from `Z_j` have the *colour* `j`: their eigenvalues are in `K_j`, they lie in the new block `A'_j`, and they are orthogonal to all other
new blocks. One vector of the colour `j` has the eigenvalue `ζ_j`. The other vectors have no colour and the eigenvalue `0`.

A set `P ⊆ I` is called *closed* for this step if it contains `i` whenever it contains `i + 1`. For closed `P`

    E[P]^D ⊆ E'[P] ,   and the orthogonal projection of E' onto E^D maps E'[P] into E[P]^D .                 (2.1)

The first part is clear. For the second one, the only generators of the new blocks that have a component in `E^D` without being in `E^D` are the
vectors `X_{i+1}(f) = (f)_{i+1} + Φf`, and `Φf ∈ A_i^D`. If `i + 1 ∈ P`, then `i ∈ P`. In Lemma 3 there is an error `β` at this place (property (G3)),
which comes from relations with `b ≠ c`; here (2.1) is exact.

**(d) The recursion.** Every relation `i ≤ i + 1` is treated infinitely often, and the points `ζ_{n,j} ∈ K_j` are chosen such that for each `j` every
point of `K_j` is a limit of points `ζ_{n,j}` along a subsequence of the odd `n`. The numbers `λ_n` and the limit `T` are those of `PROOF_THM41.md`; so
`‖T − S̃_n‖ ≤ λ_n`. For `0 ≤ c ≤ n` let `H_c` be the closure of the union of the spaces `E_n[{1, …, c}]`. The sets `{1, …, c}` are closed for all steps.
By (2.1) *a vector of `E_n` that is orthogonal to `E_n[{1, …, c}]` is orthogonal to `H_c`.*                                    (2.2)

It follows as in `PROOF_THM41.md` that the `H_c` are invariant, that `H_0 = 0 ⊂ H_1 ⊂ ⋯ ⊂ H_n = ℓ²`, and that all gaps are infinite-dimensional.

## 3. The lattice

**Orthogonality.** *If `w` is orthogonal to the blocks with the number `b` of all levels, then it is orthogonal to `H_b`.* By (G2) every vector of a
block with the number `i` is approximated by vectors of blocks with the number `i + 1`, because the relation `i ≤ i + 1` is treated infinitely often. So
`w` is orthogonal to the blocks `b − 1, b − 2, …, 1`, too.

**Pairs of vectors.** *Let `⟨q(T)v, w⟩ = 0` for all polynomials `q`. Then there is `c` with `v ∈ H_c` and `w ⊥ H_c`.* The argument for Proposition 4 of
`PROOF_THM41.md` gives a set `F ⊆ I` such that `v` is in the closed span of the blocks with a number `≤ j` for some `j ∈ F`, and `w` is orthogonal
to the blocks with the numbers `j ∈ F`. Let `c` be the greatest element of `F`, or `c = 0` if `F` is empty. Then `v ∈ H_c`, and `w ⊥ H_c` by what was
shown before.

**Conclusion.** Let `𝒩` be a closed invariant subspace. For all `v ∈ 𝒩` and `w ⊥ 𝒩` there is `c` as above. A complex vector space is not the union of
finitely many proper subspaces; using this first for `w` and then for `v`, one finds one `c` for all pairs. So `𝒩 ⊆ H_c` and `𝒩^⊥ ⊆ H_c^⊥`, that is,
`𝒩 = H_c`.

## 4. The spectra of the gaps

Fix `i`, and let `X = H_i ⊖ H_{i−1}`.

**`K_i` is contained in the spectrum.** Let `z ∈ K_i`. For infinitely many odd `n` there is a point `ζ = ζ_{n,i}` close to `z` and a unit vector `r` of the
colour `i` with the eigenvalue `ζ`. It lies in the block `i` of `E_{n+1}` and is orthogonal to the others, so `r ∈ X` by (2.2). Moreover
`⟨S̃_n y, r⟩ = ζ⟨y, r⟩` for all `y`. Suppose that the compression of `T − z` to `X` has a right inverse `B`. For `y = Br` we get
`1 = ⟨(T − z)Br, r⟩ = ⟨(T − S̃_n)Br, r⟩ + (ζ − z)⟨Br, r⟩`, and the right side is at most `(λ_n + |ζ − z|)‖B‖ < 1` for suitable `n`, a contradiction.

**There are no other points.** The following criterion is used. *Let `N ⊆ N'` be closed subspaces, let `S` and `A` be bounded operators that leave `N` and
`N'` invariant, and suppose that `(S − z)A − 1` and `A(S − z) − 1` map `N'` into `N` and that `‖A‖‖T − S‖ < 1`. Then `z` is not in the spectrum of the
compression of `T` to `N' ⊖ N`.* Indeed, by the first condition the compression of `A` is an inverse of the compression of `S − z`, and the claim follows
with a Neumann series.

Let `z ∉ K_i`. Then `z ≠ 0`, since `0 ∈ K_i`. Let `S = S̃_n`, and define `A` as a limit in the same way as `S̃_n`: on `E_n` it is `(S_n − z)^{−1}`; at every
later step it is continued by the copies of what has been defined, and on the new basis vectors by the factor

- `(ν − z)^{−1}` for a vector of the colour `i` with the eigenvalue `ν ∈ K_i`,
- `(0 − z)^{−1}` for a vector without colour,
- `0` for a vector of a colour `j ≠ i`; here `ν − z` can be `0`, because `z` may lie in `K_j`.

`A` leaves `H_i` and `H_{i−1}` invariant: `(S_n − z)^{−1}` is a polynomial in `S_n` and maps every block into itself; (2.1) holds; a vector with a colour lies in
the space or is orthogonal to it; and `A` is constant on the vectors without colour that are added in one step. The
operators `(S − z)A − 1` and `A(S − z) − 1` are `0` except on the vectors of colours `j ≠ i` and on their copies at later levels, where they are
`−1`. Every element of `H_i` is orthogonal to the vectors of the colours `j > i` and to their copies, and the vectors of the colours `j < i` and
their copies lie in `H_{i−1}`. So the two operators map `H_i` into `H_{i−1}`. Finally `‖A‖` is at most the maximum of
`‖(S_n − z)^{−1}‖` and `sup {|ν − z|^{−1} : ν ∈ K_i}`, where `0 ∈ K_i` takes care of the vectors without colour. By the choice of the numbers `λ_n` the product
`‖A‖λ_n` is less than `1` for large `n`, as in the computation of the spectrum in `PROOF_THM41.md`. The criterion with `N = H_{i−1}`, `N' = H_i` gives the claim.

## 5. Where to find it in the Lean files

All files are in `lean/FinInv/`, and the namespace is `FinInv.Q81`. In Lean the blocks have the numbers `0, …, n − 1` (`Fin n`), the set `K_{i+1}` of this note is
`K i`, and `HL c` is the space `H_c`, the closure of the union, over all levels, of the sums of the blocks with a number `< c`. The files with names `Base0*` and `ISP/Base41*` are those of Theorem 4.1.

| This note | Lean |
|---|---|
| the statements | `SmallPoly`, `PeakPoly`, `ChainWithSpectra`, `stmt_chain_spectra`, `stmt_small_of_peak`, `stmt_chain_spectra_peak`, `stmt_peak_of_disc`, `stmt_real_spectra` (`SpecQ81.lean`) |
| when the condition holds | `small_of_peak`, `peak_of_disc`, `peak_of_real` (`Q81Small.lean`) |
| (a) | `uniform_small` (`Q81Small.lean`); Lemma 1 with it: `joining_small` (`Q81Join.lean`) |
| (b) | `exists_nil_family` (`Q81Nil.lean`) |
| (c) | relation: `graph_exact` (`Q81Graph.lean`); the vectors with a colour: `append_colour` (`Q81Append.lean`); the whole step: `Coloured`, `exists_next_colour` (`Q81Step.lean`) |
| (2.1) | fields `up` and `down` of `Coloured` (`Q81Step.lean`) |
| (d) | `CTower`, `exists_ctower` (`Q81Tower.lean`); the relations: `exists_rel_chain` (`Q81Main.lean`); the points: `exists_points` (`Base0I.lean`) |
| the condition `K_1 ∩ K_2 ≠ ∅` is necessary | `FinInv.gapspec_three` (`GapSpec.lean`) |
| (2.2) and the spaces `H_c` | `orth_HH_of`, `HL`, `HL_zero`, `HL_last`, `strictMono_HL`, `not_finiteDimensional_HL` (`Q81Tower.lean`) |
| Section 3 | `orth_le`, `exists_pair_chain`, `lat_chain` (`Q81Tower.lean`), with `no_pair` and `exists_index` from the proof of Theorem 4.1 |
| Section 4, `K_i` is contained in the spectrum | `subset_gap` (`Q81Gap.lean`) |
| Section 4, the criterion | `notMem_gapSpec_of` (`Q81Gap.lean`) |
| Section 4, no other points | `ent`, `gap_subset` (`Q81Gap.lean`); both parts: `gap_eq` |
| the theorem for `a = 0` | `chain_normalized` (`Q81Main.lean`) |
| the affine change of the variable | `mem_gapSpec_affine`, `smallPoly_image` (`Q81Main.lean`) |
| the theorems | `chain_spectra`, `chain_spectra_peak`, `real_spectra` (`Q81Main.lean`) |
