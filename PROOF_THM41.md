# A simplified proof of Theorem 4.1

This note is a readable companion to the formal proof of `FinInv.thm_base` (files `FinInv/Base0A.lean` to
`FinInv/Base0J.lean` and `FinInv/Base0Main.lean`). It is **not** the proof printed in the paper: Theorem 4.1 is proved in
Section 4 of T. S. Tomar, *Operators with finitely many invariant subspaces* (Zenodo 10.5281/zenodo.25516295). The
simplified version was prepared for the formalization and has not been published separately. For the case `Σ = {0}`,
`ℋ' = 0` it is also written out in the note `PROOF_GENPOS.md` of the Lean record of the paper "Attainable lattices after a
counterexample to the invariant subspace problem"; the present note does not use that one.

The construction follows Liu and Guo, *Finite lattices of invariant subspaces of a single quasinilpotent operator*
(manuscript of 17 December 2026, github.com/liushanshan999/invariant-subspace-lattices), whose work develops the
construction of Claude (Anthropic), *A counterexample to the invariant subspace problem on ℓ²* (Hexagon 2612.00240v1,
2 December 2026). As stated in the paper, the polynomials that are small on `Σ` (Lemma P) and the nilpotent operators close
to normal ones (Lemma N) correspond to Lemmas 4.1 and 3.3 of the draft *Spectra of transitive contractions and Halmos's
third problem* (10 December 2026, without the name of an author,
github.com/nkya12585-ux/spectra-of-transitive-contractions). Lemma N is a finite-dimensional version of a theorem of
Herrero (*Normal limits of nilpotent operators*, Indiana Univ. Math. J. 23 (1974), 1097–1108), and Lemma H uses Hilbert's
inequality. The argument with pairs of vectors in Section 8 is used in a similar form by Yuan and Ren (Hexagon 2612.04896v1,
20 December 2026, Lemma 5.9 and the remark after it).

**Theorem.** Let `M` be a finite lattice with `⊥ ≠ ⊤` and let `Σ ⊂ ℂ` be nonempty, compact and connected. Let `T'` be a
bounded operator on a Hilbert space `ℋ'` with `σ(T') ∩ Σ = ∅`, and suppose that there are `z₀ ∈ ℂ` and `a ∈ Σ` with
`|a − z₀| = max{|z − z₀| : z ∈ Σ ∪ σ(T')} > 0`. There are an operator `T` on `H = ℓ²` and closed subspaces `H_e`, `e ∈ M`, with

1. the closed invariant subspaces of `T` are exactly the `H_e`, and `e ≤ f` if and only if `H_e ⊆ H_f`;
2. `H_e ⊖ H_f` is infinite-dimensional if `f < e` (it suffices to know this for covers, since every interval contains one);
3. `σ(T) = Σ`, and `H_c ⊄ (T − λ)H + H_d` if `c ≰ d` and `λ ∈ Σ` (general position);
4. the closed invariant subspaces of `T' ⊕ T` are exactly the spaces `N' ⊕ H_e` with `N' ∈ Lat T'` and `e ∈ M`.

`ℋ' = 0` is allowed; then `σ(T') = ∅`, and suitable `z₀` and `a` exist for every `Σ`.

**Differences from the printed proof.** The step that produces the relations `H_{b ∨ c} = cl(H_b + H_c)` treats one relation
`i ≤ b ∨ c` at a time; in the paper all triples are treated at once. In each such step one point of `Σ` is treated, too. An
explicit polynomial replaces the entire function in Lemma 4.2 of the paper, and the matrix with the entries `1/(j − k)`
replaces the Toeplitz matrices in the proof of Lemma 4.3. Other invariant subspaces are excluded by a statement on pairs of
vectors. The inverse of a nilpotent operator plus a scalar is a finite sum, so the spectrum is computed without
compactness arguments.

## 0. Notation and normal position

**Normal position.** Replace `Σ`, `T'`, `z₀` by `α(Σ − a)`, `α(T' − a)`, `α(z₀ − a)` with a small `α > 0`. If `T` has the required
properties for the new data, then `α^{−1}T + a` has them for the old ones. So we assume from now on that

    0 ∈ Σ ⊆ {|z| ≤ 1/8},   z₀ ≠ 0,   |z − z₀| ≤ |z₀| for z ∈ Σ ∪ σ(T'),   0 ∉ σ(T').                       (0.1)

**Polynomials.** `I = M ∖ {⊥}` and `B = 2|I|`. We fix `B` distinct numbers `u_h ∈ (0,1]`, indexed by `h = (i,σ)`, `i ∈ I`,
`σ ∈ {−,+}`. For a polynomial `q = Σ c_j z^j` let `|q|₁ = Σ j|c_j|`. By telescoping powers,

    ‖q(X) − q(Y)‖ ≤ |q|₁ ‖X − Y‖   if ‖X‖, ‖Y‖ ≤ 1.                                                     (0.2)

`z^B ℂ[z]` is the set of the polynomials divisible by `z^B`. Sums written with `⊕` are orthogonal; a direct sum of subspaces that
need not be orthogonal is written with `∔`.

**Levels.** A *level* is a finite-dimensional Hilbert space `E` with a basis `e_{i,l}`, `i ∈ I`, `0 ≤ l < d`, `d ≥ 1`, not
orthogonal in general, such that the operator `S` with `S e_{i,l} = e_{i,l+1}` (where `e_{i,d} = 0`) has `‖S‖ < 1`. The
*block* `A_i` is the span of the `e_{i,l}`, `l < d`, and `π_i` is the projection onto `A_i` along the other blocks. For `a ∈ M` let `E[a] = ∔_{i ≤ a} A_i`; so `E[⊥] = 0` and `E[⊤] = E`. Let `𝒲(E)` be the set of all operators

    U = Σ_i Σ_{B ≤ l < d} t_{i,l} S^l π_i   with ‖U‖ ≤ 1.

The coefficients are bounded for `U ∈ 𝒲(E)`, since `t_{i,l}` is the coordinate of `U e_{i,0}` at `e_{i,l}`. If `q ∈ z^B ℂ[z]` and
`‖q(S)‖ ≤ 1`, then `q(S) ∈ 𝒲(E)`.

**Many copies.** For `D ≥ 2` and a finite-dimensional Hilbert space `R` let `E' = E^D ⊕ R` (orthogonal sums), with elements
`x = (x_0, …, x_{D−1}; x_R)`, and let

    J x = 2^{−1/2}(x, 0, …, 0, x; 0),      L₋ x = √2 x_0,      L₊ x = √2 x_{D−1},
    Γ(G) = G ⊕ … ⊕ G ⊕ 0_R,               Δ(U,V) = diag(U, 0, …, 0, V) ⊕ 0_R.

`J` is an isometry, `L_± J = 1`, `‖L₋x‖² + ‖L₊x‖² ≤ 2‖x‖²`,

    ⟨Δ(U,V)x, y⟩ = ½(⟨U L₋x, L₋y⟩ + ⟨V L₊x, L₊y⟩),                                                     (0.3)

`Γ` is linear and multiplicative, `‖Γ(G)‖ = ‖G‖`, `Γ(G)* = Γ(G*)` and `Γ(G)J = JG`. A *Σ-diagonal operator* on `R` is an operator `N`
that is diagonal in some orthonormal basis of `R` with eigenvalues in `Σ`; we extend it by `0` to `E'`. So `‖N‖ ≤ 1/8`, and
`q(Γ(G) + N) = Γ(q(G)) + q(N)` if `q(0) = 0`, where `q(N)` is formed on `R` and extended by `0`.

## 1. Two preparations

**Lemma P.** Let `𝒫` be a set of polynomials `p` with `p(0) = 0`, degree at most `k` and coefficients of modulus at most `c`. Let
`n ≥ 1` and `ε > 0`. There are a number `C` and **one** polynomial `h` with `h ≡ 1` modulo `z^n` such that `|ph|₁ ≤ C`, `|ph| ≤ ε` on `Σ`
and `‖(ph)(T')‖ ≤ ε` for all `p ∈ 𝒫`.

*Proof.* Let `g(z) = 1 − z/(2z₀)` and `h = 1 − (1 − g^j)^n`. Since `g(0) = 1`, `z` divides `1 − g^j`, and `h ≡ 1` modulo `z^n`. For
`w = 1 − z/z₀` and `|w| ≤ 1` we have `|z/z₀|² = |1 − w|² ≤ 2 − 2 Re w` and `|g|² = |1 + w|²/4 ≤ (1 + Re w)/2`. So by (0.1)

    |g(z)|² ≤ 1 − |z|²/(4|z₀|²)   for z ∈ Σ ∪ σ(T').

On `Σ`: `|h| ≤ 1 + 2^n`, and for `0 < r ≤ |z₀|` and `z ∈ Σ`, `|z| ≥ r`, `|h(z)| ≤ (1 + ϑ^j)^n − 1` with `ϑ = (1 − r²/(4|z₀|²))^{1/2} < 1`. For
`|z| ≤ 1` and `p ∈ 𝒫`, `|p(z)| ≤ kc|z|`. Choose `r` with `(1 + 2^n)kcr ≤ ε`; then `|ph| ≤ ε` on `Σ` for all large `j`. At `T'`: as
`0 ∉ σ(T')`, `|g| < 1` on the compact set `σ(T')`, so the spectral radius of `g(T')` is less than `1`, `g(T')^j → 0` and
`‖h(T')‖ ≤ (1 + ‖g(T')^j‖)^n − 1 → 0`, while the norms `‖p(T')‖`, `p ∈ 𝒫`, are bounded. So one large `j` serves for both, and `C`
exists because `h` is now fixed. ∎

**Lemma H.** For every `η > 0` there are `n`, a cyclic nilpotent operator `V` and a self-adjoint operator `Q` on `ℂ^n` with
`‖Q‖ = ½ ∈ σ(Q)` and `‖V − Q‖ ≤ η`. (Cyclic nilpotent: `V^n = 0`, `V^{n−1} ≠ 0`.)

*Proof.* Let `V_n` be the matrix with the entries `1/(j − k)` for `j > k` and `0` otherwise, `Q_n = ½(V_n + V_n*)`, and
`L_n = V_n − V_n* = (1/(j − k))_{j ≠ k}`. For an integer `s ≠ 0`, `1/s = (1/2π)∫_0^{2π} i(t − π)e^{ist} dt`, and the integral is `0` for
`s = 0`. So `⟨L_n x, y⟩ = (1/2π)∫ i(t − π) (Σ_j ȳ_j e^{ijt})(Σ_k x_k e^{−ikt}) dt`, and `‖L_n‖ ≤ π` by the Cauchy–Schwarz inequality
(Hilbert's inequality). With the vector whose components are all `1` we get
`‖Q_n‖ ≥ (1/n) Σ_{s=1}^{n−1} (n − s)/s ≥ Σ_{s<n} 1/s − 1 → ∞`. Let `V = ±V_n/(2‖Q_n‖)` and `Q = ±Q_n/(2‖Q_n‖)` with the sign for which
`½ ∈ σ(Q)`. Then `‖V − Q‖ = ‖L_n‖/(4‖Q_n‖) → 0`. `V` is strictly triangular with nonzero entries next to the diagonal. ∎

**Lemma N.** Let `ζ ∈ Σ` and `ε > 0`. There are `n`, a cyclic nilpotent operator `V₀` on `ℂ^n` and an operator `N₀` that is diagonal
in an orthonormal basis `f_1, …, f_n` with eigenvalues in `Σ`, such that `N₀f_1 = ζf_1` and `‖V₀ − N₀‖ < ε`.

*Proof.* Let `ε' = ε/8`. The union of the open discs of radius `ε'` about the points of `Σ` is open and connected, so it contains
a path from `0` to `ζ`. So there is a continuous `γ : [−½,½] → ℂ` with `γ = 0` on `[−½,0]`, `γ(½) = ζ` and values at distance less than
`ε'` from `Σ`. By the theorem of Weierstrass there is a polynomial `p` with `p(0) = 0`, `p'(0) ≠ 0` and `|p − γ| ≤ ε'` on
`[−½,½]`. Take `V` and `Q` from Lemma H with `|p|₁η ≤ ε/2` and `η ≤ ½`; by (0.2) `‖p(V) − p(Q)‖ ≤ ε/2`. The operator `V₀ = p(V)` is
nilpotent, and cyclic, because `p(V)^{n−1} = p'(0)^{n−1}V^{n−1} ≠ 0`. Let `f_1, …, f_n` be an orthonormal basis of eigenvectors of `Q`
with eigenvalues `k_1 = ½, k_2, …, k_n`, and let `N₀f_i = ν_i f_i` with `ν_1 = ζ` and `ν_i ∈ Σ`, `|ν_i − γ(k_i)| < ε'`. Then
`‖p(Q) − N₀‖ ≤ 2ε'`. ∎

## 2. Joining the copies

**Lemma 1.** Let `E` be a level and `0 < δ, ε < 1`. There are `D ≥ 2`, a level on `E^D` with the blocks `A_i^D` and an operator `W`,
and numbers `0 < θ < δ`, `C ≥ 1` such that:

* (a) if `ξ ∈ A_i^D`, `ξ_0 ≠ 0` and `g ∈ A_i`, then `q(W)ξ = (0, …, 0, g)` for some `q ∈ z^B ℂ[z]`;
* (b) if `S'` is the operator of a level on `E' = E^D ⊕ R`, with any blocks, `N` is a Σ-diagonal operator on `R` and
  `‖S' − W ⊕ N‖ < θ`, then `‖S' − (Γ(S) + N)‖ < δ`, and for all `U, V ∈ 𝒲(E)` there is `q ∈ z^B ℂ[z]` with `|q|₁ ≤ C`, `|q| ≤ ε` on `Σ`,
  `‖q(T')‖ ≤ ε`, `q(S') ∈ 𝒲(E')` and `‖q(S') − Δ(U,V)‖ < δ`.

*Proof.* Let `κ ≥ 1` with `‖Σ_i α_i S π_i‖ ≤ κ max|α_i|` for all numbers `α_i`. Let
`L_h(w) = (w/u_h) Π_{g ≠ h} (w − u_g)/(u_h − u_g) = Σ_{r=1}^B α_{h,r} w^r`; so `L_h(u_g)` is `1` for `g = h` and `0` otherwise, and
`L_h(0) = 0`.

(i) *Numbers.* Let `0 < τ < 1`. For all large `D` there are numbers `a_j^{(i)}`, `0 ≤ j < D`, `i ∈ I`, with
`a_0^{(i)} = u_{(i,−)}`, `a_{D−1}^{(i)} = u_{(i,+)}`, `|a_j^{(i)}| ≤ τ` for the other `j`, and `Π_j (1 − a_j^{(i)} z) ≡ 1` modulo `z^d`.
Indeed, if a product of such factors is `1 + c z^k + O(z^{k+1})`, multiply it by `(1 − (c/m) z^k)^m` with `m > |c|/τ^k`; this is a
product of factors `1 − αz` with `α^k = c/m`, so `|α| < τ`. Do this for `k = 1, …, d−1`, and fill up with zeros. We take one `D` for
all `i`, with `dD ≥ 2d² + B`.

(ii) *Operators.* On `E^D` let `X = S ⊕ … ⊕ S`, `(Yξ)_j = Σ_i a_j^{(i)} S π_i ξ_j + τ ξ_{j−1}` with `ξ_{−1} = 0`, and let `Z` be the
diagonal operator with the entries `Σ_i a_j^{(i)} S π_i` for `j = 0` and `j = D−1` and `0` for the other `j`. `X` and `Y` commute and
leave every `A_i^D` invariant, and `‖Y − Z‖ ≤ (κ+1)τ`, `‖Z‖ ≤ κ`, `‖Y‖ ≤ 2κ + 1`; these bounds do not depend on `D`. On `A_i^D` the
operator `Y − a_j^{(i)}X` maps vectors whose components before `j` vanish to vectors whose components up to `j` vanish. So
`Π_j (Y − a_j^{(i)}X) = 0` there. Expanding the product and using `X^d = 0` and (i) we get `Y^D = 0`.

(iii) *The operator `W`.* Let `b_{r,s} = X^r Y^s (e_{i,0}, 0, …, 0)`, `0 ≤ r < d`, `0 ≤ s < D`. The component of `b_{r,s}` at the place `s`
is `τ^s S^r e_{i,0}`, and the later ones are `0`; so these vectors form a basis of `A_i^D`. For `0 < ς < 1` let `W b_{r,s} = b_{r+1,s}`
for `r < d−1`, `W b_{d−1,s} = ς b_{0,s+1}` for `s < D−1`, and `W b_{d−1,D−1} = 0`. Then `W = X + ςN₁`, where `N₁` does not depend on `ς`,
and `W^d = ςY`, as one checks on the basis. The vectors `ς^s b_{r,s}`, in the order of the number `sd + r`, are the new basis of
`A_i^D`.

(iv) *Polynomials.* For `h = (i,σ)` and `B ≤ l < d` let `Q_{h,l}(z) = Σ_{r=1}^B α_{h,r} ς^{−r} z^{l+(d−1)r}`. Since `W^d = ςY` and
`l ≥ B ≥ r`, `Q_{h,l}(W) = Σ_r α_{h,r} W^{l−r} Y^r`. If `W` and `Y` are replaced by `X` and `Z`, this sum becomes the operator that is
`S^l π_i` on the first copy (`σ = −`) or on the last copy (`σ = +`) and `0` on the other copies: on the block `i'` of the first copy
it is `L_h(u_{(i',−)}) S^l`, on the last copy `L_h(u_{(i',+)}) S^l`, and on the other copies `Z = 0` and `r ≥ 1`. The error of this
replacement is small if first `τ` and then `ς` is small, because the bounds in (ii) do not depend on `D`. For `U, V ∈ 𝒲(E)` with
coefficients `t`, `t'` let `q_0 = Σ_{i,l} (t_{i,l} Q_{(i,−),l} + t'_{i,l} Q_{(i,+),l})`. So we can fix `τ`, `D` and `ς` such that
`‖q_0(W) − diag(U,0,…,0,V)‖ ≤ δ/8` for all `U, V ∈ 𝒲(E)`, `‖W − X‖ ≤ δ/2` and `‖W‖ < 1`.

(v) *Proof of (b).* The polynomials `q_0` have bounded degree and bounded coefficients, and `q_0(0) = 0`. Let `h` be the polynomial
of Lemma P for them, `n = dD` and `min(ε, δ/8)`, and let `C ≥ 1` be the bound for the numbers `|q_0h|₁`. Since `W^{dD} = 0`,
`(q_0h)(W) = q_0(W)`, and `‖(q_0h)(N)‖ ≤ δ/8`, because the eigenvalues of `N` are in `Σ`. So `‖(q_0h)(W ⊕ N) − Δ(U,V)‖ ≤ δ/8`. Let
`θ < δ/2` with `Cθ ≤ δ/8`. By (0.2) `‖(q_0h)(S') − Δ(U,V)‖ ≤ δ/4`, and `q = q_0h/(1 + δ/4)` has the required properties. The first claim
in (b) follows from `‖W − X‖ ≤ δ/2`.

(vi) *Proof of (a).* Let `m = dD` and let `w_0, …, w_{m−1}` be the basis of `A_i^D` with `W w_l = w_{l+1}`. We have `W^{d²} = ς^d Y^d`,
`(Y^d ξ)_0 = (u_{(i,−)} S)^d ξ_0 = 0` and `Y^d(0, …, 0, g) = (0, …, 0, (u_{(i,+)} S)^d g) = 0`. So all vectors in the span of the `w_l` with
`l ≥ d²` have the first component `0`, and `(0, …, 0, g)` lies in the kernel of `W^{d²}`, the span of the `w_l` with `l ≥ m − d²`. As
`ξ_0 ≠ 0`, `ξ = p(W)w_j` with `j < d²` and `p(0) ≠ 0`. The operator `p(W)` is invertible on `A_i^D` and its inverse is a polynomial in
`W`. So every `w_l` with `l ≥ j + B` is of the form `q(W)ξ`, `q ∈ z^B ℂ[z]`, and `j + B ≤ d² − 1 + B ≤ m − d²`. ∎

## 3. The test step

In a test step `R = 0`, `E' = E^D`, `S' = W` and the new blocks are `A'_i = A_i^D`. Then `J A_i ⊆ A'_i`, and `J` maps vectors orthogonal
to `E[a]` to vectors orthogonal to `E'[a]`. We say that `z, z' ∈ E` are *linked* if there is `i ∈ I` such that `π_i z ≠ 0` and `z'` is not
orthogonal to `A_i`.

**Lemma 2.** Let `η > 0`. There is `ϖ > 0` such that the following holds for all `x, y ∈ E'` with `‖x‖, ‖y‖ ≤ 1/η`. If all pairs
`z, z' ∈ E` with `‖L₋x − z‖ < η` and `‖L₊y − z'‖ < η` are linked, then `Re⟨Ux, y⟩ ≥ ϖ` for some `U ∈ 𝒲(E')`.

*Proof.* The set of the pairs `(x,y)` in the lemma is bounded and closed, hence compact. For such a pair `L₋x` and `L₊y` are linked:
there are `i` with `π_i x_0 ≠ 0` and `g ∈ A_i` with `⟨g, y_{D−1}⟩ ≠ 0`. By Lemma 1(a) there is `q ∈ z^B ℂ[z]` such that `q(W)` maps the
component of `x` in `A_i^D` to `(0, …, 0, g)`. Let `U_0` be `q(W)` on `A_i^D` and `0` on the other blocks. Then
`⟨U_0 x, y⟩ = ⟨g, y_{D−1}⟩ ≠ 0`, and a multiple `U` of `U_0` is in `𝒲(E')` and has `Re⟨Ux, y⟩ > 0`. For pairs near `(x,y)` the value is
at least half as large. By compactness finitely many operators `U` suffice. ∎

## 4. The step for one relation and one point of `Σ`

**Lemma 3.** Let `E`, `D` and `W` be as in Lemma 1 and `m = dD`. Let `i, b, c ∈ I` with `i ≤ b ∨ c`, let `ζ ∈ Σ` and `θ, ρ, β ∈ (0,1)`.
There are `R`, a Σ-diagonal operator `N` on `R` and a level on `E' = E^D ⊕ R` with an operator `S'` and blocks `A'_j` such that
`‖S' − W ⊕ N‖ < θ` and

* (G1) `A_j^D ⊆ A'_j` for all `j`; so `J A_j ⊆ A'_j`;
* (G2) for `x ∈ A_i^D` there are `y ∈ A'_b` and `y' ∈ A'_c` with `‖x − (y + y')‖ ≤ ρ‖x‖`;
* (G3) for `a ∈ M` and `w ∈ E` orthogonal to `E[a]` there is `w' ∈ E'` orthogonal to `E'[a]` with `‖w' − Jw‖ ≤ β‖w‖`;
* (G4) for every `j ∈ I` there is a unit vector `g_j ∈ A'_j ∩ R` with `N g_j = ζ g_j` that is orthogonal to all `A'_k`, `k ≠ j`.

*Proof.* We may assume that `θ ≤ 1 − max(‖W‖, 1/8)`. Then `‖S'‖ < 1` follows from `‖S' − W ⊕ N‖ < θ`.

*First part: the relation.* Let `w_{j,l}`, `l < m`, be the basis of `A_j^D` with `W w_{j,l} = w_{j,l+1}`. Let `F = ℂ^m` with the
orthonormal basis `ε_l`, let `K ε_l = s ε_{l+1}` and `K ε_{m−1} = 0`, where `s > 0` is small, and let `Φ : F → A_i^D` be the bijection
`Φ ε_l = s' s^{−l} w_{i,l}`. Then `WΦ = ΦK`. We choose first `s`, then `s'` with `‖Φ‖ ≤ β`, and then `η > 0` with `η‖f‖ ≤ ρ‖Φf‖` for all
`f ∈ F`. Let `R_1` be the orthogonal sum of copies `G_j`, `G'_j` of `F`, `j ∈ I`. We write `(f)_j` and `(f)'_j` for the vector `f` in
`G_j` and in `G'_j`, and we put

    X_j(f) = (f)_j   for j ≠ b,        X_b(f) = (f)_b + Φf,
    X'_j(f) = (f)'_j  for j ≠ c,        X'_c(f) = (f)'_c + η^{−1}(f)_b,
    A¹_j = A_j^D + X_j(F) + X'_j(F).

The map `(k, (f_j), (f'_j)) ↦ k + Σ X_j(f_j) + Σ X'_j(f'_j)` is triangular and hence bijective. So `E¹ = E^D ⊕ R_1` is the direct sum
(in general not orthogonal) of the `A¹_j`, and all of them have the dimension `3m`. Let `𝖪` be `W` on `E^D` and `K` on all `G_j` and `G'_j`. Then `𝖪 X_j(f) = X_j(Kf)`
and `𝖪 X'_j(f) = X'_j(Kf)`, so each `A¹_j` consists of three chains: the `w_{j,l}`, the `X_j(K^l ε_0)` and the `X'_j(K^l ε_0)`. Let `L` map
the last vector of each of the first two chains to the first vector of the next one and all other vectors of the chains to `0`,
and let `S¹ = 𝖪 + ε₁L` with `ε₁ > 0`. As `‖S¹ − W ⊕ 0‖ ≤ s + ε₁‖L‖`, we have `‖S¹ − W ⊕ 0‖ < θ/2`, and hence `‖S¹‖ < 1`, if `s` and, at
the end, `ε₁` are small. So `S¹` is the operator of a level with the blocks `A¹_j`.

(G1) is clear for the `A¹_j`. (G2): for `x = Φf` let `y = X_b(f)` and `y' = −ηX'_c(f)`; then `x − (y + y') = η(f)'_c`. (G3): if `b ≤ a` and
`c ≰ a` let `w' = Jw − (Φ*Jw)_b`; otherwise let `w' = Jw`. The space `E¹[a]` is spanned by `E[a]^D` and the `X_j(F)`, `X'_j(F)` with
`j ≤ a`. The only cases in which orthogonality is not obvious are the following. For `X_b(f)`, `b ≤ a`, `c ≰ a`, the inner product
with `w'` is `⟨Φf, Jw⟩ − ⟨f, Φ*Jw⟩ = 0`. For `X_b(f)`, `b ≤ a`, `c ≤ a`, we have `i ≤ b ∨ c ≤ a`, so `Φf ∈ E[a]^D` is orthogonal to `Jw`.
For `X'_c(f)`, `c ≤ a`, the vector `w' = Jw` has no component in `G_b` and `G'_c`.

*Second part: the point `ζ`.* Take `V₀` and `N₀` on `ℂ^n` from Lemma N for `ζ` and `θ/4`. Let `R` be the orthogonal sum of `R_1` and of
copies `Z_j` of `ℂ^n`, `j ∈ I`, let `N` be `0` on `R_1` and `N₀` on every `Z_j`, and let `A'_j = A¹_j ⊕ Z_j`. Let `S'` be `S¹` on `E¹` and `V₀` on
every `Z_j`, but map the last vector of the chain of `A¹_j` to `ε₂` times a cyclic vector of `V₀` in `Z_j` instead of `0`. On `A'_j` this
is one chain. If `ε₂` is small, then `‖S' − W ⊕ N‖ < θ`, and so `S'` is the operator of a level with the blocks `A'_j`.
Since the `Z_j` are orthogonal to `E¹` and to each other, (G1)–(G3) remain true, and `g_j`, the vector `f_1` in `Z_j`, satisfies
(G4). ∎

## 5. The recursion

The *relations* are all triples `(i,b,c) ∈ I³` with `i ≤ b ∨ c`; among them are the triples `(j,i,i)` with `j ≤ i`. Choose for every odd
`n` a relation and a point `ζ_n ∈ Σ` such that every relation occurs infinitely often and every point of `Σ` is a limit of points
`ζ_n` along a subsequence of odd `n`.

Start with `E_0 = ℂ^I`, an orthonormal basis, `d_0 = 1`, `S_0 = 0` and `λ_0 = 1`. If the level `E_n` and `λ_n` are known, apply Lemma 1 with
`δ_n = λ_n/2` and `ε = 1/(n+2)`; let `θ_n` and `C_n` be the numbers `θ` and `C`. If `n` is even, make a test step (`N_n = 0`), and let `ϖ_n` be the number
from Lemma 2 for `η_n = 1/(n+1)`. If `n` is odd, make the step of Lemma 3 for the `n`-th relation and the point `ζ_n` with
`θ = θ_n`, the number from Lemma 1, and with `ρ_n = β_n = 2^{−n−4}`; let `N_n` be its Σ-diagonal operator. Let `λ_{n+1} > 0` with

    λ_{n+1} ≤ λ_n/2,   2d_{n+1}λ_{n+1} ≤ (n+2)^{−d_{n+1}},   C_nλ_{n+1} ≤ 1/(n+2),   λ_{n+1} ≤ ϖ_n/(4(n+1)) for even n.

Then `Σ_{l ≥ n} δ_l ≤ λ_n`, `‖S_{n+1} − (Γ_n(S_n) + N_n)‖ < δ_n`, and `d_{n+1} > d_n`.

## 6. The limit

Since the spaces `E_n` are finite-dimensional, we can choose isometries of `E_0, E_1, …` into `H = ℓ²` one after another such that
they are compatible with the maps `J_n` and the union of the ranges is dense: as `dim E_{n+1} > dim E_n`, the `n`-th basis vector
of `ℓ²` can be put into the range of the isometry of `E_{n+1}`. We regard `E_n` as a subspace of `H`; so
`E_n ⊆ E_{n+1}` by means of `J_n`.

Let `G` be an operator on `E_n`. The operators `Γ_{m−1}⋯Γ_n(G)` on `E_m`, `m ≥ n`, are compatible with these inclusions, and so are
their adjoints. They define an operator `Ĝ` on `H` with `Ĝ|_{E_n} = G` and `‖Ĝ‖ = ‖G‖`. In the same way the operators
`G_n = G`, `G_{m+1} = Γ_m(G_m) + N_m` define an operator `G̃` on `H` with `G̃|_{E_n} = G`, `G̃*|_{E_n} = G*` and `‖G̃‖ ≤ max(‖G‖, 1/8)`, because
the range of `J_m` is orthogonal to `R_m`. If `G` and `G'` are operators on the same `E_n`, then `G̃ − G̃'` is the operator that belongs to
`G − G'` by the first construction. Let `S̃_n` be the operator `G̃` for `G = S_n`. Then `‖S̃_{n+1} − S̃_n‖ = ‖S_{n+1} − (Γ_n(S_n) + N_n)‖ < δ_n`, `T = lim S̃_n` exists in norm,
`‖T − S̃_n‖ ≤ λ_n` and `‖T‖ ≤ 1`.

    If q(0) = 0, |q|₁ ≤ C_{n−1} and |q| ≤ 1/(n+1) on Σ, then the operator that q(S_n) defines
    by the first construction has distance at most 2/(n+1) from q(T).                                    (6.1)

Indeed, `‖q(S̃_n) − q(T)‖ ≤ C_{n−1}λ_n ≤ 1/(n+1)` by (0.2). On `E_n` the operators `q(S̃_n)` and `q(S_n)^` agree, and their difference on
`E_{m+1}` is the orthogonal sum of copies of their difference on `E_m` and of `q(N_m)`; so its norm is at most `max_Σ |q|`.

## 7. The subspaces

Let `H_a` be the closure of `⋃_n E_n[a]` and `A_{i,∞}` the closure of `⋃_n A_{i,n}`; both unions are increasing by (G1).

* (S1) `T H_a ⊆ H_a`: for `x ∈ E_n[a]` and `m ≥ n`, `S̃_m x = S_m x ∈ E_m[a]`.
* (S2) If `w ∈ E_n` is orthogonal to `E_n[a]`, there is `ŵ` orthogonal to `H_a` with `‖ŵ − w‖ ≤ 2^{−n−2}‖w‖`. This follows by iterating
  (G3); the sum of the numbers `2β_m`, `m ≥ n`, is at most `2^{−n−2}`.
* (S3) `E_n ∩ H_a = E_n[a]`. Let `x` be in the left side and `x = x_1 + x_2` with `x_1 ∈ E_n[a]` and `x_2` orthogonal to `E_n[a]`. Then
  `x_2 ∈ H_a`, so `‖x_2‖² = ⟨x_2, x_2 − x̂_2⟩ ≤ ¼‖x_2‖²` and `x_2 = 0`.
* (S4) If `a ≤ b`, then `H_a ⊆ H_b`. If `a ≰ b`, then `A_{a,n} ∩ H_b = A_{a,n} ∩ E_n[b] = 0` for all `n`, and `H_a ⊄ H_b`. If `b < a`, then
  `x ↦ x − P_b x`, where `P_b` is the projection onto `H_b`, is injective from `A_{a,n}` to `H_a ⊖ H_b`, so this space has at least the
  dimension `d_n`, for all `n`. This proves (2) and the second half of (1).
* (S5) If `F ⊆ I` and `w` is orthogonal to `A_{i,∞}` for all `i ∈ F`, then `w` is orthogonal to `H_a` for the join `a` of `F`. Let `(i,b,c)` be
  a relation and `x ∈ A_{i,n}`. For all odd `m ≥ n` at which this relation is treated, (G2) shows that the distance of `x` from
  `A_{b,∞} + A_{c,∞}` is at most `ρ_m‖x‖`. So if `w` is orthogonal to `A_{b,∞}` and `A_{c,∞}`, it is orthogonal to all `A_{i,n}` with `i ≤ b ∨ c`, that
  is, to `H_{b∨c}`. With `b = c` we see that `w ⊥ A_{b,∞}` implies `w ⊥ H_b`. Now use induction over `F`.

## 8. Pairs of vectors

**Proposition 4.** Let `v, w ∈ H` and `c_0 ≥ 0` with `|⟨q(T)v, w⟩| ≤ c_0‖q(T')‖` for all `q ∈ z^B ℂ[z]`. Then there is `c ∈ M` with
`v ∈ H_c` and `w ⊥ H_c`.

*Proof.* Suppose that there is no such `c`. We first show that there are `0 < r ≤ 1` and `n_0` such that for `n ≥ n_0` all `z, z' ∈ E_n`
with `‖z − v‖ < 4r` and `‖z' − w‖ < 4r` are linked in `E_n`. For every `F ⊆ I` with the join `a`, either `v ∉ H_a`, or `w` is not orthogonal
to `H_a`; in the second case, by (S5), there are `i ∈ F`, a number `k` and `g ∈ A_{i,k}` with `⟨g, w⟩ ≠ 0`. We choose one such `g = g_F`
for every `F` of the second kind, `n_0` larger than all the numbers `k`, and `r` so small that `4r` is at most the distance of `v`
from `H_a` for `F` of the first kind and `4r‖g_F‖ ≤ |⟨g_F, w⟩|` for `F` of the second kind. Now let `z, z'` be as above, and let `F` be
the set of the `i` with `π_i z ≠ 0`. Then `z ∈ H_a` for the join `a` of `F`, so `F` is not of the first kind. Hence `⟨g_F, z'⟩ ≠ 0` with
`g_F ∈ A_{i,k} ⊆ A_{i,n}`, `i ∈ F`, and `z, z'` are linked.

Let `‖(x,y)‖² = ‖x‖² + ‖y‖²`. Choose an even `n ≥ n_0` with `1/(n+1) ≤ r` such that `n + 1` is at least `‖(v,w)‖²`, `‖v‖ + 2r` and
`‖w‖ + 2r`, and such that there are `v°, w° ∈ E_n` whose distances from `v` and `w` are less than `r/4`. Let `ϖ = ϖ_n` and `k = ϖ/r²`.

*Step 1.* For `x, y ∈ E_{n+1}` there is `U ∈ 𝒲(E_{n+1})` with `ϖ ≤ Re⟨Ux, y⟩ + k‖(x − v°, y − w°)‖²`. If the last norm is at least `r`, take
`U = 0`. Otherwise `‖x‖, ‖y‖ ≤ n + 1`, and since `L₋v° = v°`, `‖L₋x − v‖ ≤ √2 r + r/4 < 2r`; the same holds for `L₊y` and `w`. So all
`z, z' ∈ E_n` with `‖L₋x − z‖, ‖L₊y − z'‖ < 1/(n+1) ≤ r` are linked, and Lemma 2 applies.

*Step 2.* For `m > n` and `x, y ∈ E_m` there is `U ∈ 𝒲(E_m)` with

    ϖ ≤ Re⟨Ux, y⟩ + k‖(x − v°, y − w°)‖² + (Σ_{n<l<m} δ_l)‖(x,y)‖²,                                    (8.1)

and for `m > n + 1` we can take `U = q(S_m)` with `q ∈ z^B ℂ[z]`, `|q|₁ ≤ C_{m−1}`, `|q| ≤ 1/(m+1)` on `Σ` and `‖q(T')‖ ≤ 1/(m+1)`. This is
shown by induction. For `x, y ∈ E_{m+1}` apply (8.1) to `(L₋x, L₋y)` and to `(L₊x, L₊y)`, take the mean, and use (0.3),
`‖L₋x‖² + ‖L₊x‖² ≤ 2‖x‖²`, also for `x − v°` and `y − w°` in place of `x`, `L_±v° = v°`, `L_±w° = w°` and Lemma 1(b).

*Step 3.* Let `x_m, y_m ∈ E_m` with `x_m → v`, `y_m → w`, and let `U_m = q_m(S_m)` be the operators from Step 2. By (6.1)
`⟨U_m x_m, y_m⟩ − ⟨q_m(T)v, w⟩ → 0`, and `|⟨q_m(T)v, w⟩| ≤ c_0/(m+1) → 0`. So (8.1) gives

    ϖ ≤ k‖(v − v°, w − w°)‖² + λ_{n+1}‖(v,w)‖² ≤ ϖ/8 + ϖ/4 < ϖ,

a contradiction. ∎

## 9. The invariant subspaces of `T' ⊕ T` and of `T`

Let `𝒩` be a closed invariant subspace of `T' ⊕ T`. For `c ∈ M` let `𝒩(c) = {(v',v) ∈ 𝒩 : v ∈ H_c}`, a subspace of `𝒩`. First let
`(v',v) ∈ 𝒩`. For every `(w',w) ∈ 𝒩^⊥` and every polynomial `q` we have `⟨q(T)v, w⟩ = −⟨q(T')v', w'⟩`, so Proposition 4 with
`c_0 = ‖v'‖‖w'‖` gives `c` with `v ∈ H_c` and `w ⊥ H_c`. So `𝒩^⊥` is the union of its finitely many subspaces `{(w',w) ∈ 𝒩^⊥ : w ⊥ H_c}`,
where `c` runs through the elements with `v ∈ H_c`. A complex vector space is not a finite union of proper subspaces. Hence one
such `c` serves for all `(w',w) ∈ 𝒩^⊥`, that is, `v ∈ H_c` and `0 ⊕ H_c ⊆ 𝒩`. Therefore `𝒩` is the union of the subspaces `𝒩(c)` with
`0 ⊕ H_c ⊆ 𝒩`, and for the same reason `𝒩 = 𝒩(e)` for one `e` with `0 ⊕ H_e ⊆ 𝒩`.

Let `N' = {v' : (v',0) ∈ 𝒩}`, a closed invariant subspace of `T'`. If `(v',v) ∈ 𝒩`, then `v ∈ H_e`, so `(0,v) ∈ 𝒩` and `(v',0) ∈ 𝒩`. So
`𝒩 = N' ⊕ H_e`. Conversely, by (S1) all spaces `N' ⊕ H_e` are invariant. This proves (4). If `𝒩_1` is a closed invariant subspace of
`T`, apply this to `0 ⊕ 𝒩_1`; it follows that `𝒩_1 = H_e` for some `e`. With (S1) and (S4) this proves (1).

## 10. General position and the spectrum

Let `λ ∈ Σ` and `c ≰ d`. For odd `n` let `g = g_c ∈ A_{c,n+1}` be the unit vector from (G4) in the step from `n` to `n + 1`. It lies in `H_c`
and is orthogonal to `E_{n+1}[d]`. By (S2) there is `y_n` orthogonal to `H_d` with `‖y_n − g‖ ≤ 2^{−n−3}`. Since `g ∈ R_n` and
`N_n* g = ζ̄_n g`, we have `‖(T − λ)* g‖ ≤ λ_{n+1} + δ_n + |ζ_n − λ|`. So along a sequence of odd `n` with `ζ_n → λ` we get
`‖(T − λ)* y_n‖ → 0`, while `⟨g, y_n⟩ → 1`.

Suppose that `H_c ⊆ (T − λ)H + H_d`. Then there is a constant `c_1` with `|⟨x, y⟩| ≤ c_1‖x‖‖(T − λ)* y‖` for all `x ∈ H_c` and all `y`
orthogonal to `H_d`. (This is a consequence of the uniform boundedness principle: if `x = (T − λ)u + h` with `h ∈ H_d`, then
`⟨x, y⟩ = ⟨u, (T − λ)* y⟩`.) For `x = g` and `y = y_n` this is impossible for large `n`. This is the second half of (3). For `c = ⊤`,
`d = ⊥` it says that `(T − λ)H ≠ H`; hence `Σ ⊆ σ(T)`.

Let `ζ ∉ Σ`, and let `n ≥ 1` with `|ζ − z| ≥ 1/(n+1)` for all `z ∈ Σ`; in particular `|ζ| ≥ 1/(n+1)`. The operator
`Y_n = −Σ_{k<d_n} ζ^{−k−1}S_n^k` is the inverse of `S_n − ζ`, and its norm is at most `d_n(n+1)^{d_n}`. The operators
`Y_{m+1} = Y_m ⊕ … ⊕ Y_m ⊕ (N_m − ζ)^{−1}` on `E_{m+1}`, `m ≥ n`, are compatible with the inclusions, and their norms have the same bound.
They define the inverse of `S̃_n − ζ` on `H`. As `‖T − S̃_n‖ ≤ λ_n ≤ ½(d_n(n+1)^{d_n})^{−1}`, `T − ζ` is invertible. So `σ(T) = Σ`. ∎

## Where to find it in the Lean files

The files `Base0A.lean` to `Base0J.lean` are in `FinInv/`, namespace `FinInv.Base0`; the files `Base41*.lean` are in `ISP/`,
namespace `ISP.Base41`.

| This note | Lean |
|---|---|
| Lemma P | `exists_small` (`Base0A.lean`) |
| Lemma H | `norm_hilK_le`, `le_norm_hilH`, `exists_nil_near_selfadjoint` (`Base0B.lean`) |
| Lemma N | `exists_path_poly`, `exists_nil_near_diag` (`Base0C.lean`) |
| Lemma 1 | `joining'` (`Base0E.lean`), with the results on `W` in `Base41A.lean`–`Base41G.lean` |
| Lemma 2 | `Linked`, `detect` (`Base41H.lean`) |
| Lemma 3 | first part `graph_step` (`Base41I.lean`), second part `append_step` (`Base0D.lean`) |
| Section 5 | `Good'`, `exists_next'` (`Base0E.lean`); `Tower` (`Base0F.lean`); `exists_points`, `exists_tower` (`Base0I.lean`) |
| Section 6 | `Emb`, `hat`, `st`, the operator `Emb.T`, `cert` (`Base0F.lean`) |
| Section 7 | `T_mem_HH`, `exists_perp`, `mem_sub_of_mem_HH`, `not_finiteDimensional_gap`, `orth_of_rel` (`Base0G.lean`) |
| Proposition 4 | `no_pair` (`Base0H.lean`) |
| Section 9 | `exists_index`, `lat_eq`, `gpBase` (`Base0I.lean`); `lat_sum` (`Base0J.lean`) |
| Section 10 | `inGenPos_sub`, `spectrum_eq` (`Base0I.lean`), with `ISP.lem_genposeq` (`ISP/GenPosD.lean`); `spectrum_subset` (`Base0F.lean`) |
| Normal position | `thm_base_normalized` (`Base0J.lean`), `Base0Main.lean` |
| Theorem | `FinInv.thm_base` (`Base0Main.lean`) |

There are small differences of form. In Lean the subspaces of the limit and Proposition 4 are first stated for sets of indices
instead of elements `a ∈ M`, as in the case `Σ = {0}`. In Lemma H the norm of the self-adjoint part is bounded below by a quarter
of a harmonic sum. In Lemma 3 the first part also contains vectors as in (G4) for `ζ = 0`, which are not needed here. The
constant `c_1` in Section 10 comes from a lemma on operators in general position (`lem_genposeq`) instead of the uniform
boundedness principle. The two uses of the finite-union argument in Section 9 are one lemma (`exists_index`), which is applied
to `T' ⊕ T` and to `T`. Infinite dimension of `H_e ⊖ H_f` is stated for covers `f ⋖ e`.
