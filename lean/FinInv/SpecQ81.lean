import FinInv.SpecGapSpec

/-!
# Lean statements: chains with prescribed spectra of the gaps (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Question 8.1
(`q:gapspec`): "Let `Lat T` be finite. The compression of `T` to an infinite-dimensional gap has no nontrivial closed
invariant subspace, so its spectrum is connected. Which assignments of compact connected sets to the `∞`-covers of a
finite lattice occur? For a chain with three elements and two infinite-dimensional gaps the two spectra must intersect
[…]. Is this condition sufficient?"

**What is answered here.** A partial answer for chains. Let `K_1, …, K_n` be compact and connected, with a common point
`a`, and let `Σ` be their union.
* `stmt_chain_spectra`: if polynomials that vanish at `a` can be made small on `Σ` without a change of their Taylor
  polynomials at `a` (`SmallPoly Σ a`), then there is an operator on `ℓ²` whose lattice is a chain with `n + 1`
  elements, with infinite-dimensional gaps, such that the compression to the `i`-th gap has the spectrum `K_i`.
* `stmt_small_of_peak`, `stmt_chain_spectra_peak`: this holds if some polynomial `h` has `h(a) = 1` and `|h| < 1` on the
  rest of `Σ` (`PeakPoly Σ a`).
* `stmt_peak_of_disc`: such a polynomial exists if a closed disc of positive radius contains `Σ` and has `a` on its
  boundary.
* `stmt_real_spectra`: for a chain with three elements, two infinite-dimensional gaps and spectra in `ℝ` the answer is
  complete: nonempty compact connected `K_1, K_2 ⊂ ℝ` occur if and only if they intersect.

**What stays open.** If `a ∈ Σ` is not on the boundary of the unbounded component of `ℂ ∖ Σ`, `SmallPoly Σ a` fails, by
the maximum principle and Cauchy's estimates (this is not formalized); for example if `K_1` is a closed disc of positive
radius and `K_2` consists of its centre `a`. For such pairs nothing is said here. For `n ≥ 3` one point common to all
`K_i` is assumed, while only the intersection of neighbouring `K_i` is known to be necessary (formalized for `n = 2`
only). All gaps are infinite-dimensional here.

Encoding choices (in addition to `FinInv/SpecGapSpec.lean`).
* The chain is a strictly increasing family `H : Fin (n + 1) → Submodule ℂ ell2` with `H 0 = 0`, `H n = ℓ²`, and `Lat T`
  is its range. The `i`-th gap is `H_{i+1} ⊖ H_i`, `i = 0, …, n - 1`; its spectrum is `gapSpec T H_i H_{i+1}`. The sets
  are given by `K : Fin n → Set ℂ`, so the set `K_{i+1}` of the text is `K i` and belongs to this gap.
* `q ≡ p` modulo `(z - a)^m` is `(X - C a)^m ∣ q - p`.
* Sets of real numbers are mapped to `ℂ` by the inclusion.
-/

namespace FinInv.Q81

open ISP Polynomial

/-- For every polynomial `p` with `p(a) = 0`, every `m` and `ε > 0` there is a polynomial `q ≡ p` modulo `(z - a)^m`
with `|q| ≤ ε` on `Σ`. -/
def SmallPoly (Sig : Set ℂ) (a : ℂ) : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ p : ℂ[X], p.eval a = 0 →
    ∃ q : ℂ[X], (X - C a) ^ m ∣ q - p ∧ ∀ z ∈ Sig, ‖q.eval z‖ ≤ ε

/-- Some polynomial has the value `1` at `a` and absolute value `< 1` at the other points of `Σ`. -/
def PeakPoly (Sig : Set ℂ) (a : ℂ) : Prop :=
  ∃ h : ℂ[X], h.eval a = 1 ∧ ∀ z ∈ Sig, z ≠ a → ‖h.eval z‖ < 1

/-- `T` has the lattice `H_0 ⊂ … ⊂ H_n`, all gaps are infinite-dimensional, and the `i`-th gap has the spectrum `K_i`.
-/
def ChainWithSpectra {n : ℕ} (T : ell2 →L[ℂ] ell2) (H : Fin (n + 1) → Submodule ℂ ell2) (K : Fin n → Set ℂ) : Prop :=
  H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧ StrictMono H ∧ Lat T = Set.range H ∧
    ∀ i : Fin n, ¬ FiniteDimensional ℂ ↥(H i.succ ⊓ (H i.castSucc)ᗮ) ∧ gapSpec T (H i.castSucc) (H i.succ) = K i

/-- **Chains with prescribed spectra of the gaps.** -/
def stmt_chain_spectra : Prop :=
  ∀ (n : ℕ) (K : Fin n → Set ℂ) (a : ℂ), 1 ≤ n → (∀ i, IsCompact (K i)) → (∀ i, IsConnected (K i)) → (∀ i, a ∈ K i) →
    SmallPoly (⋃ i, K i) a → ∃ (T : ell2 →L[ℂ] ell2) (H : Fin (n + 1) → Submodule ℂ ell2), ChainWithSpectra T H K

/-- A peak polynomial gives small polynomials. -/
def stmt_small_of_peak : Prop :=
  ∀ (Sig : Set ℂ) (a : ℂ), IsCompact Sig → PeakPoly Sig a → SmallPoly Sig a

/-- **Chains with prescribed spectra of the gaps**, if a polynomial peaks at a common point. -/
def stmt_chain_spectra_peak : Prop :=
  ∀ (n : ℕ) (K : Fin n → Set ℂ) (a : ℂ), 1 ≤ n → (∀ i, IsCompact (K i)) → (∀ i, IsConnected (K i)) → (∀ i, a ∈ K i) →
    PeakPoly (⋃ i, K i) a → ∃ (T : ell2 →L[ℂ] ell2) (H : Fin (n + 1) → Submodule ℂ ell2), ChainWithSpectra T H K

/-- If a closed disc of positive radius contains `Σ` and has `a` on its boundary, a polynomial peaks at `a`. -/
def stmt_peak_of_disc : Prop :=
  ∀ (Sig : Set ℂ) (a z₀ : ℂ), a ≠ z₀ → (∀ z ∈ Sig, ‖z - z₀‖ ≤ ‖a - z₀‖) → PeakPoly Sig a

/-- **Real spectra**, chains with three elements: `K_1` and `K_2` occur as the spectra of the two infinite-dimensional
gaps if and only if they intersect. -/
def stmt_real_spectra : Prop :=
  ∀ K₁ K₂ : Set ℝ, IsCompact K₁ → IsConnected K₁ → IsCompact K₂ → IsConnected K₂ →
    ((∃ (T : ell2 →L[ℂ] ell2) (N : Submodule ℂ ell2), ⊥ < N ∧ N < ⊤ ∧ Lat T = {⊥, N, ⊤} ∧
        ¬ FiniteDimensional ℂ ↥(N ⊓ (⊥ : Submodule ℂ ell2)ᗮ) ∧ ¬ FiniteDimensional ℂ ↥((⊤ : Submodule ℂ ell2) ⊓ Nᗮ) ∧
        gapSpec T ⊥ N = Complex.ofReal '' K₁ ∧ gapSpec T N ⊤ = Complex.ofReal '' K₂) ↔
      (K₁ ∩ K₂).Nonempty)

end FinInv.Q81
