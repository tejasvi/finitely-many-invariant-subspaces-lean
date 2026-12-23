import FinInv.Spec

/-!
# Lean statements: the spectra of the gaps (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Remark 6.2
(`rem:gapspec`) and Question 8.1 (`q:gapspec`).

* `stmt_gapspec_chain`: **Remark 6.2**, second part. "Let `Lat T` be finite and consider the compressions of `T` to the
  gaps of a maximal chain. Since `T` is block triangular with respect to these gaps, `σ(T)` is contained in the union of
  the spectra of these compressions, and by (2.1) it contains each of these spectra. They are connected". Stated as:
  `σ(T)` is the union of these spectra, and each of them is connected.
* `stmt_gapspec_constructed`: **Remark 6.2**, first sentence. "In the operators constructed here the compression to
  every infinite-dimensional gap has the spectrum `Σ`". The statement is a form of this sentence that does not mention
  the construction: in the sufficiency of Theorem A, the operator can be chosen with this additional property.
* `stmt_gapspec_three`: a remark in **Question 8.1**. "For a chain with three elements and two infinite-dimensional gaps
  the two spectra must intersect". Only this necessary condition is stated. The question, which sets occur as the
  spectra of the infinite-dimensional gaps, and whether this condition is sufficient, is open. The
  hypothesis that the gaps are infinite-dimensional is that of the paper's sentence; the proof does not need it.

Encoding choices (in addition to `FinInv/Spec.lean`).
* `gapSpec T N N'` is the spectrum of the compression of `T` to the gap `N' ⊖ N = N' ⊓ Nᗮ` (`ISP.compression`), as an
  operator on this space. The compression is defined if the gap has an orthogonal projection, which is the case for
  closed subspaces of a Hilbert space; otherwise `gapSpec T N N'` is `∅` by convention. This value does not occur
  here: in all statements `N'` belongs to `Lat T`, so it is closed, and hence the gap is closed and complete.
* A maximal chain of `Lat T` is `0 = c 0 ⋖ c 1 ⋖ ⋯ ⋖ c n = H` with covers in `Lat T` (`ISP.IsCoverIn`).
  The case `n = 0` is allowed; then `H = 0`, and both sides are empty.
* "Connected" is `IsConnected`, which includes that the set is not empty.
-/

namespace FinInv

open ISP

universe u

open Classical in
/-- The spectrum of the compression of `T` to the gap `N' ⊖ N`. -/
noncomputable def gapSpec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    (N N' : Submodule ℂ H) : Set ℂ :=
  if h : (N' ⊓ Nᗮ).HasOrthogonalProjection then spectrum ℂ (compression T (N' ⊓ Nᗮ)) else ∅

/-- **Remark 6.2** (`rem:gapspec`), second part: if `Lat T` is finite, `σ(T)` is the union of the spectra of the
compressions of `T` to the gaps of a maximal chain, and these spectra are connected. -/
def stmt_gapspec_chain : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    (Lat T).Finite → ∀ (n : ℕ) (c : ℕ → Submodule ℂ H), c 0 = ⊥ → c n = ⊤ → (∀ i < n, IsCoverIn T (c i) (c (i + 1))) →
      spectrum ℂ T = (⋃ i ∈ Finset.range n, gapSpec T (c i) (c (i + 1))) ∧
        ∀ i < n, IsConnected (gapSpec T (c i) (c (i + 1)))

/-- **Remark 6.2** (`rem:gapspec`), first sentence, as an addition to the sufficiency in Theorem A: the operator can be
chosen such that the compression to every infinite-dimensional gap has the spectrum `Σ`. -/
def stmt_gapspec_constructed : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
    IsCompact Sig → IsConnected Sig → Admissible L t → FinLabelsIn t Sig →
      ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ IsLatL T L t ∧
        ∀ N N' : Submodule ℂ ell2, IsCoverIn T N N' → ¬ FiniteDimensional ℂ ↥(N' ⊓ Nᗮ) → gapSpec T N N' = Sig

/-- The remark in Question 8.1 (`q:gapspec`): if `Lat T` is a chain with three elements `0 ⋖ N ⋖ H` and both gaps are
infinite-dimensional, the spectra of the compressions to the two gaps intersect. -/
def stmt_gapspec_three : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (N : Submodule ℂ H), ⊥ < N → N < ⊤ → Lat T = {⊥, N, ⊤} →
    ¬ FiniteDimensional ℂ ↥(N ⊓ (⊥ : Submodule ℂ H)ᗮ) → ¬ FiniteDimensional ℂ ↥((⊤ : Submodule ℂ H) ⊓ Nᗮ) →
      (gapSpec T ⊥ N ∩ gapSpec T N ⊤).Nonempty

end FinInv
