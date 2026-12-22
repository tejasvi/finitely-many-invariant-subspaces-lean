import FinInv.AsmM
import FinInv.OpE

/-!
# The compression to `𝓛₀^⊥`, identified with `ℓ²` (`Asm.stmt_compress_ell2`)

Let `S` act on a separable Hilbert space `R`, `𝓛₀ ∈ Lat S`, and suppose that `(S − ζ) 𝓛 = 𝓛` for all `𝓛 ∈ Lat S`
when `ζ ∉ Σ`, that `R ⊄ (S − ζ) R + 𝓛₀` when `ζ ∈ Σ`, and that `𝓛₀^⊥` is infinite-dimensional.

* For `ζ ∉ Σ`, `S − ζ` is onto (`𝓛 = R`) and injective, because `ker (S − ζ) ∈ Lat S` is mapped onto itself and onto
  `0` (`notMem_spectrum_of_res`); so `ζ ∉ σ(S₀)` for the compression `S₀` of `S` to `𝓛₀^⊥`
  (`notMem_spectrum_compression`). For `ζ ∈ Σ`, `ζ ∈ σ(S₀)` (`mem_spectrum_compression`). So `σ(S₀) = Σ`.
* `Lat S₀ ≅ [𝓛₀, R]` (`ISP.FunctorIII.compIso`) with the gap conditions preserved (`gapCond_compression_iff`).
* `𝓛₀^⊥` is separable and infinite-dimensional, hence unitarily equivalent to `ℓ²`; conjugation preserves the
  spectrum, the lattice and the gap conditions (`spectrum_conjOp`, `latConj`, `gapCond_conjOp_iff`).
-/

namespace FinInv

open ISP ISP.FunctorIII

namespace Op

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] {S : R →L[ℂ] R}

/-- If `(S − ζ) 𝓛 = 𝓛` for every `𝓛 ∈ Lat S`, then `ζ ∉ σ(S)`. -/
theorem notMem_spectrum_of_res {ζ : ℂ}
    (h : ∀ L : ↥(Lat S), (L : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = L) :
    ζ ∉ spectrum ℂ S := by
  rw [notMem_spectrum_iff, ContinuousLinearMap.isUnit_iff_bijective]
  have hN : LinearMap.ker ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ∈ Lat S := by
    refine ⟨(S - ζ • (1 : R →L[ℂ] R)).isClosed_ker, fun x hx => ?_⟩
    have hx' : (S - ζ • (1 : R →L[ℂ] R)) x = 0 := hx
    show (S - ζ • (1 : R →L[ℂ] R)) (S x) = 0
    have e : (S - ζ • (1 : R →L[ℂ] R)) (S x) = S ((S - ζ • (1 : R →L[ℂ] R)) x) := by
      simp
    rw [e, hx', map_zero]
  have h1 : (LinearMap.ker ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R)).map
      ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) =
      LinearMap.ker ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) := h ⟨_, hN⟩
  have h2 : (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = ⊤ :=
    h ⟨⊤, Asm.top_mem_lat S⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · have hxk : x ∈ LinearMap.ker ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) := hx
    rw [← h1] at hxk
    obtain ⟨z, hz, rfl⟩ := hxk
    exact hz
  · have hy : y ∈ (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) := by
      rw [h2]
      exact Submodule.mem_top
    obtain ⟨x, -, hx⟩ := hy
    exact ⟨x, hx⟩

end Op

open Op in
/-- The compression of `S` to `𝓛₀^⊥`, identified with `ℓ²` (`Asm.stmt_compress_ell2`). -/
theorem compress_ell2 : Asm.stmt_compress_ell2 := by
  intro R _ _ _ _ S L₀ Sig hres hnot hinf
  obtain ⟨U⟩ := exists_unitary_ell2 (↥(L₀ : Submodule ℂ R)ᗮ) hinf
  refine ⟨DistG1.conjOp U (compression S (L₀ : Submodule ℂ R)ᗮ),
    (compIso L₀.2).symm.trans (latConj U (compression S (L₀ : Submodule ℂ R)ᗮ)), ?_, ?_⟩
  · rw [spectrum_conjOp]
    ext ζ
    by_cases hζ : ζ ∈ Sig
    · exact ⟨fun _ => hζ, fun _ => mem_spectrum_compression L₀.2 (hnot ζ hζ)⟩
    · exact ⟨fun h => absurd h
        (notMem_spectrum_compression L₀.2 (notMem_spectrum_of_res (hres ζ hζ)) (hres ζ hζ L₀)),
        fun h => absurd h hζ⟩
  · intro M M' hMM' μ
    have hMM'' : (M.1 : Submodule ℂ R) ≤ M'.1 := hMM'
    exact (gapCond_conjOp_iff U _ _ _ μ).symm.trans (gapCond_compression_iff L₀.2 M.2 hMM'' μ).symm

end FinInv
