import FinInv.Spec

/-!
# Theorem 4.1 for `Σ = {0}` gives a quasinilpotent operator in general position

For `Σ = {0}`, Theorem 4.1 (`stmt_thm_base0`) gives an operator `T` on `ℓ²` with `σ(T) = {0}`, so `T` is
quasinilpotent (its spectral radius is `0`), together with the standing hypotheses `GPBase` and general position for
`T − 0 · 1 = T`. This is the statement `ISP.stmt_genpos_exists`.
-/

namespace FinInv

open ISP

/-- **Theorem 4.1** for `Σ = {0}` gives `ISP.stmt_genpos_exists`. -/
theorem base0_genpos (hB : stmt_thm_base0) : stmt_genpos_exists := by
  intro M _ _ _ hM
  obtain ⟨T, Hm, hG, hspec, hgp⟩ := hB M hM {0} isCompact_singleton isConnected_singleton
  refine ⟨T, Hm, ⟨hG, ?_⟩, ?_⟩
  · rw [spectralRadius_eq_of_unital, hspec]
    simp
  · have h0 := hgp 0 (Set.mem_singleton 0)
    have e : T - (0 : ℂ) • (1 : ell2 →L[ℂ] ell2) = T := by
      rw [zero_smul ℂ (1 : ell2 →L[ℂ] ell2), sub_zero]
    rwa [e] at h0

end FinInv
