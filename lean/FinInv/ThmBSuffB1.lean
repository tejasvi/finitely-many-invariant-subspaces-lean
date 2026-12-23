import FinInv.ThmBSuff0
import FinInv.ThmBSplitA

/-!
# Theorem B, sufficiency, Case (b): labels along a bounded embedding with a bounded left inverse

Let `ι : E → F` and `π : F → E` be bounded with `π ι = 1`, and `TE` on `E` with `T ι = ι TE`; write `q = ι π`. For
`N ≤ N'` in `Lat T` with `q N ⊆ N`, `q N' ⊆ N'` and `(1 − q) N' ⊆ N`, the conditions of `IsGapLabel` for `N ⋖ N'`
and for `ι⁻¹ N ⋖ ι⁻¹ N'` agree (`label_iff_map`), so the labels agree (`isGapLabel_iff_map`). The gaps are compared
through `ThmBSplit.finrank_gap_eq_one_iff`, without orthogonality.
-/

namespace FinInv
namespace ThmBSuffB

open ISP

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The conditions of `IsGapLabel` for `N ⋖ N'` in `F` and for `ι⁻¹ N ⋖ ι⁻¹ N'` in `E` agree. -/
theorem label_iff_map {T : F →L[ℂ] F} (ι : E →L[ℂ] F) (π : F →L[ℂ] E) (hπι : ∀ x, π (ι x) = x)
    (TE : E →L[ℂ] E) (hTE : ∀ x, T (ι x) = ι (TE x)) {N N' : Submodule ℂ F} (hN : N ∈ Lat T) (hle : N ≤ N')
    (hqN : ∀ z ∈ N, ι (π z) ∈ N) (hqN' : ∀ z ∈ N', ι (π z) ∈ N') (hkey : ∀ z ∈ N', z - ι (π z) ∈ N) (μ : ℂ) :
    (Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1 ∧ ∀ z ∈ N', T z - μ • z ∈ N) ↔
      (Module.finrank ℂ ↥(N'.comap (ι : E →ₗ[ℂ] F) ⊓ (N.comap (ι : E →ₗ[ℂ] F))ᗮ) = 1 ∧
        ∀ x ∈ N'.comap (ι : E →ₗ[ℂ] F), TE x - μ • x ∈ N.comap (ι : E →ₗ[ℂ] F)) := by
  have hN1 : IsClosed ((N.comap (ι : E →ₗ[ℂ] F) : Submodule ℂ E) : Set E) := hN.1.preimage ι.continuous
  have hle1 : N.comap (ι : E →ₗ[ℂ] F) ≤ N'.comap (ι : E →ₗ[ℂ] F) := Submodule.comap_mono hle
  rw [ThmBSplit.finrank_gap_eq_one_iff hN.1 hle, ThmBSplit.finrank_gap_eq_one_iff hN1 hle1]
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨v, hvN', hvN, hspan⟩
    refine ⟨π v, hqN' v hvN', fun hpv => hvN ?_, fun x hx => ?_⟩
    · have h1 := N.add_mem (show ι (π v) ∈ N from hpv) (hkey v hvN')
      rwa [add_sub_cancel] at h1
    · obtain ⟨c, hc⟩ := hspan (ι x) hx
      refine ⟨c, ?_⟩
      have h1 := hqN _ hc
      simp only [map_sub, map_smul, hπι] at h1
      show ι (x - c • π v) ∈ N
      simpa only [map_sub, map_smul] using h1
  · rintro ⟨u, huN', huN, hspan⟩
    refine ⟨ι u, huN', huN, fun z hz => ?_⟩
    obtain ⟨c, hc⟩ := hspan (π z) (hqN' z hz)
    refine ⟨c, ?_⟩
    have h1 : ι (π z - c • u) ∈ N := hc
    rw [map_sub, map_smul] at h1
    have h2 : z - c • ι u = (ι (π z) - c • ι u) + (z - ι (π z)) := by abel
    rw [h2]
    exact N.add_mem h1 (hkey z hz)
  · intro h x hx
    show ι (TE x - μ • x) ∈ N
    rw [map_sub, map_smul, ← hTE]
    exact h _ hx
  · intro h z hz
    have h1 : T (ι (π z)) - μ • ι (π z) ∈ N := by
      have h3 : ι (TE (π z) - μ • π z) ∈ N := h (π z) (hqN' z hz)
      rwa [map_sub, map_smul, ← hTE] at h3
    have h2 : T (z - ι (π z)) - μ • (z - ι (π z)) ∈ N :=
      N.sub_mem (hN.2 _ (hkey z hz)) (N.smul_mem μ (hkey z hz))
    have e : T z - μ • z = (T (ι (π z)) - μ • ι (π z)) + (T (z - ι (π z)) - μ • (z - ι (π z))) := by
      rw [map_sub, smul_sub]
      abel
    rw [e]
    exact N.add_mem h1 h2

/-- The label of `N ⋖ N'` in `LatL T` is that of `ι⁻¹ N ⋖ ι⁻¹ N'` in `LatL TE`. -/
theorem isGapLabel_iff_map {T : F →L[ℂ] F} (ι : E →L[ℂ] F) (π : F →L[ℂ] E) (hπι : ∀ x, π (ι x) = x)
    (TE : E →L[ℂ] E) (hTE : ∀ x, T (ι x) = ι (TE x)) {N N' : Submodule ℂ F} (hN : N ∈ Lat T) (hle : N ≤ N')
    (hqN : ∀ z ∈ N, ι (π z) ∈ N) (hqN' : ∀ z ∈ N', ι (π z) ∈ N') (hkey : ∀ z ∈ N', z - ι (π z) ∈ N)
    (l : WithTop ℂ) :
    IsGapLabel T N N' l ↔ IsGapLabel TE (N.comap (ι : E →ₗ[ℂ] F)) (N'.comap (ι : E →ₗ[ℂ] F)) l :=
  forall_congr' fun μ => iff_congr Iff.rfl (label_iff_map ι π hπι TE hTE hN hle hqN hqN' hkey μ)

end ThmBSuffB
end FinInv
