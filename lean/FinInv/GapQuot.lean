import FinInv.GapSpec

/-!
# The compression to a gap and the operator on the quotient

Let `𝓛 ⊆ 𝓛'` be closed subspaces of a Hilbert space that are invariant under `S`.

* `quotOp`: the operator that `S` induces on `𝓛'/𝓛`.
* `gapQuot`: the map `k ↦ k + 𝓛` is a linear bijection of `𝓛' ⊖ 𝓛` onto `𝓛'/𝓛`; it is isometric for the quotient norm
  (`norm_gapQuot`), and it carries the compression of `S` to `𝓛' ⊖ 𝓛` to the operator on `𝓛'/𝓛` (`gapQuot_comp`). So the
  two operators are unitarily equivalent.
* `mem_gapSpec_iff_quot`: `ζ` is in `gapSpec S 𝓛 𝓛'` iff `quotOp - ζ` is not bijective. This is used in the reading of
  Theorem 6.1(b) (`FinInv/SpecFunSev.lean`).
-/

set_option linter.unusedSectionVars false

namespace FinInv
namespace GapSpec

open ISP

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H}
  {N N' : Submodule ℂ H}

/-- The operator that `S` induces on `N'/N`. -/
def quotOp (S : H →L[ℂ] H) (hN : ∀ x ∈ N, S x ∈ N) (hN' : ∀ x ∈ N', S x ∈ N') :
    Module.End ℂ (↥N' ⧸ N.submoduleOf N') :=
  (N.submoduleOf N').mapQ (N.submoduleOf N') ((S : H →ₗ[ℂ] H).restrict hN') fun x hx => hN x hx

theorem quotOp_mk (hN : ∀ x ∈ N, S x ∈ N) (hN' : ∀ x ∈ N', S x ∈ N') (x : ↥N') :
    quotOp S hN hN' (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨S x, hN' x x.2⟩ := rfl

/-- The map `k ↦ k + N` of `N' ⊖ N` onto `N'/N`. -/
noncomputable def gapQuot (hN : IsClosed (N : Set H)) (hle : N ≤ N') : ↥(N' ⊓ Nᗮ) ≃ₗ[ℂ] (↥N' ⧸ N.submoduleOf N') :=
  LinearEquiv.ofBijective ((N.submoduleOf N').mkQ ∘ₗ Submodule.inclusion (inf_le_left : N' ⊓ Nᗮ ≤ N')) (by
    have : CompleteSpace N := hN.completeSpace_coe
    refine ⟨(injective_iff_map_eq_zero _).2 fun k hk => ?_, fun c => ?_⟩
    · have hk' : (Submodule.Quotient.mk (⟨k, k.2.1⟩ : ↥N') : ↥N' ⧸ N.submoduleOf N') = 0 := hk
      rw [Submodule.Quotient.mk_eq_zero] at hk'
      have h1 : (k : H) ∈ N := hk'
      exact Subtype.ext (inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h1 k.2.2))
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c
      obtain ⟨n, hn, k, hk, hx⟩ := Submodule.exists_add_mem_mem_orthogonal (K := N) (x : H)
      have hk' : k ∈ N' := by
        have h1 := N'.sub_mem x.2 (hle hn)
        rwa [hx, add_sub_cancel_left] at h1
      refine ⟨⟨k, hk', hk⟩, (Submodule.Quotient.eq _).2 ?_⟩
      change k - (x : H) ∈ N
      rw [hx, sub_add_cancel_right]
      exact N.neg_mem hn)

theorem gapQuot_apply (hN : IsClosed (N : Set H)) (hle : N ≤ N') (k : ↥(N' ⊓ Nᗮ)) :
    gapQuot hN hle k = Submodule.Quotient.mk ⟨k, k.2.1⟩ := rfl

/-- `k ↦ k + N` is isometric for the quotient norm. -/
theorem norm_gapQuot (hN : IsClosed (N : Set H)) (hle : N ≤ N') (k : ↥(N' ⊓ Nᗮ)) : ‖gapQuot hN hle k‖ = ‖k‖ := by
  refine le_antisymm (Submodule.Quotient.norm_mk_le _ (⟨k, k.2.1⟩ : ↥N')) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨m, hm, hm'⟩ := Submodule.Quotient.norm_mk_lt (gapQuot hN hle k) hε
  refine lt_of_le_of_lt ?_ hm'
  have h1 : (m : H) - k ∈ N := (Submodule.Quotient.eq (N.submoduleOf N') (x := m) (y := ⟨k, k.2.1⟩)).1 hm
  have h2 : inner ℂ (k : H) ((m : H) - k) = 0 := Submodule.inner_left_of_mem_orthogonal h1 k.2.2
  have h4 := norm_add_sq (𝕜 := ℂ) (k : H) ((m : H) - k)
  rw [add_sub_cancel, h2, map_zero, mul_zero, add_zero] at h4
  change ‖(k : H)‖ ≤ ‖(m : H)‖
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h4]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- `k ↦ k + N` carries the compression to the operator on the quotient. -/
theorem gapQuot_comp (hN : N ∈ Lat S) (hN' : N' ∈ Lat S) (hle : N ≤ N') [(N' ⊓ Nᗮ).HasOrthogonalProjection]
    (k : ↥(N' ⊓ Nᗮ)) : gapQuot hN.1 hle (compression S (N' ⊓ Nᗮ) k) = quotOp S hN.2 hN'.2 (gapQuot hN.1 hle k) := by
  rw [gapQuot_apply, gapQuot_apply, quotOp_mk, Submodule.Quotient.eq]
  have h1 := sub_proj_mem_gap hN.1 hle (hN'.2 k k.2.1)
  have h2 := N.neg_mem h1
  rwa [neg_sub] at h2

/-- The spectrum of the compression is that of the operator on the quotient. -/
theorem mem_gapSpec_iff_quot (hN : N ∈ Lat S) (hN' : N' ∈ Lat S) (hle : N ≤ N') (ζ : ℂ) :
    ζ ∈ gapSpec S N N' ↔
      ¬ Function.Bijective (quotOp S hN.2 hN'.2 - ζ • (1 : Module.End ℂ (↥N' ⧸ N.submoduleOf N'))) := by
  have := hasProj (N := N) hN'.1
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hN'.1).completeSpace_coe
  rw [gapSpec_eq, ← not_iff_not, not_not, Op.notMem_spectrum_iff, ContinuousLinearMap.isUnit_iff_bijective]
  set A := compression S (N' ⊓ Nᗮ) - ζ • (1 : ↥(N' ⊓ Nᗮ) →L[ℂ] ↥(N' ⊓ Nᗮ)) with hA
  set B := quotOp S hN.2 hN'.2 - ζ • (1 : Module.End ℂ (↥N' ⧸ N.submoduleOf N')) with hB
  have h1 : ⇑B ∘ gapQuot hN.1 hle = gapQuot hN.1 hle ∘ A := funext fun k => by
    change quotOp S hN.2 hN'.2 (gapQuot hN.1 hle k) - ζ • gapQuot hN.1 hle k =
      gapQuot hN.1 hle (compression S (N' ⊓ Nᗮ) k - ζ • k)
    rw [map_sub, map_smul, gapQuot_comp hN hN' hle]
  rw [← Function.Bijective.of_comp_iff B (gapQuot hN.1 hle).bijective, h1,
    Function.Bijective.of_comp_iff' (gapQuot hN.1 hle).bijective]

end GapSpec
end FinInv
