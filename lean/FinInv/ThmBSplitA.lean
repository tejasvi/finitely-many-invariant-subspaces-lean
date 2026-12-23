import FinInv.ThmB0
import FinInv.NecA

/-!
# Theorem B, necessity, `SplitHyp`: one-dimensional gaps and labels

* `finrank_gap_eq_one_iff`: for closed `N ≤ N'` in a Hilbert space, the gap `N' ⊖ N` is one-dimensional iff there is
  `v ∈ N' ∖ N` with `N' ⊆ N + ℂ v`. This form of "one-dimensional gap" makes no reference to orthogonality, so it can
  be compared between `H` and a closed subspace that is not orthogonally complemented in the decomposition.
* `isGapLabel_unique`: the label of a cover is determined by the conditions in `IsGapLabel`: if two pairs satisfy the
  same conditions for every `μ`, their labels agree.
-/

namespace FinInv
namespace ThmBSplit

open ISP

section Gap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For closed `N ≤ N'`, `N' ⊖ N` is one-dimensional iff `N' ⊆ N + ℂ v` for some `v ∈ N' ∖ N`. -/
theorem finrank_gap_eq_one_iff {N N' : Submodule ℂ E} (hN : IsClosed (N : Set E)) (hle : N ≤ N') :
    Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1 ↔ ∃ v ∈ N', v ∉ N ∧ ∀ x ∈ N', ∃ c : ℂ, x - c • v ∈ N := by
  have : CompleteSpace ↥N := hN.completeSpace_coe
  have hbot : ∀ z : E, z ∈ N → z ∈ Nᗮ → z = 0 := fun z h1 h2 =>
    (Submodule.eq_bot_iff _).1 (Submodule.inf_orthogonal_eq_bot N) z (Submodule.mem_inf.2 ⟨h1, h2⟩)
  constructor
  · intro h
    obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.1 h
    have hwN' : (w : E) ∈ N' := (Submodule.mem_inf.1 w.2).1
    have hwo : (w : E) ∈ Nᗮ := (Submodule.mem_inf.1 w.2).2
    refine ⟨(w : E), hwN', fun hwN => hw0 (Subtype.ext (hbot _ hwN hwo)), fun x hx => ?_⟩
    have hp : N.starProjection x ∈ N := N.starProjection_apply_mem x
    have hq : x - N.starProjection x ∈ N' ⊓ Nᗮ :=
      Submodule.mem_inf.2 ⟨N'.sub_mem hx (hle hp), N.sub_starProjection_mem_orthogonal x⟩
    obtain ⟨c, hc⟩ := hw ⟨_, hq⟩
    refine ⟨c, ?_⟩
    have hc' : c • (w : E) = x - N.starProjection x := congrArg Subtype.val hc
    rw [hc', sub_sub_cancel]
    exact hp
  · rintro ⟨v, hvN', hvN, hspan⟩
    have hpv : N.starProjection v ∈ N := N.starProjection_apply_mem v
    have hwN' : v - N.starProjection v ∈ N' := N'.sub_mem hvN' (hle hpv)
    have hwo : v - N.starProjection v ∈ Nᗮ := N.sub_starProjection_mem_orthogonal v
    have hw0 : v - N.starProjection v ≠ 0 := by
      intro h0
      apply hvN
      rw [sub_eq_zero.1 h0]
      exact hpv
    refine finrank_eq_one_iff'.2 ⟨⟨_, Submodule.mem_inf.2 ⟨hwN', hwo⟩⟩,
      fun h => hw0 (congrArg Subtype.val h), fun y => ?_⟩
    have hyN' : (y : E) ∈ N' := (Submodule.mem_inf.1 y.2).1
    have hyo : (y : E) ∈ Nᗮ := (Submodule.mem_inf.1 y.2).2
    obtain ⟨c, hc⟩ := hspan y hyN'
    refine ⟨c, Subtype.ext ?_⟩
    show c • (v - N.starProjection v) = (y : E)
    have h1 : (y : E) - c • (v - N.starProjection v) ∈ N := by
      have e1 : (y : E) - c • (v - N.starProjection v) = ((y : E) - c • v) + c • N.starProjection v := by
        rw [smul_sub]
        abel
      rw [e1]
      exact N.add_mem hc (N.smul_mem c hpv)
    have h2 : (y : E) - c • (v - N.starProjection v) ∈ Nᗮ := Nᗮ.sub_mem hyo (Nᗮ.smul_mem c hwo)
    exact (sub_eq_zero.1 (hbot _ h1 h2)).symm

end Gap

section Label

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- The label of a cover is determined by the conditions in `IsGapLabel`. -/
theorem isGapLabel_unique {T : E →L[ℂ] E} {T' : F →L[ℂ] F} {N N' : Submodule ℂ E} {K K' : Submodule ℂ F}
    {l l' : WithTop ℂ}
    (hiff : ∀ μ : ℂ, (Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1 ∧ ∀ x ∈ N', T x - μ • x ∈ N) ↔
      (Module.finrank ℂ ↥(K' ⊓ Kᗮ) = 1 ∧ ∀ x ∈ K', T' x - μ • x ∈ K))
    (h : IsGapLabel T N N' l) (h' : IsGapLabel T' K K' l') : l = l' := by
  rcases l with _ | μ
  · rcases l' with _ | μ'
    · rfl
    · exact absurd ((h μ').2 ((hiff μ').2 ((h' μ').1 rfl))) WithTop.top_ne_coe
  · exact ((h' μ).2 ((hiff μ).1 ((h μ).1 rfl))).symm

end Label

end ThmBSplit
end FinInv
