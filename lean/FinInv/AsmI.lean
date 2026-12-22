import FinInv.Spec

/-!
# Theorem A, sufficiency: labels of covers

`IsGapLabel T N N' l` from the dimension of the gap `N' ⊓ Nᗮ = N' ⊖ N` and the action of `T`:
* `isGapLabel_coe`: if the gap is one-dimensional and `(T − μ)N' ⊆ N`, the label is `μ` (the eigenvalue is unique:
  `(ν − μ)x ∈ N` for all `x ∈ N'` and `μ ≠ ν` would give `N' ⊆ N`);
* `isGapLabel_top`: if the gap is not one-dimensional, the label is `∞`; in particular if it is infinite-dimensional
  (`isGapLabel_top_of_not_fd`);
* `HasDim` (of the Lean record of "Attainable lattices after a counterexample to the invariant subspace problem")
  versions: `isGapLabel_of_hasDim_one`, `isGapLabel_of_hasDim_top`.
-/

namespace FinInv
namespace Asm

open ISP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isGapLabel_coe {T : H →L[ℂ] H} {N N' : Submodule ℂ H} {μ : ℂ}
    (h1 : Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1) (h2 : ∀ x ∈ N', T x - μ • x ∈ N) : IsGapLabel T N N' (μ : WithTop ℂ) := by
  intro ν
  constructor
  · intro h
    have hμν : μ = ν := WithTop.coe_inj.1 h
    subst hμν
    exact ⟨h1, h2⟩
  · rintro ⟨-, hν⟩
    by_contra hne
    have hμν : μ ≠ ν := fun h => hne (by rw [h])
    have hle : N' ≤ N := fun x hx => by
      have hsub : (ν - μ) • x ∈ N := by
        have := N.sub_mem (h2 x hx) (hν x hx)
        rwa [show T x - μ • x - (T x - ν • x) = (ν - μ) • x by rw [sub_smul]; abel] at this
      have hne0 : ν - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμν)
      have := N.smul_mem (ν - μ)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at this
    have hbot : N' ⊓ Nᗮ = ⊥ := by
      apply eq_bot_iff.2
      calc N' ⊓ Nᗮ ≤ N ⊓ Nᗮ := inf_le_inf_right _ hle
        _ = ⊥ := Submodule.inf_orthogonal_eq_bot N
    rw [hbot, finrank_bot] at h1
    exact zero_ne_one h1

theorem isGapLabel_coe' {T : H →L[ℂ] H} {N N' : Submodule ℂ H} {μ : ℂ}
    (h1 : Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1) (h2 : ∀ x ∈ N', (T - μ • (1 : H →L[ℂ] H)) x ∈ N) :
    IsGapLabel T N N' (μ : WithTop ℂ) :=
  isGapLabel_coe h1 fun x hx => by simpa using h2 x hx

theorem isGapLabel_top {T : H →L[ℂ] H} {N N' : Submodule ℂ H} (h : Module.finrank ℂ ↥(N' ⊓ Nᗮ) ≠ 1) :
    IsGapLabel T N N' ⊤ := fun _ =>
  ⟨fun h' => absurd h' WithTop.top_ne_coe, fun h' => absurd h'.1 h⟩

theorem isGapLabel_top_of_not_fd {T : H →L[ℂ] H} {N N' : Submodule ℂ H}
    (h : ¬ FiniteDimensional ℂ ↥(N' ⊓ Nᗮ)) : IsGapLabel T N N' ⊤ :=
  isGapLabel_top fun h1 => h (Module.finite_of_finrank_eq_succ h1)

theorem isGapLabel_of_hasDim_top {T : H →L[ℂ] H} {N N' : Submodule ℂ H} (h : HasDim (N' ⊓ Nᗮ) ⊤) :
    IsGapLabel T N N' ⊤ := by
  rcases h with ⟨-, h⟩ | ⟨n, hn, -, -⟩
  · exact isGapLabel_top_of_not_fd h
  · exact absurd hn.symm (ENat.natCast_ne_top n)

theorem finrank_of_hasDim_one {N : Submodule ℂ H} (h : HasDim N 1) : Module.finrank ℂ ↥N = 1 := by
  rcases h with ⟨h, -⟩ | ⟨n, hn, -, hr⟩
  · exact absurd h (ENat.one_ne_top)
  · rw [hr]
    exact_mod_cast hn.symm

theorem isGapLabel_of_hasDim_one {T : H →L[ℂ] H} {N N' : Submodule ℂ H} {μ : ℂ} (h1 : HasDim (N' ⊓ Nᗮ) 1)
    (h2 : ∀ x ∈ N', T x - μ • x ∈ N) : IsGapLabel T N N' (μ : WithTop ℂ) :=
  isGapLabel_coe (finrank_of_hasDim_one h1) h2

/-- The label of a cover is determined by `IsGapLabel`. -/
theorem IsGapLabel.unique {T : H →L[ℂ] H} {N N' : Submodule ℂ H} {l l' : WithTop ℂ} (h : IsGapLabel T N N' l)
    (h' : IsGapLabel T N N' l') : l = l' := by
  induction l using WithTop.recTopCoe with
  | top =>
    induction l' using WithTop.recTopCoe with
    | top => rfl
    | coe b => exact absurd ((h b).2 ((h' b).1 rfl)) WithTop.top_ne_coe
  | coe a => exact ((h' a).2 ((h a).1 rfl)).symm

end Asm
end FinInv
