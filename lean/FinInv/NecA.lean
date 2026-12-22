import FinInv.Spec
import ISP.CorNec

/-!
# Lemma 2.1 and the labelled lattice `LatL T`

* `lem_gaps` (**Lemma 2.1**). Let `N ⋖ N'` be a cover in `Lat T`. The compression of `T` to the gap
  `N' ⊖ N` has no nontrivial closed invariant subspace, and the gap has dimension one or is infinite-dimensional
  (`ISP.lem_gaps_b`). A one-dimensional gap is separable; an infinite-dimensional gap is the closed span of the orbit
  of any nonzero vector under the compression, so it is separable (`ISP.lem_gaps_a`). If the gap is one-dimensional,
  `T e ∈ N' = N ⊕ ℂe` for a spanning vector `e` gives `μ` with `(T − μ)N' ⊆ N`; if also `(T − ν)N' ⊆ N`, then
  `(ν − μ)v ∈ N` for `v ∈ N' ∖ N`, so `ν = μ`.
* If `Lat T` is finite, then `Lat T` is a finite lattice, with join the closed span of `N + K` and meet `N ∩ K`, and
  labelling each cover by the eigenvalue of its gap if the gap is one-dimensional and by `∞` otherwise gives
  `LatL T` (`latl_exists`).
-/

namespace FinInv

open ISP

universe u

namespace Nec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The covers of the ordered set `Lat T` are its covering pairs. -/
theorem covBy_iff_isCoverIn {T : H →L[ℂ] H} {a b : ↥(Lat T)} :
    a ⋖ b ↔ IsCoverIn T (a : Submodule ℂ H) b := by
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨a.2, b.2, Subtype.coe_lt_coe.2 hlt, fun L hL haL hLb => ?_⟩
    by_contra hne
    push Not at hne
    have h1 : a < ⟨L, hL⟩ := lt_of_le_of_ne haL fun h => hne.1 (congrArg Subtype.val h).symm
    have h2 : (⟨L, hL⟩ : ↥(Lat T)) < b := lt_of_le_of_ne hLb fun h => hne.2 (congrArg Subtype.val h)
    exact hno h1 h2
  · rintro ⟨-, -, hlt, hc⟩
    refine ⟨Subtype.coe_lt_coe.1 hlt, fun c hac hcb => ?_⟩
    rcases hc c c.2 hac.le hcb.le with h | h
    · exact hac.ne' (Subtype.ext h)
    · exact hcb.ne (Subtype.ext h)

end Nec

/-- **Lemma 2.1** (`lem:gaps`). -/
theorem lem_gaps : stmt_lem_gaps.{u} := by
  intro H _ _ _ T N N' hcov
  have hcl : IsClosed ((N' ⊓ Nᗮ : Submodule ℂ H) : Set H) := by
    rw [Submodule.coe_inf]
    exact hcov.2.1.1.inter (Submodule.isClosed_orthogonal N)
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := hcl.completeSpace_coe
  have hb := lem_gaps_b H T N N' hcov
  refine ⟨?_, hb.2, fun h1 => ?_⟩
  · rcases hb.2 with h1 | hinf
    · have : FiniteDimensional ℂ ↥(N' ⊓ Nᗮ) := Module.finite_of_finrank_eq_succ h1
      have : ProperSpace ↥(N' ⊓ Nᗮ) := FiniteDimensional.proper ℂ _
      infer_instance
    · have h2 : (2 : Cardinal) ≤ Module.rank ℂ ↥(N' ⊓ Nᗮ) :=
        (Cardinal.ofNat_le_aleph0 : (2 : Cardinal) ≤ Cardinal.aleph0).trans
          (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h))
      exact (lem_gaps_a ↥(N' ⊓ Nᗮ) (compression T (N' ⊓ Nᗮ)) hb.1 h2).2.2.2.2
  · obtain ⟨μ, hμ⟩ := CorNecProof.exists_eigenvalue ⟨hcov, h1⟩
    refine ⟨μ, hμ.2, fun ν hν => ?_⟩
    obtain ⟨v, hvN', hvN⟩ := IsConcreteLE.exists_of_lt hcov.2.2.1
    by_contra hne
    apply hvN
    have hmem : (ν - μ) • v ∈ N := by
      have e1 : (ν - μ) • v = (T v - μ • v) - (T v - ν • v) := by
        rw [sub_smul]
        abel
      rw [e1]
      exact N.sub_mem (hμ.2 v hvN') (hν v hvN')
    have h2 := N.smul_mem (ν - μ)⁻¹ hmem
    rwa [inv_smul_smul₀ (sub_ne_zero.2 hne)] at h2

namespace Nec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Classical in
/-- The label of `N ⋖ N'` in `LatL T`: the unique `μ` with `(T − μ)N' ⊆ N` if the gap `N' ⊖ N` is one-dimensional,
and `∞` otherwise. -/
noncomputable def gapLabel (T : H →L[ℂ] H) (N N' : Submodule ℂ H) : WithTop ℂ :=
  if h : ∃ μ : ℂ, Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1 ∧ ∀ x ∈ N', T x - μ • x ∈ N then
    ((Classical.choose h : ℂ) : WithTop ℂ)
  else ⊤

theorem isGapLabel_gapLabel [CompleteSpace H] {T : H →L[ℂ] H} {N N' : Submodule ℂ H}
    (hcov : IsCoverIn T N N') : IsGapLabel T N N' (gapLabel T N N') := by
  intro μ
  unfold gapLabel
  split_ifs with h
  · rw [WithTop.coe_eq_coe]
    refine ⟨fun he => ?_, fun hμ => ?_⟩
    · rw [← he]
      exact Classical.choose_spec h
    · exact ((lem_gaps H T N N' hcov).2.2 hμ.1).unique (Classical.choose_spec h).2 hμ.2
  · exact ⟨fun he => absurd he WithTop.top_ne_coe, fun hμ => absurd ⟨μ, hμ⟩ h⟩

/-- `Lat T` is a lattice: the join of `N` and `K` is the closed span of `N + K`, the meet is `N ∩ K`. -/
@[instance_reducible]
noncomputable def latLattice (T : H →L[ℂ] H) : Lattice ↥(Lat T) where
  __ := (inferInstance : PartialOrder ↥(Lat T))
  sup a b := ⟨latSup a b, CorNecProof.latSup_mem_Lat a.2 b.2⟩
  le_sup_left a b := CorNecProof.le_latSup_left (a : Submodule ℂ H) b
  le_sup_right a b := CorNecProof.le_latSup_right (a : Submodule ℂ H) b
  sup_le a b c hac hbc :=
    (show latSup (a : Submodule ℂ H) b ≤ c from CorNecProof.latSup_le c.2.1 hac hbc)
  inf a b := ⟨(a : Submodule ℂ H) ⊓ b, CorNecProof.inf_mem_Lat a.2 b.2⟩
  inf_le_left a b := (inf_le_left : (a : Submodule ℂ H) ⊓ b ≤ a)
  inf_le_right a b := (inf_le_right : (a : Submodule ℂ H) ⊓ b ≤ b)
  le_inf a b c hab hac := (le_inf hab hac : (a : Submodule ℂ H) ≤ (b : Submodule ℂ H) ⊓ c)

end Nec

open Nec in
/-- If `Lat T` is finite, then it is a finite lattice carrying the labelling `LatL T`. -/
theorem latl_exists : stmt_latl_exists.{u} := by
  intro H _ _ _ T hfin
  let instL : Lattice ↥(Lat T) := latLattice T
  let instB : BoundedOrder ↥(Lat T) :=
    { top := ⟨⊤, GraphCrit.top_mem_Lat T⟩
      le_top := fun a => (le_top : (a : Submodule ℂ H) ≤ ⊤)
      bot := ⟨⊥, GraphCrit.bot_mem_Lat T⟩
      bot_le := fun a => (bot_le : ⊥ ≤ (a : Submodule ℂ H)) }
  refine ⟨↥(Lat T), instL, instB, hfin.fintype,
    fun x y => gapLabel T x y, ⟨Equiv.refl _, Iff.rfl⟩, fun x y hxy => ?_⟩
  exact isGapLabel_gapLabel (covBy_iff_isCoverIn.1 hxy)

end FinInv
