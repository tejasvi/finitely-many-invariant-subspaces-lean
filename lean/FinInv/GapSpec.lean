import FinInv.SpecGapSpec
import FinInv.RieszMain
import FinInv.OpC

/-!
# The spectra of the gaps

The statements are in `FinInv/SpecGapSpec.lean`.

* `sub_proj_mem_gap`, `proj_zero`: for closed `N ⊆ N'` and the projection `P` onto the gap `N' ⊖ N`, `x - P x ∈ N` for
  `x ∈ N'`, and `P` vanishes on `N`.
* `notMem_gapSpec`: if `(T - ζ) N = N` and `(T - ζ) N' = N'` for an injective `T - ζ`, then `ζ` is not in the spectrum
  of the compression to `N' ⊖ N`. By (2.1) this applies to `ζ ∉ σ(T)`.
* `step_up`: conversely, if `T - ζ` maps `N` bijectively onto itself and `ζ` is not in the spectrum of the compression,
  then `T - ζ` maps `N'` bijectively onto itself. Along a maximal chain this gives `gapspec_chain`.
* `not_split`: a set `σ(T)` that is the union of two disjoint nonempty closed sets gives a Riesz projection `P`
  (`Riesz.exists_riesz_projection`), and `ran P`, `ker P` are closed invariant subspaces, neither of which contains the
  other. So the spectrum of a transitive operator is connected (`isConnected_of_transitive`); the compressions to the
  gaps are transitive. And if `Lat T` is a chain, `σ(T)` has no such decomposition; this gives `gapspec_three`. The
  paper uses for this a similarity theorem ([Ros56] there) in place of the Riesz projection. The proof does not use that
  the two gaps are infinite-dimensional.
-/

namespace FinInv

open ISP

universe u

set_option linter.unusedSectionVars false

namespace GapSpec

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
  {N N' : Submodule ℂ H}

theorem isClosed_gap (hN' : IsClosed (N' : Set H)) : IsClosed ((N' ⊓ Nᗮ : Submodule ℂ H) : Set H) := by
  rw [Submodule.coe_inf]
  exact hN'.inter (Submodule.isClosed_orthogonal N)

theorem hasProj (hN' : IsClosed (N' : Set H)) : (N' ⊓ Nᗮ).HasOrthogonalProjection := by
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hN').completeSpace_coe
  infer_instance

theorem gapSpec_eq [h : (N' ⊓ Nᗮ).HasOrthogonalProjection] :
    gapSpec T N N' = spectrum ℂ (compression T (N' ⊓ Nᗮ)) := by
  unfold gapSpec
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- The projection onto the gap vanishes on `N`. -/
theorem proj_zero [(N' ⊓ Nᗮ).HasOrthogonalProjection] {x : H} (hx : x ∈ N) :
    (N' ⊓ Nᗮ).orthogonalProjectionOnto x = 0 :=
  Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    ((Submodule.mem_orthogonal _ _).2 fun _ hu => Submodule.inner_left_of_mem_orthogonal hx hu.2)

/-- `x - P x ∈ N` for `x ∈ N'`, where `P` is the projection onto the gap. -/
theorem sub_proj_mem_gap (hN : IsClosed (N : Set H)) (hle : N ≤ N') [(N' ⊓ Nᗮ).HasOrthogonalProjection] {x : H}
    (hx : x ∈ N') : x - ((N' ⊓ Nᗮ).orthogonalProjectionOnto x : H) ∈ N := by
  have : CompleteSpace N := hN.completeSpace_coe
  obtain ⟨n, hn, k, hk, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := N) x
  have hk' : k ∈ N' ⊓ Nᗮ := ⟨by simpa using N'.sub_mem hx (hle hn), hk⟩
  have h1 : (N' ⊓ Nᗮ).orthogonalProjectionOnto (n + k) = ⟨k, hk'⟩ := by
    rw [map_add, proj_zero hn, zero_add]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨k, hk'⟩ : ↥(N' ⊓ Nᗮ))
  rw [h1, add_sub_cancel_right]
  exact hn

/-- `T - ζ` maps `W` bijectively onto itself. -/
def Bij (T : H →L[ℂ] H) (ζ : ℂ) (W : Submodule ℂ H) : Prop :=
  (∀ x ∈ W, T x - ζ • x ∈ W) ∧ (∀ x ∈ W, T x - ζ • x = 0 → x = 0) ∧ ∀ y ∈ W, ∃ x ∈ W, T x - ζ • x = y

theorem comp_apply [(N' ⊓ Nᗮ).HasOrthogonalProjection] (ζ : ℂ) (y : ↥(N' ⊓ Nᗮ)) :
    (compression T (N' ⊓ Nᗮ) - ζ • (1 : ↥(N' ⊓ Nᗮ) →L[ℂ] ↥(N' ⊓ Nᗮ))) y =
      (N' ⊓ Nᗮ).orthogonalProjectionOnto (T y - ζ • (y : H)) := by
  rw [map_sub, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

theorem notMem_gapSpec (hN : IsClosed (N : Set H)) (hN' : IsClosed (N' : Set H)) (hle : N ≤ N') {ζ : ℂ}
    (h1 : Bij T ζ N) (h2 : Bij T ζ N') : ζ ∉ gapSpec T N N' := by
  have := hasProj (N := N) hN'
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hN').completeSpace_coe
  rw [gapSpec_eq, Op.notMem_spectrum_iff, ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun k => ?_⟩
  · rw [comp_apply] at hy
    have h3 := sub_proj_mem_gap hN hle (h2.1 y y.2.1)
    rw [hy, Submodule.coe_zero, sub_zero] at h3
    obtain ⟨x, hx, hxy⟩ := h1.2.2 _ h3
    have h4 : (y : H) - x = 0 := by
      refine h2.2.1 _ (N'.sub_mem y.2.1 (hle hx)) ?_
      rw [map_sub, smul_sub, sub_sub_sub_comm, hxy, sub_self]
    have h5 : (y : H) ∈ N := by rwa [sub_eq_zero.1 h4]
    refine Subtype.ext ?_
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h5 y.2.2)
  · obtain ⟨x, hx, hxk⟩ := h2.2.2 k k.2.1
    refine ⟨(N' ⊓ Nᗮ).orthogonalProjectionOnto x, ?_⟩
    rw [comp_apply]
    set p : H := ((N' ⊓ Nᗮ).orthogonalProjectionOnto x : H) with hp
    have h3 : T p - ζ • p = k - (T (x - p) - ζ • (x - p)) := by
      rw [← hxk, map_sub, smul_sub]
      abel
    rw [h3, map_sub, proj_zero (h1.1 _ (sub_proj_mem_gap hN hle hx)), sub_zero,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem step_up (hN : IsClosed (N : Set H)) (hN' : N' ∈ Lat T) (hle : N ≤ N') {ζ : ℂ} (h1 : Bij T ζ N)
    (h2 : ζ ∉ gapSpec T N N') : Bij T ζ N' := by
  have := hasProj (N := N) hN'.1
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hN'.1).completeSpace_coe
  rw [gapSpec_eq, Op.notMem_spectrum_iff, ContinuousLinearMap.isUnit_iff_bijective] at h2
  have h0 : ∀ x ∈ N', T x - ζ • x ∈ N' := fun x hx => N'.sub_mem (hN'.2 x hx) (N'.smul_mem ζ hx)
  refine ⟨h0, fun x hx hx0 => ?_, fun y hy => ?_⟩
  · set p := (N' ⊓ Nᗮ).orthogonalProjectionOnto x with hp
    have hxp := sub_proj_mem_gap hN hle hx
    have h3 : p = 0 := h2.1 (by
      rw [map_zero, comp_apply]
      have h4 : T (p : H) - ζ • (p : H) = -(T (x - p) - ζ • (x - (p : H))) := by
        rw [map_sub, smul_sub, sub_sub_sub_comm, hx0, zero_sub, neg_neg]
      rw [h4, map_neg, proj_zero (h1.1 _ hxp), neg_zero])
    rw [← hp, h3, Submodule.coe_zero, sub_zero] at hxp
    exact h1.2.1 x hxp hx0
  · obtain ⟨k, hk⟩ := h2.2 ((N' ⊓ Nᗮ).orthogonalProjectionOnto y)
    rw [comp_apply] at hk
    have h3 := sub_proj_mem_gap hN hle (N'.sub_mem hy (h0 k k.2.1))
    rw [map_sub, hk, sub_self, Submodule.coe_zero, sub_zero] at h3
    obtain ⟨n, hn, hn'⟩ := h1.2.2 _ h3
    refine ⟨k + n, N'.add_mem k.2.1 (hle hn), ?_⟩
    rw [map_add, smul_add, add_sub_add_comm, hn', add_sub_cancel]

/-- For `ζ ∉ σ(T)` and finite `Lat T`, `T - ζ` maps every element of `Lat T` bijectively onto itself, by (2.1). -/
theorem bij_of_notMem (hfin : (Lat T).Finite) {ζ : ℂ} (hζ : ζ ∉ spectrum ℂ T) {W : Submodule ℂ H} (hW : W ∈ Lat T) :
    Bij T ζ W := by
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.1 (Op.notMem_spectrum_iff.1 hζ)).1
  refine ⟨fun x hx => W.sub_mem (hW.2 x hx) (W.smul_mem ζ hx), fun x _ hx => hinj ?_, fun y hy => ?_⟩
  · rw [map_zero]
    exact hx
  · rw [← eq_res H T hfin ζ hζ W hW] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hx, hxy⟩

theorem spectrum_eq_union (hfin : (Lat T).Finite) (n : ℕ) (c : ℕ → Submodule ℂ H) (h0 : c 0 = ⊥) (hn : c n = ⊤)
    (hc : ∀ i < n, IsCoverIn T (c i) (c (i + 1))) :
    spectrum ℂ T = ⋃ i ∈ Finset.range n, gapSpec T (c i) (c (i + 1)) := by
  refine Set.Subset.antisymm (fun ζ hζ => ?_) (Set.iUnion₂_subset fun i hi ζ hζ => ?_)
  · by_contra hcon
    simp only [Set.mem_iUnion, not_exists] at hcon
    have key : ∀ i ≤ n, Bij T ζ (c i) := fun i => by
      induction i with
      | zero =>
        intro _
        rw [h0]
        refine ⟨fun x hx => ?_, fun x hx _ => (Submodule.mem_bot ℂ).1 hx, fun y hy => ⟨y, hy, ?_⟩⟩
        · rw [(Submodule.mem_bot ℂ).1 hx, map_zero, smul_zero, sub_zero]
          exact Submodule.zero_mem _
        · rw [(Submodule.mem_bot ℂ).1 hy, map_zero, smul_zero, sub_zero]
      | succ i ih =>
        intro hi
        have h1 := hc i hi
        exact step_up h1.1.1 h1.2.1 h1.2.2.1.le (ih (Nat.le_of_succ_le hi)) (hcon i (Finset.mem_range.2 hi))
    have h1 := key n le_rfl
    rw [hn] at h1
    refine Op.notMem_spectrum_iff.2 (ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, fun y => ?_⟩) hζ
    · exact (injective_iff_map_eq_zero _).2 fun x hx => h1.2.1 x Submodule.mem_top hx
    · obtain ⟨x, -, hx⟩ := h1.2.2 y Submodule.mem_top
      exact ⟨x, hx⟩
  · by_contra h
    have h1 := hc i (Finset.mem_range.1 hi)
    exact notMem_gapSpec h1.1.1 h1.2.1.1 h1.2.2.1.le (bij_of_notMem hfin h h1.1) (bij_of_notMem hfin h h1.2.1) hζ

/-- If `σ(T)` is the union of two disjoint nonempty closed sets, `Lat T` has two incomparable elements. -/
theorem not_split {K₁ K₂ : Set ℂ} (h1 : K₁.Nonempty) (h2 : K₂.Nonempty) (hc1 : IsClosed K₁) (hc2 : IsClosed K₂)
    (hd : Disjoint K₁ K₂) (hs : spectrum ℂ T = K₁ ∪ K₂) : ∃ W ∈ Lat T, ∃ W' ∈ Lat T, ¬ W ≤ W' ∧ ¬ W' ≤ W := by
  obtain ⟨P, hP, hPT, ⟨T₁, -, hT₁⟩, T₂, -, hT₂⟩ := Riesz.exists_riesz_projection T hc1 hc2 hd hs
  have hPP : ∀ x, P (P x) = P x := fun x => DFunLike.congr_fun hP x
  have hPT' : ∀ x, P (T x) = T (P x) := fun x => DFunLike.congr_fun hPT x
  have hran : ∀ x, x ∈ LinearMap.range (P : H →ₗ[ℂ] H) ↔ P x = x := fun x =>
    ⟨by rintro ⟨y, rfl⟩; exact hPP y, fun h => ⟨x, h⟩⟩
  have hker : ∀ x, x ∈ LinearMap.ker (P : H →ₗ[ℂ] H) ↔ P x = 0 := fun x => LinearMap.mem_ker
  refine ⟨LinearMap.range (P : H →ₗ[ℂ] H), ⟨?_, fun x hx => ?_⟩, LinearMap.ker (P : H →ₗ[ℂ] H),
    ⟨P.isClosed_ker, fun x hx => ?_⟩, fun hle => ?_, fun hle => ?_⟩
  · have h3 : ((LinearMap.range (P : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) = {x | P x = x} := Set.ext hran
    rw [h3]
    exact isClosed_eq P.continuous continuous_id
  · rw [hran] at hx ⊢
    rw [hPT', hx]
  · rw [hker] at hx ⊢
    rw [hPT', hx, map_zero]
  · have h3 : ∀ x : ↥(LinearMap.range (P : H →ₗ[ℂ] H)), x = 0 := fun x =>
      Subtype.ext (((hran x).1 x.2).symm.trans ((hker x).1 (hle x.2)))
    have : Subsingleton ↥(LinearMap.range (P : H →ₗ[ℂ] H)) := ⟨fun x y => (h3 x).trans (h3 y).symm⟩
    rw [spectrum.of_subsingleton] at hT₁
    exact h1.ne_empty hT₁.symm
  · have h3 : ∀ x : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)), x = 0 := fun x =>
      Subtype.ext (((hran x).1 (hle x.2)).symm.trans ((hker x).1 x.2))
    have : Subsingleton ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) := ⟨fun x y => (h3 x).trans (h3 y).symm⟩
    rw [spectrum.of_subsingleton] at hT₂
    exact h2.ne_empty hT₂.symm

/-- The spectrum of an operator without nontrivial closed invariant subspaces is connected. -/
theorem isConnected_of_transitive [Nontrivial H] (hT : IsTransitive T) : IsConnected (spectrum ℂ T) := by
  refine ⟨spectrum.nonempty T, ?_⟩
  have hcl : IsClosed (spectrum ℂ T) := spectrum.isClosed T
  rw [isPreconnected_closed_iff]
  intro K₁ K₂ hK₁ hK₂ hsub ⟨z₁, hz₁, hz₁'⟩ ⟨z₂, hz₂, hz₂'⟩
  by_contra hne
  obtain ⟨W, hW, W', hW', h1, h2⟩ := not_split (T := T) (K₁ := spectrum ℂ T ∩ K₁) (K₂ := spectrum ℂ T ∩ K₂)
    ⟨z₁, hz₁, hz₁'⟩ ⟨z₂, hz₂, hz₂'⟩ (hcl.inter hK₁) (hcl.inter hK₂)
    (Set.disjoint_left.2 fun z hz hz' => hne ⟨z, hz.1, hz.2, hz'.2⟩)
    (by rw [← Set.inter_union_distrib_left]; exact (Set.inter_eq_left.2 hsub).symm)
  unfold IsTransitive at hT
  rw [hT] at hW hW'
  rcases hW with rfl | rfl
  · exact h1 bot_le
  · exact h2 le_top

theorem isClosed_spectrum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (S : K →L[ℂ] K) :
    IsClosed (spectrum ℂ S) := spectrum.isClosed S

theorem isClosed_gapSpec (hN' : IsClosed (N' : Set H)) : IsClosed (gapSpec T N N') := by
  have := hasProj (N := N) hN'
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hN').completeSpace_coe
  rw [gapSpec_eq]
  exact isClosed_spectrum _

theorem isConnected_gapSpec (hc : IsCoverIn T N N') : IsConnected (gapSpec T N N') := by
  have := hasProj (N := N) hc.2.1.1
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hc.2.1.1).completeSpace_coe
  rw [gapSpec_eq]
  have hne : (N' ⊓ Nᗮ) ≠ ⊥ := fun h => by
    refine not_le_of_gt hc.2.2.1 fun x hx => ?_
    have h1 := sub_proj_mem_gap hc.1.1 hc.2.2.1.le hx
    have h2 : ((N' ⊓ Nᗮ).orthogonalProjectionOnto x : H) = 0 := by
      have h3 := ((N' ⊓ Nᗮ).orthogonalProjectionOnto x).2
      exact (Submodule.mem_bot ℂ).1 (h.le h3)
    rwa [h2, sub_zero] at h1
  have : Nontrivial ↥(N' ⊓ Nᗮ) := Submodule.nontrivial_iff_ne_bot.2 hne
  exact isConnected_of_transitive (gaps_b_transitive hc rfl)

end GapSpec

/-- **Remark 6.2**, second part. -/
theorem gapspec_chain : stmt_gapspec_chain.{u} := by
  intro H _ _ _ T hfin n c h0 hn hc
  exact ⟨GapSpec.spectrum_eq_union hfin n c h0 hn hc, fun i hi => GapSpec.isConnected_gapSpec (hc i hi)⟩

/-- The remark in Question 8.1. -/
theorem gapspec_three : stmt_gapspec_three.{u} := by
  intro H _ _ _ T N h1 h2 hL _ _
  have m0 : (⊥ : Submodule ℂ H) ∈ Lat T := by rw [hL]; exact Or.inl rfl
  have m1 : N ∈ Lat T := by rw [hL]; exact Or.inr (Or.inl rfl)
  have m2 : (⊤ : Submodule ℂ H) ∈ Lat T := by rw [hL]; exact Or.inr (Or.inr rfl)
  have hcov1 : IsCoverIn T ⊥ N := ⟨m0, m1, h1, fun L hLL _ hLN => by
    rw [hL] at hLL
    rcases hLL with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hLN (not_le_of_gt h2)⟩
  have hcov2 : IsCoverIn T N ⊤ := ⟨m1, m2, h2, fun L hLL hNL _ => by
    rw [hL] at hLL
    rcases hLL with rfl | rfl | rfl
    · exact absurd hNL (not_le_of_gt h1)
    · exact Or.inl rfl
    · exact Or.inr rfl⟩
  have hfin : (Lat T).Finite := by
    rw [hL]
    exact Set.toFinite _
  let c : ℕ → Submodule ℂ H := fun i => if i = 0 then ⊥ else if i = 1 then N else ⊤
  have hs : spectrum ℂ T = gapSpec T ⊥ N ∪ gapSpec T N ⊤ := by
    rw [GapSpec.spectrum_eq_union hfin 2 c rfl rfl (fun i hi => by
      rcases i with _ | _ | i
      · exact hcov1
      · exact hcov2
      · omega)]
    ext z
    simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hz⟩
      rcases i with _ | _ | i
      · exact Or.inl hz
      · exact Or.inr hz
      · omega
    · rintro (hz | hz)
      · exact ⟨0, by omega, hz⟩
      · exact ⟨1, by omega, hz⟩
  by_contra hne
  obtain ⟨W, hW, W', hW', h3, h4⟩ := GapSpec.not_split (GapSpec.isConnected_gapSpec hcov1).nonempty
    (GapSpec.isConnected_gapSpec hcov2).nonempty (GapSpec.isClosed_gapSpec m1.1)
    (GapSpec.isClosed_gapSpec m2.1)
    (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne)) hs
  rw [hL] at hW hW'
  rcases hW with rfl | rfl | rfl
  · exact h3 bot_le
  · rcases hW' with rfl | rfl | rfl
    · exact h4 bot_le
    · exact h3 le_rfl
    · exact h3 le_top
  · exact h4 le_top

end FinInv
