import ISP.Spec3

/-!
# Proposition 5.2: common lemmas

* Coordinates on `H₁ ⊕ H₂ = WithLp 2 (H₁ × H₂)`, the subspaces `L₁ ⊕ L₂` (`prodSub`) and the sums
  `K_S = ⊕_{q ∈ S} K_q` (`sumSub`). For the families `botFam` and `topFam` of Proposition 5.2,
  `K_S` is `ℂ ⊕ K_{S ∩ Q}` when the new least element lies in `S`, and `K_{S ∩ Q} ⊕ 0` when the new
  greatest element does not lie in `S`.
* Quasinilpotence. If `spectralRadius R = 0`, then `‖R^n‖ ≤ δ^n` eventually for every `δ > 0`
  (Gelfand's formula); conversely `spectralRadius T ≤ ‖T^{n+1}‖^{1/(n+1)}`. Hence an operator `T`
  with `‖T^{m+1}‖ ≤ c ‖R^m‖` for all `m` is quasinilpotent when `R` is.
* Existence of the vectors of Proposition 5.2. Let `L` be a nonzero closed subspace invariant
  under `A^*`, with `A^*` quasinilpotent. If `L.map A + L^⊥` were the whole space, the open mapping
  theorem (for `(g, w) ↦ A P_L g + P_{L^⊥} w`) would give `C` such that every `u ∈ L` is
  `A g + w` with `g ∈ L`, `‖g‖ ≤ C ‖u‖`, `w ⊥ L`; then `‖u‖² = ⟨u, A g⟩ = ⟨A^* u, g⟩` gives
  `‖u‖ ≤ C ‖A^* u‖`, so `‖u‖ ≤ C^m ‖(A^*)^m‖ ‖u‖` for all `m`, which contradicts quasinilpotence.
  Since a complex vector space is not a finite union of proper subspaces, a vector avoiding
  finitely many such subspaces exists.
-/

namespace ISP

open scoped InnerProductSpace ENNReal NNReal

namespace AddTopAux

/-! ### Coordinates on `H₁ ⊕ H₂` -/

theorem ext_fst_snd {H₁ H₂ : Type*} {z w : WithLp 2 (H₁ × H₂)} (h1 : z.fst = w.fst)
    (h2 : z.snd = w.snd) : z = w := by
  have h : WithLp.ofLp z = WithLp.ofLp w := Prod.ext h1 h2
  exact WithLp.ofLp_injective 2 h

section Coord

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The inclusion `u ↦ (u, 0)`. -/
noncomputable def inl₁ : H₁ →ₗ[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.toLinearMap ∘ₗ LinearMap.inl ℂ H₁ H₂

/-- The inclusion `v ↦ (0, v)`. -/
noncomputable def inr₂ : H₂ →ₗ[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.toLinearMap ∘ₗ LinearMap.inr ℂ H₁ H₂

theorem inl₁_apply (u : H₁) : (inl₁ u : WithLp 2 (H₁ × H₂)) = WithLp.toLp 2 (u, 0) := rfl

theorem inr₂_apply (v : H₂) : (inr₂ v : WithLp 2 (H₁ × H₂)) = WithLp.toLp 2 (0, v) := rfl

theorem continuous_inl₁ : Continuous (inl₁ : H₁ →ₗ[ℂ] WithLp 2 (H₁ × H₂)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

theorem continuous_inr₂ : Continuous (inr₂ : H₂ →ₗ[ℂ] WithLp 2 (H₁ × H₂)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

theorem continuous_fst' : Continuous (fun z : WithLp 2 (H₁ × H₂) => z.fst) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).continuous

theorem continuous_snd' : Continuous (fun z : WithLp 2 (H₁ × H₂) => z.snd) :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).continuous

/-- `z = (z₁, 0) + (0, z₂)`. -/
theorem decomp (z : WithLp 2 (H₁ × H₂)) : z = inl₁ z.fst + inr₂ z.snd :=
  ext_fst_snd (by simp [inl₁_apply, inr₂_apply]) (by simp [inl₁_apply, inr₂_apply])

theorem mem_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} {z : WithLp 2 (H₁ × H₂)} :
    z ∈ prodSub L₁ L₂ ↔ z.fst ∈ L₁ ∧ z.snd ∈ L₂ := Iff.rfl

theorem mem_firstSummand {z : WithLp 2 (H₁ × H₂)} :
    z ∈ (firstSummand : Submodule ℂ (WithLp 2 (H₁ × H₂))) ↔ z.snd = 0 := Iff.rfl

theorem inl₁_mem_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} {u : H₁} (hu : u ∈ L₁) :
    (inl₁ u : WithLp 2 (H₁ × H₂)) ∈ prodSub L₁ L₂ :=
  mem_prodSub.2 ⟨hu, L₂.zero_mem⟩

theorem inr₂_mem_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} {v : H₂} (hv : v ∈ L₂) :
    (inr₂ v : WithLp 2 (H₁ × H₂)) ∈ prodSub L₁ L₂ :=
  mem_prodSub.2 ⟨L₁.zero_mem, hv⟩

theorem firstSummand_eq :
    (firstSummand : Submodule ℂ (WithLp 2 (H₁ × H₂))) = prodSub ⊤ ⊥ := by
  ext z
  rw [mem_firstSummand, mem_prodSub, Submodule.mem_bot]
  exact ⟨fun h => ⟨Submodule.mem_top, h⟩, fun h => h.2⟩

theorem prodSub_mono {L₁ L₁' : Submodule ℂ H₁} {L₂ L₂' : Submodule ℂ H₂} (h₁ : L₁ ≤ L₁')
    (h₂ : L₂ ≤ L₂') : prodSub L₁ L₂ ≤ prodSub L₁' L₂' :=
  fun _ hz => mem_prodSub.2 ⟨h₁ (mem_prodSub.1 hz).1, h₂ (mem_prodSub.1 hz).2⟩

theorem prodSub_top_top : prodSub (⊤ : Submodule ℂ H₁) (⊤ : Submodule ℂ H₂) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_prodSub.2 ⟨Submodule.mem_top, Submodule.mem_top⟩

theorem isClosed_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂}
    (h₁ : IsClosed (L₁ : Set H₁)) (h₂ : IsClosed (L₂ : Set H₂)) :
    IsClosed (prodSub L₁ L₂ : Set (WithLp 2 (H₁ × H₂))) := by
  have e : (prodSub L₁ L₂ : Set (WithLp 2 (H₁ × H₂))) =
      (fun z : WithLp 2 (H₁ × H₂) => z.fst) ⁻¹' (L₁ : Set H₁) ∩
        (fun z : WithLp 2 (H₁ × H₂) => z.snd) ⁻¹' (L₂ : Set H₂) :=
    Set.ext fun _ => Iff.rfl
  rw [e]
  exact (h₁.preimage continuous_fst').inter (h₂.preimage continuous_snd')

theorem isOrtho_prodSub {L₁ L₁' : Submodule ℂ H₁} {L₂ L₂' : Submodule ℂ H₂} (h₁ : L₁ ⟂ L₁')
    (h₂ : L₂ ⟂ L₂') : prodSub L₁ L₂ ⟂ prodSub L₁' L₂' := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  show ⟪u.fst, v.fst⟫_ℂ + ⟪u.snd, v.snd⟫_ℂ = 0
  rw [h₁.inner_eq (mem_prodSub.1 hu).1 (mem_prodSub.1 hv).1,
    h₂.inner_eq (mem_prodSub.1 hu).2 (mem_prodSub.1 hv).2, add_zero]

theorem prodSub_ne_bot_of_left {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} (h : L₁ ≠ ⊥) :
    prodSub L₁ L₂ ≠ ⊥ := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  intro hb
  have hmem : (inl₁ u : WithLp 2 (H₁ × H₂)) ∈ prodSub L₁ L₂ := inl₁_mem_prodSub hu
  rw [hb, Submodule.mem_bot] at hmem
  apply hu0
  have h1 := congrArg WithLp.fst hmem
  rw [inl₁_apply, WithLp.toLp_fst, WithLp.zero_fst] at h1
  exact h1

theorem prodSub_ne_bot_of_right {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} (h : L₂ ≠ ⊥) :
    prodSub L₁ L₂ ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  intro hb
  have hmem : (inr₂ v : WithLp 2 (H₁ × H₂)) ∈ prodSub L₁ L₂ := inr₂_mem_prodSub hv
  rw [hb, Submodule.mem_bot] at hmem
  apply hv0
  have h1 := congrArg WithLp.snd hmem
  rw [inr₂_apply, WithLp.toLp_snd, WithLp.zero_snd] at h1
  exact h1

end Coord

/-! ### Invariant subspaces -/

section LatBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem isClosed_top_sub (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsClosed ((⊤ : Submodule ℂ E) : Set E) := by
  rw [Submodule.top_coe]
  exact isClosed_univ

theorem isClosed_bot_sub (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsClosed ((⊥ : Submodule ℂ E) : Set E) := by
  rw [Submodule.bot_coe]
  exact isClosed_singleton

theorem bot_mem_Lat (T : E →L[ℂ] E) : (⊥ : Submodule ℂ E) ∈ Lat T := by
  refine ⟨isClosed_bot_sub E, fun x hx => ?_⟩
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

theorem top_mem_Lat (T : E →L[ℂ] E) : (⊤ : Submodule ℂ E) ∈ Lat T :=
  ⟨isClosed_top_sub E, fun _ _ => Submodule.mem_top⟩

theorem hasOrthogonalProjection_of_isClosed [CompleteSpace E] {L : Submodule ℂ E}
    (hL : IsClosed (L : Set E)) : L.HasOrthogonalProjection :=
  have : CompleteSpace L := hL.completeSpace_coe
  inferInstance

/-- If `L` is `A`-invariant, then `L^⊥` is `A^*`-invariant. -/
theorem adjoint_mem_orthogonal [CompleteSpace E] {A : E →L[ℂ] E} {L : Submodule ℂ E}
    (hL : ∀ u ∈ L, A u ∈ L) {w : E} (hw : w ∈ Lᗮ) : ContinuousLinearMap.adjoint A w ∈ Lᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hw _ (hL u hu)

end LatBasic

/-! ### The subspaces `K_S` -/

section SumSub

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}

theorem sumSub_le_iff (F : ι → Submodule ℂ E) (S : Set ι) (M : Submodule ℂ E) :
    sumSub F S ≤ M ↔ ∀ i ∈ S, F i ≤ M :=
  iSup₂_le_iff

theorem le_sumSub (F : ι → Submodule ℂ E) {S : Set ι} {i : ι} (hi : i ∈ S) :
    F i ≤ sumSub F S :=
  le_iSup₂ (f := fun j (_ : j ∈ S) => F j) i hi

theorem sumSub_empty (F : ι → Submodule ℂ E) : sumSub F ∅ = ⊥ :=
  eq_bot_iff.2 ((sumSub_le_iff F ∅ ⊥).2 fun i hi => absurd hi (Set.notMem_empty i))

theorem sumSub_univ_eq (F : ι → Submodule ℂ E) : sumSub F Set.univ = ⨆ i, F i :=
  iSup_univ

theorem sumSub_eq_top (F : ι → Submodule ℂ E) (hF : ⨆ i, F i = ⊤) {S : Set ι}
    (hS : ∀ i, i ∈ S) : sumSub F S = ⊤ := by
  rw [eq_top_iff, ← hF]
  exact iSup_le fun i => le_sumSub F (hS i)

/-- To map `K_S` into `M` it suffices to map each `K_q`, `q ∈ S`, into `M`. -/
theorem map_mem_of_mem_sumSub {E' : Type*} [AddCommGroup E'] [Module ℂ E']
    (F : ι → Submodule ℂ E) (S : Set ι) (f : E →ₗ[ℂ] E') (M : Submodule ℂ E')
    (h : ∀ i ∈ S, ∀ u ∈ F i, f u ∈ M) {u : E} (hu : u ∈ sumSub F S) : f u ∈ M := by
  have hle : sumSub F S ≤ M.comap f := (sumSub_le_iff F S _).2 fun i hi v hv => h i hi v hv
  exact hle hu

theorem isOrtho_sumSub (F : ι → Submodule ℂ E) (hF : Pairwise fun i j => F i ⟂ F j)
    {S : Set ι} {i : ι} (hi : i ∉ S) : F i ⟂ sumSub F S :=
  Submodule.isOrtho_iSup_right.2 fun j => Submodule.isOrtho_iSup_right.2 fun hj =>
    hF fun h => hi (by rw [h]; exact hj)

end SumSub

/-! ### The families `botFam` and `topFam` -/

section Fam

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : Type*}

theorem botFam_bot (Kq : Q → Submodule ℂ K) : botFam Kq ⊥ = firstSummand := rfl

theorem botFam_coe (Kq : Q → Submodule ℂ K) (q : Q) :
    botFam Kq (q : WithBot Q) = prodSub ⊥ (Kq q) := rfl

theorem topFam_top (Kq : Q → Submodule ℂ K) : topFam Kq ⊤ = prodSub ⊥ ⊤ := rfl

theorem topFam_coe (Kq : Q → Submodule ℂ K) (q : Q) :
    topFam Kq (q : WithTop Q) = prodSub (Kq q) ⊥ := rfl

/-- `K_S = ℂ ⊕ K_{S ∩ Q}` if the least element `⊥` lies in `S`. -/
theorem sumSub_botFam (Kq : Q → Submodule ℂ K) {S : Set (WithBot Q)} (hS : ⊥ ∈ S) :
    sumSub (botFam Kq) S = prodSub ⊤ (sumSub Kq {q : Q | (q : WithBot Q) ∈ S}) := by
  apply le_antisymm
  · refine (sumSub_le_iff _ _ _).2 fun b hb => ?_
    cases b with
    | bot =>
      rw [botFam_bot, firstSummand_eq]
      exact prodSub_mono le_rfl bot_le
    | coe q =>
      rw [botFam_coe]
      exact prodSub_mono le_top (le_sumSub Kq (S := {q : Q | (q : WithBot Q) ∈ S}) hb)
  · intro z hz
    rw [decomp z]
    refine Submodule.add_mem _ ?_ ?_
    · refine le_sumSub (botFam Kq) hS ?_
      rw [botFam_bot, firstSummand_eq]
      exact inl₁_mem_prodSub Submodule.mem_top
    · refine map_mem_of_mem_sumSub Kq _ inr₂ _ (fun q hq v hv => ?_) (mem_prodSub.1 hz).2
      refine le_sumSub (botFam Kq) (i := (q : WithBot Q)) hq ?_
      rw [botFam_coe]
      exact inr₂_mem_prodSub hv

theorem sumSub_botFam_univ (Kq : Q → Submodule ℂ K) (hspan : ⨆ q, Kq q = ⊤) :
    sumSub (botFam Kq) Set.univ = ⊤ := by
  have h : sumSub Kq {q : Q | (q : WithBot Q) ∈ (Set.univ : Set (WithBot Q))} = ⊤ :=
    sumSub_eq_top Kq hspan fun _ => trivial
  rw [sumSub_botFam Kq (Set.mem_univ _), h, prodSub_top_top]

/-- `K_S = K_{S ∩ Q} ⊕ 0` if the greatest element `⊤` does not lie in `S`. -/
theorem sumSub_topFam (Kq : Q → Submodule ℂ K) {S : Set (WithTop Q)} (hS : ⊤ ∉ S) :
    sumSub (topFam Kq) S = prodSub (sumSub Kq {q : Q | (q : WithTop Q) ∈ S}) ⊥ := by
  apply le_antisymm
  · refine (sumSub_le_iff _ _ _).2 fun b hb => ?_
    cases b with
    | top => exact absurd hb hS
    | coe q =>
      rw [topFam_coe]
      exact prodSub_mono (le_sumSub Kq (S := {q : Q | (q : WithTop Q) ∈ S}) hb) le_rfl
  · intro z hz
    have hz2 : z.snd = 0 := (Submodule.mem_bot ℂ).1 (mem_prodSub.1 hz).2
    have e : z = inl₁ z.fst := ext_fst_snd rfl hz2
    rw [e]
    refine map_mem_of_mem_sumSub Kq _ inl₁ _ (fun q hq u hu => ?_) (mem_prodSub.1 hz).1
    refine le_sumSub (topFam Kq) (i := (q : WithTop Q)) hq ?_
    rw [topFam_coe]
    exact inl₁_mem_prodSub hu

theorem sumSub_topFam_univ (Kq : Q → Submodule ℂ K) (hspan : ⨆ q, Kq q = ⊤) :
    sumSub (topFam Kq) Set.univ = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  rw [decomp z]
  refine Submodule.add_mem _ ?_ ?_
  · have hz : z.fst ∈ sumSub Kq Set.univ := by
      rw [sumSub_eq_top Kq hspan fun _ => Set.mem_univ _]
      exact Submodule.mem_top
    refine map_mem_of_mem_sumSub Kq _ inl₁ _ (fun q _ u hu => ?_) hz
    refine le_sumSub (topFam Kq) (Set.mem_univ (q : WithTop Q)) ?_
    rw [topFam_coe]
    exact inl₁_mem_prodSub hu
  · refine le_sumSub (topFam Kq) (Set.mem_univ ⊤) ?_
    rw [topFam_top]
    exact inr₂_mem_prodSub Submodule.mem_top

/-- A down-set `S` of `Q` gives the down-set `{⊥} ∪ S` of `WithBot Q`. -/
theorem exists_botSet [PartialOrder Q] {S : Set Q} (hS : IsLowerSet S) :
    ∃ S' : Set (WithBot Q), IsLowerSet S' ∧ ⊥ ∈ S' ∧ {q : Q | (q : WithBot Q) ∈ S'} = S := by
  refine ⟨{b | ∀ q : Q, b = q → q ∈ S}, ?_, ?_, ?_⟩
  · intro a b hba ha q hbq
    subst hbq
    cases a with
    | bot => exact absurd hba (WithBot.not_coe_le_bot q)
    | coe p => exact hS (WithBot.coe_le_coe.1 hba) (ha p rfl)
  · intro q hq
    exact absurd hq WithBot.bot_ne_coe
  · ext q
    constructor
    · intro h
      exact h q rfl
    · intro h p hp
      rw [← WithBot.coe_injective hp]
      exact h

/-- A down-set `S` of `Q` is also a down-set of `WithTop Q`. -/
theorem exists_topSet [PartialOrder Q] {S : Set Q} (hS : IsLowerSet S) :
    ∃ S' : Set (WithTop Q), IsLowerSet S' ∧ ⊤ ∉ S' ∧ {q : Q | (q : WithTop Q) ∈ S'} = S := by
  refine ⟨{b | ∃ q ∈ S, b = q}, ?_, ?_, ?_⟩
  · rintro a b hba ⟨q, hq, rfl⟩
    cases b with
    | top => exact absurd hba (WithTop.not_top_le_coe q)
    | coe p => exact ⟨p, hS (WithTop.coe_le_coe.1 hba) hq, rfl⟩
  · rintro ⟨q, _, hq⟩
    exact WithTop.top_ne_coe hq
  · ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      rw [WithTop.coe_injective hpq]
      exact hp
    · intro h
      exact ⟨q, h, rfl⟩

end Fam

/-! ### Quasinilpotence -/

section QN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Gelfand's formula: if `spectralRadius R = 0`, then `‖R^n‖ ≤ δ^n` eventually. -/
theorem norm_pow_le_of_spectralRadius (R : E →L[ℂ] E) (hR : spectralRadius ℂ R = 0) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n in Filter.atTop, ‖R ^ n‖ ≤ δ ^ n := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius R
  rw [hR] at h
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal (‖R ^ n‖ ^ (1 / n : ℝ)) < ENNReal.ofReal δ :=
    (tendsto_order.1 h).2 _ (ENNReal.ofReal_pos.2 hδ)
  filter_upwards [h2, Filter.eventually_ge_atTop 1] with n hn hn1
  rw [ENNReal.ofReal_lt_ofReal_iff hδ] at hn
  have hx : 0 ≤ ‖R ^ n‖ := norm_nonneg _
  have hn0 : n ≠ 0 := by omega
  calc ‖R ^ n‖ = (‖R ^ n‖ ^ (1 / n : ℝ)) ^ n := by
        rw [one_div, Real.rpow_inv_natCast_pow hx hn0]
    _ ≤ δ ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hn.le n

/-- If `‖T^{n+1}‖ ≤ ε^{n+1}` for some `n`, for every `ε > 0`, then `T` is quasinilpotent. -/
theorem spectralRadius_eq_zero_of_forall (T : E →L[ℂ] E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖T ^ (n + 1)‖ ≤ ε ^ (n + 1)) : spectralRadius ℂ T = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨n, hn⟩ := h ε (NNReal.coe_pos.2 hε)
  rw [zero_add]
  have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ T n
  have hn' : ‖T ^ (n + 1)‖₊ ≤ ε ^ (n + 1) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow]
    exact hn
  have e : (1 / (n + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast
    rw [one_div]
  have hA : (‖T ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) ≤ (ε : ℝ≥0∞) := by
    calc (‖T ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ))
        ≤ ((ε : ℝ≥0∞) ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) := by
          gcongr
          exact_mod_cast hn'
      _ = ε := by rw [e, ENNReal.pow_rpow_inv_natCast (by omega)]
  have h1' : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hB : (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by positivity)
    rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact h1'
  calc spectralRadius ℂ T
      ≤ (‖T ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) *
          (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) := h1
    _ ≤ (ε : ℝ≥0∞) * 1 := mul_le_mul' hA hB
    _ = ε := mul_one _

/-- If `‖T^{m+1}‖ ≤ c ‖R^m‖` for all `m` and `R` is quasinilpotent, then so is `T`. -/
theorem spectralRadius_eq_zero_of_pow_succ_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] E) (R : F →L[ℂ] F) {c : ℝ}
    (hc : 0 ≤ c) (hT : ∀ m : ℕ, ‖T ^ (m + 1)‖ ≤ c * ‖R ^ m‖) (hR : spectralRadius ℂ R = 0) :
    spectralRadius ℂ T = 0 := by
  refine spectralRadius_eq_zero_of_forall T fun ε hε => ?_
  have h1 := norm_pow_le_of_spectralRadius R hR (half_pos hε)
  have h2 : ∀ᶠ m : ℕ in Filter.atTop, c * (1 / 2 : ℝ) ^ m < ε := by
    have h3 : Filter.Tendsto (fun m : ℕ => c * (1 / 2 : ℝ) ^ m) Filter.atTop (nhds (c * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c
    rw [mul_zero] at h3
    exact (tendsto_order.1 h3).2 ε hε
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
  refine ⟨m, ?_⟩
  calc ‖T ^ (m + 1)‖ ≤ c * ‖R ^ m‖ := hT m
    _ ≤ c * (ε / 2) ^ m := mul_le_mul_of_nonneg_left hm1 hc
    _ = (c * (1 / 2) ^ m) * ε ^ m := by
        rw [div_eq_mul_inv, mul_pow, one_div]
        ring
    _ ≤ ε * ε ^ m := mul_le_mul_of_nonneg_right hm2.le (by positivity)
    _ = ε ^ (m + 1) := by ring

theorem norm_adjoint_pow (A : E →L[ℂ] E) (m : ℕ) :
    ‖(ContinuousLinearMap.adjoint A) ^ m‖ = ‖A ^ m‖ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← star_pow, ContinuousLinearMap.star_eq_adjoint,
    LinearIsometryEquiv.norm_map]

omit [CompleteSpace E] in
/-- A quasinilpotent operator is not bounded below on a nonzero invariant subspace. -/
theorem false_of_bounded_below (R : E →L[ℂ] E) {L : Submodule ℂ E} (hRL : ∀ u ∈ L, R u ∈ L)
    (hqn : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in Filter.atTop, ‖R ^ m‖ ≤ δ ^ m) {u : E} (hu : u ∈ L)
    (hu0 : u ≠ 0) {C : ℝ} (hC : 0 < C) (hbb : ∀ v ∈ L, ‖v‖ ≤ C * ‖R v‖) : False := by
  have hpow : ∀ m : ℕ, (R ^ m) u ∈ L ∧ ‖u‖ ≤ C ^ m * ‖(R ^ m) u‖ := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, one_mul]
      exact ⟨hu, le_rfl⟩
    | succ m ih =>
      have e : (R ^ (m + 1)) u = R ((R ^ m) u) := by rw [pow_succ', mul_apply_eq_comp]
      refine ⟨by rw [e]; exact hRL _ ih.1, ?_⟩
      calc ‖u‖ ≤ C ^ m * ‖(R ^ m) u‖ := ih.2
        _ ≤ C ^ m * (C * ‖R ((R ^ m) u)‖) :=
            mul_le_mul_of_nonneg_left (hbb _ ih.1) (by positivity)
        _ = C ^ (m + 1) * ‖(R ^ (m + 1)) u‖ := by rw [e, pow_succ]; ring
  obtain ⟨m, hm, hm1⟩ :=
    ((hqn (1 / (2 * C)) (by positivity)).and (Filter.eventually_ge_atTop 1)).exists
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hC0 : C ≠ 0 := hC.ne'
  have h1 : ‖u‖ ≤ (C ^ m * ‖R ^ m‖) * ‖u‖ := by
    calc ‖u‖ ≤ C ^ m * ‖(R ^ m) u‖ := (hpow m).2
      _ ≤ C ^ m * (‖R ^ m‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((R ^ m).le_opNorm u) (by positivity)
      _ = (C ^ m * ‖R ^ m‖) * ‖u‖ := by ring
  have h2 : C ^ m * ‖R ^ m‖ ≤ (1 / 2) ^ m := by
    calc C ^ m * ‖R ^ m‖ ≤ C ^ m * (1 / (2 * C)) ^ m :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (1 / 2) ^ m := by
          rw [← mul_pow]
          congr 1
          field_simp
  have h3 : (1 / 2 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h4 : (C ^ m * ‖R ^ m‖) * ‖u‖ < ‖u‖ := by
    calc (C ^ m * ‖R ^ m‖) * ‖u‖ ≤ (1 / 2) ^ m * ‖u‖ := mul_le_mul_of_nonneg_right h2 hu'.le
      _ < 1 * ‖u‖ := mul_lt_mul_of_pos_right h3 hu'
      _ = ‖u‖ := one_mul _
  exact lt_irrefl _ (h1.trans_lt h4)

end QN

/-! ### Existence of the vectors -/

section Bad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem mem_bad {A : E →L[ℂ] E} {L : Submodule ℂ E} {y g : E} (hg : g ∈ L)
    (hgy : A g - y ∈ Lᗮ) : y ∈ L.map (A : E →ₗ[ℂ] E) ⊔ Lᗮ := by
  have e : y = A g + -(A g - y) := by abel
  rw [e]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hg) (Submodule.neg_mem _ hgy)

/-- If `L ≠ 0` is closed and `A^*`-invariant and `A^*` is quasinilpotent, then
`L.map A + L^⊥` is a proper subspace. -/
theorem bad_ne_top (A : E →L[ℂ] E) {L : Submodule ℂ E} (hLc : IsClosed (L : Set E))
    (hL0 : L ≠ ⊥) (hinv : ∀ u ∈ L, ContinuousLinearMap.adjoint A u ∈ L)
    (hqn : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in Filter.atTop, ‖(ContinuousLinearMap.adjoint A) ^ m‖ ≤ δ ^ m) :
    L.map (A : E →ₗ[ℂ] E) ⊔ Lᗮ ≠ ⊤ := by
  intro htop
  have : L.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hLc
  let Φ : (E × E) →L[ℂ] E := A ∘L L.starProjection ∘L ContinuousLinearMap.fst ℂ E E +
    Lᗮ.starProjection ∘L ContinuousLinearMap.snd ℂ E E
  have hsurj : Function.Surjective Φ := by
    intro z
    have hz : z ∈ L.map (A : E →ₗ[ℂ] E) ⊔ Lᗮ := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 ha
    refine ⟨(g, w), ?_⟩
    show A (L.starProjection g) + Lᗮ.starProjection w = A g + w
    rw [Submodule.starProjection_eq_self_iff.2 hg, Submodule.starProjection_eq_self_iff.2 hw]
  obtain ⟨C, hC, hCΦ⟩ := Φ.exists_preimage_norm_le hsurj
  have hbb : ∀ u ∈ L, ‖u‖ ≤ C * ‖ContinuousLinearMap.adjoint A u‖ := by
    intro u hu
    obtain ⟨⟨g₀, w₀⟩, he, hn⟩ := hCΦ u
    have he' : A (L.starProjection g₀) + Lᗮ.starProjection w₀ = u := he
    have hg : ‖L.starProjection g₀‖ ≤ C * ‖u‖ :=
      (Submodule.norm_starProjection_apply_le (K := L) g₀).trans
        ((norm_fst_le (g₀, w₀)).trans hn)
    have hin : ⟪u, u⟫_ℂ = ⟪ContinuousLinearMap.adjoint A u, L.starProjection g₀⟫_ℂ := by
      calc ⟪u, u⟫_ℂ = ⟪u, A (L.starProjection g₀) + Lᗮ.starProjection w₀⟫_ℂ := by rw [he']
        _ = ⟪u, A (L.starProjection g₀)⟫_ℂ := by
            rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal hu
              (Lᗮ.starProjection_apply_mem w₀), add_zero]
        _ = ⟪ContinuousLinearMap.adjoint A u, L.starProjection g₀⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left A _ u).symm
    have hsq : ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A u‖ * ‖L.starProjection g₀‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hin]
      exact re_inner_le_norm _ _
    by_cases hu0 : u = 0
    · rw [hu0, norm_zero]
      exact mul_nonneg hC.le (norm_nonneg _)
    · have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have h2 : ‖u‖ * ‖u‖ ≤ (C * ‖ContinuousLinearMap.adjoint A u‖) * ‖u‖ := by
        calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq _).symm
          _ ≤ ‖ContinuousLinearMap.adjoint A u‖ * ‖L.starProjection g₀‖ := hsq
          _ ≤ ‖ContinuousLinearMap.adjoint A u‖ * (C * ‖u‖) :=
              mul_le_mul_of_nonneg_left hg (norm_nonneg _)
          _ = (C * ‖ContinuousLinearMap.adjoint A u‖) * ‖u‖ := by ring
      exact le_of_mul_le_mul_right h2 hpos
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  exact false_of_bounded_below (ContinuousLinearMap.adjoint A) hinv hqn hu hu0 hC hbb

end Bad

/-- A complex vector space is not a finite union of proper subspaces. -/
theorem exists_forall_notMem {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Finite ι]
    (B : ι → Submodule ℂ V) (hB : ∀ i, B i ≠ ⊤) : ∃ y : V, ∀ i, y ∉ B i := by
  have h : ⋃ i, (B i : Set V) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact hB i hi
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  exact ⟨y, fun i hi => hy (Set.mem_iUnion.2 ⟨i, hi⟩)⟩

end AddTopAux

end ISP
