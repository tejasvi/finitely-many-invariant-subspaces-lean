import ISP.AddTopAux

/-!
# Proposition 5.2(a): adding a least element

Let `T_Q ∈ B(K)` be quasinilpotent and realize `Q` through the subspaces `K_q`, and let `y ∈ K`
satisfy `P_{K_S} y ∉ ran T_S^*` for every nonempty down-set `S` (`AddBotCond`). Let
`T (w, u) = (⟨u, y⟩, T_Q u)` on `ℂ ⊕ K`.

* `T` is quasinilpotent: `T^{m+1} z = T (0, T_Q^m z₂)`, so `‖T^{m+1}‖ ≤ ‖T‖ ‖T_Q^m‖`.
* Let `M ∈ Lat T`. If `(1, 0) ∈ M`, then `M = ℂ ⊕ L` with `L = {u : (0, u) ∈ M} ∈ Lat T_Q`, so
  `M = ℂ ⊕ K_S` for a down-set `S`. If `(1, 0) ∉ M` and `M ≠ 0`, there is `(c, v) ∈ M^⊥` with
  `c ≠ 0` (as `M = M^⊥⊥`). Let `D` be the projection of `M` to `K` and `N = D^⊥⊥`, the closure of
  `D`; then `N ∈ Lat T_Q`, so `N = K_S` with `S` nonempty. Orthogonality of `(c, v)` to
  `T M ⊆ M` gives `c y + T_Q^* v ⊥ D`, and `g = -c⁻¹ P_N v ∈ K_S` satisfies
  `T_Q^* g - y ∈ K_S^⊥`, which `AddBotCond` excludes. (This replaces the bounded-functional
  argument: `M` is the graph of `u ↦ ⟨u, -c⁻¹ v⟩` over `D`.)
* Existence of `y`: for each nonempty down-set `S`, the vectors `y` violating the condition for `S`
  form the subspace `K_S.map T_Q^* + K_S^⊥`, which is proper because `T_Q` is quasinilpotent and
  `K_S ≠ 0` is `T_Q`-invariant; finitely many proper subspaces do not cover `K`.
-/

namespace ISP

open scoped InnerProductSpace

namespace AddTopAux

section PartA

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- `T (w, u) = (⟨u, y⟩, T_Q u)`. -/
theorem opA_apply (y : K) (TQ : K →L[ℂ] K) (z : WithLp 2 (ℂ × K)) :
    blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ z = WithLp.toLp 2 (⟪y, z.snd⟫_ℂ, TQ z.snd) := by
  show WithLp.toLp 2 ((0 : ℂ →L[ℂ] ℂ) z.fst + innerSL ℂ y z.snd, TQ z.snd) = _
  rw [zero_apply, zero_add, innerSL_apply_apply]

omit [CompleteSpace K] in
theorem opA_pow_snd (y : K) (TQ : K →L[ℂ] K) (m : ℕ) (z : WithLp 2 (ℂ × K)) :
    ((blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ ^ m) z).snd = (TQ ^ m) z.snd := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    rfl

omit [CompleteSpace K] in
theorem opA_pow_succ_norm (y : K) (TQ : K →L[ℂ] K) (m : ℕ) :
    ‖blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ ^ (m + 1)‖ ≤
      ‖blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ‖ * ‖TQ ^ m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have e : (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ ^ (m + 1)) z =
      blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ (inr₂ ((TQ ^ m) z.snd)) := by
    rw [pow_succ', mul_apply_eq_comp, opA_apply, opA_apply, opA_pow_snd]
    rfl
  rw [e]
  calc ‖blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ (inr₂ ((TQ ^ m) z.snd))‖
      ≤ ‖blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ‖ *
          ‖(inr₂ ((TQ ^ m) z.snd) : WithLp 2 (ℂ × K))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ‖ * ‖(TQ ^ m) z.snd‖ := by
        rw [inr₂_apply, WithLp.norm_toLp_snd]
    _ ≤ ‖blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ‖ * (‖TQ ^ m‖ * ‖z‖) := by
        gcongr
        exact ((TQ ^ m).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le ℂ z) (norm_nonneg _))
    _ = ‖blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ‖ * ‖TQ ^ m‖ * ‖z‖ := by ring

omit [CompleteSpace K] in
/-- `L ∈ Lat T_Q` gives `ℂ ⊕ L ∈ Lat T`. -/
theorem prodSub_top_mem_LatA (y : K) {TQ : K →L[ℂ] K} {L : Submodule ℂ K} (hL : L ∈ Lat TQ) :
    prodSub ⊤ L ∈ Lat (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ) :=
  ⟨isClosed_prodSub (isClosed_top_sub ℂ) hL.1, fun _ hz =>
    mem_prodSub.2 ⟨Submodule.mem_top, hL.2 _ (mem_prodSub.1 hz).2⟩⟩

omit [CompleteSpace K] in
/-- An element of `Lat T` containing `ℂ ⊕ 0` is `ℂ ⊕ K_S` for a down-set `S`. -/
theorem latA_case1 (y : K) {Q : Type*} [PartialOrder Q] {TQ : K →L[ℂ] K}
    {Kq : Q → Submodule ℂ K} (hlat : Lat TQ = {M | ∃ S : Set Q, IsLowerSet S ∧ M = sumSub Kq S})
    {M : Submodule ℂ (WithLp 2 (ℂ × K))}
    (hM : M ∈ Lat (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ))
    (h1 : WithLp.toLp 2 ((1 : ℂ), (0 : K)) ∈ M) :
    ∃ S : Set (WithBot Q), IsLowerSet S ∧ M = sumSub (botFam Kq) S := by
  have hfst : ∀ a : ℂ, (inl₁ a : WithLp 2 (ℂ × K)) ∈ M := fun a => by
    have e : (inl₁ a : WithLp 2 (ℂ × K)) = a • WithLp.toLp 2 ((1 : ℂ), (0 : K)) :=
      ext_fst_snd (by simp [inl₁_apply]) (by simp [inl₁_apply])
    rw [e]
    exact M.smul_mem a h1
  have hL : M.comap (inr₂ : K →ₗ[ℂ] WithLp 2 (ℂ × K)) ∈ Lat TQ := by
    refine ⟨hM.1.preimage continuous_inr₂, fun u hu => ?_⟩
    have hu' : (inr₂ u : WithLp 2 (ℂ × K)) ∈ M := hu
    have e : (inr₂ (TQ u) : WithLp 2 (ℂ × K)) =
        blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ (inr₂ u) - inl₁ ⟪y, u⟫_ℂ := by
      rw [opA_apply]
      exact ext_fst_snd (by simp [inl₁_apply, inr₂_apply]) (by simp [inl₁_apply, inr₂_apply])
    show (inr₂ (TQ u) : WithLp 2 (ℂ × K)) ∈ M
    rw [e]
    exact M.sub_mem (hM.2 _ hu') (hfst _)
  rw [hlat] at hL
  obtain ⟨S, hS, hLS⟩ := hL
  obtain ⟨S', hS', hbot, hpre⟩ := exists_botSet hS
  refine ⟨S', hS', ?_⟩
  rw [sumSub_botFam Kq hbot, hpre, ← hLS]
  ext z
  constructor
  · intro hz
    refine mem_prodSub.2 ⟨Submodule.mem_top, ?_⟩
    show (inr₂ z.snd : WithLp 2 (ℂ × K)) ∈ M
    have e : (inr₂ z.snd : WithLp 2 (ℂ × K)) = z - inl₁ z.fst :=
      ext_fst_snd (by simp [inl₁_apply, inr₂_apply]) (by simp [inl₁_apply, inr₂_apply])
    rw [e]
    exact M.sub_mem hz (hfst _)
  · intro hz
    rw [decomp z]
    exact M.add_mem (hfst _) (mem_prodSub.1 hz).2

/-- An element of `Lat T` not containing `ℂ ⊕ 0` is `0`. -/
theorem latA_case2 (y : K) {Q : Type*} [PartialOrder Q] {TQ : K →L[ℂ] K}
    {Kq : Q → Submodule ℂ K} (hlat : Lat TQ = {M | ∃ S : Set Q, IsLowerSet S ∧ M = sumSub Kq S})
    (hy : AddBotCond TQ Kq y) {M : Submodule ℂ (WithLp 2 (ℂ × K))}
    (hM : M ∈ Lat (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ))
    (h1 : WithLp.toLp 2 ((1 : ℂ), (0 : K)) ∉ M) : M = ⊥ := by
  have hMp : M.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hM.1
  -- a vector `p = (c, v) ∈ M^⊥` with `c ≠ 0`
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ Mᗮ, p.fst ≠ 0 := by
    by_contra hcon
    apply h1
    rw [← Submodule.orthogonal_orthogonal (K := M), Submodule.mem_orthogonal]
    intro w hw
    have hw0 : w.fst = 0 := by
      by_contra hne
      exact hcon ⟨w, hw, hne⟩
    show ⟪w.fst, (1 : ℂ)⟫_ℂ + ⟪w.snd, (0 : K)⟫_ℂ = 0
    rw [hw0, inner_zero_left, inner_zero_right, add_zero]
  -- the projection `D` of `M` to `K`
  obtain ⟨D, hD1, hD2⟩ : ∃ D : Submodule ℂ K, (∀ z ∈ M, z.snd ∈ D) ∧
      (∀ u ∈ D, ∃ z ∈ M, z.snd = u) :=
    ⟨M.map (WithLp.sndₗ 2 ℂ ℂ K), fun z hz => ⟨z, hz, rfl⟩, fun u hu => by
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hu
      exact ⟨z, hz, rfl⟩⟩
  have hDinv : ∀ u ∈ D, TQ u ∈ D := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := hD2 u hu
    exact hD1 _ (hM.2 z hz)
  -- `N = D^⊥⊥ ∈ Lat T_Q`
  have hNinv : ∀ u ∈ Dᗮᗮ, TQ u ∈ Dᗮᗮ := by
    intro u hu
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ u).1 hu _ (adjoint_mem_orthogonal hDinv hw)
  have hNc : IsClosed ((Dᗮᗮ : Submodule ℂ K) : Set K) := Submodule.isClosed_orthogonal _
  have hNlat : Dᗮᗮ ∈ Lat TQ := ⟨hNc, hNinv⟩
  rw [hlat] at hNlat
  obtain ⟨S, hS, hNS⟩ := hNlat
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · -- `N = 0`, hence `M = 0`
    rw [hSe, sumSub_empty] at hNS
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    have hsnd : z.snd = 0 := by
      have hmem : z.snd ∈ Dᗮᗮ := Submodule.le_orthogonal_orthogonal (K := D) (hD1 z hz)
      rw [hNS] at hmem
      exact (Submodule.mem_bot ℂ).1 hmem
    by_contra hz0
    have hfst : z.fst ≠ 0 := fun h => hz0 (ext_fst_snd (by rw [h, WithLp.zero_fst])
      (by rw [hsnd, WithLp.zero_snd]))
    apply h1
    have e : WithLp.toLp 2 ((1 : ℂ), (0 : K)) = z.fst⁻¹ • z :=
      ext_fst_snd (by simp [hfst]) (by simp [hsnd])
    rw [e]
    exact M.smul_mem _ hz
  · -- `S` nonempty: contradiction with `AddBotCond`
    exfalso
    have hNp : (Dᗮᗮ).HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hNc
    -- `c y + T_Q^* v ⊥ D`
    have hw : p.fst • y + ContinuousLinearMap.adjoint TQ p.snd ∈ Dᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      obtain ⟨z, hz, rfl⟩ := hD2 u hu
      have e2 : ⟪p, blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ z⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' M p).1 hp _ (hM.2 z hz)
      rw [opA_apply] at e2
      have e3 : ⟪p, WithLp.toLp 2 (⟪y, z.snd⟫_ℂ, TQ z.snd)⟫_ℂ =
          ⟪p.fst, ⟪y, z.snd⟫_ℂ⟫_ℂ + ⟪p.snd, TQ z.snd⟫_ℂ := rfl
      rw [e3, RCLike.inner_apply'] at e2
      rw [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
      exact e2
    have hwN : p.fst • y + ContinuousLinearMap.adjoint TQ p.snd ∈ (Dᗮᗮ)ᗮ :=
      Submodule.le_orthogonal_orthogonal (K := Dᗮ) hw
    have hr : ContinuousLinearMap.adjoint TQ (p.snd - (Dᗮᗮ).starProjection p.snd) ∈ (Dᗮᗮ)ᗮ :=
      adjoint_mem_orthogonal hNinv (Submodule.sub_starProjection_mem_orthogonal (K := Dᗮᗮ) p.snd)
    -- `g = -c⁻¹ P_N v`
    have e1 : ContinuousLinearMap.adjoint TQ (-(p.fst⁻¹ • (Dᗮᗮ).starProjection p.snd)) - y =
        -(p.fst⁻¹ • (p.fst • y + ContinuousLinearMap.adjoint TQ ((Dᗮᗮ).starProjection p.snd))) := by
      rw [smul_add, inv_smul_smul₀ hp0, map_neg, map_smul]
      abel
    have e2 : p.fst • y + ContinuousLinearMap.adjoint TQ ((Dᗮᗮ).starProjection p.snd) =
        (p.fst • y + ContinuousLinearMap.adjoint TQ p.snd) -
          ContinuousLinearMap.adjoint TQ (p.snd - (Dᗮᗮ).starProjection p.snd) := by
      rw [map_sub]
      abel
    refine hy S hS hSne ⟨-(p.fst⁻¹ • (Dᗮᗮ).starProjection p.snd), ?_, ?_⟩
    · rw [← hNS]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ ((Dᗮᗮ).starProjection_apply_mem p.snd))
    · rw [← hNS, e1, e2]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hwN hr))

/-- `Lat T = {K_S : S a down-set of 1 ⊕ Q}`. -/
theorem latA (y : K) {Q : Type*} [PartialOrder Q] (TQ : K →L[ℂ] K) (Kq : Q → Submodule ℂ K)
    (hlat : Lat TQ = {M | ∃ S : Set Q, IsLowerSet S ∧ M = sumSub Kq S})
    (hy : AddBotCond TQ Kq y) :
    Lat (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ) =
      {M | ∃ S : Set (WithBot Q), IsLowerSet S ∧ M = sumSub (botFam Kq) S} := by
  ext M
  constructor
  · intro hM
    by_cases h1 : WithLp.toLp 2 ((1 : ℂ), (0 : K)) ∈ M
    · exact latA_case1 y hlat hM h1
    · refine ⟨∅, isLowerSet_empty, ?_⟩
      rw [sumSub_empty]
      exact latA_case2 y hlat hy hM h1
  · rintro ⟨S, hS, rfl⟩
    by_cases hb : (⊥ : WithBot Q) ∈ S
    · rw [sumSub_botFam Kq hb]
      refine prodSub_top_mem_LatA y ?_
      rw [hlat]
      exact ⟨_, hS.preimage WithBot.coe_mono, rfl⟩
    · have hSe : S = ∅ := Set.eq_empty_of_forall_notMem fun b hbS => hb (hS bot_le hbS)
      rw [hSe, sumSub_empty]
      exact bot_mem_Lat _

theorem realizesA (y : K) {Q : Type*} [PartialOrder Q] (TQ : K →L[ℂ] K)
    (Kq : Q → Submodule ℂ K) (hR : Realizes TQ Kq) (hy : AddBotCond TQ Kq y) :
    Realizes (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) TQ) (botFam Kq) := by
  obtain ⟨hne, hcl, hort, hspan, hlat⟩ := hR
  refine ⟨fun b => ?_, fun b => ?_, ?_, ?_, latA y TQ Kq hlat hy⟩
  · cases b with
    | bot =>
      rw [botFam_bot, firstSummand_eq]
      exact prodSub_ne_bot_of_left top_ne_bot
    | coe q =>
      rw [botFam_coe]
      exact prodSub_ne_bot_of_right (hne q)
  · cases b with
    | bot =>
      rw [botFam_bot, firstSummand_eq]
      exact isClosed_prodSub (isClosed_top_sub ℂ) (isClosed_bot_sub K)
    | coe q =>
      rw [botFam_coe]
      exact isClosed_prodSub (isClosed_bot_sub ℂ) (hcl q)
  · intro a b hab
    cases a with
    | bot =>
      cases b with
      | bot => exact absurd rfl hab
      | coe q =>
        rw [botFam_bot, botFam_coe, firstSummand_eq]
        exact isOrtho_prodSub Submodule.isOrtho_bot_right Submodule.isOrtho_bot_left
    | coe p =>
      cases b with
      | bot =>
        rw [botFam_bot, botFam_coe, firstSummand_eq]
        exact isOrtho_prodSub Submodule.isOrtho_bot_left Submodule.isOrtho_bot_right
      | coe q =>
        rw [botFam_coe, botFam_coe]
        exact isOrtho_prodSub Submodule.isOrtho_bot_left (hort fun h => hab (by rw [h]))
  · rw [← sumSub_univ_eq]
    exact sumSub_botFam_univ Kq hspan

theorem exists_addBot {Q : Type*} [PartialOrder Q] [Finite Q] (TQ : K →L[ℂ] K)
    (Kq : Q → Submodule ℂ K) (hqn : spectralRadius ℂ TQ = 0) (hR : Realizes TQ Kq) :
    ∃ y : K, AddBotCond TQ Kq y := by
  obtain ⟨hne, -, -, -, hlat⟩ := hR
  let B : {S : Set Q // IsLowerSet S ∧ S.Nonempty} → Submodule ℂ K := fun S =>
    (sumSub Kq S.1).map (ContinuousLinearMap.adjoint TQ : K →ₗ[ℂ] K) ⊔ (sumSub Kq S.1)ᗮ
  have hB : ∀ S, B S ≠ ⊤ := by
    rintro ⟨S, hS, q, hq⟩
    have hL : sumSub Kq S ∈ Lat TQ := by
      rw [hlat]
      exact ⟨S, hS, rfl⟩
    refine bad_ne_top (ContinuousLinearMap.adjoint TQ) hL.1 ?_ ?_ ?_
    · intro h
      exact hne q (eq_bot_iff.2 (h ▸ le_sumSub Kq hq))
    · intro u hu
      rw [ContinuousLinearMap.adjoint_adjoint]
      exact hL.2 u hu
    · rw [ContinuousLinearMap.adjoint_adjoint]
      exact fun δ hδ => norm_pow_le_of_spectralRadius TQ hqn hδ
  obtain ⟨y, hy⟩ := exists_forall_notMem B hB
  exact ⟨y, fun S hS hSne ⟨g, hg, hgy⟩ => hy ⟨S, hS, hSne⟩ (mem_bad hg hgy)⟩

end PartA

end AddTopAux

end ISP
