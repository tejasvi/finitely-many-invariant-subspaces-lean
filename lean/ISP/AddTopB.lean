import ISP.AddTopAux

/-!
# Proposition 5.2(b): adding a greatest element

Let `T_Q ∈ B(K)` be quasinilpotent and realize `Q` through the subspaces `K_q`, and let `x ∈ K`
satisfy `P_{K ⊖ K_S} x ∉ ran T^S` for every down-set `S ≠ Q` (`AddTopCond`). Let
`T (u, s) = (T_Q u + s x, 0)` on `K ⊕ ℂ`.

* `T` is quasinilpotent: `T^m (u, 0) = (T_Q^m u, 0)` and `T z = (v, 0)`, so
  `‖T^{m+1}‖ ≤ ‖T‖ ‖T_Q^m‖`.
* Let `M ∈ Lat T` and `L = {u : (u, 0) ∈ M} ∈ Lat T_Q`, so `L = K_S` for a down-set `S`. If
  `M ⊆ K ⊕ 0`, then `M = L ⊕ 0 = K_S ⊕ 0`. Otherwise `(g, 1) ∈ M` for some `g`, and
  `T (g, 1) = (T_Q g + x, 0) ∈ M` gives `T_Q g + x ∈ K_S`. If `S = Q`, then `M = K ⊕ ℂ`. If
  `S ≠ Q`, then `g' = -(g - P_{K_S} g) ∈ K_S^⊥` satisfies `x - T_Q g' ∈ K_S`, which `AddTopCond`
  excludes.
* Existence of `x`: for each down-set `S ≠ Q`, the vectors `x` violating the condition for `S` form
  the subspace `K_S^⊥.map T_Q + K_S^⊥⊥`, which is proper because `T_Q^*` is quasinilpotent and
  `K_S^⊥ ⊇ K_q ≠ 0` (`q ∉ S`) is `T_Q^*`-invariant.
-/

namespace ISP

open scoped InnerProductSpace

namespace AddTopAux

section PartB

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- `T (u, s) = (T_Q u + s x, 0)`. -/
theorem opB_apply (x : K) (TQ : K →L[ℂ] K) (z : WithLp 2 (K × ℂ)) :
    blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) z =
      WithLp.toLp 2 (TQ z.fst + z.snd • x, 0) := by
  show WithLp.toLp 2 (TQ z.fst + ContinuousLinearMap.toSpanSingleton ℂ x z.snd,
    (0 : ℂ →L[ℂ] ℂ) z.snd) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, zero_apply]

omit [CompleteSpace K] in
theorem opB_inl (x : K) (TQ : K →L[ℂ] K) (u : K) :
    blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) (inl₁ u) =
      inl₁ (TQ u) := by
  rw [opB_apply]
  exact ext_fst_snd (by simp [inl₁_apply]) (by simp [inl₁_apply])

omit [CompleteSpace K] in
theorem opB_pow_inl (x : K) (TQ : K →L[ℂ] K) (m : ℕ) (u : K) :
    (blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) ^ m) (inl₁ u) =
      inl₁ ((TQ ^ m) u) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, opB_inl, pow_succ', mul_apply_eq_comp]

omit [CompleteSpace K] in
theorem opB_pow_succ_norm (x : K) (TQ : K →L[ℂ] K) (m : ℕ) :
    ‖blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) ^ (m + 1)‖ ≤
      ‖blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)‖ * ‖TQ ^ m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  obtain ⟨a, ha⟩ : ∃ a : K,
      blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) z = inl₁ a :=
    ⟨_, (opB_apply x TQ z).trans (inl₁_apply _).symm⟩
  have e : (blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) ^ (m + 1)) z =
      inl₁ ((TQ ^ m) a) := by
    rw [pow_succ, mul_apply_eq_comp, ha, opB_pow_inl]
  have hnorm : ∀ v : K, ‖(inl₁ v : WithLp 2 (K × ℂ))‖ = ‖v‖ := fun v => by
    rw [inl₁_apply, WithLp.norm_toLp_fst]
  calc ‖(blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) ^ (m + 1)) z‖
      = ‖(TQ ^ m) a‖ := by rw [e, hnorm]
    _ ≤ ‖TQ ^ m‖ * ‖a‖ := (TQ ^ m).le_opNorm a
    _ = ‖TQ ^ m‖ * ‖blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ) z‖ := by
        rw [ha, hnorm]
    _ ≤ ‖TQ ^ m‖ * (‖blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)‖ *
          ‖z‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)‖ * ‖TQ ^ m‖ *
          ‖z‖ := by ring

omit [CompleteSpace K] in
/-- `L ∈ Lat T_Q` gives `L ⊕ 0 ∈ Lat T`. -/
theorem prodSub_bot_mem_LatB (x : K) {TQ : K →L[ℂ] K} {L : Submodule ℂ K} (hL : L ∈ Lat TQ) :
    prodSub L ⊥ ∈ Lat (blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)) := by
  refine ⟨isClosed_prodSub hL.1 (isClosed_bot_sub ℂ), fun z hz => ?_⟩
  have hz2 : z.snd = 0 := (Submodule.mem_bot ℂ).1 (mem_prodSub.1 hz).2
  rw [opB_apply, hz2, zero_smul, add_zero]
  exact mem_prodSub.2 ⟨hL.2 _ (mem_prodSub.1 hz).1, Submodule.zero_mem _⟩

/-- `Lat T = {K_S : S a down-set of Q ⊕ 1}`. -/
theorem latB (x : K) {Q : Type*} [PartialOrder Q] (TQ : K →L[ℂ] K) (Kq : Q → Submodule ℂ K)
    (hspan : ⨆ q, Kq q = ⊤) (hlat : Lat TQ = {M | ∃ S : Set Q, IsLowerSet S ∧ M = sumSub Kq S})
    (hx : AddTopCond TQ Kq x) :
    Lat (blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)) =
      {M | ∃ S : Set (WithTop Q), IsLowerSet S ∧ M = sumSub (topFam Kq) S} := by
  ext M
  constructor
  · intro hM
    -- `L = {u : (u, 0) ∈ M} ∈ Lat T_Q`
    have hLlat : M.comap (inl₁ : K →ₗ[ℂ] WithLp 2 (K × ℂ)) ∈ Lat TQ := by
      refine ⟨hM.1.preimage continuous_inl₁, fun u hu => ?_⟩
      show (inl₁ (TQ u) : WithLp 2 (K × ℂ)) ∈ M
      rw [← opB_inl x TQ u]
      exact hM.2 _ hu
    have hLc := hLlat.1
    have hLinv := hLlat.2
    rw [hlat] at hLlat
    obtain ⟨S, hS, hLS⟩ := hLlat
    by_cases hsnd : ∀ z ∈ M, z.snd = 0
    · -- `M ⊆ K ⊕ 0`
      obtain ⟨S', hS', htop, hpre⟩ := exists_topSet hS
      refine ⟨S', hS', ?_⟩
      rw [sumSub_topFam Kq htop, hpre, ← hLS]
      ext z
      constructor
      · intro hz
        have hz2 := hsnd z hz
        refine mem_prodSub.2 ⟨?_, (Submodule.mem_bot ℂ).2 hz2⟩
        show (inl₁ z.fst : WithLp 2 (K × ℂ)) ∈ M
        have e : (inl₁ z.fst : WithLp 2 (K × ℂ)) = z := ext_fst_snd rfl hz2.symm
        rw [e]
        exact hz
      · intro hz
        have e : z = inl₁ z.fst := ext_fst_snd rfl ((Submodule.mem_bot ℂ).1 (mem_prodSub.1 hz).2)
        rw [e]
        exact (mem_prodSub.1 hz).1
    · -- a vector `(g, 1) ∈ M`
      obtain ⟨g, hg⟩ : ∃ g : K, (WithLp.toLp 2 (g, (1 : ℂ)) : WithLp 2 (K × ℂ)) ∈ M := by
        by_contra hcon
        apply hsnd
        intro z hz
        by_contra hz0
        apply hcon
        refine ⟨z.snd⁻¹ • z.fst, ?_⟩
        have e : (WithLp.toLp 2 (z.snd⁻¹ • z.fst, (1 : ℂ)) : WithLp 2 (K × ℂ)) = z.snd⁻¹ • z :=
          ext_fst_snd (by simp) (by simp [hz0])
        rw [e]
        exact M.smul_mem _ hz
      have hTg : TQ g + x ∈ M.comap (inl₁ : K →ₗ[ℂ] WithLp 2 (K × ℂ)) := by
        show (inl₁ (TQ g + x) : WithLp 2 (K × ℂ)) ∈ M
        have e : (inl₁ (TQ g + x) : WithLp 2 (K × ℂ)) =
            blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)
              (WithLp.toLp 2 (g, (1 : ℂ))) := by
          rw [opB_apply]
          exact ext_fst_snd (by simp [inl₁_apply]) (by simp [inl₁_apply])
        rw [e]
        exact hM.2 _ hg
      by_cases hSu : S = Set.univ
      · -- `S = Q`: `M = K ⊕ ℂ`
        have hLtop : M.comap (inl₁ : K →ₗ[ℂ] WithLp 2 (K × ℂ)) = ⊤ := by
          rw [hLS, hSu]
          exact sumSub_eq_top Kq hspan fun _ => Set.mem_univ _
        refine ⟨Set.univ, isLowerSet_univ, ?_⟩
        rw [sumSub_topFam_univ Kq hspan, eq_top_iff]
        intro z _
        have e : z = inl₁ (z.fst - z.snd • g) +
            z.snd • (WithLp.toLp 2 (g, (1 : ℂ)) : WithLp 2 (K × ℂ)) :=
          ext_fst_snd (by simp [inl₁_apply]) (by simp [inl₁_apply])
        rw [e]
        refine M.add_mem ?_ (M.smul_mem _ hg)
        have hmem : z.fst - z.snd • g ∈ M.comap (inl₁ : K →ₗ[ℂ] WithLp 2 (K × ℂ)) := by
          rw [hLtop]
          exact Submodule.mem_top
        exact hmem
      · -- `S ≠ Q`: contradiction with `AddTopCond`
        exfalso
        have hLc' : IsClosed ((sumSub Kq S : Submodule ℂ K) : Set K) := by
          rw [← hLS]
          exact hLc
        have hLinv' : ∀ u ∈ sumSub Kq S, TQ u ∈ sumSub Kq S := by
          rw [← hLS]
          exact hLinv
        have hTg' : TQ g + x ∈ sumSub Kq S := by
          rw [← hLS]
          exact hTg
        have hP : (sumSub Kq S).HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hLc'
        refine hx S hS hSu ⟨-(g - (sumSub Kq S).starProjection g), ?_, ?_⟩
        · exact Submodule.neg_mem _
            (Submodule.sub_starProjection_mem_orthogonal (K := sumSub Kq S) g)
        · apply Submodule.le_orthogonal_orthogonal (K := sumSub Kq S)
          have e : x - TQ (-(g - (sumSub Kq S).starProjection g)) =
              (TQ g + x) - TQ ((sumSub Kq S).starProjection g) := by
            rw [map_neg, map_sub]
            abel
          rw [e]
          exact Submodule.sub_mem _ hTg' (hLinv' _ ((sumSub Kq S).starProjection_apply_mem g))
  · rintro ⟨S, hS, rfl⟩
    by_cases ht : (⊤ : WithTop Q) ∈ S
    · have hSu : S = Set.univ := Set.eq_univ_of_forall fun b => hS le_top ht
      rw [hSu, sumSub_topFam_univ Kq hspan]
      exact top_mem_Lat _
    · rw [sumSub_topFam Kq ht]
      refine prodSub_bot_mem_LatB x ?_
      rw [hlat]
      exact ⟨_, hS.preimage WithTop.coe_mono, rfl⟩

theorem realizesB (x : K) {Q : Type*} [PartialOrder Q] (TQ : K →L[ℂ] K)
    (Kq : Q → Submodule ℂ K) (hR : Realizes TQ Kq) (hx : AddTopCond TQ Kq x) :
    Realizes (blockOp TQ (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ))
      (topFam Kq) := by
  obtain ⟨hne, hcl, hort, hspan, hlat⟩ := hR
  refine ⟨fun b => ?_, fun b => ?_, ?_, ?_, latB x TQ Kq hspan hlat hx⟩
  · cases b with
    | top =>
      rw [topFam_top]
      exact prodSub_ne_bot_of_right top_ne_bot
    | coe q =>
      rw [topFam_coe]
      exact prodSub_ne_bot_of_left (hne q)
  · cases b with
    | top =>
      rw [topFam_top]
      exact isClosed_prodSub (isClosed_bot_sub K) (isClosed_top_sub ℂ)
    | coe q =>
      rw [topFam_coe]
      exact isClosed_prodSub (hcl q) (isClosed_bot_sub ℂ)
  · intro a b hab
    cases a with
    | top =>
      cases b with
      | top => exact absurd rfl hab
      | coe q =>
        rw [topFam_top, topFam_coe]
        exact isOrtho_prodSub Submodule.isOrtho_bot_left Submodule.isOrtho_bot_right
    | coe p =>
      cases b with
      | top =>
        rw [topFam_top, topFam_coe]
        exact isOrtho_prodSub Submodule.isOrtho_bot_right Submodule.isOrtho_bot_left
      | coe q =>
        rw [topFam_coe, topFam_coe]
        exact isOrtho_prodSub (hort fun h => hab (by rw [h])) Submodule.isOrtho_bot_left
  · rw [← sumSub_univ_eq]
    exact sumSub_topFam_univ Kq hspan

theorem exists_addTop {Q : Type*} [PartialOrder Q] [Finite Q] (TQ : K →L[ℂ] K)
    (Kq : Q → Submodule ℂ K) (hqn : spectralRadius ℂ TQ = 0) (hR : Realizes TQ Kq) :
    ∃ x : K, AddTopCond TQ Kq x := by
  obtain ⟨hne, -, hort, -, hlat⟩ := hR
  let B : {S : Set Q // IsLowerSet S ∧ S ≠ Set.univ} → Submodule ℂ K := fun S =>
    ((sumSub Kq S.1)ᗮ).map (TQ : K →ₗ[ℂ] K) ⊔ (sumSub Kq S.1)ᗮᗮ
  have hB : ∀ S, B S ≠ ⊤ := by
    rintro ⟨S, hS, hSu⟩
    have hL : sumSub Kq S ∈ Lat TQ := by
      rw [hlat]
      exact ⟨S, hS, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q ∉ S := by
      by_contra hcon
      exact hSu (Set.eq_univ_of_forall fun q => by
        by_contra h
        exact hcon ⟨q, h⟩)
    refine bad_ne_top TQ (Submodule.isClosed_orthogonal _) ?_ ?_ ?_
    · intro h
      have hle : Kq q ≤ (sumSub Kq S)ᗮ := (isOrtho_sumSub Kq hort hq).le
      exact hne q (eq_bot_iff.2 (h ▸ hle))
    · intro u hu
      exact adjoint_mem_orthogonal hL.2 hu
    · intro δ hδ
      exact (norm_pow_le_of_spectralRadius TQ hqn hδ).mono fun m hm => by
        rwa [norm_adjoint_pow]
  obtain ⟨x, hx⟩ := exists_forall_notMem B hB
  refine ⟨x, fun S hS hSu ⟨g, hg, hxg⟩ => hx ⟨S, hS, hSu⟩ (mem_bad hg ?_)⟩
  have e : TQ g - x = -(x - TQ g) := by abel
  rw [e]
  exact Submodule.neg_mem _ hxg

end PartB

end AddTopAux

end ISP
