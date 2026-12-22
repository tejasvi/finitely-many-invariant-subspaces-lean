import ISP.Spec5

/-!
# Spectral bands of a positive operator (an auxiliary fact for Lemma 6.3)

Let `P` be positive and injective, and not bounded below. Then `P` has nonzero, closed, pairwise
orthogonal, `P`-invariant subspaces `F_k` and numbers `λ_k > 0` with `λ_{k+1} ≤ ρ_k λ_k` and
`λ_k/2 ‖v‖² ≤ ⟨P v, v⟩ ≤ λ_k ‖v‖²` on `F_k`.

Proof, with the continuous functional calculus of the selfadjoint operator `P`:
* `σ(P) ∩ (0, ε) ≠ ∅` for every `ε > 0`. Otherwise `σ(P) ⊆ {0} ∪ [ε, ∞)`, and for the ramp
  `r(t) = max(0, 1 - t/ε)` we get `P r(P) = (t r(t))(P) = 0`, so `r(P) = 0` by injectivity; hence
  `r = 0` on `σ(P)`, so `0 ∉ σ(P)` and `σ(P) ⊆ [ε, ∞)`. Then `P ≥ ε`, i.e.
  `⟨P h, h⟩ ≥ ε ‖h‖²` for all `h`, which contradicts the hypothesis.
* Choose `s_0 ∈ σ(P) ∩ (0, 1)` and `s_{k+1} ∈ σ(P) ∩ (0, min(ρ_k, 1/2) s_k)`, and put
  `λ_k = 4 s_k / 3`. For the tent `φ_k(t) = max(0, 1 - 3|t - s_k|/s_k)`, which vanishes outside
  `(2 s_k/3, 4 s_k/3) = (λ_k/2, λ_k)` and equals `1` at `s_k`, let `F_k` be the closure of the range
  of `φ_k(P)`.
* `F_k ≠ 0` since `φ_k(s_k) ≠ 0`; `F_k` is `P`-invariant since `P` commutes with `φ_k(P)`; the
  `F_k` are pairwise orthogonal since `φ_i φ_j = 0` for `i ≠ j` (the bands are disjoint as
  `s_j ≤ s_i/2` for `j > i`). For `v = φ_k(P) w`, `⟨P v, v⟩ = ⟨(φ_k t φ_k)(P) w, w⟩` and
  `‖v‖² = ⟨φ_k²(P) w, w⟩`, and `λ_k/2 φ_k² ≤ t φ_k² ≤ λ_k φ_k²` gives the bounds by monotonicity of
  the functional calculus; they extend to the closure by continuity.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace Bands

/-! ### Two continuous functions -/

/-- The ramp `t ↦ max 0 (1 - t/ε)`, equal to `1` at `0` and to `0` on `[ε, ∞)`. -/
noncomputable def ramp (ε t : ℝ) : ℝ := max 0 (1 - t / ε)

theorem continuous_ramp (ε : ℝ) : Continuous (ramp ε) :=
  continuous_const.max (continuous_const.sub (continuous_id.div_const ε))

theorem ramp_zero (ε : ℝ) : ramp ε 0 = 1 := by
  unfold ramp
  rw [zero_div, sub_zero]
  exact max_eq_right zero_le_one

theorem ramp_eq_zero {ε t : ℝ} (hε : 0 < ε) (h : ε ≤ t) : ramp ε t = 0 := by
  unfold ramp
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ hε, one_mul]
  exact h

/-- The tent `t ↦ max 0 (1 - 3|t - c|/c)`, equal to `1` at `c` and vanishing outside
`(2c/3, 4c/3)`. -/
noncomputable def tent (c t : ℝ) : ℝ := max 0 (1 - 3 * |t - c| / c)

theorem continuous_tent (c : ℝ) : Continuous (tent c) :=
  continuous_const.max (continuous_const.sub
    ((continuous_const.mul (continuous_id.sub continuous_const).abs).div_const c))

theorem tent_self (c : ℝ) : tent c c = 1 := by
  unfold tent
  rw [sub_self, abs_zero, mul_zero, zero_div, sub_zero]
  exact max_eq_right zero_le_one

theorem tent_eq_zero {c t : ℝ} (hc : 0 < c) (h : t ≤ 2 * c / 3 ∨ 4 * c / 3 ≤ t) :
    tent c t = 0 := by
  unfold tent
  apply max_eq_left
  have h1 : c / 3 ≤ |t - c| := by
    rcases h with h | h
    · exact le_trans (by linarith) (neg_le_abs (t - c))
    · exact le_trans (by linarith) (le_abs_self (t - c))
  rw [sub_nonpos, le_div_iff₀ hc]
  linarith

theorem mem_of_tent_ne_zero {c t : ℝ} (hc : 0 < c) (h : tent c t ≠ 0) :
    2 * c / 3 < t ∧ t < 4 * c / 3 := by
  by_contra hcon
  rw [not_and_or, not_lt, not_lt] at hcon
  exact h (tent_eq_zero hc hcon)

theorem tent_band {c : ℝ} (hc : 0 < c) (t : ℝ) :
    2 * c / 3 * (tent c t * tent c t) ≤ tent c t * t * tent c t ∧
      tent c t * t * tent c t ≤ 4 * c / 3 * (tent c t * tent c t) := by
  by_cases h : tent c t = 0
  · rw [h]
    simp
  · obtain ⟨h1, h2⟩ := mem_of_tent_ne_zero hc h
    have hu : 0 ≤ tent c t * tent c t := mul_self_nonneg _
    constructor <;> nlinarith

theorem tent_mul_eq_zero {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hcc : c' ≤ c / 2) (t : ℝ) :
    tent c' t * tent c t = 0 := by
  by_contra h
  obtain ⟨-, h2⟩ := mem_of_tent_ne_zero hc' (left_ne_zero_of_mul h)
  obtain ⟨h1, -⟩ := mem_of_tent_ne_zero hc (right_ne_zero_of_mul h)
  linarith

/-- The sequence `s_0 = g 1`, `s_{k+1} = g (min (ρ k) (1/2) * s_k)`. -/
noncomputable def bandSeq (g : ℝ → ℝ) (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 1
  | k + 1 => g (min (ρ k) (1 / 2) * bandSeq g ρ k)

/-! ### Operators -/

section Op

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : H →L[ℂ] H)

theorem inner_map_left_eq {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (x y : H) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  hA.isSymmetric x y

omit [CompleteSpace H] in
theorem re_inner_smul_real (r : ℝ) (x y : H) :
    RCLike.re ⟪r • x, y⟫_ℂ = r * RCLike.re ⟪x, y⟫_ℂ := by
  rw [← algebraMap_smul ℂ r x, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul]

omit [CompleteSpace H] in
theorem re_inner_algebraMap (c : ℝ) (x : H) :
    RCLike.re ⟪algebraMap ℝ (H →L[ℂ] H) c x, x⟫_ℂ = ‖x‖ ^ 2 * c := by
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ c (1 : H →L[ℂ] H), smul_apply,
    one_apply_eq_self, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq, mul_comm]

/-- `0` is an accumulation point of `σ(P)`: `σ(P) ∩ (0, ε) ≠ ∅` for every `ε > 0`. -/
theorem exists_small (hP : P.IsPositive) (hinj : Function.Injective P)
    (hnbb : ∀ δ : ℝ, 0 < δ → ∃ h : H, RCLike.re ⟪P h, h⟫_ℂ < δ * ‖h‖ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ spectrum ℝ P, 0 < s ∧ s < ε := by
  have hsa : IsSelfAdjoint P := hP.isSelfAdjoint
  have hnn : ∀ t ∈ spectrum ℝ P, 0 ≤ t := fun t ht =>
    spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hP) ht
  by_contra hcon
  have hgap : ∀ t ∈ spectrum ℝ P, t = 0 ∨ ε ≤ t := by
    intro t ht
    by_cases h0 : t = 0
    · exact Or.inl h0
    · right
      by_contra hlt
      exact hcon ⟨t, ht, lt_of_le_of_ne (hnn t ht) (Ne.symm h0), not_le.1 hlt⟩
  have hrc := continuous_ramp ε
  -- `P r(P) = 0`
  have e1 : cfc (fun t => t * ramp ε t) P = P * cfc (ramp ε) P := by
    rw [cfc_mul (fun t => t) (ramp ε) P continuous_id'.continuousOn hrc.continuousOn,
      cfc_id' ℝ P hsa]
  have e2 : cfc (fun t => t * ramp ε t) P = 0 := by
    rw [cfc_congr (show Set.EqOn (fun t => t * ramp ε t) 0 (spectrum ℝ P) from fun t ht => by
      rcases hgap t ht with h | h
      · show t * ramp ε t = 0
        rw [h, zero_mul]
      · show t * ramp ε t = 0
        rw [ramp_eq_zero hε h, mul_zero])]
    exact cfc_zero ℝ P
  -- hence `r(P) = 0`
  have hr0 : cfc (ramp ε) P = 0 := by
    ext w
    have h1 : P (cfc (ramp ε) P w) = 0 := by
      have h2 := congrArg (fun T : H →L[ℂ] H => T w) (e1.symm.trans e2)
      simpa using h2
    rw [zero_apply]
    exact hinj (h1.trans (map_zero P).symm)
  -- so `r = 0` on `σ(P)` and `0 ∉ σ(P)`
  have hreq : Set.EqOn (ramp ε) 0 (spectrum ℝ P) :=
    eqOn_of_cfc_eq_cfc (show cfc (ramp ε) P = cfc (0 : ℝ → ℝ) P by rw [hr0, cfc_zero])
      hrc.continuousOn continuous_zero.continuousOn hsa
  have hge : ∀ t ∈ spectrum ℝ P, ε ≤ t := by
    intro t ht
    rcases hgap t ht with h | h
    · exfalso
      have h1 := hreq ht
      rw [h, ramp_zero] at h1
      exact one_ne_zero h1
    · exact h
  -- then `P ≥ ε`
  have hle : algebraMap ℝ (H →L[ℂ] H) ε ≤ P := algebraMap_le_of_le_spectrum hge hsa
  obtain ⟨h, hh⟩ := hnbb ε hε
  have hpos := (ContinuousLinearMap.le_def.1 hle).re_inner_nonneg_left h
  rw [sub_apply, inner_sub_left, map_sub, re_inner_algebraMap] at hpos
  linarith

/-- `F = closure (ran φ(P))` for the tent `φ` centred at `c`. -/
noncomputable def bandSub (c : ℝ) : Submodule ℂ H :=
  (LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure

theorem bandSub_ne_bot (hsa : IsSelfAdjoint P) {c : ℝ} (hc : c ∈ spectrum ℝ P) :
    bandSub P c ≠ ⊥ := by
  intro hb
  have hR : LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ ⊥ :=
    (Submodule.le_topologicalClosure _).trans hb.le
  have hΦ : cfc (tent c) P = 0 := by
    ext w
    have hw : ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) w ∈ LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
      LinearMap.mem_range_self _ w
    have hw' := hR hw
    rw [Submodule.mem_bot] at hw'
    rw [zero_apply]
    exact hw'
  have heq : Set.EqOn (tent c) 0 (spectrum ℝ P) :=
    eqOn_of_cfc_eq_cfc (show cfc (tent c) P = cfc (0 : ℝ → ℝ) P by rw [hΦ, cfc_zero])
      (continuous_tent c).continuousOn continuous_zero.continuousOn hsa
  have h1 := heq hc
  rw [tent_self] at h1
  exact one_ne_zero h1

theorem bandSub_invariant (hsa : IsSelfAdjoint P) (c : ℝ) :
    ∀ v ∈ bandSub P c, P v ∈ bandSub P c := by
  have hcomm : P * cfc (tent c) P = cfc (tent c) P * P := by
    have h := cfc_commute_cfc (fun t : ℝ => t) (tent c) P
    rw [cfc_id' ℝ P hsa] at h
    exact h.eq
  have hR : ∀ v ∈ LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H),
      P v ∈ LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    rintro v ⟨w, rfl⟩
    refine ⟨P w, ?_⟩
    have h := congrArg (fun T : H →L[ℂ] H => T w) hcomm
    simp only [mul_apply_eq_comp] at h
    exact h.symm
  have h1 : LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      (bandSub P c).comap (P : H →ₗ[ℂ] H) := fun x hx =>
    Submodule.le_topologicalClosure _ (hR x hx)
  have h2 : IsClosed (((bandSub P c).comap (P : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage P.continuous
  exact fun x hx => Submodule.topologicalClosure_minimal _ h1 h2 hx

theorem bandSub_bounds (hsa : IsSelfAdjoint P) {c : ℝ} (hc0 : 0 < c) :
    ∀ v ∈ bandSub P c, 2 * c / 3 * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ ∧
      RCLike.re ⟪P v, v⟫_ℂ ≤ 4 * c / 3 * ‖v‖ ^ 2 := by
  have hΦsa : IsSelfAdjoint (cfc (tent c) P) := cfc_predicate (tent c) P
  have htc := continuous_tent c
  -- `φ t φ` and `φ φ` in the functional calculus
  have hA : cfc (fun t => tent c t * t * tent c t) P =
      cfc (tent c) P * P * cfc (tent c) P := by
    rw [cfc_mul (fun t => tent c t * t) (tent c) P (htc.mul continuous_id).continuousOn
        htc.continuousOn,
      cfc_mul (tent c) (fun t => t) P htc.continuousOn continuous_id'.continuousOn,
      cfc_id' ℝ P hsa]
  have hB : cfc (fun t => tent c t * tent c t) P = cfc (tent c) P * cfc (tent c) P :=
    cfc_mul (tent c) (tent c) P htc.continuousOn htc.continuousOn
  have hC : ∀ r : ℝ, cfc (fun t => r * (tent c t * tent c t)) P =
      r • (cfc (tent c) P * cfc (tent c) P) := fun r => by
    rw [cfc_const_mul r (fun t => tent c t * tent c t) P (htc.mul htc).continuousOn, hB]
  have hlow : (2 * c / 3) • (cfc (tent c) P * cfc (tent c) P) ≤
      cfc (tent c) P * P * cfc (tent c) P := by
    rw [← hC, ← hA]
    exact cfc_mono (fun t _ => (tent_band hc0 t).1)
      (continuous_const.mul (htc.mul htc)).continuousOn
      ((htc.mul continuous_id).mul htc).continuousOn
  have hupp : cfc (tent c) P * P * cfc (tent c) P ≤
      (4 * c / 3) • (cfc (tent c) P * cfc (tent c) P) := by
    rw [← hC, ← hA]
    exact cfc_mono (fun t _ => (tent_band hc0 t).2)
      ((htc.mul continuous_id).mul htc).continuousOn
      (continuous_const.mul (htc.mul htc)).continuousOn
  -- the bounds on the range of `φ(P)`
  have hR : ∀ w : H, 2 * c / 3 * ‖cfc (tent c) P w‖ ^ 2 ≤
      RCLike.re ⟪P (cfc (tent c) P w), cfc (tent c) P w⟫_ℂ ∧
      RCLike.re ⟪P (cfc (tent c) P w), cfc (tent c) P w⟫_ℂ ≤
        4 * c / 3 * ‖cfc (tent c) P w‖ ^ 2 := by
    intro w
    have e1 : RCLike.re ⟪P (cfc (tent c) P w), cfc (tent c) P w⟫_ℂ =
        RCLike.re ⟪(cfc (tent c) P * P * cfc (tent c) P) w, w⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        inner_map_left_eq hΦsa (P (cfc (tent c) P w)) w]
    have e2 : ‖cfc (tent c) P w‖ ^ 2 =
        RCLike.re ⟪(cfc (tent c) P * cfc (tent c) P) w, w⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (cfc (tent c) P w), mul_apply_eq_comp,
        inner_map_left_eq hΦsa (cfc (tent c) P w) w]
    have l1 := (ContinuousLinearMap.le_def.1 hlow).re_inner_nonneg_left w
    have l2 := (ContinuousLinearMap.le_def.1 hupp).re_inner_nonneg_left w
    rw [sub_apply, inner_sub_left, map_sub, smul_apply, re_inner_smul_real] at l1
    rw [sub_apply, inner_sub_left, map_sub, smul_apply, re_inner_smul_real] at l2
    rw [e1, e2]
    constructor <;> linarith
  -- the closure
  have hq : Continuous fun v : H => RCLike.re ⟪P v, v⟫_ℂ :=
    RCLike.continuous_re.comp (P.continuous.inner continuous_id)
  have hn : Continuous fun v : H => ‖v‖ ^ 2 := continuous_norm.pow 2
  have hS : IsClosed {v : H | 2 * c / 3 * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ ∧
      RCLike.re ⟪P v, v⟫_ℂ ≤ 4 * c / 3 * ‖v‖ ^ 2} :=
    (isClosed_le (continuous_const.mul hn) hq).inter (isClosed_le hq (continuous_const.mul hn))
  have hsub : (LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) : Set H) ⊆
      {v : H | 2 * c / 3 * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ ∧
        RCLike.re ⟪P v, v⟫_ℂ ≤ 4 * c / 3 * ‖v‖ ^ 2} := by
    rintro _ ⟨w, rfl⟩
    exact hR w
  intro v hv
  exact closure_minimal hsub hS hv

theorem bandSub_ortho {c c' : ℝ} (hc0 : 0 < c) (hc'0 : 0 < c')
    (hcc : c' ≤ c / 2) : bandSub P c ⟂ bandSub P c' := by
  have hΦ'sa : IsSelfAdjoint (cfc (tent c') P) := cfc_predicate (tent c') P
  have hprod : cfc (tent c') P * cfc (tent c) P = 0 := by
    rw [← cfc_mul (tent c') (tent c) P (continuous_tent c').continuousOn
      (continuous_tent c).continuousOn]
    rw [cfc_congr (show Set.EqOn (fun t => tent c' t * tent c t) 0 (spectrum ℝ P) from
      fun t _ => tent_mul_eq_zero hc0 hc'0 hcc t)]
    exact cfc_zero ℝ P
  have hRR : LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      (LinearMap.range ((cfc (tent c') P : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    show ⟪cfc (tent c') P y, cfc (tent c) P x⟫_ℂ = 0
    rw [inner_map_left_eq hΦ'sa y (cfc (tent c) P x)]
    have h0 : cfc (tent c') P (cfc (tent c) P x) = 0 := by
      have h1 := congrArg (fun T : H →L[ℂ] H => T x) hprod
      simpa using h1
    rw [h0, inner_zero_right]
  have h1 : LinearMap.range ((cfc (tent c) P : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ (bandSub P c')ᗮ := by
    unfold bandSub
    rw [Submodule.orthogonal_closure]
    exact hRR
  exact Submodule.isOrtho_iff_le.2
    (Submodule.topologicalClosure_minimal _ h1 (Submodule.isClosed_orthogonal _))

end Op

end Bands

/-- **Spectral bands**: a positive injective operator that is not bounded below has nonzero,
closed, pairwise orthogonal, invariant subspaces on which its quadratic form is comparable to
`λ_k ‖v‖²`, with `λ_k` decreasing as fast as prescribed. -/
theorem bands : bandsStmt.{u} := by
  intro H _ _ _ P hP hinj hnbb ρ hρ
  have hsa : IsSelfAdjoint P := hP.isSelfAdjoint
  -- a choice of small spectral values
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ ε : ℝ, 0 < ε → g ε ∈ spectrum ℝ P ∧ 0 < g ε ∧ g ε < ε := by
    have h : ∀ ε : ℝ, ∃ s : ℝ, 0 < ε → s ∈ spectrum ℝ P ∧ 0 < s ∧ s < ε := by
      intro ε
      by_cases hε : 0 < ε
      · obtain ⟨s, hs, hs0, hsε⟩ := Bands.exists_small P hP hinj hnbb hε
        exact ⟨s, fun _ => ⟨hs, hs0, hsε⟩⟩
      · exact ⟨0, fun h => absurd h hε⟩
    choose g hg using h
    exact ⟨g, hg⟩
  have hmin : ∀ k, 0 < min (ρ k) (1 / 2) := fun k => lt_min (hρ k) (by norm_num)
  have hs : ∀ k, Bands.bandSeq g ρ k ∈ spectrum ℝ P ∧ 0 < Bands.bandSeq g ρ k := by
    intro k
    induction k with
    | zero => exact ⟨(hg 1 one_pos).1, (hg 1 one_pos).2.1⟩
    | succ k ih =>
      have hpos : 0 < min (ρ k) (1 / 2) * Bands.bandSeq g ρ k := mul_pos (hmin k) ih.2
      exact ⟨(hg _ hpos).1, (hg _ hpos).2.1⟩
  have hsucc : ∀ k, Bands.bandSeq g ρ (k + 1) < min (ρ k) (1 / 2) * Bands.bandSeq g ρ k :=
    fun k => (hg (min (ρ k) (1 / 2) * Bands.bandSeq g ρ k) (mul_pos (hmin k) (hs k).2)).2.2
  have hhalf1 : ∀ k, Bands.bandSeq g ρ (k + 1) ≤ Bands.bandSeq g ρ k / 2 := by
    intro k
    have h1 := hsucc k
    have h2 : min (ρ k) (1 / 2) * Bands.bandSeq g ρ k ≤ 1 / 2 * Bands.bandSeq g ρ k :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hs k).2.le
    linarith
  have hanti : Antitone (Bands.bandSeq g ρ) := antitone_nat_of_succ_le fun k => by
    have h1 := hhalf1 k
    have h2 := (hs k).2
    linarith
  have hhalf : ∀ i j, i < j → Bands.bandSeq g ρ j ≤ Bands.bandSeq g ρ i / 2 := by
    intro i j hij
    have h1 : Bands.bandSeq g ρ j ≤ Bands.bandSeq g ρ (i + 1) := hanti (show i + 1 ≤ j by omega)
    have h2 := hhalf1 i
    linarith
  refine ⟨fun k => Bands.bandSub P (Bands.bandSeq g ρ k), fun k => 4 / 3 * Bands.bandSeq g ρ k,
    fun k => Submodule.isClosed_topologicalClosure _,
    fun k => Bands.bandSub_ne_bot P hsa (hs k).1, ?_, fun k => Bands.bandSub_invariant P hsa _,
    fun k => mul_pos (by norm_num) (hs k).2, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Bands.bandSub_ortho P (hs i).2 (hs j).2 (hhalf i j h)
    · exact (Bands.bandSub_ortho P (hs j).2 (hs i).2 (hhalf j i h)).symm
  · intro k
    have h1 := hsucc k
    have h2 : min (ρ k) (1 / 2) * Bands.bandSeq g ρ k ≤ ρ k * Bands.bandSeq g ρ k :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hs k).2.le
    show 4 / 3 * Bands.bandSeq g ρ (k + 1) ≤ ρ k * (4 / 3 * Bands.bandSeq g ρ k)
    linarith
  · intro k v hv
    have hb := Bands.bandSub_bounds P hsa (hs k).2 v hv
    constructor
    · have e : 4 / 3 * Bands.bandSeq g ρ k / 2 = 2 * Bands.bandSeq g ρ k / 3 := by ring
      show 4 / 3 * Bands.bandSeq g ρ k / 2 * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ
      rw [e]
      exact hb.1
    · have e : 4 / 3 * Bands.bandSeq g ρ k = 4 * Bands.bandSeq g ρ k / 3 := by ring
      show RCLike.re ⟪P v, v⟫_ℂ ≤ 4 / 3 * Bands.bandSeq g ρ k * ‖v‖ ^ 2
      rw [e]
      exact hb.2

end ISP
