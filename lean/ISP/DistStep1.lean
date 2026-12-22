import ISP.DistStep1Bounds

/-!
# Theorem 8.4, Step 1: weak limit, test-vector pairing, and `ISP.dist_step1_of`

Completes Step 1 of the proof of sufficiency of Theorem 8.4 (`main.tex` l.1329–1366), given
`stmt_tv_limits` and `stmt_weak_lim`:
* along an ultrafilter `𝒰 ≤ atTop`, the bounded sequence `x_n = ‖A_i^{m_n}‖^{−1} C^{m_n} z ∈ M'`
  has a weak limit `y ∈ M'` (`stmt_weak_lim`, weak closedness);
* since `p ∈ F`, `‖x_n p‖ → 0`, so `y p = 0`, hence `y = 0` and `y i = 0`;
* dominated convergence (`tendsto_tsum_of_dominated_convergence`) together with the WOT limits
  `W_s` (`stmt_tv_limits`) gives the scalar identity
  `⟪w, W_0 z_i⟫ + ∑'_s γ_s(z) ⟪w, W_s u_i⟫ = 0` for all `w ∈ ℓ²`;
* pairing with the test vectors `ψ_n^{(t)}` (`1 ≤ t`, `n → ∞`), splitting at `m_n − 1` and using
  condition (3) forces `γ_t(z) = 0` for all `t ≥ 1`;
* therefore `W_0 z_i = 0`, and injectivity of `W_0` yields `z_i = 0`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology DistG2

namespace DistG6

variable {P : Type} [PartialOrder P] [Fintype P]

theorem real_inner_smul_right_aux (w v : ell2) (r : ℝ) :
    ⟪w, r • v⟫_ℂ = (r : ℂ) * ⟪w, v⟫_ℂ := by
  rw [← algebraMap_smul ℂ r v, inner_smul_right, RCLike.algebraMap_eq_ofReal]
  rfl

/-- Passing to an ultrafilter weak limit gives the WOT limit operators `W_s` and the scalar identity
`⟪w, W_0 z_i⟫ + ∑'_s γ_s(z) ⟪w, W_s u_i⟫ = 0` for all `w : ell2`. -/
theorem exists_scalar_id (hL : stmt_tv_limits) (hW : stmt_weak_lim)
    {d : DistData P} (hd : d.Good) {p : P} {S : Set P} {M' : Submodule ℂ (DistSp d.κ)}
    (hstep : d.IsStep p S M') {i : P} (hiS : i ∉ S) (hip : d.rk i < d.rk p) (hi : d.κ i = true)
    (hIH : ∀ i', i' ∉ S → d.rk i' < d.rk i → d.κ i' = true → ∀ x ∈ M', x i' = 0)
    {z : DistSp d.κ} (hz : z ∈ M') {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ s, 1 ≤ s → ‖gammaSeq d p S i z s‖ ≤ c * (s : ℝ) ^ Fintype.card P * d.ζ i s) :
    ∃ W : ℕ → ell2 →L[ℂ] ell2,
      (∀ s, ‖W s‖ ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s ∧
        (d.β i ^ s)⁻¹ ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s) ∧
      LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) = ⊥ ∧
      (∀ n t, 2 ≤ n → 1 ≤ t → t + 1 ≤ d.m i n →
        ‖ContinuousLinearMap.adjoint (W 0) (d.ψ i n t)‖ ≤ 8 / 2 ^ n) ∧
      (∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ d.m i n → 1 ≤ t → t + 2 ≤ d.m i n →
        ‖(d.β i : ℂ) ^ s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n) ∧
      ∀ w : ell2, ⟪w, W 0 (blockToEll2 hi (z i))⟫_ℂ +
        ∑' s : ℕ, gammaSeq d p S i z s * ⟪w, W s (d.u i)⟫_ℂ = 0 := by
  set A := (d.β i : ℂ) • d.B i
  have hinf := good_inf d hd i hi
  have htr : IsTransitive (d.B i) := hinf.1
  have hB1 : ‖d.B i‖ ≤ 1 := hinf.2.1
  have htv : TVProps (d.B i) (d.u i) (d.m i) (d.ψ i) := hinf.2.2.2.2.1
  have hβ0 : 0 < d.β i := hinf.2.2.2.2.2.1
  have hβ1 : d.β i ≤ 1 := hinf.2.2.2.2.2.2
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨W, hWot, -, hWbd, hWker, hWadj, hWpair, -⟩ :=
    hL (d.B i) (d.u i) (d.m i) (d.ψ i) (d.β i) htr hB1 htv hβ0 hβ1 𝒰 h𝒰
  obtain ⟨n₀, R, hR0, hm_big, hseq_bd⟩ := exists_seq_norm_bound hd hstep hiS hip hi hIH hz
  let seq : ℕ → DistSp d.κ := fun n =>
    if n₀ ≤ n then ((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((compOp d p S ^ d.m i n) z) else 0
  have hseq_mem : ∀ n, seq n ∈ M' := fun n => by
    dsimp only [seq]
    split_ifs
    · exact Submodule.smul_mem _ _ (compOp_pow_mem hstep hz (d.m i n))
    · exact Submodule.zero_mem _
  have hseq_norm : ∀ n, ‖seq n‖ ≤ R := fun n => by
    dsimp only [seq]
    split_ifs with h
    · exact hseq_bd n h
    · rw [norm_zero]
      exact hR0
  obtain ⟨y, -, hy⟩ := hW (DistSp d.κ) seq R hseq_norm 𝒰
  have hyM : y ∈ M' := mem_of_weak_tendsto hstep.2.2.1 hseq_mem hy
  -- Show `‖seq n p‖ → 0`, hence `y p = 0`, `y = 0`, `y i = 0`.
  have hseqp_tendsto : Tendsto (fun n => ‖seq n p‖) atTop (𝓝 0) := by
    obtain ⟨K, hK0, hK⟩ := exists_finOp_zeta_bound hd p S hip hi
    have hpF : p ∈ finSeg d p S i := p_mem_finSeg hstep hip
    have hgtend : Tendsto (fun n => K * ‖z‖ * ratioConst A (d.m i) 0 *
        (((d.m i n : ℝ) + 1) ^ Fintype.card P * (2 ^ d.m i n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have hcomp := (tendsto_succ_pow_mul_inv_two_pow (Fintype.card P)).comp htv.1
      simpa only [Function.comp_def, mul_zero] using
        hcomp.const_mul (K * ‖z‖ * ratioConst A (d.m i) 0)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hgtend
    refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
    have hm := hm_big n hn
    have hApos : 0 < ‖A ^ d.m i n‖ := norm_smul_pow_pos hβ0 (hBpos n).1
    dsimp only [seq]
    simp only [hn, ↓reduceIte]
    rw [PiLp.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hApos.le), inv_mul_eq_div,
      compOp_pow_apply_of_mem_finSeg hd p S i z (d.m i n) hpF]
    have hdiv := finOp_div_bound hd p S hi z hK0 (fun t ht => (hK t ht).2)
      (r := 0) (n := n) (by omega)
    simp only [Nat.sub_zero] at hdiv
    refine (div_le_div_of_nonneg_right (norm_coord_le (blk d.κ) _ p) hApos.le).trans ?_
    simpa only [mul_assoc] using hdiv
  have hyp : y p = 0 := by
    have ht1 := hy (piIncl (blk d.κ) p (y p))
    have ht2 : Tendsto (fun n => ⟪piIncl (blk d.κ) p (y p), seq n⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
      have hmul : Tendsto (fun n => ‖y p‖ * ‖seq n p‖) (𝒰 : Filter ℕ) (𝓝 0) := by
        have := (hseqp_tendsto.const_mul ‖y p‖).mono_left h𝒰
        simpa only [mul_zero] using this
      refine squeeze_zero_norm (fun n => ?_) hmul
      rw [inner_piIncl_left]
      exact norm_inner_le_norm _ _
    have h0 : ⟪piIncl (blk d.κ) p (y p), y⟫_ℂ = 0 := tendsto_nhds_unique ht1 ht2
    rw [inner_piIncl_left] at h0
    exact inner_self_eq_zero.1 h0
  have hy0 : y = 0 := hstep.2.2.2.2.2 y hyM hyp
  -- Derive the scalar identity for every `w : ell2`.
  refine ⟨W, hWbd, hWker, hWadj, hWpair, fun w => ?_⟩
  let w' : DistSp d.κ := piIncl (blk d.κ) i ((blockToEll2 hi).symm w)
  have hyw : Tendsto (fun n => ⟪w, blockToEll2 hi (seq n i)⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
    have ht := hy w'
    have hwy : ⟪w', y⟫_ℂ = 0 := by rw [hy0, inner_zero_right]
    rw [hwy] at ht
    refine ht.congr fun n => ?_
    change ⟪piIncl (blk d.κ) i ((blockToEll2 hi).symm w), seq n⟫_ℂ = _
    rw [inner_piIncl_left, ← (blockToEll2 hi).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  let Fop : ℕ → ℕ → ell2 →L[ℂ] ell2 := fun s n => ‖A ^ d.m i n‖⁻¹ • A ^ (d.m i n - s)
  have hFop_tendsto : ∀ (s : ℕ) (v : ell2),
      Tendsto (fun n => ⟪w, Fop s n v⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, W s v⟫_ℂ) := fun s v =>
    (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWot s)) v w
  let term : ℕ → ℕ → ℂ := fun n s =>
    if s ≤ d.m i n then gammaSeq d p S i z s * ⟪w, Fop s n (d.u i)⟫_ℂ else 0
  have hbound_sum : Summable fun s : ℕ =>
      (‖w‖ * ‖d.u i‖) * (‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s) := by
    have h := summable_gamma_mul_ratioConst hd p S hi z hc0 hc (Nat.zero_le (Fintype.card P))
    simpa only [add_zero] using h.mul_left (‖w‖ * ‖d.u i‖)
  have hterm_tendsto : ∀ s : ℕ,
      Tendsto (fun n => term n s) (𝒰 : Filter ℕ)
        (𝓝 (gammaSeq d p S i z s * ⟪w, W s (d.u i)⟫_ℂ)) := by
    intro s
    have hlim := (hFop_tendsto s (d.u i)).const_mul (gammaSeq d p S i z s)
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), s ≤ d.m i n := h𝒰 (tendsto_atTop.1 htv.1 s)
    refine hlim.congr' (hev.mono fun n hn => ?_)
    dsimp only [term]
    simp only [hn, ↓reduceIte]
  have hterm_bound : ∀ n s : ℕ,
      ‖term n s‖ ≤ (‖w‖ * ‖d.u i‖) * (‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s) := by
    intro n s
    dsimp only [term]
    split_ifs with hs
    · have hApos : 0 < ‖A ^ d.m i n‖ := norm_smul_pow_pos hβ0 (hBpos n).1
      have hFnorm : ‖Fop s n‖ ≤ ratioConst A (d.m i) s := by
        dsimp only [Fop]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hApos.le), inv_mul_eq_div]
        exact norm_pow_sub_div_le_ratioConst hβ0 (htv.2.2.1 s) hs
      calc ‖gammaSeq d p S i z s * ⟪w, Fop s n (d.u i)⟫_ℂ‖
          = ‖gammaSeq d p S i z s‖ * ‖⟪w, Fop s n (d.u i)⟫_ℂ‖ := norm_mul _ _
        _ ≤ ‖gammaSeq d p S i z s‖ * (‖w‖ * ‖Fop s n (d.u i)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ ‖gammaSeq d p S i z s‖ * (‖w‖ * (‖Fop s n‖ * ‖d.u i‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ((Fop s n).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖gammaSeq d p S i z s‖ * (‖w‖ * (ratioConst A (d.m i) s * ‖d.u i‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFnorm (norm_nonneg _))
                (norm_nonneg _)) (norm_nonneg _)
        _ = (‖w‖ * ‖d.u i‖) * (‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s) := by ring
    · rw [norm_zero]
      have := ratioConst_nonneg hd hi s
      positivity
  have htsum_tendsto : Tendsto (fun n => ∑' s : ℕ, term n s) (𝒰 : Filter ℕ)
      (𝓝 (∑' s : ℕ, gammaSeq d p S i z s * ⟪w, W s (d.u i)⟫_ℂ)) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hterm_tendsto
      (Eventually.of_forall hterm_bound)
  have hsum_tendsto : Tendsto (fun n => ⟪w, Fop 0 n (blockToEll2 hi (z i))⟫_ℂ + ∑' s : ℕ, term n s)
      (𝒰 : Filter ℕ)
      (𝓝 (⟪w, W 0 (blockToEll2 hi (z i))⟫_ℂ +
        ∑' s : ℕ, gammaSeq d p S i z s * ⟪w, W s (d.u i)⟫_ℂ)) :=
    (hFop_tendsto 0 (blockToEll2 hi (z i))).add htsum_tendsto
  have hev_eq : ∀ᶠ n in (𝒰 : Filter ℕ),
      ⟪w, Fop 0 n (blockToEll2 hi (z i))⟫_ℂ + ∑' s : ℕ, term n s =
        ⟪w, blockToEll2 hi (seq n i)⟫_ℂ := by
    have hev_n₀ : ∀ᶠ n in (𝒰 : Filter ℕ), n₀ ≤ n :=
      h𝒰 (eventually_atTop.2 ⟨n₀, fun _ hn => hn⟩)
    refine hev_n₀.mono fun n hn => ?_
    have hts : ∑' s : ℕ, term n s =
        ∑ s ∈ Finset.Icc 1 (d.m i n), gammaSeq d p S i z s * ⟪w, Fop s n (d.u i)⟫_ℂ := by
      rw [tsum_eq_sum (s := Finset.Icc 1 (d.m i n))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hle : s ≤ d.m i n := (Finset.mem_Icc.1 hs).2
        dsimp only [term]
        simp only [hle, ↓reduceIte]
      · intro s hs
        dsimp only [term]
        by_cases hle : s ≤ d.m i n
        · have hs0 : s = 0 := by
            by_contra hne
            exact hs (Finset.mem_Icc.2 ⟨by omega, hle⟩)
          subst hs0
          simp [gammaSeq]
        · simp only [hle, ↓reduceIte]
    rw [hts]
    dsimp only [seq]
    simp only [hn, ↓reduceIte]
    rw [PiLp.smul_apply, map_smul, blockToEll2_compOp_pow_i hd p S hiS hip hi,
      inner_smul_right, inner_add_right, mul_add, inner_sum, Finset.mul_sum]
    congr 1
    · dsimp only [Fop]
      rw [Nat.sub_zero, smul_apply, real_inner_smul_right_aux]
    · refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [Fop]
      rw [inner_smul_right, smul_apply, real_inner_smul_right_aux]
      ring
  exact tendsto_nhds_unique (hsum_tendsto.congr' hev_eq) hyw

/-- Pairing the scalar identity with the test vectors `ψ_n^{(t)}` (`n → ∞`) forces `γ_t(z) = 0`
for every `t ≥ 1`. -/
theorem gammaSeq_eq_zero {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hi : d.κ i = true) (z : DistSp d.κ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ s, 1 ≤ s → ‖gammaSeq d p S i z s‖ ≤ c * (s : ℝ) ^ Fintype.card P * d.ζ i s)
    {W : ℕ → ell2 →L[ℂ] ell2}
    (hWbd : ∀ s, ‖W s‖ ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s ∧
      (d.β i ^ s)⁻¹ ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s)
    (hWadj : ∀ n t, 2 ≤ n → 1 ≤ t → t + 1 ≤ d.m i n →
      ‖ContinuousLinearMap.adjoint (W 0) (d.ψ i n t)‖ ≤ 8 / 2 ^ n)
    (hWpair : ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ d.m i n → 1 ≤ t → t + 2 ≤ d.m i n →
      ‖(d.β i : ℂ) ^ s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n)
    (hid : ∀ w : ell2, ⟪w, W 0 (blockToEll2 hi (z i))⟫_ℂ +
      ∑' s : ℕ, gammaSeq d p S i z s * ⟪w, W s (d.u i)⟫_ℂ = 0)
    {t : ℕ} (ht : 1 ≤ t) : gammaSeq d p S i z t = 0 := by
  set A := (d.β i : ℂ) • d.B i
  have hinf := good_inf d hd i hi
  have htv := hinf.2.2.2.2.1
  have hβ0 : 0 < d.β i := hinf.2.2.2.2.2.1
  have hγC_sum : Summable fun s : ℕ => ‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s := by
    simpa only [add_zero] using
      summable_gamma_mul_ratioConst hd p S hi z hc0 hc (Nat.zero_le (Fintype.card P))
  set SγC : ℝ := ∑' s : ℕ, ‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s
  let tailE : ℕ → ℝ := fun k =>
    ∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ Fintype.card P * (2 ^ (j + k) : ℝ)⁻¹
  let E : ℕ → ℝ := fun n =>
    (8 / (2 : ℝ) ^ n) * ‖z i‖ + (4 / (2 : ℝ) ^ n) * SγC +
      (c * ‖d.u i‖) * tailE (d.m i n - 1)
  have hE_tendsto : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (8 / (2 : ℝ) ^ n) * ‖z i‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_const_div_two_pow 8).mul_const ‖z i‖
    have h2 : Tendsto (fun n : ℕ => (4 / (2 : ℝ) ^ n) * SγC) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_const_div_two_pow 4).mul_const SγC
    have h3 : Tendsto (fun n : ℕ => (c * ‖d.u i‖) * tailE (d.m i n - 1)) atTop (𝓝 0) := by
      have ht0 : Tendsto tailE atTop (𝓝 0) :=
        tendsto_sum_nat_add fun s : ℕ => (s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹
      have hcomp := ht0.comp (tendsto_sub_one_atTop htv.1)
      simpa only [Function.comp_def, mul_zero] using hcomp.const_mul (c * ‖d.u i‖)
    simpa only [add_zero] using (h1.add h2).add h3
  have hev : ∀ᶠ n in atTop,
      ‖gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ ≤ E n := by
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (tendsto_atTop.1 htv.1 (t + 2))
    refine eventually_atTop.2 ⟨max 2 n₁, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := (le_max_left 2 n₁).trans hn
    have htm : t + 2 ≤ d.m i n := hn₁ n ((le_max_right 2 n₁).trans hn)
    set K : ℕ := d.m i n - 1
    have htK : t ∈ Finset.range K := Finset.mem_range.2 (by omega)
    let f : ℕ → ℂ := fun s => gammaSeq d p S i z s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ
    have hf_sum : Summable f := by
      refine Summable.of_norm_bounded (hγC_sum.mul_left (‖d.ψ i n t‖ * ‖d.u i‖)) fun s => ?_
      dsimp only [f]
      rw [norm_mul]
      calc ‖gammaSeq d p S i z s‖ * ‖⟪d.ψ i n t, W s (d.u i)⟫_ℂ‖
          ≤ ‖gammaSeq d p S i z s‖ * (‖d.ψ i n t‖ * ‖W s (d.u i)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ ‖gammaSeq d p S i z s‖ * (‖d.ψ i n t‖ * (‖W s‖ * ‖d.u i‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ((W s).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖gammaSeq d p S i z s‖ * (‖d.ψ i n t‖ * (ratioConst A (d.m i) s * ‖d.u i‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hWbd s).1 (norm_nonneg _))
                (norm_nonneg _)) (norm_nonneg _)
        _ = (‖d.ψ i n t‖ * ‖d.u i‖) * (‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s) := by ring
    have hsplit : (∑ s ∈ Finset.range K, f s) + ∑' j : ℕ, f (j + K) = ∑' s : ℕ, f s :=
      hf_sum.sum_add_tsum_nat_add K
    have hid_n := hid (d.ψ i n t)
    have hdecomp : gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹) =
        -⟪d.ψ i n t, W 0 (blockToEll2 hi (z i))⟫_ℂ -
          ((∑ s ∈ Finset.range K, f s) - gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)) -
          ∑' j : ℕ, f (j + K) := by
      have h0 : ⟪d.ψ i n t, W 0 (blockToEll2 hi (z i))⟫_ℂ +
          ((∑ s ∈ Finset.range K, f s) + ∑' j : ℕ, f (j + K)) = 0 := by
        rw [hsplit]
        exact hid_n
      linear_combination h0
    have hterm1 : ‖⟪d.ψ i n t, W 0 (blockToEll2 hi (z i))⟫_ℂ‖ ≤ (8 / (2 : ℝ) ^ n) * ‖z i‖ := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      calc ‖⟪ContinuousLinearMap.adjoint (W 0) (d.ψ i n t), blockToEll2 hi (z i)⟫_ℂ‖
          ≤ ‖ContinuousLinearMap.adjoint (W 0) (d.ψ i n t)‖ * ‖blockToEll2 hi (z i)‖ :=
            norm_inner_le_norm _ _
        _ = ‖ContinuousLinearMap.adjoint (W 0) (d.ψ i n t)‖ * ‖z i‖ := by
            rw [(blockToEll2 hi).norm_map]
        _ ≤ (8 / (2 : ℝ) ^ n) * ‖z i‖ :=
            mul_le_mul_of_nonneg_right (hWadj n t hn2 ht (by omega)) (norm_nonneg _)
    have hterm2 : ‖(∑ s ∈ Finset.range K, f s) -
        gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ ≤ (4 / (2 : ℝ) ^ n) * SγC := by
      have hsing : gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹) =
          ∑ s ∈ Finset.range K,
            if s = t then gammaSeq d p S i z s * (((d.β i ^ s : ℝ) : ℂ)⁻¹) else 0 := by
        rw [Finset.sum_ite_eq' (Finset.range K) t]
        simp only [htK, ↓reduceIte]
      rw [hsing, ← Finset.sum_sub_distrib]
      have hsum_le : ‖∑ s ∈ Finset.range K, (f s -
            if s = t then gammaSeq d p S i z s * (((d.β i ^ s : ℝ) : ℂ)⁻¹) else 0)‖ ≤
          ∑ s ∈ Finset.range K,
            (4 / (2 : ℝ) ^ n) * (‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
        have hsK : s < K := Finset.mem_range.1 hs
        by_cases hs0 : s = 0
        · subst hs0
          have h0t : (0 : ℕ) ≠ t := by omega
          simp only [f, gammaSeq, ↓reduceIte, zero_mul, h0t, sub_zero, norm_zero, mul_zero]
          exact le_rfl
        · have hs1 : 1 ≤ s := by omega
          have hsm : s + 2 ≤ d.m i n := by omega
          have hp := hWpair n s t hn2 hs1 hsm ht htm
          have hβs : (d.β i : ℂ) ^ s ≠ 0 := pow_ne_zero s (Complex.ofReal_ne_zero.2 hβ0.ne')
          have hrew : f s - (if s = t then gammaSeq d p S i z s * (((d.β i ^ s : ℝ) : ℂ)⁻¹) else 0) =
              gammaSeq d p S i z s * ((d.β i : ℂ) ^ s)⁻¹ *
                ((d.β i : ℂ) ^ s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ - (if s = t then 1 else 0)) := by
            dsimp only [f]
            split_ifs
            · field_simp [hβs]
              push_cast
              ring
            · field_simp [hβs]
              ring
          rw [hrew, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hβ0.le]
          calc ‖gammaSeq d p S i z s‖ * (d.β i ^ s)⁻¹ *
                ‖(d.β i : ℂ) ^ s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ - (if s = t then 1 else 0)‖
              ≤ ‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s * (4 / (2 : ℝ) ^ n) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hWbd s).2 (norm_nonneg _)) hp
                  (norm_nonneg _) (mul_nonneg (norm_nonneg _) (ratioConst_nonneg hd hi s))
            _ = (4 / (2 : ℝ) ^ n) * (‖gammaSeq d p S i z s‖ * ratioConst A (d.m i) s) := by ring
      refine hsum_le.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hγC_sum.sum_le_tsum (Finset.range K) fun s _ =>
        mul_nonneg (norm_nonneg _) (ratioConst_nonneg hd hi s)
    have hterm3 : ‖∑' j : ℕ, f (j + K)‖ ≤ (c * ‖d.u i‖) * tailE K := by
      have htsum_b : Summable fun j : ℕ =>
          (c * ‖d.u i‖) * (((j + K : ℕ) : ℝ) ^ Fintype.card P * (2 ^ (j + K) : ℝ)⁻¹) :=
        ((summable_nat_add_iff K).2 (summable_pow_mul_inv_two_pow (Fintype.card P))).mul_left
          (c * ‖d.u i‖)
      rw [← tsum_mul_left]
      refine tsum_of_norm_bounded htsum_b.hasSum fun j => ?_
      set s := j + K
      have hs1 : 1 ≤ s := by omega
      have hms : d.m i n ≤ s + 2 := by omega
      have hψle : ‖d.ψ i n t‖ ≤ ‖d.ψ i n 1‖ := htv.2.2.2.1 n t ht
      have hζ := ((good_zeta d hd i hi).2.2 s).2 s (by omega) ‖d.ψ i n 1‖
        (Or.inr ⟨n, hn2, hms, rfl⟩)
      have hζ0 : 0 < d.ζ i s := (good_zeta d hd i hi).2.1 s
      have hC0 : 0 ≤ ratioConst A (d.m i) s := ratioConst_nonneg hd hi s
      have hprod : d.ζ i s * ratioConst A (d.m i) s * ‖d.ψ i n 1‖ ≤ (2 ^ s : ℝ)⁻¹ := by
        have h1 : d.ζ i s * ratioConst A (d.m i) s * ‖d.ψ i n 1‖ * 2 ^ s ≤ 1 := by
          have : d.ζ i s * ratioConst A (d.m i) s * ‖d.ψ i n 1‖ ≤
              d.ζ i s * ratioConst A (d.m i) s * (1 + ‖d.ψ i n 1‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hζ0.le hC0)
          exact (mul_le_mul_of_nonneg_right this (by positivity)).trans hζ
        rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
        exact h1
      dsimp only [f]
      rw [norm_mul]
      calc ‖gammaSeq d p S i z s‖ * ‖⟪d.ψ i n t, W s (d.u i)⟫_ℂ‖
          ≤ (c * (s : ℝ) ^ Fintype.card P * d.ζ i s) * (‖d.ψ i n t‖ * ‖W s (d.u i)‖) :=
            mul_le_mul (hc s hs1) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
        _ ≤ (c * (s : ℝ) ^ Fintype.card P * d.ζ i s) *
              (‖d.ψ i n 1‖ * (ratioConst A (d.m i) s * ‖d.u i‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul hψle ?_ (norm_nonneg _) (norm_nonneg _)
            exact ((W s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hWbd s).1 (norm_nonneg _))
        _ = (c * ‖d.u i‖) * (s : ℝ) ^ Fintype.card P *
              (d.ζ i s * ratioConst A (d.m i) s * ‖d.ψ i n 1‖) := by ring
        _ ≤ (c * ‖d.u i‖) * (s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (c * ‖d.u i‖) * ((s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹) := by ring
    rw [hdecomp]
    calc ‖-⟪d.ψ i n t, W 0 (blockToEll2 hi (z i))⟫_ℂ -
            ((∑ s ∈ Finset.range K, f s) - gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)) -
            ∑' j : ℕ, f (j + K)‖
        ≤ ‖-⟪d.ψ i n t, W 0 (blockToEll2 hi (z i))⟫_ℂ -
            ((∑ s ∈ Finset.range K, f s) - gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹))‖ +
            ‖∑' j : ℕ, f (j + K)‖ := norm_sub_le _ _
      _ ≤ ‖-⟪d.ψ i n t, W 0 (blockToEll2 hi (z i))⟫_ℂ‖ +
            ‖(∑ s ∈ Finset.range K, f s) - gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ +
            ‖∑' j : ℕ, f (j + K)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖⟪d.ψ i n t, W 0 (blockToEll2 hi (z i))⟫_ℂ‖ +
            ‖(∑ s ∈ Finset.range K, f s) - gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ +
            ‖∑' j : ℕ, f (j + K)‖ := by rw [norm_neg]
      _ ≤ E n := by
          dsimp only [E]
          linarith
  have hle0 : ‖gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ ≤ 0 :=
    ge_of_tendsto hE_tendsto hev
  have hmul0 : gammaSeq d p S i z t * (((d.β i ^ t : ℝ) : ℂ)⁻¹) = 0 :=
    norm_le_zero_iff.1 hle0
  have hne : (((d.β i ^ t : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos hβ0 t).ne')
  exact (mul_eq_zero.1 hmul0).resolve_right hne

end DistG6

open DistG6 in
/-- **Theorem 8.4**, Step 1 of the proof of sufficiency (`main.tex` l.1329–1366), given
`stmt_tv_limits` and `stmt_weak_lim`. -/
theorem dist_step1_of (hL : stmt_tv_limits) (hW : stmt_weak_lim) : stmt_dist_step1 := by
  intro P _ _ d p S M' hd hstep _ i hiS hip hi hIH z hz
  obtain ⟨c, hc0, hc⟩ := exists_gamma_bound hd p S hip hi z
  obtain ⟨W, hWbd, hWker, hWadj, hWpair, hid⟩ :=
    exists_scalar_id hL hW hd hstep hiS hip hi hIH hz hc0 hc
  have hγ0 : ∀ s : ℕ, gammaSeq d p S i z s = 0 := fun s => by
    cases s with
    | zero => rfl
    | succ s' =>
      exact gammaSeq_eq_zero hd p S hi z hc0 hc hWbd hWadj hWpair hid (Nat.succ_pos s')
  have h0 := hid (W 0 (blockToEll2 hi (z i)))
  simp only [hγ0, zero_mul, tsum_zero, add_zero] at h0
  have hWz : W 0 (blockToEll2 hi (z i)) = 0 := inner_self_eq_zero.1 h0
  have hmem : blockToEll2 hi (z i) ∈ LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) := hWz
  rw [hWker] at hmem
  have hzi : blockToEll2 hi (z i) = 0 := (Submodule.mem_bot ℂ).1 hmem
  exact (blockToEll2 hi).map_eq_zero_iff.1 hzi

end ISP
