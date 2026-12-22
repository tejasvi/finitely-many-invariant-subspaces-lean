import ISP.Spec16
import ISP.WotCluster

/-!
# Weak limits along ultrafilters, and the limit operators `W_(s)` of Lemma 7.3 and Remark 7.4

* **Weak limits along ultrafilters** (`weak_lim`). A bounded sequence `(x_n)` in a Hilbert space `H`
  converges weakly along every ultrafilter `𝒰` on `ℕ`: for each `w`, the scalars `⟪x_n, w⟫` lie in
  the compact disc of radius `r ‖w‖`, so they converge along `𝒰` to a bounded linear functional
  `L w` of norm at most `r`, represented by a vector `y` of norm at most `r` via the Riesz
  isomorphism.
* **Limit operators `W_(s)`** (`tv_limits`). For `B` transitive with `‖B‖ ≤ 1`, `TVProps B u m ψ`,
  `0 < β ≤ 1`, `A = β B`, and an ultrafilter `𝒰 ≤ atTop`:
  - The ratios `‖A^{m_n − s}‖ / ‖A^{m_n}‖ = β^{−s} ‖B^{m_n − s}‖ / ‖B^{m_n}‖` are bounded above by
    `C_s = ratioConst A m s` and bounded below (for `s ≤ m_n`) by `β^{−s}`.
  - Applying `WotCluster.exists_wot_lim` to the sequence truncated to `s ≤ m_n` gives `W_(s)` with
    `‖W_(s)‖ ≤ C_s` and `A^{m_n − s} / ‖A^{m_n}‖ → W_(s)` in the weak operator topology along `𝒰`.
  - Passing to the WOT limit yields `A W_(s + 1) = W_(s + 1) A = W_(s)`; for `s = 0` the factors
    `β^{m_n}` cancel, so `cor_W_gen` gives `ker W_(0) = 0`.
  - The finite-stage estimates of Lemma 7.3(a) and (b) pass to the limit along `𝒰`, yielding
    `‖W_(0)^* ψ_n^{(t)}‖ ≤ 8 / 2^n` and `‖β^s ⟨W_(s) u, ψ_n^{(t)}⟩ − δ_{st}‖ ≤ 4 / 2^n`.
  - For `s = t = 1`, if `u = A w` then `W_(1) u = W_(0) w`, so
    `1 − 4 / 2^n ≤ β ‖⟨W_(0) w, ψ_n^{(1)}⟩‖ ≤ 8 ‖w‖ / 2^n` for all large `n`, a contradiction.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology Metric

namespace DistG3

section WeakLim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `‖⟪x, v⟫‖ ≤ c ‖x‖` for every `x` and `0 ≤ c`, then `‖v‖ ≤ c`. -/
theorem norm_le_of_forall_norm_inner_le {v : H} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : H, ‖⟪x, v⟫_ℂ‖ ≤ c * ‖x‖) : ‖v‖ ≤ c := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact hc
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 : ‖v‖ * ‖v‖ ≤ c * ‖v‖ := by
      calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq ‖v‖).symm
        _ = RCLike.re ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq v).symm
        _ ≤ ‖⟪v, v⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ c * ‖v‖ := h v
    exact le_of_mul_le_mul_right h1 hv0

theorem weak_lim_aux [CompleteSpace H] (x : ℕ → H) (r : ℝ) (hx : ∀ n, ‖x n‖ ≤ r)
    (𝒰 : Ultrafilter ℕ) : ∃ y : H, ‖y‖ ≤ r ∧
      ∀ w : H, Tendsto (fun n => ⟪w, x n⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, y⟫_ℂ) := by
  have hr0 : 0 ≤ r := (norm_nonneg (x 0)).trans (hx 0)
  have hbd : ∀ w n, ‖⟪x n, w⟫_ℂ‖ ≤ r * ‖w‖ := fun w n =>
    (norm_inner_le_norm (x n) w).trans (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg w))
  have hex : ∀ w : H, ∃ a : ℂ, Tendsto (fun n => ⟪x n, w⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 a) := by
    intro w
    have hle : ((𝒰.map fun n => ⟪x n, w⟫_ℂ : Ultrafilter ℂ) : Filter ℂ) ≤
        𝓟 (closedBall (0 : ℂ) (r * ‖w‖)) := by
      rw [Ultrafilter.coe_map]
      exact tendsto_principal.2 (Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hbd w n))
    obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (r * ‖w‖)).ultrafilter_le_nhds _ hle
    refine ⟨a, ?_⟩
    rw [Ultrafilter.coe_map] at ha
    exact ha
  choose L hL using hex
  have hLbd : ∀ w, ‖L w‖ ≤ r * ‖w‖ := fun w =>
    mem_closedBall_zero_iff.1 <| isClosed_closedBall.mem_of_tendsto (hL w)
      (Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hbd w n))
  have hadd : ∀ w₁ w₂, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ =>
    tendsto_nhds_unique (hL (w₁ + w₂))
      (by simpa [inner_add_right] using (hL w₁).add (hL w₂))
  have hsmul : ∀ (c : ℂ) w, L (c • w) = c • L w := fun c w =>
    tendsto_nhds_unique (hL (c • w))
      (by simpa [inner_smul_right] using (hL w).const_mul c)
  let L₀ : H →ₗ[ℂ] ℂ := { toFun := L, map_add' := hadd, map_smul' := hsmul }
  let Lc : H →L[ℂ] ℂ := L₀.mkContinuous r hLbd
  let y : H := (InnerProductSpace.toDual ℂ H).symm Lc
  have hyw : ∀ w, ⟪y, w⟫_ℂ = L w := fun w => InnerProductSpace.toDual_symm_apply
  refine ⟨y, ?_, fun w => ?_⟩
  · calc ‖y‖ = ‖Lc‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map Lc
      _ ≤ r := LinearMap.mkContinuous_norm_le L₀ hr0 hLbd
  · have h5 := (Complex.continuous_conj.tendsto (L w)).comp (hL w)
    have e1 : (starRingEnd ℂ) (L w) = ⟪w, y⟫_ℂ := by
      rw [← hyw w, inner_conj_symm]
    rw [e1] at h5
    refine h5.congr fun n => ?_
    show (starRingEnd ℂ) ⟪x n, w⟫_ℂ = ⟪w, x n⟫_ℂ
    exact inner_conj_symm _ _

end WeakLim

section Scaling

theorem norm_pow_le_one {B : ell2 →L[ℂ] ell2} (hB1 : ‖B‖ ≤ 1) (k : ℕ) : ‖B ^ k‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' B hk).trans (pow_le_one₀ (norm_nonneg B) hB1)

theorem norm_pow_ge_of_le {B : ell2 →L[ℂ] ell2} (hB1 : ‖B‖ ≤ 1) {s k : ℕ} (hsk : s ≤ k) :
    ‖B ^ k‖ ≤ ‖B ^ (k - s)‖ := by
  have e : k = s + (k - s) := by omega
  conv_lhs => rw [e, pow_add]
  calc ‖B ^ s * B ^ (k - s)‖ ≤ ‖B ^ s‖ * ‖B ^ (k - s)‖ :=
        (B ^ s).opNorm_comp_le (B ^ (k - s))
    _ ≤ 1 * ‖B ^ (k - s)‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le_one hB1 s) (norm_nonneg (B ^ (k - s)))
    _ = ‖B ^ (k - s)‖ := one_mul _

theorem norm_smul_pow {B : ell2 →L[ℂ] ell2} {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    ‖((β : ℂ) • B) ^ k‖ = β ^ k * ‖B ^ k‖ := by
  rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ]

theorem ratio_smul_eq {B : ell2 →L[ℂ] ell2} {β : ℝ} (hβ0 : 0 < β) {s k : ℕ} (hsk : s ≤ k) :
    ‖((β : ℂ) • B) ^ (k - s)‖ / ‖((β : ℂ) • B) ^ k‖ =
      (β ^ s)⁻¹ * (‖B ^ (k - s)‖ / ‖B ^ k‖) := by
  have hβk : β ^ k = β ^ (k - s) * β ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsk]
  rw [norm_smul_pow hβ0.le, norm_smul_pow hβ0.le, hβk, mul_assoc (β ^ (k - s)),
    mul_div_mul_left _ _ (pow_pos hβ0 _).ne', div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

theorem real_smul_eq_complex_smul {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] (r : ℝ) (x : E) : r • x = (r : ℂ) • x :=
  (algebraMap_smul ℂ r x).symm

/-- Cancellation of `β`: for `s ≤ k`, `β^s (A^{k − s} / ‖A^k‖) = B^{k − s} / ‖B^k‖`. -/
theorem smul_norm_inv_smul_pow {B : ell2 →L[ℂ] ell2} {β : ℝ} (hβ0 : 0 < β) {k s : ℕ}
    (hsk : s ≤ k) :
    (β : ℂ) ^ s • (‖((β : ℂ) • B) ^ k‖⁻¹ • ((β : ℂ) • B) ^ (k - s)) =
      ‖B ^ k‖⁻¹ • B ^ (k - s) := by
  have hβk : β ^ s * β ^ (k - s) = β ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hsk]
  have hreal : β ^ s * (β ^ k * ‖B ^ k‖)⁻¹ * β ^ (k - s) = ‖B ^ k‖⁻¹ := by
    rw [mul_inv]
    calc β ^ s * ((β ^ k)⁻¹ * ‖B ^ k‖⁻¹) * β ^ (k - s)
        = (β ^ s * β ^ (k - s)) * (β ^ k)⁻¹ * ‖B ^ k‖⁻¹ := by ring
      _ = β ^ k * (β ^ k)⁻¹ * ‖B ^ k‖⁻¹ := by rw [hβk]
      _ = ‖B ^ k‖⁻¹ := by rw [mul_inv_cancel₀ (pow_pos hβ0 k).ne', one_mul]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [norm_smul_pow hβ0.le, smul_pow]
  simp only [smul_apply]
  rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, smul_smul, smul_smul,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, hreal]

theorem norm_inv_smul_pow_zero {B : ell2 →L[ℂ] ell2} {β : ℝ} (hβ0 : 0 < β) (k : ℕ) :
    ‖((β : ℂ) • B) ^ k‖⁻¹ • ((β : ℂ) • B) ^ (k - 0) = ‖B ^ k‖⁻¹ • B ^ k := by
  have h := smul_norm_inv_smul_pow (B := B) hβ0 (Nat.zero_le k)
  rw [pow_zero, one_smul, Nat.sub_zero] at h
  simpa only [Nat.sub_zero] using h

theorem ratioConst_bddAbove {B : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {β : ℝ} (hβ0 : 0 < β)
    (hratio : ∀ s : ℕ, BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖})
    (s : ℕ) :
    BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖((β : ℂ) • B) ^ (m n - s)‖ / ‖((β : ℂ) • B) ^ m n‖} := by
  obtain ⟨M, hM⟩ := hratio s
  refine ⟨(β ^ s)⁻¹ * M, ?_⟩
  rintro r ⟨n, hsm, rfl⟩
  rw [ratio_smul_eq hβ0 hsm]
  exact mul_le_mul_of_nonneg_left (hM ⟨n, hsm, rfl⟩) (inv_nonneg.mpr (pow_nonneg hβ0.le s))

theorem norm_F_le_ratioConst {B : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {β : ℝ} (hβ0 : 0 < β)
    (hratio : ∀ s : ℕ, BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖})
    {s n : ℕ} (hsm : s ≤ m n) :
    ‖‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - s)‖ ≤ ratioConst ((β : ℂ) • B) m s := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  exact le_csSup (ratioConst_bddAbove hβ0 hratio s) ⟨n, hsm, rfl⟩

theorem inv_pow_le_ratioConst {B : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {β : ℝ} (hβ0 : 0 < β)
    (hB1 : ‖B‖ ≤ 1) (hm : Tendsto m atTop atTop) (hpos : ∀ n, 0 < ‖B ^ m n‖)
    (hratio : ∀ s : ℕ, BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖})
    (s : ℕ) :
    (β ^ s)⁻¹ ≤ ratioConst ((β : ℂ) • B) m s := by
  obtain ⟨n, hsm⟩ := (hm.eventually_ge_atTop s).exists
  have h1 : 1 ≤ ‖B ^ (m n - s)‖ / ‖B ^ m n‖ :=
    (one_le_div (hpos n)).mpr (norm_pow_ge_of_le hB1 hsm)
  calc (β ^ s)⁻¹ = (β ^ s)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (β ^ s)⁻¹ * (‖B ^ (m n - s)‖ / ‖B ^ m n‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hβ0.le s))
    _ = ‖((β : ℂ) • B) ^ (m n - s)‖ / ‖((β : ℂ) • B) ^ m n‖ := (ratio_smul_eq hβ0 hsm).symm
    _ ≤ ratioConst ((β : ℂ) • B) m s := le_csSup (ratioConst_bddAbove hβ0 hratio s) ⟨n, hsm, rfl⟩

end Scaling

section Limits

/-- Existence of the WOT limits `W_(s)` along `𝒰 ≤ atTop`, with `‖W_(s)‖ ≤ ratioConst (βB) m s`. -/
theorem exists_W_seq {B : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {β : ℝ} (hβ0 : 0 < β) (hB1 : ‖B‖ ≤ 1)
    (hm : Tendsto m atTop atTop) (hpos : ∀ n, 0 < ‖B ^ m n‖)
    (hratio : ∀ s : ℕ, BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖})
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ W : ℕ → ell2 →L[ℂ] ell2,
      (∀ s, ‖W s‖ ≤ ratioConst ((β : ℂ) • B) m s) ∧
      ∀ s, Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
          (‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - s)) : ell2 →WOT[ℂ] ell2))
        (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM (W s))) := by
  have hex : ∀ s : ℕ, ∃ Ws : ell2 →L[ℂ] ell2, ‖Ws‖ ≤ ratioConst ((β : ℂ) • B) m s ∧
      Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
          (‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - s)) : ell2 →WOT[ℂ] ell2))
        (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM Ws)) := by
    intro s
    have hC0 : 0 ≤ ratioConst ((β : ℂ) • B) m s :=
      le_trans (inv_nonneg.mpr (pow_nonneg hβ0.le s))
        (inv_pow_le_ratioConst hβ0 hB1 hm hpos hratio s)
    let F' : ℕ → ell2 →L[ℂ] ell2 := fun n =>
      if s ≤ m n then ‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - s) else 0
    have hF' : ∀ n, ‖F' n‖ ≤ ratioConst ((β : ℂ) • B) m s := fun n => by
      by_cases hsm : s ≤ m n
      · change ‖if s ≤ m n then _ else 0‖ ≤ _
        rw [ite_eq_left hsm]
        exact norm_F_le_ratioConst hβ0 hratio hsm
      · change ‖if s ≤ m n then _ else 0‖ ≤ _
        rw [ite_eq_right hsm, ContinuousLinearMap.opNorm_zero]
        exact hC0
    obtain ⟨Ws, hWs, hlim⟩ := WotCluster.exists_wot_lim F' hC0 hF' 𝒰
    refine ⟨Ws, hWs, hlim.congr' ?_⟩
    filter_upwards [h𝒰 (hm.eventually_ge_atTop s)] with n hsm
    show ContinuousLinearMapWOT.ofCLM (if s ≤ m n then _ else 0) = _
    rw [ite_eq_left hsm]
  choose W hW using hex
  exact ⟨W, fun s => (hW s).1, fun s => (hW s).2⟩

/-- Shift identities `A W_(s + 1) = W_(s)` and `W_(s + 1) A = W_(s)`. -/
theorem shift_eq {A : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {W : ℕ → ell2 →L[ℂ] ell2}
    (hlim : ∀ s, Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
        (‖A ^ m n‖⁻¹ • A ^ (m n - s)) : ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM (W s)))) (s : ℕ) :
    A * W (s + 1) = W s ∧ W (s + 1) * A = W s := by
  have hconv : ∀ t x y, Tendsto (fun n => ⟪y, (‖A ^ m n‖⁻¹ • A ^ (m n - t)) x⟫_ℂ)
      (𝒰 : Filter ℕ) (𝓝 ⟪y, W t x⟫_ℂ) := fun t =>
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hlim t)
  constructor
  · refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    have h1 : Tendsto (fun n => ⟪y, A ((‖A ^ m n‖⁻¹ • A ^ (m n - (s + 1))) x)⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 ⟪y, A (W (s + 1) x)⟫_ℂ) := by
      have h := hconv (s + 1) x (ContinuousLinearMap.adjoint A y)
      simpa only [ContinuousLinearMap.adjoint_inner_left] using h
    have h2 : Tendsto (fun n => ⟪y, A ((‖A ^ m n‖⁻¹ • A ^ (m n - (s + 1))) x)⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 ⟪y, W s x⟫_ℂ) := by
      refine (hconv s x y).congr' ?_
      filter_upwards [h𝒰 (hm.eventually_ge_atTop (s + 1))] with n hsm
      have e : m n - (s + 1) + 1 = m n - s := by omega
      have hpow : A ((A ^ (m n - (s + 1))) x) = (A ^ (m n - s)) x := by
        show (A * A ^ (m n - (s + 1))) x = (A ^ (m n - s)) x
        rw [← pow_succ', e]
      show ⟪y, ‖A ^ m n‖⁻¹ • (A ^ (m n - s)) x⟫_ℂ =
        ⟪y, A (‖A ^ m n‖⁻¹ • (A ^ (m n - (s + 1))) x)⟫_ℂ
      rw [ContinuousLinearMap.map_smul_of_tower, hpow]
    exact tendsto_nhds_unique h1 h2
  · refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    have h1 : Tendsto (fun n => ⟪y, (‖A ^ m n‖⁻¹ • A ^ (m n - (s + 1))) (A x)⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 ⟪y, W (s + 1) (A x)⟫_ℂ) := hconv (s + 1) (A x) y
    have h2 : Tendsto (fun n => ⟪y, (‖A ^ m n‖⁻¹ • A ^ (m n - (s + 1))) (A x)⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 ⟪y, W s x⟫_ℂ) := by
      refine (hconv s x y).congr' ?_
      filter_upwards [h𝒰 (hm.eventually_ge_atTop (s + 1))] with n hsm
      have e : m n - (s + 1) + 1 = m n - s := by omega
      have hpow : (A ^ (m n - (s + 1))) (A x) = (A ^ (m n - s)) x := by
        show (A ^ (m n - (s + 1)) * A) x = (A ^ (m n - s)) x
        rw [← pow_succ, e]
      show ⟪y, ‖A ^ m n‖⁻¹ • (A ^ (m n - s)) x⟫_ℂ =
        ⟪y, ‖A ^ m n‖⁻¹ • (A ^ (m n - (s + 1))) (A x)⟫_ℂ
      rw [hpow]
    exact tendsto_nhds_unique h1 h2

/-- Injectivity of `W_(0)`, from `cor_W_gen` and transitivity of `B`. -/
theorem ker_W0_eq_bot {B W0 : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ξ ζ : ell2} {β : ℝ} (hβ0 : 0 < β)
    (hBtr : IsTransitive B)
    (hBpers : ∀ n, 0 < ‖B ^ m n‖ ∧ ‖B ^ m n‖ / 2 ≤ RCLike.re ⟪ζ, (B ^ m n) ξ⟫_ℂ)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hlim0 : Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
        (‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - 0)) : ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM W0))) :
    LinearMap.ker (W0 : ell2 →ₗ[ℂ] ell2) = ⊥ := by
  have hlimB : Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
      (‖B ^ m n‖⁻¹ • B ^ m n) : ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM W0)) := by
    refine hlim0.congr fun n => ?_
    rw [norm_inv_smul_pow_zero hβ0]
  have hcl : MapClusterPt (ContinuousLinearMapWOT.ofCLM W0 : ell2 →WOT[ℂ] ell2) atTop
      (fun n => (ContinuousLinearMapWOT.ofCLM (‖B ^ m n‖⁻¹ • B ^ m n) : ell2 →WOT[ℂ] ell2)) :=
    mapClusterPt_iff_ultrafilter.2 ⟨𝒰, h𝒰, hlimB⟩
  exact (((cor_W_gen ell2 B m ξ ζ hBpers).2 W0 hcl).2.2 hBtr).1

/-- Limit form of Lemma 7.3(a): `‖W_(0)^* ψ_n^{(t)}‖ ≤ 8 / 2^n`. -/
theorem norm_adjoint_W0_le {B W0 : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2} {β : ℝ}
    (hβ0 : 0 < β) (hpos : ∀ n, 0 < ‖B ^ m n‖)
    (h73a : ∀ n t k, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n → n ≤ k →
      ‖ContinuousLinearMap.adjoint (B ^ m k) (ψ n t)‖ ≤ 8 / 2 ^ n * ‖B ^ m k‖)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hlim0 : Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
        (‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - 0)) : ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM W0)))
    {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (htm : t + 1 ≤ m n) :
    ‖ContinuousLinearMap.adjoint W0 (ψ n t)‖ ≤ 8 / 2 ^ n := by
  refine norm_le_of_forall_norm_inner_le (by positivity) fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have hconv : Tendsto (fun k => ⟪ψ n t,
      (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - 0)) x⟫_ℂ)
      (𝒰 : Filter ℕ) (𝓝 ⟪ψ n t, W0 x⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlim0 x (ψ n t)
  refine le_of_tendsto ((continuous_norm.tendsto _).comp hconv) ?_
  filter_upwards [h𝒰 (eventually_ge_atTop n)] with k hnk
  dsimp only [Function.comp_apply]
  rw [norm_inv_smul_pow_zero hβ0]
  have h1 : ‖⟪ψ n t, (‖B ^ m k‖⁻¹ • B ^ m k) x⟫_ℂ‖ =
      ‖B ^ m k‖⁻¹ * ‖⟪ContinuousLinearMap.adjoint (B ^ m k) (ψ n t), x⟫_ℂ‖ := by
    show ‖⟪ψ n t, ‖B ^ m k‖⁻¹ • (B ^ m k) x⟫_ℂ‖ = _
    rw [inner_smul_right_eq_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le),
      ContinuousLinearMap.adjoint_inner_left]
  rw [h1]
  calc ‖B ^ m k‖⁻¹ * ‖⟪ContinuousLinearMap.adjoint (B ^ m k) (ψ n t), x⟫_ℂ‖
      ≤ ‖B ^ m k‖⁻¹ * (‖ContinuousLinearMap.adjoint (B ^ m k) (ψ n t)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr (hpos k).le)
    _ ≤ ‖B ^ m k‖⁻¹ * ((8 / 2 ^ n * ‖B ^ m k‖) * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h73a n t k hn ht htm hnk) (norm_nonneg x))
          (inv_nonneg.mpr (hpos k).le)
    _ = (‖B ^ m k‖⁻¹ * ‖B ^ m k‖) * (8 / 2 ^ n * ‖x‖) := by ring
    _ = 8 / 2 ^ n * ‖x‖ := by rw [inv_mul_cancel₀ (hpos k).ne', one_mul]

/-- Limit form of Lemma 7.3(b): `‖β^s ⟨W_(s) u, ψ_n^{(t)}⟩ − δ_{st}‖ ≤ 4 / 2^n`. -/
theorem inner_Ws_approx {B Ws : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {β : ℝ} (hβ0 : 0 < β) (hm : Tendsto m atTop atTop) (hpos : ∀ n, 0 < ‖B ^ m n‖)
    (h73b : ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n → ∀ e : ℝ, 0 < e →
      ∀ᶠ k in atTop, ‖⟪ψ n t, (B ^ (m k - s)) u⟫_ℂ - (if s = t then (‖B ^ m k‖ : ℂ) else 0)‖ ≤
        (4 / 2 ^ n + e) * ‖B ^ m k‖)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {s : ℕ}
    (hlims : Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
        (‖((β : ℂ) • B) ^ m n‖⁻¹ • ((β : ℂ) • B) ^ (m n - s)) : ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM Ws)))
    {n t : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s + 2 ≤ m n) (ht : 1 ≤ t) (htm : t + 2 ≤ m n) :
    ‖(β : ℂ) ^ s * ⟪ψ n t, Ws u⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n := by
  have hle : ∀ e : ℝ, 0 < e →
      ‖(β : ℂ) ^ s * ⟪ψ n t, Ws u⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n + e := by
    intro e he
    have hconv : Tendsto (fun k => ⟪ψ n t,
        (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) u⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 ⟪ψ n t, Ws u⟫_ℂ) :=
      ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlims u (ψ n t)
    have htend : Tendsto (fun k => ‖(β : ℂ) ^ s * ⟪ψ n t,
        (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) u⟫_ℂ -
        (if s = t then (1 : ℂ) else 0)‖)
        (𝒰 : Filter ℕ)
        (𝓝 ‖(β : ℂ) ^ s * ⟪ψ n t, Ws u⟫_ℂ - (if s = t then (1 : ℂ) else 0)‖) :=
      (continuous_norm.tendsto _).comp ((hconv.const_mul ((β : ℂ) ^ s)).sub tendsto_const_nhds)
    refine le_of_tendsto htend ?_
    filter_upwards [h𝒰 (hm.eventually_ge_atTop s),
      h𝒰 (h73b n s t hn hs hsm ht htm e he)] with k hsk hb
    have h1 : (β : ℂ) ^ s * ⟪ψ n t,
        (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) u⟫_ℂ =
        ((‖B ^ m k‖⁻¹ : ℝ) : ℂ) * ⟪ψ n t, (B ^ (m k - s)) u⟫_ℂ := by
      have e1 : (β : ℂ) ^ s * ⟪ψ n t,
          (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) u⟫_ℂ =
          ⟪ψ n t, ((β : ℂ) ^ s • (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s))) u⟫_ℂ := by
        rw [← inner_smul_right]
        rfl
      rw [e1, smul_norm_inv_smul_pow hβ0 hsk]
      show ⟪ψ n t, ‖B ^ m k‖⁻¹ • (B ^ (m k - s)) u⟫_ℂ = _
      rw [real_smul_eq_complex_smul, inner_smul_right]
    have h2 : (if s = t then (1 : ℂ) else 0) =
        ((‖B ^ m k‖⁻¹ : ℝ) : ℂ) * (if s = t then (‖B ^ m k‖ : ℂ) else 0) := by
      by_cases hst : s = t
      · rw [ite_eq_left hst, ite_eq_left hst, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (hpos k).ne', Complex.ofReal_one]
      · rw [ite_eq_right hst, ite_eq_right hst, mul_zero]
    rw [h1, h2, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le)]
    calc ‖B ^ m k‖⁻¹ * ‖⟪ψ n t, (B ^ (m k - s)) u⟫_ℂ -
          (if s = t then (‖B ^ m k‖ : ℂ) else 0)‖
        ≤ ‖B ^ m k‖⁻¹ * ((4 / 2 ^ n + e) * ‖B ^ m k‖) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hpos k).le)
      _ = 4 / 2 ^ n + e := by
          rw [mul_left_comm, inv_mul_cancel₀ (hpos k).ne', mul_one]
  by_contra hlt
  rw [not_le] at hlt
  have h := hle ((‖(β : ℂ) ^ s * ⟪ψ n t, Ws u⟫_ℂ - (if s = t then 1 else 0)‖ - 4 / 2 ^ n) / 2)
    (by linarith)
  linarith

/-- Remark 7.4: `u ∉ ran (β B)`. -/
theorem notMem_range_smul {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : Tendsto m atTop atTop)
    {W : ℕ → ell2 →L[ℂ] ell2} (hshift : W 1 * ((β : ℂ) • B) = W 0)
    (hadj : ∀ n, 2 ≤ n → 2 ≤ m n → ‖ContinuousLinearMap.adjoint (W 0) (ψ n 1)‖ ≤ 8 / 2 ^ n)
    (happrox : ∀ n, 2 ≤ n → 3 ≤ m n →
      ‖(β : ℂ) ^ 1 * ⟪ψ n 1, W 1 u⟫_ℂ - (if (1 : ℕ) = 1 then 1 else 0)‖ ≤ 4 / 2 ^ n) :
    u ∉ Set.range ((β : ℂ) • B) := by
  rintro ⟨w, hw⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm.eventually_ge_atTop 3)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 + 8 * ‖w‖)
  let n : ℕ := max 2 (max N₁ N₂)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hmn : 3 ≤ m n := hN₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
  have hN2n : (N₂ : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpow2 : (n : ℝ) < (2 : ℝ) ^ n := by
    have h : n < 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast h
  have hW1u : W 1 u = W 0 w := by
    rw [← hw]
    change (W 1 * ((β : ℂ) • B)) w = W 0 w
    rw [hshift]
  have h1 : ‖(β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ - 1‖ ≤ 4 / 2 ^ n := by
    have h := happrox n hn2 hmn
    rw [pow_one, ite_eq_left rfl, hW1u] at h
    exact h
  have h2 : ‖(β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ‖ ≤ 8 * ‖w‖ / 2 ^ n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
      ← ContinuousLinearMap.adjoint_inner_left]
    calc β * ‖⟪ContinuousLinearMap.adjoint (W 0) (ψ n 1), w⟫_ℂ‖
        ≤ β * (‖ContinuousLinearMap.adjoint (W 0) (ψ n 1)‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hβ0.le
      _ ≤ 1 * (8 / 2 ^ n * ‖w‖) :=
          mul_le_mul hβ1
            (mul_le_mul_of_nonneg_right (hadj n hn2 (by omega)) (norm_nonneg w))
            (mul_nonneg (norm_nonneg _) (norm_nonneg w)) zero_le_one
      _ = 8 * ‖w‖ / 2 ^ n := by ring
  have h3 : (1 : ℝ) ≤ 8 * ‖w‖ / 2 ^ n + 4 / 2 ^ n := by
    have htri : (1 : ℝ) ≤ ‖(β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ‖ + ‖(β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ - 1‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖(β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ - ((β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ - 1)‖ := by ring_nf
        _ ≤ ‖(β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ‖ + ‖(β : ℂ) * ⟪ψ n 1, W 0 w⟫_ℂ - 1‖ :=
            norm_sub_le _ _
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h4 : (2 : ℝ) ^ n ≤ 4 + 8 * ‖w‖ := by
    have h3' : (1 : ℝ) ≤ (4 + 8 * ‖w‖) / 2 ^ n := by
      rw [add_div, add_comm]
      exact h3
    have h5 : (1 : ℝ) * (2 : ℝ) ^ n ≤ ((4 + 8 * ‖w‖) / 2 ^ n) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right h3' h2pos.le
    rw [one_mul, div_mul_cancel₀ _ h2pos.ne'] at h5
    exact h5
  linarith

end Limits

end DistG3

open DistG3

/-- Weak limits along ultrafilters: a bounded sequence in a Hilbert space converges weakly along
every ultrafilter. -/
theorem weak_lim : stmt_weak_lim := fun _ _ _ _ x r hx 𝒰 => weak_lim_aux x r hx 𝒰

/-- **Lemma 7.3** and **Remark 7.4**, limit form. -/
theorem tv_limits : stmt_tv_limits := by
  intro B u m ψ β hBtr hB1 hTV hβ0 hβ1 𝒰 h𝒰
  obtain ⟨hm, ⟨ξ, ζ, -, -, hBpers⟩, hratio, -, h73a, h73b⟩ := hTV
  have hpos : ∀ n, 0 < ‖B ^ m n‖ := fun n => (hBpers n).1
  obtain ⟨W, hWnorm, hWlim⟩ := exists_W_seq hβ0 hB1 hm hpos hratio 𝒰 h𝒰
  have hshift : ∀ s, (β : ℂ) • B * W (s + 1) = W s ∧ W (s + 1) * ((β : ℂ) • B) = W s :=
    shift_eq hm h𝒰 hWlim
  have hadj : ∀ n t, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n →
      ‖ContinuousLinearMap.adjoint (W 0) (ψ n t)‖ ≤ 8 / 2 ^ n :=
    fun n t hn ht htm => norm_adjoint_W0_le hβ0 hpos h73a h𝒰 (hWlim 0) hn ht htm
  have happrox : ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n →
      ‖(β : ℂ) ^ s * ⟪ψ n t, W s u⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n :=
    fun n s t hn hs hsm ht htm =>
      inner_Ws_approx hβ0 hm hpos h73b h𝒰 (hWlim s) hn hs hsm ht htm
  refine ⟨W, hWlim, hshift,
    fun s => ⟨hWnorm s, inv_pow_le_ratioConst hβ0 hB1 hm hpos hratio s⟩,
    ker_W0_eq_bot hβ0 hBtr hBpers h𝒰 (hWlim 0), hadj, happrox,
    notMem_range_smul hβ0 hβ1 hm (hshift 0).2
      (fun n hn hm2 => hadj n 1 hn le_rfl hm2)
      (fun n hn hm3 => happrox n 1 1 hn le_rfl hm3 le_rfl hm3)⟩

end ISP
