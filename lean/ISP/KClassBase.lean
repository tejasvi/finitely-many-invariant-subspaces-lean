import ISP.Spec13
import ISP.AddTop
import ISP.Jordan
import ISP.DisjointAux

/-!
# The class `𝒦`: analytic and dimension lemmas

Lemmas for the proof of Lemma 5.5 and Theorem 5.7 (`ISP/KClassChain.lean`, `ISP/KClassStep.lean`).
* If `‖A‖ ≤ 1`, `A` is quasinilpotent and `‖T^k‖ ≤ C k^N c^k ∑_{s ≤ N} ‖A^{k−s}‖` for `k ≥ N`, then `T` is
  quasinilpotent: `‖A^{k−s}‖ ≤ ‖A^{k−N}‖` for `s ≤ N`, and Gelfand's formula for `A` gives
  `‖T^{j+N}‖ ≤ ε^{j+N}` for large `j`.
* The growth bound passes from `T` to `T'` with `‖T'^{m+1}‖ ≤ ‖T'‖ ‖T^m‖`, with `N + 1` in place of `N`, and it is
  monotone in `N` and in `c ≥ c_*`.
* `‖[[B₁, 0], [0, B₂]]^k‖ ≤ ‖B₁^k‖ + ‖B₂^k‖`.
* `L ⊕ 0 ≅ L ≅ 0 ⊕ L`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace KClass

/-! ### Powers of `A` with `‖A‖ ≤ 1` -/

section Growth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_pow_le_one {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (j : ℕ) : ‖A ^ j‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' A hj).trans (pow_le_one₀ (norm_nonneg _) hA)

theorem norm_pow_sub_le {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) {s N k : ℕ} (hs : s ≤ N) (hk : N ≤ k) :
    ‖A ^ (k - s)‖ ≤ ‖A ^ (k - N)‖ := by
  have e : A ^ (k - s) = A ^ (N - s) * A ^ (k - N) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e]
  calc ‖A ^ (N - s) * A ^ (k - N)‖ ≤ ‖A ^ (N - s)‖ * ‖A ^ (k - N)‖ := norm_mul_le _ _
    _ ≤ 1 * ‖A ^ (k - N)‖ := mul_le_mul_of_nonneg_right (norm_pow_le_one hA _) (norm_nonneg _)
    _ = ‖A ^ (k - N)‖ := one_mul _

theorem sum_norm_pow_le {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) {N k : ℕ} (hk : N ≤ k) :
    ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖ ≤ (N + 1) * ‖A ^ (k - N)‖ := by
  calc ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖ ≤ ∑ _s ∈ Finset.range (N + 1), ‖A ^ (k - N)‖ :=
        Finset.sum_le_sum fun s hs =>
          norm_pow_sub_le hA (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)) hk
    _ = (N + 1) * ‖A ^ (k - N)‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem mul4_le_mul4 {a b c d a' b' c' d' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (hd : d ≤ d') (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have h1 : a * b ≤ a' * b' := mul_le_mul ha hb hb0 (ha0.trans ha)
  have h2 : a * b * c ≤ a' * b' * c' :=
    mul_le_mul h1 hc hc0 (mul_nonneg (ha0.trans ha) (hb0.trans hb))
  exact mul_le_mul h2 hd hd0 (mul_nonneg (mul_nonneg (ha0.trans ha) (hb0.trans hb)) (hc0.trans hc))

/-- The growth bound is monotone in `N` (for `k ≥ 1`) and in the scale `c ≥ c_* ≥ 0`. -/
theorem growth_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : H →L[ℂ] H)
    (T : E →L[ℂ] E) {N N' : ℕ} (hNN : N ≤ N') {C cs c : ℝ} (hcs : 0 ≤ cs) (hc : cs ≤ c)
    (hT : ∀ k : ℕ, N ≤ k →
      ‖T ^ k‖ ≤ C * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖)
    (k : ℕ) (hk : N' ≤ k) (hk1 : 1 ≤ k) :
    ‖T ^ k‖ ≤ max C 0 * (k : ℝ) ^ N' * c ^ k * ∑ s ∈ Finset.range (N' + 1), ‖A ^ (k - s)‖ := by
  have hS0 : 0 ≤ ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖T ^ k‖ ≤ max C 0 * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖ := by
    refine (hT k (hNN.trans hk)).trans ?_
    have h2 : 0 ≤ (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖ := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) h2
    simpa only [mul_assoc] using h3
  refine h1.trans (mul4_le_mul4 le_rfl ?_ ?_ ?_ (le_max_right _ _) (by positivity) (by positivity) hS0)
  · exact pow_le_pow_right₀ (by exact_mod_cast hk1) hNN
  · exact pow_le_pow_left₀ hcs hc k
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun _ _ _ => norm_nonneg _

/-- The growth bound for `T'` with `‖T'^{m+1}‖ ≤ ‖T'‖ ‖T^m‖`, from that of `T`, with `N + 1` in place of `N`.
(If `N = 0` and `c_* = 0`, it uses `‖T^0‖ = 0`, i.e. that the space of `T` is zero.) -/
theorem growth_succ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (A : H →L[ℂ] H) (T : E →L[ℂ] E) (T' : F →L[ℂ] F)
    (hT' : ∀ m : ℕ, ‖T' ^ (m + 1)‖ ≤ ‖T'‖ * ‖T ^ m‖) {N : ℕ} {C cs : ℝ} (hcs : 0 ≤ cs)
    (hT : ∀ k : ℕ, N ≤ k →
      ‖T ^ k‖ ≤ C * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖)
    (h0 : N = 0 → ‖T ^ 0‖ = 0) :
    ∃ C' : ℝ, ∀ k : ℕ, N + 1 ≤ k →
      ‖T' ^ k‖ ≤ C' * (k : ℝ) ^ (N + 1) * cs ^ k * ∑ s ∈ Finset.range (N + 1 + 1), ‖A ^ (k - s)‖ := by
  rcases hcs.lt_or_eq with hpos | hzero
  · refine ⟨‖T'‖ * max C 0 * cs⁻¹, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : N ≤ m := by omega
    have hS : ∑ s ∈ Finset.range (N + 1), ‖A ^ (m - s)‖ ≤
        ∑ s ∈ Finset.range (N + 1 + 1), ‖A ^ (m + 1 - s)‖ := by
      rw [Finset.sum_range_succ' _ (N + 1)]
      have e : ∀ s ∈ Finset.range (N + 1), ‖A ^ (m + 1 - (s + 1))‖ = ‖A ^ (m - s)‖ :=
        fun s _ => by rw [Nat.add_sub_add_right]
      rw [Finset.sum_congr rfl e]
      linarith [norm_nonneg (A ^ (m + 1 - 0))]
    have hpow : (m : ℝ) ^ N ≤ ((m + 1 : ℕ) : ℝ) ^ (N + 1) := by
      have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have h2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
      exact (pow_le_pow_left₀ (Nat.cast_nonneg m) h1 N).trans (pow_le_pow_right₀ h2 (Nat.le_succ N))
    have hTm : ‖T ^ m‖ ≤ max C 0 * (m : ℝ) ^ N * cs ^ m * ∑ s ∈ Finset.range (N + 1), ‖A ^ (m - s)‖ := by
      refine (hT m hm).trans ?_
      have h3 : 0 ≤ (m : ℝ) ^ N * cs ^ m * ∑ s ∈ Finset.range (N + 1), ‖A ^ (m - s)‖ := by positivity
      have h4 := mul_le_mul_of_nonneg_right (le_max_left C 0) h3
      simpa only [mul_assoc] using h4
    have e : cs ^ m = cs⁻¹ * cs ^ (m + 1) := by
      rw [pow_succ, mul_comm (cs ^ m) cs, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    calc ‖T' ^ (m + 1)‖ ≤ ‖T'‖ * ‖T ^ m‖ := hT' m
      _ ≤ ‖T'‖ * (max C 0 * ((m + 1 : ℕ) : ℝ) ^ (N + 1) * cs ^ m *
            ∑ s ∈ Finset.range (N + 1 + 1), ‖A ^ (m + 1 - s)‖) := by
          refine mul_le_mul_of_nonneg_left (hTm.trans ?_) (norm_nonneg _)
          exact mul4_le_mul4 le_rfl hpow le_rfl hS (le_max_right _ _) (by positivity)
            (by positivity) (by positivity)
      _ = ‖T'‖ * max C 0 * cs⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (N + 1) * cs ^ (m + 1) *
            ∑ s ∈ Finset.range (N + 1 + 1), ‖A ^ (m + 1 - s)‖ := by
          rw [e]
          ring
  · subst hzero
    refine ⟨0, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hTm : ‖T ^ m‖ ≤ 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact (h0 (by omega)).le
      · have h5 := hT m (by omega)
        rwa [zero_pow hm0.ne', mul_zero, zero_mul] at h5
    calc ‖T' ^ (m + 1)‖ ≤ ‖T'‖ * ‖T ^ m‖ := hT' m
      _ ≤ ‖T'‖ * 0 := mul_le_mul_of_nonneg_left hTm (norm_nonneg _)
      _ = 0 * ((m + 1 : ℕ) : ℝ) ^ (N + 1) * 0 ^ (m + 1) *
            ∑ s ∈ Finset.range (N + 1 + 1), ‖A ^ (m + 1 - s)‖ := by simp

end Growth

/-! ### Quasinilpotence from the growth bound -/

section QN

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `‖A‖ ≤ 1`, `A` is quasinilpotent and `‖T^k‖ ≤ C k^N c^k ∑_{s ≤ N} ‖A^{k−s}‖` for `k ≥ N`, then `T` is
quasinilpotent. -/
theorem spectralRadius_eq_zero_of_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : H →L[ℂ] H) (hA1 : ‖A‖ ≤ 1) (hA : spectralRadius ℂ A = 0)
    (T : E →L[ℂ] E) (N : ℕ) (C cs : ℝ)
    (hT : ∀ k : ℕ, N ≤ k →
      ‖T ^ k‖ ≤ C * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖) :
    spectralRadius ℂ T = 0 := by
  refine AddTopAux.spectralRadius_eq_zero_of_forall T fun ε hε => ?_
  have hb : 0 < |cs| + 1 := by positivity
  have hb' : |cs| + 1 ≠ 0 := hb.ne'
  have hδ : 0 < ε / (2 * (|cs| + 1)) := by positivity
  have hev1 := AddTopAux.norm_pow_le_of_spectralRadius A hA hδ
  have h0 : Tendsto (fun j : ℕ => (j : ℝ) ^ N * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one N (by rw [abs_lt]; constructor <;> norm_num)
  have h1 : Tendsto (fun j : ℕ => ((j + N : ℕ) : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + N)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat N)
  have h2 : Tendsto (fun j : ℕ => |C| * (N + 1) * (|cs| + 1) ^ N * 2 ^ N *
      (((j + N : ℕ) : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + N))) atTop (𝓝 0) := by
    have h3 := h1.const_mul (|C| * (N + 1) * (|cs| + 1) ^ N * 2 ^ N)
    rwa [mul_zero] at h3
  have hev2 := (tendsto_order.1 h2).2 _ (pow_pos hε N)
  obtain ⟨j, hj1, hj2, hj3⟩ := (hev1.and (hev2.and (eventually_ge_atTop 1))).exists
  refine ⟨j + N - 1, ?_⟩
  rw [show j + N - 1 + 1 = j + N by omega]
  have hS : ∑ s ∈ Finset.range (N + 1), ‖A ^ (j + N - s)‖ ≤ (N + 1) * ‖A ^ j‖ := by
    have h4 := sum_norm_pow_le hA1 (show N ≤ j + N by omega)
    rwa [Nat.add_sub_cancel] at h4
  have hx : 0 ≤ ((j + N : ℕ) : ℝ) ^ N := by positivity
  have hS0 : 0 ≤ ∑ s ∈ Finset.range (N + 1), ‖A ^ (j + N - s)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcs1 : |cs| ^ (j + N) ≤ (|cs| + 1) ^ (j + N) :=
    pow_le_pow_left₀ (abs_nonneg cs) (by linarith) _
  calc ‖T ^ (j + N)‖
      ≤ C * ((j + N : ℕ) : ℝ) ^ N * cs ^ (j + N) * ∑ s ∈ Finset.range (N + 1), ‖A ^ (j + N - s)‖ :=
        hT (j + N) (by omega)
    _ ≤ |C| * ((j + N : ℕ) : ℝ) ^ N * |cs| ^ (j + N) * ((N + 1) * ‖A ^ j‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx, abs_pow, abs_of_nonneg hS0]
        exact mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ |C| * ((j + N : ℕ) : ℝ) ^ N * (|cs| + 1) ^ (j + N) *
          ((N + 1) * (ε / (2 * (|cs| + 1))) ^ j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcs1 (by positivity))
          (mul_le_mul_of_nonneg_left hj1 (by positivity)) (by positivity) (by positivity)
    _ = |C| * (N + 1) * (|cs| + 1) ^ N * 2 ^ N *
          (((j + N : ℕ) : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + N)) * ε ^ j := by
        have hq : (|cs| + 1) * (ε / (2 * (|cs| + 1))) = ε / 2 := by
          rw [mul_div_assoc', mul_comm 2 (|cs| + 1), mul_div_mul_left ε 2 hb']
        have e1 : (|cs| + 1) ^ (j + N) * (ε / (2 * (|cs| + 1))) ^ j =
            (|cs| + 1) ^ N * (ε ^ j * (1 / 2 : ℝ) ^ j) := by
          rw [pow_add, mul_comm ((|cs| + 1) ^ j) _, mul_assoc,
            ← mul_pow (|cs| + 1) (ε / (2 * (|cs| + 1))) j, hq, div_eq_mul_one_div ε 2, mul_pow]
        have e2 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + N) = (1 / 2 : ℝ) ^ j := by
          rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ j) _, ← mul_assoc, ← mul_pow (2 : ℝ) (1 / 2) N]
          norm_num
        have e3 : |C| * ((j + N : ℕ) : ℝ) ^ N * (|cs| + 1) ^ (j + N) *
            ((N + 1) * (ε / (2 * (|cs| + 1))) ^ j) = |C| * ((j + N : ℕ) : ℝ) ^ N * (N + 1) *
            ((|cs| + 1) ^ (j + N) * (ε / (2 * (|cs| + 1))) ^ j) := by ring
        rw [e3, e1, ← e2]
        ring
    _ ≤ ε ^ N * ε ^ j := mul_le_mul_of_nonneg_right hj2.le (by positivity)
    _ = ε ^ (j + N) := by ring

end QN

/-! ### Block operators and dimensions -/

section Block

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

omit [InnerProductSpace ℂ H₁] [InnerProductSpace ℂ H₂] in
theorem norm_toLp_le (a : H₁) (b : H₂) :
    ‖(WithLp.toLp 2 (a, b) : WithLp 2 (H₁ × H₂))‖ ≤ ‖a‖ + ‖b‖ := by
  have e : (WithLp.toLp 2 (a, b) : WithLp 2 (H₁ × H₂)) =
      WithLp.toLp 2 (a, 0) + WithLp.toLp 2 (0, b) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- `‖[[B₁, 0], [0, B₂]]^k‖ ≤ ‖B₁^k‖ + ‖B₂^k‖`. -/
theorem norm_blockOp_zero_pow_le (B₁ : H₁ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) (k : ℕ) :
    ‖blockOp B₁ 0 B₂ ^ k‖ ≤ ‖B₁ ^ k‖ + ‖B₂ ^ k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [DisjointProof.blockOp_zero_pow_apply]
  refine (norm_toLp_le _ _).trans ?_
  have h1 : ‖(B₁ ^ k) z.fst‖ ≤ ‖B₁ ^ k‖ * ‖z‖ :=
    ((B₁ ^ k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ z) (norm_nonneg _))
  have h2 : ‖(B₂ ^ k) z.snd‖ ≤ ‖B₂ ^ k‖ * ‖z‖ :=
    ((B₂ ^ k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ z) (norm_nonneg _))
  linarith

/-- `L ≅ L ⊕ 0`. -/
noncomputable def equivBotRight (L : Submodule ℂ H₁) : L ≃ₗ[ℂ] prodSub L (⊥ : Submodule ℂ H₂) where
  toFun u := ⟨WithLp.toLp 2 ((u : H₁), (0 : H₂)),
    AddTopAux.mem_prodSub.2 ⟨u.2, Submodule.zero_mem _⟩⟩
  map_add' _ _ := Subtype.ext (AddTopAux.ext_fst_snd rfl (add_zero (0 : H₂)).symm)
  map_smul' r _ := Subtype.ext (AddTopAux.ext_fst_snd rfl (smul_zero r).symm)
  invFun z := ⟨(z : WithLp 2 (H₁ × H₂)).fst, (AddTopAux.mem_prodSub.1 z.2).1⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (AddTopAux.ext_fst_snd rfl
    ((Submodule.mem_bot ℂ).1 (AddTopAux.mem_prodSub.1 z.2).2).symm)

/-- `L ≅ 0 ⊕ L`. -/
noncomputable def equivBotLeft (L : Submodule ℂ H₂) : L ≃ₗ[ℂ] prodSub (⊥ : Submodule ℂ H₁) L where
  toFun u := ⟨WithLp.toLp 2 ((0 : H₁), (u : H₂)),
    AddTopAux.mem_prodSub.2 ⟨Submodule.zero_mem _, u.2⟩⟩
  map_add' _ _ := Subtype.ext (AddTopAux.ext_fst_snd (add_zero (0 : H₁)).symm rfl)
  map_smul' r _ := Subtype.ext (AddTopAux.ext_fst_snd (smul_zero r).symm rfl)
  invFun z := ⟨(z : WithLp 2 (H₁ × H₂)).snd, (AddTopAux.mem_prodSub.1 z.2).2⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (AddTopAux.ext_fst_snd
    ((Submodule.mem_bot ℂ).1 (AddTopAux.mem_prodSub.1 z.2).1).symm rfl)

theorem finrank_prodSub_bot_right (L : Submodule ℂ H₁) :
    Module.finrank ℂ (prodSub L (⊥ : Submodule ℂ H₂)) = Module.finrank ℂ L :=
  (equivBotRight L).finrank_eq.symm

theorem finrank_prodSub_bot_left (L : Submodule ℂ H₂) :
    Module.finrank ℂ (prodSub (⊥ : Submodule ℂ H₁) L) = Module.finrank ℂ L :=
  (equivBotLeft L).finrank_eq.symm

theorem not_finiteDimensional_prodSub_bot_right {L : Submodule ℂ H₁}
    (hL : ¬ FiniteDimensional ℂ L) : ¬ FiniteDimensional ℂ (prodSub L (⊥ : Submodule ℂ H₂)) := by
  intro h
  exact hL (equivBotRight (H₂ := H₂) L).symm.finiteDimensional

theorem not_finiteDimensional_prodSub_bot_left {L : Submodule ℂ H₂}
    (hL : ¬ FiniteDimensional ℂ L) : ¬ FiniteDimensional ℂ (prodSub (⊥ : Submodule ℂ H₁) L) := by
  intro h
  exact hL (equivBotLeft (H₁ := H₁) L).symm.finiteDimensional

end Block

/-- If `T` realizes the empty poset, the space is zero, so every operator on it has norm `0`. -/
theorem norm_eq_zero_of_card_eq_zero {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [PartialOrder P] [Finite P] {T : K →L[ℂ] K} {Kp : P → Submodule ℂ K} (hR : Realizes T Kp)
    (hN : Nat.card P = 0) (S : K →L[ℂ] K) : ‖S‖ = 0 := by
  have : IsEmpty P := Finite.card_eq_zero_iff.1 hN
  have htop : (⊤ : Submodule ℂ K) = ⊥ := by
    rw [← hR.2.2.2.1]
    exact iSup_of_empty _
  have hS : S = 0 := ContinuousLinearMap.ext fun x => by
    have hx : x ∈ (⊥ : Submodule ℂ K) := by
      rw [← htop]
      exact Submodule.mem_top
    rw [(Submodule.mem_bot ℂ).1 hx, map_zero, zero_apply]
  rw [hS, norm_zero]

end KClass

end ISP
