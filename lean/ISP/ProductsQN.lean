import ISP.Spec8

/-!
# Corollary 4.5: quasinilpotence on a block

Let `X`, `Y` be commuting operators and `F` a subspace with `Y^s = 0` on `F` for `s ≥ n`. If
`‖X^m‖ ≤ δ^m` eventually for every `δ > 0`, then `‖(X + Y)^k|_F‖^{1/k} → 0`.

Proof: `(X + Y)^k = ∑_{a+b=k} C(k, a) X^a Y^b`, and on `F` only the terms with `b < n` survive, so
`‖(X + Y)^k|_F‖ ≤ (k + 1) k^n δ^{k-n} (1 + ‖Y‖)^n` once `‖X^a‖ ≤ δ^a` for `a ≥ k - n`; with
`δ ≤ ε/2` this is `< ε^k` for large `k`, since `k^{n+1}/2^k → 0`.
-/

namespace ISP

namespace ProductsProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_pow_le_one_add (Y : E →L[ℂ] E) (b : ℕ) : ‖Y ^ b‖ ≤ (1 + ‖Y‖) ^ b := by
  induction b with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ b ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih (by linarith [norm_nonneg Y]) (norm_nonneg _) (by positivity))

/-- The binomial bound on `F`. -/
theorem norm_pow_restrict_le (X Y : E →L[ℂ] E) (hXY : Commute X Y) (F : Submodule ℂ E) {n : ℕ}
    (hY : ∀ w ∈ F, ∀ s, n ≤ s → (Y ^ s) w = 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {K₀ : ℕ}
    (hK : ∀ m, K₀ ≤ m → ‖X ^ m‖ ≤ δ ^ m) {k : ℕ} (hk : K₀ + n ≤ k) :
    ‖((X + Y) ^ k) ∘L F.subtypeL‖ ≤
      (k + 1 : ℝ) * ((k : ℝ) ^ n * δ ^ (k - n) * (1 + ‖Y‖) ^ n) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have e : (((X + Y) ^ k) ∘L F.subtypeL) w =
      ∑ m ∈ Finset.HasAntidiagonal.antidiagonal k,
        k.choose m.1 • (X ^ m.1) ((Y ^ m.2) (w : E)) := by
    rw [ContinuousLinearMap.comp_apply, hXY.add_pow']
    simp [mul_apply_eq_comp]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.HasAntidiagonal.antidiagonal k,
      ‖k.choose m.1 • (X ^ m.1) ((Y ^ m.2) (w : E))‖ ≤
        (k : ℝ) ^ n * δ ^ (k - n) * (1 + ‖Y‖) ^ n * ‖(w : E)‖ := by
    intro m hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
    by_cases hb : n ≤ m.2
    · rw [hY w w.2 m.2 hb, map_zero, smul_zero, norm_zero]
      positivity
    · have hb' : m.2 < n := not_le.1 hb
      have hch : (k.choose m.1 : ℝ) ≤ (k : ℝ) ^ n := by
        have h1 : k.choose m.1 = k.choose m.2 := Nat.choose_symm_of_eq_add hm.symm
        have h2 : k.choose m.2 ≤ k ^ m.2 := Nat.choose_le_pow k m.2
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have h3 : (k : ℝ) ^ m.2 ≤ (k : ℝ) ^ n := pow_le_pow_right₀ hk1 hb'.le
        calc (k.choose m.1 : ℝ) = (k.choose m.2 : ℝ) := by rw [h1]
          _ ≤ (k : ℝ) ^ m.2 := by exact_mod_cast h2
          _ ≤ (k : ℝ) ^ n := h3
      have hX : ‖X ^ m.1‖ ≤ δ ^ (k - n) :=
        (hK m.1 (by omega)).trans (pow_le_pow_of_le_one hδ0 hδ1 (by omega))
      have hYb : ‖Y ^ m.2‖ ≤ (1 + ‖Y‖) ^ n :=
        (norm_pow_le_one_add Y m.2).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg Y]) hb'.le)
      calc ‖k.choose m.1 • (X ^ m.1) ((Y ^ m.2) (w : E))‖
          ≤ (k.choose m.1 : ℝ) * ‖(X ^ m.1) ((Y ^ m.2) (w : E))‖ := norm_nsmul_le
        _ ≤ (k : ℝ) ^ n * (‖X ^ m.1‖ * (‖Y ^ m.2‖ * ‖(w : E)‖)) := by
            refine mul_le_mul hch ?_ (norm_nonneg _) (by positivity)
            exact ((X ^ m.1).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((Y ^ m.2).le_opNorm _) (norm_nonneg _))
        _ ≤ (k : ℝ) ^ n * (δ ^ (k - n) * ((1 + ‖Y‖) ^ n * ‖(w : E)‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hX
              (mul_le_mul_of_nonneg_right hYb (norm_nonneg _)) (by positivity)
              (pow_nonneg hδ0 _)) (by positivity)
        _ = (k : ℝ) ^ n * δ ^ (k - n) * (1 + ‖Y‖) ^ n * ‖(w : E)‖ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul, Submodule.norm_coe]
  push_cast
  ring

/-- `‖(X + Y)^k|_F‖^{1/k} → 0`. -/
theorem tendsto_norm_pow_restrict (X Y : E →L[ℂ] E) (hXY : Commute X Y) (F : Submodule ℂ E)
    (n : ℕ) (hY : ∀ w ∈ F, ∀ s, n ≤ s → (Y ^ s) w = 0)
    (hX : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in Filter.atTop, ‖X ^ m‖ ≤ δ ^ m) :
    Filter.Tendsto (fun k : ℕ => ‖((X + Y) ^ k) ∘L F.subtypeL‖ ^ (1 / (k : ℝ))) Filter.atTop
      (nhds 0) := by
  refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall fun k =>
    lt_of_lt_of_le ha (Real.rpow_nonneg (norm_nonneg (((X + Y) ^ k) ∘L F.subtypeL)) _),
    fun a ha => ?_⟩
  obtain ⟨δ, hδ0, hδ1, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a / 2 :=
    ⟨min (a / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans (by norm_num), min_le_left _ _⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (hX δ hδ0)
  have hc : 0 < (1 + ‖Y‖) ^ n := pow_pos (by linarith [norm_nonneg Y]) n
  have hδn : 0 < δ ^ n := pow_pos hδ0 n
  obtain ⟨C, hC, hCpos⟩ : ∃ C : ℝ, C = (1 + ‖Y‖) ^ n / δ ^ n ∧ 0 < C :=
    ⟨_, rfl, div_pos hc hδn⟩
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (n + 1) (show (1 : ℝ) < 2 by norm_num)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ (n + 1) / 2 ^ k < 1 / (2 * C) :=
    (tendsto_order.1 hlim).2 _ (div_pos one_pos (mul_pos two_pos hCpos))
  filter_upwards [hev, Filter.eventually_ge_atTop (K₀ + n + 1)] with k hk1 hk2
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hbound := norm_pow_restrict_le X Y hXY F hY hδ0.le hδ1 hK₀ (show K₀ + n ≤ k by omega)
  have h5 : 0 < a ^ k := pow_pos ha k
  have h6 : (k : ℝ) ^ (n + 1) / 2 ^ k * (2 * C) < 1 := by
    rwa [lt_div_iff₀ (mul_pos two_pos hCpos)] at hk1
  have hlt : (k + 1 : ℝ) * ((k : ℝ) ^ n * δ ^ (k - n) * (1 + ‖Y‖) ^ n) < a ^ k := by
    have e1 : δ ^ (k - n) = δ ^ k / δ ^ n := pow_sub₀ δ hδ0.ne' (by omega)
    have e2 : (k + 1 : ℝ) * ((k : ℝ) ^ n * δ ^ (k - n) * (1 + ‖Y‖) ^ n) =
        (k + 1 : ℝ) * (k : ℝ) ^ n * δ ^ k * C := by
      rw [e1, hC]
      ring
    have h3 : δ ^ k ≤ a ^ k / 2 ^ k := by
      rw [← div_pow]
      exact pow_le_pow_left₀ hδ0.le hδa k
    have e3 : (2 * k : ℝ) * (k : ℝ) ^ n * (a ^ k / 2 ^ k) * C =
        (k : ℝ) ^ (n + 1) / 2 ^ k * (2 * C) * a ^ k := by
      ring
    calc (k + 1 : ℝ) * ((k : ℝ) ^ n * δ ^ (k - n) * (1 + ‖Y‖) ^ n)
        = (k + 1 : ℝ) * (k : ℝ) ^ n * δ ^ k * C := e2
      _ ≤ (2 * k : ℝ) * (k : ℝ) ^ n * (a ^ k / 2 ^ k) * C := by
          refine mul_le_mul_of_nonneg_right ?_ hCpos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) n))
            h3 (pow_nonneg hδ0.le k) (mul_nonneg (by linarith) (pow_nonneg (by linarith) n))
      _ = (k : ℝ) ^ (n + 1) / 2 ^ k * (2 * C) * a ^ k := e3
      _ < 1 * a ^ k := mul_lt_mul_of_pos_right h6 h5
      _ = a ^ k := one_mul _
  have h7 : ‖((X + Y) ^ k) ∘L F.subtypeL‖ < a ^ k := hbound.trans_lt hlt
  calc ‖((X + Y) ^ k) ∘L F.subtypeL‖ ^ (1 / (k : ℝ)) < (a ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_lt_rpow (norm_nonneg (((X + Y) ^ k) ∘L F.subtypeL)) h7
          (div_pos one_pos (by linarith))
    _ = a := by
        rw [one_div, Real.pow_rpow_inv_natCast ha.le (by omega)]

end ProductsProof

end ISP
