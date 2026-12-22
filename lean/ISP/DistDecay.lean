import ISP.Spec16
import ISP.LevelEstimateAux

/-!
# Lemma 7.1 for the construction of [10]

Given data `c` satisfying (P1)–(P4) and (S) (`IsA5Construction c`), a scaling `0 < β ≤ 1`, and a
sequence `ρ` satisfying the bounds `DecayParams β ρ`, we prove `‖(β A)^a‖ ≤ ρ a` for every `a ≥ 1`.

* The block dimensions `d_n = blockDim c.D n` satisfy `1 ≤ d_n < d_{n+1}`, so every `a ≥ 1` has
  either `a < d_1` or `d_n ≤ a < d_{n+1}` for some `n ≥ 1`.
* If `a < d_1`, then `‖(β A)^a‖ = β^a ‖A^a‖ ≤ β^a ≤ ρ a` since `‖A‖ ≤ 1`.
* If `d_n ≤ a < d_{n+1}` with `n ≥ 1`, writing `a = (a − d_n) + d_n`, (P1)–(P3) give
  `‖T_{n+1}^a‖ = ‖T_{n+1}^{a − d_n} (ε_{n+1} y_n)‖ ≤ 2 ε_{n+1}`. By (P4), both `A` and
  `T̂_{n+1}` are contractions within `2 τ_{n+2}`, so telescoping gives
  `‖A^a − (T_{n+1}^a)^‖ ≤ 2 a τ_{n+2}` and hence `‖A^a‖ ≤ 2 ε_{n+1} + 2 a τ_{n+2}`.
  Multiplying by `β^a` and applying the `ε` and `τ` bounds of `DecayParams` yields `ρ a`.
-/

namespace ISP

namespace DistC1

/-- `d_n ≥ 1` when every slot count `D_k` (`k ≥ 1`) is at least `3`. -/
theorem one_le_blockDim {D : ℕ → ℕ} (hD : ∀ n, 1 ≤ n → 3 ≤ D n) : ∀ n, 1 ≤ blockDim D n
  | 0 => le_rfl
  | n + 1 => by
      have h1 := one_le_blockDim hD n
      have h2 := hD (n + 1) (by omega)
      show 1 ≤ blockDim D n * D (n + 1)
      calc 1 = 1 * 1 := rfl
        _ ≤ blockDim D n * D (n + 1) := Nat.mul_le_mul h1 (by omega)

/-- `d_n < d_{n+1}` when every slot count `D_k` (`k ≥ 1`) is at least `3`. -/
theorem blockDim_lt_succ {D : ℕ → ℕ} (hD : ∀ n, 1 ≤ n → 3 ≤ D n) (n : ℕ) :
    blockDim D n < blockDim D (n + 1) := by
  have h1 := one_le_blockDim hD n
  have h2 := hD (n + 1) (by omega)
  show blockDim D n < blockDim D n * D (n + 1)
  calc blockDim D n = blockDim D n * 1 := (mul_one _).symm
    _ < blockDim D n * D (n + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- `n < d_n` for all `n`. -/
theorem lt_blockDim {D : ℕ → ℕ} (hD : ∀ n, 1 ≤ n → 3 ≤ D n) : ∀ n, n < blockDim D n
  | 0 => Nat.zero_lt_one
  | n + 1 => lt_of_le_of_lt (lt_blockDim hD n) (blockDim_lt_succ hD n)

/-- Every `a : ℕ` satisfies either `a < d_1` or `d_n ≤ a < d_{n+1}` for some `n ≥ 1`. -/
theorem lt_blockDim_or_exists_interval {D : ℕ → ℕ} (hD : ∀ n, 1 ≤ n → 3 ≤ D n) (a : ℕ) :
    a < blockDim D 1 ∨ ∃ n, 1 ≤ n ∧ blockDim D n ≤ a ∧ a < blockDim D (n + 1) := by
  by_cases h0 : a < blockDim D 1
  · exact Or.inl h0
  · right
    have hge : blockDim D 1 ≤ a := Nat.le_of_not_lt h0
    have aux : ∀ k, a < blockDim D (k + 1) →
        ∃ n, 1 ≤ n ∧ blockDim D n ≤ a ∧ a < blockDim D (n + 1) := by
      intro k
      induction k with
      | zero =>
        intro hlt
        exact absurd hlt (not_lt_of_ge hge)
      | succ k ih =>
        intro hlt
        by_cases hk : a < blockDim D (k + 1)
        · exact ih hk
        · exact ⟨k + 1, by omega, Nat.le_of_not_lt hk, hlt⟩
    exact aux a (lt_trans (Nat.lt_succ_self a) (lt_blockDim hD (a + 1)))

/-- For `β ≥ 0`, `‖(β B)^a‖ = β^a ‖B^a‖`. -/
theorem norm_smul_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {β : ℝ} (hβ : 0 ≤ β) (B : E →L[ℂ] E) (a : ℕ) :
    ‖((β : ℂ) • B) ^ a‖ = β ^ a * ‖B ^ a‖ := by
  rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ]

/-- For `n ≥ 1` and `a ≥ d_n`, `‖T_{n+1}^a‖ ≤ 2 ε_{n+1}` by (P1)–(P3). -/
theorem norm_T_pow_le {c : A5Data} (hc : IsA5Construction c) {n a : ℕ} (hn : 1 ≤ n)
    (ha : blockDim c.D n ≤ a) : ‖c.T (n + 1) ^ a‖ ≤ 2 * c.ε (n + 1) := by
  obtain ⟨-, -, hP1, -, hT1, hP3, -⟩ := hc
  obtain ⟨hε, hTdn⟩ := hP1 n hn
  have h1 : ‖(1 : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1))‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hTr : ‖c.T (n + 1) ^ (a - blockDim c.D n)‖ ≤ 1 :=
    LevelEst.norm_pow_le_one h1 (hT1 (n + 1) (by omega)) _
  have hy : ‖c.yOp n‖ ≤ 2 := (hP3 n hn).1
  have hsplit : c.T (n + 1) ^ a =
      (c.ε (n + 1) : ℂ) • (c.T (n + 1) ^ (a - blockDim c.D n) * c.yOp n) := by
    have ha' : a = (a - blockDim c.D n) + blockDim c.D n := (Nat.sub_add_cancel ha).symm
    conv_lhs => rw [ha']
    rw [pow_add, hTdn, mul_smul_comm]
  rw [hsplit, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  calc c.ε (n + 1) * ‖c.T (n + 1) ^ (a - blockDim c.D n) * c.yOp n‖
      ≤ c.ε (n + 1) * (‖c.T (n + 1) ^ (a - blockDim c.D n)‖ * ‖c.yOp n‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) hε.le
    _ ≤ c.ε (n + 1) * (1 * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hTr hy (norm_nonneg _) zero_le_one) hε.le
    _ = 2 * c.ε (n + 1) := by ring

/-- For `n ≥ 1` and `a ≥ d_n`, `‖A^a‖ ≤ 2 ε_{n+1} + 2 a τ_{n+2}`. -/
theorem norm_A_pow_le {c : A5Data} (hc : IsA5Construction c) {n a : ℕ} (hn : 1 ≤ n)
    (ha : blockDim c.D n ≤ a) :
    ‖c.A ^ a‖ ≤ 2 * c.ε (n + 1) + 2 * (a : ℝ) * c.τ (n + 1 + 1) := by
  have hTa : ‖c.T (n + 1) ^ a‖ ≤ 2 * c.ε (n + 1) := norm_T_pow_le hc hn ha
  obtain ⟨-, -, -, -, hT1, -, -, hhat, hA1, hAapprox, -⟩ := hc
  have h1 : ‖(1 : ell2 →L[ℂ] ell2)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hhat1 : ‖c.hat (n + 1) (c.T (n + 1))‖ ≤ 1 := by
    rw [(hhat (n + 1) (by omega) (c.T (n + 1))).1]
    exact hT1 (n + 1) (by omega)
  have htel : ‖c.A ^ a - c.hat (n + 1) (c.T (n + 1)) ^ a‖ ≤ (a : ℝ) * (2 * c.τ (n + 1 + 1)) :=
    (LevelEst.norm_pow_sub_pow_le h1 hA1 hhat1 a).trans
      (mul_le_mul_of_nonneg_left (hAapprox (n + 1) (by omega)) (Nat.cast_nonneg a))
  have hhatpow : ‖c.hat (n + 1) (c.T (n + 1)) ^ a‖ = ‖c.T (n + 1) ^ a‖ := by
    rw [← map_pow, (hhat (n + 1) (by omega) (c.T (n + 1) ^ a)).1]
  calc ‖c.A ^ a‖
      = ‖(c.A ^ a - c.hat (n + 1) (c.T (n + 1)) ^ a) + c.hat (n + 1) (c.T (n + 1)) ^ a‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖c.A ^ a - c.hat (n + 1) (c.T (n + 1)) ^ a‖ + ‖c.hat (n + 1) (c.T (n + 1)) ^ a‖ :=
        norm_add_le _ _
    _ ≤ (a : ℝ) * (2 * c.τ (n + 1 + 1)) + 2 * c.ε (n + 1) := by
        rw [hhatpow]
        exact add_le_add htel hTa
    _ = 2 * c.ε (n + 1) + 2 * (a : ℝ) * c.τ (n + 1 + 1) := by ring

end DistC1

open DistC1 in
/-- **Lemma 7.1** for the construction: under the bounds `DecayParams`, `‖(β A)^a‖ ≤ ρ a` for
all `a ≥ 1`. -/
theorem decay_construction : stmt_decay_construction := by
  intro c β ρ hc hβ _ hdec a ha1
  obtain ⟨hdec1, hdec2, hdec3⟩ := hdec
  have hβa : 0 ≤ β ^ a := pow_nonneg hβ.le a
  rcases lt_blockDim_or_exists_interval hc.1 a with ha_lt | ⟨n, hn, hdn, ha_lt⟩
  · have h1 : ‖(1 : ell2 →L[ℂ] ell2)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    have hAa : ‖c.A ^ a‖ ≤ 1 := LevelEst.norm_pow_le_one h1 hc.2.2.2.2.2.2.2.2.1 a
    calc ‖((β : ℂ) • c.A) ^ a‖
        = β ^ a * ‖c.A ^ a‖ := norm_smul_pow hβ.le c.A a
      _ ≤ β ^ a * 1 := mul_le_mul_of_nonneg_left hAa hβa
      _ = β ^ a := mul_one _
      _ ≤ ρ a := hdec1 a ha1 ha_lt
  · have hAa := norm_A_pow_le hc hn hdn
    have hεb : 4 * c.ε (n + 1) * β ^ a ≤ ρ a := hdec2 n hn a hdn ha_lt
    have hτb : 4 * (a : ℝ) * c.τ (n + 1 + 1) * β ^ a ≤ ρ a :=
      hdec3 (n + 1) (by omega) a ha1 ha_lt
    calc ‖((β : ℂ) • c.A) ^ a‖
        = β ^ a * ‖c.A ^ a‖ := norm_smul_pow hβ.le c.A a
      _ ≤ β ^ a * (2 * c.ε (n + 1) + 2 * (a : ℝ) * c.τ (n + 1 + 1)) :=
          mul_le_mul_of_nonneg_left hAa hβa
      _ = (4 * c.ε (n + 1) * β ^ a + 4 * (a : ℝ) * c.τ (n + 1 + 1) * β ^ a) / 2 := by ring
      _ ≤ (ρ a + ρ a) / 2 := by linarith
      _ = ρ a := by ring

end ISP
