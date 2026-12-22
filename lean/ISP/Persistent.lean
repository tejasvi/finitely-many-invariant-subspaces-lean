import ISP.PersistentAux2

/-!
# Lemma 3.1: persistent powers

For an operator built under (S) (`IsA5Construction c`), and assuming the level estimate
(`stmt_level_estimate`): `m_n → ∞`, and there are unit vectors `ξ, ζ ∈ K_1` with
`Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖/2 > 0` for all `n ≥ 1`.

Write `a_n = ⟨T_n^{m_n} ξ^{(n)}, ζ^{(n)}⟩`, `b_n = ‖T_n^{m_n}‖` and `ρ_n = a_n / b_n`, where
`ξ^{(n)}, ζ^{(n)} ∈ K_n` are the images of `ξ, ζ` under the embeddings of (P4). The level estimate
with `p = m_n − 2` and (S) with `k = m_n` give `|ρ_{n+1} − ρ_n| ≤ 3 η_{n+1}`, and passing from
`T̂_n^{m_n}` to `A^{m_n}` changes the ratio by at most `3 η_{n+1}` as well. Since `Re ρ_1 > 7/8` and
`∑ η_n ≤ 1/8`, the ratio `⟨A^{m_n} ξ, ζ⟩ / ‖A^{m_n}‖` has real part `> 1/2`.

Here the inner product `⟪u, v⟫` is conjugate-linear in `u`, so `⟨A ξ, ζ⟩` is `⟪ζ, A ξ⟫`.
-/

namespace ISP

open scoped InnerProductSpace

namespace Persist

variable {c : A5Data}

/-! ### The sequences `a_n`, `b_n`, `ρ_n` -/

variable (c) in
/-- `a_{k+1} = ⟨T_{k+1}^{m_{k+1}} ξ^{(k+1)}, ζ^{(k+1)}⟩`. -/
noncomputable def aSeq (ξ ζ : Blk c.D 1) (k : ℕ) : ℂ :=
  ⟪iter c k ζ, (c.T (k + 1) ^ mSeq c.D (k + 1)) (iter c k ξ)⟫_ℂ

variable (c) in
/-- `b_{k+1} = ‖T_{k+1}^{m_{k+1}}‖`. -/
noncomputable def bSeq (k : ℕ) : ℝ := ‖c.T (k + 1) ^ mSeq c.D (k + 1)‖

variable (c) in
/-- `ρ_{k+1} = a_{k+1} / b_{k+1}`. -/
noncomputable def rho (ξ ζ : Blk c.D 1) (k : ℕ) : ℂ := aSeq c ξ ζ k / (bSeq c k : ℂ)

theorem rho_zero (ξ ζ : Blk c.D 1) :
    rho c ξ ζ 0 = ⟪ζ, (c.T 1 ^ 2) ξ⟫_ℂ / ((‖c.T 1 ^ 2‖ : ℝ) : ℂ) := rfl

theorem bSeq_pos (hc : IsA5Construction c) (k : ℕ) : 0 < bSeq c k :=
  norm_pos_iff.2 (T_pow_ne_zero hc k _ (mSeq_bounds (fact_D c hc) k).2)

theorem norm_aSeq_le (hc : IsA5Construction c) {ξ ζ : Blk c.D 1} (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (k : ℕ) : ‖aSeq c ξ ζ k‖ ≤ bSeq c k :=
  norm_inner_le_of_unit _ ((norm_iter hc k ζ).trans hζ) ((norm_iter hc k ξ).trans hξ)

/-! ### From one level to the next -/

/-- The norms at consecutive levels: for `s + 2 ≤ m_{k+1}`,
`|ε_{k+2}^{−2} ‖T_{k+2}^{m_{k+2} − s}‖ − ‖T_{k+1}^{m_{k+1} − s}‖| ≤ η_{k+2} ‖T_{k+1}^{m_{k+1} − s}‖`. -/
theorem norm_level_step (h : stmt_level_estimate) (hc : IsA5Construction c) (k s : ℕ)
    (hs : s + 2 ≤ mSeq c.D (k + 1)) :
    |(c.ε (k + 2) ^ 2)⁻¹ * ‖c.T (k + 2) ^ (mSeq c.D (k + 2) - s)‖ -
        ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖| ≤
      c.η (k + 2) * ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ := by
  obtain ⟨Q, hQ1, hQ2, -⟩ := level_step h hc k s hs
  have hr : 0 < (c.ε (k + 2) ^ 2)⁻¹ := inv_pos.2 (pow_pos (eps_pos hc k) 2)
  have hce : ((c.ε (k + 2) : ℂ) ^ 2)⁻¹ = (((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
  rw [hce] at hQ1
  have hβ : ‖(((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) • c.T (k + 2) ^ (mSeq c.D (k + 2) - s)‖ =
      (c.ε (k + 2) ^ 2)⁻¹ * ‖c.T (k + 2) ^ (mSeq c.D (k + 2) - s)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc |(c.ε (k + 2) ^ 2)⁻¹ * ‖c.T (k + 2) ^ (mSeq c.D (k + 2) - s)‖ -
        ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖|
      = |‖(((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) • c.T (k + 2) ^ (mSeq c.D (k + 2) - s)‖ - ‖Q‖| := by
        rw [hβ, hQ2]
    _ ≤ ‖(((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) • c.T (k + 2) ^ (mSeq c.D (k + 2) - s) - Q‖ :=
        abs_norm_sub_norm_le _ _
    _ ≤ c.η (k + 2) * ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ := hQ1

/-- `|ρ_{k+2} − ρ_{k+1}| ≤ 3 η_{k+2}`. -/
theorem rho_step (h : stmt_level_estimate) (hc : IsA5Construction c) {ξ ζ : Blk c.D 1}
    (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) (k : ℕ) :
    ‖rho c ξ ζ (k + 1) - rho c ξ ζ k‖ ≤ 3 * c.η (k + 2) := by
  have hb := mSeq_bounds (fact_D c hc) k
  obtain ⟨Q, hQ1, -, hQ3⟩ := level_step h hc k 0 (by omega)
  have hN := norm_level_step h hc k 0 (by omega)
  simp only [Nat.sub_zero] at hQ1 hQ3 hN
  have hr : 0 < (c.ε (k + 2) ^ 2)⁻¹ := inv_pos.2 (pow_pos (eps_pos hc k) 2)
  have hce : ((c.ε (k + 2) : ℂ) ^ 2)⁻¹ = (((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
  rw [hce] at hQ1
  have hu : ‖iter c (k + 1) ζ‖ = 1 := (norm_iter hc (k + 1) ζ).trans hζ
  have hv : ‖iter c (k + 1) ξ‖ = 1 := (norm_iter hc (k + 1) ξ).trans hξ
  have hα : ⟪iter c (k + 1) ζ, ((((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) • c.T (k + 2) ^ mSeq c.D (k + 2))
      (iter c (k + 1) ξ)⟫_ℂ = (((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) * aSeq c ξ ζ (k + 1) := by
    rw [smul_apply, inner_smul_right]
    rfl
  have ha : ⟪iter c (k + 1) ζ, Q (iter c (k + 1) ξ)⟫_ℂ = aSeq c ξ ζ k :=
    hQ3 (iter c k ξ) (iter c k ζ)
  have h1 : ‖(((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) * aSeq c ξ ζ (k + 1) - aSeq c ξ ζ k‖ ≤
      c.η (k + 2) * bSeq c k := by
    have e : (((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) * aSeq c ξ ζ (k + 1) - aSeq c ξ ζ k =
        ⟪iter c (k + 1) ζ, ((((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) • c.T (k + 2) ^ mSeq c.D (k + 2) - Q)
          (iter c (k + 1) ξ)⟫_ℂ := by
      rw [sub_apply, inner_sub_right, hα, ha]
    rw [e]
    refine (norm_inner_le_of_unit _ hu hv).trans ?_
    exact hQ1
  have h2 : |(c.ε (k + 2) ^ 2)⁻¹ * bSeq c (k + 1) - bSeq c k| ≤ c.η (k + 2) * bSeq c k := hN
  have key := ratio_step (a := aSeq c ξ ζ k)
    (α := (((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) * aSeq c ξ ζ (k + 1))
    (b := bSeq c k) (β := (c.ε (k + 2) ^ 2)⁻¹ * bSeq c (k + 1)) (η := c.η (k + 2))
    (bSeq_pos hc k) (norm_aSeq_le hc hξ hζ k) (eta_nonneg hc k) (eta_le hc k) h1 h2
  have hr' : (((c.ε (k + 2) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [Complex.ofReal_mul, mul_div_mul_left _ _ hr'] at key
  exact key.2

/-- `|ρ_{k+1} − ρ_1| ≤ 3 ∑_{j < k} η_{j+2}`. -/
theorem rho_dist (h : stmt_level_estimate) (hc : IsA5Construction c) {ξ ζ : Blk c.D 1}
    (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) (k : ℕ) :
    ‖rho c ξ ζ k - rho c ξ ζ 0‖ ≤ 3 * ∑ j ∈ Finset.range k, c.η (j + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    calc ‖rho c ξ ζ (k + 1) - rho c ξ ζ 0‖
        ≤ ‖rho c ξ ζ (k + 1) - rho c ξ ζ k‖ + ‖rho c ξ ζ k - rho c ξ ζ 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 3 * c.η (k + 2) + 3 * ∑ j ∈ Finset.range k, c.η (j + 2) :=
          add_le_add (rho_step h hc hξ hζ k) ih
      _ = 3 * ∑ j ∈ Finset.range k, c.η (j + 2) + 3 * c.η (k + 2) := add_comm _ _

/-! ### Passing to `A` -/

/-- Passing from `T̂_{k+1}^{m_{k+1}}` to `A^{m_{k+1}}`: `‖A^{m_{k+1}}‖ ≥ (1 − η_{k+2}) b_{k+1}`, and
the ratio `⟨A^{m_{k+1}} ξ, ζ⟩ / ‖A^{m_{k+1}}‖` is within `3 η_{k+2}` of `ρ_{k+1}`. -/
theorem A_ratio (hc : IsA5Construction c) {ξ ζ : Blk c.D 1} (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (k : ℕ) :
    (1 - c.η (k + 2)) * bSeq c k ≤ ‖c.A ^ mSeq c.D (k + 1)‖ ∧
      ‖⟪c.J 1 ζ, (c.A ^ mSeq c.D (k + 1)) (c.J 1 ξ)⟫_ℂ / ((‖c.A ^ mSeq c.D (k + 1)‖ : ℝ) : ℂ) -
        rho c ξ ζ k‖ ≤ 3 * c.η (k + 2) := by
  have hb := mSeq_bounds (fact_D c hc) k
  have hstep := A_step hc k 0 (by omega)
  simp only [Nat.sub_zero] at hstep
  have hP := fact_P4b c hc (k + 1) (by omega) (c.T (k + 1) ^ mSeq c.D (k + 1))
  have hJζ : ‖c.J 1 ζ‖ = 1 := ((c.J 1).norm_map ζ).trans hζ
  have hJξ : ‖c.J 1 ξ‖ = 1 := ((c.J 1).norm_map ξ).trans hξ
  have ha : ⟪c.J 1 ζ, c.hat (k + 1) (c.T (k + 1) ^ mSeq c.D (k + 1)) (c.J 1 ξ)⟫_ℂ =
      aSeq c ξ ζ k := by
    rw [← J_iter hc k ζ, ← J_iter hc k ξ, hP.2, LinearIsometry.inner_map_map]
    rfl
  have h1 : ‖⟪c.J 1 ζ, (c.A ^ mSeq c.D (k + 1)) (c.J 1 ξ)⟫_ℂ - aSeq c ξ ζ k‖ ≤
      c.η (k + 2) * bSeq c k := by
    have e : ⟪c.J 1 ζ, (c.A ^ mSeq c.D (k + 1)) (c.J 1 ξ)⟫_ℂ - aSeq c ξ ζ k =
        ⟪c.J 1 ζ, (c.A ^ mSeq c.D (k + 1) - c.hat (k + 1) (c.T (k + 1) ^ mSeq c.D (k + 1)))
          (c.J 1 ξ)⟫_ℂ := by
      rw [sub_apply, inner_sub_right, ha]
    rw [e]
    refine (norm_inner_le_of_unit _ hJζ hJξ).trans ?_
    exact hstep
  have h2 : |‖c.A ^ mSeq c.D (k + 1)‖ - bSeq c k| ≤ c.η (k + 2) * bSeq c k := by
    have e : bSeq c k = ‖c.hat (k + 1) (c.T (k + 1) ^ mSeq c.D (k + 1))‖ := hP.1.symm
    calc |‖c.A ^ mSeq c.D (k + 1)‖ - bSeq c k|
        = |‖c.A ^ mSeq c.D (k + 1)‖ - ‖c.hat (k + 1) (c.T (k + 1) ^ mSeq c.D (k + 1))‖| := by
          rw [← e]
      _ ≤ ‖c.A ^ mSeq c.D (k + 1) - c.hat (k + 1) (c.T (k + 1) ^ mSeq c.D (k + 1))‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ c.η (k + 2) * bSeq c k := hstep
  exact ratio_step (bSeq_pos hc k) (norm_aSeq_le hc hξ hζ k) (eta_nonneg hc k) (eta_le hc k) h1 h2

/-- If `|w/β − ρ| ≤ δ` with `β > 0` and `Re ρ − δ ≥ 1/2`, then `β/2 ≤ Re w`. -/
theorem half_le_re {w ρ : ℂ} {β δ : ℝ} (hβ : 0 < β) (h : ‖w / (β : ℂ) - ρ‖ ≤ δ)
    (hρ : 1 / 2 ≤ ρ.re - δ) : β / 2 ≤ w.re := by
  have h3 := Complex.abs_re_le_norm (w / (β : ℂ) - ρ)
  rw [Complex.sub_re, Complex.div_ofReal_re] at h3
  have h4 := (abs_le.1 h3).1
  have h5 : 1 / 2 ≤ w.re / β := by linarith
  rw [le_div_iff₀ hβ] at h5
  linarith

/-- The conclusion of Lemma 3.1 at level `k + 1`. -/
theorem persistent_at (h : stmt_level_estimate) (hc : IsA5Construction c) {ξ ζ : Blk c.D 1}
    (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (h0 : 7 / 8 * ‖c.T 1 ^ 2‖ < RCLike.re ⟪ζ, (c.T 1 ^ 2) ξ⟫_ℂ) (k : ℕ) :
    0 < ‖c.A ^ mSeq c.D (k + 1)‖ ∧
      ‖c.A ^ mSeq c.D (k + 1)‖ / 2 ≤
        RCLike.re ⟪c.J 1 ζ, (c.A ^ mSeq c.D (k + 1)) (c.J 1 ξ)⟫_ℂ := by
  obtain ⟨hA1, hA2⟩ := A_ratio hc hξ hζ k
  have hdist := rho_dist h hc hξ hζ k
  have hsum := sum_eta_le hc (Finset.range (k + 1))
  rw [Finset.sum_range_succ] at hsum
  have hη := eta_le hc k
  have hb := bSeq_pos hc k
  have hApos : 0 < ‖c.A ^ mSeq c.D (k + 1)‖ := lt_of_lt_of_le (mul_pos (by linarith) hb) hA1
  refine ⟨hApos, ?_⟩
  have hpos1 : 0 < ‖c.T 1 ^ 2‖ := bSeq_pos hc 0
  have hre0 : 7 / 8 < (rho c ξ ζ 0).re := by
    rw [rho_zero, Complex.div_ofReal_re, lt_div_iff₀ hpos1]
    exact h0
  have hdz : ‖⟪c.J 1 ζ, (c.A ^ mSeq c.D (k + 1)) (c.J 1 ξ)⟫_ℂ /
      ((‖c.A ^ mSeq c.D (k + 1)‖ : ℝ) : ℂ) - rho c ξ ζ 0‖ ≤ 3 / 8 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (rho c ξ ζ k) _).trans ?_
    linarith
  have key := half_le_re hApos hdz (by linarith)
  exact key

end Persist

open Persist in
/-- **Lemma 3.1** (persistent powers), for the construction, from the level estimate. -/
theorem lem_persistent_of (h : stmt_level_estimate) : stmt_lem_persistent := by
  intro c hc
  refine ⟨tendsto_mSeq (fact_D c hc), ?_⟩
  obtain ⟨ξ, ζ, hξ, hζ, h0⟩ := exists_start hc
  refine ⟨ξ, ζ, hξ, hζ, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact persistent_at h hc hξ hζ h0 k

end ISP
