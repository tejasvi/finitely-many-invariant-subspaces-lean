import ISP.Persistent

/-!
# Lemma 3.3: bounded ratios

For an operator built under (S) (`IsA5Construction c`), and assuming the level estimate
(`stmt_level_estimate`): for each `s`, the ratios `‖A^{m_n − s}‖ / ‖A^{m_n}‖` (`n ≥ 1`, `m_n ≥ s`)
are bounded.

Write `r_n(s) = ‖T_n^{m_n − s}‖ / ‖T_n^{m_n}‖`. Once `m_n ≥ s + 2`, the level estimate with
`p = m_n − 2 − s` and with `p = m_n − 2`, together with (S), give `r_{n+1}(s) ≤ (1 + 3 η_{n+1}) r_n(s)`;
hence `r_n(s) ≤ r_{n_0}(s) exp(3 ∑ η) ≤ r_{n_0}(s) e^{3/8}` for `n ≥ n_0`. Passing from `T̂_n` to `A`
costs another factor `1 + 3 η_{n+1} ≤ 2`, and the finitely many remaining ratios are bounded by their sum.
-/

namespace ISP

open scoped InnerProductSpace

namespace Persist

variable {c : A5Data}

variable (c) in
/-- `r_{k+1}(s) = ‖T_{k+1}^{m_{k+1} − s}‖ / ‖T_{k+1}^{m_{k+1}}‖`. -/
noncomputable def tRatio (s k : ℕ) : ℝ := ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ / bSeq c k

variable (c) in
/-- `‖A^{m_{k+1} − s}‖ / ‖A^{m_{k+1}}‖`. -/
noncomputable def aRatio (s k : ℕ) : ℝ :=
  ‖c.A ^ (mSeq c.D (k + 1) - s)‖ / ‖c.A ^ mSeq c.D (k + 1)‖

variable (c) in
theorem tRatio_nonneg (s k : ℕ) : 0 ≤ tRatio c s k :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

variable (c) in
theorem aRatio_nonneg (s k : ℕ) : 0 ≤ aRatio c s k :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem le_one_add_mul_of_abs {x y η : ℝ} (h : |y - x| ≤ η * x) : y ≤ (1 + η) * x := by
  have := (abs_le.1 h).2
  linarith

theorem one_sub_mul_le_of_abs {x y η : ℝ} (h : |y - x| ≤ η * x) : (1 - η) * x ≤ y := by
  have := (abs_le.1 h).1
  linarith

/-- `r_{k+2}(s) ≤ (1 + 3 η_{k+2}) r_{k+1}(s)` when `s + 2 ≤ m_{k+1}`. -/
theorem tRatio_step (h : stmt_level_estimate) (hc : IsA5Construction c) (s k : ℕ)
    (hk : s + 2 ≤ mSeq c.D (k + 1)) :
    tRatio c s (k + 1) ≤ (1 + 3 * c.η (k + 2)) * tRatio c s k := by
  have hs := norm_level_step h hc k s hk
  have h0 := norm_level_step h hc k 0 (by omega)
  simp only [Nat.sub_zero] at h0
  have hr : 0 < (c.ε (k + 2) ^ 2)⁻¹ := inv_pos.2 (pow_pos (eps_pos hc k) 2)
  have h2 : (1 - c.η (k + 2)) * bSeq c k ≤ (c.ε (k + 2) ^ 2)⁻¹ * bSeq c (k + 1) :=
    one_sub_mul_le_of_abs h0
  have key := frac_step (x := ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖)
    (x' := (c.ε (k + 2) ^ 2)⁻¹ * ‖c.T (k + 2) ^ (mSeq c.D (k + 2) - s)‖)
    (y := bSeq c k) (y' := (c.ε (k + 2) ^ 2)⁻¹ * bSeq c (k + 1)) (η := c.η (k + 2))
    (norm_nonneg _) (bSeq_pos hc k) (eta_nonneg hc k) (eta_le hc k)
    (le_one_add_mul_of_abs hs) h2
  rw [mul_div_mul_left _ _ hr.ne'] at key
  exact key

/-- `r_{k+1}(s) ≤ r_{s+1}(s) exp (3 ∑_{s ≤ j < k} η_{j+2})` for `k ≥ s`. -/
theorem tRatio_le_exp (h : stmt_level_estimate) (hc : IsA5Construction c) (s : ℕ) :
    ∀ k, s ≤ k →
      tRatio c s k ≤ tRatio c s s * Real.exp (3 * ∑ j ∈ Finset.Ico s k, c.η (j + 2)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hm := mSeq_ge (fact_D c hc) k
    have hstep := tRatio_step h hc s k (by omega)
    have hnn := tRatio_nonneg c s k
    have hexp : 1 + 3 * c.η (k + 2) ≤ Real.exp (3 * c.η (k + 2)) := by
      have := Real.add_one_le_exp (3 * c.η (k + 2))
      linarith
    rw [Finset.sum_Ico_succ_top hk, mul_add, Real.exp_add]
    calc tRatio c s (k + 1) ≤ (1 + 3 * c.η (k + 2)) * tRatio c s k := hstep
      _ ≤ Real.exp (3 * c.η (k + 2)) *
            (tRatio c s s * Real.exp (3 * ∑ j ∈ Finset.Ico s k, c.η (j + 2))) :=
          mul_le_mul hexp ih hnn (Real.exp_pos _).le
      _ = tRatio c s s * (Real.exp (3 * ∑ j ∈ Finset.Ico s k, c.η (j + 2)) *
            Real.exp (3 * c.η (k + 2))) := by ring

/-- Passing to `A`: `‖A^{m_{k+1} − s}‖ / ‖A^{m_{k+1}}‖ ≤ (1 + 3 η_{k+2}) r_{k+1}(s)` when
`s < m_{k+1}`. -/
theorem aRatio_le (hc : IsA5Construction c) (s k : ℕ) (hk : s < mSeq c.D (k + 1)) :
    aRatio c s k ≤ (1 + 3 * c.η (k + 2)) * tRatio c s k := by
  have hb := mSeq_bounds (fact_D c hc) k
  have hs := A_step hc k s hk
  have h0 := A_step hc k 0 (by omega)
  simp only [Nat.sub_zero] at h0
  have hPs := (fact_P4b c hc (k + 1) (by omega) (c.T (k + 1) ^ (mSeq c.D (k + 1) - s))).1
  have hP0 := (fact_P4b c hc (k + 1) (by omega) (c.T (k + 1) ^ mSeq c.D (k + 1))).1
  have hx' : ‖c.A ^ (mSeq c.D (k + 1) - s)‖ ≤
      (1 + c.η (k + 2)) * ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ := by
    have := norm_sub_norm_le (c.A ^ (mSeq c.D (k + 1) - s))
      (c.hat (k + 1) (c.T (k + 1) ^ (mSeq c.D (k + 1) - s)))
    rw [hPs] at this
    linarith
  have hy' : (1 - c.η (k + 2)) * bSeq c k ≤ ‖c.A ^ mSeq c.D (k + 1)‖ := by
    have := norm_sub_norm_le (c.hat (k + 1) (c.T (k + 1) ^ mSeq c.D (k + 1)))
      (c.A ^ mSeq c.D (k + 1))
    rw [hP0, norm_sub_rev] at this
    show (1 - c.η (k + 2)) * ‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ ≤ _
    linarith
  exact frac_step (norm_nonneg _) (bSeq_pos hc k) (eta_nonneg hc k) (eta_le hc k) hx' hy'

end Persist

open Persist in
/-- **Lemma 3.3** (bounded ratios), for the construction, from the level estimate. -/
theorem lem_ratios_of (h : stmt_level_estimate) : stmt_lem_ratios := by
  intro c hc s
  refine ⟨(1 + 3 / 8) * (tRatio c s s * Real.exp (3 / 8)) + ∑ j ∈ Finset.range s, aRatio c s j,
    ?_⟩
  rintro r ⟨n, hn, -, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show aRatio c s k ≤ _
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range s, aRatio c s j :=
    Finset.sum_nonneg (fun j _ => aRatio_nonneg c s j)
  have htss := tRatio_nonneg c s s
  have hB0 : 0 ≤ (1 + 3 / 8) * (tRatio c s s * Real.exp (3 / 8)) :=
    mul_nonneg (by norm_num) (mul_nonneg htss (Real.exp_pos _).le)
  by_cases hks : s ≤ k
  · have hm := mSeq_ge (fact_D c hc) k
    have h1 := aRatio_le hc s k (by omega)
    have h2 := tRatio_le_exp h hc s k hks
    have h3 := sum_eta_le hc (Finset.Ico s k)
    have hη := eta_le hc k
    have hexp : Real.exp (3 * ∑ j ∈ Finset.Ico s k, c.η (j + 2)) ≤ Real.exp (3 / 8) :=
      Real.exp_le_exp.2 (by linarith)
    have htnn := tRatio_nonneg c s k
    have h4 : tRatio c s k ≤ tRatio c s s * Real.exp (3 / 8) :=
      h2.trans (mul_le_mul_of_nonneg_left hexp htss)
    have h5 : aRatio c s k ≤ (1 + 3 / 8) * (tRatio c s s * Real.exp (3 / 8)) :=
      h1.trans (mul_le_mul (by linarith) h4 htnn (by norm_num))
    linarith
  · have hmem : k ∈ Finset.range s := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (fun j _ => aRatio_nonneg c s j) hmem
    linarith

end ISP
