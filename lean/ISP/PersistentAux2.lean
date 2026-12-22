import ISP.PersistentAux

/-!
# Lemmas 3.1 and 3.3: the construction

For an operator built under (S) (`IsA5Construction c`), and assuming the level estimate
(`stmt_level_estimate`):
* the iterated embeddings `b ↦ b^{(k+1)}`, `K_1 → K_{k+1}`, are compatible with `J`, hence isometric;
* `level_step`: for `s + 2 ≤ m_{k+1}`, the level estimate with `p = m_{k+1} − 2 − s` and (S) with
  `k' = m_{k+1} − s` give `Q` with `‖ε_{k+2}^{−2} T_{k+2}^{m_{k+2} − s} − Q‖ ≤ η_{k+2} ‖T_{k+1}^{m_{k+1} − s}‖`,
  `‖Q‖ = ‖T_{k+1}^{m_{k+1} − s}‖`, and the inner products of `Q` on embedded vectors;
* `A_step`: for `s < m_{k+1}`, `‖A^{m_{k+1} − s} − T̂_{k+1}^{m_{k+1} − s}‖ ≤ η_{k+2} ‖T_{k+1}^{m_{k+1} − s}‖`;
* the starting vectors `ξ, ζ ∈ K_1` with `⟨T_1² ξ, ζ⟩ = ‖T_1² ξ‖ > (7/8) ‖T_1²‖`.
-/

namespace ISP

open scoped InnerProductSpace

namespace Persist

variable (c : A5Data)

/-! ### The facts of `IsA5Construction` -/

theorem fact_D (hc : IsA5Construction c) : ∀ n, 1 ≤ n → 3 ≤ c.D n := by
  obtain ⟨h, -⟩ := hc
  exact h

theorem fact_Tnil (hc : IsA5Construction c) :
    ∀ n, 1 ≤ n → c.T n ^ blockDim c.D n = 0 ∧ ∀ k < blockDim c.D n, c.T n ^ k ≠ 0 := by
  obtain ⟨-, h, -⟩ := hc
  exact h

theorem fact_P1 (hc : IsA5Construction c) :
    ∀ n, 1 ≤ n → 0 < c.ε (n + 1) ∧ c.T (n + 1) ^ blockDim c.D n = (c.ε (n + 1) : ℂ) • c.yOp n := by
  obtain ⟨-, -, h, -⟩ := hc
  exact h

theorem fact_P2a (hc : IsA5Construction c) : ∀ n, 1 ≤ n → ‖c.T (n + 1) - c.xOp n‖ ≤ c.τ (n + 1) := by
  obtain ⟨-, -, -, h, -⟩ := hc
  exact h

theorem fact_P2b (hc : IsA5Construction c) : ∀ n, 1 ≤ n → ‖c.T n‖ ≤ 1 := by
  obtain ⟨-, -, -, -, h, -⟩ := hc
  exact h

theorem fact_P4a (hc : IsA5Construction c) :
    ∀ n, 1 ≤ n → ∀ b, c.J (n + 1) (c.embedBlk n b) = c.J n b := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hc
  exact h

theorem fact_P4b (hc : IsA5Construction c) :
    ∀ n, 1 ≤ n → ∀ B : Blk c.D n →L[ℂ] Blk c.D n,
      ‖c.hat n B‖ = ‖B‖ ∧ ∀ b, c.hat n B (c.J n b) = c.J n (B b) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hc
  exact h

theorem fact_A1 (hc : IsA5Construction c) : ‖c.A‖ ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hc
  exact h

theorem fact_AT (hc : IsA5Construction c) :
    ∀ n, 1 ≤ n → ‖c.A - c.hat n (c.T n)‖ ≤ 2 * c.τ (n + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hc
  exact h

theorem fact_ηpos (hc : IsA5Construction c) : ∀ n, 2 ≤ n → 0 < c.η n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hc
  exact h

theorem fact_ηsum (hc : IsA5Construction c) : Summable (fun n => c.η (n + 2)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hc
  exact h

theorem fact_ηtsum (hc : IsA5Construction c) : ∑' n, c.η (n + 2) ≤ 1 / 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hc
  exact h

theorem fact_S (hc : IsA5Construction c) :
    ∀ n k, 2 ≤ n → 1 ≤ k → k < blockDim c.D (n - 1) →
      c.τ n * (4 * blockDim c.D (n - 1) + 6) ≤ c.η n * ‖c.T (n - 1) ^ k‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hc
  exact h

/-! ### Consequences -/

variable {c}

theorem eta_nonneg (hc : IsA5Construction c) (k : ℕ) : 0 ≤ c.η (k + 2) :=
  (fact_ηpos c hc (k + 2) (by omega)).le

theorem eta_le (hc : IsA5Construction c) (k : ℕ) : c.η (k + 2) ≤ 1 / 8 :=
  ((fact_ηsum c hc).le_tsum k (fun j _ => eta_nonneg hc j)).trans (fact_ηtsum c hc)

theorem sum_eta_le (hc : IsA5Construction c) (s : Finset ℕ) : ∑ j ∈ s, c.η (j + 2) ≤ 1 / 8 :=
  ((fact_ηsum c hc).sum_le_tsum s (fun j _ => eta_nonneg hc j)).trans (fact_ηtsum c hc)

theorem tau_nonneg (hc : IsA5Construction c) (k : ℕ) : 0 ≤ c.τ (k + 2) :=
  (norm_nonneg _).trans (fact_P2a c hc (k + 1) (by omega))

theorem eps_pos (hc : IsA5Construction c) (k : ℕ) : 0 < c.ε (k + 2) :=
  (fact_P1 c hc (k + 1) (by omega)).1

/-- (S) at level `k + 2`. -/
theorem S_at (hc : IsA5Construction c) (k j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < blockDim c.D (k + 1)) :
    c.τ (k + 2) * (4 * (blockDim c.D (k + 1) : ℝ) + 6) ≤ c.η (k + 2) * ‖c.T (k + 1) ^ j‖ :=
  fact_S c hc (k + 2) j (by omega) hj1 hj2

theorem T_pow_ne_zero (hc : IsA5Construction c) (k j : ℕ) (hj : j < blockDim c.D (k + 1)) :
    c.T (k + 1) ^ j ≠ 0 :=
  (fact_Tnil c hc (k + 1) (by omega)).2 j hj

/-! ### Iterated embeddings -/

variable (c) in
/-- The image `b^{(k+1)} ∈ K_{k+1}` of `b ∈ K_1` under the embeddings of (P4). -/
noncomputable def iter : ∀ k : ℕ, Blk c.D 1 → Blk c.D (k + 1)
  | 0 => fun b => b
  | k + 1 => fun b => c.embedBlk (k + 1) (iter k b)

theorem iter_succ (k : ℕ) (b : Blk c.D 1) : iter c (k + 1) b = c.embedBlk (k + 1) (iter c k b) :=
  rfl

theorem J_iter (hc : IsA5Construction c) (k : ℕ) (b : Blk c.D 1) :
    c.J (k + 1) (iter c k b) = c.J 1 b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, fact_P4a c hc (k + 1) (by omega), ih]

theorem norm_iter (hc : IsA5Construction c) (k : ℕ) (b : Blk c.D 1) : ‖iter c k b‖ = ‖b‖ := by
  rw [← (c.J (k + 1)).norm_map, J_iter hc, (c.J 1).norm_map]

/-! ### One level -/

/-- The level estimate with `p = m_{k+1} − 2 − s`, combined with (S). -/
theorem level_step (h : stmt_level_estimate) (hc : IsA5Construction c) (k s : ℕ)
    (hs : s + 2 ≤ mSeq c.D (k + 1)) :
    ∃ Q : Blk c.D (k + 2) →L[ℂ] Blk c.D (k + 2),
      ‖((c.ε (k + 2) : ℂ) ^ 2)⁻¹ • c.T (k + 2) ^ (mSeq c.D (k + 2) - s) - Q‖ ≤
        c.η (k + 2) * ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ ∧
      ‖Q‖ = ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ ∧
      ∀ b b' : Blk c.D (k + 1), ⟪c.embedBlk (k + 1) b', Q (c.embedBlk (k + 1) b)⟫_ℂ =
        ⟪b', (c.T (k + 1) ^ (mSeq c.D (k + 1) - s)) b⟫_ℂ := by
  have hb := mSeq_bounds (fact_D c hc) k
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := h c hc (k + 1) (by omega) (mSeq c.D (k + 1) - 2 - s)
  have e1 : mSeq c.D (k + 1) - 2 - s + 2 * blockDim c.D (k + 1) = mSeq c.D (k + 2) - s := by
    rw [mSeq_succ]
    omega
  have e2 : mSeq c.D (k + 1) - 2 - s + 2 = mSeq c.D (k + 1) - s := by omega
  rw [e1] at hQ1
  rw [e2] at hQ2 hQ3
  refine ⟨Q, hQ1.trans ?_, hQ2, hQ3⟩
  have hS' := S_at hc k (mSeq c.D (k + 1) - s) (by omega) (by omega)
  have hτ := tau_nonneg hc k
  have hp : (4 * ((mSeq c.D (k + 1) - 2 - s : ℕ) : ℝ) + 6) ≤ 4 * (blockDim c.D (k + 1) : ℝ) + 6 := by
    have : ((mSeq c.D (k + 1) - 2 - s : ℕ) : ℝ) ≤ blockDim c.D (k + 1) := by
      exact_mod_cast (show mSeq c.D (k + 1) - 2 - s ≤ blockDim c.D (k + 1) by omega)
    linarith
  calc (4 * ((mSeq c.D (k + 1) - 2 - s : ℕ) : ℝ) + 6) * c.τ (k + 2)
      ≤ (4 * (blockDim c.D (k + 1) : ℝ) + 6) * c.τ (k + 2) := mul_le_mul_of_nonneg_right hp hτ
    _ = c.τ (k + 2) * (4 * (blockDim c.D (k + 1) : ℝ) + 6) := mul_comm _ _
    _ ≤ c.η (k + 2) * ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ := hS'

/-- `‖A^{m_{k+1} − s} − T̂_{k+1}^{m_{k+1} − s}‖ ≤ η_{k+2} ‖T_{k+1}^{m_{k+1} − s}‖`. -/
theorem A_step (hc : IsA5Construction c) (k s : ℕ) (hs : s < mSeq c.D (k + 1)) :
    ‖c.A ^ (mSeq c.D (k + 1) - s) - c.hat (k + 1) (c.T (k + 1) ^ (mSeq c.D (k + 1) - s))‖ ≤
      c.η (k + 2) * ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ := by
  have hb := mSeq_bounds (fact_D c hc) k
  have hT1 : ‖c.hat (k + 1) (c.T (k + 1))‖ ≤ 1 := by
    rw [(fact_P4b c hc (k + 1) (by omega) _).1]
    exact fact_P2b c hc (k + 1) (by omega)
  have hAT : ‖c.A - c.hat (k + 1) (c.T (k + 1))‖ ≤ 2 * c.τ (k + 2) :=
    fact_AT c hc (k + 1) (by omega)
  have hτ := tau_nonneg hc k
  have h1 : ((mSeq c.D (k + 1) - s : ℕ) : ℝ) ≤ blockDim c.D (k + 1) := by
    exact_mod_cast (show mSeq c.D (k + 1) - s ≤ blockDim c.D (k + 1) by omega)
  have hd0 : (0 : ℝ) ≤ blockDim c.D (k + 1) := Nat.cast_nonneg _
  rw [map_pow]
  calc ‖c.A ^ (mSeq c.D (k + 1) - s) - c.hat (k + 1) (c.T (k + 1)) ^ (mSeq c.D (k + 1) - s)‖
      ≤ ((mSeq c.D (k + 1) - s : ℕ) : ℝ) * ‖c.A - c.hat (k + 1) (c.T (k + 1))‖ :=
        norm_pow_sub_pow_le (fact_A1 c hc) hT1 _
    _ ≤ ((mSeq c.D (k + 1) - s : ℕ) : ℝ) * (2 * c.τ (k + 2)) :=
        mul_le_mul_of_nonneg_left hAT (Nat.cast_nonneg _)
    _ ≤ c.τ (k + 2) * (4 * (blockDim c.D (k + 1) : ℝ) + 6) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hτ]
    _ ≤ c.η (k + 2) * ‖c.T (k + 1) ^ (mSeq c.D (k + 1) - s)‖ := S_at hc k _ (by omega) (by omega)

/-! ### The starting vectors -/

theorem exists_start (hc : IsA5Construction c) :
    ∃ ξ ζ : Blk c.D 1, ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧
      7 / 8 * ‖c.T 1 ^ 2‖ < RCLike.re ⟪ζ, (c.T 1 ^ 2) ξ⟫_ℂ := by
  have hd : 3 ≤ blockDim c.D 1 := three_le_blockDim_succ (fact_D c hc) 0
  have hT2 : c.T 1 ^ 2 ≠ 0 := T_pow_ne_zero hc 0 2 (by show 2 < blockDim c.D 1; omega)
  have hpos : 0 < ‖c.T 1 ^ 2‖ := norm_pos_iff.2 hT2
  obtain ⟨x, hx1, hx2⟩ :=
    (c.T 1 ^ 2).exists_lt_apply_of_lt_opNorm (show 7 / 8 * ‖c.T 1 ^ 2‖ < ‖c.T 1 ^ 2‖ by linarith)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hx2
    linarith
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hξn : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le),
      inv_mul_cancel₀ hxpos.ne']
  have hTξ : ‖(c.T 1 ^ 2) (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ = ‖x‖⁻¹ * ‖(c.T 1 ^ 2) x‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le)]
  have hbig : 7 / 8 * ‖c.T 1 ^ 2‖ < ‖(c.T 1 ^ 2) (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ := by
    rw [hTξ]
    have h1 : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hxpos).2 hx1.le
    nlinarith [norm_nonneg ((c.T 1 ^ 2) x)]
  set ξ := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hξ
  have hTξpos : 0 < ‖(c.T 1 ^ 2) ξ‖ := lt_of_le_of_lt (by positivity) hbig
  refine ⟨ξ, (‖(c.T 1 ^ 2) ξ‖⁻¹ : ℝ) • (c.T 1 ^ 2) ξ, hξn, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hTξpos.le), inv_mul_cancel₀ hTξpos.ne']
  · have e : RCLike.re ⟪(‖(c.T 1 ^ 2) ξ‖⁻¹ : ℝ) • (c.T 1 ^ 2) ξ, (c.T 1 ^ 2) ξ⟫_ℂ =
        ‖(c.T 1 ^ 2) ξ‖ := by
      rw [← algebraMap_smul ℂ (‖(c.T 1 ^ 2) ξ‖⁻¹) ((c.T 1 ^ 2) ξ), inner_smul_left,
        RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
        inner_self_eq_norm_sq, pow_two ‖(c.T 1 ^ 2) ξ‖, ← mul_assoc, inv_mul_cancel₀ hTξpos.ne',
        one_mul]
    rw [e]
    exact hbig

end Persist

end ISP
