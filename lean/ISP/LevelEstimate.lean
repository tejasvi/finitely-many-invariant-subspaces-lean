import ISP.LevelEstimateAux

/-!
# The level estimate behind Lemmas 3.1 and 3.3

At the level `n + 1 ≥ 2`, with `t = T_n`, `S = T_{n+1}`, `x = t ⊗ 1`, `y = y_{n+1}`, `Z = Z_{n+1}`,
`d = d_n`, `ε = ε_{n+1}` and `τ = τ_{n+1}`, the operator `Q = x^p Z²` satisfies:
1. `ε^{−2} S^{p+2d} = S^p y²` by (P1), and
   `‖S^p y² − x^p Z²‖ ≤ ‖S^p − x^p‖ ‖y²‖ + ‖x^p‖ ‖y² − Z²‖ ≤ 4 p τ + 6 τ`,
   by (P2), (P3), `‖x‖ ≤ ‖t‖ ≤ 1` and `‖S^p − x^p‖ ≤ p ‖S − x‖` for contractions;
2. `Q = x^{p+2} (E_+ + E_−)` acts by `t^{p+2}` in the slots `0` and `D_{n+1} − 1` and by `0` in the
   other slots, so `‖Q‖ = ‖t^{p+2}‖` and `⟨b̃', Q b̃⟩ = ⟨b', t^{p+2} b⟩` for the embedded vectors.
-/

namespace ISP

open scoped InnerProductSpace

open LevelEst in
/-- **The level estimate** behind Lemmas 3.1 and 3.3: for `Q = x^p Z²`,
`‖ε_{n+1}^{−2} T_{n+1}^{p + 2 d_n} − Q‖ ≤ (4p + 6) τ_{n+1}`, `‖Q‖ = ‖T_n^{p+2}‖`, and
`⟨b̃', Q b̃⟩ = ⟨b', T_n^{p+2} b⟩` for the embedded vectors `b̃`, `b̃'` of `b`, `b'`. -/
theorem level_estimate : stmt_level_estimate := by
  intro c hc n hn p
  have hD3 : 3 ≤ c.D (n + 1) := hc.1 (n + 1) (by omega)
  obtain ⟨hε, hP1⟩ := hc.2.2.1 n hn
  have hP2 : ‖c.T (n + 1) - c.xOp n‖ ≤ c.τ (n + 1) := hc.2.2.2.1 n hn
  have hTn : ‖c.T n‖ ≤ 1 := hc.2.2.2.2.1 n hn
  have hTn1 : ‖c.T (n + 1)‖ ≤ 1 := hc.2.2.2.2.1 (n + 1) (by omega)
  obtain ⟨hy2, hyz⟩ := hc.2.2.2.2.2.1 n hn
  have hτ : 0 ≤ c.τ (n + 1) := (norm_nonneg _).trans hP2
  have h1 : ‖(1 : Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1))‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hx1 : ‖c.xOp n‖ ≤ 1 := by
    rw [xOp_eq]
    exact norm_dg_le c n _ 1 zero_le_one fun _ => hTn
  refine ⟨c.xOp n ^ p * c.zOp n ^ 2, ?_, ?_, ?_⟩
  · -- the error bound
    have hε0 : (c.ε (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    have hstep : ((c.ε (n + 1) : ℂ) ^ 2)⁻¹ • c.T (n + 1) ^ (p + 2 * blockDim c.D n) =
        c.T (n + 1) ^ p * c.yOp n ^ 2 := by
      rw [pow_add (c.T (n + 1)) p (2 * blockDim c.D n),
        pow_mul' (c.T (n + 1)) 2 (blockDim c.D n), hP1, smul_pow, mul_smul_comm,
        inv_smul_smul₀ (pow_ne_zero 2 hε0)]
    rw [hstep]
    have hsplit : c.T (n + 1) ^ p * c.yOp n ^ 2 - c.xOp n ^ p * c.zOp n ^ 2 =
        (c.T (n + 1) ^ p - c.xOp n ^ p) * c.yOp n ^ 2 +
          c.xOp n ^ p * (c.yOp n ^ 2 - c.zOp n ^ 2) := by
      rw [sub_mul, mul_sub]
      abel
    have htel : ‖c.T (n + 1) ^ p - c.xOp n ^ p‖ ≤ p * c.τ (n + 1) :=
      (norm_pow_sub_pow_le h1 hTn1 hx1 p).trans
        (mul_le_mul_of_nonneg_left hP2 (Nat.cast_nonneg p))
    have hy4 : ‖c.yOp n ^ 2‖ ≤ 4 := by
      rw [sq]
      calc ‖c.yOp n * c.yOp n‖ ≤ ‖c.yOp n‖ * ‖c.yOp n‖ := norm_mul_le _ _
        _ ≤ 2 * 2 := mul_le_mul hy2 hy2 (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hxp : ‖c.xOp n ^ p‖ ≤ 1 := norm_pow_le_one h1 hx1 p
    rw [hsplit]
    calc ‖(c.T (n + 1) ^ p - c.xOp n ^ p) * c.yOp n ^ 2 +
          c.xOp n ^ p * (c.yOp n ^ 2 - c.zOp n ^ 2)‖
        ≤ ‖(c.T (n + 1) ^ p - c.xOp n ^ p) * c.yOp n ^ 2‖ +
            ‖c.xOp n ^ p * (c.yOp n ^ 2 - c.zOp n ^ 2)‖ := norm_add_le _ _
      _ ≤ ‖c.T (n + 1) ^ p - c.xOp n ^ p‖ * ‖c.yOp n ^ 2‖ +
            ‖c.xOp n ^ p‖ * ‖c.yOp n ^ 2 - c.zOp n ^ 2‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (p * c.τ (n + 1)) * 4 + 1 * (6 * c.τ (n + 1)) :=
          add_le_add (mul_le_mul htel hy4 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg p) hτ))
            (mul_le_mul hxp hyz (norm_nonneg _) zero_le_one)
      _ = (4 * p + 6) * c.τ (n + 1) := by ring
  · -- the norm
    rw [Q_eq c n hD3 p]
    apply le_antisymm
    · refine norm_dg_le c n _ _ (norm_nonneg _) fun i => ?_
      show ‖(if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then c.T n ^ (p + 2) else 0)‖ ≤
        ‖c.T n ^ (p + 2)‖
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
    · exact norm_dg_ge c n _ ⟨0, by omega⟩ (ite_eq_left (Or.inl rfl))
  · -- the matrix coefficients
    intro b b'
    rw [Q_eq c n hD3 p]
    exact inner_embed_dg c n hD3 _ b b'

end ISP
