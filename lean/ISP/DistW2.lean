import ISP.DistW2Aux

/-!
# Lemma 7.3 for the construction under `(S_u)`, at finite stages

For `c : A5Data` satisfying `IsA5Construction c`, `c.HasP7`, `u ∉ Set.range (c.T 1)` and
`c.SatisfiesSu u`, and for `n = k + 1 ≥ 2`, `1 ≤ t` and a test vector `ψ ∈ c.testSet u k t`:

* **Part (a).** If `t + 1 ≤ m_n`, let `R_d = (T_{n+d}^{m_{n+d}})^* ψ^{(n+d)}` and
  `r_d = ‖R_d‖ / b_d` where `b_d = ‖T_{n+d}^{m_{n+d}}‖`. Then `r_0 = 0` and
  `(1 − η'_{n+d+1}) r_{d+1} ≤ r_d + 2^{-(n+d+1)}` via `ISP.level_estimate_adj`. Multiplying by the
  Weierstrass product `P_d = ∏_{i < d} (1 − η'_{n+1+i}) ∈ [7/8, 1]` and telescoping gives
  `r_d ≤ (8 / 7) 2^{-n}`; passing from `T̂_{k'}` to `A` via `stmt_hat_star` yields
  `‖(A^{m_{k'}})^* (J_n ψ)‖ ≤ (8 / 2^n) ‖A^{m_{k'}}‖` for every `k' ≥ n`.
* **Part (b).** If `t + 2 ≤ m_n`, `1 ≤ s` and `s + 2 ≤ m_n`, let
  `a_d = ⟪ψ^{(n+d)}, T_{n+d}^{m_{n+d} − s} u^{(n+d)}⟫` and `q_d = a_d / b_d`. Then `q_0 = δ_{st}`
  and induction via `complex_ratio_step` gives `‖q_d − δ_{st}‖ ≤ (24 / 7) (2^{-n} − 2^{-(n+d)})`
  and `‖q_d‖ ≤ 2`. Passing from `T̂_{k'}` to `A` for `k' ≥ n + 5` yields
  `‖⟪J_n ψ, A^{m_{k'} − s} (J_1 u)⟫ − δ_{st} ‖A^{m_{k'}}‖‖ ≤ (4 / 2^n + e) ‖A^{m_{k'}}‖` for every
  `e > 0`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DistC5

open Persist DistC3

section PartA

/-- The adjoint image `(T_{n+d}^{m_{n+d}})^* ψ^{(n+d)}`. -/
noncomputable def adjR (c : A5Data) (n : ℕ) (ψ : Blk c.D n) (d : ℕ) : Blk c.D (n + d) :=
  ContinuousLinearMap.adjoint (c.T (n + d) ^ mSeq c.D (n + d)) (iterFrom c n d ψ)

/-- The normalized adjoint norm `‖(T_{n+d}^{m_{n+d}})^* ψ^{(n+d)}‖ / ‖T_{n+d}^{m_{n+d}}‖`. -/
noncomputable def ratioA (c : A5Data) (n : ℕ) (ψ : Blk c.D n) (d : ℕ) : ℝ :=
  ‖adjR c n ψ d‖ / ‖c.T (n + d) ^ mSeq c.D (n + d)‖

theorem partA_base {c : A5Data} {n : ℕ} {ψ : Blk c.D n}
    (horth : ∀ w, ⟪ψ, (c.T n ^ mSeq c.D n) w⟫_ℂ = 0) : ratioA c n ψ 0 = 0 := by
  have h0 : adjR c n ψ 0 = 0 := by
    refine inner_self_eq_zero (𝕜 := ℂ).mp ?_
    change ⟪adjR c n ψ 0, ContinuousLinearMap.adjoint (c.T n ^ mSeq c.D n) ψ⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, horth, map_zero]
  rw [ratioA, h0, norm_zero, zero_div]

theorem partA_step {c : A5Data} {u : Blk c.D 1} {n : ℕ} {ψ : Blk c.D n} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c u n ψ η') (d : ℕ) :
    (1 - η' (n + d + 1)) * ratioA c n ψ (d + 1) ≤
      ratioA c n ψ d + ((2 : ℝ) ^ (n + d + 1))⁻¹ := by
  have hbd : 0 < ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := b_pos hc (by omega)
  have hbd1 : 0 < ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ := b_pos hc (by omega)
  have heps : 0 < c.ε (n + d + 1) := (fact_P1 c hc (n + d) (by omega)).1
  let einv : ℝ := (c.ε (n + d + 1) ^ 2)⁻¹
  have heinv : 0 < einv := inv_pos.mpr (pow_pos heps 2)
  have hm2 : 0 + 2 ≤ mSeq c.D (n + d) := by
    have := (mSeq_bounds_of_pos (fact_D c hc) (show 1 ≤ n + d by omega)).1
    omega
  obtain ⟨Q, hQ1, hQ2, -, hQ4⟩ := level_step_adj_Su hc hn hη (show n ≤ n + d by omega) hm2
  simp only [Nat.sub_zero] at hQ1 hQ2 hQ4
  have hηj := hη (n + d + 1) (by omega)
  -- lower bound on `einv * b_{d+1}`
  have heinv_b : (1 - η' (n + d + 1)) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ ≤
      einv * ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ := by
    have hnorm : ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ =
        einv * ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg heinv.le]
    have htri : ‖Q‖ ≤ ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ +
        ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q‖ := by
      have e : Q = ((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) -
          (((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q) := by abel
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    rw [hQ2, hnorm] at htri
    linarith
  -- upper bound on `einv * ‖R_{d+1}‖`
  have heinv_R : einv * ‖adjR c n ψ (d + 1)‖ ≤
      ‖adjR c n ψ d‖ + ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have hadj_diff : ContinuousLinearMap.adjoint
        (((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q)
        (iterFrom c n (d + 1) ψ) =
        ((einv : ℝ) : ℂ) • adjR c n ψ (d + 1) - c.embedBlk (n + d) (adjR c n ψ d) := by
      rw [map_sub, map_smulₛₗ, Complex.conj_ofReal, sub_apply, smul_apply]
      congr 1
      exact hQ4 (iterFrom c n d ψ)
    have hdiff_le : ‖((einv : ℝ) : ℂ) • adjR c n ψ (d + 1) -
        c.embedBlk (n + d) (adjR c n ψ d)‖ ≤
        ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
      rw [← hadj_diff]
      calc ‖ContinuousLinearMap.adjoint
              (((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q)
              (iterFrom c n (d + 1) ψ)‖
          ≤ ‖ContinuousLinearMap.adjoint
              (((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q)‖ *
              ‖iterFrom c n (d + 1) ψ‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q‖ * ‖ψ‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map, norm_iterFrom hc (by omega)]
        _ ≤ (η' (n + d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖) * ‖ψ‖ :=
            mul_le_mul_of_nonneg_right hQ1 (norm_nonneg ψ)
        _ = (η' (n + d + 1) * ‖ψ‖) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by ring
        _ ≤ ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
            mul_le_mul_of_nonneg_right hηj.2.2.2.1 hbd.le
    have hnormR : ‖((einv : ℝ) : ℂ) • adjR c n ψ (d + 1)‖ = einv * ‖adjR c n ψ (d + 1)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg heinv.le]
    have htri : ‖((einv : ℝ) : ℂ) • adjR c n ψ (d + 1)‖ ≤
        ‖c.embedBlk (n + d) (adjR c n ψ d)‖ +
          ‖((einv : ℝ) : ℂ) • adjR c n ψ (d + 1) - c.embedBlk (n + d) (adjR c n ψ d)‖ := by
      have e : ((einv : ℝ) : ℂ) • adjR c n ψ (d + 1) =
          c.embedBlk (n + d) (adjR c n ψ d) +
            (((einv : ℝ) : ℂ) • adjR c n ψ (d + 1) - c.embedBlk (n + d) (adjR c n ψ d)) := by
        abel
      conv_lhs => rw [e]
      exact norm_add_le _ _
    rw [hnormR, norm_embedBlk hc (by omega)] at htri
    linarith
  have hmul : (1 - η' (n + d + 1)) * ratioA c n ψ (d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ ≤
      (ratioA c n ψ d + ((2 : ℝ) ^ (n + d + 1))⁻¹) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    calc (1 - η' (n + d + 1)) * ratioA c n ψ (d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖
        = ((1 - η' (n + d + 1)) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖) * ratioA c n ψ (d + 1) := by
          ring
      _ ≤ (einv * ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖) *
            (‖adjR c n ψ (d + 1)‖ / ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖) :=
          mul_le_mul_of_nonneg_right heinv_b (div_nonneg (norm_nonneg _) hbd1.le)
      _ = einv * ‖adjR c n ψ (d + 1)‖ := by
          rw [mul_assoc, mul_div_cancel₀ _ hbd1.ne']
      _ ≤ ‖adjR c n ψ d‖ + ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
          heinv_R
      _ = (ratioA c n ψ d + ((2 : ℝ) ^ (n + d + 1))⁻¹) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
          rw [ratioA, add_mul, div_mul_cancel₀ _ hbd.ne']
  exact le_of_mul_le_mul_right hmul hbd

theorem partA_ind {c : A5Data} {u : Blk c.D 1} {n : ℕ} {ψ : Blk c.D n} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c u n ψ η')
    (horth : ∀ w, ⟪ψ, (c.T n ^ mSeq c.D n) w⟫_ℂ = 0) (d : ℕ) :
    ratioA c n ψ d ≤ 8 / 7 * ((2 : ℝ) ^ n)⁻¹ := by
  have ha : ∀ i : ℕ, 0 ≤ η' (n + 1 + i) ∧ η' (n + 1 + i) ≤ 1 := fun i =>
    ⟨(hη (n + 1 + i) (by omega)).1.le,
      (goodEta_le_eighth hc hn hη (show n + 1 ≤ n + 1 + i by omega)).trans (by norm_num)⟩
  have hPge : ∀ m : ℕ, 7 / 8 ≤ ∏ i ∈ Finset.range m, (1 - η' (n + 1 + i)) := fun m => by
    have h1 := weierstrass_ge ha m
    have h2 := sum_goodEta_le_eighth hc hn hη m
    linarith
  have hPtel : ∀ m : ℕ, (∏ i ∈ Finset.range m, (1 - η' (n + 1 + i))) * ratioA c n ψ m ≤
      ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (n + 1 + i))⁻¹ := by
    intro m
    induction m with
    | zero =>
      rw [Finset.prod_range_zero, Finset.sum_range_zero, one_mul, partA_base horth]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_assoc]
      have hP0 : 0 ≤ ∏ i ∈ Finset.range m, (1 - η' (n + 1 + i)) :=
        le_trans (by norm_num) (hPge m)
      have hP1 : ∏ i ∈ Finset.range m, (1 - η' (n + 1 + i)) ≤ 1 := weierstrass_le_one ha m
      have hstep := partA_step hc hn hη m
      have hidx : n + 1 + m = n + m + 1 := by omega
      rw [hidx]
      calc (∏ i ∈ Finset.range m, (1 - η' (n + 1 + i))) *
            ((1 - η' (n + m + 1)) * ratioA c n ψ (m + 1))
          ≤ (∏ i ∈ Finset.range m, (1 - η' (n + 1 + i))) *
              (ratioA c n ψ m + ((2 : ℝ) ^ (n + m + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left hstep hP0
        _ = (∏ i ∈ Finset.range m, (1 - η' (n + 1 + i))) * ratioA c n ψ m +
              (∏ i ∈ Finset.range m, (1 - η' (n + 1 + i))) * ((2 : ℝ) ^ (n + m + 1))⁻¹ :=
            mul_add _ _ _
        _ ≤ ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (n + 1 + i))⁻¹ + 1 * ((2 : ℝ) ^ (n + m + 1))⁻¹ :=
            add_le_add ih (mul_le_mul_of_nonneg_right hP1 (by positivity))
        _ = ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (n + 1 + i))⁻¹ + ((2 : ℝ) ^ (n + m + 1))⁻¹ := by
            rw [one_mul]
  have hr0 : 0 ≤ ratioA c n ψ d := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgeom : ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (n + 1 + i))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [geom_two_sum]
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + d))⁻¹ := by positivity
    linarith
  have h78 : 7 / 8 * ratioA c n ψ d ≤ ((2 : ℝ) ^ n)⁻¹ :=
    (mul_le_mul_of_nonneg_right (hPge d) hr0).trans ((hPtel d).trans hgeom)
  linarith

theorem partA_final {c : A5Data} {u : Blk c.D 1} {n : ℕ} {ψ : Blk c.D n} {η' : ℕ → ℝ}
    (hS : stmt_hat_star) (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c u n ψ η')
    (horth : ∀ w, ⟪ψ, (c.T n ^ mSeq c.D n) w⟫_ℂ = 0) {k' : ℕ} (hk' : n ≤ k') :
    ‖ContinuousLinearMap.adjoint (c.A ^ mSeq c.D k') (c.J n ψ)‖ ≤
      8 / 2 ^ n * ‖c.A ^ mSeq c.D k'‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = n + d := ⟨k' - n, by omega⟩
  have hbd : 0 < ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := b_pos hc (by omega)
  have hAerr := A_step_Su hc hn hη (show n ≤ n + d by omega) (le_refl (mSeq c.D (n + d)))
  have hηj := hη (n + d + 1) (by omega)
  have hη8 := goodEta_le_eighth hc hn hη (show n + 1 ≤ n + d + 1 by omega)
  -- lower bound on `‖A^{m_{n+d}}‖`
  have hAlo : 7 / 8 * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ ≤ ‖c.A ^ mSeq c.D (n + d)‖ := by
    have hhat : ‖c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ =
        ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := (fact_P4b c hc (n + d) (by omega) _).1
    have htri : ‖c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ ≤
        ‖c.A ^ mSeq c.D (n + d)‖ +
          ‖c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ := by
      have e : c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) =
          c.A ^ mSeq c.D (n + d) -
            (c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) := by abel
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    rw [hhat] at htri
    nlinarith
  -- norm of `adjoint (hat (T^m)) (J n ψ)`
  have hhat_adj : ‖ContinuousLinearMap.adjoint
      (c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ)‖ = ‖adjR c n ψ d‖ := by
    rw [← J_iterFrom hc (by omega) d ψ, hS c hc (n + d) (by omega), (c.J (n + d)).norm_map]
    rfl
  -- norm of the difference
  have hdiff : ‖ContinuousLinearMap.adjoint (c.A ^ mSeq c.D (n + d)) (c.J n ψ) -
      ContinuousLinearMap.adjoint
        (c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ)‖ ≤
      ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have he : ContinuousLinearMap.adjoint (c.A ^ mSeq c.D (n + d)) (c.J n ψ) -
        ContinuousLinearMap.adjoint
          (c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ) =
        ContinuousLinearMap.adjoint
          (c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ) := by
      rw [map_sub, sub_apply]
    rw [he]
    have hpow : ((2 : ℝ) ^ (n + d + 1))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    calc ‖ContinuousLinearMap.adjoint
            (c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ)‖
        ≤ ‖ContinuousLinearMap.adjoint
            (c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)))‖ *
            ‖c.J n ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ * ‖ψ‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, (c.J n).norm_map]
      _ ≤ (η' (n + d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right hAerr (norm_nonneg ψ)
      _ = (η' (n + d + 1) * ‖ψ‖) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by ring
      _ ≤ ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.2.1 hbd.le
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
          mul_le_mul_of_nonneg_right hpow hbd.le
  -- combine
  have hRle : ‖adjR c n ψ d‖ ≤ 8 / 7 * ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have h := partA_ind hc hn hη horth d
    rw [ratioA, div_le_iff₀ hbd] at h
    exact h
  have htri : ‖ContinuousLinearMap.adjoint (c.A ^ mSeq c.D (n + d)) (c.J n ψ)‖ ≤
      ‖adjR c n ψ d‖ + ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have e : ContinuousLinearMap.adjoint (c.A ^ mSeq c.D (n + d)) (c.J n ψ) =
        ContinuousLinearMap.adjoint
          (c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ) +
        (ContinuousLinearMap.adjoint (c.A ^ mSeq c.D (n + d)) (c.J n ψ) -
          ContinuousLinearMap.adjoint
            (c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ)) := by abel
    calc ‖ContinuousLinearMap.adjoint (c.A ^ mSeq c.D (n + d)) (c.J n ψ)‖
        ≤ ‖ContinuousLinearMap.adjoint
            (c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ)‖ +
          ‖ContinuousLinearMap.adjoint (c.A ^ mSeq c.D (n + d)) (c.J n ψ) -
            ContinuousLinearMap.adjoint
              (c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n ψ)‖ := by
          conv_lhs => rw [e]
          exact norm_add_le _ _
      _ ≤ ‖adjR c n ψ d‖ + ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
          rw [hhat_adj]
          exact add_le_add le_rfl hdiff
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [div_eq_mul_inv]
  nlinarith

end PartA

section PartB

/-- The finite-stage inner product `⟪ψ^{(k+1+d)}, T_{k+1+d}^{m_{k+1+d} − s} u^{(k+1+d)}⟫`. -/
noncomputable def innerB (c : A5Data) (k s : ℕ) (u : Blk c.D 1) (ψ : Blk c.D (k + 1)) (d : ℕ) : ℂ :=
  ⟪iterFrom c (k + 1) d ψ,
    (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s)) (iterFrom c (k + 1) d (c.iterEmbed k u))⟫_ℂ

/-- The normalized finite-stage inner product `a_d / b_d`. -/
noncomputable def quotB (c : A5Data) (k s : ℕ) (u : Blk c.D 1) (ψ : Blk c.D (k + 1)) (d : ℕ) : ℂ :=
  innerB c k s u ψ d / (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ)

theorem partB_base {c : A5Data} {u : Blk c.D 1} {k t s : ℕ} {ψ : Blk c.D (k + 1)}
    (hc : IsA5Construction c) (hψ : ψ ∈ c.testSet u k t) (hs : 1 ≤ s)
    (hsm : s + 2 ≤ mSeq c.D (k + 1)) (htm : t + 2 ≤ mSeq c.D (k + 1)) :
    quotB c k s u ψ 0 = if s = t then 1 else 0 := by
  have hb0 : 0 < ‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ := b_pos hc (by omega)
  have hbC : (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  have h0 : innerB c k s u ψ 0 =
      if mSeq c.D (k + 1) - s = mSeq c.D (k + 1) - t then
        (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ)
      else 0 := hψ.2 (mSeq c.D (k + 1) - s) (by omega)
  change innerB c k s u ψ 0 / (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) = if s = t then 1 else 0
  rw [h0]
  by_cases hst : s = t
  · have he : mSeq c.D (k + 1) - s = mSeq c.D (k + 1) - t := by rw [hst]
    rw [ite_eq_left he, ite_eq_left hst, div_self hbC]
  · have hne : mSeq c.D (k + 1) - s ≠ mSeq c.D (k + 1) - t := by omega
    rw [ite_eq_right hne, ite_eq_right hst, zero_div]

theorem partB_step {c : A5Data} {u : Blk c.D 1} {k s : ℕ} {ψ : Blk c.D (k + 1)} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hk : 1 ≤ k) (hη : GoodEta c u (k + 1) ψ η')
    (hsm : s + 2 ≤ mSeq c.D (k + 1)) {d : ℕ} (hq2 : ‖quotB c k s u ψ d‖ ≤ 2) :
    ‖quotB c k s u ψ (d + 1) - quotB c k s u ψ d‖ ≤
      24 / 7 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ := by
  have hn : 2 ≤ k + 1 := by omega
  have hbd : 0 < ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := b_pos hc (by omega)
  have heps : 0 < c.ε (k + 1 + d + 1) := (fact_P1 c hc (k + 1 + d) (by omega)).1
  let einv : ℝ := (c.ε (k + 1 + d + 1) ^ 2)⁻¹
  have heinv : 0 < einv := inv_pos.mpr (pow_pos heps 2)
  have hm_ge : s + 2 ≤ mSeq c.D (k + 1 + d) :=
    hsm.trans (mSeq_le_add (fact_D c hc) (by omega) d)
  have hm2 : 0 + 2 ≤ mSeq c.D (k + 1 + d) := by omega
  have hηj := hη (k + 1 + d + 1) (by omega)
  have hη8 := goodEta_le_eighth hc hn hη (show k + 1 + 1 ≤ k + 1 + d + 1 by omega)
  -- `|einv * b_{d+1} - b_d| ≤ η' * b_d`
  obtain ⟨Q0, hQ0_1, hQ0_2, -, -⟩ :=
    level_step_adj_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega) hm2
  simp only [Nat.sub_zero] at hQ0_1 hQ0_2
  have hb_err : |einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ -
      ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖| ≤
      η' (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hnorm : ‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ =
        einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg heinv.le]
    calc |einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ -
            ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖|
        = |‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ - ‖Q0‖| := by
          rw [hnorm, hQ0_2]
      _ ≤ ‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1) - Q0‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ η' (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := hQ0_1
  -- `‖einv * a_{d+1} - a_d‖ ≤ 2^{-(k+1+d+1)} * b_d`
  obtain ⟨Qs, hQs_1, -, hQs_3, -⟩ :=
    level_step_adj_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega) hm_ge
  have ha_err : ‖((einv : ℝ) : ℂ) * innerB c k s u ψ (d + 1) - innerB c k s u ψ d‖ ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hQa : ⟪iterFrom c (k + 1) (d + 1) ψ, Qs (iterFrom c (k + 1) (d + 1) (c.iterEmbed k u))⟫_ℂ =
        innerB c k s u ψ d := by
      rw [iterFrom_succ, iterFrom_succ, hQs_3, inner_embedBlk hc (by omega)]
      rfl
    have he : ((einv : ℝ) : ℂ) * innerB c k s u ψ (d + 1) - innerB c k s u ψ d =
        ⟪iterFrom c (k + 1) (d + 1) ψ,
          (((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs)
            (iterFrom c (k + 1) (d + 1) (c.iterEmbed k u))⟫_ℂ := by
      rw [← hQa, sub_apply, smul_apply, inner_sub_right, inner_smul_right]
      rfl
    rw [he]
    calc ‖⟪iterFrom c (k + 1) (d + 1) ψ,
            (((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs)
              (iterFrom c (k + 1) (d + 1) (c.iterEmbed k u))⟫_ℂ‖
        ≤ ‖iterFrom c (k + 1) (d + 1) ψ‖ *
            ‖(((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs)
              (iterFrom c (k + 1) (d + 1) (c.iterEmbed k u))‖ := norm_inner_le_norm _ _
      _ ≤ ‖iterFrom c (k + 1) (d + 1) ψ‖ *
            (‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs‖ *
              ‖iterFrom c (k + 1) (d + 1) (c.iterEmbed k u)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖ψ‖ *
            (‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs‖ *
              ‖u‖) := by
          rw [norm_iterFrom hc (by omega), norm_iterFrom hc (by omega), norm_iterEmbed hc]
      _ ≤ ‖ψ‖ * ((η' (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQs_1 (norm_nonneg u))
            (norm_nonneg ψ)
      _ = (η' (k + 1 + d + 1) * ‖u‖ * ‖ψ‖) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by ring
      _ ≤ ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.2.2.1 hbd.le
  -- apply `complex_ratio_step`
  have hstep := (complex_ratio_step hbd hηj.1.le hη8 ha_err hb_err).2
  have hquot : (((einv : ℝ) : ℂ) * innerB c k s u ψ (d + 1)) /
      ((einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ : ℝ) : ℂ) =
      quotB c k s u ψ (d + 1) := by
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr heinv.ne')]
    rfl
  rw [hquot] at hstep
  have hq_eq : innerB c k s u ψ d / (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) =
      quotB c k s u ψ d := rfl
  rw [hq_eq] at hstep
  have hmul : ‖quotB c k s u ψ d‖ * η' (k + 1 + d + 1) ≤
      2 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ :=
    mul_le_mul hq2 hηj.2.2.1 hηj.1.le (by norm_num)
  linarith

theorem partB_ind {c : A5Data} {u : Blk c.D 1} {k t s : ℕ} {ψ : Blk c.D (k + 1)} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hk : 1 ≤ k) (hη : GoodEta c u (k + 1) ψ η')
    (hψ : ψ ∈ c.testSet u k t) (hs : 1 ≤ s) (hsm : s + 2 ≤ mSeq c.D (k + 1))
    (htm : t + 2 ≤ mSeq c.D (k + 1)) (d : ℕ) :
    ‖quotB c k s u ψ d - (if s = t then 1 else 0)‖ ≤
      24 / 7 * (((2 : ℝ) ^ (k + 1))⁻¹ - ((2 : ℝ) ^ (k + 1 + d))⁻¹) ∧
    ‖quotB c k s u ψ d‖ ≤ 2 := by
  have hδ1 : ‖(if s = t then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have h2le : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith
  induction d with
  | zero =>
    rw [partB_base hc hψ hs hsm htm, sub_self, norm_zero, Nat.add_zero, sub_self, mul_zero]
    exact ⟨le_rfl, hδ1.trans (by norm_num)⟩
  | succ d ih =>
    have hstep := partB_step hc hk hη hsm ih.2
    have hpow : ((2 : ℝ) ^ (k + 1 + d))⁻¹ - ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ =
        ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ := by
      have e : (2 : ℝ) ^ (k + 1 + d + 1) = 2 * (2 : ℝ) ^ (k + 1 + d) := pow_succ' 2 _
      rw [e, mul_inv]
      ring
    have hdist : ‖quotB c k s u ψ (d + 1) - (if s = t then 1 else 0)‖ ≤
        24 / 7 * (((2 : ℝ) ^ (k + 1))⁻¹ - ((2 : ℝ) ^ (k + 1 + (d + 1)))⁻¹) := by
      have htri : ‖quotB c k s u ψ (d + 1) - (if s = t then 1 else 0)‖ ≤
          ‖quotB c k s u ψ (d + 1) - quotB c k s u ψ d‖ +
            ‖quotB c k s u ψ d - (if s = t then 1 else 0)‖ := by
        have e : quotB c k s u ψ (d + 1) - (if s = t then (1 : ℂ) else 0) =
            (quotB c k s u ψ (d + 1) - quotB c k s u ψ d) +
              (quotB c k s u ψ d - (if s = t then 1 else 0)) := by abel
        conv_lhs => rw [e]
        exact norm_add_le _ _
      have hidx : k + 1 + (d + 1) = k + 1 + d + 1 := by omega
      rw [hidx]
      linarith [ih.1]
    refine ⟨hdist, ?_⟩
    have htri2 : ‖quotB c k s u ψ (d + 1)‖ ≤
        ‖(if s = t then (1 : ℂ) else 0)‖ +
          ‖quotB c k s u ψ (d + 1) - (if s = t then 1 else 0)‖ := by
      have e : quotB c k s u ψ (d + 1) = (if s = t then (1 : ℂ) else 0) +
          (quotB c k s u ψ (d + 1) - (if s = t then 1 else 0)) := by abel
      conv_lhs => rw [e]
      exact norm_add_le _ _
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1 + (d + 1)))⁻¹ := by positivity
    linarith

theorem partB_final {c : A5Data} {u : Blk c.D 1} {k t s : ℕ} {ψ : Blk c.D (k + 1)} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hk : 1 ≤ k) (hη : GoodEta c u (k + 1) ψ η')
    (hψ : ψ ∈ c.testSet u k t) (hs : 1 ≤ s) (hsm : s + 2 ≤ mSeq c.D (k + 1))
    (htm : t + 2 ≤ mSeq c.D (k + 1)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ k' in Filter.atTop,
      ‖⟪c.J (k + 1) ψ, (c.A ^ (mSeq c.D k' - s)) (c.J 1 u)⟫_ℂ -
          (if s = t then (‖c.A ^ mSeq c.D k'‖ : ℂ) else 0)‖ ≤
        (4 / 2 ^ (k + 1) + e) * ‖c.A ^ mSeq c.D k'‖ := by
  refine Filter.eventually_atTop.mpr ⟨k + 1 + 5, fun k' hk' => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + 1 + d := ⟨k' - (k + 1), by omega⟩
  have hd5 : 5 ≤ d := by omega
  have hn : 2 ≤ k + 1 := by omega
  have hbd : 0 < ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := b_pos hc (by omega)
  have hηj := hη (k + 1 + d + 1) (by omega)
  have hpow64 : ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ / 64 := by
    have h1 : (2 : ℝ) ^ (k + 1) * 64 ≤ (2 : ℝ) ^ (k + 1 + d + 1) := by
      calc (2 : ℝ) ^ (k + 1) * 64 = (2 : ℝ) ^ (k + 1 + 6) := by
            rw [pow_add 2 (k + 1) 6]
            norm_num
        _ ≤ (2 : ℝ) ^ (k + 1 + d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * 64) h1
    rw [mul_inv] at h2
    rw [div_eq_mul_inv]
    exact h2
  have hpow164 : ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ ≤ 1 / 64 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2 : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
      rw [← inv_one]
      exact inv_anti₀ zero_lt_one h1
    linarith
  -- `‖A^{m} - hat (T^m)‖` and `‖A^{m-s} - hat (T^{m-s})‖`
  have hAerr0 := A_step_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega)
    (le_refl (mSeq c.D (k + 1 + d)))
  have hAerrs := A_step_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega)
    (Nat.sub_le (mSeq c.D (k + 1 + d)) s)
  have hA_b : |‖c.A ^ mSeq c.D (k + 1 + d)‖ - ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖| ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hhat : ‖c.hat (k + 1 + d) (c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d))‖ =
        ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := (fact_P4b c hc (k + 1 + d) (by omega) _).1
    calc |‖c.A ^ mSeq c.D (k + 1 + d)‖ - ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖|
        = |‖c.A ^ mSeq c.D (k + 1 + d)‖ -
            ‖c.hat (k + 1 + d) (c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d))‖| := by rw [hhat]
      _ ≤ ‖c.A ^ mSeq c.D (k + 1 + d) -
            c.hat (k + 1 + d) (c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d))‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ η' (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := hAerr0
      _ ≤ ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.1 hbd.le
  have hAlo : 63 / 64 * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ ≤
      ‖c.A ^ mSeq c.D (k + 1 + d)‖ := by
    have := (abs_le.mp hA_b).1
    nlinarith
  -- inner product with `hat` equals `innerB`
  have hhat_in : ⟪c.J (k + 1) ψ,
      c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s)) (c.J 1 u)⟫_ℂ =
      innerB c k s u ψ d := by
    rw [← J_iterFrom hc (by omega) d ψ, ← J_iterEmbed hc k u,
      ← J_iterFrom hc (by omega) d (c.iterEmbed k u),
      (fact_P4b c hc (k + 1 + d) (by omega) _).2, (c.J (k + 1 + d)).inner_map_map]
    rfl
  -- bound on the three pieces of the numerator
  let δ : ℂ := if s = t then 1 else 0
  have hδ1 : ‖δ‖ ≤ 1 := by
    change ‖(if s = t then (1 : ℂ) else 0)‖ ≤ 1
    split_ifs <;> simp
  have hpiece1 : ‖⟪c.J (k + 1) ψ,
      (c.A ^ (mSeq c.D (k + 1 + d) - s) -
        c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))) (c.J 1 u)⟫_ℂ‖ ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    calc ‖⟪c.J (k + 1) ψ,
            (c.A ^ (mSeq c.D (k + 1 + d) - s) -
              c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))) (c.J 1 u)⟫_ℂ‖
        ≤ ‖c.J (k + 1) ψ‖ *
            ‖(c.A ^ (mSeq c.D (k + 1 + d) - s) -
              c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))) (c.J 1 u)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖c.J (k + 1) ψ‖ *
            (‖c.A ^ (mSeq c.D (k + 1 + d) - s) -
              c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))‖ * ‖c.J 1 u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖ψ‖ * (‖c.A ^ (mSeq c.D (k + 1 + d) - s) -
            c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))‖ * ‖u‖) := by
          rw [(c.J (k + 1)).norm_map, (c.J 1).norm_map]
      _ ≤ ‖ψ‖ * ((η' (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAerrs (norm_nonneg u))
            (norm_nonneg ψ)
      _ = (η' (k + 1 + d + 1) * ‖u‖ * ‖ψ‖) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by ring
      _ ≤ ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.2.2.1 hbd.le
  have hpiece2 : ‖innerB c k s u ψ d - δ * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ)‖ ≤
      24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hq := (partB_ind hc hk hη hψ hs hsm htm d).1
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1 + d))⁻¹ := by positivity
    have hq' : ‖quotB c k s u ψ d - δ‖ ≤ 24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ := by linarith
    have hbC : (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hbd.ne'
    have heq : innerB c k s u ψ d - δ * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) =
        (quotB c k s u ψ d - δ) * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) := by
      rw [quotB, sub_mul, div_mul_cancel₀ _ hbC]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hbd.le]
    exact mul_le_mul_of_nonneg_right hq' hbd.le
  have hpiece3 : ‖δ * ((‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ -
      ‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc ‖δ‖ * |‖c.A ^ mSeq c.D (k + 1 + d)‖ - ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖|
        ≤ 1 * (((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) :=
          mul_le_mul hδ1 hA_b (abs_nonneg _) zero_le_one
      _ = ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := one_mul _
  -- assemble
  have hsplit : ⟪c.J (k + 1) ψ, (c.A ^ (mSeq c.D (k + 1 + d) - s)) (c.J 1 u)⟫_ℂ -
      (if s = t then (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) else 0) =
      ⟪c.J (k + 1) ψ,
        (c.A ^ (mSeq c.D (k + 1 + d) - s) -
          c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))) (c.J 1 u)⟫_ℂ +
      (innerB c k s u ψ d - δ * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ)) +
      δ * ((‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ -
        ‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℝ) : ℂ) := by
    have hite : (if s = t then (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) else 0) =
        δ * (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) := by
      change _ = (if s = t then (1 : ℂ) else 0) * _
      split_ifs <;> simp
    rw [hite, ← hhat_in, sub_apply, inner_sub_right]
    push_cast
    ring
  have htot : ‖⟪c.J (k + 1) ψ, (c.A ^ (mSeq c.D (k + 1 + d) - s)) (c.J 1 u)⟫_ℂ -
      (if s = t then (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) else 0)‖ ≤
      (24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ + 2 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹) *
        ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    rw [hsplit]
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ +
            24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) +
            ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          add_le_add (add_le_add hpiece1 hpiece2) hpiece3
      _ = (24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ + 2 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹) *
            ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by ring
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
  have hA0 : 0 ≤ ‖c.A ^ mSeq c.D (k + 1 + d)‖ := norm_nonneg _
  rw [div_eq_mul_inv]
  nlinarith

end PartB

end DistC5

open DistC5 in
/-- **Lemma 7.3** (a), (b) for the construction under `(S_u)`, at finite stages. -/
theorem w2_construction_of (hTV : stmt_testvectors) (hS : stmt_hat_star) :
    stmt_W2_construction := by
  intro c u hc hP7 hu hSu k t ψ hk ht hψ
  refine ⟨fun htm k' hk' => ?_, fun htm s hs hsm e he => ?_⟩
  · obtain ⟨η', hη⟩ := exists_goodEta hTV hc hP7 hu hSu hk ht htm hψ
    exact partA_final hS hc (by omega) hη hψ.1 hk'
  · obtain ⟨η', hη⟩ := exists_goodEta hTV hc hP7 hu hSu hk ht (by omega) hψ
    exact partB_final hc hk hη hψ hs hsm htm he

end ISP
