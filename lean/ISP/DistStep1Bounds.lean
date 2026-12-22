import ISP.DistStep1Aux

/-!
# Theorem 8.4, Step 1: row-`i` expansion and coordinate norm bounds

In the setting of Step 1 of Theorem 8.4:
* the row-`i` expansion `(C^m z)_i = A_i^m z_i + ∑_{1 ≤ s ≤ m} γ_s(z) A_i^{m−s} u_i` (via
  `blockToEll2`);
* the global bound `‖γ_s(z)‖ ≤ c_z s^N ζ^{(i)}_s` (`s ≥ 1`) and summability of
  `‖γ_s(z)‖ C^{(i)}_{s + k}` (`k ≤ N`);
* uniform norm bounds along `m = d.m i n` (for large `n`) on the `i`-th coordinate, on the final
  segment `F` (which tends to `0`), and on the one-dimensional blocks below `i` (by induction on
  the number of one-dimensional blocks of strictly larger rank);
* hence the normalized orbit vectors `‖A_i^{m_n}‖^{−1} C^{m_n} z` are uniformly norm-bounded for
  large `n`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology DistG2

namespace DistG6

variable {P : Type} [PartialOrder P] [Fintype P]

/-! ### Row-`i` expansion and `γ` bounds -/

theorem blockToEll2_compOp_i {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hiS : i ∉ S) (hip : d.rk i < d.rk p) (hi : d.κ i = true) (x : DistSp d.κ) :
    blockToEll2 hi (compOp d p S x i) =
      ((d.β i : ℂ) • d.B i) (blockToEll2 hi (x i)) +
        rowFunc d p S i (piProjOn (blk d.κ) (finSeg d p S i : Set P) x) • d.u i := by
  classical
  have hiU : i ∈ activeSet d p S := i_mem_activeSet hiS hip
  change blockToEll2 hi (piProjOn (blk d.κ) (activeSet d p S)
    (d.op (piProjOn (blk d.κ) (activeSet d p S) x)) i) = _
  rw [piProjOn_apply_mem (blk d.κ) hiU, op_apply, map_add, blockToEll2_diagOp,
    piProjOn_apply_mem (blk d.κ) hiU]
  congr 1
  rw [map_sum]
  have hsum :
      (∑ q : P, blockToEll2 hi
        (if i ⋖ q then coupOp (d.κ i) (d.κ q) (d.u i) (d.v i q)
          (piProjOn (blk d.κ) (activeSet d p S) x q) else 0)) =
      ∑ q ∈ finSeg d p S i,
        (if i ⋖ q then coupFunc (d.κ q) (d.v i q)
          (piProjOn (blk d.κ) (finSeg d p S i : Set P) x q) else 0) • d.u i := by
    rw [← Finset.sum_subset (Finset.subset_univ (finSeg d p S i))]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqF : q ∈ (finSeg d p S i : Set P) := Finset.mem_coe.2 hq
      have hqU : q ∈ activeSet d p S := finSeg_subset_activeSet d p S i hqF
      split_ifs
      · rw [blockToEll2_coupOp, piProjOn_apply_mem (blk d.κ) hqU,
          piProjOn_apply_mem (blk d.κ) hqF]
      · rw [map_zero, zero_smul]
    · intro q _ hq
      split_ifs with hiq
      · have hqU : q ∉ activeSet d p S := fun hU =>
          hq (mem_finSeg.2 ⟨hU.1, good_rk_lt d hd i q hiq.lt, hU.2⟩)
        rw [piProjOn_apply_notMem (blk d.κ) hqU, map_zero, map_zero]
      · exact map_zero _
  rw [hsum, ← Finset.sum_smul]
  congr 1
  unfold rowFunc
  rw [sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem blockToEll2_compOp_pow_i {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hiS : i ∉ S) (hip : d.rk i < d.rk p) (hi : d.κ i = true) (z : DistSp d.κ) (m : ℕ) :
    blockToEll2 hi ((compOp d p S ^ m) z i) =
      (((d.β i : ℂ) • d.B i) ^ m) (blockToEll2 hi (z i)) +
        ∑ s ∈ Finset.Icc 1 m, gammaSeq d p S i z s •
          (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, blockToEll2_compOp_i hd p S hiS hip hi, ih,
      piProjOn_finSeg_compOp_pow hd p S i z m, map_add, map_sum, ← mul_apply_eq_comp,
      ← pow_succ']
    have hlast : rowFunc d p S i ((finOp d p S i ^ m)
        (piProjOn (blk d.κ) (finSeg d p S i : Set P) z)) • d.u i =
        gammaSeq d p S i z (m + 1) • (((d.β i : ℂ) • d.B i) ^ (m + 1 - (m + 1))) (d.u i) := by
      simp [gammaSeq]
    rw [hlast, add_assoc, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    congr 2
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsm : s ≤ m := (Finset.mem_Icc.1 hs).2
    rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', Nat.succ_sub hsm]

theorem exists_gamma_bound {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hip : d.rk i < d.rk p) (hi : d.κ i = true) (z : DistSp d.κ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s, 1 ≤ s →
      ‖gammaSeq d p S i z s‖ ≤ c * (s : ℝ) ^ Fintype.card P * d.ζ i s := by
  set N := Fintype.card P
  have hζ := good_zeta d hd i hi
  obtain ⟨K, hK0, hK⟩ := exists_finOp_zeta_bound hd p S hip hi
  set B0 : ℝ := ‖rowFunc d p S i‖ * K * ‖z‖
  have hB0 : 0 ≤ B0 := by positivity
  set tail : ℝ := ∑ s ∈ Finset.Ico 1 (2 * N ^ 2),
    ‖gammaSeq d p S i z s‖ / ((s : ℝ) ^ N * d.ζ i s)
  set c : ℝ := max B0 tail
  refine ⟨c, hB0.trans (le_max_left _ _), fun s hs => ?_⟩
  by_cases hbig : 2 * N ^ 2 ≤ s
  · have h1 := (hK s hbig).1
    have hγ : ‖gammaSeq d p S i z s‖ ≤
        ‖rowFunc d p S i‖ * (‖finOp d p S i ^ (s - 1)‖ * ‖z‖) := by
      have hs0 : s ≠ 0 := by omega
      simp only [gammaSeq, hs0, ↓reduceIte]
      calc ‖rowFunc d p S i ((finOp d p S i ^ (s - 1))
            (piProjOn (blk d.κ) (finSeg d p S i : Set P) z))‖
          ≤ ‖rowFunc d p S i‖ * ‖(finOp d p S i ^ (s - 1))
              (piProjOn (blk d.κ) (finSeg d p S i : Set P) z)‖ := (rowFunc d p S i).le_opNorm _
        _ ≤ ‖rowFunc d p S i‖ * (‖finOp d p S i ^ (s - 1)‖ *
              ‖piProjOn (blk d.κ) (finSeg d p S i : Set P) z‖) :=
            mul_le_mul_of_nonneg_left ((finOp d p S i ^ (s - 1)).le_opNorm _)
              (norm_nonneg (rowFunc d p S i))
        _ ≤ ‖rowFunc d p S i‖ * (‖finOp d p S i ^ (s - 1)‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_piProjOn_apply_le (blk d.κ) _ z)
                (norm_nonneg (finOp d p S i ^ (s - 1))))
              (norm_nonneg (rowFunc d p S i))
    have h2 : ‖rowFunc d p S i‖ * (‖finOp d p S i ^ (s - 1)‖ * ‖z‖) ≤
        B0 * (s : ℝ) ^ N * d.ζ i s := by
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg z)) (norm_nonneg (rowFunc d p S i))
      linarith
    have h3 : B0 * (s : ℝ) ^ N * d.ζ i s ≤ c * (s : ℝ) ^ N * d.ζ i s := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hζ.2.1 s).le
    exact (hγ.trans h2).trans h3
  · have hmem : s ∈ Finset.Ico 1 (2 * N ^ 2) := Finset.mem_Ico.2 ⟨hs, by omega⟩
    have hden : 0 < (s : ℝ) ^ N * d.ζ i s :=
      mul_pos (pow_pos (by exact_mod_cast (show 0 < s by omega)) N) (hζ.2.1 s)
    have hle : ‖gammaSeq d p S i z s‖ / ((s : ℝ) ^ N * d.ζ i s) ≤ tail :=
      Finset.single_le_sum (fun j _ => div_nonneg (norm_nonneg _)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg j) N) (hζ.2.1 j).le)) hmem
    have hle' : ‖gammaSeq d p S i z s‖ / ((s : ℝ) ^ N * d.ζ i s) ≤ c :=
      hle.trans (le_max_right _ _)
    have hmul := (div_le_iff₀ hden).1 hle'
    linarith

/-! ### `ratioConst` and summability of `‖γ_s‖ C^{(i)}_{s + k}` -/

theorem ratioConst_nonneg {d : DistData P} (hd : d.Good) {i : P} (hi : d.κ i = true) (r : ℕ) :
    0 ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r := by
  have hinf := good_inf d hd i hi
  have htv := hinf.2.2.2.2.1
  have hβ := hinf.2.2.2.2.2.1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_atTop.1 htv.1 r)
  have hle := norm_pow_sub_div_le_ratioConst hβ (htv.2.2.1 r) (hn n le_rfl)
  exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans hle

theorem zeta_mul_ratioConst_le {d : DistData P} (hd : d.Good) {i : P} (hi : d.κ i = true)
    (s r : ℕ) (hr : r ≤ s + Fintype.card P) :
    d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r ≤ (2 ^ s : ℝ)⁻¹ := by
  have h1 := ((good_zeta d hd i hi).2.2 s).2 r hr 0 (Or.inl rfl)
  rw [add_zero, mul_one] at h1
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact h1

theorem gamma_mul_ratioConst_le {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hi : d.κ i = true) (z : DistSp d.κ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ s, 1 ≤ s → ‖gammaSeq d p S i z s‖ ≤ c * (s : ℝ) ^ Fintype.card P * d.ζ i s)
    {k : ℕ} (hk : k ≤ Fintype.card P) (s : ℕ) :
    ‖gammaSeq d p S i z s‖ * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + k) ≤
      c * ((s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹) := by
  by_cases hs : s = 0
  · subst hs
    simp only [gammaSeq, ↓reduceIte, norm_zero, zero_mul]
    positivity
  · have hs1 : 1 ≤ s := by omega
    have hC0 : 0 ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + k) :=
      ratioConst_nonneg hd hi (s + k)
    have hzr := zeta_mul_ratioConst_le hd hi s (s + k) (by omega)
    calc ‖gammaSeq d p S i z s‖ * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + k)
        ≤ c * (s : ℝ) ^ Fintype.card P * d.ζ i s *
            ratioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + k) :=
          mul_le_mul_of_nonneg_right (hc s hs1) hC0
      _ = c * (s : ℝ) ^ Fintype.card P *
            (d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + k)) := by ring
      _ ≤ c * (s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hzr (by positivity)
      _ = c * ((s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹) := by ring

theorem summable_gamma_mul_ratioConst {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hi : d.κ i = true) (z : DistSp d.κ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ s, 1 ≤ s → ‖gammaSeq d p S i z s‖ ≤ c * (s : ℝ) ^ Fintype.card P * d.ζ i s)
    {k : ℕ} (hk : k ≤ Fintype.card P) :
    Summable fun s : ℕ =>
      ‖gammaSeq d p S i z s‖ * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + k) :=
  Summable.of_nonneg_of_le
    (fun s => mul_nonneg (norm_nonneg _) (ratioConst_nonneg hd hi (s + k)))
    (gamma_mul_ratioConst_le hd p S hi z hc0 hc hk)
    ((summable_pow_mul_inv_two_pow (Fintype.card P)).mul_left c)

/-! ### Coordinate norm bounds along `m = d.m i n` -/

theorem coord_i_div_bound {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hiS : i ∉ S) (hip : d.rk i < d.rk p) (hi : d.κ i = true) (z : DistSp d.κ)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ s, 1 ≤ s → ‖gammaSeq d p S i z s‖ ≤ c * (s : ℝ) ^ Fintype.card P * d.ζ i s)
    {r n : ℕ} (hr : r ≤ Fintype.card P) (hrm : r ≤ d.m i n) :
    ‖(compOp d p S ^ (d.m i n - r)) z i‖ / ‖((d.β i : ℂ) • d.B i) ^ d.m i n‖ ≤
      ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * ‖z i‖ +
        ‖d.u i‖ * (c * ∑' s : ℕ, (s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹) := by
  set A := (d.β i : ℂ) • d.B i
  set m := d.m i n
  have hinf := good_inf d hd i hi
  have htv := hinf.2.2.2.2.1
  have hβ := hinf.2.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  have hApos : 0 < ‖A ^ m‖ := norm_smul_pow_pos hβ (hBpos n).1
  have hnorm : ‖(compOp d p S ^ (m - r)) z i‖ ≤
      ‖A ^ (m - r)‖ * ‖z i‖ +
        ∑ s ∈ Finset.Icc 1 (m - r), ‖gammaSeq d p S i z s‖ * ‖A ^ (m - r - s)‖ * ‖d.u i‖ := by
    rw [← (blockToEll2 hi).norm_map, blockToEll2_compOp_pow_i hd p S hiS hip hi]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← (blockToEll2 hi).norm_map (z i)]
      exact (A ^ (m - r)).le_opNorm _
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((A ^ (m - r - s)).le_opNorm _) (norm_nonneg _)
  have hdiv : ‖(compOp d p S ^ (m - r)) z i‖ / ‖A ^ m‖ ≤
      (‖A ^ (m - r)‖ / ‖A ^ m‖) * ‖z i‖ +
        ‖d.u i‖ * ∑ s ∈ Finset.Icc 1 (m - r),
          ‖gammaSeq d p S i z s‖ * (‖A ^ (m - (s + r))‖ / ‖A ^ m‖) := by
    have h1 := div_le_div_of_nonneg_right hnorm hApos.le
    rw [add_div, mul_div_right_comm, Finset.sum_div] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Nat.sub_sub, add_comm r s]
    have : ‖gammaSeq d p S i z s‖ * ‖A ^ (m - (s + r))‖ * ‖d.u i‖ / ‖A ^ m‖ =
        ‖d.u i‖ * (‖gammaSeq d p S i z s‖ * (‖A ^ (m - (s + r))‖ / ‖A ^ m‖)) := by ring
    exact this.le
  refine hdiv.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (norm_pow_sub_div_le_ratioConst hβ (htv.2.2.1 r) hrm) (norm_nonneg _)
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hsum1 : ∑ s ∈ Finset.Icc 1 (m - r),
        ‖gammaSeq d p S i z s‖ * (‖A ^ (m - (s + r))‖ / ‖A ^ m‖) ≤
        ∑ s ∈ Finset.Icc 1 (m - r),
          c * ((s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsr : s + r ≤ m := by
        have := (Finset.mem_Icc.1 hs).2
        omega
      have hle := norm_pow_sub_div_le_ratioConst hβ (htv.2.2.1 (s + r)) hsr
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans
        (gamma_mul_ratioConst_le hd p S hi z hc0 hc hr s)
    refine hsum1.trans ?_
    have hsumm : Summable fun s : ℕ => c * ((s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹) :=
      (summable_pow_mul_inv_two_pow (Fintype.card P)).mul_left c
    rw [← tsum_mul_left]
    exact hsumm.sum_le_tsum (Finset.Icc 1 (m - r)) fun s _ => by positivity

theorem finOp_div_bound {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hi : d.κ i = true) (z : DistSp d.κ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, 2 * Fintype.card P ^ 2 ≤ t →
      ‖finOp d p S i ^ t‖ ≤ K * ((t : ℝ) + 1) ^ Fintype.card P * d.ζ i t)
    {r n : ℕ} (hrm : 2 * Fintype.card P ^ 2 + r ≤ d.m i n) :
    ‖(finOp d p S i ^ (d.m i n - r)) (piProjOn (blk d.κ) (finSeg d p S i : Set P) z)‖ /
        ‖((d.β i : ℂ) • d.B i) ^ d.m i n‖ ≤
      K * ‖z‖ * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r *
        (((d.m i n - r : ℕ) : ℝ) + 1) ^ Fintype.card P * (2 ^ (d.m i n - r) : ℝ)⁻¹ := by
  set A := (d.β i : ℂ) • d.B i
  set m := d.m i n
  set t := m - r
  have hinf := good_inf d hd i hi
  have htv := hinf.2.2.2.2.1
  have hβ := hinf.2.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  have hApos : 0 < ‖A ^ m‖ := norm_smul_pow_pos hβ (hBpos n).1
  have hbig : 2 * Fintype.card P ^ 2 ≤ t := by omega
  have hrm' : r ≤ m := by omega
  have hζ := ((good_zeta d hd i hi).2.2 t).1
  have hζle : d.ζ i t ≤ (2 ^ t : ℝ)⁻¹ * ‖A ^ t‖ := by
    have h2 : (0 : ℝ) < 2 ^ t := pow_pos (by norm_num) t
    rw [inv_mul_eq_div, le_div_iff₀ h2]
    exact hζ
  have h1 : ‖(finOp d p S i ^ t) (piProjOn (blk d.κ) (finSeg d p S i : Set P) z)‖ ≤
      K * ((t : ℝ) + 1) ^ Fintype.card P * ((2 ^ t : ℝ)⁻¹ * ‖A ^ t‖) * ‖z‖ := by
    calc ‖(finOp d p S i ^ t) (piProjOn (blk d.κ) (finSeg d p S i : Set P) z)‖
        ≤ ‖finOp d p S i ^ t‖ * ‖piProjOn (blk d.κ) (finSeg d p S i : Set P) z‖ :=
          (finOp d p S i ^ t).le_opNorm _
      _ ≤ (K * ((t : ℝ) + 1) ^ Fintype.card P * d.ζ i t) * ‖z‖ :=
          mul_le_mul (hK t hbig) (norm_piProjOn_apply_le (blk d.κ) _ z) (norm_nonneg _)
            (by have := (good_zeta d hd i hi).2.1 t; positivity)
      _ ≤ K * ((t : ℝ) + 1) ^ Fintype.card P * ((2 ^ t : ℝ)⁻¹ * ‖A ^ t‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hζle (by positivity)) (norm_nonneg _)
  have h2 := div_le_div_of_nonneg_right h1 hApos.le
  have hC : ‖A ^ t‖ / ‖A ^ m‖ ≤ ratioConst A (d.m i) r :=
    norm_pow_sub_div_le_ratioConst hβ (htv.2.2.1 r) hrm'
  have hre : K * ((t : ℝ) + 1) ^ Fintype.card P * ((2 ^ t : ℝ)⁻¹ * ‖A ^ t‖) * ‖z‖ / ‖A ^ m‖ =
      K * ‖z‖ * (‖A ^ t‖ / ‖A ^ m‖) * ((t : ℝ) + 1) ^ Fintype.card P * (2 ^ t : ℝ)⁻¹ := by ring
  rw [hre] at h2
  refine h2.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hC (mul_nonneg hK0 (norm_nonneg z))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmul (by positivity)) (by positivity)

/-! ### One-dimensional blocks below `i` -/

/-- One-dimensional active blocks strictly below `i` in rank. -/
def isLowOne (d : DistData P) (p : P) (S : Set P) (i k : P) : Prop :=
  k ∈ activeSet d p S ∧ d.rk k < d.rk i ∧ d.κ k = false

/-- Number of one-dimensional active blocks below `i` with rank strictly larger than `rk k`. -/
noncomputable def lowDepth (d : DistData P) (p : P) (S : Set P) (i k : P) : ℕ := by
  classical exact (Finset.univ.filter fun j => isLowOne d p S i j ∧ d.rk k < d.rk j).card

/-- `‖(C^t z)_i‖ + ‖C_F^t P_F z‖`. -/
noncomputable def baseNorm (d : DistData P) (p : P) (S : Set P) (i : P) (z : DistSp d.κ)
    (t : ℕ) : ℝ :=
  ‖(compOp d p S ^ t) z i‖ +
    ‖(finOp d p S i ^ t) (piProjOn (blk d.κ) (finSeg d p S i : Set P) z)‖

theorem baseNorm_nonneg (d : DistData P) (p : P) (S : Set P) (i : P) (z : DistSp d.κ) (t : ℕ) :
    0 ≤ baseNorm d p S i z t :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

omit [PartialOrder P] in
theorem lowDepth_lt_card (d : DistData P) (p : P) (S : Set P) (i k : P) :
    lowDepth d p S i k < Fintype.card P := by
  classical
  unfold lowDepth
  have hnot : k ∉ Finset.univ.filter fun j => isLowOne d p S i j ∧ d.rk k < d.rk j := by
    simp
  have hss : Finset.univ.filter (fun j => isLowOne d p S i j ∧ d.rk k < d.rk j) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hnot (h.symm ▸ Finset.mem_univ k)⟩
  simpa only [Finset.card_univ] using Finset.card_lt_card hss

omit [PartialOrder P] in
theorem lowDepth_lt_of_rk_lt {d : DistData P} {p : P} {S : Set P} {i k j : P}
    (hj : isLowOne d p S i j) (hkj : d.rk k < d.rk j) :
    lowDepth d p S i j < lowDepth d p S i k := by
  classical
  unfold lowDepth
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, hkj.trans hr.2⟩
  · intro heq
    have hmem : j ∈ Finset.univ.filter fun r => isLowOne d p S i r ∧ d.rk k < d.rk r := by
      simp [hj, hkj]
    rw [← heq] at hmem
    simp at hmem

/-- Uniform upper bound on the norms of all coupling operators. -/
noncomputable def maxCoupNorm (d : DistData P) : ℝ :=
  max 1 (∑ a : P, ∑ b : P, ‖coupOp (d.κ a) (d.κ b) (d.u a) (d.v a b)‖)

omit [PartialOrder P] in
theorem one_le_maxCoupNorm (d : DistData P) : 1 ≤ maxCoupNorm d := le_max_left _ _

omit [PartialOrder P] in
theorem norm_coupOp_le_maxCoupNorm (d : DistData P) (a b : P) :
    ‖coupOp (d.κ a) (d.κ b) (d.u a) (d.v a b)‖ ≤ maxCoupNorm d := by
  have h1 : ‖coupOp (d.κ a) (d.κ b) (d.u a) (d.v a b)‖ ≤
      ∑ b' : P, ‖coupOp (d.κ a) (d.κ b') (d.u a) (d.v a b')‖ :=
    Finset.single_le_sum (f := fun b' => ‖coupOp (d.κ a) (d.κ b') (d.u a) (d.v a b')‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have h2 : (∑ b' : P, ‖coupOp (d.κ a) (d.κ b') (d.u a) (d.v a b')‖) ≤
      ∑ a' : P, ∑ b' : P, ‖coupOp (d.κ a') (d.κ b') (d.u a') (d.v a' b')‖ :=
    Finset.single_le_sum (f := fun a' => ∑ b' : P, ‖coupOp (d.κ a') (d.κ b') (d.u a') (d.v a' b')‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  exact (h1.trans h2).trans (le_max_right _ _)

open Classical in
theorem norm_lowOne_succ {d : DistData P} {p : P} {S : Set P} {M' : Submodule ℂ (DistSp d.κ)}
    (hstep : d.IsStep p S M') {i k : P} (hk : isLowOne d p S i k) {z : DistSp d.κ}
    (hz : z ∈ M') (t : ℕ) :
    ‖(compOp d p S ^ (t + 1)) z k‖ ≤
      ∑ j : P, if k ⋖ j then maxCoupNorm d * ‖(compOp d p S ^ t) z j‖ else 0 := by
  have hmem : (compOp d p S ^ t) z ∈ M' := compOp_pow_mem hstep hz t
  rw [pow_succ', mul_apply_eq_comp]
  change ‖piProjOn (blk d.κ) (activeSet d p S)
    (d.op (piProjOn (blk d.κ) (activeSet d p S) ((compOp d p S ^ t) z))) k‖ ≤ _
  rw [piProjOn_apply_mem (blk d.κ) hk.1, piProjOn_activeSet_eq_self hstep hmem, op_apply,
    diagOp_eq_zero_of_false hk.2.2, zero_apply, zero_add]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs
  · exact ((coupOp (d.κ k) (d.κ j) (d.u k) (d.v k j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_coupOp_le_maxCoupNorm d k j) (norm_nonneg _))
  · simp

theorem norm_nonLowOne_le_baseNorm {d : DistData P} (hd : d.Good) {p : P} {S : Set P}
    {M' : Submodule ℂ (DistSp d.κ)} (hstep : d.IsStep p S M') {i : P}
    (hIH : ∀ i', i' ∉ S → d.rk i' < d.rk i → d.κ i' = true → ∀ x ∈ M', x i' = 0)
    {z : DistSp d.κ} (hz : z ∈ M') (t : ℕ) {j : P} (hj : ¬ isLowOne d p S i j) :
    ‖(compOp d p S ^ t) z j‖ ≤ baseNorm d p S i z t := by
  have hmem : (compOp d p S ^ t) z ∈ M' := compOp_pow_mem hstep hz t
  by_cases hjU : j ∈ activeSet d p S
  · rcases lt_trichotomy (d.rk j) (d.rk i) with hlt | heq | hgt
    · by_cases hjk : d.κ j = true
      · rw [hIH j hjU.1 hlt hjk _ hmem, norm_zero]
        exact baseNorm_nonneg d p S i z t
      · exact absurd ⟨hjU, hlt, Bool.eq_false_iff.2 hjk⟩ hj
    · have hji : j = i := good_rk_inj d hd heq
      subst hji
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hjF : j ∈ finSeg d p S i := mem_finSeg.2 ⟨hjU.1, hgt, hjU.2⟩
      rw [compOp_pow_apply_of_mem_finSeg hd p S i z t hjF]
      exact (norm_coord_le (blk d.κ) _ j).trans (le_add_of_nonneg_left (norm_nonneg _))
  · rw [mem_activeSet_of_mem_M' hstep hmem hjU, norm_zero]
    exact baseNorm_nonneg d p S i z t

open Classical in
theorem exists_lowOne_bound {d : DistData P} (hd : d.Good) {p : P} {S : Set P}
    {M' : Submodule ℂ (DistSp d.κ)} (hstep : d.IsStep p S M') {i : P}
    (hIH : ∀ i', i' ∉ S → d.rk i' < d.rk i → d.κ i' = true → ∀ x ∈ M', x i' = 0)
    {z : DistSp d.κ} (hz : z ∈ M') :
    ∀ L : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ k, isLowOne d p S i k → lowDepth d p S i k ≤ L →
      ∀ m, L + 1 ≤ m →
        ‖(compOp d p S ^ m) z k‖ ≤
          K * ∑ r ∈ Finset.range (L + 1), baseNorm d p S i z (m - 1 - r) := by
  have hM0 : 0 ≤ maxCoupNorm d := zero_le_one.trans (one_le_maxCoupNorm d)
  intro L
  induction L with
  | zero =>
    refine ⟨(Fintype.card P : ℝ) * maxCoupNorm d, by positivity, fun k hk hdep m hm => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have hstep1 := norm_lowOne_succ hstep hk hz t
    have hterm : ∀ j : P, (if k ⋖ j then maxCoupNorm d * ‖(compOp d p S ^ t) z j‖ else 0) ≤
        maxCoupNorm d * baseNorm d p S i z t := by
      intro j
      split_ifs with hkj
      · refine mul_le_mul_of_nonneg_left (norm_nonLowOne_le_baseNorm hd hstep hIH hz t ?_) hM0
        intro hjlow
        have := lowDepth_lt_of_rk_lt hjlow (good_rk_lt d hd k j hkj.lt)
        omega
      · exact mul_nonneg hM0 (baseNorm_nonneg d p S i z t)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hr : ∑ r ∈ Finset.range 1, baseNorm d p S i z (t + 1 - 1 - r) = baseNorm d p S i z t := by
      simp
    rw [hr, mul_assoc]
    exact hstep1.trans hsum
  | succ L ih =>
    obtain ⟨KL, hKL0, hKL⟩ := ih
    set K1 : ℝ := max 1 KL
    have hK1 : 0 ≤ K1 := zero_le_one.trans (le_max_left _ _)
    refine ⟨(Fintype.card P : ℝ) * (maxCoupNorm d * K1), by positivity, fun k hk hdep m hm => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have hstep1 := norm_lowOne_succ hstep hk hz t
    have hsplit : ∑ r ∈ Finset.range (L + 2), baseNorm d p S i z (t + 1 - 1 - r) =
        (∑ r ∈ Finset.range (L + 1), baseNorm d p S i z (t - 1 - r)) +
          baseNorm d p S i z t := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have : t - (r + 1) = t - 1 - r := by omega
      rw [this]
    have hbase_le : baseNorm d p S i z t ≤
        ∑ r ∈ Finset.range (L + 2), baseNorm d p S i z (t + 1 - 1 - r) := by
      rw [hsplit]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => baseNorm_nonneg d p S i z _)
    have htail_le : ∑ r ∈ Finset.range (L + 1), baseNorm d p S i z (t - 1 - r) ≤
        ∑ r ∈ Finset.range (L + 2), baseNorm d p S i z (t + 1 - 1 - r) := by
      rw [hsplit]
      exact le_add_of_nonneg_right (baseNorm_nonneg d p S i z t)
    have hterm : ∀ j : P, (if k ⋖ j then maxCoupNorm d * ‖(compOp d p S ^ t) z j‖ else 0) ≤
        maxCoupNorm d * K1 * ∑ r ∈ Finset.range (L + 2), baseNorm d p S i z (t + 1 - 1 - r) := by
      intro j
      split_ifs with hkj
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hM0
        by_cases hjlow : isLowOne d p S i j
        · have hdepj : lowDepth d p S i j ≤ L := by
            have := lowDepth_lt_of_rk_lt hjlow (good_rk_lt d hd k j hkj.lt)
            omega
          calc ‖(compOp d p S ^ t) z j‖
              ≤ KL * ∑ r ∈ Finset.range (L + 1), baseNorm d p S i z (t - 1 - r) :=
                hKL j hjlow hdepj t (by omega)
            _ ≤ K1 * ∑ r ∈ Finset.range (L + 2), baseNorm d p S i z (t + 1 - 1 - r) :=
                mul_le_mul (le_max_right _ _) htail_le
                  (Finset.sum_nonneg fun _ _ => baseNorm_nonneg d p S i z _) hK1
        · calc ‖(compOp d p S ^ t) z j‖ ≤ baseNorm d p S i z t :=
                norm_nonLowOne_le_baseNorm hd hstep hIH hz t hjlow
            _ = 1 * baseNorm d p S i z t := (one_mul _).symm
            _ ≤ K1 * ∑ r ∈ Finset.range (L + 2), baseNorm d p S i z (t + 1 - 1 - r) :=
                mul_le_mul (le_max_left _ _) hbase_le (baseNorm_nonneg d p S i z t) hK1
      · exact mul_nonneg (mul_nonneg hM0 hK1)
          (Finset.sum_nonneg fun _ _ => baseNorm_nonneg d p S i z _)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at hsum
    exact hstep1.trans hsum

/-! ### Global norm bound on the normalized orbit vectors -/

theorem exists_seq_norm_bound {d : DistData P} (hd : d.Good) {p : P} {S : Set P}
    {M' : Submodule ℂ (DistSp d.κ)} (hstep : d.IsStep p S M') {i : P}
    (hiS : i ∉ S) (hip : d.rk i < d.rk p) (hi : d.κ i = true)
    (hIH : ∀ i', i' ∉ S → d.rk i' < d.rk i → d.κ i' = true → ∀ x ∈ M', x i' = 0)
    {z : DistSp d.κ} (hz : z ∈ M') :
    ∃ (n₀ : ℕ) (R : ℝ), 0 ≤ R ∧
      (∀ n, n₀ ≤ n → 2 * Fintype.card P ^ 2 + Fintype.card P ≤ d.m i n) ∧
      ∀ n, n₀ ≤ n →
        ‖((‖((d.β i : ℂ) • d.B i) ^ d.m i n‖⁻¹ : ℝ) : ℂ) •
          ((compOp d p S ^ d.m i n) z)‖ ≤ R := by
  set A := (d.β i : ℂ) • d.B i
  have hN : 2 ≤ Fintype.card P := two_le_card hip
  have hinf := good_inf d hd i hi
  have htv := hinf.2.2.2.2.1
  have hβ := hinf.2.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  obtain ⟨K, hK0, hK⟩ := exists_finOp_zeta_bound hd p S hip hi
  obtain ⟨c, hc0, hc⟩ := exists_gamma_bound hd p S hip hi z
  obtain ⟨K1, hK10, hK1⟩ := exists_lowOne_bound hd hstep hIH hz (Fintype.card P - 1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (tendsto_atTop.1 htv.1 (2 * Fintype.card P ^ 2 + Fintype.card P))
  set Tsum : ℝ := ∑' s : ℕ, (s : ℝ) ^ Fintype.card P * (2 ^ s : ℝ)⁻¹
  have hTsum0 : 0 ≤ Tsum := tsum_nonneg fun s => by positivity
  set Cmax : ℝ := ∑ r ∈ Finset.range (Fintype.card P + 1), ratioConst A (d.m i) r
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun r _ => ratioConst_nonneg hd hi r
  have hCle : ∀ r, r ≤ Fintype.card P → ratioConst A (d.m i) r ≤ Cmax := fun r hr =>
    Finset.single_le_sum (fun j _ => ratioConst_nonneg hd hi j) (Finset.mem_range.2 (by omega))
  set Bbase : ℝ := Cmax * ‖z i‖ + ‖d.u i‖ * (c * Tsum) + K * ‖z‖ * Cmax * (2 * Tsum)
  have hBbase0 : 0 ≤ Bbase := by positivity
  have hbase_bd : ∀ n, n₀ ≤ n → ∀ r, r ≤ Fintype.card P →
      baseNorm d p S i z (d.m i n - r) / ‖A ^ d.m i n‖ ≤ Bbase := by
    intro n hn r hr
    have hm : 2 * Fintype.card P ^ 2 + Fintype.card P ≤ d.m i n := hn₀ n hn
    have h1 := coord_i_div_bound hd p S hiS hip hi z hc0 hc (r := r) (n := n) hr (by omega)
    have h2 := finOp_div_bound hd p S hi z hK0 (fun t ht => (hK t ht).2)
      (r := r) (n := n) (by omega)
    have h3 := succ_pow_mul_inv_two_pow_le_tsum (Fintype.card P) (d.m i n - r)
    have hCr := hCle r hr
    have h2' : ‖(finOp d p S i ^ (d.m i n - r)) (piProjOn (blk d.κ) (finSeg d p S i : Set P) z)‖ /
        ‖A ^ d.m i n‖ ≤ K * ‖z‖ * Cmax * (2 * Tsum) := by
      refine h2.trans ?_
      rw [mul_assoc (K * ‖z‖ * ratioConst A (d.m i) r)]
      refine mul_le_mul ?_ h3 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hCr (by positivity)
    have h1' : ‖(compOp d p S ^ (d.m i n - r)) z i‖ / ‖A ^ d.m i n‖ ≤
        Cmax * ‖z i‖ + ‖d.u i‖ * (c * Tsum) :=
      h1.trans (add_le_add (mul_le_mul_of_nonneg_right hCr (norm_nonneg _)) le_rfl)
    unfold baseNorm
    rw [add_div]
    linarith
  set Bcoord : ℝ := max Bbase (K1 * ((Fintype.card P : ℝ) * Bbase))
  have hBcoord0 : 0 ≤ Bcoord := hBbase0.trans (le_max_left _ _)
  refine ⟨n₀, (Fintype.card P : ℝ) * Bcoord, by positivity, hn₀, fun n hn => ?_⟩
  have hm : 2 * Fintype.card P ^ 2 + Fintype.card P ≤ d.m i n := hn₀ n hn
  have hApos : 0 < ‖A ^ d.m i n‖ := norm_smul_pow_pos hβ (hBpos n).1
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hApos.le), inv_mul_eq_div]
  have hsum_norm : ‖(compOp d p S ^ d.m i n) z‖ ≤ ∑ q : P, ‖(compOp d p S ^ d.m i n) z q‖ := by
    conv_lhs => rw [← sum_piIncl_coord (blk d.κ) ((compOp d p S ^ d.m i n) z)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_piIncl]
  refine (div_le_div_of_nonneg_right hsum_norm hApos.le).trans ?_
  rw [Finset.sum_div]
  have hcoord : ∀ q : P, ‖(compOp d p S ^ d.m i n) z q‖ / ‖A ^ d.m i n‖ ≤ Bcoord := by
    intro q
    by_cases hqlow : isLowOne d p S i q
    · have hdep : lowDepth d p S i q ≤ Fintype.card P - 1 := by
        have := lowDepth_lt_card d p S i q
        omega
      have hlow := hK1 q hqlow hdep (d.m i n) (by omega)
      have hNsub : Fintype.card P - 1 + 1 = Fintype.card P := by omega
      rw [hNsub] at hlow
      refine (div_le_div_of_nonneg_right hlow hApos.le).trans ?_
      rw [mul_div_assoc, Finset.sum_div]
      refine (mul_le_mul_of_nonneg_left ?_ hK10).trans (le_max_right _ _)
      have hsum_le : (∑ r ∈ Finset.range (Fintype.card P),
          baseNorm d p S i z (d.m i n - 1 - r) / ‖A ^ d.m i n‖) ≤
          ∑ _r ∈ Finset.range (Fintype.card P), Bbase := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrN : r < Fintype.card P := Finset.mem_range.1 hr
        have hsub : d.m i n - 1 - r = d.m i n - (r + 1) := by omega
        rw [hsub]
        exact hbase_bd n hn (r + 1) (by omega)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_le
    · have h0 := hbase_bd n hn 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at h0
      have hle := div_le_div_of_nonneg_right
        (norm_nonLowOne_le_baseNorm hd hstep hIH hz (d.m i n) hqlow) hApos.le
      exact (hle.trans h0).trans (le_max_left _ _)
  have hfinal := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hcoord q
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hfinal

end DistG6

end ISP
