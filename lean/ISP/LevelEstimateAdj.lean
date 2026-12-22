import ISP.Spec16
import ISP.LevelEstimate

/-!
# The level estimate with exact identities on embedded vectors

At the level `n + 1 ≥ 2`, the operator `Q = x^p Z²` acts slotwise by `T_n^{p+2}` in slots `0` and
`D_{n+1} − 1` and by `0` in the other slots (`LevelEst.Q_eq`).

* A slotwise operator `dg c n g` has adjoint `dg c n (fun i => (g i)†)` (`adjoint_dg`), since
  `slot n` is a linear isometry equivalence onto `PiLp 2`.
* An operator acting by `B` in slots `0` and `D_{n+1} − 1` and by `0` elsewhere maps `embedBlk n b`
  to `embedBlk n (B b)` (`dg_embedBlk`).
* Combining these with the error bound and norm identity for `Q = x^p Z²` yields
  `level_estimate_adj`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DistC3

open LevelEst

/-- The operator acting by `B` in slots `0` and `D_{n+1} − 1` (and by `0` in the remaining slots)
intertwines the embedding `embedBlk n` with `B`. -/
theorem dg_embedBlk (c : A5Data) (n : ℕ) (B : Blk c.D n →L[ℂ] Blk c.D n) (b : Blk c.D n) :
    dg c n (fun i => if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then B else 0) (c.embedBlk n b) =
      c.embedBlk n (B b) := by
  refine dg_ext c n fun i => ?_
  rw [slot_dg]
  have hslot : ∀ v : Blk c.D n, c.slot n (c.embedBlk n v) i =
      if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then ((Real.sqrt 2)⁻¹ : ℂ) • v else 0 := fun v => by
    rw [A5Data.embedBlk, LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply]
  rw [hslot, hslot]
  split_ifs
  · exact map_smul B _ b
  · exact zero_apply _

/-- The adjoint of a slotwise operator acts slotwise by the adjoints. -/
theorem adjoint_dg (c : A5Data) (n : ℕ) (g : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) :
    ContinuousLinearMap.adjoint (dg c n g) =
      dg c n (fun i => ContinuousLinearMap.adjoint (g i)) := by
  ext1 v
  refine ext_inner_left ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← (c.slot n).inner_map_map (dg c n g w) v,
    ← (c.slot n).inner_map_map w, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slot_dg, slot_dg, ContinuousLinearMap.adjoint_inner_right]

/-- `(B ^ m)† = (B†) ^ m` for a bounded operator `B` on a Hilbert space. -/
theorem adjoint_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B : E →L[ℂ] E) (m : ℕ) :
    ContinuousLinearMap.adjoint (B ^ m) = ContinuousLinearMap.adjoint B ^ m := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]

/-- Error bound for `Q = x^p Z²` at level `n + 1 ≥ 2`. -/
theorem Q_err_le {c : A5Data} (hc : IsA5Construction c) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ‖((c.ε (n + 1) : ℂ) ^ 2)⁻¹ • c.T (n + 1) ^ (p + 2 * blockDim c.D n) -
        c.xOp n ^ p * c.zOp n ^ 2‖ ≤
      (4 * p + 6) * c.τ (n + 1) := by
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

/-- Norm identity `‖x^p Z²‖ = ‖T_n^{p+2}‖`. -/
theorem Q_norm_eq (c : A5Data) (n : ℕ) (hD3 : 3 ≤ c.D (n + 1)) (p : ℕ) :
    ‖c.xOp n ^ p * c.zOp n ^ 2‖ = ‖c.T n ^ (p + 2)‖ := by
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

end DistC3

open LevelEst DistC3 in
/-- **The level estimate with exact identities on embedded vectors**: for `Q = x^p Z²`,
`‖ε_{n+1}^{−2} T_{n+1}^{p + 2 d_n} − Q‖ ≤ (4p + 6) τ_{n+1}`, `‖Q‖ = ‖T_n^{p+2}‖`,
`Q b̃ = (T_n^{p+2} b)̃`, and `Q^* b̃ = ((T_n^*)^{p+2} b)̃`. -/
theorem level_estimate_adj : stmt_level_estimate_adj := by
  intro c hc n hn p
  have hD3 : 3 ≤ c.D (n + 1) := hc.1 (n + 1) (by omega)
  refine ⟨c.xOp n ^ p * c.zOp n ^ 2, Q_err_le hc hn p, Q_norm_eq c n hD3 p, ?_, ?_⟩
  · intro b
    rw [Q_eq c n hD3 p]
    exact dg_embedBlk c n (c.T n ^ (p + 2)) b
  · intro b
    rw [Q_eq c n hD3 p, adjoint_dg]
    have hfun :
        (fun i : Fin (c.D (n + 1)) => ContinuousLinearMap.adjoint
          (if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then c.T n ^ (p + 2) else 0)) =
        (fun i : Fin (c.D (n + 1)) =>
          if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then
            ContinuousLinearMap.adjoint (c.T n) ^ (p + 2)
          else 0) := by
      funext i
      split_ifs
      · exact adjoint_pow (c.T n) (p + 2)
      · exact map_zero ContinuousLinearMap.adjoint
    rw [hfun]
    exact dg_embedBlk c n (ContinuousLinearMap.adjoint (c.T n) ^ (p + 2)) b

end ISP
