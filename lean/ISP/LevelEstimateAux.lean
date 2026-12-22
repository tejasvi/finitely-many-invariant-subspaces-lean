import ISP.Spec10

/-!
# Slotwise operators on `K_{n+1} = K_n^{D_{n+1}}`

An operator acting by `g i` in slot `i` of `K_{n+1}` is `dg c n g`. These operators are closed under
products, differences and powers (`dg_mul`, `dg_sub`, `dg_pow`); `x = T_n ⊗ 1` and the slot
projections are of this form (`xOp_eq`, `slotProj_eq`). Hence `x^p Z² = x^{p+2} (E_+ + E_−)` acts by
`T_n^{p+2}` in the slots `0` and `D_{n+1} − 1` and by `0` in the other slots (`Q_eq`). The norm of such
an operator is the norm of `T_n^{p+2}` (`norm_dg_le`, `norm_dg_ge`), and between embedded vectors
`([b]_0 + [b]_{D_{n+1}−1})/√2` its matrix coefficients are those of `T_n^{p+2}`, each of the two slots
contributing one half (`inner_embed_dg`). Finally, in a normed ring with `‖1‖ ≤ 1`,
`‖a^p − b^p‖ ≤ p ‖a − b‖` for contractions `a`, `b` (`norm_pow_sub_pow_le`).
-/

namespace ISP

open scoped InnerProductSpace

namespace LevelEst

/-! ### Diagonal operators on `PiLp 2 (Fin D → K)` -/

/-- The operator acting by `g i` in slot `i` of `PiLp 2 (Fin D → K)`. -/
noncomputable def piDiag {D : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (g : Fin D → K →L[ℂ] K) : PiLp 2 (fun _ : Fin D => K) →L[ℂ] PiLp 2 (fun _ : Fin D => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => K)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => g i ∘L ContinuousLinearMap.proj i) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => K)).toContinuousLinearMap

theorem piDiag_apply {D : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (g : Fin D → K →L[ℂ] K) (w : PiLp 2 (fun _ : Fin D => K)) (i : Fin D) :
    piDiag g w i = g i (w i) := rfl

theorem piSlotProj_apply {D : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (k : ℕ) (w : PiLp 2 (fun _ : Fin D => K)) (i : Fin D) :
    piSlotProj k w i = if i.val = k then w i else 0 := by
  have h1 : piSlotProj k w i =
      (if i.val = k then ContinuousLinearMap.proj i else (0 : (Fin D → K) →L[ℂ] K))
        (WithLp.ofLp w) := rfl
  rw [h1]
  split_ifs <;> rfl

/-! ### Slotwise operators on `K_{n+1}` -/

section Slot

variable (c : A5Data) (n : ℕ)

/-- The operator acting by `g i` in slot `i` of `K_{n+1}`. -/
noncomputable def dg (g : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) :
    Blk c.D (n + 1) →L[ℂ] Blk c.D (n + 1) :=
  c.viaSlot n (piDiag g)

theorem slot_viaSlot (M : PiLp 2 (fun _ : Fin (c.D (n + 1)) => Blk c.D n) →L[ℂ]
    PiLp 2 (fun _ : Fin (c.D (n + 1)) => Blk c.D n)) (v : Blk c.D (n + 1)) :
    c.slot n (c.viaSlot n M v) = M (c.slot n v) :=
  (c.slot n).apply_symm_apply (M (c.slot n v))

theorem slot_dg (g : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) (v : Blk c.D (n + 1))
    (i : Fin (c.D (n + 1))) : c.slot n (dg c n g v) i = g i (c.slot n v i) := by
  rw [dg, slot_viaSlot, piDiag_apply]

theorem dg_ext {v v' : Blk c.D (n + 1)} (h : ∀ i, c.slot n v i = c.slot n v' i) : v = v' :=
  (c.slot n).injective (PiLp.ext h)

theorem dg_mul (g h : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) :
    dg c n g * dg c n h = dg c n (fun i => g i * h i) := by
  ext1 v
  refine dg_ext c n fun i => ?_
  rw [mul_apply_eq_comp, slot_dg, slot_dg, slot_dg, mul_apply_eq_comp]

theorem dg_sub (g h : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) :
    dg c n g - dg c n h = dg c n (fun i => g i - h i) := by
  ext1 v
  refine dg_ext c n fun i => ?_
  rw [sub_apply, map_sub, PiLp.sub_apply, slot_dg, slot_dg, slot_dg, sub_apply]

theorem dg_one : dg c n (fun _ => 1) = 1 := by
  ext1 v
  refine dg_ext c n fun i => ?_
  rw [slot_dg, one_apply_eq_self, one_apply_eq_self]

theorem dg_pow (g : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) (m : ℕ) :
    dg c n g ^ m = dg c n (fun i => g i ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact (dg_one c n).symm
  | succ m ih =>
    rw [pow_succ, ih, dg_mul]
    exact congrArg (dg c n) (funext fun i => (pow_succ (g i) m).symm)

/-- `x = T_n ⊗ 1` acts by `T_n` in every slot. -/
theorem xOp_eq : c.xOp n = dg c n (fun _ => c.T n) := rfl

/-- The projection onto slot `k` acts by `1` in slot `k` and by `0` elsewhere. -/
theorem slotProj_eq (k : ℕ) :
    c.slotProj n k = dg c n (fun i => if i.val = k then 1 else 0) := by
  ext1 v
  refine dg_ext c n fun i => ?_
  rw [slot_dg]
  have h1 : c.slot n (c.slotProj n k v) = piSlotProj k (c.slot n v) := slot_viaSlot c n _ v
  rw [h1, piSlotProj_apply]
  split_ifs <;> rfl

/-- `x^p Z² = x^{p+2} (E_+ + E_−)`: it acts by `T_n^{p+2}` in the slots `0` and `D_{n+1} − 1` and by
`0` in the other slots. -/
theorem Q_eq (hD : 3 ≤ c.D (n + 1)) (p : ℕ) :
    c.xOp n ^ p * c.zOp n ^ 2 =
      dg c n (fun i => if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then c.T n ^ (p + 2) else 0) := by
  have hz : c.zOp n = c.xOp n * (c.slotProj n (c.D (n + 1) - 1) - c.slotProj n 0) := rfl
  rw [hz, xOp_eq, slotProj_eq, slotProj_eq, dg_sub, dg_mul, dg_pow, dg_pow, dg_mul]
  congr 1
  funext i
  show c.T n ^ p * (c.T n * ((if i.val = c.D (n + 1) - 1 then 1 else 0) -
    (if i.val = 0 then 1 else 0))) ^ 2 =
      if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then c.T n ^ (p + 2) else 0
  by_cases h0 : i.val = 0
  · have h1 : ¬ i.val = c.D (n + 1) - 1 := by omega
    rw [ite_eq_right h1, ite_eq_left h0, ite_eq_left (Or.inl h0)]
    have h2 : (c.T n * (0 - 1)) ^ 2 = c.T n ^ 2 := by
      ext1 w
      simp only [sq, mul_apply_eq_comp, zero_sub, neg_apply, one_apply_eq_self, map_neg, neg_neg]
    rw [h2, ← pow_add]
  · by_cases h1 : i.val = c.D (n + 1) - 1
    · rw [ite_eq_left h1, ite_eq_right h0, ite_eq_left (Or.inr h1), sub_zero, mul_one, ← pow_add]
    · rw [ite_eq_right h1, ite_eq_right h0, ite_eq_right (not_or.2 ⟨h0, h1⟩), sub_zero, mul_zero,
        zero_pow two_ne_zero, mul_zero]

/-- A slotwise operator whose slot operators have norm at most `M` has norm at most `M`. -/
theorem norm_dg_le (g : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) (M : ℝ) (hM : 0 ≤ M)
    (hg : ∀ i, ‖g i‖ ≤ M) : ‖dg c n g‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  rw [← (c.slot n).norm_map (dg c n g v), ← (c.slot n).norm_map v]
  have h1 : ‖c.slot n (dg c n g v)‖ ^ 2 ≤ (M * ‖c.slot n v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [slot_dg, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((g i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hg i) (norm_nonneg _))) 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).1 h1

/-- A slotwise operator has norm at least the norm of each of its slot operators. -/
theorem norm_dg_ge (g : Fin (c.D (n + 1)) → Blk c.D n →L[ℂ] Blk c.D n) (i₀ : Fin (c.D (n + 1)))
    {B : Blk c.D n →L[ℂ] Blk c.D n} (hB : g i₀ = B) : ‖B‖ ≤ ‖dg c n g‖ := by
  subst hB
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b => ?_
  have h1 : c.slot n (dg c n g ((c.slot n).symm (PiLp.single 2 i₀ b))) =
      PiLp.single 2 i₀ (g i₀ b) := by
    ext i
    rw [slot_dg, LinearIsometryEquiv.apply_symm_apply]
    by_cases hi : i = i₀
    · subst hi
      rw [PiLp.single_eq_same, PiLp.single_eq_same]
    · rw [PiLp.single_eq_of_ne _ hi, PiLp.single_eq_of_ne _ hi, map_zero]
  calc ‖g i₀ b‖ = ‖dg c n g ((c.slot n).symm (PiLp.single 2 i₀ b))‖ := by
        rw [← (c.slot n).norm_map, h1, PiLp.norm_single]
    _ ≤ ‖dg c n g‖ * ‖(c.slot n).symm (PiLp.single 2 i₀ b)‖ := (dg c n g).le_opNorm _
    _ = ‖dg c n g‖ * ‖b‖ := by rw [LinearIsometryEquiv.norm_map, PiLp.norm_single]

/-- Matrix coefficients between embedded vectors of the operator acting by `B` in the slots `0`
and `D_{n+1} − 1`: each of the two slots contributes `½ ⟨b', B b⟩`. -/
theorem inner_embed_dg (hD : 3 ≤ c.D (n + 1)) (B : Blk c.D n →L[ℂ] Blk c.D n) (b b' : Blk c.D n) :
    ⟪c.embedBlk n b', dg c n (fun i => if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then B else 0)
      (c.embedBlk n b)⟫_ℂ = ⟪b', B b⟫_ℂ := by
  have hslot : ∀ v : Blk c.D n, c.slot n (c.embedBlk n v) =
      WithLp.toLp 2 (fun j : Fin (c.D (n + 1)) =>
        if j.val = 0 ∨ j.val = c.D (n + 1) - 1 then ((Real.sqrt 2)⁻¹ : ℂ) • v else 0) :=
    fun v => (c.slot n).apply_symm_apply _
  have hs : starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hterm : ∀ i : Fin (c.D (n + 1)),
      ⟪c.slot n (c.embedBlk n b') i,
        (if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then B else 0) (c.slot n (c.embedBlk n b) i)⟫_ℂ =
      if i.val = 0 ∨ i.val = c.D (n + 1) - 1 then ⟪b', B b⟫_ℂ / 2 else 0 := by
    intro i
    rw [hslot, hslot, PiLp.toLp_apply, PiLp.toLp_apply]
    split_ifs
    · rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hs]
      ring
    · rw [inner_zero_left]
  rw [← (c.slot n).inner_map_map, PiLp.inner_apply]
  simp only [slot_dg, hterm]
  have h0 : 0 < c.D (n + 1) := by omega
  have h1 : c.D (n + 1) - 1 < c.D (n + 1) := by omega
  have hc0 : (⟨0, h0⟩ : Fin (c.D (n + 1))).val = 0 ∨
      (⟨0, h0⟩ : Fin (c.D (n + 1))).val = c.D (n + 1) - 1 := Or.inl rfl
  have hc1 : (⟨c.D (n + 1) - 1, h1⟩ : Fin (c.D (n + 1))).val = 0 ∨
      (⟨c.D (n + 1) - 1, h1⟩ : Fin (c.D (n + 1))).val = c.D (n + 1) - 1 := Or.inr rfl
  rw [Fintype.sum_eq_add (⟨0, h0⟩ : Fin (c.D (n + 1))) ⟨c.D (n + 1) - 1, h1⟩ ?_ ?_]
  · rw [ite_eq_left hc0, ite_eq_left hc1]
    ring
  · intro heq
    have h2 : (0 : ℕ) = c.D (n + 1) - 1 := congrArg Fin.val heq
    omega
  · rintro i ⟨hi0, hi1⟩
    apply ite_eq_right
    rintro (h | h)
    · exact hi0 (Fin.ext h)
    · exact hi1 (Fin.ext h)

end Slot

/-! ### Powers in a normed ring -/

theorem norm_pow_le_one {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1) {b : R} (hb : ‖b‖ ≤ 1) :
    ∀ p : ℕ, ‖b ^ p‖ ≤ 1
  | 0 => by rw [pow_zero]; exact h1
  | p + 1 => by
    rw [pow_succ]
    calc ‖b ^ p * b‖ ≤ ‖b ^ p‖ * ‖b‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_pow_le_one h1 hb p) hb (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Telescoping: `‖a^p − b^p‖ ≤ p ‖a − b‖` for contractions `a`, `b`. -/
theorem norm_pow_sub_pow_le {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1) {a b : R}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ∀ p : ℕ, ‖a ^ p - b ^ p‖ ≤ p * ‖a - b‖
  | 0 => by simp
  | p + 1 => by
    have hid : a ^ (p + 1) - b ^ (p + 1) = a * (a ^ p - b ^ p) + (a - b) * b ^ p := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]
      abel
    rw [hid]
    calc ‖a * (a ^ p - b ^ p) + (a - b) * b ^ p‖
        ≤ ‖a * (a ^ p - b ^ p)‖ + ‖(a - b) * b ^ p‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖a ^ p - b ^ p‖ + ‖a - b‖ * ‖b ^ p‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * (p * ‖a - b‖) + ‖a - b‖ * 1 :=
          add_le_add (mul_le_mul ha (norm_pow_sub_pow_le h1 ha hb p) (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (norm_pow_le_one h1 hb p) (norm_nonneg _))
      _ = ((p + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

end LevelEst

end ISP
