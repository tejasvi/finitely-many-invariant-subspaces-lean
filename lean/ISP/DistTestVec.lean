import ISP.Spec16
import ISP.PersistentAux

/-!
# Lemma 7.2: test vectors for the construction

For data `c` of the construction satisfying `IsA5Construction c` and `c.HasP7`, and `u ∈ K_1 \ ran T_1`:
1. Every nilpotent operator `T` on `ℂ^d` (`d ≥ 1`) with `T^d = 0` and `T^{d−1} ≠ 0` has the property that
   every `w ∉ ran T` satisfies `T^{d−1} w ≠ 0`, so `{T^j w : 0 ≤ j < d}` is a basis of `ℂ^d` and
   `ℂ^d = ℂ w + ran T`.
2. By induction on `k`, `u^{(k+1)} = c.iterEmbed k u ∉ ran T_{k+1}`: using `embedBlk n w = (√2)⁻¹ (slotVec n 0 w +
   slotVec n (D_{n+1} − 1) w)` together with `HasP7`, membership in `ran T_{n+1}` would place the entire slot-`0`
   copy of `K_n` inside `ran T_{n+1}`, contradicting `HasP7`.
3. At level `n = k + 1 ≥ 2`, with `m = m_n < d_n`, membership `ψ ∈ c.testSet u k t` (`1 ≤ t ≤ m − 1`) is
   equivalent to prescribing `⟪ψ, T_n^j u^{(n)}⟫` on the basis `{T_n^j u^{(n)} : 0 ≤ j < d_n}`. Riesz
   representation yields a unique element, which for `t ≥ 1` equals `(T_n^*)^{t−1} ψ₁` and has norm `≤ ‖ψ₁‖`
   since `‖T_n^*‖ = ‖T_n‖ ≤ 1`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DistC2

/-! ### Cyclic bases for nilpotent operators on `ℂ^d` -/

section Cyclic

variable {d : ℕ}

abbrev ESp (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

theorem pow_eq_zero_of_ge {T : ESp d →L[ℂ] ESp d} (hTd : T ^ d = 0) {j : ℕ} (hj : d ≤ j) :
    T ^ j = 0 := by
  rw [← Nat.add_sub_of_le hj, pow_add, hTd, zero_mul]

theorem exists_pow_pred_ne_zero {T : ESp d →L[ℂ] ESp d} (hTd1 : T ^ (d - 1) ≠ 0) :
    ∃ v : ESp d, (T ^ (d - 1)) v ≠ 0 := by
  by_contra h
  apply hTd1
  refine ContinuousLinearMap.ext fun v => ?_
  by_contra hv
  exact h ⟨v, hv⟩

theorem linearIndependent_orbit {T : ESp d →L[ℂ] ESp d} (hTd : T ^ d = 0) {w : ESp d}
    (hw : (T ^ (d - 1)) w ≠ 0) : LinearIndependent ℂ (fun j : Fin d => (T ^ j.val) w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hstrong : ∀ k : ℕ, ∀ hk : k < d, g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have h0 : (T ^ (d - 1 - k)) (∑ j : Fin d, g j • (T ^ j.val) w) = 0 := by
        rw [hg, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ j : Fin d, (T ^ (d - 1 - k)) (g j • (T ^ j.val) w) =
          g j • (T ^ (d - 1 - k + j.val)) w := fun j => by
        rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
      simp_rw [hterm] at h0
      rw [Finset.sum_eq_single ⟨k, hk⟩] at h0
      · have he : d - 1 - k + k = d - 1 := by omega
        rw [he] at h0
        exact (smul_eq_zero.1 h0).resolve_right hw
      · intro j _ hjk
        rcases lt_or_gt_of_ne (show j.val ≠ k from fun h => hjk (Fin.ext h)) with hlt | hgt
        · rw [ih j.val hlt j.isLt, zero_smul]
        · rw [pow_eq_zero_of_ge hTd (by omega), zero_apply, smul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
  exact fun i => hstrong i.val i.isLt

/-- Basis `{T^j w : 0 ≤ j < d}` of `ℂ^d` when `T^d = 0` and `T^{d−1} w ≠ 0`. -/
noncomputable def orbitBasis {T : ESp d →L[ℂ] ESp d} (hTd : T ^ d = 0) {w : ESp d}
    (hw : (T ^ (d - 1)) w ≠ 0) : Module.Basis (Fin d) ℂ (ESp d) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun j : Fin d => (T ^ j.val) w)
    (linearIndependent_orbit hTd hw) (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

theorem orbitBasis_apply {T : ESp d →L[ℂ] ESp d} (hTd : T ^ d = 0) {w : ESp d}
    (hw : (T ^ (d - 1)) w ≠ 0) (j : Fin d) : orbitBasis hTd hw j = (T ^ j.val) w := by
  simp [orbitBasis]

theorem eq_smul_add_range_of_pow_pred_ne_zero {T : ESp d →L[ℂ] ESp d} (hd : 1 ≤ d)
    (hTd : T ^ d = 0) {w : ESp d} (hw : (T ^ (d - 1)) w ≠ 0) (x : ESp d) :
    ∃ (α : ℂ) (y : ESp d), x = α • w + T y := by
  let b := orbitBasis hTd hw
  let j0 : Fin d := ⟨0, hd⟩
  let y : ESp d := ∑ j ∈ Finset.univ.erase j0, b.repr x j • (T ^ (j.val - 1)) w
  refine ⟨b.repr x j0, y, ?_⟩
  have hx : x = ∑ j : Fin d, b.repr x j • (T ^ j.val) w := by
    have h := (b.sum_repr x).symm
    simpa only [b, orbitBasis_apply] using h
  conv_lhs => rw [hx, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), pow_zero,
    one_apply_eq_self]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : 1 ≤ j.val := by
    have hne : j ≠ j0 := (Finset.mem_erase.1 hj).1
    have hval : j.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hj0]

theorem pow_pred_ne_zero_of_notMem_range {T : ESp d →L[ℂ] ESp d} (hd : 1 ≤ d) (hTd : T ^ d = 0)
    (hTd1 : T ^ (d - 1) ≠ 0) {w : ESp d} (hw : w ∉ Set.range T) : (T ^ (d - 1)) w ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_pow_pred_ne_zero hTd1
  obtain ⟨α, y, hwy⟩ := eq_smul_add_range_of_pow_pred_ne_zero hd hTd hv w
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hwy
    exact hw ⟨y, hwy.symm⟩
  have hpow : (T ^ (d - 1)) w = α • (T ^ (d - 1)) v := by
    rw [hwy, map_add, map_smul, ← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel hd, hTd,
      zero_apply, add_zero]
  rw [hpow]
  exact smul_ne_zero hα hv

theorem decomp_of_notMem_range {T : ESp d →L[ℂ] ESp d} (hd : 1 ≤ d) (hTd : T ^ d = 0)
    (hTd1 : T ^ (d - 1) ≠ 0) {w : ESp d} (hw : w ∉ Set.range T) (x : ESp d) :
    ∃ (α : ℂ) (y : ESp d), x = α • w + T y :=
  eq_smul_add_range_of_pow_pred_ne_zero hd hTd
    (pow_pred_ne_zero_of_notMem_range hd hTd hTd1 hw) x

theorem adjoint_pow_inner_left {T : ESp d →L[ℂ] ESp d} :
    ∀ (r : ℕ) (x y : ESp d), ⟪(ContinuousLinearMap.adjoint T ^ r) x, y⟫_ℂ = ⟪x, (T ^ r) y⟫_ℂ
  | 0, x, y => by rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | r + 1, x, y => by
      rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left,
        adjoint_pow_inner_left r, pow_succ, mul_apply_eq_comp]

end Cyclic

/-! ### Non-membership `u^{(k+1)} ∉ ran T_{k+1}` -/

section IterEmbed

theorem slotVec_add (c : A5Data) (n k : ℕ) (a b : Blk c.D n) :
    c.slotVec n k (a + b) = c.slotVec n k a + c.slotVec n k b := by
  apply (c.slot n).injective
  rw [map_add]
  simp only [A5Data.slotVec, LinearIsometryEquiv.apply_symm_apply, ← WithLp.toLp_add]
  congr 1
  funext j
  simp only [Pi.add_apply]
  split_ifs <;> simp

theorem slotVec_smul (c : A5Data) (n k : ℕ) (α : ℂ) (a : Blk c.D n) :
    c.slotVec n k (α • a) = α • c.slotVec n k a := by
  apply (c.slot n).injective
  rw [map_smul]
  simp only [A5Data.slotVec, LinearIsometryEquiv.apply_symm_apply, ← WithLp.toLp_smul]
  congr 1
  funext j
  simp only [Pi.smul_apply]
  split_ifs <;> simp

theorem embedBlk_eq_slotVec (c : A5Data) (n : ℕ) (hD : 3 ≤ c.D (n + 1)) (b : Blk c.D n) :
    c.embedBlk n b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (c.slotVec n 0 b + c.slotVec n (c.D (n + 1) - 1) b) := by
  apply (c.slot n).injective
  rw [map_smul, map_add]
  simp only [A5Data.embedBlk, A5Data.slotVec, LinearIsometryEquiv.apply_symm_apply,
    ← WithLp.toLp_add, ← WithLp.toLp_smul]
  congr 1
  funext j
  simp only [Pi.smul_apply, Pi.add_apply]
  by_cases h0 : j.val = 0
  · simp [h0, show (0 : ℕ) ≠ c.D (n + 1) - 1 by omega]
  · by_cases hlast : j.val = c.D (n + 1) - 1
    · simp [hlast, show c.D (n + 1) - 1 ≠ 0 by omega]
    · simp [h0, hlast]

theorem iterEmbed_notMem_range (c : A5Data) (u : Blk c.D 1) (hc : IsA5Construction c)
    (hP7 : c.HasP7) (hu : u ∉ Set.range (c.T 1)) :
    ∀ k, c.iterEmbed k u ∉ Set.range (c.T (k + 1))
  | 0 => hu
  | k + 1 => by
      have ih : c.iterEmbed k u ∉ Set.range (c.T (k + 1)) :=
        iterEmbed_notMem_range c u hc hP7 hu k
      set n := k + 1
      have hn : 1 ≤ n := by omega
      have hDn : 3 ≤ c.D (n + 1) := hc.1 (n + 1) (by omega)
      have hd : 1 ≤ blockDim c.D n := Persist.one_le_blockDim hc.1 n
      have hTd : c.T n ^ blockDim c.D n = 0 := (hc.2.1 n hn).1
      have hTd1 : c.T n ^ (blockDim c.D n - 1) ≠ 0 := (hc.2.1 n hn).2 _ (by omega)
      obtain ⟨hlast, hran, x, hx⟩ := hP7 n hn
      intro hmem
      change c.embedBlk n (c.iterEmbed k u) ∈ Set.range (c.T (n + 1)) at hmem
      rw [embedBlk_eq_slotVec c n hDn] at hmem
      obtain ⟨z1, hz1⟩ := hmem
      have hsum : c.slotVec n 0 (c.iterEmbed k u) + c.slotVec n (c.D (n + 1) - 1) (c.iterEmbed k u) ∈
          Set.range (c.T (n + 1)) := by
        refine ⟨((Real.sqrt 2 : ℝ) : ℂ) • z1, ?_⟩
        rw [map_smul, hz1, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)), Complex.ofReal_one,
          one_smul]
      obtain ⟨z2, hz2⟩ := hsum
      obtain ⟨z3, hz3⟩ := hlast (c.iterEmbed k u)
      have hw0 : c.slotVec n 0 (c.iterEmbed k u) ∈ Set.range (c.T (n + 1)) := by
        refine ⟨z2 - z3, ?_⟩
        rw [map_sub, hz2, hz3, add_sub_cancel_right]
      obtain ⟨z4, hz4⟩ := hw0
      obtain ⟨α, y, hxy⟩ := decomp_of_notMem_range hd hTd hTd1 ih x
      obtain ⟨z5, hz5⟩ := hran (c.T n y) ⟨y, rfl⟩
      apply hx
      refine ⟨α • z4 + z5, ?_⟩
      rw [map_add, map_smul, hz4, hz5, hxy, slotVec_add, slotVec_smul]

end IterEmbed

/-! ### Existence, uniqueness and formula for test vectors -/

section TestSet

theorem mem_testSet_iff_basis (c : A5Data) (u : Blk c.D 1) (k t : ℕ)
    (hTd : c.T (k + 1) ^ blockDim c.D (k + 1) = 0)
    (hm1 : 1 ≤ mSeq c.D (k + 1)) (hm : mSeq c.D (k + 1) < blockDim c.D (k + 1)) (ht : 1 ≤ t)
    (hw : (c.T (k + 1) ^ (blockDim c.D (k + 1) - 1)) (c.iterEmbed k u) ≠ 0)
    (ψ : Blk c.D (k + 1)) :
    ψ ∈ c.testSet u k t ↔
      ∀ j : Fin (blockDim c.D (k + 1)),
        ⟪ψ, orbitBasis hTd hw j⟫_ℂ =
          if j.val = mSeq c.D (k + 1) - t then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0 := by
  constructor
  · rintro ⟨h1, h2⟩ j
    rw [orbitBasis_apply]
    by_cases hjm : j.val < mSeq c.D (k + 1)
    · exact h2 j.val hjm
    · have hne : j.val ≠ mSeq c.D (k + 1) - t := by omega
      rw [ite_eq_right hne]
      have he : j.val = mSeq c.D (k + 1) + (j.val - mSeq c.D (k + 1)) := by omega
      rw [he, pow_add, mul_apply_eq_comp]
      exact h1 ((c.T (k + 1) ^ (j.val - mSeq c.D (k + 1))) (c.iterEmbed k u))
  · intro hb
    refine ⟨fun x => ?_, fun j hjm => ?_⟩
    · have hx : x = ∑ i : Fin (blockDim c.D (k + 1)),
          (orbitBasis hTd hw).repr x i • (c.T (k + 1) ^ i.val) (c.iterEmbed k u) := by
        have h := ((orbitBasis hTd hw).sum_repr x).symm
        simpa only [orbitBasis_apply] using h
      rw [hx, map_sum, inner_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, inner_smul_right, ← mul_apply_eq_comp, ← pow_add]
      by_cases hid : mSeq c.D (k + 1) + i.val < blockDim c.D (k + 1)
      · have hbi := hb ⟨mSeq c.D (k + 1) + i.val, hid⟩
        rw [orbitBasis_apply] at hbi
        have hne : mSeq c.D (k + 1) + i.val ≠ mSeq c.D (k + 1) - t := by omega
        rw [ite_eq_right hne] at hbi
        rw [hbi, mul_zero]
      · rw [pow_eq_zero_of_ge hTd (by omega), zero_apply, inner_zero_right, mul_zero]
    · have hbj := hb ⟨j, by omega⟩
      rwa [orbitBasis_apply] at hbj

theorem existsUnique_inner_basis {d : ℕ} (b : Module.Basis (Fin d) ℂ (ESp d)) (f : Fin d → ℂ) :
    ∃! ψ : ESp d, ∀ j : Fin d, ⟪ψ, b j⟫_ℂ = f j := by
  let L : ESp d →ₗ[ℂ] ℂ := b.constr ℂ f
  let ψ0 : ESp d := (InnerProductSpace.toDual ℂ (ESp d)).symm L.toContinuousLinearMap
  refine ⟨ψ0, fun j => ?_, fun ψ hψ => ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]
    exact b.constr_basis ℂ f j
  · refine ext_inner_right ℂ fun x => ?_
    rw [← b.sum_repr x, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_smul_right, hψ j, InnerProductSpace.toDual_symm_apply]
    exact congrArg (b.repr x j * ·) (b.constr_basis ℂ f j).symm

theorem adjoint_pow_mem_testSet (c : A5Data) (u : Blk c.D 1) (k t : ℕ)
    (hTd : c.T (k + 1) ^ blockDim c.D (k + 1) = 0)
    (hm1 : 1 ≤ mSeq c.D (k + 1)) (hm : mSeq c.D (k + 1) < blockDim c.D (k + 1)) (ht1 : 1 ≤ t)
    (ht2 : t + 1 ≤ mSeq c.D (k + 1))
    (hw : (c.T (k + 1) ^ (blockDim c.D (k + 1) - 1)) (c.iterEmbed k u) ≠ 0)
    {ψ₁ : Blk c.D (k + 1)} (hψ₁ : ψ₁ ∈ c.testSet u k 1) :
    (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) ψ₁ ∈ c.testSet u k t := by
  rw [mem_testSet_iff_basis c u k t hTd hm1 hm ht1 hw]
  have h1 := (mem_testSet_iff_basis c u k 1 hTd hm1 hm le_rfl hw ψ₁).1 hψ₁
  intro j
  rw [orbitBasis_apply, adjoint_pow_inner_left, ← mul_apply_eq_comp, ← pow_add]
  by_cases hlt : t - 1 + j.val < blockDim c.D (k + 1)
  · have hb := h1 ⟨t - 1 + j.val, hlt⟩
    rw [orbitBasis_apply] at hb
    rw [hb]
    by_cases hjeq : j.val = mSeq c.D (k + 1) - t
    · rw [ite_eq_left hjeq, ite_eq_left (show t - 1 + j.val = mSeq c.D (k + 1) - 1 by omega)]
    · rw [ite_eq_right hjeq, ite_eq_right (show t - 1 + j.val ≠ mSeq c.D (k + 1) - 1 by omega)]
  · rw [pow_eq_zero_of_ge hTd (by omega), zero_apply, inner_zero_right]
    rw [ite_eq_right (show j.val ≠ mSeq c.D (k + 1) - t by omega)]

end TestSet

end DistC2

/-- **Lemma 7.2** for the construction. -/
theorem testvectors : stmt_testvectors := by
  intro c u hc hP7 hu
  have hnotMem : ∀ k, c.iterEmbed k u ∉ Set.range (c.T (k + 1)) :=
    DistC2.iterEmbed_notMem_range c u hc hP7 hu
  refine ⟨hnotMem, fun k _ => ?_⟩
  have hn : 1 ≤ k + 1 := by omega
  have hd : 1 ≤ blockDim c.D (k + 1) := Persist.one_le_blockDim hc.1 (k + 1)
  have hTd : c.T (k + 1) ^ blockDim c.D (k + 1) = 0 := (hc.2.1 (k + 1) hn).1
  have hTd1 : c.T (k + 1) ^ (blockDim c.D (k + 1) - 1) ≠ 0 := (hc.2.1 (k + 1) hn).2 _ (by omega)
  have hm1 : 1 ≤ mSeq c.D (k + 1) := le_trans (by norm_num) (Persist.mSeq_bounds hc.1 k).1
  have hm : mSeq c.D (k + 1) < blockDim c.D (k + 1) := (Persist.mSeq_bounds hc.1 k).2
  have hw : (c.T (k + 1) ^ (blockDim c.D (k + 1) - 1)) (c.iterEmbed k u) ≠ 0 :=
    DistC2.pow_pred_ne_zero_of_notMem_range hd hTd hTd1 (hnotMem k)
  let b := DistC2.orbitBasis hTd hw
  obtain ⟨ψ₁, hψ₁, hψ₁u⟩ := DistC2.existsUnique_inner_basis b
    fun j => if j.val = mSeq c.D (k + 1) - 1 then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0
  have hψ₁mem : ψ₁ ∈ c.testSet u k 1 :=
    (DistC2.mem_testSet_iff_basis c u k 1 hTd hm1 hm le_rfl hw ψ₁).2 hψ₁
  refine ⟨ψ₁, ?_, fun t ht1 ht2 => ⟨?_, ?_⟩⟩
  · ext ψ
    simp only [Set.mem_singleton_iff]
    rw [DistC2.mem_testSet_iff_basis c u k 1 hTd hm1 hm le_rfl hw ψ]
    exact ⟨fun h => hψ₁u ψ h, fun h => h ▸ hψ₁⟩
  · have hmemt : (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) ψ₁ ∈ c.testSet u k t :=
      DistC2.adjoint_pow_mem_testSet c u k t hTd hm1 hm ht1 ht2 hw hψ₁mem
    obtain ⟨ψt, hψt, hψtu⟩ := DistC2.existsUnique_inner_basis b
      fun j => if j.val = mSeq c.D (k + 1) - t then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0
    have heq : (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) ψ₁ = ψt :=
      hψtu _ ((DistC2.mem_testSet_iff_basis c u k t hTd hm1 hm ht1 hw _).1 hmemt)
    ext ψ
    simp only [Set.mem_singleton_iff]
    rw [DistC2.mem_testSet_iff_basis c u k t hTd hm1 hm ht1 hw ψ, heq]
    exact ⟨fun h => hψtu ψ h, fun h => h ▸ hψt⟩
  · have hadj1 : ‖ContinuousLinearMap.adjoint (c.T (k + 1))‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact hc.2.2.2.2.1 (k + 1) hn
    calc ‖(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) ψ₁‖
        ≤ ‖ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)‖ * ‖ψ₁‖ :=
          (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)).le_opNorm _
      _ ≤ 1 * ‖ψ₁‖ := mul_le_mul_of_nonneg_right (Persist.norm_pow_le_one hadj1 _) (norm_nonneg _)
      _ = ‖ψ₁‖ := one_mul _

end ISP
