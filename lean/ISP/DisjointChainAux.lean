import ISP.Disjoint
import ISP.Jordan
import ISP.WotCluster
import ISP.Spec12

/-!
# Adjoining a disjoint chain: auxiliary facts for Proposition 5.6

* Coordinates on `H^n`: the embedding `singleAt i` of `H` as the coordinate `i`, and the part
  `lowPart j z` of `z` in the coordinates `< j`, which lies in `H^{(j)}`.
* If `z` vanishes in the coordinates `> j + p`, then
  `(𝒥^{m_k+p} z − lowPart_j 𝒥^{m_k+p} z) / (C(m_k+p, p) ‖B^{m_k}‖)` is asymptotic to the vector with
  the single coordinate `B^{m_k} z_{j+p} / ‖B^{m_k}‖` at `j` (the binomial expansion of `𝒥^m`, as in
  Proposition 4.3).
* The power growth bound `‖T₁^k‖ ≤ C k^N c_*^k ∑_{s ≤ N} ‖A^{k−s}‖`, `‖A‖ ≤ 1`, the bounded ratios
  `‖A^{m_ℓ−s}‖ / ‖A^{m_ℓ}‖` and `c > c_*` give
  `‖T₁^{m_ℓ+p} v‖ / (C(m_ℓ+p, p) c^{m_ℓ} ‖A^{m_ℓ}‖) → 0`.
* Scaling: `‖(cA)^k‖ = c^k ‖A^k‖`, `Re ⟨(cA)^k ξ, ζ⟩ = c^k Re ⟨A^k ξ, ζ⟩` and `Lat (cA) = Lat A` for
  real `c > 0`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace DisjointChain

open JordanProof

section Coord

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The embedding of `H` as the coordinate `i` of `H^n`. -/
noncomputable def singleAt {n : ℕ} (i : Fin n) : H →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin n => H) i

theorem singleAt_apply {n : ℕ} (i : Fin n) (x : H) (j : Fin n) :
    singleAt i x j = if j = i then x else 0 := by
  have h : singleAt i x j = (Pi.single i x : Fin n → H) j := rfl
  rw [h, Pi.single_apply]

theorem pad_singleAt {n : ℕ} (i : Fin n) (x : H) (t : ℕ) :
    pad (singleAt i x) t = if t = i.val then x else 0 := by
  by_cases ht : t < n
  · rw [pad_of_lt _ ht, singleAt_apply]
    by_cases h : t = i.val
    · have e : (⟨t, ht⟩ : Fin n) = i := Fin.ext h
      rw [ite_eq_left e, ite_eq_left h]
    · have e : (⟨t, ht⟩ : Fin n) ≠ i := fun e' => h (congrArg Fin.val e')
      rw [ite_eq_right e, ite_eq_right h]
  · rw [pad_of_le _ (not_lt.mp ht)]
    have h : t ≠ i.val := by
      have := i.isLt
      omega
    rw [ite_eq_right h]

theorem inner_singleAt {n : ℕ} (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) (x : H) :
    ⟪w, singleAt i x⟫_ℂ = ⟪w i, x⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [singleAt_apply]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right hb, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem singleAt_mem_jordanSub {n k : ℕ} (i : Fin n) (hi : i.val < k) (x : H) :
    singleAt i x ∈ jordanSub H n k := by
  rw [mem_jordanSub]
  intro t ht
  rw [singleAt_apply, ite_eq_right]
  intro e
  rw [e] at ht
  omega

/-- The part of `z ∈ H^n` in the coordinates `< j`. -/
noncomputable def lowPart {n : ℕ} (j : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) :
    PiLp 2 (fun _ : Fin n => H) :=
  WithLp.toLp 2 (fun i : Fin n => if i.val < j then z i else 0)

omit [InnerProductSpace ℂ H] in
theorem pad_lowPart {n : ℕ} (j : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (t : ℕ) :
    pad (lowPart j z) t = if t < j then pad z t else 0 := by
  by_cases ht : t < n
  · rw [pad_of_lt _ ht, pad_of_lt _ ht]
    rfl
  · rw [pad_of_le _ (not_lt.mp ht), pad_of_le _ (not_lt.mp ht), ite_self]

theorem lowPart_mem {n : ℕ} (j : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) :
    lowPart j z ∈ jordanSub H n j := by
  rw [mem_jordanSub_pad]
  intro t ht
  rw [pad_lowPart, ite_eq_right (show ¬ t < j by omega)]

/-- If `z` vanishes in the coordinates `> i + p`, then `(𝒥^{mk+p} z)_i` is a sum over `s < p` plus the
leading term `C(mk+p, p) B^{mk} z_{i+p}`. -/
theorem pad_pow_split' (B : H →L[ℂ] H) (n : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (p mk i : ℕ)
    (hz : ∀ t, i + p < t → pad z t = 0) :
    pad ((jordanOp B n ^ (mk + p)) z) i =
      ∑ s ∈ Finset.range p, (((mk + p).choose s : ℕ) : ℂ) • (B ^ (mk + p - s)) (pad z (i + s)) +
        (((mk + p).choose p : ℕ) : ℂ) • (B ^ mk) (pad z (i + p)) := by
  rw [pad_jordanOp_pow]
  have hsub : Finset.range (p + 1) ⊆ Finset.range (mk + p + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hzero : ∀ s ∈ Finset.range (mk + p + 1), s ∉ Finset.range (p + 1) →
      (((mk + p).choose s : ℕ) : ℂ) • (B ^ (mk + p - s)) (pad z (i + s)) = 0 := by
    intro s _ hs'
    rw [Finset.mem_range, not_lt] at hs'
    rw [hz (i + s) (by omega), map_zero, smul_zero]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_range_succ, Nat.add_sub_cancel]

/-- If `z` vanishes in the coordinates `> j + p`, the normalized vectors
`(𝒥^{m_k+p} z − lowPart_j 𝒥^{m_k+p} z) / (C(m_k+p, p) ‖B^{m_k}‖)` are asymptotic to the vector with
the single coordinate `B^{m_k} z_{j+p} / ‖B^{m_k}‖` at `j`. -/
theorem high_sub_single_tendsto (B : H →L[ℂ] H) (n : ℕ) (z : PiLp 2 (fun _ : Fin n => H))
    (j p : ℕ) (hj : j < n) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hpos : ∀ k, 0 < ‖B ^ m k‖)
    (hz : ∀ t, j + p < t → pad z t = 0) :
    Tendsto (fun k => (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
        ((jordanOp B n ^ (m k + p)) z - lowPart j ((jordanOp B n ^ (m k + p)) z)) -
      singleAt ⟨j, hj⟩ ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z (j + p))))
      atTop (𝓝 0) := by
  apply tendsto_zero_of_pad
  intro t
  by_cases htj : t < j
  · have h0 : ∀ k, pad ((((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
        ((jordanOp B n ^ (m k + p)) z - lowPart j ((jordanOp B n ^ (m k + p)) z)) -
      singleAt ⟨j, hj⟩ ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z (j + p)))) t = 0 := by
      intro k
      rw [pad_sub, pad_smul, pad_sub, pad_lowPart, ite_eq_left htj, sub_self, smul_zero,
        pad_singleAt, ite_eq_right (show t ≠ j by omega), sub_zero]
    simp only [h0]
    exact tendsto_const_nhds
  · have hform : ∀ k, pad ((((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
        ((jordanOp B n ^ (m k + p)) z - lowPart j ((jordanOp B n ^ (m k + p)) z)) -
      singleAt ⟨j, hj⟩ ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z (j + p)))) t =
        ∑ s ∈ Finset.range p, (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
          ((((m k + p).choose s : ℕ) : ℂ) • (B ^ (m k + p - s)) (pad z (t + s))) := by
      intro k
      have hcp : ((m k + p).choose p : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hreal : (((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ * ((m k + p).choose p : ℝ) =
          (‖B ^ m k‖)⁻¹ := by
        rw [mul_inv, mul_comm _ (‖B ^ m k‖)⁻¹, mul_assoc, inv_mul_cancel₀ hcp, mul_one]
      have hscal : (((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) =
          (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) *
            (((m k + p).choose p : ℕ) : ℂ) := by
        rw [← hreal, Complex.ofReal_mul, Complex.ofReal_natCast]
      have hlead : (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
          ((((m k + p).choose p : ℕ) : ℂ) • (B ^ m k) (pad z (t + p))) =
          pad (singleAt ⟨j, hj⟩ ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z (j + p)))) t := by
        rw [pad_singleAt]
        rcases eq_or_lt_of_le (not_lt.mp htj) with h | h
        · subst h
          rw [ite_eq_left rfl, smul_smul, ← hscal]
        · rw [ite_eq_right (show t ≠ j by omega), hz (t + p) (by omega), map_zero, smul_zero,
            smul_zero]
      rw [pad_sub, pad_smul, pad_sub, pad_lowPart, ite_eq_right htj, sub_zero,
        pad_pow_split' B n z p (m k) t (fun t' ht' => hz t' (by omega)), smul_add, hlead,
        Finset.smul_sum]
      abel
    refine Tendsto.congr (fun k => (hform k).symm) ?_
    have h := tendsto_finsetSum (Finset.range p) (fun s hs =>
      term_tendsto B m hm hpos (Finset.mem_range.mp hs) (pad z (t + s)))
    rw [Finset.sum_const_zero] at h
    exact h

end Coord

section Scaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_pow_le_one {A : H →L[ℂ] H} (hA1 : ‖A‖ ≤ 1) (k : ℕ) : ‖A ^ k‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' A hk).trans (pow_le_one₀ (norm_nonneg A) hA1)

theorem smul_pow_eq (A : H →L[ℂ] H) (c : ℝ) (k : ℕ) :
    ((c : ℂ) • A) ^ k = (c : ℂ) ^ k • A ^ k :=
  smul_pow _ _ _

theorem norm_smul_pow {A : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ‖((c : ℂ) • A) ^ k‖ = c ^ k * ‖A ^ k‖ := by
  rw [smul_pow_eq, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc]

theorem re_inner_smul_pow (A : H →L[ℂ] H) (c : ℝ) (k : ℕ) (ξ ζ : H) :
    RCLike.re ⟪ζ, (((c : ℂ) • A) ^ k) ξ⟫_ℂ = c ^ k * RCLike.re ⟪ζ, (A ^ k) ξ⟫_ℂ := by
  have e : (((c : ℂ) • A) ^ k) ξ = (c ^ k : ℝ) • (A ^ k) ξ := by
    rw [smul_pow_eq, ← Complex.coe_smul, Complex.ofReal_pow]
    rfl
  rw [e, inner_smul_right_eq_smul, RCLike.smul_re]

theorem lat_smul_eq {A : H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) : Lat (c • A) = Lat A := by
  ext M
  constructor
  · exact DisjointProof.mem_Lat_of_mem_Lat_smul hc
  · intro hM
    refine ⟨hM.1, fun x hx => ?_⟩
    rw [smul_apply]
    exact M.smul_mem c (hM.2 x hx)

end Scaling

section Growth

variable {H K₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]

/-- The ratio bound `‖A^{m_ℓ + p − s}‖ ≤ R ‖A^{m_ℓ}‖` for `s ≤ N ≤ m_ℓ`. -/
theorem pow_ratio_bound {A : H →L[ℂ] H} (hA1 : ‖A‖ ≤ 1) {m : ℕ → ℕ} {N p : ℕ} {Cr : ℕ → ℝ}
    (hCr : ∀ s ℓ, s ≤ m ℓ → ‖A ^ (m ℓ - s)‖ / ‖A ^ m ℓ‖ ≤ Cr s) (hpos : ∀ ℓ, 0 < ‖A ^ m ℓ‖)
    {ℓ : ℕ} (hℓ : N ≤ m ℓ) {s : ℕ} (hs : s ≤ N) :
    ‖A ^ (m ℓ + p - s)‖ ≤ (1 + ∑ t ∈ Finset.range (N + 1), |Cr t|) * ‖A ^ m ℓ‖ := by
  have hsum : 0 ≤ ∑ t ∈ Finset.range (N + 1), |Cr t| :=
    Finset.sum_nonneg fun t _ => abs_nonneg _
  rcases le_or_gt s p with hsp | hsp
  · have e : m ℓ + p - s = (p - s) + m ℓ := by omega
    rw [e, pow_add]
    calc ‖A ^ (p - s) * A ^ m ℓ‖ ≤ ‖A ^ (p - s)‖ * ‖A ^ m ℓ‖ := norm_mul_le _ _
      _ ≤ 1 * ‖A ^ m ℓ‖ := mul_le_mul_of_nonneg_right (norm_pow_le_one hA1 _) (norm_nonneg _)
      _ ≤ (1 + ∑ t ∈ Finset.range (N + 1), |Cr t|) * ‖A ^ m ℓ‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have e : m ℓ + p - s = m ℓ - (s - p) := by omega
    rw [e]
    have h1 := hCr (s - p) ℓ (by omega)
    rw [div_le_iff₀ (hpos ℓ)] at h1
    have h2 : Cr (s - p) ≤ ∑ t ∈ Finset.range (N + 1), |Cr t| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |Cr t|)
        (fun t _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
    calc ‖A ^ (m ℓ - (s - p))‖ ≤ Cr (s - p) * ‖A ^ m ℓ‖ := h1
      _ ≤ (1 + ∑ t ∈ Finset.range (N + 1), |Cr t|) * ‖A ^ m ℓ‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The first coordinates of the normalized orbits tend to `0`:
`‖T₁^{m_ℓ+p} v‖ / (C(m_ℓ+p, p) c^{m_ℓ} ‖A^{m_ℓ}‖) → 0`. -/
theorem fst_tendsto {A : H →L[ℂ] H} (hA1 : ‖A‖ ≤ 1) (T₁ : K₁ →L[ℂ] K₁) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {C cs c : ℝ} {N : ℕ} (p : ℕ) (hc : 0 < c) (hcs : 0 ≤ cs)
    (hcsc : cs < c) (hpos : ∀ ℓ, 0 < ‖A ^ m ℓ‖)
    (hratio : ∀ s : ℕ, BddAbove {r : ℝ | ∃ ℓ, s ≤ m ℓ ∧ r = ‖A ^ (m ℓ - s)‖ / ‖A ^ m ℓ‖})
    (hgrowth : ∀ k : ℕ, N ≤ k →
      ‖T₁ ^ k‖ ≤ C * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖)
    (v : K₁) :
    Tendsto (fun ℓ => (((m ℓ + p).choose p : ℝ) * (c ^ m ℓ * ‖A ^ m ℓ‖))⁻¹ *
      ‖(T₁ ^ (m ℓ + p)) v‖) atTop (𝓝 0) := by
  choose Cr hCr using hratio
  have hCr' : ∀ s ℓ, s ≤ m ℓ → ‖A ^ (m ℓ - s)‖ / ‖A ^ m ℓ‖ ≤ Cr s :=
    fun s ℓ hs => hCr s ⟨ℓ, hs, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 + ∑ t ∈ Finset.range (N + 1), |Cr t| := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    have := Finset.sum_nonneg (s := Finset.range (N + 1)) fun t _ => abs_nonneg (Cr t)
    linarith
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C 0 := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; exact le_max_right _ _
  have hCC' : C ≤ C' := by rw [hC']; exact le_max_left _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = cs / c := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg hcs hc.le
  have hr1 : |r| < 1 := by
    rw [abs_of_nonneg hr0, hr, div_lt_one hc]
    exact hcsc
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C' * (((N + 1 : ℕ) : ℝ) * R) * ‖v‖ * c ^ p := ⟨_, rfl⟩
  have hmp : Tendsto (fun ℓ => m ℓ + p) atTop atTop :=
    tendsto_atTop_mono (fun ℓ => Nat.le_add_right (m ℓ) p) hm
  have hlim : Tendsto (fun ℓ => K * (((m ℓ + p : ℕ) : ℝ) ^ N * r ^ (m ℓ + p))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one N hr1).comp hmp).const_mul K
    rw [mul_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun ℓ => ?_) ?_ hlim
  · have hC : (0 : ℝ) < ((m ℓ + p).choose p : ℝ) := by
      have h := Nat.choose_pos (show p ≤ m ℓ + p by omega)
      exact_mod_cast h
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hC.le
      (mul_nonneg (pow_nonneg hc.le _) (norm_nonneg _)))) (norm_nonneg _)
  filter_upwards [hm.eventually_ge_atTop N] with ℓ hℓ
  have hMN : N ≤ m ℓ + p := by omega
  have hA : 0 < ‖A ^ m ℓ‖ := hpos ℓ
  have hcm : 0 < c ^ m ℓ := pow_pos hc _
  have hC1 : (1 : ℝ) ≤ ((m ℓ + p).choose p : ℝ) := by
    have h := Nat.choose_pos (show p ≤ m ℓ + p by omega)
    exact_mod_cast h
  -- the sum of the powers of `A`
  have hsumA : ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖ ≤
      ((N + 1 : ℕ) : ℝ) * (R * ‖A ^ m ℓ‖) := by
    calc ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖
        ≤ ∑ _s ∈ Finset.range (N + 1), R * ‖A ^ m ℓ‖ := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [hR]
          exact pow_ratio_bound hA1 hCr' hpos hℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
      _ = ((N + 1 : ℕ) : ℝ) * (R * ‖A ^ m ℓ‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the norm of `T₁^{m_ℓ+p}`
  have hnn : 0 ≤ ((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hcs _)
  have hsum0 : 0 ≤ ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖ :=
    Finset.sum_nonneg fun s _ => norm_nonneg _
  have hT : ‖T₁ ^ (m ℓ + p)‖ ≤ C' * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p)) *
      (((N + 1 : ℕ) : ℝ) * (R * ‖A ^ m ℓ‖)) := by
    have h1 := hgrowth _ hMN
    have h2 : C * ((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) *
        ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖ =
        C * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) *
          ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖) := by ring
    have h3 : C * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) *
          ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖) ≤
        C' * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) *
          ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖) :=
      mul_le_mul_of_nonneg_right hCC' (mul_nonneg hnn hsum0)
    have h4 : C' * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) *
          ∑ s ∈ Finset.range (N + 1), ‖A ^ (m ℓ + p - s)‖) ≤
        C' * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) *
          (((N + 1 : ℕ) : ℝ) * (R * ‖A ^ m ℓ‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumA hnn) hC'0
    have h5 : C' * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p) *
          (((N + 1 : ℕ) : ℝ) * (R * ‖A ^ m ℓ‖))) =
        C' * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p)) *
          (((N + 1 : ℕ) : ℝ) * (R * ‖A ^ m ℓ‖)) := by ring
    rw [← h5]
    exact h1.trans (h2.le.trans (h3.trans h4))
  -- conclude
  have hcsM : cs ^ (m ℓ + p) = r ^ (m ℓ + p) * (c ^ m ℓ * c ^ p) := by
    rw [hr, ← pow_add, ← mul_pow, div_mul_cancel₀ _ hc.ne']
  have key : ‖(T₁ ^ (m ℓ + p)) v‖ ≤
      K * (((m ℓ + p : ℕ) : ℝ) ^ N * r ^ (m ℓ + p)) * (c ^ m ℓ * ‖A ^ m ℓ‖) := by
    calc ‖(T₁ ^ (m ℓ + p)) v‖ ≤ ‖T₁ ^ (m ℓ + p)‖ * ‖v‖ := (T₁ ^ (m ℓ + p)).le_opNorm v
      _ ≤ (C' * (((m ℓ + p : ℕ) : ℝ) ^ N * cs ^ (m ℓ + p)) *
            (((N + 1 : ℕ) : ℝ) * (R * ‖A ^ m ℓ‖))) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hT (norm_nonneg v)
      _ = K * (((m ℓ + p : ℕ) : ℝ) ^ N * r ^ (m ℓ + p)) * (c ^ m ℓ * ‖A ^ m ℓ‖) := by
          rw [hK, hcsM]
          ring
  have hden : 0 < c ^ m ℓ * ‖A ^ m ℓ‖ := mul_pos hcm hA
  have hinv : (((m ℓ + p).choose p : ℝ) * (c ^ m ℓ * ‖A ^ m ℓ‖))⁻¹ ≤
      (c ^ m ℓ * ‖A ^ m ℓ‖)⁻¹ := by
    apply inv_anti₀ hden
    calc c ^ m ℓ * ‖A ^ m ℓ‖ = 1 * (c ^ m ℓ * ‖A ^ m ℓ‖) := (one_mul _).symm
      _ ≤ ((m ℓ + p).choose p : ℝ) * (c ^ m ℓ * ‖A ^ m ℓ‖) :=
          mul_le_mul_of_nonneg_right hC1 hden.le
  calc (((m ℓ + p).choose p : ℝ) * (c ^ m ℓ * ‖A ^ m ℓ‖))⁻¹ * ‖(T₁ ^ (m ℓ + p)) v‖
      ≤ (c ^ m ℓ * ‖A ^ m ℓ‖)⁻¹ * ‖(T₁ ^ (m ℓ + p)) v‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ ≤ (c ^ m ℓ * ‖A ^ m ℓ‖)⁻¹ *
          (K * (((m ℓ + p : ℕ) : ℝ) ^ N * r ^ (m ℓ + p)) * (c ^ m ℓ * ‖A ^ m ℓ‖)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hden.le)
    _ = K * (((m ℓ + p : ℕ) : ℝ) ^ N * r ^ (m ℓ + p)) := by
        rw [mul_comm (c ^ m ℓ * ‖A ^ m ℓ‖)⁻¹, mul_inv_cancel_right₀ hden.ne']

end Growth

end DisjointChain

end ISP
