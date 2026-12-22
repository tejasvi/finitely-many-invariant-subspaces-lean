import ISP.Spec8

/-!
# Spectral separation: auxiliary estimates

* If `a_k ≥ 0` and `a_k^{1/k} → 0`, then `C^k a_k → 0` for every `C ≥ 0`.
* If `V^k = G^k D^k` for all `k` and `‖D^k ι‖^{1/k} → 0`, then `C^k ‖V^k ι‖ → 0` for every `C ≥ 0`.
* **Two-point polynomials.** For a polynomial `q`, expanding `((1 − q) + q)^{2k−1} = 1` and splitting
  the binomial sum at `k` gives `X_k + Y_k = 1` with
  `X_k = ∑_{m<k} C(2k−1, m) (1 − q)^m q^{2k−1−m}` (divisible by `q^k`) and
  `Y_k = ∑_{k≤m<2k} C(2k−1, m) q^{2k−1−m} (1 − q)^m` (divisible by `(1 − q)^k`). With `U = (1 − q)(T)`,
  `W = q(T)` and `K = ‖U‖ + ‖W‖ + 1`, the operator norms satisfy `‖X_k(T) ι‖ ≤ (8K)^k ‖W^k ι‖` and
  `‖Y_k(T) ι‖ ≤ (8K)^k ‖U^k ι‖` for every `ι`.
* The operators leaving a subspace `M` invariant form a subalgebra.
-/

namespace ISP

open scoped InnerProductSpace
open Polynomial Filter Topology

namespace SpecSep

/-- If `a_k ≥ 0` and `a_k^{1/k} → 0`, then `C^k a_k → 0`. -/
theorem tendsto_pow_mul_of_root {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h : Tendsto (fun k : ℕ => a k ^ (1 / (k : ℝ))) atTop (𝓝 0)) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun k : ℕ => C ^ k * a k) atTop (𝓝 0) := by
  set δ : ℝ := 1 / (2 * (C + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hev : ∀ᶠ k : ℕ in atTop, a k ^ (1 / (k : ℝ)) < δ ∧ 1 ≤ k :=
    (h.eventually (gt_mem_nhds hδpos)).and (eventually_ge_atTop 1)
  refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (pow_nonneg hC k) (ha k)) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [hev] with k hk
  obtain ⟨hk1, hk2⟩ := hk
  have hk0 : k ≠ 0 := by omega
  have hb : 0 ≤ a k ^ (1 / (k : ℝ)) := Real.rpow_nonneg (ha k) _
  have hak : a k = (a k ^ (1 / (k : ℝ))) ^ k := by
    rw [one_div, Real.rpow_inv_natCast_pow (ha k) hk0]
  have h1 : a k ≤ δ ^ k := by
    rw [hak]
    exact pow_le_pow_left₀ hb hk1.le k
  have hCδ : C * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc C ^ k * a k ≤ C ^ k * δ ^ k := mul_le_mul_of_nonneg_left h1 (pow_nonneg hC k)
    _ = (C * δ) ^ k := (mul_pow C δ k).symm
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (mul_nonneg hC hδpos.le) hCδ k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem norm_pow_le_clm (a : E →L[ℂ] E) (n : ℕ) : ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' a hn

theorem norm_natCast_clm_le (n : ℕ) : ‖((n : ℕ) : E →L[ℂ] E)‖ ≤ n := by
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖((n : ℕ) : E →L[ℂ] E)‖ ≤ n * ‖(1 : E →L[ℂ] E)‖ := Nat.norm_cast_le n
    _ ≤ n * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    _ = n := mul_one _

/-- If `V^k = G^k D^k` and `‖D^k ι‖^{1/k} → 0`, then `C^k ‖V^k ι‖ → 0`. -/
theorem decay_transfer (D G V : E →L[ℂ] E) (ι : F →L[ℂ] E) (hV : ∀ k : ℕ, V ^ k = G ^ k * D ^ k)
    (hD : Tendsto (fun k : ℕ => ‖(D ^ k) ∘L ι‖ ^ (1 / (k : ℝ))) atTop (𝓝 0)) {C : ℝ}
    (hC : 0 ≤ C) :
    Tendsto (fun k : ℕ => C ^ k * ‖(V ^ k) ∘L ι‖) atTop (𝓝 0) := by
  have h1 := tendsto_pow_mul_of_root (fun k => norm_nonneg ((D ^ k) ∘L ι)) hD
    (mul_nonneg hC (norm_nonneg G))
  refine squeeze_zero (fun k => mul_nonneg (pow_nonneg hC k) (norm_nonneg _)) (fun k => ?_) h1
  calc C ^ k * ‖(V ^ k) ∘L ι‖ = C ^ k * ‖(G ^ k) ∘L ((D ^ k) ∘L ι)‖ := by
        rw [hV k, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ ≤ C ^ k * (‖G ^ k‖ * ‖(D ^ k) ∘L ι‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (pow_nonneg hC k)
    _ ≤ C ^ k * (‖G‖ ^ k * ‖(D ^ k) ∘L ι‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_pow_le_clm G k) (norm_nonneg _)) (pow_nonneg hC k)
    _ = (C * ‖G‖) ^ k * ‖(D ^ k) ∘L ι‖ := by ring

theorem norm_sum_mul_comp_le (s : Finset ℕ) (P : ℕ → E →L[ℂ] E) (Z : E →L[ℂ] E)
    (ι : F →L[ℂ] E) {B : ℝ} (hP : ∀ m ∈ s, ‖P m‖ ≤ B) :
    ‖(∑ m ∈ s, P m * Z) ∘L ι‖ ≤ s.card * B * ‖Z ∘L ι‖ := by
  rw [ContinuousLinearMap.finsetSum_comp]
  calc ‖∑ m ∈ s, (P m * Z) ∘L ι‖ ≤ ∑ m ∈ s, ‖(P m * Z) ∘L ι‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ s, B * ‖Z ∘L ι‖ := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hP m hm) (norm_nonneg _))
    _ = s.card * B * ‖Z ∘L ι‖ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem norm_term_le (U W : E →L[ℂ] E) {K : ℝ} (hK1 : 1 ≤ K) (hU : ‖U‖ ≤ K) (hW : ‖W‖ ≤ K)
    {k c a b : ℕ} (hc : c ≤ 2 ^ (2 * k - 1)) (hab : a + b ≤ k) :
    ‖((c : ℕ) : E →L[ℂ] E) * U ^ a * W ^ b‖ ≤ 4 ^ k * K ^ k := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have h1 : ‖((c : ℕ) : E →L[ℂ] E)‖ ≤ 4 ^ k := by
    refine (norm_natCast_clm_le c).trans ?_
    have h2 : (c : ℝ) ≤ 2 ^ (2 * k - 1) := by exact_mod_cast hc
    have h3 : (2 : ℝ) ^ (2 * k - 1) ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    linarith
  have hUa : ‖U ^ a‖ ≤ K ^ a :=
    (norm_pow_le_clm U a).trans (pow_le_pow_left₀ (norm_nonneg U) hU a)
  have hWb : ‖W ^ b‖ ≤ K ^ b :=
    (norm_pow_le_clm W b).trans (pow_le_pow_left₀ (norm_nonneg W) hW b)
  have hKab : K ^ a * K ^ b ≤ K ^ k := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hK1 hab
  have h4k : (0 : ℝ) ≤ 4 ^ k := by positivity
  calc ‖((c : ℕ) : E →L[ℂ] E) * U ^ a * W ^ b‖
      ≤ ‖((c : ℕ) : E →L[ℂ] E) * U ^ a‖ * ‖W ^ b‖ := norm_mul_le _ _
    _ ≤ (‖((c : ℕ) : E →L[ℂ] E)‖ * ‖U ^ a‖) * ‖W ^ b‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (4 ^ k * K ^ a) * K ^ b :=
        mul_le_mul (mul_le_mul h1 hUa (norm_nonneg _) h4k) hWb (norm_nonneg _)
          (mul_nonneg h4k (pow_nonneg hK0 a))
    _ = 4 ^ k * (K ^ a * K ^ b) := by ring
    _ ≤ 4 ^ k * K ^ k := mul_le_mul_of_nonneg_left hKab h4k

theorem bound_to_pow (k : ℕ) {K : ℝ} (hK : 0 ≤ K) : (k : ℝ) * (4 ^ k * K ^ k) ≤ (8 * K) ^ k := by
  have h1 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (k : ℝ) * (4 ^ k * K ^ k) ≤ 2 ^ k * (4 ^ k * K ^ k) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) (pow_nonneg hK k))
    _ = (8 * K) ^ k := by rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num

/-- `∑_{m<k} C(2k−1, m) U^m W^{2k−1−m}`. -/
noncomputable def xsum (U W : E →L[ℂ] E) (k : ℕ) : E →L[ℂ] E :=
  ∑ m ∈ Finset.range k, (((2 * k - 1).choose m : ℕ) : E →L[ℂ] E) * U ^ m * W ^ (2 * k - 1 - m)

/-- `∑_{k≤m<2k} C(2k−1, m) W^{2k−1−m} U^m`. -/
noncomputable def ysum (U W : E →L[ℂ] E) (k : ℕ) : E →L[ℂ] E :=
  ∑ m ∈ Finset.Ico k (2 * k), (((2 * k - 1).choose m : ℕ) : E →L[ℂ] E) * W ^ (2 * k - 1 - m) * U ^ m

theorem norm_xsum_comp_le (U W : E →L[ℂ] E) (ι : F →L[ℂ] E) {K : ℝ} (hK1 : 1 ≤ K)
    (hU : ‖U‖ ≤ K) (hW : ‖W‖ ≤ K) (k : ℕ) :
    ‖xsum U W k ∘L ι‖ ≤ (8 * K) ^ k * ‖(W ^ k) ∘L ι‖ := by
  have hrw : xsum U W k = ∑ m ∈ Finset.range k,
      ((((2 * k - 1).choose m : ℕ) : E →L[ℂ] E) * U ^ m * W ^ (k - 1 - m)) * W ^ k := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < k := Finset.mem_range.1 hm
    rw [mul_assoc _ (W ^ (k - 1 - m)), ← pow_add, show k - 1 - m + k = 2 * k - 1 - m by omega]
  rw [hrw]
  refine (norm_sum_mul_comp_le _ _ _ _ (B := 4 ^ k * K ^ k) fun m hm => ?_).trans ?_
  · have hm' : m < k := Finset.mem_range.1 hm
    exact norm_term_le U W hK1 hU hW (Nat.choose_le_two_pow _ _) (by omega)
  · rw [Finset.card_range]
    exact mul_le_mul_of_nonneg_right (bound_to_pow k (zero_le_one.trans hK1)) (norm_nonneg _)

theorem norm_ysum_comp_le (U W : E →L[ℂ] E) (ι : F →L[ℂ] E) {K : ℝ} (hK1 : 1 ≤ K)
    (hU : ‖U‖ ≤ K) (hW : ‖W‖ ≤ K) (k : ℕ) :
    ‖ysum U W k ∘L ι‖ ≤ (8 * K) ^ k * ‖(U ^ k) ∘L ι‖ := by
  have hrw : ysum U W k = ∑ m ∈ Finset.Ico k (2 * k),
      ((((2 * k - 1).choose m : ℕ) : E →L[ℂ] E) * W ^ (2 * k - 1 - m) * U ^ (m - k)) * U ^ k := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ico.1 hm
    rw [mul_assoc _ (U ^ (m - k)), ← pow_add, show m - k + k = m by omega]
  rw [hrw]
  refine (norm_sum_mul_comp_le _ _ _ _ (B := 4 ^ k * K ^ k) fun m hm => ?_).trans ?_
  · have hm' := Finset.mem_Ico.1 hm
    exact norm_term_le W U hK1 hW hU (Nat.choose_le_two_pow _ _) (by omega)
  · rw [Nat.card_Ico, show 2 * k - k = k by omega]
    exact mul_le_mul_of_nonneg_right (bound_to_pow k (zero_le_one.trans hK1)) (norm_nonneg _)

/-- `X_k = ∑_{m<k} C(2k−1, m) (1 − q)^m q^{2k−1−m}`. -/
noncomputable def xpoly (q : ℂ[X]) (k : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range k, (((2 * k - 1).choose m : ℕ) : ℂ[X]) * (1 - q) ^ m * q ^ (2 * k - 1 - m)

/-- `Y_k = ∑_{k≤m<2k} C(2k−1, m) q^{2k−1−m} (1 − q)^m`. -/
noncomputable def ypoly (q : ℂ[X]) (k : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.Ico k (2 * k), (((2 * k - 1).choose m : ℕ) : ℂ[X]) * q ^ (2 * k - 1 - m) * (1 - q) ^ m

theorem xpoly_add_ypoly (q : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) : xpoly q k + ypoly q k = 1 := by
  have h1 : ((1 - q) + q) ^ (2 * k - 1) = 1 := by rw [sub_add_cancel, one_pow]
  rw [add_pow, show 2 * k - 1 + 1 = 2 * k by omega,
    ← Finset.sum_range_add_sum_Ico _ (show k ≤ 2 * k by omega)] at h1
  have hA : xpoly q k = ∑ m ∈ Finset.range k,
      (1 - q) ^ m * q ^ (2 * k - 1 - m) * (((2 * k - 1).choose m : ℕ) : ℂ[X]) :=
    Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).trans (Nat.cast_comm _ _)
  have hB : ypoly q k = ∑ m ∈ Finset.Ico k (2 * k),
      (1 - q) ^ m * q ^ (2 * k - 1 - m) * (((2 * k - 1).choose m : ℕ) : ℂ[X]) :=
    Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).trans (by
      rw [mul_comm (q ^ (2 * k - 1 - m)) ((1 - q) ^ m), Nat.cast_comm])
  rw [hA, hB]
  exact h1

theorem aeval_xpoly (T : E →L[ℂ] E) (q : ℂ[X]) (k : ℕ) :
    aeval T (xpoly q k) = xsum (aeval T (1 - q)) (aeval T q) k := by
  simp only [xpoly, xsum, map_sum, map_mul, map_pow, map_natCast]

theorem aeval_ypoly (T : E →L[ℂ] E) (q : ℂ[X]) (k : ℕ) :
    aeval T (ypoly q k) = ysum (aeval T (1 - q)) (aeval T q) k := by
  simp only [ypoly, ysum, map_sum, map_mul, map_pow, map_natCast]

/-- The operators leaving `M` invariant. -/
def invSub (M : Submodule ℂ E) : Subalgebra ℂ (E →L[ℂ] E) where
  carrier := {A | ∀ v ∈ M, A v ∈ M}
  mul_mem' := fun ha hb v hv => ha _ (hb v hv)
  add_mem' := fun ha hb v hv => M.add_mem (ha v hv) (hb v hv)
  algebraMap_mem' := fun c v hv => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem c hv

end SpecSep

end ISP
