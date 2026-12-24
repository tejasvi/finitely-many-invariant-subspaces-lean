import FinInv.SpecQ81
import FinInv.Base0A

/-!
# Small polynomials from a peak polynomial

`small_of_peak : stmt_small_of_peak` and `peak_of_disc : stmt_peak_of_disc` (`FinInv/SpecQ81.lean`), and `peak_of_real`:
for a bounded set of real numbers a polynomial peaks at every point.

Let `h(a) = 1` and `|h| < 1` on `Σ ∖ {a}`. For `p` with `p(a) = 0` the polynomial `q = p (1 - (1 - h^j)^m)` satisfies
`q ≡ p` modulo `(z - a)^m`. Near `a` it is small because `p` is; away from `a` it is small for large `j`, because
`|h| ≤ ϑ < 1` there. `uniform_small` is the form that is used in the construction: for `a = 0` and
polynomials `p` of degree less than `m` with bounded coefficients the numbers `∑ j |c_j|` of the
polynomials `q` are bounded.
-/

namespace FinInv.Q81

open Polynomial FinInv.Base0 ISP.Base41

/-- **A peak polynomial gives small polynomials.** -/
theorem small_of_peak : stmt_small_of_peak := by
  rintro Sig a hSig ⟨h, ha, hh⟩ m ε hε p hp
  -- `|p(z)| ≤ b |z - a|` on `Σ`
  obtain ⟨r, hr⟩ : X - C a ∣ p := dvd_iff_isRoot.2 hp
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ Sig, ‖r.eval z‖ ≤ b := by
    obtain ⟨b, hb⟩ := hSig.exists_bound_of_continuousOn r.continuous.continuousOn
    exact ⟨max b 0, le_max_right _ _, fun z hz => (hb z hz).trans (le_max_left _ _)⟩
  have hpz : ∀ z ∈ Sig, ‖p.eval z‖ ≤ b * ‖z - a‖ := fun z hz => by
    rw [hr, eval_mul, norm_mul, eval_sub, eval_X, eval_C, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ Sig, ‖z - a‖ ≤ R := by
    obtain ⟨R, hR⟩ := hSig.exists_bound_of_continuousOn (f := fun z : ℂ => z - a) (by fun_prop)
    exact ⟨max R 0, le_max_right _ _, fun z hz => (hR z hz).trans (le_max_left _ _)⟩
  have hh1 : ∀ z ∈ Sig, ‖h.eval z‖ ≤ 1 := fun z hz => by
    by_cases hza : z = a
    · rw [hza, ha, norm_one]
    · exact (hh z hz hza).le
  set η : ℝ := ε / ((b + 1) * (1 + 2 ^ m)) with hη
  have hη0 : 0 < η := by positivity
  have hbη : b * η * (1 + 2 ^ m) ≤ ε := by
    have h1 : b * (ε / ((b + 1) * (1 + 2 ^ m))) * (1 + 2 ^ m) = ε * (b / (b + 1)) := by field_simp
    rw [hη, h1]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  -- a bound away from `a`
  obtain ⟨ϑ, hϑ0, hϑ1, hϑ⟩ : ∃ ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ z ∈ Sig, η ≤ ‖z - a‖ → ‖h.eval z‖ ≤ ϑ := by
    have hc : IsCompact (Sig ∩ {z | η ≤ ‖z - a‖}) :=
      hSig.inter_right (isClosed_le continuous_const (by fun_prop))
    rcases (Sig ∩ {z | η ≤ ‖z - a‖}).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun z hz hz' => (Set.eq_empty_iff_forall_notMem.1 he z ⟨hz, hz'⟩).elim⟩
    · obtain ⟨z₁, hz₁, hmax⟩ := hc.exists_isMaxOn hne (f := fun z => ‖h.eval z‖) h.continuous.norm.continuousOn
      refine ⟨‖h.eval z₁‖, norm_nonneg _, hh z₁ hz₁.1 fun h1 => ?_, fun z hz hz' => hmax ⟨hz, hz'⟩⟩
      have h2 : η ≤ ‖z₁ - a‖ := hz₁.2
      rw [h1, sub_self, norm_zero] at h2
      exact not_lt.2 h2 hη0
  obtain ⟨j, hj⟩ : ∃ j : ℕ, b * R * ((1 + ϑ ^ j) ^ m - 1) ≤ ε := by
    have h1 : Filter.Tendsto (fun j : ℕ => b * R * ((1 + ϑ ^ j) ^ m - 1)) Filter.atTop
        (nhds (b * R * ((1 + 0) ^ m - 1))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).const_add 1).pow m |>.sub_const 1).const_mul (b * R)
    rw [add_zero, one_pow, sub_self, mul_zero] at h1
    exact ((tendsto_order.1 h1).2 ε hε).exists.imp fun _ h => h.le
  refine ⟨p * (1 - (1 - h ^ j) ^ m), ?_, fun z hz => ?_⟩
  · have h1 : X - C a ∣ 1 - h ^ j := dvd_iff_isRoot.2 (by
      rw [IsRoot, eval_sub, eval_one, eval_pow, ha, one_pow, sub_self])
    have h2 : p * (1 - (1 - h ^ j) ^ m) - p = (1 - h ^ j) ^ m * -p := by ring
    rw [h2]
    exact (pow_dvd_pow_of_dvd h1 m).mul_right _
  · have h0 : (p * (1 - (1 - h ^ j) ^ m)).eval z = p.eval z * (1 - (1 - h.eval z ^ j) ^ m) := by
      simp only [eval_mul, eval_sub, eval_one, eval_pow]
    rw [h0, norm_mul]
    rcases lt_or_ge ‖z - a‖ η with hzη | hzη
    · have h1 : ‖1 - (1 - h.eval z ^ j) ^ m‖ ≤ 1 + 2 ^ m := by
        have h2 : ‖1 - h.eval z ^ j‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_pow]
          linarith [pow_le_one₀ (n := j) (norm_nonneg _) (hh1 z hz)]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow]
        linarith [pow_le_pow_left₀ (norm_nonneg _) h2 m]
      exact (mul_le_mul ((hpz z hz).trans (mul_le_mul_of_nonneg_left hzη.le hb0)) h1 (norm_nonneg _)
        (by positivity)).trans hbη
    · have h2 : ‖1 - (1 - h.eval z ^ j) ^ m‖ ≤ (1 + ϑ ^ j) ^ m - 1 := by
        refine (norm_one_sub_pow_sub_le _ m).trans ?_
        have h3 : ‖h.eval z ^ j‖ ≤ ϑ ^ j := by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hϑ z hz hzη) j
        linarith [pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖h.eval z ^ j‖ ≤ 1 + ϑ ^ j) m]
      exact (mul_le_mul ((hpz z hz).trans (mul_le_mul_of_nonneg_left (hR z hz) hb0)) h2 (norm_nonneg _)
        (by positivity)).trans hj

/-- **A disc with `a` on its boundary.** -/
theorem peak_of_disc : stmt_peak_of_disc := by
  intro Sig a z₀ haz hS
  have hne : a - z₀ ≠ 0 := sub_ne_zero.2 haz
  -- `h(z) = (1 + (z - z₀)/(a - z₀)) / 2`
  refine ⟨C (1 / 2 : ℂ) * (1 + C (a - z₀)⁻¹ * (X - C z₀)), ?_, fun z hz hza => ?_⟩
  · simp only [eval_mul, eval_C, eval_add, eval_one, eval_sub, eval_X]
    rw [inv_mul_cancel₀ hne]
    norm_num
  · simp only [eval_mul, eval_C, eval_add, eval_one, eval_sub, eval_X]
    set u := (a - z₀)⁻¹ * (z - z₀) with hu
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hne), mul_one]
      exact hS z hz
    have hune : u ≠ 1 := fun h => hza (by
      have h1 : z - z₀ = a - z₀ := by
        rw [hu, inv_mul_eq_iff_eq_mul₀ hne, mul_one] at h
        exact h
      exact sub_left_inj.1 h1)
    -- `|1 + u| < 2` if `|u| ≤ 1`, `u ≠ 1`
    have h1 : ‖1 + u‖ < 2 := by
      refine lt_of_le_of_ne ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) fun h => hune ?_
      have h2 : ‖(1 : ℂ) + u‖ ^ 2 = 4 := by rw [h]; norm_num
      have h3 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2 h3
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at h2
      have h4 : u.re = 1 := by nlinarith [sq_nonneg (u.re - 1), sq_nonneg u.im]
      have h5 : u.im = 0 := by nlinarith [sq_nonneg u.im]
      exact Complex.ext h4 h5
    rw [norm_mul]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]
    linarith

/-- **Real sets.** For a bounded set of real numbers a polynomial peaks at every point. -/
theorem peak_of_real {S : Set ℝ} (hS : Bornology.IsBounded S) (a : ℝ) : PeakPoly (Complex.ofReal '' S) (a : ℂ) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall a
  set c : ℝ := 1 / (R ^ 2 + 1) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 - C (c : ℂ) * (X - C (a : ℂ)) ^ 2, by simp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hxa
  have hxa' : x - a ≠ 0 := fun h => hxa (by rw [sub_eq_zero.1 h])
  have h1 : |x - a| ≤ R := by
    have h2 := hR hx
    rwa [Metric.mem_closedBall, Real.dist_eq] at h2
  have h2 : (x - a) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : 0 < (x - a) ^ 2 := by positivity
  have h4 : c * (x - a) ^ 2 < 1 := by
    rw [hc, one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have h5 : (1 - C (c : ℂ) * (X - C (a : ℂ)) ^ 2 : ℂ[X]).eval (x : ℂ) = ((1 - c * (x - a) ^ 2 : ℝ) : ℂ) := by
    simp
  rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith [mul_pos hc0 h3]

/-- **Uniform bounds**, for `a = 0`. -/
theorem uniform_small {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (m : ℕ) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℂ[X], p.coeff 0 = 0 → (∀ i, m ≤ i → p.coeff i = 0) → (∀ i, ‖p.coeff i‖ ≤ c) →
      ∃ q : ℂ[X], X ^ m ∣ q - p ∧ (p = 0 → q = 0) ∧ wt q ≤ K ∧ ∀ z ∈ Sig, ‖q.eval z‖ ≤ ε := by
  set δ : ℝ := ε / (m * c + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : ∀ e : ℕ, ∃ s : ℂ[X], (e ≠ 0 → X ^ m ∣ s - X ^ e) ∧ ∀ z ∈ Sig, ‖s.eval z‖ ≤ δ := fun e => by
    rcases eq_or_ne e 0 with he | he
    · exact ⟨0, fun h => absurd he h, fun z _ => by rw [eval_zero, norm_zero]; exact hδ0.le⟩
    · obtain ⟨s, hs1, hs2⟩ := hJ m δ hδ0 (X ^ e) (by rw [eval_pow, eval_X, zero_pow he])
      exact ⟨s, fun _ => by rwa [C_0, sub_zero] at hs1, hs2⟩
  choose s hs1 hs2 using h1
  refine ⟨∑ e ∈ Finset.range m, c * wt (s e), Finset.sum_nonneg fun e _ => mul_nonneg hc (wt_nonneg _),
    fun p hp0 hpm hpc => ⟨∑ e ∈ Finset.range m, p.coeff e • s e, ?_, fun h => ?_, ?_, fun z hz => ?_⟩⟩
  · have h2 : p = ∑ e ∈ Finset.range m, p.coeff e • X ^ e := by
      ext i
      simp only [finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hi : i < m
      · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi)]
      · rw [Finset.sum_ite_eq, ite_eq_right fun h => hi (Finset.mem_range.1 h), hpm i (not_lt.1 hi)]
    have h3 : (∑ e ∈ Finset.range m, p.coeff e • s e) - p =
        ∑ e ∈ Finset.range m, (p.coeff e • s e - p.coeff e • X ^ e) := by
      rw [Finset.sum_sub_distrib, ← h2]
    rw [h3]
    refine Finset.dvd_sum fun e _ => ?_
    rw [← smul_sub]
    rcases eq_or_ne e 0 with he | he
    · rw [he, hp0, zero_smul]
      exact dvd_zero _
    · rw [smul_eq_C_mul]
      exact (hs1 e he).mul_left _
  · rw [h]
    simp
  · refine (wt_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [wt_smul]
    exact mul_le_mul_of_nonneg_right (hpc e) (wt_nonneg _)
  · rw [eval_finsetSum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => ?_ : _ ≤ ∑ _e ∈ Finset.range m, c * δ).trans ?_)
    · rw [eval_smul, smul_eq_mul, norm_mul]
      exact mul_le_mul (hpc e) (hs2 e z hz) (norm_nonneg _) hc
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hδ, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith

end FinInv.Q81
