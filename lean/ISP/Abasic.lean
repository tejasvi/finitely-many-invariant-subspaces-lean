import ISP.Spec9
import ISP.ThmAB

/-!
# Lemma 3.4 in general form, and the properties `PropsA5S` from primitive ones

* `ISP.abasic_gen` (Lemma 3.4, first sentence): let `A` be transitive on an infinite-dimensional `H`
  and a norm limit of nilpotent operators. Lemma 2.1(a) gives injectivity, dense range and the
  absence of eigenvectors of `A` and `A^*`. The units form an open set and a nilpotent operator on a
  nonzero space is not a unit, so `A` is not a unit. An injective operator with dense closed range is
  bijective, hence a unit; so `ran A` is not closed. `A^*` is injective (no eigenvector for `0`), so if
  it were onto it would be a unit, and so would be `A = (A^*)^*`.
* `ISP.abasic_qn_gen` (Lemma 3.4, the argument under (Q)): for `|z| ≥ 1/n` and `N_n^{d_n} = 0`, the
  operator `z − N_n` has the inverse `S = ∑_{k < d_n} N_n^k / z^{k+1}` with `‖S‖ ≤ R_n`, and
  `z − A = (z − N_n)(1 − S (A − N_n))` with `‖S (A − N_n)‖ ≤ 1/2`; so `z ∉ σ(A)`. Hence every point of
  `σ(A)` has modulus `< 1/n` for all `n`, and the spectral radius is `0`.
* `ISP.props_of_primitive_of`: `PropsA5S` from transitivity, the conclusion of Lemma 3.1, the bounded
  ratio of Lemma 3.3 and the approximation by nilpotent operators, with Corollary 3.2 (general form)
  as a hypothesis: Corollary 3.2 gives a WOT cluster point `W` with `Re ⟨W ξ, ζ⟩ ≥ 1/2`, so `W ≠ 0`,
  and Lemma 3.4 gives `0 ∈ σ(A)`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace AbasicProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem two_le_rank (hinf : ¬ FiniteDimensional ℂ H) : 2 ≤ Module.rank ℂ H :=
  le_trans Cardinal.ofNat_le_aleph0
    (not_lt.mp fun h => hinf (Module.rank_lt_aleph0_iff.mp h))

variable [CompleteSpace H]

/-- A norm limit of nilpotent operators on a nonzero space is not a unit: the units form an open
set, and a nilpotent unit would make `0 = 1`. -/
theorem not_isUnit_of_nilpotent_approx (hinf : ¬ FiniteDimensional ℂ H) {A : H →L[ℂ] H}
    (hnil : ∀ ε : ℝ, 0 < ε → ∃ (N : H →L[ℂ] H) (k : ℕ), N ^ k = 0 ∧ ‖A - N‖ < ε) :
    ¬ IsUnit A := by
  intro hA
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Units.isOpen A hA
  obtain ⟨N, k, hNk, hAN⟩ := hnil ε hε
  have hN : IsUnit N := hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hAN)
  have h0 : IsUnit (0 : H →L[ℂ] H) := by
    rw [← hNk]
    exact hN.pow k
  obtain ⟨v, hv⟩ := JordanProof.exists_ne_zero_of_not_finiteDimensional hinf
  have h01 : (0 : H →L[ℂ] H) = 1 := isUnit_zero_iff.mp h0
  have h := congrArg (fun F : H →L[ℂ] H => F v) h01
  rw [zero_apply, one_apply_eq_self] at h
  exact hv h.symm

/-- If `N^d = 0`, `1/m ≤ |z|`, `∑_{k < d} m^{k+1} ‖N^k‖ ≤ R` and `‖A − N‖ ≤ 1/(2R)`, then `z − A` is
invertible. -/
theorem isUnit_sub_of_approx {A N : H →L[ℂ] H} {d m : ℕ} {R : ℝ} {z : ℂ} (hm : 1 ≤ m)
    (hNd : N ^ d = 0) (hsum : ∑ k ∈ Finset.range d, (m : ℝ) ^ (k + 1) * ‖N ^ k‖ ≤ R)
    (hR : 0 < R) (hAN : ‖A - N‖ ≤ 1 / (2 * R)) (hz : 1 / (m : ℝ) ≤ ‖z‖) :
    IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzi : ‖z⁻¹‖ ≤ m := by
    rw [norm_inv]
    calc ‖z‖⁻¹ ≤ (1 / (m : ℝ))⁻¹ := inv_anti₀ (by positivity) hz
      _ = m := by rw [one_div, inv_inv]
  -- the inverse of `z − N`
  have hzN : algebraMap ℂ (H →L[ℂ] H) z - N = z • (1 - z⁻¹ • N) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have h1 : (1 - z⁻¹ • N) * ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i = 1 := by
    rw [mul_neg_geom_sum, smul_pow, hNd, smul_zero, sub_zero]
  have h2 : (∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i) * (1 - z⁻¹ • N) = 1 := by
    rw [geom_sum_mul_neg, smul_pow, hNd, smul_zero, sub_zero]
  have hS1 : (algebraMap ℂ (H →L[ℂ] H) z - N) *
      (z⁻¹ • ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i) = 1 := by
    rw [hzN, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, h1]
  have hS2 : (z⁻¹ • ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i) *
      (algebraMap ℂ (H →L[ℂ] H) z - N) = 1 := by
    rw [hzN, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, h2]
  have hunitN : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - N) :=
    isUnit_iff_exists.mpr ⟨_, hS1, hS2⟩
  -- the norm of the inverse
  have hS : ‖z⁻¹ • ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i‖ ≤ R := by
    calc ‖z⁻¹ • ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i‖
        = ‖z⁻¹‖ * ‖∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i‖ := norm_smul _ _
      _ ≤ ‖z⁻¹‖ * ∑ i ∈ Finset.range d, ‖(z⁻¹ • N) ^ i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ i ∈ Finset.range d, ‖z⁻¹‖ ^ (i + 1) * ‖N ^ i‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_pow, norm_smul, norm_pow, pow_succ]
          ring
      _ ≤ ∑ i ∈ Finset.range d, (m : ℝ) ^ (i + 1) * ‖N ^ i‖ :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzi _) (norm_nonneg _)
      _ ≤ R := hsum
  -- `z − A = (z − N)(1 − S (A − N))`
  have h2R : ‖A - N‖ * (2 * R) ≤ 1 := (le_div_iff₀ (by positivity)).mp hAN
  have hsmall : ‖(z⁻¹ • ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i) * (A - N)‖ < 1 := by
    have hk := mul_le_mul_of_nonneg_right hS (norm_nonneg (A - N))
    have hn := norm_mul_le (z⁻¹ • ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i) (A - N)
    linarith
  have hfac : algebraMap ℂ (H →L[ℂ] H) z - A = (algebraMap ℂ (H →L[ℂ] H) z - N) *
      (1 - (z⁻¹ • ∑ i ∈ Finset.range d, (z⁻¹ • N) ^ i) * (A - N)) := by
    rw [mul_sub, mul_one, ← mul_assoc, hS1, one_mul]
    abel
  rw [hfac]
  exact hunitN.mul (IsUnit.one_sub_of_norm_lt_one hsmall)

end AbasicProof

open AbasicProof in
/-- **Lemma 3.4**, general form, first sentence. -/
theorem abasic_gen : stmt_abasic_gen.{u} := by
  intro H _ _ _ A hinf htr hnil
  obtain ⟨hinj, hdense, heig, heig', -⟩ := lem_gaps_a H A htr (two_le_rank hinf)
  have hdense' : Dense (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact hdense
  have hnu : ¬ IsUnit A := not_isUnit_of_nilpotent_approx hinf hnil
  -- the range is not closed
  have hnc : ¬ IsClosed (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) := by
    intro hcl
    apply hnu
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    refine ⟨hinj, fun y => ?_⟩
    have hy : y ∈ (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) := by
      rw [← hcl.closure_eq, hdense'.closure_eq]
      exact Set.mem_univ y
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    exact ⟨x, hx⟩
  -- `A^*` is not onto
  have hns : ¬ Function.Surjective (ContinuousLinearMap.adjoint A) := by
    intro hsurj
    apply hnu
    have hinj' : Function.Injective (ContinuousLinearMap.adjoint A) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      exact heig' 0 x (by rw [hx, zero_smul])
    have h1 : IsUnit (ContinuousLinearMap.adjoint A) :=
      ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj', hsurj⟩
    rw [← ContinuousLinearMap.star_eq_adjoint] at h1
    exact isUnit_star.mp h1
  exact ⟨hinj, hdense', hnc, hnu, hns, heig, heig'⟩

open AbasicProof in
/-- **Lemma 3.4**, general form, the argument under (Q): `A` is quasinilpotent. -/
theorem abasic_qn_gen : stmt_abasic_qn_gen.{u} := by
  intro H _ _ _ A hap
  have hspec : ∀ z ∈ spectrum ℂ A, z = 0 := by
    intro z hz
    by_contra hz0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz0)
    obtain ⟨N, d, R, hNd, hsum, hR, hAN⟩ := hap (n + 1) (by omega)
    have hz' : 1 / ((n + 1 : ℕ) : ℝ) ≤ ‖z‖ := by
      rw [Nat.cast_add_one]
      exact hn.le
    exact spectrum.mem_iff.mp hz
      (isUnit_sub_of_approx (by omega) hNd hsum hR hAN hz')
  refine le_antisymm ?_ (zero_le ..)
  refine iSup₂_le fun z hz => ?_
  have hz0 : z = 0 := by
    rw [quasispectrum_eq_spectrum_union_zero] at hz
    rcases hz with hz | hz
    · exact hspec z hz
    · exact hz
  rw [hz0, nnnorm_zero, ENNReal.coe_zero]

open ThmABProof in
/-- `PropsA5S` from the primitive properties, with Corollary 3.2 (general form) as a hypothesis. -/
theorem props_of_primitive_of (hW : stmt_cor_W_gen.{0}) : stmt_props_of_primitive := by
  intro A htr hprim hnil
  obtain ⟨m, ξ, ζ, hm, hξ, hζ, hpers, hbdd⟩ := hprim
  obtain ⟨⟨W, hWc⟩, hall⟩ := hW ell2 A m ξ ζ hpers
  have hW0 : W ≠ 0 := by
    intro h0
    have h := (hall W hWc).1
    rw [h0, zero_apply, inner_zero_right, map_zero] at h
    norm_num at h
  have hnu : ¬ IsUnit A := (abasic_gen ell2 A ell2_not_finiteDimensional htr hnil).2.2.2.1
  exact ⟨htr, m, ξ, ζ, hm, hξ, hζ, hpers, ⟨W, hW0, hWc⟩, hbdd, hnu⟩

end ISP
