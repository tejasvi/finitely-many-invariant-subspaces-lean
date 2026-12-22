import ISP.Spec16

/-!
# Adjoint compatibility of the isometric embeddings `B ↦ B̂`

Every isometric unital algebra homomorphism `φ : B(K) →ₐ[ℂ] B(H)` between Hilbert spaces (with `K`
finite-dimensional Euclidean space `ℂ^d`) preserves adjoints: `φ(B)^* = φ(B^*)`.
1. Any contractive idempotent `P` on a Hilbert space is self-adjoint (`P^* = P`), since for
   `u = P x` and `v = y - P y`, `‖u‖ ≤ ‖u + t v‖` for all `t ∈ ℂ` forces `⟪u, v⟫ = 0`.
2. Hence `φ` maps every rank-one orthogonal projection `P_w` (`‖w‖ = 1`) to a self-adjoint operator.
3. For the standard orthonormal basis `(e_i)` of `ℂ^d`, the matrix units `E_{ij} v = ⟪e_j, v⟫ e_i`
   are `ℂ`-linear combinations of rank-one projections by polarization. Since `{B : φ(B)^* = φ(B^*)}`
   is a `ℂ`-subspace of `B(K)` containing every rank-one projection, it contains all of `B(K)`.
4. Applying this to `c.hat n` and the extension property (P4) gives `B̂^* (J_n b) = J_n (B^* b)`.
-/

namespace ISP

open scoped InnerProductSpace ComplexConjugate

namespace DistC4

/-! ### Contractive idempotents are self-adjoint -/

section ContractiveIdempotent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A contractive idempotent on a Hilbert space is self-adjoint. -/
theorem adjoint_eq_self_of_idempotent_contractive {P : H →L[ℂ] H} (hP2 : P * P = P)
    (hP1 : ‖P‖ ≤ 1) : ContinuousLinearMap.adjoint P = P := by
  have hortho : ∀ x y : H, ⟪P x, y - P y⟫_ℂ = 0 := by
    intro x y
    set u : H := P x
    set v : H := y - P y
    have hPu : P u = u := by
      have h := congrArg (fun T : H →L[ℂ] H => T x) hP2
      simpa only [mul_apply_eq_comp] using h
    have hPv : P v = 0 := by
      have h := congrArg (fun T : H →L[ℂ] H => T y) hP2
      simp only [mul_apply_eq_comp] at h
      rw [map_sub, h, sub_self]
    have hle : ∀ t : ℂ, ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 := fun t => by
      have hPt : P (u + t • v) = u := by
        rw [map_add, map_smul, hPu, hPv, smul_zero, add_zero]
      have hnorm : ‖u‖ ≤ ‖u + t • v‖ := by
        calc ‖u‖ = ‖P (u + t • v)‖ := by rw [hPt]
          _ ≤ ‖P‖ * ‖u + t • v‖ := P.le_opNorm _
          _ ≤ 1 * ‖u + t • v‖ := mul_le_mul_of_nonneg_right hP1 (norm_nonneg _)
          _ = ‖u + t • v‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    set α : ℂ := ⟪u, v⟫_ℂ
    set s : ℝ := ‖v‖ ^ 2 + 1
    have hs : 0 < s := by positivity
    set sInv : ℝ := s⁻¹
    let t : ℂ := -(sInv : ℂ) * conj α
    have h0 := hle t
    rw [norm_add_sq (𝕜 := ℂ) u (t • v), inner_smul_right, norm_smul] at h0
    have hmul : t * α = ((-(sInv * ‖α‖ ^ 2) : ℝ) : ℂ) := by
      show -(sInv : ℂ) * conj α * α = _
      rw [mul_assoc, Complex.conj_mul']
      push_cast
      ring
    have hre : RCLike.re (t * α) = -(sInv * ‖α‖ ^ 2) := by
      rw [hmul]
      exact Complex.ofReal_re _
    have ht : ‖t‖ = sInv * ‖α‖ := by
      show ‖-(sInv : ℂ) * conj α‖ = sInv * ‖α‖
      rw [norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le), Complex.norm_conj]
    rw [hre, ht] at h0
    have hsq : sInv ^ 2 * ‖α‖ ^ 2 * ‖v‖ ^ 2 ≤ sInv * ‖α‖ ^ 2 := by
      have h1 : ‖v‖ ^ 2 ≤ s := by linarith
      have h2 : sInv * ‖v‖ ^ 2 ≤ 1 := by
        rw [inv_mul_le_one₀ hs]
        exact h1
      calc sInv ^ 2 * ‖α‖ ^ 2 * ‖v‖ ^ 2 = (sInv * ‖α‖ ^ 2) * (sInv * ‖v‖ ^ 2) := by ring
        _ ≤ (sInv * ‖α‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = sInv * ‖α‖ ^ 2 := mul_one _
    have hα0 : sInv * ‖α‖ ^ 2 ≤ 0 := by nlinarith
    have hαsq : ‖α‖ ^ 2 ≤ 0 := by
      have h1 : s * (sInv * ‖α‖ ^ 2) ≤ s * 0 := mul_le_mul_of_nonneg_left hα0 hs.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_zero] at h1
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hαsq (sq_nonneg _)))
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪P x, y⟫_ℂ = ⟪P x, P y⟫_ℂ := by
    have h := hortho x y
    rw [inner_sub_right] at h
    exact sub_eq_zero.1 h
  have h2 : ⟪P y, x⟫_ℂ = ⟪P y, P x⟫_ℂ := by
    have h := hortho y x
    rw [inner_sub_right] at h
    exact sub_eq_zero.1 h
  have h3 : ⟪x, P y⟫_ℂ = ⟪P x, P y⟫_ℂ := by
    rw [← inner_conj_symm x (P y), h2, inner_conj_symm]
  rw [h1, h3]

end ContractiveIdempotent

/-! ### Rank-one projections, matrix units and polarization -/

section MatrixUnits

variable {d : ℕ}

abbrev ESp (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Rank-one operator `v ↦ ⟪w, v⟫ u`. -/
noncomputable def rank1 (u w : ESp d) : ESp d →L[ℂ] ESp d :=
  (innerSL ℂ w).smulRight u

theorem rank1_apply (u w v : ESp d) : rank1 u w v = ⟪w, v⟫_ℂ • u := rfl

theorem adjoint_rank1 (u w : ESp d) : ContinuousLinearMap.adjoint (rank1 u w) = rank1 w u := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rank1_apply, rank1_apply, inner_smul_left,
    inner_smul_right, mul_comm, inner_conj_symm]

theorem rank1_self_idem {w : ESp d} (hw : ‖w‖ = 1) : rank1 w w * rank1 w w = rank1 w w := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, rank1_apply, rank1_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hw]
  simp

theorem norm_rank1_self_le {w : ESp d} (hw : ‖w‖ = 1) : ‖rank1 w w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [rank1_apply, norm_smul, hw, mul_one, one_mul]
  calc ‖⟪w, v⟫_ℂ‖ ≤ ‖w‖ * ‖v‖ := norm_inner_le_norm w v
    _ = ‖v‖ := by rw [hw, one_mul]

/-- Standard basis vector `e_i` of `ℂ^d`. -/
noncomputable def stdBasis (i : Fin d) : ESp d := EuclideanSpace.single i (1 : ℂ)

/-- Matrix unit `E_{ij} v = ⟪e_j, v⟫ e_i`. -/
noncomputable def matUnit (i j : Fin d) : ESp d →L[ℂ] ESp d := rank1 (stdBasis i) (stdBasis j)

theorem norm_stdBasis (i : Fin d) : ‖stdBasis i‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin d)).1 i

theorem inner_stdBasis_ne {i j : Fin d} (hij : i ≠ j) : ⟪stdBasis i, stdBasis j⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin d)).2 hij

theorem inner_stdBasis_left (i : Fin d) (v : ESp d) : ⟪stdBasis i, v⟫_ℂ = v i := by
  rw [stdBasis, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem eq_sum_matUnit (B : ESp d →L[ℂ] ESp d) :
    B = ∑ i : Fin d, ∑ j : Fin d, ⟪stdBasis i, B (stdBasis j)⟫_ℂ • matUnit i j := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin d, v j • stdBasis j := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      stdBasis, EuclideanSpace.single, PiLp.ofLp_single]
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hjk
      rw [Pi.single_eq_of_ne hjk.symm, mul_zero]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hBv : B v = ∑ i : Fin d, ⟪stdBasis i, B v⟫_ℂ • stdBasis i := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      stdBasis, EuclideanSpace.single, PiLp.ofLp_single]
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, mul_one, EuclideanSpace.inner_single_left, map_one, one_mul]
    · intro i _ hik
      rw [Pi.single_eq_of_ne hik.symm, mul_zero]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  rw [hBv]
  simp only [sum_apply, smul_apply, matUnit, rank1_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪stdBasis i, B v⟫_ℂ = ∑ j : Fin d, ⟪stdBasis i, B (stdBasis j)⟫_ℂ * ⟪stdBasis j, v⟫_ℂ := by
    conv_lhs => rw [hv]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    congr 1
    exact (inner_stdBasis_left j v).symm
  rw [h1, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

theorem norm_invSqrt2_add {i j : Fin d} (hij : i ≠ j) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis i + stdBasis j)‖ = 1 := by
  have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis i + stdBasis j)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_add_sq (𝕜 := ℂ), inner_stdBasis_ne hij, map_zero, mul_zero, add_zero, norm_stdBasis,
      norm_stdBasis, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

theorem norm_invSqrt2_add_I {i j : Fin d} (hij : i ≠ j) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis i + Complex.I • stdBasis j)‖ = 1 := by
  have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis i + Complex.I • stdBasis j)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_add_sq (𝕜 := ℂ), inner_smul_right, inner_stdBasis_ne hij, mul_zero, map_zero, mul_zero,
      add_zero, norm_stdBasis, norm_smul, Complex.norm_I, one_mul, norm_stdBasis, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

theorem two_mul_invSqrt2_sq : (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 := by
  rw [← Complex.ofReal_mul]
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h]
  push_cast
  norm_num

theorem polar_S1 (i j : Fin d) :
    let w1 : ESp d := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis i + stdBasis j)
    matUnit i j + matUnit j i = (2 : ℂ) • rank1 w1 w1 - matUnit i i - matUnit j j := by
  intro w1
  have h2r : (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 :=
    two_mul_invSqrt2_sq
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, sub_apply, smul_apply, matUnit, rank1_apply, w1, inner_smul_left,
    inner_add_left, Complex.conj_ofReal, smul_add, smul_smul]
  have hc : (2 : ℂ) * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis i, v⟫_ℂ +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis j, v⟫_ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      ⟪stdBasis i, v⟫_ℂ + ⟪stdBasis j, v⟫_ℂ := by
    calc (2 : ℂ) * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis i, v⟫_ℂ +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis j, v⟫_ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = ((2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            (⟪stdBasis i, v⟫_ℂ + ⟪stdBasis j, v⟫_ℂ) := by ring
      _ = ⟪stdBasis i, v⟫_ℂ + ⟪stdBasis j, v⟫_ℂ := by rw [h2r, one_mul]
  rw [hc]
  module

theorem polar_S2 (i j : Fin d) :
    let w2 : ESp d := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis i + Complex.I • stdBasis j)
    Complex.I • matUnit j i - Complex.I • matUnit i j =
      (2 : ℂ) • rank1 w2 w2 - matUnit i i - matUnit j j := by
  intro w2
  have h2r : (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 :=
    two_mul_invSqrt2_sq
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [sub_apply, smul_apply, matUnit, rank1_apply, w2, inner_smul_left, inner_add_left,
    map_mul, Complex.conj_ofReal, Complex.conj_I, smul_add, smul_smul]
  have hc1 : (2 : ℂ) * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis i, v⟫_ℂ +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -Complex.I * ⟪stdBasis j, v⟫_ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      ⟪stdBasis i, v⟫_ℂ - Complex.I * ⟪stdBasis j, v⟫_ℂ := by
    calc (2 : ℂ) * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis i, v⟫_ℂ +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -Complex.I * ⟪stdBasis j, v⟫_ℂ) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = ((2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            (⟪stdBasis i, v⟫_ℂ - Complex.I * ⟪stdBasis j, v⟫_ℂ) := by ring
      _ = ⟪stdBasis i, v⟫_ℂ - Complex.I * ⟪stdBasis j, v⟫_ℂ := by rw [h2r, one_mul]
  have hc2 : (2 : ℂ) * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis i, v⟫_ℂ +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -Complex.I * ⟪stdBasis j, v⟫_ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)) =
      Complex.I * ⟪stdBasis i, v⟫_ℂ + ⟪stdBasis j, v⟫_ℂ := by
    calc (2 : ℂ) * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪stdBasis i, v⟫_ℂ +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -Complex.I * ⟪stdBasis j, v⟫_ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I))
        = ((2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            (Complex.I * ⟪stdBasis i, v⟫_ℂ - (Complex.I * Complex.I) * ⟪stdBasis j, v⟫_ℂ) := by ring
      _ = Complex.I * ⟪stdBasis i, v⟫_ℂ + ⟪stdBasis j, v⟫_ℂ := by
          rw [h2r, Complex.I_mul_I]
          ring
  rw [hc1, hc2]
  module

theorem polar_matUnit (i j : Fin d) :
    matUnit i j = (2 : ℂ)⁻¹ • (matUnit i j + matUnit j i) +
      (Complex.I * (2 : ℂ)⁻¹) • (Complex.I • matUnit j i - Complex.I • matUnit i j) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, sub_apply, smul_apply, smul_add, smul_sub, smul_smul]
  have hI : Complex.I * (2 : ℂ)⁻¹ * Complex.I = -(2 : ℂ)⁻¹ := by
    calc Complex.I * (2 : ℂ)⁻¹ * Complex.I = (Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
      _ = -(2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
  rw [hI]
  module

/-- An isometric unital algebra homomorphism `B(ℂ^d) →ₐ[ℂ] B(H)` preserves adjoints of rank-one
orthogonal projections. -/
theorem algHom_adjoint_rank1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (φ : (ESp d →L[ℂ] ESp d) →ₐ[ℂ] (H →L[ℂ] H)) (hiso : ∀ B, ‖φ B‖ = ‖B‖)
    {w : ESp d} (hw : ‖w‖ = 1) :
    ContinuousLinearMap.adjoint (φ (rank1 w w)) = φ (ContinuousLinearMap.adjoint (rank1 w w)) := by
  have hφmul : ∀ A B, φ (A * B) = φ A * φ B := φ.map_mul'
  rw [adjoint_rank1]
  refine adjoint_eq_self_of_idempotent_contractive ?_ ?_
  · rw [← hφmul, rank1_self_idem hw]
  · rw [hiso]
    exact norm_rank1_self_le hw

/-- An isometric unital algebra homomorphism `B(ℂ^d) →ₐ[ℂ] B(H)` preserves adjoints of matrix units. -/
theorem algHom_adjoint_matUnit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (φ : (ESp d →L[ℂ] ESp d) →ₐ[ℂ] (H →L[ℂ] H)) (hiso : ∀ B, ‖φ B‖ = ‖B‖)
    (i j : Fin d) :
    ContinuousLinearMap.adjoint (φ (matUnit i j)) =
      φ (ContinuousLinearMap.adjoint (matUnit i j)) := by
  have hφadd : ∀ A B, φ (A + B) = φ A + φ B := φ.map_add'
  have hφsub : ∀ A B, φ (A - B) = φ A - φ B := fun A B => φ.toLinearMap.map_sub A B
  have hφsm : ∀ (c : ℂ) (A : ESp d →L[ℂ] ESp d), φ (c • A) = c • φ A :=
    fun c A => φ.toLinearMap.map_smul c A
  have hadd : ∀ {X Y}, ContinuousLinearMap.adjoint (φ X) = φ (ContinuousLinearMap.adjoint X) →
      ContinuousLinearMap.adjoint (φ Y) = φ (ContinuousLinearMap.adjoint Y) →
      ContinuousLinearMap.adjoint (φ (X + Y)) = φ (ContinuousLinearMap.adjoint (X + Y)) := by
    intro X Y hX hY
    rw [hφadd, ContinuousLinearMap.adjoint.map_add, ContinuousLinearMap.adjoint.map_add, hφadd,
      hX, hY]
  have hsub : ∀ {X Y}, ContinuousLinearMap.adjoint (φ X) = φ (ContinuousLinearMap.adjoint X) →
      ContinuousLinearMap.adjoint (φ Y) = φ (ContinuousLinearMap.adjoint Y) →
      ContinuousLinearMap.adjoint (φ (X - Y)) = φ (ContinuousLinearMap.adjoint (X - Y)) := by
    intro X Y hX hY
    rw [hφsub, ContinuousLinearMap.adjoint.map_sub, ContinuousLinearMap.adjoint.map_sub, hφsub,
      hX, hY]
  have hsmul : ∀ (a : ℂ) {X},
      ContinuousLinearMap.adjoint (φ X) = φ (ContinuousLinearMap.adjoint X) →
      ContinuousLinearMap.adjoint (φ (a • X)) = φ (ContinuousLinearMap.adjoint (a • X)) := by
    intro a X hX
    rw [hφsm, ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint.map_smulₛₗ,
      hφsm, hX]
  by_cases hij : i = j
  · subst hij
    exact algHom_adjoint_rank1 φ hiso (norm_stdBasis i)
  · have hP1 : ContinuousLinearMap.adjoint (φ (matUnit i j + matUnit j i)) =
        φ (ContinuousLinearMap.adjoint (matUnit i j + matUnit j i)) := by
      rw [polar_S1 i j]
      exact hsub (hsub (hsmul 2 (algHom_adjoint_rank1 φ hiso (norm_invSqrt2_add hij)))
        (algHom_adjoint_rank1 φ hiso (norm_stdBasis i)))
        (algHom_adjoint_rank1 φ hiso (norm_stdBasis j))
    have hP2 : ContinuousLinearMap.adjoint (φ (Complex.I • matUnit j i - Complex.I • matUnit i j)) =
        φ (ContinuousLinearMap.adjoint (Complex.I • matUnit j i - Complex.I • matUnit i j)) := by
      rw [polar_S2 i j]
      exact hsub (hsub (hsmul 2 (algHom_adjoint_rank1 φ hiso (norm_invSqrt2_add_I hij)))
        (algHom_adjoint_rank1 φ hiso (norm_stdBasis i)))
        (algHom_adjoint_rank1 φ hiso (norm_stdBasis j))
    rw [polar_matUnit i j]
    exact hadd (hsmul _ hP1) (hsmul _ hP2)

theorem sum_commute {α β ι : Type*} [AddCommMonoid α] [AddCommMonoid β] (g : α → β)
    (hg0 : g 0 = 0) (hgadd : ∀ x y, g (x + y) = g x + g y) (s : Finset ι) (f : ι → α) :
    g (∑ i ∈ s, f i) = ∑ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hgadd, ih]

theorem adjoint_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (f : ι → E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (∑ i ∈ s, f i) = ∑ i ∈ s, ContinuousLinearMap.adjoint (f i) :=
  sum_commute (ContinuousLinearMap.adjoint : (E →L[ℂ] E) → (E →L[ℂ] E))
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).map_zero
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).map_add s f

theorem algHom_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (φ : (ESp d →L[ℂ] ESp d) →ₐ[ℂ] (H →L[ℂ] H)) {ι : Type*} (s : Finset ι)
    (f : ι → ESp d →L[ℂ] ESp d) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) :=
  sum_commute φ φ.map_zero' φ.map_add' s f

/-- An isometric unital algebra homomorphism `B(ℂ^d) →ₐ[ℂ] B(H)` preserves adjoints. -/
theorem algHom_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : (ESp d →L[ℂ] ESp d) →ₐ[ℂ] (H →L[ℂ] H)) (hiso : ∀ B, ‖φ B‖ = ‖B‖) (B : ESp d →L[ℂ] ESp d) :
    ContinuousLinearMap.adjoint (φ B) = φ (ContinuousLinearMap.adjoint B) := by
  have hφsm : ∀ (c : ℂ) (A : ESp d →L[ℂ] ESp d), φ (c • A) = c • φ A :=
    fun c A => φ.toLinearMap.map_smul c A
  rw [eq_sum_matUnit B, algHom_sum, adjoint_sum, adjoint_sum, algHom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algHom_sum, adjoint_sum, adjoint_sum, algHom_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hφsm, ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint.map_smulₛₗ,
    hφsm, algHom_adjoint_matUnit φ hiso i j]

end MatrixUnits

end DistC4

/-- The extensions `B ↦ B̂` of (P4) are compatible with adjoints on `K_n`. -/
theorem hat_star : stmt_hat_star := by
  intro c hc n hn B b
  have hhat := hc.2.2.2.2.2.2.2.1 n hn
  have hadj : ContinuousLinearMap.adjoint (c.hat n B) = c.hat n (ContinuousLinearMap.adjoint B) :=
    DistC4.algHom_adjoint (c.hat n) (fun X => (hhat X).1) B
  rw [hadj]
  exact (hhat (ContinuousLinearMap.adjoint B)).2 b

end ISP
