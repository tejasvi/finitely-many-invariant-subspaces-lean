import FinInv.Base0A

/-!
# Nilpotent matrices close to self-adjoint matrices

`exists_nil_near_selfadjoint` (in place of Step 1 of the proof of Lemma 4.3, `lem:nil`, of T. S. Tomar, "Operators with
finitely many invariant subspaces"): for every `η > 0` there are `n ≥ 1`, an operator `V` on `ℂⁿ` with `V^n = 0` and
`V^{n-1} ≠ 0`, and an orthonormal basis `f` of `ℂⁿ` with real numbers `h_i`, `|h_i| ≤ 1/2`, one of them equal to `1/2`,
such that `V` is within `η` of the operator with `f_i ↦ h_i f_i`.

* `hilV n`: the strictly lower triangular matrix with the entries `1 / (j - k)`, `j > k`.
* `norm_hilK_le`: **Hilbert's inequality** `‖(1 / (j - k))_{j ≠ k}‖ ≤ π`. For `j ≠ k` one has
  `2 π / (j - k) = ∫ i (t - π) e^{i (j - k) t} dt` over `[0, 2 π]`, and the integral is `0` for `j = k`. So the form of
  the matrix is an integral of `i (t - π)` against a product of two trigonometric polynomials, whose square integrals
  are `2 π ‖x‖²` and `2 π ‖y‖²`.
* `le_norm_hilH`: the self-adjoint part of `hilV (2 m)` has norm at least a quarter of the harmonic sum `∑_{i < m}
  1/(i+1)`, by its form at the vector with all components `1`. So these norms are unbounded, while the distance of `hilV
  n` to its self-adjoint part stays at most `π / 2`; that this is so is well known. The matrix is divided by twice an
  eigenvalue of largest modulus.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial ISP.Base41 MeasureTheory

theorem smul_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : E →L[ℂ] E} {n : ℕ} (h : A ^ n = 0)
    (s : ℂ) : (s • A) ^ n = 0 := by
  rw [_root_.smul_pow, h, smul_zero]

/-- `ℂⁿ`. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- The operator of a matrix. -/
noncomputable def op {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Cn n →L[ℂ] Cn n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A

theorem op_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Cn n) (j : Fin n) : op A x j = ∑ k, A j k * x k := rfl

theorem inner_op {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x y : Cn n) :
    inner ℂ y (op A x) = ∑ j, ∑ k, (starRingEnd ℂ) (y j) * x k * A j k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_apply, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Strictly lower triangular matrices -/

section Lower

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ j k, j ≤ k → A j k = 0)
include hA

theorem op_pow_comp (l : ℕ) (x : Cn n) (j : Fin n) (hj : (j : ℕ) < l) : (op A ^ l) x j = 0 := by
  induction l generalizing j with
  | zero => omega
  | succ l ih =>
    rw [pow_succ_apply, op_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases le_or_gt j k with h | h
    · rw [hA j k h, zero_mul]
    · have : (k : ℕ) < j := h
      rw [ih k (by omega), mul_zero]

theorem op_pow_eq_zero : op A ^ n = 0 :=
  ContinuousLinearMap.ext fun x => PiLp.ext fun j => op_pow_comp hA n x j j.2

theorem op_pow_ne_zero (hn : 0 < n) (hA' : ∀ j k : Fin n, (j : ℕ) = k + 1 → A j k ≠ 0) :
    ∃ v, (op A ^ (n - 1)) v ≠ 0 := by
  let e : Cn n := EuclideanSpace.single ⟨0, hn⟩ 1
  have key : ∀ l (hl : l < n), (op A ^ l) e ⟨l, hl⟩ ≠ 0 := by
    intro l
    induction l with
    | zero =>
      intro hl
      change e ⟨0, hl⟩ ≠ 0
      simp [e]
    | succ l ih =>
      intro hl
      rw [pow_succ_apply, op_apply, Finset.sum_eq_single ⟨l, by omega⟩]
      · exact mul_ne_zero (hA' _ _ rfl) (ih (by omega))
      · intro k _ hk
        rcases le_or_gt (⟨l + 1, hl⟩ : Fin n) k with h | h
        · rw [hA _ k h, zero_mul]
        · have h1 : (k : ℕ) < l + 1 := h
          have h2 : (k : ℕ) ≠ l := fun e => hk (Fin.ext e)
          rw [op_pow_comp hA l e k (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  refine ⟨e, fun h => key (n - 1) (by omega) ?_⟩
  rw [h]
  rfl

end Lower

/-! ### Hilbert's inequality -/

/-- The entries `1 / (j - k)` for `j > k`. -/
noncomputable def hilV (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun j k => if k < j then ((j : ℂ) - k)⁻¹ else 0

/-- The entries `1 / (j - k)` for `j ≠ k`. -/
noncomputable def hilK (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun j k => if j = k then 0 else ((j : ℂ) - k)⁻¹

theorem hilV_sub (n : ℕ) : hilV n - (hilV n).conjTranspose = hilK n := by
  ext j k
  rw [Matrix.sub_apply, Matrix.conjTranspose_apply]
  unfold hilV hilK
  rcases lt_trichotomy j k with h | h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, ite_eq_right h.ne, zero_sub]
    simp only [RCLike.star_def, map_inv₀, map_sub, Complex.conj_natCast]
    rw [← inv_neg, neg_sub]
  · rw [h]
    simp
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne']
    simp

/-- `e^{i a t}` for an integer `a ≠ 0` has integral `0` over `[0, 2 π]`. -/
theorem integral_exp_int {a : ℤ} (ha : a ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * a * t) = 0 := by
  have hc : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 ha)
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.exp (Complex.I * a * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I a]
    congr 1
    push_cast
    ring
  rw [h1]
  simp

theorem integral_phase_int {a : ℤ} (ha : a ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.I * ((t : ℂ) - Real.pi) * Complex.exp (Complex.I * a * t) =
      2 * Real.pi * (a : ℂ)⁻¹ := by
  have hac : (a : ℂ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt
      (fun t : ℝ => ((t : ℂ) - Real.pi) * (a : ℂ)⁻¹ * Complex.exp (Complex.I * a * t) +
        Complex.I * ((a : ℂ) ^ 2)⁻¹ * Complex.exp (Complex.I * a * t))
      (Complex.I * ((t : ℂ) - Real.pi) * Complex.exp (Complex.I * a * t)) t := fun t _ => by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * a * t))
        (Complex.exp (Complex.I * a * t) * (Complex.I * a * 1)) t := (h0.const_mul (Complex.I * a)).cexp
    have h2 : HasDerivAt (fun t : ℝ => ((t : ℂ) - Real.pi) * (a : ℂ)⁻¹) (1 * (a : ℂ)⁻¹) t :=
      (h0.sub_const (Real.pi : ℂ)).mul_const (a : ℂ)⁻¹
    convert (h2.mul h1).add (h1.const_mul (Complex.I * ((a : ℂ) ^ 2)⁻¹)) using 1
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : Complex.exp (Complex.I * a * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I a]
    congr 1
    push_cast
    ring
  rw [h1]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  ring

theorem integral_phase_zero :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.I * ((t : ℂ) - Real.pi) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * t) = 0 := by
  have h1 : (fun t : ℝ => Complex.I * ((t : ℂ) - Real.pi) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * t)) =
      fun t : ℝ => Complex.I * ((t - Real.pi : ℝ) : ℂ) := by
    funext t
    simp
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
    intervalIntegral.integral_const]
  have : ((2 * Real.pi) ^ 2 - 0 ^ 2) / 2 - (2 * Real.pi - 0) • Real.pi = 0 := by
    rw [smul_eq_mul]
    ring
  rw [this]
  simp

section Trig

variable {n : ℕ}

/-- The trigonometric polynomial `∑_k x_k e^{-i k t}`. -/
noncomputable def trig (x : Cn n) (t : ℝ) : ℂ := ∑ k, x k * Complex.exp (-(Complex.I * (k : ℕ) * t))

theorem continuous_trig (x : Cn n) : Continuous (trig x) := by
  unfold trig
  fun_prop

theorem conj_trig_mul (x y : Cn n) (t : ℝ) : (starRingEnd ℂ) (trig y t) * trig x t =
    ∑ j, ∑ k, (starRingEnd ℂ) (y j) * x k * Complex.exp (Complex.I * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * t) := by
  rw [trig, trig, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have h1 : (starRingEnd ℂ) (-(Complex.I * (j : ℕ) * t)) = Complex.I * (j : ℕ) * t := by
    simp
  rw [h1, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The integral of `φ` against the product of two trigonometric polynomials. -/
theorem integral_mul_trig {φ : ℝ → ℂ} (hφ : Continuous φ) (x y : Cn n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), φ t * ((starRingEnd ℂ) (trig y t) * trig x t) =
      ∑ j, ∑ k, (starRingEnd ℂ) (y j) * x k * ∫ t in (0 : ℝ)..(2 * Real.pi),
        φ t * Complex.exp (Complex.I * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * t) := by
  have hc : ∀ j k : Fin n, Continuous fun t : ℝ => (starRingEnd ℂ) (y j) * x k *
      (φ t * Complex.exp (Complex.I * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * t)) := fun j k => by fun_prop
  have h1 : ∀ t, φ t * ((starRingEnd ℂ) (trig y t) * trig x t) = ∑ j, ∑ k, (starRingEnd ℂ) (y j) * x k *
      (φ t * Complex.exp (Complex.I * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * t)) := fun t => by
    rw [conj_trig_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (continuous_finsetSum _ fun k _ => hc j k).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum fun k _ => (hc j k).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

theorem integral_norm_trig_sq (x : Cn n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖trig x t‖ ^ 2 = 2 * Real.pi * ‖x‖ ^ 2 := by
  have h1 := integral_mul_trig (φ := fun _ => 1) continuous_const x x
  have h2 : ∀ j k : Fin n, ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 : ℂ) * Complex.exp (Complex.I * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * t) =
        if j = k then 2 * (Real.pi : ℂ) else 0 := fun j k => by
    simp only [one_mul]
    split_ifs with h
    · rw [h, sub_self]
      simp
    · refine integral_exp_int fun e => h (Fin.ext ?_)
      omega
  simp only [h2] at h1
  have h3 : ∀ t, (1 : ℂ) * ((starRingEnd ℂ) (trig x t) * trig x t) = ((‖trig x t‖ ^ 2 : ℝ) : ℂ) := fun t => by
    rw [one_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h3] at h1
  rw [intervalIntegral.integral_ofReal] at h1
  have h4 : ∑ j, ∑ k, (starRingEnd ℂ) (x j) * x k * (if j = k then 2 * (Real.pi : ℂ) else 0) =
      ((2 * Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, mul_comm ((starRingEnd ℂ) (x j)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    · intro k _ hk
      rw [ite_eq_right hk.symm, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [h4] at h1
  exact_mod_cast h1

theorem norm_inner_hilK_le (x y : Cn n) : ‖inner ℂ y (op (hilK n) x)‖ ≤ Real.pi / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hpi := Real.pi_pos
  have h1 := integral_mul_trig (φ := fun t : ℝ => Complex.I * ((t : ℂ) - Real.pi)) (by fun_prop) x y
  have h2 : ∀ j k : Fin n, ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.I * ((t : ℂ) - Real.pi) *
      Complex.exp (Complex.I * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * t) = 2 * Real.pi * hilK n j k := fun j k => by
    unfold hilK
    split_ifs with h
    · rw [h, sub_self, integral_phase_zero, mul_zero]
    · rw [integral_phase_int fun e => h (Fin.ext (by omega))]
      push_cast
      rfl
  simp only [h2] at h1
  have h3 : ∑ j, ∑ k, (starRingEnd ℂ) (y j) * x k * (2 * Real.pi * hilK n j k) =
      2 * Real.pi * inner ℂ y (op (hilK n) x) := by
    rw [inner_op, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3] at h1
  have hcx := continuous_trig x
  have hcy := continuous_trig y
  have h4 : ‖∫ t in (0 : ℝ)..(2 * Real.pi), Complex.I * ((t : ℂ) - Real.pi) *
      ((starRingEnd ℂ) (trig y t) * trig x t)‖ ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.pi / 2 * (‖trig x t‖ ^ 2 + ‖trig y t‖ ^ 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Filter.Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h5 : ‖(t : ℂ) - Real.pi‖ ≤ Real.pi := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj]
    have h6 : ‖trig y t‖ * ‖trig x t‖ ≤ 1 / 2 * (‖trig x t‖ ^ 2 + ‖trig y t‖ ^ 2) := by
      nlinarith [sq_nonneg (‖trig x t‖ - ‖trig y t‖)]
    calc ‖(t : ℂ) - Real.pi‖ * (‖trig y t‖ * ‖trig x t‖) ≤ Real.pi * (1 / 2 * (‖trig x t‖ ^ 2 + ‖trig y t‖ ^ 2)) :=
          mul_le_mul h5 h6 (by positivity) hpi.le
      _ = _ := by ring
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_norm_trig_sq, integral_norm_trig_sq, norm_mul] at h4
  have h5 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h5] at h4
  have h6 : 0 < 2 * Real.pi := by positivity
  refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) h6
  ring

/-- **Hilbert's inequality.** -/
theorem norm_hilK_le (n : ℕ) : ‖op (hilK n)‖ ≤ Real.pi := by
  refine ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le fun x => ?_
  set z := op (hilK n) x with hz
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]
    positivity
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set y : Cn n := ((‖x‖ / ‖z‖ : ℝ) : ℂ) • z with hy
  have hy1 : ‖y‖ = ‖x‖ := by
    rw [hy, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have h1 := norm_inner_hilK_le x y
  rw [← hz, hy1, hy, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖((‖z‖ : ℂ)) ^ 2‖ = ‖z‖ ^ 2 := by rw [norm_pow, Complex.norm_real, norm_norm]
  have h3 : ‖x‖ / ‖z‖ * ‖z‖ ^ 2 ≤ Real.pi / 2 * (‖x‖ ^ 2 + ‖x‖ ^ 2) := by
    rw [← h2]
    exact h1
  have h4 : ‖x‖ / ‖z‖ * ‖z‖ ^ 2 = ‖x‖ * ‖z‖ := by field_simp
  rw [h4] at h3
  by_cases hx0 : ‖x‖ = 0
  · exfalso
    rw [norm_eq_zero.1 hx0, map_zero] at hz
    exact hz0 hz
  have hx1 : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
  refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hx1
  ring

end Trig

/-! ### The self-adjoint part -/

/-- The self-adjoint part of `hilV n`. -/
noncomputable def hilH (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (hilV n + (hilV n).conjTranspose)

theorem hilV_sub_hilH (n : ℕ) : hilV n - hilH n = (2 : ℂ)⁻¹ • hilK n := by
  rw [← hilV_sub, hilH]
  ext j k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem isSelfAdjoint_hilH (n : ℕ) : IsSelfAdjoint (op (hilH n)) := by
  have h1 : star (hilH n) = hilH n := by
    rw [hilH, star_smul, star_add, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  rw [IsSelfAdjoint, op, ← map_star, h1]

theorem hilH_apply {n : ℕ} (j k : Fin n) :
    hilH n j k = if j = k then 0 else (((2 * |((j : ℕ) : ℝ) - (k : ℕ)|)⁻¹ : ℝ) : ℂ) := by
  rw [hilH, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
  unfold hilV
  rcases lt_trichotomy j k with h | h | h
  · have h1 : ((j : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast h
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, ite_eq_right h.ne, zero_add, abs_of_neg (by linarith)]
    simp only [RCLike.star_def, map_inv₀, map_sub, Complex.conj_natCast, smul_eq_mul, neg_sub]
    push_cast
    rw [mul_inv]
  · rw [h]
    simp
  · have h1 : ((k : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
    rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne', star_zero, add_zero,
      abs_of_pos (by linarith), smul_eq_mul]
    push_cast
    rw [mul_inv]

/-- The norm of the self-adjoint part of `hilV (2 m)` is at least a quarter of a harmonic sum. -/
theorem le_norm_hilH (m : ℕ) (hm : 0 < m) :
    (1 / 4 : ℝ) * ∑ i ∈ Finset.range m, (1 / ((i : ℝ) + 1)) ≤ ‖op (hilH (2 * m))‖ := by
  set h := ∑ i ∈ Finset.range m, (1 / ((i : ℝ) + 1)) with hh
  let a : ℕ → ℕ → ℝ := fun j k => if j = k then 0 else (2 * |(j : ℝ) - k|)⁻¹
  have ha0 : ∀ j k, 0 ≤ a j k := fun j k => by
    dsimp only [a]
    split_ifs
    · exact le_rfl
    · positivity
  let u : Cn (2 * m) := WithLp.toLp 2 fun _ => 1
  have hu : ‖u‖ ^ 2 = 2 * m := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u]
  have h1 : inner ℂ u (op (hilH (2 * m)) u) =
      ((∑ j ∈ Finset.range (2 * m), ∑ k ∈ Finset.range (2 * m), a j k : ℝ) : ℂ) := by
    rw [inner_op, ← Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range (2 * m), a j k) (2 * m)]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k => (a j k : ℂ)) (2 * m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : (starRingEnd ℂ) (u j) * u k = 1 := by simp [u]
    rw [h2, one_mul, hilH_apply]
    dsimp only [a]
    by_cases hjk : j = k
    · simp [hjk]
    · have : ¬ (j : ℕ) = k := fun e => hjk (Fin.ext e)
      rw [ite_eq_right hjk, ite_eq_right this]
  have h2 : ∀ j ∈ Finset.Ico m (2 * m), 1 / 2 * h ≤ ∑ k ∈ Finset.range (2 * m), a j k := fun j hj => by
    have hj' := Finset.mem_Ico.1 hj
    have h3 : ∑ k ∈ Finset.range j, a j k ≤ ∑ k ∈ Finset.range (2 * m), a j k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => ha0 j k
    have h4 : ∑ k ∈ Finset.range j, a j k = ∑ i ∈ Finset.range j, 1 / 2 * (1 / ((i : ℝ) + 1)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      dsimp only [a]
      rw [ite_eq_right (by omega)]
      have h5 : ((j - 1 - i : ℕ) : ℝ) = j - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      rw [h5, show (j : ℝ) - (j - 1 - i) = i + 1 by ring, abs_of_pos (by positivity)]
      field_simp
    have h5 : ∑ i ∈ Finset.range m, 1 / 2 * (1 / ((i : ℝ) + 1)) ≤ ∑ i ∈ Finset.range j, 1 / 2 * (1 / ((i : ℝ) + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj'.1) fun i _ _ => by positivity
    rw [← Finset.mul_sum] at h5
    linarith
  have h3 : (m : ℝ) * (1 / 2 * h) ≤ ∑ j ∈ Finset.range (2 * m), ∑ k ∈ Finset.range (2 * m), a j k := by
    have h4 := Finset.card_nsmul_le_sum _ _ _ h2
    rw [Nat.card_Ico, nsmul_eq_mul, show 2 * m - m = m by omega] at h4
    refine h4.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ =>
      Finset.sum_nonneg fun k _ => ha0 j k)
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  have h4 : ‖inner ℂ u (op (hilH (2 * m)) u)‖ ≤ ‖op (hilH (2 * m))‖ * (2 * m) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [← hu, sq, ← mul_assoc, mul_comm ‖op (hilH (2 * m))‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  rw [h1, Complex.norm_real] at h4
  have h5 := (h3.trans (Real.le_norm_self _)).trans h4
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  nlinarith

/-- For every `η > 0` a cyclic nilpotent operator on some `ℂⁿ` within `η` of a self-adjoint operator with eigenvalues in
`[-1/2, 1/2]`, one of them `1/2`. -/
theorem exists_nil_near_selfadjoint {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (_ : 0 < n) (V : Cn n →L[ℂ] Cn n)
    (f : OrthonormalBasis (Fin n) ℂ (Cn n)) (h : Fin n → ℝ) (i₀ : Fin n), V ^ n = 0 ∧ (∃ v, (V ^ (n - 1)) v ≠ 0) ∧
      (∀ i, |h i| ≤ 1 / 2) ∧ h i₀ = 1 / 2 ∧ ‖V - dgo f fun i => (h i : ℂ)‖ ≤ η := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm1, hm2⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (4 * (Real.pi / (4 * η)))).and (Filter.eventually_gt_atTop 0)).exists
  have hbig : Real.pi / (4 * η) < ‖op (hilH (2 * m))‖ := by
    have := le_norm_hilH m hm2
    linarith
  set n := 2 * m with hn
  have hn0 : 0 < n := by omega
  have hsym : ((op (hilH n) : Cn n →L[ℂ] Cn n) : Cn n →ₗ[ℂ] Cn n).IsSymmetric :=
    (isSelfAdjoint_hilH n).isSymmetric
  have hfr : Module.finrank ℂ (Cn n) = n := finrank_euclideanSpace_fin
  let f := hsym.eigenvectorBasis hfr
  let g : Fin n → ℝ := hsym.eigenvalues hfr
  have hfg : op (hilH n) = dgo f fun i => (g i : ℂ) := by
    have h1 : ((op (hilH n) : Cn n →L[ℂ] Cn n) : Cn n →ₗ[ℂ] Cn n) =
        ((dgo f fun i => (g i : ℂ) : Cn n →L[ℂ] Cn n) : Cn n →ₗ[ℂ] Cn n) := by
      refine f.toBasis.ext fun i => ?_
      rw [OrthonormalBasis.coe_toBasis]
      have h2 : op (hilH n) (f i) = ((g i : ℝ) : ℂ) • f i := hsym.apply_eigenvectorBasis hfr i
      exact h2.trans (dgo_r f.orthonormal (fun i => (g i : ℂ)) i).symm
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h1 x
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => |g i|)
    ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  have hnorm : ‖op (hilH n)‖ ≤ |g i₀| := by
    rw [hfg]
    refine norm_dgo_le f.orthonormal (abs_nonneg _) fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hi₀ i (Finset.mem_univ i)
  have hg0 : 0 < |g i₀| := lt_of_lt_of_le (lt_trans (by positivity) hbig) hnorm
  have hg0' : g i₀ ≠ 0 := abs_pos.1 hg0
  set s : ℝ := (2 * g i₀)⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hg0')
  have hsabs : |s| = (2 * |g i₀|)⁻¹ := by rw [hs, abs_inv, abs_mul, abs_two]
  have hlow : ∀ j k : Fin n, j ≤ k → hilV n j k = 0 := fun j k h => by
    unfold hilV
    rw [ite_eq_right (not_lt.2 h)]
  have hsub : ∀ j k : Fin n, (j : ℕ) = k + 1 → hilV n j k ≠ 0 := fun j k h => by
    unfold hilV
    have h1 : k < j := by
      rw [Fin.lt_def]
      omega
    rw [ite_eq_left h1, h]
    push_cast
    simp
  refine ⟨n, hn0, (s : ℂ) • op (hilV n), f, fun i => s * g i, i₀, ?_, ?_, fun i => ?_, ?_, ?_⟩
  · exact smul_pow_eq_zero (op_pow_eq_zero hlow) _
  · obtain ⟨v, hv⟩ := op_pow_ne_zero hlow hn0 hsub
    refine ⟨v, ?_⟩
    rw [_root_.smul_pow]
    exact smul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hs0)) hv
  · rw [abs_mul, hsabs, inv_mul_le_iff₀ (by positivity)]
    linarith [hi₀ i (Finset.mem_univ i)]
  · rw [hs]
    field_simp
  · have h1 : (dgo f fun i => ((s * g i : ℝ) : ℂ)) = (s : ℂ) • op (hilH n) := by
      rw [hfg, dgo_smul]
      congr 1
      funext i
      push_cast
      rfl
    have h2 : op (hilV n) - op (hilH n) = (2 : ℂ)⁻¹ • op (hilK n) := by
      unfold op
      rw [← map_sub, hilV_sub_hilH, map_smul]
    have h5 : (s : ℂ) • op (hilV n) - (s : ℂ) • op (hilH n) = (s : ℂ) • ((2 : ℂ)⁻¹ • op (hilK n)) := by
      rw [← h2]
      exact (smul_sub _ _ _).symm
    rw [h1, h5, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hsabs]
    have h3 : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by simp
    rw [h3]
    have h4 : Real.pi / (4 * η) < |g i₀| := hbig.trans_le hnorm
    rw [div_lt_iff₀ (by positivity)] at h4
    calc (2 * |g i₀|)⁻¹ * (1 / 2 * ‖op (hilK n)‖) ≤ (2 * |g i₀|)⁻¹ * (1 / 2 * Real.pi) := by
          gcongr
          exact norm_hilK_le n
      _ ≤ η := by
          rw [inv_mul_le_iff₀ (by positivity)]
          nlinarith

end FinInv.Base0
