import FinInv.Base0B

/-!
# Nilpotent operators close to diagonal operators with eigenvalues in a connected set

`exists_nil_near_diag` (Lemma 4.3, `lem:nil`, of T. S. Tomar, "Operators with finitely many invariant subspaces", with
one prescribed eigenvalue): let `Σ` be a connected set with `0 ∈ Σ`, `ζ ∈ Σ` and `ε > 0`. There are `n ≥ 1`, an operator
`V₀` on `ℂⁿ` with `V₀^n = 0` and `V₀^{n-1} ≠ 0`, and an orthonormal basis `f` with numbers `ν_i ∈ Σ`, one of them `ζ`,
such that `V₀` is within `ε` of the operator with `f_i ↦ ν_i f_i`. As the paper says, this is a finite-dimensional
version of a theorem of Herrero and corresponds to Lemma 3.3 of [NK26] there.

* `exists_path_poly`: there is a polynomial `p` with `p(0) = 0` and `p'(0) ≠ 0` that has values close to `Σ` on
  `[-1/2, 1/2]` and a value close to `ζ` at `1/2`. The union of small discs about the points of `Σ` is
  open and connected, so it contains a path from `0` to `ζ`; the path is prolonged by `0` to the left, and the
  Weierstrass theorem is applied to its real and imaginary parts.
* `aeval_pow_apply_ne`: `p(V)^n = 0` and `p(V)^{n-1} v ≠ 0` if `V^n = 0`, `V^{n-1} v ≠ 0`, `p(0) = 0` and `p'(0) ≠ 0`,
  because `p(V)^{n-1} v = p'(0)^{n-1} V^{n-1} v`.
* Then `V₀ = p(V)` for the `V` of `exists_nil_near_selfadjoint`. It is close to `p(H)`, by the price of a polynomial,
  and `p(H)` has eigenvalues close to `Σ`, one of them close to `ζ`; they are moved into `Σ`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial ISP.Base41

/-- A polynomial with `p(0) = 0` and `p'(0) ≠ 0`, with values close to `Σ` on `[-1/2, 1/2]` and close to `ζ` at `1/2`.
-/
theorem exists_path_poly {Sig : Set ℂ} (hS : IsConnected Sig) (h0 : (0 : ℂ) ∈ Sig) {ζ : ℂ} (hζ : ζ ∈ Sig) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : ℂ[X], p.coeff 0 = 0 ∧ p.coeff 1 ≠ 0 ∧ ‖p.eval (((1 / 2 : ℝ)) : ℂ) - ζ‖ ≤ ε ∧
      ∀ t : ℝ, |t| ≤ 1 / 2 → ∃ ν ∈ Sig, ‖p.eval (t : ℂ) - ν‖ ≤ ε := by
  -- the neighbourhood of `Σ`
  set U : Set ℂ := Metric.thickening (ε / 2) Sig with hU
  have hUo : IsOpen U := Metric.isOpen_thickening
  have hSU : Sig ⊆ U := Metric.self_subset_thickening (by linarith) _
  have hUc : IsConnected U := by
    refine ⟨⟨0, hSU h0⟩, isPreconnected_of_forall 0 fun z hz => ?_⟩
    obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.1 hz
    refine ⟨Sig ∪ Metric.ball w (ε / 2), Set.union_subset hSU fun x hx => ?_, Or.inl h0, Or.inr hzw, ?_⟩
    · exact Metric.mem_thickening_iff.2 ⟨w, hw, hx⟩
    · exact IsPreconnected.union w hw (Metric.mem_ball_self (by linarith)) hS.isPreconnected
        (convex_ball w (ε / 2)).isPreconnected
  obtain ⟨φ, hφ⟩ := (hUo.isConnected_iff_isPathConnected.1 hUc).joinedIn 0 (hSU h0) ζ (hSU hζ)
  let γ : ℝ → ℂ := fun t => φ.extend (2 * t)
  have hγc : Continuous γ := φ.extend.continuous.comp (continuous_const.mul continuous_id)
  have hγU : ∀ t, γ t ∈ U := fun t => by
    have h1 : γ t ∈ Set.range φ.extend := ⟨2 * t, rfl⟩
    rw [Path.extend_range] at h1
    obtain ⟨s, hs⟩ := h1
    rw [← hs]
    exact hφ s
  have hγ0 : γ 0 = 0 := by
    change φ.extend (2 * 0) = 0
    rw [mul_zero, Path.extend_zero]
  have hγ1 : γ (1 / 2) = ζ := by
    change φ.extend (2 * (1 / 2)) = ζ
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Path.extend_one]
  -- the polynomial
  have hε1 : 0 < ε / 10 := by linarith
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn (-(1 / 2)) (1 / 2) (fun t => (γ t).re)
    (Complex.continuous_re.comp hγc).continuousOn _ hε1
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn (-(1 / 2)) (1 / 2) (fun t => (γ t).im)
    (Complex.continuous_im.comp hγc).continuousOn _ hε1
  let q : ℂ[X] := p₁.map Complex.ofRealHom + C Complex.I * p₂.map Complex.ofRealHom
  have hq : ∀ t : ℝ, |t| ≤ 1 / 2 → ‖q.eval (t : ℂ) - γ t‖ ≤ ε / 5 := fun t ht => by
    have ht' : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.1 ht
    have h1 : ∀ P : ℝ[X], (P.map Complex.ofRealHom).eval (t : ℂ) = ((P.eval t : ℝ) : ℂ) := fun P => by
      rw [eval_map]
      exact eval₂_at_apply Complex.ofRealHom t
    have h2 : q.eval (t : ℂ) - γ t =
        ((p₁.eval t - (γ t).re : ℝ) : ℂ) + Complex.I * ((p₂.eval t - (γ t).im : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im (γ t)]
      simp only [q, eval_add, eval_mul, eval_C, h1]
      push_cast
      ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hp₁ t ht', hp₂ t ht']
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℂ, ‖s‖ ≤ ε / 10 ∧ q.coeff 1 + s ≠ 0 := by
    by_cases h : q.coeff 1 = 0
    · refine ⟨((ε / 10 : ℝ) : ℂ), ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg hε1.le]
      · rw [h, zero_add]
        exact Complex.ofReal_ne_zero.2 hε1.ne'
    · exact ⟨0, by rw [norm_zero]; exact hε1.le, by rwa [add_zero]⟩
  let p : ℂ[X] := q - C (q.eval 0) + C s * X
  have hp : ∀ t : ℝ, |t| ≤ 1 / 2 → ‖p.eval (t : ℂ) - γ t‖ ≤ ε / 2 := fun t ht => by
    have h1 : p.eval (t : ℂ) - γ t = (q.eval (t : ℂ) - γ t) - (q.eval 0 - γ 0) + s * t := by
      rw [hγ0]
      simp only [p, eval_add, eval_sub, eval_mul, eval_C, eval_X]
      ring
    have h2 : ‖q.eval 0 - γ 0‖ ≤ ε / 5 := by
      have := hq 0 (by norm_num)
      rwa [Complex.ofReal_zero] at this
    have h3 : ‖s * t‖ ≤ ε / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg s, abs_nonneg t]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (q.eval (t : ℂ) - γ t) (q.eval 0 - γ 0), hq t ht]
  refine ⟨p, ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [coeff_zero_eq_eval_zero]
    simp [p]
  · have : p.coeff 1 = q.coeff 1 + s := by simp [p, coeff_C]
    rwa [this]
  · have h1 := hp (1 / 2) (by norm_num [abs_of_pos])
    rw [hγ1] at h1
    linarith
  · obtain ⟨ν, hν, h1⟩ := Metric.mem_thickening_iff.1 (hγU t)
    refine ⟨ν, hν, ?_⟩
    rw [dist_eq_norm] at h1
    have h2 : p.eval (t : ℂ) - ν = (p.eval (t : ℂ) - γ t) + (γ t - ν) := by ring
    rw [h2]
    exact (norm_add_le _ _).trans (by linarith [hp t ht])

/-- If `V^n = 0`, `V^{n-1} v ≠ 0`, `p(0) = 0` and `p'(0) ≠ 0`, then `p(V)^n = 0` and `p(V)^{n-1} v ≠ 0`. -/
theorem aeval_pow_apply_ne {n : ℕ} (hn : 0 < n) {V : Cn n →L[ℂ] Cn n} (hV : V ^ n = 0) {v : Cn n}
    (hv : (V ^ (n - 1)) v ≠ 0) {p : ℂ[X]} (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 ≠ 0) :
    aeval V p ^ n = 0 ∧ (aeval V p ^ (n - 1)) v ≠ 0 := by
  obtain ⟨q, rfl⟩ : X ∣ p := X_dvd_iff.2 h0
  rw [coeff_X_mul] at h1
  have hc : aeval V (X * q) = V * aeval V q := by rw [map_mul, aeval_X]
  have hcomm : Commute V (aeval V q) := by
    have h2 : aeval V (X * q) = aeval V (q * X) := by rw [mul_comm]
    rw [map_mul, map_mul, aeval_X] at h2
    exact h2
  have hpow : ∀ k, aeval V (X * q) ^ k = V ^ k * aeval V q ^ k := fun k => by rw [hc, hcomm.mul_pow]
  -- `V^{n-1} q(V) = q(0) V^{n-1}`
  have h3 : V ^ (n - 1) * aeval V q = q.coeff 0 • V ^ (n - 1) := by
    have e : q = X * q.divX + C (q.coeff 0) := (X_mul_divX_add q).symm
    conv_lhs => rw [e]
    rw [map_add, map_mul, aeval_X, aeval_C, mul_add, ← mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega, hV, zero_mul,
      zero_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have h4 : ∀ k, V ^ (n - 1) * aeval V q ^ k = q.coeff 0 ^ k • V ^ (n - 1) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, one_smul]
    | succ k ih => rw [pow_succ', ← mul_assoc, h3, smul_mul_assoc, ih, smul_smul, pow_succ']
  refine ⟨by rw [hpow, hV, zero_mul], ?_⟩
  rw [hpow, h4]
  exact smul_ne_zero (pow_ne_zero _ h1) hv

theorem aeval_dgo_basis {n : ℕ} (f : OrthonormalBasis (Fin n) ℂ (Cn n)) (h : Fin n → ℂ) (p : ℂ[X]) :
    aeval (dgo f h) p = dgo f fun i => p.eval (h i) := by
  have h1 : ((aeval (dgo f h) p : Cn n →L[ℂ] Cn n) : Cn n →ₗ[ℂ] Cn n) =
      ((dgo f fun i => p.eval (h i) : Cn n →L[ℂ] Cn n) : Cn n →ₗ[ℂ] Cn n) := by
    refine f.toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis]
    change aeval (dgo f h) p (f i) = dgo f (fun i => p.eval (h i)) (f i)
    rw [dgo_r f.orthonormal, aeval_eq_sum_range, sum_apply, eval_eq_sum_range, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ∀ k : ℕ, (dgo f h ^ k) (f i) = h i ^ k • f i := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero, one_smul]; rfl
      | succ k ih => rw [pow_succ_apply, ih, map_smul, dgo_r f.orthonormal, smul_smul, ← pow_succ]
    rw [smul_apply, h2, smul_smul]
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h1 x

/-- **Lemma 4.3** (`lem:nil`) with one prescribed eigenvalue. -/
theorem exists_nil_near_diag {Sig : Set ℂ} (hS : IsConnected Sig) (h0 : (0 : ℂ) ∈ Sig) {ζ : ℂ} (hζ : ζ ∈ Sig) {ε : ℝ}
    (hε : 0 < ε) : ∃ (n : ℕ) (_ : 0 < n) (V₀ : Cn n →L[ℂ] Cn n) (f : OrthonormalBasis (Fin n) ℂ (Cn n))
      (ν : Fin n → ℂ) (i₀ : Fin n), V₀ ^ n = 0 ∧ (∃ v, (V₀ ^ (n - 1)) v ≠ 0) ∧ (∀ i, ν i ∈ Sig) ∧ ν i₀ = ζ ∧
        ‖V₀ - dgo f ν‖ < ε := by
  obtain ⟨p, hp0, hp1, hpζ, hpS⟩ := exists_path_poly hS h0 hζ (show 0 < ε / 4 by linarith)
  have hw := wt_nonneg p
  set η : ℝ := min (1 / 2) (ε / (4 * (wt p + 1))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n, hn, V, f, h, i₀, hV, ⟨v, hv⟩, hh, hi₀, hVH⟩ := exists_nil_near_selfadjoint hη0
  set D := dgo f fun i => (h i : ℂ) with hD
  have hD1 : ‖D‖ ≤ 1 / 2 := norm_dgo_le f.orthonormal (by norm_num) fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hh i
  have hV1 : ‖V‖ ≤ 1 := by
    have h1 : ‖V‖ ≤ ‖V - D‖ + ‖D‖ := by simpa using norm_add_le (V - D) D
    linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * (wt p + 1)))]
  have hprice : ‖aeval V p - aeval D p‖ ≤ ε / 4 := by
    refine (price hV1 (hD1.trans (by norm_num)) p).trans ?_
    have h1 : ‖V - D‖ ≤ ε / (4 * (wt p + 1)) := hVH.trans (min_le_right _ _)
    calc wt p * ‖V - D‖ ≤ (wt p + 1) * (ε / (4 * (wt p + 1))) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
      _ = ε / 4 := by field_simp
  choose μ hμ1 hμ2 using fun i => hpS (h i) (hh i)
  let ν : Fin n → ℂ := fun i => if i = i₀ then ζ else μ i
  have hν : ∀ i, ‖p.eval (h i : ℂ) - ν i‖ ≤ ε / 4 := fun i => by
    dsimp only [ν]
    split_ifs with hi
    · rw [hi, hi₀]
      exact hpζ
    · exact hμ2 i
  obtain ⟨h1, h2⟩ := aeval_pow_apply_ne hn hV hv hp0 hp1
  refine ⟨n, hn, aeval V p, f, ν, i₀, h1, ⟨v, h2⟩, fun i => ?_, ?_, ?_⟩
  · dsimp only [ν]
    split_ifs
    · exact hζ
    · exact hμ1 i
  · dsimp only [ν]
    rw [ite_eq_left rfl]
  · have h3 : aeval V p - dgo f ν = (aeval V p - aeval D p) + dgo f fun i => p.eval (h i : ℂ) - ν i := by
      rw [← dgo_sub, ← aeval_dgo_basis, ← hD]
      abel
    have h4 := norm_dgo_le f.orthonormal (by linarith : (0 : ℝ) ≤ ε / 4) hν
    rw [h3]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

end FinInv.Base0
