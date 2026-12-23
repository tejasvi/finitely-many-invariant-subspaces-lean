import ISP.Base41F
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Diagonal operators, and polynomials that are small on a compact set

Preparations for Theorem 4.1 (`thm:base`) of T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo
10.5281/zenodo.25516295), Section 4 `sec:base`, for a general connected compact set `Σ`.

* `dgo r ν = ∑_k ν_k ⟨r_k, ·⟩ r_k` for a finite orthonormal family `r`: the operator that is diagonal with the entries
  `ν_k` on the span of the `r_k` and `0` on the orthogonal complement. `norm_dgo_le`: its norm is at most `max |ν_k|`.
* `aeval_add_dgo`: if `A` vanishes on the span of the `r_k` and has range orthogonal to it, then
  `q(A + dgo r ν) = q(A) + dgo r (q ∘ ν)` for a polynomial `q` with `q(0) = 0`.
* `tendsto_pow_zero`: the powers of an element of a complex Banach algebra tend to `0` if its spectrum is contained in
  the open unit disc, by the formula for the spectral radius.
* `exists_small` (in place of Lemma 4.2, `lem:small`, which corresponds to Lemma 4.1 of [NK26] there): let `z₀ ≠ 0`,
  let `|z - z₀| ≤ |z₀|` on `Σ` and on `σ(T')`, `|z| ≤ 1` on `Σ` and `0 ∉ σ(T')`. Here `T'` is an operator, or an element
  of any complex Banach algebra. For all `n`, `k`, `c` and `ε > 0` there is one polynomial `h ≡ 1` modulo `z^n` such
  that, for all polynomials `p` of degree at most `k` with coefficients bounded by `c` and `p(0) = 0`, `|p h| ≤ ε` on
  `Σ`, `‖(p h)(T')‖ ≤ ε`, and `|p h|_1` is bounded. Here `h = 1 - (1 - g^j)^n` with `g(z) = 1 - z / (2 z₀)`: `|g|² ≤ 1 -
  |z|² / (4 |z₀|²)` on `Σ`, so `h` is small on `Σ` away from `0` for large `j`, and `p` is small near `0`. On `σ(T')`
  one has `|g| < 1`, so `g(T')^j → 0` and `h(T') → 0`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial ISP.Base41

/-! ### Diagonal operators -/

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {κ : Type*} [Fintype κ]

/-- `∑_k ν_k ⟨r_k, ·⟩ r_k`. -/
noncomputable def dgo (r : κ → E) (ν : κ → ℂ) : E →L[ℂ] E := ∑ k, ν k • (innerSL ℂ (r k)).smulRight (r k)

theorem dgo_apply (r : κ → E) (ν : κ → ℂ) (x : E) : dgo r ν x = ∑ k, (ν k * inner ℂ (r k) x) • r k := by
  rw [dgo, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul]
  rfl

theorem dgo_eq_zero (r : κ → E) (ν : κ → ℂ) {x : E} (hx : ∀ k, inner ℂ (r k) x = 0) : dgo r ν x = 0 := by
  rw [dgo_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [hx k, mul_zero, zero_smul]

theorem dgo_sub (r : κ → E) (ν μ : κ → ℂ) : dgo r ν - dgo r μ = dgo r fun k => ν k - μ k := by
  rw [dgo, dgo, dgo, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm

theorem dgo_smul (r : κ → E) (a : ℂ) (ν : κ → ℂ) : a • dgo r ν = dgo r fun k => a * ν k := by
  rw [dgo, dgo, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _

theorem dgo_sum (r : κ → E) {ι : Type*} (t : Finset ι) (ν : ι → κ → ℂ) :
    ∑ i ∈ t, dgo r (ν i) = dgo r fun k => ∑ i ∈ t, ν i k := by
  unfold dgo
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (Finset.sum_smul).symm

variable {r : κ → E} (hr : Orthonormal ℂ r)
include hr

theorem inner_dgo (ν : κ → ℂ) (k : κ) (x : E) : inner ℂ (r k) (dgo r ν x) = ν k * inner ℂ (r k) x := by
  rw [dgo_apply]
  exact hr.inner_right_fintype (fun k => ν k * inner ℂ (r k) x) k

theorem dgo_r [DecidableEq κ] (ν : κ → ℂ) (k : κ) : dgo r ν (r k) = ν k • r k := by
  rw [dgo_apply, Finset.sum_eq_single k]
  · rw [orthonormal_iff_ite.1 hr k k, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [orthonormal_iff_ite.1 hr j k, ite_eq_right hj, mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem norm_sum_sq (a : κ → ℂ) : ‖∑ k, a k • r k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
  have h1 := hr.inner_sum a a Finset.univ
  have h2 : ((‖∑ k, a k • r k‖ ^ 2 : ℝ) : ℂ) = ((∑ k, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    have h3 : inner ℂ (∑ k, a k • r k) (∑ k, a k • r k) = ((‖∑ k, a k • r k‖ : ℝ) : ℂ) ^ 2 :=
      inner_self_eq_norm_sq_to_K _
    push_cast
    rw [← h3, h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  exact_mod_cast h2

/-- The norm of a diagonal operator is at most a common bound of its entries. -/
theorem norm_dgo_le {ν : κ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hν : ∀ k, ‖ν k‖ ≤ c) : ‖dgo r ν‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [dgo_apply, norm_sum_sq hr, mul_pow]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hr.sum_inner_products_le (s := Finset.univ) x)
      (sq_nonneg c)))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hν k) 2) (sq_nonneg _)

theorem dgo_mul (ν μ : κ → ℂ) : dgo r ν * dgo r μ = dgo r fun k => ν k * μ k := by
  refine ContinuousLinearMap.ext fun x => ?_
  change dgo r ν (dgo r μ x) = _
  rw [dgo_apply, dgo_apply r (fun k => ν k * μ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_dgo hr, mul_assoc]

/-- A polynomial without constant term acts on `A + dgo r ν` part by part. -/
theorem aeval_add_dgo {A : E →L[ℂ] E} (h1 : ∀ k, A (r k) = 0) (h2 : ∀ k x, inner ℂ (r k) (A x) = 0) (ν : κ → ℂ)
    {q : ℂ[X]} (hq : q.coeff 0 = 0) : aeval (A + dgo r ν) q = aeval A q + dgo r fun k => q.eval (ν k) := by
  have e1 : ∀ μ : κ → ℂ, A * dgo r μ = 0 := fun μ => ContinuousLinearMap.ext fun x => by
    change A (dgo r μ x) = 0
    rw [dgo_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, h1, smul_zero]
  have e2 : ∀ B : E →L[ℂ] E, dgo r ν * (A * B) = 0 := fun B => ContinuousLinearMap.ext fun x =>
    dgo_eq_zero r ν fun k => h2 k (B x)
  have hpow : ∀ n, (A + dgo r ν) ^ (n + 1) = A ^ (n + 1) + dgo r fun k => ν k ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ih, add_mul, mul_add, mul_add, e1, add_zero, dgo_mul hr, pow_succ' A (n + 1), pow_succ' A n, e2,
        zero_add]
      simp only [← pow_succ']
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [eval_eq_sum_range]
  rw [← dgo_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases n with _ | n
  · rw [hq, zero_smul, zero_smul, zero_add]
    simp only [zero_mul]
    simp [dgo]
  · rw [hpow, smul_add, dgo_smul]

end Diagonal

/-! ### Polynomials that are small on `Σ` -/

theorem norm_one_sub_pow_sub_le (u : ℂ) (n : ℕ) : ‖1 - (1 - u) ^ n‖ ≤ (1 + ‖u‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 1 - (1 - u) ^ (n + 1) = (1 - (1 - u) ^ n) * (1 - u) + u := by ring
    have h1 : ‖1 - u‖ ≤ 1 + ‖u‖ := by simpa using norm_sub_le (1 : ℂ) u
    have h2 : 0 ≤ (1 + ‖u‖) ^ n - 1 := (norm_nonneg _).trans ih
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc ‖1 - (1 - u) ^ n‖ * ‖1 - u‖ + ‖u‖ ≤ ((1 + ‖u‖) ^ n - 1) * (1 + ‖u‖) + ‖u‖ := by gcongr
      _ = (1 + ‖u‖) ^ (n + 1) - 1 := by ring

theorem norm_eval_le {p : ℂ[X]} {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h0 : p.coeff 0 = 0) (hk : p.natDegree ≤ k)
    (hp : ∀ i, ‖p.coeff i‖ ≤ c) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ (k + 1) * c * ‖z‖ := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hk)]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ i ∈ Finset.range (k + 1), ‖p.coeff i * z ^ i‖ ≤ c * ‖z‖ := fun i _ => by
    rcases i with _ | i
    · rw [h0, zero_mul, norm_zero]
      positivity
    · rw [norm_mul, norm_pow]
      refine mul_le_mul (hp _) ?_ (by positivity) hc
      exact pow_le_of_le_one (norm_nonneg _) hz (Nat.succ_ne_zero i)
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- If the spectrum of `x` is contained in the open unit disc, the powers of `x` tend to `0`. -/
theorem tendsto_pow_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (x : A)
    (h : ∀ z ∈ spectrum ℂ x, ‖z‖ < 1) : Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (nhds 0) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact tendsto_const_nhds.congr fun n => Subsingleton.elim _ _
  have h1 : spectralRadius ℂ x < ((1 : NNReal) : ENNReal) :=
    spectrum.spectralRadius_lt_of_forall_lt_of_nonempty (spectrum.nonempty x) fun z hz => h z hz
  obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
  have hs3 : (s : ℝ) < 1 := by exact_mod_cast hs2
  have h2 := (tendsto_order.1 (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius x)).2 _ hs1
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one s.2 hs3)
  filter_upwards [h2, Filter.eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h3 := ENNReal.rpow_le_rpow hn.le hn'.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn'.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h3
  exact_mod_cast h3

/-- **Small polynomials.** One polynomial `h ≡ 1` modulo `z^n` makes `p h` small on `Σ` and at `T'`, for all polynomials
`p` of bounded degree with bounded coefficients and `p(0) = 0`. -/
theorem exists_small {Sig : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hS : ∀ z ∈ Sig, ‖z - z₀‖ ≤ ‖z₀‖)
    (hS1 : ∀ z ∈ Sig, ‖z‖ ≤ 1) {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T' : A)
    (hT0 : (0 : ℂ) ∉ spectrum ℂ T') (hTz : ∀ z ∈ spectrum ℂ T', ‖z - z₀‖ ≤ ‖z₀‖) (n k : ℕ) {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 < ε) :
    ∃ h : ℂ[X], X ^ n ∣ h - 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ[X], p.coeff 0 = 0 → p.natDegree ≤ k → (∀ i, ‖p.coeff i‖ ≤ c) →
      wt (p * h) ≤ C ∧ (∀ z ∈ Sig, ‖(p * h).eval z‖ ≤ ε) ∧ ‖aeval T' (p * h)‖ ≤ ε := by
  have hz₀' : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀
  -- the constants
  set b : ℝ := (k + 1) * c with hb
  have hb0 : 0 ≤ b := by positivity
  set r : ℝ := ε / ((b + 1) * (1 + 2 ^ n)) with hr
  have hr0 : 0 < r := by positivity
  have hbr : b * r * (1 + 2 ^ n) ≤ ε := by
    rw [hr]
    have h1 : b * (ε / ((b + 1) * (1 + 2 ^ n))) * (1 + 2 ^ n) = ε * (b / (b + 1)) := by field_simp
    rw [h1]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  set ϑ : ℝ := √(1 - r ^ 2 / (4 * ‖z₀‖ ^ 2)) with hϑ
  have hϑ1 : ϑ < 1 := by
    rw [hϑ, Real.sqrt_lt' one_pos, one_pow]
    have : 0 < r ^ 2 / (4 * ‖z₀‖ ^ 2) := by positivity
    linarith
  have hϑ0 : 0 ≤ ϑ := Real.sqrt_nonneg _
  let g : ℂ[X] := 1 - C (2 * z₀)⁻¹ * X
  have hg : ∀ z, g.eval z = 1 - (2 * z₀)⁻¹ * z := fun z => by simp [g]
  have hgz : ∀ z, ‖z - z₀‖ ≤ ‖z₀‖ → ‖g.eval z‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 / (4 * ‖z₀‖ ^ 2) := fun z hz => by
    set u := z / z₀ with hu
    have h1 : ‖u - 1‖ ≤ 1 := by
      rw [hu, div_sub_one hz₀, norm_div]
      exact (div_le_one hz₀').2 hz
    have h2 : g.eval z = 1 - u / 2 := by
      rw [hg, hu]
      field_simp
    have h3 : ‖z‖ ^ 2 / (4 * ‖z₀‖ ^ 2) = ‖u‖ ^ 2 / 4 := by
      rw [hu, norm_div]
      field_simp
    have h4 : ‖u - 1‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [h2, h3]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h4 ⊢
    rw [← Complex.normSq_eq_norm_sq u, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im] at h4 ⊢
    nlinarith
  -- the powers of `g(T')` tend to `0`
  have hgT : Filter.Tendsto (fun j : ℕ => aeval T' g ^ j) Filter.atTop (nhds 0) := by
    refine tendsto_pow_zero _ fun w hw => ?_
    rcases subsingleton_or_nontrivial A with hA | hA
    · rw [spectrum.of_subsingleton] at hw
      exact absurd hw (Set.notMem_empty w)
    rw [spectrum.map_polynomial_aeval_of_nonempty T' g (spectrum.nonempty T')] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hT0 (h ▸ hz)
    refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (lt_of_le_of_lt (hgz z (hTz z hz)) ?_)
    have : 0 < ‖z‖ ^ 2 / (4 * ‖z₀‖ ^ 2) := by positivity
    linarith
  set c' : ℝ := ∑ i ∈ Finset.range (k + 1), c * ‖T' ^ i‖ with hc'
  have hc'0 : 0 ≤ c' := Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨j, hj, hjT⟩ : ∃ j : ℕ, b * ((1 + ϑ ^ j) ^ n - 1) ≤ ε ∧ c' * ‖1 - (1 - aeval T' g ^ j) ^ n‖ ≤ ε := by
    have h1 : Filter.Tendsto (fun j : ℕ => b * ((1 + ϑ ^ j) ^ n - 1)) Filter.atTop (nhds (b * ((1 + 0) ^ n - 1))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).const_add 1).pow n |>.sub_const 1).const_mul b
    rw [add_zero, one_pow, sub_self, mul_zero] at h1
    have h2 : Filter.Tendsto (fun j : ℕ => c' * ‖1 - (1 - aeval T' g ^ j) ^ n‖) Filter.atTop (nhds 0) := by
      have h3 := ((((hgT.const_sub 1).pow n).const_sub 1).norm).const_mul c'
      rwa [sub_zero, one_pow, sub_self, norm_zero, mul_zero] at h3
    exact (((tendsto_order.1 h1).2 ε hε).and ((tendsto_order.1 h2).2 ε hε)).exists.imp fun _ h => ⟨h.1.le, h.2.le⟩
  have hgS : ∀ z ∈ Sig, ‖g.eval z‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 / (4 * ‖z₀‖ ^ 2) := fun z hz => hgz z (hS z hz)
  let h : ℂ[X] := 1 - (1 - g ^ j) ^ n
  have hh : ∀ z, h.eval z = 1 - (1 - g.eval z ^ j) ^ n := fun z => by simp [h]
  refine ⟨h, ?_, ∑ i ∈ Finset.range (k + 1), c * wt (X ^ i * h), Finset.sum_nonneg fun i _ =>
    mul_nonneg hc (wt_nonneg _), fun p hp0 hpk hpc => ⟨?_, fun z hz => ?_, ?_⟩⟩
  · have h1 : X ∣ 1 - g ^ j := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simp [g]
    have h2 : h - 1 = -(1 - g ^ j) ^ n := by
      simp only [h]
      ring
    rw [h2]
    exact (pow_dvd_pow_of_dvd h1 n).neg_right
  · have e : p * h = ∑ i ∈ Finset.range (k + 1), p.coeff i • (X ^ i * h) := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hpk)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_C_mul, mul_assoc]
    rw [e]
    refine (wt_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [wt_smul]
    exact mul_le_mul_of_nonneg_right (hpc i) (wt_nonneg _)
  · have hpz := norm_eval_le hc hp0 hpk hpc (hS1 z hz)
    rw [← hb] at hpz
    have hgz := hgS z hz
    have hg1 : ‖g.eval z‖ ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (hgz.trans ?_)
      have : 0 ≤ ‖z‖ ^ 2 / (4 * ‖z₀‖ ^ 2) := by positivity
      linarith
    rw [eval_mul, norm_mul, hh]
    rcases lt_or_ge ‖z‖ r with hzr | hzr
    · have h1 : ‖1 - (1 - g.eval z ^ j) ^ n‖ ≤ 1 + 2 ^ n := by
        have h2 : ‖1 - g.eval z ^ j‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_pow]
          linarith [pow_le_one₀ (n := j) (norm_nonneg _) hg1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow]
        linarith [pow_le_pow_left₀ (norm_nonneg _) h2 n]
      calc ‖p.eval z‖ * ‖1 - (1 - g.eval z ^ j) ^ n‖ ≤ (b * r) * (1 + 2 ^ n) :=
            mul_le_mul (hpz.trans (mul_le_mul_of_nonneg_left hzr.le hb0)) h1 (norm_nonneg _) (by positivity)
        _ ≤ ε := hbr
    · have h1 : ‖g.eval z‖ ≤ ϑ := by
        refine Real.le_sqrt_of_sq_le (hgz.trans ?_)
        have : r ^ 2 / (4 * ‖z₀‖ ^ 2) ≤ ‖z‖ ^ 2 / (4 * ‖z₀‖ ^ 2) := by gcongr
        linarith
      have h2 : ‖1 - (1 - g.eval z ^ j) ^ n‖ ≤ (1 + ϑ ^ j) ^ n - 1 := by
        refine (norm_one_sub_pow_sub_le _ n).trans ?_
        rw [norm_pow]
        gcongr
      calc ‖p.eval z‖ * ‖1 - (1 - g.eval z ^ j) ^ n‖ ≤ b * ((1 + ϑ ^ j) ^ n - 1) :=
            mul_le_mul (hpz.trans (mul_le_of_le_one_right hb0 (hS1 z hz))) h2 (norm_nonneg _) hb0
        _ ≤ ε := hj
  · have h1 : aeval T' h = 1 - (1 - aeval T' g ^ j) ^ n := by simp only [h, map_sub, map_one, map_pow]
    have h2 : ‖aeval T' p‖ ≤ c' := by
      rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hpk)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hpc i) (norm_nonneg _)
    rw [map_mul, h1]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans hjT)

end FinInv.Base0
