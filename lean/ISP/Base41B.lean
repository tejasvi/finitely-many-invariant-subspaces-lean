import ISP.Base41A

/-!
# Polynomials in a nilpotent operator

`W` is a bounded operator on a complex normed space with `W^N = 0`, and `b` is a vector with `W^{N-1} b ≠ 0`.

* `X_pow_dvd_of_aeval`: `r(W) b = 0` implies `z^N ∣ r`.
* `exists_poly`: if `ξ` and `η` are of the form `p(W) b`, `ξ ∉ ran W^j`, `W^j η = 0` and `2 j + B ≤ N`, then
  `η = q(W) ξ` for a polynomial `q` divisible by `z^B`. This is the last claim of [Ops, Lemma 4.4] in general form.
* `aeval_eq_sum_of_pow`: if `S^d = 0`, then `q(S)` is `∑_{l < d} q_l S^l`.
-/

namespace ISP.Base41

open Polynomial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem clm_mul_apply (S T : F →L[ℂ] F) (x : F) : (S * T) x = S (T x) := rfl

theorem pow_add_apply (S : F →L[ℂ] F) (i j : ℕ) (x : F) : (S ^ (i + j)) x = (S ^ i) ((S ^ j) x) := by
  rw [pow_add]
  rfl

theorem pow_succ_apply (S : F →L[ℂ] F) (i : ℕ) (x : F) : (S ^ (i + 1)) x = S ((S ^ i) x) := by
  rw [pow_succ']
  rfl

theorem aeval_mul_apply (S : F →L[ℂ] F) (p q : ℂ[X]) (x : F) : aeval S (p * q) x = aeval S p (aeval S q x) := by
  rw [map_mul]
  rfl

theorem aeval_X_pow_apply (S : F →L[ℂ] F) (n : ℕ) (x : F) : aeval S (X ^ n : ℂ[X]) x = (S ^ n) x := by
  rw [map_pow, aeval_X]

theorem pow_eq_zero_of_ge {S : F →L[ℂ] F} {d k : ℕ} (h : S ^ d = 0) (hk : d ≤ k) : S ^ k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, h, zero_mul]

theorem pow_apply_eq_zero {S : F →L[ℂ] F} {d k : ℕ} (h : S ^ d = 0) (hk : d ≤ k) (x : F) : (S ^ k) x = 0 := by
  rw [pow_eq_zero_of_ge h hk]
  rfl

theorem aeval_eq_sum_of_pow {S : F →L[ℂ] F} {d : ℕ} (h : S ^ d = 0) (q : ℂ[X]) :
    aeval S q = ∑ l ∈ Finset.range d, q.coeff l • S ^ l := by
  have h1 : aeval S q = ∑ l ∈ Finset.range (q.natDegree + 1 + d), q.coeff l • S ^ l :=
    aeval_eq_sum_range' (by omega) S
  rw [h1]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_).symm
  rw [pow_eq_zero_of_ge h (by simpa using hl), smul_zero]

/-- A nonzero polynomial is `z^i r` with `r(0) ≠ 0`, and such an `r` is invertible modulo every power of `z`. -/
theorem exists_X_pow_mul {p : ℂ[X]} (hp : p ≠ 0) (N : ℕ) :
    ∃ (i : ℕ) (r s t : ℂ[X]), p = X ^ i * r ∧ s * r + t * X ^ N = 1 := by
  obtain ⟨r, h1, h2⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [C_0, sub_zero] at h1 h2
  have h4 : r.coeff 0 ≠ 0 := fun h => h2 (X_dvd_iff.2 h)
  have h5 : IsCoprime r X := by
    refine ⟨C (r.coeff 0)⁻¹, -(C (r.coeff 0)⁻¹ * r.divX), ?_⟩
    have e1 : X * r.divX + C (r.coeff 0) = r := X_mul_divX_add r
    have e2 : (C (r.coeff 0)⁻¹ : ℂ[X]) * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ h4, C_1]
    linear_combination e2 - (C (r.coeff 0)⁻¹ : ℂ[X]) * e1
  have h3 : IsCoprime r (X ^ N) := h5.pow_right
  obtain ⟨s, t, h⟩ := h3
  exact ⟨_, r, s, t, h1, h⟩

/-- `r(W) b = 0` implies `z^N ∣ r`, if `W^N = 0` and `W^{N-1} b ≠ 0`. -/
theorem X_pow_dvd_of_aeval {W : F →L[ℂ] F} {N : ℕ} (hN : W ^ N = 0) {b : F} (hb : (W ^ (N - 1)) b ≠ 0) {p : ℂ[X]}
    (hp : aeval W p b = 0) : X ^ N ∣ p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact dvd_zero _
  obtain ⟨i, r, s, t, h1, h2⟩ := exists_X_pow_mul hp0 N
  by_cases hi : N ≤ i
  · exact h1 ▸ (pow_dvd_pow X hi).mul_right r
  exfalso
  -- `W^i b = s(W) p(W) b = 0`
  have h3 : (W ^ i) b = 0 := by
    have e : (X ^ i : ℂ[X]) = s * p + X ^ i * t * X ^ N := by
      rw [h1]
      linear_combination (-(X ^ i : ℂ[X])) * h2
    rw [← aeval_X_pow_apply, e, map_add, add_apply, aeval_mul_apply, hp, map_zero, aeval_mul_apply,
      aeval_X_pow_apply, hN, zero_apply, map_zero, add_zero]
  refine hb ?_
  rw [show N - 1 = (N - 1 - i) + i by omega, pow_add_apply, h3, map_zero]

/-- If `ξ = g(W) b ∉ ran W^j`, `η = p(W) b`, `W^j η = 0` and `2 j + B ≤ N`, then `η = q(W) ξ` with `z^B ∣ q`. -/
theorem exists_poly {W : F →L[ℂ] F} {N : ℕ} (hN : W ^ N = 0) {b : F} (hb : (W ^ (N - 1)) b ≠ 0) {j B : ℕ}
    (hj : 2 * j + B ≤ N) {g p : ℂ[X]} (hξ : ∀ x, (W ^ j) x ≠ aeval W g b) (hη : (W ^ j) (aeval W p b) = 0) :
    ∃ q : ℂ[X], X ^ B ∣ q ∧ aeval W q (aeval W g b) = aeval W p b := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hξ 0 (by simp)
  obtain ⟨i, r, s, t, h1, h2⟩ := exists_X_pow_mul hg N
  have hi : i < j := by
    by_contra hcon
    refine hξ (aeval W (X ^ (i - j) * r) b) ?_
    rw [← aeval_X_pow_apply, ← aeval_mul_apply, ← mul_assoc, ← pow_add, show j + (i - j) = i by omega, ← h1]
  have h3 : X ^ N ∣ X ^ j * p := by
    refine X_pow_dvd_of_aeval hN hb ?_
    rw [aeval_mul_apply, aeval_X_pow_apply, hη]
  obtain ⟨p', hp'⟩ : X ^ (N - j) ∣ p := by
    rw [show N = j + (N - j) by omega, pow_add] at h3
    exact (mul_dvd_mul_iff_left (pow_ne_zero j X_ne_zero)).1 h3
  refine ⟨X ^ (N - j - i) * (p' * s), (pow_dvd_pow X (by omega)).mul_right _, ?_⟩
  have e : X ^ (N - j - i) * (p' * s) * g = p - X ^ (N - j) * p' * t * X ^ N := by
    rw [h1, hp']
    have e1 : (X ^ (N - j) : ℂ[X]) = X ^ (N - j - i) * X ^ i := by rw [← pow_add]; congr 1; omega
    rw [e1]
    linear_combination (X ^ (N - j - i) * X ^ i * p' : ℂ[X]) * h2
  rw [← aeval_mul_apply, e, map_sub, sub_apply, aeval_mul_apply _ _ (X ^ N), aeval_X_pow_apply, hN, zero_apply,
    map_zero, sub_zero]

end ISP.Base41
