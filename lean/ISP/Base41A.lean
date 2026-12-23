import Mathlib

/-!
# Polynomials in contractions, and products of linear factors

Preparations for a quasinilpotent operator with a prescribed finite lattice of invariant subspaces, as in Section 4 of
T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), called [Ops] below.

* `wt q = ∑ j |c_j|` for a polynomial `q = ∑ c_j z^j` (in the paper `|q|_1`).
* `price` (`eq:price`): `‖q(x) - q(y)‖ ≤ wt q * ‖x - y‖` for `‖x‖, ‖y‖ ≤ 1` in a complex normed algebra. The powers are
  telescoped (`norm_pow_sub_pow_le`).
* `exists_cancel` (`eq:cancel`): for `τ > 0`, `u, v ∈ ℂ` and `d` there is `n₀` such that for every `n ≥ n₀` there are
  numbers `a_0 = u`, `a_{n+1} = v` and `|a_j| ≤ τ` for `0 < j ≤ n` with `∏_{j < n+2} (1 - a_j z) ≡ 1` modulo `z^d`.
  As in the paper, a product `1 + c z^k + O(z^{k+1})` is multiplied by `(1 - (c/m) z^k)^m` with `m > |c| / τ^k`, and
  `1 - (c/m) z^k` is the product of the factors `1 - α z` over the `k` numbers `α` with `α^k = c/m`
  (`exists_factors`, `exists_step_cancel`).
-/

namespace ISP.Base41

open Polynomial

/-! ### The price of a polynomial -/

/-- `|q|_1 = ∑ j |c_j|` for `q = ∑ c_j z^j`. -/
noncomputable def wt (q : ℂ[X]) : ℝ := ∑ j ∈ Finset.range (q.natDegree + 1), (j : ℝ) * ‖q.coeff j‖

theorem wt_nonneg (q : ℂ[X]) : 0 ≤ wt q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

theorem wt_eq {q : ℂ[X]} {N : ℕ} (h : q.natDegree < N) : wt q = ∑ j ∈ Finset.range N, (j : ℝ) * ‖q.coeff j‖ := by
  refine Finset.sum_subset (Finset.range_mono h) fun j _ hj => ?_
  have hj' : q.natDegree < j := by simpa using hj
  rw [coeff_eq_zero_of_natDegree_lt hj', norm_zero, mul_zero]

theorem wt_smul (c : ℂ) (q : ℂ[X]) : wt (c • q) = ‖c‖ * wt q := by
  rw [wt_eq (lt_of_le_of_lt (natDegree_smul_le c q) (Nat.lt_succ_self _)), wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_smul, smul_eq_mul, norm_mul]
  ring

theorem wt_add_le (p q : ℂ[X]) : wt (p + q) ≤ wt p + wt q := by
  have h1 : (p + q).natDegree < p.natDegree + q.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_add_le p q) (by omega)
  rw [wt_eq h1, wt_eq (show p.natDegree < p.natDegree + q.natDegree + 1 by omega),
    wt_eq (show q.natDegree < p.natDegree + q.natDegree + 1 by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [coeff_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)

variable {A : Type*} [NormedRing A]

theorem norm_pow_mul_le {x : A} (hx : ‖x‖ ≤ 1) (n : ℕ) (z : A) : ‖x ^ n * z‖ ≤ ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ih)

theorem norm_pow_sub_pow_le {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have h1 : ‖(x ^ n - y ^ n) * y‖ ≤ ‖x ^ n - y ^ n‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
    rw [e]
    push_cast
    linarith [norm_add_le (x ^ n * (x - y)) ((x ^ n - y ^ n) * y), norm_pow_mul_le hx n (x - y)]

/-- **The price of a polynomial** (`eq:price`). -/
theorem price [NormedAlgebra ℂ A] {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (q : ℂ[X]) :
    ‖aeval x q - aeval y q‖ ≤ wt q * ‖x - y‖ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib, wt, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← smul_sub, norm_smul]
  calc ‖q.coeff j‖ * ‖x ^ j - y ^ j‖ ≤ ‖q.coeff j‖ * (j * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hx hy j) (norm_nonneg _)
    _ = j * ‖q.coeff j‖ * ‖x - y‖ := by ring

/-! ### Products of linear factors -/

/-- `∏ (1 - a z)` over the list `l`. -/
noncomputable def lprod (l : List ℂ) : ℂ[X] := (l.map fun a => 1 - C a * X).prod

theorem lprod_append (l l' : List ℂ) : lprod (l ++ l') = lprod l * lprod l' := by
  simp [lprod]

/-- `1 - b z^k` is a product of `k` linear factors `1 - α z` with `|α|^k = |b|`. -/
theorem exists_factors {k : ℕ} (hk : 0 < k) (b : ℂ) :
    ∃ l : List ℂ, lprod l = 1 - C b * X ^ k ∧ ∀ a ∈ l, ‖a‖ ^ k = ‖b‖ := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq b hk
  have hprim := Complex.isPrimitiveRoot_exp k hk.ne'
  refine ⟨(nthRootsFinset k (1 : ℂ)).toList.map fun ζ => ζ * α, ?_, fun a ha => ?_⟩
  · have h1 : lprod ((nthRootsFinset k (1 : ℂ)).toList.map fun ζ => ζ * α) =
        ∏ ζ ∈ nthRootsFinset k (1 : ℂ), (1 - C (ζ * α) * X) := by
      rw [lprod, List.map_map]
      exact Finset.prod_map_toList _ _
    rw [h1]
    refine Polynomial.funext fun t => ?_
    rw [eval_prod]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    have h2 : ∀ y : ℂ, ∏ ζ ∈ nthRootsFinset k (1 : ℂ), (1 - ζ * y) = 1 - y ^ k := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [hk.ne']
      · have h3 := congrArg (eval y⁻¹) (X_pow_sub_one_eq_prod hk hprim)
        rw [eval_prod] at h3
        simp only [eval_sub, eval_one, eval_C, eval_X, eval_pow] at h3
        have h4 : ∀ ζ ∈ nthRootsFinset k (1 : ℂ), 1 - ζ * y = y * (y⁻¹ - ζ) := fun ζ _ => by
          field_simp
        rw [Finset.prod_congr rfl h4, Finset.prod_mul_distrib, Finset.prod_const, hprim.card_nthRootsFinset, ← h3,
          mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hy), mul_one]
    have h5 := h2 (α * t)
    rw [mul_pow, hα] at h5
    rw [← h5]
    exact Finset.prod_congr rfl fun ζ _ => by ring
  · obtain ⟨ζ, hζ, rfl⟩ := List.mem_map.1 ha
    have h1 : ζ ^ k = 1 := (mem_nthRootsFinset hk (1 : ℂ)).1 (Finset.mem_toList.1 hζ)
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one h1 hk.ne', one_mul, ← norm_pow, hα]

theorem one_sub_pow_eq (y : ℂ[X]) (m : ℕ) : ∃ s, (1 - y) ^ m = 1 - m * y + y ^ 2 * s := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨m + s * (1 - y), ?_⟩
    rw [pow_succ, hs]
    push_cast
    ring

theorem lprod_flatten (m : ℕ) (l : List ℂ) : lprod (List.replicate m l).flatten = lprod l ^ m := by
  induction m with
  | zero => simp [lprod]
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, lprod_append, ih, pow_succ']

/-- One step: a product `≡ 1` modulo `z^k` is multiplied by linear factors with small coefficients such that the result
is `≡ 1` modulo `z^{k+1}`. -/
theorem exists_step_cancel {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hk : 0 < k) {Q : ℂ[X]} (hQ : X ^ k ∣ Q - 1) :
    ∃ l : List ℂ, (∀ a ∈ l, ‖a‖ ≤ τ) ∧ X ^ (k + 1) ∣ Q * lprod l - 1 := by
  obtain ⟨R, hR⟩ := hQ
  obtain ⟨R', hR'⟩ : ∃ R', R = C (R.coeff 0) + X * R' := by
    refine ⟨R.divX, ?_⟩
    rw [add_comm, X_mul_divX_add]
  set c := R.coeff 0 with hc
  obtain ⟨m, hm⟩ := exists_nat_gt (‖c‖ / τ ^ k)
  have hτk : 0 < τ ^ k := pow_pos hτ k
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hτk.le) hm
  have hm0' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  obtain ⟨l, hl, hl'⟩ := exists_factors hk (c / m)
  refine ⟨(List.replicate m l).flatten, fun a ha => ?_, ?_⟩
  · have ha' : a ∈ l := by
      obtain ⟨l', h1, h2⟩ := List.mem_flatten.1 ha
      rwa [List.eq_of_mem_replicate h1] at h2
    have h1 : ‖a‖ ^ k < τ ^ k := by
      rw [hl' a ha', norm_div, Complex.norm_natCast, div_lt_iff₀ hm0]
      rwa [div_lt_iff₀ hτk, mul_comm] at hm
    exact (lt_of_pow_lt_pow_left₀ k hτ.le h1).le
  · obtain ⟨s, hs⟩ := one_sub_pow_eq (C (c / m) * X ^ k) m
    rw [lprod_flatten, hl, hs]
    have e1 : (m : ℂ[X]) * (C (c / m) * X ^ k) = C c * X ^ k := by
      have : (m : ℂ[X]) = C (m : ℂ) := by simp
      rw [this, ← mul_assoc, ← C_mul, mul_div_cancel₀ c hm0']
    have e2 : Q = 1 + X ^ k * (C c + X * R') := by
      rw [← hR', ← hR]
      ring
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [e1, e2]
    refine ⟨R' - X ^ j * (C c + X * R') * C c + X ^ j * C (c / m) ^ 2 * s * (1 + X ^ (j + 1) * (C c + X * R')), ?_⟩
    ring

/-- Linear factors with small coefficients that make a product `≡ 1` modulo `z^d`. -/
theorem exists_cancel_list {τ : ℝ} (hτ : 0 < τ) {Q : ℂ[X]} (hQ : X ∣ Q - 1) (d : ℕ) :
    ∃ l : List ℂ, (∀ a ∈ l, ‖a‖ ≤ τ) ∧ X ^ d ∣ Q * lprod l - 1 := by
  have h : ∀ k : ℕ, ∃ l : List ℂ, (∀ a ∈ l, ‖a‖ ≤ τ) ∧ X ^ (k + 1) ∣ Q * lprod l - 1 := by
    intro k
    induction k with
    | zero => exact ⟨[], by simp, by simpa [lprod] using hQ⟩
    | succ k ih =>
      obtain ⟨l, h1, h2⟩ := ih
      obtain ⟨l', h3, h4⟩ := exists_step_cancel hτ (Nat.succ_pos k) h2
      refine ⟨l ++ l', fun a ha => (List.mem_append.1 ha).elim (h1 a) (h3 a), ?_⟩
      rwa [lprod_append, ← mul_assoc]
  obtain ⟨l, h1, h2⟩ := h d
  exact ⟨l, h1, (pow_dvd_pow X (Nat.le_succ d)).trans h2⟩

theorem prod_getD (l : List ℂ) : ∀ n, l.length ≤ n → ∏ j ∈ Finset.range n, (1 - C (l.getD j 0) * X) = lprod l := by
  induction l with
  | nil => intro n _; simp [lprod]
  | cons a l ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Finset.prod_range_succ']
    have h := ih n (by simpa using hn)
    simp only [List.getD_cons_succ, List.getD_cons_zero, h]
    rw [mul_comm]
    simp only [lprod, List.map_cons, List.prod_cons]

/-- **The coefficients `a_j`** (`eq:cancel`). -/
theorem exists_cancel {τ : ℝ} (hτ : 0 < τ) (u v : ℂ) (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ a : ℕ → ℂ, a 0 = u ∧ a (n + 1) = v ∧ (∀ j, 0 < j → j ≤ n → ‖a j‖ ≤ τ) ∧
      X ^ d ∣ ∏ j ∈ Finset.range (n + 2), (1 - C (a j) * X) - 1 := by
  obtain ⟨l, h1, h2⟩ := exists_cancel_list hτ (Q := (1 - C u * X) * (1 - C v * X))
    ⟨-C u - C v + C u * C v * X, by ring⟩ d
  refine ⟨l.length, fun n hn => ⟨fun j => if j = 0 then u else if j = n + 1 then v else l.getD (j - 1) 0,
    by simp, by simp, fun j hj hjn => ?_, ?_⟩⟩
  · have h3 : j ≠ 0 := by omega
    have h4 : j ≠ n + 1 := by omega
    simp only [h3, h4, ite_false]
    by_cases h5 : j - 1 < l.length
    · rw [List.getD_eq_getElem _ _ h5]
      exact h1 _ (List.getElem_mem h5)
    · rw [List.getD_eq_default _ _ (by omega), norm_zero]
      exact hτ.le
  · have h3 : ∏ j ∈ Finset.range n, (1 - C ((fun j => if j = 0 then u else if j = n + 1 then v else
        l.getD (j - 1) 0) (j + 1)) * X) = lprod l := by
      rw [← prod_getD l n hn]
      refine Finset.prod_congr rfl fun j hj => ?_
      have h4 : j ≠ n := (Finset.mem_range.1 hj).ne
      simp [h4]
    rw [Finset.prod_range_succ, Finset.prod_range_succ', h3]
    convert h2 using 2
    simp
    ring

end ISP.Base41
