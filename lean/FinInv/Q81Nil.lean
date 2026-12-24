import FinInv.Base0C

/-!
# Nilpotent operators close to diagonal ones, for several connected sets

`exists_nil_family`: let `K_j`, `j ∈ I`, be finitely many connected sets with `0 ∈ K_j`, and let `ζ_j ∈ K_j`. There are
`n`, cyclic nilpotent operators `V_j` on `ℂⁿ`, one orthonormal basis `f`, and numbers `ν_{j,i} ∈ K_j` such that `V_j` is
close to the operator with `f_i ↦ ν_{j,i} f_i`. For one index `i₀` one has `ν_{j,i₀} = ζ_j` for all `j`, and for some
index `i₁` one has `ν_{j,i₁} = 0` for all `j`.

This is Lemma 4.3 of T. S. Tomar, "Operators with finitely many invariant subspaces", for several sets, with the same
dimension for all `j`. As in `FinInv/Base0C.lean`, `V_j = p_j(V)` for a nilpotent `V` close to a self-adjoint operator
and polynomials `p_j`; here `V` is the same for all `j`. Since `V` has a kernel, the self-adjoint operator has an
eigenvalue close to `0`, and this gives `i₁`.
-/

namespace FinInv.Q81

open Polynomial FinInv.Base0 ISP.Base41

/-- A diagonal operator close to an operator with a kernel has a small entry. -/
theorem exists_small_entry {n : ℕ} {V : Cn n →L[ℂ] Cn n} (f : OrthonormalBasis (Fin n) ℂ (Cn n)) {ν : Fin n → ℂ}
    {η : ℝ} (hη : 0 ≤ η) (hV : ‖V - dgo f ν‖ ≤ η) {x : Cn n} (hx0 : x ≠ 0) (hx : V x = 0) : ∃ i, ‖ν i‖ ≤ η := by
  by_contra hcon
  push Not at hcon
  have h1 : ‖dgo f ν x‖ ≤ η * ‖x‖ := by
    have h2 : dgo f ν x = -((V - dgo f ν) x) := by
      rw [sub_apply, hx, zero_sub, neg_neg]
    rw [h2, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have h2 : ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (f i) x‖ ^ 2 := by
    rw [← norm_sum_sq f.orthonormal fun i => inner ℂ (f i) x]
    congr 2
    conv_lhs => rw [← f.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [f.repr_apply_apply]
  have h3 : ‖dgo f ν x‖ ^ 2 = ∑ i, ‖ν i * inner ℂ (f i) x‖ ^ 2 := by
    rw [dgo_apply]
    exact norm_sum_sq f.orthonormal fun i => ν i * inner ℂ (f i) x
  obtain ⟨i₀, hi₀⟩ : ∃ i, inner ℂ (f i) x ≠ 0 := by
    by_contra h
    push Not at h
    have h4 : ‖x‖ ^ 2 = 0 := by
      rw [h2]
      exact Finset.sum_eq_zero fun i _ => by rw [h i, norm_zero]; norm_num
    exact hx0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  have h5 : η ^ 2 * ‖x‖ ^ 2 < ‖dgo f ν x‖ ^ 2 := by
    rw [h2, h3, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη (hcon i).le 2) (by positivity)
    · rw [norm_mul, mul_pow]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hcon i₀) hη two_ne_zero) (by positivity)
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h6
  exact not_lt.2 h6 h5

/-- **Lemma 4.3 for several sets.** -/
theorem exists_nil_family {I : Type} [Fintype I] {K : I → Set ℂ} (hK : ∀ j, IsConnected (K j)) (h0 : ∀ j, (0 : ℂ) ∈ K j)
    {ζ : I → ℂ} (hζ : ∀ j, ζ j ∈ K j) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (V : I → Cn n →L[ℂ] Cn n) (f : OrthonormalBasis (Fin n) ℂ (Cn n)) (ν : I → Fin n → ℂ)
      (i₀ i₁ : Fin n), (∀ j, V j ^ n = 0) ∧ (∀ j, ∃ v, (V j ^ (n - 1)) v ≠ 0) ∧ (∀ j i, ν j i ∈ K j) ∧
        (∀ j, ν j i₀ = ζ j) ∧ (∀ j, ν j i₁ = 0) ∧ ∀ j, ‖V j - dgo f (ν j)‖ < ε := by
  choose p hp0 hp1 hpζ hpS using fun j => exists_path_poly (hK j) (h0 j) (hζ j) (show 0 < ε / 4 by linarith)
  set w : ℝ := ∑ j, wt (p j) with hw
  have hwj : ∀ j, wt (p j) ≤ w := fun j =>
    Finset.single_le_sum (f := fun j => wt (p j)) (fun j _ => wt_nonneg _) (Finset.mem_univ j)
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun j _ => wt_nonneg _
  set η : ℝ := min (1 / 4) (ε / (4 * (w + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hwη : ∀ j, wt (p j) * η ≤ ε / 4 := fun j => by
    calc wt (p j) * η ≤ (w + 1) * (ε / (4 * (w + 1))) :=
          mul_le_mul (by linarith [hwj j]) (min_le_right _ _) hη0.le (by linarith)
      _ = ε / 4 := by field_simp
  obtain ⟨n, hn, V, f, h, i₀, hV, ⟨v, hv⟩, hh, hi₀, hVH⟩ := exists_nil_near_selfadjoint hη0
  set D := dgo f fun i => (h i : ℂ) with hD
  have hD1 : ‖D‖ ≤ 1 / 2 := norm_dgo_le f.orthonormal (by norm_num) fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hh i
  have hV1 : ‖V‖ ≤ 1 := by
    have h1 : ‖V‖ ≤ ‖V - D‖ + ‖D‖ := by simpa using norm_add_le (V - D) D
    linarith
  -- an entry close to `0`
  obtain ⟨i₁, hi₁⟩ : ∃ i, ‖(h i : ℂ)‖ ≤ η := by
    refine exists_small_entry f hη0.le hVH hv ?_
    rw [← pow_succ_apply, Nat.sub_add_cancel hn, hV]
    rfl
  have hne : i₁ ≠ i₀ := fun h1 => by
    rw [h1, hi₀] at hi₁
    have h2 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real]
      norm_num
    rw [h2] at hi₁
    linarith
  choose μ hμ1 hμ2 using fun j i => hpS j (h i) (hh i)
  let ν : I → Fin n → ℂ := fun j i => if i = i₀ then ζ j else if i = i₁ then 0 else μ j i
  have hν : ∀ j i, ‖(p j).eval (h i : ℂ) - ν j i‖ ≤ ε / 4 := fun j i => by
    dsimp only [ν]
    split_ifs with h1 h2
    · rw [h1, hi₀]
      exact hpζ j
    · rw [h2, sub_zero]
      have h3 := price (x := (h i₁ : ℂ)) (y := 0) (hi₁.trans (by linarith)) (by rw [norm_zero]; norm_num) (p j)
      have h4 : (aeval (0 : ℂ) (p j) : ℂ) = 0 := by
        rw [coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero, hp0]
      rw [h4, sub_zero, sub_zero, coe_aeval_eq_eval] at h3
      exact h3.trans ((mul_le_mul_of_nonneg_left hi₁ (wt_nonneg _)).trans (hwη j))
    · exact hμ2 j i
  refine ⟨n, hn, fun j => aeval V (p j), f, ν, i₀, i₁, fun j => (aeval_pow_apply_ne hn hV hv (hp0 j) (hp1 j)).1,
    fun j => ⟨v, (aeval_pow_apply_ne hn hV hv (hp0 j) (hp1 j)).2⟩, fun j i => ?_, fun j => ite_eq_left rfl, fun j => ?_,
    fun j => ?_⟩
  · dsimp only [ν]
    split_ifs
    · exact hζ j
    · exact h0 j
    · exact hμ1 j i
  · dsimp only [ν]
    rw [ite_eq_right hne, ite_eq_left rfl]
  · have h3 : aeval V (p j) - dgo f (ν j) =
        (aeval V (p j) - aeval D (p j)) + dgo f fun i => (p j).eval (h i : ℂ) - ν j i := by
      rw [← dgo_sub, ← aeval_dgo_basis, ← hD]
      abel
    have h4 := norm_dgo_le f.orthonormal (by linarith : (0 : ℝ) ≤ ε / 4) (hν j)
    have h5 : ‖aeval V (p j) - aeval D (p j)‖ ≤ ε / 4 :=
      (price hV1 (hD1.trans (by norm_num)) (p j)).trans
        ((mul_le_mul_of_nonneg_left hVH (wt_nonneg _)).trans (hwη j))
    rw [h3]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

end FinInv.Q81
