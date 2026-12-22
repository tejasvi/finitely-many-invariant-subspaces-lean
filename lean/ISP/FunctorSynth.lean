import ISP.FunctorStep2
import ISP.AddTopAux

/-!
# Theorem 9.8 (`thm:functor`): analytic helpers for Step 3

* `synth c`: the synthesis operator `γ ↦ Σ' k, γ_k c_k` on `ℓ²(ℕ)`, for `Σ_k ‖c_k‖ < ∞`, with
  `‖synth c γ‖ ≤ ‖γ‖ Σ_k ‖c_k‖`.
* `L2 I = ⊕_{i ∈ I} ℓ²(ℕ)` (a finite `PiLp 2` sum), with the coordinate maps `prj i` and the injections `inj i`.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ell2_norm_apply_le (γ : ell2) (k : ℕ) : ‖γ k‖ ≤ ‖γ‖ :=
  lp.norm_apply_le_norm (by norm_num) γ k

theorem summable_smul_of_norm (c : ℕ → H) (hc : Summable fun k => ‖c k‖) (γ : ell2) :
    Summable fun k => γ k • c k :=
  Summable.of_norm_bounded (hc.mul_left ‖γ‖) fun k => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ell2_norm_apply_le γ k) (norm_nonneg _)

omit [CompleteSpace H] in
theorem norm_tsum_smul_le (c : ℕ → H) (hc : Summable fun k => ‖c k‖) (γ : ell2) :
    ‖∑' k, γ k • c k‖ ≤ ‖γ‖ * ∑' k, ‖c k‖ := by
  have hs : Summable fun k => ‖γ k • c k‖ := Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ell2_norm_apply_le γ k) (norm_nonneg _))
    (hc.mul_left ‖γ‖)
  calc ‖∑' k, γ k • c k‖ ≤ ∑' k, ‖γ k • c k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, ‖γ‖ * ‖c k‖ := Summable.tsum_le_tsum (fun k => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ell2_norm_apply_le γ k) (norm_nonneg _))
          hs (hc.mul_left ‖γ‖)
    _ = ‖γ‖ * ∑' k, ‖c k‖ := tsum_mul_left

/-- The synthesis operator `γ ↦ Σ' k, γ_k c_k` on `ℓ²(ℕ)` for `Σ_k ‖c_k‖ < ∞`. -/
noncomputable def synth (c : ℕ → H) (hc : Summable fun k => ‖c k‖) : ell2 →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun γ => ∑' k, γ k • c k
      map_add' := fun γ δ => by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (summable_smul_of_norm c hc γ).tsum_add (summable_smul_of_norm c hc δ)
      map_smul' := fun a γ => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_smul_of_norm c hc γ).tsum_const_smul a }
    (∑' k, ‖c k‖) fun γ => by
      rw [mul_comm]
      exact norm_tsum_smul_le c hc γ

theorem synth_apply (c : ℕ → H) (hc : Summable fun k => ‖c k‖) (γ : ell2) :
    synth c hc γ = ∑' k, γ k • c k := rfl

theorem norm_synth_apply_le (c : ℕ → H) (hc : Summable fun k => ‖c k‖) (γ : ell2) :
    ‖synth c hc γ‖ ≤ ‖γ‖ * ∑' k, ‖c k‖ := norm_tsum_smul_le c hc γ

theorem synth_single (c : ℕ → H) (hc : Summable fun k => ‖c k‖) (k : ℕ) (z : ℂ) :
    synth c hc (lp.single 2 k z) = z • c k := by
  classical
  rw [synth_apply, tsum_eq_single k]
  · simp [lp.single_apply]
  · intro k' hk'
    simp [lp.single_apply, hk']

/-- `L2 I = ⊕_{i ∈ I} ℓ²(ℕ)`. -/
abbrev L2 (I : Type) [Fintype I] : Type := PiLp 2 fun _ : I => ell2

section L2

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The `i`-th coordinate of `L2 I`. -/
noncomputable def prj (i : I) : L2 I →L[ℂ] ell2 := PiLp.proj 2 (fun _ : I => ell2) i

omit [DecidableEq I] in
@[simp] theorem prj_apply (i : I) (γ : L2 I) : prj i γ = γ i := rfl

/-- The `i`-th injection into `L2 I`. -/
noncomputable def inj (i : I) : ell2 →L[ℂ] L2 I :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ell2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : I => ell2) i

theorem inj_apply (i : I) (v : ell2) (i' : I) : inj i v i' = if i' = i then v else 0 := by
  simp only [inj, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  rw [PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
  change (Pi.single i v : I → ell2) i' = _
  rw [Pi.single_apply]

@[simp] theorem inj_apply_self (i : I) (v : ell2) : inj i v i = v := by
  rw [inj_apply, ite_eq_left rfl]

theorem inj_apply_ne {i i' : I} (h : i' ≠ i) (v : ell2) : inj i v i' = 0 := by
  rw [inj_apply, ite_eq_right h]

end L2

end Functor
end ISP
