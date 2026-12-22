import ISP.FunctorStep3b

/-!
# Theorem 9.8 (`thm:functor`), Step 3 (end): `T|_𝓡` is quasinilpotent if `T` is

`‖S^{k+r}‖ ≤ ‖X‖ ‖T^k‖` (`norm_S_pow_le`), since `S^{k+r} x = P_𝓡 (T^k X x, 0, 0)`; Gelfand's formula then gives
`spectralRadius S = 0` when `spectralRadius T = 0` (`S_qn`). The two Gelfand-formula lemmas are stated for normed
spaces (the versions in `ISP/AddTopAux.lean` are for inner product spaces).
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace NNReal ENNReal

/-- If `‖T^{n+1}‖ ≤ ε^{n+1}` for some `n`, for every `ε > 0`, then `T` is quasinilpotent (normed spaces). -/
theorem spectralRadius_eq_zero_of_forall' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖T ^ (n + 1)‖ ≤ ε ^ (n + 1)) : spectralRadius ℂ T = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨n, hn⟩ := h ε (NNReal.coe_pos.2 hε)
  rw [zero_add]
  have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ T n
  have hn' : ‖T ^ (n + 1)‖₊ ≤ ε ^ (n + 1) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow]
    exact hn
  have e : (1 / (n + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast
    rw [one_div]
  have hA : (‖T ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) ≤ (ε : ℝ≥0∞) := by
    calc (‖T ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ))
        ≤ ((ε : ℝ≥0∞) ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) := by
          gcongr
          exact_mod_cast hn'
      _ = ε := by rw [e, ENNReal.pow_rpow_inv_natCast (by omega)]
  have h1' : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hB : (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by positivity)
    rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact h1'
  calc spectralRadius ℂ T
      ≤ (‖T ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) *
          (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) := h1
    _ ≤ (ε : ℝ≥0∞) * 1 := mul_le_mul' hA hB
    _ = ε := mul_one _

/-- If `‖S^{k+r}‖ ≤ c ‖R^k‖` for all `k` and `R` is quasinilpotent, then so is `S` (`S` on a normed space). -/
theorem spectralRadius_eq_zero_of_pow_add_le' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (S : E →L[ℂ] E) (R : F →L[ℂ] F) (r : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ k : ℕ, ‖S ^ (k + r)‖ ≤ c * ‖R ^ k‖) (hR : spectralRadius ℂ R = 0) : spectralRadius ℂ S = 0 := by
  refine spectralRadius_eq_zero_of_forall' S fun ε hε => ?_
  have h1 := AddTopAux.norm_pow_le_of_spectralRadius R hR (half_pos hε)
  have hpos : 0 < ε ^ r := pow_pos hε _
  have h2 : ∀ᶠ k : ℕ in Filter.atTop, c * (1 / 2 : ℝ) ^ k < ε ^ r := by
    have h3 : Filter.Tendsto (fun k : ℕ => c * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds (c * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c
    rw [mul_zero] at h3
    exact (tendsto_order.1 h3).2 _ hpos
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((h1.and h2).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨k + r - 1, ?_⟩
  have hkr : k + r - 1 + 1 = k + r := by omega
  rw [hkr]
  calc ‖S ^ (k + r)‖ ≤ c * ‖R ^ k‖ := hS k
    _ ≤ c * (ε / 2) ^ k := mul_le_mul_of_nonneg_left hk1 hc
    _ = (c * (1 / 2) ^ k) * ε ^ k := by rw [div_eq_mul_inv, mul_pow, one_div]; ring
    _ ≤ ε ^ r * ε ^ k := mul_le_mul_of_nonneg_right hk2.le (by positivity)
    _ = ε ^ (k + r) := by ring

namespace Pre
namespace Seq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]
variable {P : Pre H M} (Q : P.Seq)

theorem norm_S_pow_le (k : ℕ) : ‖Q.S ^ (k + (P.n + 1))‖ ≤ ‖Q.X‖ * ‖(P.T ^ k : H →L[ℂ] H)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [S_pow_eq]
  calc ‖Q.R.orthogonalProjectionOnto (WithLp.toLp 2 (WithLp.toLp 2
        ((P.T ^ k) (Q.X x), (0 : Vsp P.p P.n)), (0 : L2 (Idx P))))‖
      ≤ ‖(WithLp.toLp 2 (WithLp.toLp 2 ((P.T ^ k) (Q.X x), (0 : Vsp P.p P.n)), (0 : L2 (Idx P))) :
          E (P := P))‖ := Submodule.norm_orthogonalProjectionOnto_apply_le _ _
    _ = ‖(P.T ^ k) (Q.X x)‖ := by rw [norm_toLp_zero, norm_toLp_zero]
    _ ≤ ‖(P.T ^ k : H →L[ℂ] H)‖ * ‖Q.X x‖ := (P.T ^ k).le_opNorm _
    _ ≤ ‖(P.T ^ k : H →L[ℂ] H)‖ * (‖Q.X‖ * ‖x‖) := by gcongr; exact Q.X.le_opNorm x
    _ = ‖Q.X‖ * ‖(P.T ^ k : H →L[ℂ] H)‖ * ‖x‖ := by ring

/-- `S` is quasinilpotent if `T` is. -/
theorem S_qn (hqn : spectralRadius ℂ P.T = 0) : spectralRadius ℂ Q.S = 0 :=
  spectralRadius_eq_zero_of_pow_add_le' Q.S P.T (P.n + 1) (ContinuousLinearMap.opNorm_nonneg Q.X)
    Q.norm_S_pow_le hqn

end Seq
end Pre
end Functor
end ISP
