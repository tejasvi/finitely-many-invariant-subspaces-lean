import FinInv.SpecMore

/-!
# Remark 2.3: members of a finite `Lat T` are hyperinvariant

Let `Lat T` be finite, `A T = T A` and `N ∈ Lat T`. For `t ∈ ℂ` with `|t| ‖A‖ ≤ 1/2` the operator `1 − tA` is
bounded below, `‖y‖ ≤ 2 ‖(1 − tA)y‖`, so `W_t = (1 − tA)N` is closed; it is invariant, since `1 − tA` commutes with
`T`. As `Lat T` is finite, one member `W` of `Lat T` equals `W_t` for a sequence of nonzero `t → 0`.

* `N ⊆ W`: for `x ∈ N`, `(1 − tA)x ∈ W` and `(1 − tA)x → x`, and `W` is closed.
* `AN ⊆ N`: for `x ∈ N` and such `t`, `x ∈ W_t` gives `x_t ∈ N` with `x_t − tAx_t = x`. Then `tAx_t = x_t − x ∈ N`, so
  `Ax_t ∈ N`; moreover `‖x_t‖ ≤ 2‖x‖` and `‖Ax − Ax_t‖ ≤ ‖A‖ |t| ‖Ax_t‖ ≤ 2 |t| ‖A‖² ‖x‖ → 0`, and `N` is closed.

This replaces the convergence of the orthogonal projections onto `(1 − ζ^{-1}A)N` used in the paper by the
finiteness of `Lat T`.
-/

namespace FinInv

open ISP

universe u

namespace More

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `‖y‖ ≤ 2 ‖(1 − tA)y‖` if `|t| ‖A‖ ≤ 1/2`. -/
theorem norm_le_two_mul (A : H →L[ℂ] H) {t : ℂ} (ht : ‖t‖ * ‖A‖ ≤ 1 / 2) (y : H) :
    ‖y‖ ≤ 2 * ‖(1 - t • A) y‖ := by
  have e1 : (t • A) y = t • A y := rfl
  have h1 : ‖(t • A) y‖ ≤ ‖t‖ * ‖A‖ * ‖y‖ := by
    rw [e1, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg t)
  have e2 : (1 - t • A) y = y - (t • A) y := rfl
  have h3 : ‖y‖ - ‖(t • A) y‖ ≤ ‖(1 - t • A) y‖ := by
    rw [e2]
    exact norm_sub_norm_le y _
  have h4 : ‖t‖ * ‖A‖ * ‖y‖ ≤ 1 / 2 * ‖y‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg y)
  linarith

/-- `(1 − tA)N` is closed for a closed subspace `N` if `|t| ‖A‖ ≤ 1/2`. -/
theorem isClosed_map [CompleteSpace H] (A : H →L[ℂ] H) {t : ℂ} (ht : ‖t‖ * ‖A‖ ≤ 1 / 2) {N : Submodule ℂ H}
    (hN : IsClosed (N : Set H)) :
    IsClosed ((N.map ((1 - t • A : H →L[ℂ] H) : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
  have : CompleteSpace ↥N := hN.completeSpace_coe
  let f : ↥N →L[ℂ] H := (1 - t • A) ∘L N.subtypeL
  have hf : AntilipschitzWith 2 f := f.antilipschitz_of_bound fun y => by
    have h := norm_le_two_mul A ht (y : H)
    have e : ((2 : NNReal) : ℝ) = 2 := by norm_num
    rw [e]
    exact h
  have hr : ((N.map ((1 - t • A : H →L[ℂ] H) : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) = Set.range f := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, rfl⟩
  rw [hr]
  exact hf.isClosed_range f.uniformContinuous

end More

open More in
/-- **Remark 2.3** (`rem:hyper`). -/
theorem rem_hyper : stmt_rem_hyper.{u} := by
  intro H _ _ _ T hfin A hAT N hN x hx
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ n, r n = ((n + 1 : ℝ) * (2 * ‖A‖ + 1))⁻¹ := ⟨_, fun n => rfl⟩
  have hr0 : ∀ n, 0 < r n := fun n => by
    rw [hr]
    positivity
  have hra : ∀ n, r n * ‖A‖ ≤ 1 / 2 := fun n => by
    rw [hr, inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg A) (Nat.cast_nonneg n : (0 : ℝ) ≤ n), norm_nonneg A,
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hrsmall : ∀ ε > 0, ∃ K : ℕ, ∀ n, K ≤ n → r n < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
    refine ⟨K, fun n hn => ?_⟩
    have hKn : (K : ℝ) ≤ n := Nat.cast_le.2 hn
    have hn' : ε⁻¹ < (n + 1 : ℝ) * (2 * ‖A‖ + 1) := by
      nlinarith [mul_nonneg (norm_nonneg A) (Nat.cast_nonneg n : (0 : ℝ) ≤ n), norm_nonneg A]
    rw [hr, inv_lt_comm₀ (by positivity) hε]
    exact hn'
  have hnorm : ∀ n, ‖((r n : ℝ) : ℂ)‖ * ‖A‖ ≤ 1 / 2 := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0 n).le]
    exact hra n
  let U : ℕ → H →L[ℂ] H := fun n => 1 - ((r n : ℝ) : ℂ) • A
  have hUapp : ∀ n v, U n v = v - ((r n : ℝ) : ℂ) • A v := fun n v => rfl
  have hATv : ∀ v, A (T v) = T (A v) := fun v => congrArg (fun F : H →L[ℂ] H => F v) hAT
  have hUT : ∀ n v, U n (T v) = T (U n v) := fun n v => by
    rw [hUapp, hUapp, hATv, map_sub, map_smul]
  let W : ℕ → Submodule ℂ H := fun n => N.map ((U n : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hW : ∀ n, W n ∈ Lat T := fun n => by
    refine ⟨isClosed_map A (hnorm n) hN.1, fun v hv => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hv
    exact Submodule.mem_map.2 ⟨T z, hN.2 z hz, hUT n z⟩
  have : Finite ↥(Lat T) := hfin.to_subtype
  obtain ⟨Y, hY⟩ := Finite.exists_infinite_fiber (fun n => (⟨W n, hW n⟩ : ↥(Lat T)))
  have hSinf := Set.infinite_coe_iff.1 hY
  have hbig : ∀ K : ℕ, ∃ n, K < n ∧ W n = (Y : Submodule ℂ H) := fun K => by
    obtain ⟨n, hnS, hKn⟩ := hSinf.exists_gt K
    have hn : (⟨W n, hW n⟩ : ↥(Lat T)) = Y := hnS
    exact ⟨n, hKn, congrArg Subtype.val hn⟩
  -- `N ⊆ W`
  have hNY : ∀ z ∈ N, z ∈ (Y : Submodule ℂ H) := fun z hz => by
    have hcl : IsClosed ((Y : Submodule ℂ H) : Set H) := Y.2.1
    rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hrsmall (ε / (‖A z‖ + 1)) (by positivity)
    obtain ⟨n, hKn, hn⟩ := hbig K
    refine ⟨U n z, ?_, ?_⟩
    · rw [← hn]
      exact ⟨z, hz, rfl⟩
    · rw [dist_eq_norm, hUapp, sub_sub_cancel, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hr0 n).le]
      have h1 := hK n hKn.le
      rw [lt_div_iff₀ (by positivity)] at h1
      calc r n * ‖A z‖ ≤ r n * (‖A z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (hr0 n).le
        _ < ε := h1
  -- `A N ⊆ N`
  have hcl : IsClosed (N : Set H) := hN.1
  rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := hrsmall (ε / (2 * ‖A‖ ^ 2 * ‖x‖ + 1)) (by positivity)
  obtain ⟨n, hKn, hn⟩ := hbig K
  have hxW : x ∈ W n := by
    rw [hn]
    exact hNY x hx
  obtain ⟨y, hy, hyx⟩ := hxW
  have hyx' : y - ((r n : ℝ) : ℂ) • A y = x := hyx
  have hyx'' : (1 - ((r n : ℝ) : ℂ) • A) y = x := hyx
  have hAy : A y ∈ N := by
    have h1 : ((r n : ℝ) : ℂ) • A y ∈ N := by
      have e : ((r n : ℝ) : ℂ) • A y = y - x := by
        rw [← hyx', sub_sub_cancel]
      rw [e]
      exact N.sub_mem hy hx
    have h2 := N.smul_mem (((r n : ℝ) : ℂ))⁻¹ h1
    rwa [inv_smul_smul₀ (by exact_mod_cast (hr0 n).ne')] at h2
  refine ⟨A y, hAy, ?_⟩
  have hy2 : ‖y‖ ≤ 2 * ‖x‖ := by
    have h := norm_le_two_mul A (hnorm n) y
    rwa [hyx''] at h
  have hxy : x - y = -(((r n : ℝ) : ℂ) • A y) := by
    rw [← hyx']
    abel
  have hnxy : ‖x - y‖ ≤ r n * (‖A‖ * ‖y‖) := by
    rw [hxy, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hr0 n).le]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm y) (hr0 n).le
  have hd : dist (A x) (A y) ≤ ‖A‖ * (r n * (‖A‖ * (2 * ‖x‖))) := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖A (x - y)‖ ≤ ‖A‖ * ‖x - y‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (r n * (‖A‖ * ‖y‖)) := mul_le_mul_of_nonneg_left hnxy (norm_nonneg _)
      _ ≤ ‖A‖ * (r n * (‖A‖ * (2 * ‖x‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hy2 (norm_nonneg A)) (hr0 n).le) (norm_nonneg A)
  have h1 := hK n hKn.le
  rw [lt_div_iff₀ (by positivity)] at h1
  calc dist (A x) (A y) ≤ ‖A‖ * (r n * (‖A‖ * (2 * ‖x‖))) := hd
    _ ≤ r n * (2 * ‖A‖ ^ 2 * ‖x‖ + 1) := by nlinarith [hr0 n]
    _ < ε := h1

end FinInv
