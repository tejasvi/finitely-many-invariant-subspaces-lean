import ISP.Spec10

/-!
# Lemmas 3.1 and 3.3: sequences and real-number lemmas

* The dimensions `d_n = D_1 ⋯ D_n` and the exponents `m_1 = 2`, `m_{n+1} = m_n − 2 + 2 d_n` satisfy, for
  `n ≥ 1`, `d_n ≥ 3`, `3 d_n ≤ d_{n+1}`, `2 ≤ m_n < d_n` and `m_n ≥ 4n − 2`; hence `m_n → ∞`.
* For contractions, `‖A^m − B^m‖ ≤ m ‖A − B‖`.
* Ratio estimates: if `|α − a| ≤ η b`, `|β − b| ≤ η b`, `|a| ≤ b` and `0 ≤ η ≤ 1/8`, then
  `β ≥ (1 − η) b` and `|α/β − a/b| ≤ 3η`; and if `x' ≤ (1 + η) x`, `y' ≥ (1 − η) y > 0`, then
  `x'/y' ≤ (1 + 3η) x/y`.
-/

namespace ISP

open scoped InnerProductSpace

namespace Persist

/-! ### The sequences `d_n` and `m_n` -/

section Seq

variable {D : ℕ → ℕ} (hD : ∀ n, 1 ≤ n → 3 ≤ D n)
include hD

theorem one_le_blockDim (n : ℕ) : 1 ≤ blockDim D n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    show 1 ≤ blockDim D n * D (n + 1)
    have := hD (n + 1) (by omega)
    nlinarith

theorem three_mul_blockDim_le (n : ℕ) : 3 * blockDim D n ≤ blockDim D (n + 1) := by
  show 3 * blockDim D n ≤ blockDim D n * D (n + 1)
  have := hD (n + 1) (by omega)
  nlinarith

theorem three_le_blockDim_succ (k : ℕ) : 3 ≤ blockDim D (k + 1) := by
  have h1 := three_mul_blockDim_le hD k
  have h2 := one_le_blockDim hD k
  omega

omit hD in
theorem mSeq_succ (k : ℕ) : mSeq D (k + 2) = mSeq D (k + 1) - 2 + 2 * blockDim D (k + 1) := rfl

/-- `2 ≤ m_{k+1} < d_{k+1}`. -/
theorem mSeq_bounds (k : ℕ) : 2 ≤ mSeq D (k + 1) ∧ mSeq D (k + 1) < blockDim D (k + 1) := by
  induction k with
  | zero =>
    have h : 3 ≤ blockDim D 1 := three_le_blockDim_succ hD 0
    exact ⟨le_rfl, by show 2 < blockDim D 1; omega⟩
  | succ k ih =>
    show 2 ≤ mSeq D (k + 2) ∧ mSeq D (k + 2) < blockDim D (k + 2)
    rw [mSeq_succ]
    have h1 : 3 * blockDim D (k + 1) ≤ blockDim D (k + 2) := three_mul_blockDim_le hD (k + 1)
    have h2 := three_le_blockDim_succ hD k
    omega

/-- `m_{k+1} ≥ 4k + 2`. -/
theorem mSeq_ge (k : ℕ) : 4 * k + 2 ≤ mSeq D (k + 1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    show 4 * (k + 1) + 2 ≤ mSeq D (k + 2)
    rw [mSeq_succ]
    have h1 := three_le_blockDim_succ hD k
    have h2 := (mSeq_bounds hD k).1
    omega

theorem tendsto_mSeq : Filter.Tendsto (mSeq D) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id
  rcases n with _ | k
  · exact Nat.zero_le _
  · have := mSeq_ge hD k
    show k + 1 ≤ mSeq D (k + 1)
    omega

end Seq

/-! ### Contractions -/

section Op

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_pow_le_one {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) (m : ℕ) : ‖B ^ m‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [pow_succ]
    calc ‖B ^ m * B‖ ≤ ‖B ^ m‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hB (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- `‖A^m − B^m‖ ≤ m ‖A − B‖` for contractions. -/
theorem norm_pow_sub_pow_le {A B : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (m : ℕ) :
    ‖A ^ m - B ^ m‖ ≤ m * ‖A - B‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : A ^ (m + 1) - B ^ (m + 1) = A * (A ^ m - B ^ m) + (A - B) * B ^ m := by
      rw [pow_succ' A, pow_succ' B, mul_sub, sub_mul]
      abel
    rw [e]
    calc ‖A * (A ^ m - B ^ m) + (A - B) * B ^ m‖
        ≤ ‖A‖ * ‖A ^ m - B ^ m‖ + ‖A - B‖ * ‖B ^ m‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * (m * ‖A - B‖) + ‖A - B‖ * 1 :=
          add_le_add (mul_le_mul hA ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (norm_pow_le_one hB m) (norm_nonneg _))
      _ = ((m + 1 : ℕ) : ℝ) * ‖A - B‖ := by
          push_cast
          ring

theorem norm_inner_le_of_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (X : F →L[ℂ] F) {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖⟪u, X v⟫_ℂ‖ ≤ ‖X‖ := by
  calc ‖⟪u, X v⟫_ℂ‖ ≤ ‖u‖ * ‖X v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖X‖ * ‖v‖) := mul_le_mul_of_nonneg_left (X.le_opNorm v) (norm_nonneg _)
    _ = ‖X‖ := by rw [hu, hv]; ring

end Op

/-! ### Ratio estimates -/

/-- If `|α − a| ≤ η b`, `|β − b| ≤ η b`, `|a| ≤ b` and `0 ≤ η ≤ 1/8`, then `β ≥ (1 − η) b` and
`|α/β − a/b| ≤ 3η`. -/
theorem ratio_step {a α : ℂ} {b β η : ℝ} (hb : 0 < b) (hab : ‖a‖ ≤ b) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 8) (h1 : ‖α - a‖ ≤ η * b) (h2 : |β - b| ≤ η * b) :
    (1 - η) * b ≤ β ∧ ‖α / (β : ℂ) - a / (b : ℂ)‖ ≤ 3 * η := by
  have hβ : (1 - η) * b ≤ β := by
    have := (abs_le.1 h2).1
    linarith
  have hβpos : 0 < β := lt_of_lt_of_le (by nlinarith) hβ
  refine ⟨hβ, ?_⟩
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβpos.ne'
  have e : α / (β : ℂ) - a / (b : ℂ) = ((α - a) * b - a * ((β : ℂ) - b)) / ((β : ℂ) * b) := by
    field_simp
    ring
  have hden : ‖(β : ℂ) * (b : ℂ)‖ = β * b := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβpos.le,
      Real.norm_of_nonneg hb.le]
  have hnum : ‖(α - a) * (b : ℂ) - a * ((β : ℂ) - b)‖ ≤ 2 * η * b * b := by
    have e2 : ((β : ℂ) - b) = ((β - b : ℝ) : ℂ) := by push_cast; ring
    calc ‖(α - a) * (b : ℂ) - a * ((β : ℂ) - b)‖
        ≤ ‖(α - a) * (b : ℂ)‖ + ‖a * ((β : ℂ) - b)‖ := norm_sub_le _ _
      _ = ‖α - a‖ * b + ‖a‖ * |β - b| := by
          rw [norm_mul, norm_mul, e2, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hb.le, Real.norm_eq_abs]
      _ ≤ η * b * b + b * (η * b) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hb.le) (mul_le_mul hab h2 (abs_nonneg _) hb.le)
      _ = 2 * η * b * b := by ring
  rw [e, norm_div, hden, div_le_iff₀ (mul_pos hβpos hb)]
  have h3 : 0 ≤ η * (1 - 3 * η) * (b * b) :=
    mul_nonneg (mul_nonneg hη0 (by linarith)) (mul_self_nonneg b)
  have h4 : (1 - η) * b * (3 * η * b) ≤ β * (3 * η * b) :=
    mul_le_mul_of_nonneg_right hβ (by positivity)
  nlinarith

/-- If `x' ≤ (1 + η) x` and `y' ≥ (1 − η) y > 0` with `0 ≤ η ≤ 1/8`, then `x'/y' ≤ (1 + 3η) x/y`. -/
theorem frac_step {x x' y y' η : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 8) (h1 : x' ≤ (1 + η) * x) (h2 : (1 - η) * y ≤ y') :
    x' / y' ≤ (1 + 3 * η) * (x / y) := by
  have hy1 : 0 < (1 - η) * y := mul_pos (by linarith) hy
  have hy' : 0 < y' := lt_of_lt_of_le hy1 h2
  calc x' / y' ≤ ((1 + η) * x) / ((1 - η) * y) :=
        div_le_div₀ (mul_nonneg (by linarith) hx) h1 hy1 h2
    _ = ((1 + η) / (1 - η)) * (x / y) := by rw [mul_div_mul_comm]
    _ ≤ (1 + 3 * η) * (x / y) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hx hy.le)
        rw [div_le_iff₀ (by linarith)]
        nlinarith

end Persist

end ISP
