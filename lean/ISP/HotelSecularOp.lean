import ISP.HotelSecularReal

/-!
# Rank-one perturbation of a diagonal operator: the operator

Let `(b_k)` be a Hilbert basis of `E` and let `λ` satisfy `Hyp`. Put `α_k = (λ_k t_k)^{1/2}`,
`x = ∑ α_k b_k`, `Λ = ∑ λ_k b_k ⊗ b_k` (so `Λ v = ∑ λ_k ⟨b_k, v⟩ b_k`) and `K = Λ + x ⊗ x`
(so `K v = Λ v + ⟨x, v⟩ x`).

* `K` is compact (`Λ` is a norm-convergent sum of rank-one operators) and selfadjoint, and
  `⟨v, K v⟩ = ∑ λ_k |⟨b_k, v⟩|² + |⟨x, v⟩|²`.
* For a root `μ > 0` of the secular equation `g(μ) = 1` off `{λ_j}`, the vector
  `e_μ = ∑_j α_j / (μ - λ_j) b_j` satisfies `K e_μ = μ e_μ`.
* Conversely, if `K v = μ v` with `v ≠ 0`, then `⟨x, v⟩ ≠ 0`, `μ ≠ λ_j`,
  `⟨b_j, v⟩ = α_j ⟨x, v⟩ / (μ - λ_j)`, `μ > 0` and `g(μ) = 1`; hence `μ = μ_k` for the root
  `μ_k` in the interval containing `μ`, and `v = ⟨x, v⟩ e_{μ_k}`.
-/

namespace ISP.Secular

open scoped InnerProductSpace
open InnerProductSpace Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The vector with coordinates `c` in the Hilbert basis `b`. -/
noncomputable def vecT (b : HilbertBasis ℕ ℂ E) (c : ℕ → ℂ) : E := ∑' i, c i • b i

/-- A square-summable sequence as an element of `ℓ²`. -/
noncomputable def toL2 (c : ℕ → ℂ) (hc : Summable fun j => ‖c j‖ ^ 2) :
    lp (fun _ : ℕ => ℂ) 2 :=
  ⟨c, memℓp_gen (by simpa using hc)⟩

lemma inner_vecT (b : HilbertBasis ℕ ℂ E) {c : ℕ → ℂ} (hc : Summable fun j => ‖c j‖ ^ 2)
    (j : ℕ) : ⟪b j, vecT b c⟫_ℂ = c j := by
  have e : vecT b c = b.repr.symm (toL2 c hc) := (b.hasSum_repr_symm (toL2 c hc)).tsum_eq
  rw [e, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma ext_b (b : HilbertBasis ℕ ℂ E) {u v : E} (huv : ∀ j, ⟪b j, u⟫_ℂ = ⟪b j, v⟫_ℂ) :
    u = v := by
  apply b.repr.injective
  refine lp.ext (funext fun j => ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply, huv j]

lemma inner_b_b (b : HilbertBasis ℕ ℂ E) (i j : ℕ) :
    ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 b.orthonormal i j

/-- The coordinates `α_k = (λ_k t_k)^{1/2}` of the perturbing vector. -/
noncomputable def alpha (lam : ℕ → ℝ) (k : ℕ) : ℝ := Real.sqrt (w lam k)

/-- The perturbing vector `x = ∑ α_k b_k`. -/
noncomputable def xvec (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) : E :=
  vecT b fun j => (alpha lam j : ℂ)

/-- The diagonal operator `Λ = ∑ λ_k b_k ⊗ b_k`. -/
noncomputable def diag (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) : E →L[ℂ] E :=
  ∑' j, (lam j : ℂ) • rankOne ℂ (b j) (b j)

/-- The rank-one perturbation `K = Λ + x ⊗ x`. -/
noncomputable def Kop (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) : E →L[ℂ] E :=
  diag b lam + rankOne ℂ (xvec b lam) (xvec b lam)

/-- The vector `e_μ = ∑_j α_j / (μ - λ_j) b_j`. -/
noncomputable def evec (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) (μ : ℝ) : E :=
  vecT b fun j => ((alpha lam j / (μ - lam j) : ℝ) : ℂ)

/-- The normalized vector `e_μ / ‖e_μ‖`. -/
noncomputable def phiv (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) (μ : ℝ) : E :=
  ((‖evec b lam μ‖ : ℂ)⁻¹) • evec b lam μ

lemma isCompactOperator_rankOne (y z : E) : IsCompactOperator (rankOne ℂ y z) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ z)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ y)

namespace Hyp

variable {lam : ℕ → ℝ} (h : Hyp lam) (b : HilbertBasis ℕ ℂ E)
include h

lemma alpha_pos (j : ℕ) : 0 < alpha lam j := Real.sqrt_pos.2 (h.w_pos j)

lemma alpha_mul_self (j : ℕ) : alpha lam j * alpha lam j = w lam j :=
  Real.mul_self_sqrt (h.w_pos j).le

lemma summable_alpha : Summable fun j => ‖((alpha lam j : ℝ) : ℂ)‖ ^ 2 := by
  have e : (fun j => ‖((alpha lam j : ℝ) : ℂ)‖ ^ 2) = w lam := by
    funext j
    rw [Complex.norm_real, Real.norm_of_nonneg (h.alpha_pos j).le, alpha,
      Real.sq_sqrt (h.w_pos j).le]
  rw [e]
  exact h.summable_w

lemma inner_b_x (j : ℕ) : ⟪b j, xvec b lam⟫_ℂ = alpha lam j :=
  inner_vecT b h.summable_alpha j

lemma inner_x_b (j : ℕ) : ⟪xvec b lam, b j⟫_ℂ = alpha lam j := by
  rw [← inner_conj_symm, h.inner_b_x b j, Complex.conj_ofReal]

lemma summable_evec {μ : ℝ} (hμ : 0 < μ) :
    Summable fun j => ‖((alpha lam j / (μ - lam j) : ℝ) : ℂ)‖ ^ 2 := by
  have e : (fun j => ‖((alpha lam j / (μ - lam j) : ℝ) : ℂ)‖ ^ 2) =
      fun j => w lam j / (μ - lam j) ^ 2 := by
    funext j
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, alpha, Real.sq_sqrt (h.w_pos j).le]
  rw [e]
  exact h.summable_g_sq hμ

lemma inner_b_evec {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    ⟪b j, evec b lam μ⟫_ℂ = ((alpha lam j / (μ - lam j) : ℝ) : ℂ) :=
  inner_vecT b (h.summable_evec hμ) j

lemma inner_x_evec {μ : ℝ} (hμ : 0 < μ) : ⟪xvec b lam, evec b lam μ⟫_ℂ = (g lam μ : ℂ) := by
  rw [← b.tsum_inner_mul_inner (xvec b lam) (evec b lam μ), g, Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  rw [h.inner_x_b b, h.inner_b_evec b hμ, ← Complex.ofReal_mul, ← mul_div_assoc,
    h.alpha_mul_self]

lemma evec_ne_zero {k : ℕ} {μ : ℝ} (hk : InI lam k μ) : evec b lam μ ≠ 0 := by
  intro h0
  have h1 := h.inner_b_evec b (h.InI_pos hk) k
  rw [h0, inner_zero_right] at h1
  have h2 : alpha lam k / (μ - lam k) ≠ 0 :=
    div_ne_zero (h.alpha_pos k).ne' (sub_ne_zero.2 (h.InI_ne hk k))
  exact h2 (by exact_mod_cast h1.symm)

lemma norm_phiv {k : ℕ} {μ : ℝ} (hk : InI lam k μ) : ‖phiv b lam μ‖ = 1 :=
  norm_smul_inv_norm (h.evec_ne_zero b hk)

lemma evec_eq {k : ℕ} {μ : ℝ} (hk : InI lam k μ) :
    evec b lam μ = (‖evec b lam μ‖ : ℂ) • phiv b lam μ := by
  have hn : (‖evec b lam μ‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 (h.evec_ne_zero b hk)).ne'
  rw [phiv, smul_smul, mul_inv_cancel₀ hn, one_smul]

end Hyp

section Complete

variable [CompleteSpace E]

lemma isSelfAdjoint_rankOne (y : E) : IsSelfAdjoint (rankOne ℂ y y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact adjoint_rankOne y y

lemma isSelfAdjoint_diag (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) :
    IsSelfAdjoint (diag b lam) := by
  unfold IsSelfAdjoint diag
  rw [tsum_star]
  refine tsum_congr fun j => ?_
  rw [star_smul, (isSelfAdjoint_rankOne (b j)).star_eq]
  congr 1
  rw [← starRingEnd_apply]
  exact Complex.conj_ofReal (lam j)

lemma isSymmetric_K (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) :
    (Kop b lam : E →ₗ[ℂ] E).IsSymmetric :=
  ((isSelfAdjoint_diag b lam).add (isSelfAdjoint_rankOne _)).isSymmetric

lemma inner_K_left (b : HilbertBasis ℕ ℂ E) (lam : ℕ → ℝ) (u v : E) :
    ⟪Kop b lam u, v⟫_ℂ = ⟪u, Kop b lam v⟫_ℂ :=
  isSymmetric_K b lam u v

namespace Hyp

variable {lam : ℕ → ℝ} (h : Hyp lam) (b : HilbertBasis ℕ ℂ E)
include h

lemma summable_diag : Summable fun j => (lam j : ℂ) • rankOne ℂ (b j) (b j) := by
  refine Summable.of_norm_bounded h.summable_lam (fun j => le_of_eq ?_)
  rw [norm_smul, norm_rankOne, b.orthonormal.1 j, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (h.pos j).le]

lemma inner_diag (j : ℕ) (v : E) : ⟪b j, diag b lam v⟫_ℂ = (lam j : ℂ) * ⟪b j, v⟫_ℂ := by
  have h1 := (h.summable_diag b).hasSum.mapL
    ((innerSL ℂ (b j)).comp (ContinuousLinearMap.apply ℂ E v))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, smul_apply, rankOne_apply, inner_smul_right] at h1
  refine h1.unique ?_
  convert hasSum_ite_eq j ((lam j : ℂ) * ⟪b j, v⟫_ℂ) using 1
  funext i
  rw [inner_b_b]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

lemma inner_K (j : ℕ) (v : E) :
    ⟪b j, Kop b lam v⟫_ℂ = (lam j : ℂ) * ⟪b j, v⟫_ℂ + ⟪xvec b lam, v⟫_ℂ * alpha lam j := by
  rw [Kop, add_apply, rankOne_apply, inner_add_right, inner_smul_right, h.inner_diag b,
    h.inner_b_x b]

lemma isCompactOperator_K : IsCompactOperator (Kop b lam) := by
  have hd : IsCompactOperator (diag b lam) := by
    refine isCompactOperator_of_tendsto (h.summable_diag b).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n => ?_)
    refine Finset.sum_induction _ (fun T : E →L[ℂ] E => IsCompactOperator T)
      (fun S T hS hT => hS.add hT) isCompactOperator_zero (fun j _ => ?_)
    exact (isCompactOperator_rankOne (b j) (b j)).smul (lam j : ℂ)
  exact hd.add (isCompactOperator_rankOne _ _)

/-- The quadratic form of `K`: `⟨v, K v⟩ = ∑ λ_k |⟨b_k, v⟩|² + |⟨x, v⟩|²`. -/
lemma inner_K_self (v : E) : ⟪v, Kop b lam v⟫_ℂ =
    (((∑' j, lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2) + ‖⟪xvec b lam, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ j, ⟪v, b j⟫_ℂ * ⟪b j, Kop b lam v⟫_ℂ =
      ((lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) +
        ⟪v, b j⟫_ℂ * ⟪b j, xvec b lam⟫_ℂ * ⟪xvec b lam, v⟫_ℂ := by
    intro j
    rw [h.inner_K b, h.inner_b_x b, ← inner_conj_symm v (b j)]
    push_cast
    rw [← Complex.conj_mul']
    ring
  have hreal : Summable fun j => lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (h.pos j).le (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_right (h.anti (Nat.zero_le j)) (sq_nonneg _))
      ((b.orthonormal.inner_products_summable v).mul_left (lam 0))
  have hs1 : Summable fun j => ((lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    Complex.summable_ofReal.2 hreal
  have hs2 : Summable fun j => ⟪v, b j⟫_ℂ * ⟪b j, xvec b lam⟫_ℂ * ⟪xvec b lam, v⟫_ℂ :=
    (b.summable_inner_mul_inner v (xvec b lam)).mul_right _
  rw [← b.tsum_inner_mul_inner v (Kop b lam v), tsum_congr hterm, Summable.tsum_add hs1 hs2,
    tsum_mul_right, b.tsum_inner_mul_inner v (xvec b lam), ← Complex.ofReal_tsum,
    ← inner_conj_symm v (xvec b lam), Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow]

/-- `K e_μ = μ e_μ` for a root `μ > 0` of `g = 1` off `{λ_j}`. -/
lemma K_evec {μ : ℝ} (hμ : 0 < μ) (hne : ∀ j, μ ≠ lam j) (hg : g lam μ = 1) :
    Kop b lam (evec b lam μ) = (μ : ℂ) • evec b lam μ := by
  refine ext_b b fun j => ?_
  rw [h.inner_K b, inner_smul_right, h.inner_x_evec b hμ, hg, h.inner_b_evec b hμ,
    Complex.ofReal_one, one_mul]
  have hne' : μ - lam j ≠ 0 := sub_ne_zero.2 (hne j)
  have hc := mul_inv_cancel₀ hne'
  have key : lam j * (alpha lam j / (μ - lam j)) + alpha lam j =
      μ * (alpha lam j / (μ - lam j)) := by
    linear_combination (-(alpha lam j)) * hc
  exact_mod_cast key

lemma K_phiv {k : ℕ} {μ : ℝ} (hk : InI lam k μ) (hg : g lam μ = 1) :
    Kop b lam (phiv b lam μ) = (μ : ℂ) • phiv b lam μ := by
  rw [phiv, map_smul, h.K_evec b (h.InI_pos hk) (h.InI_ne hk) hg, smul_comm]

/-- Every eigenvector of `K` is a multiple of `e_{μ_k}` for one of the roots `μ_k`. -/
lemma eig_class {mu : ℕ → ℝ} (hI : ∀ k, InI lam k (mu k)) (hg : ∀ k, g lam (mu k) = 1)
    {v : E} {μ : ℂ} (hv : Kop b lam v = μ • v) (hv0 : v ≠ 0) :
    ∃ k, v = ⟪xvec b lam, v⟫_ℂ • evec b lam (mu k) := by
  have hcoord : ∀ j, (μ - lam j) * ⟪b j, v⟫_ℂ = alpha lam j * ⟪xvec b lam, v⟫_ℂ := by
    intro j
    have h1 := congrArg (fun u => ⟪b j, u⟫_ℂ) hv
    simp only [h.inner_K b, inner_smul_right] at h1
    linear_combination -h1
  have hs : ⟪xvec b lam, v⟫_ℂ ≠ 0 := by
    intro hs0
    obtain ⟨j, hj⟩ : ∃ j, ⟪b j, v⟫_ℂ ≠ 0 := by
      by_contra hcon
      exact hv0 (ext_b b fun j => by
        rw [inner_zero_right]
        by_contra hj
        exact hcon ⟨j, hj⟩)
    have hμj : μ = lam j := by
      have h1 := hcoord j
      rw [hs0, mul_zero] at h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hj)
    have hvj : v = ⟪b j, v⟫_ℂ • b j := by
      refine ext_b b fun i => ?_
      rw [inner_smul_right, inner_b_b]
      by_cases hij : i = j
      · rw [hij, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hij, mul_zero]
        have h1 := hcoord i
        rw [hs0, mul_zero, hμj] at h1
        have hne : (lam j : ℂ) - lam i ≠ 0 := by
          rw [sub_ne_zero]
          exact_mod_cast h.strictAnti.injective.ne (Ne.symm hij)
        exact (mul_eq_zero.1 h1).resolve_left hne
    have h2 : ⟪xvec b lam, v⟫_ℂ = ⟪b j, v⟫_ℂ * alpha lam j := by
      calc ⟪xvec b lam, v⟫_ℂ = ⟪xvec b lam, ⟪b j, v⟫_ℂ • b j⟫_ℂ := by rw [← hvj]
        _ = ⟪b j, v⟫_ℂ * alpha lam j := by rw [inner_smul_right, h.inner_x_b b]
    rw [hs0] at h2
    exact mul_ne_zero hj (by exact_mod_cast (h.alpha_pos j).ne') h2.symm
  have hμne : ∀ j, μ - lam j ≠ 0 := by
    intro j h0
    have h1 := hcoord j
    rw [h0, zero_mul] at h1
    exact mul_ne_zero (by exact_mod_cast (h.alpha_pos j).ne') hs h1.symm
  have hvj : ∀ j, ⟪b j, v⟫_ℂ = alpha lam j * ⟪xvec b lam, v⟫_ℂ / (μ - lam j) := fun j => by
    rw [eq_div_iff (hμne j)]
    exact (mul_comm _ _).trans (hcoord j)
  -- the eigenvalue is real and positive
  have hnv : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
  have hQ := h.inner_K_self b v
  have hQpos : 0 < (∑' j, lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2) + ‖⟪xvec b lam, v⟫_ℂ‖ ^ 2 := by
    have h1 : 0 ≤ ∑' j, lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2 :=
      tsum_nonneg fun j => mul_nonneg (h.pos j).le (sq_nonneg _)
    have h2 : 0 < ‖⟪xvec b lam, v⟫_ℂ‖ ^ 2 := pow_pos (norm_pos_iff.2 hs) 2
    linarith
  have h1 : ⟪v, Kop b lam v⟫_ℂ = μ * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ,
      m = ((∑' j, lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2) + ‖⟪xvec b lam, v⟫_ℂ‖ ^ 2) / ‖v‖ ^ 2 := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hm_def]; exact div_pos hQpos hnv
  have hμm : μ = (m : ℂ) := by
    have h2 := h1.symm.trans hQ
    rw [hm_def, Complex.ofReal_div, eq_div_iff (by exact_mod_cast hnv.ne')]
    exact h2
  have hmne : ∀ j, m ≠ lam j := fun j h0 => hμne j (by rw [hμm, h0, sub_self])
  -- the secular equation
  have hgm : g lam m = 1 := by
    have hsum := b.tsum_inner_mul_inner (xvec b lam) v
    have hterm : ∀ j, ⟪xvec b lam, b j⟫_ℂ * ⟪b j, v⟫_ℂ =
        ((w lam j / (m - lam j) : ℝ) : ℂ) * ⟪xvec b lam, v⟫_ℂ := by
      intro j
      rw [h.inner_x_b b, hvj j, hμm, ← h.alpha_mul_self j]
      push_cast
      ring
    rw [tsum_congr hterm, tsum_mul_right, ← Complex.ofReal_tsum] at hsum
    have h2 : ((g lam m : ℝ) : ℂ) = 1 := mul_right_cancel₀ hs (hsum.trans (one_mul _).symm)
    exact_mod_cast h2
  obtain ⟨k, hk⟩ := h.exists_InI hm hmne
  have hmk : m = mu k := h.root_unique hk (hI k) hgm (hg k)
  refine ⟨k, ext_b b fun j => ?_⟩
  rw [inner_smul_right, h.inner_b_evec b (h.InI_pos (hI k)), hvj j, hμm, hmk]
  push_cast
  ring

end Hyp

end Complete

end ISP.Secular
