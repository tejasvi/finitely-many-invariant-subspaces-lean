import ISP.Spec5

/-!
# Quadratic forms along spectral bands

Setting: `A` is an operator on a Hilbert space `H`, `P = A A^*` (so `⟨P h, h⟩ = ‖A^* h‖²`), and
`F_k` are closed, pairwise orthogonal, `P`-invariant subspaces with
`λ_k/2 ‖v‖² ≤ ‖A^* v‖² ≤ λ_k ‖v‖²` on `F_k`; `e_k ∈ F_k` are unit vectors.

Main result (`HotelForm.key_bounds`): if `w ⊥ e_k` for every `k`, there is `Q ≥ 0` such that for
every convergent `u = ∑ a_k e_k`,
`(Q + ∑ λ_k |a_k|²)/2 ≤ ‖A^*(u + w)‖² ≤ Q + ∑ λ_k |a_k|²`.

Proof. Let `y_k` be the orthogonal projection of `w` to `F_k`; the `y_k` are orthogonal with
`∑ ‖y_k‖² ≤ ‖w‖²` (Bessel), so `Y = ∑ y_k` converges and `g = w - Y` is orthogonal to every `F_k`.
Then `u + w = g + ∑ z_k` with `z_k = a_k e_k + y_k ∈ F_k`. Since the `F_k` are orthogonal and
`P`-invariant, the vectors `A^* z_k` are orthogonal and orthogonal to `A^* g`, whence
`‖A^*(u + w)‖² = ‖A^* g‖² + ∑ ‖A^* z_k‖²`. As `y_k ⊥ e_k`, `‖z_k‖² = |a_k|² + ‖y_k‖²`, and the band
inequalities give the claim with `Q = ‖A^* g‖² + ∑ λ_k ‖y_k‖²`.
-/

namespace ISP

open scoped InnerProductSpace

namespace HotelForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pythagoras for finitely many pairwise orthogonal vectors. -/
theorem norm_sq_sum_of_orth {ι : Type*} (s : Finset ι) (v : ι → H)
    (hv : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi => hv a i ?_
      rintro rfl
      exact ha hi
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0]

variable [CompleteSpace H]

/-- `⟨A A^* v, v⟩ = ‖A^* v‖²`. -/
theorem re_inner_comp_adjoint (A : H →L[ℂ] H) (v : H) :
    RCLike.re ⟪(A ∘L ContinuousLinearMap.adjoint A) v, v⟫_ℂ =
      ‖ContinuousLinearMap.adjoint A v‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

section Band

variable {A : H →L[ℂ] H} {F : ℕ → Submodule ℂ H}

/-- The images under `A^*` of different bands are orthogonal. -/
theorem inner_adjoint_eq_zero (hFortho : Pairwise (fun i j => F i ⟂ F j))
    (hFinv : ∀ k, ∀ v ∈ F k, (A ∘L ContinuousLinearMap.adjoint A) v ∈ F k)
    {i j : ℕ} (hij : i ≠ j) {v w : H} (hv : v ∈ F i) (hw : w ∈ F j) :
    ⟪ContinuousLinearMap.adjoint A v, ContinuousLinearMap.adjoint A w⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact Submodule.IsOrtho.inner_eq (hFortho hij) hv (hFinv j w hw)

theorem norm_sq_adjoint_sum (hFortho : Pairwise (fun i j => F i ⟂ F j))
    (hFinv : ∀ k, ∀ v ∈ F k, (A ∘L ContinuousLinearMap.adjoint A) v ∈ F k)
    (s : Finset ℕ) (z : ℕ → H) (hz : ∀ k, z k ∈ F k) :
    ‖ContinuousLinearMap.adjoint A (∑ k ∈ s, z k)‖ ^ 2 =
      ∑ k ∈ s, ‖ContinuousLinearMap.adjoint A (z k)‖ ^ 2 := by
  rw [map_sum]
  exact norm_sq_sum_of_orth s _ fun i j hij =>
    inner_adjoint_eq_zero hFortho hFinv hij (hz i) (hz j)

/-- `‖A^* (∑ z_k)‖² = ∑ ‖A^* z_k‖²` for `z_k ∈ F_k`. -/
theorem hasSum_norm_sq_adjoint (hFortho : Pairwise (fun i j => F i ⟂ F j))
    (hFinv : ∀ k, ∀ v ∈ F k, (A ∘L ContinuousLinearMap.adjoint A) v ∈ F k)
    (z : ℕ → H) (hz : ∀ k, z k ∈ F k) {y : H} (hy : HasSum z y) :
    HasSum (fun k => ‖ContinuousLinearMap.adjoint A (z k)‖ ^ 2)
      (‖ContinuousLinearMap.adjoint A y‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _)]
  have hc : Continuous fun h : H => ‖ContinuousLinearMap.adjoint A h‖ ^ 2 :=
    (continuous_norm.comp (ContinuousLinearMap.adjoint A).continuous).pow 2
  refine ((hc.tendsto y).comp hy.tendsto_sum_nat).congr fun n => ?_
  exact norm_sq_adjoint_sum hFortho hFinv (Finset.range n) z hz

/-- If `g ⊥ F_k` for all `k` and `y = ∑ z_k` with `z_k ∈ F_k`, then
`‖A^*(g + y)‖² = ‖A^* g‖² + ‖A^* y‖²`. -/
theorem norm_sq_adjoint_add
    (hFinv : ∀ k, ∀ v ∈ F k, (A ∘L ContinuousLinearMap.adjoint A) v ∈ F k)
    (g : H) (hg : ∀ k, ∀ f ∈ F k, ⟪f, g⟫_ℂ = 0)
    (z : ℕ → H) (hz : ∀ k, z k ∈ F k) {y : H} (hy : HasSum z y) :
    ‖ContinuousLinearMap.adjoint A (g + y)‖ ^ 2 =
      ‖ContinuousLinearMap.adjoint A g‖ ^ 2 + ‖ContinuousLinearMap.adjoint A y‖ ^ 2 := by
  have h0 : ⟪ContinuousLinearMap.adjoint A g, ContinuousLinearMap.adjoint A y⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : HasSum (fun k => ⟪g, (A ∘L ContinuousLinearMap.adjoint A) (z k)⟫_ℂ)
        ⟪g, (A ∘L ContinuousLinearMap.adjoint A) y⟫_ℂ :=
      (hy.mapL (A ∘L ContinuousLinearMap.adjoint A)).mapL (innerSL ℂ g)
    have h2 : (fun k => ⟪g, (A ∘L ContinuousLinearMap.adjoint A) (z k)⟫_ℂ) = fun _ => 0 := by
      funext k
      rw [← inner_conj_symm, hg k _ (hFinv k (z k) (hz k)), map_zero]
    rw [h2] at h1
    exact h1.unique hasSum_zero
  rw [map_add, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0]

variable [∀ k, (F k).HasOrthogonalProjection]

omit [CompleteSpace H] in
/-- Bessel's inequality for the projections to the bands. -/
theorem sum_norm_sq_proj_le (hFortho : Pairwise (fun i j => F i ⟂ F j)) (w : H) (s : Finset ℕ) :
    ∑ k ∈ s, ‖(F k).starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : H, y = ∑ k ∈ s, (F k).starProjection w := ⟨_, rfl⟩
  have hpy : ‖y‖ ^ 2 = ∑ k ∈ s, ‖(F k).starProjection w‖ ^ 2 := by
    rw [hy]
    exact norm_sq_sum_of_orth s _ fun i j hij =>
      Submodule.IsOrtho.inner_eq (hFortho hij) ((F i).starProjection_apply_mem w)
        ((F j).starProjection_apply_mem w)
  have hre : RCLike.re ⟪y, w⟫_ℂ = ‖y‖ ^ 2 := by
    rw [hpy, hy, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (F k).re_inner_starProjection_eq_normSq w
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ * ‖w‖ := by
    rw [← hre]
    exact re_inner_le_norm y w
  rw [← hpy]
  nlinarith [sq_nonneg (‖w‖ - ‖y‖), norm_nonneg y, norm_nonneg w]

theorem summable_proj (hFortho : Pairwise (fun i j => F i ⟂ F j)) (w : H) :
    Summable fun k => (F k).starProjection w := by
  have hOF : OrthogonalFamily ℂ (fun k => ↥(F k)) fun k => (F k).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise hFortho
  exact (hOF.summable_iff_norm_sq_summable fun k => (F k).orthogonalProjectionOnto w).2
    (summable_of_sum_le (fun k => sq_nonneg _) fun s => sum_norm_sq_proj_le hFortho w s)

/-- `w - ∑ P_{F_j} w` is orthogonal to every band. -/
theorem inner_sub_tsum_proj (hFortho : Pairwise (fun i j => F i ⟂ F j)) (w : H) (k : ℕ) (f : H)
    (hf : f ∈ F k) : ⟪f, w - ∑' j, (F j).starProjection w⟫_ℂ = 0 := by
  have h1 : HasSum (fun j => ⟪f, (F j).starProjection w⟫_ℂ)
      ⟪f, ∑' j, (F j).starProjection w⟫_ℂ :=
    (summable_proj hFortho w).hasSum.mapL (innerSL ℂ f)
  have h2 : HasSum (fun j => ⟪f, (F j).starProjection w⟫_ℂ) ⟪f, (F k).starProjection w⟫_ℂ := by
    refine hasSum_single k fun j hj => ?_
    exact Submodule.IsOrtho.inner_eq (hFortho (Ne.symm hj)) hf ((F j).starProjection_apply_mem w)
  rw [inner_sub_right, h1.unique h2, ← inner_sub_right]
  exact inner_eq_zero_symm.1 (Submodule.starProjection_inner_eq_zero (K := F k) w f hf)

omit [CompleteSpace H] in
theorem inner_e_proj {e : ℕ → H} (he : ∀ k, e k ∈ F k) {w : H} (hw : ∀ k, ⟪e k, w⟫_ℂ = 0)
    (k : ℕ) : ⟪e k, (F k).starProjection w⟫_ℂ = 0 := by
  rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (he k),
    hw k]

/-- **Comparison with the diagonal form**: for `w ⊥ e_k` there is `Q ≥ 0` with
`(Q + ∑ λ_k |a_k|²)/2 ≤ ‖A^*(u + w)‖² ≤ Q + ∑ λ_k |a_k|²` whenever `u = ∑ a_k e_k`. -/
theorem key_bounds (hFortho : Pairwise (fun i j => F i ⟂ F j))
    (hFinv : ∀ k, ∀ v ∈ F k, (A ∘L ContinuousLinearMap.adjoint A) v ∈ F k) {lam : ℕ → ℝ}
    (hlam0 : ∀ k, 0 ≤ lam k)
    (hband : ∀ k, ∀ v ∈ F k, lam k / 2 * ‖v‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint A v‖ ^ 2 ∧
      ‖ContinuousLinearMap.adjoint A v‖ ^ 2 ≤ lam k * ‖v‖ ^ 2)
    {e : ℕ → H} (he : ∀ k, e k ∈ F k) (he1 : ∀ k, ‖e k‖ = 1)
    (w : H) (hw : ∀ k, ⟪e k, w⟫_ℂ = 0) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (a : ℕ → ℂ) (u : H), HasSum (fun k => a k • e k) u →
      1 / 2 * (Q + ∑' k, lam k * ‖a k‖ ^ 2) ≤ ‖ContinuousLinearMap.adjoint A (u + w)‖ ^ 2 ∧
      ‖ContinuousLinearMap.adjoint A (u + w)‖ ^ 2 ≤ Q + ∑' k, lam k * ‖a k‖ ^ 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : H, Y = ∑' j, (F j).starProjection w := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : H, g = w - Y := ⟨_, rfl⟩
  have hYs : HasSum (fun k => (F k).starProjection w) Y := by
    rw [hY]
    exact (summable_proj hFortho w).hasSum
  have hyF : ∀ k, (F k).starProjection w ∈ F k := fun k => (F k).starProjection_apply_mem w
  have hey : ∀ k, ⟪e k, (F k).starProjection w⟫_ℂ = 0 := inner_e_proj he hw
  have hgF : ∀ k, ∀ f ∈ F k, ⟪f, g⟫_ℂ = 0 := by
    intro k f hf
    rw [hgdef, hY]
    exact inner_sub_tsum_proj hFortho w k f hf
  refine ⟨‖ContinuousLinearMap.adjoint A g‖ ^ 2 + ∑' k, lam k * ‖(F k).starProjection w‖ ^ 2,
    add_nonneg (sq_nonneg _) (tsum_nonneg fun k => mul_nonneg (hlam0 k) (sq_nonneg _)), ?_⟩
  intro a u hu
  -- the pieces `z_k = a_k e_k + y_k ∈ F_k`
  have hzF : ∀ k, a k • e k + (F k).starProjection w ∈ F k := fun k =>
    (F k).add_mem ((F k).smul_mem _ (he k)) (hyF k)
  have hz : HasSum (fun k => a k • e k + (F k).starProjection w) (u + Y) := hu.add hYs
  have hdec : u + w = g + (u + Y) := by
    rw [hgdef]
    abel
  have hsum : HasSum (fun k => ‖ContinuousLinearMap.adjoint A (a k • e k + (F k).starProjection w)‖ ^ 2)
      (‖ContinuousLinearMap.adjoint A (u + w)‖ ^ 2 - ‖ContinuousLinearMap.adjoint A g‖ ^ 2) := by
    have h1 := hasSum_norm_sq_adjoint hFortho hFinv _ hzF hz
    have h2 := norm_sq_adjoint_add hFinv g hgF _ hzF hz
    rw [hdec, h2]
    convert h1 using 1
    ring
  -- `‖z_k‖² = |a_k|² + ‖y_k‖²`
  have hz2 : ∀ k, ‖a k • e k + (F k).starProjection w‖ ^ 2 =
      ‖a k‖ ^ 2 + ‖(F k).starProjection w‖ ^ 2 := by
    intro k
    have h0 : ⟪a k • e k, (F k).starProjection w⟫_ℂ = 0 := by
      rw [inner_smul_left, hey k, mul_zero]
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, norm_smul, he1 k,
      mul_one]
  have hlo : ∀ k, lam k / 2 * ‖a k • e k + (F k).starProjection w‖ ^ 2 ≤
      ‖ContinuousLinearMap.adjoint A (a k • e k + (F k).starProjection w)‖ ^ 2 :=
    fun k => (hband k _ (hzF k)).1
  have hhi : ∀ k, ‖ContinuousLinearMap.adjoint A (a k • e k + (F k).starProjection w)‖ ^ 2 ≤
      lam k * ‖a k • e k + (F k).starProjection w‖ ^ 2 :=
    fun k => (hband k _ (hzF k)).2
  -- summability
  have hS1 : Summable fun k => lam k * ‖a k • e k + (F k).starProjection w‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hlam0 k) (sq_nonneg _)) (fun k => ?_)
      (hsum.summable.mul_left 2)
    have := hlo k
    linarith
  have hSa : Summable fun k => lam k * ‖a k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hlam0 k) (sq_nonneg _)) (fun k => ?_) hS1
    rw [hz2 k]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hlam0 k)
  have hSy : Summable fun k => lam k * ‖(F k).starProjection w‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hlam0 k) (sq_nonneg _)) (fun k => ?_) hS1
    rw [hz2 k]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (hlam0 k)
  have hsplit : ∑' k, lam k * ‖a k • e k + (F k).starProjection w‖ ^ 2 =
      ∑' k, lam k * ‖a k‖ ^ 2 + ∑' k, lam k * ‖(F k).starProjection w‖ ^ 2 := by
    rw [← hSa.tsum_add hSy]
    exact tsum_congr fun k => by rw [hz2 k]; ring
  have hT := hsum.tsum_eq
  have hle1 := hsum.summable.tsum_le_tsum hhi hS1
  have hle2 : ∑' k, 1 / 2 * (lam k * ‖a k • e k + (F k).starProjection w‖ ^ 2) ≤
      ∑' k, ‖ContinuousLinearMap.adjoint A (a k • e k + (F k).starProjection w)‖ ^ 2 :=
    (hS1.mul_left (1 / 2)).tsum_le_tsum (fun k => by have := hlo k; linarith) hsum.summable
  rw [tsum_mul_left] at hle2
  have hgq : 0 ≤ ‖ContinuousLinearMap.adjoint A g‖ ^ 2 := sq_nonneg _
  constructor <;> linarith

end Band

end HotelForm

end ISP
