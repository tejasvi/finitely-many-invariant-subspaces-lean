import FinInv.Base0J
import FinInv.SpecBase1

/-!
# Theorem 4.1

`thm_base : stmt_thm_base` (`FinInv/SpecBase1.lean`) is Theorem 4.1 (`thm:base`) of T. S. Tomar, "Operators with
finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), in full: for a finite lattice `M` with at least two
elements, a nonempty, compact and connected `Σ ⊂ ℂ` and a bounded operator `T'` on a Hilbert space `ℋ'` with
`σ(T') ∩ Σ = ∅`, such that a point `a ∈ Σ` has maximal distance from some `z₀` among the points of `Σ ∪ σ(T')`, there
are an operator `T` on `ℓ²` with `σ(T) = Σ` and an isomorphism `m ↦ H_m` of `M` onto `Lat T` such that all gaps are
infinite-dimensional, `H_c ⊄ (T - z) ℋ + H_d` whenever `c ≰ d` and `z ∈ Σ`, and `Lat (T' ⊕ T)` consists of the subspaces
`N' ⊕ H_m`. `thm_base0 : stmt_thm_base0` (`FinInv/Spec.lean`) is the case `ℋ' = 0`.

The formal proof follows a simplified version of the printed proof. The construction is that of `ISP/GenPosExists.lean`,
with diagonal operators with entries in `Σ` added in the steps, and with polynomials that are also small on `Σ` and at
`T'`. Lemma 4.2 of the paper is replaced by an explicit polynomial (`Base0.exists_small`), and the Toeplitz matrices in
the proof of Lemma 4.3 by the matrix with the entries `1 / (j - k)` and Hilbert's inequality (`Base0.norm_hilK_le`). The
spectrum is computed with finite geometric sums. As the paper says, its construction follows Liu and Guo ([LG26] there)
closely, and the normal blocks and the polynomials that are small on `Σ` correspond to those of [NK26] there.

Here `Σ` is brought into normal position (`Base0.thm_base_normalized`, `FinInv/Base0J.lean`): `Σ` is replaced by
`α (Σ - a)` with a small `α > 0`, and `T'` by `α (T' - a)`.
-/

namespace FinInv

open ISP

namespace Base0

/-- A nonzero multiple of `x` is invertible if and only if `x` is. -/
theorem isUnit_smul_iff_of_ne {A : Type*} [Ring A] [Algebra ℂ A] {c : ℂ} (hc : c ≠ 0) (x : A) :
    IsUnit (c • x) ↔ IsUnit x := by
  have key : ∀ (s : ℂ), s ≠ 0 → ∀ y : A, IsUnit y → IsUnit (s • y) := fun s hs y hy => by
    rw [Algebra.smul_def]
    exact ((IsUnit.mk0 s hs).map (algebraMap ℂ A)).mul hy
  refine ⟨fun h => ?_, key c hc x⟩
  have h1 := key c⁻¹ (inv_ne_zero hc) _ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

section Affine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) (a z : ℂ)
include hc

theorem affine_sub : c⁻¹ • T + a • (1 : H →L[ℂ] H) - z • 1 = c⁻¹ • (T - (c * (z - a)) • 1) := by
  rw [smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_smul]
  abel

theorem mem_spectrum_affine :
    z ∈ spectrum ℂ (c⁻¹ • T + a • (1 : H →L[ℂ] H)) ↔ c * (z - a) ∈ spectrum ℂ T := by
  have h1 : ∀ (S : H →L[ℂ] H) (w : ℂ), w ∈ spectrum ℂ S ↔ ¬ IsUnit (S - w • (1 : H →L[ℂ] H)) := fun S w => by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← neg_sub, IsUnit.neg_iff]
  rw [h1, h1, affine_sub T hc, isUnit_smul_iff_of_ne (inv_ne_zero hc)]

theorem range_affine_le : LinearMap.range ((c⁻¹ • T + a • (1 : H →L[ℂ] H) - z • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
    LinearMap.range ((T - (c * (z - a)) • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨c⁻¹ • x, ?_⟩
  rw [affine_sub T hc]
  exact (T - (c * (z - a)) • (1 : H →L[ℂ] H)).map_smul c⁻¹ x

end Affine

/-- `(c T' + a) ⊕ (c T + a) = c (T' ⊕ T) + a`. -/
theorem blockOp_affine {H' H : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T' : H' →L[ℂ] H') (T : H →L[ℂ] H) (c a : ℂ) :
    blockOp (c • T' + a • 1) 0 (c • T + a • 1) = c • blockOp T' 0 T + a • 1 := by
  refine ContinuousLinearMap.ext fun z => ?_
  refine (WithLp.linearEquiv 2 ℂ (H' × H)).injective (Prod.ext ?_ ?_)
  · change (c • T' z.fst + a • z.fst) + (0 : H →L[ℂ] H') z.snd = c • (T' z.fst + (0 : H →L[ℂ] H') z.snd) + a • z.fst
    rw [zero_apply, add_zero, add_zero]
  · rfl

end Base0

universe u

/-- **Theorem 4.1** (`thm:base`). -/
theorem thm_base : stmt_thm_base.{u} := by
  intro M _ _ _ hM Sig hSc hS H' _ _ _ T' hdisj z₁ a ha hρ0 hmax
  -- normal position
  set ρ := ‖a - z₁‖ with hρ
  have hmax' : ∀ z ∈ Sig, ‖z - z₁‖ ≤ ρ := fun z hz => hmax z (Or.inl hz)
  set α : ℝ := 1 / (16 * ρ) with hα
  have hα0 : 0 < α := by positivity
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  have hαn : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_of_nonneg hα0.le]
  let φ : ℂ → ℂ := fun z => (α : ℂ) * (z - a)
  have hφ : Continuous φ := continuous_const.mul (continuous_id.sub continuous_const)
  have hφz : ∀ z, ‖z - z₁‖ ≤ ρ → ‖φ z - (α : ℂ) * (z₁ - a)‖ ≤ ‖(α : ℂ) * (z₁ - a)‖ := fun z hz => by
    have e1 : φ z - (α : ℂ) * (z₁ - a) = (α : ℂ) * (z - z₁) := by simp only [φ]; ring
    rw [e1, norm_mul, norm_mul, norm_sub_rev z₁ a]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  -- `T' = α⁻¹ T₁ + a`
  set T₁ : H' →L[ℂ] H' := (α : ℂ) • (T' - a • 1) with hT₁
  have hT' : (α : ℂ)⁻¹ • T₁ + a • 1 = T' := by
    rw [hT₁, smul_smul, inv_mul_cancel₀ hαc, one_smul, sub_add_cancel]
  have hspec : ∀ z, z ∈ spectrum ℂ T' ↔ φ z ∈ spectrum ℂ T₁ := fun z => by
    conv_lhs => rw [← hT']
    exact Base0.mem_spectrum_affine T₁ hαc a z
  have hφs : ∀ w, ∃ z, φ z = w := fun w => ⟨(α : ℂ)⁻¹ * w + a, by
    simp only [φ]
    rw [add_sub_cancel_right, mul_inv_cancel_left₀ hαc]⟩
  obtain ⟨T, Hm, h1, h2, h3, h4⟩ := Base0.thm_base_normalized M hM (Sig := φ '' Sig) (hSc.image hφ)
    (hS.image φ hφ.continuousOn) ⟨a, ha, by simp [φ]⟩ (z₀ := (α : ℂ) * (z₁ - a))
    (mul_ne_zero hαc (by rw [← norm_pos_iff, norm_sub_rev]; exact hρ0))
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hφz z (hmax' z hz))
    (by
      rintro _ ⟨z, hz, rfl⟩
      have e1 : z - a = (z - z₁) - (a - z₁) := by ring
      have e2 : ‖z - a‖ ≤ 2 * ρ := by
        rw [e1]
        refine (norm_sub_le _ _).trans ?_
        linarith [hmax' z hz]
      change ‖(α : ℂ) * (z - a)‖ ≤ 1 / 8
      rw [norm_mul, hαn]
      calc α * ‖z - a‖ ≤ α * (2 * ρ) := mul_le_mul_of_nonneg_left e2 hα0.le
        _ = 1 / 8 := by rw [hα]; field_simp; norm_num) T₁
    (fun h => by
      have h5 : φ a = 0 := by simp [φ]
      rw [← h5, ← hspec] at h
      exact Set.disjoint_left.1 hdisj h ha)
    (fun w hw => by
      obtain ⟨z, rfl⟩ := hφs w
      exact hφz z (hmax z (Or.inr ((hspec z).2 hw))))
  -- back to `Σ` and `T'`
  refine ⟨(α : ℂ)⁻¹ • T + a • 1, Hm, Base0.gpBase_congr (Base0.Lat_smul_add T (inv_ne_zero hαc) a) h1, ?_,
    fun z hz c d hcd hle => ?_, ?_⟩
  · ext z
    rw [Base0.mem_spectrum_affine T hαc a z, h2]
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, hwz⟩
    have h4 : w - a = z - a := mul_left_cancel₀ hαc hwz
    rwa [← sub_left_inj.1 h4]
  · exact h3 (φ z) ⟨z, hz, rfl⟩ c d hcd (hle.trans (sup_le_sup_right (Base0.range_affine_le T hαc a z) _))
  · have h5 : Lat T' = Lat T₁ := by
      conv_lhs => rw [← hT']
      exact Base0.Lat_smul_add T₁ (inv_ne_zero hαc) a
    have h6 : Lat (blockOp T' 0 ((α : ℂ)⁻¹ • T + a • 1)) = Lat (blockOp T₁ 0 T) := by
      conv_lhs => rw [← hT', Base0.blockOp_affine]
      exact Base0.Lat_smul_add _ (inv_ne_zero hαc) a
    rw [h6, h4, h5]

/-- **Theorem 4.1** for `ℋ' = 0`. -/
theorem thm_base0 : stmt_thm_base0 := by
  intro M _ _ _ hM Sig hSc hS
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  obtain ⟨a, ha, hmax⟩ := hSc.exists_isMaxOn hS.nonempty
    (f := fun z : ℂ => ‖z - (s₀ + 1)‖) (continuous_id.sub continuous_const).norm.continuousOn
  have hmax' : ∀ z ∈ Sig, ‖z - (s₀ + 1)‖ ≤ ‖a - (s₀ + 1)‖ := fun z hz => hmax hz
  have hσ : spectrum ℂ (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0)) = ∅ :=
    spectrum.of_subsingleton _
  obtain ⟨T, Hm, h1, h2, h3, -⟩ := thm_base M hM Sig hSc hS (EuclideanSpace ℂ (Fin 0)) 0
    (by rw [hσ]; exact Set.empty_disjoint _) (s₀ + 1) a ha
    (by
      have h1 := hmax' s₀ hs₀
      have h2 : s₀ - (s₀ + 1) = -1 := by ring
      rw [h2, norm_neg, norm_one] at h1
      linarith)
    (by rw [hσ, Set.union_empty]; exact hmax')
  exact ⟨T, Hm, h1, h2, h3⟩

end FinInv
