import ISP.HotelSecularOp

/-!
# Rank-one perturbation of a diagonal operator (proof of `secularStmt`)

This is the eigenvalue step in the proof of Lemma 6.3. Let `(b_k)` be a Hilbert basis of `E`,
`λ_k > 0` with `λ_{k+1} ≤ 4^{-(k+1)} λ_k`, `α_k = (λ_k t_k)^{1/2}`, `x = ∑ α_k b_k` and
`K = Λ + x ⊗ x`. The roots `μ_k ∈ (λ_k, λ_{k-1})` of the secular equation give eigenvectors
`e_k = ∑_j α_j / (μ_k - λ_j) b_j` of `K`; they are pairwise orthogonal (distinct eigenvalues of a
selfadjoint operator), and complete: by the spectral theorem for the compact selfadjoint operator
`K`, the eigenspaces of `K` span a dense subspace, and every eigenvector of `K` is a multiple of
some `e_k`. With `φ_k = e_k / ‖e_k‖` we get `⟨v, K v⟩ = ∑ μ_k |⟨φ_k, v⟩|²`, and
`λ_k ≤ μ_k ≤ c λ_k` gives the two inequalities.
-/

namespace ISP

open scoped InnerProductSpace
open ISP.Secular

universe u

theorem secular : secularStmt.{u} := by
  intro E _ _ _ b lam hpos hdec
  have h : Hyp lam := ⟨hpos, hdec⟩
  obtain ⟨mu, C, hC, hI, hg, hle⟩ := h.roots
  have hmu_pos : ∀ k, 0 < mu k := fun k => h.InI_pos (hI k)
  have hφK : ∀ k, Kop b lam (phiv b lam (mu k)) = (mu k : ℂ) • phiv b lam (mu k) :=
    fun k => h.K_phiv b (hI k) (hg k)
  have hmu_ne : ∀ k l, k ≠ l → mu k ≠ mu l := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · exact (InI_lt (hI k) (hI l) hlt).ne'
    · exact (InI_lt (hI l) (hI k) hlt).ne
  -- the normalized eigenvectors are orthonormal
  have hON : Orthonormal ℂ (fun k => phiv b lam (mu k)) := by
    refine ⟨fun k => h.norm_phiv b (hI k), fun k l hkl => ?_⟩
    have h1 := inner_K_left b lam (phiv b lam (mu k)) (phiv b lam (mu l))
    rw [hφK, hφK, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have hne : (mu k : ℂ) - mu l ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmu_ne k l hkl)
    have h2 : ((mu k : ℂ) - mu l) * ⟪phiv b lam (mu k), phiv b lam (mu l)⟫_ℂ = 0 := by
      rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left hne
  -- and complete, by the spectral theorem for the compact selfadjoint operator `K`
  have hspan : (Submodule.span ℂ (Set.range fun k => phiv b lam (mu k)))ᗮ = ⊥ := by
    have hsp := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (h.isCompactOperator_K b) (isSymmetric_K b lam)
    refine eq_bot_iff.2 (le_trans (Submodule.orthogonal_le ?_) hsp.le)
    refine iSup_le fun μ => ?_
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    by_cases hv0 : v = 0
    · rw [hv0]
      exact Submodule.zero_mem _
    · obtain ⟨k, hk⟩ := h.eig_class b hI hg hv hv0
      rw [hk, h.evec_eq b (hI k), smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let φ : HilbertBasis ℕ ℂ E := HilbertBasis.mkOfOrthogonalEqBot hON hspan
  have hφ : ∀ k, φ k = phiv b lam (mu k) := fun k =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hON hspan) k
  refine ⟨xvec b lam, φ, C, fun k => h.inner_b_x b k, hC, fun v => ?_⟩
  simp only [hφ]
  -- the quadratic form of `K` in the eigenbasis
  have hQ := h.inner_K_self b v
  have hQφ : ⟪v, Kop b lam v⟫_ℂ = ((∑' k, mu k * ‖⟪phiv b lam (mu k), v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← φ.tsum_inner_mul_inner v (Kop b lam v), Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [hφ k]
    have h1 : ⟪phiv b lam (mu k), Kop b lam v⟫_ℂ = (mu k : ℂ) * ⟪phiv b lam (mu k), v⟫_ℂ := by
      rw [← inner_K_left b lam, hφK k, inner_smul_left, Complex.conj_ofReal]
    rw [h1, ← inner_conj_symm v (phiv b lam (mu k)), Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    ring
  have hEq : (∑' j, lam j * ‖⟪b j, v⟫_ℂ‖ ^ 2) + ‖⟪xvec b lam, v⟫_ℂ‖ ^ 2 =
      ∑' k, mu k * ‖⟪phiv b lam (mu k), v⟫_ℂ‖ ^ 2 :=
    Complex.ofReal_injective (hQ.symm.trans hQφ)
  rw [hEq]
  have hsφ : Summable fun k => ‖⟪phiv b lam (mu k), v⟫_ℂ‖ ^ 2 :=
    hON.inner_products_summable v
  have hs1 : Summable fun k => lam k * ‖⟪phiv b lam (mu k), v⟫_ℂ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (h.pos k).le (sq_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (h.anti (Nat.zero_le k)) (sq_nonneg _))
      (hsφ.mul_left (lam 0))
  have hs2 : Summable fun k => mu k * ‖⟪phiv b lam (mu k), v⟫_ℂ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hmu_pos k).le (sq_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right
        ((hle k).trans (mul_le_mul_of_nonneg_left (h.anti (Nat.zero_le k)) hC.le))
        (sq_nonneg _))
      (hsφ.mul_left (C * lam 0))
  refine ⟨Summable.tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (hI k).1.le (sq_nonneg _)) hs1 hs2, ?_⟩
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) hs2 (hs1.mul_left C)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _)

end ISP
