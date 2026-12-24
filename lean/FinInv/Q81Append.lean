import FinInv.Base0D

/-!
# Continuing the blocks of a level by nilpotents close to diagonal operators, with entries that depend on the block

`append_colour`: the step `FinInv.Base0.append_step` with an own nilpotent operator `V_j` and own diagonal entries
`ν_{j,k}` for each block `j`. All `V_j` act on the same space `Z`, and the orthonormal basis `f` is the same for all
`j`. The proofs follow `FinInv/Base0D.lean`. New is the last conclusion: the block `j` of the new level is contained in
the sum of the old block `j` and the span of the new vectors `r_{j,k}`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Q81

open Polynomial FinInv.Base0 ISP.Base41

section Append

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E₁ E₂ Z : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
variable {V : E₁ →ₗᵢ[ℂ] E₂} {c : I → Z →ₗᵢ[ℂ] E₂}

theorem sum_cj_dgo {κ : Type} [Fintype κ] (f : κ → Z) (ν : I → κ → ℂ) :
    ∑ j, cj (c j) (dgo f (ν j)) = dgo (fun q : I × κ => c q.1 (f q.2)) fun q => ν q.1 q.2 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [sum_apply, dgo_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cj_apply, dgo_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_iadj]

variable (D : Copies V c)
include D

/-- The operator `A` on `E₁` and `B_j` on the copy `j`. -/
noncomputable def pcopc (V : E₁ →ₗᵢ[ℂ] E₂) (c : I → Z →ₗᵢ[ℂ] E₂) (A : E₁ →L[ℂ] E₁) (B : I → Z →L[ℂ] Z) : E₂ →L[ℂ] E₂ :=
  cj V A + ∑ j, cj (c j) (B j)

theorem pcopc_V (A : E₁ →L[ℂ] E₁) (B : I → Z →L[ℂ] Z) (x : E₁) : pcopc V c A B (V x) = V (A x) := by
  change cj V A (V x) + (∑ j, cj (c j) (B j)) (V x) = _
  rw [cj_apply_map, sum_apply, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [cj_apply, D.iadj_V, map_zero, map_zero]

theorem pcopc_c (A : E₁ →L[ℂ] E₁) (B : I → Z →L[ℂ] Z) (j : I) (y : Z) : pcopc V c A B (c j y) = c j (B j y) := by
  change cj V A (c j y) + (∑ j, cj (c j) (B j)) (c j y) = _
  rw [cj_apply, D.iadj_c, map_zero, map_zero, zero_add, sum_apply, Finset.sum_eq_single j]
  · exact cj_apply_map _ _ _
  · intro i _ hi
    rw [cj_apply, D.iadj_ne hi, map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

variable {S₁ : E₁ →L[ℂ] E₁} {w₁ : I → E₁} {N : ℕ} (hS : IsLevel S₁ w₁ N) {V₀ : I → Z →L[ℂ] Z} {n : ℕ}
  (hn : Module.finrank ℂ Z = n) (hV₀ : ∀ j, V₀ j ^ n = 0) {v : I → Z} (hv : ∀ j, (V₀ j ^ (n - 1)) (v j) ≠ 0)
include hS hn hV₀ hv

/-- The chains in `E₁` and in the copies span `E₂`. -/
theorem chain_span : ⊤ ≤ Submodule.span ℂ (Set.range (Sum.elim
    (fun q : I × Fin N => V ((S₁ ^ (q.2 : ℕ)) (w₁ q.1)))
      fun q : I × Fin n => c q.1 ((V₀ q.1 ^ (q.2 : ℕ)) (v q.1)))) := by
  set U := Submodule.span ℂ (Set.range (Sum.elim
    (fun q : I × Fin N => V ((S₁ ^ (q.2 : ℕ)) (w₁ q.1)))
      fun q : I × Fin n => c q.1 ((V₀ q.1 ^ (q.2 : ℕ)) (v q.1)))) with hU
  have h1 : ∀ x, V x ∈ U := fun x => by
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hS.span (Submodule.mem_top (x := x)))
    rw [map_sum]
    refine U.sum_mem fun q _ => ?_
    rw [map_smul]
    exact U.smul_mem _ (Submodule.subset_span ⟨Sum.inl q, rfl⟩)
  have h2 : ∀ j y, c j y ∈ U := fun j y => by
    obtain ⟨g, rfl⟩ := D.exists_coeff hS hn (hV₀ j) (hv j) y
    rw [map_sum]
    refine U.sum_mem fun k _ => ?_
    rw [map_smul]
    exact U.smul_mem _ (Submodule.subset_span ⟨Sum.inr (j, k), rfl⟩)
  intro e _
  obtain ⟨x, y, rfl⟩ := D.span e
  exact U.add_mem (h1 x) (U.sum_mem fun j _ => h2 j _)

/-- The basis of `E₂` made of the chains. -/
noncomputable def cbasis : Module.Basis ((I × Fin N) ⊕ (I × Fin n)) ℂ E₂ :=
  basisOfTopLeSpanOfCardEqFinrank _ (chain_span D hS hn hV₀ hv) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, D.finrank,
      hS.finrank, hn])

/-- The operator that maps the last vector of the chain of the block `j` in `E₁` to the cyclic vector of the copy
`j`. -/
noncomputable def lk : E₂ →L[ℂ] E₂ :=
  LinearMap.toContinuousLinearMap ((cbasis D hS hn hV₀ hv).constr ℂ (Sum.elim
    (fun q => if (q.2 : ℕ) + 1 = N then c q.1 (v q.1) else 0) fun _ => 0))

theorem lk_V (j : I) {k : ℕ} (hk : k < N) : lk D hS hn hV₀ hv (V ((S₁ ^ k) (w₁ j))) =
    if k + 1 = N then c j (v j) else 0 := by
  have h1 := (cbasis D hS hn hV₀ hv).constr_basis ℂ (Sum.elim
    (fun q : I × Fin N => if (q.2 : ℕ) + 1 = N then c q.1 (v q.1) else 0) fun _ : I × Fin n => 0) (Sum.inl (j, ⟨k, hk⟩))
  rw [cbasis, coe_basisOfTopLeSpanOfCardEqFinrank] at h1
  exact h1

theorem lk_c (j : I) {k : ℕ} (hk : k < n) : lk D hS hn hV₀ hv (c j ((V₀ j ^ k) (v j))) = 0 := by
  have h1 := (cbasis D hS hn hV₀ hv).constr_basis ℂ (Sum.elim
    (fun q : I × Fin N => if (q.2 : ℕ) + 1 = N then c q.1 (v q.1) else 0) fun _ : I × Fin n => 0) (Sum.inr (j, ⟨k, hk⟩))
  rw [cbasis, coe_basisOfTopLeSpanOfCardEqFinrank] at h1
  exact h1

/-- `S₂ = S₁ ⊕ (⊕_j V_j) + ε lk`. -/
noncomputable def sa (ε : ℝ) : E₂ →L[ℂ] E₂ := pcopc V c S₁ V₀ + (ε : ℂ) • lk D hS hn hV₀ hv

theorem sa_pow_V (ε : ℝ) (j : I) {k : ℕ} (hk : k < N) :
    (sa D hS hn hV₀ hv ε ^ k) (V (w₁ j)) = V ((S₁ ^ k) (w₁ j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ_apply, ih (by omega)]
    change pcopc V c S₁ V₀ _ + (ε : ℂ) • lk D hS hn hV₀ hv _ = _
    rw [pcopc_V D, lk_V D hS hn hV₀ hv j (by omega), ite_eq_right (by omega), smul_zero, add_zero, pow_succ_apply]

theorem sa_pow_c (ε : ℝ) (j : I) (k : ℕ) :
    (sa D hS hn hV₀ hv ε ^ (N + k)) (V (w₁ j)) = (ε : ℂ) • c j ((V₀ j ^ k) (v j)) := by
  have hN := hS.pos
  induction k with
  | zero =>
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 : (sa D hS hn hV₀ hv ε ^ (N' + 1)) (V (w₁ j)) = (ε : ℂ) • c j (v j) := by
      rw [pow_succ_apply, sa_pow_V D hS hn hV₀ hv ε j (by omega)]
      change pcopc V c S₁ V₀ _ + (ε : ℂ) • lk D hS hn hV₀ hv _ = _
      rw [pcopc_V D, lk_V D hS hn hV₀ hv j (by omega), ite_eq_left hN'.symm, ← pow_succ_apply,
        pow_apply_eq_zero hS.pow (by omega), map_zero, zero_add]
    rw [← hN'] at h1
    exact h1
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ_apply, ih, map_smul]
    congr 1
    change pcopc V c S₁ V₀ _ + (ε : ℂ) • lk D hS hn hV₀ hv _ = _
    rw [pcopc_c D, ← pow_succ_apply]
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [lk_c D hS hn hV₀ hv j hk, smul_zero, add_zero]
    · rw [pow_apply_eq_zero (hV₀ j) hk, map_zero, map_zero, smul_zero, add_zero]

theorem isLevel_sa {ε : ℝ} (hε : ε ≠ 0) (hnorm : ‖sa D hS hn hV₀ hv ε‖ < 1) :
    IsLevel (sa D hS hn hV₀ hv ε) (fun j => V (w₁ j)) (N + n) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  have hc : ∀ j k, c j ((V₀ j ^ k) (v j)) = (ε : ℂ)⁻¹ • (sa D hS hn hV₀ hv ε ^ (N + k)) (V (w₁ j)) := fun j k => by
    rw [sa_pow_c D hS hn hV₀ hv, inv_smul_smul₀ hεc]
  have htop : ∀ j, (sa D hS hn hV₀ hv ε ^ (N + n)) (V (w₁ j)) = 0 := fun j => by
    rw [sa_pow_c D hS hn hV₀ hv, hV₀ j, zero_apply, map_zero, smul_zero]
  refine IsLevel.of_span (by have := hS.pos; omega) ?_ hnorm (by rw [D.finrank, hS.finrank, hn]; ring) ?_
  · have h2 : ((sa D hS hn hV₀ hv ε ^ (N + n) : E₂ →L[ℂ] E₂) : E₂ →ₗ[ℂ] E₂) = 0 := by
      refine (cbasis D hS hn hV₀ hv).ext fun q => ?_
      rw [cbasis, coe_basisOfTopLeSpanOfCardEqFinrank]
      rcases q with ⟨j, k⟩ | ⟨j, k⟩
      · change (sa D hS hn hV₀ hv ε ^ (N + n)) (V ((S₁ ^ (k : ℕ)) (w₁ j))) = 0
        rw [← sa_pow_V D hS hn hV₀ hv ε j k.2, ← pow_add_apply, add_comm, pow_add_apply, htop, map_zero]
      · change (sa D hS hn hV₀ hv ε ^ (N + n)) (c j ((V₀ j ^ (k : ℕ))  (v j))) = 0
        rw [hc, map_smul, ← pow_add_apply, add_comm, pow_add_apply, htop, map_zero, smul_zero]
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h2 x
  · refine (chain_span D hS hn hV₀ hv).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨q, rfl⟩
    rcases q with ⟨j, k⟩ | ⟨j, k⟩
    · change V ((S₁ ^ (k : ℕ)) (w₁ j)) ∈ _
      rw [← sa_pow_V D hS hn hV₀ hv ε j k.2]
      exact Submodule.subset_span ⟨(j, ⟨k, by have := k.2; omega⟩), rfl⟩
    · change c j ((V₀ j ^ (k : ℕ))  (v j)) ∈ _
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, ⟨N + k, by have := k.2; omega⟩), rfl⟩)

/-- To check orthogonality to a block of `E₂` it suffices to check the block of `E₁` and the copy. -/
theorem inner_block_sa {ε : ℝ} (hL : IsLevel (sa D hS hn hV₀ hv ε) (fun j => V (w₁ j)) (N + n)) {j : I} {u : E₂}
    (h1 : ∀ k < N, inner ℂ (V ((S₁ ^ k) (w₁ j))) u = 0) (h2 : ∀ y, inner ℂ (c j y) u = 0) {x : E₂}
    (hx : hL.pr j x = x) : inner ℂ x u = 0 := by
  refine hL.inner_block (fun l _ => ?_) hx
  rcases Nat.lt_or_ge l N with h3 | h3
  · rw [sa_pow_V D hS hn hV₀ hv ε j h3]
    exact h1 l h3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [sa_pow_c D hS hn hV₀ hv, inner_smul_left, h2, mul_zero]

end Append

/-- **The step that adds the diagonal part**, with different entries for the different blocks. -/
theorem append_colour {I : Type} [Fintype I] [DecidableEq I] {E₁ Z κ : Type} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Fintype κ] {S₁ : E₁ →L[ℂ] E₁} {w₁ : I → E₁} {N : ℕ} (hS : IsLevel S₁ w₁ N)
    {V₀ : I → Z →L[ℂ] Z} {n : ℕ} (hn : Module.finrank ℂ Z = n) (hV₀ : ∀ j, V₀ j ^ n = 0)
    (hv : ∀ j, ∃ v, (V₀ j ^ (n - 1)) v ≠ 0) (f : OrthonormalBasis κ ℂ Z) {ν : I → κ → ℂ} (hν : ∀ j k, ‖ν j k‖ ≤ 1 / 8)
    {θ : ℝ} (hd : ∑ j, ‖V₀ j - dgo f (ν j)‖ < θ) (hd' : ∑ j, ‖V₀ j - dgo f (ν j)‖ < 1 - max ‖S₁‖ (1 / 8)) :
    ∃ (E₂ : Type) (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℂ E₂) (_ : FiniteDimensional ℂ E₂)
      (V : E₁ →ₗᵢ[ℂ] E₂) (r : I × κ → E₂) (S₂ : E₂ →L[ℂ] E₂) (w₂ : I → E₂) (hL : IsLevel S₂ w₂ (N + n)),
      Orthonormal ℂ r ∧ (∀ q, iadj V (r q) = 0) ∧ ‖S₂ - (cj V S₁ + dgo r fun q => ν q.1 q.2)‖ < θ ∧
      (∀ j x, hS.pr j x = x → hL.pr j (V x) = V x) ∧
      (∀ j u, (∀ g, hS.pr j g = g → inner ℂ g u = 0) → ∀ g, hL.pr j g = g → inner ℂ g (V u) = 0) ∧
      (∀ j k, hL.pr j (r (j, k)) = r (j, k) ∧ ∀ i ≠ j, ∀ g, hL.pr i g = g → inner ℂ g (r (j, k)) = 0) ∧
      ∀ j x, hL.pr j x = x → ∃ x₁, hS.pr j x₁ = x₁ ∧ ∃ b : κ → ℂ, x = V x₁ + ∑ k, b k • r (j, k) := by
  choose v hv using hv
  have hf := f.orthonormal
  obtain ⟨E₂, i1, i2, i3, V, c, D⟩ := exists_copies (I := I) E₁ Z
  let r : I × κ → E₂ := fun q => c q.1 (f q.2)
  have hr : Orthonormal ℂ r := D.orthonormal hf
  have hrV : ∀ q, iadj V (r q) = 0 := fun q => D.iadj_c q.1 _
  set a := ∑ j, ‖V₀ j - dgo f (ν j)‖ with ha
  -- the size of the links
  set G := lk D hS hn hV₀ hv with hG
  set η := min (θ - a) (1 - max ‖S₁‖ (1 / 8) - a) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  set ε : ℝ := η / 2 / (‖G‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεG : ‖(ε : ℂ) • G‖ < η := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg G]
  set S₂ := sa D hS hn hV₀ hv ε with hS₂
  set A₀ := cj V S₁ + dgo r fun q => ν q.1 q.2 with hA₀
  have hdist : ‖S₂ - A₀‖ < a + η := by
    have e : S₂ - A₀ = ∑ j, cj (c j) (V₀ j - dgo f (ν j)) + (ε : ℂ) • G := by
      have h1 : dgo r (fun q => ν q.1 q.2) = ∑ j, cj (c j) (dgo f (ν j)) := (sum_cj_dgo f ν).symm
      simp only [cj_sub]
      rw [hS₂, hA₀, h1, sa, pcopc, Finset.sum_sub_distrib]
      abel
    have h2 : ‖∑ j, cj (c j) (V₀ j - dgo f (ν j))‖ ≤ a :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_cj_le (c j) _)
    rw [e]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hA₀n : ‖A₀‖ ≤ max ‖S₁‖ (1 / 8) :=
    norm_cj_add_dgo_le hr hrV (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _) fun q =>
      (hν q.1 q.2).trans (le_max_right _ _)
  have hnorm : ‖S₂‖ < 1 := by
    have h1 : ‖S₂‖ ≤ ‖S₂ - A₀‖ + ‖A₀‖ := by simpa using norm_add_le (S₂ - A₀) A₀
    have h2 := min_le_right (θ - a) (1 - max ‖S₁‖ (1 / 8) - a)
    linarith
  have hL := isLevel_sa D hS hn hV₀ hv hε0.ne' hnorm
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hc : ∀ j y, hL.pr j (c j y) = c j y := fun j y => by
    obtain ⟨g, rfl⟩ := D.exists_coeff hS hn (hV₀ j) (hv j) y
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have h1 := hL.pr_pow j j (N + k)
    rw [ite_eq_left rfl, sa_pow_c D hS hn hV₀ hv, map_smul] at h1
    exact smul_right_injective _ hεc h1
  refine ⟨E₂, i1, i2, i3, V, r, S₂, fun j => V (w₁ j), hL, hr, hrV, ?_, ?_, ?_,
    fun j k => ⟨hc j _, ?_⟩, fun j x hx => ?_⟩
  · have h2 := min_le_left (θ - a) (1 - max ‖S₁‖ (1 / 8) - a)
    linarith
  · intro j x hx
    obtain ⟨q, hq⟩ := hS.exists_aeval j x
    rw [← hx, ← hq, aeval_eq_sum_of_pow hS.pow, sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [smul_apply, map_smul, map_smul]
    congr 1
    have h1 := hL.pr_pow j j k
    rwa [ite_eq_left rfl, sa_pow_V D hS hn hV₀ hv ε j (Finset.mem_range.1 hk)] at h1
  · intro j u hu g hg
    refine inner_block_sa D hS hn hV₀ hv hL (fun k _ => ?_) (fun y => ?_) hg
    · rw [V.inner_map_map]
      exact hu _ (by rw [hS.pr_pow, ite_eq_left rfl])
    · rw [← inner_conj_symm, D.perp, map_zero]
  · intro i hi g hg
    exact inner_block_sa D hS hn hV₀ hv hL (fun k _ => D.perp _ _ _) (fun y => D.ne i j hi _ _) hg
  · -- the block `j` is the sum of the old block and the copy
    let U : Submodule ℂ E₂ := (LinearMap.eqLocus (hS.pr j : E₁ →ₗ[ℂ] E₁) LinearMap.id).map (V : E₁ →ₗ[ℂ] E₂) ⊔
      LinearMap.range (c j : Z →ₗ[ℂ] E₂)
    have hU : x ∈ U := by
      obtain ⟨q, hq⟩ := hL.exists_aeval j x
      rw [← hx, ← hq, aeval_eq_sum_of_pow hL.pow, sum_apply]
      refine U.sum_mem fun k _ => ?_
      rw [smul_apply]
      refine U.smul_mem _ ?_
      rcases Nat.lt_or_ge k N with hk | hk
      · rw [sa_pow_V D hS hn hV₀ hv ε j hk]
        refine Submodule.mem_sup_left ⟨_, ?_, rfl⟩
        change hS.pr j ((S₁ ^ k) (w₁ j)) = (S₁ ^ k) (w₁ j)
        rw [hS.pr_pow, ite_eq_left rfl]
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [sa_pow_c D hS hn hV₀ hv]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ _ ⟨_, rfl⟩)
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Submodule.mem_sup.1 hU
    refine ⟨x₁, hx₁, fun k => inner ℂ (f k) y, ?_⟩
    rw [← hxy]
    congr 1
    change c j y = _
    conv_lhs => rw [← f.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, f.repr_apply_apply]

end FinInv.Q81
