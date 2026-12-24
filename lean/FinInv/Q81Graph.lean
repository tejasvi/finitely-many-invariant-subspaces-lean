import ISP.Base41I

/-!
# The step for one relation `i ≤ b`, without error in the orthogonal decomposition

`W`, `w` is a level with blocks of dimension `N` on a finite-dimensional space `F`, and `i, b ∈ I`. `graph_exact` is the
step `ISP.Base41.graph_step` for the relation `i ≤ b ∨ b`. It gives a level `S'`, `w'` on a larger space `E' ⊇ F`
(`V : F → E'` is the inclusion) that is close to `W ⊕ 0`. New is the third property, which is exact here: if a set `P`
of indices contains `i` whenever it contains `b`, then every `u ∈ F` orthogonal to the blocks `j ∈ P` of `F` is
orthogonal to the blocks `j ∈ P` of `E'`. So the orthogonal projection of `E'` onto `F` maps the sum of the blocks
`j ∈ P` of `E'` into the sum of the blocks `j ∈ P` of `F`.

The construction and the proof are those of `ISP/Base41I.lean` with `c = b`: the block `b` of `E'` is spanned by the
block `b` of `F` and vectors `y_{b,k}`, and the components of the `y_{b,k}` in `F` are in the block `i` of `F`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Q81

open Polynomial ISP.Base41

/-- **The step for one relation `i ≤ b`**, with an exact third property. -/
theorem graph_exact {I : Type} [Fintype I] [DecidableEq I] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {N : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w N) (i b : I) {θ ρ : ℝ} (hθ : 0 < θ)
    (hρ : 0 < ρ) :
    ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E') (_ : FiniteDimensional ℂ E')
      (V : F →ₗᵢ[ℂ] E') (S' : E' →L[ℂ] E') (w' : I → E') (hS : IsLevel S' w' (3 * N + 1)),
      ‖S' - cj V W‖ < θ ∧
      (∀ j x, hW.pr j x = x → hS.pr j (V x) = V x) ∧
      (∀ x, hW.pr i x = x → ∃ y, hS.pr b y = y ∧ ‖V x - y‖ ≤ ρ * ‖x‖) ∧
      (∀ P : I → Prop, (P b → P i) → ∀ u : F, (∀ j, P j → ∀ g, hW.pr j g = g → inner ℂ g u = 0) →
        ∀ j, P j → ∀ g, hS.pr j g = g → inner ℂ g (V u) = 0) ∧
      ∀ j, ∃ g : E', ‖g‖ = 1 ∧ hS.pr j g = g ∧ iadj V g = 0 ∧
        ∀ k, k ≠ j → ∀ x, hS.pr k x = x → inner ℂ x g = 0 := by
  classical
  obtain ⟨E', i1, i2, i3, V, r, D⟩ := exists_ext (I := I) F (2 * N + 1)
  have hN := hW.pos
  -- the constants
  set θ' := min θ (1 - ‖W‖) with hθ'
  have hθ'0 : 0 < θ' := lt_min hθ (by linarith [hW.norm])
  set s : ℝ := θ' / 2 / (‖tz r N‖ + 1) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨s', hs'0⟩ : ∃ s' : ℝ, 0 < s' := ⟨1, one_pos⟩
  let φ : Fin N → F →L[ℂ] ℂ := fun k => LinearMap.toContinuousLinearMap (hW.basis.coord (i, k))
  set C := ∑ k : Fin N, s'⁻¹ * s ^ (k : ℕ) * ‖φ k‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => by positivity
  set t : ℝ := (C + 1) / ρ with ht
  have ht0 : 0 < t := by positivity
  set G := gl D hW i b b hs0.ne' s' t with hG
  set ε : ℝ := θ' / 2 / (‖G‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  set S' := se D hW i b b hs0.ne' s' t ε with hS'
  have hdist : ‖S' - cj V W‖ < θ' := by
    have e : S' - cj V W = (s : ℂ) • tz r N + (ε : ℂ) • G := by
      rw [hS', se, ks]
      abel
    have h1 : ‖(s : ℂ) • tz r N‖ < θ' / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (tz r N)]
    have h2 : ‖(ε : ℂ) • G‖ < θ' / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg G]
    rw [e]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hnorm : ‖S'‖ < 1 := by
    have h1 : ‖S'‖ ≤ ‖S' - cj V W‖ + ‖cj V W‖ := by simpa using norm_add_le (S' - cj V W) (cj V W)
    have h2 := norm_cj_le V W
    have h3 := min_le_right θ (1 - ‖W‖)
    linarith
  have hL := isLevel_se D hW i b b hs0.ne' hε0.ne' hnorm
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  have hs'c : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'0.ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  -- membership in the blocks
  have hmV : ∀ j k, k < N → hL.pr j (V ((W ^ k) (w j))) = V ((W ^ k) (w j)) := fun j k hk => by
    have h1 := hL.pr_pow j j k
    rwa [ite_eq_left rfl, se_pow_V D hW i b b hs0.ne' ε j hk] at h1
  have hmy : ∀ j k, k < 2 * N + 1 →
      hL.pr j (yv V r N W w i b b s s' t j k) = yv V r N W w i b b s s' t j k := fun j k hk => by
    have h1 := hL.pr_pow j j (N + k)
    rw [ite_eq_left rfl, se_pow_yv D hW i b b hs0.ne' ε j hk, map_smul] at h1
    exact smul_right_injective _ (pow_ne_zero _ hεc) h1
  have hyV : ∀ (j : I) (k : ℕ), k < 2 * N + 1 → ∀ u : E', (∀ k', k' < 2 * N + 1 → inner ℂ (r j k') u = 0) →
      (j = b → k < N → inner ℂ (V ((W ^ k) (w i))) u = 0) → (j = b → ∀ k' < N, inner ℂ (r b k') u = 0) →
      inner ℂ (yv V r N W w i b b s s' t j k) u = 0 := by
    intro j k hk u h1 h2 h3
    rcases Nat.lt_or_ge k N with h4 | h4
    · rw [yv_lt i b b h4, inner_add_left, inner_smul_left, h1 k hk, mul_zero, zero_add]
      split_ifs with h5
      · rw [inner_smul_left, h2 h5 h4, mul_zero]
      · exact inner_zero_left _
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h4
      rcases Nat.lt_or_ge l N with h5 | h5
      · rw [yv_mid i b b h5, inner_add_left, inner_smul_left, h1 _ hk, mul_zero, zero_add]
        split_ifs with h6
        · rw [inner_smul_left, h3 h6 l h5, mul_zero]
        · exact inner_zero_left _
      · obtain rfl : l = N := by omega
        rw [show l + l = 2 * l by omega, yv_last]
        exact h1 _ (by omega)
  refine ⟨E', i1, i2, i3, V, S', fun j => V (w j), hL, lt_of_lt_of_le hdist (min_le_left _ _), ?_, ?_, ?_, ?_⟩
  · -- (G1)
    intro j x hx
    obtain ⟨q, hq⟩ := hW.exists_aeval j x
    rw [← hx, ← hq, aeval_eq_sum_of_pow hW.pow, sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [smul_apply, map_smul, map_smul, hmV j k (Finset.mem_range.1 hk)]
  · -- (G2)
    intro x hx
    have hxs : x = ∑ k : Fin N, φ k x • (W ^ (k : ℕ)) (w i) := by
      have h1 := hW.basis.sum_repr x
      rw [Fintype.sum_prod_type] at h1
      have h2 : ∀ j ≠ i, ∀ k, hW.basis.repr x (j, k) = 0 := fun j hj k => by
        obtain ⟨q, hq⟩ := hW.exists_aeval i x
        rw [hx, aeval_eq_sum_of_pow hW.pow, sum_apply] at hq
        rw [← hq, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun l hl => ?_
        have h3 := hW.basis_apply (i, ⟨l, Finset.mem_range.1 hl⟩)
        dsimp only at h3
        rw [smul_apply, map_smul, ← h3, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (fun e => hj (Prod.ext_iff.1 e).1), smul_zero]
      rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by rw [h2 j hj k, zero_smul])
        (fun h => absurd (Finset.mem_univ i) h)] at h1
      refine (h1.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
      rw [hW.basis_apply]
      rfl
    suffices h0 : ∃ y y', hL.pr b y = y ∧ hL.pr b y' = y' ∧ ‖V x - (y + y')‖ ≤ ρ * ‖x‖ by
      obtain ⟨y, y', h1, h2, h3⟩ := h0
      exact ⟨y + y', by rw [map_add, h1, h2], h3⟩
    refine ⟨∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹) • yv V r N W w i b b s s' t b k,
      ∑ k : Fin N, (-(φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹)) • yv V r N W w i b b s s' t b (N + k), ?_, ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hmy b k (by have := k.2; omega)]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hmy b (N + k) (by have := k.2; omega)]
    · have e : V x - ((∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹) • yv V r N W w i b b s s' t b k) +
          ∑ k : Fin N, (-(φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹)) • yv V r N W w i b b s s' t b (N + k)) =
          ∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹ * (s : ℂ) ^ (k : ℕ)) • r b (N + k) := by
        have h1 : V x = ∑ k : Fin N, φ k x • V ((W ^ (k : ℕ)) (w i)) := by
          conv_lhs => rw [hxs]
          rw [map_sum]
          simp only [map_smul]
        rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [yv_lt i b b k.2, yv_mid i b b k.2, ite_eq_left rfl, ite_eq_left rfl]
        have h2 : (φ k x * (s' : ℂ)⁻¹) * (s' : ℂ) = φ k x := by rw [mul_assoc, inv_mul_cancel₀ hs'c, mul_one]
        have h3 : (φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹) * ((t : ℂ) * (s : ℂ) ^ (k : ℕ)) =
            φ k x * (s' : ℂ)⁻¹ * (s : ℂ) ^ (k : ℕ) := by field_simp
        simp only [smul_add, smul_smul, neg_mul, neg_smul, h2, h3]
        abel
      rw [e]
      calc ‖∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹ * (s : ℂ) ^ (k : ℕ)) • r b (N + k)‖
          ≤ ∑ k : Fin N, t⁻¹ * (s'⁻¹ * s ^ (k : ℕ) * ‖φ k‖) * ‖x‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_smul, D.norm_r b (by have := k.2; omega), mul_one, norm_mul, norm_mul, norm_mul, norm_inv,
              norm_inv, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0.le,
              Real.norm_of_nonneg hs'0.le, Real.norm_of_nonneg ht0.le]
            have h1 := (φ k).le_opNorm x
            have h2 : 0 ≤ s'⁻¹ * t⁻¹ * s ^ (k : ℕ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h1 h2]
        _ = t⁻¹ * C * ‖x‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ρ * ‖x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [ht, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
  · -- (G3)
    intro P hP u hu j hj g hg
    have hub : ∀ j, P j → ∀ k, k < N → inner ℂ ((W ^ k) (w j)) u = 0 := fun j hj k _ =>
      hu j hj _ (by rw [hW.pr_pow, ite_eq_left rfl])
    refine inner_block_se D hW i b b hs0.ne' hL (fun k hk => ?_) (fun k hk => ?_) hg
    · rw [V.inner_map_map, hub j hj k hk]
    · refine hyV j k hk _ (fun k' _ => D.perp' j k' u) (fun h hkN => ?_) (fun _ k' _ => D.perp' b k' u)
      rw [V.inner_map_map, hub i (hP (h ▸ hj)) k hkN]
  · -- (G4)
    intro j
    refine ⟨r j (2 * N), D.norm_r j (by omega), ?_, D.iadj_r j _, fun k hk x hx => ?_⟩
    · have h1 := hmy j (2 * N) (by omega)
      rwa [yv_last] at h1
    · refine inner_block_se D hW i b b hs0.ne' hL (fun l _ => D.perp _ _ _) (fun l hl => ?_) hx
      refine hyV k l hl _ (fun k' hk' => ?_) (fun _ _ => D.perp _ _ _) (fun _ k' hk' => ?_)
      · rw [D.ortho k j k' (2 * N) hk' (by omega), ite_eq_right (fun h => hk h.1)]
      · rw [D.ortho b j k' (2 * N) (by omega) (by omega), ite_eq_right (fun h => by omega)]

end FinInv.Q81
