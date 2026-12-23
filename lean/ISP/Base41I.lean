import ISP.Base41F

/-!
# The step for one relation `i ≤ b ∨ c`

`W`, `w` is a level with blocks of dimension `N` on a finite-dimensional space `F`, and `i, b, c ∈ I`. `graph_step`
gives a level `S'`, `w'` on a larger space `E' ⊇ F` (`V : F → E'` is the inclusion) that is close to `W ⊕ 0`, such that:
* (G1) the block `j` of `F` is contained in the block `j` of `E'`;
* (G2) every vector `x` of the block `i` of `F` is within `ρ ‖x‖` of the sum of a vector of the block `b` and a vector
  of the block `c` of `E'`;
* (G3) let `P` be a set of indices that contains `i` if it contains `b` and `c`. For every `u ∈ F` orthogonal to the
  blocks `j ∈ P` of `F` there is a vector of `E'` within `β ‖u‖` of `u` that is orthogonal to the blocks `j ∈ P` of
  `E'`;
* (G4) the block `j` of `E'` contains a unit vector that is orthogonal to `F` and to all other blocks.

This replaces the graph step of [Ops, Subsection 4.4], which treats all triples `(i, b, c)` at once. Here one relation
is treated at a time, and the vectors of (G4), which are used for general position, are added in the same step.

Construction. `E' = F ⊕ R`, where `R` has an orthonormal basis `r_{j,k}`, `j ∈ I`, `k ≤ 2 N`. The block `j` of `E'` is
spanned by the block `j` of `F` and the vectors `y_{j,k}` (`yv`):
* `y_{j,k} = s^k r_{j,k} + [j = b] s' W^k w_i` for `k < N`;
* `y_{j,N+k} = s^k r_{j,N+k} + [j = c] t s^k r_{b,k}` for `k < N`;
* `y_{j,2N} = r_{j,2N}`.

Only two entries are off the diagonal. With `T₀ r_{j,k} = r_{j,k+1}` inside the two segments of length `N`, the operator
`W ⊕ s T₀` maps each `y_{j,k}` to `y_{j,k+1}` inside the segments and the last one to `0`. The operator `S'` also maps
the last vector of each chain to `ε` times the first vector of the next chain of the same block. The constants are
chosen in the order `s`, `s'`, `t`, `ε`.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-- `E'` is the orthogonal sum of `V F` and a space with the orthonormal basis `r j k`, `j ∈ I`, `k < Q`. -/
structure ExtData {F E' : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] (V : F →ₗᵢ[ℂ] E') (r : I → ℕ → E') (Q : ℕ) : Prop where
  ortho : ∀ j j' k k', k < Q → k' < Q → inner ℂ (r j k) (r j' k') = if j = j' ∧ k = k' then (1 : ℂ) else 0
  perp : ∀ x j k, inner ℂ (V x) (r j k) = 0
  span : ∀ e, ∃ x, ∃ c : I → ℕ → ℂ, e = V x + ∑ j, ∑ k ∈ Finset.range Q, c j k • r j k
  finrank : Module.finrank ℂ E' = Module.finrank ℂ F + Fintype.card I * Q

theorem exists_ext (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (Q : ℕ) :
    ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E') (_ : FiniteDimensional ℂ E')
      (V : F →ₗᵢ[ℂ] E') (r : I → ℕ → E'), ExtData V r Q := by
  let R := EuclideanSpace ℂ (I × Fin Q)
  let V : F →ₗᵢ[ℂ] WithLp 2 (F × R) :=
    { toFun := fun x => WithLp.toLp 2 (x, 0)
      map_add' := fun x y => by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
      norm_map' := fun x => by
        change ‖(WithLp.toLp 2 (x, (0 : R)) : WithLp 2 (F × R))‖ = ‖x‖
        rw [WithLp.prod_norm_eq_of_L2]
        simp [Real.sqrt_sq (norm_nonneg x)] }
  let r : I → ℕ → WithLp 2 (F × R) := fun j k =>
    if h : k < Q then WithLp.toLp 2 (0, EuclideanSpace.single (j, ⟨k, h⟩) 1) else 0
  have hr : ∀ j k (h : k < Q), r j k = WithLp.toLp 2 (0, EuclideanSpace.single (j, ⟨k, h⟩) 1) := fun j k h => by
    simp only [r, h, dite_true]
  refine ⟨WithLp 2 (F × R), inferInstance, inferInstance, inferInstance, V, r, ?_, ?_, ?_, ?_⟩
  · intro j j' k k' hk hk'
    rw [hr j k hk, hr j' k' hk', WithLp.prod_inner_apply]
    change inner ℂ (0 : F) 0 + inner ℂ (EuclideanSpace.single (j, (⟨k, hk⟩ : Fin Q)) (1 : ℂ))
      (EuclideanSpace.single (j', (⟨k', hk'⟩ : Fin Q)) (1 : ℂ)) = _
    rw [inner_zero_left, zero_add, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp [Prod.ext_iff]
  · intro x j k
    by_cases hk : k < Q
    · rw [hr j k hk, WithLp.prod_inner_apply]
      change inner ℂ x (0 : F) + inner ℂ (0 : R) (EuclideanSpace.single (j, (⟨k, hk⟩ : Fin Q)) (1 : ℂ)) = 0
      rw [inner_zero_left, inner_zero_right, add_zero]
    · have : r j k = 0 := by simp only [r, hk, dite_false]
      rw [this, inner_zero_right]
  · intro e
    let L : R →ₗ[ℂ] WithLp 2 (F × R) :=
      { toFun := fun y => WithLp.toLp 2 (0, y)
        map_add' := fun x y => by
          change WithLp.toLp 2 ((0 : F), x + y) = WithLp.toLp 2 ((0 : F) + 0, x + y)
          rw [add_zero]
        map_smul' := fun a x => by
          change WithLp.toLp 2 ((0 : F), a • x) = WithLp.toLp 2 (a • (0 : F), a • x)
          rw [smul_zero] }
    refine ⟨e.fst, fun j k => if h : k < Q then e.snd (j, ⟨k, h⟩) else 0, ?_⟩
    have h1 : e = V e.fst + L e.snd := by
      change e = WithLp.toLp 2 (e.fst, 0) + WithLp.toLp 2 (0, e.snd)
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    have h2 : e.snd = ∑ q : I × Fin Q, e.snd q • EuclideanSpace.single q (1 : ℂ) := by
      have h3 := (EuclideanSpace.basisFun (I × Fin Q) ℂ).sum_repr e.snd
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h3
      exact h3.symm
    have h4 : L e.snd = ∑ j, ∑ k ∈ Finset.range Q, (if h : k < Q then e.snd (j, ⟨k, h⟩) else 0) • r j k := by
      conv_lhs => rw [h2]
      rw [map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun k => (if h : k < Q then e.snd (j, ⟨k, h⟩) else 0) • r j k) Q]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hr j k k.2, dite_eq_left k.2]
      rfl
    exact h1.trans (congrArg (V e.fst + ·) h4)
  · have h1 : Module.finrank ℂ (WithLp 2 (F × R)) = Module.finrank ℂ (F × R) :=
      (WithLp.linearEquiv 2 ℂ (F × R)).finrank_eq
    rw [h1, Module.finrank_prod, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]

/-- A vector orthogonal to the generators of a block is orthogonal to the block. -/
theorem IsLevel.inner_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d) {i : I} {u : E}
    (hu : ∀ l < d, inner ℂ ((S ^ l) (v i)) u = 0) {x : E} (hx : h.pr i x = x) : inner ℂ x u = 0 := by
  obtain ⟨q, hq⟩ := h.exists_aeval i x
  rw [← hx, ← hq, aeval_eq_sum_of_pow h.pow, sum_apply, sum_inner]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [smul_apply, inner_smul_left, hu l (Finset.mem_range.1 hl), mul_zero]

section Step

variable {F E' : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
variable {V : F →ₗᵢ[ℂ] E'} {r : I → ℕ → E'} {N : ℕ} {W : F →L[ℂ] F} {w : I → F}

theorem ExtData.iadj_r {Q : ℕ} (D : ExtData V r Q) (j : I) (k : ℕ) : iadj V (r j k) = 0 := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_iadj, D.perp, inner_zero_right]

theorem ExtData.perp' {Q : ℕ} (D : ExtData V r Q) (j : I) (k : ℕ) (x : F) : inner ℂ (r j k) (V x) = 0 := by
  rw [← inner_conj_symm, D.perp, map_zero]

theorem ExtData.norm_r {Q : ℕ} (D : ExtData V r Q) (j : I) {k : ℕ} (hk : k < Q) : ‖r j k‖ = 1 := by
  have h1 := D.ortho j j k k hk hk
  rw [ite_eq_left ⟨rfl, rfl⟩] at h1
  have h2 : ‖r j k‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- `T₀ r_{j,k} = r_{j,k+1}` inside the two segments of length `N`, and `0` at their ends and on `V F`. -/
noncomputable def tz (r : I → ℕ → E') (N : ℕ) : E' →L[ℂ] E' :=
  ∑ j, ∑ k ∈ Finset.range (2 * N + 1),
    if k + 1 < N ∨ (N ≤ k ∧ k + 1 < 2 * N) then (innerSL ℂ (r j k)).smulRight (r j (k + 1)) else 0

theorem tz_apply (r : I → ℕ → E') (N : ℕ) (x : E') : tz r N x = ∑ j, ∑ k ∈ Finset.range (2 * N + 1),
    if k + 1 < N ∨ (N ≤ k ∧ k + 1 < 2 * N) then inner ℂ (r j k) x • r j (k + 1) else 0 := by
  rw [tz, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rfl
  · rfl

theorem tz_V (D : ExtData V r (2 * N + 1)) (x : F) : tz r N (V x) = 0 := by
  rw [tz_apply]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  rw [D.perp', zero_smul, ite_self]

theorem tz_r (D : ExtData V r (2 * N + 1)) (j : I) {k : ℕ} (hk : k < 2 * N + 1) :
    tz r N (r j k) = if k + 1 < N ∨ (N ≤ k ∧ k + 1 < 2 * N) then r j (k + 1) else 0 := by
  rw [tz_apply, Finset.sum_eq_single j, Finset.sum_eq_single k]
  · have h0 : inner ℂ (r j k) (r j k) = (1 : ℂ) := by rw [D.ortho j j k k hk hk, ite_eq_left ⟨rfl, rfl⟩]
    rw [h0, one_smul]
  · intro k' hk' hne
    have h0 : inner ℂ (r j k') (r j k) = (0 : ℂ) := by
      rw [D.ortho j j k' k (Finset.mem_range.1 hk') hk, ite_eq_right (fun h => hne h.2)]
    rw [h0, zero_smul, ite_self]
  · intro h
    exact absurd (Finset.mem_range.2 hk) h
  · intro j' _ hne
    refine Finset.sum_eq_zero fun k' hk' => ?_
    have h0 : inner ℂ (r j' k') (r j k) = (0 : ℂ) := by
      rw [D.ortho j' j k' k (Finset.mem_range.1 hk') hk, ite_eq_right (fun h => hne h.1)]
    rw [h0, zero_smul, ite_self]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The vectors `y_{j,k}`. -/
noncomputable def yv (V : F →ₗᵢ[ℂ] E') (r : I → ℕ → E') (N : ℕ) (W : F →L[ℂ] F) (w : I → F) (i b c : I) (s s' t : ℝ)
    (j : I) (k : ℕ) : E' :=
  if k < N then ((s : ℂ) ^ k) • r j k + (if j = b then (s' : ℂ) • V ((W ^ k) (w i)) else 0)
  else if k < 2 * N then
    ((s : ℂ) ^ (k - N)) • r j k + (if j = c then ((t : ℂ) * (s : ℂ) ^ (k - N)) • r b (k - N) else 0)
  else r j k

variable (D : ExtData V r (2 * N + 1)) (hW : IsLevel W w N) (i b c : I) {s s' t : ℝ}

theorem yv_lt {j : I} {k : ℕ} (hk : k < N) : yv V r N W w i b c s s' t j k =
    ((s : ℂ) ^ k) • r j k + (if j = b then (s' : ℂ) • V ((W ^ k) (w i)) else 0) := by
  rw [yv, ite_eq_left hk]

theorem yv_mid {j : I} {k : ℕ} (hk : k < N) : yv V r N W w i b c s s' t j (N + k) =
    ((s : ℂ) ^ k) • r j (N + k) + (if j = c then ((t : ℂ) * (s : ℂ) ^ k) • r b k else 0) := by
  rw [yv, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem yv_last {j : I} : yv V r N W w i b c s s' t j (2 * N) = r j (2 * N) := by
  rw [yv, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `W ⊕ s T₀`. -/
noncomputable def ks (V : F →ₗᵢ[ℂ] E') (r : I → ℕ → E') (N : ℕ) (W : F →L[ℂ] F) (s : ℝ) : E' →L[ℂ] E' :=
  cj V W + (s : ℂ) • tz r N

include D in
theorem ks_V (x : F) : ks V r N W s (V x) = V (W x) := by
  change cj V W (V x) + (s : ℂ) • tz r N (V x) = _
  rw [cj_apply_map, tz_V D, smul_zero, add_zero]

include D in
theorem ks_r (j : I) {k : ℕ} (hk : k < 2 * N + 1) :
    ks V r N W s (r j k) = if k + 1 < N ∨ (N ≤ k ∧ k + 1 < 2 * N) then (s : ℂ) • r j (k + 1) else 0 := by
  change cj V W (r j k) + (s : ℂ) • tz r N (r j k) = _
  rw [cj_apply, D.iadj_r, map_zero, map_zero, zero_add, tz_r D j hk]
  split_ifs
  · rfl
  · rw [smul_zero]

include D hW in
/-- `W ⊕ s T₀` moves the `y_{j,k}` along the three chains. -/
theorem ks_yv (j : I) {k : ℕ} (hk : k < 2 * N + 1) : ks V r N W s (yv V r N W w i b c s s' t j k) =
    if k + 1 < N ∨ (N ≤ k ∧ k + 1 < 2 * N) then yv V r N W w i b c s s' t j (k + 1) else 0 := by
  have hN := hW.pos
  rcases Nat.lt_or_ge k N with h1 | h1
  · rw [yv_lt i b c h1, map_add, map_smul, ks_r D j hk]
    have h2 : ks V r N W s (if j = b then (s' : ℂ) • V ((W ^ k) (w i)) else 0) =
        if j = b then (s' : ℂ) • V ((W ^ (k + 1)) (w i)) else 0 := by
      split_ifs
      · rw [map_smul, ks_V D, pow_succ_apply]
      · exact map_zero _
    rw [h2]
    by_cases h3 : k + 1 < N
    · rw [ite_eq_left (Or.inl h3), ite_eq_left (Or.inl h3), yv_lt i b c h3, smul_smul, ← pow_succ]
    · have h4 : ¬ (k + 1 < N ∨ (N ≤ k ∧ k + 1 < 2 * N)) := by omega
      rw [ite_eq_right h4, ite_eq_right h4, smul_zero, zero_add, pow_apply_eq_zero hW.pow (by omega), map_zero,
        smul_zero, ite_self]
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
    rcases Nat.lt_or_ge l N with h2 | h2
    · rw [yv_mid i b c h2, map_add, map_smul, ks_r D j hk]
      have h3 : ks V r N W s (if j = c then ((t : ℂ) * (s : ℂ) ^ l) • r b l else 0) =
          if j = c then (if l + 1 < N then ((t : ℂ) * (s : ℂ) ^ (l + 1)) • r b (l + 1) else 0) else 0 := by
        by_cases hj : j = c
        · rw [ite_eq_left hj, ite_eq_left hj, map_smul, ks_r D b (by omega)]
          by_cases h4 : l + 1 < N
          · rw [ite_eq_left (Or.inl h4), ite_eq_left h4, smul_smul, mul_assoc, ← pow_succ]
          · rw [ite_eq_right (by omega), ite_eq_right h4, smul_zero]
        · rw [ite_eq_right hj, ite_eq_right hj]
          exact map_zero _
      rw [h3]
      by_cases h4 : l + 1 < N
      · have h5 : N + l + 1 < N ∨ (N ≤ N + l ∧ N + l + 1 < 2 * N) := by omega
        rw [ite_eq_left h5, ite_eq_left h5, ite_eq_left h4, Nat.add_assoc, yv_mid i b c h4, smul_smul, ← pow_succ]
      · have h5 : ¬ (N + l + 1 < N ∨ (N ≤ N + l ∧ N + l + 1 < 2 * N)) := by omega
        rw [ite_eq_right h5, ite_eq_right h5, ite_eq_right h4, smul_zero, zero_add, ite_self]
    · obtain rfl : l = N := by omega
      have h5 : ¬ (l + l + 1 < l ∨ (l ≤ l + l ∧ l + l + 1 < 2 * l)) := by omega
      rw [ite_eq_right h5, show l + l = 2 * l by omega, yv_last, ks_r D j (by omega), ite_eq_right (by omega)]

include D hW in
/-- The vectors `V W^k w_j` and `y_{j,k}` span `E'`. -/
theorem yv_span (hs : s ≠ 0) :
    ⊤ ≤ Submodule.span ℂ (Set.range (Sum.elim (fun q : I × Fin N => V ((W ^ (q.2 : ℕ)) (w q.1)))
      fun q : I × Fin (2 * N + 1) => yv V r N W w i b c s s' t q.1 q.2)) := by
  set U := Submodule.span ℂ (Set.range (Sum.elim (fun q : I × Fin N => V ((W ^ (q.2 : ℕ)) (w q.1)))
      fun q : I × Fin (2 * N + 1) => yv V r N W w i b c s s' t q.1 q.2)) with hU
  have hsc : ∀ k, (s : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Complex.ofReal_ne_zero.2 hs)
  have h1 : ∀ j k, k < N → V ((W ^ k) (w j)) ∈ U := fun j k hk =>
    Submodule.subset_span ⟨Sum.inl (j, ⟨k, hk⟩), rfl⟩
  have h2 : ∀ j k, k < 2 * N + 1 → yv V r N W w i b c s s' t j k ∈ U := fun j k hk =>
    Submodule.subset_span ⟨Sum.inr (j, ⟨k, hk⟩), rfl⟩
  have h3 : ∀ x, V x ∈ U := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range fun q : I × Fin N => (W ^ (q.2 : ℕ)) (w q.1)) := hW.span Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact h1 q.1 q.2 q.2.2
    | zero => rw [map_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact U.smul_mem a hx
  have h4 : ∀ j k, k < N → r j k ∈ U := fun j k hk => by
    have h5 := h2 j k (by omega)
    rw [yv_lt i b c hk] at h5
    have h6 : (if j = b then (s' : ℂ) • V ((W ^ k) (w i)) else 0) ∈ U := by
      split_ifs
      · exact U.smul_mem _ (h3 _)
      · exact U.zero_mem
    have h7 := U.sub_mem h5 h6
    rw [add_sub_cancel_right] at h7
    exact (U.smul_mem_iff (hsc k)).1 h7
  have h5 : ∀ j k, k < N → r j (N + k) ∈ U := fun j k hk => by
    have h5 := h2 j (N + k) (by omega)
    rw [yv_mid i b c hk] at h5
    have h6 : (if j = c then ((t : ℂ) * (s : ℂ) ^ k) • r b k else 0) ∈ U := by
      split_ifs
      · exact U.smul_mem _ (h4 _ _ hk)
      · exact U.zero_mem
    have h7 := U.sub_mem h5 h6
    rw [add_sub_cancel_right] at h7
    exact (U.smul_mem_iff (hsc k)).1 h7
  intro e _
  obtain ⟨x, a, rfl⟩ := D.span e
  refine U.add_mem (h3 x) (U.sum_mem fun j _ => U.sum_mem fun k hk => U.smul_mem _ ?_)
  have hk' := Finset.mem_range.1 hk
  rcases Nat.lt_or_ge k N with h6 | h6
  · exact h4 j k h6
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h6
    rcases Nat.lt_or_ge l N with h7 | h7
    · exact h5 j l h7
    · obtain rfl : l = N := by omega
      have h8 := h2 j (2 * l) (by omega)
      rwa [yv_last, show 2 * l = l + l by omega] at h8

/-- The basis `V W^k w_j`, `y_{j,k}` of `E'`. -/
noncomputable def ybasis (hs : s ≠ 0) (s' t : ℝ) : Module.Basis ((I × Fin N) ⊕ (I × Fin (2 * N + 1))) ℂ E' :=
  basisOfTopLeSpanOfCardEqFinrank _ (yv_span D hW i b c (s' := s') (t := t) hs) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, D.finrank,
      hW.finrank])

/-- The operator that connects the chains of a block. -/
noncomputable def gl (hs : s ≠ 0) (s' t : ℝ) : E' →L[ℂ] E' :=
  LinearMap.toContinuousLinearMap ((ybasis D hW i b c hs s' t).constr ℂ (Sum.elim
    (fun q => if (q.2 : ℕ) + 1 = N then yv V r N W w i b c s s' t q.1 0 else 0)
    fun q => if (q.2 : ℕ) + 1 = N ∨ (q.2 : ℕ) + 1 = 2 * N then yv V r N W w i b c s s' t q.1 (q.2 + 1) else 0))

theorem gl_V (hs : s ≠ 0) (j : I) {k : ℕ} (hk : k < N) : gl D hW i b c hs s' t (V ((W ^ k) (w j))) =
    if k + 1 = N then yv V r N W w i b c s s' t j 0 else 0 := by
  have h1 := (ybasis D hW i b c hs s' t).constr_basis ℂ (Sum.elim
    (fun q : I × Fin N => if (q.2 : ℕ) + 1 = N then yv V r N W w i b c s s' t q.1 0 else 0)
    fun q : I × Fin (2 * N + 1) => if (q.2 : ℕ) + 1 = N ∨ (q.2 : ℕ) + 1 = 2 * N then
      yv V r N W w i b c s s' t q.1 (q.2 + 1) else 0) (Sum.inl (j, ⟨k, hk⟩))
  rw [ybasis, coe_basisOfTopLeSpanOfCardEqFinrank] at h1
  exact h1

theorem gl_yv (hs : s ≠ 0) (j : I) {k : ℕ} (hk : k < 2 * N + 1) :
    gl D hW i b c hs s' t (yv V r N W w i b c s s' t j k) =
      if k + 1 = N ∨ k + 1 = 2 * N then yv V r N W w i b c s s' t j (k + 1) else 0 := by
  have h1 := (ybasis D hW i b c hs s' t).constr_basis ℂ (Sum.elim
    (fun q : I × Fin N => if (q.2 : ℕ) + 1 = N then yv V r N W w i b c s s' t q.1 0 else 0)
    fun q : I × Fin (2 * N + 1) => if (q.2 : ℕ) + 1 = N ∨ (q.2 : ℕ) + 1 = 2 * N then
      yv V r N W w i b c s s' t q.1 (q.2 + 1) else 0) (Sum.inr (j, ⟨k, hk⟩))
  rw [ybasis, coe_basisOfTopLeSpanOfCardEqFinrank] at h1
  exact h1

/-- `S' = W ⊕ s T₀ + ε G`. -/
noncomputable def se (hs : s ≠ 0) (s' t ε : ℝ) : E' →L[ℂ] E' := ks V r N W s + (ε : ℂ) • gl D hW i b c hs s' t

/-- The number of factors `ε` in front of `y_{j,k}`. -/
def ee (N k : ℕ) : ℕ := 1 + (if N ≤ k then 1 else 0) + (if 2 * N ≤ k then 1 else 0)

theorem se_pow_V (hs : s ≠ 0) (ε : ℝ) (j : I) {k : ℕ} (hk : k < N) :
    (se D hW i b c hs s' t ε ^ k) (V (w j)) = V ((W ^ k) (w j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ_apply, ih (by omega)]
    change ks V r N W s _ + (ε : ℂ) • gl D hW i b c hs s' t _ = _
    rw [ks_V D, gl_V D hW i b c hs j (by omega), ite_eq_right (by omega), smul_zero, add_zero, pow_succ_apply]

theorem se_yv (hs : s ≠ 0) (ε : ℝ) (j : I) {k : ℕ} (hk : k < 2 * N) :
    se D hW i b c hs s' t ε (yv V r N W w i b c s s' t j k) =
      (if k + 1 = N ∨ k + 1 = 2 * N then (ε : ℂ) else 1) • yv V r N W w i b c s s' t j (k + 1) := by
  change ks V r N W s _ + (ε : ℂ) • gl D hW i b c hs s' t _ = _
  rw [ks_yv D hW i b c j (by omega), gl_yv D hW i b c hs j (by omega)]
  by_cases h1 : k + 1 = N ∨ k + 1 = 2 * N
  · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left h1, zero_add]
  · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_right h1, smul_zero, add_zero, one_smul]

theorem se_pow_yv (hs : s ≠ 0) (ε : ℝ) (j : I) {k : ℕ} (hk : k < 2 * N + 1) :
    (se D hW i b c hs s' t ε ^ (N + k)) (V (w j)) = ((ε : ℂ) ^ ee N k) • yv V r N W w i b c s s' t j k := by
  have hN := hW.pos
  induction k with
  | zero =>
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 : (se D hW i b c hs s' t ε ^ (N' + 1)) (V (w j)) = (ε : ℂ) • yv V r N W w i b c s s' t j 0 := by
      rw [pow_succ_apply, se_pow_V D hW i b c hs ε j (by omega)]
      change ks V r N W s _ + (ε : ℂ) • gl D hW i b c hs s' t _ = _
      rw [ks_V D, gl_V D hW i b c hs j (by omega), ite_eq_left hN'.symm, ← pow_succ_apply,
        pow_apply_eq_zero hW.pow (by omega), map_zero, zero_add]
    rw [← hN'] at h1
    have h2 : ee N 0 = 1 := by simp [ee, hN.ne']
    rw [Nat.add_zero, h1, h2, pow_one]
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ_apply, ih (by omega), map_smul, se_yv D hW i b c hs ε j (by omega), smul_smul]
    congr 1
    by_cases h1 : k + 1 = N ∨ k + 1 = 2 * N
    · have h2 : ee N (k + 1) = ee N k + 1 := by
        unfold ee
        split_ifs <;> omega
      rw [ite_eq_left h1, h2, pow_succ]
    · have h2 : ee N (k + 1) = ee N k := by
        unfold ee
        split_ifs <;> omega
      rw [ite_eq_right h1, h2, mul_one]

theorem se_pow_top (hs : s ≠ 0) (ε : ℝ) (j : I) : (se D hW i b c hs s' t ε ^ (3 * N + 1)) (V (w j)) = 0 := by
  have hN := hW.pos
  rw [show 3 * N + 1 = (N + 2 * N) + 1 by omega, pow_succ_apply, se_pow_yv D hW i b c hs ε j (by omega), map_smul]
  change _ • (ks V r N W s _ + (ε : ℂ) • gl D hW i b c hs s' t _) = 0
  rw [ks_yv D hW i b c j (by omega), gl_yv D hW i b c hs j (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), smul_zero, add_zero, smul_zero]

theorem isLevel_se (hs : s ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (hn : ‖se D hW i b c hs s' t ε‖ < 1) :
    IsLevel (se D hW i b c hs s' t ε) (fun j => V (w j)) (3 * N + 1) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  have h1 : ∀ j k, k < 2 * N + 1 → yv V r N W w i b c s s' t j k =
      ((ε : ℂ) ^ ee N k)⁻¹ • (se D hW i b c hs s' t ε ^ (N + k)) (V (w j)) := fun j k hk => by
    rw [se_pow_yv D hW i b c hs ε j hk, inv_smul_smul₀ (pow_ne_zero _ hεc)]
  have h3 : ∀ j k, k < 2 * N + 1 → (se D hW i b c hs s' t ε ^ (3 * N + 1)) (yv V r N W w i b c s s' t j k) = 0 := by
    intro j k hk
    rw [h1 j k hk, map_smul, ← pow_add_apply, add_comm, pow_add_apply, se_pow_top, map_zero, smul_zero]
  refine IsLevel.of_span (by omega) ?_ hn (by rw [D.finrank, hW.finrank]; ring) ?_
  · have h2 : ((se D hW i b c hs s' t ε ^ (3 * N + 1) : E' →L[ℂ] E') : E' →ₗ[ℂ] E') = 0 := by
      refine (ybasis D hW i b c hs s' t).ext fun q => ?_
      rw [ybasis, coe_basisOfTopLeSpanOfCardEqFinrank]
      rcases q with ⟨j, k⟩ | ⟨j, k⟩
      · change (se D hW i b c hs s' t ε ^ (3 * N + 1)) (V ((W ^ (k : ℕ)) (w j))) = 0
        rw [← se_pow_V D hW i b c hs ε j k.2, ← pow_add_apply, add_comm, pow_add_apply, se_pow_top, map_zero]
      · exact h3 j k k.2
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h2 x
  · refine (yv_span D hW i b c (s' := s') (t := t) hs).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨q, rfl⟩
    rcases q with ⟨j, k⟩ | ⟨j, k⟩
    · have h2 : (k : ℕ) < 3 * N + 1 := by have := k.2; omega
      change V ((W ^ (k : ℕ)) (w j)) ∈ _
      rw [← se_pow_V D hW i b c hs ε j k.2]
      exact Submodule.subset_span ⟨(j, ⟨k, h2⟩), rfl⟩
    · have h2 : N + (k : ℕ) < 3 * N + 1 := by have := k.2; omega
      change yv V r N W w i b c s s' t j k ∈ _
      rw [h1 j k k.2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, ⟨N + k, h2⟩), rfl⟩)

/-- To check orthogonality to a block of `E'`, it suffices to check the `V W^k w_j` and the `y_{j,k}`. -/
theorem inner_block_se (hs : s ≠ 0) {ε : ℝ} (hL : IsLevel (se D hW i b c hs s' t ε) (fun j => V (w j)) (3 * N + 1))
    {j : I} {u : E'} (h1 : ∀ k < N, inner ℂ (V ((W ^ k) (w j))) u = 0)
    (h2 : ∀ k < 2 * N + 1, inner ℂ (yv V r N W w i b c s s' t j k) u = 0) {x : E'} (hx : hL.pr j x = x) :
    inner ℂ x u = 0 := by
  refine hL.inner_block (fun l hl => ?_) hx
  rcases Nat.lt_or_ge l N with h3 | h3
  · rw [se_pow_V D hW i b c hs ε j h3]
    exact h1 l h3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [se_pow_yv D hW i b c hs ε j (by omega), inner_smul_left, h2 k (by omega), mul_zero]

end Step

/-- **The step for one relation.** -/
theorem graph_step {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {N : ℕ}
    {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w N) (i b c : I) {θ ρ β : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (hβ : 0 < β) :
    ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E') (_ : FiniteDimensional ℂ E')
      (V : F →ₗᵢ[ℂ] E') (S' : E' →L[ℂ] E') (w' : I → E') (hS : IsLevel S' w' (3 * N + 1)),
      ‖S' - cj V W‖ < θ ∧
      (∀ j x, hW.pr j x = x → hS.pr j (V x) = V x) ∧
      (∀ x, hW.pr i x = x → ∃ y y', hS.pr b y = y ∧ hS.pr c y' = y' ∧ ‖V x - (y + y')‖ ≤ ρ * ‖x‖) ∧
      (∀ P : I → Prop, (P b → P c → P i) → ∀ u : F, (∀ j, P j → ∀ g, hW.pr j g = g → inner ℂ g u = 0) →
        ∃ u' : E', (∀ j, P j → ∀ g, hS.pr j g = g → inner ℂ g u' = 0) ∧ ‖u' - V u‖ ≤ β * ‖u‖) ∧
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
  set A := ∑ k ∈ Finset.range N, (s ^ k)⁻¹ * ‖(W ^ k) (w i)‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => by positivity
  set s' : ℝ := β / (A + 1) with hs'
  have hs'0 : 0 < s' := by positivity
  let φ : Fin N → F →L[ℂ] ℂ := fun k => LinearMap.toContinuousLinearMap (hW.basis.coord (i, k))
  set C := ∑ k : Fin N, s'⁻¹ * s ^ (k : ℕ) * ‖φ k‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => by positivity
  set t : ℝ := (C + 1) / ρ with ht
  have ht0 : 0 < t := by positivity
  set G := gl D hW i b c hs0.ne' s' t with hG
  set ε : ℝ := θ' / 2 / (‖G‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  set S' := se D hW i b c hs0.ne' s' t ε with hS'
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
  have hL := isLevel_se D hW i b c hs0.ne' hε0.ne' hnorm
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  have hs'c : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'0.ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  -- membership in the blocks
  have hmV : ∀ j k, k < N → hL.pr j (V ((W ^ k) (w j))) = V ((W ^ k) (w j)) := fun j k hk => by
    have h1 := hL.pr_pow j j k
    rwa [ite_eq_left rfl, se_pow_V D hW i b c hs0.ne' ε j hk] at h1
  have hmy : ∀ j k, k < 2 * N + 1 →
      hL.pr j (yv V r N W w i b c s s' t j k) = yv V r N W w i b c s s' t j k := fun j k hk => by
    have h1 := hL.pr_pow j j (N + k)
    rw [ite_eq_left rfl, se_pow_yv D hW i b c hs0.ne' ε j hk, map_smul] at h1
    exact smul_right_injective _ (pow_ne_zero _ hεc) h1
  have hyV : ∀ (j : I) (k : ℕ), k < 2 * N + 1 → ∀ u : E', (∀ k', k' < 2 * N + 1 → inner ℂ (r j k') u = 0) →
      (j = b → k < N → inner ℂ (V ((W ^ k) (w i))) u = 0) → (j = c → ∀ k' < N, inner ℂ (r b k') u = 0) →
      inner ℂ (yv V r N W w i b c s s' t j k) u = 0 := by
    intro j k hk u h1 h2 h3
    rcases Nat.lt_or_ge k N with h4 | h4
    · rw [yv_lt i b c h4, inner_add_left, inner_smul_left, h1 k hk, mul_zero, zero_add]
      split_ifs with h5
      · rw [inner_smul_left, h2 h5 h4, mul_zero]
      · exact inner_zero_left _
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h4
      rcases Nat.lt_or_ge l N with h5 | h5
      · rw [yv_mid i b c h5, inner_add_left, inner_smul_left, h1 _ hk, mul_zero, zero_add]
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
    refine ⟨∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹) • yv V r N W w i b c s s' t b k,
      ∑ k : Fin N, (-(φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹)) • yv V r N W w i b c s s' t c (N + k), ?_, ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hmy b k (by have := k.2; omega)]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hmy c (N + k) (by have := k.2; omega)]
    · have e : V x - ((∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹) • yv V r N W w i b c s s' t b k) +
          ∑ k : Fin N, (-(φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹)) • yv V r N W w i b c s s' t c (N + k)) =
          ∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹ * (s : ℂ) ^ (k : ℕ)) • r c (N + k) := by
        have h1 : V x = ∑ k : Fin N, φ k x • V ((W ^ (k : ℕ)) (w i)) := by
          conv_lhs => rw [hxs]
          rw [map_sum]
          simp only [map_smul]
        rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [yv_lt i b c k.2, yv_mid i b c k.2, ite_eq_left rfl, ite_eq_left rfl]
        have h2 : (φ k x * (s' : ℂ)⁻¹) * (s' : ℂ) = φ k x := by rw [mul_assoc, inv_mul_cancel₀ hs'c, mul_one]
        have h3 : (φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹) * ((t : ℂ) * (s : ℂ) ^ (k : ℕ)) =
            φ k x * (s' : ℂ)⁻¹ * (s : ℂ) ^ (k : ℕ) := by field_simp
        simp only [smul_add, smul_smul, neg_mul, neg_smul, h2, h3]
        abel
      rw [e]
      calc ‖∑ k : Fin N, (φ k x * (s' : ℂ)⁻¹ * (t : ℂ)⁻¹ * (s : ℂ) ^ (k : ℕ)) • r c (N + k)‖
          ≤ ∑ k : Fin N, t⁻¹ * (s'⁻¹ * s ^ (k : ℕ) * ‖φ k‖) * ‖x‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_smul, D.norm_r c (by have := k.2; omega), mul_one, norm_mul, norm_mul, norm_mul, norm_inv,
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
    intro P hP u hu
    have hub : ∀ j, P j → ∀ k, k < N → inner ℂ ((W ^ k) (w j)) u = 0 := fun j hj k _ =>
      hu j hj _ (by rw [hW.pr_pow, ite_eq_left rfl])
    by_cases hbc : P b ∧ ¬ P c
    · set z : E' := ∑ k ∈ Finset.range N, ((s' : ℂ) * ((s : ℂ) ^ k)⁻¹ * inner ℂ ((W ^ k) (w i)) u) • r b k with hz
      have hrz : ∀ j k, k < 2 * N + 1 → inner ℂ (r j k) z =
          if j = b ∧ k < N then (s' : ℂ) * ((s : ℂ) ^ k)⁻¹ * inner ℂ ((W ^ k) (w i)) u else 0 := fun j k hk => by
        rw [hz, inner_sum]
        by_cases h1 : j = b ∧ k < N
        · rw [ite_eq_left h1, Finset.sum_eq_single k]
          · rw [inner_smul_right, D.ortho j b k k hk hk, ite_eq_left ⟨h1.1, rfl⟩, mul_one]
          · intro k' hk' hne
            rw [inner_smul_right, D.ortho j b k k' hk (by have := Finset.mem_range.1 hk'; omega),
              ite_eq_right (fun h => hne h.2.symm), mul_zero]
          · intro h
            exact absurd (Finset.mem_range.2 h1.2) h
        · rw [ite_eq_right h1]
          refine Finset.sum_eq_zero fun k' hk' => ?_
          have h2 := Finset.mem_range.1 hk'
          rw [inner_smul_right, D.ortho j b k k' hk (by omega),
            ite_eq_right (fun h => h1 ⟨h.1, by rw [h.2]; exact h2⟩), mul_zero]
      have hVz : ∀ x, inner ℂ (V x) z = 0 := fun x => by
        rw [hz, inner_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [inner_smul_right, D.perp, mul_zero]
      refine ⟨V u - z, fun j hj g hg => ?_, ?_⟩
      · refine inner_block_se D hW i b c hs0.ne' hL (fun k hk => ?_) (fun k hk => ?_) hg
        · rw [inner_sub_right, V.inner_map_map, hub j hj k hk, hVz, sub_zero]
        · by_cases hjb : j = b
          · rcases Nat.lt_or_ge k N with h4 | h4
            · rw [yv_lt i b c h4, ite_eq_left hjb, inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right,
                inner_sub_right, D.perp', hrz j k hk, ite_eq_left ⟨hjb, h4⟩, V.inner_map_map, hVz, sub_zero, zero_sub,
                map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
              have h5 : (s : ℂ) ^ k ≠ 0 := pow_ne_zero k hsc
              field_simp
              ring
            · have hjc : j ≠ c := fun e => hbc.2 (e ▸ hj)
              obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h4
              rcases Nat.lt_or_ge l N with h5 | h5
              · rw [yv_mid i b c h5, ite_eq_right hjc, add_zero, inner_smul_left, inner_sub_right, D.perp',
                  hrz j _ hk, ite_eq_right (by omega), sub_zero, mul_zero]
              · obtain rfl : l = N := by omega
                rw [show l + l = 2 * l by omega, yv_last, inner_sub_right, D.perp', hrz j _ (by omega),
                  ite_eq_right (by omega), sub_zero]
          · refine hyV j k hk _ (fun k' hk' => ?_) (fun h => absurd h hjb) (fun h => absurd (h ▸ hj) hbc.2)
            rw [inner_sub_right, D.perp', hrz j k' hk', ite_eq_right (fun h => hjb h.1), sub_zero]
      · rw [sub_sub_cancel_left, norm_neg, hz]
        calc ‖∑ k ∈ Finset.range N, ((s' : ℂ) * ((s : ℂ) ^ k)⁻¹ * inner ℂ ((W ^ k) (w i)) u) • r b k‖
            ≤ ∑ k ∈ Finset.range N, s' * ((s ^ k)⁻¹ * ‖(W ^ k) (w i)‖) * ‖u‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
              rw [norm_smul, D.norm_r b (by have := Finset.mem_range.1 hk; omega), mul_one, norm_mul, norm_mul,
                norm_inv,
                norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hs'0.le]
              have h1 := norm_inner_le_norm (𝕜 := ℂ) ((W ^ k) (w i)) u
              have h2 : 0 ≤ s' * (s ^ k)⁻¹ := by positivity
              nlinarith [mul_le_mul_of_nonneg_left h1 h2]
          _ = s' * A * ‖u‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ β * ‖u‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [hs', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              nlinarith
    · refine ⟨V u, fun j hj g hg => ?_, by rw [sub_self, norm_zero]; positivity⟩
      refine inner_block_se D hW i b c hs0.ne' hL (fun k hk => ?_) (fun k hk => ?_) hg
      · rw [V.inner_map_map, hub j hj k hk]
      · refine hyV j k hk _ (fun k' _ => D.perp' j k' u) (fun h hkN => ?_) (fun _ k' _ => D.perp' b k' u)
        have h1 : P c := by
          by_contra h2
          exact hbc ⟨h ▸ hj, h2⟩
        rw [V.inner_map_map, hub i (hP (h ▸ hj) h1) k hkN]
  · -- (G4)
    intro j
    refine ⟨r j (2 * N), D.norm_r j (by omega), ?_, D.iadj_r j _, fun k hk x hx => ?_⟩
    · have h1 := hmy j (2 * N) (by omega)
      rwa [yv_last] at h1
    · refine inner_block_se D hW i b c hs0.ne' hL (fun l _ => D.perp _ _ _) (fun l hl => ?_) hx
      refine hyV k l hl _ (fun k' hk' => ?_) (fun _ _ => D.perp _ _ _) (fun _ k' hk' => ?_)
      · rw [D.ortho k j k' (2 * N) hk' (by omega), ite_eq_right (fun h => hk h.1)]
      · rw [D.ortho b j k' (2 * N) (by omega) (by omega), ite_eq_right (fun h => by omega)]

end ISP.Base41
