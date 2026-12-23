import FinInv.Base0A
import ISP.Base41I

/-!
# Continuing the blocks of a level by nilpotents close to diagonal operators

* `norm_cj_add_dgo_le`: for an isometry `V` and an orthonormal family `r` orthogonal to its range, the norm of
  `V A V^* + dgo r ν` is at most the maximum of `‖A‖` and the `|ν_k|`.
* `exists_full`: an orthonormal family orthogonal to the range of `V` can be enlarged such that every vector is
  `V V^* x + ∑_k ⟨r_k, x⟩ r_k`; the new entries of `ν` are `0`.
* `append_step`: let `S₁`, `w₁` be a level with blocks of dimension `N` on `E₁`, let `V₀` be a cyclic nilpotent operator
  on `Z` with `dim Z = n`, `f` an orthonormal family in `Z` and `|ν_k| ≤ 1/8`, such that the distance of `V₀` from
  `dgo f ν`, multiplied by the number of blocks, is less than `θ` and less than `1 - max(‖S₁‖, 1/8)`. Let `E₂` be the
  orthogonal sum of `E₁` and of copies `Z_j` of `Z`, one for each block. There is a level on `E₂` with operator within
  `θ` of `S₁ ⊕ dgo r ν'`, where `r` consists of the copies of the `f_i`, and `ν'_{j,i} = ν_i`. The block `j` contains
  the block `j` of `E₁` and the copies of the `f_i` in `Z_j`, and it is orthogonal to those in the other `Z_i`. In the
  proof the last vector of its chain in `E₁` is mapped to `ε` times a cyclic vector of `Z_j`. It corresponds to the
  normal step (N) in Section 4 of T. S. Tomar, "Operators with finitely many invariant subspaces".
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial ISP.Base41

/-! ### Linear independence -/

/-- If `W^n = 0` and `W^{n-1} b ≠ 0`, the vectors `W^k b`, `k < n`, are linearly independent. -/
theorem linearIndependent_pow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {W : F →L[ℂ] F} {n : ℕ}
    (hW : W ^ n = 0) {b : F} (hb : (W ^ (n - 1)) b ≠ 0) : LinearIndependent ℂ fun k : Fin n => (W ^ (k : ℕ)) b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ k (hk : k < n), g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1 := congrArg (W ^ (n - 1 - k)) hg
      rw [map_sum, map_zero, Finset.sum_eq_single ⟨k, hk⟩] at h1
      · rw [map_smul, ← pow_add_apply, show n - 1 - k + ((⟨k, hk⟩ : Fin n) : ℕ) = n - 1 by simp; omega] at h1
        exact (smul_eq_zero.1 h1).resolve_right hb
      · intro r _ hr
        have hr' : (r : ℕ) ≠ k := fun h => hr (Fin.ext h)
        rcases lt_or_gt_of_ne hr' with h | h
        · rw [ih r h r.2, zero_smul, map_zero]
        · rw [map_smul, ← pow_add_apply, pow_apply_eq_zero hW (by omega), smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  exact fun r => key r r.2

/-! ### An operator on the range of an isometry plus a diagonal operator -/

section Sum

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {κ : Type*} [Fintype κ]

theorem inner_V_r {V : F →ₗᵢ[ℂ] E} {r : κ → E} (hV : ∀ k, iadj V (r k) = 0) (k : κ) (x : F) :
    inner ℂ (r k) (V x) = 0 := by
  rw [← inner_conj_symm, ← inner_iadj, hV k, inner_zero_right, map_zero]

theorem iadj_sub (V : F →ₗᵢ[ℂ] E) (x : E) : iadj V (x - V (iadj V x)) = 0 := by
  rw [map_sub, iadj_apply, sub_self]

theorem norm_sq_iadj (V : F →ₗᵢ[ℂ] E) (x : E) : ‖x‖ ^ 2 = ‖iadj V x‖ ^ 2 + ‖x - V (iadj V x)‖ ^ 2 := by
  have h1 : inner ℂ (V (iadj V x)) (x - V (iadj V x)) = 0 := by rw [← inner_iadj, iadj_sub, inner_zero_right]
  have h2 : ‖V (iadj V x) + (x - V (iadj V x))‖ ^ 2 = ‖V (iadj V x)‖ ^ 2 + ‖x - V (iadj V x)‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), h1]
    simp
  rwa [add_sub_cancel, V.norm_map] at h2

/-- The norm of `V A V^* + dgo r ν` is at most a common bound of `‖A‖` and the `|ν_k|`. -/
theorem norm_cj_add_dgo_le {V : F →ₗᵢ[ℂ] E} {r : κ → E} (hr : Orthonormal ℂ r) (hV : ∀ k, iadj V (r k) = 0)
    {A : F →L[ℂ] F} {ν : κ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (hν : ∀ k, ‖ν k‖ ≤ c) :
    ‖cj V A + dgo r ν‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h1 : inner ℂ (cj V A x) (dgo r ν x) = 0 := by
    rw [dgo_apply, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right, cj_apply, ← inner_iadj, hV k, inner_zero_right, mul_zero]
  have h2 : dgo r ν x = dgo r ν (x - V (iadj V x)) := by
    rw [map_sub, dgo_eq_zero r ν fun k => inner_V_r hV k _, sub_zero]
  have h3 : ‖cj V A x‖ ≤ c * ‖iadj V x‖ := by
    rw [cj_apply, V.norm_map]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h4 : ‖dgo r ν x‖ ≤ c * ‖x - V (iadj V x)‖ := by
    rw [h2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_dgo_le hr hc hν) (norm_nonneg _))
  change ‖cj V A x + dgo r ν x‖ ^ 2 ≤ _
  rw [norm_add_sq (𝕜 := ℂ), h1, mul_pow, norm_sq_iadj V x, mul_add, ← mul_pow, ← mul_pow]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  simp only [map_zero, mul_zero, add_zero]
  exact add_le_add h5 h6

/-- Every vector is the sum of its component in the range of `V` and its components along the `r_k`. -/
def Full (V : F →ₗᵢ[ℂ] E) (r : κ → E) : Prop := ∀ x : E, x = V (iadj V x) + ∑ k, inner ℂ (r k) x • r k

/-- The orthonormal family can be enlarged, with new entries `0`, such that `Full` holds. -/
theorem exists_full {F E κ : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype κ] {V : F →ₗᵢ[ℂ] E} {r : κ → E}
    (hr : Orthonormal ℂ r) (hV : ∀ k, iadj V (r k) = 0) (ν : κ → ℂ) : ∃ (m : ℕ) (r' : κ ⊕ Fin m → E),
      Orthonormal ℂ r' ∧ (∀ k, iadj V (r' k) = 0) ∧ (∀ k, r' (Sum.inl k) = r k) ∧ Full V r' ∧
        dgo r' (Sum.elim ν fun _ => 0) = dgo r ν := by
  classical
  let A : Submodule ℂ E := LinearMap.range V.toLinearMap ⊔ Submodule.span ℂ (Set.range r)
  let b := stdOrthonormalBasis ℂ Aᗮ
  let r' : κ ⊕ Fin (Module.finrank ℂ Aᗮ) → E := Sum.elim r fun i => (b i : E)
  have hA1 : ∀ x, V x ∈ A := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have hA2 : ∀ k, r k ∈ A := fun k => Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)
  have hb : ∀ i, ∀ y ∈ A, inner ℂ y (b i : E) = 0 := fun i y hy =>
    Submodule.inner_right_of_mem_orthogonal hy (b i).2
  have hb' : ∀ i, ∀ y ∈ A, inner ℂ (b i : E) y = 0 := fun i y hy => by
    rw [← inner_conj_symm, hb i y hy, map_zero]
  have hr' : Orthonormal ℂ r' := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · rw [show inner ℂ (r' (Sum.inl i)) (r' (Sum.inl j)) = inner ℂ (r i) (r j) from rfl, orthonormal_iff_ite.1 hr i j]
      simp
    · rw [show inner ℂ (r' (Sum.inl i)) (r' (Sum.inr j)) = inner ℂ (r i) (b j : E) from rfl, hb j _ (hA2 i)]
      simp
    · rw [show inner ℂ (r' (Sum.inr i)) (r' (Sum.inl j)) = inner ℂ (b i : E) (r j) from rfl, hb' i _ (hA2 j)]
      simp
    · have h1 : inner ℂ (b i : E) (b j : E) = inner ℂ (b i) (b j) := rfl
      rw [show inner ℂ (r' (Sum.inr i)) (r' (Sum.inr j)) = inner ℂ (b i : E) (b j : E) from rfl, h1,
        orthonormal_iff_ite.1 b.orthonormal i j]
      simp
  have hV' : ∀ k, iadj V (r' k) = 0 := by
    rintro (k | i)
    · exact hV k
    · refine ext_inner_left ℂ fun y => ?_
      rw [inner_iadj, inner_zero_right]
      exact hb i _ (hA1 y)
  refine ⟨_, r', hr', hV', fun _ => rfl, fun x => ?_, ?_⟩
  · -- the rest is orthogonal to everything
    set u := x - (V (iadj V x) + ∑ k, inner ℂ (r' k) x • r' k) with hu
    have h1 : ∀ k, inner ℂ (r' k) u = 0 := fun k => by
      rw [hu, inner_sub_right, inner_add_right, inner_V_r hV', zero_add, hr'.inner_right_fintype, sub_self]
    have h2 : ∀ y, inner ℂ (V y) u = 0 := fun y => by
      rw [hu, inner_sub_right, inner_add_right, V.inner_map_map, inner_iadj, inner_sum]
      have h3 : ∀ k, inner ℂ (V y) (inner ℂ (r' k) x • r' k) = 0 := fun k => by
        rw [inner_smul_right, ← inner_iadj, hV' k, inner_zero_right, mul_zero]
      simp only [h3, Finset.sum_const_zero, add_zero, sub_self]
    have h3 : u ∈ Aᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      obtain ⟨_, ⟨y₁, rfl⟩, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
      rw [inner_add_left]
      have h4 : inner ℂ y₂ u = 0 := by
        have h5 : Submodule.span ℂ (Set.range r) ≤ (ℂ ∙ u)ᗮ := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h1 (Sum.inl k))
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h5 hy₂)
      rw [h4, add_zero]
      exact h2 y₁
    have h4 : (⟨u, h3⟩ : Aᗮ) = 0 := by
      rw [← b.sum_repr ⟨u, h3⟩]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h5 : b.repr ⟨u, h3⟩ i = 0 := by
        rw [b.repr_apply_apply]
        exact h1 (Sum.inr i)
      rw [h5, zero_smul]
    exact sub_eq_zero.1 (congrArg Subtype.val h4)
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [dgo_apply, dgo_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, zero_smul, Finset.sum_const_zero, add_zero]
    rfl

end Sum

/-! ### The step -/

section Append

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E₁ E₂ Z : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]

/-- `E₂` is the orthogonal sum of `V E₁` and of the copies `c_j Z`. -/
structure Copies (V : E₁ →ₗᵢ[ℂ] E₂) (c : I → Z →ₗᵢ[ℂ] E₂) : Prop where
  ne : ∀ i j, i ≠ j → ∀ x y, inner ℂ (c i x) (c j y) = 0
  perp : ∀ x j y, inner ℂ (V x) (c j y) = 0
  span : ∀ e, ∃ x, ∃ y : I → Z, e = V x + ∑ j, c j (y j)
  finrank : Module.finrank ℂ E₂ = Module.finrank ℂ E₁ + Fintype.card I * Module.finrank ℂ Z

/-- The orthogonal sum of `E₁` and one copy of `Z` for each `j ∈ I` exists. -/
theorem exists_copies (E₁ Z : Type) [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z] :
    ∃ (E₂ : Type) (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℂ E₂) (_ : FiniteDimensional ℂ E₂)
      (V : E₁ →ₗᵢ[ℂ] E₂) (c : I → Z →ₗᵢ[ℂ] E₂), Copies V c := by
  obtain ⟨E₂, i1, i2, i3, V, r, D⟩ := exists_ext (I := I) E₁ (Module.finrank ℂ Z)
  let b := stdOrthonormalBasis ℂ Z
  have hr : ∀ j, Orthonormal ℂ fun k : Fin (Module.finrank ℂ Z) => r j k := fun j => by
    rw [orthonormal_iff_ite]
    intro k k'
    rw [D.ortho j j k k' k.2 k'.2]
    simp [Fin.ext_iff]
  let c₀ : I → Z →ₗ[ℂ] E₂ := fun j => b.toBasis.constr ℂ fun k => r j k
  have hc₀ : ∀ j x, c₀ j x = ∑ k, b.repr x k • r j k := fun j x => by
    rw [Module.Basis.constr_apply_fintype]
    rfl
  let c : I → Z →ₗᵢ[ℂ] E₂ := fun j => ⟨c₀ j, fun x => by
    have h1 := norm_sum_sq (hr j) fun k => b.repr x k
    have h2 : ‖x‖ ^ 2 = ∑ k, ‖b.repr x k‖ ^ 2 := by rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    rw [← hc₀, ← h2] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1⟩
  have hc : ∀ j x, c j x = ∑ k, b.repr x k • r j k := hc₀
  refine ⟨E₂, i1, i2, i3, V, c, ⟨fun i j hij x y => ?_, fun x j y => ?_, fun e => ?_, D.finrank⟩⟩
  · rw [hc, hc, sum_inner]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [inner_smul_left, inner_smul_right, D.ortho i j k k' k.2 k'.2, ite_eq_right fun h => hij h.1, mul_zero, mul_zero]
  · rw [hc, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right, D.perp, mul_zero]
  · obtain ⟨x, a, h⟩ := D.span e
    refine ⟨x, fun j => ∑ k : Fin (Module.finrank ℂ Z), a j k • b k, h.trans ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun k => a j k • r j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 1
    have h1 : c j (b k) = r j k := by
      change c₀ j (b k) = _
      have h2 := b.toBasis.constr_basis ℂ (fun k => r j k) k
      rwa [OrthonormalBasis.coe_toBasis] at h2
    exact h1.symm

variable {V : E₁ →ₗᵢ[ℂ] E₂} {c : I → Z →ₗᵢ[ℂ] E₂} (D : Copies V c)
include D

theorem Copies.iadj_c (j : I) (y : Z) : iadj V (c j y) = 0 := by
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_iadj, D.perp, inner_zero_right]

theorem Copies.iadj_V (j : I) (x : E₁) : iadj (c j) (V x) = 0 := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_iadj, ← inner_conj_symm, D.perp, map_zero, inner_zero_right]

theorem Copies.iadj_ne {i j : I} (h : i ≠ j) (y : Z) : iadj (c i) (c j y) = 0 := by
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_iadj, D.ne i j h, inner_zero_right]

/-- The operator `A` on `E₁` and `B` on every copy. -/
noncomputable def pcop (V : E₁ →ₗᵢ[ℂ] E₂) (c : I → Z →ₗᵢ[ℂ] E₂) (A : E₁ →L[ℂ] E₁) (B : Z →L[ℂ] Z) : E₂ →L[ℂ] E₂ :=
  cj V A + ∑ j, cj (c j) B

theorem Copies.pcop_V (A : E₁ →L[ℂ] E₁) (B : Z →L[ℂ] Z) (x : E₁) : pcop V c A B (V x) = V (A x) := by
  change cj V A (V x) + (∑ j, cj (c j) B) (V x) = _
  rw [cj_apply_map, sum_apply, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [cj_apply, D.iadj_V, map_zero, map_zero]

theorem Copies.pcop_c (A : E₁ →L[ℂ] E₁) (B : Z →L[ℂ] Z) (j : I) (y : Z) : pcop V c A B (c j y) = c j (B y) := by
  change cj V A (c j y) + (∑ j, cj (c j) B) (c j y) = _
  rw [cj_apply, D.iadj_c, map_zero, map_zero, zero_add, sum_apply, Finset.sum_eq_single j]
  · exact cj_apply_map _ _ _
  · intro i _ hi
    rw [cj_apply, D.iadj_ne hi, map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem Copies.orthonormal {κ : Type} [Fintype κ] {f : κ → Z} (hf : Orthonormal ℂ f) :
    Orthonormal ℂ fun q : I × κ => c q.1 (f q.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨j, l⟩
  by_cases h : i = j
  · rw [h]
    change inner ℂ (c j (f k)) (c j (f l)) = _
    rw [(c j).inner_map_map, orthonormal_iff_ite.1 hf k l]
    simp
  · change inner ℂ (c i (f k)) (c j (f l)) = _
    rw [D.ne i j h, ite_eq_right fun e => h (Prod.ext_iff.1 e).1]

theorem Copies.sum_cj_dgo {κ : Type} [Fintype κ] (f : κ → Z) (ν : κ → ℂ) :
    ∑ j, cj (c j) (dgo f ν) = dgo (fun q : I × κ => c q.1 (f q.2)) fun q => ν q.2 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [sum_apply, dgo_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cj_apply, dgo_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_iadj]

variable {S₁ : E₁ →L[ℂ] E₁} {w₁ : I → E₁} {N : ℕ} (hS : IsLevel S₁ w₁ N) {V₀ : Z →L[ℂ] Z} {n : ℕ}
  (hn : Module.finrank ℂ Z = n) (hV₀ : V₀ ^ n = 0) {v : Z} (hv : (V₀ ^ (n - 1)) v ≠ 0)
include hS hn hV₀ hv

theorem Copies.exists_coeff (y : Z) : ∃ g : Fin n → ℂ, ∑ k, g k • (V₀ ^ (k : ℕ)) v = y := by
  have h1 := linearIndependent_pow hV₀ hv
  have h0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      refine hv ?_
      rw [h, pow_zero] at hV₀
      rw [← one_mul (V₀ ^ (n - 1)), hV₀, zero_mul]
      rfl
    · exact h
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  have h2 := h1.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hn])
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h2 ▸ Submodule.mem_top)

/-- The chains in `E₁` and in the copies span `E₂`. -/
theorem Copies.chain_span : ⊤ ≤ Submodule.span ℂ (Set.range (Sum.elim
    (fun q : I × Fin N => V ((S₁ ^ (q.2 : ℕ)) (w₁ q.1))) fun q : I × Fin n => c q.1 ((V₀ ^ (q.2 : ℕ)) v))) := by
  set U := Submodule.span ℂ (Set.range (Sum.elim
    (fun q : I × Fin N => V ((S₁ ^ (q.2 : ℕ)) (w₁ q.1))) fun q : I × Fin n => c q.1 ((V₀ ^ (q.2 : ℕ)) v))) with hU
  have h1 : ∀ x, V x ∈ U := fun x => by
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hS.span (Submodule.mem_top (x := x)))
    rw [map_sum]
    refine U.sum_mem fun q _ => ?_
    rw [map_smul]
    exact U.smul_mem _ (Submodule.subset_span ⟨Sum.inl q, rfl⟩)
  have h2 : ∀ j y, c j y ∈ U := fun j y => by
    obtain ⟨g, rfl⟩ := D.exists_coeff hS hn hV₀ hv y
    rw [map_sum]
    refine U.sum_mem fun k _ => ?_
    rw [map_smul]
    exact U.smul_mem _ (Submodule.subset_span ⟨Sum.inr (j, k), rfl⟩)
  intro e _
  obtain ⟨x, y, rfl⟩ := D.span e
  exact U.add_mem (h1 x) (U.sum_mem fun j _ => h2 j _)

/-- The basis of `E₂` made of the chains. -/
noncomputable def Copies.cbasis : Module.Basis ((I × Fin N) ⊕ (I × Fin n)) ℂ E₂ :=
  basisOfTopLeSpanOfCardEqFinrank _ (D.chain_span hS hn hV₀ hv) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, D.finrank,
      hS.finrank, hn])

/-- The operator that maps the last vector of the chain of the block `j` in `E₁` to the cyclic vector of the copy
`j`. -/
noncomputable def Copies.lk : E₂ →L[ℂ] E₂ :=
  LinearMap.toContinuousLinearMap ((D.cbasis hS hn hV₀ hv).constr ℂ (Sum.elim
    (fun q => if (q.2 : ℕ) + 1 = N then c q.1 v else 0) fun _ => 0))

theorem Copies.lk_V (j : I) {k : ℕ} (hk : k < N) : D.lk hS hn hV₀ hv (V ((S₁ ^ k) (w₁ j))) =
    if k + 1 = N then c j v else 0 := by
  have h1 := (D.cbasis hS hn hV₀ hv).constr_basis ℂ (Sum.elim
    (fun q : I × Fin N => if (q.2 : ℕ) + 1 = N then c q.1 v else 0) fun _ : I × Fin n => 0) (Sum.inl (j, ⟨k, hk⟩))
  rw [Copies.cbasis, coe_basisOfTopLeSpanOfCardEqFinrank] at h1
  exact h1

theorem Copies.lk_c (j : I) {k : ℕ} (hk : k < n) : D.lk hS hn hV₀ hv (c j ((V₀ ^ k) v)) = 0 := by
  have h1 := (D.cbasis hS hn hV₀ hv).constr_basis ℂ (Sum.elim
    (fun q : I × Fin N => if (q.2 : ℕ) + 1 = N then c q.1 v else 0) fun _ : I × Fin n => 0) (Sum.inr (j, ⟨k, hk⟩))
  rw [Copies.cbasis, coe_basisOfTopLeSpanOfCardEqFinrank] at h1
  exact h1

/-- `S₂ = S₁ ⊕ V₀ ⊕ … ⊕ V₀ + ε lk`. -/
noncomputable def Copies.sa (ε : ℝ) : E₂ →L[ℂ] E₂ := pcop V c S₁ V₀ + (ε : ℂ) • D.lk hS hn hV₀ hv

theorem Copies.sa_pow_V (ε : ℝ) (j : I) {k : ℕ} (hk : k < N) :
    (D.sa hS hn hV₀ hv ε ^ k) (V (w₁ j)) = V ((S₁ ^ k) (w₁ j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ_apply, ih (by omega)]
    change pcop V c S₁ V₀ _ + (ε : ℂ) • D.lk hS hn hV₀ hv _ = _
    rw [D.pcop_V, D.lk_V hS hn hV₀ hv j (by omega), ite_eq_right (by omega), smul_zero, add_zero, pow_succ_apply]

theorem Copies.sa_pow_c (ε : ℝ) (j : I) (k : ℕ) :
    (D.sa hS hn hV₀ hv ε ^ (N + k)) (V (w₁ j)) = (ε : ℂ) • c j ((V₀ ^ k) v) := by
  have hN := hS.pos
  induction k with
  | zero =>
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 : (D.sa hS hn hV₀ hv ε ^ (N' + 1)) (V (w₁ j)) = (ε : ℂ) • c j v := by
      rw [pow_succ_apply, D.sa_pow_V hS hn hV₀ hv ε j (by omega)]
      change pcop V c S₁ V₀ _ + (ε : ℂ) • D.lk hS hn hV₀ hv _ = _
      rw [D.pcop_V, D.lk_V hS hn hV₀ hv j (by omega), ite_eq_left hN'.symm, ← pow_succ_apply,
        pow_apply_eq_zero hS.pow (by omega), map_zero, zero_add]
    rw [← hN'] at h1
    exact h1
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ_apply, ih, map_smul]
    congr 1
    change pcop V c S₁ V₀ _ + (ε : ℂ) • D.lk hS hn hV₀ hv _ = _
    rw [D.pcop_c, ← pow_succ_apply]
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [D.lk_c hS hn hV₀ hv j hk, smul_zero, add_zero]
    · rw [pow_apply_eq_zero hV₀ hk, map_zero, map_zero, smul_zero, add_zero]

theorem Copies.isLevel_sa {ε : ℝ} (hε : ε ≠ 0) (hnorm : ‖D.sa hS hn hV₀ hv ε‖ < 1) :
    IsLevel (D.sa hS hn hV₀ hv ε) (fun j => V (w₁ j)) (N + n) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  have hc : ∀ j k, c j ((V₀ ^ k) v) = (ε : ℂ)⁻¹ • (D.sa hS hn hV₀ hv ε ^ (N + k)) (V (w₁ j)) := fun j k => by
    rw [D.sa_pow_c hS hn hV₀ hv, inv_smul_smul₀ hεc]
  have htop : ∀ j, (D.sa hS hn hV₀ hv ε ^ (N + n)) (V (w₁ j)) = 0 := fun j => by
    rw [D.sa_pow_c hS hn hV₀ hv, hV₀, zero_apply, map_zero, smul_zero]
  refine IsLevel.of_span (by have := hS.pos; omega) ?_ hnorm (by rw [D.finrank, hS.finrank, hn]; ring) ?_
  · have h2 : ((D.sa hS hn hV₀ hv ε ^ (N + n) : E₂ →L[ℂ] E₂) : E₂ →ₗ[ℂ] E₂) = 0 := by
      refine (D.cbasis hS hn hV₀ hv).ext fun q => ?_
      rw [Copies.cbasis, coe_basisOfTopLeSpanOfCardEqFinrank]
      rcases q with ⟨j, k⟩ | ⟨j, k⟩
      · change (D.sa hS hn hV₀ hv ε ^ (N + n)) (V ((S₁ ^ (k : ℕ)) (w₁ j))) = 0
        rw [← D.sa_pow_V hS hn hV₀ hv ε j k.2, ← pow_add_apply, add_comm, pow_add_apply, htop, map_zero]
      · change (D.sa hS hn hV₀ hv ε ^ (N + n)) (c j ((V₀ ^ (k : ℕ)) v)) = 0
        rw [hc, map_smul, ← pow_add_apply, add_comm, pow_add_apply, htop, map_zero, smul_zero]
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h2 x
  · refine (D.chain_span hS hn hV₀ hv).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨q, rfl⟩
    rcases q with ⟨j, k⟩ | ⟨j, k⟩
    · change V ((S₁ ^ (k : ℕ)) (w₁ j)) ∈ _
      rw [← D.sa_pow_V hS hn hV₀ hv ε j k.2]
      exact Submodule.subset_span ⟨(j, ⟨k, by have := k.2; omega⟩), rfl⟩
    · change c j ((V₀ ^ (k : ℕ)) v) ∈ _
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, ⟨N + k, by have := k.2; omega⟩), rfl⟩)

/-- To check orthogonality to a block of `E₂` it suffices to check the block of `E₁` and the copy. -/
theorem Copies.inner_block_sa {ε : ℝ} (hL : IsLevel (D.sa hS hn hV₀ hv ε) (fun j => V (w₁ j)) (N + n)) {j : I} {u : E₂}
    (h1 : ∀ k < N, inner ℂ (V ((S₁ ^ k) (w₁ j))) u = 0) (h2 : ∀ y, inner ℂ (c j y) u = 0) {x : E₂}
    (hx : hL.pr j x = x) : inner ℂ x u = 0 := by
  refine hL.inner_block (fun l _ => ?_) hx
  rcases Nat.lt_or_ge l N with h3 | h3
  · rw [D.sa_pow_V hS hn hV₀ hv ε j h3]
    exact h1 l h3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [D.sa_pow_c hS hn hV₀ hv, inner_smul_left, h2, mul_zero]

end Append

/-- **The step that adds the diagonal part.** -/
theorem append_step {I : Type} [Fintype I] [DecidableEq I] {E₁ Z κ : Type} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Fintype κ] {S₁ : E₁ →L[ℂ] E₁} {w₁ : I → E₁} {N : ℕ} (hS : IsLevel S₁ w₁ N)
    {V₀ : Z →L[ℂ] Z} {n : ℕ} (hn : Module.finrank ℂ Z = n) (hV₀ : V₀ ^ n = 0) (hv : ∃ v, (V₀ ^ (n - 1)) v ≠ 0)
    {f : κ → Z} (hf : Orthonormal ℂ f) {ν : κ → ℂ} (hν : ∀ k, ‖ν k‖ ≤ 1 / 8) {θ : ℝ}
    (hd : Fintype.card I * ‖V₀ - dgo f ν‖ < θ) (hd' : Fintype.card I * ‖V₀ - dgo f ν‖ < 1 - max ‖S₁‖ (1 / 8)) :
    ∃ (E₂ : Type) (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℂ E₂) (_ : FiniteDimensional ℂ E₂)
      (V : E₁ →ₗᵢ[ℂ] E₂) (r : I × κ → E₂) (S₂ : E₂ →L[ℂ] E₂) (w₂ : I → E₂) (hL : IsLevel S₂ w₂ (N + n)),
      Orthonormal ℂ r ∧ (∀ q, iadj V (r q) = 0) ∧ ‖S₂ - (cj V S₁ + dgo r fun q => ν q.2)‖ < θ ∧
      (∀ j x, hS.pr j x = x → hL.pr j (V x) = V x) ∧
      (∀ j u, (∀ g, hS.pr j g = g → inner ℂ g u = 0) → ∀ g, hL.pr j g = g → inner ℂ g (V u) = 0) ∧
      ∀ j k, hL.pr j (r (j, k)) = r (j, k) ∧ ∀ i ≠ j, ∀ g, hL.pr i g = g → inner ℂ g (r (j, k)) = 0 := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨E₂, i1, i2, i3, V, c, D⟩ := exists_copies (I := I) E₁ Z
  let r : I × κ → E₂ := fun q => c q.1 (f q.2)
  have hr : Orthonormal ℂ r := D.orthonormal hf
  have hrV : ∀ q, iadj V (r q) = 0 := fun q => D.iadj_c q.1 _
  set a := Fintype.card I * ‖V₀ - dgo f ν‖ with ha
  -- the size of the links
  set G := D.lk hS hn hV₀ hv with hG
  set η := min (θ - a) (1 - max ‖S₁‖ (1 / 8) - a) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  set ε : ℝ := η / 2 / (‖G‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεG : ‖(ε : ℂ) • G‖ < η := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg G]
  set S₂ := D.sa hS hn hV₀ hv ε with hS₂
  set A₀ := cj V S₁ + dgo r fun q => ν q.2 with hA₀
  have hdist : ‖S₂ - A₀‖ < a + η := by
    have e : S₂ - A₀ = ∑ j, cj (c j) (V₀ - dgo f ν) + (ε : ℂ) • G := by
      have h1 : dgo r (fun q => ν q.2) = ∑ j, cj (c j) (dgo f ν) := (D.sum_cj_dgo f ν).symm
      simp only [cj_sub]
      rw [hS₂, hA₀, h1, Copies.sa, pcop, Finset.sum_sub_distrib]
      abel
    have h2 : ‖∑ j, cj (c j) (V₀ - dgo f ν)‖ ≤ a := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => norm_cj_le (c j) _).trans ?_)
      rw [nsmul_eq_mul, Finset.card_univ]
    rw [e]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hA₀n : ‖A₀‖ ≤ max ‖S₁‖ (1 / 8) :=
    norm_cj_add_dgo_le hr hrV (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _) fun q =>
      (hν q.2).trans (le_max_right _ _)
  have hnorm : ‖S₂‖ < 1 := by
    have h1 : ‖S₂‖ ≤ ‖S₂ - A₀‖ + ‖A₀‖ := by simpa using norm_add_le (S₂ - A₀) A₀
    have h2 := min_le_right (θ - a) (1 - max ‖S₁‖ (1 / 8) - a)
    linarith
  have hL := D.isLevel_sa hS hn hV₀ hv hε0.ne' hnorm
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hc : ∀ j y, hL.pr j (c j y) = c j y := fun j y => by
    obtain ⟨g, rfl⟩ := D.exists_coeff hS hn hV₀ hv y
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have h1 := hL.pr_pow j j (N + k)
    rw [ite_eq_left rfl, D.sa_pow_c hS hn hV₀ hv, map_smul] at h1
    exact smul_right_injective _ hεc h1
  refine ⟨E₂, i1, i2, i3, V, r, S₂, fun j => V (w₁ j), hL, hr, hrV, ?_, ?_, ?_, fun j k => ⟨hc j _, ?_⟩⟩
  · have h2 := min_le_left (θ - a) (1 - max ‖S₁‖ (1 / 8) - a)
    linarith
  · intro j x hx
    obtain ⟨q, hq⟩ := hS.exists_aeval j x
    rw [← hx, ← hq, aeval_eq_sum_of_pow hS.pow, sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [smul_apply, map_smul, map_smul]
    congr 1
    have h1 := hL.pr_pow j j k
    rwa [ite_eq_left rfl, D.sa_pow_V hS hn hV₀ hv ε j (Finset.mem_range.1 hk)] at h1
  · intro j u hu g hg
    refine D.inner_block_sa hS hn hV₀ hv hL (fun k _ => ?_) (fun y => ?_) hg
    · rw [V.inner_map_map]
      exact hu _ (by rw [hS.pr_pow, ite_eq_left rfl])
    · rw [← inner_conj_symm, D.perp, map_zero]
  · intro i hi g hg
    exact D.inner_block_sa hS hn hV₀ hv hL (fun k _ => D.perp _ _ _) (fun y => D.ne i j hi _ _) hg

end FinInv.Base0
