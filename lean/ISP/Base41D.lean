import ISP.Base41C

/-!
# Levels

A *level* (`IsLevel S v d`) is an operator `S` with `‖S‖ < 1` on a finite-dimensional complex inner product space `E`
and vectors `v_i` (`i ∈ I`) such that the vectors `S^l v_i`, `i ∈ I`, `0 ≤ l < d`, form a basis of `E`, and `S^d = 0`.
The basis is not orthogonal in general. The block `A_i` is the span of the `S^l v_i`, `l < d`.

* `IsLevel.pr`: the projection `π_i` onto `A_i` along the other blocks; `x ∈ A_i` is written `π_i x = x`.
* `IsLevel.exists_aeval`: `π_i x = q(S) v_i` for some polynomial `q`.
* `IsLevel.WW B`: the set `𝒲(E)` of the operators `U = ∑_i q_i(S) π_i` with `z^B ∣ q_i` and `‖U‖ ≤ 1`. The coefficients
  of such `U` are bounded (`IsLevel.exists_coeff_bound`).
* `IsLevel.of_span`: a criterion with a spanning set of the right cardinality.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `S` and the `v_i` form a level with blocks of dimension `d`. -/
structure IsLevel (S : E →L[ℂ] E) (v : I → E) (d : ℕ) : Prop where
  pos : 0 < d
  pow : S ^ d = 0
  li : LinearIndependent ℂ fun q : I × Fin d => (S ^ (q.2 : ℕ)) (v q.1)
  span : ⊤ ≤ Submodule.span ℂ (Set.range fun q : I × Fin d => (S ^ (q.2 : ℕ)) (v q.1))
  norm : ‖S‖ < 1

omit [DecidableEq I] in
theorem IsLevel.of_span {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (hd : 0 < d) (hS : S ^ d = 0) (hn : ‖S‖ < 1)
    (hc : Fintype.card I * d = Module.finrank ℂ E)
    (hs : ⊤ ≤ Submodule.span ℂ (Set.range fun q : I × Fin d => (S ^ (q.2 : ℕ)) (v q.1))) : IsLevel S v d :=
  ⟨hd, hS, linearIndependent_of_top_le_span_of_card_eq_finrank hs (by simpa using hc), hs, hn⟩

namespace IsLevel

variable {S : E →L[ℂ] E} {v : I → E} {d : ℕ}

/-- The basis `S^l v_i`. -/
noncomputable def basis (h : IsLevel S v d) : Module.Basis (I × Fin d) ℂ E := Module.Basis.mk h.li h.span

omit [Fintype I] [DecidableEq I] in
theorem basis_apply (h : IsLevel S v d) (q : I × Fin d) : h.basis q = (S ^ (q.2 : ℕ)) (v q.1) := by
  rw [basis, Module.Basis.mk_apply]

omit [DecidableEq I] in
theorem finrank (h : IsLevel S v d) : Module.finrank ℂ E = Fintype.card I * d := by
  rw [Module.finrank_eq_card_basis h.basis, Fintype.card_prod, Fintype.card_fin]

omit [Fintype I] [DecidableEq I] in
/-- Bounded operators that agree on the `S^l v_i` are equal. -/
theorem hom_ext (h : IsLevel S v d) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : E →L[ℂ] V}
    (hfg : ∀ i l, l < d → f ((S ^ l) (v i)) = g ((S ^ l) (v i))) : f = g := by
  have h1 : (f : E →ₗ[ℂ] V) = g := h.basis.ext fun q => by
    rw [basis_apply]
    exact hfg q.1 q.2 q.2.2
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h1 x

variable [FiniteDimensional ℂ E]

/-- The projection onto the block `i` along the other blocks. -/
noncomputable def pr (h : IsLevel S v d) (i : I) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (h.basis.constr ℂ fun q => if q.1 = i then (S ^ (q.2 : ℕ)) (v q.1) else 0)

variable (h : IsLevel S v d)
include h

theorem pr_pow (i j : I) (l : ℕ) : h.pr i ((S ^ l) (v j)) = if j = i then (S ^ l) (v j) else 0 := by
  by_cases hl : l < d
  · have h1 := h.basis.constr_basis ℂ (fun q : I × Fin d => if q.1 = i then (S ^ (q.2 : ℕ)) (v q.1) else 0) (j, ⟨l, hl⟩)
    rw [basis_apply] at h1
    exact h1
  · rw [pow_apply_eq_zero h.pow (not_lt.1 hl), map_zero, ite_self]

theorem pr_v (i j : I) : h.pr i (v j) = if j = i then v j else 0 := h.pr_pow i j 0

theorem pr_comm (i : I) : Commute S (h.pr i) := by
  refine h.hom_ext fun j l _ => ?_
  rw [clm_mul_apply, clm_mul_apply, ← pow_succ_apply, pr_pow, pr_pow, pow_succ_apply]
  split_ifs
  · rfl
  · exact map_zero S

theorem pr_mul (i j : I) : h.pr i * h.pr j = if i = j then h.pr i else 0 := by
  refine h.hom_ext fun k l _ => ?_
  rw [clm_mul_apply, pr_pow]
  by_cases h1 : k = j
  · rw [ite_eq_left h1]
    by_cases h2 : i = j
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, pr_pow, ite_eq_right (fun e : k = i => h2 (e.symm.trans h1))]
      rfl
  · rw [ite_eq_right h1, map_zero]
    by_cases h2 : i = j
    · rw [ite_eq_left h2, pr_pow, ite_eq_right (fun e : k = i => h1 (e.trans h2))]
    · rw [ite_eq_right h2]
      rfl

theorem pr_idem (i : I) (x : E) : h.pr i (h.pr i x) = h.pr i x := by
  have h1 := DFunLike.congr_fun (h.pr_mul i i) x
  rwa [ite_eq_left rfl] at h1

theorem pr_ne {i j : I} (hij : i ≠ j) (x : E) : h.pr i (h.pr j x) = 0 := by
  have h1 := DFunLike.congr_fun (h.pr_mul i j) x
  rwa [ite_eq_right hij] at h1

theorem sum_pr : ∑ i, h.pr i = 1 := by
  refine h.hom_ext fun j l _ => ?_
  rw [sum_apply, Finset.sum_eq_single j]
  · rw [pr_pow, ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [pr_pow, ite_eq_right hi.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem sum_pr_apply (x : E) : ∑ i, h.pr i x = x := by
  rw [← sum_apply, h.sum_pr]
  rfl

/-- The elements of the block `i` are the `q(S) v_i`. -/
theorem exists_aeval (i : I) (x : E) : ∃ q : ℂ[X], aeval S q (v i) = h.pr i x := by
  have h1 : ∀ x : E, x ∈ Submodule.span ℂ (Set.range fun q : I × Fin d => (S ^ (q.2 : ℕ)) (v q.1)) →
      ∃ q : ℂ[X], aeval S q (v i) = h.pr i x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      by_cases hq : q.1 = i
      · refine ⟨X ^ (q.2 : ℕ), ?_⟩
        rw [aeval_X_pow_apply]
        dsimp only
        rw [pr_pow, ite_eq_left hq, hq]
      · refine ⟨0, ?_⟩
        dsimp only
        rw [pr_pow, ite_eq_right hq, map_zero]
        rfl
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, add_apply, hp, hq, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨p, hp⟩ := hx
      exact ⟨c • p, by rw [map_smul, smul_apply, hp, map_smul]⟩
  exact h1 x (h.span Submodule.mem_top)

/-- The set `𝒲(E)`. -/
def WW (B : ℕ) : Set (E →L[ℂ] E) :=
  {U | ‖U‖ ≤ 1 ∧ ∃ q : I → ℂ[X], (∀ i, X ^ B ∣ q i) ∧ U = ∑ i, aeval S (q i) * h.pr i}

theorem zero_mem_WW (B : ℕ) : (0 : E →L[ℂ] E) ∈ h.WW B :=
  ⟨by simp, 0, fun _ => dvd_zero _, by simp⟩

theorem aeval_mem_WW {B : ℕ} {q : ℂ[X]} (hq : X ^ B ∣ q) (hn : ‖aeval S q‖ ≤ 1) : aeval S q ∈ h.WW B :=
  ⟨hn, fun _ => q, fun _ => hq, by rw [← Finset.mul_sum, h.sum_pr, mul_one]⟩

/-- The coefficients of the elements of `𝒲(E)` are bounded. -/
theorem exists_coeff_bound (B : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ U ∈ h.WW B, ∃ t : I → ℕ → ℂ, (∀ i l, ‖t i l‖ ≤ c) ∧
    (∀ i l, l < B → t i l = 0) ∧ U = ∑ i, ∑ l ∈ Finset.range d, t i l • (S ^ l * h.pr i) := by
  let φ : I × Fin d → E →L[ℂ] ℂ := fun q => LinearMap.toContinuousLinearMap (h.basis.coord q)
  have hc : ∀ q : I × Fin d, ‖φ q‖ * ‖v q.1‖ ≤ ∑ q : I × Fin d, ‖φ q‖ * ‖v q.1‖ := fun q =>
    Finset.single_le_sum (f := fun q : I × Fin d => ‖φ q‖ * ‖v q.1‖) (fun _ _ => by positivity) (Finset.mem_univ q)
  have hc0 : 0 ≤ ∑ q : I × Fin d, ‖φ q‖ * ‖v q.1‖ := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨_, hc0, ?_⟩
  rintro U ⟨hU, q, hq, hUq⟩
  have h1 : ∀ i, U (v i) = ∑ l ∈ Finset.range d, (q i).coeff l • (S ^ l) (v i) := fun i => by
    rw [hUq, sum_apply, Finset.sum_eq_single i]
    · rw [clm_mul_apply, pr_v, ite_eq_left rfl, aeval_eq_sum_of_pow h.pow, sum_apply]
      rfl
    · intro j _ hj
      rw [clm_mul_apply, pr_v, ite_eq_right hj.symm, map_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : ∀ (i : I) (l : Fin d), φ (i, l) (U (v i)) = (q i).coeff l := fun i l => by
    rw [h1, map_sum, Finset.sum_eq_single (l : ℕ)]
    · rw [map_smul]
      have h3 : φ (i, l) ((S ^ (l : ℕ)) (v i)) = 1 := by
        have h4 := h.basis_apply (i, l)
        change h.basis.coord (i, l) ((S ^ (l : ℕ)) (v i)) = 1
        rw [← h4]
        simp
      rw [h3, smul_eq_mul, mul_one]
    · intro k hk hkl
      have hk' := Finset.mem_range.1 hk
      have h3 : φ (i, l) ((S ^ k) (v i)) = 0 := by
        have h4 := h.basis_apply (i, ⟨k, hk'⟩)
        change h.basis.coord (i, l) ((S ^ k) (v i)) = 0
        dsimp only at h4
        rw [← h4]
        have hne : (i, (⟨k, hk'⟩ : Fin d)) ≠ (i, l) := fun e => hkl (Fin.ext_iff.1 (Prod.ext_iff.1 e).2)
        simp [hne]
      rw [map_smul, h3, smul_zero]
    · intro hl
      exact absurd (Finset.mem_range.2 l.2) hl
  refine ⟨fun i l => if l < d then (q i).coeff l else 0, fun i l => ?_, fun i l hl => ?_, ?_⟩
  · dsimp only
    split_ifs with hl
    · rw [← h2 i ⟨l, hl⟩]
      refine ((φ (i, ⟨l, hl⟩)).le_opNorm _).trans (le_trans ?_ (hc (i, ⟨l, hl⟩)))
      refine mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans ?_) (norm_nonneg _)
      exact mul_le_of_le_one_left (norm_nonneg _) hU
    · rw [norm_zero]
      exact hc0
  · dsimp only
    split_ifs
    · exact X_pow_dvd_iff.1 (hq i) l hl
    · rfl
  · rw [hUq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_eq_sum_of_pow h.pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    dsimp only
    rw [ite_eq_left (Finset.mem_range.1 hl), smul_mul_assoc]

end IsLevel

end ISP.Base41
