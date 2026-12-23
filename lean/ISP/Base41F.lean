import ISP.Base41E

/-!
# Lifting polynomials to many copies of a level

For a level `S`, `v` on `E` the operator `W` of `ISP/Base41E.lean` makes many copies of `E` into one level. This file
contains the tools for the joining lemma (`joining`, `ISP/Base41G.lean`), which says that polynomials in every operator
close to `W` act on the first and on the last copy like prescribed elements `U`, `U'` of `𝒲(E)`. The method is that of
the proof of [Ops, Proposition 4.5], for `Σ = {0}` and `ℋ' = 0`.

* `cj V T = V T V^*` for an isometry `V : F → F'` of finite-dimensional spaces: the operator `T ⊕ 0`.
* `dl U U' = diag (U, 0, …, 0, U')`.
* `exists_interp`: for given distinct numbers `u_h ≠ 0`, polynomials `L_h` without constant term with
  `L_h(u_g) = δ_{gh}`.
* `qpoly`: `Q_{h,l} = ∑_r α_{h,r} ς^{-r} z^{l + (d-1) r}`, where the `α_{h,r}` are the coefficients of `L_h`. Since
  `W^d = ς Y`, `Q_{h,l}(W) = ∑_r α_{h,r} W^{l-r} Y^r`. If `W` is replaced by `X` and `Y` by
  `Z = diag (Y_{00}, 0, …, 0, Y_{mm})`, this is the operator that is `S^l π_i` on the first or on the last copy and `0`
  elsewhere (`sum_xz`).
* `norm_qpoly_sub_le`: the estimate of `Q_{h,l}(W)` against this operator, linear in `‖W - X‖` and `‖Y - Z‖`.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial

/-! ### Conjugation by an isometry -/

section Conj

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']

/-- The adjoint of an isometry between finite-dimensional spaces. -/
noncomputable def iadj (V : F →ₗᵢ[ℂ] F') : F' →L[ℂ] F :=
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  haveI : CompleteSpace F' := FiniteDimensional.complete ℂ F'
  ContinuousLinearMap.adjoint V.toContinuousLinearMap

theorem inner_iadj (V : F →ₗᵢ[ℂ] F') (x : F) (y : F') : inner ℂ x (iadj V y) = inner ℂ (V x) y := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have : CompleteSpace F' := FiniteDimensional.complete ℂ F'
  exact ContinuousLinearMap.adjoint_inner_right V.toContinuousLinearMap x y

theorem iadj_apply (V : F →ₗᵢ[ℂ] F') (x : F) : iadj V (V x) = x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_iadj, V.inner_map_map]

theorem norm_iadj_le (V : F →ₗᵢ[ℂ] F') (y : F') : ‖iadj V y‖ ≤ ‖y‖ := by
  rcases eq_or_ne (iadj V y) 0 with h | h
  · rw [h, norm_zero]
    exact norm_nonneg _
  have h1 : ‖iadj V y‖ * ‖iadj V y‖ ≤ ‖iadj V y‖ * ‖y‖ := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (V (iadj V y)) y
    have h3 : ‖inner ℂ (iadj V y) (iadj V y)‖ = ‖iadj V y‖ * ‖iadj V y‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rwa [← inner_iadj, V.norm_map, h3] at h2
  exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 h)

/-- `V T V^*`. -/
noncomputable def cj (V : F →ₗᵢ[ℂ] F') (T : F →L[ℂ] F) : F' →L[ℂ] F' := V.toContinuousLinearMap ∘L T ∘L iadj V

theorem cj_apply (V : F →ₗᵢ[ℂ] F') (T : F →L[ℂ] F) (y : F') : cj V T y = V (T (iadj V y)) := rfl

theorem cj_apply_map (V : F →ₗᵢ[ℂ] F') (T : F →L[ℂ] F) (x : F) : cj V T (V x) = V (T x) := by
  rw [cj_apply, iadj_apply]

theorem cj_mul (V : F →ₗᵢ[ℂ] F') (T T' : F →L[ℂ] F) : cj V (T * T') = cj V T * cj V T' :=
  ContinuousLinearMap.ext fun y => by
    rw [clm_mul_apply, cj_apply V T', cj_apply_map]
    rfl

theorem cj_smul (V : F →ₗᵢ[ℂ] F') (c : ℂ) (T : F →L[ℂ] F) : cj V (c • T) = c • cj V T :=
  ContinuousLinearMap.ext fun _ => V.map_smul c _

theorem cj_add (V : F →ₗᵢ[ℂ] F') (T T' : F →L[ℂ] F) : cj V (T + T') = cj V T + cj V T' :=
  ContinuousLinearMap.ext fun _ => V.map_add _ _

theorem cj_sub (V : F →ₗᵢ[ℂ] F') (T T' : F →L[ℂ] F) : cj V (T - T') = cj V T - cj V T' :=
  ContinuousLinearMap.ext fun _ => V.map_sub _ _

theorem cj_zero (V : F →ₗᵢ[ℂ] F') : cj V 0 = 0 := ContinuousLinearMap.ext fun _ => V.map_zero

theorem cj_sum (V : F →ₗᵢ[ℂ] F') {ι : Type*} (t : Finset ι) (f : ι → F →L[ℂ] F) :
    cj V (∑ k ∈ t, f k) = ∑ k ∈ t, cj V (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact cj_zero V
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cj_add, ih]

theorem norm_cj_le (V : F →ₗᵢ[ℂ] F') (T : F →L[ℂ] F) : ‖cj V T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => by
    rw [cj_apply, V.norm_map]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_iadj_le V y) (norm_nonneg _))

theorem cj_pow (V : F →ₗᵢ[ℂ] F') (T : F →L[ℂ] F) (k : ℕ) : cj V T ^ (k + 1) = cj V (T ^ (k + 1)) := by
  induction k with
  | zero => rw [pow_one, pow_one]
  | succ k ih => rw [pow_succ, ih, ← cj_mul, ← pow_succ]

theorem aeval_cj (V : F →ₗᵢ[ℂ] F') (T : F →L[ℂ] F) {q : ℂ[X]} (hq : q.coeff 0 = 0) :
    aeval (cj V T) q = cj V (aeval T q) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, cj_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cj_smul]
  rcases k with _ | k
  · rw [hq, zero_smul, zero_smul]
  · rw [cj_pow]

end Conj

/-! ### Estimates in a normed ring -/

section Est

variable {A : Type*} [NormedRing A]

theorem norm_mul_pow_le {y : A} {K : ℝ} (hK : 0 ≤ K) (hy : ‖y‖ ≤ K) (z : A) (r : ℕ) : ‖z * y ^ r‖ ≤ ‖z‖ * K ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hy (norm_nonneg _) (by positivity))

theorem norm_pow_sub_pow_le' {y z : A} {K : ℝ} (hK : 1 ≤ K) (hy : ‖y‖ ≤ K) (hz : ‖z‖ ≤ K) (r : ℕ) :
    ‖y ^ r - z ^ r‖ ≤ r * K ^ r * ‖y - z‖ := by
  have hK0 : 0 ≤ K := by linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have e : y ^ (r + 1) - z ^ (r + 1) = y * (y ^ r - z ^ r) + (y - z) * z ^ r := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    have h1 : ‖y * (y ^ r - z ^ r)‖ ≤ K * (r * K ^ r * ‖y - z‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hy ih (norm_nonneg _) hK0)
    have h2 := norm_mul_pow_le hK0 hz (y - z) r
    have h3 : ‖y - z‖ * K ^ r ≤ K ^ (r + 1) * ‖y - z‖ := by
      rw [mul_comm, pow_succ]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact le_mul_of_one_le_right (by positivity) hK
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 (h2.trans h3)).trans (le_of_eq ?_))
    push_cast
    ring

/-- `‖w^k y^r - x^k z^r‖` for contractions `w`, `x` and `‖y‖, ‖z‖ ≤ K`. -/
theorem norm_pow_mul_pow_sub_le {w x y z : A} {K : ℝ} (hK : 1 ≤ K) (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ K)
    (hz : ‖z‖ ≤ K) (k r : ℕ) :
    ‖w ^ k * y ^ r - x ^ k * z ^ r‖ ≤ K ^ r * (k * ‖w - x‖ + r * ‖y - z‖) := by
  have hK0 : 0 ≤ K := by linarith
  have e : w ^ k * y ^ r - x ^ k * z ^ r = (w ^ k - x ^ k) * y ^ r + x ^ k * (y ^ r - z ^ r) := by noncomm_ring
  have h1 : ‖(w ^ k - x ^ k) * y ^ r‖ ≤ k * ‖w - x‖ * K ^ r :=
    (norm_mul_pow_le hK0 hy _ r).trans (mul_le_mul_of_nonneg_right (norm_pow_sub_pow_le hw hx k) (by positivity))
  have h2 := (norm_pow_mul_le hx k (y ^ r - z ^ r)).trans (norm_pow_sub_pow_le' hK hy hz r)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

end Est

/-! ### Interpolation -/

theorem exists_interp {K : Type} [Fintype K] [DecidableEq K] (u : K → ℂ) (hu : Function.Injective u)
    (hu0 : ∀ h, u h ≠ 0) : ∃ L : K → ℂ[X], ∀ h, (L h).natDegree ≤ Fintype.card K ∧ (L h).coeff 0 = 0 ∧
      ∀ g, (L h).eval (u g) = if g = h then 1 else 0 := by
  let P : K → ℂ[X] := fun h => X * ∏ g ∈ Finset.univ.erase h, (X - C (u g))
  have hP : ∀ h, (P h).eval (u h) ≠ 0 := fun h => by
    rw [eval_mul, eval_X, eval_prod]
    refine mul_ne_zero (hu0 h) (Finset.prod_ne_zero_iff.2 fun g hg => ?_)
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hg) (hu e).symm
  refine ⟨fun h => C ((P h).eval (u h))⁻¹ * P h, fun h => ⟨?_, ?_, fun g => ?_⟩⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 : (∏ g ∈ Finset.univ.erase h, (X - C (u g))).natDegree ≤ (Finset.univ.erase h).card := by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 1) fun g _ => natDegree_X_sub_C_le _).trans ?_
      simp
    rw [Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ] at h1
    have h2 : 0 < Fintype.card K := Fintype.card_pos_iff.2 ⟨h⟩
    have h3 : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  · have h1 : (P h).coeff 0 = 0 := by simp [P, mul_coeff_zero]
    rw [coeff_C_mul, h1, mul_zero]
  · rw [eval_mul, eval_C]
    split_ifs with hg
    · rw [hg, inv_mul_cancel₀ (hP h)]
    · have : (P h).eval (u g) = 0 := by
        rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩), mul_zero]
        rw [eval_sub, eval_X, eval_C, sub_self]
      rw [this, mul_zero]

theorem wt_sum_le {ι : Type*} (t : Finset ι) (f : ι → ℂ[X]) : wt (∑ k ∈ t, f k) ≤ ∑ k ∈ t, wt (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [wt]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wt_add_le _ _).trans (by linarith)

/-! ### The first and the last copy -/

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}

/-- `diag (U, 0, …, 0, U')`. -/
noncomputable def dl (m : ℕ) (U U' : E →L[ℂ] E) : Cop E m →L[ℂ] Cop E m :=
  dg fun j => if j = 0 then U else if j = Fin.last m then U' else 0

theorem norm_dl_le {U U' : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c) (hU : ‖U‖ ≤ c) (hU' : ‖U'‖ ≤ c) : ‖dl m U U'‖ ≤ c :=
  norm_dg_le hc fun j => by
    split_ifs
    · exact hU
    · exact hU'
    · rw [norm_zero]
      exact hc

theorem dl_add (U U' T T' : E →L[ℂ] E) : dl m (U + T) (U' + T') = dl m U U' + dl m T T' := by
  unfold dl
  rw [← dg_add]
  congr 1
  funext j
  split_ifs
  · rfl
  · rfl
  · rw [add_zero]

theorem dl_smul (c : ℂ) (U U' : E →L[ℂ] E) : dl m (c • U) (c • U') = c • dl m U U' := by
  unfold dl
  rw [← dg_smul]
  congr 1
  funext j
  split_ifs
  · rfl
  · rfl
  · rw [smul_zero]

theorem dl_zero : dl m (0 : E →L[ℂ] E) 0 = 0 := by
  have h := dl_smul (m := m) 0 (0 : E →L[ℂ] E) 0
  rwa [zero_smul, zero_smul] at h

theorem dl_sum {ι : Type*} (t : Finset ι) (f f' : ι → E →L[ℂ] E) :
    dl m (∑ k ∈ t, f k) (∑ k ∈ t, f' k) = ∑ k ∈ t, dl m (f k) (f' k) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact dl_zero
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, dl_add, ih]

section Lift

variable [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d)

theorem entry_pow (a : I → ℂ) (r : ℕ) : (∑ i, a i • (S * h.pr i)) ^ r = ∑ i, a i ^ r • (S ^ r * h.pr i) := by
  induction r with
  | zero => simp only [pow_zero, one_smul, one_mul, h.sum_pr]
  | succ r ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, ← pow_succ]
      congr 1
      rw [mul_assoc, ← mul_assoc (h.pr i), ← (h.pr_comm i).eq, mul_assoc, h.pr_mul, ite_eq_left rfl, ← mul_assoc,
        ← pow_succ]
    · intro k _ hk
      rw [smul_mul_smul_comm, mul_assoc, ← mul_assoc (h.pr i), ← (h.pr_comm i).eq, mul_assoc, h.pr_mul,
        ite_eq_right hk.symm, mul_zero, mul_zero, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

theorem sum_entry_pow (a : I → ℂ) {L : ℂ[X]} {B l : ℕ} (hL : L.natDegree ≤ B) (hl : B ≤ l) :
    ∑ r ∈ Finset.range (B + 1), L.coeff r • (S ^ (l - r) * (∑ i, a i • (S * h.pr i)) ^ r) =
      ∑ i, L.eval (a i) • (S ^ l * h.pr i) := by
  have h1 : ∀ r ∈ Finset.range (B + 1), L.coeff r • (S ^ (l - r) * (∑ i, a i • (S * h.pr i)) ^ r) =
      ∑ i, (L.coeff r * a i ^ r) • (S ^ l * h.pr i) := fun r hr => by
    have hr' := Finset.mem_range.1 hr
    rw [entry_pow, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_add, smul_smul, show l - r + r = l by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, eval_eq_sum_range' (Nat.lt_succ_of_le hL)]

/-- `Z = diag (Y_{00}, 0, …, 0, Y_{mm})`. -/
noncomputable def zg (a : I → ℕ → ℂ) (m : ℕ) : Cop E m →L[ℂ] Cop E m :=
  dl m (∑ i, a i 0 • (S * h.pr i)) (∑ i, a i m • (S * h.pr i))

/-- The polynomial expression in `X` and `Z` is the operator that acts on the first and on the last copy only. -/
theorem sum_xz (a : I → ℕ → ℂ) {L : ℂ[X]} {B l : ℕ} (hL : L.natDegree ≤ B) (hL0 : L.coeff 0 = 0) (hl : B ≤ l) :
    ∑ r ∈ Finset.range (B + 1), L.coeff r • (xop S m ^ (l - r) * zg h a m ^ r) =
      dl m (∑ i, L.eval (a i 0) • (S ^ l * h.pr i)) (∑ i, L.eval (a i m) • (S ^ l * h.pr i)) := by
  rw [← sum_entry_pow h (fun i => a i 0) hL hl, ← sum_entry_pow h (fun i => a i m) hL hl, dl_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dl_smul]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [hL0, zero_smul, zero_smul]
  congr 1
  unfold xop zg dl
  rw [dg_pow, dg_pow, dg_mul]
  congr 1
  funext j
  split_ifs
  · rfl
  · rfl
  · rw [zero_pow hr.ne', mul_zero]

/-- `Q_{h,l} = ∑_r α_r ς^{-r} z^{l + (d-1) r}`, where the `α_r` are the coefficients of `L`. -/
noncomputable def qpoly (L : ℂ[X]) (B d : ℕ) (ς : ℂ) (l : ℕ) : ℂ[X] :=
  ∑ r ∈ Finset.range (B + 1), (L.coeff r * (ς ^ r)⁻¹) • X ^ (l + (d - 1) * r)

theorem dvd_qpoly (L : ℂ[X]) {B l : ℕ} (d : ℕ) (ς : ℂ) (hl : B ≤ l) : X ^ B ∣ qpoly L B d ς l :=
  Finset.dvd_sum fun _ _ => (pow_dvd_pow X (by omega)).trans (Dvd.intro_left (C _) (smul_eq_C_mul _).symm)

theorem aeval_qpoly {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {W Y : F →L[ℂ] F} {d : ℕ} (hd : 0 < d) {ς : ℂ}
    (hς : ς ≠ 0) (hW : W ^ d = ς • Y) (L : ℂ[X]) {B l : ℕ} (hl : B ≤ l) :
    aeval W (qpoly L B d ς l) = ∑ r ∈ Finset.range (B + 1), L.coeff r • (W ^ (l - r) * Y ^ r) := by
  rw [qpoly, map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  have e : l + (d - 1) * r = (l - r) + d * r := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
    omega
  rw [map_smul, map_pow, aeval_X, e, pow_add, pow_mul, hW, _root_.smul_pow, mul_smul_comm, smul_smul, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero r hς), mul_one]

/-- The estimate for `Q(W)` against the operator on the first and the last copy. -/
theorem norm_qpoly_sub_le {a : I → ℕ → ℂ} {W Y : Cop E m →L[ℂ] Cop E m} (hd : 0 < d) {ς : ℂ} (hς : ς ≠ 0)
    (hW : W ^ d = ς • Y) {L : ℂ[X]} {B l : ℕ} (hL : L.natDegree ≤ B) (hL0 : L.coeff 0 = 0) (hl : B ≤ l) {K e : ℝ}
    (hK : 1 ≤ K) (hW1 : ‖W‖ ≤ 1) (hX1 : ‖xop S m‖ ≤ 1) (hYK : ‖Y‖ ≤ K) (hZK : ‖zg h a m‖ ≤ K)
    (hWX : ‖W - xop S m‖ ≤ e) (hYZ : ‖Y - zg h a m‖ ≤ e) :
    ‖aeval W (qpoly L B d ς l) -
        dl m (∑ i, L.eval (a i 0) • (S ^ l * h.pr i)) (∑ i, L.eval (a i m) • (S ^ l * h.pr i))‖ ≤
      (∑ r ∈ Finset.range (B + 1), ‖L.coeff r‖ * (K ^ B * (l + B))) * e := by
  have he : 0 ≤ e := (norm_nonneg _).trans hWX
  rw [aeval_qpoly hd hς hW L hl, ← sum_xz h a hL hL0 hl, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hr' : r ≤ B := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  rw [← smul_sub, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_pow_mul_pow_sub_le hK hW1 hX1 hYK hZK (l - r) r).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ hK hr') ?_ (by positivity) (by positivity)
  have h1 : ((l - r : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.sub_le l r
  have h2 : (r : ℝ) ≤ B := by exact_mod_cast hr'
  rw [add_mul]
  exact add_le_add (mul_le_mul h1 hWX (norm_nonneg _) (by positivity))
    (mul_le_mul h2 hYZ (norm_nonneg _) (by positivity))

end Lift

end ISP.Base41
