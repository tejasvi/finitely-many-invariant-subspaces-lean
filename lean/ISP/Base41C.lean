import ISP.Base41B

/-!
# Many copies of a nilpotent operator

`Cop F m` is the orthogonal sum of `m + 1` copies of a complex inner product space `F`, indexed by `Fin (m + 1)`. For an
operator `A` on `F` with `A^d = 0`, the operators `X = A ⊕ … ⊕ A` (`xop`) and `(Y ξ)_j = a_j A ξ_j + τ ξ_{j-1}` (`yop`)
act on it. They are the operators in the proof of [Ops, Lemma 4.4].

* `yop_pow`: `Y^{m+1} = 0` if `∏ (1 - a_j z) ≡ 1` modulo `z^d`. The product `∏ (Y - a_j X)` vanishes, because its first
  `k` factors map `F^{m+1}` into the vectors whose first `k` components vanish; expanded in powers of `X` and `Y`
  (`hom`) it is `Y^{m+1}`, since `X^d = 0`.
* `evec_comp`: the component of `X^r Y^s (b, 0, …, 0)` with index `s` is `τ^s A^r b`, and those with larger index
  vanish.
-/

namespace ISP.Base41

open Polynomial

/-- The orthogonal sum of `m + 1` copies of `F`. It is `PiLp 2` with its norm and inner product. -/
def Cop (F : Type*) (m : ℕ) : Type _ := PiLp 2 fun _ : Fin (m + 1) => F

noncomputable instance (F : Type*) [NormedAddCommGroup F] (m : ℕ) : NormedAddCommGroup (Cop F m) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun _ : Fin (m + 1) => F))

noncomputable instance (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (m : ℕ) :
    InnerProductSpace ℂ (Cop F m) :=
  inferInstanceAs (InnerProductSpace ℂ (PiLp 2 fun _ : Fin (m + 1) => F))

instance (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (m : ℕ) :
    FiniteDimensional ℂ (Cop F m) :=
  inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun _ : Fin (m + 1) => F))

/-- The components of a vector. -/
instance (F : Type*) (m : ℕ) : CoeFun (Cop F m) fun _ => Fin (m + 1) → F := ⟨fun x => WithLp.ofLp x⟩

theorem Cop.ext {F : Type*} {m : ℕ} {x y : Cop F m} (h : ∀ j, x j = y j) : x = y :=
  WithLp.ofLp_injective 2 (funext h)

theorem Cop.norm_sq {F : Type*} [NormedAddCommGroup F] {m : ℕ} (x : Cop F m) : ‖x‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin (m + 1) => F) x

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : ℕ}

omit [InnerProductSpace ℂ F] in
theorem norm_le_of_forall {x z : Cop F m} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖z j‖ ≤ c * ‖x j‖) : ‖z‖ ≤ c * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Cop.norm_sq, Cop.norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2

/-- The component with index `j`, as a bounded operator. -/
noncomputable def prj (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : ℕ} (j : Fin (m + 1)) :
    Cop F m →L[ℂ] F := PiLp.proj 2 (fun _ : Fin (m + 1) => F) j

/-- The operator into the orthogonal sum with given components. -/
noncomputable def ofComp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Fin (m + 1) → V →L[ℂ] F) :
    V →L[ℂ] Cop F m :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin (m + 1) => F).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi f

/-- The operator `diag (G_0, …, G_m)`. -/
noncomputable def dg (G : Fin (m + 1) → F →L[ℂ] F) : Cop F m →L[ℂ] Cop F m := ofComp fun j => G j ∘L prj F j

theorem dg_apply (G : Fin (m + 1) → F →L[ℂ] F) (x : Cop F m) (j : Fin (m + 1)) : dg G x j = G j (x j) := rfl

theorem norm_dg_le {G : Fin (m + 1) → F →L[ℂ] F} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖G j‖ ≤ c) : ‖dg G‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun _ => norm_le_of_forall hc fun j =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _))

/-- The shift `(ξ_0, …, ξ_m) ↦ (0, ξ_0, …, ξ_{m-1})`. -/
noncomputable def sh (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (m : ℕ) : Cop F m →L[ℂ] Cop F m :=
  ofComp fun j => Fin.cases (0 : Cop F m →L[ℂ] F) (fun i : Fin m => prj F i.castSucc) j

theorem sh_zero (x : Cop F m) : sh F m x 0 = 0 := rfl

theorem sh_succ (x : Cop F m) (i : Fin m) : sh F m x i.succ = x i.castSucc := rfl

theorem norm_sh_le : ‖sh F m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Cop.norm_sq, Cop.norm_sq, Fin.sum_univ_succ, Fin.sum_univ_castSucc, sh_zero, norm_zero]
  simp only [sh_succ]
  nlinarith [sq_nonneg ‖x (Fin.last m)‖]

theorem norm_smul_sh_le {τ : ℝ} (hτ : 0 ≤ τ) : ‖(τ : ℂ) • sh F m‖ ≤ τ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  exact mul_le_of_le_one_right hτ norm_sh_le

/-- `X = A ⊕ … ⊕ A`. -/
noncomputable def xop (A : F →L[ℂ] F) (m : ℕ) : Cop F m →L[ℂ] Cop F m := dg fun _ => A

/-- `(Y ξ)_j = a_j A ξ_j + τ ξ_{j-1}`. -/
noncomputable def yop (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) (m : ℕ) : Cop F m →L[ℂ] Cop F m :=
  dg (fun j => a j • A) + (τ : ℂ) • sh F m

theorem xop_apply (A : F →L[ℂ] F) (x : Cop F m) (j : Fin (m + 1)) : xop A m x j = A (x j) := rfl

theorem yop_zero (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) (x : Cop F m) : yop A τ a m x 0 = a 0 • A (x 0) := by
  change a 0 • A (x 0) + (τ : ℂ) • sh F m x 0 = _
  rw [sh_zero, smul_zero, add_zero]

theorem yop_succ (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) (x : Cop F m) (i : Fin m) :
    yop A τ a m x i.succ = a (i + 1) • A (x i.succ) + (τ : ℂ) • x i.castSucc := rfl

theorem xop_pow_apply (A : F →L[ℂ] F) (k : ℕ) (x : Cop F m) (j : Fin (m + 1)) :
    (xop A m ^ k) x j = (A ^ k) (x j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ_apply, pow_succ_apply, xop_apply, ih]

theorem xop_pow_eq_zero {A : F →L[ℂ] F} {d : ℕ} (h : A ^ d = 0) : xop A m ^ d = 0 := by
  refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
  rw [xop_pow_apply, h]
  rfl

theorem commute_xy (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) : Commute (xop A m) (yop A τ a m) := by
  refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
  rw [clm_mul_apply, clm_mul_apply, xop_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [yop_zero, yop_zero, map_smul, xop_apply]
  · rw [yop_succ, yop_succ, map_add, map_smul, map_smul, xop_apply, xop_apply]

/-! ### `Y^{m+1} = 0` -/

/-- The homogeneous polynomial `∑_{i ≤ k} p_i x^i y^{k-i}` in two elements of an algebra. -/
noncomputable def hom {B : Type*} [Ring B] [Algebra ℂ B] (x y : B) (k : ℕ) (p : ℂ[X]) : B :=
  ∑ i ∈ Finset.range (k + 1), p.coeff i • (x ^ i * y ^ (k - i))

theorem hom_succ {B : Type*} [Ring B] [Algebra ℂ B] {x y : B} (h : Commute x y) {k : ℕ} {p : ℂ[X]}
    (hp : p.natDegree ≤ k) (a : ℂ) : hom x y (k + 1) ((1 - C a * X) * p) = (y - a • x) * hom x y k p := by
  have h1 : ∀ i, ((1 - C a * X) * p).coeff i = p.coeff i - a * (X * p).coeff i := fun i => by
    rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
  have h2 : ∑ i ∈ Finset.range (k + 1 + 1), p.coeff i • (x ^ i * y ^ (k + 1 - i)) = y * hom x y k p := by
    rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp), zero_smul, add_zero, hom,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : k + 1 - i = (k - i) + 1 := by
      have := Finset.mem_range.1 hi
      omega
    rw [mul_smul_comm, ← mul_assoc, ← (h.pow_left i).eq, mul_assoc, ← pow_succ', hi']
  have h3 : ∑ i ∈ Finset.range (k + 1 + 1), (X * p).coeff i • (x ^ i * y ^ (k + 1 - i)) = x * hom x y k p := by
    rw [Finset.sum_range_succ', coeff_X_mul_zero, zero_smul, add_zero, hom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_X_mul, mul_smul_comm, pow_succ', mul_assoc, Nat.add_sub_add_right]
  have h4 : (y - a • x) * hom x y k p = y * hom x y k p - a • (x * hom x y k p) := by
    rw [sub_mul, smul_mul_assoc]
  rw [h4, ← h2, ← h3, hom, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, sub_smul, mul_smul]

theorem natDegree_factors_le (a : ℕ → ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 - C (a j) * X)).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- The first `k` factors of `∏ (Y - a_j X)` map into the vectors whose first `k` components vanish. -/
theorem hom_apply_eq_zero (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) (k : ℕ) (x : Cop F m) (j : Fin (m + 1))
    (hj : (j : ℕ) < k) :
    hom (xop A m) (yop A τ a m) k (∏ j ∈ Finset.range k, (1 - C (a j) * X)) x j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm, hom_succ (commute_xy A τ a) (natDegree_factors_le a k), clm_mul_apply]
    generalize hom (xop A m) (yop A τ a m) k (∏ j ∈ Finset.range k, (1 - C (a j) * X)) x = z at ih ⊢
    change yop A τ a m z j - a k • A (z j) = 0
    revert hj
    refine Fin.cases (fun hj => ?_) (fun i hj => ?_) j
    · rw [yop_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact sub_self _
      · rw [ih 0 hk, map_zero, smul_zero, smul_zero, sub_self]
    · rw [Fin.val_succ] at hj
      rw [yop_succ, ih i.castSucc (by rw [Fin.val_castSucc]; omega), smul_zero, add_zero]
      rcases Nat.lt_or_ge (i + 1) k with hk | hk
      · rw [ih i.succ hk, map_zero, smul_zero, smul_zero, sub_self]
      · rw [show k = i + 1 by omega, sub_self]

theorem yop_pow {A : F →L[ℂ] F} {d : ℕ} (hA : A ^ d = 0) (τ : ℝ) {a : ℕ → ℂ}
    (ha : X ^ d ∣ ∏ j ∈ Finset.range (m + 1), (1 - C (a j) * X) - 1) : yop A τ a m ^ (m + 1) = 0 := by
  have h1 : hom (xop A m) (yop A τ a m) (m + 1) (∏ j ∈ Finset.range (m + 1), (1 - C (a j) * X)) = 0 :=
    ContinuousLinearMap.ext fun x => Cop.ext fun j => hom_apply_eq_zero A τ a (m + 1) x j j.2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h2 : (1 : F →L[ℂ] F) = 0 := by simpa using hA
    refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
    exact (congrArg (fun S : F →L[ℂ] F => S ((yop A τ a m ^ (m + 1)) x j)) h2)
  rw [hom, Finset.sum_eq_single 0] at h1
  · have h2 := X_pow_dvd_iff.1 ha 0 hd
    rw [coeff_sub, coeff_one_zero, sub_eq_zero] at h2
    rwa [h2, one_smul, pow_zero, one_mul, Nat.sub_zero] at h1
  · intro i _ hi
    rcases Nat.lt_or_ge i d with h | h
    · have h2 := X_pow_dvd_iff.1 ha i h
      rw [coeff_sub, coeff_one, ite_eq_right hi, sub_zero] at h2
      rw [h2, zero_smul]
    · rw [pow_eq_zero_of_ge (xop_pow_eq_zero hA) h, zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-! ### The basis -/

/-- The vector with the component `x` at the index `j` and the other components `0`. -/
noncomputable def emb (j : Fin (m + 1)) (x : F) : Cop F m := WithLp.toLp 2 (Pi.single j x)

omit [InnerProductSpace ℂ F] in
theorem emb_self (j : Fin (m + 1)) (x : F) : emb j x j = x :=
  Pi.single_eq_same (M := fun _ : Fin (m + 1) => F) j x

omit [InnerProductSpace ℂ F] in
theorem emb_ne {i j : Fin (m + 1)} (h : i ≠ j) (x : F) : emb j x i = 0 :=
  Pi.single_eq_of_ne (M := fun _ : Fin (m + 1) => F) h x

/-- `X^r Y^s (b, 0, …, 0)`. -/
noncomputable def evec (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) (m : ℕ) (b : F) (r s : ℕ) : Cop F m :=
  (xop A m ^ r) ((yop A τ a m ^ s) (emb 0 b))

theorem evec_eq (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) (b : F) (r s : ℕ) :
    evec A τ a m b r s = (yop A τ a m ^ s) ((xop A m ^ r) (emb 0 b)) :=
  DFunLike.congr_fun ((commute_xy A τ a).pow_pow r s).eq (emb 0 b)

/-- The component of `X^r Y^s (b, 0, …, 0)` with index `s` is `τ^s A^r b`, and those with larger index vanish. -/
theorem evec_comp (A : F →L[ℂ] F) (τ : ℝ) (a : ℕ → ℂ) (b : F) (r s : ℕ) (j : Fin (m + 1)) :
    (s < (j : ℕ) → evec A τ a m b r s j = 0) ∧
      ((j : ℕ) = s → evec A τ a m b r s j = ((τ : ℂ) ^ s) • (A ^ r) b) := by
  rw [evec_eq]
  induction s generalizing j with
  | zero =>
    rw [pow_zero]
    change (0 < (j : ℕ) → (xop A m ^ r) (emb 0 b) j = 0) ∧ ((j : ℕ) = 0 → (xop A m ^ r) (emb 0 b) j = _)
    rw [xop_pow_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hj : j ≠ 0 := fun e => by simp [e] at h
      rw [emb_ne hj, map_zero]
    · have hj : j = 0 := Fin.ext h
      rw [hj, emb_self, pow_zero, one_smul]
  | succ s ih =>
    rw [pow_succ_apply]
    refine Fin.cases ⟨fun h => ?_, fun h => ?_⟩ (fun i => ⟨fun h => ?_, fun h => ?_⟩) j
    · simp at h
    · simp at h
    · rw [Fin.val_succ] at h
      rw [yop_succ, (ih i.succ).1 (by rw [Fin.val_succ]; omega), (ih i.castSucc).1 (by rw [Fin.val_castSucc]; omega),
        map_zero, smul_zero, smul_zero, add_zero]
    · rw [Fin.val_succ] at h
      rw [yop_succ, (ih i.succ).1 (by rw [Fin.val_succ]; omega), (ih i.castSucc).2 (by rw [Fin.val_castSucc]; omega),
        map_zero, smul_zero, zero_add, smul_smul, ← pow_succ']

theorem finrank_cop [FiniteDimensional ℂ F] : Module.finrank ℂ (Cop F m) = (m + 1) * Module.finrank ℂ F := by
  have h : Module.finrank ℂ (Cop F m) = Module.finrank ℂ (Fin (m + 1) → F) :=
    (WithLp.linearEquiv 2 ℂ (Fin (m + 1) → F)).finrank_eq
  rw [h, Module.finrank_pi_fintype]
  simp

end ISP.Base41
