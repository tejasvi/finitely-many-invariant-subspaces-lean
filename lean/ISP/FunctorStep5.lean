import ISP.FunctorStep4

/-!
# Theorem 9.8 (`thm:functor`), Step 5: the quotients `𝒴_m / 𝒳_m`

For `P : Pre H M`, `Q : P.Seq`, with `𝒳_m = XM m` (the closure of `T^r H_m` in `𝓡`, `funX`) and `𝒴_m = YM m`
(`𝓡 ∩ H_m`, `funY`), `jR h = P_𝓡 (h, 0, 0)` (so `X (jR h) = B h`) and `iotaR s = P_𝓡 (0, s, 0)` (so
`X (iotaR s) = ι(s)`):
* `YM_le`: `𝒴_m ⊆ 𝒳_m + ι(V_m)` (from Step 4 and `eq:Gen`), and `XM_le_YM`, `iotaR_mem_YM` for the converse;
* `map_N_le_XM`: `ι(N_m) ⊆ 𝒳_m` (`‖ι(w_j) - B h_{kj}‖_𝓡 ≤ 2^{-k}`);
* `norm_iotaR_sub_jR`, `iotaR_w_mem` (the estimate above).

The remaining facts of Step 5 are in `ISP/FunctorStep5b.lean`: `mem_N_of_mem_XM` (for `s ∈ V_m`, `ι(s) ∈ 𝒳_m`
implies `s ∈ N_m`, via the functionals `(f_l, b_l, 0) ∈ 𝓡`, `vl_mem_R`), `S_jR`, `S_iotaR`, `S_mem_XM`,
`XM_le_comap_S` (`S` acts on these spaces as `T` does, `T ι(s) = ι(z s) + B u(s)`), and `iotaR_injective`.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace
open Filter Topology

namespace Pre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]

variable (P : Pre H M) in
/-- `h ↦ (h, 0, 0)`. -/
noncomputable def incH : H →L[ℂ] Seq.E (P := P) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ P.E0 (L2 (Seq.Idx P))).symm.toContinuousLinearMap ∘L
    (((WithLp.prodContinuousLinearEquiv 2 ℂ H (Vsp P.p P.n)).symm.toContinuousLinearMap ∘L
      ((ContinuousLinearMap.id ℂ H).prod 0)).prod 0)

variable (P : Pre H M) in
/-- `s ↦ (0, s, 0)`. -/
noncomputable def incV : Vsp P.p P.n →L[ℂ] Seq.E (P := P) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ P.E0 (L2 (Seq.Idx P))).symm.toContinuousLinearMap ∘L
    (((WithLp.prodContinuousLinearEquiv 2 ℂ H (Vsp P.p P.n)).symm.toContinuousLinearMap ∘L
      ((0 : Vsp P.p P.n →L[ℂ] H).prod (ContinuousLinearMap.id ℂ _))).prod 0)

theorem incH_apply {P : Pre H M} (h : H) :
    P.incH h = WithLp.toLp 2 (WithLp.toLp 2 (h, (0 : Vsp P.p P.n)), (0 : L2 (Seq.Idx P))) := rfl

theorem incV_apply {P : Pre H M} (s : Vsp P.p P.n) :
    P.incV s = WithLp.toLp 2 (WithLp.toLp 2 ((0 : H), s), (0 : L2 (Seq.Idx P))) := rfl

/-- `[B, ι] ξ = 0` implies `ξ = 0`. -/
theorem brk_eq_zero (P : Pre H M) {ξ : P.E0} (hξ : P.brk ξ = 0) : ξ = 0 := by
  rw [brk_apply] at hξ
  have hs : iota P.T P.x ξ.snd ∈ LinearMap.range ((P.T ^ (P.n + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔ P.Hm ⊥ := by
    have e : iota P.T P.x ξ.snd = (P.T ^ (P.n + 1)) (-ξ.fst) := by
      rw [map_neg, ← add_eq_zero_iff_neg_eq.mp hξ]; rfl
    rw [e]
    exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
  have hV := gen P.base P.hx hs
  have hs0 : ξ.snd = 0 := by
    ext ⟨i, a⟩
    exact hV i a (fun h => P.c_ne i (le_bot_iff.mp h))
  have hT := GenPos.injective_T P.base
  have hinjk : ∀ k : ℕ, Function.Injective (P.T ^ k : H →L[ℂ] H) := by
    intro k
    induction k with
    | zero => intro x y hxy; simpa using hxy
    | succ k ih => rw [pow_succ']; exact fun x y hxy => ih (hT hxy)
  have hinj := hinjk (P.n + 1)
  have hf0 : ξ.fst = 0 := by
    rw [hs0, map_zero, add_zero] at hξ
    exact hinj (by rw [show P.B ξ.fst = (P.T ^ (P.n + 1)) ξ.fst from rfl] at hξ; rw [hξ, map_zero])
  have : ξ = WithLp.toLp 2 (ξ.fst, ξ.snd) := rfl
  rw [this, hs0, hf0]
  rfl

namespace Seq

variable {P : Pre H M} (Q : P.Seq)

/-- `jR h = P_𝓡 (h, 0, 0)`, the element of `𝓡` with `X (jR h) = B h`. -/
noncomputable def jR : H →L[ℂ] ↥Q.R := Q.R.orthogonalProjectionOnto ∘L P.incH

/-- `iotaR s = P_𝓡 (0, s, 0)`, the element `ι(s)` of `𝓡`. -/
noncomputable def iotaR : Vsp P.p P.n →L[ℂ] ↥Q.R := Q.R.orthogonalProjectionOnto ∘L P.incV

theorem X_jR (h : H) : Q.X (Q.jR h) = P.B h := (Q.B_eq_X h).symm

theorem X_iotaR (s : Vsp P.p P.n) : Q.X (Q.iotaR s) = iota P.T P.x s := by
  change Q.theta (Q.R.orthogonalProjectionOnto (P.incV s) : E (P := P)) = _
  rw [theta_proj, theta_apply, brk_apply, incV_apply]
  simp [B]

/-- `𝒳_m`: the closure of `T^r H_m` in `𝓡`. -/
noncomputable def XM (m : M) : Submodule ℂ ↥Q.R :=
  (((P.Hm m).map ((P.T ^ (P.n + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H)).comap
    (Q.X : ↥Q.R →ₗ[ℂ] H)).topologicalClosure

/-- `𝒴_m = 𝓡 ∩ H_m`. -/
noncomputable def YM (m : M) : Submodule ℂ ↥Q.R := (P.Hm m).comap (Q.X : ↥Q.R →ₗ[ℂ] H)

theorem isClosed_XM (m : M) : IsClosed ((Q.XM m : Submodule ℂ ↥Q.R) : Set ↥Q.R) :=
  Submodule.isClosed_topologicalClosure _

theorem jR_mem_XM {m : M} {h : H} (hh : h ∈ P.Hm m) : Q.jR h ∈ Q.XM m := by
  refine Submodule.le_topologicalClosure _ ?_
  show Q.X (Q.jR h) ∈ (P.Hm m).map ((P.T ^ (P.n + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H)
  rw [X_jR]
  exact ⟨h, hh, rfl⟩

theorem XM_le_YM (m : M) : Q.XM m ≤ Q.YM m := by
  refine Submodule.topologicalClosure_minimal _ ?_ ?_
  · rintro y ⟨h, hh, hy⟩
    show Q.X y ∈ P.Hm m
    have hy' : (P.T ^ (P.n + 1)) h = Q.X y := hy
    rw [← hy']
    exact pow_mem_of_inv (GenPos.mem_lat P.base m).2 _ hh
  · exact (GenPos.mem_lat P.base m).1.preimage Q.X.continuous

theorem iotaR_mem_YM {m : M} {s : Vsp P.p P.n} (hs : s ∈ Vm P.c m) : Q.iotaR s ∈ Q.YM m := by
  show Q.X (Q.iotaR s) ∈ P.Hm m
  rw [X_iotaR]
  exact iota_mem P.base P.hx.mem hs

theorem proj_FS (N : ℕ) (γ : L2 (Idx P)) : Q.R.orthogonalProjectionOnto (Q.FS N γ) = 0 := by
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, orthogonal_R]
  exact Q.theta_FS N γ

/-- `𝒴_m ⊆ 𝒳_m + ι(V_m)`. -/
theorem YM_le (m : M) : Q.YM m ≤ Q.XM m ⊔ (Vm P.c m).map (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) := by
  intro y hy
  have hXy : Q.theta (y : E (P := P)) ∈ P.Hm m := hy
  have hcl : IsClosed ((Q.XM m ⊔ (Vm P.c m).map (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) :
      Submodule ℂ ↥Q.R) : Set ↥Q.R) :=
    Submodule.isClosed_sup_finiteDimensional _ _ (Q.isClosed_XM m)
  rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, ξ', hξ', hN⟩ := Q.density m (y : E (P := P)) hXy hε
  -- `ξ' = (h', s')` with `s' ∈ V_m` and `h' ∈ H_m`
  rw [brk_apply] at hξ'
  have hs' : ξ'.snd ∈ Vm P.c m := by
    refine gen P.base P.hx ?_
    have e : iota P.T P.x ξ'.snd = (P.B ξ'.fst + iota P.T P.x ξ'.snd) + (P.T ^ (P.n + 1)) (-ξ'.fst) := by
      rw [map_neg]; simp only [B]; abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hξ') (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
  have hι : iota P.T P.x ξ'.snd ∈ P.Hm m := iota_mem P.base P.hx.mem hs'
  have hh' : ξ'.fst ∈ P.Hm m := by
    have hB : (P.T ^ (P.n + 1)) ξ'.fst ∈ P.Hm m := by
      have e : (P.T ^ (P.n + 1)) ξ'.fst = (P.B ξ'.fst + iota P.T P.x ξ'.snd) - iota P.T P.x ξ'.snd := by
        simp only [B]; abel
      rw [e]
      exact (P.Hm m).sub_mem hξ' hι
    have := (GenPos.comap_pow_eq P.base m (P.n + 1)).le hB
    exact this
  refine ⟨Q.jR ξ'.fst + Q.iotaR ξ'.snd, ?_, ?_⟩
  · exact Submodule.add_mem_sup (Q.jR_mem_XM hh') ⟨ξ'.snd, hs', rfl⟩
  · rw [dist_eq_norm]
    have hsplit : WithLp.toLp 2 (ξ', (0 : L2 (Idx P))) = P.incH ξ'.fst + P.incV ξ'.snd := by
      rw [incH_apply, incV_apply, ← WithLp.toLp_add, Prod.mk_add_mk, ← WithLp.toLp_add, Prod.mk_add_mk,
        add_zero, zero_add, add_zero]
      rfl
    have happrox : Q.jR ξ'.fst + Q.iotaR ξ'.snd =
        Q.R.orthogonalProjectionOnto (WithLp.toLp 2 (ξ', (0 : L2 (Idx P))) + Q.FS N (y : E (P := P)).snd) := by
      rw [map_add, proj_FS, add_zero, hsplit, map_add]
      rfl
    have hdiff : y - Q.R.orthogonalProjectionOnto (WithLp.toLp 2 (ξ', (0 : L2 (Idx P))) +
        Q.FS N (y : E (P := P)).snd) = Q.R.orthogonalProjectionOnto ((y : E (P := P)) -
        (WithLp.toLp 2 (ξ', (0 : L2 (Idx P))) + Q.FS N (y : E (P := P)).snd)) := by
      rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [happrox, hdiff]
    exact lt_of_le_of_lt (Submodule.norm_orthogonalProjectionOnto_apply_le _ _) hN

/-- `‖(0, x)‖ = ‖x‖`. -/
theorem norm_toLp_zero_left {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (b : B) :
    ‖WithLp.toLp 2 ((0 : A), b)‖ = ‖b‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq (norm_nonneg b)]

theorem norm_inj {I : Type} [Fintype I] [DecidableEq I] (i : I) (x : ell2) : ‖inj i x‖ = ‖x‖ := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : I => ell2) (inj i x)
  rw [Finset.sum_eq_single i (fun i' _ hi' => by rw [inj_apply_ne hi', norm_zero]; norm_num)
    (fun h => absurd (Finset.mem_univ i) h), inj_apply_self] at h
  have h1 := norm_nonneg (inj i x)
  have h2 := norm_nonneg x
  nlinarith [sq_nonneg (‖inj i x‖ - ‖x‖), sq_nonneg (‖inj i x‖ + ‖x‖)]

theorem theta2_inj (ja : Idx P) (v : ell2) : Q.theta2 (inj ja v) = synth (Q.cf ja) (Q.summable_cf ja) v := by
  classical
  rw [theta2_apply, Finset.sum_eq_single ja]
  · rw [inj_apply_self]
  · intro ja' _ hne
    rw [inj_apply_ne hne, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `‖ι(w_j) - B h_{kj}‖_𝓡 ≤ 2^{-k}`. -/
theorem norm_iotaR_sub_jR (j : P.J) (k : ℕ) : ‖Q.iotaR (P.w j) - Q.jR (Q.h k j)‖ ≤ (1 / 2 : ℝ) ^ k := by
  set c : ℂ := (1 / 2 : ℂ) ^ k with hc
  set v : E (P := P) := WithLp.toLp 2 ((0 : P.E0), inj ((j, 0) : Idx P) (lp.single 2 k c)) with hv
  have hθv : Q.theta v = iota P.T P.x (P.w j) - P.B (Q.h k j) := by
    rw [theta_apply, hv]
    change P.brk 0 + Q.theta2 (inj ((j, 0) : Idx P) (lp.single 2 k c)) = _
    rw [map_zero, zero_add, theta2_inj, synth_single, cf, smul_smul, hc]
    rw [show ((1 / 2 : ℂ) ^ k * 2 ^ k) = 1 by rw [← mul_pow]; norm_num, one_smul]
    simp only [Fin.val_zero, pow_zero, one_apply_eq_self]
    rfl
  have heq : Q.iotaR (P.w j) - Q.jR (Q.h k j) = Q.R.orthogonalProjectionOnto v := by
    apply Q.X_injective
    rw [map_sub, X_iotaR, X_jR, X_apply, theta_proj, hθv]
  rw [heq]
  refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans (le_of_eq ?_)
  rw [hv, norm_toLp_zero_left, norm_inj, lp.norm_single (by norm_num), hc, norm_pow]
  simp

theorem iotaR_w_mem (j : P.J) : Q.iotaR (P.w j) ∈ Q.XM (P.mrel j) := by
  have hlim : Tendsto (fun k => Q.jR (Q.h k j)) atTop (𝓝 (Q.iotaR (P.w j))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [norm_sub_rev]
    exact Q.norm_iotaR_sub_jR j k
  exact (Q.isClosed_XM _).mem_of_tendsto hlim (Eventually.of_forall fun k => Q.jR_mem_XM (Q.h_mem k j))

/-- `ι(N_m) ⊆ 𝒳_m`. -/
theorem map_N_le_XM (m : M) : (P.N m).map (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) ≤ Q.XM m := by
  refine (Submodule.map_mono (P.w_span m)).trans ?_
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  have hj' : P.mrel j = m := hj
  rw [← hj']
  exact Q.iotaR_w_mem j

end Seq
end Pre

end Functor
end ISP
