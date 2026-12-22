import ISP.FunctorStep3c

/-!
# Theorem 9.8 (`thm:functor`), Step 4: density

For `P : Pre H M`, `Q : P.Seq`:
* `trunc P N γ` is the truncation `γ^N` (indices `k < N`) of `γ ∈ L2 (J × {0, …, n})`, and `γ^N → γ`;
* `FS N γ = Σ_{k<N} Σ_{j,a} γ_{j,a,k} Γ_{jak} = (Σ_{k<N,j,a} γ_{j,a,k} 2^k g_{jak}, γ^N)` with
  `Γ_{jak} = (2^k g_{jak}, 1_{jak})`; `Θ (FS N γ) = 0` (`theta_FS`, the paper's `eq:gammavec`);
* `norm_theta2_tail`: `‖Θ₂ (γ - γ^N)‖ ≤ 2 |J × {0,…,n}| ‖γ‖ 2^{-N} t_N^{-1/2}` (from (R2));
* **`density`** (Step 4): if `Θ e ∈ H_m`, then for every `ε > 0` there are `N` and `ξ' ∈ H ⊕ V` with
  `[B, ι] ξ' ∈ H_m` and `‖e - ((ξ', 0) + FS N e.2)‖ < ε`; here `ξ' = ξ_N - Q_m ξ_N` with
  `ξ_N = ξ - Σ_{k<N} γ_{j,a,k} 2^k g_{jak}`, and `Q_m ξ_N → 0` by (R1), the bound `‖G_{m,t} ξ‖ ≤ t^{1/2} ‖Λ_m ξ‖` and the
  strong limit `G_{m,t} → Q_m`.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace
open Filter Topology

theorem norm_prod_le_add {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (x : WithLp 2 (A × B)) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  have ha := norm_nonneg x.fst
  have hb := norm_nonneg x.snd
  calc Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) ≤ Real.sqrt ((‖x.fst‖ + ‖x.snd‖) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = ‖x.fst‖ + ‖x.snd‖ := Real.sqrt_sq (by positivity)

section SynthNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_synth_le_tsum (c : ℕ → H) (hc : Summable fun k => ‖c k‖) (v : ell2) :
    ‖synth c hc v‖ ≤ ∑' k, ‖v k‖ * ‖c k‖ := by
  have hs : Summable fun k => ‖v k‖ * ‖c k‖ := Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => mul_le_mul_of_nonneg_right (ell2_norm_apply_le v k) (norm_nonneg _)) (hc.mul_left ‖v‖)
  rw [synth_apply]
  have hs' : Summable fun k => ‖v k • c k‖ := by simpa [norm_smul] using hs
  refine (norm_tsum_le_tsum_norm hs').trans (le_of_eq ?_)
  simp [norm_smul]

end SynthNorm

namespace Pre
namespace Seq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]
variable {P : Pre H M} (Q : P.Seq)

variable (P) in
/-- The truncation `γ^N`: the coordinates with `k < N`. -/
noncomputable def trunc (N : ℕ) (γ : L2 (Idx P)) : L2 (Idx P) :=
  ∑ ja : Idx P, inj ja (∑ k ∈ Finset.range N, lp.single 2 k (γ ja k))

theorem trunc_apply (N : ℕ) (γ : L2 (Idx P)) (ja : Idx P) :
    trunc P N γ ja = ∑ k ∈ Finset.range N, lp.single 2 k (γ ja k) := by
  classical
  have h0 : trunc P N γ ja = prj ja (trunc P N γ) := rfl
  rw [h0, trunc, map_sum, Finset.sum_eq_single ja]
  · rw [prj_apply, inj_apply_self]
  · intro ja' _ hne
    rw [prj_apply, inj_apply_ne (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_single_apply (N : ℕ) (x : ell2) (k' : ℕ) :
    (∑ k ∈ Finset.range N, lp.single 2 k (x k)) k' = if k' < N then x k' else 0 := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih, lp.single_apply, Pi.single_apply]
    by_cases h1 : k' < N
    · have h2 : k' ≠ N := by omega
      have h3 : k' < N + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : k' = N
      · subst h2; simp
      · have h3 : ¬ k' < N + 1 := by omega
        simp [h1, h2, h3]

theorem trunc_apply_apply (N : ℕ) (γ : L2 (Idx P)) (ja : Idx P) (k' : ℕ) :
    trunc P N γ ja k' = if k' < N then γ ja k' else 0 := by
  rw [trunc_apply, sum_single_apply]

theorem tendsto_trunc (γ : L2 (Idx P)) : Tendsto (fun N => trunc P N γ) atTop (𝓝 γ) := by
  have h : ∀ ja : Idx P, Tendsto (fun N => trunc P N γ ja) atTop (𝓝 (γ ja)) := fun ja => by
    simp_rw [trunc_apply]
    exact (lp.hasSum_single (by norm_num) (γ ja)).tendsto_sum_nat
  have hpi : Tendsto (fun N => (trunc P N γ).ofLp) atTop (𝓝 γ.ofLp) := tendsto_pi_nhds.mpr h
  have hc := ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Idx P => ell2)).symm.continuous.tendsto γ.ofLp).comp hpi
  have e1 : (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Idx P => ell2)).symm γ.ofLp = γ := by simp
  rw [e1] at hc
  exact hc.congr fun N => by simp

/-- `FS N γ = (Σ_{k<N} Σ_{j,a} γ_{j,a,k} 2^k g_{jak}, γ^N) = Σ_{k<N} Σ_{j,a} γ_{j,a,k} Γ_{jak}`. -/
noncomputable def FS (N : ℕ) (γ : L2 (Idx P)) : E (P := P) :=
  WithLp.toLp 2 (∑ k ∈ Finset.range N, ∑ ja : Idx P, (γ ja k * (2 : ℂ) ^ k) • P.gvec (Q.h k) ja.1 ja.2,
    trunc P N γ)

theorem FS_fst (N : ℕ) (γ : L2 (Idx P)) : (Q.FS N γ).fst =
    ∑ k ∈ Finset.range N, ∑ ja : Idx P, (γ ja k * (2 : ℂ) ^ k) • P.gvec (Q.h k) ja.1 ja.2 := rfl

theorem FS_snd (N : ℕ) (γ : L2 (Idx P)) : (Q.FS N γ).snd = trunc P N γ := rfl

/-- `Θ (FS N γ) = 0` (`eq:gammavec`). -/
theorem theta_FS (N : ℕ) (γ : L2 (Idx P)) : Q.theta (Q.FS N γ) = 0 := by
  rw [theta_apply, FS_fst, FS_snd, theta2_apply, map_sum]
  have e1 : ∀ k (ja : Idx P), P.brk ((γ ja k * (2 : ℂ) ^ k) • P.gvec (Q.h k) ja.1 ja.2) =
      -((γ ja k * (2 : ℂ) ^ k) • (P.T ^ (ja.2 : ℕ)) (Q.om k ja.1)) := by
    intro k ja
    rw [map_smul, brk_gvec, smul_neg]
    rfl
  have e2 : ∀ ja : Idx P, synth (Q.cf ja) (Q.summable_cf ja) (trunc P N γ ja) =
      ∑ k ∈ Finset.range N, (γ ja k * (2 : ℂ) ^ k) • (P.T ^ (ja.2 : ℕ)) (Q.om k ja.1) := by
    intro ja
    rw [trunc_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [synth_single, cf, smul_smul]
  simp_rw [map_sum, e1, e2]
  rw [Finset.sum_comm]
  simp only [Finset.sum_neg_distrib, neg_add_cancel]

theorem t_pos (k : ℕ) : 0 < Q.t k := by
  have := Q.t_ge k
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem norm_cf_le_tail (ja : Idx P) {N k : ℕ} (hk : N ≤ k) :
    ‖Q.cf ja k‖ ≤ (1 / 2 : ℝ) ^ k / Real.sqrt (Q.t N) := by
  rw [cf, norm_smul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
  have h1 : ‖(P.T ^ (ja.2 : ℕ)) (Q.om k ja.1)‖ ≤ (1 / 4 : ℝ) ^ k / Real.sqrt (Q.t k) := Q.R2 k ja.1 ja.2
  have hNpos : 0 < Real.sqrt (Q.t N) := Real.sqrt_pos.mpr (Q.t_pos N)
  have ht : Real.sqrt (Q.t N) ≤ Real.sqrt (Q.t k) := Real.sqrt_le_sqrt (Q.t_mono hk)
  calc (2 : ℝ) ^ k * ‖(P.T ^ (ja.2 : ℕ)) (Q.om k ja.1)‖ ≤ 2 ^ k * ((1 / 4 : ℝ) ^ k / Real.sqrt (Q.t k)) := by
        gcongr
    _ ≤ 2 ^ k * ((1 / 4 : ℝ) ^ k / Real.sqrt (Q.t N)) := by
        gcongr
    _ = (1 / 2 : ℝ) ^ k / Real.sqrt (Q.t N) := by
        rw [mul_div_assoc', ← mul_pow]; norm_num

/-- `‖Θ₂ (γ - γ^N)‖ ≤ |J × {0,…,n}| · 2 ‖γ‖ 2^{-N} t_N^{-1/2}`. -/
theorem norm_theta2_tail (N : ℕ) (γ : L2 (Idx P)) :
    ‖Q.theta2 (γ - trunc P N γ)‖ ≤
      Fintype.card (Idx P) * (2 * ‖γ‖ * (1 / 2 : ℝ) ^ N / Real.sqrt (Q.t N)) := by
  rw [theta2_apply]
  refine (norm_sum_le _ _).trans ?_
  have hconst : Fintype.card (Idx P) * (2 * ‖γ‖ * (1 / 2 : ℝ) ^ N / Real.sqrt (Q.t N)) =
      ∑ _ja : Idx P, 2 * ‖γ‖ * (1 / 2 : ℝ) ^ N / Real.sqrt (Q.t N) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hconst]
  refine Finset.sum_le_sum fun ja _ => ?_
  set v : ell2 := (γ - trunc P N γ) ja with hv
  have hvk : ∀ k, v k = if k < N then 0 else γ ja k := by
    intro k
    rw [hv, PiLp.sub_apply, lp.coeFn_sub, Pi.sub_apply, trunc_apply_apply]
    split_ifs <;> simp
  have hγk : ∀ k, ‖γ ja k‖ ≤ ‖γ‖ := fun k =>
    (ell2_norm_apply_le (γ ja) k).trans (PiLp.norm_apply_le γ ja)
  set f : ℕ → ℝ := fun k => ‖v k‖ * ‖Q.cf ja k‖ with hf
  have hfs : Summable f := Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => mul_le_mul_of_nonneg_right (ell2_norm_apply_le v k) (norm_nonneg _)) ((Q.summable_cf ja).mul_left ‖v‖)
  have hsqrt : 0 < Real.sqrt (Q.t N) := Real.sqrt_pos.mpr (Q.t_pos N)
  have hg : Summable fun i : ℕ => ‖γ‖ * (1 / 2 : ℝ) ^ (i + N) / Real.sqrt (Q.t N) := by
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (‖γ‖ * (1 / 2 : ℝ) ^ N / Real.sqrt (Q.t N))
    refine this.congr fun i => ?_
    rw [pow_add]; ring
  have hfi : ∀ i, f (i + N) ≤ ‖γ‖ * (1 / 2 : ℝ) ^ (i + N) / Real.sqrt (Q.t N) := by
    intro i
    simp only [hf]
    rw [hvk, ite_eq_right (by omega)]
    calc ‖γ ja (i + N)‖ * ‖Q.cf ja (i + N)‖ ≤ ‖γ‖ * ((1 / 2 : ℝ) ^ (i + N) / Real.sqrt (Q.t N)) :=
          mul_le_mul (hγk _) (Q.norm_cf_le_tail ja (by omega)) (norm_nonneg _) (norm_nonneg _)
      _ = ‖γ‖ * (1 / 2 : ℝ) ^ (i + N) / Real.sqrt (Q.t N) := by ring
  have hfirst : ∑ i ∈ Finset.range N, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [hf]
    rw [hvk, ite_eq_left (Finset.mem_range.mp hi), norm_zero, zero_mul]
  calc ‖synth (Q.cf ja) (Q.summable_cf ja) v‖ ≤ ∑' k, f k := norm_synth_le_tsum _ _ v
    _ = ∑' i, f (i + N) := by rw [← hfs.sum_add_tsum_nat_add N, hfirst, zero_add]
    _ ≤ ∑' i, ‖γ‖ * (1 / 2 : ℝ) ^ (i + N) / Real.sqrt (Q.t N) :=
        Summable.tsum_le_tsum hfi ((summable_nat_add_iff N).mpr hfs) hg
    _ = ‖γ‖ * (1 / 2 : ℝ) ^ N / Real.sqrt (Q.t N) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
        rw [← tsum_mul_left]
        congr 1; funext i; rw [pow_add]; ring
    _ = 2 * ‖γ‖ * (1 / 2 : ℝ) ^ N / Real.sqrt (Q.t N) := by rw [tsum_geometric_two]; ring

theorem norm_sum_gvec_le (D : P.E0 →L[ℂ] P.E0) (N : ℕ) (γ : L2 (Idx P))
    (hDg : ∀ k < N, ∀ ja : Idx P, norm (D (P.gvec (Q.h k) ja.1 ja.2)) ≤ (1 / 4 : ℝ) ^ N) :
    norm (∑ k ∈ Finset.range N, ∑ ja : Idx P, (γ ja k * (2 : ℂ) ^ k) • D (P.gvec (Q.h k) ja.1 ja.2)) ≤
      (Fintype.card (Idx P) : ℝ) * norm γ * (1 / 2 : ℝ) ^ N := by
  have hterm : ∀ k ∈ Finset.range N, ∀ ja : Idx P,
      norm ((γ ja k * (2 : ℂ) ^ k) • D (P.gvec (Q.h k) ja.1 ja.2)) ≤ norm γ * 2 ^ k * (1 / 4 : ℝ) ^ N := by
    intro k hk ja
    rw [norm_smul, norm_mul, norm_pow, show norm (2 : ℂ) = 2 by simp]
    have h1 : norm (γ ja k) ≤ norm γ := (ell2_norm_apply_le (γ ja) k).trans (PiLp.norm_apply_le γ ja)
    have h2 := hDg k (Finset.mem_range.mp hk) ja
    gcongr
  have hgeom : ∑ k ∈ Finset.range N, (2 : ℝ) ^ k ≤ 2 ^ N := by
    have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) N
    rw [this]
    have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    linarith
  calc norm (∑ k ∈ Finset.range N, ∑ ja : Idx P, (γ ja k * (2 : ℂ) ^ k) • D (P.gvec (Q.h k) ja.1 ja.2))
      ≤ ∑ k ∈ Finset.range N, ∑ _ja : Idx P, norm γ * 2 ^ k * (1 / 4 : ℝ) ^ N := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ja _ => hterm k hk ja)
    _ = (Fintype.card (Idx P) : ℝ) * norm γ * (1 / 4 : ℝ) ^ N * ∑ k ∈ Finset.range N, (2 : ℝ) ^ k := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ (Fintype.card (Idx P) : ℝ) * norm γ * (1 / 4 : ℝ) ^ N * 2 ^ N := by gcongr
    _ = (Fintype.card (Idx P) : ℝ) * norm γ * (1 / 2 : ℝ) ^ N := by
        rw [mul_assoc, ← mul_pow]; norm_num

/-- `[B, ι] (v - Q_m v) ∈ H_m`: `v - Q_m v ∈ ker Λ_m`. -/
theorem brk_sub_proj_mem (m : M) (v : P.E0) :
    P.brk (v - (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection v) ∈ P.Hm m := by
  have h1 := Submodule.sub_starProjection_mem_orthogonal
    (K := (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ) v
  have hkerc : CompleteSpace ↥(LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H)) :=
    (ContinuousLinearMap.isClosed_ker (P.Lam m)).completeSpace_coe
  have hKK : (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮᗮ = LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H) :=
    Submodule.orthogonal_orthogonal _
  have h2 : (P.Hm m)ᗮ.starProjection
      (P.brk (v - (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection v)) = 0 := hKK.le h1
  have hHm : IsClosed ((P.Hm m : Submodule ℂ H) : Set H) := (GenPos.mem_lat P.base m).1
  have : CompleteSpace ↥(P.Hm m) := hHm.completeSpace_coe
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h2
  exact h2

/-- `‖Λ_m ξ_N‖ ≤ ‖Θ₂ (γ - γ^N)‖` when `Θ e ∈ H_m`. -/
theorem norm_Lam_le (m : M) (e : E (P := P)) (he : Q.theta e ∈ P.Hm m) (N : ℕ) :
    ‖P.Lam m (e.fst - (Q.FS N e.snd).fst)‖ ≤ ‖Q.theta2 (e.snd - trunc P N e.snd)‖ := by
  have hFS := Q.theta_FS N e.snd
  rw [theta_apply, FS_snd] at hFS
  have h3 : P.brk (Q.FS N e.snd).fst = -Q.theta2 (trunc P N e.snd) := eq_neg_of_add_eq_zero_left hFS
  have hbrk : P.brk (e.fst - (Q.FS N e.snd).fst) = Q.theta e - Q.theta2 (e.snd - trunc P N e.snd) := by
    rw [map_sub, h3, theta_apply, map_sub]
    abel
  have hHm : IsClosed ((P.Hm m : Submodule ℂ H) : Set H) := (GenPos.mem_lat P.base m).1
  have : CompleteSpace ↥(P.Hm m) := hHm.completeSpace_coe
  have hzero : (P.Hm m)ᗮ.starProjection (Q.theta e) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact he
  have hΛdef : P.Lam m (e.fst - (Q.FS N e.snd).fst) =
      (P.Hm m)ᗮ.starProjection (P.brk (e.fst - (Q.FS N e.snd).fst)) := rfl
  rw [hΛdef, hbrk, map_sub, hzero, zero_sub, norm_neg]
  exact Submodule.norm_starProjection_apply_le _ _

/-- The bound on `‖Q_m ξ_N‖`. -/
theorem norm_proj_le (m : M) (e : E (P := P)) (he : Q.theta e ∈ P.Hm m) (N : ℕ) :
    ‖(LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (e.fst - (Q.FS N e.snd).fst)‖ ≤
      3 * (Fintype.card (Idx P) : ℝ) * ‖e.snd‖ * (1 / 2 : ℝ) ^ N +
        ‖strongLimG (P.Lam m) (Q.t N) e.fst -
          (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection e.fst‖ := by
  have htN := Q.t_pos N
  have hsq : 0 < Real.sqrt (Q.t N) := Real.sqrt_pos.mpr htN
  set C : ℝ := (Fintype.card (Idx P) : ℝ) with hC
  have hSL := strong_lim P.E0 H (P.Lam m)
  -- `‖G ξ_N‖`
  have hG : ‖strongLimG (P.Lam m) (Q.t N) (e.fst - (Q.FS N e.snd).fst)‖ ≤
      2 * C * ‖e.snd‖ * (1 / 2 : ℝ) ^ N := by
    calc ‖strongLimG (P.Lam m) (Q.t N) (e.fst - (Q.FS N e.snd).fst)‖
        ≤ Real.sqrt (Q.t N) * ‖P.Lam m (e.fst - (Q.FS N e.snd).fst)‖ := hSL.2.2 _ htN _
      _ ≤ Real.sqrt (Q.t N) * (C * (2 * ‖e.snd‖ * (1 / 2 : ℝ) ^ N / Real.sqrt (Q.t N))) := by
          gcongr
          exact (Q.norm_Lam_le m e he N).trans (Q.norm_theta2_tail N e.snd)
      _ = 2 * C * ‖e.snd‖ * (1 / 2 : ℝ) ^ N := by field_simp
  -- `‖(G - Q) ξ_N‖`
  set D : P.E0 →L[ℂ] P.E0 := strongLimG (P.Lam m) (Q.t N) -
    (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection with hD
  have hDg : ∀ k < N, ∀ ja : Idx P, ‖D (P.gvec (Q.h k) ja.1 ja.2)‖ ≤ (1 / 4 : ℝ) ^ N := by
    intro k hk ja
    exact Q.R1 N k hk m ja.1 ja.2
  have hDξN : D (e.fst - (Q.FS N e.snd).fst) = D e.fst -
      ∑ k ∈ Finset.range N, ∑ ja : Idx P, (e.snd ja k * (2 : ℂ) ^ k) • D (P.gvec (Q.h k) ja.1 ja.2) := by
    rw [map_sub, FS_fst, map_sum]
    simp_rw [map_sum, map_smul]
  have hDsum := Q.norm_sum_gvec_le D N e.snd hDg
  have hDe : D e.fst = strongLimG (P.Lam m) (Q.t N) e.fst -
      (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection e.fst := rfl
  have hDb : ‖D (e.fst - (Q.FS N e.snd).fst)‖ ≤
      ‖strongLimG (P.Lam m) (Q.t N) e.fst - (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection e.fst‖ +
        C * ‖e.snd‖ * (1 / 2 : ℝ) ^ N := by
    rw [hDξN, ← hDe]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hDsum)
  have hsplit : (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (e.fst - (Q.FS N e.snd).fst) =
      strongLimG (P.Lam m) (Q.t N) (e.fst - (Q.FS N e.snd).fst) - D (e.fst - (Q.FS N e.snd).fst) := by
    rw [hD, sub_apply]; abel
  rw [hsplit]
  calc ‖strongLimG (P.Lam m) (Q.t N) (e.fst - (Q.FS N e.snd).fst) - D (e.fst - (Q.FS N e.snd).fst)‖
      ≤ ‖strongLimG (P.Lam m) (Q.t N) (e.fst - (Q.FS N e.snd).fst)‖ + ‖D (e.fst - (Q.FS N e.snd).fst)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * C * ‖e.snd‖ * (1 / 2 : ℝ) ^ N +
          (‖strongLimG (P.Lam m) (Q.t N) e.fst -
            (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection e.fst‖ + C * ‖e.snd‖ * (1 / 2 : ℝ) ^ N) :=
        add_le_add hG hDb
    _ = _ := by ring

/-- `‖Q_m ξ_N‖ → 0`. -/
theorem tendsto_proj (m : M) (e : E (P := P)) (he : Q.theta e ∈ P.Hm m) :
    Tendsto (fun N => ‖(LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection
      (e.fst - (Q.FS N e.snd).fst)‖) atTop (𝓝 0) := by
  have hSL := strong_lim P.E0 H (P.Lam m)
  have htend_t : Tendsto Q.t atTop atTop :=
    tendsto_atTop_mono (fun N => by have := Q.t_ge N; linarith) tendsto_natCast_atTop_atTop
  have hlim1 := tendsto_iff_norm_sub_tendsto_zero.mp ((hSL.2.1 e.fst).comp htend_t)
  have hgeo : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlimB := (hgeo.const_mul (3 * (Fintype.card (Idx P) : ℝ) * ‖e.snd‖)).add hlim1
  rw [mul_zero, zero_add] at hlimB
  exact squeeze_zero (fun N => norm_nonneg _) (fun N => Q.norm_proj_le m e he N) hlimB

/-- **Step 4 (density)**: if `Θ e ∈ H_m`, then `e` is approximated by `(ξ', 0) + FS N e.2` with `[B, ι] ξ' ∈ H_m`. -/
theorem density (m : M) (e : E (P := P)) (he : Q.theta e ∈ P.Hm m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (ξ' : P.E0), P.brk ξ' ∈ P.Hm m ∧
      ‖e - (WithLp.toLp 2 (ξ', (0 : L2 (Idx P))) + Q.FS N e.snd)‖ < ε := by
  have hT : Tendsto (fun N => ‖e.snd - trunc P N e.snd‖) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_trunc (P := P) e.snd)
    exact h1.congr fun N => norm_sub_rev _ _
  have hsum := (Q.tendsto_proj m e he).add hT
  rw [add_zero] at hsum
  obtain ⟨N, hN⟩ := (hsum.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, (e.fst - (Q.FS N e.snd).fst) -
    (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (e.fst - (Q.FS N e.snd).fst),
    brk_sub_proj_mem (P := P) m _, ?_⟩
  refine (norm_prod_le_add _).trans_lt (lt_of_le_of_lt (le_of_eq ?_) hN)
  rw [WithLp.sub_fst, WithLp.add_fst, WithLp.sub_snd, WithLp.add_snd, FS_snd]
  have h1 : (WithLp.toLp 2 ((e.fst - (Q.FS N e.snd).fst) -
      (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (e.fst - (Q.FS N e.snd).fst),
      (0 : L2 (Idx P))) : E (P := P)).fst = (e.fst - (Q.FS N e.snd).fst) -
      (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (e.fst - (Q.FS N e.snd).fst) := rfl
  have h2 : (WithLp.toLp 2 ((e.fst - (Q.FS N e.snd).fst) -
      (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (e.fst - (Q.FS N e.snd).fst),
      (0 : L2 (Idx P))) : E (P := P)).snd = 0 := rfl
  rw [h1, h2, zero_add]
  congr 2
  abel

end Seq
end Pre

end Functor
end ISP
