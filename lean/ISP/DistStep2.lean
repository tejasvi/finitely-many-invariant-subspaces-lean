import ISP.DistCaseOne

/-!
# Theorem 8.4: Step 2 of the inductive step (`p ∉ Ξ`, infinite coordinates in `U` vanish)

In the setting of `DistData.IsStep p S M'` with `d.κ p = true` (`H_p = ℓ²`), assume that for every
infinite block `i ∈ U = {q ∉ S : rk q < rk p}` and every `x ∈ M'`, `x i = 0`. Then either
`M' = ⊥`, or `M' = blockSub d.κ p` and every lower cover of `p` lies in `S`.

* From `TVProps`, `d.u q ≠ 0` for every infinite block `q` (`u_ne_zero_of_tvProps`).
* The remaining blocks in `U` are the finite collection `U₁ = {q ∈ U : d.κ q = false}` of
  one-dimensional blocks, so `H_{U₁}` is finite-dimensional (`finiteDimensional_sumSub_false`).
  Compactness of the unit sphere of `H_{U₁}` together with closedness of `M'` and injectivity of
  `x ↦ x p` on `M'` yields a bound `‖piProjOn U₁ x‖ ≤ C ‖x p‖` on `M'`
  (`exists_bound_on_oneDim`).
* If `M' ≠ ⊥`, the projection `D = {x p : x ∈ M'}` is a nonzero `A_p`-invariant subspace of `ℓ²`,
  hence dense by transitivity of `A_p = β_p B_p`. Completeness and the bound force `D = ⊤`, so
  `M'` is the graph of bounded linear functionals `h ↦ ⟨g_k, h⟩` for `k ∈ U₁`.
* Invariance of `M'` under the compression of `d.op` gives the adjoint relation
  `A_p^* g_k = ∑_{k ⋖ j, j ∈ U₁} g_j + (v_{kp} if k ⋖ p)`. Downward induction on `rk k` over `U₁`
  uses `v_{kp} ∉ ran A_p^*` and injectivity of `A_p^*` to yield `g_k = 0` and `¬ (k ⋖ p)` for all
  `k ∈ U₁`. Thus `M' = blockSub d.κ p`.
* Finally, if an infinite block `q ∈ U` covered `p` from below, invariance of `blockSub d.κ p`
  applied to `v_{qp} ≠ 0` would give `‖v_{qp}‖² u_q = 0`, contradicting `u_q ≠ 0`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace DistG57

open DistG2

/-- From `TVProps`, the vector `u` is nonzero (Lemma 7.3(b) with `s = t = 1` and `n ≥ 3`). -/
theorem u_ne_zero_of_tvProps {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    (htv : TVProps B u m ψ) : u ≠ 0 := by
  obtain ⟨hm, ⟨_, _, _, _, hpers⟩, _, _, _, h73b⟩ := htv
  intro hu
  have hev : ∀ᶠ n in atTop, 3 ≤ m n ∧ 3 ≤ n :=
    (hm.eventually_ge_atTop 3).and (eventually_ge_atTop 3)
  obtain ⟨n, hmn, hn3⟩ := hev.exists
  have hevk := h73b n 1 1 (by omega) le_rfl (by omega) le_rfl (by omega) (1 / 4) (by norm_num)
  obtain ⟨k, hk⟩ := hevk.exists
  have hpos : 0 < ‖B ^ m k‖ := (hpers k).1
  rw [hu, map_zero, inner_zero_right, ite_eq_left rfl, zero_sub, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hpos.le] at hk
  have h2n : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn3
  have h4 : (4 : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith

/-- A sum of one-dimensional blocks (`κ q = false`) is finite-dimensional. -/
theorem finiteDimensional_sumSub_false {P : Type} [Fintype P] (κ : P → Bool) (U₁ : Set P)
    (hU₁ : ∀ q ∈ U₁, κ q = false) :
    FiniteDimensional ℂ ↥(sumSub (blockSub κ) U₁) := by
  let Φ : ↥(sumSub (blockSub κ) U₁) →ₗ[ℂ] ({q : P // κ q = false} → ℂ) :=
    { toFun := fun x q => toComplex q.2 (x.1 q.1)
      map_add' := fun x y => funext fun q => by
        change toComplex q.2 ((x.1 + y.1) q.1) = _
        rw [PiLp.add_apply, map_add]
        rfl
      map_smul' := fun c x => funext fun q => by
        change toComplex q.2 ((c • x.1) q.1) = _
        rw [PiLp.smul_apply, map_smul]
        rfl }
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    refine Subtype.ext (PiLp.ext fun q => ?_)
    by_cases hq : q ∈ U₁
    · exact (toComplex (hU₁ q hq)).injective (congrFun hxy ⟨q, hU₁ q hq⟩)
    · rw [mem_sumSub_blockSub_iff.1 x.2 q hq, mem_sumSub_blockSub_iff.1 y.2 q hq]
  exact FiniteDimensional.of_injective Φ hΦinj

/-- Compactness argument on the finite-dimensional subspace `H_{U₁}`: if `M'` is a closed subspace
contained in `H_{U₁} ⊕ H_p` with `M' ∩ H_{U₁} = 0`, then `‖piProjOn U₁ x‖ ≤ C ‖x p‖` on `M'`. -/
theorem exists_bound_on_oneDim {P : Type} [Fintype P] {κ : P → Bool} {p : P} (hp : κ p = true)
    {U₁ : Set P} (hU₁ : ∀ q ∈ U₁, κ q = false) {M' : Submodule ℂ (DistSp κ)}
    (hM'_cl : IsClosed (M' : Set (DistSp κ)))
    (hsplit : ∀ x ∈ M', x = piProjOn (blk κ) U₁ x + piIncl (blk κ) p (x p))
    (hinj : ∀ x ∈ M', x p = 0 → x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ M', ‖piProjOn (blk κ) U₁ x‖ ≤ C * ‖toEll2 hp (x p)‖ := by
  by_contra hnb
  have hex : ∀ n : ℕ, ∃ x ∈ M', ((n : ℝ) + 1) * ‖toEll2 hp (x p)‖ < ‖piProjOn (blk κ) U₁ x‖ := by
    intro n
    by_contra h
    push Not at h
    exact hnb ⟨(n : ℝ) + 1, by positivity, h⟩
  choose x hxM hxlt using hex
  have hpos : ∀ n, 0 < ‖piProjOn (blk κ) U₁ (x n)‖ := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hxlt n)
  let z : ℕ → DistSp κ := fun n => ((‖piProjOn (blk κ) U₁ (x n)‖ : ℂ)⁻¹) • x n
  have hzM : ∀ n, z n ∈ M' := fun n => M'.smul_mem _ (hxM n)
  have hz_proj : ∀ n, ‖piProjOn (blk κ) U₁ (z n)‖ = 1 := fun n => by
    change ‖piProjOn (blk κ) U₁ (((‖piProjOn (blk κ) U₁ (x n)‖ : ℂ)⁻¹) • x n)‖ = 1
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos n).le,
      inv_mul_cancel₀ (hpos n).ne']
  have hz_p : ∀ n, ‖piIncl (blk κ) p (z n p)‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_piIncl, ← (toEll2 hp).norm_map]
    change ‖toEll2 hp ((((‖piProjOn (blk κ) U₁ (x n)‖ : ℂ)⁻¹) • x n) p)‖ ≤ 1 / ((n : ℝ) + 1)
    rw [PiLp.smul_apply, map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hpos n).le]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_assoc,
      inv_mul_le_iff₀ (hpos n), mul_one, mul_comm]
    exact (hxlt n).le
  have hz_p_lim : Tendsto (fun n => piIncl (blk κ) p (z n p)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) hz_p tendsto_one_div_add_atTop_nhds_zero_nat)
  set H₁ : Submodule ℂ (DistSp κ) := sumSub (blockSub κ) U₁
  have : FiniteDimensional ℂ ↥H₁ := finiteDimensional_sumSub_false κ U₁ hU₁
  have : ProperSpace ↥H₁ := FiniteDimensional.proper ℂ ↥H₁
  let y : ℕ → ↥H₁ := fun n => ⟨piProjOn (blk κ) U₁ (z n), piProjOn_mem_sumSub κ U₁ (z n)⟩
  have hy_sph : ∀ n, y n ∈ Metric.sphere (0 : ↥H₁) 1 := fun n => by
    rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe]
    exact hz_proj n
  obtain ⟨y₀, hy₀_sph, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : ↥H₁) 1).tendsto_subseq hy_sph
  have hy_lim : Tendsto (fun n => piProjOn (blk κ) U₁ (z (φ n))) atTop (𝓝 (y₀ : DistSp κ)) :=
    (continuous_subtype_val.tendsto y₀).comp hφ_lim
  have hp_lim : Tendsto (fun n => piIncl (blk κ) p (z (φ n) p)) atTop (𝓝 0) :=
    hz_p_lim.comp hφ_mono.tendsto_atTop
  have hz_lim : Tendsto (fun n => z (φ n)) atTop (𝓝 (y₀ : DistSp κ)) := by
    have hsum : Tendsto (fun n => piProjOn (blk κ) U₁ (z (φ n)) + piIncl (blk κ) p (z (φ n) p))
        atTop (𝓝 ((y₀ : DistSp κ) + 0)) := hy_lim.add hp_lim
    rw [add_zero] at hsum
    exact hsum.congr fun n => (hsplit (z (φ n)) (hzM (φ n))).symm
  have hy₀M : (y₀ : DistSp κ) ∈ M' :=
    hM'_cl.mem_of_tendsto hz_lim (Eventually.of_forall fun n => hzM (φ n))
  have hpU₁ : p ∉ U₁ := fun h => Bool.false_ne_true ((hU₁ p h).symm.trans hp)
  have hy₀p : (y₀ : DistSp κ) p = 0 := mem_sumSub_blockSub_iff.1 y₀.2 p hpU₁
  have hy₀0 : (y₀ : DistSp κ) = 0 := hinj _ hy₀M hy₀p
  rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe, hy₀0, norm_zero] at hy₀_sph
  exact zero_ne_one hy₀_sph

end DistG57

open DistG2 DistG57 in
/-- **Step 2** of the inductive step in the proof of Theorem 8.4 (sufficiency): when `d.κ p = true`
and the components of `M'` in all infinite blocks of `U` vanish, either `M' = ⊥`, or
`M' = blockSub d.κ p` and every lower cover of `p` lies in `S`. -/
theorem dist_step2 : stmt_dist_step2 := by
  classical
  intro P _ _ d p S M' hd hstep hp hinf0
  obtain ⟨-, hS_rk, hM'_cl, hM'_supp, hM'_inv, hM'_inj⟩ := hstep
  by_cases hbot : M' = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨hBp, -, -, -, -, hβp, -⟩ := good_inf d hd p hp
  set A_p : ell2 →L[ℂ] ell2 := (d.β p : ℂ) • d.B p
  set U' : Set P := {q | q ∉ S ∧ d.rk q ≤ d.rk p}
  set U₁ : Set P := {q | q ∉ S ∧ d.rk q < d.rk p ∧ d.κ q = false}
  have hpS : p ∉ S := fun h => lt_irrefl _ (hS_rk p h)
  have hpU' : p ∈ U' := ⟨hpS, le_rfl⟩
  have hpU₁ : p ∉ U₁ := fun h => lt_irrefl _ h.2.1
  let π_p : DistSp d.κ →L[ℂ] ell2 :=
    (toEll2 hp).toContinuousLinearEquiv.toContinuousLinearMap ∘L piProj (blk d.κ) p
  have hπ_p : ∀ x : DistSp d.κ, π_p x = toEll2 hp (x p) := fun _ => rfl
  -- Every `x ∈ M'` splits into `H_{U₁} ⊕ H_p`.
  have hsplit : ∀ x ∈ M', x = piProjOn (blk d.κ) U₁ x + piIncl (blk d.κ) p (x p) := by
    intro x hx
    refine PiLp.ext fun q => ?_
    rw [PiLp.add_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [piProjOn_apply_notMem (blk d.κ) hpU₁, piIncl_apply_self, zero_add]
    · rw [piIncl_apply_ne (blk d.κ) hqp, add_zero]
      by_cases hqU₁ : q ∈ U₁
      · exact (piProjOn_apply_mem (blk d.κ) hqU₁ x).symm
      · rw [piProjOn_apply_notMem (blk d.κ) hqU₁]
        by_cases hqS : q ∈ S
        · exact hM'_supp x hx q (Or.inl hqS)
        · by_cases hrk : d.rk q < d.rk p
          · by_cases hqκ : d.κ q = true
            · exact hinf0 q hqS hrk hqκ x hx
            · exact absurd ⟨hqS, hrk, Bool.eq_false_iff.2 hqκ⟩ hqU₁
          · have hgt : d.rk p < d.rk q :=
              lt_of_le_of_ne (not_lt.1 hrk) fun h => hqp (good_rk_inj d hd h.symm)
            exact hM'_supp x hx q (Or.inr hgt)
  -- Action of the compression on the `p`-coordinate: `π_p (C x) = A_p (π_p x)`.
  have hC_p : ∀ x ∈ M', π_p (piProjOn (blk d.κ) U' (d.op x)) = A_p (π_p x) := by
    intro x hx
    rw [hπ_p, hπ_p, piProjOn_apply_mem (blk d.κ) hpU', op_apply]
    have hsum : ∑ q, (if p ⋖ q then
        coupOp (d.κ p) (d.κ q) (d.u p) (d.v p q) (x q) else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hcov
      · rw [hM'_supp x hx q (Or.inr (good_rk_lt d hd p q hcov.lt)), map_zero]
      · rfl
    rw [hsum, add_zero, toEll2_diagOp hp]
  -- Boundedness of `piProjOn U₁` in terms of `π_p` on `M'`.
  obtain ⟨C, hC0, hCbound⟩ :=
    exists_bound_on_oneDim hp (fun _ h => h.2.2) hM'_cl hsplit hM'_inj
  have hnorm_le : ∀ x ∈ M', ‖x‖ ≤ (C + 1) * ‖π_p x‖ := by
    intro x hx
    calc ‖x‖ = ‖piProjOn (blk d.κ) U₁ x + piIncl (blk d.κ) p (x p)‖ := by rw [← hsplit x hx]
      _ ≤ ‖piProjOn (blk d.κ) U₁ x‖ + ‖piIncl (blk d.κ) p (x p)‖ := norm_add_le _ _
      _ ≤ C * ‖π_p x‖ + ‖π_p x‖ := by
          rw [norm_piIncl, ← (toEll2 hp).norm_map]
          exact add_le_add (hCbound x hx) le_rfl
      _ = (C + 1) * ‖π_p x‖ := by ring
  -- `D = π_p (M')` is nonzero and `A_p`-invariant, hence dense in `ℓ²`.
  let D : Submodule ℂ ell2 := M'.map (π_p : DistSp d.κ →ₗ[ℂ] ell2)
  have hD_ne : D ≠ ⊥ := by
    obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff M').1 hbot
    have hx₀p : x₀ p ≠ 0 := fun h => hx₀0 (hM'_inj x₀ hx₀ h)
    have hπ0 : π_p x₀ ≠ 0 := fun h => hx₀p ((toEll2 hp).injective (by rwa [map_zero]))
    exact (Submodule.ne_bot_iff D).2 ⟨π_p x₀, ⟨x₀, hx₀, rfl⟩, hπ0⟩
  have hD_inv : ∀ h ∈ D, A_p h ∈ D := by
    rintro h ⟨x, hx, rfl⟩
    exact ⟨piProjOn (blk d.κ) U' (d.op x), hM'_inv x hx, hC_p x hx⟩
  have hD_lat : D.topologicalClosure ∈ Lat A_p := by
    refine ⟨D.isClosed_topologicalClosure, ?_⟩
    have h1 : D ≤ D.topologicalClosure.comap (A_p : ell2 →ₗ[ℂ] ell2) := fun h hh =>
      D.le_topologicalClosure (hD_inv h hh)
    have h2 : IsClosed
        ((D.topologicalClosure.comap (A_p : ell2 →ₗ[ℂ] ell2) : Submodule ℂ ell2) : Set ell2) :=
      D.isClosed_topologicalClosure.preimage A_p.continuous
    exact fun h hh => D.topologicalClosure_minimal h1 h2 hh
  have hAp_tr : IsTransitive A_p := isTransitive_smul hBp (Complex.ofReal_ne_zero.2 hβp.ne')
  have hD_top : D.topologicalClosure = ⊤ := by
    have hmem : D.topologicalClosure ∈ ({⊥, ⊤} : Set (Submodule ℂ ell2)) := hAp_tr ▸ hD_lat
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem :
        D.topologicalClosure = ⊥ ∨ D.topologicalClosure = ⊤) with h | h
    · exact absurd (le_antisymm (D.le_topologicalClosure.trans h.le) bot_le) hD_ne
    · exact h
  -- Completeness + the bound lift every `h ∈ ℓ²` uniquely to `lift h ∈ M'`.
  have hsurj : ∀ h : ell2, ∃ x ∈ M', π_p x = h := by
    intro h
    have hcl : h ∈ closure (D : Set ell2) := by
      rw [← Submodule.topologicalClosure_coe, hD_top]
      trivial
    obtain ⟨hseq, hhseq_mem, hhseq_lim⟩ := mem_closure_iff_seq_limit.1 hcl
    have hex_x : ∀ n, ∃ x ∈ M', π_p x = hseq n := fun n => hhseq_mem n
    choose xseq hxseq_mem hxseq_p using hex_x
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    have hxcauchy : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hhseq_lim.cauchySeq (ε / (C + 1)) (div_pos hε hC1)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hdiff : xseq m - xseq n ∈ M' := M'.sub_mem (hxseq_mem m) (hxseq_mem n)
      calc ‖xseq m - xseq n‖ ≤ (C + 1) * ‖π_p (xseq m - xseq n)‖ := hnorm_le _ hdiff
        _ = (C + 1) * dist (hseq m) (hseq n) := by
            rw [map_sub, hxseq_p m, hxseq_p n, dist_eq_norm]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) hC1
        _ = ε := mul_div_cancel₀ ε hC1.ne'
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hxcauchy
    have hxM : x ∈ M' := hM'_cl.mem_of_tendsto hx_lim (Eventually.of_forall hxseq_mem)
    have hxπ : π_p x = h := by
      have h1 : Tendsto (fun n => π_p (xseq n)) atTop (𝓝 (π_p x)) :=
        (π_p.continuous.tendsto x).comp hx_lim
      have h2 : Tendsto (fun n => π_p (xseq n)) atTop (𝓝 h) :=
        hhseq_lim.congr fun n => (hxseq_p n).symm
      exact tendsto_nhds_unique h1 h2
    exact ⟨x, hxM, hxπ⟩
  choose lift hlift_mem hlift_p using hsurj
  have hlift_uniq : ∀ x ∈ M', ∀ h : ell2, π_p x = h → x = lift h := by
    intro x hx h hπ
    refine sub_eq_zero.1 (hM'_inj _ (M'.sub_mem hx (hlift_mem h)) ?_)
    apply (toEll2 hp).injective
    rw [PiLp.sub_apply, map_sub, map_zero, ← hπ_p, ← hπ_p, hπ, hlift_p, sub_self]
  have hlift_add : ∀ h₁ h₂, lift (h₁ + h₂) = lift h₁ + lift h₂ := fun h₁ h₂ =>
    (hlift_uniq _ (M'.add_mem (hlift_mem h₁) (hlift_mem h₂)) _
      (by rw [map_add, hlift_p, hlift_p])).symm
  have hlift_smul : ∀ (a : ℂ) (h : ell2), lift (a • h) = a • lift h := fun a h =>
    (hlift_uniq _ (M'.smul_mem a (hlift_mem h)) _ (by rw [map_smul, hlift_p])).symm
  have hlift_C : ∀ h, piProjOn (blk d.κ) U' (d.op (lift h)) = lift (A_p h) := fun h =>
    hlift_uniq _ (hM'_inv _ (hlift_mem h)) _ (by rw [hC_p _ (hlift_mem h), hlift_p])
  -- Riesz representation on each 1-dimensional block `k ∈ U₁`.
  let fLin : ∀ k ∈ U₁, ell2 →L[ℂ] ℂ := fun k hk =>
    LinearMap.mkContinuous
      { toFun := fun h => toComplex hk.2.2 (lift h k)
        map_add' := fun h₁ h₂ => by rw [hlift_add, PiLp.add_apply, map_add]
        map_smul' := fun a h => by rw [hlift_smul, PiLp.smul_apply, map_smul]; rfl }
      C fun h => by
        change ‖toComplex hk.2.2 (lift h k)‖ ≤ C * ‖h‖
        rw [(toComplex hk.2.2).norm_map, ← piProjOn_apply_mem (blk d.κ) hk (lift h)]
        calc ‖piProjOn (blk d.κ) U₁ (lift h) k‖
            ≤ ‖piProjOn (blk d.κ) U₁ (lift h)‖ := norm_coord_le (blk d.κ) _ k
          _ ≤ C * ‖toEll2 hp (lift h p)‖ := hCbound _ (hlift_mem h)
          _ = C * ‖h‖ := by rw [← hπ_p, hlift_p]
  let g : P → ell2 := fun k =>
    if hk : k ∈ U₁ then (InnerProductSpace.toDual ℂ ell2).symm (fLin k hk) else 0
  have hg_spec : ∀ (k : P) (hk : k ∈ U₁) (h : ell2),
      toComplex hk.2.2 (lift h k) = ⟪g k, h⟫_ℂ := fun k hk h => by
    simp only [g, dite_eq_left hk, InnerProductSpace.toDual_symm_apply]
    rfl
  -- Adjoint recurrence for `g k`, `k ∈ U₁`.
  have hrec : ∀ k ∈ U₁, ContinuousLinearMap.adjoint A_p (g k) =
      ∑ j : P, if k ⋖ j then (if j ∈ U₁ then g j else if j = p then d.v k p else 0) else 0 := by
    intro k hk
    have hkU' : k ∈ U' := ⟨hk.1, hk.2.1.le⟩
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← hg_spec k hk (A_p h), ← hlift_C h,
      piProjOn_apply_mem (blk d.κ) hkU', op_apply, map_add, toComplex_diagOp hk.2.2, zero_add,
      map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hcov hjU₁ hjp
    · rw [toComplex_coupOp_false_false hk.2.2 hjU₁.2.2, hg_spec j hjU₁ h]
    · subst hjp
      rw [toComplex_coupOp_false_true hk.2.2 hp, ← hπ_p, hlift_p]
    · have h0 : lift h j = 0 := by
        rw [hsplit _ (hlift_mem h), PiLp.add_apply, piProjOn_apply_notMem (blk d.κ) hjU₁,
          piIncl_apply_ne (blk d.κ) hjp, add_zero]
      rw [h0, map_zero, map_zero, inner_zero_left]
    · rw [map_zero, inner_zero_left]
  -- Downward induction on `d.rk k` over `U₁`: `g k = 0` and `¬ (k ⋖ p)`.
  have hg_zero_not_cov : ∀ k ∈ U₁, g k = 0 ∧ ¬ k ⋖ p := by
    set M : ℕ := (∑ q : P, d.rk q) + 1
    have hM : ∀ q : P, d.rk q < M := fun q => by
      have hle : d.rk q ≤ ∑ r : P, d.rk r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      omega
    have hind : ∀ m : ℕ, ∀ k ∈ U₁, M - m ≤ d.rk k → g k = 0 ∧ ¬ k ⋖ p := by
      intro m
      induction m with
      | zero =>
        intro k _ hkM
        have := hM k
        omega
      | succ m ih =>
        intro k hk hkm
        by_cases hm : M - m ≤ d.rk k
        · exact ih k hk hm
        · have hsum_p : ContinuousLinearMap.adjoint A_p (g k) =
              if k ⋖ p then d.v k p else 0 := by
            rw [hrec k hk, Finset.sum_eq_single p]
            · rw [ite_eq_right hpU₁, ite_eq_left rfl]
            · intro j _ hjp
              split_ifs with hcov hjU₁
              · have hlt : d.rk k < d.rk j := good_rk_lt d hd k j hcov.lt
                exact (ih j hjU₁ (by omega)).1
              · rfl
              · rfl
            · intro hp'
              exact absurd (Finset.mem_univ p) hp'
          have hncov : ¬ k ⋖ p := by
            intro hcov
            rw [ite_eq_left hcov] at hsum_p
            exact good_v_not_range d hd k p hcov hk.2.2 hp ⟨g k, hsum_p⟩
          rw [ite_eq_right hncov] at hsum_p
          have hgk0 : g k = 0 :=
            adjoint_injective_smul_of_transitive hBp hβp (by rwa [map_zero])
          exact ⟨hgk0, hncov⟩
    intro k hk
    exact hind M k hk (by omega)
  -- Hence `M' = blockSub d.κ p`.
  have hM'_eq : M' = blockSub d.κ p := by
    have hle : M' ≤ blockSub d.κ p := by
      intro x hx
      rw [mem_blockSub_iff]
      intro q hqp
      have hx_eq : x = lift (π_p x) := hlift_uniq x hx _ rfl
      rw [hsplit x hx, PiLp.add_apply, piIncl_apply_ne (blk d.κ) hqp, add_zero]
      by_cases hqU₁ : q ∈ U₁
      · rw [piProjOn_apply_mem (blk d.κ) hqU₁]
        apply (toComplex hqU₁.2.2).injective
        rw [hx_eq, hg_spec q hqU₁, (hg_zero_not_cov q hqU₁).1, inner_zero_left, map_zero]
      · exact piProjOn_apply_notMem (blk d.κ) hqU₁ x
    refine le_antisymm hle ?_
    rintro _ ⟨v, rfl⟩
    let x := lift (toEll2 hp v)
    have hx_eq : x = piIncl (blk d.κ) p v := by
      refine PiLp.ext fun q => ?_
      by_cases hqp : q = p
      · subst hqp
        rw [piIncl_apply_self]
        exact (toEll2 hp).injective (hlift_p (toEll2 hp v))
      · rw [piIncl_apply_ne (blk d.κ) hqp]
        exact mem_blockSub_iff.1 (hle (hlift_mem (toEll2 hp v))) q hqp
    change piIncl (blk d.κ) p v ∈ M'
    rw [← hx_eq]
    exact hlift_mem (toEll2 hp v)
  -- Every lower cover of `p` lies in `S`.
  refine ⟨hM'_eq, fun q hcov => ?_⟩
  by_contra hqS
  have hqrk : d.rk q < d.rk p := good_rk_lt d hd q p hcov.lt
  cases hqκ : d.κ q with
  | false => exact (hg_zero_not_cov q ⟨hqS, hqrk, hqκ⟩).2 hcov
  | true =>
    have hvne : d.v q p ≠ 0 := good_v_ne_zero d hd q p hcov hqκ hp
    have hune : d.u q ≠ 0 := u_ne_zero_of_tvProps (good_inf d hd q hqκ).2.2.2.2.1
    let x : DistSp d.κ := piIncl (blk d.κ) p ((toEll2 hp).symm (d.v q p))
    have hxM : x ∈ M' := hM'_eq ▸ piIncl_mem_blockSub d.κ p _
    have hyM : piProjOn (blk d.κ) U' (d.op x) ∈ blockSub d.κ p :=
      hM'_eq ▸ hM'_inv x hxM
    have hqp : q ≠ p := hcov.ne
    have hqU' : q ∈ U' := ⟨hqS, hqrk.le⟩
    have hyq : piProjOn (blk d.κ) U' (d.op x) q = 0 := mem_blockSub_iff.1 hyM q hqp
    rw [piProjOn_apply_mem (blk d.κ) hqU', op_piIncl_of_ne d hqp, ite_eq_left hcov] at hyq
    have h1 := congrArg (toEll2 hqκ) hyq
    rw [toEll2_coupOp_true_true hqκ hp, LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
    rcases smul_eq_zero.1 h1 with hinner | hu0
    · exact hvne (inner_self_eq_zero.1 hinner)
    · exact hune hu0

end ISP
