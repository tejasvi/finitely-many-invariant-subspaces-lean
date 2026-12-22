import ISP.SpecSepAux

/-!
# Spectral separation (auxiliary statement for Corollary 4.5)

Let `E = E_1 + ⋯ + E_r` and let `T − λ_j` satisfy `‖(T − λ_j)^k|_{E_j}‖^{1/k} → 0`, with the `λ_j`
distinct. Fix `j` and let `q` be the Lagrange polynomial with `q(λ_j) = 1` and `q(λ_i) = 0` for
`i ≠ j`; then `1 − q = (z − λ_j) h` and `q = (z − λ_i) g_i` (`i ≠ j`) for polynomials `h`, `g_i`. With
the two-point polynomials `X_k`, `Y_k` of `ISP.SpecSep` (`X_k + Y_k = 1`), the estimates
`‖X_k(T)|_{E_i}‖ ≤ (8K)^k ‖g_i(T)‖^k ‖(T − λ_i)^k|_{E_i}‖` and
`‖Y_k(T)|_{E_j}‖ ≤ (8K)^k ‖h(T)‖^k ‖(T − λ_j)^k|_{E_j}‖` show `X_k(T) w → 0` for `w ∈ E_i`, `i ≠ j`, and
`X_k(T) w → w` for `w ∈ E_j`. If `M` is closed and `T`-invariant and `v = ∑_i v_i ∈ M` with
`v_i ∈ E_i`, then `X_k(T) v ∈ M` and `X_k(T) v → v_j`, so `v_j ∈ M ∩ E_j`; hence
`M = ∑_j (M ∩ E_j)`. (Closedness and invariance of the `E_j` and the independence of the sum are not
needed for this argument.)
-/

namespace ISP

open scoped InnerProductSpace
open Polynomial Filter Topology

universe u

namespace SpecSep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Polynomials in `T` converging to the identity on `E_j` and to `0` on the other `E_i`. -/
theorem exists_approx {r : ℕ} (T : E →L[ℂ] E) (Es : Fin r → Submodule ℂ E) (lam : Fin r → ℂ)
    (hinj : Function.Injective lam)
    (hdec : ∀ j, Tendsto (fun k : ℕ =>
      ‖((T - lam j • (1 : E →L[ℂ] E)) ^ k) ∘L (Es j).subtypeL‖ ^ (1 / (k : ℝ))) atTop (𝓝 0))
    (j : Fin r) :
    ∃ X : ℕ → ℂ[X], (∀ w ∈ Es j, Tendsto (fun k => aeval T (X k) w) atTop (𝓝 w)) ∧
      ∀ i, i ≠ j → ∀ w ∈ Es i, Tendsto (fun k => aeval T (X k) w) atTop (𝓝 0) := by
  obtain ⟨q, hq_self, hq_other⟩ : ∃ q : ℂ[X], q.eval (lam j) = 1 ∧ ∀ i, i ≠ j → q.eval (lam i) = 0 :=
    ⟨Lagrange.basis Finset.univ lam j, Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ j),
      fun i hij => Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)⟩
  obtain ⟨hj, hhj⟩ : ∃ h : ℂ[X], (X - C (lam j)) * h = 1 - q := by
    refine ⟨_, mul_divByMonic_eq_iff_isRoot.2 ?_⟩
    show eval (lam j) (1 - q) = 0
    rw [eval_sub, eval_one, hq_self, sub_self]
  have hgi : ∀ i, i ≠ j → ∃ g : ℂ[X], (X - C (lam i)) * g = q := fun i hij => by
    refine ⟨_, mul_divByMonic_eq_iff_isRoot.2 ?_⟩
    show eval (lam i) q = 0
    exact hq_other i hij
  have hlin : ∀ c : ℂ, aeval T (X - C c) = T - c • (1 : E →L[ℂ] E) := fun c => by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  -- the powers of `U = (1 − q)(T)` and `W = q(T)`
  have hUpow : ∀ k : ℕ, (aeval T (1 - q)) ^ k =
      (aeval T hj) ^ k * (T - lam j • (1 : E →L[ℂ] E)) ^ k := by
    intro k
    calc (aeval T (1 - q)) ^ k = aeval T ((1 - q) ^ k) := (map_pow _ _ _).symm
      _ = aeval T (hj ^ k * (X - C (lam j)) ^ k) := by
          rw [← hhj, mul_pow, mul_comm]
      _ = (aeval T hj) ^ k * (T - lam j • (1 : E →L[ℂ] E)) ^ k := by
          rw [map_mul, map_pow, map_pow, hlin]
  have hWpow : ∀ i, i ≠ j → ∃ g : ℂ[X], ∀ k : ℕ, (aeval T q) ^ k =
      (aeval T g) ^ k * (T - lam i • (1 : E →L[ℂ] E)) ^ k := by
    intro i hij
    obtain ⟨g, hg⟩ := hgi i hij
    refine ⟨g, fun k => ?_⟩
    calc (aeval T q) ^ k = aeval T (q ^ k) := (map_pow _ _ _).symm
      _ = aeval T (g ^ k * (X - C (lam i)) ^ k) := by
          rw [← hg, mul_pow, mul_comm]
      _ = (aeval T g) ^ k * (T - lam i • (1 : E →L[ℂ] E)) ^ k := by
          rw [map_mul, map_pow, map_pow, hlin]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ‖aeval T (1 - q)‖ + ‖aeval T q‖ + 1 := ⟨_, rfl⟩
  have hUK : ‖aeval T (1 - q)‖ ≤ K := by
    rw [hKdef]
    linarith [norm_nonneg (aeval T q)]
  have hWK : ‖aeval T q‖ ≤ K := by
    rw [hKdef]
    linarith [norm_nonneg (aeval T (1 - q))]
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    linarith [norm_nonneg (aeval T q), norm_nonneg (aeval T (1 - q))]
  have h8K : (0 : ℝ) ≤ 8 * K := by linarith
  refine ⟨fun k => xpoly q k, fun w hw => ?_, fun i hij w hw => ?_⟩
  · -- convergence to the identity on `E_j`
    have hdecU := decay_transfer (T - lam j • (1 : E →L[ℂ] E)) (aeval T hj) (aeval T (1 - q))
      (Es j).subtypeL hUpow (hdec j) h8K
    have hY : Tendsto (fun k => ‖aeval T (ypoly q k) ∘L (Es j).subtypeL‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => norm_nonneg (aeval T (ypoly q k) ∘L (Es j).subtypeL))
        (fun k => ?_) hdecU
      rw [aeval_ypoly]
      exact norm_ysum_comp_le _ _ _ hK1 hUK hWK k
    have hY' : Tendsto (fun k => ‖aeval T (ypoly q k) ∘L (Es j).subtypeL‖ * ‖w‖) atTop (𝓝 0) := by
      simpa using hY.mul_const ‖w‖
    have hYw : Tendsto (fun k => aeval T (ypoly q k) w) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (aeval T (ypoly q k) ∘L (Es j).subtypeL).le_opNorm ⟨w, hw⟩) hY'
    have heq : (fun k => w - aeval T (ypoly q k) w) =ᶠ[atTop] fun k => aeval T (xpoly q k) w := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have h1 : aeval T (xpoly q k) + aeval T (ypoly q k) = 1 := by
        rw [← map_add, xpoly_add_ypoly q hk, map_one]
      have h2 : aeval T (xpoly q k) w + aeval T (ypoly q k) w = w := by
        simpa using congrArg (fun A : E →L[ℂ] E => A w) h1
      exact (eq_sub_of_add_eq h2).symm
    have h3 := (tendsto_const_nhds (x := w)).sub hYw
    rw [sub_zero] at h3
    exact h3.congr' heq
  · -- convergence to `0` on `E_i`, `i ≠ j`
    obtain ⟨g, hg⟩ := hWpow i hij
    have hdecW := decay_transfer (T - lam i • (1 : E →L[ℂ] E)) (aeval T g) (aeval T q)
      (Es i).subtypeL hg (hdec i) h8K
    have hX : Tendsto (fun k => ‖aeval T (xpoly q k) ∘L (Es i).subtypeL‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => norm_nonneg (aeval T (xpoly q k) ∘L (Es i).subtypeL))
        (fun k => ?_) hdecW
      rw [aeval_xpoly]
      exact norm_xsum_comp_le _ _ _ hK1 hUK hWK k
    have hX' : Tendsto (fun k => ‖aeval T (xpoly q k) ∘L (Es i).subtypeL‖ * ‖w‖) atTop (𝓝 0) := by
      simpa using hX.mul_const ‖w‖
    exact squeeze_zero_norm (fun k => (aeval T (xpoly q k) ∘L (Es i).subtypeL).le_opNorm ⟨w, hw⟩) hX'

end SpecSep

/-- **Spectral separation**: every closed `T`-invariant subspace is the sum of its intersections with
the spectral summands `E_j`. -/
theorem spec_sep : stmt_spec_sep.{u} := by
  intro E _ _ _ T r Es lam _ _ _ htop hinj hdec M hM
  have hT : T ∈ SpecSep.invSub M := hM.2
  have hadj : Algebra.adjoin ℂ {T} ≤ SpecSep.invSub M :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hT)
  have hmem : ∀ p : ℂ[X], ∀ v ∈ M, aeval T p v ∈ M := fun p =>
    hadj (Polynomial.aeval_mem_adjoin_singleton ℂ T)
  apply le_antisymm
  · intro v hv
    have hv' : v ∈ ⨆ j, Es j := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨f, hf, hfv⟩ := (Submodule.mem_iSup_iff_exists_finsupp Es v).1 hv'
    have hfv' : ∑ i, f i = v := by
      rw [← hfv, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [← hfv'] at hv ⊢
    refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨?_, hf j⟩
    obtain ⟨X, hXj, hXi⟩ := SpecSep.exists_approx T Es lam hinj hdec j
    have h1 : Tendsto (fun k => ∑ i, aeval T (X k) (f i)) atTop
        (𝓝 (∑ i, if i = j then f i else 0)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact hXj (f i) (by rw [← hij]; exact hf i)
      · rw [ite_eq_right hij]
        exact hXi i hij (f i) (hf i)
    have e1 : (∑ i, if i = j then f i else 0) = f j := by simp
    rw [e1] at h1
    have htend : Tendsto (fun k => aeval T (X k) (∑ i, f i)) atTop (𝓝 (f j)) :=
      h1.congr fun k => (map_sum _ _ _).symm
    exact hM.1.mem_of_tendsto htend (Eventually.of_forall fun k => hmem (X k) _ hv)
  · exact iSup_le fun j => inf_le_left

end ISP
