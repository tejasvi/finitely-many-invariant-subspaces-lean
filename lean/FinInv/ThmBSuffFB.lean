import FinInv.ThmBSuffFA
import FinInv.ThmBSplit
import FinInv.ThmBA

/-!
# The Riesz decomposition in finite dimension, splitting off one eigenvalue

`riesz_split_fd`: let `T` act on a finite-dimensional Hilbert space and `ω₀ ∈ σ(T)`. With `N = T − ω₀`, Fitting's
lemma gives `k ≥ 1` with `H = ker N^k ⊕ ran N^k`; both summands are `T`-invariant. The projection `P` onto `ker N^k`
along `ran N^k` is idempotent and commutes with `T`.
* On `ran P = ker N^k` the restriction of `T` has spectrum `{ω₀}`: an eigenvector `v ∈ ker N^k` for `μ` has
  `0 = N^k v = (μ − ω₀)^k v`, and an eigenvector of `T` for `ω₀` lies in `ker N`.
* On `ker P = ran N^k` the restriction has spectrum `σ(T) ∖ {ω₀}`: an eigenvector for `ω₀` would lie in
  `ker N^k ∩ ran N^k = 0`, and for an eigenvector `v` of `T` for `μ ≠ ω₀`, `v − Pv ∈ ran N^k` is an eigenvector,
  nonzero since otherwise `v ∈ ker N^k` and `μ = ω₀`.
-/

namespace FinInv
namespace ThmBSuffF

open Module ISP ThmBFin

/-- In finite dimension, the spectrum consists of the eigenvalues. -/
theorem mem_spectrum_iff_eig {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] (A : V →L[ℂ] V) (μ : ℂ) : μ ∈ spectrum ℂ A ↔ ∃ v, v ≠ 0 ∧ A v = μ • v := by
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.1 hv.1⟩
  · rintro ⟨v, hv, hAv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hAv, hv⟩

section Split

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem nOp_comm (T : H →L[ℂ] H) (ω : ℂ) (x : H) : nOp T ω (T x) = T (nOp T ω x) := by
  rw [nOp_apply, nOp_apply, map_sub, map_smul]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem nOp_pow_comm (T : H →L[ℂ] H) (ω : ℂ) (j : ℕ) (x : H) :
    (nOp T ω ^ j) (T x) = T ((nOp T ω ^ j) x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, nOp_comm]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- An eigenvector of `T` in `ker (T − ω₀)^k`, `k ≥ 1`, has the eigenvalue `ω₀`. -/
theorem eig_of_mem_ker (T : H →L[ℂ] H) {ω₀ μ : ℂ} {k : ℕ} (hk : 1 ≤ k) {v : H} (hv : v ≠ 0)
    (hTv : T v = μ • v) (hvk : v ∈ LinearMap.ker (nOp T ω₀ ^ k)) : μ = ω₀ := by
  have hNv : nOp T ω₀ v = (μ - ω₀) • v := by rw [nOp_apply, hTv, sub_smul]
  have hpow : ∀ j : ℕ, (nOp T ω₀ ^ j) v = (μ - ω₀) ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' (nOp T ω₀) j, Module.End.mul_apply, ih, map_smul, hNv, smul_smul, ← pow_succ (μ - ω₀) j]
  have h0 := hpow k
  rw [LinearMap.mem_ker.1 hvk] at h0
  rcases smul_eq_zero.1 h0.symm with h | h
  · exact sub_eq_zero.1 ((pow_eq_zero_iff (by omega)).1 h)
  · exact absurd h hv

/-- The splitting along a `T`-invariant complementary pair `ker N^k ⊕ ran N^k`. -/
theorem split_aux (T : H →L[ℂ] H) {ω₀ : ℂ} (hω₀ : ω₀ ∈ spectrum ℂ T) {k : ℕ} (hk1 : 1 ≤ k)
    (hc : IsCompl (LinearMap.ker (nOp T ω₀ ^ k)) (LinearMap.range (nOp T ω₀ ^ k))) :
    ∃ P : H →L[ℂ] H, P * P = P ∧ P * T = T * P ∧
      (∃ T₁ : ↥(LinearMap.range (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.range (P : H →ₗ[ℂ] H)),
        (∀ x, (T₁ x : H) = T (x : H)) ∧ spectrum ℂ T₁ = {ω₀}) ∧
      ∃ T₂ : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.ker (P : H →ₗ[ℂ] H)),
        (∀ x, (T₂ x : H) = T (x : H)) ∧ spectrum ℂ T₂ = spectrum ℂ T \ {ω₀} := by
  -- the invariant summands
  have hinv₁ : ∀ x ∈ LinearMap.ker (nOp T ω₀ ^ k), T x ∈ LinearMap.ker (nOp T ω₀ ^ k) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [nOp_pow_comm, hx, map_zero]
  have hinv₂ : ∀ x ∈ LinearMap.range (nOp T ω₀ ^ k), T x ∈ LinearMap.range (nOp T ω₀ ^ k) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨T y, nOp_pow_comm T ω₀ k y⟩
  -- the projection
  let P₀ : Module.End ℂ H := (LinearMap.ker (nOp T ω₀ ^ k)).projection (LinearMap.range (nOp T ω₀ ^ k)) hc
  let P : H →L[ℂ] H := LinearMap.toContinuousLinearMap P₀
  have hPcoe : (P : H →ₗ[ℂ] H) = P₀ := rfl
  have hrange : LinearMap.range (P : H →ₗ[ℂ] H) = LinearMap.ker (nOp T ω₀ ^ k) := by
    rw [hPcoe]
    exact Submodule.range_projection hc
  have hker : LinearMap.ker (P : H →ₗ[ℂ] H) = LinearMap.range (nOp T ω₀ ^ k) := by
    rw [hPcoe]
    exact Submodule.ker_projection hc
  have hPT : ∀ x, P₀ (T x) = T (P₀ x) := by
    intro x
    have h1 : T (P₀ x) ∈ LinearMap.ker (nOp T ω₀ ^ k) := hinv₁ _ (Submodule.projection_apply_mem hc x)
    have h2 : T (x - P₀ x) ∈ LinearMap.range (nOp T ω₀ ^ k) := hinv₂ _ (Submodule.sub_projection_mem hc x)
    have h3 : T x = T (P₀ x) + T (x - P₀ x) := by rw [← map_add, add_sub_cancel]
    rw [h3, map_add, Submodule.projection_apply_of_mem_left hc h1,
      Submodule.projection_apply_of_mem_right hc h2, add_zero]
  have hPP : P * P = P := by
    ext x
    show P₀ (P₀ x) = P₀ x
    exact LinearMap.congr_fun (Submodule.isIdempotentElem_projection hc) x
  have hPT' : P * T = T * P := by
    ext x
    exact hPT x
  have : CompleteSpace ↥(LinearMap.range (P : H →ₗ[ℂ] H)) := ThmB.completeSpace_range hPP
  have : CompleteSpace ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) := ThmB.completeSpace_ker P
  -- the restrictions
  have hinvR : ∀ y ∈ LinearMap.range (P : H →ₗ[ℂ] H), T y ∈ LinearMap.range (P : H →ₗ[ℂ] H) := by
    rw [hrange]
    exact hinv₁
  have hinvK : ∀ y ∈ LinearMap.ker (P : H →ₗ[ℂ] H), T y ∈ LinearMap.ker (P : H →ₗ[ℂ] H) := by
    rw [hker]
    exact hinv₂
  let T₁ : ↥(LinearMap.range (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.range (P : H →ₗ[ℂ] H)) :=
    (T.comp (LinearMap.range (P : H →ₗ[ℂ] H)).subtypeL).codRestrict _ fun x => hinvR x x.2
  let T₂ : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) :=
    (T.comp (LinearMap.ker (P : H →ₗ[ℂ] H)).subtypeL).codRestrict _ fun x => hinvK x x.2
  have hT₁ : ∀ x, (T₁ x : H) = T (x : H) := fun x => rfl
  have hT₂ : ∀ x, (T₂ x : H) = T (x : H) := fun x => rfl
  refine ⟨P, hPP, hPT', ⟨T₁, hT₁, ?_⟩, T₂, hT₂, ?_⟩
  · ext μ
    rw [Set.mem_singleton_iff, mem_spectrum_iff_eig]
    constructor
    · rintro ⟨u, hu, hTu⟩
      have hu' : (u : H) ≠ 0 := fun h => hu (Subtype.ext h)
      have hTu' : T u = μ • (u : H) := by rw [← hT₁, hTu, Submodule.coe_smul]
      have hmem : (u : H) ∈ LinearMap.ker (nOp T ω₀ ^ k) := by
        rw [← hrange]
        exact u.2
      exact eig_of_mem_ker T hk1 hu' hTu' hmem
    · intro h
      rw [h]
      obtain ⟨v, hv, hTv⟩ := (mem_spectrum_iff_eig T ω₀).1 hω₀
      have hNv : nOp T ω₀ v = 0 := by rw [nOp_apply, hTv, sub_self]
      have hmem : v ∈ LinearMap.range (P : H →ₗ[ℂ] H) := by
        rw [hrange, LinearMap.mem_ker]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
        rw [add_comm, pow_succ, Module.End.mul_apply, hNv, map_zero]
      refine ⟨⟨v, hmem⟩, fun h0 => hv (congrArg Subtype.val h0), Subtype.ext ?_⟩
      rw [hT₁]
      exact hTv
  · ext μ
    rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_spectrum_iff_eig, mem_spectrum_iff_eig]
    constructor
    · rintro ⟨u, hu, hTu⟩
      have hu' : (u : H) ≠ 0 := fun h => hu (Subtype.ext h)
      have hTu' : T u = μ • (u : H) := by rw [← hT₂, hTu, Submodule.coe_smul]
      refine ⟨⟨u, hu', hTu'⟩, fun hμ => hu' ?_⟩
      have h1 : (u : H) ∈ LinearMap.range (nOp T ω₀ ^ k) := by
        rw [← hker]
        exact u.2
      have h2 : (u : H) ∈ LinearMap.ker (nOp T ω₀ ^ k) := by
        rw [LinearMap.mem_ker]
        have hNu : nOp T ω₀ u = 0 := by rw [nOp_apply, hTu', hμ, sub_self]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
        rw [add_comm, pow_succ, Module.End.mul_apply, hNu, map_zero]
      exact (Submodule.disjoint_def.1 hc.disjoint) _ h2 h1
    · rintro ⟨⟨v, hv, hTv⟩, hμ⟩
      have hb : v - P₀ v ∈ LinearMap.ker (P : H →ₗ[ℂ] H) := by
        rw [hker]
        exact Submodule.sub_projection_mem hc v
      have hTb : T (v - P₀ v) = μ • (v - P₀ v) := by
        rw [map_sub, ← hPT, hTv, map_smul, smul_sub]
      have hb0 : v - P₀ v ≠ 0 := by
        intro h0
        have hvP : v = P₀ v := sub_eq_zero.1 h0
        have hmem : v ∈ LinearMap.ker (nOp T ω₀ ^ k) := by
          rw [hvP]
          exact Submodule.projection_apply_mem hc v
        exact hμ (eig_of_mem_ker T hk1 hv hTv hmem)
      refine ⟨⟨v - P₀ v, hb⟩, fun h0 => hb0 (congrArg Subtype.val h0), Subtype.ext ?_⟩
      rw [hT₂]
      exact hTb

/-- **The Riesz decomposition in finite dimension**, splitting off one eigenvalue `ω₀ ∈ σ(T)`. -/
theorem riesz_split_fd (T : H →L[ℂ] H) {ω₀ : ℂ} (hω₀ : ω₀ ∈ spectrum ℂ T) :
    ∃ P : H →L[ℂ] H, P * P = P ∧ P * T = T * P ∧
      (∃ T₁ : ↥(LinearMap.range (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.range (P : H →ₗ[ℂ] H)),
        (∀ x, (T₁ x : H) = T (x : H)) ∧ spectrum ℂ T₁ = {ω₀}) ∧
      ∃ T₂ : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.ker (P : H →ₗ[ℂ] H)),
        (∀ x, (T₂ x : H) = T (x : H)) ∧ spectrum ℂ T₂ = spectrum ℂ T \ {ω₀} := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_isCompl_ker_pow_range_pow (nOp T ω₀))
  exact split_aux T hω₀ (k := k₀ + 1) (by omega) (hk₀ _ (by omega))

end Split

end ThmBSuffF
end FinInv
