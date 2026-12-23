import FinInv.ThmBSuff0
import FinInv.ThmBFinB

/-!
# Theorem B, sufficiency: a chain of `ω`-covers is `LatL` of a Jordan block

`jordan_hyp : JordanHyp`. Let `L` be a chain with `n + 1 ≥ 2` elements, all of whose covers are `ω`-covers. On
`ℂⁿ` with the standard basis `e_0, …, e_{n-1}`, let `N e_i = e_{i-1}`, `N e_0 = 0`, and `S = ω + N`.
* `N^n = 0`, and `e_j ∈ ker N^{j+1} ∖ ker N^j`, so `0 = ker N^0 < ker N^1 < ⋯ < ker N^n = ℂⁿ`; the dimensions
  increase strictly from `0` to at most `n`, so `dim ker N = 1`.
* `σ(S) = {ω}`: an eigenvector `v` of `S` for `μ` has `N v = (μ − ω) v`, and `N^n = 0`; and `S e_0 = ω e_0`.
* Every `S`-invariant subspace `U` is `ker N^{dim U}` (`ThmBFin.eq_ker_pow`), so `j ↦ ker N^j` is an order
  isomorphism of `{0, …, n}` onto `Lat S`, and `L ≅ {0, …, n}`.
* Every cover of `Lat S` is a one-dimensional gap `W ⊖ U` with `(S − ω)W ⊆ U` (`ThmBFin.cover_label`), and `ω` is
  the only such scalar, so its label is `ω`.
-/

namespace FinInv
namespace ThmBSuffF

open Module ISP ThmBFin

section Label

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]

/-- If `σ(T) = {ω}` on a finite-dimensional space, every cover of `Lat T` has the label `ω`. -/
theorem gapLabel_of_cover {T : H →L[ℂ] H} {ω : ℂ} (hω : spectrum ℂ T = {ω}) {U W : Submodule ℂ H}
    (hU : U ∈ Lat T) (hW : W ∈ Lat T) (hlt : U < W) (hcov : ∀ V ∈ Lat T, U < V → ¬ V < W) :
    IsGapLabel T U W (ω : WithTop ℂ) := by
  obtain ⟨h1, h2⟩ := cover_label T hω hU hW hlt hcov
  intro μ
  constructor
  · intro h
    have hμ : ω = μ := WithTop.coe_injective h
    subst hμ
    exact ⟨h1, h2⟩
  · rintro ⟨-, hμ⟩
    obtain ⟨w, hwW, hwU⟩ := IsConcreteLE.exists_of_lt hlt
    have hd : (ω - μ) • w ∈ U := by
      have h3 := U.sub_mem (hμ w hwW) (h2 w hwW)
      have e : (ω - μ) • w = T w - μ • w - (T w - ω • w) := by
        rw [sub_smul]
        abel
      rw [e]
      exact h3
    by_contra hne
    have hne' : ω - μ ≠ 0 := fun h => hne (congrArg (fun z : ℂ => (z : WithTop ℂ)) (sub_eq_zero.1 h))
    apply hwU
    have h4 := U.smul_mem (ω - μ)⁻¹ hd
    rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at h4

end Label

section Jordan

variable (n : ℕ)

/-- The standard basis of `ℂⁿ`. -/
noncomputable def bE : Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

/-- `e_i ↦ e_{i-1}` for `i > 0`, `e_0 ↦ 0`. -/
noncomputable def shiftVec (i : Fin n) : EuclideanSpace ℂ (Fin n) :=
  if 0 < (i : ℕ) then bE n ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0

/-- The nilpotent shift `N`. -/
noncomputable def shiftL : Module.End ℂ (EuclideanSpace ℂ (Fin n)) := (bE n).constr ℂ (shiftVec n)

/-- The Jordan block `S = ω + N`. -/
noncomputable def jordanS (ω : ℂ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap ((ω • 1 : Module.End ℂ (EuclideanSpace ℂ (Fin n))) + shiftL n)

theorem shiftL_basis_pos (i : Fin n) (h : 0 < (i : ℕ)) :
    shiftL n (bE n i) = bE n ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  rw [shiftL, Basis.constr_basis]
  simp [shiftVec, h]

theorem shiftL_basis_zero (i : Fin n) (h : (i : ℕ) = 0) : shiftL n (bE n i) = 0 := by
  rw [shiftL, Basis.constr_basis]
  simp [shiftVec, h]

theorem nOp_jordanS (ω : ℂ) (x : EuclideanSpace ℂ (Fin n)) : nOp (jordanS n ω) ω x = shiftL n x := by
  rw [nOp_apply]
  simp [jordanS]

theorem shiftL_pow_basis (j : ℕ) (i : Fin n) (h : j ≤ (i : ℕ)) :
    (shiftL n ^ j) (bE n i) = bE n ⟨(i : ℕ) - j, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, shiftL_basis_pos n i (by omega),
      ih ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (by dsimp only; omega)]
    congr 1
    ext
    dsimp only
    omega

theorem shiftL_pow_basis_self (i : Fin n) : (shiftL n ^ ((i : ℕ) + 1)) (bE n i) = 0 := by
  rw [pow_succ', Module.End.mul_apply, shiftL_pow_basis n _ i le_rfl]
  exact shiftL_basis_zero n _ (by simp only [Nat.sub_self])

theorem shiftL_pow_n : shiftL n ^ n = 0 := by
  apply (bE n).ext
  intro i
  have hi := i.isLt
  have hpow : shiftL n ^ n = shiftL n ^ (n - ((i : ℕ) + 1)) * shiftL n ^ ((i : ℕ) + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, Module.End.mul_apply, shiftL_pow_basis_self, map_zero, LinearMap.zero_apply]

theorem shiftL_nil (x : EuclideanSpace ℂ (Fin n)) : ∃ k : ℕ, (shiftL n ^ k) x = 0 :=
  ⟨n, by rw [shiftL_pow_n, LinearMap.zero_apply]⟩

theorem ker_lt_ker (j : ℕ) (hj : j < n) :
    LinearMap.ker (shiftL n ^ j) < LinearMap.ker (shiftL n ^ (j + 1)) := by
  refine lt_of_le_of_ne (ker_pow_mono _ (Nat.le_succ j)) fun h => ?_
  have h1 : bE n ⟨j, hj⟩ ∈ LinearMap.ker (shiftL n ^ (j + 1)) :=
    LinearMap.mem_ker.2 (shiftL_pow_basis_self n ⟨j, hj⟩)
  rw [← h, LinearMap.mem_ker, shiftL_pow_basis n j ⟨j, hj⟩ le_rfl] at h1
  exact (bE n).ne_zero _ h1

theorem finrank_ker_shiftL (hn : 0 < n) : finrank ℂ (LinearMap.ker (shiftL n)) ≤ 1 := by
  have hstep : ∀ k, k + 1 ≤ n → finrank ℂ (LinearMap.ker (shiftL n ^ 1)) + k ≤
      finrank ℂ (LinearMap.ker (shiftL n ^ (k + 1))) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := Submodule.finrank_lt_finrank_of_lt (ker_lt_ker n (k + 1) (by omega))
      omega
  have h3 := hstep (n - 1) (by omega)
  have h4 : finrank ℂ (LinearMap.ker (shiftL n ^ (n - 1 + 1))) ≤ n :=
    (Submodule.finrank_le _).trans finrank_euclideanSpace_fin.le
  rw [pow_one] at h3
  omega

theorem jordan_inv (ω : ℂ) {U : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hU : U ∈ Lat (jordanS n ω)) :
    ∀ x ∈ U, shiftL n x ∈ U := fun x hx => by
  rw [← nOp_jordanS n ω]
  exact nOp_mem hU.2 ω x hx

theorem ker_mem_lat (ω : ℂ) (j : ℕ) : LinearMap.ker (shiftL n ^ j) ∈ Lat (jordanS n ω) := by
  rw [mem_lat_iff]
  intro x hx
  have hS : jordanS n ω x = ω • x + shiftL n x := by
    have h := nOp_jordanS n ω x
    rw [nOp_apply] at h
    rw [← h]
    abel
  rw [hS]
  refine Submodule.add_mem _ (Submodule.smul_mem _ ω hx) ?_
  rw [LinearMap.mem_ker] at hx ⊢
  calc (shiftL n ^ j) (shiftL n x) = (shiftL n ^ j * shiftL n) x := (Module.End.mul_apply _ _ _).symm
    _ = (shiftL n * shiftL n ^ j) x := by rw [← pow_succ, pow_succ']
    _ = shiftL n ((shiftL n ^ j) x) := Module.End.mul_apply _ _ _
    _ = 0 := by rw [hx, map_zero]

/-- `j ↦ ker N^j` as a map into `Lat S`. -/
noncomputable def kerLat (ω : ℂ) (j : Fin (n + 1)) : ↥(Lat (jordanS n ω)) :=
  ⟨LinearMap.ker (shiftL n ^ (j : ℕ)), ker_mem_lat n ω j⟩

theorem kerLat_le_iff (ω : ℂ) (i j : Fin (n + 1)) : kerLat n ω i ≤ kerLat n ω j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hij
    have hji : (j : ℕ) < i := Fin.lt_def.1 (not_le.1 hij)
    have hjn : (j : ℕ) < n := by omega
    have h1 : bE n ⟨j, hjn⟩ ∈ LinearMap.ker (shiftL n ^ (i : ℕ)) :=
      ker_pow_mono (shiftL n) (show (j : ℕ) + 1 ≤ i by omega)
        (LinearMap.mem_ker.2 (shiftL_pow_basis_self n ⟨j, hjn⟩))
    have h2 : bE n ⟨j, hjn⟩ ∈ LinearMap.ker (shiftL n ^ (j : ℕ)) := h h1
    rw [LinearMap.mem_ker, shiftL_pow_basis n (j : ℕ) ⟨j, hjn⟩ le_rfl] at h2
    exact (bE n).ne_zero _ h2
  · intro h
    exact ker_pow_mono (shiftL n) h

theorem kerLat_surj (hn : 0 < n) (ω : ℂ) : Function.Surjective (kerLat n ω) := by
  rintro ⟨U, hU⟩
  have hU' := eq_ker_pow (shiftL n) (shiftL_nil n) (finrank_ker_shiftL n hn) U (jordan_inv n ω hU)
  have hle : finrank ℂ U ≤ n := (Submodule.finrank_le U).trans finrank_euclideanSpace_fin.le
  exact ⟨⟨finrank ℂ U, by omega⟩, Subtype.ext hU'.symm⟩

theorem spectrum_jordanS (hn : 0 < n) (ω : ℂ) : spectrum ℂ (jordanS n ω) = {ω} := by
  rw [ContinuousLinearMap.spectrum_eq]
  ext μ
  rw [Set.mem_singleton_iff, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hSv : jordanS n ω v = μ • v := Module.End.mem_eigenspace_iff.1 hv.1
    have hNv : shiftL n v = (μ - ω) • v := by
      rw [← nOp_jordanS n ω, nOp_apply, hSv, sub_smul]
    have hpow : ∀ k : ℕ, (shiftL n ^ k) v = (μ - ω) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' (shiftL n) k, Module.End.mul_apply, ih, map_smul, hNv, smul_smul, ← pow_succ (μ - ω) k]
    have h0 := hpow n
    rw [shiftL_pow_n, LinearMap.zero_apply] at h0
    rcases smul_eq_zero.1 h0.symm with h | h
    · exact sub_eq_zero.1 ((pow_eq_zero_iff (by omega)).1 h)
    · exact absurd h hv.2
  · intro h
    rw [h]
    have hb : jordanS n ω (bE n ⟨0, hn⟩) = ω • bE n ⟨0, hn⟩ := by
      have h1 := nOp_jordanS n ω (bE n ⟨0, hn⟩)
      rw [nOp_apply, shiftL_basis_zero n _ rfl, sub_eq_zero] at h1
      exact h1
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hb, (bE n).ne_zero _⟩

end Jordan

/-- A finite chain is order isomorphic to `{0, …, k − 1}`. -/
theorem chain_iso {L : Type} [Lattice L] [Fintype L] (htot : ∀ x y : L, x ≤ y ∨ y ≤ x) {k : ℕ}
    (hk : Fintype.card L = k) : ∃ ψ : L → Fin k, Function.Surjective ψ ∧ ∀ a b, ψ a ≤ ψ b ↔ a ≤ b := by
  classical
  have : @Std.Total L (· ≤ ·) := ⟨htot⟩
  let lo : LinearOrder L := Lattice.toLinearOrder L
  let i := @Fintype.orderIsoFinOfCardEq L lo _ k hk
  exact ⟨i.symm, i.symm.surjective, fun a b => i.symm.le_iff_le⟩

end ThmBSuffF

namespace ThmB

open ISP ThmBSuffF

/-- **A chain of `ω`-covers is `LatL` of a Jordan block** (with at least two elements): the operator `ω + N` on
`ℂⁿ`, `N` the nilpotent shift, `n + 1` the number of elements. -/
theorem jordan_hyp : JordanHyp := by
  intro ω L _ _ _ t htot hnt hcov
  have h1 := Fintype.one_lt_card (α := L)
  obtain ⟨ψ, hψs, hψ⟩ := chain_iso htot (k := Fintype.card L - 1 + 1) (by omega)
  have hn0 : 0 < Fintype.card L - 1 := by omega
  have hle : ∀ a b, kerLat _ ω (ψ a) ≤ kerLat _ ω (ψ b) ↔ a ≤ b := fun a b =>
    (kerLat_le_iff _ ω _ _).trans (hψ a b)
  have hsurj : Function.Surjective fun a => kerLat _ ω (ψ a) := (kerLat_surj _ hn0 ω).comp hψs
  let e : L ≃o ↥(Lat (jordanS (Fintype.card L - 1) ω)) :=
    OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun a => kerLat _ ω (ψ a)) hle) hsurj
  refine ⟨EuclideanSpace ℂ (Fin (Fintype.card L - 1)), inferInstance, inferInstance, inferInstance, inferInstance,
    jordanS _ ω, spectrum_jordanS _ hn0 ω, e, fun x y hxy => ?_⟩
  rw [hcov x y hxy]
  have hc : e x ⋖ e y := (apply_covBy_apply_iff e).2 hxy
  exact gapLabel_of_cover (spectrum_jordanS _ hn0 ω) (e x).2 (e y).2 hc.lt fun V hV h2 h3 =>
    hc.2 (show e x < (⟨V, hV⟩ : ↥(Lat (jordanS (Fintype.card L - 1) ω))) from h2)
      (show (⟨V, hV⟩ : ↥(Lat (jordanS (Fintype.card L - 1) ω))) < e y from h3)

end ThmB
end FinInv
