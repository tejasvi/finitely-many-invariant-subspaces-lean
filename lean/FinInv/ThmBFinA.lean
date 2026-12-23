import FinInv.ThmB0

/-!
# Locally nilpotent operators with a kernel of dimension at most one

Let `N` be a linear operator on a finite-dimensional vector space `V` such that every vector is annihilated by a power
of `N`, and `dim ker N ≤ 1`.
* `dim N⁻¹(P) ≤ dim P + dim ker N` (`finrank_comap_le`), so `dim ker N^j ≤ j` (`finrank_ker_pow_le`).
* An `N`-invariant subspace `U` is annihilated by `N^{dim U}` (`pow_finrank_apply_eq_zero`): the restriction of `N`
  to `U` is nilpotent, so its characteristic polynomial is `X^{dim U}`.
* Hence `U = ker N^{dim U}` (`eq_ker_pow`), and any two `N`-invariant subspaces are comparable (`invariant_total`).
-/

namespace FinInv
namespace ThmBFin

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `dim N⁻¹(P) ≤ dim P + dim ker N`. -/
theorem finrank_comap_le (N : Module.End K V) (P : Submodule K V) :
    finrank K (P.comap N) ≤ finrank K P + finrank K (LinearMap.ker N) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (N.domRestrict (P.comap N))
  have h2 : finrank K (LinearMap.range (N.domRestrict (P.comap N))) ≤ finrank K P := by
    apply Submodule.finrank_mono
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
    exact x.2
  have h3 : finrank K (LinearMap.ker (N.domRestrict (P.comap N))) ≤ finrank K (LinearMap.ker N) := by
    rw [← Submodule.finrank_map_subtype_eq (P.comap N) (LinearMap.ker (N.domRestrict (P.comap N)))]
    apply Submodule.finrank_mono
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    rw [LinearMap.mem_ker] at hx ⊢
    exact hx
  omega

omit [FiniteDimensional K V] in
/-- `ker N^{j+1} = N⁻¹(ker N^j)`. -/
theorem ker_pow_succ (N : Module.End K V) (j : ℕ) :
    LinearMap.ker (N ^ (j + 1)) = (LinearMap.ker (N ^ j)).comap N := by
  rw [pow_succ, Module.End.mul_eq_comp, LinearMap.ker_comp]

/-- `dim ker N^j ≤ j` if `dim ker N ≤ 1`. -/
theorem finrank_ker_pow_le (N : Module.End K V) (hN : finrank K (LinearMap.ker N) ≤ 1) (j : ℕ) :
    finrank K (LinearMap.ker (N ^ j)) ≤ j := by
  induction j with
  | zero =>
    exact (by rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot] :
      finrank K (LinearMap.ker (N ^ 0)) = 0).le
  | succ j ih =>
    rw [ker_pow_succ]
    have := finrank_comap_le N (LinearMap.ker (N ^ j))
    omega

omit [FiniteDimensional K V] in
/-- `ker N^i ≤ ker N^j` for `i ≤ j`. -/
theorem ker_pow_mono (N : Module.End K V) {i j : ℕ} (hij : i ≤ j) :
    LinearMap.ker (N ^ i) ≤ LinearMap.ker (N ^ j) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]

/-- If every vector is annihilated by a power of `N` and `U` is `N`-invariant, then `N^{dim U}` annihilates `U`. -/
theorem pow_finrank_apply_eq_zero (N : Module.End K V) (hnil : ∀ x, ∃ k : ℕ, (N ^ k) x = 0)
    (U : Submodule K V) (hU : ∀ x ∈ U, N x ∈ U) : ∀ x ∈ U, (N ^ finrank K U) x = 0 := by
  have hpt : ∀ m : U, ∃ n : ℕ, ((N.restrict hU) ^ n) m = 0 := by
    intro m
    obtain ⟨k, hk⟩ := hnil m
    refine ⟨k, Subtype.ext ?_⟩
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply]
    simpa using hk
  have hchar : (N.restrict hU).charpoly = Polynomial.X ^ finrank K U :=
    ((LinearMap.charpoly_nilpotent_tfae (N.restrict hU)).out 3 2).1 hpt
  have hz : (N.restrict hU) ^ finrank K U = 0 := by
    rw [← @Polynomial.aeval_X_pow K, ← hchar, LinearMap.aeval_self_charpoly]
  intro x hx
  have h := congrArg Subtype.val (LinearMap.congr_fun hz ⟨x, hx⟩)
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply] at h
  simpa using h

/-- An `N`-invariant subspace `U` is `ker N^{dim U}`. -/
theorem eq_ker_pow (N : Module.End K V) (hnil : ∀ x, ∃ k : ℕ, (N ^ k) x = 0)
    (hN : finrank K (LinearMap.ker N) ≤ 1) (U : Submodule K V) (hU : ∀ x ∈ U, N x ∈ U) :
    U = LinearMap.ker (N ^ finrank K U) :=
  Submodule.eq_of_le_of_finrank_le (fun x hx => LinearMap.mem_ker.2 (pow_finrank_apply_eq_zero N hnil U hU x hx))
    (finrank_ker_pow_le N hN _)

/-- Any two `N`-invariant subspaces are comparable. -/
theorem invariant_total (N : Module.End K V) (hnil : ∀ x, ∃ k : ℕ, (N ^ k) x = 0)
    (hN : finrank K (LinearMap.ker N) ≤ 1) {U W : Submodule K V} (hU : ∀ x ∈ U, N x ∈ U)
    (hW : ∀ x ∈ W, N x ∈ W) : U ≤ W ∨ W ≤ U := by
  have h1 := eq_ker_pow N hnil hN U hU
  have h2 := eq_ker_pow N hnil hN W hW
  rcases le_total (finrank K U) (finrank K W) with h | h
  · exact Or.inl (h1.le.trans ((ker_pow_mono N h).trans h2.ge))
  · exact Or.inr (h2.le.trans ((ker_pow_mono N h).trans h1.ge))

end ThmBFin
end FinInv
