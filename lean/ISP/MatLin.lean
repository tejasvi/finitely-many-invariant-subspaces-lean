import Mathlib

/-!
# Invariant subspaces of an endomorphism with one-dimensional eigenspaces

Linear-algebra input for Proposition 2.2 (finite dimensions). For an endomorphism `f` of a
finite-dimensional vector space whose generalized eigenspaces `V_λ` (for `λ` in the range of an
injective family `lam`) span the space and whose eigenspaces have dimension at most one, the lattice
of `f`-invariant subspaces is order isomorphic to `∏_i Fin (dim V_{lam i} + 1)`.

* `ISP.Mat.chainIso`: the invariant subspaces inside `V_μ` are the kernels `ker (f - μ)^k`,
  `0 ≤ k ≤ dim V_μ`, a chain.
* `ISP.Mat.prodIso`: `M ↦ (M ⊓ V_{lam i})_i` is an order isomorphism onto the product.
* `ISP.Mat.gtIso`: the composite.
* `ISP.Mat.invtConj`: transport of invariant subspaces along a linear equivalence.
-/

namespace ISP

namespace Mat

open Module Module.End

/-- Componentwise order isomorphism of dependent products. -/
def piCongrRightIso {ι : Type*} {α β : ι → Type*} [∀ i, LE (α i)] [∀ i, LE (β i)]
    (e : ∀ i, α i ≃o β i) : ((i : ι) → α i) ≃o ((i : ι) → β i) where
  toFun a i := e i (a i)
  invFun b i := (e i).symm (b i)
  left_inv a := funext fun i => (e i).symm_apply_apply (a i)
  right_inv b := funext fun i => (e i).apply_symm_apply (b i)
  map_rel_iff' := by
    intro a b
    exact forall_congr' fun i => (e i).le_iff_le

section Chain

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `dim ker g^(k+1) ≤ dim ker g^k + dim ker g`. -/
lemma finrank_ker_pow_succ_le (g : End K V) (k : ℕ) :
    finrank K (LinearMap.ker (g ^ (k + 1))) ≤
      finrank K (LinearMap.ker (g ^ k)) + finrank K (LinearMap.ker g) := by
  have H := LinearMap.lift_rank_comap_le (f := g) (LinearMap.ker (g ^ k))
  simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
  have e : LinearMap.ker (g ^ (k + 1)) = (LinearMap.ker (g ^ k)).comap g := by
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.ker_comp]
  rw [e]
  exact_mod_cast H

variable (f : End K V) (μ : K)

/-- With a one-dimensional eigenspace, `dim ker (f - μ)^k ≤ k`. -/
lemma finrank_genEigenspace_le (hgeo : finrank K (f.eigenspace μ) ≤ 1) (k : ℕ) :
    finrank K (f.genEigenspace μ k) ≤ k := by
  rw [Module.End.eigenspace_def] at hgeo
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := finrank_ker_pow_succ_le (f - μ • 1) k
    rw [Module.End.genEigenspace_nat] at ih ⊢
    omega

/-- With a one-dimensional eigenspace, `dim ker (f - μ)^(k+j) ≤ dim ker (f - μ)^k + j`. -/
lemma finrank_genEigenspace_add_le (hgeo : finrank K (f.eigenspace μ) ≤ 1) (k j : ℕ) :
    finrank K (f.genEigenspace μ ((k + j : ℕ) : ℕ∞)) ≤ finrank K (f.genEigenspace μ k) + j := by
  rw [Module.End.eigenspace_def] at hgeo
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := finrank_ker_pow_succ_le (f - μ • 1) (k + j)
    have e2 : k + (j + 1) = k + j + 1 := by omega
    rw [e2, Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
    rw [Module.End.genEigenspace_nat, Module.End.genEigenspace_nat] at ih
    omega

/-- An invariant subspace inside `V_μ` is killed by `(f - μ)^(dim M)`. -/
lemma le_genEigenspace_finrank {M : Submodule K V} (hM : M ∈ f.invtSubmodule)
    (hle : M ≤ f.maxGenEigenspace μ) : M ≤ f.genEigenspace μ (finrank K M) := by
  have hM' : ∀ x ∈ M, f x ∈ M := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem f).mp hM
  have h1 := Submodule.inf_genEigenspace f M (k := ⊤) (μ := μ) hM'
  have h2 := Submodule.inf_genEigenspace f M (k := ((finrank K M : ℕ) : ℕ∞)) (μ := μ) hM'
  have h3 := Module.End.maxGenEigenspace_eq_genEigenspace_finrank (f.restrict hM') μ
  have h4 : M ⊓ f.genEigenspace μ ⊤ = M ⊓ f.genEigenspace μ (finrank K M) := by
    rw [h1, h2, ← h3]
  have h5 : M ⊓ f.genEigenspace μ ⊤ = M := inf_eq_left.mpr hle
  calc M = M ⊓ f.genEigenspace μ ⊤ := h5.symm
    _ = M ⊓ f.genEigenspace μ (finrank K M) := h4
    _ ≤ f.genEigenspace μ (finrank K M) := inf_le_right

/-- With a one-dimensional eigenspace, an invariant subspace `M ≤ V_μ` equals
`ker (f - μ)^(dim M)`. -/
lemma eq_genEigenspace_finrank (hgeo : finrank K (f.eigenspace μ) ≤ 1) {M : Submodule K V}
    (hM : M ∈ f.invtSubmodule) (hle : M ≤ f.maxGenEigenspace μ) :
    M = f.genEigenspace μ (finrank K M) :=
  Submodule.eq_of_le_of_finrank_le (le_genEigenspace_finrank f μ hM hle)
    (finrank_genEigenspace_le f μ hgeo _)

/-- With a one-dimensional eigenspace, `dim ker (f - μ)^k = k` for `k ≤ dim V_μ`. -/
lemma finrank_genEigenspace_eq (hgeo : finrank K (f.eigenspace μ) ≤ 1) {k : ℕ}
    (hk : k ≤ finrank K (f.maxGenEigenspace μ)) :
    finrank K (f.genEigenspace μ k) = k := by
  have hV := eq_genEigenspace_finrank f μ hgeo (M := f.maxGenEigenspace μ)
    (Module.End.genEigenspace_mem_invtSubmodule f μ ⊤) le_rfl
  have h0 : finrank K (f.genEigenspace μ (finrank K (f.maxGenEigenspace μ))) =
      finrank K (f.maxGenEigenspace μ) := by
    rw [← hV]
  have h1 := finrank_genEigenspace_add_le f μ hgeo k (finrank K (f.maxGenEigenspace μ) - k)
  rw [Nat.add_sub_cancel' hk, h0] at h1
  have h2 := finrank_genEigenspace_le f μ hgeo k
  omega

/-- The invariant subspaces contained in `V_μ`. -/
abbrev Blk : Type _ :=
  {M : Submodule K V // M ∈ f.invtSubmodule ∧ M ≤ f.maxGenEigenspace μ}

/-- With a one-dimensional eigenspace, the invariant subspaces in `V_μ` form a chain of length
`dim V_μ`. -/
noncomputable def chainIso (hgeo : finrank K (f.eigenspace μ) ≤ 1) :
    Blk f μ ≃o Fin (finrank K (f.maxGenEigenspace μ) + 1) where
  toFun M := ⟨finrank K M.1, Nat.lt_succ_of_le (Submodule.finrank_mono M.2.2)⟩
  invFun k := ⟨f.genEigenspace μ (k.1 : ℕ), Module.End.genEigenspace_mem_invtSubmodule f μ _,
    Module.End.genEigenspace_le_maximal f μ k.1⟩
  left_inv M := Subtype.ext (eq_genEigenspace_finrank f μ hgeo M.2.1 M.2.2).symm
  right_inv k := Fin.ext (finrank_genEigenspace_eq f μ hgeo (Nat.lt_succ_iff.mp k.2))
  map_rel_iff' := by
    intro M N
    constructor
    · intro h
      have h' : finrank K M.1 ≤ finrank K N.1 := h
      have hM := eq_genEigenspace_finrank f μ hgeo M.2.1 M.2.2
      have hN := eq_genEigenspace_finrank f μ hgeo N.2.1 N.2.2
      show M.1 ≤ N.1
      calc M.1 = f.genEigenspace μ (finrank K M.1 : ℕ) := hM
        _ ≤ f.genEigenspace μ (finrank K N.1 : ℕ) :=
          (f.genEigenspace μ).monotone (by exact_mod_cast h')
        _ = N.1 := hN.symm
    · intro h
      exact Submodule.finrank_mono h

end Chain

section Product

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (f : End K V) {I : Type*} (lam : I → K)

omit [FiniteDimensional K V] in
/-- A generalized eigenspace outside the range of `lam` is trivial. -/
lemma maxGen_eq_bot_of_not_mem (htop : ⨆ i, f.maxGenEigenspace (lam i) = ⊤) {μ : K}
    (hμ : ∀ i, lam i ≠ μ) : f.maxGenEigenspace μ = ⊥ := by
  have h1 := f.independent_maxGenEigenspace μ
  have h2 : (⨆ (ν) (_ : ν ≠ μ), f.maxGenEigenspace ν) = ⊤ := by
    rw [eq_top_iff, ← htop]
    exact iSup_le fun i => le_iSup₂_of_le (lam i) (hμ i) le_rfl
  rw [h2] at h1
  exact disjoint_top.mp h1

omit [FiniteDimensional K V] in
/-- If `N j ≤ V_{lam j}` for all `j`, then `(⨆ j, N j) ⊓ V_{lam i} = N i`. -/
lemma iSup_inf_eq (hlam : Function.Injective lam) (N : I → Submodule K V)
    (hN : ∀ j, N j ≤ f.maxGenEigenspace (lam j)) (i : I) :
    (⨆ j, N j) ⊓ f.maxGenEigenspace (lam i) = N i := by
  rw [iSup_split_single N i, sup_inf_assoc_of_le _ (hN i)]
  have hd : (⨆ (j) (_ : j ≠ i), N j) ⊓ f.maxGenEigenspace (lam i) = ⊥ := by
    have h1 := f.independent_maxGenEigenspace (lam i)
    have h2 : (⨆ (j) (_ : j ≠ i), N j) ≤ ⨆ (ν) (_ : ν ≠ lam i), f.maxGenEigenspace ν :=
      iSup₂_le fun j hj => le_iSup₂_of_le (lam j) (fun h => hj (hlam h)) (hN j)
    exact (h1.symm.mono_left h2).eq_bot
  rw [hd, sup_bot_eq]

/-- An invariant subspace is the sum of its intersections with the generalized eigenspaces. -/
lemma eq_iSup_inf (htop : ⨆ i, f.maxGenEigenspace (lam i) = ⊤) {M : Submodule K V}
    (hM : M ∈ f.invtSubmodule) : M = ⨆ i, M ⊓ f.maxGenEigenspace (lam i) := by
  have hM' : ∀ x ∈ M, f x ∈ M := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem f).mp hM
  have htop' : ⨆ μ, f.genEigenspace μ ⊤ = ⊤ := by
    rw [eq_top_iff, ← htop]
    exact iSup_le fun i => le_iSup (fun μ => f.genEigenspace μ ⊤) (lam i)
  refine le_antisymm ?_ (iSup_le fun i => inf_le_left)
  calc M = ⨆ μ, M ⊓ f.genEigenspace μ ⊤ := Submodule.eq_iSup_inf_genEigenspace ⊤ hM' htop'
    _ ≤ ⨆ i, M ⊓ f.maxGenEigenspace (lam i) := by
      refine iSup_le fun μ => ?_
      by_cases h : ∃ i, lam i = μ
      · obtain ⟨i, rfl⟩ := h
        exact le_iSup (fun i => M ⊓ f.maxGenEigenspace (lam i)) i
      · simp only [not_exists] at h
        have hb : f.genEigenspace μ ⊤ = ⊥ := maxGen_eq_bot_of_not_mem f lam htop h
        rw [hb, inf_bot_eq]
        exact bot_le

omit [FiniteDimensional K V] in
/-- A supremum of invariant subspaces is invariant. -/
lemma invt_iSup {ι : Sort*} (N : ι → Submodule K V) (h : ∀ i, N i ∈ f.invtSubmodule) :
    (⨆ i, N i) ∈ f.invtSubmodule := by
  rw [Module.End.mem_invtSubmodule]
  exact iSup_le fun i =>
    ((Module.End.mem_invtSubmodule f).mp (h i)).trans (Submodule.comap_mono (le_iSup N i))

/-- `M ↦ (M ⊓ V_{lam i})_i` is an order isomorphism. -/
noncomputable def prodIso (hlam : Function.Injective lam)
    (htop : ⨆ i, f.maxGenEigenspace (lam i) = ⊤) :
    ↥f.invtSubmodule ≃o ((i : I) → Blk f (lam i)) where
  toFun M i := ⟨M.1 ⊓ f.maxGenEigenspace (lam i),
    Module.End.invtSubmodule.inf_mem M.2 (Module.End.genEigenspace_mem_invtSubmodule f (lam i) ⊤),
    inf_le_right⟩
  invFun N := ⟨⨆ i, (N i).1, invt_iSup f (fun i => (N i).1) (fun i => (N i).2.1)⟩
  left_inv M := Subtype.ext (eq_iSup_inf f lam htop M.2).symm
  right_inv N := funext fun i => Subtype.ext
    (iSup_inf_eq f lam hlam (fun j => (N j).1) (fun j => (N j).2.2) i)
  map_rel_iff' := by
    intro M N
    constructor
    · intro h
      have h' : ∀ i, M.1 ⊓ f.maxGenEigenspace (lam i) ≤ N.1 ⊓ f.maxGenEigenspace (lam i) :=
        fun i => h i
      show M.1 ≤ N.1
      rw [eq_iSup_inf f lam htop M.2, eq_iSup_inf f lam htop N.2]
      exact iSup_mono h'
    · intro h i
      show M.1 ⊓ f.maxGenEigenspace (lam i) ≤ N.1 ⊓ f.maxGenEigenspace (lam i)
      exact inf_le_inf_right _ (show M.1 ≤ N.1 from h)

/-- **Structure theorem.** If the generalized eigenspaces `V_{lam i}` span and every eigenspace
`ker (f - lam i)` has dimension at most one, the lattice of invariant subspaces is
`∏_i Fin (dim V_{lam i} + 1)`. -/
noncomputable def gtIso (hlam : Function.Injective lam)
    (htop : ⨆ i, f.maxGenEigenspace (lam i) = ⊤)
    (hgeo : ∀ i, finrank K (f.eigenspace (lam i)) ≤ 1) :
    ↥f.invtSubmodule ≃o ((i : I) → Fin (finrank K (f.maxGenEigenspace (lam i)) + 1)) :=
  (prodIso f lam hlam htop).trans (piCongrRightIso fun i => chainIso f (lam i) (hgeo i))

end Product

section Conj

variable {K : Type*} [Field K] {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y]

/-- Invariant subspaces of `e f e⁻¹` correspond to invariant subspaces of `f`. -/
noncomputable def invtConj (e : X ≃ₗ[K] Y) (f : End K X) :
    ↥(Module.End.invtSubmodule (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap : End K Y)) ≃o
      ↥(f.invtSubmodule) where
  toFun M := ⟨M.1.comap e.toLinearMap, by
    have hM := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp M.2
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    rw [Submodule.mem_comap] at hx ⊢
    have := hM _ hx
    simpa using this⟩
  invFun N := ⟨N.1.comap e.symm.toLinearMap, by
    have hN := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp N.2
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro y hy
    rw [Submodule.mem_comap] at hy ⊢
    have := hN _ hy
    simpa using this⟩
  left_inv M := Subtype.ext (by ext x; simp)
  right_inv N := Subtype.ext (by ext x; simp)
  map_rel_iff' := by
    intro M N
    constructor
    · intro h y hy
      have h1 : e.symm y ∈ M.1.comap e.toLinearMap := by simpa using hy
      have h2 := h h1
      simpa using h2
    · intro h x hx
      exact h hx

end Conj

end Mat

end ISP
