import FinInv.SpecMore
import ISP.GenPosF
import ISP.GenPosG

/-!
# `eq:res` and the general position facts of §5

* `eq_res` (2.1): let `Lat T` be finite, `ζ ∉ σ(T)`, `N ∈ Lat T` and `S = T − ζ`. The preimages
  `S^{-k}N = {x : S^k x ∈ N}` are closed, invariant and increasing. If `N ⊊ S^{-1}N`, they are strictly increasing,
  because preimages under the surjective map `S^k` preserve strict inclusions; this contradicts the finiteness of
  `Lat T`. So `S^{-1}N = N`, and since `S` is onto, `SN = N`.
* `eq_TinvH`, `TinvH_inj`, `lem_genposeq_iff`, `lem_codim_ops`: the display (5.1) for the powers of `T`, the
  injectivity of `T` and of `T_m^*`, and Lemmas 5.1 and 5.2, from the corresponding results of the Lean record of
  "Attainable lattices after a counterexample to the invariant subspace problem" (`ISP.GenPos`), which are proved
  there for every bounded operator in the setting of §5. In Lemma 5.1 the two conditions are equivalent to the
  existence of a bounded `Z : ℋ_c → ℋ_d^⊥` with `(1 − P_d)|_{ℋ_c} = Z T_c` (`ISP.GenPos.exists_Z`,
  `ISP.GenPos.exists_Z_of_adj`, `ISP.GenPos.genposeq_of_Z`), for all `c, d ∈ M`.
-/

namespace FinInv

open ISP

universe u

/-- The display `eq:res` (2.1). -/
theorem eq_res : stmt_eq_res.{u} := by
  intro H _ _ _ T hfin ζ hζ N hN
  obtain ⟨S, hSdef⟩ : ∃ S : H →L[ℂ] H, S = T - ζ • (1 : H →L[ℂ] H) := ⟨_, rfl⟩
  rw [← hSdef]
  have hSu : IsUnit S := by
    have h1 := (spectrum.notMem_iff.1 hζ).neg
    rw [Algebra.algebraMap_eq_smul_one, neg_sub] at h1
    rw [hSdef]
    exact h1
  have hSapp : ∀ v, S v = T v - ζ • v := fun v => by
    rw [hSdef]
    simp
  have hSN : ∀ v ∈ N, S v ∈ N := fun v hv => by
    rw [hSapp]
    exact N.sub_mem (hN.2 v hv) (N.smul_mem ζ hv)
  have hST : Commute S T := by
    rw [hSdef]
    exact (Commute.refl T).sub_left ((Commute.one_left T).smul_left ζ)
  have hcomm : ∀ (k : ℕ) (v : H), (S ^ k) (T v) = T ((S ^ k) v) := fun k v =>
    congrArg (fun F : H →L[ℂ] H => F v) (hST.pow_left k).eq
  have hsurj : ∀ k : ℕ, Function.Surjective (S ^ k) := fun k y => by
    obtain ⟨u, hu⟩ := hSu.pow k
    refine ⟨((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y, ?_⟩
    rw [← hu]
    exact congrArg (fun F : H →L[ℂ] H => F y) u.mul_inv
  let Nk : ℕ → Submodule ℂ H := fun k => N.comap ((S ^ k : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hmem : ∀ k, Nk k ∈ Lat T := fun k => by
    refine ⟨hN.1.preimage (S ^ k).continuous, fun v hv => ?_⟩
    have hv' : (S ^ k) v ∈ N := hv
    show (S ^ k) (T v) ∈ N
    rw [hcomm]
    exact hN.2 _ hv'
  have hle : ∀ k, Nk k ≤ Nk (k + 1) := fun k v hv => by
    have hv' : (S ^ k) v ∈ N := hv
    show (S ^ (k + 1)) v ∈ N
    rw [pow_succ', mul_apply_eq_comp]
    exact hSN _ hv'
  have hNS : N ≤ N.comap (S : H →ₗ[ℂ] H) := fun v hv => hSN v hv
  have hcomapS : N.comap (S : H →ₗ[ℂ] H) = N := by
    by_contra hne
    obtain ⟨w, hwS, hwN⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hNS (Ne.symm hne))
    have hmono : StrictMono Nk := strictMono_nat_of_lt_succ fun k => by
      refine lt_of_le_of_ne (hle k) fun hk => ?_
      obtain ⟨v, rfl⟩ := hsurj k w
      apply hwN
      have hv : v ∈ Nk (k + 1) := by
        show (S ^ (k + 1)) v ∈ N
        rw [pow_succ', mul_apply_eq_comp]
        exact hwS
      rw [← hk] at hv
      exact hv
    exact Set.infinite_of_injective_forall_mem hmono.injective hmem hfin
  have hsurj1 : Function.Surjective S := by
    have h := hsurj 1
    rwa [pow_one] at h
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact hSN v hv
  · intro y hy
    obtain ⟨v, rfl⟩ := hsurj1 y
    have hv : v ∈ N.comap (S : H →ₗ[ℂ] H) := hy
    rw [hcomapS] at hv
    exact Submodule.mem_map.2 ⟨v, hv, rfl⟩

/-- The display `eq:TinvH` (5.1), for the powers of `T`. -/
theorem eq_TinvH : stmt_eq_TinvH.{u} := by
  intro H _ _ _ M _ _ _ T Hm S m n
  exact ⟨GenPos.comap_pow_eq S m n, GenPos.closure_map_pow_eq S m n⟩

/-- After `eq:TinvH`: `T` and `T_m^*` are injective. -/
theorem TinvH_inj : stmt_TinvH_inj.{u} := by
  intro H _ _ _ M _ _ _ T Hm S
  exact ⟨GenPos.injective_T S, fun m g hg h => GenPos.adjoint_restrict_injective S m hg h⟩

/-- **Lemma 5.1** (`lem:genposeq`). -/
theorem lem_genposeq_iff : stmt_lem_genposeq_iff.{u} := by
  intro H _ _ _ M _ _ _ T Hm S c d
  have hadj : (Hm d)ᗮ ≤ adjRangeIn T (Hm c) (Hm d) ↔
      ∀ a ∈ (Hm d)ᗮ, ∃ g ∈ Hm c, ContinuousLinearMap.adjoint T g - a ∈ (Hm c)ᗮ :=
    ⟨fun h a ha => (h ha).2, fun h a ha => ⟨ha, h a ha⟩⟩
  rw [← hadj]
  constructor
  · intro h1
    obtain ⟨Z, hZd, hZ⟩ := GenPos.exists_Z S h1
    exact (GenPos.genposeq_of_Z S hZd hZ).2.1
  · intro h2
    obtain ⟨Z, hZd, hZ⟩ := GenPos.exists_Z_of_adj S h2
    exact (GenPos.genposeq_of_Z S hZd hZ).1

/-- **Lemma 5.2** (`lem:codim`). -/
theorem lem_codim_ops : stmt_lem_codim_ops.{u} := by
  intro H _ _ _ M _ _ _ T Hm S hgp c d hcd
  exact ⟨GenPos.codim_one S hgp hcd, GenPos.codim_two S hgp hcd⟩

end FinInv
