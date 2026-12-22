import ISP.GenPosA

/-!
# General position: the closed-graph factorization of `lem:genposeq`

* `factor_of_range`: for bounded `A : E → G` injective and `Q : F → G` with `ran Q ⊆ ran A` (`E`, `F` complete), there
  is a bounded `Z : F → E` with `A Z = Q` (the closed graph theorem).
* `exists_Z`: in the setting `GPBase T Hm`, if `H_c ⊆ T H + H_d`, there is a bounded `Z` with values in `H_d^⊥` and
  `x - Z (T x) ∈ H_d` for `x ∈ H_c`, that is, `Z T_c = (I - P_d)|_{H_c}`. With `R = I - P_d` and `T̄ = R T|_{H_d^⊥}`
  (injective, as `T^{-1} H_d = H_d`): `R x = T̄ (R h)` for `x = T h + y`, `y ∈ H_d`; factor `R|_{H_c} = T̄ Z₀`; then
  `T̄ Z₀ T_c = R T|_{H_c} = T̄ R|_{H_c}` gives `Z₀ T_c = R|_{H_c}`, and `Z = Z₀ P_c`.
-/

namespace ISP
namespace GenPos

open scoped InnerProductSpace
open Filter Topology

/-- **Closed-graph factorization.** -/
theorem factor_of_range {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] {A : E →L[ℂ] G} {Q : F →L[ℂ] G} (hA : Function.Injective A)
    (hran : ∀ f, Q f ∈ LinearMap.range (A : E →ₗ[ℂ] G)) : ∃ Z : F →L[ℂ] E, ∀ f, A (Z f) = Q f := by
  let g : F →ₗ[ℂ] E := (LinearEquiv.ofInjective (A : E →ₗ[ℂ] G) hA).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (Q : F →ₗ[ℂ] G) hran
  have hg : ∀ f, A (g f) = Q f := fun f =>
    LinearEquiv.ofInjective_symm_apply (f := (A : E →ₗ[ℂ] G)) (h := hA) ⟨Q f, hran f⟩
  have hclosed : ∀ (u : ℕ → F) (x : F) (y : E), Tendsto u atTop (𝓝 x) →
      Tendsto (g ∘ u) atTop (𝓝 y) → y = g x := by
    intro u x y hu hy
    apply hA
    have h1 : Tendsto (fun n => A (g (u n))) atTop (𝓝 (A y)) := (A.continuous.tendsto y).comp hy
    have h2 : Tendsto (fun n => A (g (u n))) atTop (𝓝 (Q x)) := by
      have e : (fun n => A (g (u n))) = fun n => Q (u n) := funext fun n => hg (u n)
      rw [e]
      exact (Q.continuous.tendsto x).comp hu
    rw [hg x]
    exact tendsto_nhds_unique h1 h2
  exact ⟨ContinuousLinearMap.ofSeqClosedGraph (g := g) hclosed, hg⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

/-- **`lem:genposeq`, the closed-graph direction**: if `H_c ⊆ T H + H_d`, then `(I - P_d)|_{H_c} = Z T_c` for a bounded
`Z` with values in `H_d^⊥`. -/
theorem exists_Z [Finite M] (S : GPBase T Hm) {c d : M}
    (h : Hm c ≤ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d) :
    ∃ Z : H →L[ℂ] H, (∀ x, Z x ∈ (Hm d)ᗮ) ∧ ∀ x ∈ Hm c, x - Z (T x) ∈ Hm d := by
  have : CompleteSpace ↥(Hm d) := (mem_lat S d).1.completeSpace_coe
  have : CompleteSpace ↥(Hm c) := (mem_lat S c).1.completeSpace_coe
  let R : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - (Hm d).starProjection
  have hR_mem : ∀ z, R z ∈ (Hm d)ᗮ := fun z => (Hm d).sub_starProjection_mem_orthogonal z
  have hR_D : ∀ z, z - R z ∈ Hm d := fun z => by
    show z - (z - (Hm d).starProjection z) ∈ Hm d
    rw [sub_sub_cancel]
    exact (Hm d).starProjection_apply_mem z
  have hR_zero : ∀ z ∈ Hm d, R z = 0 := fun z hz => by
    show z - (Hm d).starProjection z = 0
    rw [Submodule.starProjection_eq_self_iff.mpr hz, sub_self]
  have hDinv : ∀ z ∈ Hm d, T z ∈ Hm d := (mem_lat S d).2
  have hsplit : ∀ z, T z = T (R z) + T (z - R z) := fun z => by
    rw [← map_add]
    congr 1
    abel
  let A : ↥(Hm d)ᗮ →L[ℂ] H := R ∘L T ∘L (Hm d)ᗮ.subtypeL
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun y hy => ?_
    have h1 : T (y : H) ∈ Hm d := by
      have h2 := hR_D (T y)
      rwa [show R (T y) = 0 from hy, sub_zero] at h2
    have h2 : (y : H) ∈ Hm d := (comap_eq S d).le h1
    have h3 : (y : H) ∈ Hm d ⊓ (Hm d)ᗮ := ⟨h2, y.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at h3
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp h3)
  have hran : ∀ x : ↥(Hm c), (R ∘L (Hm c).subtypeL) x ∈ LinearMap.range (A : ↥(Hm d)ᗮ →ₗ[ℂ] H) := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h hx)
    obtain ⟨k, rfl⟩ := ha
    refine ⟨⟨R k, hR_mem k⟩, ?_⟩
    show R (T (R k)) = R x
    rw [← hab, map_add, hR_zero b hb, add_zero]
    show R (T (R k)) = R (T k)
    rw [hsplit k, map_add, hR_zero _ (hDinv _ (hR_D k)), add_zero]
  obtain ⟨Z₀, hZ₀⟩ := factor_of_range hA hran
  refine ⟨(Hm d)ᗮ.subtypeL ∘L Z₀ ∘L (Hm c).orthogonalProjectionOnto, fun x => (Z₀ _).2, fun x hx => ?_⟩
  have hTx : T x ∈ Hm c := (mem_lat S c).2 x hx
  have e1 : (Hm c).orthogonalProjectionOnto (T x) = ⟨T x, hTx⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨T x, hTx⟩ : ↥(Hm c))
  have e2 : Z₀ ⟨T x, hTx⟩ = ⟨R x, hR_mem x⟩ := by
    apply hA
    rw [hZ₀]
    show R (T x) = R (T (R x))
    rw [hsplit x, map_add, hR_zero _ (hDinv _ (hR_D x)), add_zero]
  show x - ((Z₀ ((Hm c).orthogonalProjectionOnto (T x)) : ↥(Hm d)ᗮ) : H) ∈ Hm d
  rw [e1, e2]
  exact hR_D x

end GenPos
end ISP
