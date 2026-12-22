import ISP.Spec4
import ISP.Disjoint
import ISP.JordanAux

/-!
# Auxiliary facts for Theorem 6.7 (the pentagon)

Notation: `K = H ⊕ ℂ`, `M = [A, x₁] : K → H`, `J : H → K`, `S₁ = J M`, `U` unitary, and
`V : H → K` with `M V = U A`. On `K ⊕ H` let `T = [[S₁, 2V − J U], [0, 2A]]`,
`𝒜 = H ⊕ 0 ⊕ 0`, `ℬ = H ⊕ ℂ ⊕ 0` and `𝒞 = {(k, U⁻¹ M k) : k ∈ K}`.

* `M J = A`, `S₁ = J M`, `M S₁ = A M`, and `M` is injective when `A` is and `x₁ ∉ ran A`.
* A transitive operator on an infinite-dimensional space has dense range.
* `V` is injective, and onto `K` when `U(ran A) = ran M`; such a `V` exists, bounded by the closed
  graph theorem.
* `Ψ = [[I, V], [0, A]]`, `Ψ (k, h) = (k + V h, A h)`, satisfies `Ψ (S₁ ⊕ 2A) = T Ψ`, and
  `T z = Ψ (S₁ z₁ − J U z₂, 2 z₂)`; in particular `ran T ⊆ ran Ψ`.
* `𝒜`, `ℬ`, `𝒞` are closed and `T`-invariant, and `(𝒜 + 𝒞)^⊥ = 0`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace PentagonProof

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The inner product of `E ⊕ F` in coordinates. -/
theorem inner_prod_eq (x y : WithLp 2 (E × F)) :
    ⟪x, y⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ := rfl

/-- The range of `k ↦ (k, G k)` is the graph `{z : z₂ = G z₁}`. -/
theorem mem_range_graphMap (G : E →L[ℂ] F) (z : WithLp 2 (E × F)) :
    z ∈ LinearMap.range (graphMap G : E →ₗ[ℂ] WithLp 2 (E × F)) ↔ z.snd = G z.fst := by
  constructor
  · intro hz
    obtain ⟨k, rfl⟩ := LinearMap.mem_range.mp hz
    rfl
  · intro h
    exact LinearMap.mem_range.mpr ⟨z.fst, GraphCrit.ext_fst_snd rfl h.symm⟩

theorem isClosed_range_graphMap (G : E →L[ℂ] F) :
    IsClosed ((LinearMap.range (graphMap G : E →ₗ[ℂ] WithLp 2 (E × F)) :
      Submodule ℂ (WithLp 2 (E × F))) : Set (WithLp 2 (E × F))) := by
  have e : ((LinearMap.range (graphMap G : E →ₗ[ℂ] WithLp 2 (E × F)) :
      Submodule ℂ (WithLp 2 (E × F))) : Set (WithLp 2 (E × F))) =
      {z | z.snd = G z.fst} := by
    ext z
    exact mem_range_graphMap G z
  rw [e]
  exact isClosed_eq GraphCrit.continuous_sndLp (G.continuous.comp GraphCrit.continuous_fstLp)

theorem isClosed_prodSub {L₁ : Submodule ℂ E} {L₂ : Submodule ℂ F}
    (h₁ : IsClosed (L₁ : Set E)) (h₂ : IsClosed (L₂ : Set F)) :
    IsClosed ((prodSub L₁ L₂ : Submodule ℂ (WithLp 2 (E × F))) : Set (WithLp 2 (E × F))) := by
  have e : ((prodSub L₁ L₂ : Submodule ℂ (WithLp 2 (E × F))) : Set (WithLp 2 (E × F))) =
      (fun z : WithLp 2 (E × F) => z.fst) ⁻¹' (L₁ : Set E) ∩
        (fun z : WithLp 2 (E × F) => z.snd) ⁻¹' (L₂ : Set F) := by
    ext z
    exact Iff.rfl
  rw [e]
  exact (h₁.preimage GraphCrit.continuous_fstLp).inter (h₂.preimage GraphCrit.continuous_sndLp)

end General

/-- A submodule receiving an injective linear map from an infinite-dimensional space is
infinite-dimensional. -/
theorem not_finiteDimensional_of_injective {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (hinf : ¬ FiniteDimensional ℂ E) (S : Submodule ℂ F)
    (f : E →ₗ[ℂ] F) (hf : Function.Injective f) (hS : ∀ y, f y ∈ S) :
    ¬ FiniteDimensional ℂ S := by
  intro hfin
  exact hinf (FiniteDimensional.of_injective (f.codRestrict S hS)
    (fun a b hab => hf (congrArg Subtype.val hab)))

section Ops

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Mop_apply (A : H →L[ℂ] H) (x₁ : H) (k : WithLp 2 (H × ℂ)) :
    Mop A x₁ k = A k.fst + k.snd • x₁ := by
  show A k.fst + ContinuousLinearMap.toSpanSingleton ℂ x₁ k.snd = _
  rw [ContinuousLinearMap.toSpanSingleton_apply]

/-- `M J = A`. -/
theorem Mop_Jop (A : H →L[ℂ] H) (x₁ a : H) : Mop A x₁ (Jop a) = A a := by
  show A a + ContinuousLinearMap.toSpanSingleton ℂ x₁ 0 = A a
  rw [map_zero, add_zero]

/-- `M (0, 1) = x₁`. -/
theorem Mop_e (A : H →L[ℂ] H) (x₁ : H) : Mop A x₁ (WithLp.toLp 2 ((0 : H), (1 : ℂ))) = x₁ := by
  show A 0 + ContinuousLinearMap.toSpanSingleton ℂ x₁ 1 = x₁
  rw [map_zero, zero_add, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- `S₁ = J M`. -/
theorem S1op_eq (A : H →L[ℂ] H) (x₁ : H) (k : WithLp 2 (H × ℂ)) :
    S1op A x₁ k = Jop (Mop A x₁ k) := by
  refine GraphCrit.ext_fst_snd rfl ?_
  show (0 : ℂ →L[ℂ] ℂ) k.snd = 0
  exact zero_apply _

/-- `M S₁ = A M`. -/
theorem Mop_S1op (A : H →L[ℂ] H) (x₁ : H) (k : WithLp 2 (H × ℂ)) :
    Mop A x₁ (S1op A x₁ k) = A (Mop A x₁ k) := by
  rw [S1op_eq, Mop_Jop]

/-- A transitive operator on an infinite-dimensional space has dense range: a vector orthogonal
to `ran A` vanishes. -/
theorem eq_zero_of_inner_range {A : H →L[ℂ] H} (hA : IsTransitive A)
    (hinf : ¬ FiniteDimensional ℂ H) {y : H} (hy : ∀ a, ⟪y, A a⟫_ℂ = 0) : y = 0 := by
  have hinj := JordanProof.injective_of_transitive hA hinf
  have hRmem : (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure ∈ Lat A :=
    JordanProof.topologicalClosure_mem_Lat' fun x _ => LinearMap.mem_range_self _ x
  rcases JordanProof.eq_bot_or_eq_top_of_transitive hA hRmem with h | h
  · exfalso
    obtain ⟨v, hv⟩ := JordanProof.exists_ne_zero_of_not_finiteDimensional hinf
    have h1 : A v ∈ (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure :=
      (LinearMap.range (A : H →ₗ[ℂ] H)).le_topologicalClosure (LinearMap.mem_range_self _ v)
    rw [h, Submodule.mem_bot] at h1
    exact hv (hinj (h1.trans (map_zero A).symm))
  · have hle : LinearMap.range (A : H →ₗ[ℂ] H) ≤ (ℂ ∙ y)ᗮ := by
      intro x hx
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hx
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hy a)
    have h2 := (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure_minimal hle
      (Submodule.isClosed_orthogonal _)
    rw [h] at h2
    have h3 : y ∈ (ℂ ∙ y)ᗮ := h2 Submodule.mem_top
    exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp h3)

/-- `M = [A, x₁]` is injective when `A` is and `x₁ ∉ ran A`. -/
theorem Mop_injective {A : H →L[ℂ] H} (hAinj : Function.Injective A) {x₁ : H}
    (hx₁ : x₁ ∉ LinearMap.range (A : H →ₗ[ℂ] H)) : Function.Injective (Mop A x₁) := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [Mop_apply] at hk
  by_cases hs : k.snd = 0
  · rw [hs, zero_smul, add_zero] at hk
    exact GraphCrit.ext_fst_snd (hAinj (hk.trans (map_zero A).symm)) hs
  · exfalso
    apply hx₁
    have hk' : A k.fst = -(k.snd • x₁) := eq_neg_of_add_eq_zero_left hk
    refine LinearMap.mem_range.mpr ⟨-(k.snd)⁻¹ • k.fst, ?_⟩
    show A (-(k.snd)⁻¹ • k.fst) = x₁
    rw [map_smul, hk', smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- `M V = U A` forces `V` to be injective. -/
theorem V_injective {A : H →L[ℂ] H} (hAinj : Function.Injective A) {x₁ : H} {U : H ≃ₗᵢ[ℂ] H}
    {V : H →L[ℂ] WithLp 2 (H × ℂ)} (hMV : ∀ h, Mop A x₁ (V h) = U (A h)) :
    Function.Injective V := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  have h1 : U (A h) = 0 := by rw [← hMV, hh, map_zero]
  exact hAinj ((U.map_eq_zero_iff.mp h1).trans (map_zero A).symm)

/-- `M V = U A` and `U(ran A) = ran M` force `V` to be onto `K`. -/
theorem V_surjective {A : H →L[ℂ] H} {x₁ : H} {U : H ≃ₗᵢ[ℂ] H}
    (hMinj : Function.Injective (Mop A x₁))
    (hran : (LinearMap.range (A : H →ₗ[ℂ] H)).map (U.toLinearEquiv : H →ₗ[ℂ] H) =
      LinearMap.range (Mop A x₁ : WithLp 2 (H × ℂ) →ₗ[ℂ] H))
    {V : H →L[ℂ] WithLp 2 (H × ℂ)} (hMV : ∀ h, Mop A x₁ (V h) = U (A h)) :
    Function.Surjective V := by
  intro k
  have hk : Mop A x₁ k ∈
      (LinearMap.range (A : H →ₗ[ℂ] H)).map (U.toLinearEquiv : H →ₗ[ℂ] H) := by
    rw [hran]
    exact LinearMap.mem_range_self _ k
  obtain ⟨y, hy, hyk⟩ := Submodule.mem_map.mp hk
  obtain ⟨h, rfl⟩ := LinearMap.mem_range.mp hy
  refine ⟨h, hMinj ?_⟩
  rw [hMV]
  exact hyk

/-- If `U(ran A) = ran M` with `M` injective, there is a bounded `V` with `M V = U A`: `V h` is the
unique preimage of `U A h` under `M`, and `V` has closed graph. -/
theorem exists_V [CompleteSpace H] {A : H →L[ℂ] H} {x₁ : H} {U : H ≃ₗᵢ[ℂ] H}
    (hMinj : Function.Injective (Mop A x₁))
    (hran : (LinearMap.range (A : H →ₗ[ℂ] H)).map (U.toLinearEquiv : H →ₗ[ℂ] H) =
      LinearMap.range (Mop A x₁ : WithLp 2 (H × ℂ) →ₗ[ℂ] H)) :
    ∃ V : H →L[ℂ] WithLp 2 (H × ℂ), ∀ h, Mop A x₁ (V h) = U (A h) := by
  have hmem : ∀ v, ((U.toLinearEquiv : H →ₗ[ℂ] H) ∘ₗ (A : H →ₗ[ℂ] H)) v ∈
      LinearMap.range (Mop A x₁ : WithLp 2 (H × ℂ) →ₗ[ℂ] H) := by
    intro v
    rw [← hran]
    exact Submodule.mem_map_of_mem (f := (U.toLinearEquiv : H →ₗ[ℂ] H))
      (LinearMap.mem_range_self (A : H →ₗ[ℂ] H) v)
  let g : H →ₗ[ℂ] WithLp 2 (H × ℂ) :=
    (LinearEquiv.ofInjective (Mop A x₁ : WithLp 2 (H × ℂ) →ₗ[ℂ] H) hMinj).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict _ ((U.toLinearEquiv : H →ₗ[ℂ] H) ∘ₗ (A : H →ₗ[ℂ] H)) hmem
  have hg : ∀ v, Mop A x₁ (g v) = U (A v) := fun v =>
    LinearEquiv.ofInjective_symm_apply (f := (Mop A x₁ : WithLp 2 (H × ℂ) →ₗ[ℂ] H))
      (h := hMinj) ⟨U (A v), hmem v⟩
  have hclosed : ∀ (u : ℕ → H) (x : H) (y : WithLp 2 (H × ℂ)), Tendsto u atTop (𝓝 x) →
      Tendsto (g ∘ u) atTop (𝓝 y) → y = g x := by
    intro u x y hu hy
    apply hMinj
    have h1 : Tendsto (fun n => Mop A x₁ (g (u n))) atTop (𝓝 (Mop A x₁ y)) :=
      ((Mop A x₁).continuous.tendsto y).comp hy
    have h2 : Tendsto (fun n => Mop A x₁ (g (u n))) atTop (𝓝 (U (A x))) := by
      have e : (fun n => Mop A x₁ (g (u n))) = fun n => U (A (u n)) :=
        funext fun n => hg (u n)
      rw [e]
      exact ((U.continuous.comp A.continuous).tendsto x).comp hu
    rw [hg x]
    exact tendsto_nhds_unique h1 h2
  exact ⟨ContinuousLinearMap.ofSeqClosedGraph (g := g) hclosed, hg⟩

end Ops

section Pent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (A : H →L[ℂ] H) (x₁ : H) (U : H ≃ₗᵢ[ℂ] H) (V : H →L[ℂ] WithLp 2 (H × ℂ))

theorem pentOp_fst (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (pentOp A x₁ U V z).fst = S1op A x₁ z.fst + ((2 : ℂ) • V z.snd - Jop (U z.snd)) := rfl

theorem pentOp_snd (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (pentOp A x₁ U V z).snd = (2 : ℂ) • A z.snd := rfl

/-- `Ψ = [[I, V], [0, A]]` on `K ⊕ H`. -/
noncomputable def psiOp :
    WithLp 2 (WithLp 2 (H × ℂ) × H) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  blockOp (ContinuousLinearMap.id ℂ (WithLp 2 (H × ℂ))) V A

theorem psiOp_toLp (k : WithLp 2 (H × ℂ)) (h : H) :
    psiOp A V (WithLp.toLp 2 (k, h)) = WithLp.toLp 2 (k + V h, A h) := rfl

/-- `T z = Ψ (S₁ z₁ − J U z₂, 2 z₂)`. -/
theorem pentOp_eq_psiOp (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    pentOp A x₁ U V z =
      psiOp A V (WithLp.toLp 2 (S1op A x₁ z.fst - Jop (U z.snd), (2 : ℂ) • z.snd)) := by
  rw [psiOp_toLp]
  refine GraphCrit.ext_fst_snd ?_ ?_
  · show S1op A x₁ z.fst + ((2 : ℂ) • V z.snd - Jop (U z.snd)) =
      S1op A x₁ z.fst - Jop (U z.snd) + V ((2 : ℂ) • z.snd)
    rw [map_smul]
    abel
  · show (2 : ℂ) • A z.snd = A ((2 : ℂ) • z.snd)
    rw [map_smul]

/-- `Ψ (S₁ ⊕ 2A) = T Ψ`, using `S₁ V = J M V = J U A`. -/
theorem psiOp_intertwine (hMV : ∀ h, Mop A x₁ (V h) = U (A h))
    (p : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    psiOp A V (blockOp (S1op A x₁) 0 ((2 : ℂ) • A) p) = pentOp A x₁ U V (psiOp A V p) := by
  refine GraphCrit.ext_fst_snd ?_ ?_
  · show S1op A x₁ p.fst + (0 : H →L[ℂ] WithLp 2 (H × ℂ)) p.snd + V ((2 : ℂ) • A p.snd) =
      S1op A x₁ (p.fst + V p.snd) + ((2 : ℂ) • V (A p.snd) - Jop (U (A p.snd)))
    rw [zero_apply, add_zero, map_smul, map_add, S1op_eq A x₁ (V p.snd), hMV]
    abel
  · show A ((2 : ℂ) • A p.snd) = (2 : ℂ) • A (A p.snd)
    exact map_smul A _ _

/-- `𝒜 = H ⊕ 0 ⊕ 0`. -/
noncomputable def subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) := prodSub firstSummand ⊥

/-- `ℬ = H ⊕ ℂ ⊕ 0`. -/
noncomputable def subB : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) := firstSummand

/-- `𝒞 = {(k, U⁻¹ M k) : k ∈ K}`. -/
noncomputable def subC : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
  LinearMap.range (graphMap ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁) :
    WithLp 2 (H × ℂ) →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))

theorem mem_subA {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ subA ↔ z.fst.snd = 0 ∧ z.snd = 0 := by
  show z.fst ∈ (firstSummand : Submodule ℂ (WithLp 2 (H × ℂ))) ∧ z.snd ∈ (⊥ : Submodule ℂ H) ↔ _
  rw [GraphCrit.mem_firstSummand, Submodule.mem_bot]

theorem mem_subB {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} : z ∈ subB ↔ z.snd = 0 :=
  GraphCrit.mem_firstSummand

theorem mem_subC {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ subC A x₁ U ↔ z.snd = U.symm (Mop A x₁ z.fst) :=
  mem_range_graphMap _ z

theorem graphMap_mem_subC (k : WithLp 2 (H × ℂ)) :
    graphMap ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁) k ∈ subC A x₁ U :=
  LinearMap.mem_range_self _ k

theorem subA_mem_Lat : subA ∈ Lat (pentOp A x₁ U V) := by
  refine ⟨isClosed_prodSub (GraphCrit.firstSummand_mem_Lat (0 : H →L[ℂ] H) (0 : ℂ →L[ℂ] H) 0).1
    (GraphCrit.bot_mem_Lat (0 : H →L[ℂ] H)).1, fun z hz => ?_⟩
  rw [mem_subA] at hz ⊢
  constructor
  · rw [pentOp_fst, hz.2]
    simp only [map_zero, smul_zero, sub_zero, add_zero]
    show (0 : ℂ →L[ℂ] ℂ) z.fst.snd = 0
    exact zero_apply _
  · rw [pentOp_snd, hz.2, map_zero, smul_zero]

/-- `𝒞` is invariant: for `z₂ = U⁻¹ M z₁`, `U⁻¹ M (T z)₁ = 2 A z₂`, using `M S₁ = A M`,
`M V = U A` and `M J = A`. -/
theorem subC_mem_Lat (hMV : ∀ h, Mop A x₁ (V h) = U (A h)) :
    subC A x₁ U ∈ Lat (pentOp A x₁ U V) := by
  refine ⟨isClosed_range_graphMap _, fun z hz => ?_⟩
  rw [mem_subC] at hz ⊢
  have hU' : U z.snd = Mop A x₁ z.fst := by rw [hz, LinearIsometryEquiv.apply_symm_apply]
  rw [pentOp_fst, pentOp_snd, map_add, map_sub, map_smul, Mop_S1op, hMV, Mop_Jop, hU']
  rw [show A (Mop A x₁ z.fst) + ((2 : ℂ) • U (A z.snd) - A (Mop A x₁ z.fst)) =
      (2 : ℂ) • U (A z.snd) by abel]
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]

/-- `(𝒜 + 𝒞)^⊥ = 0` when `A` has dense range. -/
theorem perp_sup_eq_bot (hdense : ∀ y : H, (∀ a, ⟪y, A a⟫_ℂ = 0) → y = 0) :
    (subA ⊔ subC A x₁ U)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hperp : ∀ u, u ∈ subA ⊔ subC A x₁ U → ⟪u, w⟫_ℂ = 0 :=
    fun u hu => Submodule.inner_right_of_mem_orthogonal hu hw
  have h1 : w.fst.fst = 0 := by
    have h := hperp (WithLp.toLp 2 (WithLp.toLp 2 (w.fst.fst, (0 : ℂ)), (0 : H)))
      (Submodule.mem_sup_left ((mem_subA).2 ⟨rfl, rfl⟩))
    have h' : (⟪w.fst.fst, w.fst.fst⟫_ℂ + ⟪(0 : ℂ), w.fst.snd⟫_ℂ) + ⟪(0 : H), w.snd⟫_ℂ = 0 := h
    rw [inner_zero_left, inner_zero_left, add_zero, add_zero] at h'
    exact inner_self_eq_zero.mp h'
  have h2 : w.snd = 0 := by
    have hU : U w.snd = 0 := by
      apply hdense
      intro a
      have h := hperp
        (graphMap ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁) (Jop a))
        (Submodule.mem_sup_right (graphMap_mem_subC A x₁ U (Jop a)))
      have h' : (⟪a, w.fst.fst⟫_ℂ + ⟪(0 : ℂ), w.fst.snd⟫_ℂ) +
          ⟪U.symm (Mop A x₁ (Jop a)), w.snd⟫_ℂ = 0 := h
      rw [h1, inner_zero_right, inner_zero_left, zero_add, zero_add, Mop_Jop] at h'
      have h3 : ⟪A a, U w.snd⟫_ℂ = 0 := by
        rw [← U.apply_symm_apply (A a), U.inner_map_map]
        exact h'
      exact inner_eq_zero_symm.mp h3
    exact U.map_eq_zero_iff.mp hU
  have h3 : w.fst.snd = 0 := by
    have h := hperp
      (graphMap ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁)
        (WithLp.toLp 2 ((0 : H), w.fst.snd)))
      (Submodule.mem_sup_right (graphMap_mem_subC A x₁ U _))
    have h' : (⟪(0 : H), w.fst.fst⟫_ℂ + ⟪w.fst.snd, w.fst.snd⟫_ℂ) +
        ⟪U.symm (Mop A x₁ (WithLp.toLp 2 ((0 : H), w.fst.snd))), w.snd⟫_ℂ = 0 := h
    rw [h2, inner_zero_right, inner_zero_left, zero_add, add_zero] at h'
    exact inner_self_eq_zero.mp h'
  exact GraphCrit.ext_fst_snd (GraphCrit.ext_fst_snd h1 h3) h2

end Pent

end PentagonProof

end ISP
