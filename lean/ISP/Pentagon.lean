import ISP.PentagonAux

/-!
# Theorem 6.7 (the pentagon), general form

Let `A` be transitive on `H` with the properties of Lemma 6.5, let `x₁ ∉ ran A`, and let `U` be a
unitary with `U(ran A) = ran M`, `M = [A, x₁] : K = H ⊕ ℂ → H`. Then there is a bounded invertible
`V : H → K` with `M V = U A` (`V = Ŵ⁻¹`, `Ŵ = A⁻¹ U^* M`), and for every bounded `V` with
`M V = U A`, the operator `T = [[S₁, 2V − J U], [0, 2A]]` on `K ⊕ H` has
`Lat T = {0, 𝒜, ℬ, 𝒞, K ⊕ H}`, a pentagon, where `𝒜 = H ⊕ 0 ⊕ 0`, `ℬ = H ⊕ ℂ ⊕ 0` and
`𝒞 = {(k, U^* M k) : k ∈ K}`; moreover `dim 𝒜 = ∞`, `dim (ℬ ⊖ 𝒜) = 1`, `dim ℬ^⊥ = ∞`,
`dim 𝒞 = dim 𝒞^⊥ = ∞`.

Proof (a direct form of the argument of Theorem 6.2). `M` is injective, so `V` is injective, and it
is onto `K` because `U(ran A) = ran M`; it exists by the closed graph theorem and is invertible by
the open mapping theorem. Let `Ψ (k, h) = (k + V h, A h)`; then `Ψ (S₁ ⊕ 2A) = T Ψ` and
`T z = Ψ (S₁ z₁ − J U z₂, 2 z₂)`. For `N ∈ Lat T`, `L = Ψ⁻¹(N)` is closed and
`(S₁ ⊕ 2A)`-invariant, so by Lemma 6.5 (with `c = 2`) `L = L₁ ⊕ L₂` with `L₁ ∈ {0, H ⊕ 0, K}` and
`L₂ ∈ {0, H}`; and `(S₁ z₁ − J U z₂, 2 z₂) ∈ L` for `z ∈ N`.
* `L₂ = 0`: then `z₂ = 0` for `z ∈ N`, so `N = Ψ(L) = L₁ ⊕ 0`, which is `0`, `𝒜` or `ℬ`.
* `L₂ = H`, `L₁ = 0`: then `S₁ z₁ = J U z₂`, i.e. `M z₁ = U z₂`, so `N ⊆ 𝒞`; and
  `𝒞 = Ψ(0 ⊕ H) ⊆ N` since `V` is onto. So `N = 𝒞`.
* `L₂ = H`, `L₁ ⊇ H ⊕ 0`: then `N ⊇ 𝒜 + 𝒞`, which is dense, so `N = K ⊕ H`.
Conversely the five subspaces are closed and invariant. The density of `𝒜 + 𝒞` and the dimension
counts are checked with explicit vectors; `𝒞^⊥` contains `(−G^* y, y)` for `G = U^* M`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

universe u

namespace PentagonProof

section Lattice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem prodSub_bot_bot :
    prodSub (⊥ : Submodule ℂ (WithLp 2 (H × ℂ))) (⊥ : Submodule ℂ H) = ⊥ := by
  ext z
  rw [DisjointProof.mem_prodSub, Submodule.mem_bot, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    exact GraphCrit.ext_fst_snd h1 h2
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem prodSub_top_bot :
    prodSub (⊤ : Submodule ℂ (WithLp 2 (H × ℂ))) (⊥ : Submodule ℂ H) = subB := by
  ext z
  rw [DisjointProof.mem_prodSub, Submodule.mem_bot, mem_subB]
  exact ⟨fun h => h.2, fun h => ⟨Submodule.mem_top, h⟩⟩

/-- **`Lat T = {0, 𝒜, ℬ, 𝒞, K ⊕ H}`**, from Lemma 6.5 through `Ψ`. -/
theorem lat_pentOp [CompleteSpace H] {A : H →L[ℂ] H} {x₁ : H} {U : H ≃ₗᵢ[ℂ] H}
    {V : H →L[ℂ] WithLp 2 (H × ℂ)}
    (hS1 : Lat (S1op A x₁) = {⊥, firstSummand, ⊤})
    (hdisj : Lat (blockOp (S1op A x₁) 0 ((2 : ℂ) • A)) =
      {L | ∃ L₁ ∈ Lat (S1op A x₁), ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ H)), L = prodSub L₁ L₂})
    (hMV : ∀ h, Mop A x₁ (V h) = U (A h)) (hVsurj : Function.Surjective V)
    (hperp : (subA ⊔ subC A x₁ U)ᗮ = ⊥) :
    Lat (pentOp A x₁ U V) = {⊥, subA, subB, subC A x₁ U, ⊤} := by
  ext N
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hN
    have hL : N.comap (psiOp A V : _ →ₗ[ℂ] _) ∈ Lat (blockOp (S1op A x₁) 0 ((2 : ℂ) • A)) := by
      refine ⟨hN.1.preimage (psiOp A V).continuous, fun p hp => ?_⟩
      show psiOp A V (blockOp (S1op A x₁) 0 ((2 : ℂ) • A) p) ∈ N
      rw [psiOp_intertwine A x₁ U V hMV]
      exact hN.2 _ hp
    rw [hdisj, Set.mem_ofPred_eq] at hL
    obtain ⟨L₁, hL₁, L₂, hL₂, hLeq⟩ := hL
    rw [hS1] at hL₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL₁ hL₂
    have hmemL : ∀ p, p ∈ prodSub L₁ L₂ ↔ psiOp A V p ∈ N := by
      intro p
      rw [← hLeq]
      exact Iff.rfl
    have key : ∀ z ∈ N,
        WithLp.toLp 2 (S1op A x₁ z.fst - Jop (U z.snd), (2 : ℂ) • z.snd) ∈ prodSub L₁ L₂ := by
      intro z hz
      rw [hmemL, ← pentOp_eq_psiOp A x₁ U V z]
      exact hN.2 z hz
    -- if `L₂ = H`, then `𝒞 = Ψ(0 ⊕ H) ⊆ N`
    have hC : L₂ = ⊤ → subC A x₁ U ≤ N := by
      rintro rfl z hz
      rw [mem_subC] at hz
      obtain ⟨h, hh⟩ := hVsurj z.fst
      have e : z = psiOp A V (WithLp.toLp 2 (0, h)) := by
        rw [psiOp_toLp]
        refine GraphCrit.ext_fst_snd ?_ ?_
        · show z.fst = 0 + V h
          rw [zero_add, hh]
        · show z.snd = A h
          rw [hz, ← hh, hMV, LinearIsometryEquiv.symm_apply_apply]
      rw [e, ← hmemL, DisjointProof.mem_prodSub]
      exact ⟨L₁.zero_mem, Submodule.mem_top⟩
    rcases hL₂ with rfl | rfl
    · -- `L₂ = 0`: `N = L₁ ⊕ 0`
      have hNeq : N = prodSub L₁ ⊥ := by
        ext z
        rw [DisjointProof.mem_prodSub, Submodule.mem_bot]
        constructor
        · intro hz
          have h1 := key z hz
          rw [DisjointProof.mem_prodSub, Submodule.mem_bot] at h1
          have h2 : (2 : ℂ) • z.snd = 0 := h1.2
          have hz2 : z.snd = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
          refine ⟨?_, hz2⟩
          have e : psiOp A V (WithLp.toLp 2 (z.fst, 0)) = z := by
            rw [psiOp_toLp, map_zero, map_zero, add_zero]
            exact GraphCrit.ext_fst_snd rfl hz2.symm
          have h3 : WithLp.toLp 2 (z.fst, (0 : H)) ∈ prodSub L₁ ⊥ := by
            rw [hmemL, e]
            exact hz
          exact h3.1
        · rintro ⟨h1, h2⟩
          have e : z = psiOp A V (WithLp.toLp 2 (z.fst, 0)) := by
            rw [psiOp_toLp, map_zero, map_zero, add_zero]
            exact GraphCrit.ext_fst_snd rfl h2
          rw [e, ← hmemL, DisjointProof.mem_prodSub, Submodule.mem_bot]
          exact ⟨h1, rfl⟩
      rcases hL₁ with rfl | rfl | rfl
      · left
        rw [hNeq]
        exact prodSub_bot_bot
      · right; left
        exact hNeq
      · right; right; left
        rw [hNeq]
        exact prodSub_top_bot
    · rcases hL₁ with rfl | hL₁
      · -- `L = 0 ⊕ H`: `N = 𝒞`
        right; right; right; left
        refine le_antisymm (fun z hz => ?_) (hC rfl)
        have h1 := key z hz
        rw [DisjointProof.mem_prodSub, Submodule.mem_bot] at h1
        have h2 : S1op A x₁ z.fst - Jop (U z.snd) = 0 := h1.1
        rw [sub_eq_zero, S1op_eq] at h2
        have h3 : Mop A x₁ z.fst = U z.snd := congrArg WithLp.fst h2
        rw [mem_subC, h3, LinearIsometryEquiv.symm_apply_apply]
      · -- `L ⊇ (H ⊕ 0) ⊕ H`: `N ⊇ 𝒜 + 𝒞`, so `N = K ⊕ H`
        right; right; right; right
        have hfs : (firstSummand : Submodule ℂ (WithLp 2 (H × ℂ))) ≤ L₁ := by
          rcases hL₁ with rfl | rfl
          · exact le_rfl
          · exact le_top
        have hA' : subA ≤ N := by
          intro z hz
          rw [mem_subA] at hz
          have e : z = psiOp A V (WithLp.toLp 2 (z.fst, 0)) := by
            rw [psiOp_toLp, map_zero, map_zero, add_zero]
            exact GraphCrit.ext_fst_snd rfl hz.2
          rw [e, ← hmemL, DisjointProof.mem_prodSub]
          exact ⟨hfs (GraphCrit.mem_firstSummand.2 hz.1), Submodule.mem_top⟩
        have hcl : (subA ⊔ subC A x₁ U).topologicalClosure = ⊤ :=
          Submodule.topologicalClosure_eq_top_iff.mpr hperp
        rw [eq_top_iff, ← hcl]
        exact Submodule.topologicalClosure_minimal _ (sup_le hA' (hC rfl)) hN.1
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact GraphCrit.bot_mem_Lat _
    · exact subA_mem_Lat A x₁ U V
    · exact GraphCrit.firstSummand_mem_Lat (S1op A x₁) _ _
    · exact subC_mem_Lat A x₁ U V hMV
    · exact GraphCrit.top_mem_Lat _

end Lattice

section Shape

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem subA_lt_subB : (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) < subB := by
  rw [IsConcreteLE.lt_iff_le_and_exists]
  refine ⟨fun z hz => (mem_subB).2 ((mem_subA).1 hz).2,
    WithLp.toLp 2 (WithLp.toLp 2 ((0 : H), (1 : ℂ)), (0 : H)), (mem_subB).2 rfl, fun h => ?_⟩
  exact one_ne_zero (show (1 : ℂ) = 0 from ((mem_subA).1 h).1)

theorem not_subA_le_subC {A : H →L[ℂ] H} {x₁ : H} (U : H ≃ₗᵢ[ℂ] H)
    (hinf : ¬ FiniteDimensional ℂ H) (hMinj : Function.Injective (Mop A x₁)) :
    ¬ subA ≤ subC A x₁ U := by
  intro hle
  obtain ⟨a, ha⟩ := JordanProof.exists_ne_zero_of_not_finiteDimensional hinf
  have hmem : (WithLp.toLp 2 (WithLp.toLp 2 (a, (0 : ℂ)), (0 : H)) :
      WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ subA := (mem_subA).2 ⟨rfl, rfl⟩
  have h1 : (0 : H) = U.symm (Mop A x₁ (WithLp.toLp 2 (a, (0 : ℂ)))) := (mem_subC A x₁ U).1 (hle hmem)
  have h2 : Mop A x₁ (WithLp.toLp 2 (a, (0 : ℂ))) = 0 := U.symm.map_eq_zero_iff.mp h1.symm
  have h3 : WithLp.toLp 2 (a, (0 : ℂ)) = 0 := hMinj (h2.trans (map_zero _).symm)
  exact ha (congrArg WithLp.fst h3)

theorem not_subC_le_subA (A : H →L[ℂ] H) (x₁ : H) (U : H ≃ₗᵢ[ℂ] H) :
    ¬ subC A x₁ U ≤ subA := by
  intro hle
  have h := (mem_subA).1 (hle (graphMap_mem_subC A x₁ U (WithLp.toLp 2 ((0 : H), (1 : ℂ)))))
  exact one_ne_zero (show (1 : ℂ) = 0 from h.1)

theorem not_subB_le_subC {A : H →L[ℂ] H} {x₁ : H} (U : H ≃ₗᵢ[ℂ] H) (hx0 : x₁ ≠ 0) :
    ¬ subB ≤ subC A x₁ U := by
  intro hle
  have hmem : (WithLp.toLp 2 (WithLp.toLp 2 ((0 : H), (1 : ℂ)), (0 : H)) :
      WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ subB := (mem_subB).2 rfl
  have h1 : (0 : H) = U.symm (Mop A x₁ (WithLp.toLp 2 ((0 : H), (1 : ℂ)))) :=
    (mem_subC A x₁ U).1 (hle hmem)
  rw [Mop_e] at h1
  exact hx0 (U.symm.map_eq_zero_iff.mp h1.symm)

theorem not_subC_le_subB {A : H →L[ℂ] H} {x₁ : H} (U : H ≃ₗᵢ[ℂ] H) (hx0 : x₁ ≠ 0) :
    ¬ subC A x₁ U ≤ subB := by
  intro hle
  have h : U.symm (Mop A x₁ (WithLp.toLp 2 ((0 : H), (1 : ℂ)))) = 0 :=
    (mem_subB).1 (hle (graphMap_mem_subC A x₁ U (WithLp.toLp 2 ((0 : H), (1 : ℂ)))))
  rw [Mop_e] at h
  exact hx0 (U.symm.map_eq_zero_iff.mp h)

theorem not_finiteDimensional_subA (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :=
  not_finiteDimensional_of_injective hinf _
    (((GraphCrit.incl₁ : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)) ∘L Jop :
      H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)) : H →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))
    (fun _ _ hab => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) hab)
    (fun _ => (mem_subA).2 ⟨rfl, rfl⟩)

/-- `ℬ ⊖ 𝒜 = 0 ⊕ ℂ ⊕ 0` is one-dimensional. -/
theorem finrank_subB_inf_subA_perp :
    Module.finrank ℂ ↥(subB ⊓ subAᗮ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) = 1 := by
  have hEq : (subB ⊓ subAᗮ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) =
      ℂ ∙ (WithLp.toLp 2 (WithLp.toLp 2 ((0 : H), (1 : ℂ)), (0 : H)) :
        WithLp 2 (WithLp 2 (H × ℂ) × H)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨hzB, hzA⟩ := Submodule.mem_inf.mp hz
      have hz2 : z.snd = 0 := (mem_subB).1 hzB
      have hz11 : z.fst.fst = 0 := by
        have h := Submodule.inner_right_of_mem_orthogonal
          ((mem_subA).2 ⟨rfl, rfl⟩ : (WithLp.toLp 2 (WithLp.toLp 2 (z.fst.fst, (0 : ℂ)), (0 : H)) :
            WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ subA) hzA
        have h' : (⟪z.fst.fst, z.fst.fst⟫_ℂ + ⟪(0 : ℂ), z.fst.snd⟫_ℂ) + ⟪(0 : H), z.snd⟫_ℂ = 0 := h
        rw [inner_zero_left, inner_zero_left, add_zero, add_zero] at h'
        exact inner_self_eq_zero.mp h'
      refine Submodule.mem_span_singleton.mpr ⟨z.fst.snd, ?_⟩
      refine GraphCrit.ext_fst_snd (GraphCrit.ext_fst_snd ?_ ?_) ?_
      · show z.fst.snd • (0 : H) = z.fst.fst
        rw [smul_zero, hz11]
      · show z.fst.snd • (1 : ℂ) = z.fst.snd
        rw [smul_eq_mul, mul_one]
      · show z.fst.snd • (0 : H) = z.snd
        rw [smul_zero, hz2]
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf]
      refine ⟨(mem_subB).2 rfl, ?_⟩
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' := (mem_subA).1 hu
      show (⟪u.fst.fst, (0 : H)⟫_ℂ + ⟪u.fst.snd, (1 : ℂ)⟫_ℂ) + ⟪u.snd, (0 : H)⟫_ℂ = 0
      rw [hu'.1, inner_zero_right, inner_zero_left, inner_zero_right, add_zero, add_zero]
  rw [hEq]
  refine finrank_span_singleton fun h => ?_
  exact one_ne_zero (show (1 : ℂ) = 0 from
    congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.snd) h)

theorem not_finiteDimensional_subB_perp (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ (subBᗮ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) := by
  refine not_finiteDimensional_of_injective hinf _
    ((GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)) :
      H →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))
    (fun _ _ hab => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.snd) hab)
    (fun y => ?_)
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hu2 : u.snd = 0 := (mem_subB).1 hu
  show ⟪u.fst, (0 : WithLp 2 (H × ℂ))⟫_ℂ + ⟪u.snd, y⟫_ℂ = 0
  rw [hu2, inner_zero_right, inner_zero_left, add_zero]

theorem not_finiteDimensional_subC (A : H →L[ℂ] H) (x₁ : H) (U : H ≃ₗᵢ[ℂ] H)
    (hinf : ¬ FiniteDimensional ℂ H) : ¬ FiniteDimensional ℂ (subC A x₁ U) :=
  not_finiteDimensional_of_injective hinf _
    (((graphMap ((U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁)) ∘L Jop :
      H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)) : H →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))
    (fun _ _ hab => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) hab)
    (fun a => graphMap_mem_subC A x₁ U (Jop a))

/-- `𝒞^⊥ ⊇ {(−G^* y, y)}` for `G = U^* M`, so `𝒞^⊥` is infinite-dimensional. -/
theorem not_finiteDimensional_subC_perp [CompleteSpace H] (A : H →L[ℂ] H) (x₁ : H)
    (U : H ≃ₗᵢ[ℂ] H) (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ (subC A x₁ U)ᗮ := by
  let G : WithLp 2 (H × ℂ) →L[ℂ] H := (U.symm.toContinuousLinearEquiv : H →L[ℂ] H) ∘L Mop A x₁
  let f : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × ℂ)) H).symm.toContinuousLinearMap ∘L
      ((-(ContinuousLinearMap.adjoint G)).prod (ContinuousLinearMap.id ℂ H))
  refine not_finiteDimensional_of_injective hinf _ (f : H →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))
    (fun _ _ hab => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.snd) hab)
    (fun y => ?_)
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hu2 : u.snd = G u.fst := (mem_subC A x₁ U).1 hu
  show ⟪u.fst, -(ContinuousLinearMap.adjoint G y)⟫_ℂ + ⟪u.snd, y⟫_ℂ = 0
  rw [hu2, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, neg_add_cancel]

end Shape

/-- The second part of Theorem 6.7, for a given `V` with `M V = U A`. -/
theorem pentagon_main {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} {x₁ : H} {U : H ≃ₗᵢ[ℂ] H} {V : H →L[ℂ] WithLp 2 (H × ℂ)}
    (hinf : ¬ FiniteDimensional ℂ H) (hA : IsTransitive A)
    (hx₁ : x₁ ∉ LinearMap.range (A : H →ₗ[ℂ] H)) (hMinj : Function.Injective (Mop A x₁))
    (hS1 : Lat (S1op A x₁) = {⊥, firstSummand, ⊤})
    (hdisj : Lat (blockOp (S1op A x₁) 0 ((2 : ℂ) • A)) =
      {L | ∃ L₁ ∈ Lat (S1op A x₁), ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ H)), L = prodSub L₁ L₂})
    (hMV : ∀ h, Mop A x₁ (V h) = U (A h)) (hVsurj : Function.Surjective V) :
    IsPentagon (pentOp A x₁ U V) subA subB (subC A x₁ U) ∧
      ¬ FiniteDimensional ℂ (subA : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ∧
      Module.finrank ℂ ↥(subB ⊓ subAᗮ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) = 1 ∧
      ¬ FiniteDimensional ℂ (subBᗮ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ∧
      ¬ FiniteDimensional ℂ (subC A x₁ U) ∧ ¬ FiniteDimensional ℂ (subC A x₁ U)ᗮ := by
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (Submodule.zero_mem _)
  have hperp : (subA ⊔ subC A x₁ U)ᗮ = ⊥ :=
    perp_sup_eq_bot A x₁ U fun y hy => eq_zero_of_inner_range hA hinf hy
  exact ⟨⟨lat_pentOp hS1 hdisj hMV hVsurj hperp, subA_lt_subB, not_subA_le_subC U hinf hMinj,
    not_subC_le_subA A x₁ U, not_subB_le_subC U hx0, not_subC_le_subB U hx0⟩,
    not_finiteDimensional_subA hinf, finrank_subB_inf_subA_perp,
    not_finiteDimensional_subB_perp hinf, not_finiteDimensional_subC A x₁ U hinf,
    not_finiteDimensional_subC_perp A x₁ U hinf⟩

end PentagonProof

open PentagonProof in
/-- **Theorem 6.7** (the pentagon), general form. -/
theorem thm_pentagon : stmt_thm_pentagon.{u} := by
  intro H _ _ _ _ A m x₁ U hinf hA hm hWex hbdd hx₁ hran
  have hAinj : Function.Injective A := JordanProof.injective_of_transitive hA hinf
  have hMinj : Function.Injective (Mop A x₁) := Mop_injective hAinj hx₁
  have hdisj := lem_disjoint H A m x₁ (2 : ℂ) hinf hA hm hWex hbdd hx₁
    (by rw [Complex.norm_two]; norm_num)
  refine ⟨?_, ?_⟩
  · obtain ⟨V₀, hV₀⟩ := exists_V hMinj hran
    refine ⟨ContinuousLinearEquiv.ofBijective V₀
      (LinearMap.ker_eq_bot.mpr (V_injective hAinj hV₀))
      (LinearMap.range_eq_top.mpr (V_surjective hMinj hran hV₀)), ?_⟩
    ext h
    exact hV₀ h
  · intro V hV
    have hMV : ∀ h, Mop A x₁ (V h) = U (A h) := fun h =>
      congrArg (fun F : H →L[ℂ] H => F h) hV
    exact pentagon_main hinf hA hx₁ hMinj hdisj.1 hdisj.2 hMV (V_surjective hMinj hran hMV)

end ISP
