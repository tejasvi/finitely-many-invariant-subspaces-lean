import ISP.GenPosE

/-!
# Lemma `lem:codim`

Setting `GPBase T Hm`, `T` in general position, `c ≰ d`.

* `fw71_restrict`: the image `B(C^{-1}(L))` of a closed subspace under a bounded `B`, if it lies in a closed `K` and
  `K ⊆ B(C^{-1}(L)) + G` with `G` finite-dimensional, is closed (`fw71_in`).
* `codim_one`: `{x ∈ H_c : x ∈ T H + H_d}` is `B(B^{-1}(H_c))` for `B(h, y) = T h + y` on `H ⊕ H_d` (`sumOp`). If it
  had finite codimension in `H_c` it would be closed; it contains `T H_c`, dense in `H_c`, so `H_c ⊆ T H + H_d`.
* `codim_two`: `{a ∈ H_d^⊥ : P_c a ∈ ran T_c^*}` is the image of `{(g, a) : T^* g - a ∈ H_c^⊥}` (`adjOp`) under
  `(g, a) ↦ a` (`sndOp`) on `H_c ⊕ H_d^⊥`. It contains `T^* H_d^⊥` (take `g = P_c y`; `T^* H_c^⊥ ⊆ H_c^⊥`), which is
  dense in `H_d^⊥` (if `u ⊥ T^* H_d^⊥` then `T u ∈ H_d`, so `u ∈ H_d`). Finite codimension would give the second
  condition of `lem:genposeq`, hence `H_c ⊆ T H + H_d`.
* `lem_codim : stmt_lem_codim`.
-/

namespace ISP
namespace GenPos

open scoped InnerProductSpace

/-- [FW71] for the image of a closed subspace `C^{-1}(L)` under `B`. -/
theorem fw71_restrict {E F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] (B : E →L[ℂ] F) (C : E →L[ℂ] F') (L : Submodule ℂ F') (hL : IsClosed (L : Set F'))
    (K G : Submodule ℂ F) (hK : IsClosed (K : Set F)) [FiniteDimensional ℂ ↥G]
    (hBK : ∀ e, C e ∈ L → B e ∈ K) (hKG : K ≤ (L.comap (C : E →ₗ[ℂ] F')).map (B : E →ₗ[ℂ] F) ⊔ G) :
    IsClosed (((L.comap (C : E →ₗ[ℂ] F')).map (B : E →ₗ[ℂ] F) : Submodule ℂ F) : Set F) := by
  have hN : IsClosed ((L.comap (C : E →ₗ[ℂ] F') : Submodule ℂ E) : Set E) := hL.preimage C.continuous
  have : CompleteSpace ↥(L.comap (C : E →ₗ[ℂ] F')) := hN.completeSpace_coe
  have hrange : LinearMap.range ((B ∘L (L.comap (C : E →ₗ[ℂ] F')).subtypeL :
      ↥(L.comap (C : E →ₗ[ℂ] F')) →L[ℂ] F) : ↥(L.comap (C : E →ₗ[ℂ] F')) →ₗ[ℂ] F) =
      (L.comap (C : E →ₗ[ℂ] F')).map (B : E →ₗ[ℂ] F) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  rw [← hrange]
  refine fw71_in _ K G hK (fun v => hBK _ v.2) ?_
  rw [hrange]
  exact hKG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `(h, y) ↦ T h + y` on `H ⊕ K`. -/
noncomputable def sumOp (T : H →L[ℂ] H) (K : Submodule ℂ H) : WithLp 2 (H × ↥K) →L[ℂ] H :=
  T ∘L WithLp.fstL 2 ℂ H ↥K + K.subtypeL ∘L WithLp.sndL 2 ℂ H ↥K

omit [CompleteSpace H] in
theorem sumOp_apply (T : H →L[ℂ] H) (K : Submodule ℂ H) (v : WithLp 2 (H × ↥K)) :
    sumOp T K v = T v.fst + (v.snd : H) := by
  simp [sumOp]

/-- `(g, a) ↦ T^* g - a` on `K_c ⊕ K_d^⊥`. -/
noncomputable def adjOp (T : H →L[ℂ] H) (Kc Kd : Submodule ℂ H) : WithLp 2 (↥Kc × ↥Kdᗮ) →L[ℂ] H :=
  ContinuousLinearMap.adjoint T ∘L Kc.subtypeL ∘L WithLp.fstL 2 ℂ ↥Kc ↥Kdᗮ -
    Kdᗮ.subtypeL ∘L WithLp.sndL 2 ℂ ↥Kc ↥Kdᗮ

theorem adjOp_apply (T : H →L[ℂ] H) (Kc Kd : Submodule ℂ H) (v : WithLp 2 (↥Kc × ↥Kdᗮ)) :
    adjOp T Kc Kd v = ContinuousLinearMap.adjoint T (v.fst : H) - (v.snd : H) := by
  simp [adjOp]

/-- `(g, a) ↦ a` on `K_c ⊕ K_d^⊥`. -/
noncomputable def sndOp (Kc Kd : Submodule ℂ H) : WithLp 2 (↥Kc × ↥Kdᗮ) →L[ℂ] H :=
  Kdᗮ.subtypeL ∘L WithLp.sndL 2 ℂ ↥Kc ↥Kdᗮ

omit [CompleteSpace H] in
theorem sndOp_apply (Kc Kd : Submodule ℂ H) (v : WithLp 2 (↥Kc × ↥Kdᗮ)) : sndOp Kc Kd v = (v.snd : H) := by
  simp [sndOp]

variable {M : Type*} [Lattice M] [BoundedOrder M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

/-- First half of `lem:codim`. -/
theorem codim_one [Finite M] (S : GPBase T Hm) (hgp : InGenPos T Hm) {c d : M} (hcd : ¬ c ≤ d) :
    InfCodimIn (Hm c ⊓ (LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d)) (Hm c) := by
  intro G hG hle
  have : CompleteSpace ↥(Hm d) := (mem_lat S d).1.completeSpace_coe
  have hcl := fw71_restrict (sumOp T (Hm d)) (sumOp T (Hm d)) (Hm c) (mem_lat S c).1 (Hm c) G
    (mem_lat S c).1 (fun _ h => h) (by
      refine hle.trans (sup_le_sup_right ?_ G)
      rintro x ⟨hxc, hx⟩
      obtain ⟨a, ⟨h, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      have e : sumOp T (Hm d) (WithLp.toLp 2 (h, (⟨y, hy⟩ : ↥(Hm d)))) = T h + y := by
        rw [sumOp_apply]
        rfl
      refine ⟨WithLp.toLp 2 (h, ⟨y, hy⟩), ?_, e⟩
      show sumOp T (Hm d) _ ∈ Hm c
      rw [e]
      exact hxc)
  have hTc : (Hm c).map (T : H →ₗ[ℂ] H) ≤
      ((Hm c).comap (sumOp T (Hm d) : WithLp 2 (H × ↥(Hm d)) →ₗ[ℂ] H)).map
        (sumOp T (Hm d) : WithLp 2 (H × ↥(Hm d)) →ₗ[ℂ] H) := by
    rintro _ ⟨x, hx, rfl⟩
    have e : sumOp T (Hm d) (WithLp.toLp 2 (x, (0 : ↥(Hm d)))) = T x := by
      rw [sumOp_apply]
      simp
    refine ⟨WithLp.toLp 2 (x, 0), ?_, e⟩
    show sumOp T (Hm d) _ ∈ Hm c
    rw [e]
    exact (mem_lat S c).2 x hx
  have hle2 := (closure_map_eq S c).ge.trans (Submodule.topologicalClosure_minimal _ hTc hcl)
  refine hgp c d hcd fun x hx => ?_
  obtain ⟨v, -, rfl⟩ := hle2 hx
  show sumOp T (Hm d) v ∈ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d
  rw [sumOp_apply]
  exact Submodule.mem_sup.mpr ⟨T v.fst, LinearMap.mem_range_self _ _, (v.snd : H), v.snd.2, rfl⟩

/-- Second half of `lem:codim`. -/
theorem codim_two [Finite M] (S : GPBase T Hm) (hgp : InGenPos T Hm) {c d : M} (hcd : ¬ c ≤ d) :
    InfCodimIn (adjRangeIn T (Hm c) (Hm d)) (Hm d)ᗮ := by
  intro G hG hle
  have : CompleteSpace ↥(Hm c) := (mem_lat S c).1.completeSpace_coe
  have : CompleteSpace ↥(Hm d) := (mem_lat S d).1.completeSpace_coe
  have hW : adjRangeIn T (Hm c) (Hm d) ≤ ((Hm c)ᗮ.comap (adjOp T (Hm c) (Hm d) :
      WithLp 2 (↥(Hm c) × ↥(Hm d)ᗮ) →ₗ[ℂ] H)).map (sndOp (Hm c) (Hm d) :
        WithLp 2 (↥(Hm c) × ↥(Hm d)ᗮ) →ₗ[ℂ] H) := by
    rintro a ⟨ha, g, hg, hga⟩
    refine ⟨WithLp.toLp 2 ((⟨g, hg⟩ : ↥(Hm c)), (⟨a, ha⟩ : ↥(Hm d)ᗮ)), ?_, ?_⟩
    · show adjOp T (Hm c) (Hm d) _ ∈ (Hm c)ᗮ
      rw [adjOp_apply]
      exact hga
    · show sndOp (Hm c) (Hm d) _ = a
      rw [sndOp_apply]
      rfl
  have hcl := fw71_restrict (sndOp (Hm c) (Hm d)) (adjOp T (Hm c) (Hm d)) (Hm c)ᗮ
    (Submodule.isClosed_orthogonal _) (Hm d)ᗮ G (Submodule.isClosed_orthogonal _)
    (fun v _ => by rw [sndOp_apply]; exact v.snd.2) (hle.trans (sup_le_sup_right hW G))
  have hadj : ∀ m : M, ∀ y ∈ (Hm m)ᗮ, ContinuousLinearMap.adjoint T y ∈ (Hm m)ᗮ := by
    intro m y hy
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal ((mem_lat S m).2 u hu) hy
  have hTD : (Hm d)ᗮ.map (ContinuousLinearMap.adjoint T : H →ₗ[ℂ] H) ≤
      ((Hm c)ᗮ.comap (adjOp T (Hm c) (Hm d) : WithLp 2 (↥(Hm c) × ↥(Hm d)ᗮ) →ₗ[ℂ] H)).map
        (sndOp (Hm c) (Hm d) : WithLp 2 (↥(Hm c) × ↥(Hm d)ᗮ) →ₗ[ℂ] H) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨WithLp.toLp 2 ((⟨(Hm c).starProjection y, (Hm c).starProjection_apply_mem y⟩ : ↥(Hm c)),
      (⟨ContinuousLinearMap.adjoint T y, hadj d y hy⟩ : ↥(Hm d)ᗮ)), ?_, ?_⟩
    · show adjOp T (Hm c) (Hm d) _ ∈ (Hm c)ᗮ
      rw [adjOp_apply]
      show ContinuousLinearMap.adjoint T ((Hm c).starProjection y) - ContinuousLinearMap.adjoint T y ∈
        (Hm c)ᗮ
      rw [← map_sub]
      apply hadj c
      have h1 := (Hm c).sub_starProjection_mem_orthogonal y
      have e : (Hm c).starProjection y - y = -(y - (Hm c).starProjection y) := by abel
      rw [e]
      exact (Hm c)ᗮ.neg_mem h1
    · show sndOp (Hm c) (Hm d) _ = _
      rw [sndOp_apply]
      rfl
  have hdense : (Hm d)ᗮ ≤ ((Hm d)ᗮ.map (ContinuousLinearMap.adjoint T : H →ₗ[ℂ] H)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro v hv
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    have hTu : T u ∈ Hm d := by
      apply (Submodule.orthogonal_orthogonal (Hm d)).le
      rw [Submodule.mem_orthogonal]
      intro y hy
      have h1 := hu (ContinuousLinearMap.adjoint T y) ⟨y, hy, rfl⟩
      rw [ContinuousLinearMap.adjoint_inner_left] at h1
      exact h1
    exact Submodule.inner_right_of_mem_orthogonal ((comap_eq S d).le hTu) hv
  have hle2 := hdense.trans (Submodule.topologicalClosure_minimal _ hTD hcl)
  have hcond2 : (Hm d)ᗮ ≤ adjRangeIn T (Hm c) (Hm d) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := hle2 ha
    have hv' : adjOp T (Hm c) (Hm d) v ∈ (Hm c)ᗮ := hv
    rw [adjOp_apply] at hv'
    refine ⟨?_, (v.fst : H), v.fst.2, ?_⟩
    · show sndOp (Hm c) (Hm d) v ∈ (Hm d)ᗮ
      rw [sndOp_apply]
      exact v.snd.2
    · show ContinuousLinearMap.adjoint T (v.fst : H) - sndOp (Hm c) (Hm d) v ∈ (Hm c)ᗮ
      rw [sndOp_apply]
      exact hv'
  obtain ⟨Z, hZd, hZ⟩ := exists_Z_of_adj S hcond2
  exact hgp c d hcd (genposeq_of_Z S hZd hZ).1

end GenPos

/-- **Lemma `lem:codim`.** -/
theorem lem_codim : stmt_lem_codim := by
  intro H _ _ _ M _ _ _ T Hm S hgp c d hcd
  exact ⟨GenPos.codim_one S hgp hcd, GenPos.codim_two S hgp hcd⟩

end ISP
