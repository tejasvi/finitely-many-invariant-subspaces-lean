import ISP.Spec7
import ISP.ThmD

/-!
# Theorem 8.1(b) from Theorem 8.1(a), by duality

`Lat T* = {m^⊥ : m ∈ Lat T}`, and `m ↦ m^⊥` is an order-reversing bijection `Lat T → Lat T*`, an
involution on closed subspaces. Under it a cover `a ⋖ b` of `Lat T` corresponds to the cover
`b^⊥ ⋖ a^⊥` of `Lat T*`, whose gap `a^⊥ ⊖ b^⊥ = b ⊖ a` is the same, and `(T − μ) b ⊆ a` gives
`(T* − μ̄) a^⊥ ⊆ b^⊥`; so `1`-covers with eigenvalue `μ` correspond to `1`-covers with eigenvalue `μ̄`.

Proof of (b): apply (a) to `T*`, the `1`-cover `x'^⊥ ⋖ x^⊥` with eigenvalue `μ̄`, and `y = z^⊥`;
here `x'^⊥ ≤ z^⊥`, `x^⊥ ≰ z^⊥`, and `x^⊥ ∨ z^⊥ = (x ⊓ z)^⊥`, `w^⊥ ∨ x^⊥ = (w ⊓ x)^⊥` for closed
subspaces. The isomorphism `[x'^⊥, z^⊥] × 2 ≅ [x'^⊥, x^⊥ ∨ z^⊥]` of (a) is transported back along
`w ↦ w^⊥` on both sides and `b ↦ ¬b` on `2`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace NecDual

/-- Transport of an isomorphism `β × 2 ≃o γ` along order-reversing bijections `α ≃ β` and `δ ≃ γ`,
with the order of `2` reversed. -/
theorem exists_dual_iso {α β γ δ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ]
    [PartialOrder δ] (φ : α ≃ β) (hφ : ∀ w w', φ w ≤ φ w' ↔ w' ≤ w)
    (ψ : δ ≃ γ) (hψ : ∀ q q', ψ q ≤ ψ q' ↔ q' ≤ q) (e : (β × Bool) ≃o γ) :
    ∃ e' : (α × Bool) ≃o δ, ∀ p, e' p = ψ.symm (e (φ p.1, !p.2)) := by
  have hψ' : ∀ X Y, ψ.symm X ≤ ψ.symm Y ↔ Y ≤ X := fun X Y => by
    rw [← hψ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hbool : ∀ b b' : Bool, ((!b) ≤ (!b')) ↔ b' ≤ b := by
    intro b b'
    cases b <;> cases b' <;> decide
  refine ⟨{ toFun := fun p => ψ.symm (e (φ p.1, !p.2))
            invFun := fun q => (φ.symm (e.symm (ψ q)).1, !(e.symm (ψ q)).2)
            left_inv := fun p => ?_
            right_inv := fun q => ?_
            map_rel_iff' := ?_ }, fun p => rfl⟩
  · simp only [Equiv.apply_symm_apply, OrderIso.symm_apply_apply, Equiv.symm_apply_apply,
      Bool.not_not, Prod.mk.eta]
  · simp only [Equiv.apply_symm_apply, Bool.not_not, Prod.mk.eta, OrderIso.apply_symm_apply,
      Equiv.symm_apply_apply]
  · intro p p'
    show ψ.symm (e (φ p.1, !p.2)) ≤ ψ.symm (e (φ p'.1, !p'.2)) ↔ p ≤ p'
    rw [hψ', OrderIso.le_iff_le, Prod.mk_le_mk, hφ, hbool, Prod.le_def]

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem orth_orth_of_mem_Lat {T : H →L[ℂ] H} {M : Submodule ℂ H} (hM : M ∈ Lat T) : Mᗮᗮ = M := by
  have := hasOrthogonalProjection_of_isClosed hM.1
  exact Submodule.orthogonal_orthogonal M

/-- `L ∈ Lat T*` implies `Lᗮ ∈ Lat T`. -/
theorem orth_mem_Lat_of_adjoint {T : H →L[ℂ] H} {L : Submodule ℂ H}
    (hL : L ∈ Lat (ContinuousLinearMap.adjoint T)) : Lᗮ ∈ Lat T := by
  have h0 := orthogonal_mem_Lat_adjoint hL
  rwa [ContinuousLinearMap.adjoint_adjoint] at h0

/-- `Lat T*` is finite when `Lat T` is. -/
theorem finite_Lat_adjoint {T : H →L[ℂ] H} (hfin : (Lat T).Finite) :
    (Lat (ContinuousLinearMap.adjoint T)).Finite :=
  (hfin.image fun M : Submodule ℂ H => Mᗮ).subset fun L hL =>
    ⟨Lᗮ, orth_mem_Lat_of_adjoint hL, orth_orth_of_mem_Lat hL⟩

theorem orth_mem_latIcc {T : H →L[ℂ] H} {a b w : Submodule ℂ H} (hw : w ∈ latIcc T a b) :
    wᗮ ∈ latIcc (ContinuousLinearMap.adjoint T) bᗮ aᗮ :=
  ⟨orthogonal_mem_Lat_adjoint hw.1, Submodule.orthogonal_le hw.2.2, Submodule.orthogonal_le hw.2.1⟩

theorem orth_mem_latIcc_of_adjoint {T : H →L[ℂ] H} {a b L : Submodule ℂ H} (ha : a ∈ Lat T)
    (hb : b ∈ Lat T) (hL : L ∈ latIcc (ContinuousLinearMap.adjoint T) bᗮ aᗮ) :
    Lᗮ ∈ latIcc T a b := by
  refine ⟨orth_mem_Lat_of_adjoint hL.1, ?_, ?_⟩
  · have h := Submodule.orthogonal_le hL.2.2
    rwa [orth_orth_of_mem_Lat ha] at h
  · have h := Submodule.orthogonal_le hL.2.1
    rwa [orth_orth_of_mem_Lat hb] at h

/-- A cover `a ⋖ b` of `Lat T` gives the cover `b^⊥ ⋖ a^⊥` of `Lat T*`. -/
theorem isCoverIn_adjoint {T : H →L[ℂ] H} {a b : Submodule ℂ H} (h : IsCoverIn T a b) :
    IsCoverIn (ContinuousLinearMap.adjoint T) bᗮ aᗮ := by
  obtain ⟨ha, hb, hab, hcov⟩ := h
  refine ⟨orthogonal_mem_Lat_adjoint hb, orthogonal_mem_Lat_adjoint ha, ?_, ?_⟩
  · refine lt_of_le_of_ne (Submodule.orthogonal_le hab.le) fun he => hab.ne ?_
    rw [← orth_orth_of_mem_Lat ha, ← orth_orth_of_mem_Lat hb, he]
  · intro L hL hbL hLa
    have hL' : Lᗮ ∈ latIcc T a b := orth_mem_latIcc_of_adjoint ha hb ⟨hL, hbL, hLa⟩
    have hLL : Lᗮᗮ = L := orth_orth_of_mem_Lat hL
    rcases hcov _ hL'.1 hL'.2.1 hL'.2.2 with h | h
    · right
      rw [← hLL, h]
    · left
      rw [← hLL, h]

/-- `(T − μ) b ⊆ a` implies `(T* − μ̄) a^⊥ ⊆ b^⊥`. -/
theorem eigen_adjoint {T : H →L[ℂ] H} {a b : Submodule ℂ H} {μ : ℂ}
    (h : ∀ v ∈ b, T v - μ • v ∈ a) :
    ∀ v ∈ aᗮ, ContinuousLinearMap.adjoint T v - starRingEnd ℂ μ • v ∈ bᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal]
  intro u hu
  have h1 : ⟪T u - μ • u, v⟫_ℂ = 0 := (Submodule.mem_orthogonal a v).1 hv _ (h u hu)
  rw [inner_sub_left, inner_smul_left] at h1
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
  exact h1

/-- A `1`-cover `a ⋖ b` of `Lat T` with eigenvalue `μ` gives the `1`-cover `b^⊥ ⋖ a^⊥` of `Lat T*`
with eigenvalue `μ̄`. -/
theorem isOneCover_adjoint {T : H →L[ℂ] H} {a b : Submodule ℂ H} {μ : ℂ}
    (h : IsOneCover T a b μ) :
    IsOneCover (ContinuousLinearMap.adjoint T) bᗮ aᗮ (starRingEnd ℂ μ) := by
  obtain ⟨⟨hcov, hdim⟩, heig⟩ := h
  refine ⟨⟨isCoverIn_adjoint hcov, ?_⟩, eigen_adjoint heig⟩
  rw [orth_orth_of_mem_Lat hcov.2.1, inf_comm]
  exact hdim

theorem isOneCover_of_adjoint {T : H →L[ℂ] H} {a b : Submodule ℂ H} {μ : ℂ} (ha : a ∈ Lat T)
    (hb : b ∈ Lat T) (h : IsOneCover (ContinuousLinearMap.adjoint T) bᗮ aᗮ (starRingEnd ℂ μ)) :
    IsOneCover T a b μ := by
  have h1 := isOneCover_adjoint h
  rwa [ContinuousLinearMap.adjoint_adjoint, orth_orth_of_mem_Lat ha, orth_orth_of_mem_Lat hb,
    starRingEnd_self_apply] at h1

/-- `w^⊥ ∨ x^⊥ = (w ⊓ x)^⊥` for closed `w`, `x`. -/
theorem latSup_orth_eq {T : H →L[ℂ] H} {w x : Submodule ℂ H} (hw : w ∈ Lat T) (hx : x ∈ Lat T) :
    latSup wᗮ xᗮ = (w ⊓ x)ᗮ := by
  have h1 : (wᗮ ⊔ xᗮ)ᗮ = w ⊓ x := by
    rw [← Submodule.inf_orthogonal, orth_orth_of_mem_Lat hw, orth_orth_of_mem_Lat hx]
  unfold latSup
  rw [← Submodule.orthogonal_orthogonal_eq_closure, h1]

/-- `w ↦ w^⊥`, from the interval `[a, b]` of `Lat T` onto the interval `[b', a']` of `Lat T*`, where
`a' = a^⊥` and `b' = b^⊥`. -/
noncomputable def iccPerp (T : H →L[ℂ] H) {a b a' b' : Submodule ℂ H} (ha : a ∈ Lat T)
    (hb : b ∈ Lat T) (ha' : a' = aᗮ) (hb' : b' = bᗮ) :
    ↥(latIcc T a b) ≃ ↥(latIcc (ContinuousLinearMap.adjoint T) b' a') where
  toFun w := ⟨(w : Submodule ℂ H)ᗮ, by rw [ha', hb']; exact orth_mem_latIcc w.2⟩
  invFun L := ⟨(L : Submodule ℂ H)ᗮ,
    orth_mem_latIcc_of_adjoint ha hb (by rw [← ha', ← hb']; exact L.2)⟩
  left_inv w := Subtype.ext (orth_orth_of_mem_Lat w.2.1)
  right_inv L := Subtype.ext (orth_orth_of_mem_Lat L.2.1)

theorem iccPerp_le_iff (T : H →L[ℂ] H) {a b a' b' : Submodule ℂ H} (ha : a ∈ Lat T)
    (hb : b ∈ Lat T) (ha' : a' = aᗮ) (hb' : b' = bᗮ) (w w' : ↥(latIcc T a b)) :
    iccPerp T ha hb ha' hb' w ≤ iccPerp T ha hb ha' hb' w' ↔ w' ≤ w := by
  have := hasOrthogonalProjection_of_isClosed w.2.1.1
  have := hasOrthogonalProjection_of_isClosed w'.2.1.1
  show (w : Submodule ℂ H)ᗮ ≤ (w' : Submodule ℂ H)ᗮ ↔ (w' : Submodule ℂ H) ≤ w
  exact Submodule.orthogonal_le_orthogonal_iff

end Hilbert

end NecDual

open NecDual in
/-- **Theorem 8.1(b)** (version 2), from Theorem 8.1(a) applied to `T*`. -/
theorem thm_nec_b_of_a (ha : stmt_thm_nec_a.{u}) : stmt_thm_nec_b.{u} := by
  intro H _ _ _ T hfin x x' μ hxx' z hz hzx' hzx
  have hxL : x ∈ Lat T := hxx'.1.1.1
  have hx'L : x' ∈ Lat T := hxx'.1.1.2.1
  have hnle : ¬ xᗮ ≤ zᗮ := fun h => hzx (by
    have h1 := Submodule.orthogonal_le h
    rwa [orth_orth_of_mem_Lat hz, orth_orth_of_mem_Lat hxL] at h1)
  obtain ⟨hA1, ⟨e, he⟩, hA3⟩ := ha H (ContinuousLinearMap.adjoint T) (finite_Lat_adjoint hfin)
    x'ᗮ xᗮ (starRingEnd ℂ μ) (isOneCover_adjoint hxx') zᗮ (orthogonal_mem_Lat_adjoint hz)
    (Submodule.orthogonal_le hzx') hnle
  refine ⟨?_, ?_, ?_⟩
  · -- no `1`-cover in `[z, x']` has eigenvalue `μ`
    intro a haI b hbI hab
    exact hA1 bᗮ (orth_mem_latIcc hbI) aᗮ (orth_mem_latIcc haI) (isOneCover_adjoint hab)
  · -- the isomorphism `[z, x'] × 2 ≅ [x ⊓ z, x']`
    have hxz : x ⊓ z ∈ Lat T := inf_mem_Lat hxL hz
    obtain ⟨e', he'⟩ := exists_dual_iso (iccPerp T hz hx'L rfl rfl)
      (iccPerp_le_iff T hz hx'L rfl rfl)
      (iccPerp T hxz hx'L (latSup_orth_eq hxL hz) rfl)
      (iccPerp_le_iff T hxz hx'L (latSup_orth_eq hxL hz) rfl) e
    refine ⟨e', fun w => ⟨?_, ?_⟩⟩
    · rw [he']
      show ((e (iccPerp T hz hx'L rfl rfl w, false) : Submodule ℂ H))ᗮ = w
      rw [(he _).1]
      exact orth_orth_of_mem_Lat w.2.1
    · rw [he']
      show ((e (iccPerp T hz hx'L rfl rfl w, true) : Submodule ℂ H))ᗮ = (w : Submodule ℂ H) ⊓ x
      rw [(he _).2]
      show (latSup (w : Submodule ℂ H)ᗮ xᗮ)ᗮ = (w : Submodule ℂ H) ⊓ x
      rw [latSup_orth_eq w.2.1 hxL]
      exact orth_orth_of_mem_Lat (inf_mem_Lat w.2.1 hxL)
  · -- every `w ⊓ x ⋖ w` is a `1`-cover with eigenvalue `μ`
    intro w hw
    have h1 := hA3 wᗮ (orth_mem_latIcc hw)
    rw [latSup_orth_eq hw.1 hxL] at h1
    exact isOneCover_of_adjoint (inf_mem_Lat hw.1 hxL) hw.1 h1

end ISP
