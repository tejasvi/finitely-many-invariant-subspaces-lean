import ISP.GapDoub
import ISP.DoubF3

/-!
# Invariants of iterated doublings

* `NoDayPair L δ`: no two `1`-covers `f, g` lie in one translation class of covers (translation through arbitrary
  covers) with `f⁺ ≤ g⁻`. It holds for assignments with constant value `∞`, is invariant under isomorphism, and is
  preserved by Day's doubling of any convex set (the computation of Lemma 9.2 of version 3; a cover with two lifts
  translates to a lift); so it holds along iterated Day's doublings (`noDayPair_of_isDayDoubIter`).
* `SmallCong L δ`: there is no `1`-cover, or some `1`-cover generates a congruence whose classes have at most two
  elements. It is invariant under isomorphism and holds after every twisted doubling step: a new cover generates a
  congruence inside the kernel of the projection (`doub_kernel`); if no cover is new (`C = ∅`), the doubling is
  isomorphic to the previous lattice (`smallCong_of_isTwistDoubIter`).
-/

namespace ISP
namespace Gap

open DoubCore

/-! ### Transport along order isomorphisms -/

section Transport

variable {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]

lemma sameClassTrue_map (e : L₁ ≃o L₂) {p q : L₁ × L₁} (hpq : SameClass L₁ (fun _ _ => true) p q) :
    SameClass L₂ (fun _ _ => true) (e p.1, e p.2) (e q.1, e q.2) := by
  have hone : ∀ p : L₁ × L₁, IsOneCov (fun _ _ => true) p.1 p.2 →
      IsOneCov (fun _ _ => true) (e p.1) (e p.2) := fun p hp => ⟨(orderIso_covBy_iff e).mpr hp.1, rfl⟩
  induction hpq with
  | rel a b hab =>
    refine Relation.EqvGen.rel _ _ ⟨hone a hab.1, hone b hab.2.1, ?_⟩
    rcases hab.2.2 with hup | hdn
    · left
      refine ⟨(orderIso_covBy_iff e).mpr hup.1, (orderIso_covBy_iff e).mpr hup.2.1,
        e.le_iff_le.mpr hup.2.2.1, fun hle => hup.2.2.2.1 (e.le_iff_le.mp hle), ?_⟩
      rw [hup.2.2.2.2, map_sup]
    · right
      refine ⟨(orderIso_covBy_iff e).mpr hdn.1, (orderIso_covBy_iff e).mpr hdn.2.1,
        e.le_iff_le.mpr hdn.2.2.1, fun hle => hdn.2.2.2.1 (e.le_iff_le.mp hle), ?_⟩
      rw [hdn.2.2.2.2, map_inf]
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma congGen_map (e : L₁ ≃o L₂) {a b x y : L₁} (h : CongGen a b x y) : CongGen (e a) (e b) (e x) (e y) := by
  intro θ hθ hab
  let θ' : L₁ → L₁ → Prop := fun u v => θ (e u) (e v)
  have hθ' : IsLatCong θ' := by
    refine ⟨⟨fun u => hθ.1.refl _, fun h => hθ.1.symm h, fun h1 h2 => hθ.1.trans h1 h2⟩, fun u v w huv => ?_⟩
    have := hθ.2 (e u) (e v) (e w) huv
    refine ⟨?_, ?_⟩
    · show θ (e (u ⊔ w)) (e (v ⊔ w))
      rw [map_sup, map_sup]; exact this.1
    · show θ (e (u ⊓ w)) (e (v ⊓ w))
      rw [map_inf, map_inf]; exact this.2
  exact h θ' hθ' hab

end Transport

/-! ### `NoDayPair` -/

/-- No two `1`-covers in one translation class of covers with `f⁺ ≤ g⁻`. -/
def NoDayPair (L : Type*) [Lattice L] (δ : L → L → Bool) : Prop :=
  ¬ ∃ f g : L × L, IsOneCov δ f.1 f.2 ∧ IsOneCov δ g.1 g.2 ∧ SameClass L (fun _ _ => true) f g ∧ f.2 ≤ g.1

lemma noDayPair_map {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] {δ₁ : L₁ → L₁ → Bool} {δ₂ : L₂ → L₂ → Bool}
    (e : L₁ ≃o L₂) (hδ : ∀ a b, a ⋖ b → δ₁ a b = δ₂ (e a) (e b)) (h : NoDayPair L₁ δ₁) : NoDayPair L₂ δ₂ := by
  rintro ⟨f, g, hf, hg, hfg, hle⟩
  have hone : ∀ p : L₂ × L₂, IsOneCov δ₂ p.1 p.2 → IsOneCov δ₁ (e.symm p.1) (e.symm p.2) := fun p hp => by
    have hc : e.symm p.1 ⋖ e.symm p.2 := (orderIso_covBy_iff e.symm).mpr hp.1
    refine ⟨hc, ?_⟩
    rw [hδ _ _ hc]
    simpa using hp.2
  apply h
  refine ⟨(e.symm f.1, e.symm f.2), (e.symm g.1, e.symm g.2), hone f hf, hone g hg, sameClassTrue_map e.symm hfg,
    e.symm.le_iff_le.mpr hle⟩

section DayStep

variable {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M}

private lemma up_step' (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    {e₁ e₂ : DoubCarrier M C × DoubCarrier M C}
    (h1 : e₁.1 ⋖ e₁.2) (h2 : e₂.1 ⋖ e₂.2) (hup : IsUpTrans e₁ e₂) :
    (doubProj e₁.1 = doubProj e₁.2 ↔ doubProj e₂.1 = doubProj e₂.2) ∧
    (doubProj e₁.1 ≠ doubProj e₁.2 →
      IsUpTrans (doubProj e₁.1, doubProj e₁.2) (doubProj e₂.1, doubProj e₂.2)) := by
  by_cases heq1 : doubProj e₁.1 = doubProj e₁.2
  · have hle : doubProj e₁.1 ≤ doubProj e₂.1 := ((le_iff_twistLE hT _ _).mp hup.2.2.1).1
    have heq2 : doubProj e₂.1 = doubProj e₂.2 := by
      rw [hup.2.2.2.2, doubProj_sup hT, ← heq1]; exact (sup_eq_left.mpr hle).symm
    exact ⟨⟨fun _ => heq2, fun _ => heq1⟩, fun h => absurd heq1 h⟩
  · have hcov1 := proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h1 heq1
    have hc := (day_covBy_iff_of_ne hC hT heq1).mp h1
    have hnotle : ¬ doubProj e₁.2 ≤ doubProj e₂.1 := fun hle =>
      hup.2.2.2.1 ((le_iff_twistLE hT _ _).mpr ⟨hle, fun hb2 ha'C ha'2 =>
        ((le_iff_twistLE hT _ _).mp hup.2.2.1).2
          (hc.2.2.2 hb2 (doubCarrier_mem_of_snd_true hb2)).2 ha'C ha'2⟩)
    have hproj2 : doubProj e₂.2 = doubProj e₂.1 ⊔ doubProj e₁.2 := by
      rw [hup.2.2.2.2, doubProj_sup hT]
    have hne2 : doubProj e₂.1 ≠ doubProj e₂.2 := fun heq =>
      hnotle (by rw [hproj2] at heq; exact le_sup_right.trans heq.symm.le)
    refine ⟨⟨fun h => absurd h heq1, fun h => absurd h hne2⟩, fun _ =>
      ⟨hcov1, proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h2 hne2,
        ((le_iff_twistLE hT _ _).mp hup.2.2.1).1, hnotle, hproj2⟩⟩

private lemma down_step' (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    {e₁ e₂ : DoubCarrier M C × DoubCarrier M C}
    (h1 : e₁.1 ⋖ e₁.2) (h2 : e₂.1 ⋖ e₂.2) (hdn : IsDownTrans e₁ e₂) :
    (doubProj e₁.1 = doubProj e₁.2 ↔ doubProj e₂.1 = doubProj e₂.2) ∧
    (doubProj e₁.1 ≠ doubProj e₁.2 →
      IsDownTrans (doubProj e₁.1, doubProj e₁.2) (doubProj e₂.1, doubProj e₂.2)) := by
  by_cases heq1 : doubProj e₁.1 = doubProj e₁.2
  · have hle : doubProj e₂.2 ≤ doubProj e₁.1 := by
      rw [heq1]; exact ((le_iff_twistLE hT _ _).mp hdn.2.2.1).1
    have heq2 : doubProj e₂.1 = doubProj e₂.2 := by
      rw [hdn.2.2.2.2, doubProj_inf hT]; exact inf_eq_left.mpr hle
    exact ⟨⟨fun _ => heq2, fun _ => heq1⟩, fun h => absurd heq1 h⟩
  · have hcov1 := proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h1 heq1
    have hc := (day_covBy_iff_of_ne hC hT heq1).mp h1
    have hnotle : ¬ doubProj e₂.2 ≤ doubProj e₁.1 := fun hle =>
      hdn.2.2.2.1 ((le_iff_twistLE hT _ _).mpr ⟨hle, fun hb'2 haC ha2 =>
        ((le_iff_twistLE hT _ _).mp hdn.2.2.1).2 hb'2 (hc.2.2.1 ha2 haC).1 (hc.2.2.1 ha2 haC).2⟩)
    have hproj1 : doubProj e₂.1 = doubProj e₂.2 ⊓ doubProj e₁.1 := by
      rw [hdn.2.2.2.2, doubProj_inf hT]
    have hne2 : doubProj e₂.1 ≠ doubProj e₂.2 := fun heq =>
      hnotle (by rw [hproj1] at heq; exact heq.symm.le.trans inf_le_right)
    refine ⟨⟨fun h => absurd h heq1, fun h => absurd h hne2⟩, fun _ =>
      ⟨hcov1, proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h2 hne2,
        ((le_iff_twistLE hT _ _).mp hdn.2.2.1).1, hnotle, hproj1⟩⟩

/-- Day's doubling of a convex set preserves `NoDayPair`. -/
lemma noDayPair_step (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB) {δ : M → M → Bool}
    (h : NoDayPair M δ) : NoDayPair (DoubCarrier M C) (doubAssign δ) := by
  have hclass : ∀ f g : DoubCarrier M C × DoubCarrier M C,
      SameClass (DoubCarrier M C) (fun _ _ => true) f g →
      (doubProj f.1 = doubProj f.2 ↔ doubProj g.1 = doubProj g.2) ∧
      (doubProj f.1 ≠ doubProj f.2 →
        SameClass M (fun _ _ => true) (doubProj f.1, doubProj f.2) (doubProj g.1, doubProj g.2)) := by
    intro f g hfg
    induction hfg with
    | rel a b hab =>
      rcases hab with ⟨ha, hb, hup | hdn⟩
      · rcases up_step' hC hT ha.1 hb.1 hup with ⟨hiff, htr⟩
        exact ⟨hiff, fun hne => Relation.EqvGen.rel _ _
          ⟨⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT ha.1 hne, rfl⟩,
            ⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT hb.1 (fun h => hne (hiff.mpr h)), rfl⟩,
            Or.inl (htr hne)⟩⟩
      · rcases down_step' hC hT ha.1 hb.1 hdn with ⟨hiff, htr⟩
        exact ⟨hiff, fun hne => Relation.EqvGen.rel _ _
          ⟨⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT ha.1 hne, rfl⟩,
            ⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT hb.1 (fun h => hne (hiff.mpr h)), rfl⟩,
            Or.inr (htr hne)⟩⟩
    | refl _ => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
    | symm _ _ _ ih =>
      exact ⟨ih.1.symm, fun hne => Relation.EqvGen.symm _ _ (ih.2 fun h => hne (ih.1.mp h))⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hne =>
        Relation.EqvGen.trans _ _ _ (ih1.2 hne) (ih2.2 fun h => hne (ih1.1.mpr h))⟩
  rintro ⟨f, g, hf, hg, hfg, hle⟩
  rcases hclass f g hfg with ⟨hiff, hsame⟩
  by_cases hfeq : doubProj f.1 = doubProj f.2
  · rcases eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT hf.1 hfeq with ⟨_, _, hf2⟩
    rcases eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT hg.1 (hiff.mp hfeq) with
      ⟨hc2, hg1, _⟩
    rw [hf2, hg1] at hle
    exact ((le_iff_twistLE hT _ _).mp hle).2 rfl hc2 rfl
  · have hgne : doubProj g.1 ≠ doubProj g.2 := fun h' => hfeq (hiff.mpr h')
    apply h
    refine ⟨(doubProj f.1, doubProj f.2), (doubProj g.1, doubProj g.2),
      ⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT hf.1 hfeq, ?_⟩,
      ⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT hg.1 hgne, ?_⟩, hsame hfeq,
      ((le_iff_twistLE hT _ _).mp hle).1⟩
    · have := hf.2; rwa [doubAssign_eq_of_proj_ne hfeq] at this
    · have := hg.2; rwa [doubAssign_eq_of_proj_ne hgne] at this

end DayStep

lemma noDayPair_of_isDayDoubIter {A : AdmLat} (h : IsDayDoubIter A) : NoDayPair A.L A.δ := by
  induction h with
  | base A hinf =>
    rintro ⟨f, _, hf, _, _, _⟩
    have := hinf f.1 f.2 hf.1
    rw [hf.2] at this
    exact Bool.noConfusion this
  | step M A C instL instB instF _ hC hT hIso ih =>
    let _ : Lattice (DoubCarrier M.L C) := instL
    let _ : BoundedOrder (DoubCarrier M.L C) := instB
    obtain ⟨e, he⟩ := hIso
    exact noDayPair_map e he (noDayPair_step hC hT ih)

/-! ### `SmallCong` -/

/-- There is no `1`-cover, or some `1`-cover generates a congruence with classes of at most two elements. -/
def SmallCong (L : Type*) [Lattice L] (δ : L → L → Bool) : Prop :=
  (∀ a b : L, a ⋖ b → δ a b = false) ∨
  ∃ a b : L, IsOneCov δ a b ∧ ∀ x y z, CongGen a b x y → CongGen a b x z → x = y ∨ x = z ∨ y = z

lemma smallCong_map {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] {δ₁ : L₁ → L₁ → Bool} {δ₂ : L₂ → L₂ → Bool}
    (e : L₁ ≃o L₂) (hδ : ∀ a b, a ⋖ b → δ₁ a b = δ₂ (e a) (e b)) (h : SmallCong L₁ δ₁) : SmallCong L₂ δ₂ := by
  rcases h with h | ⟨a, b, hab, hcl⟩
  · left
    intro x y hxy
    have hc : e.symm x ⋖ e.symm y := (orderIso_covBy_iff e.symm).mpr hxy
    have := hδ _ _ hc
    simp only [OrderIso.apply_symm_apply] at this
    rw [← this]
    exact h _ _ hc
  · right
    refine ⟨e a, e b, ⟨(orderIso_covBy_iff e).mpr hab.1, by rw [← hδ _ _ hab.1]; exact hab.2⟩,
      fun x y z hxy hxz => ?_⟩
    have h1 := congGen_map e.symm hxy
    have h2 := congGen_map e.symm hxz
    simp only [OrderIso.symm_apply_apply] at h1 h2
    rcases hcl _ _ _ h1 h2 with h | h | h
    · exact Or.inl (e.symm.injective h)
    · exact Or.inr (Or.inl (e.symm.injective h))
    · exact Or.inr (Or.inr (e.symm.injective h))

lemma smallCong_step {M : Type} [Lattice M] [BoundedOrder M] {C : Set M} {R : M → M → Prop}
    (hTC : TwistCond C R) [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) {δ : M → M → Bool} (h : SmallCong M δ) :
    SmallCong (DoubCarrier M C) (doubAssign δ) := by
  have hk := doub_kernel M C R hTC instL instB hT
  by_cases hC : ∃ c, c ∈ C
  · obtain ⟨c, hc⟩ := hC
    right
    refine ⟨doubBot c hc, doubTop c hc, ⟨covBy_doubBot_doubTop hT hc, doubAssign_eq_true_of_proj_eq rfl⟩,
      fun x y z hxy hxz => ?_⟩
    have h1 := hk.2.2 c hc x y hxy
    have h2 := hk.2.2 c hc x z hxz
    exact hk.2.1 x y z h1 h2
  · push Not at hC
    let ψ : M ≃o DoubCarrier M C :=
      { toFun := fun m => dcMk m false (Or.inr rfl)
        invFun := fun u => u.val.1
        left_inv := fun _ => rfl
        right_inv := fun u => Subtype.ext (Prod.ext rfl (u.prop.resolve_left (hC _)).symm)
        map_rel_iff' := fun {a b} => by
          rw [le_iff_twistLE hT]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h' => Bool.noConfusion h'⟩⟩ }
    refine smallCong_map ψ (fun a b hab => ?_) h
    have hne : doubProj (ψ a) ≠ doubProj (ψ b) := hab.lt.ne
    exact (doubAssign_eq_of_proj_ne hne).symm

lemma smallCong_of_isTwistDoubIter {A : AdmLat} (h : IsTwistDoubIter A) : SmallCong A.L A.δ := by
  induction h with
  | base A hinf => exact Or.inl hinf
  | step M A C R instL instB instF _ hTC hT hIso ih =>
    let _ : Lattice (DoubCarrier M.L C) := instL
    let _ : BoundedOrder (DoubCarrier M.L C) := instB
    obtain ⟨e, he⟩ := hIso
    exact smallCong_map e he (smallCong_step hTC hT ih)

end Gap
end ISP
