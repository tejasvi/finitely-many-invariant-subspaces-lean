import ISP.DoubAdm

/-!
# Twisted doubling lattice and cover structure

This file constructs the bounded lattice structure on the twisted doubling `M[C; R]` under
`(R1)`–`(R3)` (with Day's doubling `M[C]` as the special case `R = fun _ _ => False`), proves
its order self-duality (`doubFlip`), cardinality `|M[C; R]| = |M| + |C|`, and characterizes
covers and maximal-chain projections in `M[C; R]` and `M[C]`.
-/

namespace ISP
namespace DoubCore

/-! ### 1. Twisted doubling `M[C; R]` as a bounded lattice -/

lemma twistCond_of_isConvex {M : Type*} [PartialOrder M] {C : Set M} (hC : IsConvex C) :
    TwistCond C (fun _ _ => False) :=
  ⟨fun _ _ h => False.elim h, fun _ _ _ _ h => False.elim h,
   fun c u d hc hd hcu hud hu => hu (hC c u d hc hd hcu.le hud.le),
   fun _ _ _ h => False.elim h⟩

lemma twistCond_dual {M : Type*} [PartialOrder M] {C : Set M} {R : M → M → Prop}
    (hR : TwistCond C R) : TwistCond (dualSet C) (dualRel R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c d hcd
    rcases hR.1 _ _ hcd with ⟨hd, hc, hlt⟩
    exact ⟨hc, hd, hlt⟩
  · intro c d c' d' hcd hc' hd' hcc' hdd'
    exact hR.2.1 _ _ _ _ hcd hd' hc' hdd' hcc'
  · intro c u d hc hd hcu hud hu
    exact hR.2.2.1 _ _ _ hd hc hud hcu hu
  · intro c m d hcd hm hcm hmd
    exact (hR.2.2.2 _ _ _ hcd hm hmd hcm).symm

lemma isConvex_dual {M : Type*} [PartialOrder M] {C : Set M} (hC : IsConvex C) :
    IsConvex (dualSet C) := fun _ _ _ ha hc hab hbc => hC _ _ _ hc ha hbc hab

lemma doubCond_dual {M : Type*} [PartialOrder M] {δ : M → M → Bool} {C : Set M}
    (hD : DoubCond δ C) : DoubCond (dualAssign δ) (dualSet C) := by
  intro p q hpq
  rcases hD _ _ (isOneCov_dual_iff.mp hpq) with ⟨h1, h2, h3⟩
  refine ⟨fun ⟨hp, hq⟩ => h1 ⟨hq, hp⟩, ?_, ?_⟩
  · rintro ⟨c, hc, hpc, hnqc⟩
    exact h3 ⟨OrderDual.ofDual c, hc, hpc, hnqc⟩
  · rintro ⟨c, hc, hcq, hncp⟩
    exact h2 ⟨OrderDual.ofDual c, hc, hcq, hncp⟩

lemma doubCarrier_mem_of_snd_true {M : Type*} {C : Set M} {u : DoubCarrier M C}
    (hu : u.val.2 = true) : u.val.1 ∈ C :=
  u.prop.resolve_right (by rw [hu]; decide)

lemma doubAssign_eq_true_of_proj_eq {M : Type*} {C : Set M} {δ : M → M → Bool}
    {u v : DoubCarrier M C} (h : doubProj u = doubProj v) : doubAssign δ u v = true := by
  unfold doubAssign; simp [doubProj] at h ⊢; simp [h]

lemma doubAssign_eq_of_proj_ne {M : Type*} {C : Set M} {δ : M → M → Bool}
    {u v : DoubCarrier M C} (h : doubProj u ≠ doubProj v) :
    doubAssign δ u v = δ (doubProj u) (doubProj v) := by
  unfold doubAssign; simp [doubProj] at h ⊢; simp [h]

lemma twistedAssign_eq_true_iff {M : Type*} {C : Set M} {u v : DoubCarrier M C} :
    twistedAssign u v = true ↔ doubProj u = doubProj v := by
  unfold twistedAssign doubProj; simp

lemma twistedAssign_eq_false_iff {M : Type*} {C : Set M} {u v : DoubCarrier M C} :
    twistedAssign u v = false ↔ doubProj u ≠ doubProj v := by
  unfold twistedAssign doubProj; simp

/-- Partial order structure on `DoubCarrier M C` under `TwistCond C R`. -/
@[instance_reducible]
def twistedPartialOrder {M : Type*} [PartialOrder M] {C : Set M} {R : M → M → Prop}
    (hR : TwistCond C R) : PartialOrder (DoubCarrier M C) where
  le := twistLE R
  le_refl u := ⟨le_rfl, fun h _ h' => absurd (h.symm.trans h') (by decide)⟩
  le_antisymm u v huv hvu := by
    apply Subtype.ext
    apply Prod.ext (le_antisymm huv.1 hvu.1)
    have heq : u.val.1 = v.val.1 := le_antisymm huv.1 hvu.1
    cases hu : u.val.2 <;> cases hv : v.val.2
    · rfl
    · have hvC : v.val.1 ∈ C := doubCarrier_mem_of_snd_true hv
      have huC : u.val.1 ∈ C := heq ▸ hvC
      have hlt := (hR.1 _ _ (hvu.2 hv huC hu)).2.2
      rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
    · have huC : u.val.1 ∈ C := doubCarrier_mem_of_snd_true hu
      have hvC : v.val.1 ∈ C := heq ▸ huC
      have hlt := (hR.1 _ _ (huv.2 hu hvC hv)).2.2
      rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
    · rfl
  le_trans u v w huv hvw := by
    refine ⟨le_trans huv.1 hvw.1, fun hu2 hwC hw2 => ?_⟩
    have huC : u.val.1 ∈ C := doubCarrier_mem_of_snd_true hu2
    by_cases hvC : v.val.1 ∈ C
    · cases hv2 : v.val.2
      · exact hR.2.1 _ _ _ _ (huv.2 hu2 hvC hv2) huC hwC le_rfl hvw.1
      · exact hR.2.1 _ _ _ _ (hvw.2 hv2 hwC hw2) huC hwC huv.1 le_rfl
    · have h1 : u.val.1 < v.val.1 := lt_of_le_of_ne huv.1 (fun h => hvC (h ▸ huC))
      have h2 : v.val.1 < w.val.1 := lt_of_le_of_ne hvw.1 (fun h => hvC (h.symm ▸ hwC))
      exact hR.2.2.1 _ _ _ huC hwC h1 h2 hvC

section TwistedLattice

variable {M : Type*} [Lattice M] {C : Set M} {R : M → M → Prop}

/-- Join operation in `M[C; R]`. -/
noncomputable def twistSup (R : M → M → Prop) (u v : DoubCarrier M C) : DoubCarrier M C := by
  classical
  exact if hm : u.val.1 ⊔ v.val.1 ∈ C then
    if twistLE R u ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ ∧
        twistLE R v ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ then
      ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩
    else ⟨(u.val.1 ⊔ v.val.1, true), Or.inl hm⟩
  else ⟨(u.val.1 ⊔ v.val.1, false), Or.inr rfl⟩

/-- Meet operation in `M[C; R]`. -/
noncomputable def twistInf (R : M → M → Prop) (u v : DoubCarrier M C) : DoubCarrier M C := by
  classical
  exact if hm : u.val.1 ⊓ v.val.1 ∈ C then
    if twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ u ∧
        twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ v then
      ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩
    else ⟨(u.val.1 ⊓ v.val.1, false), Or.inl hm⟩
  else ⟨(u.val.1 ⊓ v.val.1, false), Or.inr rfl⟩

lemma doubProj_twistSup (R : M → M → Prop) (u v : DoubCarrier M C) :
    doubProj (twistSup R u v) = doubProj u ⊔ doubProj v := by
  unfold twistSup doubProj
  by_cases hm : u.val.1 ⊔ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R u ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ ∧
        twistLE R v ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ <;> simp [h]
  · simp [hm]

lemma doubProj_twistInf (R : M → M → Prop) (u v : DoubCarrier M C) :
    doubProj (twistInf R u v) = doubProj u ⊓ doubProj v := by
  unfold twistInf doubProj
  by_cases hm : u.val.1 ⊓ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ u ∧
        twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ v <;> simp [h]
  · simp [hm]

lemma le_twistSup_left (R : M → M → Prop) (u v : DoubCarrier M C) :
    twistLE R u (twistSup R u v) := by
  unfold twistSup
  by_cases hm : u.val.1 ⊔ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R u ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ ∧
        twistLE R v ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩
    · simp only [h]; exact h.1
    · simp only [h]; exact ⟨le_sup_left, fun _ _ h' => Bool.noConfusion h'⟩
  · simp only [hm, ↓reduceDIte]; exact ⟨le_sup_left, fun _ hm' _ => absurd hm' hm⟩

lemma le_twistSup_right (R : M → M → Prop) (u v : DoubCarrier M C) :
    twistLE R v (twistSup R u v) := by
  unfold twistSup
  by_cases hm : u.val.1 ⊔ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R u ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ ∧
        twistLE R v ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩
    · simp only [h]; exact h.2
    · simp only [h]; exact ⟨le_sup_right, fun _ _ h' => Bool.noConfusion h'⟩
  · simp only [hm, ↓reduceDIte]; exact ⟨le_sup_right, fun _ hm' _ => absurd hm' hm⟩

lemma twistSup_le (hR : TwistCond C R) {u v w : DoubCarrier M C}
    (huw : twistLE R u w) (hvw : twistLE R v w) : twistLE R (twistSup R u v) w := by
  unfold twistSup
  by_cases hm : u.val.1 ⊔ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R u ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ ∧
        twistLE R v ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩
    · simp only [h]; exact ⟨sup_le huw.1 hvw.1, fun h' _ _ => Bool.noConfusion h'⟩
    · simp only [h]
      refine ⟨sup_le huw.1 hvw.1, fun _ hwC hw2 => ?_⟩
      have hstep : ∀ x : DoubCarrier M C, twistLE R x w → x.val.1 ≤ u.val.1 ⊔ v.val.1 →
          ¬ twistLE R x ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩ → R (u.val.1 ⊔ v.val.1) w.val.1 := by
        intro x hxw hxm hnx
        have hx2 : x.val.2 = true := by
          cases hx : x.val.2
          · exfalso; exact hnx ⟨hxm, fun h' _ _ => Bool.noConfusion (hx.symm.trans h')⟩
          · rfl
        have hnr : ¬ R x.val.1 (u.val.1 ⊔ v.val.1) := fun hr => hnx ⟨hxm, fun _ _ _ => hr⟩
        have hrxw : R x.val.1 w.val.1 := hxw.2 hx2 hwC hw2
        rcases eq_or_lt_of_le hxm with hxm_eq | hxm_lt
        · rwa [← hxm_eq]
        · rcases eq_or_lt_of_le (sup_le huw.1 hvw.1) with hmw_eq | hmw_lt
          · exact absurd (hmw_eq.symm ▸ hrxw) hnr
          · exact (hR.2.2.2 _ _ _ hrxw hm hxm_lt hmw_lt).resolve_left hnr
      by_cases h1 : twistLE R u ⟨(u.val.1 ⊔ v.val.1, false), Or.inl hm⟩
      · exact hstep v hvw le_sup_right (fun h2 => h ⟨h1, h2⟩)
      · exact hstep u huw le_sup_left h1
  · simp only [hm, ↓reduceDIte]; exact ⟨sup_le huw.1 hvw.1, fun h' _ _ => Bool.noConfusion h'⟩

lemma twistInf_le_left (R : M → M → Prop) (u v : DoubCarrier M C) :
    twistLE R (twistInf R u v) u := by
  unfold twistInf
  by_cases hm : u.val.1 ⊓ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ u ∧
        twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ v
    · simp only [h]; exact h.1
    · simp only [h]; exact ⟨inf_le_left, fun h' _ _ => Bool.noConfusion h'⟩
  · simp only [hm, ↓reduceDIte]; exact ⟨inf_le_left, fun h' _ _ => Bool.noConfusion h'⟩

lemma twistInf_le_right (R : M → M → Prop) (u v : DoubCarrier M C) :
    twistLE R (twistInf R u v) v := by
  unfold twistInf
  by_cases hm : u.val.1 ⊓ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ u ∧
        twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ v
    · simp only [h]; exact h.2
    · simp only [h]; exact ⟨inf_le_right, fun h' _ _ => Bool.noConfusion h'⟩
  · simp only [hm, ↓reduceDIte]; exact ⟨inf_le_right, fun h' _ _ => Bool.noConfusion h'⟩

lemma le_twistInf (hR : TwistCond C R) {u v w : DoubCarrier M C}
    (hwu : twistLE R w u) (hwv : twistLE R w v) : twistLE R w (twistInf R u v) := by
  unfold twistInf
  by_cases hm : u.val.1 ⊓ v.val.1 ∈ C
  · simp only [hm, ↓reduceDIte]
    by_cases h : twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ u ∧
        twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ v
    · simp only [h]; exact ⟨le_inf hwu.1 hwv.1, fun _ _ h' => Bool.noConfusion h'⟩
    · simp only [h]
      refine ⟨le_inf hwu.1 hwv.1, fun hw2 _ _ => ?_⟩
      have hstep : ∀ x : DoubCarrier M C, twistLE R w x → u.val.1 ⊓ v.val.1 ≤ x.val.1 →
          ¬ twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ x → R w.val.1 (u.val.1 ⊓ v.val.1) := by
        intro x hwx hmx hnx
        have hxC : x.val.1 ∈ C := by
          by_contra hnc; exact hnx ⟨hmx, fun _ hc _ => absurd hc hnc⟩
        have hx2 : x.val.2 = false := by
          cases hx : x.val.2
          · rfl
          · exfalso; exact hnx ⟨hmx, fun _ _ h' => Bool.noConfusion (hx.symm.trans h')⟩
        have hnr : ¬ R (u.val.1 ⊓ v.val.1) x.val.1 := fun hr => hnx ⟨hmx, fun _ _ _ => hr⟩
        have hrwx : R w.val.1 x.val.1 := hwx.2 hw2 hxC hx2
        rcases eq_or_lt_of_le (le_inf hwu.1 hwv.1) with hwm_eq | hwm_lt
        · exact absurd (hwm_eq ▸ hrwx) hnr
        · rcases eq_or_lt_of_le hmx with hmx_eq | hmx_lt
          · rwa [hmx_eq]
          · exact (hR.2.2.2 _ _ _ hrwx hm hwm_lt hmx_lt).resolve_right hnr
      by_cases h1 : twistLE R ⟨(u.val.1 ⊓ v.val.1, true), Or.inl hm⟩ u
      · exact hstep v hwv inf_le_right (fun h2 => h ⟨h1, h2⟩)
      · exact hstep u hwu inf_le_left h1
  · simp only [hm, ↓reduceDIte]; exact ⟨le_inf hwu.1 hwv.1, fun _ hm' _ => absurd hm' hm⟩

/-- Lattice structure on `DoubCarrier M C` under `TwistCond C R`. -/
@[instance_reducible]
noncomputable def twistedLattice (hR : TwistCond C R) : Lattice (DoubCarrier M C) :=
  { twistedPartialOrder hR with
    sup := twistSup R, le_sup_left := le_twistSup_left R, le_sup_right := le_twistSup_right R,
    sup_le := fun _ _ _ => twistSup_le hR, inf := twistInf R,
    inf_le_left := twistInf_le_left R, inf_le_right := twistInf_le_right R,
    le_inf := fun _ _ _ => le_twistInf hR }

end TwistedLattice

/-- Bounded order structure on `DoubCarrier M C` under `TwistCond C R`. -/
@[instance_reducible]
noncomputable def twistedBoundedOrder {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M}
    {R : M → M → Prop} (hR : TwistCond C R) :
    @BoundedOrder (DoubCarrier M C) (twistedLattice hR).toLE := by
  classical
  letI : LE (DoubCarrier M C) := (twistedLattice hR).toLE
  exact
    { bot := ⟨(⊥, false), Or.inr rfl⟩
      bot_le := fun u => ⟨bot_le, fun h _ _ => Bool.noConfusion h⟩
      top := if h : (⊤ : M) ∈ C then ⟨(⊤, true), Or.inl h⟩ else ⟨(⊤, false), Or.inr rfl⟩
      le_top := fun u => by
        show twistLE R u (if h : (⊤ : M) ∈ C then ⟨(⊤, true), Or.inl h⟩ else ⟨(⊤, false), Or.inr rfl⟩)
        by_cases h : (⊤ : M) ∈ C
        · simp only [h, ↓reduceDIte]; exact ⟨le_top, fun _ _ h' => Bool.noConfusion h'⟩
        · simp only [h, ↓reduceDIte]; exact ⟨le_top, fun _ h' _ => absurd h' h⟩ }

theorem isTwistedLat_twisted {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M}
    {R : M → M → Prop} (hR : TwistCond C R) :
    IsTwistedLat R (twistedLattice hR) (twistedBoundedOrder hR) :=
  ⟨fun _ _ => Iff.rfl, doubProj_twistSup R, doubProj_twistInf R⟩

/-- Any two lattice structures on `DoubCarrier M C` realizing `IsTwistedLat R` are order-isomorphic
via the identity map. -/
def orderIso_of_isTwistedLat {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M}
    {R : M → M → Prop} (instL₁ instL₂ : Lattice (DoubCarrier M C))
    (instB₁ : @BoundedOrder (DoubCarrier M C) instL₁.toLE)
    (instB₂ : @BoundedOrder (DoubCarrier M C) instL₂.toLE)
    (hT₁ : IsTwistedLat R instL₁ instB₁) (hT₂ : IsTwistedLat R instL₂ instB₂) :
    @OrderIso (DoubCarrier M C) (DoubCarrier M C) instL₁.toLE instL₂.toLE :=
  { toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} => (hT₂.1 u v).trans (hT₁.1 u v).symm }

/-- Explicit bijection `DoubCarrier M C ≃ M ⊕ {x : M // x ∈ C}`. -/
def doubCarrierEquivSum (M : Type*) (C : Set M) : DoubCarrier M C ≃ M ⊕ {x : M // x ∈ C} where
  toFun
    | ⟨(m, false), _⟩ => Sum.inl m
    | ⟨(m, true), h⟩ => Sum.inr ⟨m, h.resolve_right (fun h' => Bool.noConfusion h')⟩
  invFun
    | Sum.inl m => ⟨(m, false), Or.inr rfl⟩
    | Sum.inr ⟨c, hc⟩ => ⟨(c, true), Or.inl hc⟩
  left_inv u := by rcases u with ⟨⟨m, b⟩, h⟩; cases b <;> rfl
  right_inv s := by rcases s with m | ⟨c, hc⟩ <;> rfl

/-- Cardinality of `DoubCarrier M C`: `|M[C; R]| = |M| + |C|`. -/
theorem card_doubCarrier {M : Type*} [Fintype M] (C : Set M) [Fintype (DoubCarrier M C)]
    [Fintype {x : M // x ∈ C}] :
    Fintype.card (DoubCarrier M C) = Fintype.card M + Fintype.card {x : M // x ∈ C} := by
  rw [Fintype.card_congr (doubCarrierEquivSum M C), Fintype.card_sum]

section FlipAndCovers

variable {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M} {R : M → M → Prop}
  [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]

/-- Order-duality isomorphism `(M[C; R])ᵒᵈ ≃o Mᵒᵈ[Cᵒᵈ; Rᵒᵈ]`. -/
noncomputable def doubFlip (hT : IsTwistedLat R instL instB)
    {instL' : Lattice (DoubCarrier Mᵒᵈ (dualSet C))}
    {instB' : @BoundedOrder (DoubCarrier Mᵒᵈ (dualSet C)) instL'.toLE}
    (hT' : IsTwistedLat (dualRel R) instL' instB') :
    @OrderIso (DoubCarrier M C)ᵒᵈ (DoubCarrier Mᵒᵈ (dualSet C)) _ instL'.toLE := by
  classical
  let toF : (DoubCarrier M C)ᵒᵈ → DoubCarrier Mᵒᵈ (dualSet C) := fun u =>
    let u' := OrderDual.ofDual u
    ⟨(OrderDual.toDual u'.val.1, if u'.val.1 ∈ C then !u'.val.2 else false),
      by by_cases hc : u'.val.1 ∈ C; exact Or.inl hc; simp [hc]⟩
  let invF : DoubCarrier Mᵒᵈ (dualSet C) → (DoubCarrier M C)ᵒᵈ := fun v =>
    OrderDual.toDual ⟨(OrderDual.ofDual v.val.1, if v.val.1 ∈ dualSet C then !v.val.2 else false),
      by by_cases hc : v.val.1 ∈ dualSet C; exact Or.inl hc; simp [hc]⟩
  exact
    { toFun := toF, invFun := invF
      left_inv := fun u => by
        apply OrderDual.ofDual.injective; apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only [toF, invF, dualSet]; simp only [Set.mem_preimage]
          by_cases hc : (OrderDual.ofDual u).val.1 ∈ C
          · simp [hc]; rfl
          · have hb := (OrderDual.ofDual u).prop.resolve_left hc; simp [hc, hb]; rfl
      right_inv := fun v => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · change (if OrderDual.ofDual v.val.1 ∈ C then
              !(if OrderDual.ofDual v.val.1 ∈ C then !v.val.2 else false) else false) = v.val.2
          by_cases hc : OrderDual.ofDual v.val.1 ∈ C
          · simp [hc]
          · have hb := v.prop.resolve_left hc; simp [hc, hb]
      map_rel_iff' := fun {u v} => by
        change instL'.le (toF u) (toF v) ↔ instL.le (OrderDual.ofDual v) (OrderDual.ofDual u)
        rw [hT'.1, hT.1]; unfold twistLE dualRel dualSet
        simp only [toF, Set.mem_preimage, OrderDual.ofDual_toDual]
        set a := OrderDual.ofDual v; set b := OrderDual.ofDual u
        constructor
        · rintro ⟨hle, h2⟩
          refine ⟨hle, fun ha2 hbC hb2 => ?_⟩
          have haC := doubCarrier_mem_of_snd_true ha2
          exact h2 (by simp [hbC, hb2]) haC (by simp [haC, ha2])
        · rintro ⟨hle, h2⟩
          refine ⟨hle, fun hb1 haC ha1 => ?_⟩
          have hbC : b.val.1 ∈ C := by by_contra hnc; simp [hnc] at hb1
          have hb2 : b.val.2 = false := by simp [hbC] at hb1; exact hb1
          have ha2 : a.val.2 = true := by simp [haC] at ha1; exact ha1
          exact h2 ha2 hbC hb2 }

lemma doubProj_doubFlip (hT : IsTwistedLat R instL instB)
    {instL' : Lattice (DoubCarrier Mᵒᵈ (dualSet C))}
    {instB' : @BoundedOrder (DoubCarrier Mᵒᵈ (dualSet C)) instL'.toLE}
    (hT' : IsTwistedLat (dualRel R) instL' instB') (u : (DoubCarrier M C)ᵒᵈ) :
    doubProj (doubFlip hT hT' u) = OrderDual.toDual (doubProj (OrderDual.ofDual u)) := rfl

lemma doubFlip_doubAssign {δ : M → M → Bool} (hT : IsTwistedLat R instL instB)
    {instL' : Lattice (DoubCarrier Mᵒᵈ (dualSet C))}
    {instB' : @BoundedOrder (DoubCarrier Mᵒᵈ (dualSet C)) instL'.toLE}
    (hT' : IsTwistedLat (dualRel R) instL' instB') (u v : (DoubCarrier M C)ᵒᵈ) :
    dualAssign (doubAssign δ) u v =
      doubAssign (dualAssign δ) (doubFlip hT hT' u) (doubFlip hT hT' v) := by
  by_cases h : doubProj (OrderDual.ofDual v) = doubProj (OrderDual.ofDual u)
  · have h' : doubProj (doubFlip hT hT' u) = doubProj (doubFlip hT hT' v) := by
      rw [doubProj_doubFlip, doubProj_doubFlip, h]
    rw [dualAssign, doubAssign_eq_true_of_proj_eq h, doubAssign_eq_true_of_proj_eq h']
  · have h' : doubProj (doubFlip hT hT' u) ≠ doubProj (doubFlip hT hT' v) := by
      rw [doubProj_doubFlip, doubProj_doubFlip]; exact fun heq => h heq.symm
    rw [dualAssign, doubAssign_eq_of_proj_ne h, doubAssign_eq_of_proj_ne h',
      doubProj_doubFlip, doubProj_doubFlip]; rfl

lemma doubFlip_twistedAssign (hT : IsTwistedLat R instL instB)
    {instL' : Lattice (DoubCarrier Mᵒᵈ (dualSet C))}
    {instB' : @BoundedOrder (DoubCarrier Mᵒᵈ (dualSet C)) instL'.toLE}
    (hT' : IsTwistedLat (dualRel R) instL' instB') (u v : (DoubCarrier M C)ᵒᵈ) :
    dualAssign twistedAssign u v =
      twistedAssign (doubFlip hT hT' u) (doubFlip hT hT' v) := by
  by_cases h : doubProj (OrderDual.ofDual v) = doubProj (OrderDual.ofDual u)
  · have h' : doubProj (doubFlip hT hT' u) = doubProj (doubFlip hT hT' v) := by
      rw [doubProj_doubFlip, doubProj_doubFlip, h]
    rw [dualAssign, twistedAssign_eq_true_iff.mpr h, twistedAssign_eq_true_iff.mpr h']
  · have h' : doubProj (doubFlip hT hT' u) ≠ doubProj (doubFlip hT hT' v) := by
      rw [doubProj_doubFlip, doubProj_doubFlip]; exact fun heq => h heq.symm
    rw [dualAssign, twistedAssign_eq_false_iff.mpr h, twistedAssign_eq_false_iff.mpr h']

/-! ### 2. Covers and maximal-chain projection in `M[C; R]` and `M[C]` -/

lemma le_iff_twistLE (hT : IsTwistedLat R instL instB) (u v : DoubCarrier M C) :
    u ≤ v ↔ twistLE R u v := hT.1 u v

lemma doubProj_sup (hT : IsTwistedLat R instL instB) (u v : DoubCarrier M C) :
    doubProj (u ⊔ v) = doubProj u ⊔ doubProj v := hT.2.1 u v

lemma doubProj_inf (hT : IsTwistedLat R instL instB) (u v : DoubCarrier M C) :
    doubProj (u ⊓ v) = doubProj u ⊓ doubProj v := hT.2.2 u v

lemma doubProj_bot (hT : IsTwistedLat R instL instB) : doubProj (⊥ : DoubCarrier M C) = ⊥ :=
  le_bot_iff.mp ((hT.1 ⊥ ⟨(⊥, false), Or.inr rfl⟩).mp bot_le).1

lemma doubProj_top (hT : IsTwistedLat R instL instB) : doubProj (⊤ : DoubCarrier M C) = ⊤ :=
  top_le_iff.mp ((hT.1 ⟨(⊤, false), Or.inr rfl⟩ ⊤).mp le_top).1

lemma covBy_doubBot_doubTop (hT : IsTwistedLat R instL instB) {c : M} (hc : c ∈ C) :
    doubBot c hc ⋖ doubTop c hc := by
  refine ⟨lt_of_le_of_ne ((hT.1 _ _).mpr ⟨le_rfl, fun h _ _ => Bool.noConfusion h⟩) ?_, ?_⟩
  · intro heq; have := congrArg (fun x : DoubCarrier M C => x.val.2) heq; simp [doubBot, doubTop] at this
  · intro w h1 h2
    have hweq : w.val.1 = c := le_antisymm ((hT.1 _ _).mp h2.le).1 ((hT.1 _ _).mp h1.le).1
    cases hw2 : w.val.2
    · exact h1.ne' (Subtype.ext (Prod.ext hweq hw2))
    · exact h2.ne (Subtype.ext (Prod.ext hweq hw2))

lemma eq_doubBot_doubTop_of_covBy_proj_eq (hR : TwistCond C R)
    (hT : IsTwistedLat R instL instB) {u v : DoubCarrier M C}
    (huv : u ⋖ v) (heq : doubProj u = doubProj v) :
    ∃ hc : doubProj u ∈ C, u = doubBot (doubProj u) hc ∧ v = doubTop (doubProj u) hc := by
  have hle := (hT.1 u v).mp huv.le
  cases hu : u.val.2 <;> cases hv : v.val.2
  · exact absurd (Subtype.ext (Prod.ext heq (hu.trans hv.symm))) huv.ne
  · have hc : doubProj u ∈ C := heq ▸ doubCarrier_mem_of_snd_true hv
    exact ⟨hc, Subtype.ext (Prod.ext rfl hu), Subtype.ext (Prod.ext heq.symm hv)⟩
  · have huC : u.val.1 ∈ C := doubCarrier_mem_of_snd_true hu
    have heq' : u.val.1 = v.val.1 := heq
    have hvC : v.val.1 ∈ C := heq' ▸ huC
    have hlt : u.val.1 < v.val.1 := (hR.1 _ _ (hle.2 hu hvC hv)).2.2
    rw [heq'] at hlt; exact absurd hlt (lt_irrefl _)
  · exact absurd (Subtype.ext (Prod.ext heq (hu.trans hv.symm))) huv.ne

/-- Every non-vertical cover `u ⋖ v` of `M[C; R]` projects to a cover `π u ⋖ π v` of `M`. -/
theorem proj_covBy_of_covBy_ne (hR : TwistCond C R) (hT : IsTwistedLat R instL instB)
    {u v : DoubCarrier M C} (huv : u ⋖ v) (hne : doubProj u ≠ doubProj v) :
    doubProj u ⋖ doubProj v := by
  have hle := (hT.1 u v).mp huv.le
  refine ⟨lt_of_le_of_ne hle.1 hne, fun m hm1 hm2 => ?_⟩
  have hstrict : ∀ w : DoubCarrier M C, w.val.1 = m → twistLE R u w → twistLE R w v → False := by
    intro w hwm h1 h2
    have hlt1 : u < w := lt_of_le_of_ne ((hT.1 _ _).mpr h1)
      (fun h => hm1.ne (by rw [← hwm, h]; rfl))
    have hlt2 : w < v := lt_of_le_of_ne ((hT.1 _ _).mpr h2)
      (fun h => hm2.ne (by rw [← hwm, h]; rfl))
    exact huv.2 hlt1 hlt2
  by_cases hmC : m ∈ C
  · cases hu2 : u.val.2
    · exact hstrict ⟨(m, false), Or.inl hmC⟩ rfl
        ⟨hm1.le, fun h _ _ => Bool.noConfusion (hu2.symm.trans h)⟩
        ⟨hm2.le, fun h _ _ => Bool.noConfusion h⟩
    · cases hv2 : v.val.2
      · by_cases hvC : v.val.1 ∈ C
        · rcases hR.2.2.2 _ _ _ (hle.2 hu2 hvC hv2) hmC hm1 hm2 with hr1 | hr2
          · exact hstrict ⟨(m, false), Or.inl hmC⟩ rfl
              ⟨hm1.le, fun _ _ _ => hr1⟩ ⟨hm2.le, fun h _ _ => Bool.noConfusion h⟩
          · exact hstrict ⟨(m, true), Or.inl hmC⟩ rfl
              ⟨hm1.le, fun _ _ h => Bool.noConfusion h⟩ ⟨hm2.le, fun _ _ _ => hr2⟩
        · exact hstrict ⟨(m, true), Or.inl hmC⟩ rfl
            ⟨hm1.le, fun _ _ h => Bool.noConfusion h⟩
            ⟨hm2.le, fun _ hvC' _ => absurd hvC' hvC⟩
      · exact hstrict ⟨(m, true), Or.inl hmC⟩ rfl
          ⟨hm1.le, fun _ _ h => Bool.noConfusion h⟩
          ⟨hm2.le, fun _ _ h => Bool.noConfusion (hv2.symm.trans h)⟩
  · exact hstrict ⟨(m, false), Or.inr rfl⟩ rfl
      ⟨hm1.le, fun _ hmC' _ => absurd hmC' hmC⟩
      ⟨hm2.le, fun h _ _ => Bool.noConfusion h⟩

/-- Characterization of non-vertical covers in Day's doubling `M[C]` (`R = ⊥`). -/
lemma day_covBy_iff_of_ne (hC : IsConvex C)
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    {u v : DoubCarrier M C} (hne : doubProj u ≠ doubProj v) :
    u ⋖ v ↔ u ≤ v ∧ doubProj u ⋖ doubProj v ∧
      (u.val.2 = false → doubProj u ∈ C → doubProj v ∈ C ∧ v.val.2 = false) ∧
      (v.val.2 = true → doubProj v ∈ C → doubProj u ∈ C ∧ u.val.2 = true) := by
  have hR := twistCond_of_isConvex hC
  constructor
  · intro huv
    have hproj := proj_covBy_of_covBy_ne hR hT huv hne
    have hle := (hT.1 u v).mp huv.le
    refine ⟨huv.le, hproj, ?_, ?_⟩
    · intro hu2 huC
      have h1 : u < doubTop (doubProj u) huC :=
        lt_of_le_of_ne ((hT.1 _ _).mpr ⟨le_rfl, fun _ _ h => Bool.noConfusion h⟩)
          (fun h => by have := congrArg (fun x : DoubCarrier M C => x.val.2) h; simp [doubTop, hu2] at this)
      have h2_of : twistLE (fun _ _ => False) (doubTop (doubProj u) huC) v → False := fun hle' =>
        huv.2 h1 (lt_of_le_of_ne ((hT.1 _ _).mpr hle')
          (fun h => hne (by have h' := congrArg doubProj h; exact h')))
      by_cases hvC : doubProj v ∈ C
      · cases hv2 : v.val.2
        · exact ⟨hvC, rfl⟩
        · exact (h2_of ⟨hle.1, fun _ _ h => Bool.noConfusion (hv2.symm.trans h)⟩).elim
      · exact (h2_of ⟨hle.1, fun _ hvc _ => absurd hvc hvC⟩).elim
    · intro hv2 hvC
      cases hu2 : u.val.2
      · exfalso
        have h1 : u < doubBot (doubProj v) hvC :=
          lt_of_le_of_ne ((hT.1 _ _).mpr ⟨hle.1, fun h _ _ => Bool.noConfusion (hu2.symm.trans h)⟩)
            (fun h => hne (by have h' := congrArg doubProj h; exact h'))
        have h2 : doubBot (doubProj v) hvC < v :=
          lt_of_le_of_ne ((hT.1 _ _).mpr ⟨le_rfl, fun h _ _ => Bool.noConfusion h⟩)
            (fun h => by have := congrArg (fun x : DoubCarrier M C => x.val.2) h; simp [doubBot, hv2] at this)
        exact huv.2 h1 h2
      · exact ⟨doubCarrier_mem_of_snd_true hu2, rfl⟩
  · rintro ⟨hle, hproj, h1, h2⟩
    refine ⟨lt_of_le_of_ne hle (fun h => hne (congrArg doubProj h)), fun w huw hwv => ?_⟩
    have huw' := (hT.1 u w).mp huw.le
    have hwv' := (hT.1 w v).mp hwv.le
    have hcases : doubProj w = doubProj u ∨ doubProj w = doubProj v := by
      rcases eq_or_lt_of_le huw'.1 with heq | hlt1
      · exact Or.inl heq.symm
      · rcases eq_or_lt_of_le hwv'.1 with heq | hlt2
        · exact Or.inr heq
        · exact absurd hlt2 (hproj.2 hlt1)
    rcases hcases with hwu | hwv_eq
    · cases hu2 : u.val.2
      · cases hw2 : w.val.2
        · exact huw.ne' (Subtype.ext (Prod.ext hwu (hw2.trans hu2.symm)))
        · have huC : doubProj u ∈ C := hwu ▸ doubCarrier_mem_of_snd_true hw2
          rcases h1 hu2 huC with ⟨hvC, hv2⟩
          exact hwv'.2 hw2 hvC hv2
      · cases hw2 : w.val.2
        · have hvC : doubProj w ∈ C := hwu.symm ▸ doubCarrier_mem_of_snd_true hu2
          exact huw'.2 hu2 hvC hw2
        · exact huw.ne' (Subtype.ext (Prod.ext hwu (hw2.trans hu2.symm)))
    · cases hv2 : v.val.2
      · cases hw2 : w.val.2
        · exact hwv.ne (Subtype.ext (Prod.ext hwv_eq (hw2.trans hv2.symm)))
        · have hvC : doubProj v ∈ C := hwv_eq ▸ doubCarrier_mem_of_snd_true hw2
          exact hwv'.2 hw2 hvC hv2
      · cases hw2 : w.val.2
        · have hvC : doubProj v ∈ C := doubCarrier_mem_of_snd_true hv2
          rcases h2 hv2 hvC with ⟨_, hu2⟩
          have hwC : w.val.1 ∈ C := by
            have : w.val.1 = v.val.1 := hwv_eq
            rw [this]; exact hvC
          exact huw'.2 hu2 hwC hw2
        · exact hwv.ne (Subtype.ext (Prod.ext hwv_eq (hw2.trans hv2.symm)))

/-- Project a maximal chain of `M[C; R]` to a maximal chain of `M` by dropping vertical steps. -/
theorem isMaxChain_proj (hR : TwistCond C R) (hT : IsTwistedLat R instL instB)
    {u v : DoubCarrier M C} {n : ℕ} {c : ℕ → DoubCarrier M C} (hc : IsMaxChain u v n c) :
    ∃ (m : ℕ) (c' : ℕ → M),
      IsMaxChain (doubProj u) (doubProj v) m c' ∧
      (∀ j < m, ∃ i < n, doubProj (c i) = c' j ∧ doubProj (c (i + 1)) = c' (j + 1)) ∧
      (∀ i < n, doubProj (c i) ≠ doubProj (c (i + 1)) →
        ∃ j < m, c' j = doubProj (c i) ∧ c' (j + 1) = doubProj (c (i + 1))) := by
  induction n generalizing v with
  | zero =>
    have huv : u = v := hc.1.symm.trans hc.2.1
    subst huv
    exact ⟨0, fun _ => doubProj u, ⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have hck : IsMaxChain u (c k) k c :=
      ⟨hc.1, rfl, fun i hi => hc.2.2 i (Nat.lt_succ_of_lt hi)⟩
    have hlast : c k ⋖ v := hc.2.1 ▸ hc.2.2 k (Nat.lt_succ_self k)
    rcases ih hck with ⟨m, c', hc', hfwd, hbwd⟩
    by_cases heq : doubProj (c k) = doubProj v
    · refine ⟨m, c', ⟨hc'.1, hc'.2.1.trans heq, hc'.2.2⟩, ?_, ?_⟩
      · intro j hj
        rcases hfwd j hj with ⟨i, hi, h1, h2⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
      · intro i hi hne
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hjeq
        · exact hbwd i hlt hne
        · rw [hjeq, hc.2.1] at hne; exact absurd heq hne
    · have hcov : doubProj (c k) ⋖ doubProj v := proj_covBy_of_covBy_ne hR hT hlast heq
      let c'' : ℕ → M := fun j => if j ≤ m then c' j else doubProj v
      have hc''_le : ∀ j ≤ m, c'' j = c' j := fun j hj => by simp [c'', hj]
      have hc''_gt : c'' (m + 1) = doubProj v := by simp [c'']
      refine ⟨m + 1, c'', ⟨?_, hc''_gt, ?_⟩, ?_, ?_⟩
      · simp [c'', hc'.1]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
        · rw [hc''_le j hlt.le, hc''_le (j + 1) hlt]; exact hc'.2.2 j hlt
        · rw [hjeq, hc''_le m le_rfl, hc''_gt, hc'.2.1]; exact hcov
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
        · rcases hfwd j hlt with ⟨i, hi, h1, h2⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, by rwa [hc''_le j hlt.le], by rwa [hc''_le (j + 1) hlt]⟩
        · refine ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
          · rw [hjeq, hc''_le m le_rfl, hc'.2.1]
          · rw [hjeq, hc''_gt, hc.2.1]
      · intro i hi hne
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hieq
        · rcases hbwd i hlt hne with ⟨j, hj, h1, h2⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, by rw [hc''_le j hj.le]; exact h1,
            by rw [hc''_le (j + 1) hj]; exact h2⟩
        · refine ⟨m, Nat.lt_succ_self m, ?_, ?_⟩
          · rw [hieq, hc''_le m le_rfl, hc'.2.1]
          · rw [hieq, hc''_gt, hc.2.1]

end FlipAndCovers
end DoubCore
end ISP
