import FinInv.ThmB0
import FinInv.NecC

/-!
# Theorem B, necessity: the induction

Relative to the Riesz decomposition (`stmt_riesz_split`), the product decomposition along an idempotent (`SplitHyp`)
and the finite-dimensional factors (`FinDimHyp`), `thmB_nec_of` proves `stmt_thmB_nec`.

* `Good L t Σ`: the conclusion of Theorem B (necessity) with the components indexed by a finite type `ι` and the factors
  bundled as `LabLat` (a finite labelled lattice). `good_fin` turns it into the form of `stmt_thmB_nec`.
* Connected `Σ` (`good_conn`): one factor, `(L, t)` itself, with (a) from `prop_nec` if the space is
  infinite-dimensional and (b) from `FinDimHyp` otherwise.
* Disconnected `Σ`: `Σ = K₁ ∪ K₂` with `K₁`, `K₂` nonempty, closed and disjoint. The Riesz decomposition gives `P`,
  `T₁`, `T₂`, and `SplitHyp` gives `(L, t) ≅ (L₁, t₁) × (L₂, t₂)`. Both factors have at least two elements
  (`one_lt_card`), so the induction on `|L|` applies to `T₁` and `T₂`. The components of `Σ` are those of `K₁` together
  with those of `K₂` (`cc_split`), and the products combine (`good_prod`).
-/

namespace FinInv
namespace ThmB

open ISP

/-- A finite labelled lattice. -/
structure LabLat where
  /-- The lattice. -/
  α : Type
  [lat : Lattice α]
  [bo : BoundedOrder α]
  [ft : Fintype α]
  /-- The labelling. -/
  t : α → α → WithTop ℂ

attribute [local instance] LabLat.lat LabLat.bo LabLat.ft

/-- The factor conditions (a) or (b) for a component `S`. -/
def FacCond (F : LabLat) (S : Set ℂ) : Prop :=
  (Admissible F.α F.t ∧ FinLabelsIn F.t S) ∨
    ∃ ω : ℂ, S = {ω} ∧ (∀ x y : F.α, x ≤ y ∨ y ≤ x) ∧ Nontrivial F.α ∧ ∀ x y : F.α, x ⋖ y → F.t x y = (ω : WithTop ℂ)

/-- The conclusion of Theorem B (necessity) for `(L, t)` and `Σ`, with components indexed by a finite type. -/
def Good (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Sg : ι → Set ℂ) (F : ι → LabLat),
    Function.Injective Sg ∧ (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) ∧
    (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) ∧
    ∃ e : L ≃o ((i : ι) → (F i).α),
      (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = (F i).t (e x i) (e y i)) ∧ ∀ i, FacCond (F i) (Sg i)

section Reindex

/-- Reindexing a product along `q : ι ≃ κ`. -/
def piReindex {ι κ : Type} (F : ι → LabLat) (q : ι ≃ κ) : ((i : ι) → (F i).α) ≃o ((j : κ) → (F (q.symm j)).α) where
  toEquiv := Equiv.piCongrLeft' (fun i => (F i).α) q
  map_rel_iff' := by
    intro f g
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := q.symm.surjective i
      exact h j
    · intro h j
      exact h _

lemma piReindex_apply {ι κ : Type} (F : ι → LabLat) (q : ι ≃ κ) (f : (i : ι) → (F i).α) (j : κ) :
    piReindex F q f j = f (q.symm j) := rfl

end Reindex

/-- `Good` gives the conclusion of `stmt_thmB_nec`. -/
theorem good_fin {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {t : L → L → WithTop ℂ} {Sig : Set ℂ}
    (g : Good L t Sig) :
    ∃ (c : ℕ) (Sg : Fin c → Set ℂ),
      Function.Injective Sg ∧ (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) ∧
      (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) ∧
      ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
        ∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
          ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ) := by
  obtain ⟨ι, fι, Sg, F, hinj, hcomp, hall, e, hl, hfac⟩ := g
  obtain ⟨q, hq⟩ : ∃ q : ι ≃ Fin (Fintype.card ι), q = Fintype.equivFin ι := ⟨_, rfl⟩
  refine ⟨Fintype.card ι, fun j => Sg (q.symm j), hinj.comp q.symm.injective, fun j => hcomp _, fun z hz => ?_,
    fun j => (F (q.symm j)).α, fun j => (F (q.symm j)).lat, fun j => (F (q.symm j)).bo, fun j => (F (q.symm j)).ft,
    fun j => (F (q.symm j)).t, e.trans (piReindex F q), fun x y hxy j hne => hl x y hxy (q.symm j) hne,
    fun j => hfac (q.symm j)⟩
  obtain ⟨i, hi⟩ := hall z hz
  refine ⟨q i, ?_⟩
  show _ = Sg (q.symm (q i))
  rw [Equiv.symm_apply_apply, hi]

/-- Connected `Σ`: one factor. -/
theorem good_conn {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {t : L → L → WithTop ℂ} {Sig : Set ℂ}
    (hne : Sig.Nonempty) (hpc : IsPreconnected Sig) (hfac : FacCond ⟨L, t⟩ Sig) : Good L t Sig := by
  obtain ⟨z₀, hz₀⟩ := hne
  let e : L ≃o (Unit → L) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl
      map_rel_iff' := ⟨fun h => h (), fun h _ => h⟩ }
  exact ⟨Unit, inferInstance, fun _ => Sig, fun _ => ⟨L, t⟩, fun a b _ => Subsingleton.elim a b,
    fun _ => ⟨z₀, hz₀, (hpc.connectedComponentIn hz₀).symm⟩, fun z hz => ⟨(), hpc.connectedComponentIn hz⟩, e,
    fun _ _ _ _ _ => rfl, fun _ => hfac⟩

/-- For a splitting `Σ = K₁ ∪ K₂` into disjoint closed sets, the components of `Σ` meeting `K₁` are those of `K₁`. -/
theorem cc_split {Sig K₁ K₂ : Set ℂ} (h1 : IsClosed K₁) (h2 : IsClosed K₂) (hd : Disjoint K₁ K₂)
    (hS : Sig = K₁ ∪ K₂) {z : ℂ} (hz : z ∈ K₁) : connectedComponentIn Sig z = connectedComponentIn K₁ z := by
  have hzS : z ∈ Sig := by
    rw [hS]
    exact Or.inl hz
  apply le_antisymm
  · have hC : IsPreconnected (connectedComponentIn Sig z) := isPreconnected_connectedComponentIn
    have hsub : connectedComponentIn Sig z ⊆ K₁ ∪ K₂ := by
      rw [← hS]
      exact connectedComponentIn_subset Sig z
    have h3 := (isPreconnected_closed_iff.1 hC) K₁ K₂ h1 h2 hsub ⟨z, mem_connectedComponentIn hzS, hz⟩
    have hCK : connectedComponentIn Sig z ⊆ K₁ := by
      intro w hw
      by_contra hw1
      have hw2 : w ∈ K₂ := (hsub hw).resolve_left hw1
      obtain ⟨u, -, hu1, hu2⟩ := h3 ⟨w, hw, hw2⟩
      exact Set.disjoint_left.1 hd hu1 hu2
    exact hC.subset_connectedComponentIn (mem_connectedComponentIn hzS) hCK
  · exact connectedComponentIn_mono z (by rw [hS]; exact Set.subset_union_left)

/-- The product order isomorphism `α × γ ≃o β × δ`. -/
def prodIso {α β γ δ : Type} [PartialOrder α] [PartialOrder β] [PartialOrder γ] [PartialOrder δ] (e₁ : α ≃o β)
    (e₂ : γ ≃o δ) : α × γ ≃o β × δ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨a, c⟩ ⟨a', c'⟩
    show (e₁ a, e₂ c) ≤ (e₁ a', e₂ c') ↔ (a, c) ≤ (a', c')
    rw [Prod.mk_le_mk, Prod.mk_le_mk, e₁.le_iff_le, e₂.le_iff_le]

/-- Products over `ι₁ ⊕ ι₂`. -/
def sumPiIso {ι₁ ι₂ : Type} (F₁ : ι₁ → LabLat) (F₂ : ι₂ → LabLat) :
    ((i : ι₁ ⊕ ι₂) → (Sum.elim F₁ F₂ i).α) ≃o ((a : ι₁) → (F₁ a).α) × ((b : ι₂) → (F₂ b).α) where
  toEquiv := Equiv.sumPiEquivProdPi (fun i => (Sum.elim F₁ F₂ i).α)
  map_rel_iff' := by
    intro f g
    constructor
    · rintro ⟨h1, h2⟩ i
      cases i with
      | inl a => exact h1 a
      | inr b => exact h2 b
    · intro h
      exact ⟨fun a => h (Sum.inl a), fun b => h (Sum.inr b)⟩

/-- Products combine. -/
theorem good_prod {L L₁ L₂ : Type} [Lattice L] [BoundedOrder L] [Fintype L] [Lattice L₁] [BoundedOrder L₁]
    [Fintype L₁] [Lattice L₂] [BoundedOrder L₂] [Fintype L₂] {t : L → L → WithTop ℂ} {t₁ : L₁ → L₁ → WithTop ℂ}
    {t₂ : L₂ → L₂ → WithTop ℂ} (e : L ≃o L₁ × L₂)
    (he : ∀ x y : L, x ⋖ y →
      ((e x).2 = (e y).2 → t x y = t₁ (e x).1 (e y).1) ∧ ((e x).1 = (e y).1 → t x y = t₂ (e x).2 (e y).2))
    {Sig K₁ K₂ : Set ℂ} (h1 : IsClosed K₁) (h2 : IsClosed K₂) (hd : Disjoint K₁ K₂) (hS : Sig = K₁ ∪ K₂)
    (g₁ : Good L₁ t₁ K₁) (g₂ : Good L₂ t₂ K₂) : Good L t Sig := by
  obtain ⟨ι₁, f₁, Sg₁, F₁, hinj₁, hcomp₁, hall₁, e₁, hl₁, hfac₁⟩ := g₁
  obtain ⟨ι₂, f₂, Sg₂, F₂, hinj₂, hcomp₂, hall₂, e₂, hl₂, hfac₂⟩ := g₂
  have hmem₁ : ∀ a, ∃ z ∈ K₁, z ∈ Sg₁ a := fun a => by
    obtain ⟨z, hz, h⟩ := hcomp₁ a
    exact ⟨z, hz, h ▸ mem_connectedComponentIn hz⟩
  have hsub₂ : ∀ b, Sg₂ b ⊆ K₂ := fun b => by
    obtain ⟨z, -, h⟩ := hcomp₂ b
    rw [h]
    exact connectedComponentIn_subset K₂ z
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim Sg₁ Sg₂, Sum.elim F₁ F₂, ?_, ?_, ?_,
    e.trans ((prodIso e₁ e₂).trans (sumPiIso F₁ F₂).symm), ?_, ?_⟩
  · rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (hinj₁ h)
    · obtain ⟨z, hz, hza⟩ := hmem₁ a
      have hzb : z ∈ Sg₂ b' := by
        have h' : Sg₁ a = Sg₂ b' := h
        rw [← h']
        exact hza
      exact absurd (hsub₂ b' hzb) (Set.disjoint_left.1 hd hz)
    · obtain ⟨z, hz, hza⟩ := hmem₁ a'
      have hzb : z ∈ Sg₂ b := by
        have h' : Sg₂ b = Sg₁ a' := h
        rw [h']
        exact hza
      exact absurd (hsub₂ b hzb) (Set.disjoint_left.1 hd hz)
    · exact congrArg Sum.inr (hinj₂ h)
  · rintro (a | b)
    · obtain ⟨z, hz, h⟩ := hcomp₁ a
      refine ⟨z, by rw [hS]; exact Or.inl hz, ?_⟩
      show Sg₁ a = _
      rw [h, cc_split h1 h2 hd hS hz]
    · obtain ⟨z, hz, h⟩ := hcomp₂ b
      refine ⟨z, by rw [hS]; exact Or.inr hz, ?_⟩
      show Sg₂ b = _
      rw [h, cc_split (Sig := Sig) h2 h1 hd.symm (by rw [hS, Set.union_comm]) hz]
  · intro z hz
    rw [hS] at hz
    rcases hz with hz | hz
    · obtain ⟨a, ha⟩ := hall₁ z hz
      exact ⟨Sum.inl a, by rw [cc_split h1 h2 hd hS hz, ha]; rfl⟩
    · obtain ⟨b, hb⟩ := hall₂ z hz
      exact ⟨Sum.inr b, by rw [cc_split (Sig := Sig) h2 h1 hd.symm (by rw [hS, Set.union_comm]) hz, hb]; rfl⟩
  · intro x y hxy i hne
    have hc : e x ⋖ e y := (apply_covBy_apply_iff e).2 hxy
    have hc' := (Prod.mk_covBy_mk_iff (a₁ := (e x).1) (b₁ := (e x).2) (a₂ := (e y).1) (b₂ := (e y).2)).1 hc
    cases i with
    | inl a =>
      have hne' : e₁ (e x).1 a ≠ e₁ (e y).1 a := hne
      have h1ne : (e x).1 ≠ (e y).1 := fun h => hne' (by rw [h])
      rcases hc' with ⟨hc1, h2eq⟩ | ⟨-, h1eq⟩
      · rw [(he x y hxy).1 h2eq]
        exact hl₁ _ _ hc1 a hne'
      · exact absurd h1eq h1ne
    | inr b =>
      have hne' : e₂ (e x).2 b ≠ e₂ (e y).2 b := hne
      have h2ne : (e x).2 ≠ (e y).2 := fun h => hne' (by rw [h])
      rcases hc' with ⟨-, h2eq⟩ | ⟨hc2, h1eq⟩
      · exact absurd h2eq h2ne
      · rw [(he x y hxy).2 h1eq]
        exact hl₂ _ _ hc2 b hne'
  · rintro (a | b)
    · exact hfac₁ a
    · exact hfac₂ b

section Ops

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma nontrivial_of_spectrum {A : V →L[ℂ] V} (h : (spectrum ℂ A).Nonempty) : Nontrivial V := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have : Subsingleton (V →L[ℂ] V) := ⟨fun a b => ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
  rw [spectrum.of_subsingleton A] at h
  exact Set.not_nonempty_empty h

lemma one_lt_card [Nontrivial V] {A : V →L[ℂ] V} {L : Type} [PartialOrder L] [Fintype L] {t : L → L → WithTop ℂ}
    (hL : IsLatL A L t) : 1 < Fintype.card L := by
  obtain ⟨e, -⟩ := hL
  have hbot : (⊥ : Submodule ℂ V) ∈ Lat A := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Submodule.bot_coe]
      exact isClosed_singleton
    · rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
      exact Submodule.zero_mem _
  have htop : (⊤ : Submodule ℂ V) ∈ Lat A := ⟨by rw [Submodule.top_coe]; exact isClosed_univ, fun _ _ => trivial⟩
  have hne : (⊥ : Submodule ℂ V) ≠ ⊤ := bot_ne_top
  exact Fintype.one_lt_card_iff.2 ⟨e.symm ⟨⊥, hbot⟩, e.symm ⟨⊤, htop⟩,
    fun h => hne (congrArg Subtype.val (e.symm.injective h))⟩

end Ops

section Spaces

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma completeSpace_range {P : H →L[ℂ] H} (hP : P * P = P) : CompleteSpace ↥(LinearMap.range (P : H →ₗ[ℂ] H)) := by
  have hset : (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) = (1 - P : H →L[ℂ] H) ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      show (1 - P) (P y) = 0
      rw [sub_apply, one_apply_eq_self, ← mul_apply_eq_comp, hP, sub_self]
    · intro hx
      have h1 : (1 - P) x = 0 := hx
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h1
      exact ⟨x, h1.symm⟩
  have hcl : IsClosed (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) := by
    rw [hset]
    exact isClosed_singleton.preimage (1 - P).continuous
  exact hcl.completeSpace_coe

lemma completeSpace_ker (P : H →L[ℂ] H) : CompleteSpace ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) := by
  have hcl : IsClosed (LinearMap.ker (P : H →ₗ[ℂ] H) : Set H) := isClosed_singleton.preimage P.continuous
  exact hcl.completeSpace_coe

end Spaces

/-- **Theorem B**, necessity, in the form `Good`, by induction on `|L|`. -/
theorem good_of (hR : stmt_riesz_split) (hS : SplitHyp) (hF : FinDimHyp) :
    ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
      (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
      Fintype.card L = n → Sig.Nonempty → IsCompact Sig → spectrum ℂ T = Sig → IsLatL T L t → Good L t Sig := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H i1 i2 i3 T L j1 j2 j3 t Sig hn hne hc hσ hL
    by_cases hpc : IsPreconnected Sig
    · refine good_conn hne hpc ?_
      by_cases hfd : FiniteDimensional ℂ H
      · have hnt : Nontrivial H := nontrivial_of_spectrum (A := T) (by rw [hσ]; exact hne)
        obtain ⟨ω, hω, hch, hnt', hcov⟩ := hF H T L t hL (by rw [hσ]; exact hpc)
        exact Or.inr ⟨ω, hσ.symm.trans hω, hch, hnt', hcov⟩
      · have hfin : (Lat T).Finite := by
          obtain ⟨e, -⟩ := hL
          have : Finite ↥(Lat T) := Finite.of_equiv L e.toEquiv
          exact Set.toFinite _
        obtain ⟨-, hnec⟩ := prop_nec H T hfd hfin
        obtain ⟨hadm, hlab⟩ := hnec L t hL
        rw [hσ] at hlab
        exact Or.inl ⟨hadm, hlab⟩
    · obtain ⟨u, u', hu, hu', hsub, hne1, hne2, hemp⟩ : ∃ u u' : Set ℂ, IsClosed u ∧ IsClosed u' ∧
          Sig ⊆ u ∪ u' ∧ (Sig ∩ u).Nonempty ∧ (Sig ∩ u').Nonempty ∧ ¬ (Sig ∩ (u ∩ u')).Nonempty := by
        by_contra hcon
        apply hpc
        rw [isPreconnected_closed_iff]
        intro u u' hu hu' hsub hne1 hne2
        by_contra h3
        exact hcon ⟨u, u', hu, hu', hsub, hne1, hne2, h3⟩
      have hSc : IsClosed Sig := hc.isClosed
      have hd : Disjoint (Sig ∩ u) (Sig ∩ u') :=
        Set.disjoint_left.2 fun x h1 h2 => hemp ⟨x, h1.1, h1.2, h2.2⟩
      have hU : Sig = (Sig ∩ u) ∪ (Sig ∩ u') := by
        rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 hsub]
      obtain ⟨P, hPP, hPT, ⟨T₁, hT₁, hσ₁⟩, T₂, hT₂, hσ₂⟩ :=
        hR H T (Sig ∩ u) (Sig ∩ u') hne1 hne2 (hSc.inter hu) (hSc.inter hu') hd (hσ.trans hU)
      obtain ⟨L₁, il₁, ib₁, if₁, t₁, L₂, il₂, ib₂, if₂, t₂, hL₁, hL₂, e, he⟩ :=
        hS H T P hPP hPT T₁ hT₁ T₂ hT₂ L t hL
      have : CompleteSpace ↥(LinearMap.range (P : H →ₗ[ℂ] H)) := completeSpace_range hPP
      have : CompleteSpace ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) := completeSpace_ker P
      have hnt₁ : Nontrivial ↥(LinearMap.range (P : H →ₗ[ℂ] H)) :=
        @nontrivial_of_spectrum ↥(LinearMap.range (P : H →ₗ[ℂ] H)) _ _ T₁ (by rw [hσ₁]; exact hne1)
      have hnt₂ : Nontrivial ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) :=
        @nontrivial_of_spectrum ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) _ _ T₂ (by rw [hσ₂]; exact hne2)
      have hc₁ := @one_lt_card ↥(LinearMap.range (P : H →ₗ[ℂ] H)) _ _ hnt₁ T₁ L₁ _ _ t₁ hL₁
      have hc₂ := @one_lt_card ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) _ _ hnt₂ T₂ L₂ _ _ t₂ hL₂
      have hcard : Fintype.card L = Fintype.card L₁ * Fintype.card L₂ := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
      have hlt₁ : Fintype.card L₁ < n := by
        rw [← hn, hcard]
        nlinarith
      have hlt₂ : Fintype.card L₂ < n := by
        rw [← hn, hcard]
        nlinarith
      have g₁ := ih _ hlt₁ ↥(LinearMap.range (P : H →ₗ[ℂ] H)) T₁ L₁ t₁ (Sig ∩ u) rfl hne1 (hc.inter_right hu) hσ₁ hL₁
      have g₂ := ih _ hlt₂ ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) T₂ L₂ t₂ (Sig ∩ u') rfl hne2 (hc.inter_right hu') hσ₂ hL₂
      exact good_prod e he (hSc.inter hu) (hSc.inter hu') hd hU g₁ g₂

/-- **Theorem B**, necessity, relative to the Riesz decomposition and the two operator-theoretic steps. -/
theorem thmB_nec_of (hR : stmt_riesz_split) (hS : SplitHyp) (hF : FinDimHyp) : stmt_thmB_nec := by
  intro H _ _ _ T L _ _ _ t Sig hne hc hσ hL
  exact good_fin (good_of hR hS hF _ H T L t Sig rfl hne hc hσ hL)

end ThmB
end FinInv
