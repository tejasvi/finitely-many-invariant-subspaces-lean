import FinInv.ThmBSuffFB
import FinInv.ThmBFin

/-!
# Theorem B, finite-dimensional necessity

`fd_nec : FdNec`. Let `T` act on a finite-dimensional Hilbert space with `LatL T ≅ (L, t)`. By induction on `|L|`,
`(L, t)` is a product of chains, one for each eigenvalue `ω`, each with at least two elements and only `ω`-covers
(`GoodFd`).
* If `σ(T) = {ω}`, `(L, t)` itself is such a chain (`ThmB.finDimHyp`).
* Otherwise, pick `ω₀ ∈ σ(T)`. The finite-dimensional Riesz decomposition (`riesz_split_fd`) splits `T` into `T₁` with
  `σ(T₁) = {ω₀}` and `T₂` with `σ(T₂) = σ(T) ∖ {ω₀}`, and `ThmB.split_hyp` gives `(L, t) ≅ (L₁, t₁) × (L₂, t₂)`. Both
  factors have at least two elements, so the induction applies, and the products combine (`goodFd_prod`).
-/

namespace FinInv
namespace ThmBSuffF

open ISP ThmB

attribute [local instance] LabLat.lat LabLat.bo LabLat.ft

/-- `(L, t)` is a product of chains, one for each point `ω` of `Σ`, each with at least two elements and only
`ω`-covers. -/
def GoodFd (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ω : ι → ℂ) (F : ι → LabLat), Function.Injective ω ∧ Set.range ω = Sig ∧
    ∃ e : L ≃o ((i : ι) → (F i).α),
      (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = (F i).t (e x i) (e y i)) ∧
      ∀ i, (∀ x y : (F i).α, x ≤ y ∨ y ≤ x) ∧ Nontrivial (F i).α ∧
        ∀ x y : (F i).α, x ⋖ y → (F i).t x y = (ω i : WithTop ℂ)

/-- One chain. -/
theorem goodFd_single {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {t : L → L → WithTop ℂ} {ω : ℂ}
    (hch : ∀ x y : L, x ≤ y ∨ y ≤ x) (hnt : Nontrivial L) (hcov : ∀ x y : L, x ⋖ y → t x y = (ω : WithTop ℂ)) :
    GoodFd L t {ω} := by
  let e : L ≃o (Unit → L) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl
      map_rel_iff' := ⟨fun h => h (), fun h _ => h⟩ }
  exact ⟨Unit, inferInstance, fun _ => ω, fun _ => ⟨L, t⟩, fun a b _ => Subsingleton.elim a b, Set.range_const, e,
    fun _ _ _ _ _ => rfl, fun _ => ⟨hch, hnt, hcov⟩⟩

/-- Products combine. -/
theorem goodFd_prod {L L₁ L₂ : Type} [Lattice L] [BoundedOrder L] [Fintype L] [Lattice L₁] [BoundedOrder L₁]
    [Fintype L₁] [Lattice L₂] [BoundedOrder L₂] [Fintype L₂] {t : L → L → WithTop ℂ} {t₁ : L₁ → L₁ → WithTop ℂ}
    {t₂ : L₂ → L₂ → WithTop ℂ} (e : L ≃o L₁ × L₂)
    (he : ∀ x y : L, x ⋖ y →
      ((e x).2 = (e y).2 → t x y = t₁ (e x).1 (e y).1) ∧ ((e x).1 = (e y).1 → t x y = t₂ (e x).2 (e y).2))
    {K₁ K₂ : Set ℂ} (hd : Disjoint K₁ K₂) (g₁ : GoodFd L₁ t₁ K₁) (g₂ : GoodFd L₂ t₂ K₂) :
    GoodFd L t (K₁ ∪ K₂) := by
  obtain ⟨ι₁, f₁, ω₁, F₁, hinj₁, hr₁, e₁, hl₁, hfac₁⟩ := g₁
  obtain ⟨ι₂, f₂, ω₂, F₂, hinj₂, hr₂, e₂, hl₂, hfac₂⟩ := g₂
  have hm₁ : ∀ a, ω₁ a ∈ K₁ := fun a => by
    rw [← hr₁]
    exact Set.mem_range_self a
  have hm₂ : ∀ b, ω₂ b ∈ K₂ := fun b => by
    rw [← hr₂]
    exact Set.mem_range_self b
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim ω₁ ω₂, Sum.elim F₁ F₂, ?_, ?_,
    e.trans ((prodIso e₁ e₂).trans (sumPiIso F₁ F₂).symm), ?_, ?_⟩
  · rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (hinj₁ h)
    · have h' : ω₁ a = ω₂ b' := h
      exact (Set.disjoint_left.1 hd (hm₁ a) (by rw [h']; exact hm₂ b')).elim
    · have h' : ω₂ b = ω₁ a' := h
      exact (Set.disjoint_left.1 hd (hm₁ a') (by rw [← h']; exact hm₂ b)).elim
    · exact congrArg Sum.inr (hinj₂ h)
  · rw [Set.Sum.elim_range, hr₁, hr₂]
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

/-- `GoodFd` gives the conclusion of `FdNec`. -/
theorem goodFd_fin {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {t : L → L → WithTop ℂ} {Sig : Set ℂ}
    (g : GoodFd L t Sig) :
    ∃ (c : ℕ) (ω : Fin c → ℂ), Function.Injective ω ∧ Set.range ω = Sig ∧
      ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
        ∀ i, (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
          ∀ x y : Li i, x ⋖ y → ti i x y = (ω i : WithTop ℂ) := by
  obtain ⟨ι, fι, ω, F, hinj, hr, e, hl, hfac⟩ := g
  obtain ⟨q, hq⟩ : ∃ q : ι ≃ Fin (Fintype.card ι), q = Fintype.equivFin ι := ⟨_, rfl⟩
  exact ⟨Fintype.card ι, fun j => ω (q.symm j), hinj.comp q.symm.injective,
    (q.symm.surjective.range_comp ω).trans hr,
    fun j => (F (q.symm j)).α, fun j => (F (q.symm j)).lat, fun j => (F (q.symm j)).bo, fun j => (F (q.symm j)).ft,
    fun j => (F (q.symm j)).t, e.trans (piReindex F q), fun x y hxy j hne => hl x y hxy (q.symm j) hne,
    fun j => hfac (q.symm j)⟩

/-- The induction on `|L|`. -/
theorem good_fd : ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (T : H →L[ℂ] H) (L : Type) [Lattice L] [BoundedOrder L] [Fintype L]
    (t : L → L → WithTop ℂ), Fintype.card L = n → (spectrum ℂ T).Nonempty → IsLatL T L t →
    GoodFd L t (spectrum ℂ T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H i1 i2 i3 i4 T L j1 j2 j3 t hn hne hL
    have hnt : Nontrivial H := nontrivial_of_spectrum (A := T) hne
    by_cases hsub : (spectrum ℂ T).Subsingleton
    · obtain ⟨ω, hω, hch, hnt', hcov⟩ := finDimHyp H T L t hL hsub.isPreconnected
      rw [hω]
      exact goodFd_single hch hnt' hcov
    · obtain ⟨ω₀, hω₀⟩ := hne
      obtain ⟨P, hPP, hPT, ⟨T₁, hT₁, hσ₁⟩, T₂, hT₂, hσ₂⟩ := riesz_split_fd T hω₀
      obtain ⟨L₁, il₁, ib₁, if₁, t₁, L₂, il₂, ib₂, if₂, t₂, hL₁, hL₂, e, he⟩ :=
        split_hyp H T P hPP hPT T₁ hT₁ T₂ hT₂ L t hL
      have : CompleteSpace ↥(LinearMap.range (P : H →ₗ[ℂ] H)) := completeSpace_range hPP
      have : CompleteSpace ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) := completeSpace_ker P
      have hne₁ : (spectrum ℂ T₁).Nonempty := by
        rw [hσ₁]
        exact Set.singleton_nonempty ω₀
      have hne₂ : (spectrum ℂ T₂).Nonempty := by
        rw [hσ₂]
        by_contra h
        apply hsub
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
        exact Set.subsingleton_singleton.anti h
      have hnt₁ : Nontrivial ↥(LinearMap.range (P : H →ₗ[ℂ] H)) :=
        @nontrivial_of_spectrum ↥(LinearMap.range (P : H →ₗ[ℂ] H)) _ _ T₁ hne₁
      have hnt₂ : Nontrivial ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) :=
        @nontrivial_of_spectrum ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) _ _ T₂ hne₂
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
      have g₁ := ih _ hlt₁ ↥(LinearMap.range (P : H →ₗ[ℂ] H)) T₁ L₁ t₁ rfl hne₁ hL₁
      have g₂ := ih _ hlt₂ ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) T₂ L₂ t₂ rfl hne₂ hL₂
      rw [hσ₁] at g₁
      rw [hσ₂] at g₂
      have hU : spectrum ℂ T = {ω₀} ∪ (spectrum ℂ T \ {ω₀}) :=
        (Set.union_sdiff_cancel (Set.singleton_subset_iff.2 hω₀)).symm
      rw [hU]
      exact goodFd_prod e he Set.disjoint_sdiff_right g₁ g₂

end ThmBSuffF

namespace ThmB

open ISP ThmBSuffF

/-- **Theorem B, finite-dimensional necessity**: if `T` on a finite-dimensional Hilbert space has `σ(T) = Σ` and
`LatL T ≅ (L, t)`, then `(L, t)` is a product of chains, one for each `ω ∈ Σ`, each with at least two elements and
only `ω`-covers. -/
theorem fd_nec : FdNec := by
  intro L _ _ _ t Sig hne _ ⟨H, _, _, _, _, T, hσ, hL⟩
  subst hσ
  exact goodFd_fin (good_fd _ H T L t rfl hne hL)

end ThmB
end FinInv
