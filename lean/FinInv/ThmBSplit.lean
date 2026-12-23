import FinInv.ThmBSplitB
import FinInv.MoreB

/-!
# Theorem B, necessity: `SplitHyp`

`split_hyp : SplitHyp` (`FinInv/ThmB0.lean`). Let `P` be a bounded idempotent commuting with `T`, `T₁`, `T₂` the
restrictions of `T` to `ran P` and `ker P`, and `(L, t) ≅ LatL T` with `L` finite. Then `Lat T` is finite, so every
`N ∈ Lat T` is invariant under `P` (Remark 2.3, `rem_hyper`, as `P` commutes with `T`; this replaces the paper's
argument through the resolvent and (2.1)), and `Lat T ≃o Lat T₁ × Lat T₂` (`latSplit`). Hence
`Lat T₁` and `Lat T₂` are finite and carry labellings `(L₁, t₁) ≅ LatL T₁`, `(L₂, t₂) ≅ LatL T₂` (`latl_exists`). A
cover of `L` maps to a cover of `L₁ × L₂` that changes one coordinate; if it fixes the second coordinate, then
`N ∩ ker P = N' ∩ ker P`, and the label of `N ⋖ N'` is that of `N ∩ ran P ⋖ N' ∩ ran P` (`label_iff`,
`isGapLabel_unique`); symmetrically for the first coordinate.
-/

namespace FinInv
namespace ThmB

open ISP ThmBSplit

/-- The product of two order isomorphisms. -/
def splitProdIso {α β γ δ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ] [PartialOrder δ]
    (f : α ≃o β) (g : γ ≃o δ) : α × γ ≃o β × δ where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    show (f a1, g a2) ≤ (f b1, g b2) ↔ (a1, a2) ≤ (b1, b2)
    rw [Prod.mk_le_mk, Prod.mk_le_mk, f.le_iff_le, g.le_iff_le]

/-- **`SplitHyp`**: the product decomposition of `LatL T` along a bounded idempotent commuting with `T`. -/
theorem split_hyp : SplitHyp := by
  intro H _ _ _ T P hPP hPT T₁ hT₁ T₂ hT₂ L _ _ _ t hL
  classical
  obtain ⟨e₀, he₀⟩ := hL
  have hfin : (Lat T).Finite := Set.finite_coe_iff.1 (Finite.of_equiv L e₀.toEquiv)
  have hinv : ∀ N ∈ Lat T, ∀ x ∈ N, P x ∈ N := rem_hyper H T hfin P hPT
  let Φ := latSplit hPP hPT T₁ hT₁ T₂ hT₂ hinv
  have : CompleteSpace ↥(rgP P) := (isClosed_rgP hPP).completeSpace_coe
  have : CompleteSpace ↥(krP P) := isClosed_krP.completeSpace_coe
  have : Finite ↥(Lat T) := hfin.to_subtype
  have : Nonempty ↥(Lat T₁) := ⟨⟨⊥, GraphCrit.bot_mem_Lat T₁⟩⟩
  have : Nonempty ↥(Lat T₂) := ⟨⟨⊥, GraphCrit.bot_mem_Lat T₂⟩⟩
  have : Finite (↥(Lat T₁) × ↥(Lat T₂)) := Finite.of_equiv _ Φ.toEquiv
  have hfin₁ : (Lat T₁).Finite := Set.finite_coe_iff.1
    (Finite.of_surjective (Prod.fst : ↥(Lat T₁) × ↥(Lat T₂) → ↥(Lat T₁)) Prod.fst_surjective)
  have hfin₂ : (Lat T₂).Finite := Set.finite_coe_iff.1
    (Finite.of_surjective (Prod.snd : ↥(Lat T₁) × ↥(Lat T₂) → ↥(Lat T₂)) Prod.snd_surjective)
  obtain ⟨L₁, i1, i2, i3, t₁, e₁, he₁⟩ := latl_exists.{0} _ T₁ hfin₁
  obtain ⟨L₂, j1, j2, j3, t₂, e₂, he₂⟩ := latl_exists.{0} _ T₂ hfin₂
  let e : L ≃o L₁ × L₂ := e₀.trans (Φ.trans (splitProdIso e₁.symm e₂.symm))
  refine ⟨L₁, i1, i2, i3, t₁, L₂, j1, j2, j3, t₂, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, e, fun x y hxy => ⟨fun h2 => ?_,
    fun h1 => ?_⟩⟩
  · -- a cover that fixes the second coordinate
    have hcov : ((e x).1, (e x).2) ⋖ ((e y).1, (e y).2) := (apply_covBy_apply_iff e).2 hxy
    rw [h2] at hcov
    have hc : (e x).1 ⋖ (e y).1 := Prod.mk_covBy_mk_iff_left.1 hcov
    have hlab := he₁ _ _ hc
    have kx : ((e₁ (e x).1 : ↥(Lat T₁)) : Submodule ℂ ↥(rgP P)) =
        ((e₀ x : ↥(Lat T)) : Submodule ℂ H).comap (rgP P).subtype :=
      congrArg Subtype.val (OrderIso.apply_symm_apply e₁ (Φ (e₀ x)).1)
    have ky : ((e₁ (e y).1 : ↥(Lat T₁)) : Submodule ℂ ↥(rgP P)) =
        ((e₀ y : ↥(Lat T)) : Submodule ℂ H).comap (rgP P).subtype :=
      congrArg Subtype.val (OrderIso.apply_symm_apply e₁ (Φ (e₀ y)).1)
    rw [kx, ky] at hlab
    have hk : ((e₀ x : ↥(Lat T)) : Submodule ℂ H).comap (krP P).subtype =
        ((e₀ y : ↥(Lat T)) : Submodule ℂ H).comap (krP P).subtype :=
      congrArg Subtype.val (e₂.symm.injective (show e₂.symm (Φ (e₀ x)).2 = e₂.symm (Φ (e₀ y)).2 from h2))
    have hle : ((e₀ x : ↥(Lat T)) : Submodule ℂ H) ≤ (e₀ y : ↥(Lat T)) := e₀.le_iff_le.2 hxy.le
    have hkey : ∀ z ∈ ((e₀ y : ↥(Lat T)) : Submodule ℂ H), z - P z ∈ ((e₀ x : ↥(Lat T)) : Submodule ℂ H) := by
      intro z hz
      have hz' : (⟨z - P z, sub_P_mem_krP hPP z⟩ : ↥(krP P)) ∈
          ((e₀ y : ↥(Lat T)) : Submodule ℂ H).comap (krP P).subtype :=
        Submodule.sub_mem _ hz (hinv _ (e₀ y).2 z hz)
      rw [← hk] at hz'
      exact hz'
    exact isGapLabel_unique
      (label_iff (rgP P) (isClosed_rgP hPP) P (fun z => LinearMap.mem_range_self (P : H →ₗ[ℂ] H) z)
        (fun s hs => (mem_rgP_iff hPP).1 hs) T₁ hT₁ (e₀ x).2 hle (hinv _ (e₀ x).2) (hinv _ (e₀ y).2) hkey)
      (he₀ x y hxy) hlab
  · -- a cover that fixes the first coordinate
    have hcov : ((e x).1, (e x).2) ⋖ ((e y).1, (e y).2) := (apply_covBy_apply_iff e).2 hxy
    rw [h1] at hcov
    have hc : (e x).2 ⋖ (e y).2 := Prod.mk_covBy_mk_iff_right.1 hcov
    have hlab := he₂ _ _ hc
    have kx : ((e₂ (e x).2 : ↥(Lat T₂)) : Submodule ℂ ↥(krP P)) =
        ((e₀ x : ↥(Lat T)) : Submodule ℂ H).comap (krP P).subtype :=
      congrArg Subtype.val (OrderIso.apply_symm_apply e₂ (Φ (e₀ x)).2)
    have ky : ((e₂ (e y).2 : ↥(Lat T₂)) : Submodule ℂ ↥(krP P)) =
        ((e₀ y : ↥(Lat T)) : Submodule ℂ H).comap (krP P).subtype :=
      congrArg Subtype.val (OrderIso.apply_symm_apply e₂ (Φ (e₀ y)).2)
    rw [kx, ky] at hlab
    have hk : ((e₀ x : ↥(Lat T)) : Submodule ℂ H).comap (rgP P).subtype =
        ((e₀ y : ↥(Lat T)) : Submodule ℂ H).comap (rgP P).subtype :=
      congrArg Subtype.val (e₁.symm.injective (show e₁.symm (Φ (e₀ x)).1 = e₁.symm (Φ (e₀ y)).1 from h1))
    have hle : ((e₀ x : ↥(Lat T)) : Submodule ℂ H) ≤ (e₀ y : ↥(Lat T)) := e₀.le_iff_le.2 hxy.le
    have hq : ∀ z : H, (1 - P) z = z - P z := fun z => by
      rw [sub_apply, one_apply_eq_self]
    have hq1 : ∀ z, (1 - P) z ∈ krP P := fun z => by
      rw [hq]
      exact sub_P_mem_krP hPP z
    have hq2 : ∀ s ∈ krP P, (1 - P) s = s := fun s hs => by
      rw [hq, mem_krP_iff.1 hs, sub_zero]
    have hqN : ∀ (N : Submodule ℂ H), N ∈ Lat T → ∀ z ∈ N, (1 - P) z ∈ N := fun N hN z hz => by
      rw [hq]
      exact N.sub_mem hz (hinv N hN z hz)
    have hkey : ∀ z ∈ ((e₀ y : ↥(Lat T)) : Submodule ℂ H),
        z - (1 - P) z ∈ ((e₀ x : ↥(Lat T)) : Submodule ℂ H) := by
      intro z hz
      rw [hq, sub_sub_cancel]
      have hz' : (⟨P z, LinearMap.mem_range_self (P : H →ₗ[ℂ] H) z⟩ : ↥(rgP P)) ∈
          ((e₀ y : ↥(Lat T)) : Submodule ℂ H).comap (rgP P).subtype :=
        hinv _ (e₀ y).2 z hz
      rw [← hk] at hz'
      exact hz'
    exact isGapLabel_unique
      (label_iff (krP P) isClosed_krP (1 - P) hq1 hq2 T₂ hT₂ (e₀ x).2 hle (hqN _ (e₀ x).2) (hqN _ (e₀ y).2) hkey)
      (he₀ x y hxy) hlab

end ThmB
end FinInv
