import ISP.FunctorGlueB

/-!
# A presentation of the functor of a gap datum: the isomorphism and `stmt_gap_presentation`

* `psiEquiv`: `PresLat c N ≃ GapLat D`, `(m, W) ↦ (m, dim W − dim N_m)`, with inverse `(m, i) ↦ (m, W_i(m))`
  (`classify`, `finrank_Wsub`); it carries `presLE` to `gapLE` (`psi_le_iff`, from `Wsub_le_iff`).
* `gap_presentation : stmt_gap_presentation`: one generator `X_c` for each `c ≠ ⊥` (an enumeration of `{c ≠ ⊥}`), and
  `N_m = V_m ∩ ker π_m`.
-/

open ISP.Functor ISP.Gap

namespace ISP
namespace FunctorGlue

variable {D : GapDatum} {p n : ℕ}

/-- `(m, W) ↦ (m, dim W − dim N_m)`, with inverse `(m, i) ↦ (m, W_i(m))`. -/
noncomputable def psiEquiv (hD : IsGapDatum D) (hkn : ∀ m, D.k m ≤ n + 1) {c : Fin p → D.M}
    (hinj : Function.Injective c) (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) :
    PresLat c (Nsub D n c) ≃ GapLat D where
  toFun u := ⟨(u.val.1, Module.finrank ℂ u.val.2 - Module.finrank ℂ (Nsub D n c u.val.1)),
    (classify hD hkn hinj hgen u.val.1 u.2.1 u.2.2.1 u.2.2.2).1⟩
  invFun v := ⟨(v.val.1, Wsub D n c v.val.1 v.val.2),
    Nsub_le_Wsub c v.val.1 v.val.2, Wsub_le_Vm c v.val.1 v.val.2, fun _ hs => Wsub_zop hkn c v.val.1 v.val.2 hs⟩
  left_inv u := Subtype.ext (Prod.ext rfl (classify hD hkn hinj hgen u.val.1 u.2.1 u.2.2.1 u.2.2.2).2.symm)
  right_inv v := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show Module.finrank ℂ (Wsub D n c v.val.1 v.val.2) - Module.finrank ℂ (Nsub D n c v.val.1) = v.val.2
    rw [finrank_Wsub hD hkn hinj hgen v.val.1 v.2]
    omega

lemma psi_le_iff (hD : IsGapDatum D) (hkn : ∀ m, D.k m ≤ n + 1) {c : Fin p → D.M} (hinj : Function.Injective c)
    (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) (u v : PresLat c (Nsub D n c)) :
    presLE c (Nsub D n c) u v ↔ gapLE D (psiEquiv hD hkn hinj hgen u) (psiEquiv hD hkn hinj hgen v) := by
  obtain ⟨hiu, hu⟩ := classify hD hkn hinj hgen u.val.1 u.2.1 u.2.2.1 u.2.2.2
  obtain ⟨hiv, hv⟩ := classify hD hkn hinj hgen v.val.1 v.2.1 v.2.2.1 v.2.2.2
  show (u.val.1 ≤ v.val.1 ∧ u.val.2 ≤ v.val.2) ↔
    (u.val.1 ≤ v.val.1 ∧ Module.finrank ℂ u.val.2 - Module.finrank ℂ (Nsub D n c u.val.1) ≤
      D.κ u.val.1 v.val.1 + (Module.finrank ℂ v.val.2 - Module.finrank ℂ (Nsub D n c v.val.1)))
  constructor
  · rintro ⟨hm, hW⟩
    exact ⟨hm, (Wsub_le_iff hD hkn hinj hgen hm hiu hiv).mp (hu.symm.trans_le (hW.trans_eq hv))⟩
  · rintro ⟨hm, hle⟩
    exact ⟨hm, hu.trans_le (((Wsub_le_iff hD hkn hinj hgen hm hiu hiv).mpr hle).trans_eq hv.symm)⟩

/-- **A presentation of the functor of a gap datum.** -/
theorem gap_presentation : stmt_gap_presentation := by
  intro D hD hk0 n hkn
  classical
  let e := Fintype.equivFin {m : D.M // m ≠ ⊥}
  let c : Fin (Fintype.card {m : D.M // m ≠ ⊥}) → D.M := fun i => (e.symm i).val
  have hinj : Function.Injective c := Subtype.val_injective.comp e.symm.injective
  have hne : ∀ i, c i ≠ ⊥ := fun i => (e.symm i).2
  have hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m := by
    intro m hm
    have hm' : m ≠ ⊥ := fun h => hm (by rw [h]; exact hk0)
    refine ⟨e ⟨m, hm'⟩, ?_⟩
    show (e.symm (e ⟨m, hm'⟩)).val = m
    rw [Equiv.symm_apply_apply]
  refine ⟨Fintype.card {m : D.M // m ≠ ⊥}, c, Nsub D n c, hne, fun m => inf_le_left,
    fun m _ hs => Nsub_zop hkn c m hs, Nsub_mono hD c, psiEquiv hD hkn hinj hgen,
    psi_le_iff hD hkn hinj hgen, fun u => ⟨rfl, ?_⟩⟩
  show Module.finrank ℂ u.val.2 =
    Module.finrank ℂ (Nsub D n c u.val.1) + (Module.finrank ℂ u.val.2 - Module.finrank ℂ (Nsub D n c u.val.1))
  have := Submodule.finrank_mono u.2.1
  omega

end FunctorGlue

theorem gap_presentation : Functor.stmt_gap_presentation := FunctorGlue.gap_presentation

end ISP
