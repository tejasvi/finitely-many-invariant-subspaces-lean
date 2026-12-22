import FinInv.PosC
import ISP.CorNecE

/-!
# Corollary 1.2 (`cor:posets`): the form of the labels and the necessity of (i)–(iii), relative to Proposition 2.2

* `downLabel_of_adm`: if a labelling `t` of `𝒪(P)` (`P` finite) is admissible, then `t(S ⋖ S ∪ {p}) = τ(p)` for
  `τ(p) = t(↓p ∖ {p} ⋖ ↓p)`. By (L2), a finite label of a cover that adds `p` is carried to the cover
  `↓p ∖ {p} ⋖ ↓p` (meet with `↓p`, then join with `↓p ∖ {p}`), and a finite label of `↓p ∖ {p} ⋖ ↓p` is carried to
  every cover that adds `p` (join with `S`); so the two labels are both `∞` or equal.
* `cor_posets_form_of`, `cor_posets_nec_of`: the first sentence of Corollary 1.2 and the necessity of (i)–(iii), from
  Proposition 2.2 (`stmt_prop_nec`), which gives the admissibility of `LatL T` when `Lat T ≅ 𝒪(P)` is finite.
-/

namespace FinInv
namespace Pos

variable {P : Type*} [PartialOrder P] [Finite P] {t : LowerSet P → LowerSet P → WithTop ℂ}

omit [Finite P] in
theorem adds_Iio_Iic (p : P) : Adds (LowerSet.Iio p) (LowerSet.Iic p) p :=
  ⟨fun h => lt_irrefl p (LowerSet.mem_Iio_iff.1 h), fun x => by
    rw [LowerSet.mem_Iic_iff, LowerSet.mem_Iio_iff]
    exact le_iff_eq_or_lt⟩

theorem downLabel_of_adm (hA : Admissible (LowerSet P) t) :
    IsDownLabel (fun p => t (LowerSet.Iio p) (LowerSet.Iic p)) t := by
  intro S S' p hcov hpS' hpS
  obtain ⟨p', hA'⟩ := exists_adds hcov
  have hpp' : p = p' := hA'.eq_of_mem hpS' hpS
  subst hpp'
  have hB := adds_Iio_Iic p
  have hcovB := covBy_of_adds hB
  -- `↓p ∖ {p} ≤ S` and `↓p ⊔ S = S'`
  have hIioS : ∀ z, z ∈ LowerSet.Iio p → z ∈ S := fun z hz => hA'.lt_mem (LowerSet.mem_Iio_iff.1 hz)
  -- from a finite label of `S ⋖ S'` to `↓p ∖ {p} ⋖ ↓p`
  have hdown : ∀ μ : ℂ, t S S' = (μ : WithTop ℂ) → t (LowerSet.Iio p) (LowerSet.Iic p) = (μ : WithTop ℂ) := by
    intro μ hμ
    have h1 := (hA.2.1 μ S S' (LowerSet.Iic p) ⟨hcov, hμ⟩).2
    have hne1 : S ⊓ LowerSet.Iic p ≠ S' ⊓ LowerSet.Iic p := fun h => by
      have : p ∈ S' ⊓ LowerSet.Iic p := LowerSet.mem_inf_iff.2 ⟨hpS', LowerSet.mem_Iic_iff.2 le_rfl⟩
      rw [← h] at this
      exact hpS (LowerSet.mem_inf_iff.1 this).1
    have h2 := (hA.2.1 μ _ _ (LowerSet.Iio p) (h1 hne1)).1
    have hX : S ⊓ LowerSet.Iic p ⊔ LowerSet.Iio p = LowerSet.Iio p := by
      refine SetLike.ext fun z => ?_
      simp only [LowerSet.mem_sup_iff, LowerSet.mem_inf_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iio_iff]
      constructor
      · rintro (⟨hzS, hzp⟩ | hzp)
        · exact lt_of_le_of_ne hzp fun h => hpS (h ▸ hzS)
        · exact hzp
      · exact Or.inr
    have hY : S' ⊓ LowerSet.Iic p ⊔ LowerSet.Iio p = LowerSet.Iic p := by
      refine SetLike.ext fun z => ?_
      simp only [LowerSet.mem_sup_iff, LowerSet.mem_inf_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iio_iff]
      constructor
      · rintro (⟨_, hzp⟩ | hzp)
        · exact hzp
        · exact hzp.le
      · intro hzp
        rcases hzp.lt_or_eq with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl ⟨heq ▸ hpS', hzp⟩
    have hne2 : S ⊓ LowerSet.Iic p ⊔ LowerSet.Iio p ≠ S' ⊓ LowerSet.Iic p ⊔ LowerSet.Iio p := by
      rw [hX, hY]
      exact hcovB.ne
    have h3 := h2 hne2
    rw [hX, hY] at h3
    exact h3.2
  -- from a finite label of `↓p ∖ {p} ⋖ ↓p` to `S ⋖ S'`
  have hup : ∀ μ : ℂ, t (LowerSet.Iio p) (LowerSet.Iic p) = (μ : WithTop ℂ) → t S S' = (μ : WithTop ℂ) := by
    intro μ hμ
    have h1 := (hA.2.1 μ _ _ S ⟨hcovB, hμ⟩).1
    have hX : LowerSet.Iio p ⊔ S = S := by
      refine SetLike.ext fun z => ?_
      rw [LowerSet.mem_sup_iff]
      exact ⟨fun h => h.elim (hIioS z) id, Or.inr⟩
    have hY : LowerSet.Iic p ⊔ S = S' := by
      refine SetLike.ext fun z => ?_
      rw [LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, hA'.2 z]
      constructor
      · rintro (hzp | hzS)
        · rcases hzp.lt_or_eq with hlt | heq
          · exact Or.inr (hA'.lt_mem hlt)
          · exact Or.inl heq
        · exact Or.inr hzS
      · rintro (rfl | hzS)
        · exact Or.inl le_rfl
        · exact Or.inr hzS
    have hne : LowerSet.Iio p ⊔ S ≠ LowerSet.Iic p ⊔ S := by
      rw [hX, hY]
      exact hcov.ne
    have h2 := h1 hne
    rw [hX, hY] at h2
    exact h2.2
  show t S S' = t (LowerSet.Iio p) (LowerSet.Iic p)
  by_cases ha : t S S' = ⊤
  · by_cases hb : t (LowerSet.Iio p) (LowerSet.Iic p) = ⊤
    · rw [ha, hb]
    · obtain ⟨μ, hμ⟩ := exists_coe_of_ne_top hb
      rw [hup μ hμ] at ha
      exact absurd ha WithTop.coe_ne_top
  · obtain ⟨μ, hμ⟩ := exists_coe_of_ne_top ha
    rw [hμ, hdown μ hμ]

theorem adm_of_latL (h : stmt_prop_nec.{0}) {P : Type} [PartialOrder P] [Fintype P] {T : ISP.ell2 →L[ℂ] ISP.ell2}
    {t : LowerSet P → LowerSet P → WithTop ℂ} (hL : IsLatL T (LowerSet P) t) : Admissible (LowerSet P) t := by
  classical
  have : Fintype (LowerSet P) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := hL
  have hfin : (ISP.Lat T).Finite := Set.finite_coe_iff.1 (Finite.of_equiv (LowerSet P) e.toEquiv)
  exact ((h ISP.ell2 T ISP.CorNecE.ell2_not_finiteDimensional hfin).2 (LowerSet P) t ⟨e, he⟩).1

/-- **Corollary 1.2**, first sentence, relative to Proposition 2.2. -/
theorem cor_posets_form_of (h : stmt_prop_nec.{0}) : stmt_cor_posets_form := by
  intro P _ _ T t hL
  exact ⟨_, downLabel_of_adm (adm_of_latL h hL)⟩

/-- **Corollary 1.2**, necessity of (i)–(iii), relative to Proposition 2.2. -/
theorem cor_posets_nec_of (h : stmt_prop_nec.{0}) : stmt_cor_posets_nec := by
  intro P _ _ T t τ hL hd
  exact corCond_of_adm hd (adm_of_latL h hL)

end Pos

theorem cor_posets_form_of (h : stmt_prop_nec.{0}) : stmt_cor_posets_form := Pos.cor_posets_form_of h

theorem cor_posets_nec_of (h : stmt_prop_nec.{0}) : stmt_cor_posets_nec := Pos.cor_posets_nec_of h

end FinInv
