import FinInv.PosB
import ISP.DoubAdm

/-!
# Corollary 1.2 (`cor:posets`): admissibility implies (i)–(iii), and `cor_posets_adm`

For `IsDownLabel τ t` on `𝒪(P)` (`P` finite) with `t` admissible:
* (i): a maximal chain from `∅` to `P` (`ISP.DoubCore.exists_isMaxChain`) has an `∞`-cover by (L1), and it adds an
  element `p` with `τ(p) = ∞`;
* (ii): for incomparable `p, q` with `τ(p) = τ(q) = μ ∈ ℂ`, `S = {x : x < p ∨ x < q}` has the two `μ`-covers
  `S ⋖ S ∪ {p}` and `S ⋖ S ∪ {q}`, which contradicts (L3);
* (iii): for `p ⋖ q` with `τ(p) ≠ τ(q)` finite, `S = {x : x < q, x ≠ p}` gives `S ⋖ S ∪ {p} ⋖ S ∪ {p, q}`, and by
  (L4) `[S, S ∪ {p, q}]` would have four elements, but it has at most three (`S ∪ {q}` is not a down-set).
-/

namespace FinInv
namespace Pos

variable {P : Type*} [PartialOrder P] [Finite P] {τ : P → WithTop ℂ} {t : LowerSet P → LowerSet P → WithTop ℂ}

instance finite_lowerSet : Finite (LowerSet P) :=
  Finite.of_injective (fun S : LowerSet P => (S : Set P)) SetLike.coe_injective

theorem cor_i (hd : IsDownLabel τ t) (hA : Admissible (LowerSet P) t) : ∃ p, τ p = ⊤ := by
  classical
  have : Fintype (LowerSet P) := Fintype.ofFinite _
  obtain ⟨n, c, hmc⟩ := ISP.DoubCore.exists_isMaxChain (bot_le : (⊥ : LowerSet P) ≤ ⊤)
  obtain ⟨i, hi, hti⟩ := hA.1 n c hmc
  obtain ⟨p, hp⟩ := exists_adds (hmc.2.2 i hi)
  exact ⟨p, (lab_of_adds hd hp).symm.trans hti⟩

omit [Finite P] in
theorem cor_ii (hd : IsDownLabel τ t) (hA : Admissible (LowerSet P) t) :
    ∀ p q : P, ¬ p ≤ q → ¬ q ≤ p → τ p ≠ ⊤ → τ q ≠ ⊤ → τ p ≠ τ q := by
  intro p q hnpq hnqp hp _ hpq
  obtain ⟨μ, hμ⟩ := exists_coe_of_ne_top hp
  let S : LowerSet P := ⟨{x | x < p ∨ x < q}, fun a b hba ha => by
    show b < p ∨ b < q
    rcases (show a < p ∨ a < q from ha) with ha | ha
    · exact Or.inl (lt_of_le_of_lt hba ha)
    · exact Or.inr (lt_of_le_of_lt hba ha)⟩
  have hmS : ∀ x, x ∈ S ↔ x < p ∨ x < q := fun _ => Iff.rfl
  have hpS : p ∉ S := by
    rw [hmS]
    rintro (h | h)
    · exact lt_irrefl p h
    · exact hnpq h.le
  have hqS : q ∉ S := by
    rw [hmS]
    rintro (h | h)
    · exact hnqp h.le
    · exact lt_irrefl q h
  have hAp := adds_insLS (S := S) (fun y hy => (hmS y).2 (Or.inl hy)) hpS
  have hAq := adds_insLS (S := S) (fun y hy => (hmS y).2 (Or.inr hy)) hqS
  have h1 : IsMuCov t μ S (insLS S p fun y hy => (hmS y).2 (Or.inl hy)) :=
    ⟨covBy_of_adds hAp, (lab_of_adds hd hAp).trans hμ⟩
  have h2 : IsMuCov t μ S (insLS S q fun y hy => (hmS y).2 (Or.inr hy)) :=
    ⟨covBy_of_adds hAq, (lab_of_adds hd hAq).trans (hpq.symm.trans hμ)⟩
  have heq := hA.2.2.1 μ _ _ _ h1 h2
  have hpq' : p = q := hAq.eq_of_mem (heq ▸ hAp.mem) hpS
  exact hnpq (le_of_eq hpq')

theorem cor_iii (hd : IsDownLabel τ t) (hA : Admissible (LowerSet P) t) :
    ∀ p q : P, p ⋖ q → τ p ≠ ⊤ → τ q ≠ ⊤ → τ p = τ q := by
  intro p q hcov hp hq
  by_contra hne
  obtain ⟨μ, hμ⟩ := exists_coe_of_ne_top hp
  obtain ⟨ν, hν⟩ := exists_coe_of_ne_top hq
  have hμν : μ ≠ ν := fun h => hne (by rw [hμ, hν, h])
  have hpq : p < q := hcov.lt
  let S : LowerSet P := ⟨{x | x < q ∧ x ≠ p}, fun a b hba ha => by
    have ha' : a < q ∧ a ≠ p := ha
    show b < q ∧ b ≠ p
    refine ⟨lt_of_le_of_lt hba ha'.1, fun hbp => ?_⟩
    subst hbp
    exact hcov.2 (lt_of_le_of_ne hba (Ne.symm ha'.2)) ha'.1⟩
  have hmS : ∀ x, x ∈ S ↔ x < q ∧ x ≠ p := fun _ => Iff.rfl
  have hpS : p ∉ S := fun h => ((hmS p).1 h).2 rfl
  have hlowp : ∀ y, y < p → y ∈ S := fun y hy => (hmS y).2 ⟨hy.trans hpq, ne_of_lt hy⟩
  have hAp := adds_insLS hlowp hpS
  have hlowq : ∀ y, y < q → y ∈ insLS S p hlowp := fun y hy => by
    rw [mem_insLS]
    by_cases hyp : y = p
    · exact Or.inl hyp
    · exact Or.inr ((hmS y).2 ⟨hy, hyp⟩)
  have hqS' : q ∉ insLS S p hlowp := by
    rw [mem_insLS]
    rintro (h | h)
    · exact (ne_of_gt hpq) h
    · exact lt_irrefl q ((hmS q).1 h).1
  have hAq := adds_insLS hlowq hqS'
  have h1 : IsMuCov t μ S (insLS S p hlowp) := ⟨covBy_of_adds hAp, (lab_of_adds hd hAp).trans hμ⟩
  have h2 : IsMuCov t ν (insLS S p hlowp) (insLS (insLS S p hlowp) q hlowq) :=
    ⟨covBy_of_adds hAq, (lab_of_adds hd hAq).trans hν⟩
  have h4 := hA.2.2.2.2 μ ν _ _ _ h1 h2 hμν
  -- `[S, S ∪ {p, q}]` has at most three elements
  set a := insLS S p hlowp with ha
  set c := insLS a q hlowq with hc
  have hsub : Set.Icc S c ⊆ {S, a, c} := by
    intro L hL
    obtain ⟨hSL, hLc⟩ := hL
    have hSsub : ∀ z, z ∈ S → z ∈ L := le_iff_mem.1 hSL
    have hcm : ∀ z, z ∈ c ↔ z = q ∨ z = p ∨ z ∈ S := fun z => by
      rw [hAq.2 z, hAp.2 z]
    have hLsub : ∀ z, z ∈ L → z = q ∨ z = p ∨ z ∈ S := fun z hz => (hcm z).1 (le_iff_mem.1 hLc z hz)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hqL : q ∈ L
    · right; right
      have hpL : p ∈ L := L.lower hpq.le hqL
      refine SetLike.ext fun z => ⟨fun hz => (hcm z).2 (hLsub z hz), fun hz => ?_⟩
      rcases (hcm z).1 hz with rfl | rfl | hz'
      · exact hqL
      · exact hpL
      · exact hSsub z hz'
    · by_cases hpL : p ∈ L
      · right; left
        refine SetLike.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · rcases hLsub z hz with rfl | rfl | hz'
          · exact absurd hz hqL
          · exact hAp.mem
          · exact (hAp.2 z).2 (Or.inr hz')
        · rcases (hAp.2 z).1 hz with rfl | hz'
          · exact hpL
          · exact hSsub z hz'
      · left
        refine SetLike.ext fun z => ⟨fun hz => ?_, fun hz => hSsub z hz⟩
        rcases hLsub z hz with rfl | rfl | hz'
        · exact absurd hz hqL
        · exact absurd hz hpL
        · exact hz'
  have hle : (Set.Icc S c).ncard ≤ 3 := by
    calc (Set.Icc S c).ncard ≤ ({S, a, c} : Set (LowerSet P)).ncard := Set.ncard_le_ncard hsub
      _ ≤ ({a, c} : Set (LowerSet P)).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (({c} : Set (LowerSet P)).ncard + 1) + 1 := by
          have := Set.ncard_insert_le a ({c} : Set (LowerSet P))
          omega
      _ = 3 := by rw [Set.ncard_singleton]
  rw [Nat.card_coe_set_eq] at h4
  omega

theorem corCond_of_adm (hd : IsDownLabel τ t) (hA : Admissible (LowerSet P) t) : CorCond τ :=
  ⟨cor_i hd hA, cor_ii hd hA, cor_iii hd hA⟩

/-- **Corollary 1.2**, the combinatorial part: the labelling `t(S ⋖ S ∪ {p}) = τ(p)` of `𝒪(P)` is admissible iff
`τ` satisfies (i)–(iii). -/
theorem cor_posets_adm : stmt_cor_posets_adm := fun _ _ _ _ _ hd =>
  ⟨corCond_of_adm hd, adm_of_corCond hd⟩

end Pos

theorem cor_posets_adm : stmt_cor_posets_adm := Pos.cor_posets_adm

end FinInv
