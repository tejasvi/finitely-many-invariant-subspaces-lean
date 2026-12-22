import FinInv.Spec

/-!
# Corollary 1.2 (`cor:posets`): covers in the lattice of down-sets

A cover `S ⋖ S'` in `𝒪(P)` (Mathlib's `LowerSet P`, `P` finite) adds exactly one element: `S' = S ∪ {p}` with
`p ∉ S` (`Adds S S' p`).
* `insLS S p h`: the down-set `S ∪ {p}`, for `p` all of whose strict lower bounds lie in `S`.
* `covBy_of_adds`: `Adds S S' p → S ⋖ S'`.
* `exists_adds`: every cover `S ⋖ S'` is `Adds S S' p` for some `p` (a minimal element of `S' ∖ S`).
* `Adds.eq_of_mem`: the added element is unique.
* `lab_of_adds`: under `IsDownLabel τ t`, `t S S' = τ p` whenever `Adds S S' p`.
-/

namespace FinInv
namespace Pos

variable {P : Type*} [PartialOrder P]

theorem le_iff_mem {S T : LowerSet P} : S ≤ T ↔ ∀ x, x ∈ S → x ∈ T :=
  ⟨fun h _ hx => h hx, fun h x hx => h x hx⟩

/-- `S'` is `S ∪ {p}` with `p ∉ S`. -/
def Adds (S S' : LowerSet P) (p : P) : Prop :=
  p ∉ S ∧ ∀ x, x ∈ S' ↔ x = p ∨ x ∈ S

/-- The down-set `S ∪ {p}`, if every `y < p` lies in `S`. -/
def insLS (S : LowerSet P) (p : P) (h : ∀ y, y < p → y ∈ S) : LowerSet P :=
  ⟨insert p (S : Set P), fun a b hba ha => by
    rcases Set.mem_insert_iff.1 ha with hap | ha'
    · subst hap
      rcases hba.lt_or_eq with hlt | heq
      · exact Set.mem_insert_iff.2 (Or.inr (h b hlt))
      · exact Set.mem_insert_iff.2 (Or.inl heq)
    · exact Set.mem_insert_iff.2 (Or.inr (S.lower hba ha'))⟩

theorem mem_insLS {S : LowerSet P} {p : P} {h : ∀ y, y < p → y ∈ S} {x : P} :
    x ∈ insLS S p h ↔ x = p ∨ x ∈ S :=
  Set.mem_insert_iff

theorem adds_insLS {S : LowerSet P} {p : P} (h : ∀ y, y < p → y ∈ S) (hp : p ∉ S) : Adds S (insLS S p h) p :=
  ⟨hp, fun _ => mem_insLS⟩

theorem Adds.mem {S S' : LowerSet P} {p : P} (h : Adds S S' p) : p ∈ S' :=
  (h.2 p).2 (Or.inl rfl)

theorem Adds.le {S S' : LowerSet P} {p : P} (h : Adds S S' p) : S ≤ S' :=
  le_iff_mem.2 fun x hx => (h.2 x).2 (Or.inr hx)

theorem Adds.eq_of_mem {S S' : LowerSet P} {p q : P} (h : Adds S S' p) (hq : q ∈ S') (hq' : q ∉ S) : q = p :=
  ((h.2 q).1 hq).resolve_right hq'

/-- Every element strictly below the added element lies in `S`. -/
theorem Adds.lt_mem {S S' : LowerSet P} {p y : P} (h : Adds S S' p) (hy : y < p) : y ∈ S :=
  ((h.2 y).1 (S'.lower hy.le h.mem)).resolve_left (ne_of_lt hy)

theorem covBy_of_adds {S S' : LowerSet P} {p : P} (h : Adds S S' p) : S ⋖ S' := by
  have hlt : S < S' := lt_of_le_of_ne h.le fun he => h.1 (he ▸ h.mem)
  refine ⟨hlt, fun c hSc hcS' => ?_⟩
  have hnc : ¬ c ≤ S := not_le_of_gt hSc
  rw [le_iff_mem] at hnc
  push Not at hnc
  obtain ⟨x, hxc, hxS⟩ := hnc
  have hxp : x = p := h.eq_of_mem (le_iff_mem.1 hcS'.le x hxc) hxS
  subst hxp
  have hle : S' ≤ c := le_iff_mem.2 fun y hy => by
    rcases (h.2 y).1 hy with rfl | hyS
    · exact hxc
    · exact le_iff_mem.1 hSc.le y hyS
  exact not_le_of_gt hcS' hle

theorem exists_adds [Finite P] {S S' : LowerSet P} (h : S ⋖ S') : ∃ p, Adds S S' p := by
  have hne : ¬ S' ≤ S := not_le_of_gt h.lt
  rw [le_iff_mem] at hne
  push Not at hne
  obtain ⟨p, hpD, hmin⟩ := (wellFounded_lt (α := P)).has_min {x | x ∈ S' ∧ x ∉ S} hne
  have hlow : ∀ y, y < p → y ∈ S := fun y hy => by
    by_contra hyS
    exact hmin y ⟨S'.lower hy.le hpD.1, hyS⟩ hy
  have hA := adds_insLS hlow hpD.2
  have hle : insLS S p hlow ≤ S' := le_iff_mem.2 fun x hx => by
    rcases mem_insLS.1 hx with rfl | hxS
    · exact hpD.1
    · exact le_iff_mem.1 h.le x hxS
  have heq : insLS S p hlow = S' := hle.eq_of_not_lt (h.2 (covBy_of_adds hA).lt)
  exact ⟨p, heq ▸ hA⟩

theorem lab_of_adds {τ : P → WithTop ℂ} {t : LowerSet P → LowerSet P → WithTop ℂ} (hd : IsDownLabel τ t)
    {S S' : LowerSet P} {p : P} (h : Adds S S' p) : t S S' = τ p :=
  hd S S' p (covBy_of_adds h) h.mem h.1

theorem exists_coe_of_ne_top {x : WithTop ℂ} (h : x ≠ ⊤) : ∃ μ : ℂ, x = (μ : WithTop ℂ) := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd rfl h
  | coe a => exact ⟨a, rfl⟩

end Pos
end FinInv
