import FinInv.SpecXi
import FinInv.Base0Use
import FinInv.Wire

/-!
# The paragraph after Corollary 1.2

`gap_sets : stmt_gap_sets` (`FinInv/SpecXi.lean`), from Corollary 1.2 (`cor_posets_form`, `cor_posets_nec`,
`cor_posets_suff`). If `T` is given, `Ξ` is the set of the `p` with `τ(p) ≠ ∞`. By (iii) `τ` is constant on the
components of the graph on `Ξ`, so by (ii) two elements of a component are comparable. Conversely, let `τ` have the same
finite value on the elements of a component and different values on different components, and `τ = ∞` outside `Ξ`.
-/

namespace FinInv

open ISP

variable {P : Type} [PartialOrder P]

/-- For every `p` there is a cover of `𝒪(P)` that adds `p`. -/
theorem exists_cover_adding (p : P) : ∃ S S' : LowerSet P, S ⋖ S' ∧ p ∈ S' ∧ p ∉ S := by
  let S : LowerSet P := ⟨Set.Iio p, fun _ _ hba ha => lt_of_le_of_lt hba ha⟩
  have hp : p ∉ S := fun h => lt_irrefl p h
  have h := Pos.adds_insLS (S := S) (p := p) (fun _ hy => hy) hp
  exact ⟨S, _, Pos.covBy_of_adds h, h.mem, hp⟩

/-- The covers with a finite label are those that add an element of `Ξ` if and only if `τ` is finite exactly on `Ξ`. -/
theorem xi_iff {τ : P → WithTop ℂ} {t : LowerSet P → LowerSet P → WithTop ℂ} (hτ : IsDownLabel τ t) (Xi : Set P) :
    (∀ (S S' : LowerSet P) (p : P), S ⋖ S' → p ∈ S' → p ∉ S → (t S S' ≠ ⊤ ↔ p ∈ Xi)) ↔ ∀ p, τ p ≠ ⊤ ↔ p ∈ Xi := by
  refine ⟨fun h p => ?_, fun h S S' p hS h1 h2 => ?_⟩
  · obtain ⟨S, S', hS, h1, h2⟩ := exists_cover_adding p
    rw [← hτ S S' p hS h1 h2]
    exact h S S' p hS h1 h2
  · rw [hτ S S' p hS h1 h2]
    exact h p

/-- The paragraph after Corollary 1.2, first sentence. -/
theorem gap_sets : stmt_gap_sets := by
  intro P _ _ Xi
  constructor
  · rintro ⟨T, t, hT, ht⟩
    obtain ⟨τ, hτ⟩ := cor_posets_form P T t hT
    obtain ⟨⟨p₀, hp₀⟩, h2, h3⟩ := cor_posets_nec P T t τ hT hτ
    have hX := (xi_iff hτ Xi).1 ht
    refine ⟨fun h => (hX p₀).2 (by rw [h]; trivial) hp₀, fun p hp q hq hpq => ?_⟩
    have hconst : τ p = τ q := by
      clear hp hq
      induction hpq with
      | rel x y h => exact h3 x y h.2.2 ((hX x).2 h.1) ((hX y).2 h.2.1)
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    by_contra hcon
    push Not at hcon
    exact h2 p q hcon.1 hcon.2 ((hX p).2 hp) ((hX q).2 hq) hconst
  · rintro ⟨hne, hch⟩
    classical
    obtain ⟨p₀, hp₀⟩ := (Set.ne_univ_iff_exists_notMem Xi).1 hne
    let s : Setoid P := Relation.EqvGen.setoid (XiEdge Xi)
    have : Finite (Quotient s) := Quotient.finite s
    let f := Finite.equivFin (Quotient s)
    let τ : P → WithTop ℂ := fun p => if p ∈ Xi then (((f (Quotient.mk s p) : ℕ) : ℂ) : WithTop ℂ) else ⊤
    have hτ1 : ∀ p ∈ Xi, τ p = (((f (Quotient.mk s p) : ℕ) : ℂ) : WithTop ℂ) := fun p hp => ite_eq_left hp
    have hτ2 : ∀ p, τ p ≠ ⊤ ↔ p ∈ Xi := fun p => by
      by_cases hp : p ∈ Xi
      · rw [hτ1 p hp]
        exact ⟨fun _ => hp, fun _ => WithTop.coe_ne_top⟩
      · have h1 : τ p = ⊤ := ite_eq_right hp
        exact ⟨fun h => absurd h1 h, fun h => absurd h hp⟩
    have hcond : CorCond τ := by
      refine ⟨⟨p₀, ite_eq_right hp₀⟩, fun p q hpq hqp hp hq h => ?_, fun p q hpq hp hq => ?_⟩
      · rw [hτ2] at hp hq
        rw [hτ1 p hp, hτ1 q hq, WithTop.coe_inj, Nat.cast_inj, Fin.val_inj, f.apply_eq_iff_eq] at h
        rcases hch p hp q hq (Quotient.exact h) with h1 | h1
        · exact hpq h1
        · exact hqp h1
      · rw [hτ2] at hp hq
        rw [hτ1 p hp, hτ1 q hq]
        have h1 : Quotient.mk s p = Quotient.mk s q := Quotient.sound (Relation.EqvGen.rel p q ⟨hp, hq, hpq⟩)
        rw [h1]
    obtain ⟨T, t, ht, hT⟩ := cor_posets_suff P τ hcond
    exact ⟨T, t, hT, (xi_iff ht Xi).2 hτ2⟩

end FinInv
