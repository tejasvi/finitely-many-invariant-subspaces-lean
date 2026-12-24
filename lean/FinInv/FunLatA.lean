import FinInv.SpecFunSev

/-!
# `L(F)` is a lattice

`funLat_lattice : stmt_funLat_lattice` (`FinInv/SpecFunSev.lean`): for every functor `F : M → Mod` on a lattice `M`,
`L(F)` is a lattice with the joins `funSup` and the meets `funInf`. All conditions follow from the functor laws.
-/

namespace FinInv

open ISP

universe v w

variable {M : Type w} [Lattice M] (F : ModFunctor.{v} M)

theorem funLatLE_refl (p : FunLat F) : funLatLE F p p := ⟨le_rfl, by
  rintro _ ⟨v, hv, rfl⟩
  rw [F.map_id]
  exact hv⟩

theorem funLatLE_trans {p q r : FunLat F} (h1 : funLatLE F p q) (h2 : funLatLE F q r) : funLatLE F p r := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨a.trans b, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [← F.map_comp a b]
  exact hb ⟨_, ha ⟨v, hv, rfl⟩, rfl⟩

theorem funLatLE_antisymm {p q : FunLat F} (h1 : funLatLE F p q) (h2 : funLatLE F q p) : p = q := by
  obtain ⟨m, U⟩ := p
  obtain ⟨m', U'⟩ := q
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain rfl : m = m' := le_antisymm a b
  refine congrArg (Sigma.mk m) (Subtype.ext (le_antisymm (fun v hv => ?_) fun v hv => ?_))
  · have h := ha ⟨v, hv, rfl⟩
    rwa [F.map_id] at h
  · have h := hb ⟨v, hv, rfl⟩
    rwa [F.map_id] at h

/-- `L(F)` with its order. -/
abbrev funLatPartialOrder : PartialOrder (FunLat F) where
  le := funLatLE F
  le_refl := funLatLE_refl F
  le_trans := fun _ _ _ => funLatLE_trans F
  le_antisymm := fun _ _ => funLatLE_antisymm F

/-- The lattice `L(F)`. -/
abbrev funLatLattice : Lattice (FunLat F) :=
  { funLatPartialOrder F with
    sup := funSup F
    inf := funInf F
    le_sup_left := fun _ _ => ⟨le_sup_left, le_sup_left⟩
    le_sup_right := fun _ _ => ⟨le_sup_right, le_sup_right⟩
    sup_le := fun p q r ⟨a, ha⟩ ⟨b, hb⟩ => ⟨sup_le a b, by
      change (p.2.val.map (F.map le_sup_left) ⊔ q.2.val.map (F.map le_sup_right)).map (F.map (sup_le a b)) ≤ r.2.val
      rw [Submodule.map_sup]
      refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have h := ha ⟨x, hx, rfl⟩
        rwa [← F.map_comp le_sup_left (sup_le a b)] at h
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have h := hb ⟨x, hx, rfl⟩
        rwa [← F.map_comp le_sup_right (sup_le a b)] at h⟩
    inf_le_left := fun _ _ => ⟨inf_le_left, by
      rintro _ ⟨v, hv, rfl⟩
      exact hv.1⟩
    inf_le_right := fun _ _ => ⟨inf_le_right, by
      rintro _ ⟨v, hv, rfl⟩
      exact hv.2⟩
    le_inf := fun p q r ⟨a, ha⟩ ⟨b, hb⟩ => ⟨le_inf a b, by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, ?_⟩
      · change F.map _ (F.map _ v) ∈ q.2.val
        rw [F.map_comp]
        exact ha ⟨v, hv, rfl⟩
      · change F.map _ (F.map _ v) ∈ r.2.val
        rw [F.map_comp]
        exact hb ⟨v, hv, rfl⟩⟩ }

/-- `L(F)` is a lattice for every functor `F : M → Mod`, with the given joins and meets. -/
theorem funLat_lattice : stmt_funLat_lattice.{v, w} := fun _ _ F =>
  ⟨funLatLattice F, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end FinInv
