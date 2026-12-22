import ISP.GapAdm

/-!
# The quotient of a lattice by a lattice congruence

For a lattice congruence `θ` (`IsLatCong`) on a bounded lattice `L`, `QLat hθ = L / θ` is a bounded lattice with the
operations of representatives, `qmk : L → L / θ` is a lattice homomorphism, and `qmk x ≤ qmk y ↔ θ (x ⊔ y) y`.
(This is the construction of `DoubThm.quotLattice` for an arbitrary lattice congruence.)
-/

namespace ISP
namespace Gap

variable {L : Type*} [Lattice L] {θ : L → L → Prop}

lemma latCong_sup (hθ : IsLatCong θ) {x x' y y' : L} (hx : θ x x') (hy : θ y y') : θ (x ⊔ y) (x' ⊔ y') := by
  have h1 := (hθ.2 x x' y hx).1
  have h2 := (hθ.2 y y' x' hy).1
  rw [sup_comm y x', sup_comm y' x'] at h2
  exact hθ.1.trans h1 h2

lemma latCong_inf (hθ : IsLatCong θ) {x x' y y' : L} (hx : θ x x') (hy : θ y y') : θ (x ⊓ y) (x' ⊓ y') := by
  have h1 := (hθ.2 x x' y hx).2
  have h2 := (hθ.2 y y' x' hy).2
  rw [inf_comm y x', inf_comm y' x'] at h2
  exact hθ.1.trans h1 h2

/-- The setoid of a lattice congruence. -/
def latSetoid (hθ : IsLatCong θ) : Setoid L := ⟨θ, hθ.1⟩

/-- `L / θ`. -/
def QLat (hθ : IsLatCong θ) : Type _ := Quotient (latSetoid hθ)

/-- `L → L / θ`. -/
def qmk (hθ : IsLatCong θ) (x : L) : QLat hθ := Quotient.mk (latSetoid hθ) x

lemma qmk_eq_iff (hθ : IsLatCong θ) {x y : L} : qmk hθ x = qmk hθ y ↔ θ x y :=
  Quotient.eq (r := latSetoid hθ)

/-- The lattice `L / θ`. -/
@[instance_reducible]
def qLattice (hθ : IsLatCong θ) : Lattice (QLat hθ) :=
  let supOp : QLat hθ → QLat hθ → QLat hθ :=
    Quotient.lift₂ (fun a b => qmk hθ (a ⊔ b)) fun _ _ _ _ ha hb => Quotient.sound (latCong_sup hθ ha hb)
  let infOp : QLat hθ → QLat hθ → QLat hθ :=
    Quotient.lift₂ (fun a b => qmk hθ (a ⊓ b)) fun _ _ _ _ ha hb => Quotient.sound (latCong_inf hθ ha hb)
  have hsup_comm : ∀ a b, supOp a b = supOp b a := fun a b => by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact congrArg (qmk hθ) (sup_comm _ _)
  have hsup_assoc : ∀ a b c, supOp (supOp a b) c = supOp a (supOp b c) := fun a b c => by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact congrArg (qmk hθ) (sup_assoc _ _ _)
  have hinf_comm : ∀ a b, infOp a b = infOp b a := fun a b => by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact congrArg (qmk hθ) (inf_comm _ _)
  have hinf_assoc : ∀ a b c, infOp (infOp a b) c = infOp a (infOp b c) := fun a b c => by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact congrArg (qmk hθ) (inf_assoc _ _ _)
  have hsup_inf : ∀ a b, supOp a (infOp a b) = a := fun a b => by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact congrArg (qmk hθ) sup_inf_self
  have hinf_sup : ∀ a b, infOp a (supOp a b) = a := fun a b => by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact congrArg (qmk hθ) inf_sup_self
  { sup := supOp
    inf := infOp
    le := fun a b => supOp a b = b
    le_refl := fun a => by
      induction a using Quotient.ind
      exact congrArg (qmk hθ) (sup_idem _)
    le_trans := fun a b c hab hbc => by
      show supOp a c = c
      rw [← hbc, ← hsup_assoc, hab]
    le_antisymm := fun a b hab hba => by
      rw [← hba, ← hsup_comm, hab]
    le_sup_left := fun a b => by
      induction a using Quotient.ind; induction b using Quotient.ind
      exact congrArg (qmk hθ) (by rw [← sup_assoc, sup_idem])
    le_sup_right := fun a b => by
      induction a using Quotient.ind; induction b using Quotient.ind
      exact congrArg (qmk hθ) (by rw [sup_comm, sup_assoc, sup_idem])
    sup_le := fun a b c hac hbc => by
      show supOp (supOp a b) c = c
      rw [hsup_assoc, hbc, hac]
    inf_le_left := fun a b => by
      show supOp (infOp a b) a = a
      rw [hsup_comm, hsup_inf]
    inf_le_right := fun a b => by
      show supOp (infOp a b) b = b
      rw [hinf_comm, hsup_comm, hsup_inf]
    le_inf := fun a b c hab hac => by
      show supOp a (infOp b c) = infOp b c
      have h1 : infOp a b = a := by rw [← hab, hinf_sup]
      have h2 : infOp a c = a := by rw [← hac, hinf_sup]
      have h3 : infOp a (infOp b c) = a := by rw [← hinf_assoc, h1, h2]
      rw [← h3, hinf_comm a (infOp b c), hsup_comm, hsup_inf] }

lemma qmk_le_iff (hθ : IsLatCong θ) {x y : L} :
    @LE.le (QLat hθ) (qLattice hθ).toLE (qmk hθ x) (qmk hθ y) ↔ θ (x ⊔ y) y :=
  qmk_eq_iff hθ

lemma qmk_sup (hθ : IsLatCong θ) (a b : L) :
    @Max.max (QLat hθ) (qLattice hθ).toMax (qmk hθ a) (qmk hθ b) = qmk hθ (a ⊔ b) := rfl

lemma qmk_inf (hθ : IsLatCong θ) (a b : L) :
    @Min.min (QLat hθ) (qLattice hθ).toMin (qmk hθ a) (qmk hθ b) = qmk hθ (a ⊓ b) := rfl

variable [BoundedOrder L]

/-- The bounded order of `L / θ`. -/
@[instance_reducible]
def qBoundedOrder (hθ : IsLatCong θ) : @BoundedOrder (QLat hθ) (qLattice hθ).toLE :=
  letI : Lattice (QLat hθ) := qLattice hθ
  { top := qmk hθ ⊤
    bot := qmk hθ ⊥
    le_top := fun a => by
      induction a using Quotient.ind with
      | _ u =>
        show qmk hθ (u ⊔ ⊤) = qmk hθ ⊤
        rw [sup_top_eq]
    bot_le := fun a => by
      induction a using Quotient.ind with
      | _ u =>
        show qmk hθ (⊥ ⊔ u) = qmk hθ u
        rw [bot_sup_eq] }

/-- `L / θ` is finite. -/
@[instance_reducible]
noncomputable def qFintype [Fintype L] (hθ : IsLatCong θ) : Fintype (QLat hθ) := by
  classical exact Quotient.fintype (latSetoid hθ)

end Gap
end ISP
