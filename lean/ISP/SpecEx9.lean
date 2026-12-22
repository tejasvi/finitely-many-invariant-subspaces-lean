import ISP.Spec18

/-!
# Lean statements: the doubling examples of Section 9 and the last statements of Example 9.6 (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 3 (§9, `main.tex`).

* The example after the definition of doubling-generated assignments (version 3, l.1595–1598): `(∞, 1, ∞)` on `N₅`
  is obtained by doubling an atom of `2²` (`stmt_ex9_N5`); the assignment of Proposition 8.5 on `L₇` is obtained by
  doubling the down-set `{0, y₁, y₂}` of `2²` (`stmt_ex9_L7`); and, for distributive `M = 𝒪(Q)`, the lattices
  `𝒪(1 ⊕ Q)` and `𝒪(Q ⊕ 1)` of Proposition 5.2, with the gap assignments of the operators there, are obtained by
  doubling the bottom or the top (`stmt_ex9_addtop`).
* **Example 9.6** (version 3, `ex:H2`, l.1709–1720), the statements after "admissible and not doubling-generated"
  (l.1714–1716): `H₂` is not congruence normal. `j = (1, 1)` is join-irreducible, `m = (13, 0)` is meet-irreducible,
  the covers `j_* ⋖ j` and `m ⋖ m^*` generate the same congruence, and `j ≤ m` (`stmt_ex9_H2_day`); and `H₂` is not
  obtained from the one-element lattice by doubling convex sets (`stmt_ex9_H2_not_doubling`). The last sentence of
  the example (l.1716–1719: `H₂` carries the smallest admissible assignment that is not doubling-generated, and it is
  the only lattice with `14` elements carrying an admissible assignment with a bad pair) is the computer search of
  l.1722–1727 and is not stated.

Encoding choices (in addition to `ISP/Spec18.lean`).
* `2²` is `Fin 2 → Bool` (as `2³` is `Fin 3 → Bool` in `ISP/Spec18.lean`), with the atom `fun i => decide (i = 0)`;
  the down-set `{0, y₁, y₂}` is `{x | x ≠ ⊤}`.
* `N₅` is the type `N5` with elements `bot, a, b, c, top` and the order `0 < a < b < 1`, `0 < c < 1`, `c` incomparable
  to `a` and `b` (l.127–128), given by the table `N5.le'`; `L₇` is the type `L7` with elements `bot, u, y1, y2, a, b,
  top` and the order `0 < u, y₁, y₂`, `u < a, b`, `y₁ < a`, `y₂ < b`, `a, b < 1` (l.1479–1481: `a = u ∨ y₁`,
  `b = u ∨ y₂`, `y₁ ∨ y₂ = 1`, `a ∧ b = u`, `y₁ ∧ y₂ = 0`), given by the table `L7.le'`. Joins and meets of comparable
  elements are the larger and the smaller one; the tables `N5.supInc`, `L7.supInc`, `L7.infInc` give them for
  incomparable elements. The lattice axioms are checked by `decide` on the tables.
* `(∞, 1, ∞)` on `N₅` (`n5Assign`) is `1` exactly on `a ⋖ b` (the gaps along `0 ⊂ 𝒜 ⊂ ℬ ⊂ ℓ²` and `0 ⊂ 𝒞 ⊂ ℓ²` of
  Theorem B, l.130–136). The assignment of Proposition 8.5 on `L₇` (`l7Assign`) is `1` exactly on `0 ⋖ u`, `y₁ ⋖ a`,
  `y₂ ⋖ b` (l.1479–1480). As in `ISP/Spec18.lean`, only values on covers matter.
* `𝒪(P)` is `LowerSet P`; `1 ⊕ Q` is `WithBot Q` and `Q ⊕ 1` is `WithTop Q`. The gap assignment of an operator
  realizing `P` with `dim 𝒦_p = 1` exactly when `κ p = true` is `labelAssign κ`: a cover `S ⋖ S ∪ {p}` gets `κ p`.
  The operators of Proposition 5.2 add the one-dimensional summand `ℂ` at the new least or greatest point
  (`botLabel κ`, `topLabel κ`). The doubled sets are `{⊥}` and `{⊤}` of `LowerSet Q`. Each doubling is stated for
  every lattice structure on `DoubCarrier` realizing Day's doubling (`IsTwistedLat (fun _ _ => False)`, as in
  `IsDoubGen`), together with the resulting statement on doubling-generated assignments.
* A lattice congruence (`IsLatCong`) is an equivalence relation compatible with `⊔` and `⊓`; "`j_* ⋖ j` and
  `m ⋖ m^*` generate the same congruence" is "every lattice congruence collapses `j_* ⋖ j` iff it collapses
  `m ⋖ m^*`". Join- and meet-irreducibility are Mathlib's `SupIrred` and `InfIrred`. The elements `j`, `j_*`, `m`,
  `m^*` are `doubTop 1`, `doubBot 1`, `doubBot 13`, `doubTop 13` (the atom `1` and the coatom `13` of `h2R`).
* "Obtained from the one-element lattice by doubling convex sets" (`IsDoubFromOne`, on bundled finite lattices
  `FinLat`) is the inductive predicate of finite lattices order-isomorphic to the one-element lattice or to a Day
  doubling `M[C]` (`IsTwistedLat (fun _ _ => False)`) of a convex `C` in such a lattice `M`. This is the
  characterization of congruence-normal lattices in Day's theorem [Day94], which the paper cites; the statement is
  for every lattice structure on `DoubCarrier (Fin 3 → Bool) h2C` realizing `H₂ = 2³[h2C; h2R]`.
-/

namespace ISP

section Ex9Defs

/-! ### The pentagon `N₅` -/

/-- The five elements of the pentagon `N₅ = {0 < a < b < 1, 0 < c < 1}`. -/
inductive N5 : Type
  | bot | a | b | c | top
  deriving DecidableEq

namespace N5

instance : Fintype N5 := Fintype.ofList [bot, a, b, c, top] (fun x => by cases x <;> decide)

/-- The order of `N₅`: `0 < a < b < 1`, `0 < c < 1`. -/
def le' : N5 → N5 → Bool
  | bot, _ => true
  | _, top => true
  | a, a => true
  | a, b => true
  | b, b => true
  | c, c => true
  | _, _ => false

/-- Joins of incomparable elements of `N₅`. -/
def supInc : N5 → N5 → N5
  | _, _ => top

/-- Meets of incomparable elements of `N₅`. -/
def infInc : N5 → N5 → N5
  | _, _ => bot

/-- The join of `N₅`. -/
def sup' (x y : N5) : N5 := if le' x y then y else if le' y x then x else supInc x y

/-- The meet of `N₅`. -/
def inf' (x y : N5) : N5 := if le' x y then x else if le' y x then y else infInc x y

theorem le'_refl : ∀ x, le' x x = true := by decide
theorem le'_trans : ∀ x y z, le' x y = true → le' y z = true → le' x z = true := by decide
theorem le'_antisymm : ∀ x y, le' x y = true → le' y x = true → x = y := by decide
theorem le'_sup_left : ∀ x y, le' x (sup' x y) = true := by decide
theorem le'_sup_right : ∀ x y, le' y (sup' x y) = true := by decide
theorem sup'_le : ∀ x y z, le' x z = true → le' y z = true → le' (sup' x y) z = true := by decide
theorem inf'_le_left : ∀ x y, le' (inf' x y) x = true := by decide
theorem inf'_le_right : ∀ x y, le' (inf' x y) y = true := by decide
theorem le'_inf : ∀ x y z, le' x y = true → le' x z = true → le' x (inf' y z) = true := by decide
theorem le'_bot : ∀ x, le' bot x = true := by decide
theorem le'_top : ∀ x, le' x top = true := by decide

instance : Lattice N5 where
  le x y := le' x y = true
  le_refl := le'_refl
  le_trans := le'_trans
  le_antisymm := le'_antisymm
  sup := sup'
  le_sup_left := le'_sup_left
  le_sup_right := le'_sup_right
  sup_le := sup'_le
  inf := inf'
  inf_le_left := inf'_le_left
  inf_le_right := inf'_le_right
  le_inf := le'_inf

instance : BoundedOrder N5 where
  bot := bot
  bot_le := le'_bot
  top := top
  le_top := le'_top

end N5

/-- The assignment `(∞, 1, ∞)` on `N₅`: `1` exactly on the cover `a ⋖ b`. -/
def n5Assign (x y : N5) : Bool := decide (x = N5.a ∧ y = N5.b)

/-- The atom `{1}` of `2² = Fin 2 → Bool`, as a one-element subset. -/
def n5C : Set (Fin 2 → Bool) := {x | x = fun i => decide (i = 0)}

/-! ### The lattice `L₇` -/

/-- The seven elements of `L₇ = {0; u, y₁, y₂; a, b; 1}`. -/
inductive L7 : Type
  | bot | u | y1 | y2 | a | b | top
  deriving DecidableEq

namespace L7

instance : Fintype L7 := Fintype.ofList [bot, u, y1, y2, a, b, top] (fun x => by cases x <;> decide)

/-- The order of `L₇`: `0 < u, y₁, y₂`, `u < a, b`, `y₁ < a`, `y₂ < b`, `a, b < 1`. -/
def le' : L7 → L7 → Bool
  | bot, _ => true
  | _, top => true
  | u, u => true
  | u, a => true
  | u, b => true
  | y1, y1 => true
  | y1, a => true
  | y2, y2 => true
  | y2, b => true
  | a, a => true
  | b, b => true
  | _, _ => false

/-- Joins of incomparable elements of `L₇`: `u ∨ y₁ = a`, `u ∨ y₂ = b`, and `1` otherwise. -/
def supInc : L7 → L7 → L7
  | u, y1 => a
  | y1, u => a
  | u, y2 => b
  | y2, u => b
  | _, _ => top

/-- Meets of incomparable elements of `L₇`: `a ∧ b = u`, and `0` otherwise. -/
def infInc : L7 → L7 → L7
  | a, b => u
  | b, a => u
  | _, _ => bot

/-- The join of `L₇`. -/
def sup' (x y : L7) : L7 := if le' x y then y else if le' y x then x else supInc x y

/-- The meet of `L₇`. -/
def inf' (x y : L7) : L7 := if le' x y then x else if le' y x then y else infInc x y

theorem le'_refl : ∀ x, le' x x = true := by decide
theorem le'_trans : ∀ x y z, le' x y = true → le' y z = true → le' x z = true := by decide
theorem le'_antisymm : ∀ x y, le' x y = true → le' y x = true → x = y := by decide
theorem le'_sup_left : ∀ x y, le' x (sup' x y) = true := by decide
theorem le'_sup_right : ∀ x y, le' y (sup' x y) = true := by decide
theorem sup'_le : ∀ x y z, le' x z = true → le' y z = true → le' (sup' x y) z = true := by decide
theorem inf'_le_left : ∀ x y, le' (inf' x y) x = true := by decide
theorem inf'_le_right : ∀ x y, le' (inf' x y) y = true := by decide
theorem le'_inf : ∀ x y z, le' x y = true → le' x z = true → le' x (inf' y z) = true := by decide
theorem le'_bot : ∀ x, le' bot x = true := by decide
theorem le'_top : ∀ x, le' x top = true := by decide

instance : Lattice L7 where
  le x y := le' x y = true
  le_refl := le'_refl
  le_trans := le'_trans
  le_antisymm := le'_antisymm
  sup := sup'
  le_sup_left := le'_sup_left
  le_sup_right := le'_sup_right
  sup_le := sup'_le
  inf := inf'
  inf_le_left := inf'_le_left
  inf_le_right := inf'_le_right
  le_inf := le'_inf

instance : BoundedOrder L7 where
  bot := bot
  bot_le := le'_bot
  top := top
  le_top := le'_top

end L7

/-- The assignment of Proposition 8.5 on `L₇`: `1` exactly on `0 ⋖ u`, `y₁ ⋖ a`, `y₂ ⋖ b`. -/
def l7Assign (x y : L7) : Bool :=
  decide ((x = L7.bot ∧ y = L7.u) ∨ (x = L7.y1 ∧ y = L7.a) ∨ (x = L7.y2 ∧ y = L7.b))

/-- The down-set `{0, y₁, y₂}` of `2² = Fin 2 → Bool`. -/
def l7C : Set (Fin 2 → Bool) := {x | x ≠ ⊤}

/-! ### `𝒪(1 ⊕ Q)` and `𝒪(Q ⊕ 1)` -/

/-- `𝒪(P)` is finite for finite `P`. -/
noncomputable instance instFintypeLowerSetEx9 {P : Type*} [PartialOrder P] [Finite P] :
    Fintype (LowerSet P) :=
  haveI : Finite (LowerSet P) := Finite.of_injective _ SetLike.coe_injective
  Fintype.ofFinite _

/-- The gap assignment on `𝒪(P)` of an operator realizing `P` with `dim 𝒦_p = 1` exactly when `κ p = true`: a cover
`S ⋖ T = S ∪ {p}` gets `κ p` (`true` for `1`). -/
noncomputable def labelAssign {P : Type*} [PartialOrder P] (κ : P → Bool) (S T : LowerSet P) : Bool := by
  classical exact decide (∃ p ∈ T, p ∉ S ∧ κ p = true)

/-- The labels on `1 ⊕ Q`: the new least point carries the one-dimensional summand `ℂ` of Proposition 5.2(a). -/
def botLabel {Q : Type*} (κ : Q → Bool) : WithBot Q → Bool
  | none => true
  | some q => κ q

/-- The labels on `Q ⊕ 1`: the new greatest point carries the one-dimensional summand `ℂ` of Proposition 5.2(b). -/
def topLabel {Q : Type*} (κ : Q → Bool) : WithTop Q → Bool
  | none => true
  | some q => κ q

/-! ### `H₂`: congruences and doubling from the one-element lattice -/

/-- The atom `1` of `2³` (as in `h2R`). -/
def h2Atom : Fin 3 → Bool := fun i => decide (i = 0)

/-- The coatom `13` of `2³` (as in `h2R`). -/
def h2Coatom : Fin 3 → Bool := fun i => decide (i ≠ 2)

/-- A lattice congruence: an equivalence relation compatible with `⊔` and `⊓`. -/
def IsLatCong {L : Type*} [Lattice L] (θ : L → L → Prop) : Prop :=
  Equivalence θ ∧ ∀ x y z : L, θ x y → θ (x ⊔ z) (y ⊔ z) ∧ θ (x ⊓ z) (y ⊓ z)

/-- A finite lattice `L : Type` (bundled). -/
structure FinLat where
  L : Type
  [instLat : Lattice L]
  [instBO : BoundedOrder L]
  [instFin : Fintype L]

attribute [instance] FinLat.instLat FinLat.instBO FinLat.instFin

/-- Order isomorphism of bundled finite lattices. -/
def FinLatIso (A B : FinLat) : Prop := Nonempty (A.L ≃o B.L)

/-- Finite lattices obtained, up to isomorphism, from the one-element lattice by finitely many Day doublings
`M ↦ M[C]` of convex subsets `C` (Day's characterization of congruence-normal lattices). -/
inductive IsDoubFromOne : FinLat → Prop
  | base (A : FinLat) : Fintype.card A.L = 1 → IsDoubFromOne A
  | step (M A : FinLat) (C : Set M.L) (instL : Lattice (DoubCarrier M.L C))
      (instB : BoundedOrder (DoubCarrier M.L C)) (instF : Fintype (DoubCarrier M.L C)) :
      IsDoubFromOne M → IsConvex C → IsTwistedLat (fun _ _ => False) instL instB →
      FinLatIso (@FinLat.mk (DoubCarrier M.L C) instL instB instF) A → IsDoubFromOne A

end Ex9Defs

/-! ### Statements -/

/-- **The example after the definition of doubling-generated assignments**, `N₅` (version 3, l.1595–1596):
`(∞, 1, ∞)` on `N₅` is doubling-generated, obtained by doubling an atom of `2²` (with the assignment `∞`). -/
def stmt_ex9_N5 : Prop :=
  IsDoubGen ⟨N5, n5Assign⟩ ∧
  ∀ (instL : Lattice (DoubCarrier (Fin 2 → Bool) n5C)) (instB : BoundedOrder (DoubCarrier (Fin 2 → Bool) n5C))
    (instF : Fintype (DoubCarrier (Fin 2 → Bool) n5C)),
    IsTwistedLat (fun _ _ => False) instL instB →
    AdmLatIso (@AdmLat.mk (DoubCarrier (Fin 2 → Bool) n5C) instL instB instF (doubAssign fun _ _ => false))
      ⟨N5, n5Assign⟩

/-- **The example after the definition of doubling-generated assignments**, `L₇` (version 3, l.1596–1597): the
assignment of Proposition 8.5 on `L₇` is doubling-generated, obtained by doubling the down-set `{0, y₁, y₂}` of `2²`
(with the assignment `∞`). -/
def stmt_ex9_L7 : Prop :=
  IsDoubGen ⟨L7, l7Assign⟩ ∧
  ∀ (instL : Lattice (DoubCarrier (Fin 2 → Bool) l7C)) (instB : BoundedOrder (DoubCarrier (Fin 2 → Bool) l7C))
    (instF : Fintype (DoubCarrier (Fin 2 → Bool) l7C)),
    IsTwistedLat (fun _ _ => False) instL instB →
    AdmLatIso (@AdmLat.mk (DoubCarrier (Fin 2 → Bool) l7C) instL instB instF (doubAssign fun _ _ => false))
      ⟨L7, l7Assign⟩

/-- **The example after the definition of doubling-generated assignments**, Proposition 5.2 (version 3,
l.1597–1598): for a finite poset `Q` with labels `κ`, `𝒪(1 ⊕ Q)` and `𝒪(Q ⊕ 1)` with the gap assignments of the
operators of Proposition 5.2 are the doublings of the bottom and of the top of `𝒪(Q)`; in particular they are
doubling-generated if the assignment on `𝒪(Q)` is. -/
def stmt_ex9_addtop : Prop :=
  ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (κ : Q → Bool),
    (∀ (instL : Lattice (DoubCarrier (LowerSet Q) {⊥}))
      (instB : BoundedOrder (DoubCarrier (LowerSet Q) {⊥})) (instF : Fintype (DoubCarrier (LowerSet Q) {⊥})),
      IsTwistedLat (fun _ _ => False) instL instB →
      AdmLatIso (@AdmLat.mk (DoubCarrier (LowerSet Q) {⊥}) instL instB instF (doubAssign (labelAssign κ)))
        ⟨LowerSet (WithBot Q), labelAssign (botLabel κ)⟩) ∧
    (∀ (instL : Lattice (DoubCarrier (LowerSet Q) {⊤}))
      (instB : BoundedOrder (DoubCarrier (LowerSet Q) {⊤})) (instF : Fintype (DoubCarrier (LowerSet Q) {⊤})),
      IsTwistedLat (fun _ _ => False) instL instB →
      AdmLatIso (@AdmLat.mk (DoubCarrier (LowerSet Q) {⊤}) instL instB instF (doubAssign (labelAssign κ)))
        ⟨LowerSet (WithTop Q), labelAssign (topLabel κ)⟩) ∧
    (IsDoubGen ⟨LowerSet Q, labelAssign κ⟩ →
      IsDoubGen ⟨LowerSet (WithBot Q), labelAssign (botLabel κ)⟩ ∧
        IsDoubGen ⟨LowerSet (WithTop Q), labelAssign (topLabel κ)⟩)

/-- **Example 9.6**, `H₂` is not congruence normal (version 3, l.1714–1716): in `H₂ = 2³[h2C; h2R]`,
`j = (1, 1)` is join-irreducible with lower cover `j_* = (1, 0)`, `m = (13, 0)` is meet-irreducible with upper cover
`m^* = (13, 1)`, `j ≤ m`, and every lattice congruence collapses `j_* ⋖ j` iff it collapses `m ⋖ m^*`. -/
def stmt_ex9_H2_day : Prop :=
  ∀ (instL : Lattice (DoubCarrier (Fin 3 → Bool) h2C)) (instB : BoundedOrder (DoubCarrier (Fin 3 → Bool) h2C)),
    IsTwistedLat h2R instL instB →
    ∀ (h1 : h2Atom ∈ h2C) (h13 : h2Coatom ∈ h2C),
      SupIrred (doubTop h2Atom h1) ∧ InfIrred (doubBot h2Coatom h13) ∧
      doubBot h2Atom h1 ⋖ doubTop h2Atom h1 ∧ doubBot h2Coatom h13 ⋖ doubTop h2Coatom h13 ∧
      doubTop h2Atom h1 ≤ doubBot h2Coatom h13 ∧
      ∀ θ : DoubCarrier (Fin 3 → Bool) h2C → DoubCarrier (Fin 3 → Bool) h2C → Prop, IsLatCong θ →
        (θ (doubBot h2Atom h1) (doubTop h2Atom h1) ↔ θ (doubBot h2Coatom h13) (doubTop h2Coatom h13))

/-- **Example 9.6**, `H₂` is not obtained by doubling (version 3, l.1716): `H₂` is not obtained from the
one-element lattice by doubling convex sets. -/
def stmt_ex9_H2_not_doubling : Prop :=
  ∀ (instL : Lattice (DoubCarrier (Fin 3 → Bool) h2C)) (instB : BoundedOrder (DoubCarrier (Fin 3 → Bool) h2C))
    (instF : Fintype (DoubCarrier (Fin 3 → Bool) h2C)),
    IsTwistedLat h2R instL instB →
    ¬ IsDoubFromOne (@FinLat.mk (DoubCarrier (Fin 3 → Bool) h2C) instL instB instF)

end ISP
