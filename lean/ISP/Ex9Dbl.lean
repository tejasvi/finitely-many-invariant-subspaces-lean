import ISP.SpecEx9
import ISP.DoubF3

/-!
# `N₅` and `L₇` as doublings of `2²`

* `n5Iso`: Day's doubling of the atom `{1}` of `2² = Fin 2 → Bool` is order-isomorphic to `N₅`, with the new cover
  `(1, 0) ⋖ (1, 1)` going to `a ⋖ b`.
* `l7Iso`: Day's doubling of the down-set `{0, y₁, y₂}` of `2²` is order-isomorphic to `L₇`, with the new covers going
  to `0 ⋖ u`, `y₁ ⋖ a`, `y₂ ⋖ b`.
* `ex9_N5`, `ex9_L7`: the statements of `ISP/SpecEx9.lean` (both are one doubling step from the assignment `∞` on
  `2²`; `(D1)`–`(D3)` hold vacuously since `2²` has no `1`-covers).

The order relations and the assignments on the five- and seven-element carriers are checked by `decide`.
-/

namespace ISP
namespace Ex9

open DoubCore

instance instDecLEFin2Bool : DecidableRel (α := Fin 2 → Bool) (· ≤ ·) := fun x y =>
  decidable_of_iff (∀ i, x i ≤ y i) Pi.le_def.symm

instance instDecLEN5 : DecidableRel (α := N5) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (N5.le' x y = true))

instance instDecLEL7 : DecidableRel (α := L7) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (L7.le' x y = true))

instance instDecMemN5C (x : Fin 2 → Bool) : Decidable (x ∈ n5C) :=
  inferInstanceAs (Decidable (x = fun i => decide (i = 0)))

instance instDecMemL7C (x : Fin 2 → Bool) : Decidable (x ∈ l7C) :=
  inferInstanceAs (Decidable (x ≠ ⊤))

instance instFintypeD5 : Fintype (DoubCarrier (Fin 2 → Bool) n5C) :=
  inferInstanceAs (Fintype {p : (Fin 2 → Bool) × Bool // p.1 ∈ n5C ∨ p.2 = false})

instance instFintypeD7 : Fintype (DoubCarrier (Fin 2 → Bool) l7C) :=
  inferInstanceAs (Fintype {p : (Fin 2 → Bool) × Bool // p.1 ∈ l7C ∨ p.2 = false})

instance instDecEqD5 : DecidableEq (DoubCarrier (Fin 2 → Bool) n5C) :=
  inferInstanceAs (DecidableEq {p : (Fin 2 → Bool) × Bool // p.1 ∈ n5C ∨ p.2 = false})

instance instDecEqD7 : DecidableEq (DoubCarrier (Fin 2 → Bool) l7C) :=
  inferInstanceAs (DecidableEq {p : (Fin 2 → Bool) × Bool // p.1 ∈ l7C ∨ p.2 = false})

lemma doubAssign_false {M : Type*} [DecidableEq M] {C : Set M} (u v : DoubCarrier M C) :
    doubAssign (fun _ _ => false) u v = decide (u.val.1 = v.val.1) := by
  unfold doubAssign
  split_ifs with h <;> simp [h]

/-- The atoms `{1}`, `{2}` of `2²`. -/
def at0 : Fin 2 → Bool := fun i => decide (i = 0)
def at1 : Fin 2 → Bool := fun i => decide (i = 1)

/-! ### `N₅` -/

/-- `N₅ → 2²[{1}]`. -/
def n5g : N5 → DoubCarrier (Fin 2 → Bool) n5C
  | .bot => ⟨(⊥, false), Or.inr rfl⟩
  | .a => ⟨(at0, false), Or.inr rfl⟩
  | .b => ⟨(at0, true), Or.inl rfl⟩
  | .c => ⟨(at1, false), Or.inr rfl⟩
  | .top => ⟨(⊤, false), Or.inr rfl⟩

/-- `2²[{1}] → N₅`. -/
def n5f (u : DoubCarrier (Fin 2 → Bool) n5C) : N5 :=
  if u.val.1 = ⊥ then .bot else if u.val.1 = at0 then (if u.val.2 then .b else .a)
  else if u.val.1 = ⊤ then .top else .c

lemma n5_left : ∀ u, n5g (n5f u) = u := by decide
lemma n5_right : ∀ x, n5f (n5g x) = x := by decide

lemma n5_le : ∀ u v : DoubCarrier (Fin 2 → Bool) n5C,
    n5f u ≤ n5f v ↔ (u.val.1 ≤ v.val.1 ∧ (u.val.2 = true → v.val.1 ∈ n5C → v.val.2 = false → False)) := by
  decide

lemma n5_assign : ∀ u v : DoubCarrier (Fin 2 → Bool) n5C,
    (u.val.1 ≤ v.val.1 ∧ (u.val.2 = true → v.val.1 ∈ n5C → v.val.2 = false → False)) →
    ¬ (v.val.1 ≤ u.val.1 ∧ (v.val.2 = true → u.val.1 ∈ n5C → u.val.2 = false → False)) →
    decide (u.val.1 = v.val.1) = n5Assign (n5f u) (n5f v) := by
  decide

/-- Day's doubling of an atom of `2²` is `N₅` with `(∞, 1, ∞)`. -/
theorem n5_admLatIso (instL : Lattice (DoubCarrier (Fin 2 → Bool) n5C))
    (instB : BoundedOrder (DoubCarrier (Fin 2 → Bool) n5C)) (instF : Fintype (DoubCarrier (Fin 2 → Bool) n5C))
    (hT : IsTwistedLat (fun _ _ => False) instL instB) :
    AdmLatIso (@AdmLat.mk (DoubCarrier (Fin 2 → Bool) n5C) instL instB instF (doubAssign fun _ _ => false))
      ⟨N5, n5Assign⟩ := by
  let e : DoubCarrier (Fin 2 → Bool) n5C ≃o N5 :=
    { toFun := n5f
      invFun := n5g
      left_inv := n5_left
      right_inv := n5_right
      map_rel_iff' := fun {u v} => (n5_le u v).trans (le_iff_twistLE hT u v).symm }
  refine ⟨e, fun u v huv => ?_⟩
  have h1 := (le_iff_twistLE hT u v).mp huv.le
  have h2 : ¬ twistLE (fun _ _ => False) v u := fun h =>
    lt_irrefl _ (lt_of_lt_of_le huv.lt ((le_iff_twistLE hT v u).mpr h))
  exact (doubAssign_false u v).trans (n5_assign u v h1 h2)

/-! ### `L₇` -/

lemma bot_mem_l7C : (⊥ : Fin 2 → Bool) ∈ l7C := by decide
lemma at0_mem_l7C : at0 ∈ l7C := by decide
lemma at1_mem_l7C : at1 ∈ l7C := by decide

/-- `L₇ → 2²[{0, y₁, y₂}]`. -/
def l7g : L7 → DoubCarrier (Fin 2 → Bool) l7C
  | .bot => ⟨(⊥, false), Or.inr rfl⟩
  | .u => ⟨(⊥, true), Or.inl bot_mem_l7C⟩
  | .y1 => ⟨(at0, false), Or.inr rfl⟩
  | .y2 => ⟨(at1, false), Or.inr rfl⟩
  | .a => ⟨(at0, true), Or.inl at0_mem_l7C⟩
  | .b => ⟨(at1, true), Or.inl at1_mem_l7C⟩
  | .top => ⟨(⊤, false), Or.inr rfl⟩

/-- `2²[{0, y₁, y₂}] → L₇`. -/
def l7f (u : DoubCarrier (Fin 2 → Bool) l7C) : L7 :=
  if u.val.1 = ⊤ then .top
  else if u.val.1 = ⊥ then (if u.val.2 then .u else .bot)
  else if u.val.1 = at0 then (if u.val.2 then .a else .y1)
  else (if u.val.2 then .b else .y2)

lemma l7_left : ∀ u, l7g (l7f u) = u := by decide
lemma l7_right : ∀ x, l7f (l7g x) = x := by decide

lemma l7_le : ∀ u v : DoubCarrier (Fin 2 → Bool) l7C,
    l7f u ≤ l7f v ↔ (u.val.1 ≤ v.val.1 ∧ (u.val.2 = true → v.val.1 ∈ l7C → v.val.2 = false → False)) := by
  decide

lemma l7_assign : ∀ u v : DoubCarrier (Fin 2 → Bool) l7C,
    (u.val.1 ≤ v.val.1 ∧ (u.val.2 = true → v.val.1 ∈ l7C → v.val.2 = false → False)) →
    ¬ (v.val.1 ≤ u.val.1 ∧ (v.val.2 = true → u.val.1 ∈ l7C → u.val.2 = false → False)) →
    decide (u.val.1 = v.val.1) = l7Assign (l7f u) (l7f v) := by
  decide

/-- Day's doubling of the down-set `{0, y₁, y₂}` of `2²` is `L₇` with the assignment of Proposition 8.5. -/
theorem l7_admLatIso (instL : Lattice (DoubCarrier (Fin 2 → Bool) l7C))
    (instB : BoundedOrder (DoubCarrier (Fin 2 → Bool) l7C)) (instF : Fintype (DoubCarrier (Fin 2 → Bool) l7C))
    (hT : IsTwistedLat (fun _ _ => False) instL instB) :
    AdmLatIso (@AdmLat.mk (DoubCarrier (Fin 2 → Bool) l7C) instL instB instF (doubAssign fun _ _ => false))
      ⟨L7, l7Assign⟩ := by
  let e : DoubCarrier (Fin 2 → Bool) l7C ≃o L7 :=
    { toFun := l7f
      invFun := l7g
      left_inv := l7_left
      right_inv := l7_right
      map_rel_iff' := fun {u v} => (l7_le u v).trans (le_iff_twistLE hT u v).symm }
  refine ⟨e, fun u v huv => ?_⟩
  have h1 := (le_iff_twistLE hT u v).mp huv.le
  have h2 : ¬ twistLE (fun _ _ => False) v u := fun h =>
    lt_irrefl _ (lt_of_lt_of_le huv.lt ((le_iff_twistLE hT v u).mpr h))
  exact (doubAssign_false u v).trans (l7_assign u v h1 h2)

/-! ### One doubling step from `∞` on `2²` -/

lemma base_2sq : IsDoubGen ⟨Fin 2 → Bool, fun _ _ => false⟩ :=
  IsDoubGen.base _ (by simp) (fun _ _ _ => rfl)

lemma doubCond_false (C : Set (Fin 2 → Bool)) : DoubCond (fun _ _ => false) C :=
  fun _ _ h => absurd h.2 Bool.false_ne_true

lemma n5C_convex : IsConvex n5C := fun a b c ha hc hab hbc => by
  have ha' : a = at0 := ha
  have hc' : c = at0 := hc
  show b = _
  subst ha' hc'
  exact le_antisymm hbc hab

lemma l7C_convex : IsConvex l7C := fun _ _ _ _ hc _ hbc hb => hc (top_le_iff.mp (hb ▸ hbc))

end Ex9

open Ex9 DoubCore

/-- **`N₅`**: `(∞, 1, ∞)` on `N₅` is doubling-generated, obtained by doubling an atom of `2²`. -/
theorem ex9_N5 : stmt_ex9_N5 := by
  refine ⟨?_, fun instL instB instF hT => n5_admLatIso instL instB instF hT⟩
  have hR := twistCond_of_isConvex n5C_convex
  exact IsDoubGen.step _ _ n5C (twistedLattice hR) (twistedBoundedOrder hR) instFintypeD5 base_2sq
    n5C_convex (doubCond_false _) (isTwistedLat_twisted hR)
    (n5_admLatIso _ _ _ (isTwistedLat_twisted hR))

/-- **`L₇`**: the assignment of Proposition 8.5 on `L₇` is doubling-generated, obtained by doubling the down-set
`{0, y₁, y₂}` of `2²`. -/
theorem ex9_L7 : stmt_ex9_L7 := by
  refine ⟨?_, fun instL instB instF hT => l7_admLatIso instL instB instF hT⟩
  have hR := twistCond_of_isConvex l7C_convex
  exact IsDoubGen.step _ _ l7C (twistedLattice hR) (twistedBoundedOrder hR) instFintypeD7 base_2sq
    l7C_convex (doubCond_false _) (isTwistedLat_twisted hR)
    (l7_admLatIso _ _ _ (isTwistedLat_twisted hR))

end ISP
