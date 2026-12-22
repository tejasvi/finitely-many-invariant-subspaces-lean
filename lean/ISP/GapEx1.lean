import ISP.GapDoub
import ISP.Ex9Dbl

/-!
# The gap data of `cor:gapcases`

* `gapcases_simple : stmt_gapcases_simple`: data with `k ∈ {0, 1}` equal to `1` only on an antichain.
* `gapIso_of_maps`: an isomorphism `L ≃o L(M; k, κ)` from maps `f : L → M × ℕ` and `g : M → ℕ → L` that are inverse
  to each other, carry the order of `L` to `gapLE` and `δ` to `gapAssign`; for the finite examples the hypotheses are
  checked by `decide`.
* `gapcases_a`, `gapcases_b`, `gapcases_c`: the statements of `ISP/SpecGapEx.lean`.
-/

namespace ISP
namespace Gap

open Ex9

variable {D : GapDatum}

lemma gapAssign_eq [DecidableEq D.M] (u v : GapLat D) : gapAssign u v = decide (u.val.1 = v.val.1) := by
  unfold gapAssign
  exact decide_eq_decide.mpr Iff.rfl

theorem gapIso_of_maps (instL : Lattice (GapLat D)) (hL : IsGapLat D instL) {L : Type} [Lattice L]
    (δ : L → L → Bool) [DecidableEq D.M] (f : L → D.M × ℕ) (hf : ∀ x, (f x).2 ≤ D.k (f x).1)
    (g : D.M → ℕ → L) (hgf : ∀ x, g (f x).1 (f x).2 = x)
    (hfg : ∀ m (i : Fin (D.k m + 1)), f (g m i) = (m, (i : ℕ)))
    (hle : ∀ x y, ((f x).1 ≤ (f y).1 ∧ (f x).2 ≤ D.κ (f x).1 (f y).1 + (f y).2) ↔ x ≤ y)
    (hδ : ∀ x y, x ≤ y → ¬ y ≤ x → δ x y = decide ((f x).1 = (f y).1)) : IsGapIso L δ D instL := by
  let F : L → GapLat D := fun x => ⟨f x, hf x⟩
  let G : GapLat D → L := fun w => g w.val.1 w.val.2
  let e : @OrderIso L (GapLat D) _ instL.toLE :=
    { toFun := F
      invFun := G
      left_inv := fun x => hgf x
      right_inv := fun w => Subtype.ext (by
        show f (g w.val.1 w.val.2) = w.val
        exact hfg w.val.1 ⟨w.val.2, Nat.lt_succ_of_le w.prop⟩)
      map_rel_iff' := fun {x y} => (hL (F x) (F y)).trans (hle x y) }
  refine ⟨e, fun a b hab => ?_⟩
  rw [gapAssign_eq]
  exact hδ a b hab.le (fun h => lt_irrefl _ (lt_of_lt_of_le hab.lt h))

end Gap

open Gap

lemma simpleDatum_kappa {M : Type} [Lattice M] [BoundedOrder M] [Fintype M] [DecidableEq M] (k : M → ℕ)
    {m m' : M} (h : m ≠ m') : (simpleDatum M k).κ m m' = k m := by
  show (if m = m' then 0 else k m) = k m
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

lemma simpleDatum_kappa_self {M : Type} [Lattice M] [BoundedOrder M] [Fintype M] [DecidableEq M] (k : M → ℕ)
    (m : M) : (simpleDatum M k).κ m m = 0 := by
  show (if m = m then 0 else k m) = 0
  exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

/-- **`cor:gapcases`, the data.** -/
theorem gapcases_simple : stmt_gapcases_simple := by
  intro M _ _ _ _ k hcard hk hanti
  refine ⟨⟨hcard, simpleDatum_kappa_self k, fun m m' hlt => ?_, fun m m' m'' h1 h2 => ?_⟩, ?_⟩
  · show k m - k m' ≤ (simpleDatum M k).κ m m' ∧ (simpleDatum M k).κ m m' ≤ k m
    rw [simpleDatum_kappa k hlt.ne]
    omega
  · show (simpleDatum M k).κ m m'' = min (k m) ((simpleDatum M k).κ m m' + (simpleDatum M k).κ m' m'')
    rw [simpleDatum_kappa k (h1.trans h2).ne, simpleDatum_kappa k h1.ne, simpleDatum_kappa k h2.ne]
    omega
  · intro κ hD m m' hlt
    have h := hD.2.2.1 m m' hlt
    have hkm := hk m
    have hkm' := hk m'
    simp only at h
    by_cases h1 : k m = 1
    · have h2 : k m' ≠ 1 := fun h2 => hlt.ne (hanti m m' h1 h2 hlt.le)
      omega
    · omega

/-! ### Decidability instances for the examples -/

instance instDecLEM3x : DecidableRel (α := M3x) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (M3x.le' x y = true))

instance instDecLELat6 : DecidableRel (α := Lat6) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (Lat6.le' x y = true))

instance instDecLEM3 : DecidableRel (α := M3) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (M3.le' x y = true))

instance instDecEqGapPent : DecidableEq gapPent.M := inferInstanceAs (DecidableEq (Fin 2 → Bool))
instance instDecLEGapPent : DecidableRel (α := gapPent.M) (· ≤ ·) := Ex9.instDecLEFin2Bool
instance instDecEqGapTwo : DecidableEq gapTwoChains.M := inferInstanceAs (DecidableEq (Fin 2 → Bool))
instance instDecLEGapTwo : DecidableRel (α := gapTwoChains.M) (· ≤ ·) := Ex9.instDecLEFin2Bool
instance instDecEqGapN5c : DecidableEq gapN5c.M := inferInstanceAs (DecidableEq N5)
instance instDecLEGapN5c : DecidableRel (α := gapN5c.M) (· ≤ ·) := Ex9.instDecLEN5
instance instDecEqGapM3 : DecidableEq gapM3.M := inferInstanceAs (DecidableEq M3)
instance instDecLEGapM3 : DecidableRel (α := gapM3.M) (· ≤ ·) := instDecLEM3

namespace Gap

/-! ### (a) the pentagon -/

def pentF : N5 → (Fin 2 → Bool) × ℕ
  | .bot => (⊥, 0)
  | .a => (sqAtom0, 0)
  | .b => (sqAtom0, 1)
  | .c => (sqAtom1, 0)
  | .top => (⊤, 0)

def pentG (m : Fin 2 → Bool) (i : ℕ) : N5 :=
  if m = ⊥ then .bot else if m = sqAtom0 then (if i = 0 then .a else .b)
  else if m = ⊤ then .top else .c

/-! ### (b) two chains -/

def twoF : Lat6 → (Fin 2 → Bool) × ℕ
  | .bot => (⊥, 0)
  | .a0 => (sqAtom0, 0)
  | .a1 => (sqAtom0, 1)
  | .b0 => (sqAtom1, 0)
  | .b1 => (sqAtom1, 1)
  | .top => (⊤, 0)

def twoG (m : Fin 2 → Bool) (i : ℕ) : Lat6 :=
  if m = ⊥ then .bot else if m = sqAtom0 then (if i = 0 then .a0 else .a1)
  else if m = ⊤ then .top else (if i = 0 then .b0 else .b1)

def n5cF : Lat6 → N5 × ℕ
  | .bot => (N5.bot, 0)
  | .a0 => (N5.a, 0)
  | .a1 => (N5.b, 0)
  | .b0 => (N5.c, 0)
  | .b1 => (N5.c, 1)
  | .top => (N5.top, 0)

def n5cG (m : N5) (i : ℕ) : Lat6 :=
  match m with
  | .bot => .bot
  | .a => .a0
  | .b => .a1
  | .c => if i = 0 then .b0 else .b1
  | .top => .top

/-! ### (c) `M₃` -/

def m3F : M3x → M3 × ℕ
  | .bot => (M3.bot, 0)
  | .p0 => (M3.p, 0)
  | .p1 => (M3.p, 1)
  | .q => (M3.q, 0)
  | .r => (M3.r, 0)
  | .top => (M3.top, 0)

def m3G (m : M3) (i : ℕ) : M3x :=
  match m with
  | .bot => .bot
  | .p => if i = 0 then .p0 else .p1
  | .q => .q
  | .r => .r
  | .top => .top

lemma pent_fg : ∀ (m : Fin 2 → Bool) (i : Fin ((if m = sqAtom0 then 1 else 0) + 1)),
    pentF (pentG m i) = (m, (i : ℕ)) := by decide

lemma two_fg : ∀ (m : Fin 2 → Bool) (i : Fin ((if m = sqAtom0 ∨ m = sqAtom1 then 1 else 0) + 1)),
    twoF (twoG m i) = (m, (i : ℕ)) := by decide

lemma n5c_fg : ∀ (m : N5) (i : Fin ((if m = N5.c then 1 else 0) + 1)), n5cF (n5cG m i) = (m, (i : ℕ)) := by
  decide

lemma m3_fg : ∀ (m : M3) (i : Fin ((if m = M3.p then 1 else 0) + 1)), m3F (m3G m i) = (m, (i : ℕ)) := by
  decide

end Gap

/-- **`cor:gapcases`(a)**. -/
theorem gapcases_a : stmt_gapcases_a := by
  have hD : IsGapDatum gapPent :=
    (gapcases_simple (Fin 2 → Bool) _ (by simp) (by decide) (by decide)).1
  refine ⟨hD, fun instL hL => gapIso_of_maps instL hL n5Assign pentF (by decide) pentG (by decide)
    pent_fg (by decide) (by decide)⟩

/-- **`cor:gapcases`(b)**. -/
theorem gapcases_b : stmt_gapcases_b := by
  have hD1 : IsGapDatum gapTwoChains :=
    (gapcases_simple (Fin 2 → Bool) _ (by simp) (by decide) (by decide)).1
  have hD2 : IsGapDatum gapN5c :=
    (gapcases_simple N5 _ (by decide) (by decide) (by decide)).1
  refine ⟨⟨hD1, fun instL hL => gapIso_of_maps instL hL lat6Both twoF (by decide) twoG (by decide)
    two_fg (by decide) (by decide)⟩, ⟨hD2, fun instL hL => gapIso_of_maps instL hL lat6One n5cF
    (by decide) n5cG (by decide) n5c_fg (by decide) (by decide)⟩⟩

/-- **`cor:gapcases`(c)**. -/
theorem gapcases_c : stmt_gapcases_c := by
  have hD : IsGapDatum gapM3 :=
    (gapcases_simple M3 _ (by decide) (by decide) (by decide)).1
  exact ⟨hD, fun instL hL => gapIso_of_maps instL hL m3xAssign m3F (by decide) m3G (by decide)
    m3_fg (by decide) (by decide)⟩

end ISP
