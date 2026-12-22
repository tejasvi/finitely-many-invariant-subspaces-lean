import ISP.GapIter
import ISP.GapEx1

/-!
# Examples `ex:H2` and `ex:sixteen`

* Vertical covers of `L(M; k, κ)`: `(m, i) ⋖ (m, i + 1)` (`vert_covBy`), every cover inside a fibre is of this form
  (`vert_of_covBy`), a congruence collapsing all vertical covers of a fibre collapses the fibre (`fibre_rel`), and
  `translate`, `vert_upTrans` (from `gap_cong_translate` and the join formula).
* `ex_H2_gap : stmt_ex_H2_gap`: the datum is checked by `decide`; `L(M; k, κ) ≅ H₂` by `gap_doubling`; the six
  vertical covers are joined along `1 – 12 – 2 – 23 – 3 – 13`; the assignment is not an iterated Day doubling because
  `(1, 0) ⋖ (1, 1)` and `(13, 0) ⋖ (13, 1)` lie in one translation class with `(1, 1) ≤ (13, 0)` (`NoDayPair`).
* `ex_sixteen : stmt_ex_sixteen`: the eight vertical covers are joined by `translate`; every `1`-cover generates the
  congruence of the fibres, which has a class `{(1, 0), (1, 1), (1, 2)}` with three elements (`SmallCong`).
-/

namespace ISP
namespace Gap

open DoubCore

variable {D : GapDatum}

lemma natCard_gapLat (D : GapDatum) : Nat.card (GapLat D) = ∑ m, (D.k m + 1) := by
  classical
  let e : GapLat D ≃ Σ m : D.M, Fin (D.k m + 1) :=
    { toFun := fun w => ⟨w.val.1, ⟨w.val.2, Nat.lt_succ_of_le w.prop⟩⟩
      invFun := fun s => ⟨(s.1, s.2.val), Nat.le_of_lt_succ s.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

lemma gapAssign_true_iff (u v : GapLat D) : gapAssign u v = true ↔ u.val.1 = v.val.1 := by
  unfold gapAssign
  simp only [decide_eq_true_eq]

/-- The element `(m, i)` of `L(M; k, κ)`. -/
def gpt (m : D.M) (i : ℕ) (h : i ≤ D.k m) : GapLat D := ⟨(m, i), h⟩

section Vert

variable [instL : Lattice (GapLat D)]

lemma vert_covBy (hD : IsGapDatum D) (hL : IsGapLat D instL) (m : D.M) (i : ℕ) (h : i + 1 ≤ D.k m) :
    gpt m i (Nat.le_of_succ_le h) ⋖ gpt m (i + 1) h := by
  refine ⟨lt_of_le_of_ne ((hL _ _).mpr ⟨le_rfl, show i ≤ D.κ m m + (i + 1) by omega⟩) (fun h' => ?_),
    fun w h1 h2 => ?_⟩
  · have := congrArg (fun w : GapLat D => w.val.2) h'
    simp [gpt] at this
  · have g1 := (hL _ _).mp h1.le
    have g2 := (hL _ _).mp h2.le
    have hw : w.val.1 = m := le_antisymm g2.1 g1.1
    have e1 : i ≤ D.κ m w.val.1 + w.val.2 := g1.2
    have e2 : w.val.2 ≤ D.κ w.val.1 m + (i + 1) := g2.2
    rw [hw, kappa_self hD] at e1 e2
    rcases (show w.val.2 = i ∨ w.val.2 = i + 1 by omega) with h3 | h3
    · exact h1.ne (Subtype.ext (Prod.ext hw.symm h3.symm))
    · exact h2.ne (Subtype.ext (Prod.ext hw h3))

lemma vert_of_covBy (hD : IsGapDatum D) (hL : IsGapLat D instL) {u v : GapLat D} (huv : u ⋖ v)
    (h : u.val.1 = v.val.1) : v.val.2 = u.val.2 + 1 := by
  have e : u.val.2 ≤ D.κ u.val.1 v.val.1 + v.val.2 := ((hL _ _).mp huv.le).2
  rw [h, kappa_self hD] at e
  have hne : u.val.2 ≠ v.val.2 := fun h2 => huv.lt.ne (Subtype.ext (Prod.ext h h2))
  have hv : v.val.2 ≤ D.k v.val.1 := v.prop
  by_contra hc
  let w : GapLat D := gpt v.val.1 (u.val.2 + 1) (by omega)
  have hw1 : u < w := lt_of_le_of_ne ((hL _ _).mpr ⟨h.le, show u.val.2 ≤ D.κ u.val.1 v.val.1 + (u.val.2 + 1)
    by omega⟩) (fun h' => by
      have := congrArg (fun w : GapLat D => w.val.2) h'
      simp [w, gpt] at this)
  have hw2 : w < v := lt_of_le_of_ne ((hL _ _).mpr ⟨le_rfl, show u.val.2 + 1 ≤ D.κ v.val.1 v.val.1 + v.val.2 by
    rw [kappa_self hD]; omega⟩) (fun h' => by
      have := congrArg (fun w : GapLat D => w.val.2) h'
      simp only [w, gpt] at this
      exact hc this.symm)
  exact huv.2 hw1 hw2

lemma fibre_rel {θ : GapLat D → GapLat D → Prop} (hθ : IsLatCong θ) (m : D.M)
    (hv : ∀ i (h : i + 1 ≤ D.k m), θ (gpt m i (Nat.le_of_succ_le h)) (gpt m (i + 1) h)) :
    ∀ x y : GapLat D, x.val.1 = m → y.val.1 = m → θ x y := by
  have key : ∀ n i j, j = i + n → ∀ (hi : i ≤ D.k m) (hj : j ≤ D.k m), θ (gpt m i hi) (gpt m j hj) := by
    intro n
    induction n with
    | zero =>
      intro i j hij hi hj
      subst hij
      exact hθ.1.refl _
    | succ n ih =>
      intro i j hij hi hj
      subst hij
      exact hθ.1.trans (ih i (i + n) rfl hi (by omega)) (hv (i + n) (by omega))
  intro x y hx hy
  have hxk : x.val.2 ≤ D.k m := hx ▸ x.prop
  have hyk : y.val.2 ≤ D.k m := hy ▸ y.prop
  have ex : x = gpt m x.val.2 hxk := Subtype.ext (Prod.ext hx rfl)
  have ey : y = gpt m y.val.2 hyk := Subtype.ext (Prod.ext hy rfl)
  rcases le_total x.val.2 y.val.2 with hle | hle
  · rw [ex, ey]
    exact key (y.val.2 - x.val.2) x.val.2 y.val.2 (by omega) hxk hyk
  · rw [ex, ey]
    exact hθ.1.symm (key (x.val.2 - y.val.2) y.val.2 x.val.2 (by omega) hyk hxk)

lemma translate (hD : IsGapDatum D) (hL : IsGapLat D instL) {c d : D.M} (hcd : c < d) {i j : ℕ}
    (hκ : D.κ c d + j = i) (h1 : i + 1 ≤ D.k c) (h2 : j + 1 ≤ D.k d) {θ : GapLat D → GapLat D → Prop}
    (hθ : IsLatCong θ) :
    θ (gpt c i (Nat.le_of_succ_le h1)) (gpt c (i + 1) h1) ↔
      θ (gpt d j (Nat.le_of_succ_le h2)) (gpt d (j + 1) h2) := by
  have hκi : D.κ c d ≤ i := by omega
  have h2' : i - D.κ c d + 1 ≤ D.k d := by omega
  obtain ⟨-, -, -, -, hiff⟩ := gap_cong_translate D hD instL hL c d i hcd hκi h1 h2'
  have ey : (⟨(d, i - D.κ c d), Nat.le_of_succ_le h2'⟩ : GapLat D) = gpt d j (Nat.le_of_succ_le h2) :=
    Subtype.ext (Prod.ext rfl (show i - D.κ c d = j by omega))
  have ey' : (⟨(d, i - D.κ c d + 1), h2'⟩ : GapLat D) = gpt d (j + 1) h2 :=
    Subtype.ext (Prod.ext rfl (show i - D.κ c d + 1 = j + 1 by omega))
  have := hiff θ hθ
  rw [ey, ey'] at this
  exact this

lemma vert_upTrans (hD : IsGapDatum D) (hL : IsGapLat D instL) {c d : D.M} (hcd : c < d) (hκ : D.κ c d = 0)
    (hc : 0 + 1 ≤ D.k c) (hd : 0 + 1 ≤ D.k d) :
    IsUpTrans (gpt c 0 (Nat.le_of_succ_le hc), gpt c (0 + 1) hc)
      (gpt d 0 (Nat.le_of_succ_le hd), gpt d (0 + 1) hd) := by
  refine ⟨vert_covBy hD hL c 0 hc, vert_covBy hD hL d 0 hd, (hL _ _).mpr ⟨hcd.le, Nat.zero_le _⟩,
    fun h => ?_, ?_⟩
  · have := ((hL _ _).mp h).2
    simp only [gpt, hκ] at this
    omega
  · rw [sup_eq hD hL]
    apply Subtype.ext
    show (d, 0 + 1) = (d ⊔ c, max (0 - D.κ d (d ⊔ c)) (0 + 1 - D.κ c (d ⊔ c)))
    have hs : d ⊔ c = d := sup_eq_left.mpr hcd.le
    exact Prod.ext hs.symm (by simp [hs, kappa_self hD, hκ])

end Vert

end Gap

/-! ### Decidability instances for `2³` -/

instance instDecLEFin3Bool : DecidableRel (α := Fin 3 → Bool) (· ≤ ·) := fun x y =>
  decidable_of_iff (∀ i, x i ≤ y i) Pi.le_def.symm

instance instDecEqGapH2 : DecidableEq gapH2.M := inferInstanceAs (DecidableEq (Fin 3 → Bool))
instance instDecLEGapH2 : DecidableRel (α := gapH2.M) (· ≤ ·) := instDecLEFin3Bool
instance instDecEqGap16 : DecidableEq gap16.M := inferInstanceAs (DecidableEq (Fin 3 → Bool))
instance instDecLEGap16 : DecidableRel (α := gap16.M) (· ≤ ·) := instDecLEFin3Bool

namespace Gap

/-! ### `ex:H2` -/

/-- The atoms and coatoms of `2³` as elements of `gapH2.M`. -/
def hA1 : gapH2.M := h2Atom
def hA2 : gapH2.M := h2At2
def hA3 : gapH2.M := h2At3
def hC12 : gapH2.M := h2Co12
def hC23 : gapH2.M := h2Co23
def hC13 : gapH2.M := h2Coatom

lemma h2_datum : IsGapDatum gapH2 := by
  have h1 : ∀ m m' : gapH2.M, m ≤ m' → m ≠ m' →
      gapH2.k m - gapH2.k m' ≤ gapH2.κ m m' ∧ gapH2.κ m m' ≤ gapH2.k m := by decide
  have h2 : ∀ m m' m'' : gapH2.M, m ≤ m' → m ≠ m' → m' ≤ m'' → m' ≠ m'' →
      gapH2.κ m m'' = min (gapH2.k m) (gapH2.κ m m' + gapH2.κ m' m'') := by decide
  exact ⟨by decide, by decide, fun m m' h => h1 m m' h.le h.ne,
    fun m m' m'' ha hb => h2 m m' m'' ha.le ha.ne hb.le hb.ne⟩

lemma h2_k_le : ∀ m : gapH2.M, gapH2.k m ≤ 1 := by decide

lemma h2_six : ∀ c : gapH2.M, gapH2.k c = 1 →
    c = hA1 ∨ c = hC12 ∨ c = hA2 ∨ c = hC23 ∨ c = hA3 ∨ c = hC13 := by decide

lemma h2_mem_iff : ∀ x : gapH2.M, (x ≠ ⊥ ∧ x ≠ ⊤) ↔ gapH2.k x = 1 := by decide

lemma h2_R_iff : ∀ c d : gapH2.M, (gapH2.k c = 1 ∧ gapH2.k d = 1 ∧ (c ≤ d ∧ c ≠ d) ∧ gapH2.κ c d = 1) ↔
    (c = hA1 ∧ d = hC13) := by decide

lemma h2_gapR_iff (c d : Fin 3 → Bool) : gapR gapH2 c d ↔ h2R c d :=
  (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (lt_iff_le_and_ne (a := (c : gapH2.M)) (b := d))
    Iff.rfl))).trans (h2_R_iff c d)

lemma lt_of_dec {a b : gapH2.M} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := lt_of_le_of_ne h1 h2

/-- The vertical cover over `c` (with `k(c) ≥ 1`) is collapsed by `θ`. -/
def vP {D : GapDatum} (θ : GapLat D → GapLat D → Prop) (c : D.M) (hc : 0 + 1 ≤ D.k c) : Prop :=
  θ (gpt c 0 (Nat.le_of_succ_le hc)) (gpt c (0 + 1) hc)

lemma h2_allSix [instL : Lattice (GapLat gapH2)] (hL : IsGapLat gapH2 instL)
    {θ : GapLat gapH2 → GapLat gapH2 → Prop} (hθ : IsLatCong θ) (c : gapH2.M) (hc : 0 + 1 ≤ gapH2.k c) :
    vP θ c hc ↔ vP θ hA1 (by decide) := by
  have hD := h2_datum
  have e1 : vP θ hA1 (by decide) ↔ vP θ hC12 (by decide) :=
    translate hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _ hθ
  have e2 : vP θ hA2 (by decide) ↔ vP θ hC12 (by decide) :=
    translate hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _ hθ
  have e3 : vP θ hA2 (by decide) ↔ vP θ hC23 (by decide) :=
    translate hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _ hθ
  have e4 : vP θ hA3 (by decide) ↔ vP θ hC23 (by decide) :=
    translate hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _ hθ
  have e5 : vP θ hA3 (by decide) ↔ vP θ hC13 (by decide) :=
    translate hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _ hθ
  rcases h2_six c (by have := h2_k_le c; omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact e1.symm
  · exact e2.trans e1.symm
  · exact e3.symm.trans (e2.trans e1.symm)
  · exact e4.trans (e3.symm.trans (e2.trans e1.symm))
  · exact e5.symm.trans (e4.trans (e3.symm.trans (e2.trans e1.symm)))

end Gap

open Gap DoubCore

/-- **Example `ex:H2`.** -/
theorem ex_H2_gap : stmt_ex_H2_gap := by
  have hD := h2_datum
  refine ⟨hD, by rw [natCard_gapLat]; decide, fun instL hL => ⟨fun instL' instB' hT' => ?_, ?_, ?_⟩⟩
  · -- `L(M; k, κ) ≅ H₂` through `toGap`
    obtain ⟨_, hbij, hle, hassign, _⟩ := gap_doubling gapH2 hD h2_k_le
    have hconv : ∀ p : (Fin 3 → Bool) × Bool, (p.1 ∈ h2C ∨ p.2 = false) ↔ (p.1 ∈ gapC gapH2 ∨ p.2 = false) :=
      fun p => by
        have := h2_mem_iff p.1
        exact ⟨fun h => h.imp_left this.mp, fun h => h.imp_left this.mpr⟩
    let φ : DoubCarrier (Fin 3 → Bool) h2C → DoubCarrier gapH2.M (gapC gapH2) :=
      fun u => dcMk u.val.1 u.val.2 ((hconv u.val).mp u.prop)
    have hφ : Function.Bijective φ := by
      refine ⟨fun u v h => Subtype.ext ?_, fun w => ?_⟩
      · have := congrArg Subtype.val h
        exact this
      · exact ⟨dcMk w.val.1 w.val.2 ((hconv w.val).mpr w.prop), rfl⟩
    have hR : ∀ u v : DoubCarrier (Fin 3 → Bool) h2C, twistLE h2R u v ↔ twistLE (gapR gapH2) (φ u) (φ v) := by
      intro u v
      unfold twistLE
      show (u.val.1 ≤ v.val.1 ∧ (u.val.2 = true → v.val.1 ∈ h2C → v.val.2 = false → h2R u.val.1 v.val.1)) ↔
        (u.val.1 ≤ v.val.1 ∧ (u.val.2 = true → v.val.1 ∈ gapC gapH2 → v.val.2 = false →
          gapR gapH2 u.val.1 v.val.1))
      rw [h2_gapR_iff]
      have hm : v.val.1 ∈ h2C ↔ v.val.1 ∈ gapC gapH2 := h2_mem_iff v.val.1
      rw [hm]
    have hF : Function.Bijective (fun u => toGap gapH2 (φ u)) := hbij.comp hφ
    let e : @OrderIso (DoubCarrier (Fin 3 → Bool) h2C) (GapLat gapH2) instL'.toLE instL.toLE :=
      { Equiv.ofBijective _ hF with
        map_rel_iff' := fun {u v} => by
          show instL.le (toGap gapH2 (φ u)) (toGap gapH2 (φ v)) ↔ instL'.le u v
          rw [hL, ← hle, ← hR, hT'.1] }
    refine ⟨e, fun u v _ => ?_⟩
    show twistedAssign u v = gapAssign (toGap gapH2 (φ u)) (toGap gapH2 (φ v))
    rw [← hassign]
    unfold twistedAssign
    exact decide_eq_decide.mpr Iff.rfl
  · -- each `1`-cover generates the fibre congruence
    intro u v huv hδ x y
    have huv1 := (gapAssign_true_iff u v).mp hδ
    refine ⟨fun h => h _ (fibre_cong hD hL) huv1, fun hxy θ hθ hθuv => ?_⟩
    have hv2 := vert_of_covBy hD hL huv huv1
    have hvk : v.val.2 ≤ gapH2.k v.val.1 := v.prop
    have hk1 := h2_k_le v.val.1
    have hc : 0 + 1 ≤ gapH2.k u.val.1 := by rw [huv1]; omega
    have hP : vP θ u.val.1 hc := by
      have eu : u = gpt u.val.1 0 (Nat.le_of_succ_le hc) :=
        Subtype.ext (Prod.ext rfl (show u.val.2 = 0 by omega))
      have ev : v = gpt u.val.1 (0 + 1) hc := Subtype.ext (Prod.ext huv1.symm (show v.val.2 = 0 + 1 by omega))
      rw [eu, ev] at hθuv
      exact hθuv
    refine fibre_rel hθ x.val.1 (fun i hi => ?_) x y rfl hxy.symm
    have hi0 : i = 0 := by have := h2_k_le x.val.1; omega
    subst hi0
    exact (h2_allSix hL hθ x.val.1 hi).mpr ((h2_allSix hL hθ u.val.1 hc).mp hP)
  · -- not an iterated Day doubling
    intro instB instF hiter
    have hnd := noDayPair_of_isDayDoubIter hiter
    apply hnd
    have u1 : IsUpTrans (gpt hA1 0 (by decide), gpt hA1 (0 + 1) (by decide))
        (gpt hC12 0 (by decide), gpt hC12 (0 + 1) (by decide)) :=
      vert_upTrans hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _
    have u2 : IsUpTrans (gpt hA2 0 (by decide), gpt hA2 (0 + 1) (by decide))
        (gpt hC12 0 (by decide), gpt hC12 (0 + 1) (by decide)) :=
      vert_upTrans hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _
    have u3 : IsUpTrans (gpt hA2 0 (by decide), gpt hA2 (0 + 1) (by decide))
        (gpt hC23 0 (by decide), gpt hC23 (0 + 1) (by decide)) :=
      vert_upTrans hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _
    have u4 : IsUpTrans (gpt hA3 0 (by decide), gpt hA3 (0 + 1) (by decide))
        (gpt hC23 0 (by decide), gpt hC23 (0 + 1) (by decide)) :=
      vert_upTrans hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _
    have u5 : IsUpTrans (gpt hA3 0 (by decide), gpt hA3 (0 + 1) (by decide))
        (gpt hC13 0 (by decide), gpt hC13 (0 + 1) (by decide)) :=
      vert_upTrans hD hL (lt_of_dec (by decide) (by decide)) (by decide) _ _
    have step : ∀ {p q : GapLat gapH2 × GapLat gapH2}, IsUpTrans p q →
        SameClass (GapLat gapH2) (fun _ _ => true) p q := fun hpq =>
      Relation.EqvGen.rel _ _ ⟨⟨hpq.1, rfl⟩, ⟨hpq.2.1, rfl⟩, Or.inl hpq⟩
    have hsame := Relation.EqvGen.trans _ _ _ (step u1) (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (step u2)) (Relation.EqvGen.trans _ _ _ (step u3)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (step u4)) (step u5))))
    refine ⟨_, _, ⟨u1.1, (gapAssign_true_iff _ _).mpr rfl⟩, ⟨u5.2.1, (gapAssign_true_iff _ _).mpr rfl⟩,
      hsame, (hL _ _).mpr ⟨(show hA1 ≤ hC13 by decide), (show 0 + 1 ≤ gapH2.κ hA1 hC13 + 0 by decide)⟩⟩

/-! ### `ex:sixteen` -/

namespace Gap

/-- The atoms and coatoms of `2³` as elements of `gap16.M`. -/
def sA1 : gap16.M := h2Atom
def sA2 : gap16.M := h2At2
def sA3 : gap16.M := h2At3
def sC12 : gap16.M := h2Co12
def sC23 : gap16.M := h2Co23
def sC13 : gap16.M := h2Coatom

lemma g16_datum : IsGapDatum gap16 := by
  have h1 : ∀ m m' : gap16.M, m ≤ m' → m ≠ m' →
      gap16.k m - gap16.k m' ≤ gap16.κ m m' ∧ gap16.κ m m' ≤ gap16.k m := by decide
  have h2 : ∀ m m' m'' : gap16.M, m ≤ m' → m ≠ m' → m' ≤ m'' → m' ≠ m'' →
      gap16.κ m m'' = min (gap16.k m) (gap16.κ m m' + gap16.κ m' m'') := by decide
  exact ⟨by decide, by decide, fun m m' h => h1 m m' h.le h.ne,
    fun m m' m'' ha hb => h2 m m' m'' ha.le ha.ne hb.le hb.ne⟩

lemma lt16 {a b : gap16.M} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := lt_of_le_of_ne h1 h2

/-- The vertical cover `(c, i) ⋖ (c, i + 1)` is collapsed by `θ`. -/
def vQ {D : GapDatum} (θ : GapLat D → GapLat D → Prop) (c : D.M) (i : ℕ) (h : i + 1 ≤ D.k c) : Prop :=
  θ (gpt c i (Nat.le_of_succ_le h)) (gpt c (i + 1) h)

lemma g16_k : ∀ c : gap16.M, gap16.k c ≤ 2 ∧ (gap16.k c = 2 → c = sA1 ∨ c = sC12) ∧
    (gap16.k c = 1 → c = sA2 ∨ c = sA3 ∨ c = sC23 ∨ c = sC13) := by decide

lemma g16_vert (c : gap16.M) (i : ℕ) (h : i + 1 ≤ gap16.k c) :
    (c = sA1 ∧ (i = 0 ∨ i = 1)) ∨ (c = sC12 ∧ (i = 0 ∨ i = 1)) ∨
    ((c = sA2 ∨ c = sA3 ∨ c = sC23 ∨ c = sC13) ∧ i = 0) := by
  obtain ⟨hk, h2, h1⟩ := g16_k c
  rcases (show gap16.k c = 2 ∨ gap16.k c = 1 by omega) with hk2 | hk1
  · rcases h2 hk2 with rfl | rfl
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · exact Or.inr (Or.inr ⟨h1 hk1, by omega⟩)

lemma g16_all [instL : Lattice (GapLat gap16)] (hL : IsGapLat gap16 instL)
    {θ : GapLat gap16 → GapLat gap16 → Prop} (hθ : IsLatCong θ) (c : gap16.M) (i : ℕ)
    (h : i + 1 ≤ gap16.k c) : vQ θ c i h ↔ vQ θ sA1 0 (by decide) := by
  have hD := g16_datum
  have e1 : vQ θ sA1 0 (by decide) ↔ vQ θ sC12 0 (by decide) :=
    translate hD hL (lt16 (by decide) (by decide)) (by decide) _ _ hθ
  have e2 : vQ θ sA1 1 (by decide) ↔ vQ θ sC12 1 (by decide) :=
    translate hD hL (lt16 (by decide) (by decide)) (by decide) _ _ hθ
  have e3 : vQ θ sA2 0 (by decide) ↔ vQ θ sC12 0 (by decide) :=
    translate hD hL (lt16 (by decide) (by decide)) (by decide) _ _ hθ
  have e4 : vQ θ sA2 0 (by decide) ↔ vQ θ sC23 0 (by decide) :=
    translate hD hL (lt16 (by decide) (by decide)) (by decide) _ _ hθ
  have e5 : vQ θ sA3 0 (by decide) ↔ vQ θ sC23 0 (by decide) :=
    translate hD hL (lt16 (by decide) (by decide)) (by decide) _ _ hθ
  have e6 : vQ θ sA3 0 (by decide) ↔ vQ θ sC13 0 (by decide) :=
    translate hD hL (lt16 (by decide) (by decide)) (by decide) _ _ hθ
  have e7 : vQ θ sA1 1 (by decide) ↔ vQ θ sC13 0 (by decide) :=
    translate hD hL (lt16 (by decide) (by decide)) (by decide) _ _ hθ
  have a2 : vQ θ sA2 0 (by decide) ↔ vQ θ sA1 0 (by decide) := e3.trans e1.symm
  have a23 : vQ θ sC23 0 (by decide) ↔ vQ θ sA1 0 (by decide) := e4.symm.trans a2
  have a3 : vQ θ sA3 0 (by decide) ↔ vQ θ sA1 0 (by decide) := e5.trans a23
  have a13 : vQ θ sC13 0 (by decide) ↔ vQ θ sA1 0 (by decide) := e6.symm.trans a3
  have a11 : vQ θ sA1 1 (by decide) ↔ vQ θ sA1 0 (by decide) := e7.trans a13
  rcases g16_vert c i h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨hc, rfl⟩
  · exact Iff.rfl
  · exact a11
  · exact e1.symm
  · exact e2.symm.trans a11
  · rcases hc with rfl | rfl | rfl | rfl
    · exact a2
    · exact a3
    · exact a23
    · exact a13

end Gap

/-- **Example `ex:sixteen`.** -/
theorem ex_sixteen : stmt_ex_sixteen := by
  have hD := g16_datum
  have hcong : ∀ (instL : Lattice (GapLat gap16)), IsGapLat gap16 instL →
      ∀ u v : GapLat gap16, u ⋖ v → gapAssign u v = true →
        ∀ x y : GapLat gap16, CongGen u v x y ↔ x.val.1 = y.val.1 := by
    intro instL hL u v huv hδ x y
    have huv1 := (gapAssign_true_iff u v).mp hδ
    refine ⟨fun h => h _ (fibre_cong hD hL) huv1, fun hxy θ hθ hθuv => ?_⟩
    have hv2 := vert_of_covBy hD hL huv huv1
    have hvk : v.val.2 ≤ gap16.k v.val.1 := v.prop
    have hc : u.val.2 + 1 ≤ gap16.k u.val.1 := by rw [huv1]; omega
    have hQ : vQ θ u.val.1 u.val.2 hc := by
      have ev : v = gpt u.val.1 (u.val.2 + 1) hc := Subtype.ext (Prod.ext huv1.symm hv2)
      rw [ev] at hθuv
      exact hθuv
    have h0 := (g16_all hL hθ u.val.1 u.val.2 hc).mp hQ
    exact fibre_rel hθ x.val.1 (fun i hi => (g16_all hL hθ x.val.1 i hi).mpr h0) x y rfl hxy.symm
  refine ⟨hD, by rw [natCard_gapLat]; decide, fun instL hL => ⟨hcong instL hL, fun instB instF hiter => ?_⟩⟩
  rcases smallCong_of_isTwistDoubIter hiter with h | ⟨a, b, hab, hcl⟩
  · have hc := vert_covBy hD hL sA1 0 (by decide)
    have h0 : gapAssign (gpt sA1 0 (by decide)) (gpt sA1 (0 + 1) (by decide)) = false := h _ _ hc
    have h1 : gapAssign (gpt sA1 0 (by decide)) (gpt sA1 (0 + 1) (by decide)) = true :=
      (gapAssign_true_iff _ _).mpr rfl
    rw [h1] at h0
    exact Bool.noConfusion h0
  · have hsmall := hcl (gpt sA1 0 (by decide)) (gpt sA1 1 (by decide)) (gpt sA1 2 (by decide))
      ((hcong instL hL a b hab.1 hab.2 _ _).mpr rfl) ((hcong instL hL a b hab.1 hab.2 _ _).mpr rfl)
    rcases hsmall with h | h | h
    · have := congrArg (fun w : GapLat gap16 => w.val.2) h; simp [gpt] at this
    · have := congrArg (fun w : GapLat gap16 => w.val.2) h; simp [gpt] at this
    · have := congrArg (fun w : GapLat gap16 => w.val.2) h; simp [gpt] at this

end ISP
