import ISP.SpecGap

/-!
# `L(M; k, κ)` is a lattice; the functor of a gap datum

* `kappa_le`, `k_sub_le`, `kappa_trans`: `eq:gapdatum` extended to `m ≤ m' ≤ m''` (with `κ(m, m) = 0`).
* `gapLattice`: the partial order `gapLE`, with joins `(m, i) ⊔ (m', j) = (m ⊔ m', max(i − κ(m, s), j − κ(m', s)))`,
  `s = m ⊔ m'`, and meets `(m, i) ⊓ (m', j) = (t, min(k(t), κ(t, m) + i, κ(t, m') + j))`, `t = m ⊓ m'`; least element
  `(⊥, 0)` and greatest element `(⊤, k(⊤))`.
* `sup_eq`, `inf_eq`: the joins and meets of every lattice structure with the order `gapLE` (`IsGapLat`) are given by
  these formulas; in particular the projection to `M` is a lattice homomorphism.
* `gap_lattice : stmt_gap_lattice`, `gap_functor : stmt_gap_functor`.
-/

namespace ISP
namespace Gap

variable {D : GapDatum}

/-! ### `eq:gapdatum` for `m ≤ m' ≤ m''` -/

lemma kappa_self (hD : IsGapDatum D) (m : D.M) : D.κ m m = 0 := hD.2.1 m

lemma kappa_le (hD : IsGapDatum D) {m m' : D.M} (h : m ≤ m') : D.κ m m' ≤ D.k m := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [kappa_self hD]; exact Nat.zero_le _
  · exact (hD.2.2.1 m m' hlt).2

lemma k_sub_le (hD : IsGapDatum D) {m m' : D.M} (h : m ≤ m') : D.k m - D.k m' ≤ D.κ m m' := by
  rcases h.eq_or_lt with rfl | hlt
  · simp
  · exact (hD.2.2.1 m m' hlt).1

lemma kappa_trans (hD : IsGapDatum D) {m m' m'' : D.M} (h1 : m ≤ m') (h2 : m' ≤ m'') :
    D.κ m m'' = min (D.k m) (D.κ m m' + D.κ m' m'') := by
  rcases h1.eq_or_lt with rfl | hlt1
  · rw [kappa_self hD, zero_add]
    exact (min_eq_right (kappa_le hD h2)).symm
  · rcases h2.eq_or_lt with rfl | hlt2
    · rw [kappa_self hD, add_zero]
      exact (min_eq_right (kappa_le hD h1)).symm
    · exact hD.2.2.2 m m' m'' hlt1 hlt2

/-! ### The lattice -/

lemma gapLE_refl (u : GapLat D) : gapLE D u u := ⟨le_rfl, Nat.le_add_left _ _⟩

lemma gapLE_trans (hD : IsGapDatum D) {u v w : GapLat D} (h1 : gapLE D u v) (h2 : gapLE D v w) :
    gapLE D u w := by
  refine ⟨h1.1.trans h2.1, ?_⟩
  have ht := kappa_trans hD h1.1 h2.1
  have hu := u.prop
  have := h1.2
  have := h2.2
  omega

lemma gapLE_antisymm (hD : IsGapDatum D) {u v : GapLat D} (h1 : gapLE D u v) (h2 : gapLE D v u) : u = v := by
  have hm : u.val.1 = v.val.1 := le_antisymm h1.1 h2.1
  have h1' := h1.2
  have h2' := h2.2
  rw [hm, kappa_self hD] at h1'
  rw [hm, kappa_self hD] at h2'
  exact Subtype.ext (Prod.ext hm (by omega))

/-- The partial order `gapLE`. -/
@[instance_reducible]
def gapPartialOrder (hD : IsGapDatum D) : PartialOrder (GapLat D) where
  le := gapLE D
  le_refl := gapLE_refl
  le_trans := fun _ _ _ => gapLE_trans hD
  le_antisymm := fun _ _ => gapLE_antisymm hD

/-- The join `(m ⊔ m', max(i − κ(m, s), j − κ(m', s)))`. -/
def gapSup (hD : IsGapDatum D) (u v : GapLat D) : GapLat D :=
  ⟨(u.val.1 ⊔ v.val.1, max (u.val.2 - D.κ u.val.1 (u.val.1 ⊔ v.val.1)) (v.val.2 - D.κ v.val.1 (u.val.1 ⊔ v.val.1))),
    by
      have h1 := k_sub_le hD (le_sup_left : u.val.1 ≤ u.val.1 ⊔ v.val.1)
      have h2 := k_sub_le hD (le_sup_right : v.val.1 ≤ u.val.1 ⊔ v.val.1)
      have hu := u.prop
      have hv := v.prop
      show max _ _ ≤ D.k (u.val.1 ⊔ v.val.1)
      omega⟩

/-- The meet `(t, min(k(t), κ(t, m) + i, κ(t, m') + j))`, `t = m ⊓ m'`. -/
def gapInf (u v : GapLat D) : GapLat D :=
  ⟨(u.val.1 ⊓ v.val.1, min (D.k (u.val.1 ⊓ v.val.1))
      (min (D.κ (u.val.1 ⊓ v.val.1) u.val.1 + u.val.2) (D.κ (u.val.1 ⊓ v.val.1) v.val.1 + v.val.2))),
    min_le_left _ _⟩

lemma le_gapSup_left (hD : IsGapDatum D) (u v : GapLat D) : gapLE D u (gapSup hD u v) :=
  ⟨le_sup_left, by simp only [gapSup]; omega⟩

lemma le_gapSup_right (hD : IsGapDatum D) (u v : GapLat D) : gapLE D v (gapSup hD u v) :=
  ⟨le_sup_right, by simp only [gapSup]; omega⟩

lemma gapSup_le (hD : IsGapDatum D) {u v w : GapLat D} (hu : gapLE D u w) (hv : gapLE D v w) :
    gapLE D (gapSup hD u v) w := by
  refine ⟨sup_le hu.1 hv.1, ?_⟩
  have h1 := kappa_trans hD (le_sup_left : u.val.1 ≤ u.val.1 ⊔ v.val.1) (sup_le hu.1 hv.1)
  have h2 := kappa_trans hD (le_sup_right : v.val.1 ≤ u.val.1 ⊔ v.val.1) (sup_le hu.1 hv.1)
  have := hu.2
  have := hv.2
  simp only [gapSup]
  omega

lemma gapInf_le_left (u v : GapLat D) : gapLE D (gapInf u v) u :=
  ⟨inf_le_left, by simp only [gapInf]; omega⟩

lemma gapInf_le_right (u v : GapLat D) : gapLE D (gapInf u v) v :=
  ⟨inf_le_right, by simp only [gapInf]; omega⟩

lemma le_gapInf (hD : IsGapDatum D) {u v w : GapLat D} (hu : gapLE D w u) (hv : gapLE D w v) :
    gapLE D w (gapInf u v) := by
  refine ⟨le_inf hu.1 hv.1, ?_⟩
  have h1 := kappa_trans hD (le_inf hu.1 hv.1) (inf_le_left : u.val.1 ⊓ v.val.1 ≤ u.val.1)
  have h2 := kappa_trans hD (le_inf hu.1 hv.1) (inf_le_right : u.val.1 ⊓ v.val.1 ≤ v.val.1)
  have h3 := k_sub_le hD (le_inf hu.1 hv.1)
  have := hu.2
  have := hv.2
  have := w.prop
  simp only [gapInf]
  omega

/-- The lattice `L(M; k, κ)`. -/
@[instance_reducible]
def gapLattice (hD : IsGapDatum D) : Lattice (GapLat D) :=
  { gapPartialOrder hD with
    sup := gapSup hD
    le_sup_left := le_gapSup_left hD
    le_sup_right := le_gapSup_right hD
    sup_le := fun _ _ _ => gapSup_le hD
    inf := gapInf
    inf_le_left := gapInf_le_left
    inf_le_right := gapInf_le_right
    le_inf := fun _ _ _ => le_gapInf hD }

lemma isGapLat_gapLattice (hD : IsGapDatum D) : IsGapLat D (gapLattice hD) := fun _ _ => Iff.rfl

/-- The least element `(⊥, 0)`. -/
def gapBot : GapLat D := ⟨(⊥, 0), Nat.zero_le _⟩

/-- The greatest element `(⊤, k(⊤))`. -/
def gapTop : GapLat D := ⟨(⊤, D.k ⊤), le_rfl⟩

lemma gapBot_le (u : GapLat D) : gapLE D gapBot u := ⟨bot_le, Nat.zero_le _⟩

lemma le_gapTop (hD : IsGapDatum D) (u : GapLat D) : gapLE D u gapTop := by
  refine ⟨le_top, ?_⟩
  have := k_sub_le hD (le_top : u.val.1 ≤ ⊤)
  have := u.prop
  show u.val.2 ≤ D.κ u.val.1 ⊤ + D.k ⊤
  omega

/-- The bounded order of `L(M; k, κ)` (for any lattice structure with the order `gapLE`). -/
@[instance_reducible]
def gapBoundedOrder (hD : IsGapDatum D) (instL : Lattice (GapLat D)) (hL : IsGapLat D instL) :
    @BoundedOrder (GapLat D) instL.toLE := by
  letI := instL
  exact { top := gapTop, le_top := fun u => (hL u gapTop).mpr (le_gapTop hD u),
          bot := gapBot, bot_le := fun u => (hL gapBot u).mpr (gapBot_le u) }

/-! ### Joins and meets in any lattice structure with the order `gapLE` -/

section AnyLattice

variable [instL : Lattice (GapLat D)]

lemma sup_eq (hD : IsGapDatum D) (hL : IsGapLat D instL) (u v : GapLat D) : u ⊔ v = gapSup hD u v := by
  apply le_antisymm
  · exact sup_le ((hL _ _).mpr (le_gapSup_left hD u v)) ((hL _ _).mpr (le_gapSup_right hD u v))
  · exact (hL _ _).mpr (gapSup_le hD ((hL _ _).mp le_sup_left) ((hL _ _).mp le_sup_right))

lemma inf_eq (hD : IsGapDatum D) (hL : IsGapLat D instL) (u v : GapLat D) : u ⊓ v = gapInf u v := by
  apply le_antisymm
  · exact (hL _ _).mpr (le_gapInf hD ((hL _ _).mp inf_le_left) ((hL _ _).mp inf_le_right))
  · exact le_inf ((hL _ _).mpr (gapInf_le_left u v)) ((hL _ _).mpr (gapInf_le_right u v))

lemma proj_sup (hD : IsGapDatum D) (hL : IsGapLat D instL) (u v : GapLat D) :
    (u ⊔ v).val.1 = u.val.1 ⊔ v.val.1 := by
  rw [sup_eq hD hL]; rfl

lemma proj_inf (hD : IsGapDatum D) (hL : IsGapLat D instL) (u v : GapLat D) :
    (u ⊓ v).val.1 = u.val.1 ⊓ v.val.1 := by
  rw [inf_eq hD hL]; rfl

/-- The fibres over `M` form a lattice congruence. -/
lemma fibre_cong (hD : IsGapDatum D) (hL : IsGapLat D instL) :
    IsLatCong (fun u v : GapLat D => u.val.1 = v.val.1) := by
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, fun x y z hxy => ?_⟩
  refine ⟨?_, ?_⟩
  · show (x ⊔ z).val.1 = (y ⊔ z).val.1
    rw [proj_sup hD hL, proj_sup hD hL, hxy]
  · show (x ⊓ z).val.1 = (y ⊓ z).val.1
    rw [proj_inf hD hL, proj_inf hD hL, hxy]

end AnyLattice

end Gap

open Gap

/-- `L(M; k, κ)` is a lattice. -/
theorem gap_lattice : stmt_gap_lattice := fun _ hD =>
  ⟨gapLattice hD, gapBoundedOrder hD _ (isGapLat_gapLattice hD), isGapLat_gapLattice hD⟩

/-- **The functor of a gap datum.** -/
theorem gap_functor : stmt_gap_functor := by
  intro D hD
  refine ⟨fun m m' h => ?_, fun m m' m'' h1 h2 => ?_, fun m m' h i hi => ?_, fun u v => ?_⟩
  · have h1 := kappa_le hD h
    have h2 := k_sub_le hD h
    unfold gapE
    omega
  · have ht := kappa_trans hD h1 h2
    have h3 := kappa_le hD h1
    have h4 := kappa_le hD h2
    have h5 := k_sub_le hD h1
    have h6 := k_sub_le hD h2
    unfold gapE
    omega
  · have h1 := kappa_le hD h
    unfold gapImgDim gapE
    omega
  · unfold gapLE
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := kappa_le hD h1
      have := u.prop
      unfold gapImgDim gapE
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := kappa_le hD h1
      have := u.prop
      unfold gapImgDim gapE at h2
      omega

end ISP
