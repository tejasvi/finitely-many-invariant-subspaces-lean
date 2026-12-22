import FinInv.Spec

/-!
# `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` is a lattice

For gap data `(k_μ, κ_μ)_{μ ∈ Λ}` on `M`, each coordinate `μ` behaves as in the case of a single label:
* `kappa_le`, `k_sub_le`, `kappa_trans`: `eq:gapdatum` extended to `m ≤ m' ≤ m''` (with `κ_μ(m, m) = 0`);
* `gLattice`: the partial order `gLE`, with joins `(m, i) ⊔ (m', j) = (s, (max(i_μ − κ_μ(m, s), j_μ − κ_μ(m', s)))_μ)`,
  `s = m ⊔ m'`, and meets `(m, i) ⊓ (m', j) = (r, (min(k_μ(r), κ_μ(r, m) + i_μ, κ_μ(r, m') + j_μ))_μ)`, `r = m ⊓ m'`;
* `gapdata_lattice : stmt_gapdata_lattice`.
-/

namespace FinInv
namespace Struct

variable {D : GapData}

/-! ### `eq:gapdatum` for `m ≤ m' ≤ m''` -/

lemma kappa_self (hD : IsGapData D) (μ : D.Λ) (m : D.M) : D.κ μ.1 m m = 0 := (hD μ.1 μ.2).1 m

lemma kappa_le (hD : IsGapData D) (μ : D.Λ) {m m' : D.M} (h : m ≤ m') : D.κ μ.1 m m' ≤ D.k μ.1 m := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [kappa_self hD μ]; exact Nat.zero_le _
  · exact ((hD μ.1 μ.2).2.1 m m' hlt).2

lemma k_sub_le (hD : IsGapData D) (μ : D.Λ) {m m' : D.M} (h : m ≤ m') :
    D.k μ.1 m - D.k μ.1 m' ≤ D.κ μ.1 m m' := by
  rcases h.eq_or_lt with rfl | hlt
  · simp
  · exact ((hD μ.1 μ.2).2.1 m m' hlt).1

lemma kappa_trans (hD : IsGapData D) (μ : D.Λ) {m m' m'' : D.M} (h1 : m ≤ m') (h2 : m' ≤ m'') :
    D.κ μ.1 m m'' = min (D.k μ.1 m) (D.κ μ.1 m m' + D.κ μ.1 m' m'') := by
  rcases h1.eq_or_lt with rfl | hlt1
  · rw [kappa_self hD μ, zero_add]
    exact (min_eq_right (kappa_le hD μ h2)).symm
  · rcases h2.eq_or_lt with rfl | hlt2
    · rw [kappa_self hD μ, add_zero]
      exact (min_eq_right (kappa_le hD μ h1)).symm
    · exact (hD μ.1 μ.2).2.2 m m' m'' hlt1 hlt2

/-! ### The order -/

lemma gLE_refl (u : GLat D) : gLE D u u := ⟨le_rfl, fun _ => Nat.le_add_left _ _⟩

lemma gLE_trans (hD : IsGapData D) {u v w : GLat D} (h1 : gLE D u v) (h2 : gLE D v w) : gLE D u w := by
  refine ⟨h1.1.trans h2.1, fun μ => ?_⟩
  have ht := kappa_trans hD μ h1.1 h2.1
  have hu := u.prop μ
  have := h1.2 μ
  have := h2.2 μ
  omega

lemma gLE_antisymm (hD : IsGapData D) {u v : GLat D} (h1 : gLE D u v) (h2 : gLE D v u) : u = v := by
  have hm : u.val.1 = v.val.1 := le_antisymm h1.1 h2.1
  refine Subtype.ext (Prod.ext hm (funext fun μ => ?_))
  have h1' := h1.2 μ
  have h2' := h2.2 μ
  rw [hm, kappa_self hD μ] at h1'
  rw [hm, kappa_self hD μ] at h2'
  omega

/-- The partial order `gLE`. -/
@[instance_reducible]
def gPartialOrder (hD : IsGapData D) : PartialOrder (GLat D) where
  le := gLE D
  le_refl := gLE_refl
  le_trans := fun _ _ _ => gLE_trans hD
  le_antisymm := fun _ _ => gLE_antisymm hD

/-! ### Joins and meets -/

/-- The join `(s, (max(i_μ − κ_μ(m, s), j_μ − κ_μ(m', s)))_μ)`, `s = m ⊔ m'`. -/
def gSup (hD : IsGapData D) (u v : GLat D) : GLat D :=
  ⟨(u.val.1 ⊔ v.val.1, fun μ => max (u.val.2 μ - D.κ μ.1 u.val.1 (u.val.1 ⊔ v.val.1))
      (v.val.2 μ - D.κ μ.1 v.val.1 (u.val.1 ⊔ v.val.1))),
    fun μ => by
      have h1 := k_sub_le hD μ (le_sup_left : u.val.1 ≤ u.val.1 ⊔ v.val.1)
      have h2 := k_sub_le hD μ (le_sup_right : v.val.1 ≤ u.val.1 ⊔ v.val.1)
      have hu := u.prop μ
      have hv := v.prop μ
      show max _ _ ≤ D.k μ.1 (u.val.1 ⊔ v.val.1)
      omega⟩

/-- The meet `(r, (min(k_μ(r), κ_μ(r, m) + i_μ, κ_μ(r, m') + j_μ))_μ)`, `r = m ⊓ m'`. -/
def gInf (u v : GLat D) : GLat D :=
  ⟨(u.val.1 ⊓ v.val.1, fun μ => min (D.k μ.1 (u.val.1 ⊓ v.val.1))
      (min (D.κ μ.1 (u.val.1 ⊓ v.val.1) u.val.1 + u.val.2 μ) (D.κ μ.1 (u.val.1 ⊓ v.val.1) v.val.1 + v.val.2 μ))),
    fun _ => min_le_left _ _⟩

lemma gSup_fst (hD : IsGapData D) (u v : GLat D) : (gSup hD u v).val.1 = u.val.1 ⊔ v.val.1 := rfl

lemma gSup_snd (hD : IsGapData D) (u v : GLat D) (μ : D.Λ) :
    (gSup hD u v).val.2 μ = max (u.val.2 μ - D.κ μ.1 u.val.1 (u.val.1 ⊔ v.val.1))
      (v.val.2 μ - D.κ μ.1 v.val.1 (u.val.1 ⊔ v.val.1)) := rfl

lemma gInf_fst (u v : GLat D) : (gInf u v).val.1 = u.val.1 ⊓ v.val.1 := rfl

lemma gInf_snd (u v : GLat D) (μ : D.Λ) :
    (gInf u v).val.2 μ = min (D.k μ.1 (u.val.1 ⊓ v.val.1))
      (min (D.κ μ.1 (u.val.1 ⊓ v.val.1) u.val.1 + u.val.2 μ) (D.κ μ.1 (u.val.1 ⊓ v.val.1) v.val.1 + v.val.2 μ)) :=
  rfl

lemma le_gSup_left (hD : IsGapData D) (u v : GLat D) : gLE D u (gSup hD u v) :=
  ⟨le_sup_left, fun μ => by rw [gSup_snd, gSup_fst]; omega⟩

lemma le_gSup_right (hD : IsGapData D) (u v : GLat D) : gLE D v (gSup hD u v) :=
  ⟨le_sup_right, fun μ => by rw [gSup_snd, gSup_fst]; omega⟩

lemma gSup_le (hD : IsGapData D) {u v w : GLat D} (hu : gLE D u w) (hv : gLE D v w) :
    gLE D (gSup hD u v) w := by
  refine ⟨sup_le hu.1 hv.1, fun μ => ?_⟩
  have h1 := kappa_trans hD μ (le_sup_left : u.val.1 ≤ u.val.1 ⊔ v.val.1) (sup_le hu.1 hv.1)
  have h2 := kappa_trans hD μ (le_sup_right : v.val.1 ≤ u.val.1 ⊔ v.val.1) (sup_le hu.1 hv.1)
  have := hu.2 μ
  have := hv.2 μ
  rw [gSup_snd, gSup_fst]
  omega

lemma gInf_le_left (u v : GLat D) : gLE D (gInf u v) u :=
  ⟨inf_le_left, fun μ => by rw [gInf_snd, gInf_fst]; omega⟩

lemma gInf_le_right (u v : GLat D) : gLE D (gInf u v) v :=
  ⟨inf_le_right, fun μ => by rw [gInf_snd, gInf_fst]; omega⟩

lemma le_gInf (hD : IsGapData D) {u v w : GLat D} (hu : gLE D w u) (hv : gLE D w v) :
    gLE D w (gInf u v) := by
  refine ⟨le_inf hu.1 hv.1, fun μ => ?_⟩
  have h1 := kappa_trans hD μ (le_inf hu.1 hv.1) (inf_le_left : u.val.1 ⊓ v.val.1 ≤ u.val.1)
  have h2 := kappa_trans hD μ (le_inf hu.1 hv.1) (inf_le_right : u.val.1 ⊓ v.val.1 ≤ v.val.1)
  have h3 := k_sub_le hD μ (le_inf hu.1 hv.1)
  have := hu.2 μ
  have := hv.2 μ
  have := w.prop μ
  rw [gInf_snd, gInf_fst]
  omega

/-- The lattice `L(M; (k_μ, κ_μ)_{μ ∈ Λ})`. -/
@[instance_reducible]
def gLattice (hD : IsGapData D) : Lattice (GLat D) :=
  { gPartialOrder hD with
    sup := gSup hD
    le_sup_left := le_gSup_left hD
    le_sup_right := le_gSup_right hD
    sup_le := fun _ _ _ => gSup_le hD
    inf := gInf
    inf_le_left := gInf_le_left
    inf_le_right := gInf_le_right
    le_inf := fun _ _ _ => le_gInf hD }

end Struct

open Struct

/-- `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` is a lattice. -/
theorem gapdata_lattice : stmt_gapdata_lattice := fun _ hD => ⟨gLattice hD, fun _ _ => Iff.rfl⟩

end FinInv
