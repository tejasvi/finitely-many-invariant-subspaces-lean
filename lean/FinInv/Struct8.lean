import FinInv.Struct7
import ISP.DoubDual

/-!
# Theorem 3.1, "only if", Step 6, and Theorem 3.1

Let `t` be an admissible labelling of a finite lattice `L`.
* `theData hA`: the gap data on `M = L/θ` (with `k_μ(m) = kk t μ 0_m` and `κ_μ(m, m') = kap t μ 0_m 0_{m'}`), which
  satisfy `eq:gapdatum` by Step 5 (`theData_isGapData`); `M` has at least two elements by (L1) and Step 3
  (`card_two`).
* `coord hA x`: the coordinates of `x` in its class, `x = x(m, coord x)` (Step 4).
* Step 6 (`le_iff_coord`): `x ≤ y` iff `[x] ≤ [y]` and `i_μ − κ_μ ≤ j_μ` for all `μ`, since
  `x(m, i) ⊔ 0_{m'} = x(m', i − κ)` (`join_cbot`). Hence `x ↦ ([x], coord x)` is an order isomorphism
  `L ≃o L(M; (k_μ, κ_μ)_{μ ∈ Λ})` (`eIso`), and it carries the labels by Steps 3 and 4 (`cov_coord`, `isGLatIso`).
* `thm_structure_onlyif`, and `thm_structure : stmt_thm_structure` with `thm_structure_if`.
-/

namespace FinInv
namespace Struct

open ISP ISP.Gap

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {t : L → L → WithTop ℂ}

/-- The gap data of an admissible labelling, on `M = L/θ`. -/
noncomputable def theData (hA : Admissible L t) : GapData where
  M := QLat (thA_cong hA)
  instLat := qLattice (thA_cong hA)
  instBO := qBoundedOrder (thA_cong hA)
  instFin := qFintype (thA_cong hA)
  Λ := labs t
  k := fun μ => Quotient.lift (fun x => kk t μ (cbot hA x)) (fun _ _ h => by rw [cbot_eq hA h])
  κ := fun μ => Quotient.lift₂ (fun x y => kap t μ (cbot hA x) (cbot hA y))
    (fun _ _ _ _ h1 h2 => by rw [cbot_eq hA h1, cbot_eq hA h2])

lemma qmk_surj' (hA : Admissible L t) (m : (theData hA).M) : ∃ x, qmk (thA_cong hA) x = m :=
  Quotient.exists_rep (s := latSetoid (thA_cong hA)) m

lemma theData_le_iff (hA : Admissible L t) (x y : L) :
    @LE.le (theData hA).M _ (qmk (thA_cong hA) x) (qmk (thA_cong hA) y) ↔ ThA t (x ⊔ y) y :=
  qmk_le_iff (thA_cong hA)

theorem theData_isGapData (hA : Admissible L t) : IsGapData (theData hA) := by
  intro μ _
  refine ⟨fun m => ?_, fun m m' hlt => ?_, fun m m' m'' h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := qmk_surj' hA m
    exact kap_self μ (cbot hA x)
  · obtain ⟨x, rfl⟩ := qmk_surj' hA m
    obtain ⟨y, rfl⟩ := qmk_surj' hA m'
    have hbb := cbot_mono hA ((theData_le_iff hA x y).1 hlt.le)
    exact ⟨k_sub_le_kap hA (μ := μ) hbb, kap_le μ _ _⟩
  · obtain ⟨x, rfl⟩ := qmk_surj' hA m
    obtain ⟨y, rfl⟩ := qmk_surj' hA m'
    obtain ⟨z, rfl⟩ := qmk_surj' hA m''
    exact kap_trans hA (cbot_mono hA ((theData_le_iff hA x y).1 h1.le))
      (cbot_mono hA ((theData_le_iff hA y z).1 h2.le))

/-- `M = L/θ` has at least two elements. -/
lemma card_two (hA : Admissible L t) : 2 ≤ Fintype.card (theData hA).M := by
  have hne : qmk (thA_cong hA) (⊥ : L) ≠ qmk (thA_cong hA) ⊤ := by
    intro h
    have hθ : ThA t ⊥ ⊤ := (qmk_eq_iff (thA_cong hA)).1 h
    obtain ⟨n, c, hc⟩ := ISP.DoubThm.exists_maxChain (bot_le : (⊥ : L) ≤ ⊤)
    obtain ⟨i, hi, hti⟩ := hA.1 n c hc
    have hcv := thA_cong hA
    have hci : ∀ j, ThA t ⊥ (c j) := fun j => rel_convex hcv hθ bot_le le_top
    obtain ⟨μ, hμ⟩ := fin_of_thA hA (hcv.1.trans (hcv.1.symm (hci i)) (hci (i + 1))) (hc.2.2 i hi)
    rw [hμ.2] at hti
    exact WithTop.coe_ne_top hti
  exact Fintype.one_lt_card_iff.2 ⟨_, _, hne⟩

/-! ### Coordinates -/

lemma coord_ex (hA : Admissible L t) (z : L) : ∃ i, InBox hA z i ∧ Phi hA z i = z :=
  phi_surj hA Relation.ReflTransGen.refl

/-- The coordinates of `z` in its class: `z = x(m, coord z)`. -/
noncomputable def coord (hA : Admissible L t) (z : L) : labs t → ℕ := Classical.choose (coord_ex hA z)

lemma coord_box (hA : Admissible L t) (z : L) : InBox hA z (coord hA z) := (Classical.choose_spec (coord_ex hA z)).1

lemma phi_coord_eq (hA : Admissible L t) (z : L) : Phi hA z (coord hA z) = z :=
  (Classical.choose_spec (coord_ex hA z)).2

lemma phi_congr (hA : Admissible L t) {x y : L} (h : ThA t x y) (i : labs t → ℕ) : Phi hA x i = Phi hA y i := by
  unfold Phi
  rw [cbot_eq hA h]

lemma inbox_congr (hA : Admissible L t) {x y : L} (h : ThA t x y) {i : labs t → ℕ} :
    InBox hA x i ↔ InBox hA y i := by
  unfold InBox
  rw [cbot_eq hA h]

omit [Fintype L] in
/-- `(b ⊔ ⋁ g) ⊔ b' = b' ⊔ ⋁ (g ⊔ b')` for `b ≤ b'`. -/
lemma sup_shift {ι : Type*} (s : Finset ι) (g : ι → L) {b b' : L} (hbb : b ≤ b') :
    (b ⊔ s.sup g) ⊔ b' = b' ⊔ s.sup (fun ν => g ν ⊔ b') := by
  apply le_antisymm
  · refine sup_le (sup_le (hbb.trans le_sup_left) (Finset.sup_le fun ν hν => ?_)) le_sup_left
    exact le_sup_left.trans ((Finset.le_sup (f := fun ν => g ν ⊔ b') hν).trans le_sup_right)
  · refine sup_le le_sup_right (Finset.sup_le fun ν hν => sup_le ?_ le_sup_right)
    exact (Finset.le_sup hν).trans (le_sup_right.trans le_sup_left)

/-- `x(m, i) ⊔ 0_{m'} = x(m', i − κ(m, m'))` for `m ≤ m'`. -/
lemma join_cbot (hA : Admissible L t) {x y : L} (h : ThA t (x ⊔ y) y) :
    x ⊔ cbot hA y = Phi hA y (fun μ => coord hA x μ - kap t μ.1 (cbot hA x) (cbot hA y)) ∧
      InBox hA y (fun μ => coord hA x μ - kap t μ.1 (cbot hA x) (cbot hA y)) := by
  have hbb := cbot_mono hA h
  refine ⟨?_, fun μ => (f_eq hA hbb (coord_box hA x μ)).2⟩
  have key : ∀ w, w = Phi hA x (coord hA x) →
      w ⊔ cbot hA y = Phi hA y (fun μ => coord hA x μ - kap t μ.1 (cbot hA x) (cbot hA y)) := by
    intro w hw
    rw [hw]
    unfold Phi
    rw [sup_shift _ _ hbb]
    congr 1
    exact Finset.sup_congr rfl fun ν _ => (f_eq hA hbb (coord_box hA x ν)).1
  exact key x (phi_coord_eq hA x).symm

/-- Step 6: `x ≤ y` iff `[x] ≤ [y]` and `i_μ ≤ κ_μ([x], [y]) + j_μ` for all `μ`. -/
lemma le_iff_coord (hA : Admissible L t) (x y : L) :
    x ≤ y ↔ ThA t (x ⊔ y) y ∧ ∀ μ : labs t, coord hA x μ ≤ kap t μ.1 (cbot hA x) (cbot hA y) + coord hA y μ := by
  constructor
  · intro hxy
    have h : ThA t (x ⊔ y) y := by rw [sup_eq_right.mpr hxy]; exact Relation.ReflTransGen.refl
    refine ⟨h, fun μ => ?_⟩
    obtain ⟨e1, e2⟩ := join_cbot hA h
    have hle : x ⊔ cbot hA y ≤ y := sup_le hxy (cbot_le hA Relation.ReflTransGen.refl)
    rw [e1] at hle
    have := (phi_le_iff hA y e2 (coord_box hA y)).1 (hle.trans (phi_coord_eq hA y).symm.le) μ
    have h' : coord hA x μ - kap t μ.1 (cbot hA x) (cbot hA y) ≤ coord hA y μ := this
    omega
  · rintro ⟨h, hμ⟩
    obtain ⟨e1, e2⟩ := join_cbot hA h
    have hle : Phi hA y (fun μ => coord hA x μ - kap t μ.1 (cbot hA x) (cbot hA y)) ≤ Phi hA y (coord hA y) :=
      (phi_le_iff hA y e2 (coord_box hA y)).2 fun μ => by
        show coord hA x μ - kap t μ.1 (cbot hA x) (cbot hA y) ≤ coord hA y μ
        have := hμ μ
        omega
    have hxle : x ⊔ cbot hA y ≤ y := by
      rw [e1]
      exact hle.trans (phi_coord_eq hA y).le
    exact le_sup_left.trans hxle

/-! ### The isomorphism -/

/-- `x ↦ ([x], coord x)`. -/
noncomputable def E (hA : Admissible L t) (x : L) : GLat (theData hA) :=
  ⟨(qmk (thA_cong hA) x, coord hA x), fun μ => coord_box hA x μ⟩

lemma E_le_iff (hA : Admissible L t) (x y : L) : E hA x ≤ E hA y ↔ x ≤ y := by
  rw [le_iff_coord hA x y]
  show (_ ≤ _ ∧ _) ↔ _
  exact and_congr (theData_le_iff hA x y) Iff.rfl

lemma E_surj (hA : Admissible L t) : Function.Surjective (E hA) := by
  rintro ⟨⟨m, i⟩, hi⟩
  obtain ⟨x, rfl⟩ := qmk_surj' hA m
  have hbox : InBox hA x i := hi
  have hθ := phi_rel hA x i
  refine ⟨Phi hA x i, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (qmk_eq_iff (thA_cong hA)).2 hθ
  · have h1 : Phi hA x (coord hA (Phi hA x i)) = Phi hA x i := by
      rw [← phi_congr hA hθ (coord hA (Phi hA x i))]
      exact phi_coord_eq hA _
    exact phi_inj hA x ((inbox_congr hA hθ).1 (coord_box hA _)) hbox h1

/-- The order isomorphism `L ≃o L(M; (k_μ, κ_μ)_{μ ∈ Λ})`, `x ↦ ([x], coord x)`. -/
noncomputable def eIso (hA : Admissible L t) : L ≃o GLat (theData hA) where
  toEquiv := Equiv.ofBijective (E hA)
    ⟨fun x y h => le_antisymm ((E_le_iff hA x y).1 (by rw [h]; exact gLE_refl _))
      ((E_le_iff hA y x).1 (by rw [h]; exact gLE_refl _)), E_surj hA⟩
  map_rel_iff' := fun {a b} => E_le_iff hA a b

/-- The coordinates of the two elements of a `μ`-cover (Steps 3 and 4). -/
lemma cov_coord (hA : Admissible L t) {μ : ℂ} {x y : L} (h : IsMuCov t μ x y) :
    ∃ hμ : μ ∈ labs t, qmk (thA_cong hA) x = qmk (thA_cong hA) y ∧
      coord hA y ⟨μ, hμ⟩ = coord hA x ⟨μ, hμ⟩ + 1 ∧ ∀ ν, ν ≠ ⟨μ, hμ⟩ → coord hA y ν = coord hA x ν := by
  classical
  have hμ : μ ∈ labs t := mem_labs.2 ⟨x, y, h⟩
  have hth : Th t μ x y := th_single μ (Or.inl h)
  have hθ : ThA t x y := th_sub_thA hth
  have hix := phi_coord_eq hA x
  have hjy0 := phi_coord_eq hA y
  have hibox := coord_box hA x
  have hjbox0 := coord_box hA y
  generalize coord hA x = i at hix hibox ⊢
  generalize coord hA y = j at hjy0 hjbox0 ⊢
  have hjy : Phi hA x j = y := (phi_congr hA hθ j).trans hjy0
  have hjbox : InBox hA x j := (inbox_congr hA hθ).2 hjbox0
  have hij : ∀ ν, i ν ≤ j ν := (phi_le_iff hA x hibox hjbox).1 (by rw [hix, hjy]; exact h.1.le)
  have hoth : ∀ ν, ν ≠ ⟨μ, hμ⟩ → j ν = i ν := by
    intro ν hν
    have hne : μ ≠ ν.1 := fun he => hν (Subtype.ext he.symm)
    have h1 : Thc t ν.1 x y := th_sub_thc hne hth
    have a1 := phi_coord hA x i ν
    have a2 := phi_coord hA x j ν
    rw [hix] at a1
    rw [hjy] at a2
    have hc := thc_cong hA ν.1
    have e1 : Thc t ν.1 (el t ν.1 (cbot hA x) (i ν)) (el t ν.1 (cbot hA x) (j ν)) :=
      hc.1.trans (hc.1.symm a1) (hc.1.trans h1 a2)
    have hct := th_cong hA ν.1
    have e2 : Th t ν.1 (el t ν.1 (cbot hA x) (i ν)) (el t ν.1 (cbot hA x) (j ν)) :=
      hct.1.trans (hct.1.symm (el_th ν.1 _ _)) (el_th ν.1 _ _)
    exact (el_inj (hibox ν) (hjbox ν) (thc_inter hA e2 e1)).symm
  have hlt : i ⟨μ, hμ⟩ < j ⟨μ, hμ⟩ := by
    rcases (hij ⟨μ, hμ⟩).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hij' : i = j := funext fun ν => by
        by_cases hν : ν = ⟨μ, hμ⟩
        · rw [hν]; exact h'
        · exact (hoth ν hν).symm
      exact h.1.lt.ne (hix.symm.trans (by rw [hij']; exact hjy))
  refine ⟨hμ, (qmk_eq_iff (thA_cong hA)).2 hθ, ?_, hoth⟩
  let i' : labs t → ℕ := Function.update i ⟨μ, hμ⟩ (i ⟨μ, hμ⟩ + 1)
  have hi'j : ∀ ν, i' ν ≤ j ν := fun ν => by
    by_cases hν : ν = ⟨μ, hμ⟩
    · rw [hν]; simp only [i', Function.update_self]; omega
    · simp only [i', Function.update_of_ne hν]; exact hij ν
  have hi'box : InBox hA x i' := fun ν => (hi'j ν).trans (hjbox ν)
  have hle1 : x ≤ Phi hA x i' := by
    refine (le_of_eq hix.symm).trans ((phi_le_iff hA x hibox hi'box).2 fun ν => ?_)
    by_cases hν : ν = ⟨μ, hμ⟩
    · rw [hν]; simp only [i', Function.update_self]; omega
    · simp only [i', Function.update_of_ne hν, le_refl]
  have hne1 : x ≠ Phi hA x i' := by
    intro he
    have := phi_inj hA x hibox hi'box (hix.trans he)
    have h2 := congrFun this ⟨μ, hμ⟩
    simp only [i', Function.update_self] at h2
    omega
  have hle2 : Phi hA x i' ≤ y := by
    rw [← hjy]
    exact (phi_le_iff hA x hi'box hjbox).2 hi'j
  have heq : Phi hA x i' = y := by
    rcases h.1.eq_or_eq hle1 hle2 with h' | h'
    · exact absurd h'.symm hne1
    · exact h'
  have hji : i' = j := phi_inj hA x hi'box hjbox (heq.trans hjy.symm)
  have := congrFun hji ⟨μ, hμ⟩
  simp only [i', Function.update_self] at this
  omega

lemma isGLatIso (hA : Admissible L t) : IsGLatIso L t (theData hA) (eIso hA) := by
  intro x y hxy μ
  constructor
  · intro ht
    obtain ⟨hμ, hq, h1, h2⟩ := cov_coord hA ⟨hxy, ht⟩
    exact ⟨hμ, hq, h1, h2⟩
  · rintro ⟨hμ, hq, h1, -⟩
    have hθ : ThA t x y := (qmk_eq_iff (thA_cong hA)).1 hq
    obtain ⟨ν, hν⟩ := fin_of_thA hA hθ hxy
    obtain ⟨hν', -, -, g2⟩ := cov_coord hA hν
    by_cases hνμ : ν = μ
    · rw [← hνμ]; exact hν.2
    · exfalso
      have g := g2 ⟨μ, hμ⟩ (fun he => hνμ (congrArg Subtype.val he).symm)
      have h1' : coord hA y ⟨μ, hμ⟩ = coord hA x ⟨μ, hμ⟩ + 1 := h1
      omega

end Struct

open Struct

/-- **Theorem 3.1** (`thm:structure`), "only if". -/
theorem thm_structure_onlyif (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ)
    (hA : Admissible L t) :
    ∃ D : GapData, 2 ≤ Fintype.card D.M ∧ IsGapData D ∧
      (↑D.Λ : Set ℂ) = {μ : ℂ | ∃ x y : L, x ⋖ y ∧ t x y = (μ : WithTop ℂ)} ∧
      ∃ e : L ≃o GLat D, IsGLatIso L t D e :=
  ⟨theData hA, card_two hA, theData_isGapData hA, Set.ext fun _ => mem_labs, eIso hA, isGLatIso hA⟩

/-- **Theorem 3.1** (`thm:structure`). -/
theorem thm_structure : stmt_thm_structure := fun L _ _ _ t =>
  ⟨thm_structure_onlyif L t, thm_structure_if L t⟩

end FinInv
