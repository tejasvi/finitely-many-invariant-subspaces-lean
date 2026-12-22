import FinInv.Struct5

/-!
# Theorem 3.1, "only if", Step 4: a class of `θ` is a product of chains

* `upF t μ a` is the upper `μ`-cover of `a` (if any), `el t μ b j` the `j`-th element above `b` along `μ`-covers and
  `kk t μ b` the number of `μ`-covers above `b`; for `b` without a lower `μ`-cover the class of `b` under `θ_μ` is the
  chain `el t μ b 0 ⋖ ⋯ ⋖ el t μ b (kk t μ b)` (`th_el`).
* `cbot hA x = 0_m` is the least element of the class `m` of `x` under `θ`; it has no lower finite cover.
* `Phi hA x i = x(m, i) = 0_m ⊔ ⋁_μ x_{μ, i_μ}` (with `x_{μ, j} = el t μ 0_m j`). `phi_coord` is `eq:coord`:
  `x(m, i) θ^μ x_{μ, i_μ}`; `phi_le_iff`: `x(m, i) ≤ x(m, j)` iff `i ≤ j` coordinatewise; `phi_surj`: every element of
  the class `m` is some `x(m, i)`.
-/

namespace FinInv
namespace Struct

open ISP ISP.Gap

variable {L : Type*} [Lattice L] {t : L → L → WithTop ℂ}

/-! ### Chains of `μ`-covers -/

/-- The upper `μ`-cover of `a` if it exists, and `a` otherwise. -/
noncomputable def upF (t : L → L → WithTop ℂ) (μ : ℂ) (a : L) : L := by
  classical
  exact if h : ∃ c, IsMuCov t μ a c then Classical.choose h else a

lemma upF_spec {μ : ℂ} {a : L} (h : ∃ c, IsMuCov t μ a c) : IsMuCov t μ a (upF t μ a) := by
  classical
  unfold upF
  rw [dite_eq_left h]
  exact Classical.choose_spec h

lemma upF_of_not {μ : ℂ} {a : L} (h : ¬∃ c, IsMuCov t μ a c) : upF t μ a = a := by
  classical
  unfold upF
  rw [dite_eq_right h]

/-- `x_{μ, j}`: the `j`-th element above `b` along `μ`-covers. -/
noncomputable def el (t : L → L → WithTop ℂ) (μ : ℂ) (b : L) (j : ℕ) : L := (upF t μ)^[j] b

lemma el_zero (μ : ℂ) (b : L) : el t μ b 0 = b := rfl

lemma el_succ (μ : ℂ) (b : L) (j : ℕ) : el t μ b (j + 1) = upF t μ (el t μ b j) :=
  Function.iterate_succ_apply' _ _ _

lemma el_th (μ : ℂ) (b : L) (j : ℕ) : Th t μ b (el t μ b j) := by
  classical
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
    rw [el_succ]
    by_cases h : ∃ c, IsMuCov t μ (el t μ b j) c
    · exact ih.tail (Or.inl (upF_spec h))
    · rw [upF_of_not h]; exact ih

variable [Fintype L]

lemma exists_top_el (t : L → L → WithTop ℂ) (μ : ℂ) (b : L) : ∃ j, ¬∃ c, IsMuCov t μ (el t μ b j) c := by
  by_contra hno
  push Not at hno
  have hlt : ∀ j, el t μ b j < el t μ b (j + 1) := fun j => by
    rw [el_succ]
    obtain ⟨c, hc⟩ := hno j
    exact (upF_spec ⟨c, hc⟩).1.lt
  exact not_injective_infinite_finite _ (strictMono_nat_of_lt_succ hlt).injective

/-- The number of `μ`-covers above `b`. -/
noncomputable def kk (t : L → L → WithTop ℂ) (μ : ℂ) (b : L) : ℕ := by
  classical
  exact Nat.find (exists_top_el t μ b)

lemma kk_spec (μ : ℂ) (b : L) : ¬∃ c, IsMuCov t μ (el t μ b (kk t μ b)) c := by
  classical
  unfold kk
  exact Nat.find_spec (exists_top_el t μ b)

lemma el_cov {μ : ℂ} {b : L} {j : ℕ} (hj : j < kk t μ b) : IsMuCov t μ (el t μ b j) (el t μ b (j + 1)) := by
  classical
  have h : ∃ c, IsMuCov t μ (el t μ b j) c := by
    by_contra hno
    have := Nat.find_min (exists_top_el t μ b) (show j < Nat.find (exists_top_el t μ b) from hj)
    exact this hno
  rw [el_succ]
  exact upF_spec h

lemma el_lt {μ : ℂ} {b : L} {i j : ℕ} (hij : i < j) (hj : j ≤ kk t μ b) : el t μ b i < el t μ b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hc := (el_cov (show j < kk t μ b by omega)).1.lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact (ih h (by omega)).trans hc
    · rw [h]; exact hc

lemma el_le_iff {μ : ℂ} {b : L} {i j : ℕ} (hi : i ≤ kk t μ b) (hj : j ≤ kk t μ b) :
    el t μ b i ≤ el t μ b j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hij
    exact absurd h (not_le_of_gt (el_lt (by omega) hi))
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (el_lt h hj).le
    · rw [h]

lemma el_inj {μ : ℂ} {b : L} {i j : ℕ} (hi : i ≤ kk t μ b) (hj : j ≤ kk t μ b) (h : el t μ b i = el t μ b j) :
    i = j :=
  le_antisymm ((el_le_iff hi hj).1 h.le) ((el_le_iff hj hi).1 h.ge)

variable [BoundedOrder L]

omit [Fintype L] in
lemma upF_eq (hA : Admissible L t) {μ : ℂ} {a c : L} (h : IsMuCov t μ a c) : upF t μ a = c :=
  hA.2.2.1 μ a _ c (upF_spec ⟨c, h⟩) h

/-- For `b` without a lower `μ`-cover, the class of `b` under `θ_μ` is the chain `x_{μ, 0}, …, x_{μ, kk}`. -/
lemma th_el (hA : Admissible L t) {μ : ℂ} {b z : L} (hb : ¬∃ c, IsMuCov t μ c b) (h : Th t μ b z) :
    ∃ j ≤ kk t μ b, z = el t μ b j := by
  have h2 := (th_iff hA).1 h
  clear h
  rcases h2 with h | h
  · induction h with
    | refl => exact ⟨0, Nat.zero_le _, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨j, hj, rfl⟩ := ih
      have hjk : j < kk t μ b := by
        rcases hj.lt_or_eq with h | h
        · exact h
        · exact absurd (⟨z, hyz⟩ : ∃ c, IsMuCov t μ (el t μ b j) c) (by rw [h]; exact kk_spec μ b)
      exact ⟨j + 1, hjk, by rw [el_succ, upF_eq hA hyz]⟩
  · rcases Relation.ReflTransGen.cases_tail h with h0 | ⟨c, _, hcb⟩
    · exact ⟨0, Nat.zero_le _, h0.symm⟩
    · exact absurd ⟨c, hcb⟩ hb

/-! ### The least element of a class of `θ` -/

lemma exists_cbot (hA : Admissible L t) (x : L) : ∃ b, ThA t b x ∧ ∀ z, ThA t z x → b ≤ z := by
  obtain ⟨b, hb, hmin⟩ := exists_minimal_of_wellFoundedLT (fun z => ThA t z x) ⟨x, Relation.ReflTransGen.refl⟩
  refine ⟨b, hb, fun z hz => ?_⟩
  have hc := thA_cong hA
  have hbz : ThA t (b ⊓ z) x := by
    have := latCong_inf hc hb hz
    rwa [inf_idem] at this
  exact (hmin hbz inf_le_left).trans inf_le_right

/-- `0_m`: the least element of the class `m` of `x` under `θ`. -/
noncomputable def cbot (hA : Admissible L t) (x : L) : L := Classical.choose (exists_cbot hA x)

lemma cbot_rel (hA : Admissible L t) (x : L) : ThA t (cbot hA x) x := (Classical.choose_spec (exists_cbot hA x)).1

lemma cbot_le (hA : Admissible L t) {x z : L} (h : ThA t z x) : cbot hA x ≤ z :=
  (Classical.choose_spec (exists_cbot hA x)).2 z h

lemma cbot_eq (hA : Admissible L t) {x y : L} (h : ThA t x y) : cbot hA x = cbot hA y := by
  have hc := thA_cong hA
  refine le_antisymm (cbot_le hA (hc.1.trans (cbot_rel hA y) (hc.1.symm h)))
    (cbot_le hA (hc.1.trans (cbot_rel hA x) h))

lemma cbot_nolow (hA : Admissible L t) (x : L) (μ : ℂ) : ¬∃ c, IsMuCov t μ c (cbot hA x) := by
  rintro ⟨c, hc⟩
  have hrel : ThA t c x := (thA_cong hA).1.trans (th_sub_thA (th_single μ (Or.inl hc))) (cbot_rel hA x)
  exact absurd (cbot_le hA hrel) (not_le_of_gt hc.1.lt)

/-! ### `x(m, i)` -/

/-- `x(m, i) = 0_m ⊔ ⋁_{μ ∈ Λ} x_{μ, i_μ}` for the class `m` of `x`. -/
noncomputable def Phi (hA : Admissible L t) (x : L) (i : labs t → ℕ) : L :=
  cbot hA x ⊔ Finset.univ.sup (fun ν : labs t => el t ν.1 (cbot hA x) (i ν))

/-- `i` lies in the box `∏_μ [0, k_μ(m)]`. -/
def InBox (hA : Admissible L t) (x : L) (i : labs t → ℕ) : Prop := ∀ ν : labs t, i ν ≤ kk t ν.1 (cbot hA x)

omit [Fintype L] in
lemma sup_cong {θ : L → L → Prop} (hθ : IsLatCong θ) {ι : Type*} (s : Finset ι) {g g' : ι → L}
    (h : ∀ ν ∈ s, θ (g ν) (g' ν)) : θ (s.sup g) (s.sup g') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hθ.1.refl _
  | @insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact latCong_sup hθ (h a (Finset.mem_insert_self a s)) (ih fun ν hν => h ν (Finset.mem_insert_of_mem hν))

lemma phi_rel (hA : Admissible L t) (x : L) (i : labs t → ℕ) : ThA t (Phi hA x i) x := by
  have hc := thA_cong hA
  have h1 : ThA t (Finset.univ.sup (fun ν : labs t => el t ν.1 (cbot hA x) (i ν)))
      (Finset.univ.sup (fun _ : labs t => cbot hA x)) :=
    sup_cong hc _ fun ν _ => hc.1.symm (th_sub_thA (el_th ν.1 (cbot hA x) (i ν)))
  have h2 := latCong_sup hc (hc.1.refl (cbot hA x)) h1
  have h3 : cbot hA x ⊔ Finset.univ.sup (fun _ : labs t => cbot hA x) = cbot hA x :=
    sup_eq_left.mpr (Finset.sup_le fun _ _ => le_rfl)
  rw [h3] at h2
  exact hc.1.trans h2 (cbot_rel hA x)

lemma cbot_le_el (hA : Admissible L t) (x : L) (μ : ℂ) (j : ℕ) : cbot hA x ≤ el t μ (cbot hA x) j :=
  cbot_le hA ((thA_cong hA).1.trans (th_sub_thA ((th_cong hA μ).1.symm (el_th μ (cbot hA x) j)))
    (cbot_rel hA x))

/-- `eq:coord`: `x(m, i) θ^μ x_{μ, i_μ}`. -/
lemma phi_coord (hA : Admissible L t) (x : L) (i : labs t → ℕ) (μ : labs t) :
    Thc t μ.1 (Phi hA x i) (el t μ.1 (cbot hA x) (i μ)) := by
  classical
  have hc := thc_cong hA μ.1
  have h1 : Thc t μ.1 (Finset.univ.sup (fun ν : labs t => el t ν.1 (cbot hA x) (i ν)))
      (Finset.univ.sup (fun ν : labs t => if ν = μ then el t μ.1 (cbot hA x) (i μ) else cbot hA x)) := by
    refine sup_cong hc _ fun ν _ => ?_
    by_cases hν : ν = μ
    · rw [ite_eq_left hν, hν]
      all_goals exact hc.1.refl _
    · rw [ite_eq_right hν]
      exact th_sub_thc (fun h => hν (Subtype.ext h)) ((th_cong hA ν.1).1.symm (el_th ν.1 (cbot hA x) (i ν)))
  have h2 := latCong_sup hc (hc.1.refl (cbot hA x)) h1
  have h3 : cbot hA x ⊔ Finset.univ.sup (fun ν : labs t => if ν = μ then el t μ.1 (cbot hA x) (i μ) else cbot hA x)
      = el t μ.1 (cbot hA x) (i μ) := by
    refine le_antisymm (sup_le (cbot_le_el hA x μ.1 _) (Finset.sup_le fun ν _ => ?_)) ?_
    · by_cases hν : ν = μ
      · rw [ite_eq_left hν]
      · rw [ite_eq_right hν]
        exact cbot_le_el hA x μ.1 _
    · refine le_sup_of_le_right (le_trans ?_ (Finset.le_sup
        (f := fun ν : labs t => if ν = μ then el t μ.1 (cbot hA x) (i μ) else cbot hA x) (Finset.mem_univ μ)))
      rw [ite_eq_left rfl]
  rw [h3] at h2
  exact h2

lemma el_mono (hA : Admissible L t) (x : L) {μ : ℂ} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ kk t μ (cbot hA x)) :
    el t μ (cbot hA x) i ≤ el t μ (cbot hA x) j :=
  (el_le_iff (hij.trans hj) hj).2 hij

/-- `x(m, i) ≤ x(m, j)` iff `i ≤ j` coordinatewise. -/
lemma phi_le_iff (hA : Admissible L t) (x : L) {i j : labs t → ℕ} (hi : InBox hA x i) (hj : InBox hA x j) :
    Phi hA x i ≤ Phi hA x j ↔ ∀ μ, i μ ≤ j μ := by
  constructor
  · intro h μ
    have hc := thc_cong hA μ.1
    have hct := th_cong hA μ.1
    have e1 := latCong_sup hc (phi_coord hA x i μ) (phi_coord hA x j μ)
    rw [sup_eq_right.mpr h] at e1
    have e2 : Thc t μ.1 (el t μ.1 (cbot hA x) (i μ) ⊔ el t μ.1 (cbot hA x) (j μ)) (el t μ.1 (cbot hA x) (j μ)) :=
      hc.1.trans (hc.1.symm e1) (phi_coord hA x j μ)
    have e3 : Th t μ.1 (el t μ.1 (cbot hA x) (i μ) ⊔ el t μ.1 (cbot hA x) (j μ)) (el t μ.1 (cbot hA x) (j μ)) := by
      have a1 := hct.1.symm (el_th μ.1 (cbot hA x) (i μ))
      have a2 := hct.1.symm (el_th μ.1 (cbot hA x) (j μ))
      have := latCong_sup hct a1 a2
      rw [sup_idem] at this
      exact hct.1.trans this (hct.1.symm a2)
    have e4 := thc_inter hA e3 e2
    exact (el_le_iff (hi μ) (hj μ)).1 (sup_eq_right.mp e4)
  · intro h
    unfold Phi
    refine sup_le_sup_left (Finset.sup_le fun ν _ => le_trans ?_ (Finset.le_sup (Finset.mem_univ ν))) _
    exact el_mono hA x (h ν) (hj ν)

lemma phi_inj (hA : Admissible L t) (x : L) {i j : labs t → ℕ} (hi : InBox hA x i) (hj : InBox hA x j)
    (h : Phi hA x i = Phi hA x j) : i = j :=
  funext fun μ => le_antisymm ((phi_le_iff hA x hi hj).1 h.le μ) ((phi_le_iff hA x hj hi).1 h.ge μ)

omit [BoundedOrder L] in
lemma thA_eq_of_empty (hΛ : labs t = ∅) {a b : L} (h : ThA t a b) : a = b :=
  rtg_eq_of_false (fun _ _ ⟨ν, hν⟩ => by
    have := mstep_mem hν
    rw [hΛ] at this
    simp at this) h

/-- Every element of the class `m` is some `x(m, i)`. -/
lemma phi_surj (hA : Admissible L t) {x z : L} (hz : ThA t z x) : ∃ i, InBox hA x i ∧ Phi hA x i = z := by
  classical
  have hc := thA_cong hA
  have hbz : ThA t (cbot hA x) z := hc.1.trans (cbot_rel hA x) (hc.1.symm hz)
  have hex : ∀ μ : labs t, ∃ j ≤ kk t μ.1 (cbot hA x), Thc t μ.1 (el t μ.1 (cbot hA x) j) z := by
    intro μ
    obtain ⟨c, hbc, hcz⟩ := thA_sub hA μ.1 hbz
    obtain ⟨j, hj, rfl⟩ := th_el hA (cbot_nolow hA x μ.1) hbc
    exact ⟨j, hj, hcz⟩
  choose i hi hiz using hex
  refine ⟨i, hi, ?_⟩
  by_cases hΛ : (labs t).Nonempty
  · exact inter_thc hA hΛ fun μ hμ => (thc_cong hA μ).1.trans (phi_coord hA x i ⟨μ, hμ⟩) (hiz ⟨μ, hμ⟩)
  · have hΛ' : labs t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΛ
    have hb : cbot hA x = z := thA_eq_of_empty hΛ' hbz
    have hsup : Finset.univ.sup (fun ν : labs t => el t ν.1 (cbot hA x) (i ν)) = ⊥ := by
      have : (Finset.univ : Finset (labs t)) = ∅ := by
        rw [Finset.univ_eq_empty_iff]
        exact ⟨fun ν => by
          have h0 : ν.1 ∈ (∅ : Finset ℂ) := hΛ' ▸ ν.2
          simp at h0⟩
      rw [this, Finset.sup_empty]
    unfold Phi
    rw [hsup, sup_bot_eq, hb]

end Struct
end FinInv
