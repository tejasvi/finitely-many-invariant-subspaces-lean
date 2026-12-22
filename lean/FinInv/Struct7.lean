import FinInv.Struct6

/-!
# Theorem 3.1, "only if", Step 5: different classes, and the gap data

Let `m ≤ m'` be classes of `θ`; their least elements satisfy `0_m ≤ 0_{m'}` (`cbot_mono`). For `b ≤ b'` and `μ ∈ ℂ` put
`f(i) = x_{μ, i} ⊔ b'` (`x_{μ, i} = el t μ b i`). By (L2) consecutive values are equal or form a `μ`-cover, and by
(L2) and (L3) once `f` increases it keeps increasing (`f_keeps`). With `κ_μ(b, b') = max {i : x_{μ, i} ≤ b'}` (`kap`,
so `x_{μ, i} ≤ b' ↔ i ≤ κ_μ(b, b')`) this gives `f(i) = y_{μ, i − κ_μ(b, b')}` with `y_{μ, j} = el t μ b' j`
(`f_eq`). Hence `κ_μ(b, b) = 0`, `k_μ(b) − k_μ(b') ≤ κ_μ(b, b') ≤ k_μ(b)` and, for `b ≤ b' ≤ b''`,
`κ_μ(b, b'') = min(k_μ(b), κ_μ(b, b') + κ_μ(b', b''))` (`kap_self`, `kap_le`, `k_sub_le_kap`, `kap_trans`).
-/

namespace FinInv
namespace Struct

open ISP ISP.Gap

variable {L : Type*} [Lattice L] [Fintype L] {t : L → L → WithTop ℂ}

/-- `κ_μ(b, b') = max {i ≤ k_μ(b) : x_{μ, i} ≤ b'}`. -/
noncomputable def kap (t : L → L → WithTop ℂ) (μ : ℂ) (b b' : L) : ℕ := by
  classical
  exact Nat.findGreatest (fun i => el t μ b i ≤ b') (kk t μ b)

lemma kap_le (μ : ℂ) (b b' : L) : kap t μ b b' ≤ kk t μ b := by
  classical
  unfold kap
  exact Nat.findGreatest_le _

lemma kap_iff {μ : ℂ} {b b' : L} (hbb : b ≤ b') {i : ℕ} (hi : i ≤ kk t μ b) :
    el t μ b i ≤ b' ↔ i ≤ kap t μ b b' := by
  classical
  constructor
  · intro h
    unfold kap
    exact Nat.le_findGreatest hi h
  · intro h
    have hspec : el t μ b (kap t μ b b') ≤ b' := by
      unfold kap
      exact Nat.findGreatest_spec (P := fun i => el t μ b i ≤ b') (Nat.zero_le _) hbb
    exact ((el_le_iff hi (kap_le μ b b')).2 h).trans hspec

lemma kap_self (μ : ℂ) (b : L) : kap t μ b b = 0 := by
  by_contra hne
  have h1 : 0 < kap t μ b b := Nat.pos_of_ne_zero hne
  have h2 : el t μ b (kap t μ b b) ≤ b := (kap_iff (t := t) le_rfl (kap_le (t := t) μ b b)).2 le_rfl
  exact absurd h2 (not_le_of_gt (el_lt (t := t) h1 (kap_le (t := t) μ b b)))

variable [BoundedOrder L]

/-- If the class of `x` is below that of `y`, then `0_{[x]} ≤ 0_{[y]}`. -/
lemma cbot_mono (hA : Admissible L t) {x y : L} (h : ThA t (x ⊔ y) y) : cbot hA x ≤ cbot hA y := by
  have hc := thA_cong hA
  have h1 : ThA t x (y ⊓ x) := by
    have := latCong_inf hc h (hc.1.refl x)
    rwa [inf_comm (x ⊔ y) x, inf_sup_self] at this
  have h2 : ThA t (cbot hA x ⊓ cbot hA y) (x ⊓ y) := latCong_inf hc (cbot_rel hA x) (cbot_rel hA y)
  rw [inf_comm x y] at h2
  have h3 := cbot_le hA (hc.1.trans h2 (hc.1.symm h1))
  exact h3.trans inf_le_right

section Step5

variable (hA : Admissible L t) {μ : ℂ} {b b' : L}

include hA in
/-- Once `f` increases, it keeps increasing. -/
lemma f_keeps {i : ℕ} (hi : i + 2 ≤ kk t μ b) (hne : el t μ b (i + 1) ⊔ b' ≠ el t μ b i ⊔ b') :
    el t μ b (i + 2) ⊔ b' ≠ el t μ b (i + 1) ⊔ b' := by
  intro heq
  have c1 : IsMuCov t μ (el t μ b i) (el t μ b (i + 1)) := el_cov (by omega)
  have c2 : IsMuCov t μ (el t μ b (i + 1)) (el t μ b (i + 2)) := el_cov (by omega)
  have hyy : IsMuCov t μ (el t μ b i ⊔ b') (el t μ b (i + 1) ⊔ b') := (hA.2.1 μ _ _ b' c1).1 (Ne.symm hne)
  have hx2 : el t μ b (i + 2) ≤ el t μ b (i + 1) ⊔ b' := le_sup_left.trans heq.le
  have hx1 : ¬ el t μ b (i + 1) ≤ el t μ b i ⊔ b' := by
    intro hle
    have : el t μ b (i + 1) ⊔ b' ≤ el t μ b i ⊔ b' := sup_le hle le_sup_right
    exact hne (le_antisymm this (sup_le_sup_right c1.1.le b'))
  have hmeet := (hA.2.1 μ _ _ (el t μ b (i + 2)) hyy).2
  rw [inf_eq_right.mpr hx2] at hmeet
  have hne2 : (el t μ b i ⊔ b') ⊓ el t μ b (i + 2) ≠ el t μ b (i + 2) := by
    intro he
    exact hx1 (c2.1.le.trans (he.symm.le.trans inf_le_left))
  have heq2 := hA.2.2.2.1 μ _ _ _ (hmeet hne2) c2
  exact hx1 (heq2.symm.le.trans inf_le_left)

include hA in
/-- `x_{μ, i} ⊔ b' = y_{μ, i − κ}` for `i ≤ k_μ(b)`. -/
lemma f_eq (hbb : b ≤ b') {i : ℕ} (hi : i ≤ kk t μ b) :
    el t μ b i ⊔ b' = el t μ b' (i - kap t μ b b') ∧ i - kap t μ b b' ≤ kk t μ b' := by
  have hinc : ∀ j, kap t μ b b' < j + 1 → j + 1 ≤ kk t μ b → el t μ b (j + 1) ⊔ b' ≠ el t μ b j ⊔ b' := by
    intro j
    induction j with
    | zero =>
      intro h1 h2 he
      rw [el_zero, sup_eq_right.mpr hbb] at he
      have := (kap_iff hbb h2).1 (le_sup_left.trans he.le)
      omega
    | succ j ih =>
      intro h1 h2
      by_cases hj : kap t μ b b' < j + 1
      · exact f_keeps hA (by omega) (ih hj (by omega))
      · intro he
        have h0 : el t μ b (j + 1) ⊔ b' = b' := sup_eq_right.mpr ((kap_iff hbb (by omega)).2 (by omega))
        rw [h0] at he
        have := (kap_iff hbb h2).1 (le_sup_left.trans he.le)
        omega
  induction i with
  | zero =>
    refine ⟨?_, by rw [Nat.zero_sub]; exact Nat.zero_le _⟩
    rw [Nat.zero_sub, el_zero, el_zero]
    exact sup_eq_right.mpr hbb
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    by_cases hj : kap t μ b b' < j + 1
    · have hne := hinc j hj hi
      have hcov : IsMuCov t μ (el t μ b j ⊔ b') (el t μ b (j + 1) ⊔ b') :=
        (hA.2.1 μ _ _ b' (el_cov (by omega))).1 (Ne.symm hne)
      rw [ih1] at hcov
      have hlt : j - kap t μ b b' < kk t μ b' := by
        rcases ih2.lt_or_eq with h' | h'
        · exact h'
        · exact absurd (⟨_, hcov⟩ : ∃ c, IsMuCov t μ (el t μ b' (j - kap t μ b b')) c)
            (by rw [h']; exact kk_spec μ b')
      have hsub : j + 1 - kap t μ b b' = j - kap t μ b b' + 1 := by omega
      refine ⟨?_, by omega⟩
      rw [hsub, el_succ μ b' (j - kap t μ b b'), upF_eq hA hcov]
    · have hle : el t μ b (j + 1) ≤ b' := (kap_iff hbb hi).2 (by omega)
      refine ⟨?_, by omega⟩
      rw [show j + 1 - kap t μ b b' = 0 by omega, el_zero]
      exact sup_eq_right.mpr hle

include hA in
lemma k_sub_le_kap (hbb : b ≤ b') : kk t μ b - kk t μ b' ≤ kap t μ b b' := by
  have := (f_eq hA (μ := μ) hbb le_rfl).2
  omega

include hA in
lemma kap_trans {b'' : L} (h1 : b ≤ b') (h2 : b' ≤ b'') :
    kap t μ b b'' = min (kk t μ b) (kap t μ b b' + kap t μ b' b'') := by
  have key : ∀ i, i ≤ kk t μ b → (el t μ b i ≤ b'' ↔ i ≤ kap t μ b b' + kap t μ b' b'') := by
    intro i hi
    obtain ⟨e1, e2⟩ := f_eq hA (μ := μ) h1 hi
    constructor
    · intro h
      have : el t μ b' (i - kap t μ b b') ≤ b'' := e1.symm.le.trans (sup_le h h2)
      have := (kap_iff h2 e2).1 this
      omega
    · intro h
      have : el t μ b' (i - kap t μ b b') ≤ b'' := (kap_iff h2 e2).2 (by omega)
      exact le_sup_left.trans (e1.le.trans this)
  apply le_antisymm
  · refine le_min (kap_le μ b b'') ?_
    exact (key _ (kap_le μ b b'')).1 ((kap_iff (h1.trans h2) (kap_le μ b b'')).2 le_rfl)
  · exact (kap_iff (h1.trans h2) (min_le_left _ _)).1 ((key _ (min_le_left _ _)).2 (min_le_right _ _))

end Step5

end Struct
end FinInv
