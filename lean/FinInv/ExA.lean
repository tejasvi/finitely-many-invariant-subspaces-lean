import FinInv.SpecEx

/-!
# The example of `M_k` (introduction): admissible labellings of `M_k`, `k ≥ 3`, have only `∞`-covers

`ex_Mk_adm : stmt_ex_Mk_adm`. In `M_k` two distinct atoms have join `⊤` and meet `⊥` (`sup_atoms`, `inf_atoms`), and
every cover is `⊥ ⋖ m i` or `m i ⋖ ⊤` (`covBy_cases`). If `⊥ ⋖ m i` were a `μ`-cover, `μ ∈ ℂ`, then for two other
atoms `m j`, `m l`, (L2) with `s = m j` and `s = m l` would make `m j ⋖ ⊤` and `m l ⋖ ⊤` `μ`-covers, contrary to (L3);
the covers `m i ⋖ ⊤` are treated in the same way, with meets.
-/

namespace FinInv
namespace Ex

theorem coe_of_ne_top {x : WithTop ℂ} (h : x ≠ ⊤) : ∃ μ : ℂ, x = (μ : WithTop ℂ) := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd rfl h
  | coe a => exact ⟨a, rfl⟩

section Mk

variable {L : Type*} [Lattice L] [BoundedOrder L] {k : ℕ} {m : Fin k → L}

theorem sup_atoms (hbt : ∀ i, ⊥ < m i ∧ m i < ⊤) (hinc : ∀ i j, i ≠ j → ¬ m i ≤ m j)
    (hall : ∀ x : L, x = ⊥ ∨ x = ⊤ ∨ ∃ i, x = m i) {i j : Fin k} (hij : i ≠ j) : m i ⊔ m j = ⊤ := by
  rcases hall (m i ⊔ m j) with h | h | ⟨l, hl⟩
  · exact absurd (le_sup_left.trans h.le) (not_le_of_gt (hbt i).1)
  · exact h
  · have hil : i = l := by
      by_contra hne
      exact hinc i l hne (le_sup_left.trans hl.le)
    have hjl : j = l := by
      by_contra hne
      exact hinc j l hne (le_sup_right.trans hl.le)
    exact absurd (hil.trans hjl.symm) hij

theorem inf_atoms (hbt : ∀ i, ⊥ < m i ∧ m i < ⊤) (hinc : ∀ i j, i ≠ j → ¬ m i ≤ m j)
    (hall : ∀ x : L, x = ⊥ ∨ x = ⊤ ∨ ∃ i, x = m i) {i j : Fin k} (hij : i ≠ j) : m i ⊓ m j = ⊥ := by
  rcases hall (m i ⊓ m j) with h | h | ⟨l, hl⟩
  · exact h
  · exact absurd (h.ge.trans inf_le_left) (not_le_of_gt (hbt i).2)
  · have hil : l = i := by
      by_contra hne
      exact hinc l i hne (hl.ge.trans inf_le_left)
    have hjl : l = j := by
      by_contra hne
      exact hinc l j hne (hl.ge.trans inf_le_right)
    exact absurd (hil.symm.trans hjl) hij

/-- Two indices of `Fin k`, `k ≥ 3`, different from `i` and from each other. -/
theorem exists_two_other (hk : 3 ≤ k) (i : Fin k) : ∃ j l : Fin k, j ≠ i ∧ l ≠ i ∧ j ≠ l := by
  by_cases h0 : i.val = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega,
      fun h => by rw [Fin.ext_iff] at h; simp at h; omega, fun h => by rw [Fin.ext_iff] at h; simp at h⟩
  · by_cases h1 : i.val = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega,
        fun h => by rw [Fin.ext_iff] at h; simp at h; omega, fun h => by rw [Fin.ext_iff] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega,
        fun h => by rw [Fin.ext_iff] at h; simp at h; omega, fun h => by rw [Fin.ext_iff] at h; simp at h⟩

theorem covBy_cases (hbt : ∀ i, ⊥ < m i ∧ m i < ⊤) (hinc : ∀ i j, i ≠ j → ¬ m i ≤ m j)
    (hall : ∀ x : L, x = ⊥ ∨ x = ⊤ ∨ ∃ i, x = m i) (hk : 1 ≤ k) {x y : L} (h : x ⋖ y) :
    (x = ⊥ ∧ ∃ i, y = m i) ∨ (y = ⊤ ∧ ∃ i, x = m i) := by
  rcases hall x with rfl | rfl | ⟨i, rfl⟩
  · rcases hall y with rfl | rfl | ⟨j, rfl⟩
    · exact absurd h.lt (lt_irrefl _)
    · exact absurd (hbt ⟨0, hk⟩).2 (h.2 (hbt ⟨0, hk⟩).1)
    · exact Or.inl ⟨rfl, j, rfl⟩
  · exact absurd h.lt not_top_lt
  · rcases hall y with rfl | rfl | ⟨j, rfl⟩
    · exact absurd h.lt not_lt_bot
    · exact Or.inr ⟨rfl, i, rfl⟩
    · have hij : i ≠ j := fun he => by subst he; exact lt_irrefl _ h.lt
      exact absurd h.lt.le (hinc i j hij)

theorem ex_Mk_adm_aux {t : L → L → WithTop ℂ} (hMk : IsMk L) (hA : Admissible L t) :
    ∀ x y : L, x ⋖ y → t x y = ⊤ := by
  obtain ⟨k, m, hk, _, hbt, hinc, hall⟩ := hMk
  intro x y hxy
  by_contra hne
  obtain ⟨μ, hμ⟩ := coe_of_ne_top hne
  have hmu : IsMuCov t μ x y := ⟨hxy, hμ⟩
  rcases covBy_cases hbt hinc hall (by omega) hxy with ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩
  · obtain ⟨j, l, hji, hli, hjl⟩ := exists_two_other hk i
    have hj := (hA.2.1 μ ⊥ (m i) (m j) hmu).1
    have hl := (hA.2.1 μ ⊥ (m i) (m l) hmu).1
    rw [bot_sup_eq, sup_atoms hbt hinc hall (Ne.symm hji)] at hj
    rw [bot_sup_eq, sup_atoms hbt hinc hall (Ne.symm hli)] at hl
    have hj' := hj (ne_of_lt (hbt j).2)
    have hl' := hl (ne_of_lt (hbt l).2)
    have := hA.2.2.2.1 μ (m j) (m l) ⊤ hj' hl'
    exact hjl (by
      by_contra hne'
      exact hinc j l hne' (le_of_eq this))
  · obtain ⟨j, l, hji, hli, hjl⟩ := exists_two_other hk i
    have hj := (hA.2.1 μ (m i) ⊤ (m j) hmu).2
    have hl := (hA.2.1 μ (m i) ⊤ (m l) hmu).2
    rw [top_inf_eq, inf_atoms hbt hinc hall (Ne.symm hji)] at hj
    rw [top_inf_eq, inf_atoms hbt hinc hall (Ne.symm hli)] at hl
    have hj' := hj (ne_of_lt (hbt j).1)
    have hl' := hl (ne_of_lt (hbt l).1)
    have := hA.2.2.1 μ ⊥ (m j) (m l) hj' hl'
    exact hjl (by
      by_contra hne'
      exact hinc j l hne' (le_of_eq this))

end Mk

/-- **The example of `M_k`**, combinatorial part: every admissible labelling of `M_k`, `k ≥ 3`, has only
`∞`-covers. -/
theorem ex_Mk_adm : stmt_ex_Mk_adm := fun _ _ _ _ hMk hA => ex_Mk_adm_aux hMk hA

end Ex

theorem ex_Mk_adm : stmt_ex_Mk_adm := Ex.ex_Mk_adm

end FinInv
