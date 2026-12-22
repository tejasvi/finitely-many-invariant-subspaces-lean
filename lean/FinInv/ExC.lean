import FinInv.SpecEx

/-!
# Example 3.3 (`ex:pentagon`): the lattice `0`, `1`, `b`, `a 0 ⋖ ⋯ ⋖ a n`

For `IsPentChain L n b a`:
* `⊥ < b < ⊤` and `⊥ < a j < ⊤`; `b ⊔ a j = ⊤` and `b ⊓ a j = ⊥`;
* `chain_covBy`: `a j ⋖ a (j + 1)`;
* `pent_covBy_cases`: the covers of `L` are `⊥ ⋖ a 0`, `⊥ ⋖ b`, `b ⋖ ⊤`, `a n ⋖ ⊤` and `a j ⋖ a (j + 1)`;
* `ncard_Icc_chain`: two consecutive covers `a j ⋖ a (j + 1) ⋖ a (j + 2)` span an interval with at most three
  elements.
-/

namespace FinInv
namespace Ex

section Pent

variable {L : Type*} [Lattice L] [BoundedOrder L] {n : ℕ} {b : L} {a : Fin (n + 1) → L}

theorem pent_bot_lt_b (hP : IsPentChain L n b a) : ⊥ < b :=
  bot_lt_iff_ne_bot.2 fun h => (hP.2.2.1 0).1 (h.le.trans bot_le)

theorem pent_b_lt_top (hP : IsPentChain L n b a) : b < ⊤ :=
  lt_top_iff_ne_top.2 fun h => (hP.2.2.1 0).2 (le_top.trans h.ge)

theorem pent_bot_lt_a (hP : IsPentChain L n b a) (j : Fin (n + 1)) : ⊥ < a j :=
  bot_lt_iff_ne_bot.2 fun h => (hP.2.2.1 j).2 (h.le.trans bot_le)

theorem pent_a_lt_top (hP : IsPentChain L n b a) (j : Fin (n + 1)) : a j < ⊤ :=
  lt_top_iff_ne_top.2 fun h => (hP.2.2.1 j).1 (le_top.trans h.ge)

theorem pent_sup (hP : IsPentChain L n b a) (j : Fin (n + 1)) : b ⊔ a j = ⊤ := by
  rcases hP.2.2.2 (b ⊔ a j) with h | h | h | ⟨l, hl⟩
  · exact absurd (le_sup_left.trans h.le) (not_le_of_gt (pent_bot_lt_b hP))
  · exact h
  · exact absurd (le_sup_right.trans h.le) (hP.2.2.1 j).2
  · exact absurd (le_sup_left.trans hl.le) (hP.2.2.1 l).1

theorem pent_inf (hP : IsPentChain L n b a) (j : Fin (n + 1)) : b ⊓ a j = ⊥ := by
  rcases hP.2.2.2 (b ⊓ a j) with h | h | h | ⟨l, hl⟩
  · exact h
  · exact absurd (h.ge.trans inf_le_left) (not_le_of_gt (pent_b_lt_top hP))
  · exact absurd (h.ge.trans inf_le_right) (hP.2.2.1 j).1
  · exact absurd (hl.ge.trans inf_le_left) (hP.2.2.1 l).2

theorem pent_a_ne_b (hP : IsPentChain L n b a) (j : Fin (n + 1)) : a j ≠ b := fun h =>
  (hP.2.2.1 j).1 h.ge

theorem chain_covBy (hP : IsPentChain L n b a) (j : Fin n) : a j.castSucc ⋖ a j.succ := by
  refine ⟨hP.2.1 Fin.castSucc_lt_succ, fun c h1 h2 => ?_⟩
  rcases hP.2.2.2 c with rfl | rfl | rfl | ⟨l, rfl⟩
  · exact not_lt_bot h1
  · exact not_top_lt h2
  · exact (hP.2.2.1 j.castSucc).2 h1.le
  · have e1 := Fin.lt_def.1 (hP.2.1.lt_iff_lt.1 h1)
    have e2 := Fin.lt_def.1 (hP.2.1.lt_iff_lt.1 h2)
    rw [Fin.val_castSucc] at e1
    rw [Fin.val_succ] at e2
    omega

theorem pent_covBy_cases (hP : IsPentChain L n b a) {x y : L} (h : x ⋖ y) :
    (x = ⊥ ∧ y = a 0) ∨ (x = ⊥ ∧ y = b) ∨ (x = b ∧ y = ⊤) ∨ (x = a (Fin.last n) ∧ y = ⊤) ∨
      ∃ j : Fin n, x = a j.castSucc ∧ y = a j.succ := by
  have hmono := hP.2.1
  have hinc := hP.2.2.1
  have hall := hP.2.2.2
  rcases hall x with rfl | rfl | rfl | ⟨i, rfl⟩
  · rcases hall y with rfl | rfl | rfl | ⟨l, rfl⟩
    · exact absurd h.lt (lt_irrefl _)
    · exact absurd (pent_b_lt_top hP) (h.2 (pent_bot_lt_b hP))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hl : l = 0
      · subst hl
        exact Or.inl ⟨rfl, rfl⟩
      · have hl0 : 0 < l.val := Nat.pos_of_ne_zero fun h0 => hl (Fin.ext h0)
        have h0l : (0 : Fin (n + 1)) < l := Fin.lt_def.2 (by rw [Fin.val_zero]; exact hl0)
        exact absurd (hmono h0l) (h.2 (pent_bot_lt_a hP 0))
  · exact absurd h.lt not_top_lt
  · rcases hall y with rfl | rfl | rfl | ⟨l, rfl⟩
    · exact absurd h.lt not_lt_bot
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd h.lt (lt_irrefl _)
    · exact absurd h.lt.le (hinc l).1
  · rcases hall y with rfl | rfl | rfl | ⟨l, rfl⟩
    · exact absurd h.lt not_lt_bot
    · by_cases hi : i = Fin.last n
      · subst hi
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · have hin : i.val < n := by
          have hne : i.val ≠ n := fun h' => hi (Fin.ext (by rw [h', Fin.val_last]))
          have := i.isLt
          omega
        have hlt : i < (⟨i.val + 1, by omega⟩ : Fin (n + 1)) := Fin.lt_def.2 (Nat.lt_succ_self _)
        exact absurd (pent_a_lt_top hP _) (h.2 (hmono hlt))
    · exact absurd h.lt.le (hinc i).2
    · have hil := Fin.lt_def.1 (hmono.lt_iff_lt.1 h.lt)
      have hl := l.isLt
      by_cases hl1 : l.val = i.val + 1
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i.val, by omega⟩, ?_, ?_⟩)))
        · exact congrArg a (Fin.ext rfl)
        · exact congrArg a (Fin.ext (by rw [Fin.val_succ]; exact hl1))
      · have h1 : i < (⟨i.val + 1, by omega⟩ : Fin (n + 1)) := Fin.lt_def.2 (Nat.lt_succ_self _)
        have h2 : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) < l := Fin.lt_def.2 (by show i.val + 1 < l.val; omega)
        exact absurd (hmono h2) (h.2 (hmono h1))

theorem ncard_Icc_chain (hP : IsPentChain L n b a) {i k : Fin n} (hik : i.val + 1 = k.val) :
    (Set.Icc (a i.castSucc) (a k.succ)).ncard ≤ 3 := by
  have hmono := hP.2.1
  have hsub : Set.Icc (a i.castSucc) (a k.succ) ⊆ {a i.castSucc, a i.succ, a k.succ} := by
    rintro y ⟨h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hP.2.2.2 y with rfl | rfl | rfl | ⟨l, rfl⟩
    · exact absurd h1 (not_le_of_gt (pent_bot_lt_a hP _))
    · exact absurd h2 (not_le_of_gt (pent_a_lt_top hP _))
    · exact absurd h1 (hP.2.2.1 _).2
    · have e1 := Fin.le_def.1 (hmono.le_iff_le.1 h1)
      have e2 := Fin.le_def.1 (hmono.le_iff_le.1 h2)
      rw [Fin.val_castSucc] at e1
      rw [Fin.val_succ] at e2
      by_cases hl0 : l.val = i.val
      · exact Or.inl (congrArg a (Fin.ext hl0))
      · by_cases hl1 : l.val = i.val + 1
        · exact Or.inr (Or.inl (congrArg a (Fin.ext (by rw [Fin.val_succ]; exact hl1))))
        · exact Or.inr (Or.inr (congrArg a (Fin.ext (by rw [Fin.val_succ]; omega))))
  calc (Set.Icc (a i.castSucc) (a k.succ)).ncard ≤ ({a i.castSucc, a i.succ, a k.succ} : Set L).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ ({a i.succ, a k.succ} : Set L).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ (({a k.succ} : Set L).ncard + 1) + 1 := by
        have := Set.ncard_insert_le (a i.succ) ({a k.succ} : Set L)
        omega
    _ = 3 := by rw [Set.ncard_singleton]

end Pent

end Ex
end FinInv
