import FinInv.ExA
import FinInv.ExC

/-!
# Example 3.3 (`ex:pentagon`)

`ex_pentagon : stmt_ex_pentagon`.
* ⇒: a `μ`-cover `⊥ ⋖ b` would give the `μ`-cover `a 0 ⋖ ⊤` (join with `a 0`), and `b ⋖ ⊤` would give the `μ`-cover
  `⊥ ⋖ a 1` (meet with `a 1`), but `a 0 < a 1 < ⊤` and `⊥ < a 0 < a 1`; `⊥ ⋖ a 0` gives `b ⋖ ⊤` (join with `b`),
  and `a n ⋖ ⊤` gives `⊥ ⋖ b` (meet with `b`). Consecutive finite labels are equal by (L4), since
  `[a j, a (j + 2)]` has three elements.
* ⇐: under the conditions every finite cover is a cover `a j ⋖ a (j + 1)` of the chain. (L1): every maximal chain
  starts with `⊥ ⋖ a 0` or `⊥ ⋖ b`. (L2): joining or meeting `a j ⋖ a (j + 1)` with `⊥`, `⊤`, `b` or some `a l`
  gives the same cover or collapses it. (L3): `a` is injective. (L4): two adjacent finite covers with different
  labels are excluded.
-/

namespace FinInv
namespace Ex

section Pent

variable {L : Type*} [Lattice L] [BoundedOrder L] {n : ℕ} {b : L} {a : Fin (n + 1) → L}
  {s : Fin n → WithTop ℂ} {t : L → L → WithTop ℂ}

theorem pent_no_mu_bot_b (hP : IsPentChain L n b a) (hA : Admissible L t) (μ : ℂ) : ¬ IsMuCov t μ ⊥ b := by
  intro hmu
  have h := (hA.2.1 μ ⊥ b (a 0) hmu).1
  rw [bot_sup_eq, pent_sup hP] at h
  have h' := h (ne_of_lt (pent_a_lt_top hP 0))
  have h01 : a 0 < a ⟨1, by have := hP.1; omega⟩ := hP.2.1 (Fin.lt_def.2 (by simp))
  exact h'.1.2 h01 (pent_a_lt_top hP _)

theorem pent_no_mu_b_top (hP : IsPentChain L n b a) (hA : Admissible L t) (μ : ℂ) : ¬ IsMuCov t μ b ⊤ := by
  intro hmu
  have h := (hA.2.1 μ b ⊤ (a ⟨1, by have := hP.1; omega⟩) hmu).2
  rw [top_inf_eq, pent_inf hP] at h
  have h' := h (ne_of_lt (pent_bot_lt_a hP _))
  have h01 : a 0 < a ⟨1, by have := hP.1; omega⟩ := hP.2.1 (Fin.lt_def.2 (by simp))
  exact h'.1.2 (pent_bot_lt_a hP 0) h01

theorem pent_inf_covers (hP : IsPentChain L n b a) (hA : Admissible L t) :
    ∀ x y : L, x ⋖ y → (x = ⊥ ∨ y = ⊤ ∨ x = b ∨ y = b) → t x y = ⊤ := by
  intro x y hxy hinv
  by_contra hne
  obtain ⟨μ, hμ⟩ := coe_of_ne_top hne
  have hmu : IsMuCov t μ x y := ⟨hxy, hμ⟩
  rcases pent_covBy_cases hP hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · have h := (hA.2.1 μ ⊥ (a 0) b hmu).1
    rw [bot_sup_eq, sup_comm (a 0) b, pent_sup hP] at h
    exact pent_no_mu_b_top hP hA μ (h (ne_of_lt (pent_b_lt_top hP)))
  · exact pent_no_mu_bot_b hP hA μ hmu
  · exact pent_no_mu_b_top hP hA μ hmu
  · have h := (hA.2.1 μ (a (Fin.last n)) ⊤ b hmu).2
    rw [top_inf_eq, inf_comm (a (Fin.last n)) b, pent_inf hP] at h
    exact pent_no_mu_bot_b hP hA μ (h (ne_of_lt (pent_bot_lt_b hP)))
  · rcases hinv with h | h | h | h
    · exact absurd h (ne_of_gt (pent_bot_lt_a hP _))
    · exact absurd h (ne_of_lt (pent_a_lt_top hP _))
    · exact pent_a_ne_b hP _ h
    · exact pent_a_ne_b hP _ h

theorem pent_cons (hP : IsPentChain L n b a) (ht : ∀ j : Fin n, t (a j.castSucc) (a j.succ) = s j)
    (hA : Admissible L t) : ∀ i j : Fin n, i.val + 1 = j.val → s i ≠ ⊤ → s j ≠ ⊤ → s i = s j := by
  intro i k hik hsi hsk
  by_contra hne
  obtain ⟨μ, hμ⟩ := coe_of_ne_top hsi
  obtain ⟨ν, hν⟩ := coe_of_ne_top hsk
  have hμν : μ ≠ ν := fun h => hne (by rw [hμ, hν, h])
  have hmid : i.succ = k.castSucc := Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc]; exact hik)
  have h1 : IsMuCov t μ (a i.castSucc) (a i.succ) := ⟨chain_covBy hP i, by rw [ht i, hμ]⟩
  have h2 : IsMuCov t ν (a i.succ) (a k.succ) := ⟨hmid ▸ chain_covBy hP k, by rw [hmid, ht k, hν]⟩
  have h4 := hA.2.2.2.2 μ ν _ _ _ h1 h2 hμν
  have h3 := ncard_Icc_chain hP hik
  rw [Nat.card_coe_set_eq] at h4
  omega

/-- Under the conditions, every finite cover is a cover of the chain. -/
theorem pent_mu_chain (hP : IsPentChain L n b a)
    (hinf : ∀ x y : L, x ⋖ y → (x = ⊥ ∨ y = ⊤ ∨ x = b ∨ y = b) → t x y = ⊤) {μ : ℂ} {x y : L}
    (hmu : IsMuCov t μ x y) : ∃ j : Fin n, x = a j.castSucc ∧ y = a j.succ := by
  have hfin : t x y ≠ ⊤ := by rw [hmu.2]; exact WithTop.coe_ne_top
  rcases pent_covBy_cases hP hmu.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl⟩ | h
  · exact absurd (hinf _ _ hmu.1 (Or.inl rfl)) hfin
  · exact absurd (hinf _ _ hmu.1 (Or.inl rfl)) hfin
  · exact absurd (hinf _ _ hmu.1 (Or.inr (Or.inr (Or.inl rfl)))) hfin
  · exact absurd (hinf _ _ hmu.1 (Or.inr (Or.inl rfl))) hfin
  · exact h

theorem pent_adm (hP : IsPentChain L n b a) (ht : ∀ j : Fin n, t (a j.castSucc) (a j.succ) = s j)
    (hinf : ∀ x y : L, x ⋖ y → (x = ⊥ ∨ y = ⊤ ∨ x = b ∨ y = b) → t x y = ⊤)
    (hcons : ∀ i j : Fin n, i.val + 1 = j.val → s i ≠ ⊤ → s j ≠ ⊤ → s i = s j) : Admissible L t := by
  have hmono := hP.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (L1)
    intro m c hc
    obtain ⟨h0, hm, hcov⟩ := hc
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        rw [h0] at hm
        exact absurd hm (ne_of_lt ((pent_bot_lt_b hP).trans (pent_b_lt_top hP)))
      · exact h
    exact ⟨0, hm0, hinf _ _ (hcov 0 hm0) (Or.inl h0)⟩
  · -- (L2)
    intro μ x x' y hmu
    obtain ⟨j, rfl, rfl⟩ := pent_mu_chain hP hinf hmu
    have hle : a j.castSucc ≤ a j.succ := (chain_covBy hP j).le
    rcases hP.2.2.2 y with rfl | rfl | hy | ⟨l, rfl⟩
    · refine ⟨fun _ => ?_, fun hne => absurd (by rw [inf_bot_eq, inf_bot_eq]) hne⟩
      rw [sup_bot_eq, sup_bot_eq]
      exact hmu
    · refine ⟨fun hne => absurd (by rw [sup_top_eq, sup_top_eq]) hne, fun _ => ?_⟩
      rw [inf_top_eq, inf_top_eq]
      exact hmu
    · rw [hy]
      refine ⟨fun hne => absurd ?_ hne, fun hne => absurd ?_ hne⟩
      · rw [sup_comm _ b, sup_comm _ b, pent_sup hP, pent_sup hP]
      · rw [inf_comm _ b, inf_comm _ b, pent_inf hP, pent_inf hP]
    · by_cases hlj : l ≤ j.castSucc
      · have hl : a l ≤ a j.castSucc := hmono.monotone hlj
        refine ⟨fun _ => ?_, fun hne => absurd ?_ hne⟩
        · rw [sup_of_le_left hl, sup_of_le_left (hl.trans hle)]
          exact hmu
        · rw [inf_of_le_right hl, inf_of_le_right (hl.trans hle)]
      · have hjl : j.succ ≤ l := by
          rw [not_le, Fin.lt_def, Fin.val_castSucc] at hlj
          rw [Fin.le_def, Fin.val_succ]
          omega
        have hl : a j.succ ≤ a l := hmono.monotone hjl
        refine ⟨fun hne => absurd ?_ hne, fun _ => ?_⟩
        · rw [sup_of_le_right (hle.trans hl), sup_of_le_right hl]
        · rw [inf_of_le_left (hle.trans hl), inf_of_le_left hl]
          exact hmu
  · -- (L3), upper covers
    intro μ x y y' h1 h2
    obtain ⟨j, rfl, rfl⟩ := pent_mu_chain hP hinf h1
    obtain ⟨j', hx, rfl⟩ := pent_mu_chain hP hinf h2
    have := Fin.castSucc_injective _ (hmono.injective hx)
    rw [this]
  · -- (L3), lower covers
    intro μ x x' y h1 h2
    obtain ⟨j, rfl, rfl⟩ := pent_mu_chain hP hinf h1
    obtain ⟨j', rfl, hy⟩ := pent_mu_chain hP hinf h2
    have := Fin.succ_injective _ (hmono.injective hy)
    rw [this]
  · -- (L4)
    intro μ ν x x' x'' h1 h2 hμν
    exfalso
    obtain ⟨i, rfl, rfl⟩ := pent_mu_chain hP hinf h1
    obtain ⟨k, hk, rfl⟩ := pent_mu_chain hP hinf h2
    have hik : i.val + 1 = k.val := by
      have := congrArg Fin.val (hmono.injective hk)
      rw [Fin.val_succ, Fin.val_castSucc] at this
      exact this
    have hsi : s i = (μ : WithTop ℂ) := (ht i).symm.trans h1.2
    have hsk : s k = (ν : WithTop ℂ) := by rw [← ht k, ← hk]; exact h2.2
    have := hcons i k hik (by rw [hsi]; exact WithTop.coe_ne_top) (by rw [hsk]; exact WithTop.coe_ne_top)
    rw [hsi, hsk] at this
    exact hμν (WithTop.coe_inj.1 this)

end Pent

/-- **Example 3.3** (`ex:pentagon`). -/
theorem ex_pentagon : stmt_ex_pentagon := fun _ _ _ _ _ _ _ _ hP ht =>
  ⟨fun hA => ⟨pent_inf_covers hP hA, pent_cons hP ht hA⟩, fun h => pent_adm hP ht h.1 h.2⟩

end Ex

theorem ex_pentagon : stmt_ex_pentagon := Ex.ex_pentagon

end FinInv
