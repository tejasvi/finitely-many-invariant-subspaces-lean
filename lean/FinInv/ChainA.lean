import FinInv.SpecChain

/-!
# The example of chains (introduction): admissible labellings of a chain

`chain_adm : stmt_chain_adm`. On the chain `Fin (n + 1)` every cover is `j.castSucc ⋖ j.succ` for some `j : Fin n`
(`covBy_iff_val`, `exists_of_covBy`), so the label of every cover is some `s j`.
* (L2) and (L3) hold for every labelling of a chain: joining or meeting a cover with an element either gives the same
  cover or collapses it, and an element has at most one upper and one lower cover.
* (L1): the only maximal chain is `0 ⋖ 1 ⋖ ⋯ ⋖ n` (`IsMaxChain` forces `c i = i`), so (L1) says that some `s j = ∞`.
* (L4): two consecutive covers `j ⋖ j + 1 ⋖ j + 2` span an interval with three elements (`ncard_Icc_le_three`), so
  (L4) says that consecutive finite labels are equal.
-/

namespace FinInv
namespace Chain

theorem covBy_iff_val {n : ℕ} {a b : Fin (n + 1)} : a ⋖ b ↔ a.val + 1 = b.val := by
  constructor
  · intro h
    have hlt : a.val < b.val := Fin.lt_def.1 h.lt
    by_contra hne
    have hb := b.isLt
    have hc : a.val + 1 < n + 1 := by omega
    have h1 : a < (⟨a.val + 1, hc⟩ : Fin (n + 1)) := Fin.lt_def.2 (Nat.lt_succ_self _)
    have h2 : (⟨a.val + 1, hc⟩ : Fin (n + 1)) < b := Fin.lt_def.2 (by show a.val + 1 < b.val; omega)
    exact h.2 h1 h2
  · intro h
    refine ⟨Fin.lt_def.2 (by omega), fun c h1 h2 => ?_⟩
    rw [Fin.lt_def] at h1 h2
    omega

theorem castSucc_covBy_succ {n : ℕ} (j : Fin n) : j.castSucc ⋖ j.succ :=
  covBy_iff_val.2 (by rw [Fin.val_castSucc, Fin.val_succ])

theorem exists_of_covBy {n : ℕ} {a b : Fin (n + 1)} (h : a ⋖ b) : ∃ j : Fin n, a = j.castSucc ∧ b = j.succ := by
  have hv := covBy_iff_val.1 h
  have hb := b.isLt
  refine ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext ?_⟩
  rw [Fin.val_succ]
  exact hv.symm

/-- In a linear order, two consecutive covers span an interval with at most three elements. -/
theorem ncard_Icc_le_three {α : Type*} [LinearOrder α] {a b c : α} (hab : a ⋖ b) (hbc : b ⋖ c) :
    (Set.Icc a c).ncard ≤ 3 := by
  have hsub : Set.Icc a c ⊆ {a, b, c} := by
    rintro y ⟨hay, hyc⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hya : y ≤ a
    · exact Or.inl (le_antisymm hya hay)
    · have hby : b ≤ y := not_lt.1 (hab.2 (not_le.1 hya))
      by_cases hyb : y ≤ b
      · exact Or.inr (Or.inl (le_antisymm hyb hby))
      · have hcy : c ≤ y := not_lt.1 (hbc.2 (not_le.1 hyb))
        exact Or.inr (Or.inr (le_antisymm hyc hcy))
  calc (Set.Icc a c).ncard ≤ ({a, b, c} : Set α).ncard := Set.ncard_le_ncard hsub
    _ ≤ ({b, c} : Set α).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ (({c} : Set α).ncard + 1) + 1 := by
        have := Set.ncard_insert_le b ({c} : Set α)
        omega
    _ = 3 := by rw [Set.ncard_singleton]

theorem coe_of_ne_top {x : WithTop ℂ} (h : x ≠ ⊤) : ∃ μ : ℂ, x = (μ : WithTop ℂ) := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd rfl h
  | coe a => exact ⟨a, rfl⟩

section Adm

variable {n : ℕ} {s : Fin n → WithTop ℂ} {t : Fin (n + 1) → Fin (n + 1) → WithTop ℂ}

theorem lab_of_covBy (ht : ∀ j : Fin n, t j.castSucc j.succ = s j) {a b : Fin (n + 1)} (h : a ⋖ b) :
    ∃ j : Fin n, a = j.castSucc ∧ b = j.succ ∧ t a b = s j := by
  obtain ⟨j, rfl, rfl⟩ := exists_of_covBy h
  exact ⟨j, rfl, rfl, ht j⟩

/-- A maximal chain of `Fin (n + 1)` is `0 ⋖ 1 ⋖ ⋯ ⋖ n`. -/
theorem maxChain_val {m : ℕ} {c : ℕ → Fin (n + 1)} (hc : ISP.IsMaxChain (⊥ : Fin (n + 1)) ⊤ m c) :
    m = n ∧ ∀ i, i ≤ m → (c i).val = i := by
  obtain ⟨h0, hm, hcov⟩ := hc
  have hval : ∀ i, i ≤ m → (c i).val = i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [h0, bot_eq_zero]
      rfl
    | succ i ih =>
      intro hi
      have := covBy_iff_val.1 (hcov i (by omega))
      rw [← this, ih (by omega)]
  refine ⟨?_, hval⟩
  have := hval m le_rfl
  rw [hm, Fin.top_eq_last, Fin.val_last] at this
  exact this.symm

theorem adm_L1 (ht : ∀ j : Fin n, t j.castSucc j.succ = s j) (hs : ∃ j, s j = ⊤) :
    ∀ m c, ISP.IsMaxChain (⊥ : Fin (n + 1)) ⊤ m c → ∃ i < m, t (c i) (c (i + 1)) = ⊤ := by
  intro m c hc
  obtain ⟨hmn, hval⟩ := maxChain_val hc
  subst hmn
  obtain ⟨j, hj⟩ := hs
  refine ⟨j.val, j.isLt, ?_⟩
  have h1 : c j.val = j.castSucc := Fin.ext (by rw [hval j.val j.isLt.le, Fin.val_castSucc])
  have h2 : c (j.val + 1) = j.succ := Fin.ext (by rw [hval (j.val + 1) j.isLt, Fin.val_succ])
  rw [h1, h2, ht j, hj]

theorem adm_L2 :
    ∀ (μ : ℂ) (x x' y : Fin (n + 1)), IsMuCov t μ x x' →
      (x ⊔ y ≠ x' ⊔ y → IsMuCov t μ (x ⊔ y) (x' ⊔ y)) ∧ (x ⊓ y ≠ x' ⊓ y → IsMuCov t μ (x ⊓ y) (x' ⊓ y)) := by
  intro μ x x' y hmu
  have hc := hmu.1
  constructor
  · intro hne
    by_cases hyx : y ≤ x
    · rw [sup_of_le_left hyx, sup_of_le_left (hyx.trans hc.le)]
      exact hmu
    · have hxy : x < y := not_le.1 hyx
      have hx'y : x' ≤ y := not_lt.1 (hc.2 hxy)
      exact absurd (by rw [sup_of_le_right hxy.le, sup_of_le_right hx'y]) hne
  · intro hne
    by_cases hx'y : x' ≤ y
    · rw [inf_of_le_left (hc.le.trans hx'y), inf_of_le_left hx'y]
      exact hmu
    · have hyx' : y < x' := not_le.1 hx'y
      have hyx : y ≤ x := hc.le_of_lt hyx'
      exact absurd (by rw [inf_of_le_right hyx, inf_of_le_right hyx'.le]) hne

theorem adm_L3_up : ∀ (μ : ℂ) (x y y' : Fin (n + 1)), IsMuCov t μ x y → IsMuCov t μ x y' → y = y' := by
  intro μ x y y' h1 h2
  exact Fin.ext ((covBy_iff_val.1 h1.1).symm.trans (covBy_iff_val.1 h2.1))

theorem adm_L3_down : ∀ (μ : ℂ) (x x' y : Fin (n + 1)), IsMuCov t μ x y → IsMuCov t μ x' y → x = x' := by
  intro μ x x' y h1 h2
  have e1 := covBy_iff_val.1 h1.1
  have e2 := covBy_iff_val.1 h2.1
  exact Fin.ext (by omega)

theorem adm_L4 (ht : ∀ j : Fin n, t j.castSucc j.succ = s j)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → s i ≠ ⊤ → s j ≠ ⊤ → s i = s j) :
    ∀ (μ ν : ℂ) (x x' x'' : Fin (n + 1)), IsMuCov t μ x x' → IsMuCov t ν x' x'' → μ ≠ ν →
      Nat.card (Set.Icc x x'') = 4 := by
  intro μ ν x x' x'' h1 h2 hμν
  exfalso
  obtain ⟨i, hxi, hx'i, hti⟩ := lab_of_covBy ht h1.1
  obtain ⟨k, hx'k, hx''k, htk⟩ := lab_of_covBy ht h2.1
  have hik : i.val + 1 = k.val := by
    have := congrArg Fin.val (hx'i.symm.trans hx'k)
    rw [Fin.val_succ, Fin.val_castSucc] at this
    exact this
  have hsi : s i = (μ : WithTop ℂ) := hti.symm.trans h1.2
  have hsk : s k = (ν : WithTop ℂ) := htk.symm.trans h2.2
  have := hs i k hik (by rw [hsi]; exact WithTop.coe_ne_top) (by rw [hsk]; exact WithTop.coe_ne_top)
  rw [hsi, hsk] at this
  exact hμν (WithTop.coe_inj.1 this)

theorem adm_of_cond (ht : ∀ j : Fin n, t j.castSucc j.succ = s j) (hc : ChainCond s) :
    Admissible (Fin (n + 1)) t :=
  ⟨adm_L1 ht hc.1, adm_L2, adm_L3_up, adm_L3_down, adm_L4 ht hc.2⟩

theorem cond_of_adm (ht : ∀ j : Fin n, t j.castSucc j.succ = s j) (hA : Admissible (Fin (n + 1)) t) :
    ChainCond s := by
  constructor
  · -- the chain `0 ⋖ 1 ⋖ ⋯ ⋖ n` has an `∞`-cover
    let c : ℕ → Fin (n + 1) := fun i => ⟨min i n, by omega⟩
    have hc : ISP.IsMaxChain (⊥ : Fin (n + 1)) ⊤ n c := by
      refine ⟨?_, ?_, fun i hi => covBy_iff_val.2 ?_⟩
      · rw [bot_eq_zero]
        exact Fin.ext (by simp [c])
      · rw [Fin.top_eq_last]
        exact Fin.ext (by simp [c])
      · show min i n + 1 = min (i + 1) n
        omega
    obtain ⟨i, hi, hti⟩ := hA.1 n c hc
    refine ⟨⟨i, hi⟩, ?_⟩
    have h1 : c i = (⟨i, hi⟩ : Fin n).castSucc := Fin.ext (by show min i n = i; omega)
    have h2 : c (i + 1) = (⟨i, hi⟩ : Fin n).succ := Fin.ext (by rw [Fin.val_succ]; show min (i + 1) n = i + 1; omega)
    rw [← ht, ← h1, ← h2]
    exact hti
  · intro i k hik hsi hsk
    by_contra hne
    obtain ⟨μ, hμ⟩ := coe_of_ne_top hsi
    obtain ⟨ν, hν⟩ := coe_of_ne_top hsk
    have hμν : μ ≠ ν := fun h => hne (by rw [hμ, hν, h])
    have hmid : i.succ = k.castSucc := Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc]; exact hik)
    have h1 : IsMuCov t μ i.castSucc k.castSucc :=
      ⟨hmid ▸ castSucc_covBy_succ i, by rw [← hmid, ht i, hμ]⟩
    have h2 : IsMuCov t ν k.castSucc k.succ := ⟨castSucc_covBy_succ k, by rw [ht k, hν]⟩
    have h4 := hA.2.2.2.2 μ ν _ _ _ h1 h2 hμν
    have h3 := ncard_Icc_le_three h1.1 h2.1
    rw [Nat.card_coe_set_eq] at h4
    omega

end Adm

/-- **The example of chains**, admissibility: a labelling of the chain `0 < 1 < ⋯ < n` with the label `s j` on
`j ⋖ j + 1` is admissible iff some label is `∞` and any two consecutive finite labels are equal. -/
theorem chain_adm : stmt_chain_adm := fun _ _ _ ht => ⟨cond_of_adm ht, adm_of_cond ht⟩

end Chain

theorem chain_adm : stmt_chain_adm := Chain.chain_adm

end FinInv
