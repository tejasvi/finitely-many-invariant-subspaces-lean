import FinInv.PosA

/-!
# Corollary 1.2 (`cor:posets`): (i)–(iii) imply admissibility

For `IsDownLabel τ t` on `𝒪(P)` (`P` finite) and `τ` satisfying (i)–(iii) (`CorCond τ`):
* (L1) a maximal chain from `∅` to `P` adds every element once, in particular an element with `τ = ∞`;
* (L2) joining or meeting a cover `S ⋖ S ∪ {p}` with `s` either collapses it or gives a cover that adds `p`;
* (L3) two `μ`-covers at `S` add incomparable elements, which is excluded by (ii); dually for lower covers;
* (L4) in `S ⋖ S ∪ {p} ⋖ S ∪ {p, q}` with `τ(p) ≠ τ(q)` finite, `p < q` would force `p ⋖ q`, excluded by (iii), so
  `p` and `q` are incomparable and `[S, S ∪ {p, q}]` has four elements.
-/

namespace FinInv
namespace Pos

variable {P : Type*} [PartialOrder P] [Finite P] {τ : P → WithTop ℂ} {t : LowerSet P → LowerSet P → WithTop ℂ}

omit [Finite P] in
theorem adm_L1 (hd : IsDownLabel τ t) (hc : CorCond τ) :
    ∀ n c, ISP.IsMaxChain (⊥ : LowerSet P) ⊤ n c → ∃ i < n, t (c i) (c (i + 1)) = ⊤ := by
  classical
  intro n c hmc
  obtain ⟨h0, hn, hcov⟩ := hmc
  obtain ⟨p, hp⟩ := hc.1
  have hex : ∃ k, p ∈ c k := ⟨n, by rw [hn]; exact LowerSet.mem_top⟩
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, h0] at this
    exact LowerSet.notMem_bot this
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex (by rw [hn]; exact LowerSet.mem_top)
  have hin : i < n := by omega
  have hpi : p ∉ c i := Nat.find_min hex (by omega)
  have hpi1 : p ∈ c (i + 1) := by
    have h1 := Nat.find_spec hex
    rw [hi] at h1
    exact h1
  exact ⟨i, hin, by rw [hd (c i) (c (i + 1)) p (hcov i hin) hpi1 hpi, hp]⟩

theorem adm_L2 (hd : IsDownLabel τ t) :
    ∀ (μ : ℂ) (x x' s : LowerSet P), IsMuCov t μ x x' →
      (x ⊔ s ≠ x' ⊔ s → IsMuCov t μ (x ⊔ s) (x' ⊔ s)) ∧ (x ⊓ s ≠ x' ⊓ s → IsMuCov t μ (x ⊓ s) (x' ⊓ s)) := by
  intro μ x x' s hmu
  obtain ⟨p, hA⟩ := exists_adds hmu.1
  have hτ : τ p = (μ : WithTop ℂ) := (lab_of_adds hd hA).symm.trans hmu.2
  constructor
  · intro hne
    have hps : p ∉ s := by
      intro hps
      apply hne
      refine SetLike.ext fun y => ?_
      simp only [LowerSet.mem_sup_iff]
      constructor
      · rintro (hy | hy)
        · exact Or.inl ((hA.2 y).2 (Or.inr hy))
        · exact Or.inr hy
      · rintro (hy | hy)
        · rcases (hA.2 y).1 hy with rfl | hy'
          · exact Or.inr hps
          · exact Or.inl hy'
        · exact Or.inr hy
    have hB : Adds (x ⊔ s) (x' ⊔ s) p := by
      refine ⟨fun h => ?_, fun y => ?_⟩
      · rcases LowerSet.mem_sup_iff.1 h with h | h
        · exact hA.1 h
        · exact hps h
      · simp only [LowerSet.mem_sup_iff, hA.2 y]
        tauto
    exact ⟨covBy_of_adds hB, (lab_of_adds hd hB).trans hτ⟩
  · intro hne
    have hps : p ∈ s := by
      by_contra hps
      apply hne
      refine SetLike.ext fun y => ?_
      simp only [LowerSet.mem_inf_iff]
      constructor
      · rintro ⟨hy, hys⟩
        exact ⟨(hA.2 y).2 (Or.inr hy), hys⟩
      · rintro ⟨hy, hys⟩
        rcases (hA.2 y).1 hy with rfl | hy'
        · exact absurd hys hps
        · exact ⟨hy', hys⟩
    have hB : Adds (x ⊓ s) (x' ⊓ s) p := by
      refine ⟨fun h => hA.1 (LowerSet.mem_inf_iff.1 h).1, fun y => ?_⟩
      simp only [LowerSet.mem_inf_iff, hA.2 y]
      constructor
      · rintro ⟨rfl | hy, hys⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hys⟩
      · rintro (rfl | ⟨hy, hys⟩)
        · exact ⟨Or.inl rfl, hps⟩
        · exact ⟨Or.inr hy, hys⟩
    exact ⟨covBy_of_adds hB, (lab_of_adds hd hB).trans hτ⟩

theorem adm_L3_up (hd : IsDownLabel τ t) (hc : CorCond τ) :
    ∀ (μ : ℂ) (x y y' : LowerSet P), IsMuCov t μ x y → IsMuCov t μ x y' → y = y' := by
  intro μ x y y' h1 h2
  obtain ⟨p, hA⟩ := exists_adds h1.1
  obtain ⟨q, hB⟩ := exists_adds h2.1
  have hp : τ p = (μ : WithTop ℂ) := (lab_of_adds hd hA).symm.trans h1.2
  have hq : τ q = (μ : WithTop ℂ) := (lab_of_adds hd hB).symm.trans h2.2
  by_cases hpq : p = q
  · subst hpq
    exact SetLike.ext fun z => (hA.2 z).trans (hB.2 z).symm
  · exfalso
    have hnpq : ¬ p ≤ q := fun hle =>
      hpq (hB.eq_of_mem (y'.lower hle hB.mem) hA.1)
    have hnqp : ¬ q ≤ p := fun hle =>
      hpq (hA.eq_of_mem (y.lower hle hA.mem) hB.1).symm
    exact hc.2.1 p q hnpq hnqp (by rw [hp]; exact WithTop.coe_ne_top)
      (by rw [hq]; exact WithTop.coe_ne_top) (hp.trans hq.symm)

theorem adm_L3_down (hd : IsDownLabel τ t) (hc : CorCond τ) :
    ∀ (μ : ℂ) (x x' y : LowerSet P), IsMuCov t μ x y → IsMuCov t μ x' y → x = x' := by
  intro μ x x' y h1 h2
  obtain ⟨p, hA⟩ := exists_adds h1.1
  obtain ⟨q, hB⟩ := exists_adds h2.1
  have hp : τ p = (μ : WithTop ℂ) := (lab_of_adds hd hA).symm.trans h1.2
  have hq : τ q = (μ : WithTop ℂ) := (lab_of_adds hd hB).symm.trans h2.2
  by_cases hpq : p = q
  · subst hpq
    refine SetLike.ext fun z => ?_
    constructor
    · intro hz
      have hzy : z ∈ y := (hA.2 z).2 (Or.inr hz)
      rcases (hB.2 z).1 hzy with rfl | hz'
      · exact absurd hz hA.1
      · exact hz'
    · intro hz
      have hzy : z ∈ y := (hB.2 z).2 (Or.inr hz)
      rcases (hA.2 z).1 hzy with rfl | hz'
      · exact absurd hz hB.1
      · exact hz'
  · exfalso
    have hnpq : ¬ p ≤ q := fun hle => by
      have hqx : q ∈ x := ((hA.2 q).1 hB.mem).resolve_left (Ne.symm hpq)
      exact hA.1 (x.lower hle hqx)
    have hnqp : ¬ q ≤ p := fun hle => by
      have hpx : p ∈ x' := ((hB.2 p).1 hA.mem).resolve_left hpq
      exact hB.1 (x'.lower hle hpx)
    exact hc.2.1 p q hnpq hnqp (by rw [hp]; exact WithTop.coe_ne_top)
      (by rw [hq]; exact WithTop.coe_ne_top) (hp.trans hq.symm)

theorem adm_L4 (hd : IsDownLabel τ t) (hc : CorCond τ) :
    ∀ (μ ν : ℂ) (x x' x'' : LowerSet P), IsMuCov t μ x x' → IsMuCov t ν x' x'' → μ ≠ ν →
      Nat.card (Set.Icc x x'') = 4 := by
  classical
  intro μ ν x x' x'' h1 h2 hμν
  obtain ⟨p, hA⟩ := exists_adds h1.1
  obtain ⟨q, hB⟩ := exists_adds h2.1
  have hp : τ p = (μ : WithTop ℂ) := (lab_of_adds hd hA).symm.trans h1.2
  have hq : τ q = (ν : WithTop ℂ) := (lab_of_adds hd hB).symm.trans h2.2
  have hqp : q ≠ p := fun h => hB.1 (h ▸ hA.mem)
  have hqx : q ∉ x := fun h => hB.1 ((hA.2 q).2 (Or.inr h))
  have hnqp : ¬ q ≤ p := fun hle => hB.1 (x'.lower hle hA.mem)
  have hnpq : ¬ p ≤ q := by
    intro hle
    have hlt : p < q := lt_of_le_of_ne hle (Ne.symm hqp)
    have hcov : p ⋖ q := by
      refine ⟨hlt, fun r hpr hrq => ?_⟩
      have hrx' : r ∈ x' := hB.lt_mem hrq
      have hrx : r ∈ x := ((hA.2 r).1 hrx').resolve_left (ne_of_gt hpr)
      exact hA.1 (x.lower hpr.le hrx)
    have := hc.2.2 p q hcov (by rw [hp]; exact WithTop.coe_ne_top) (by rw [hq]; exact WithTop.coe_ne_top)
    rw [hp, hq] at this
    exact hμν (WithTop.coe_inj.1 this)
  -- the down-set `x ∪ {q}`
  have hlowq : ∀ y, y < q → y ∈ x := fun y hy => by
    have hyx' : y ∈ x' := hB.lt_mem hy
    rcases (hA.2 y).1 hyx' with rfl | hyx
    · exact absurd hy.le hnpq
    · exact hyx
  set b := insLS x q hlowq with hb
  have hbm : ∀ z, z ∈ b ↔ z = q ∨ z ∈ x := fun z => mem_insLS
  have hx'' : ∀ z, z ∈ x'' ↔ z = q ∨ z = p ∨ z ∈ x := fun z => by rw [hB.2 z, hA.2 z]
  have hIcc : Set.Icc x x'' = {x, x', b, x''} := by
    ext L
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxL, hLx''⟩
      have hsub : ∀ z, z ∈ L → z = q ∨ z = p ∨ z ∈ x := fun z hz => (hx'' z).1 (le_iff_mem.1 hLx'' z hz)
      have hxsub : ∀ z, z ∈ x → z ∈ L := le_iff_mem.1 hxL
      by_cases hpL : p ∈ L <;> by_cases hqL : q ∈ L
      · right; right; right
        refine SetLike.ext fun z => ⟨fun hz => (hx'' z).2 (hsub z hz), fun hz => ?_⟩
        rcases (hx'' z).1 hz with rfl | rfl | hz'
        · exact hqL
        · exact hpL
        · exact hxsub z hz'
      · right; left
        refine SetLike.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · rcases hsub z hz with rfl | rfl | hz'
          · exact absurd hz hqL
          · exact hA.mem
          · exact (hA.2 z).2 (Or.inr hz')
        · rcases (hA.2 z).1 hz with rfl | hz'
          · exact hpL
          · exact hxsub z hz'
      · right; right; left
        refine SetLike.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · rcases hsub z hz with rfl | rfl | hz'
          · exact (hbm _).2 (Or.inl rfl)
          · exact absurd hz hpL
          · exact (hbm z).2 (Or.inr hz')
        · rcases (hbm z).1 hz with rfl | hz'
          · exact hqL
          · exact hxsub z hz'
      · left
        refine SetLike.ext fun z => ⟨fun hz => ?_, fun hz => hxsub z hz⟩
        rcases hsub z hz with rfl | rfl | hz'
        · exact absurd hz hqL
        · exact absurd hz hpL
        · exact hz'
    · have hxx' : x ≤ x' := hA.le
      have hx'x'' : x' ≤ x'' := hB.le
      have hxb : x ≤ b := le_iff_mem.2 fun z hz => (hbm z).2 (Or.inr hz)
      have hbx'' : b ≤ x'' := le_iff_mem.2 fun z hz => by
        rcases (hbm z).1 hz with rfl | hz'
        · exact hB.mem
        · exact (hx'' z).2 (Or.inr (Or.inr hz'))
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨le_rfl, hxx'.trans hx'x''⟩
      · exact ⟨hxx', hx'x''⟩
      · exact ⟨hxb, hbx''⟩
      · exact ⟨hxx'.trans hx'x'', le_rfl⟩
  have hpx : p ∉ x := hA.1
  have hpb : p ∉ b := fun h => by
    rcases (hbm p).1 h with h | h
    · exact hqp h.symm
    · exact hpx h
  have hqx' : q ∉ x' := hB.1
  have h1' : x ∉ ({x', b, x''} : Set (LowerSet P)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · exact hpx (h ▸ hA.mem)
    · exact hqx (h ▸ (hbm q).2 (Or.inl rfl))
    · exact hpx (h ▸ (hx'' p).2 (Or.inr (Or.inl rfl)))
  have h2' : x' ∉ ({b, x''} : Set (LowerSet P)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · exact hpb (h ▸ hA.mem)
    · exact hqx' (h ▸ hB.mem)
  have h3' : b ≠ x'' := fun h => hpb (h ▸ (hx'' p).2 (Or.inr (Or.inl rfl)))
  rw [Nat.card_coe_set_eq, hIcc, Set.ncard_insert_of_notMem h1', Set.ncard_insert_of_notMem h2',
    Set.ncard_pair h3']

theorem adm_of_corCond (hd : IsDownLabel τ t) (hc : CorCond τ) : Admissible (LowerSet P) t :=
  ⟨adm_L1 hd hc, adm_L2 hd, adm_L3_up hd hc, adm_L3_down hd hc, adm_L4 hd hc⟩

end Pos
end FinInv
