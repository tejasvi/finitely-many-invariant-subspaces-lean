import FinInv.Struct1

/-!
# Theorem 3.1, "if": a labelled lattice isomorphic to `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` is admissible

Let `e : (L, t) ≅ L(M; (k_μ, κ_μ)_{μ ∈ Λ})` for gap data on a finite lattice `M` with at least two elements. Write
`e x = (m(x), i(x))`.
* `e_sup`, `e_inf`: `e` carries joins and meets of `L` to the joins `gSup` and meets `gInf` of `Struct1`.
* `Step u v μ`: `v` arises from `u` by adding `1` at the coordinate `μ`; by `IsGLatIso` the `μ`-covers of `L` are the
  covers `x ⋖ y` with `Step (e x) (e y) μ`, and every such pair is a cover (`covBy_of_step`): an element between two
  elements with the same first coordinate has that first coordinate and lies between them coordinatewise (`sandwich`).
* (L1): along a maximal chain of `L` the first coordinate goes from `⊥` to `⊤ ≠ ⊥`, and it is constant on `μ`-covers.
* (L2): joining or meeting a `μ`-cover with `s` changes the coordinate `μ` by `0` or `1` and no other coordinate
  (`step_sup`, `step_inf`).
* (L3): a `μ`-cover is determined by either of its elements.
* (L4): for a `μ`-cover `x ⋖ x'` followed by a `ν`-cover `x' ⋖ x''`, `μ ≠ ν`, an element of `[x, x'']` is determined by
  whether its coordinates `μ` and `ν` are raised, and all four choices occur (`card_Icc_of_steps`).
-/

namespace FinInv
namespace Struct

variable {D : GapData}

/-- `v` arises from `u` by adding `1` at the coordinate `μ` (same first coordinate). -/
def Step (u v : GLat D) (μ : D.Λ) : Prop :=
  u.val.1 = v.val.1 ∧ v.val.2 μ = u.val.2 μ + 1 ∧ ∀ ν, ν ≠ μ → v.val.2 ν = u.val.2 ν

lemma glat_ext {u v : GLat D} (h1 : u.val.1 = v.val.1) (h2 : ∀ ν, u.val.2 ν = v.val.2 ν) : u = v :=
  Subtype.ext (Prod.ext h1 (funext h2))

/-- An element between two elements with the same first coordinate has that first coordinate and lies between them
coordinatewise. -/
lemma sandwich (hD : IsGapData D) {u v w : GLat D} (h1 : gLE D u w) (h2 : gLE D w v) (hm : u.val.1 = v.val.1) :
    w.val.1 = u.val.1 ∧ ∀ ν, u.val.2 ν ≤ w.val.2 ν ∧ w.val.2 ν ≤ v.val.2 ν := by
  have hw : w.val.1 = u.val.1 := le_antisymm (h2.1.trans hm.symm.le) h1.1
  refine ⟨hw, fun ν => ⟨?_, ?_⟩⟩
  · have := h1.2 ν
    rw [hw, kappa_self hD ν] at this
    omega
  · have := h2.2 ν
    rw [hw, ← hm, kappa_self hD ν] at this
    omega

lemma gLE_of_step (hD : IsGapData D) {u v : GLat D} {μ : D.Λ} (hs : Step u v μ) : gLE D u v := by
  refine ⟨hs.1.le, fun ν => ?_⟩
  rw [hs.1, kappa_self hD ν, zero_add]
  by_cases hν : ν = μ
  · rw [hν, hs.2.1]; omega
  · rw [hs.2.2 ν hν]

/-- Joining a `Step` with `c` changes the coordinate `μ` by `0` or `1` and no other coordinate. -/
lemma step_sup (hD : IsGapData D) {a a' : GLat D} {μ : D.Λ} (hs : Step a a' μ) (c : GLat D)
    (hne : gSup hD a c ≠ gSup hD a' c) : Step (gSup hD a c) (gSup hD a' c) μ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hfst : (gSup hD a c).val.1 = (gSup hD a' c).val.1 := by rw [gSup_fst, gSup_fst, h1]
  have hoth : ∀ ν, ν ≠ μ → (gSup hD a' c).val.2 ν = (gSup hD a c).val.2 ν := by
    intro ν hν
    rw [gSup_snd, gSup_snd, h3 ν hν, h1]
  refine ⟨hfst, ?_, hoth⟩
  rw [gSup_snd, gSup_snd, h2, ← h1]
  by_contra hcon
  apply hne
  refine glat_ext hfst fun ν => ?_
  by_cases hν : ν = μ
  · rw [hν, gSup_snd, gSup_snd, h2, ← h1]
    omega
  · exact (hoth ν hν).symm

/-- Meeting a `Step` with `c` changes the coordinate `μ` by `0` or `1` and no other coordinate. -/
lemma step_inf {a a' : GLat D} {μ : D.Λ} (hs : Step a a' μ) (c : GLat D) (hne : gInf a c ≠ gInf a' c) :
    Step (gInf a c) (gInf a' c) μ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hfst : (gInf a c).val.1 = (gInf a' c).val.1 := by rw [gInf_fst, gInf_fst, h1]
  have hoth : ∀ ν, ν ≠ μ → (gInf a' c).val.2 ν = (gInf a c).val.2 ν := by
    intro ν hν
    rw [gInf_snd, gInf_snd, h3 ν hν, h1]
  refine ⟨hfst, ?_, hoth⟩
  rw [gInf_snd, gInf_snd, h2, ← h1]
  by_contra hcon
  apply hne
  refine glat_ext hfst fun ν => ?_
  by_cases hν : ν = μ
  · rw [hν, gInf_snd, gInf_snd, h2, ← h1]
    omega
  · exact (hoth ν hν).symm

section Iso

variable {L : Type*} [Lattice L]

lemma le_iff_gLE (e : L ≃o GLat D) {x y : L} : x ≤ y ↔ gLE D (e x) (e y) := e.le_iff_le.symm

lemma e_sup (hD : IsGapData D) (e : L ≃o GLat D) (x y : L) : e (x ⊔ y) = gSup hD (e x) (e y) := by
  have hw : e (e.symm (gSup hD (e x) (e y))) = gSup hD (e x) (e y) := e.apply_symm_apply _
  apply gLE_antisymm hD
  · have h1 : x ≤ e.symm (gSup hD (e x) (e y)) := (le_iff_gLE e).2 (by rw [hw]; exact le_gSup_left hD _ _)
    have h2 : y ≤ e.symm (gSup hD (e x) (e y)) := (le_iff_gLE e).2 (by rw [hw]; exact le_gSup_right hD _ _)
    have h3 := (le_iff_gLE e).1 (sup_le h1 h2)
    rwa [hw] at h3
  · exact gSup_le hD ((le_iff_gLE e).1 le_sup_left) ((le_iff_gLE e).1 le_sup_right)

lemma e_inf (hD : IsGapData D) (e : L ≃o GLat D) (x y : L) : e (x ⊓ y) = gInf (e x) (e y) := by
  have hw : e (e.symm (gInf (e x) (e y))) = gInf (e x) (e y) := e.apply_symm_apply _
  apply gLE_antisymm hD
  · exact le_gInf hD ((le_iff_gLE e).1 inf_le_left) ((le_iff_gLE e).1 inf_le_right)
  · have h1 : e.symm (gInf (e x) (e y)) ≤ x := (le_iff_gLE e).2 (by rw [hw]; exact gInf_le_left _ _)
    have h2 : e.symm (gInf (e x) (e y)) ≤ y := (le_iff_gLE e).2 (by rw [hw]; exact gInf_le_right _ _)
    have h3 := (le_iff_gLE e).1 (le_inf h1 h2)
    rwa [hw] at h3

/-- Two elements whose images differ by a `Step` form a cover. -/
lemma covBy_of_step (hD : IsGapData D) (e : L ≃o GLat D) {a b : L} {μ : D.Λ} (hs : Step (e a) (e b) μ) :
    a ⋖ b := by
  have hab : a ≤ b := (le_iff_gLE e).2 (gLE_of_step hD hs)
  have hne : a ≠ b := by
    intro h
    have h' := hs.2.1
    rw [h] at h'
    omega
  refine ⟨lt_of_le_of_ne hab hne, fun z hz1 hz2 => ?_⟩
  obtain ⟨hzm, hzc⟩ := sandwich hD ((le_iff_gLE e).1 hz1.le) ((le_iff_gLE e).1 hz2.le) hs.1
  have hoth : ∀ ν, ν ≠ μ → (e z).val.2 ν = (e a).val.2 ν := by
    intro ν hν
    have := hzc ν
    rw [hs.2.2 ν hν] at this
    omega
  have hμ := hzc μ
  rw [hs.2.1] at hμ
  by_cases h : (e z).val.2 μ = (e a).val.2 μ
  · apply hz1.ne
    apply e.injective
    refine (glat_ext hzm fun ν => ?_).symm
    by_cases hν : ν = μ
    · rw [hν]; exact h
    · exact hoth ν hν
  · apply hz2.ne
    apply e.injective
    refine glat_ext (hzm.trans hs.1) fun ν => ?_
    by_cases hν : ν = μ
    · rw [hν, hs.2.1]; omega
    · rw [hoth ν hν, hs.2.2 ν hν]

variable {t : L → L → WithTop ℂ}

lemma mucov_of_step (hD : IsGapData D) (e : L ≃o GLat D) (he : IsGLatIso L t D e) {a b : L} {μ : D.Λ}
    (hs : Step (e a) (e b) μ) : IsMuCov t μ.1 a b :=
  ⟨covBy_of_step hD e hs, (he a b (covBy_of_step hD e hs) μ.1).2 ⟨μ.2, hs⟩⟩

lemma step_of_mucov (e : L ≃o GLat D) (he : IsGLatIso L t D e) {a b : L} {μ : ℂ} (h : IsMuCov t μ a b) :
    ∃ hμ : μ ∈ D.Λ, Step (e a) (e b) ⟨μ, hμ⟩ :=
  (he a b h.1 μ).1 h.2

/-- (L4) for `L(M; (k_μ, κ_μ)_{μ ∈ Λ})`: after a step at `μ` and a step at `ν ≠ μ`, the interval has four elements. -/
lemma card_Icc_of_steps (hD : IsGapData D) (e : L ≃o GLat D) {x x' x'' : L} {μ ν : D.Λ} (hne : μ ≠ ν)
    (hs1 : Step (e x) (e x') μ) (hs2 : Step (e x') (e x'') ν) : Nat.card (Set.Icc x x'') = 4 := by
  classical
  have hac : (e x).val.1 = (e x'').val.1 := hs1.1.trans hs2.1
  have cμ : (e x'').val.2 μ = (e x).val.2 μ + 1 := by rw [hs2.2.2 μ hne, hs1.2.1]
  have cν : (e x'').val.2 ν = (e x).val.2 ν + 1 := by rw [hs2.2.1, hs1.2.2 ν hne.symm]
  have co : ∀ ρ, ρ ≠ μ → ρ ≠ ν → (e x'').val.2 ρ = (e x).val.2 ρ := by
    intro ρ h1 h2
    rw [hs2.2.2 ρ h2, hs1.2.2 ρ h1]
  have hmem : ∀ z : L, z ∈ Set.Icc x x'' → (e z).val.1 = (e x).val.1 ∧
      ∀ ρ, (e x).val.2 ρ ≤ (e z).val.2 ρ ∧ (e z).val.2 ρ ≤ (e x'').val.2 ρ := fun z hz =>
    sandwich hD ((le_iff_gLE e).1 hz.1) ((le_iff_gLE e).1 hz.2) hac
  have hx1 : x ≤ x' := (le_iff_gLE e).2 (gLE_of_step hD hs1)
  have hx2 : x' ≤ x'' := (le_iff_gLE e).2 (gLE_of_step hD hs2)
  -- the fourth element `w`, raised at `ν` only
  obtain ⟨w, hw1, hw2⟩ : ∃ w : GLat D, w.val.1 = (e x).val.1 ∧
      ∀ ρ, w.val.2 ρ = if ρ = ν then (e x).val.2 ρ + 1 else (e x).val.2 ρ := by
    refine ⟨⟨((e x).val.1, fun ρ => if ρ = ν then (e x).val.2 ρ + 1 else (e x).val.2 ρ), fun ρ => ?_⟩,
      rfl, fun _ => rfl⟩
    show (if ρ = ν then (e x).val.2 ρ + 1 else (e x).val.2 ρ) ≤ D.k ρ.1 (e x).val.1
    split_ifs with hρ
    · have hk := (e x'').prop ρ
      rw [← hac, hρ, cν] at hk
      rw [hρ]
      exact hk
    · exact (e x).prop ρ
  have hwle1 : gLE D (e x) w := ⟨hw1.ge, fun ρ => by
    rw [hw1, kappa_self hD ρ, hw2 ρ]
    split_ifs <;> omega⟩
  have hwle2 : gLE D w (e x'') := ⟨hw1.le.trans hac.le, fun ρ => by
    rw [hw1, hac, kappa_self hD ρ, hw2 ρ]
    split_ifs with hρ
    · rw [hρ, cν]; omega
    · by_cases hρμ : ρ = μ
      · rw [hρμ, cμ]; omega
      · rw [co ρ hρμ hρ]; omega⟩
  let f : Set.Icc x x'' → Bool × Bool := fun z =>
    (decide ((e z.1).val.2 μ = (e x).val.2 μ + 1), decide ((e z.1).val.2 ν = (e x).val.2 ν + 1))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨z1, hz1⟩ ⟨z2, hz2⟩ hf12
      obtain ⟨m1, c1⟩ := hmem z1 hz1
      obtain ⟨m2, c2⟩ := hmem z2 hz2
      simp only [f, Prod.mk.injEq, decide_eq_decide] at hf12
      obtain ⟨hA, hB⟩ := hf12
      apply Subtype.ext
      show z1 = z2
      apply e.injective
      refine glat_ext (m1.trans m2.symm) fun ρ => ?_
      have b1 := c1 ρ
      have b2 := c2 ρ
      by_cases hρμ : ρ = μ
      · rw [hρμ] at b1 b2 ⊢
        rw [cμ] at b1 b2
        by_cases hv : (e z1).val.2 μ = (e x).val.2 μ + 1
        · have := hA.1 hv
          omega
        · have := fun h => hv (hA.2 h)
          omega
      · by_cases hρν : ρ = ν
        · rw [hρν] at b1 b2 ⊢
          rw [cν] at b1 b2
          by_cases hv : (e z1).val.2 ν = (e x).val.2 ν + 1
          · have := hB.1 hv
            omega
          · have := fun h => hv (hB.2 h)
            omega
        · rw [co ρ hρμ hρν] at b1 b2
          omega
    · rintro ⟨p, q⟩
      cases p <;> cases q
      · exact ⟨⟨x, le_rfl, hx1.trans hx2⟩, by simp [f]⟩
      · refine ⟨⟨e.symm w, (le_iff_gLE e).2 (by rw [e.apply_symm_apply]; exact hwle1),
          (le_iff_gLE e).2 (by rw [e.apply_symm_apply]; exact hwle2)⟩, ?_⟩
        simp [f, hw2, hne]
      · exact ⟨⟨x', hx1, hx2⟩, by simp [f, hs1.2.1, hs1.2.2 ν hne.symm]⟩
      · exact ⟨⟨x'', hx1.trans hx2, le_rfl⟩, by simp [f, cμ, cν]⟩
  rw [Nat.card_eq_of_bijective f hf]
  simp

end Iso

/-- **Theorem 3.1, "if"**: a labelled lattice isomorphic to `L(M; (k_μ, κ_μ)_{μ ∈ Λ})`, for gap data on a finite
lattice `M` with at least two elements, is admissible. -/
theorem admissible_of_gLatIso {L : Type*} [Lattice L] [BoundedOrder L] (t : L → L → WithTop ℂ) (hD : IsGapData D)
    (h2 : 2 ≤ Fintype.card D.M) (e : L ≃o GLat D) (he : IsGLatIso L t D e) : Admissible L t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (L1)
    intro n c hc
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hstep : ∀ i < n, (e (c i)).val.1 = (e (c (i + 1))).val.1 := by
      intro i hi
      obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.1 (hno i hi)
      obtain ⟨_, hs⟩ := step_of_mucov e he ⟨hc.2.2 i hi, hμ.symm⟩
      exact hs.1
    have hall : ∀ i, i ≤ n → (e (c i)).val.1 = (e (c 0)).val.1 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ j ih => intro hj; rw [← hstep j (by omega), ih (by omega)]
    have hn := hall n le_rfl
    rw [hc.2.1, hc.1] at hn
    have hb : (e ⊥).val.1 = ⊥ := by
      obtain ⟨z, hz⟩ : ∃ z : L, e z = (⟨(⊥, fun _ => 0), fun _ => Nat.zero_le _⟩ : GLat D) := e.surjective _
      have := (le_iff_gLE e).1 (bot_le : (⊥ : L) ≤ z)
      rw [hz] at this
      exact le_bot_iff.mp this.1
    have htop : (e ⊤).val.1 = ⊤ := by
      obtain ⟨z, hz⟩ : ∃ z : L, e z = (⟨(⊤, fun μ => D.k μ.1 ⊤), fun _ => le_rfl⟩ : GLat D) := e.surjective _
      have := (le_iff_gLE e).1 (le_top : z ≤ (⊤ : L))
      rw [hz] at this
      exact top_le_iff.mp this.1
    rw [hb, htop] at hn
    have hsub := subsingleton_of_bot_eq_top hn.symm
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  · -- (L2)
    intro μ x x' s hxx'
    obtain ⟨hμ, hs⟩ := step_of_mucov e he hxx'
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · have hne' : gSup hD (e x) (e s) ≠ gSup hD (e x') (e s) := by
        rw [← e_sup hD e, ← e_sup hD e]
        exact fun h => hne (e.injective h)
      have hst := step_sup hD hs (e s) hne'
      rw [← e_sup hD e, ← e_sup hD e] at hst
      exact mucov_of_step hD e he hst
    · have hne' : gInf (e x) (e s) ≠ gInf (e x') (e s) := by
        rw [← e_inf hD e, ← e_inf hD e]
        exact fun h => hne (e.injective h)
      have hst := step_inf hs (e s) hne'
      rw [← e_inf hD e, ← e_inf hD e] at hst
      exact mucov_of_step hD e he hst
  · -- (L3), upper covers
    intro μ x y y' h1 h2
    obtain ⟨hμ, hs1⟩ := step_of_mucov e he h1
    obtain ⟨_, hs2'⟩ := step_of_mucov e he h2
    have hs2 : Step (e x) (e y') ⟨μ, hμ⟩ := hs2'
    apply e.injective
    refine glat_ext (hs1.1.symm.trans hs2.1) fun ν => ?_
    by_cases hν : ν = ⟨μ, hμ⟩
    · rw [hν, hs1.2.1, hs2.2.1]
    · rw [hs1.2.2 ν hν, hs2.2.2 ν hν]
  · -- (L3), lower covers
    intro μ x x' y h1 h2
    obtain ⟨hμ, hs1⟩ := step_of_mucov e he h1
    obtain ⟨_, hs2'⟩ := step_of_mucov e he h2
    have hs2 : Step (e x') (e y) ⟨μ, hμ⟩ := hs2'
    apply e.injective
    refine glat_ext (hs1.1.trans hs2.1.symm) fun ν => ?_
    by_cases hν : ν = ⟨μ, hμ⟩
    · have a1 := hs1.2.1
      have a2 := hs2.2.1
      rw [hν]
      omega
    · rw [← hs1.2.2 ν hν, ← hs2.2.2 ν hν]
  · -- (L4)
    intro μ ν x x' x'' h1 h2 hμν
    obtain ⟨hμ, hs1⟩ := step_of_mucov e he h1
    obtain ⟨hν, hs2⟩ := step_of_mucov e he h2
    exact card_Icc_of_steps hD e (fun h => hμν (congrArg Subtype.val h)) hs1 hs2

end Struct

open Struct

/-- **Theorem 3.1** (`thm:structure`), "if". -/
theorem thm_structure_if (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) :
    (∃ D : GapData, 2 ≤ Fintype.card D.M ∧ IsGapData D ∧
        (↑D.Λ : Set ℂ) = {μ : ℂ | ∃ x y : L, x ⋖ y ∧ t x y = (μ : WithTop ℂ)} ∧
        ∃ e : L ≃o GLat D, IsGLatIso L t D e) → Admissible L t := by
  rintro ⟨D, h2, hD, -, e, he⟩
  exact admissible_of_gLatIso t hD h2 e he

end FinInv
