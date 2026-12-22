import ISP.DoubCore

/-!
# Theorem 9.1 and Lemma 9.2 (admissibility of Day's doubling and bad-pair invariance)

This file proves:
- `ISP.thm_F3` (Theorem 9.1): for a finite lattice `M`, convex `C ⊆ M`, and admissible `(M, δ)`,
  Day's doubling `(M[C], doubAssign δ)` is admissible iff `C` satisfies `(D1)`–`(D3)`.
- `ISP.lem_badpairinv` (Lemma 9.2): every doubling-generated assignment is bad-pair-free.
-/

namespace ISP
namespace DoubCore

/-! ### 1. Theorem 9.1: Necessity of `(D1)`–`(D3)` -/

section DayDoubling

variable {M : Type*} [Lattice M] [BoundedOrder M] {δ : M → M → Bool} {C : Set M}

/-- Necessity of `(D1)` and `(D2)` from admissibility of `M[C]`. -/
private lemma doubCond_D1_D2_of_isAdmissible (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (hAdm' : IsAdmissible (DoubCarrier M C) (doubAssign δ))
    {p q : M} (hpq : IsOneCov δ p q) :
    ¬ (p ∈ C ∧ q ∈ C) ∧ ((∃ c ∈ C, p ≤ c ∧ ¬ q ≤ c) → p ∈ C) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, hq⟩
    have hne : doubProj (doubBot p hp) ≠ doubProj (doubBot q hq) := hpq.1.ne
    have h1 : IsOneCov (doubAssign δ) (doubBot p hp) (doubTop p hp) :=
      ⟨covBy_doubBot_doubTop hT hp, doubAssign_eq_true_of_proj_eq rfl⟩
    have h2 : IsOneCov (doubAssign δ) (doubBot p hp) (doubBot q hq) := by
      refine ⟨(day_covBy_iff_of_ne hC hT hne).mpr ?_, ?_⟩
      · refine ⟨(le_iff_twistLE hT _ _).mpr ⟨hpq.1.le, fun h _ _ => Bool.noConfusion h⟩, hpq.1,
          fun _ _ => ⟨hq, rfl⟩, fun h _ => Bool.noConfusion h⟩
      · rw [doubAssign_eq_of_proj_ne hne]; exact hpq.2
    have heq := unique_upper_oneCov hAdm' h1 h2
    exact hpq.1.ne (congrArg doubProj heq)
  · rintro ⟨c, hc, hpc, hnqc⟩
    by_contra hp
    let u : DoubCarrier M C := ⟨(p, false), Or.inr rfl⟩
    let v : DoubCarrier M C := ⟨(q, false), Or.inr rfl⟩
    have hne : doubProj u ≠ doubProj v := hpq.1.ne
    have huv : IsOneCov (doubAssign δ) u v := by
      refine ⟨(day_covBy_iff_of_ne hC hT hne).mpr ?_, ?_⟩
      · refine ⟨(le_iff_twistLE hT _ _).mpr ⟨hpq.1.le, fun h _ _ => Bool.noConfusion h⟩, hpq.1,
          fun _ hp' => absurd hp' hp, fun h _ => Bool.noConfusion h⟩
      · rw [doubAssign_eq_of_proj_ne hne]; exact hpq.2
    have huy : u ≤ doubTop c hc := (le_iff_twistLE hT _ _).mpr ⟨hpc, fun h _ _ => Bool.noConfusion h⟩
    have hnvy : ¬ v ≤ doubTop c hc := fun h => hnqc ((le_iff_twistLE hT _ _).mp h).1
    have huc : u ≤ doubBot c hc := (le_iff_twistLE hT _ _).mpr ⟨hpc, fun h _ _ => Bool.noConfusion h⟩
    have hfalse := (hAdm'.2.2.1 u v (doubTop c hc) huv huy hnvy).1
      (doubBot c hc) (doubTop c hc) huc le_rfl (covBy_doubBot_doubTop hT hc)
    have htrue : doubAssign δ (doubBot c hc) (doubTop c hc) = true :=
      doubAssign_eq_true_of_proj_eq rfl
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- Necessity of `(D1)`–`(D3)` from admissibility of `M[C]`. -/
theorem doubCond_of_isAdmissible (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (hAdm' : IsAdmissible (DoubCarrier M C) (doubAssign δ)) : DoubCond δ C := by
  intro p q hpq
  rcases doubCond_D1_D2_of_isAdmissible hC hT hAdm' hpq with ⟨hD1, hD2⟩
  refine ⟨hD1, hD2, ?_⟩
  let hCd := isConvex_dual hC
  let _ : Lattice (DoubCarrier Mᵒᵈ (dualSet C)) := twistedLattice (twistCond_of_isConvex hCd)
  let _ : BoundedOrder (DoubCarrier Mᵒᵈ (dualSet C)) := twistedBoundedOrder (twistCond_of_isConvex hCd)
  have hT' : IsTwistedLat (dualRel (fun (_ _ : M) => False)) _ _ :=
    isTwistedLat_twisted (twistCond_of_isConvex hCd)
  have hAdmD : IsAdmissible (DoubCarrier Mᵒᵈ (dualSet C)) (doubAssign (dualAssign δ)) :=
    isAdmissible_of_orderIso (doubFlip hT hT')
      (fun u v _ => doubFlip_doubAssign hT hT' u v)
      (isAdmissible_dual_iff.mpr hAdm')
  have hD2d := (doubCond_D1_D2_of_isAdmissible hCd hT' hAdmD
    (isOneCov_dual_iff.mpr hpq)).2
  rintro ⟨c, hc, hcq, hncp⟩
  exact hD2d ⟨OrderDual.toDual c, hc, hcq, hncp⟩

/-! ### 2. Theorem 9.1: Sufficiency of `(D1)`–`(D3)` -/

private lemma doub_A1 (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB) (hAdm : IsAdmissible M δ) :
    ∀ n c, IsMaxChain (⊥ : DoubCarrier M C) ⊤ n c →
      ∃ i < n, IsInfCov (doubAssign δ) (c i) (c (i + 1)) := by
  intro n c hc
  rcases isMaxChain_proj (twistCond_of_isConvex hC) hT hc with ⟨m, c', hc', hfwd, _⟩
  rw [doubProj_bot hT, doubProj_top hT] at hc'
  rcases hAdm.1 m c' hc' with ⟨j, hj, hcov, hinf⟩
  rcases hfwd j hj with ⟨i, hi, h1, h2⟩
  have hne : doubProj (c i) ≠ doubProj (c (i + 1)) := by rw [h1, h2]; exact hcov.ne
  exact ⟨i, hi, hc.2.2 i hi, by rw [doubAssign_eq_of_proj_ne hne, h1, h2]; exact hinf⟩

private lemma doub_A2 (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB) (hAdm : IsAdmissible M δ) :
    ∀ a b : DoubCarrier M C,
      (∃ n c, IsMaxChain a b n c ∧ ∀ i < n, IsOneCov (doubAssign δ) (c i) (c (i + 1))) →
      ∀ k d, IsMaxChain a b k d → ∀ i < k, IsOneCov (doubAssign δ) (d i) (d (i + 1)) := by
  intro a b ⟨n, c, hc, h1⟩ k d hd i hi
  by_cases heq : doubProj (d i) = doubProj (d (i + 1))
  · exact ⟨hd.2.2 i hi, doubAssign_eq_true_of_proj_eq heq⟩
  · rcases isMaxChain_proj (twistCond_of_isConvex hC) hT hc with ⟨mc, c', hc', hfwdc, _⟩
    have hc'1 : ∀ j < mc, IsOneCov δ (c' j) (c' (j + 1)) := by
      intro j hj
      rcases hfwdc j hj with ⟨r, hr, h1r, h2r⟩
      have hne : doubProj (c r) ≠ doubProj (c (r + 1)) := by
        rw [h1r, h2r]; exact (hc'.2.2 j hj).ne
      have htrue := (h1 r hr).2
      rw [doubAssign_eq_of_proj_ne hne, h1r, h2r] at htrue
      exact ⟨hc'.2.2 j hj, htrue⟩
    rcases isMaxChain_proj (twistCond_of_isConvex hC) hT hd with ⟨md, d', hd', _, hbwdd⟩
    rcases hbwdd i hi heq with ⟨j, hj, h1j, h2j⟩
    have hres := hAdm.2.1 _ _ ⟨mc, c', hc', hc'1⟩ md d' hd' j hj
    refine ⟨hd.2.2 i hi, ?_⟩
    rw [doubAssign_eq_of_proj_ne heq, ← h1j, ← h2j]
    exact hres.2

/-- Verification of `(A3)` at a new `1`-cover `(c, 0) ⋖ (c, 1)` in `M[C]`. -/
private lemma doub_A3_new (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB) (hD : DoubCond δ C)
    {c : M} (hc : c ∈ C) {υ : DoubCarrier M C}
    (hχυ : doubBot c hc ≤ υ) (hn : ¬ doubTop c hc ≤ υ) :
    (∀ a b, doubBot c hc ≤ a → b ≤ υ → a ⋖ b → doubAssign δ a b = false) ∧
    (∃ e : Set.Icc (doubBot c hc) υ × Bool ≃o Set.Icc (doubBot c hc) (doubTop c hc ⊔ υ),
      (∀ w : Set.Icc (doubBot c hc) υ, (e (w, false)).val = w.val) ∧
      (∀ w : Set.Icc (doubBot c hc) υ, (e (w, true)).val = w.val ⊔ doubTop c hc)) ∧
    ∀ w : DoubCarrier M C, doubBot c hc ≤ w → w ≤ υ →
      IsOneCov (doubAssign δ) w (w ⊔ doubTop c hc) := by
  have hcc' : c ≤ doubProj υ := ((le_iff_twistLE hT _ _).mp hχυ).1
  have hυC : doubProj υ ∈ C := by
    by_contra hnc; exact hn ((le_iff_twistLE hT _ _).mpr ⟨hcc', fun _ hc' _ => absurd hc' hnc⟩)
  have hυ2 : υ.val.2 = false := by
    cases h2 : υ.val.2
    · rfl
    · exfalso; exact hn ((le_iff_twistLE hT _ _).mpr ⟨hcc', fun _ _ h' => Bool.noConfusion (h2.symm.trans h')⟩)
  have hw_mem : ∀ w : DoubCarrier M C, doubBot c hc ≤ w → w ≤ υ →
      doubProj w ∈ C ∧ w.val.2 = false := by
    intro w h1 h2
    have h1' := ((le_iff_twistLE hT _ _).mp h1).1
    have h2' := (le_iff_twistLE hT _ _).mp h2
    have hwC : doubProj w ∈ C := hC c (doubProj w) (doubProj υ) hc hυC h1' h2'.1
    have hw2 : w.val.2 = false := by
      cases h : w.val.2
      · rfl
      · exact False.elim (h2'.2 h hυC hυ2)
    exact ⟨hwC, hw2⟩
  have hw_sup : ∀ (w : DoubCarrier M C) (h1 : doubBot c hc ≤ w) (h2 : w ≤ υ),
      w ⊔ doubTop c hc = doubTop (doubProj w) (hw_mem w h1 h2).1 := by
    intro w h1 h2
    have hproj : doubProj (w ⊔ doubTop c hc) = doubProj w := by
      rw [doubProj_sup hT]; exact sup_eq_left.mpr ((le_iff_twistLE hT _ _).mp h1).1
    have hmem : doubProj (w ⊔ doubTop c hc) ∈ C := by rw [hproj]; exact (hw_mem w h1 h2).1
    have hsnd : (w ⊔ doubTop c hc).val.2 = true := by
      cases h : (w ⊔ doubTop c hc).val.2
      · exfalso
        exact ((le_iff_twistLE hT _ _).mp (le_sup_right : doubTop c hc ≤ w ⊔ doubTop c hc)).2
          rfl hmem h
      · rfl
    exact Subtype.ext (Prod.ext hproj hsnd)
  have htop_proj : doubProj (doubTop c hc ⊔ υ) = doubProj υ := by
    rw [doubProj_sup hT]; exact sup_eq_right.mpr hcc'
  have hzle : ∀ z : Set.Icc (doubBot c hc) (doubTop c hc ⊔ υ), doubProj z.val ≤ doubProj υ := by
    intro z
    have h : doubProj z.val ≤ doubProj (doubTop c hc ⊔ υ) := ((le_iff_twistLE hT _ _).mp z.prop.2).1
    rwa [htop_proj] at h
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb hab
    rcases hw_mem a ha (le_trans hab.le hb) with ⟨haC, ha2⟩
    rcases hw_mem b (le_trans ha hab.le) hb with ⟨hbC, hb2⟩
    have hne : doubProj a ≠ doubProj b := fun heq =>
      hab.ne (Subtype.ext (Prod.ext heq (ha2.trans hb2.symm)))
    have hproj : doubProj a ⋖ doubProj b :=
      proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT hab hne
    rw [doubAssign_eq_of_proj_ne hne]
    cases hδ : δ (doubProj a) (doubProj b)
    · rfl
    · exact False.elim ((hD _ _ ⟨hproj, hδ⟩).1 ⟨haC, hbC⟩)
  · have hzC : ∀ z : Set.Icc (doubBot c hc) (doubTop c hc ⊔ υ), doubProj z.val ∈ C := fun z =>
      hC c (doubProj z.val) (doubProj υ) hc hυC ((le_iff_twistLE hT _ _).mp z.prop.1).1 (hzle z)
    let toF : Set.Icc (doubBot c hc) υ × Bool → Set.Icc (doubBot c hc) (doubTop c hc ⊔ υ) :=
      fun p => match p.2 with
        | false => ⟨p.1.val, p.1.prop.1, le_trans p.1.prop.2 le_sup_right⟩
        | true => ⟨p.1.val ⊔ doubTop c hc, le_trans p.1.prop.1 le_sup_left,
            sup_le (le_trans p.1.prop.2 le_sup_right) le_sup_left⟩
    let invF : Set.Icc (doubBot c hc) (doubTop c hc ⊔ υ) → Set.Icc (doubBot c hc) υ × Bool :=
      fun z => (⟨doubBot (doubProj z.val) (hzC z),
        (le_iff_twistLE hT _ _).mpr ⟨((le_iff_twistLE hT _ _).mp z.prop.1).1,
          fun h _ _ => Bool.noConfusion h⟩,
        (le_iff_twistLE hT _ _).mpr ⟨hzle z, fun h _ _ => Bool.noConfusion h⟩⟩, z.val.val.2)
    refine ⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ },
      fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨w, b⟩
      rcases hw_mem w.val w.prop.1 w.prop.2 with ⟨hwC, hw2⟩
      cases b
      · exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext rfl hw2.symm))) hw2
      · have h := hw_sup w.val w.prop.1 w.prop.2
        have hp : doubProj (w.val ⊔ doubTop c hc) = doubProj w.val := by rw [h]; rfl
        have hs : (w.val ⊔ doubTop c hc).val.2 = true := by rw [h]; rfl
        exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext hp hw2.symm))) hs
    · intro z
      apply Subtype.ext
      dsimp only [toF, invF]
      have hbz : z.val.val.2 = false ∨ z.val.val.2 = true := by cases z.val.val.2 <;> simp
      rcases hbz with hz2 | hz2
      · simp only [hz2]; exact Subtype.ext (Prod.ext rfl hz2.symm)
      · simp only [hz2]
        have h1 : doubBot c hc ≤ doubBot (doubProj z.val) (hzC z) :=
          (le_iff_twistLE hT _ _).mpr ⟨((le_iff_twistLE hT _ _).mp z.prop.1).1,
            fun h _ _ => Bool.noConfusion h⟩
        have h2 : doubBot (doubProj z.val) (hzC z) ≤ υ :=
          (le_iff_twistLE hT _ _).mpr ⟨hzle z, fun h _ _ => Bool.noConfusion h⟩
        rw [hw_sup _ h1 h2]
        exact Subtype.ext (Prod.ext rfl hz2.symm)
    · rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩
      rcases hw_mem w₁.val w₁.prop.1 w₁.prop.2 with ⟨hw1C, hw12⟩
      rcases hw_mem w₂.val w₂.prop.1 w₂.prop.2 with ⟨hw2C, hw22⟩
      have hle_w : w₁ ≤ w₂ ↔ doubProj w₁.val ≤ doubProj w₂.val := by
        change w₁.val ≤ w₂.val ↔ _; rw [le_iff_twistLE hT]
        exact ⟨fun h => h.1, fun h => ⟨h, fun ht _ _ => Bool.noConfusion (hw12.symm.trans ht)⟩⟩
      change (toF (w₁, b₁)).val ≤ (toF (w₂, b₂)).val ↔ w₁ ≤ w₂ ∧ b₁ ≤ b₂
      rw [hle_w]
      cases b₁ <;> cases b₂
      · simp only [toF, le_iff_twistLE hT, twistLE, le_refl, and_true]
        exact ⟨fun h => h.1, fun h => ⟨h, fun ht _ _ => Bool.noConfusion (hw12.symm.trans ht)⟩⟩
      · simp only [toF, hw_sup w₂.val w₂.prop.1 w₂.prop.2, le_iff_twistLE hT, twistLE]
        exact ⟨fun h => ⟨h.1, by decide⟩, fun h => ⟨h.1, fun _ _ hf => Bool.noConfusion hf⟩⟩
      · simp only [toF, hw_sup w₁.val w₁.prop.1 w₁.prop.2, le_iff_twistLE hT, twistLE]
        exact ⟨fun h => False.elim (h.2 rfl hw2C hw22), fun h => absurd h.2 (by decide)⟩
      · simp only [toF, hw_sup w₁.val w₁.prop.1 w₁.prop.2, hw_sup w₂.val w₂.prop.1 w₂.prop.2,
          le_iff_twistLE hT, twistLE, le_refl, and_true]
        exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ hf => Bool.noConfusion hf⟩⟩
  · intro w h1 h2
    rcases hw_mem w h1 h2 with ⟨hwC, hw2⟩
    have hw_eq : w = doubBot (doubProj w) hwC := Subtype.ext (Prod.ext rfl hw2)
    have hsup : w ⊔ doubTop c hc = doubTop (doubProj w) hwC := hw_sup w h1 h2
    have hcov : w ⋖ doubTop (doubProj w) hwC := by
      have h := covBy_doubBot_doubTop hT hwC; rwa [← hw_eq] at h
    rw [hsup]
    exact ⟨hcov, doubAssign_eq_true_of_proj_eq rfl⟩

/-- Verification of `(A3)` at a lifted `1`-cover `χ ⋖ χ'` (`π χ ≠ π χ'`) in `M[C]`. -/
private lemma doub_A3_lift (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (hAdm : IsAdmissible M δ) (hD : DoubCond δ C)
    {χ χ' υ : DoubCarrier M C} (h1 : IsOneCov (doubAssign δ) χ χ')
    (hne : doubProj χ ≠ doubProj χ') (hχυ : χ ≤ υ) (hn : ¬ χ' ≤ υ) :
    (∀ a b, χ ≤ a → b ≤ υ → a ⋖ b → doubAssign δ a b = false) ∧
    (∃ e : Set.Icc χ υ × Bool ≃o Set.Icc χ (χ' ⊔ υ),
      (∀ w : Set.Icc χ υ, (e (w, false)).val = w.val) ∧
      (∀ w : Set.Icc χ υ, (e (w, true)).val = w.val ⊔ χ')) ∧
    ∀ w : DoubCarrier M C, χ ≤ w → w ≤ υ → IsOneCov (doubAssign δ) w (w ⊔ χ') := by
  set p := doubProj χ
  set q := doubProj χ'
  set y := doubProj υ
  have hcov_pq : p ⋖ q := proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h1.1 hne
  have hδ_pq : δ p q = true := by
    have := h1.2; rwa [doubAssign_eq_of_proj_ne hne] at this
  have hpq : IsOneCov δ p q := ⟨hcov_pq, hδ_pq⟩
  rcases hD p q hpq with ⟨hD1, hD2, _⟩
  have hχ'2 : χ'.val.2 = false := by
    cases h2 : χ'.val.2
    · rfl
    · exfalso
      have hqC : q ∈ C := doubCarrier_mem_of_snd_true h2
      have hpC : p ∈ C := ((day_covBy_iff_of_ne hC hT hne).mp h1.1).2.2.2 h2 hqC |>.1
      exact hD1 ⟨hpC, hqC⟩
  have hχ2_of_pC : p ∈ C → χ.val.2 = true := fun hpC => by
    cases h2 : χ.val.2
    · exfalso
      have hqC := ((day_covBy_iff_of_ne hC hT hne).mp h1.1).2.2.1 h2 hpC |>.1
      exact hD1 ⟨hpC, hqC⟩
    · rfl
  have hproj_le : ∀ {u v : DoubCarrier M C}, u ≤ v → doubProj u ≤ doubProj v :=
    fun h => ((le_iff_twistLE hT _ _).mp h).1
  have hpy : p ≤ y := hproj_le hχυ
  have hnqy : ¬ q ≤ y := fun hqy =>
    hn ((le_iff_twistLE hT _ _).mpr ⟨hqy, fun h _ _ => Bool.noConfusion (hχ'2.symm.trans h)⟩)
  rcases hAdm.2.2.1 p q y hpq hpy hnqy with ⟨hMinf, ⟨eM, heM0, heM1⟩, hMcov⟩
  have hno_new : ∀ (c : M) (hc : c ∈ C), ¬ (χ ≤ doubBot c hc ∧ doubTop c hc ≤ χ' ⊔ υ) := by
    rintro c hc ⟨h1c, h2c⟩
    have hpc : p ≤ c := hproj_le h1c
    have hcqy : c ≤ q ⊔ y := by have h := hproj_le h2c; rwa [doubProj_sup hT] at h
    set t := eM.symm ⟨c, hpc, hcqy⟩
    have ht : (eM t).val = c := congrArg Subtype.val (eM.apply_symm_apply ⟨c, hpc, hcqy⟩)
    cases hb : t.2 with
    | false =>
      have hce : c = t.1.val := by
        have := heM0 t.1; rw [← hb] at this; exact ht.symm.trans this
      have hpC : p ∈ C := hD2 ⟨c, hc, hpc, fun hqc => hnqy (le_trans hqc (hce ▸ t.1.prop.2))⟩
      exact ((le_iff_twistLE hT _ _).mp h1c).2 (hχ2_of_pC hpC) hc rfl
    | true =>
      have hce : c = t.1.val ⊔ q := by
        have := heM1 t.1; rw [← hb] at this; exact ht.symm.trans this
      have hncy : ¬ c ≤ y := fun hcy => hnqy (le_trans (hce ▸ le_sup_right) hcy)
      have hqyC : q ⊔ y ∈ C := by
        rw [sup_comm]
        exact (hD y (y ⊔ q) (hMcov y hpy le_rfl)).2.2 ⟨c, hc, by rwa [sup_comm], hncy⟩
      have hsupC : doubProj (χ' ⊔ υ) ∈ C := by rw [doubProj_sup hT]; exact hqyC
      have hsup2 : (χ' ⊔ υ).val.2 = true := by
        cases hs : (χ' ⊔ υ).val.2
        · exact False.elim (((le_iff_twistLE hT _ _).mp h2c).2 rfl hsupC hs)
        · rfl
      have hυ2 : υ.val.2 = true := by
        cases hv : υ.val.2
        · exfalso
          have hle1 : χ' ≤ doubBot (q ⊔ y) hqyC :=
            (le_iff_twistLE hT _ _).mpr ⟨le_sup_left, fun h _ _ => Bool.noConfusion (hχ'2.symm.trans h)⟩
          have hle2 : υ ≤ doubBot (q ⊔ y) hqyC :=
            (le_iff_twistLE hT _ _).mpr ⟨le_sup_right, fun h _ _ => Bool.noConfusion (hv.symm.trans h)⟩
          exact ((le_iff_twistLE hT _ _).mp (sup_le hle1 hle2)).2 hsup2 hqyC rfl
        · rfl
      have hpC : p ∈ C := hD2 ⟨y, doubCarrier_mem_of_snd_true hυ2, hpy, hnqy⟩
      exact ((le_iff_twistLE hT _ _).mp h1c).2 (hχ2_of_pC hpC) hc rfl
  -- `doubProj` is order-reflecting and surjective on `[χ, χ' ⊔ υ] → [p, q ⊔ y]`.
  have hrefl : ∀ a b : Set.Icc χ (χ' ⊔ υ), doubProj a.val ≤ doubProj b.val → a ≤ b := by
    intro a b hab
    change a.val ≤ b.val; rw [le_iff_twistLE hT]
    refine ⟨hab, fun ha2 hbC hb2 => ?_⟩
    have hχ2 : χ.val.2 = false := by
      cases h : χ.val.2
      · rfl
      · exact False.elim (((le_iff_twistLE hT _ _).mp b.prop.1).2 h hbC hb2)
    have haC : doubProj a.val ∈ C := doubCarrier_mem_of_snd_true ha2
    have hpa : doubProj χ ≤ doubProj a.val := hproj_le a.prop.1
    have h1a : χ ≤ doubBot (doubProj a.val) haC :=
      (le_iff_twistLE hT _ _).mpr ⟨hpa, fun h _ _ => Bool.noConfusion (hχ2.symm.trans h)⟩
    have h2a : doubTop (doubProj a.val) haC ≤ χ' ⊔ υ := by
      have heq : doubTop (doubProj a.val) haC = a.val := Subtype.ext (Prod.ext rfl ha2.symm)
      rw [heq]; exact a.prop.2
    exact hno_new (doubProj a.val) haC ⟨h1a, h2a⟩
  have hle_iff : ∀ a b : Set.Icc χ (χ' ⊔ υ), doubProj a.val ≤ doubProj b.val ↔ a ≤ b :=
    fun a b => ⟨hrefl a b, fun h => hproj_le h⟩
  let toIcc : Set.Icc χ (χ' ⊔ υ) → Set.Icc p (q ⊔ y) := fun a =>
    ⟨doubProj a.val, hproj_le a.prop.1, by have h := hproj_le a.prop.2; rwa [doubProj_sup hT] at h⟩
  have hsurj : Function.Surjective toIcc := by
    intro m
    let m₀ : DoubCarrier M C := ⟨(m.val, false), Or.inr rfl⟩
    let w : DoubCarrier M C := (χ ⊔ m₀) ⊓ (χ' ⊔ υ)
    refine ⟨⟨w, le_inf le_sup_left (le_trans hχυ le_sup_right), inf_le_right⟩, Subtype.ext ?_⟩
    change doubProj w = m.val
    rw [doubProj_inf hT, doubProj_sup hT, doubProj_sup hT]
    change (p ⊔ m.val) ⊓ (q ⊔ y) = m.val
    rw [sup_eq_right.mpr m.prop.1, inf_eq_left.mpr m.prop.2]
  let φ : Set.Icc χ (χ' ⊔ υ) ≃o Set.Icc p (q ⊔ y) :=
    OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff toIcc hle_iff) hsurj
  have hφ_val : ∀ a : Set.Icc χ (χ' ⊔ υ), (φ a).val = doubProj a.val := fun _ => rfl
  have hφ_inj : ∀ a b : Set.Icc χ (χ' ⊔ υ), doubProj a.val = doubProj b.val → a.val = b.val :=
    fun a b h => congrArg Subtype.val (φ.injective (Subtype.ext h))
  refine ⟨?_, ?_, ?_⟩
  · intro a b hxa hby hab
    have ha : a ∈ Set.Icc χ (χ' ⊔ υ) := ⟨hxa, le_trans (le_trans hab.le hby) le_sup_right⟩
    have hb : b ∈ Set.Icc χ (χ' ⊔ υ) := ⟨le_trans hxa hab.le, le_trans hby le_sup_right⟩
    have hne_ab : doubProj a ≠ doubProj b := fun h => hab.ne (hφ_inj ⟨a, ha⟩ ⟨b, hb⟩ h)
    have hcov_ab : doubProj a ⋖ doubProj b :=
      proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT hab hne_ab
    rw [doubAssign_eq_of_proj_ne hne_ab]
    exact hMinf _ _ (hproj_le hxa) (hproj_le hby) hcov_ab
  · have hυ_mem : υ ∈ Set.Icc χ (χ' ⊔ υ) := ⟨hχυ, le_sup_right⟩
    let φsub : Set.Icc χ υ ≃o Set.Icc p y :=
      { toFun := fun w => ⟨doubProj w.val, hproj_le w.prop.1, hproj_le w.prop.2⟩
        invFun := fun m =>
          let z := φ.symm ⟨m.val, m.prop.1, le_trans m.prop.2 le_sup_right⟩
          ⟨z.val, z.prop.1, hrefl z ⟨υ, hυ_mem⟩ (by
            have hz : (φ z).val = m.val := congrArg Subtype.val (φ.apply_symm_apply _)
            rw [hφ_val] at hz; rw [hz]; exact m.prop.2)⟩
        left_inv := fun w => Subtype.ext (hφ_inj _ ⟨w.val, w.prop.1, le_trans w.prop.2 le_sup_right⟩
          (congrArg Subtype.val (φ.apply_symm_apply
            ⟨doubProj w.val, hproj_le w.prop.1, le_trans (hproj_le w.prop.2) le_sup_right⟩)))
        right_inv := fun m => Subtype.ext (by
          have hz : (φ (φ.symm ⟨m.val, m.prop.1, le_trans m.prop.2 le_sup_right⟩)).val = m.val :=
            congrArg Subtype.val (φ.apply_symm_apply _)
          exact hz)
        map_rel_iff' := fun {a b} =>
          hle_iff ⟨a.val, a.prop.1, le_trans a.prop.2 le_sup_right⟩
            ⟨b.val, b.prop.1, le_trans b.prop.2 le_sup_right⟩ }
    let g₁p : Set.Icc χ υ × Bool ≃o Set.Icc p y × Bool :=
      { toFun := fun r => (φsub r.1, r.2)
        invFun := fun r => (φsub.symm r.1, r.2)
        left_inv := fun r => Prod.ext (φsub.left_inv r.1) rfl
        right_inv := fun r => Prod.ext (φsub.right_inv r.1) rfl
        map_rel_iff' := fun {_ _} => by simp [Prod.le_def] }
    refine ⟨g₁p.trans (eM.trans φ.symm), fun w => ?_, fun w => ?_⟩
    · apply hφ_inj _ ⟨w.val, w.prop.1, le_trans w.prop.2 le_sup_right⟩
      have h1' : (φ (φ.symm (eM (φsub w, false)))).val = (eM (φsub w, false)).val :=
        congrArg Subtype.val (φ.apply_symm_apply _)
      rw [hφ_val, heM0] at h1'; exact h1'
    · apply hφ_inj _ ⟨w.val ⊔ χ', le_trans w.prop.1 le_sup_left,
        sup_le (le_trans w.prop.2 le_sup_right) le_sup_left⟩
      have h1' : (φ (φ.symm (eM (φsub w, true)))).val = (eM (φsub w, true)).val :=
        congrArg Subtype.val (φ.apply_symm_apply _)
      rw [hφ_val, heM1] at h1'
      rw [doubProj_sup hT]; exact h1'
  · intro w hxw hwy
    have hMc : IsOneCov δ (doubProj w) (doubProj w ⊔ q) :=
      hMcov (doubProj w) ((le_iff_twistLE hT _ _).mp hxw).1 ((le_iff_twistLE hT _ _).mp hwy).1
    have hproj_sup : doubProj (w ⊔ χ') = doubProj w ⊔ q := doubProj_sup hT w χ'
    have hne_w : doubProj w ≠ doubProj (w ⊔ χ') := by rw [hproj_sup]; exact hMc.1.ne
    have hcov_w : w ⋖ w ⊔ χ' := by
      refine ⟨lt_of_le_of_ne le_sup_left (fun h => hne_w (congrArg doubProj h)), fun z h1z h2z => ?_⟩
      have hw_mem : w ∈ Set.Icc χ (χ' ⊔ υ) := ⟨hxw, le_trans hwy le_sup_right⟩
      have hz_mem : z ∈ Set.Icc χ (χ' ⊔ υ) :=
        ⟨le_trans hxw h1z.le, le_trans h2z.le (sup_le (le_trans hwy le_sup_right) le_sup_left)⟩
      have hws_mem : w ⊔ χ' ∈ Set.Icc χ (χ' ⊔ υ) :=
        ⟨le_trans hxw le_sup_left, sup_le (le_trans hwy le_sup_right) le_sup_left⟩
      have hlt1 : doubProj w < doubProj z :=
        lt_of_le_of_ne ((le_iff_twistLE hT _ _).mp h1z.le).1 (fun h => h1z.ne (hφ_inj ⟨w, hw_mem⟩ ⟨z, hz_mem⟩ h))
      have hlt2 : doubProj z < doubProj w ⊔ q := by
        rw [← hproj_sup]
        exact lt_of_le_of_ne ((le_iff_twistLE hT _ _).mp h2z.le).1
          (fun h => h2z.ne (hφ_inj ⟨z, hz_mem⟩ ⟨w ⊔ χ', hws_mem⟩ h))
      exact hMc.1.2 hlt1 hlt2
    refine ⟨hcov_w, ?_⟩
    rw [doubAssign_eq_of_proj_ne hne_w, hproj_sup]
    exact hMc.2

private lemma doub_A3 (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (hAdm : IsAdmissible M δ) (hD : DoubCond δ C) :
    ∀ χ χ' υ : DoubCarrier M C, IsOneCov (doubAssign δ) χ χ' → χ ≤ υ → ¬ χ' ≤ υ →
      (∀ a b, χ ≤ a → b ≤ υ → a ⋖ b → doubAssign δ a b = false) ∧
      (∃ e : Set.Icc χ υ × Bool ≃o Set.Icc χ (χ' ⊔ υ),
        (∀ w : Set.Icc χ υ, (e (w, false)).val = w.val) ∧
        (∀ w : Set.Icc χ υ, (e (w, true)).val = w.val ⊔ χ')) ∧
      ∀ w : DoubCarrier M C, χ ≤ w → w ≤ υ → IsOneCov (doubAssign δ) w (w ⊔ χ') := by
  intro χ χ' υ h1 hχυ hn
  by_cases heq : doubProj χ = doubProj χ'
  · set c := doubProj χ
    rcases eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT h1.1 heq with
      ⟨hc, hχ_eq, hχ'_eq⟩
    change χ = doubBot c hc at hχ_eq
    change χ' = doubTop c hc at hχ'_eq
    rw [hχ_eq] at hχυ ⊢
    rw [hχ'_eq] at hn ⊢
    exact doub_A3_new hC hT hD hc hχυ hn
  · exact doub_A3_lift hC hT hAdm hD h1 heq hχυ hn

/-- Sufficiency of `(D1)`–`(D3)` for admissibility of Day's doubling `M[C]`. -/
theorem isAdmissible_doub_of_doubCond (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (hAdm : IsAdmissible M δ) (hD : DoubCond δ C) :
    IsAdmissible (DoubCarrier M C) (doubAssign δ) := by
  refine ⟨doub_A1 hC hT hAdm, doub_A2 hC hT hAdm, doub_A3 hC hT hAdm hD, ?_⟩
  let hCd := isConvex_dual hC
  let _ : Lattice (DoubCarrier Mᵒᵈ (dualSet C)) := twistedLattice (twistCond_of_isConvex hCd)
  let _ : BoundedOrder (DoubCarrier Mᵒᵈ (dualSet C)) := twistedBoundedOrder (twistCond_of_isConvex hCd)
  have hT' : IsTwistedLat (dualRel (fun (_ _ : M) => False)) _ _ :=
    isTwistedLat_twisted (twistCond_of_isConvex hCd)
  have hA3d := doub_A3 hCd hT' (isAdmissible_dual_iff.mpr hAdm) (doubCond_dual hD)
  exact adm_A3_dual_iff_A4.mp
    (isAdmissible_A3_of_orderIso (doubFlip hT hT').symm
      (fun u v _ => by
        have := doubFlip_doubAssign (δ := δ) hT hT'
          ((doubFlip hT hT').symm u) ((doubFlip hT hT').symm v)
        simpa using this.symm)
      hA3d)

/-! ### 3. Lemma 9.2: Bad-pair invariance under Day's doubling -/

private lemma day_upTrans_step (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB) (hD : DoubCond δ C)
    {e₁ e₂ : DoubCarrier M C × DoubCarrier M C}
    (h1 : IsOneCov (doubAssign δ) e₁.1 e₁.2) (h2 : IsOneCov (doubAssign δ) e₂.1 e₂.2)
    (hup : IsUpTrans e₁ e₂) :
    (doubProj e₁.1 = doubProj e₁.2 ↔ doubProj e₂.1 = doubProj e₂.2) ∧
    (doubProj e₁.1 ≠ doubProj e₁.2 →
      IsUpTrans (doubProj e₁.1, doubProj e₁.2) (doubProj e₂.1, doubProj e₂.2)) := by
  by_cases heq1 : doubProj e₁.1 = doubProj e₁.2
  · have hle : doubProj e₁.1 ≤ doubProj e₂.1 := ((le_iff_twistLE hT _ _).mp hup.2.2.1).1
    have heq2 : doubProj e₂.1 = doubProj e₂.2 := by
      rw [hup.2.2.2.2, doubProj_sup hT, ← heq1]; exact (sup_eq_left.mpr hle).symm
    exact ⟨⟨fun _ => heq2, fun _ => heq1⟩, fun h => absurd heq1 h⟩
  · have hcov1 := proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h1.1 heq1
    have hD1 := (hD _ _ ⟨hcov1, by have := h1.2; rwa [doubAssign_eq_of_proj_ne heq1] at this⟩).1
    have he12_f : e₁.2.val.2 = false := by
      cases h : e₁.2.val.2
      · rfl
      · have hqC := doubCarrier_mem_of_snd_true h
        exact False.elim (hD1 ⟨((day_covBy_iff_of_ne hC hT heq1).mp h1.1).2.2.2 h hqC |>.1, hqC⟩)
    have hnotle : ¬ doubProj e₁.2 ≤ doubProj e₂.1 := fun hle =>
      hup.2.2.2.1 ((le_iff_twistLE hT _ _).mpr ⟨hle, fun h _ _ => Bool.noConfusion (he12_f.symm.trans h)⟩)
    have hproj2 : doubProj e₂.2 = doubProj e₂.1 ⊔ doubProj e₁.2 := by
      rw [hup.2.2.2.2, doubProj_sup hT]
    have hne2 : doubProj e₂.1 ≠ doubProj e₂.2 := fun heq =>
      hnotle (by rw [hproj2] at heq; exact le_sup_right.trans heq.symm.le)
    refine ⟨⟨fun h => absurd h heq1, fun h => absurd h hne2⟩, fun _ =>
      ⟨hcov1, proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h2.1 hne2,
        ((le_iff_twistLE hT _ _).mp hup.2.2.1).1, hnotle, hproj2⟩⟩

private lemma day_downTrans_step (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB) (hD : DoubCond δ C)
    {e₁ e₂ : DoubCarrier M C × DoubCarrier M C}
    (h1 : IsOneCov (doubAssign δ) e₁.1 e₁.2) (h2 : IsOneCov (doubAssign δ) e₂.1 e₂.2)
    (hdn : IsDownTrans e₁ e₂) :
    (doubProj e₁.1 = doubProj e₁.2 ↔ doubProj e₂.1 = doubProj e₂.2) ∧
    (doubProj e₁.1 ≠ doubProj e₁.2 →
      IsDownTrans (doubProj e₁.1, doubProj e₁.2) (doubProj e₂.1, doubProj e₂.2)) := by
  by_cases heq1 : doubProj e₁.1 = doubProj e₁.2
  · have hle : doubProj e₂.2 ≤ doubProj e₁.1 := by rw [heq1]; exact ((le_iff_twistLE hT _ _).mp hdn.2.2.1).1
    have heq2 : doubProj e₂.1 = doubProj e₂.2 := by
      rw [hdn.2.2.2.2, doubProj_inf hT]; exact inf_eq_left.mpr hle
    exact ⟨⟨fun _ => heq2, fun _ => heq1⟩, fun h => absurd heq1 h⟩
  · have hcov1 := proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h1.1 heq1
    have hD1 := (hD _ _ ⟨hcov1, by have := h1.2; rwa [doubAssign_eq_of_proj_ne heq1] at this⟩).1
    have hnotle : ¬ doubProj e₂.2 ≤ doubProj e₁.1 := fun hle =>
      hdn.2.2.2.1 ((le_iff_twistLE hT _ _).mpr ⟨hle, fun _ hpC hp2 =>
        hD1 ⟨hpC, ((day_covBy_iff_of_ne hC hT heq1).mp h1.1).2.2.1 hp2 hpC |>.1⟩⟩)
    have hproj1 : doubProj e₂.1 = doubProj e₂.2 ⊓ doubProj e₁.1 := by
      rw [hdn.2.2.2.2, doubProj_inf hT]
    have hne2 : doubProj e₂.1 ≠ doubProj e₂.2 := fun heq =>
      hnotle (by rw [hproj1] at heq; exact heq.symm.le.trans inf_le_right)
    refine ⟨⟨fun h => absurd h heq1, fun h => absurd h hne2⟩, fun _ =>
      ⟨hcov1, proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h2.1 hne2,
        ((le_iff_twistLE hT _ _).mp hdn.2.2.1).1, hnotle, hproj1⟩⟩

/-- Day's doubling under `(D1)`–`(D3)` preserves bad-pair-freeness. -/
theorem day_badPairFree_step (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB) (hD : DoubCond δ C)
    (hBPF : BadPairFree M δ) : BadPairFree (DoubCarrier M C) (doubAssign δ) := by
  have hproj1 : ∀ {e : DoubCarrier M C × DoubCarrier M C},
      IsOneCov (doubAssign δ) e.1 e.2 → doubProj e.1 ≠ doubProj e.2 →
      IsOneCov δ (doubProj e.1) (doubProj e.2) := fun he hne =>
    ⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT he.1 hne,
      by have := he.2; rwa [doubAssign_eq_of_proj_ne hne] at this⟩
  have hclass : ∀ f g : DoubCarrier M C × DoubCarrier M C,
      SameClass (DoubCarrier M C) (doubAssign δ) f g →
      (doubProj f.1 = doubProj f.2 ↔ doubProj g.1 = doubProj g.2) ∧
      (doubProj f.1 ≠ doubProj f.2 →
        SameClass M δ (doubProj f.1, doubProj f.2) (doubProj g.1, doubProj g.2)) := by
    intro f g hfg
    induction hfg with
    | rel a b hab =>
      rcases hab with ⟨ha, hb, hup | hdn⟩
      · rcases day_upTrans_step hC hT hD ha hb hup with ⟨hiff, htr⟩
        exact ⟨hiff, fun hne => Relation.EqvGen.rel _ _
          ⟨hproj1 ha hne, hproj1 hb (fun h => hne (hiff.mpr h)), Or.inl (htr hne)⟩⟩
      · rcases day_downTrans_step hC hT hD ha hb hdn with ⟨hiff, htr⟩
        exact ⟨hiff, fun hne => Relation.EqvGen.rel _ _
          ⟨hproj1 ha hne, hproj1 hb (fun h => hne (hiff.mpr h)), Or.inr (htr hne)⟩⟩
    | refl _ => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
    | symm _ _ _ ih =>
      exact ⟨ih.1.symm, fun hne => Relation.EqvGen.symm _ _ (ih.2 fun h => hne (ih.1.mp h))⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hne =>
        Relation.EqvGen.trans _ _ _ (ih1.2 hne) (ih2.2 fun h => hne (ih1.1.mpr h))⟩
  rintro ⟨f, g, hf, hg, hfg, hle⟩
  rcases hclass f g hfg with ⟨hiff, hsame⟩
  by_cases hfeq : doubProj f.1 = doubProj f.2
  · rcases eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT hf.1 hfeq with
      ⟨_, _, hf2⟩
    rcases eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT hg.1 (hiff.mp hfeq) with
      ⟨hc2, hg1, _⟩
    rw [hf2, hg1] at hle
    exact ((le_iff_twistLE hT _ _).mp hle).2 rfl hc2 rfl
  · exact hBPF ⟨(doubProj f.1, doubProj f.2), (doubProj g.1, doubProj g.2),
      hproj1 hf hfeq, hproj1 hg (fun h => hfeq (hiff.mpr h)), hsame hfeq,
      ((le_iff_twistLE hT _ _).mp hle).1⟩

end DayDoubling
end DoubCore

/-! ### Main theorems of Section 9 (Theorem 9.1 and Lemma 9.2) -/

/-- **Theorem 9.1** (`thm:F3`): Day's doubling `M[C]` of a convex subset `C` of a finite lattice
`M` is a lattice with `π` a lattice homomorphism; if `(M, δ)` is admissible, then `(M[C], δ)` is
admissible iff `C` satisfies `(D1)`–`(D3)`. -/
theorem thm_F3 : stmt_thm_F3 := by
  intro M _ _ _ δ C hC
  let hR := DoubCore.twistCond_of_isConvex hC
  let _ : Lattice (DoubCarrier M C) := DoubCore.twistedLattice hR
  let _ : BoundedOrder (DoubCarrier M C) := DoubCore.twistedBoundedOrder hR
  have hT := DoubCore.isTwistedLat_twisted hR
  refine ⟨DoubCore.twistedLattice hR, DoubCore.twistedBoundedOrder hR, hT, fun hAdm => ?_⟩
  exact ⟨DoubCore.doubCond_of_isAdmissible hC hT,
    DoubCore.isAdmissible_doub_of_doubCond hC hT hAdm⟩

/-- **Lemma 9.2** (`lem:badpairinv`): every doubling-generated assignment is bad-pair-free. -/
theorem lem_badpairinv : stmt_lem_badpairinv := by
  intro A hgen
  induction hgen with
  | base A _ hinf =>
    rintro ⟨f, _, hf, _, _, _⟩
    have hfalse := hinf f.1 f.2 hf.1; rw [hf.2] at hfalse; exact Bool.noConfusion hfalse
  | step M A C instL instB instF _ hC hD hT hIso ih =>
    let _ : Lattice (DoubCarrier M.L C) := instL
    let _ : BoundedOrder (DoubCarrier M.L C) := instB
    exact DoubCore.admLatIso_badPairFree hIso (DoubCore.day_badPairFree_step hC hT hD ih)

end ISP
