import FinInv.ThmBSuff0

/-!
# Theorem B, sufficiency with at most one factor (a): the induction

Relative to Theorem A's sufficiency (`stmt_thmA_suff`), the Jordan blocks (`JordanHyp`) and Case (b) (`ProdBHyp`):

* `real_pi`: for `c + 1` factors `(L_i, t_i)` with pairwise disjoint sets `Σ_i`, each satisfying (a) (with `Σ_i`
  compact and connected) or (b), with (a) for at most one `i`, the product `∏_i (L_i, t_i)` (labelling `piLab`) is
  `LatL T` for an operator `T` with `σ(T) = ⋃_i Σ_i`, on a finite-dimensional space if (b) holds for all `i`. The
  induction removes a factor `j` with (b) (`Fin.insertNthOrderIso`) and adds it back as a Jordan block through Case
  (b); for one factor, (a) is Theorem A and (b) is a Jordan block.
* `thmB_suff_one_of`: `stmt_thmB_suff_one`. The components of a compact `Σ` are compact and connected
  (`isClosed_cc`), distinct components are disjoint (`disjoint_cc`), and their union is `Σ`.
* `thmB_fd_of`: `stmt_thmB_fd`, with the "only if" from `FdNec`. The "if" needs no Theorem A.
-/

namespace FinInv
namespace ThmBSuffA

open ISP ThmB

/-- `(L, t) ≅ LatL T` for an operator `T` with `σ(T) = S`, on a finite-dimensional space if `fd` holds. -/
def Real (L : Type) [PartialOrder L] (t : L → L → WithTop ℂ) (S : Set ℂ) (fd : Prop) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (T : H →L[ℂ] H),
    spectrum ℂ T = S ∧ IsLatL T L t ∧ (fd → FiniteDimensional ℂ H)

/-- `IsLatL` transported along a label-preserving order isomorphism. -/
lemma isLatL_congr {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {L₁ L₂ : Type}
    [PartialOrder L₁] [PartialOrder L₂] {t₁ : L₁ → L₁ → WithTop ℂ} {t₂ : L₂ → L₂ → WithTop ℂ}
    (h : IsLatL T L₁ t₁) (f : L₂ ≃o L₁) (hf : ∀ x y : L₂, x ⋖ y → t₂ x y = t₁ (f x) (f y)) : IsLatL T L₂ t₂ := by
  obtain ⟨e, he⟩ := h
  refine ⟨f.trans e, fun x y hxy => ?_⟩
  rw [hf x y hxy]
  exact he _ _ ((apply_covBy_apply_iff f).2 hxy)

/-- The labelling of a product: the label of the coordinate that changes. -/
noncomputable def piLab {ι : Type} (Li : ι → Type) (ti : ∀ i, Li i → Li i → WithTop ℂ) (x y : ∀ i, Li i) :
    WithTop ℂ := by
  classical
  exact if h : ∃ i, x i ≠ y i then ti h.choose (x h.choose) (y h.choose) else ⊤

lemma piLab_eq {ι : Type} {Li : ι → Type} [∀ i, PartialOrder (Li i)] {ti : ∀ i, Li i → Li i → WithTop ℂ}
    {x y : ∀ i, Li i} (hxy : x ⋖ y) {i : ι} (hi : x i ≠ y i) : piLab Li ti x y = ti i (x i) (y i) := by
  classical
  obtain ⟨j, -, hj⟩ := Pi.covBy_iff.1 hxy
  have huniq : ∀ k, x k ≠ y k → k = j := fun k hk => by_contra fun h => hk (hj k h)
  have hex : ∃ k, x k ≠ y k := ⟨i, hi⟩
  unfold piLab
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := hex.choose_spec
  generalize hex.choose = k at hspec ⊢
  obtain rfl : k = i := (huniq k hspec).trans (huniq i hi).symm
  rfl

/-- One factor: `∏_{i : Fin 1} L_i ≅ L_0`. -/
def fin1Iso (Li : Fin 1 → Type) [∀ i, PartialOrder (Li i)] : (∀ i, Li i) ≃o Li 0 where
  toFun x := x 0
  invFun a := Fin.cases a (fun k => k.elim0)
  left_inv _ := funext fun i => Fin.cases rfl (fun k => k.elim0) i
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h i => Fin.cases h (fun k => k.elim0) i, fun h => h 0⟩

section Comp

/-- A connected component of a closed set is closed. -/
lemma isClosed_cc {Sig : Set ℂ} (hS : IsClosed Sig) (z : ℂ) : IsClosed (connectedComponentIn Sig z) := by
  by_cases hz : z ∈ Sig
  · refine closure_subset_iff_isClosed.1 ?_
    have hC : IsPreconnected (connectedComponentIn Sig z) := isPreconnected_connectedComponentIn
    exact hC.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz))
      (closure_minimal (connectedComponentIn_subset Sig z) hS)
  · rw [connectedComponentIn_eq_empty hz]
    exact isClosed_empty

/-- Distinct connected components are disjoint. -/
lemma disjoint_cc {Sig : Set ℂ} {z w : ℂ} (h : connectedComponentIn Sig z ≠ connectedComponentIn Sig w) :
    Disjoint (connectedComponentIn Sig z) (connectedComponentIn Sig w) := by
  refine Set.disjoint_left.2 fun u hu hu' => h ?_
  rw [connectedComponentIn_eq hu, connectedComponentIn_eq hu']

end Comp

variable (hJ : JordanHyp) (hP : ProdBHyp)
include hJ hP

/-- **The induction**: a product of factors (a) (at most one) and (b) over pairwise disjoint sets. -/
theorem real_pi : ∀ (c : ℕ) (Li : Fin (c + 1) → Type) [∀ i, Lattice (Li i)] [∀ i, BoundedOrder (Li i)]
    [∀ i, Fintype (Li i)] (ti : ∀ i, Li i → Li i → WithTop ℂ) (Sg : Fin (c + 1) → Set ℂ),
    (∀ i j, i ≠ j → Disjoint (Sg i) (Sg j)) →
    (∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i) ∧ IsCompact (Sg i) ∧ IsConnected (Sg i)) ∨
      ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
        ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) →
    (∀ i j, i ≠ j →
      (∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
        ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) ∨
      (∃ ω : ℂ, Sg j = {ω} ∧ (∀ x y : Li j, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li j) ∧
        ∀ x y : Li j, x ⋖ y → ti j x y = (ω : WithTop ℂ))) →
    (stmt_thmA_suff ∨ ∀ i, ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
        ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) →
    Real (∀ i, Li i) (piLab Li ti) (⋃ i, Sg i) (∀ i, ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧
      Nontrivial (Li i) ∧ ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) := by
  intro c
  induction c with
  | zero =>
    intro Li il ib ift ti Sg _ hfac _ hA
    have hU : (⋃ i, Sg i) = Sg 0 := by
      ext z
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Fin.fin_one_eq_zero i] at hi, fun h => ⟨0, h⟩⟩
    have hlab : ∀ x y : ∀ i, Li i, x ⋖ y → piLab Li ti x y = ti 0 (fin1Iso Li x) (fin1Iso Li y) := by
      intro x y hxy
      have hne : x 0 ≠ y 0 := fun h => hxy.lt.ne (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
      exact piLab_eq hxy hne
    by_cases hB : ∃ ω : ℂ, Sg 0 = {ω} ∧ (∀ x y : Li 0, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li 0) ∧
        ∀ x y : Li 0, x ⋖ y → ti 0 x y = (ω : WithTop ℂ)
    · obtain ⟨ω, hω, hch, hnt, hcov⟩ := hB
      obtain ⟨H, i1, i2, i3, i4, S, hσ, hL⟩ := hJ ω (Li 0) (ti 0) hch hnt hcov
      exact ⟨H, i1, i2, i3, S, by rw [hσ, hU, hω], isLatL_congr hL (fin1Iso Li) hlab, fun _ => i4⟩
    · obtain ⟨hadm, hfl, hcpt, hconn⟩ := (hfac 0).resolve_right hB
      rcases hA with hA | hA
      · obtain ⟨T, hσ, hL⟩ := hA (Li 0) (ti 0) (Sg 0) hcpt hconn hadm hfl
        exact ⟨ell2, inferInstance, inferInstance, inferInstance, T, by rw [hσ, hU],
          isLatL_congr hL (fin1Iso Li) hlab, fun h => absurd (h 0) hB⟩
      · exact absurd (hA 0) hB
  | succ c ih =>
    intro Li il ib ift ti Sg hdisj hfac hpair hA
    -- a factor `j` with (b)
    obtain ⟨j, hj⟩ : ∃ j, ∃ ω : ℂ, Sg j = {ω} ∧ (∀ x y : Li j, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li j) ∧
        ∀ x y : Li j, x ⋖ y → ti j x y = (ω : WithTop ℂ) := by
      rcases hpair 0 1 (by simp) with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨ω, hω, hch, hnt, hcov⟩ := hj
    -- the other factors
    have g := ih (fun k => Li (j.succAbove k)) (fun k => ti (j.succAbove k)) (fun k => Sg (j.succAbove k))
      (fun k k' hkk' => hdisj _ _ (fun h => hkk' (Fin.succAbove_right_injective h))) (fun k => hfac _)
      (fun k k' hkk' => hpair _ _ (fun h => hkk' (Fin.succAbove_right_injective h)))
      (hA.imp id fun h k => h _)
    obtain ⟨H', i1, i2, i3, T', hσ', hL', hfd'⟩ := g
    obtain ⟨HS, s1, s2, s3, s4, S, hσS, hLS⟩ := hJ ω (Li j) (ti j) hch hnt hcov
    have hωT' : ω ∉ spectrum ℂ T' := by
      rw [hσ']
      simp only [Set.mem_iUnion, not_exists]
      intro k hk
      have hd := hdisj j (j.succAbove k) (Fin.succAbove_ne j k).symm
      rw [hω] at hd
      exact Set.disjoint_left.1 hd rfl hk
    -- the product decomposition `∏_i L_i ≅ (∏_k L_{j.succAbove k}) × L_j`
    let f : (∀ i, Li i) ≃o (∀ k, Li (j.succAbove k)) × Li j :=
      (Fin.insertNthOrderIso Li j).symm.trans OrderIso.prodComm
    have hf1 : ∀ x : ∀ i, Li i, (f x).1 = fun k => x (j.succAbove k) := fun _ => rfl
    have hf2 : ∀ x : ∀ i, Li i, (f x).2 = x j := fun _ => rfl
    have hrule : ∀ x y : ∀ i, Li i, x ⋖ y →
        ((f x).2 = (f y).2 → piLab Li ti x y = piLab (fun k => Li (j.succAbove k)) (fun k => ti (j.succAbove k))
          (f x).1 (f y).1) ∧ ((f x).1 = (f y).1 → piLab Li ti x y = ti j (f x).2 (f y).2) := by
      intro x y hxy
      obtain ⟨i, hi, hrest⟩ := Pi.covBy_iff.1 hxy
      refine ⟨fun h2 => ?_, fun h1 => ?_⟩
      · rw [hf2, hf2] at h2
        have hij : i ≠ j := fun h => hi.lt.ne (h ▸ h2)
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        have hcov' : (f x).1 ⋖ (f y).1 := by
          rw [hf1, hf1]
          refine Pi.covBy_iff.2 ⟨k, hi, fun k' hk' => hrest _ fun h => hk' (Fin.succAbove_right_injective h)⟩
        rw [piLab_eq hxy hi.lt.ne, piLab_eq hcov' (by rw [hf1, hf1]; exact hi.lt.ne)]
        rfl
      · have hij : i = j := by
          by_contra hne
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          have := congrFun h1 k
          rw [hf1, hf1] at this
          exact hi.lt.ne this
        subst hij
        rw [hf2, hf2]
        exact piLab_eq hxy hi.lt.ne
    obtain ⟨H, h1, h2, h3, T, hσ, hL, hfd⟩ := hP H' T' (∀ k, Li (j.succAbove k))
      (piLab (fun k => Li (j.succAbove k)) (fun k => ti (j.succAbove k))) hL' HS S ω (Li j) (ti j) hσS hωT' hLS
      (∀ i, Li i) (piLab Li ti) f hrule
    refine ⟨H, h1, h2, h3, T, ?_, hL, fun hB => hfd (hfd' fun k => hB _)⟩
    rw [hσ, hσ', ← hω]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨k, hk⟩ | hz)
      · exact ⟨_, hk⟩
      · exact ⟨j, hz⟩
    · rintro ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij
        exact Or.inr hi
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exact Or.inl ⟨k, hi⟩

/-- **Theorem B**, sufficiency, when (a) holds for at most one factor, relative to Theorem A's sufficiency. -/
theorem thmB_suff_one_of (hA : stmt_thmA_suff) : stmt_thmB_suff_one := by
  intro L _ _ _ t Sig hne hc hdata
  obtain ⟨c, Sg, hinj, hcomp, hall, Li, il, ib, ift, ti, e, hl, hfac, hpair⟩ := hdata
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := by
    obtain ⟨i, -⟩ := hall z₀ hz₀
    exact ⟨c - 1, by have := i.pos; omega⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (Sg i) (Sg j) := by
    intro i j hij
    obtain ⟨z, -, hz⟩ := hcomp i
    obtain ⟨w, -, hw⟩ := hcomp j
    rw [hz, hw]
    exact disjoint_cc (fun h => hij (hinj (by rw [hz, hw, h])))
  have hcc : ∀ i, IsCompact (Sg i) ∧ IsConnected (Sg i) := by
    intro i
    obtain ⟨z, hz, hzi⟩ := hcomp i
    rw [hzi]
    exact ⟨hc.of_isClosed_subset (isClosed_cc hc.isClosed z) (connectedComponentIn_subset Sig z),
      ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩⟩
  have hU : (⋃ i, Sg i) = Sig := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨w, -, hw⟩ := hcomp i
      rw [hw] at hi
      exact connectedComponentIn_subset Sig w hi
    · intro hz
      obtain ⟨i, hi⟩ := hall z hz
      exact ⟨i, hi ▸ mem_connectedComponentIn hz⟩
  obtain ⟨H, i1, i2, i3, T, hσ, hL, -⟩ := real_pi hJ hP c Li ti Sg hdisj
    (fun i => (hfac i).imp (fun h => ⟨h.1, h.2, hcc i⟩) id) hpair (Or.inl hA)
  refine ⟨H, i1, i2, i3, T, by rw [hσ, hU], isLatL_congr hL e fun x y hxy => ?_⟩
  have hc' : e x ⋖ e y := (apply_covBy_apply_iff e).2 hxy
  obtain ⟨i, hi, -⟩ := Pi.covBy_iff.1 hc'
  rw [hl x y hxy i hi.lt.ne, piLab_eq hc' hi.lt.ne]

/-- The finite-dimensional case, relative to the finite-dimensional necessity `FdNec`. -/
theorem thmB_fd_of (hN : FdNec) : stmt_thmB_fd := by
  intro L _ _ _ t Sig hne hfin
  refine ⟨hN L t Sig hne hfin, fun hdata => ?_⟩
  obtain ⟨c, ω, hinj, hrange, Li, il, ib, ift, ti, e, hl, hfac⟩ := hdata
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := by
    rw [← hrange] at hz₀
    obtain ⟨i, -⟩ := hz₀
    exact ⟨c - 1, by have := i.pos; omega⟩
  have hB : ∀ i, ∃ ω' : ℂ, ({ω i} : Set ℂ) = {ω'} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
      ∀ x y : Li i, x ⋖ y → ti i x y = (ω' : WithTop ℂ) := fun i => ⟨ω i, rfl, hfac i⟩
  obtain ⟨H, i1, i2, i3, T, hσ, hL, hfd⟩ := real_pi hJ hP c Li ti (fun i => {ω i})
    (fun i j hij => Set.disjoint_singleton.2 fun h => hij (hinj h)) (fun i => Or.inr (hB i))
    (fun i _ _ => Or.inl (hB i)) (Or.inr hB)
  refine ⟨H, i1, i2, i3, hfd hB, T, ?_, isLatL_congr hL e fun x y hxy => ?_⟩
  · rw [hσ, ← hrange]
    ext z
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  · have hc' : e x ⋖ e y := (apply_covBy_apply_iff e).2 hxy
    obtain ⟨i, hi, -⟩ := Pi.covBy_iff.1 hc'
    rw [hl x y hxy i hi.lt.ne, piLab_eq hc' hi.lt.ne]

end ThmBSuffA
end FinInv
