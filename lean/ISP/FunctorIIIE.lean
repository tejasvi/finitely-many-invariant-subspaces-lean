import ISP.SpecGapReal
import ISP.FunctorIIID2
import ISP.GapEx2

/-!
# Realization of Corollary 9.2(a), (b) and Examples 9.3, 9.4

All four gap data have `M = 2²` or `M = 2³`, and `2ⁿ = Fin n → Bool` is the lattice of down-sets of an `n`-element
antichain (`boolFunIso`), so Theorem 9.1 (iii) ⇒ (i) for gap data whose lattice `M` is distributive
(`thm_gap_iii_i_dist_of`) applies, with the gap data and isomorphisms of `gapcases_a`, `gapcases_b`, `ex_H2_gap` and
`ex_sixteen`. The results are stated relative to Theorem 9.8 (`stmt_thm_functor_gap`) and the construction of [10]
(`stmt_A5_exists`).
-/

namespace ISP

namespace FunctorIII

/-- `Fin n` with the discrete order: an `n`-element antichain. -/
def DiscFin (n : ℕ) : Type := Fin n

instance (n : ℕ) : PartialOrder (DiscFin n) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

instance (n : ℕ) : Finite (DiscFin n) := inferInstanceAs (Finite (Fin n))

/-- `2ⁿ → 𝒪(antichain)`, `f ↦ {i : f i = true}`. -/
def boolFunLS (n : ℕ) (f : Fin n → Bool) : LowerSet (DiscFin n) :=
  ⟨{i : DiscFin n | f i = true}, fun _ _ h ha => h ▸ ha⟩

theorem boolFunLS_le_iff (n : ℕ) (f g : Fin n → Bool) : boolFunLS n f ≤ boolFunLS n g ↔ f ≤ g := by
  constructor
  · intro h i
    rw [Bool.le_iff_imp]
    exact fun hf => h hf
  · intro h i hi
    exact (Bool.le_iff_imp.1 (h i)) hi

theorem boolFunLS_surjective (n : ℕ) : Function.Surjective (boolFunLS n) := by
  classical
  intro S
  refine ⟨fun i => decide (i ∈ S), ?_⟩
  ext i
  show decide (i ∈ S) = true ↔ i ∈ S
  exact decide_eq_true_iff

/-- `2ⁿ ≅ 𝒪(P)` for the `n`-element antichain `P`. -/
noncomputable def boolFunIso (n : ℕ) : (Fin n → Bool) ≃o LowerSet (DiscFin n) :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (boolFunLS n) (boolFunLS_le_iff n)) (boolFunLS_surjective n)

/-- `L(M; k, κ)` is finite. -/
theorem finite_gapLat (D : GapDatum) : Finite (GapLat D) := by
  classical
  let N := Finset.univ.sup D.k
  refine Finite.of_injective (fun u : GapLat D => (u.val.1,
    (⟨u.val.2, Nat.lt_succ_of_le (u.prop.trans (Finset.le_sup (Finset.mem_univ _)))⟩ : Fin (N + 1)))) ?_
  intro u v h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- Realization of `L(M; k, κ)` with its assignment, for a gap datum on `2ⁿ`. -/
theorem gapLat_realizable (hF : stmt_thm_functor_gap.{0}) (hA5 : stmt_A5_exists) (n : ℕ) {D : GapDatum}
    (hD : IsGapDatum D) (hM : Nonempty (D.M ≃o (Fin n → Bool))) (instL : Lattice (GapLat D))
    (hL : IsGapLat D instL) : @GapRealizable (GapLat D) instL gapAssign := by
  let _ : Lattice (GapLat D) := instL
  have : Finite (GapLat D) := finite_gapLat D
  let _ : Fintype (GapLat D) := Fintype.ofFinite _
  have : Nonempty (GapLat D) := ⟨⟨(⊥, 0), Nat.zero_le _⟩⟩
  let _ : BoundedOrder (GapLat D) := Fintype.toBoundedOrder _
  obtain ⟨eM⟩ := hM
  exact thm_gap_iii_i_dist_of hF hA5 (GapLat D) gapAssign
    ⟨D, hD, ⟨DiscFin n, inferInstance, inferInstance, ⟨eM.trans (boolFunIso n)⟩⟩, instL, hL,
      ⟨OrderIso.refl _, fun _ _ _ => rfl⟩⟩

end FunctorIII

open FunctorIII

/-- **Corollary 9.2(a)**: the pentagon with `b ⊖ a` one-dimensional is realized, relative to Theorem 9.8 and
`stmt_A5_exists`. -/
theorem gapcases_a_real_of (hF : stmt_thm_functor_gap.{0}) : stmt_gapcases_a_real := fun hA5 => by
  obtain ⟨hD, hiso⟩ := gapcases_a
  obtain ⟨instL, -, hL⟩ := gap_lattice gapPent hD
  exact thm_gap_iii_i_dist_of hF hA5 N5 n5Assign
    ⟨gapPent, hD, ⟨DiscFin 2, inferInstance, inferInstance, ⟨boolFunIso 2⟩⟩, instL, hL, hiso instL hL⟩

/-- **Corollary 9.2(b)**, first assignment: two incomparable two-element chains with both middle gaps
one-dimensional are realized, relative to Theorem 9.8 and `stmt_A5_exists`. -/
theorem gapcases_b_real_of (hF : stmt_thm_functor_gap.{0}) : stmt_gapcases_b_real := fun hA5 => by
  obtain ⟨⟨hD, hiso⟩, -⟩ := gapcases_b
  obtain ⟨instL, -, hL⟩ := gap_lattice gapTwoChains hD
  exact thm_gap_iii_i_dist_of hF hA5 Lat6 lat6Both
    ⟨gapTwoChains, hD, ⟨DiscFin 2, inferInstance, inferInstance, ⟨boolFunIso 2⟩⟩, instL, hL, hiso instL hL⟩

/-- **Example 9.3**: `H₂` with its assignment is realized, relative to Theorem 9.8 and `stmt_A5_exists`. -/
theorem ex_H2_real_of (hF : stmt_thm_functor_gap.{0}) : stmt_ex_H2_real := fun hA5 instL hL =>
  gapLat_realizable hF hA5 3 ex_H2_gap.1 ⟨OrderIso.refl _⟩ instL hL

/-- **Example 9.4**: the sixteen-element lattice with its assignment is realized, relative to Theorem 9.8 and
`stmt_A5_exists`. -/
theorem ex_sixteen_real_of (hF : stmt_thm_functor_gap.{0}) : stmt_ex_sixteen_real := fun hA5 instL hL =>
  gapLat_realizable hF hA5 3 ex_sixteen.1 ⟨OrderIso.refl _⟩ instL hL

end ISP
