import ISP.FunctorIIIA

/-!
# Theorem 9.1 (iii) ⇒ (i): the gap datum with a new least element

For a gap datum `(M; k, κ)`, `botDatum D` is `(M ∪ {0}; k, κ)` with a new least element `0` (`WithBot M`), `k(0) = 0`
and `κ(0, ·) = 0`; it is again a gap datum (`isGapDatum_botDatum`). `L(M; k, κ)` embeds into it by
`(m, i) ↦ (m, i)` (`embG`), preserving and reflecting the order, onto the elements above `(⊥_M, 0)`
(`exists_embG`). Also: `ℓ²` is separable (`ell2_separable`).
-/

namespace ISP

namespace FunctorIII

/-- `k` on `M ∪ {0}`: `k(0) = 0`. -/
def botK (D : GapDatum) (m : WithBot D.M) : ℕ := Option.elim m 0 D.k

/-- `κ` on `M ∪ {0}`: `κ(0, ·) = 0` (and `κ(m, 0) = 0`, not used). -/
def botKappa (D : GapDatum) (m m' : WithBot D.M) : ℕ :=
  Option.elim m 0 fun a => Option.elim m' 0 fun b => D.κ a b

/-- The gap datum `(M ∪ {0}; k, κ)` with a new least element `0`. -/
def botDatum (D : GapDatum) : GapDatum where
  M := WithBot D.M
  k := botK D
  κ := botKappa D

theorem isGapDatum_botDatum {D : GapDatum} (hD : IsGapDatum D) : IsGapDatum (botDatum D) := by
  obtain ⟨hcard, hκ0, hκ1, hκ2⟩ := hD
  refine ⟨?_, fun m => ?_, fun m m' h => ?_, fun m m' m'' h1 h2 => ?_⟩
  · show 2 ≤ Fintype.card (WithBot D.M)
    exact hcard.trans (Fintype.card_le_of_injective _ WithBot.coe_injective)
  · induction m using WithBot.recBotCoe with
    | bot => rfl
    | coe a => exact hκ0 a
  · induction m using WithBot.recBotCoe with
    | bot =>
      show 0 - botK D m' ≤ 0 ∧ 0 ≤ 0
      simp
    | coe a =>
      induction m' using WithBot.recBotCoe with
      | bot => exact absurd h (not_lt_bot)
      | coe b => exact hκ1 a b (WithBot.coe_lt_coe.1 h)
  · induction m using WithBot.recBotCoe with
    | bot =>
      show 0 = min 0 _
      simp
    | coe a =>
      induction m' using WithBot.recBotCoe with
      | bot => exact absurd h1 (not_lt_bot)
      | coe b =>
        induction m'' using WithBot.recBotCoe with
        | bot => exact absurd h2 (not_lt_bot)
        | coe c => exact hκ2 a b c (WithBot.coe_lt_coe.1 h1) (WithBot.coe_lt_coe.1 h2)

theorem botDatum_k_bot (D : GapDatum) : (botDatum D).k ⊥ = 0 := rfl

variable (D : GapDatum)

/-- `L(M; k, κ) → L(M ∪ {0}; k, κ)`, `(m, i) ↦ (m, i)`. -/
def embG (u : GapLat D) : GapLat (botDatum D) := ⟨((u.val.1 : WithBot D.M), u.val.2), u.prop⟩

theorem embG_fst (u : GapLat D) : (embG D u).val.1 = (u.val.1 : WithBot D.M) := rfl

theorem embG_le_iff (u v : GapLat D) : gapLE (botDatum D) (embG D u) (embG D v) ↔ gapLE D u v := by
  exact and_congr WithBot.coe_le_coe Iff.rfl

/-- The least element `(⊥, 0)` of `L(M; k, κ)`. -/
def bot0 : GapLat D := ⟨(⊥, 0), Nat.zero_le _⟩

theorem gapLE_bot0 (u : GapLat D) : gapLE D (bot0 D) u := ⟨bot_le, Nat.zero_le _⟩

theorem exists_embG (x : GapLat (botDatum D)) (h : gapLE (botDatum D) (embG D (bot0 D)) x) :
    ∃ u, embG D u = x := by
  obtain ⟨m, hm, -⟩ := WithBot.coe_le_iff.1 h.1
  have hx : x.val.2 ≤ D.k m := by
    have := x.prop
    rw [hm] at this
    exact this
  exact ⟨⟨(m, x.val.2), hx⟩, Subtype.ext (Prod.ext hm.symm rfl)⟩

/-- `ℓ²` is separable. -/
theorem ell2_separable : TopologicalSpace.SeparableSpace ell2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hs : TopologicalSpace.IsSeparable (Set.range (default : HilbertBasis ℕ ℂ ell2)) :=
    (Set.countable_range _).isSeparable
  have h2 := (hs.span (R := ℂ)).closure
  have h3 : closure ((Submodule.span ℂ (Set.range (default : HilbertBasis ℕ ℂ ell2))) :
      Set ell2) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, (default : HilbertBasis ℕ ℂ ell2).dense_span,
      Submodule.top_coe]
  rwa [h3] at h2

end FunctorIII

end ISP
