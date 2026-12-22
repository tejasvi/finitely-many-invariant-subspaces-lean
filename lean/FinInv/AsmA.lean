import FinInv.Spec
import ISP.FunctorIIIB

/-!
# Theorem A, sufficiency: gap data with a new least element

For gap data `D` (`k_μ, κ_μ`, `μ ∈ Λ`) on a finite lattice `M`:
* `single D μ`: the single-label gap datum `(M; k_μ, κ_μ)` of the Lean record of "Attainable lattices after a
  counterexample to the invariant subspace problem" (`ISP.GapDatum`); `isGapDatum_single`: it satisfies
  `ISP.IsGapDatum` if `D` satisfies `IsGapData` and `M` has at least two elements.
* `hat D`: the gap data on `M̂ = M ∪ {0}` (`WithBot M`) with `k_μ(0) = 0` and `κ_μ(0, ·) = 0`; for every `μ`,
  `single (hat D) μ` is the gap datum `ISP.FunctorIII.botDatum (single D μ)` of that record (`single_hat`).
  `isGapData_hat`, `card_hat`, `hat_k_bot`: `hat D` satisfies `IsGapData`, `M̂` has at least two elements, and
  `k_μ(0) = 0`.
* `emb : GLat D → GLat (hat D)`, `(m, i) ↦ (m, i)`, preserves and reflects the order (`emb_le_iff`) and the steps
  `(m, i) ⋖ (m, i + 1_μ)` (`gstep_emb`), and maps onto the elements above `(0_M, 0)` (`exists_emb`); `intervalIso`:
  the interval above `(0_M, 0)` in `L(M̂; …)` is order-isomorphic to `L(M; …)`.
-/

namespace FinInv
namespace Asm

open ISP

/-- The single-label gap datum `(M; k_μ, κ_μ)`. -/
def single (D : GapData) (μ : ℂ) : ISP.GapDatum where
  M := D.M
  k := D.k μ
  κ := D.κ μ

theorem isGapDatum_single {D : GapData} (hD : IsGapData D) (h2 : 2 ≤ Fintype.card D.M) {μ : ℂ} (hμ : μ ∈ D.Λ) :
    ISP.IsGapDatum (single D μ) :=
  ⟨h2, (hD μ hμ).1, (hD μ hμ).2.1, (hD μ hμ).2.2⟩

/-- The gap data on `M̂ = M ∪ {0}` with `k_μ(0) = 0` and `κ_μ(0, ·) = 0`. -/
def hat (D : GapData) : GapData where
  M := WithBot D.M
  Λ := D.Λ
  k := fun μ => ISP.FunctorIII.botK (single D μ)
  κ := fun μ => ISP.FunctorIII.botKappa (single D μ)

theorem single_hat (D : GapData) (μ : ℂ) : single (hat D) μ = ISP.FunctorIII.botDatum (single D μ) := rfl

theorem hat_k_bot (D : GapData) (μ : ℂ) : (hat D).k μ ⊥ = 0 := rfl

theorem card_hat {D : GapData} (h2 : 2 ≤ Fintype.card D.M) : 2 ≤ Fintype.card (hat D).M :=
  h2.trans (Fintype.card_le_of_injective _ (WithBot.coe_injective (α := D.M)))

theorem isGapData_hat {D : GapData} (hD : IsGapData D) (h2 : 2 ≤ Fintype.card D.M) : IsGapData (hat D) :=
  fun _ hμ => (ISP.FunctorIII.isGapDatum_botDatum (isGapDatum_single hD h2 hμ)).2

/-- The steps of `L(M; …)`: `v` arises from `u` by adding `1` at the coordinate `μ ∈ Λ` (the right side of
`IsGLatIso`). -/
def GStep (D : GapData) (u v : GLat D) (μ : ℂ) : Prop :=
  ∃ h : μ ∈ D.Λ, u.val.1 = v.val.1 ∧ v.val.2 ⟨μ, h⟩ = u.val.2 ⟨μ, h⟩ + 1 ∧
    ∀ ν : D.Λ, ν ≠ ⟨μ, h⟩ → v.val.2 ν = u.val.2 ν

theorem isGLatIso_iff {L : Type*} [PartialOrder L] {t : L → L → WithTop ℂ} {D : GapData} {e : L ≃o GLat D} :
    IsGLatIso L t D e ↔ ∀ x y : L, x ⋖ y → ∀ μ : ℂ, t x y = (μ : WithTop ℂ) ↔ GStep D (e x) (e y) μ :=
  Iff.rfl

/-- `(m, i) ↦ (m, i)`, from `L(M; …)` to `L(M̂; …)`. -/
def emb (D : GapData) (u : GLat D) : GLat (hat D) := ⟨((u.val.1 : WithBot D.M), u.val.2), u.prop⟩

theorem emb_fst (D : GapData) (u : GLat D) : (emb D u).val.1 = (u.val.1 : WithBot D.M) := rfl

theorem emb_snd (D : GapData) (u : GLat D) : (emb D u).val.2 = u.val.2 := rfl

theorem emb_le_iff (D : GapData) (u v : GLat D) : gLE (hat D) (emb D u) (emb D v) ↔ gLE D u v :=
  and_congr WithBot.coe_le_coe Iff.rfl

theorem emb_injective (D : GapData) : Function.Injective (emb D) := fun u v h => by
  have h1 := congrArg (fun x : GLat (hat D) => x.val.1) h
  have h2 := congrArg (fun x : GLat (hat D) => x.val.2) h
  exact Subtype.ext (Prod.ext (WithBot.coe_injective h1) h2)

theorem gstep_emb (D : GapData) (u v : GLat D) (μ : ℂ) : GStep (hat D) (emb D u) (emb D v) μ ↔ GStep D u v μ := by
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    exact ⟨h, WithBot.coe_injective h1, h2, h3⟩
  · rintro ⟨h, h1, h2, h3⟩
    exact ⟨h, congrArg (fun m : D.M => (m : WithBot D.M)) h1, h2, h3⟩

/-- The least element `(0_M, 0)` of `L(M; …)`. -/
def gbot (D : GapData) : GLat D := ⟨(⊥, fun _ => 0), fun _ => Nat.zero_le _⟩

theorem gbot_le (D : GapData) (u : GLat D) : gLE D (gbot D) u := ⟨bot_le, fun _ => Nat.zero_le _⟩

theorem exists_emb (D : GapData) (x : GLat (hat D)) (h : gLE (hat D) (emb D (gbot D)) x) :
    ∃ u, emb D u = x := by
  obtain ⟨m, hm, -⟩ := WithBot.coe_le_iff.1 h.1
  have hx : ∀ μ : D.Λ, x.val.2 μ ≤ D.k μ.1 m := fun μ => by
    have := x.prop μ
    rw [hm] at this
    exact this
  refine ⟨⟨(m, x.val.2), hx⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext hm.symm rfl

/-- The interval above `(0_M, 0)` in `L(M̂; …)` is order-isomorphic to `L(M; …)`. -/
noncomputable def intervalIso (D : GapData) : GLat D ≃o {x : GLat (hat D) // gLE (hat D) (emb D (gbot D)) x} where
  toEquiv := Equiv.ofBijective (fun u => ⟨emb D u, (emb_le_iff D _ _).2 (gbot_le D u)⟩)
    ⟨fun u v h => emb_injective D (congrArg Subtype.val h), fun x => by
      obtain ⟨u, hu⟩ := exists_emb D x.1 x.2
      exact ⟨u, Subtype.ext hu⟩⟩
  map_rel_iff' := fun {u v} => emb_le_iff D u v

theorem intervalIso_apply (D : GapData) (u : GLat D) : ((intervalIso D u) : GLat (hat D)) = emb D u := rfl

end Asm
end FinInv
