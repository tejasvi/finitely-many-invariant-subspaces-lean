import FinInv.SpecSeveral
import ISP.FunctorFinal

/-!
# Theorem 6.1, per eigenvalue: Theorem 5.3 for the `μ`-primary part

For gap data `(k_ν, κ_ν)_{ν ∈ Λ}` on `M` and `μ ∈ Λ`, the `μ`-primary part `F_μ(m) = ℂ[z]/(z − μ)^{k_μ(m)}` of the
functor `F` becomes, under `z ↦ z − μ`, the functor of the single-label gap datum `(M; k_μ, κ_μ)` (`gapDatumOf`,
`isGapDatum_of`). Since `Lat (T − μ) = Lat T` (`lat_sub_smul`), the standing hypotheses carry over to `T − μ`
(`gpbase_sub_smul`), and Theorem 5.3 (`ISP.thm_functor_gap`, for single-label gap data) applies to `T − μ`.
`EigData T D Hm μ r` packages its output: a Hilbert space `R` with a bounded injective `X : R → H` and
`Sh = (T − μ)|_𝓡` (`X Sh = (T − μ) X`), with `(T − μ)^r H ⊆ ran X`, the description of `Lat Sh` between
`𝒳_m = funX X (T − μ) r H_m` and `𝒴_m = funY X H_m`, and the order isomorphism with `L(M; k_μ, κ_μ)`.
-/

namespace FinInv
namespace Sev

open ISP

universe u

/-- The single-label gap datum `(M; k_μ, κ_μ)` of the `μ`-primary part. -/
def gapDatumOf (D : GapData) (μ : ℂ) : GapDatum where
  M := D.M
  k := D.k μ
  κ := D.κ μ

lemma isGapDatum_of {D : GapData} (hD : IsGapData D) (hne : (⊥ : D.M) ≠ ⊤) {μ : ℂ} (hμ : μ ∈ D.Λ) :
    IsGapDatum (gapDatumOf D μ) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hD μ hμ
  refine ⟨?_, h1, h2, h3⟩
  have : (Finset.univ : Finset D.M) ⊇ {⊥, ⊤} := Finset.subset_univ _
  have hc := Finset.card_le_card this
  rw [Finset.card_pair hne] at hc
  exact hc

section Lat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma lat_sub_smul (T : H →L[ℂ] H) (μ : ℂ) : Lat (T - μ • (1 : H →L[ℂ] H)) = Lat T := by
  ext N
  constructor
  · rintro ⟨hc, hi⟩
    refine ⟨hc, fun x hx => ?_⟩
    have := N.add_mem (hi x hx) (N.smul_mem μ hx)
    simpa using this
  · rintro ⟨hc, hi⟩
    refine ⟨hc, fun x hx => ?_⟩
    have := N.sub_mem (hi x hx) (N.smul_mem μ hx)
    simpa using this

lemma isCoverIn_sub_smul (T : H →L[ℂ] H) (μ : ℂ) {N N' : Submodule ℂ H} :
    IsCoverIn (T - μ • (1 : H →L[ℂ] H)) N N' ↔ IsCoverIn T N N' := by
  unfold IsCoverIn
  rw [lat_sub_smul]

lemma gpbase_sub_smul {M : Type*} [Lattice M] [BoundedOrder M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}
    (h : GPBase T Hm) (μ : ℂ) : GPBase (T - μ • (1 : H →L[ℂ] H)) Hm := by
  obtain ⟨⟨e, he⟩, hg, hn⟩ := h
  refine ⟨⟨e.trans (Set.orderIsoOfEq _ _ (lat_sub_smul T μ).symm), fun m => he m⟩, fun L L' hc => ?_, hn⟩
  exact hg L L' ((isCoverIn_sub_smul T μ).1 hc)

end Lat

/-- The output of Theorem 5.3 (`ISP.thm_functor_gap`) for `T − μ` and the single-label gap datum `(M; k_μ, κ_μ)`:
`𝓡 ⊆ H` (via `X`), `Sh = (T − μ)|_𝓡`, `(T − μ)^r H ⊆ 𝓡`, and `Lat Sh ≅ L(M; k_μ, κ_μ)` with the description of its
elements between `𝒳_m` and `𝒴_m` and of its gaps. -/
structure EigData {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (D : GapData)
    (Hm : D.M → Submodule ℂ H) (μ : ℂ) (r : ℕ) where
  /-- The space `𝓡`. -/
  R : Type u
  [instN : NormedAddCommGroup R]
  [instI : InnerProductSpace ℂ R]
  [instC : CompleteSpace R]
  /-- The inclusion `𝓡 → H`. -/
  X : R →L[ℂ] H
  /-- `(T − μ)|_𝓡`. -/
  Sh : R →L[ℂ] R
  sep : TopologicalSpace.SeparableSpace R
  inj : Function.Injective X
  comm : X ∘L Sh = (T - μ • (1 : H →L[ℂ] H)) ∘L X
  ran : LinearMap.range (((T - μ • (1 : H →L[ℂ] H)) ^ r : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
    LinearMap.range (X : R →ₗ[ℂ] H)
  part_a : ∀ L ∈ Lat Sh, ∃! m : D.M,
    funX X (T - μ • (1 : H →L[ℂ] H)) r (Hm m) ≤ L ∧ L ≤ funY X (Hm m)
  clos : ∀ (m : D.M) (L : Submodule ℂ R), L ∈ Lat Sh → funX X (T - μ • (1 : H →L[ℂ] H)) r (Hm m) ≤ L →
    L ≤ funY X (Hm m) → (L.map (X : R →ₗ[ℂ] H)).topologicalClosure = Hm m
  φ : ↥(Lat Sh) ≃ GapLat (gapDatumOf D μ)
  φ_le : ∀ L L' : ↥(Lat Sh), L ≤ L' ↔ gapLE (gapDatumOf D μ) (φ L) (φ L')
  φ_mem : ∀ L : ↥(Lat Sh), funX X (T - μ • (1 : H →L[ℂ] H)) r (Hm (φ L).val.1) ≤ L.val ∧
    L.val ≤ funY X (Hm (φ L).val.1) ∧
    HasDim (L.val ⊓ (funX X (T - μ • (1 : H →L[ℂ] H)) r (Hm (φ L).val.1))ᗮ) ((φ L).val.2 : ℕ∞)
  φ_cov : ∀ L L' : ↥(Lat Sh), IsCoverIn Sh L.val L'.val →
    ((φ L).val.1 = (φ L').val.1 → HasDim (L'.val ⊓ L.valᗮ) 1) ∧
    ((φ L).val.1 ≠ (φ L').val.1 → HasDim (L'.val ⊓ L.valᗮ) ⊤)

attribute [instance] EigData.instN EigData.instI EigData.instC

/-- Theorem 5.3 for the `μ`-primary part: `EigData` exists. -/
theorem exists_eigData {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {D : GapData} {T : H →L[ℂ] H} {Hm : D.M → Submodule ℂ H}
    (hD : IsGapData D) (hbase : GPBase T Hm) {μ : ℂ} (hμ : μ ∈ D.Λ) (hk0 : D.k μ ⊥ = 0)
    (hgp : InGenPos (T - μ • (1 : H →L[ℂ] H)) Hm) {r : ℕ} (hr : 1 ≤ r) (hkr : ∀ m, D.k μ m ≤ r) :
    Nonempty (EigData T D Hm μ r) := by
  obtain ⟨R, i1, i2, i3, X, Sh, hsep, hinj, hcomm, hran, -, hpa, hclos, φ, hle, hmem, hcov⟩ :=
    thm_functor_gap H (gapDatumOf D μ) (T - μ • (1 : H →L[ℂ] H)) Hm r
      (isGapDatum_of hD hbase.nontriv hμ) hk0 (gpbase_sub_smul hbase μ) hgp hr hkr
  exact ⟨⟨R, X, Sh, hsep, hinj, hcomm, hran, hpa, hclos, φ, hle, hmem, hcov⟩⟩

end Sev
end FinInv
