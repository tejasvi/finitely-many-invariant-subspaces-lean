import FinInv.SpecThmB

/-!
# Theorem B, necessity: the two operator-theoretic steps, as conditions

* `SplitHyp`: the product decomposition along an idempotent. Let `P` be a bounded idempotent commuting with `T`, with
  restrictions `T₁` of `T` to `ran P` and `T₂` of `T` to `ker P`. If `LatL T ≅ (L, t)` for a finite labelled lattice,
  then `LatL T₁ ≅ (L₁, t₁)` and `LatL T₂ ≅ (L₂, t₂)` for finite labelled lattices with `(L, t) ≅ (L₁, t₁) × (L₂, t₂)`:
  an order isomorphism `e : L ≃o L₁ × L₂` under which a cover that fixes the second coordinate has the label of its
  first coordinates in `t₁`, and a cover that fixes the first coordinate has the label of its second coordinates in
  `t₂`.
* `FinDimHyp`: the finite-dimensional factors. If `T` acts on a nontrivial finite-dimensional space, `LatL T ≅ (L, t)`
  for a finite labelled lattice, and `σ(T)` is preconnected, then `σ(T) = {ω}`, `L` is a chain with at least two
  elements, and all covers of `L` are `ω`-covers.
-/

namespace FinInv
namespace ThmB

open ISP

/-- The product decomposition of `LatL T` along a bounded idempotent `P` commuting with `T`. -/
def SplitHyp : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T P : H →L[ℂ] H),
    P * P = P → P * T = T * P →
    ∀ T₁ : ↥(LinearMap.range (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.range (P : H →ₗ[ℂ] H)),
      (∀ x : ↥(LinearMap.range (P : H →ₗ[ℂ] H)), (T₁ x : H) = T (x : H)) →
    ∀ T₂ : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.ker (P : H →ₗ[ℂ] H)),
      (∀ x : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)), (T₂ x : H) = T (x : H)) →
    ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ), IsLatL T L t →
    ∃ (L₁ : Type) (_ : Lattice L₁) (_ : BoundedOrder L₁) (_ : Fintype L₁) (t₁ : L₁ → L₁ → WithTop ℂ)
      (L₂ : Type) (_ : Lattice L₂) (_ : BoundedOrder L₂) (_ : Fintype L₂) (t₂ : L₂ → L₂ → WithTop ℂ),
      @IsLatL ↥(LinearMap.range (P : H →ₗ[ℂ] H)) _ _ T₁ L₁ _ t₁ ∧
      @IsLatL ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) _ _ T₂ L₂ _ t₂ ∧
      ∃ e : L ≃o L₁ × L₂, ∀ x y : L, x ⋖ y →
        ((e x).2 = (e y).2 → t x y = t₁ (e x).1 (e y).1) ∧ ((e x).1 = (e y).1 → t x y = t₂ (e x).2 (e y).2)

/-- The finite-dimensional factors: a single eigenvalue, and a chain of `ω`-covers. -/
def FinDimHyp : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [Nontrivial H] (T : H →L[ℂ] H) (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ),
    IsLatL T L t → IsPreconnected (spectrum ℂ T) →
    ∃ ω : ℂ, spectrum ℂ T = {ω} ∧ (∀ x y : L, x ≤ y ∨ y ≤ x) ∧ Nontrivial L ∧
      ∀ x y : L, x ⋖ y → t x y = (ω : WithTop ℂ)

end ThmB
end FinInv
