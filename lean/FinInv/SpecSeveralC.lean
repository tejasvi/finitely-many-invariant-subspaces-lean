import FinInv.SpecSeveralB

/-!
# Lean statement: Theorem 6.1 (`thm:several`) for the functor of gap data, complete (parts (a), (b), (c); no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Section 6,
Theorem 6.1 (`thm:several`).

* `stmt_thm_several_c`: the conclusion of `stmt_thm_several_b` (`FinInv/SpecSeveralB.lean`) with one more conjunct,
  part (c) of the theorem: there is a polynomial `Q ≠ 0` whose zeros belong to `Σ` such that `Q(T)` is a bounded
  operator from `H` to `𝓡` and `Q(T) H_m ⊆ 𝓛(m, 0)` for all `m ∈ M`. So it implies `stmt_thm_several_b`.
* "Complete" means parts (a), (b) and (c) for the functors of gap data: the paper states Theorem 6.1 for every functor
  `F : M → Mod` with `F(0) = 0` and all eigenvalues of `z` in `Σ`, and the Lean statement covers the functors of gap
  data only.

Encoding choices (in addition to those of `FinInv/SpecSeveral.lean` and `FinInv/SpecSeveralB.lean`).
* "`Q(T)` is a bounded operator from `H` to `𝓡`" is a bounded `G : H → R` with `X ∘ G = Q(T)`: `G` is `Q(T)` with
  values read in `𝓡` (`X` is the inclusion of `𝓡` in `H`). Such a `G` is unique since `X` is injective.
* "The zeros of `Q` belong to `Σ`" is `Q(z) = 0 → z ∈ Σ` for `z ∈ ℂ`.
* `𝓛(m, 0)`, the element of `Lat(T|_𝓡)` corresponding to `(m, U)` with `U = 0`, is `φ⁻¹(m, 0)`, where `(m, 0)` is the
  element of `L(M; (k_μ, κ_μ)_{μ ∈ Λ})` with all coordinates `i_μ = 0`.
-/

namespace FinInv

open ISP

/-- **Theorem 6.1** (`thm:several`) **for the functor of gap data, complete**: the conclusion of
`stmt_thm_several_b`, and in addition part (c): a polynomial `Q ≠ 0` with all zeros in `Σ` such that `Q(T)` is a bounded
operator from `H` to `𝓡` and `Q(T) H_m ⊆ 𝓛(m, 0) = φ⁻¹(m, 0)` for all `m`. -/
def stmt_thm_several_c : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (D : GapData) (T : H →L[ℂ] H) (Hm : D.M → Submodule ℂ H) (Sig : Set ℂ),
    IsGapData D → (∀ μ ∈ D.Λ, D.k μ ⊥ = 0) → (↑D.Λ : Set ℂ) ⊆ Sig →
    GPBase T Hm → spectrum ℂ T = Sig → (∀ z ∈ Sig, InGenPos (T - z • (1 : H →L[ℂ] H)) Hm) →
    ∃ (R : Type) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R)
      (X : R →L[ℂ] H) (S : R →L[ℂ] R),
      TopologicalSpace.SeparableSpace R ∧ Function.Injective X ∧ X ∘L S = T ∘L X ∧
      ∃ φ : ↥(Lat S) ≃o GLat D,
        (∀ L : ↥(Lat S),
          ((L : Submodule ℂ R).map (X : R →ₗ[ℂ] H)).topologicalClosure = Hm (φ L).val.1) ∧
        (∀ L L' : ↥(Lat S), L ⋖ L' → ∀ μ : ℂ,
          (Module.finrank ℂ ↥((L' : Submodule ℂ R) ⊓ (L : Submodule ℂ R)ᗮ) = 1 ∧
              ∀ x ∈ (L' : Submodule ℂ R), S x - μ • x ∈ (L : Submodule ℂ R)) ↔
            ∃ h : μ ∈ D.Λ, (φ L).val.1 = (φ L').val.1 ∧ (φ L').val.2 ⟨μ, h⟩ = (φ L).val.2 ⟨μ, h⟩ + 1 ∧
              ∀ ν : D.Λ, ν ≠ ⟨μ, h⟩ → (φ L').val.2 ν = (φ L).val.2 ν) ∧
        (∀ L L' : ↥(Lat S), L ⋖ L' → (φ L).val.1 ≠ (φ L').val.1 →
          ¬ FiniteDimensional ℂ ↥((L' : Submodule ℂ R) ⊓ (L : Submodule ℂ R)ᗮ)) ∧
        (∀ ζ ∉ Sig, ∀ L : ↥(Lat S),
          (L : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = L) ∧
        (∀ ζ ∈ Sig, ∀ L L' : ↥(Lat S), L ≤ L' → (φ L).val.1 ≠ (φ L').val.1 →
          ¬ (L' : Submodule ℂ R) ≤
            (L' : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ (L : Submodule ℂ R)) ∧
        (∀ L L' : ↥(Lat S), L ≤ L' → (φ L).val.1 = (φ L').val.1 →
          ∃ g : D.Λ → R, (∀ μ, g μ ∈ (L' : Submodule ℂ R)) ∧
            (L' : Submodule ℂ R) ≤ (L : Submodule ℂ R) ⊔
              ⨆ μ : D.Λ, Submodule.span ℂ (Set.range fun a : Fin ((φ L').val.2 μ - (φ L).val.2 μ) =>
                ((S - μ.1 • (1 : R →L[ℂ] R)) ^ (a : ℕ)) (g μ)) ∧
            (∀ μ : D.Λ, ((S - μ.1 • (1 : R →L[ℂ] R)) ^ ((φ L').val.2 μ - (φ L).val.2 μ)) (g μ) ∈
              (L : Submodule ℂ R)) ∧
            ∀ coef : ∀ μ : D.Λ, Fin ((φ L').val.2 μ - (φ L).val.2 μ) → ℂ,
              (∑ μ, ∑ a, coef μ a • ((S - μ.1 • (1 : R →L[ℂ] R)) ^ (a : ℕ)) (g μ)) ∈ (L : Submodule ℂ R) →
                coef = 0) ∧
        (∀ L L' : ↥(Lat S), L ≤ L' → (φ L).val.1 ≠ (φ L').val.1 →
          ¬ FiniteDimensional ℂ ↥((L' : Submodule ℂ R) ⊓ (L : Submodule ℂ R)ᗮ)) ∧
        ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ (∀ z : ℂ, Q.eval z = 0 → z ∈ Sig) ∧
          ∃ G : H →L[ℂ] R, X ∘L G = Polynomial.aeval T Q ∧
            ∀ (m : D.M), ∀ x ∈ Hm m,
              G x ∈ ((φ.symm ⟨(m, fun _ => 0), fun _ => Nat.zero_le _⟩ : ↥(Lat S)) : Submodule ℂ R)

end FinInv
