import FinInv.SpecThmBSuff

/-!
# Theorem B, sufficiency with at most one factor (a): the operator-theoretic steps, as conditions

* `JordanHyp`: a finite chain with at least two elements, all of whose covers are `ω`-covers, is `LatL S` for an
  operator `S` on a finite-dimensional Hilbert space with `σ(S) = {ω}` (a Jordan block).
* `ProdBHyp`, Case (b) of the paper's induction: let `T'` act on a Hilbert space with `LatL T' ≅ (L', t')` for a finite
  labelled lattice, and let `S` act on a finite-dimensional space with `σ(S) = {ω}`, `ω ∉ σ(T')`, and
  `LatL S ≅ (L_s, t_s)`. Then for every `(L, t) ≅ (L', t') × (L_s, t_s)` there is an operator `T` (the orthogonal sum
  `T' ⊕ S`) with `σ(T) = σ(T') ∪ {ω}` and `LatL T ≅ (L, t)`, on a space that is finite-dimensional if the space of
  `T'` is. Here `(L, t) ≅ (L', t') × (L_s, t_s)` is an order isomorphism `e : L ≃o L' × L_s` under which a cover that
  fixes the second coordinate has the label of its first coordinates in `t'`, and a cover that fixes the first
  coordinate has the label of its second coordinates in `t_s`.
* `FdNec`: the "only if" of `stmt_thmB_fd`, the finite-dimensional necessity.
-/

namespace FinInv
namespace ThmB

open ISP

/-- A chain of `ω`-covers with at least two elements is `LatL` of an operator on a finite-dimensional space with
spectrum `{ω}`. -/
def JordanHyp : Prop :=
  ∀ (ω : ℂ) (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ),
    (∀ x y : L, x ≤ y ∨ y ≤ x) → Nontrivial L → (∀ x y : L, x ⋖ y → t x y = (ω : WithTop ℂ)) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : FiniteDimensional ℂ H) (S : H →L[ℂ] H), spectrum ℂ S = {ω} ∧ IsLatL S L t

/-- Case (b): the orthogonal sum with an operator on a finite-dimensional space with spectrum `{ω}`, `ω ∉ σ(T')`. -/
def ProdBHyp : Prop :=
  ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] (T' : H' →L[ℂ] H')
    (L' : Type) [Lattice L'] [BoundedOrder L'] [Fintype L'] (t' : L' → L' → WithTop ℂ), IsLatL T' L' t' →
  ∀ (HS : Type) [NormedAddCommGroup HS] [InnerProductSpace ℂ HS] [CompleteSpace HS] [FiniteDimensional ℂ HS]
    (S : HS →L[ℂ] HS) (ω : ℂ) (Ls : Type) [Lattice Ls] [BoundedOrder Ls] [Fintype Ls] (ts : Ls → Ls → WithTop ℂ),
    spectrum ℂ S = {ω} → ω ∉ spectrum ℂ T' → IsLatL S Ls ts →
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (e : L ≃o L' × Ls),
    (∀ x y : L, x ⋖ y →
      ((e x).2 = (e y).2 → t x y = t' (e x).1 (e y).1) ∧ ((e x).1 = (e y).1 → t x y = ts (e x).2 (e y).2)) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (T : H →L[ℂ] H),
      spectrum ℂ T = spectrum ℂ T' ∪ {ω} ∧ IsLatL T L t ∧ (FiniteDimensional ℂ H' → FiniteDimensional ℂ H)

/-- The "only if" of `stmt_thmB_fd`. -/
def FdNec : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
    Sig.Nonempty → Sig.Finite →
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (_ : FiniteDimensional ℂ H) (T : H →L[ℂ] H), spectrum ℂ T = Sig ∧ IsLatL T L t) →
      ∃ (c : ℕ) (ω : Fin c → ℂ), Function.Injective ω ∧ Set.range ω = Sig ∧
        ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
          (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
          (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
          ∀ i, (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω i : WithTop ℂ)

end ThmB
end FinInv
