import FinInv.SevI

/-!
# Theorem 6.1 (b) in full: the Jordan condition for one eigenvalue

For the output `E` of Theorem 5.3 for `T − μ` (`EigData`), `JordanAt E` says the following. Let `A ≤ B` in `Lat Sh`
have the same first coordinate under `φ`, and put `d = (φ B).2 − (φ A).2`. Then there is `h ∈ B` such that the classes
of `Sh^a h`, `a < d`, form a basis of `B / A` and `Sh^d h ∈ A`, so that `B / A ≅ ℂ[z]/(z^d)` with `Sh` acting as `z`.
-/

namespace FinInv
namespace Sev

open ISP

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

/-- For `A ≤ B` in `Lat Sh` with the same first coordinate, `B / A` is `Sh`-cyclic with the basis `Sh^a h`,
`a < d = (φ B).2 − (φ A).2`, and `Sh^d h ∈ A`. -/
def JordanAt {μ : ℂ} (Eμ : EigData T D Hm μ r) : Prop :=
  ∀ A B : ↥(Lat Eμ.Sh), A ≤ B → (Eμ.φ A).val.1 = (Eμ.φ B).val.1 →
    ∃ h ∈ B.val,
      B.val ≤ A.val ⊔ Submodule.span ℂ
        (Set.range fun a : Fin ((Eμ.φ B).val.2 - (Eμ.φ A).val.2) => (Eμ.Sh ^ (a : ℕ)) h) ∧
      (Eμ.Sh ^ ((Eμ.φ B).val.2 - (Eμ.φ A).val.2)) h ∈ A.val ∧
      ∀ coef : Fin ((Eμ.φ B).val.2 - (Eμ.φ A).val.2) → ℂ,
        ∑ a, coef a • (Eμ.Sh ^ (a : ℕ)) h ∈ A.val → coef = 0

end Sev
end FinInv
