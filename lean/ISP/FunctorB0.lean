import ISP.SpecFunctorB
import ISP.FunctorStep1

/-!
# Theorem 9.8 (b): the generator conditions

* `GenClause X S T r Hm k e`: the generator clause of `stmt_thm_functor_gap_b` (`ISP/SpecFunctorB.lean`) for
  exponents `k : M → ℕ` and `e : M → M → ℕ`. There are `g_m ∈ 𝒴_m` such that the classes of `S^a g_m`, `a < k(m)`,
  span `𝒴_m / 𝒳_m` and are linearly independent there, `S^{k(m)} g_m ∈ 𝒳_m`, and `g_m − S^{e(m, m')} g_{m'} ∈ 𝒳_{m'}`
  for `m ≤ m'`. Here `𝒳_m = funX X T r H_m` and `𝒴_m = funY X H_m`.
* `VGen c N k e gV`: the same conditions in the module `V` of Step 1 of the proof of Theorem 9.8, with `z` in place of
  `S`, `V_m` in place of `𝒴_m`, and `N_m` in place of `𝒳_m`: `V_m / N_m` is `z`-cyclic with the basis
  `z^a gV_m`, `a < k(m)`, and `gV_m ≡ z^{e(m, m')} gV_{m'}` modulo `N_{m'}` for `m ≤ m'`.
-/

open ISP.Functor

namespace ISP
namespace FunctorB

section Gen

variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {M : Type*} [PartialOrder M]

/-- The generator clause: `𝒴_m / 𝒳_m ≅ ℂ[z]/(z^{k(m)})` with `S` acting as `z`, through the classes of the
`S^a g_m`, compatibly with `z^{e(m, m')}` for `m ≤ m'`. -/
def GenClause (X : R →L[ℂ] H) (S : R →L[ℂ] R) (T : H →L[ℂ] H) (r : ℕ) (Hm : M → Submodule ℂ H) (k : M → ℕ)
    (e : M → M → ℕ) : Prop :=
  ∃ g : M → R, ∀ m : M,
    g m ∈ funY X (Hm m) ∧
    funY X (Hm m) ≤ funX X T r (Hm m) ⊔ Submodule.span ℂ (Set.range fun a : Fin (k m) => (S ^ (a : ℕ)) (g m)) ∧
    (S ^ k m) (g m) ∈ funX X T r (Hm m) ∧
    (∀ coef : Fin (k m) → ℂ, ∑ a, coef a • (S ^ (a : ℕ)) (g m) ∈ funX X T r (Hm m) → coef = 0) ∧
    ∀ m' : M, m ≤ m' → g m - (S ^ e m m') (g m') ∈ funX X T r (Hm m')

end Gen

/-- The generator conditions in `V`: `gV_m ∈ V_m`; `V_m ⊆ N_m + span {z^a gV_m : a < k(m)}`; `z^{k(m)} gV_m ∈ N_m`;
the `z^a gV_m`, `a < k(m)`, are linearly independent modulo `N_m`; and `gV_m − z^{e(m, m')} gV_{m'} ∈ N_{m'}` for
`m ≤ m'`. -/
structure VGen {M : Type*} [PartialOrder M] {p n : ℕ} (c : Fin p → M) (N : M → Submodule ℂ (Vsp p n))
    (k : M → ℕ) (e : M → M → ℕ) (gV : M → Vsp p n) : Prop where
  mem : ∀ m, gV m ∈ Vm c m
  span : ∀ m, Vm c m ≤ N m ⊔ Submodule.span ℂ (Set.range fun a : Fin (k m) => (zop p n ^ (a : ℕ)) (gV m))
  nil : ∀ m, (zop p n ^ k m) (gV m) ∈ N m
  indep : ∀ m, ∀ coef : Fin (k m) → ℂ, ∑ a, coef a • (zop p n ^ (a : ℕ)) (gV m) ∈ N m → coef = 0
  nat : ∀ m m', m ≤ m' → gV m - (zop p n ^ e m m') (gV m') ∈ N m'

end FunctorB
end ISP
