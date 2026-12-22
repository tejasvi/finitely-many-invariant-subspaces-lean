import FinInv.SevH
import FinInv.OpC

/-!
# Theorem 6.1(b): `T − ζ` is not onto `𝓛'/𝓛` for `ζ ∈ Σ` and different closures

Let `𝓡` be the intersection space with `X = XC`, `S = SC = T|_𝓡`, and `Q = ∏_{μ ∈ Λ} (z − μ)^r` (`Qp`), so that
`Q(T) H ⊆ 𝓡` (`gQ`).

* `eval_Qp_ne_zero`: `Q(ζ) ≠ 0` for `ζ ∉ Λ` (used with the `Q(ζ)` trick `Op.notMem_spectrum_of_poly` for `ζ ∉ Σ`).
* `sev_not_onto`, `ζ ∈ Σ`: for `𝓛 ⊆ 𝓛'` in `Lat S` with indices `m ≠ m'` (closures `H_m ⊂ H_{m'}`), `S − ζ` does not
  induce a surjective operator on `𝓛'/𝓛` (`Op.not_le_map_sup`, with `(T − ζ)^{-1} H_m = H_m` from `eq:TinvH` for
  `T − ζ`, `H_{m'} ⊄ (T − ζ) H + H_m` from the general position of `T − ζ`, `X 𝓛 ⊆ H_m`, and `Q(T) H_{m'} ⊆ 𝓛'`).
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

theorem eval_Qp_ne_zero {ζ : ℂ} (h : ∀ μ : D.Λ, ζ ≠ μ.1) : (Qp D r).eval ζ ≠ 0 := by
  unfold Qp
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun μ _ => ?_
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 (h μ))

theorem Qp_ne_zero : Qp D r ≠ 0 := by
  unfold Qp
  exact Finset.prod_ne_zero_iff.2 fun μ _ => pow_ne_zero _ (X_sub_C_ne_zero μ.1)

variable (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r) [CompleteSpace H] (hL : LiftHyp E)
include hL

/-- Theorem 6.1(b), `ζ ∈ Σ`: for `𝓛 ⊆ 𝓛'` with different indices, `𝓛' ⊄ (S − ζ) 𝓛' + 𝓛`. -/
theorem sev_not_onto (hb : GPBase T Hm) {Sig : Set ℂ}
    (hgp : ∀ z ∈ Sig, InGenPos (T - z • (1 : H →L[ℂ] H)) Hm) {ζ : ℂ} (hζ : ζ ∈ Sig) (L L' : ↥(LatC E))
    (hLL' : L ≤ L') (hne : mOf E hL hb L ≠ mOf E hL hb L') :
    ¬ (L' : Submodule ℂ ↥(CombR E)) ≤
      (L' : Submodule ℂ ↥(CombR E)).map
        ((SC E - ζ • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E)) : ↥(CombR E) →L[ℂ] ↥(CombR E)) :
          ↥(CombR E) →ₗ[ℂ] ↥(CombR E)) ⊔ (L : Submodule ℂ ↥(CombR E)) := by
  have hmm : mOf E hL hb L ≤ mOf E hL hb L' := by
    rw [← GenPos.le_iff hb, ← mOf_clos E hL hb L, ← mOf_clos E hL hb L']
    exact Submodule.topologicalClosure_mono (Submodule.map_mono hLL')
  have hnot : ¬ mOf E hL hb L' ≤ mOf E hL hb L := fun h => hne (le_antisymm hmm h)
  exact Op.not_le_map_sup (V := XC E) (S := SC E) (XC_SC E) (Qp_ne_zero (D := D) (r := r))
    (K := Hm (mOf E hL hb L)) (K' := Hm (mOf E hL hb L'))
    (GenPos.comap_eq (gpbase_sub_smul hb ζ) (mOf E hL hb L)) (hgp ζ hζ _ _ hnot)
    (L := (L : Submodule ℂ ↥(CombR E))) (L' := (L' : Submodule ℂ ↥(CombR E)))
    (fun y hy => L.2.2 y hy) (fun y hy => (mOf_spec E hL hb L).2 hy)
    (fun x hx => ⟨gQ E hL x, gQ_mem E hL L'.2 (mOf_clos E hL hb L') hx, XC_gQ E hL x⟩)

end Sev
end FinInv
