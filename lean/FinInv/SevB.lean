import FinInv.SevA

/-!
# Theorem 6.1: the intersection space `𝓡 = ⋂_μ 𝓡_μ`

Given, for every eigenvalue `μ ∈ Λ`, the output `E μ` of Theorem 5.3 for `T − μ` (`EigData`), the space
`𝓡 = ⋂_μ 𝓡_μ` is realized as the closed subspace `CombR E = {(h, (r_μ)_μ) : X_μ r_μ = h for all μ}` of the Hilbert space
`Big E = H ⊕ ⊕_μ 𝓡_μ` (`ℓ²`-sums). `XC E : CombR E → H` is `(h, r) ↦ h` (injective, since every `X_μ` is) and
`SC E` acts as `T` on `h` and as `T|_{𝓡_μ} = Sh_μ + μ` on `r_μ`, so `XC ∘ SC = T ∘ XC`; `πC E μ` is the coordinate
`(h, r) ↦ r_μ`, with `X_μ ∘ πC μ = XC` and `πC μ ∘ SC = (Sh_μ + μ) ∘ πC μ`. (For `Λ = ∅`, `CombR E ≅ H`.)
-/

namespace FinInv
namespace Sev

open ISP

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ} (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r)

/-- `⊕_μ 𝓡_μ`. -/
abbrev Comp : Type u := PiLp 2 (fun μ : D.Λ => (E μ).R)

/-- `H ⊕ ⊕_μ 𝓡_μ`. -/
abbrev Big : Type u := WithLp 2 (H × Comp E)

/-- The coordinate `(h, r) ↦ h`. -/
noncomputable def cH : Big E →L[ℂ] H := WithLp.fstL 2 ℂ H (Comp E)

/-- The coordinate `(h, r) ↦ r_μ`. -/
noncomputable def cR (μ : D.Λ) : Big E →L[ℂ] (E μ).R :=
  PiLp.proj 2 (fun ν : D.Λ => (E ν).R) μ ∘L WithLp.sndL 2 ℂ H (Comp E)

/-- `𝓡 = {(h, r) : X_μ r_μ = h for all μ}`. -/
noncomputable def CombR : Submodule ℂ (Big E) :=
  ⨅ μ : D.Λ, LinearMap.ker ((((E μ).X ∘L cR E μ - cH E : Big E →L[ℂ] H)) : Big E →ₗ[ℂ] H)

lemma mem_combR {p : Big E} : p ∈ CombR E ↔ ∀ μ : D.Λ, (E μ).X (cR E μ p) = cH E p := by
  simp only [CombR, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero]

lemma isClosed_combR : IsClosed (CombR E : Set (Big E)) := by
  have : (CombR E : Set (Big E)) = ⋂ μ : D.Λ, ((E μ).X ∘L cR E μ - cH E) ⁻¹' {0} := by
    ext p
    simp only [SetLike.mem_coe, mem_combR, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero]
  rw [this]
  exact isClosed_iInter fun μ => isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

instance completeSpace_combR [CompleteSpace H] : CompleteSpace ↥(CombR E) :=
  (isClosed_combR E).completeSpace_coe

/-- The inclusion `𝓡 → H`. -/
noncomputable def XC : ↥(CombR E) →L[ℂ] H := cH E ∘L (CombR E).subtypeL

/-- The coordinate `𝓡 → 𝓡_μ`. -/
noncomputable def πC (μ : D.Λ) : ↥(CombR E) →L[ℂ] (E μ).R := cR E μ ∘L (CombR E).subtypeL

lemma X_πC (μ : D.Λ) (p : ↥(CombR E)) : (E μ).X (πC E μ p) = XC E p := (mem_combR E).1 p.2 μ

lemma combR_ext {p q : ↥(CombR E)} (hH : XC E p = XC E q) : p = q := by
  have hR : ∀ μ, πC E μ p = πC E μ q := fun μ => (E μ).inj (by rw [X_πC, X_πC, hH])
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ H (Comp E)).injective
  refine Prod.ext hH ?_
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun ν : D.Λ => (E ν).R)).injective
  funext μ
  exact hR μ

lemma XC_injective : Function.Injective (XC E) := fun _ _ h => combR_ext E h

/-- `T ⊕ ⊕_μ T|_{𝓡_μ}` on `H ⊕ ⊕_μ 𝓡_μ`. -/
noncomputable def SBig : Big E →L[ℂ] Big E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H (Comp E)).symm.toContinuousLinearMap ∘L
    ((T ∘L cH E).prod ((PiLp.continuousLinearEquiv 2 ℂ (fun ν : D.Λ => (E ν).R)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun μ : D.Λ => ((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) ∘L cR E μ)))

lemma cH_SBig (p : Big E) : cH E (SBig E p) = T (cH E p) := rfl

lemma cR_SBig (μ : D.Λ) (p : Big E) :
    cR E μ (SBig E p) = ((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) (cR E μ p) := rfl

lemma X_shift (μ : D.Λ) (x : (E μ).R) :
    (E μ).X (((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) x) = T ((E μ).X x) := by
  have h := congrArg (fun f => f x) (E μ).comm
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    one_apply_eq_self] at h
  simp only [add_apply, smul_apply, one_apply_eq_self, map_add,
    map_smul, h, sub_add_cancel]

lemma SBig_mem {p : Big E} (hp : p ∈ CombR E) : SBig E p ∈ CombR E := by
  rw [mem_combR] at hp ⊢
  intro μ
  rw [cR_SBig, X_shift, hp μ, cH_SBig]

/-- `T|_𝓡`. -/
noncomputable def SC : ↥(CombR E) →L[ℂ] ↥(CombR E) :=
  (SBig E ∘L (CombR E).subtypeL).codRestrict (CombR E) fun p => SBig_mem E p.2

lemma XC_SC (p : ↥(CombR E)) : XC E (SC E p) = T (XC E p) := rfl

lemma XC_comp_SC : XC E ∘L SC E = T ∘L XC E := ContinuousLinearMap.ext (XC_SC E)

lemma πC_SC (μ : D.Λ) (p : ↥(CombR E)) :
    πC E μ (SC E p) = ((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) (πC E μ p) := rfl

/-- An element of `𝓡` from compatible coordinates. -/
noncomputable def mkC (h : H) (x : ∀ μ : D.Λ, (E μ).R) (hx : ∀ μ, (E μ).X (x μ) = h) : ↥(CombR E) :=
  ⟨WithLp.toLp 2 (h, WithLp.toLp 2 x), (mem_combR E).2 fun μ => hx μ⟩

lemma XC_mkC (h : H) (x : ∀ μ : D.Λ, (E μ).R) (hx : ∀ μ, (E μ).X (x μ) = h) : XC E (mkC E h x hx) = h := rfl

lemma πC_mkC (h : H) (x : ∀ μ : D.Λ, (E μ).R) (hx : ∀ μ, (E μ).X (x μ) = h) (μ : D.Λ) :
    πC E μ (mkC E h x hx) = x μ := rfl

end Sev
end FinInv
