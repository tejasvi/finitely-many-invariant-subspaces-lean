import FinInv.SevMainB
import FinInv.SevCImp

/-!
# Theorem 6.1 for the functors of gap data, with parts (a), (b) and (c) (`stmt_thm_several_c`)

`thm_several_c`: the proof of `thm_several_b` (`FinInv/SevMainB.lean`) with part (c). Take `Q = ∏_{μ ∈ Λ} (z − μ)^r`
(`Qp`; `Q = 1` if `Λ = ∅`): `Q ≠ 0` (`Qp_ne_zero`), and its zeros lie in `Λ ⊆ Σ` (`Qp_root`). The bounded lift
`Γ_Q : H → 𝓡` (`gQ`) has `X Γ_Q = Q(T)` (`XC_gQ`), and it maps `H_m` into every `L ∈ Lat(T|_𝓡)` whose closure in `H` is
`H_m` (`gQ_mem`), in particular into `𝓛(m, 0) = φ⁻¹(m, 0)` (`gQ_mem_zero`).
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

/-- The zeros of `Q = ∏_{μ ∈ Λ} (z − μ)^r` lie in `Λ`. -/
theorem Qp_root {Sig : Set ℂ} (hΛ : (↑D.Λ : Set ℂ) ⊆ Sig) (z : ℂ) (hz : (Qp D r).eval z = 0) : z ∈ Sig := by
  unfold Qp at hz
  rw [eval_prod] at hz
  obtain ⟨μ, -, hμ⟩ := Finset.prod_eq_zero_iff.1 hz
  rw [eval_pow, eval_sub, eval_X, eval_C] at hμ
  have h1 : z = μ.1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero hμ)
  rw [h1]
  exact hΛ μ.2

/-- `Γ_Q` maps `H_m` into `𝓛(m, 0) = φ⁻¹(m, 0)`. -/
theorem gQ_mem_zero (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r) [CompleteSpace H] (hL : LiftHyp E) (hb : GPBase T Hm)
    {e : D.Λ → ℂ[X]} (he : CRTHyp D r e) (m : D.M) {x : H} (hx : x ∈ Hm m) :
    gQ E hL x ∈ (((phiIso E hL hb he).symm ⟨(m, fun _ => 0), fun _ => Nat.zero_le _⟩ : ↥(LatC E)) :
      Submodule ℂ ↥(CombR E)) := by
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ↥(LatC E), L₀ = (phiIso E hL hb he).symm ⟨(m, fun _ => 0), fun _ => Nat.zero_le _⟩ :=
    ⟨_, rfl⟩
  rw [← hL₀]
  have h2 : phiIso E hL hb he L₀ = (⟨(m, fun _ => 0), fun _ => Nat.zero_le _⟩ : GLat D) := by
    rw [hL₀]
    exact OrderIso.apply_symm_apply _ _
  have hm : mOf E hL hb L₀ = m := by
    rw [← phiIso_fst E hL hb he L₀, h2]
  exact gQ_mem E hL L₀.2 ((mOf_clos E hL hb L₀).trans (by rw [hm])) hx

/-- **Theorem 6.1** for the functors of gap data, with parts (a), (b) and (c). -/
theorem thm_several_c : stmt_thm_several_c := by
  intro H _ _ _ _ D T Hm Sig hD hk0 hΛ hb hσ hgp
  obtain ⟨r, hr1, hkr⟩ := exists_r D
  obtain ⟨E⟩ : Nonempty (∀ μ : D.Λ, EigData T D Hm μ.1 r) :=
    ⟨fun μ => (exists_eigData hD hb μ.2 (hk0 μ.1 μ.2) (hgp μ.1 (hΛ μ.2)) hr1 (hkr μ.1 μ.2)).some⟩
  have hL : LiftHyp E := fun V _ _ _ ν A hA =>
    Op.exists_lift (E ν).X (E ν).inj A fun v => LinearMap.mem_range.1 (hA v)
  obtain ⟨e, he⟩ := exists_crtHyp D r
  have := Asm.finite_glat D
  have : Finite ↥(LatC E) := Finite.of_equiv (GLat D) (phiIso E hL hb he).toEquiv.symm
  have hfin : (LatC E).Finite := Set.toFinite _
  have hJ : ∀ μ : D.Λ, JordanAt (E μ) := fun μ => jordanAt (E μ) (hD μ.1 μ.2).1 hb
  exact ⟨↥(CombR E), inferInstance, inferInstance, inferInstance, XC E, SC E, separableSpace_combR' E,
    XC_injective E, XC_comp_SC E, phiIso E hL hb he, fun L => phiIso_clos E hL hb he L,
    fun L L' hcov μ => cov_iff E hL hb he hD hcov μ, fun L L' hcov hne => cov_ne E hL hb he hcov hne,
    fun ζ hζ L => res_of_poly (XC_injective E) (XC_SC E) (Qp D r) (fun x => ⟨gQ E hL x, XC_gQ E hL x⟩) hfin
      (by rw [hσ]; exact hζ) (eval_Qp_ne_zero' hΛ hζ) L.val L.2,
    fun ζ hζ L L' hLL' hne => sev_not_onto E hL hb hgp hζ L L' hLL' hne,
    fun L L' hLL' hm => module_clause E hL hb he hJ hLL' hm,
    fun L L' hLL' hne => not_fd_of_ne E hL hb hLL' hne,
    Qp D r, Qp_ne_zero, Qp_root hΛ, gQ E hL, ContinuousLinearMap.ext fun x => XC_gQ E hL x,
    fun m x hx => gQ_mem_zero E hL hb he m hx⟩

end Sev
end FinInv
