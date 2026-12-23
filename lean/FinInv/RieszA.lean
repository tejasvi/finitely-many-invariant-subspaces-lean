import Mathlib

/-!
# The operator `∂̄` on functions `ℂ → E`, and its area integrals

`E` is a complex normed space. The derivative `f'(z)` is the real derivative `fderiv ℝ f z : ℂ →L[ℝ] E`, and
`dbar f z = (f'(z) 1 + i f'(z) i) / 2`, that is `(f_x + i f_y) / 2`.

What is proved:
* `dbar_smul_of_holo`: `∂̄(φ • g) = ∂̄φ • g` at a point where `φ` is real differentiable and `g` is complex
  differentiable. The product rule gives the extra term `φ • ∂̄g`, and `g'(z) i = i g'(z) 1` makes it vanish.
* `integral_dbar_eq_zero`: if `F` is of class `C¹` with compact support, then `∫ ∂̄F = 0` (area integral over `ℂ`).
  This is integration by parts against the constant function `1`, in the directions `1` and `i`.
* `integral_dbar_smul_eq_zero`: if `φ : ℂ → ℂ` is of class `C¹` with compact support and `g : ℂ → E` is holomorphic on
  an open set that contains the closed support of `φ`, then `∫ ∂̄φ • g = 0`. Indeed `φ • g`, which is `0` off the
  support of `φ`, is of class `C¹` on `ℂ`, and `∂̄φ • g = ∂̄(φ • g)`. Here `E` is complete.
* `continuous_dbar_smul`, `integrable_dbar_smul`: `∂̄φ • g` is continuous and integrable as soon as at each point either
  `∂̄φ` vanishes in a neighbourhood or `g` is continuous. The values of `g` where `∂̄φ` vanishes do not matter.

Mathlib has no definition of `∂̄`. It has the integral formula for the boundary of a rectangle
(`Mathlib/Analysis/Complex/CauchyIntegral.lean`), which is not used here; no contour integral is used.
-/

namespace FinInv.Riesz

open MeasureTheory Filter Topology Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `∂̄f = (f_x + i f_y) / 2`, through the real derivative of `f : ℂ → E`. -/
noncomputable def dbar (f : ℂ → E) (z : ℂ) : E :=
  (1 / 2 : ℂ) • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)

/-- `∂̄` is a local operator. -/
theorem dbar_congr {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbar f =ᶠ[𝓝 z] dbar g :=
  h.eventuallyEq_nhds.mono fun w hw => by simp only [dbar, hw.fderiv_eq]

theorem dbar_const (c : E) (z : ℂ) : dbar (fun _ => c) z = 0 := by
  simp [dbar]

theorem dbar_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  unfold dbar
  rw [fderiv_fun_add hf hg]
  simp only [add_apply]
  module

theorem dbar_sub {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w - g w) z = dbar f z - dbar g z := by
  unfold dbar
  rw [fderiv_fun_sub hf hg]
  simp only [sub_apply]
  module

/-- If `f` is constant near `z`, then `∂̄f` vanishes near `z`. -/
theorem dbar_eventually_zero_of_const {f : ℂ → E} {z : ℂ} {c : E} (h : f =ᶠ[𝓝 z] fun _ => c) :
    dbar f =ᶠ[𝓝 z] 0 :=
  (dbar_congr h).trans (Eventually.of_forall fun w => dbar_const c w)

/-- Off the closed support of `f`, `∂̄f` vanishes in a neighbourhood. -/
theorem dbar_eventually_zero {f : ℂ → E} {z : ℂ} (h : z ∉ tsupport f) : dbar f =ᶠ[𝓝 z] 0 :=
  dbar_eventually_zero_of_const (c := 0) (notMem_tsupport_iff_eventuallyEq.1 h)

theorem mem_tsupport_of_dbar_ne {f : ℂ → E} {z : ℂ} (h : dbar f z ≠ 0) : z ∈ tsupport f := by
  by_contra hz
  exact h (dbar_eventually_zero hz).self_of_nhds

theorem continuous_dbar {f : ℂ → E} (hf : ContDiff ℝ 1 f) : Continuous (dbar f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact ((h.clm_apply continuous_const).add ((h.clm_apply continuous_const).const_smul I)).const_smul (1 / 2 : ℂ)

/-- The product rule for `∂̄` with a holomorphic factor. -/
theorem dbar_smul_of_holo {φ : ℂ → ℂ} {g : ℂ → E} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hg : DifferentiableAt ℂ g z) : dbar (fun w => φ w • g w) z = dbar φ z • g z := by
  have hgR : DifferentiableAt ℝ g z := hg.restrictScalars ℝ
  have h1 : fderiv ℝ g z I = I • fderiv ℝ g z 1 := by
    rw [hg.fderiv_restrictScalars ℝ]
    simp
  have h2 : I • φ z • I • fderiv ℝ g z 1 = -(φ z • fderiv ℝ g z 1) := by
    rw [smul_smul, smul_smul, ← neg_smul]
    congr 1
    linear_combination φ z * I_mul_I
  unfold dbar
  rw [fderiv_fun_smul hφ hgR]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h1]
  rw [smul_add I, h2]
  simp only [smul_eq_mul]
  module

/-- The integral of a directional derivative of a compactly supported `C¹` function is `0`. -/
theorem integral_fderiv_eq_zero {F : ℂ → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (v : ℂ) :
    ∫ z, fderiv ℝ F z v = 0 := by
  have hi : Integrable (fun z => fderiv ℝ F z v) :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℂ)) (𝕜 := ℝ)
    (f := fun _ : ℂ => (1 : ℝ)) (g := F) (v := v) (by simp) (by simpa using hi)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc) (fun x _ => differentiableAt_const _)
    (fun x _ => hF.differentiable one_ne_zero x)
  simpa using h

/-- The area integral of `∂̄F` is `0` for `F` of class `C¹` with compact support. -/
theorem integral_dbar_eq_zero {F : ℂ → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∫ z, dbar F z = 0 := by
  have hi : ∀ v : ℂ, Integrable (fun z => fderiv ℝ F z v) := fun v =>
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hI : Integrable (fun z => I • fderiv ℝ F z I) := (hi I).smul I
  unfold dbar
  rw [integral_smul, integral_add (hi 1) hI, integral_smul, integral_fderiv_eq_zero hF hc,
    integral_fderiv_eq_zero hF hc]
  simp

/-- `∂̄φ • g` is continuous if at each point `∂̄φ` vanishes near the point or `g` is continuous at the point. -/
theorem continuous_dbar_smul {φ : ℂ → ℂ} {g : ℂ → E} (hφ : ContDiff ℝ 1 φ)
    (hg : ∀ z, dbar φ =ᶠ[𝓝 z] 0 ∨ ContinuousAt g z) : Continuous fun z => dbar φ z • g z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases hg z with h | h
  · refine (continuousAt_const (y := (0 : E))).congr (h.mono fun w hw => ?_)
    simp [hw]
  · exact (continuous_dbar hφ).continuousAt.smul h

theorem hasCompactSupport_dbar_smul {φ : ℂ → ℂ} (g : ℂ → E) (hc : HasCompactSupport φ) :
    HasCompactSupport fun z => dbar φ z • g z := by
  refine HasCompactSupport.intro hc fun z hz => ?_
  rw [show dbar φ z = 0 from (dbar_eventually_zero hz).self_of_nhds, zero_smul]

theorem integrable_dbar_smul {φ : ℂ → ℂ} {g : ℂ → E} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hg : ∀ z, dbar φ =ᶠ[𝓝 z] 0 ∨ ContinuousAt g z) : Integrable fun z => dbar φ z • g z :=
  (continuous_dbar_smul hφ hg).integrable_of_hasCompactSupport (hasCompactSupport_dbar_smul g hc)

/-- If `φ` is `C¹` with compact support and `g` is holomorphic on an open set that contains the closed support of `φ`,
then `∫ ∂̄φ • g = 0`. -/
theorem integral_dbar_smul_eq_zero [CompleteSpace E] {φ : ℂ → ℂ} {g : ℂ → E} {U : Set ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hU : IsOpen U) (hsub : tsupport φ ⊆ U) (hg : DifferentiableOn ℂ g U) :
    ∫ z, dbar φ z • g z = 0 := by
  have hF : ContDiff ℝ 1 fun z => φ z • g z := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · have h : ContDiffAt ℂ 1 g z := (hg.analyticAt (hU.mem_nhds (hsub hz))).contDiffAt
      exact hφ.contDiffAt.smul (h.restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hz).mono fun w hw => ?_)
      simp [hw]
  have hFc : HasCompactSupport fun z => φ z • g z :=
    HasCompactSupport.intro hc fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  rw [← integral_dbar_eq_zero hF hFc]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · exact (dbar_smul_of_holo (hφ.differentiable one_ne_zero z)
      (hg.differentiableAt (hU.mem_nhds (hsub hz)))).symm
  · have h0 : (fun w => φ w • g w) =ᶠ[𝓝 z] fun _ => (0 : E) :=
      (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun w hw => by simp [hw]
    have h1 : dbar φ z = 0 := (dbar_eventually_zero hz).self_of_nhds
    have h2 : dbar (fun w => φ w • g w) z = 0 := (dbar_eventually_zero_of_const h0).self_of_nhds
    simp only [h1, h2, zero_smul]

end FinInv.Riesz
