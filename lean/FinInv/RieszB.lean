import FinInv.RieszA

/-!
# Area integrals of `∂̄φ` against the resolvent

`A` is a complex Banach algebra, `a : A`, and `R(z) = (z - a)⁻¹` is Mathlib's `resolvent a z` (which is `0` for `z` in
the spectrum). For a cutoff function `φ : ℂ → ℂ` put `J φ a = ∫ ∂̄φ(z) • R(z)`, an area integral over `ℂ`.

`IsCutoff a φ` says that `φ` is of class `C¹` with compact support and that `∂̄φ` vanishes near every point of the
spectrum of `a`. The last condition holds if `φ` is locally constant near the spectrum (`IsCutoff.of_locally_const`).

What is proved:
* `continuous_J_integrand`, `integrable_J_integrand`: the integrand is continuous and integrable, because `R` is
  continuous off the spectrum and `∂̄φ` vanishes near the spectrum.
* `J_eq_zero`, `J_congr`: `J φ a = 0` if `φ` vanishes near the spectrum, since `R` is holomorphic on the resolvent
  set; so `J φ a` depends only on `φ` near the spectrum.
* `commute_J`: every element that commutes with `a` commutes with `J φ a`.
* `J_mul_J_eq_zero`: `J φ a * J ψ a = 0` if the closed supports of `φ` and `ψ` are disjoint. For `z ≠ w` in the
  resolvent set `R(z) R(w) = (w - z)⁻¹ (R(z) - R(w))` (`resolvent_mul_resolvent`). This splits the product into two
  double integrals. One contains `∫ ∂̄ψ(w) (w - z)⁻¹ dA(w)` with `z` off the support of `ψ`, the other contains
  `∫ ∂̄φ(z) (w - z)⁻¹ dA(z)` with `w` off the support of `φ`, after a change of the order of integration. Both are `0`
  because `(w - z)⁻¹` is holomorphic in each variable off the other one.
-/

namespace FinInv.Riesz

open MeasureTheory Filter Topology Complex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- `φ` is `C¹` with compact support, and `∂̄φ` vanishes near every point of the spectrum of `a`. -/
structure IsCutoff (a : A) (φ : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  dbar_zero : ∀ z ∈ spectrum ℂ a, dbar φ =ᶠ[𝓝 z] 0

/-- A `C¹` function with compact support that is locally constant near the spectrum is a cutoff function. -/
theorem IsCutoff.of_locally_const {a : A} {φ : ℂ → ℂ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ)
    (h3 : ∀ z ∈ spectrum ℂ a, ∃ c : ℂ, φ =ᶠ[𝓝 z] fun _ => c) : IsCutoff a φ :=
  ⟨h1, h2, fun z hz => (h3 z hz).elim fun _ hc => dbar_eventually_zero_of_const hc⟩

/-- `J φ a = ∫ ∂̄φ(z) • (z - a)⁻¹`, an area integral over `ℂ`. -/
noncomputable def J (φ : ℂ → ℂ) (a : A) : A :=
  ∫ z, dbar φ z • resolvent a z

theorem mem_resolventSet_of_notMem {a : A} {z : ℂ} (h : z ∉ spectrum ℂ a) : z ∈ resolventSet ℂ a :=
  Set.notMem_compl_iff.1 h

/-- At each point `∂̄φ` vanishes near the point, or the point is in the closed support and in the resolvent set. -/
theorem IsCutoff.cases {a : A} {φ : ℂ → ℂ} (h : IsCutoff a φ) (z : ℂ) :
    dbar φ =ᶠ[𝓝 z] 0 ∨ (z ∈ tsupport φ ∧ z ∈ resolventSet ℂ a) := by
  by_cases h1 : z ∈ spectrum ℂ a
  · exact Or.inl (h.dbar_zero z h1)
  · by_cases h2 : z ∈ tsupport φ
    · exact Or.inr ⟨h2, mem_resolventSet_of_notMem h1⟩
    · exact Or.inl (dbar_eventually_zero h2)

theorem resolvent_mul_sub {a : A} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    resolvent a z * (algebraMap ℂ A z - a) = 1 :=
  Ring.inverse_mul_cancel _ hz

theorem sub_mul_resolvent {a : A} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    (algebraMap ℂ A z - a) * resolvent a z = 1 :=
  Ring.mul_inverse_cancel _ hz

/-- The resolvent identity `R(z) R(w) = (w - z)⁻¹ (R(z) - R(w))`. -/
theorem resolvent_mul_resolvent {a : A} {z w : ℂ} (hz : z ∈ resolventSet ℂ a) (hw : w ∈ resolventSet ℂ a)
    (hne : z ≠ w) : resolvent a z * resolvent a w = (w - z)⁻¹ • (resolvent a z - resolvent a w) := by
  have key : (w - z) • (resolvent a z * resolvent a w) = resolvent a z - resolvent a w := by
    calc (w - z) • (resolvent a z * resolvent a w)
        = resolvent a z * ((algebraMap ℂ A w - a) - (algebraMap ℂ A z - a)) * resolvent a w := by
          rw [sub_sub_sub_cancel_right, ← map_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
            smul_mul_assoc]
      _ = resolvent a z - resolvent a w := by
          rw [mul_sub, resolvent_mul_sub hz, sub_mul, mul_assoc, sub_mul_resolvent hw, mul_one, one_mul]
  rw [← key, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne.symm), one_smul]

/-- What commutes with `a` commutes with the resolvent. -/
theorem commute_resolvent {a x : A} (h : Commute x a) (z : ℂ) : Commute x (resolvent a z) := by
  have h0 : Commute x (algebraMap ℂ A z) := (Algebra.commutes z x).symm
  have h1 : Commute x (algebraMap ℂ A z - a) := h0.sub_right h
  unfold resolvent
  by_cases hu : IsUnit (algebraMap ℂ A z - a)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu] at h1 ⊢
    rw [Ring.inverse_unit]
    exact h1.units_inv_right
  · rw [Ring.inverse_non_unit _ hu]
    exact Commute.zero_right x

variable [CompleteSpace A]

theorem differentiableAt_resolvent {a : A} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    DifferentiableAt ℂ (resolvent a) z :=
  (spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt

theorem differentiableOn_resolvent (a : A) : DifferentiableOn ℂ (resolvent a) (resolventSet ℂ a) :=
  fun _ hz => (differentiableAt_resolvent hz).differentiableWithinAt

theorem IsCutoff.continuousAt {a : A} {φ : ℂ → ℂ} (h : IsCutoff a φ) (z : ℂ) :
    dbar φ =ᶠ[𝓝 z] 0 ∨ ContinuousAt (resolvent a) z :=
  (h.cases z).imp id fun hz => (differentiableAt_resolvent hz.2).continuousAt

theorem continuous_J_integrand {a : A} {φ : ℂ → ℂ} (h : IsCutoff a φ) :
    Continuous fun z => dbar φ z • resolvent a z :=
  continuous_dbar_smul h.contDiff h.continuousAt

theorem integrable_J_integrand {a : A} {φ : ℂ → ℂ} (h : IsCutoff a φ) :
    Integrable fun z => dbar φ z • resolvent a z :=
  integrable_dbar_smul h.contDiff h.compact h.continuousAt

/-- `J φ a = 0` if `φ` vanishes near the spectrum of `a`. -/
theorem J_eq_zero {a : A} {φ : ℂ → ℂ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ)
    (h3 : ∀ z ∈ spectrum ℂ a, φ =ᶠ[𝓝 z] 0) : J φ a = 0 := by
  refine integral_dbar_smul_eq_zero h1 h2 (spectrum.isOpen_resolventSet a) (fun z hz => ?_)
    (differentiableOn_resolvent a)
  exact mem_resolventSet_of_notMem fun hs => notMem_tsupport_iff_eventuallyEq.2 (h3 z hs) hz

theorem J_add {a : A} {φ ψ : ℂ → ℂ} (hφ : IsCutoff a φ) (hψ : IsCutoff a ψ) :
    J (fun z => φ z + ψ z) a = J φ a + J ψ a := by
  unfold J
  rw [← integral_add (integrable_J_integrand hφ) (integrable_J_integrand hψ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dbar_add (hφ.contDiff.differentiable one_ne_zero z) (hψ.contDiff.differentiable one_ne_zero z), add_smul]

theorem J_sub {a : A} {φ ψ : ℂ → ℂ} (hφ : IsCutoff a φ) (hψ : IsCutoff a ψ) :
    J (fun z => φ z - ψ z) a = J φ a - J ψ a := by
  unfold J
  rw [← integral_sub (integrable_J_integrand hφ) (integrable_J_integrand hψ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dbar_sub (hφ.contDiff.differentiable one_ne_zero z) (hψ.contDiff.differentiable one_ne_zero z), sub_smul]

/-- `J φ a` depends only on the values of `φ` near the spectrum of `a`. -/
theorem J_congr {a : A} {φ ψ : ℂ → ℂ} (hφ : IsCutoff a φ) (hψ : IsCutoff a ψ)
    (h : ∀ z ∈ spectrum ℂ a, φ =ᶠ[𝓝 z] ψ) : J φ a = J ψ a := by
  rw [← sub_eq_zero, ← J_sub hφ hψ]
  exact J_eq_zero (hφ.contDiff.sub hψ.contDiff) (hφ.compact.sub hψ.compact) fun z hz =>
    (h z hz).mono fun w hw => by simp [hw]

/-- Multiplication by `x` on the left goes under the integral. -/
theorem mul_integral_dbar_smul {φ : ℂ → ℂ} {g : ℂ → A} (hi : Integrable fun z => dbar φ z • g z) (x : A) :
    x * ∫ z, dbar φ z • g z = ∫ z, dbar φ z • (x * g z) := by
  have h := (ContinuousLinearMap.mul ℂ A x).integral_comp_comm hi
  simpa only [ContinuousLinearMap.mul_apply', mul_smul_comm] using h.symm

/-- Multiplication by `x` on the right goes under the integral. -/
theorem integral_dbar_smul_mul {φ : ℂ → ℂ} {g : ℂ → A} (hi : Integrable fun z => dbar φ z • g z) (x : A) :
    (∫ z, dbar φ z • g z) * x = ∫ z, dbar φ z • (g z * x) := by
  have h := ((ContinuousLinearMap.mul ℂ A).flip x).integral_comp_comm hi
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', smul_mul_assoc] using h.symm

/-- What commutes with `a` commutes with `J φ a`. -/
theorem commute_J {a x : A} {φ : ℂ → ℂ} (hφ : IsCutoff a φ) (h : Commute x a) : Commute x (J φ a) := by
  have hi := integrable_J_integrand hφ
  change x * J φ a = J φ a * x
  unfold J
  rw [mul_integral_dbar_smul hi, integral_dbar_smul_mul hi]
  simp only [(commute_resolvent h _).eq]

/-- The kernel of the double integral: it is continuous on `ℂ × ℂ`, since the closed supports are disjoint. -/
theorem continuous_kernel {a : A} {φ ψ : ℂ → ℂ} (hφ : IsCutoff a φ) (hψ : IsCutoff a ψ)
    (hd : Disjoint (tsupport φ) (tsupport ψ)) :
    Continuous fun p : ℂ × ℂ => (dbar φ p.1 * dbar ψ p.2 * (p.2 - p.1)⁻¹) • resolvent a p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨z, w⟩ => ?_
  rcases hφ.cases z with h | ⟨hz, -⟩
  · have h' : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), dbar φ p.1 = 0 := (continuousAt_fst (p := (z, w))).eventually h
    refine (continuousAt_const (y := (0 : A))).congr (h'.mono fun p hp => ?_)
    simp [hp]
  rcases hψ.cases w with h | ⟨hw, hw'⟩
  · have h' : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), dbar ψ p.2 = 0 := (continuousAt_snd (p := (z, w))).eventually h
    refine (continuousAt_const (y := (0 : A))).congr (h'.mono fun p hp => ?_)
    simp [hp]
  have hne : w - z ≠ 0 := sub_ne_zero.2 fun e => Set.disjoint_left.1 hd hz (e ▸ hw)
  have c1 : ContinuousAt (fun p : ℂ × ℂ => dbar φ p.1) (z, w) :=
    ((continuous_dbar hφ.contDiff).comp continuous_fst).continuousAt
  have c2 : ContinuousAt (fun p : ℂ × ℂ => dbar ψ p.2) (z, w) :=
    ((continuous_dbar hψ.contDiff).comp continuous_snd).continuousAt
  have c3 : ContinuousAt (fun p : ℂ × ℂ => (p.2 - p.1)⁻¹) (z, w) :=
    (continuous_snd.sub continuous_fst).continuousAt.inv₀ hne
  have c4 : ContinuousAt (fun p : ℂ × ℂ => resolvent a p.2) (z, w) :=
    ContinuousAt.comp (x := (z, w)) (f := Prod.snd) (g := resolvent a)
      (differentiableAt_resolvent hw').continuousAt continuousAt_snd
  exact ((c1.mul c2).mul c3).smul c4

omit [CompleteSpace A] in
theorem hasCompactSupport_kernel {a : A} {φ ψ : ℂ → ℂ} (hφ : IsCutoff a φ) (hψ : IsCutoff a ψ) :
    HasCompactSupport fun p : ℂ × ℂ => (dbar φ p.1 * dbar ψ p.2 * (p.2 - p.1)⁻¹) • resolvent a p.2 := by
  refine HasCompactSupport.intro (IsCompact.prod hφ.compact hψ.compact) fun p hp => ?_
  by_cases h1 : dbar φ p.1 = 0
  · simp [h1]
  by_cases h2 : dbar ψ p.2 = 0
  · simp [h2]
  exact absurd ⟨mem_tsupport_of_dbar_ne h1, mem_tsupport_of_dbar_ne h2⟩ hp

/-- `∫ ∂̄φ(z) (z - w)⁻¹ • x = 0` for `w` off the closed support of `φ`. -/
theorem integral_dbar_inv_eq_zero {φ : ℂ → ℂ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ) {w : ℂ}
    (hw : w ∉ tsupport φ) (x : A) : ∫ z, dbar φ z • ((z - w)⁻¹ • x) = 0 := by
  refine integral_dbar_smul_eq_zero (U := {w}ᶜ) h1 h2 isOpen_compl_singleton
    (fun z hz e => hw ((Set.mem_singleton_iff.1 e) ▸ hz)) fun z hz => ?_
  have hne : z - w ≠ 0 := sub_ne_zero.2 hz
  exact (((differentiableAt_id.sub_const w).inv hne).smul_const x).differentiableWithinAt

/-- For `z` in the resolvent set and off the closed support of `ψ`, `R(z) J(ψ) = -∫ ∂̄ψ(w) (w - z)⁻¹ R(w) dA(w)`. -/
theorem resolvent_mul_J {a : A} {ψ : ℂ → ℂ} (hψ : IsCutoff a ψ) {z : ℂ} (hz : z ∈ resolventSet ℂ a)
    (hz' : z ∉ tsupport ψ) :
    resolvent a z * J ψ a = -∫ w, dbar ψ w • ((w - z)⁻¹ • resolvent a w) := by
  have hinv : ∀ w ∈ tsupport ψ, ContinuousAt (fun w : ℂ => (w - z)⁻¹) w := fun w hw =>
    (continuous_id.sub continuous_const).continuousAt.inv₀ (sub_ne_zero.2 fun e : w = z => hz' (e ▸ hw))
  have i1 : Integrable fun w => dbar ψ w • ((w - z)⁻¹ • resolvent a z) :=
    integrable_dbar_smul hψ.contDiff hψ.compact fun w =>
      (hψ.cases w).imp id fun h => (hinv w h.1).smul continuousAt_const
  have i2 : Integrable fun w => dbar ψ w • ((w - z)⁻¹ • resolvent a w) :=
    integrable_dbar_smul hψ.contDiff hψ.compact fun w =>
      (hψ.cases w).imp id fun h => (hinv w h.1).smul (differentiableAt_resolvent h.2).continuousAt
  have h0 := integral_dbar_inv_eq_zero hψ.contDiff hψ.compact hz' (resolvent a z)
  unfold J
  rw [mul_integral_dbar_smul (integrable_J_integrand hψ), ← zero_sub, ← h0, ← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  rcases hψ.cases w with h | ⟨h1, h2⟩
  · have h' : dbar ψ w = 0 := h.self_of_nhds
    simp [h']
  · have hne : z ≠ w := fun e => hz' (e ▸ h1)
    simp only [resolvent_mul_resolvent hz h2 hne, smul_sub]

/-- **Product zero**: `J φ a * J ψ a = 0` if the closed supports of `φ` and `ψ` are disjoint. -/
theorem J_mul_J_eq_zero {a : A} {φ ψ : ℂ → ℂ} (hφ : IsCutoff a φ) (hψ : IsCutoff a ψ)
    (hd : Disjoint (tsupport φ) (tsupport ψ)) : J φ a * J ψ a = 0 := by
  have h1 : J φ a * J ψ a = ∫ z, dbar φ z • (resolvent a z * J ψ a) :=
    integral_dbar_smul_mul (integrable_J_integrand hφ) (J ψ a)
  have h2 : ∀ z, dbar φ z • (resolvent a z * J ψ a) =
      -∫ w, (dbar φ z * dbar ψ w * (w - z)⁻¹) • resolvent a w := by
    intro z
    rcases hφ.cases z with h | ⟨hz, hz'⟩
    · have h' : dbar φ z = 0 := h.self_of_nhds
      simp [h']
    · rw [resolvent_mul_J hψ hz' (Set.disjoint_left.1 hd hz), smul_neg, ← integral_smul]
      simp only [smul_smul, mul_assoc]
  have h3 : ∀ w, ∫ z, (dbar φ z * dbar ψ w * (w - z)⁻¹) • resolvent a w = 0 := by
    intro w
    by_cases hw : dbar ψ w = 0
    · simp [hw]
    · have hw' : w ∉ tsupport φ := Set.disjoint_right.1 hd (mem_tsupport_of_dbar_ne hw)
      rw [← integral_dbar_inv_eq_zero hφ.contDiff hφ.compact hw' (-(dbar ψ w • resolvent a w))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_smul, ← neg_smul]
      congr 1
      rw [← neg_sub z w, inv_neg]
      ring
  have h4 := integral_integral_swap_of_hasCompactSupport (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
    (f := fun z w : ℂ => (dbar φ z * dbar ψ w * (w - z)⁻¹) • resolvent a w)
    (continuous_kernel hφ hψ hd) (hasCompactSupport_kernel hφ hψ)
  simp only [h3, integral_zero] at h4
  rw [h1]
  simp only [h2]
  rw [integral_neg, h4, neg_zero]

end FinInv.Riesz
