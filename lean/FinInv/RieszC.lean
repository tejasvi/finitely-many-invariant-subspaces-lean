import FinInv.RieszB

/-!
# The Riesz idempotent in a Banach algebra

`a` is an element of a complex Banach algebra `A` whose spectrum is `K₁ ∪ K₂` with `K₁`, `K₂` compact and disjoint.
`J φ a = ∫ ∂̄φ(z) • (z - a)⁻¹` is the area integral of `FinInv/RieszB.lean`.

What is proved:
* `exists_cutoffs`: there are `C¹` functions `φ₁`, `φ₂` with disjoint compact supports and `φ_i = 1` near `K_i`.
* `rad`: the radial function `w ↦ s(2 - |w|²)`, where `s` is Mathlib's `Real.smoothTransition`. It is `1` for `|w| ≤ 1`,
  it has compact support, and `∂̄ rad(w) = -s'(2 - |w|²) w`.
* `radConst = ∫ ∂̄ rad(w) w⁻¹` is not `0` (`radConst_ne_zero`): it is minus the integral of the continuous function
  `s'(2 - |w|²) ≥ 0`, which is not identically `0`. No polar coordinates and no value of an integral are used.
* `J_eq_radConst`: `J φ a = radConst • 1` for every cutoff function `φ` that is `1` near the spectrum of `a`. For large
  `ρ` the function `rad(z / ρ)` is another such function, so `J φ a` is its integral, and the substitution `z = ρ w`
  gives `J φ a = ∫ ∂̄ rad(w) • ρ R(ρ w)`. Here `ρ R(ρ w) = w⁻¹ (1 + a R(ρ w))`, which tends to `w⁻¹` as `ρ → ∞`, and
  dominated convergence applies.
* `exists_idempotent`: there is an idempotent `P`, namely `J φ₁ a / radConst`, that commutes with everything that
  commutes with `a`, such that for each `ζ ∉ K₁` some `S` with the same commutation property has `(ζ - a) S = P`, and
  for each `ζ ∉ K₂` some such `S` has `(ζ - a) S = 1 - P`. Off the spectrum `S` is `R(ζ) P`, respectively
  `R(ζ) (1 - P)`. For `ζ` in the other part of the spectrum, `S` is a multiple of `∫ ∂̄φ(z) (z - ζ)⁻¹ • R(z)` with
  `φ = φ₁`, respectively `φ = φ₂` (`exists_partial_inverse`).
-/

namespace FinInv.Riesz

open MeasureTheory Filter Topology Complex Bornology

/-! ### Cutoff functions -/

theorem exists_cutoff {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ z ∈ K, φ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1) (modelWithCornersSelf ℝ ℂ)
    hK.isClosed hKL
  have hf : ContDiff ℝ 1 (f : ℂ → ℝ) := f.contMDiff.contDiff
  have hz : ∀ z ∉ L, ((f z : ℝ) : ℂ) = 0 := fun z hz => by rw [h0 z hz, ofReal_zero]
  refine ⟨fun z => ((f z : ℝ) : ℂ), ofRealCLM.contDiff.comp hf, HasCompactSupport.intro hL hz, ?_, fun z hzK => ?_⟩
  · refine (closure_minimal (fun z hz' => ?_) hL.isClosed).trans hLU
    by_contra h
    exact hz' (hz z h)
  · exact ((eventually_nhdsSet_iff_forall.1 h1) z hzK).mono fun w hw => by simp only [hw, ofReal_one]

/-- Two disjoint compact sets have `C¹` cutoff functions with disjoint compact supports. -/
theorem exists_cutoffs {K₁ K₂ : Set ℂ} (h1 : IsCompact K₁) (h2 : IsCompact K₂) (hd : Disjoint K₁ K₂) :
    ∃ φ ψ : ℂ → ℂ, (ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ z ∈ K₁, φ =ᶠ[𝓝 z] fun _ => 1) ∧
      (ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ ∀ z ∈ K₂, ψ =ᶠ[𝓝 z] fun _ => 1) ∧
      Disjoint (tsupport φ) (tsupport ψ) := by
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact h1 h2 hd
  obtain ⟨φ, a1, a2, a3, a4⟩ := exists_cutoff h1 hU hKU
  obtain ⟨ψ, b1, b2, b3, b4⟩ := exists_cutoff h2 hV hKV
  exact ⟨φ, ψ, ⟨a1, a2, a4⟩, ⟨b1, b2, b4⟩, hUV.mono a3 b3⟩

/-! ### The radial function -/

/-- `2 - |w|²`. -/
noncomputable def radArg (w : ℂ) : ℝ := 2 - (w.re * w.re + w.im * w.im)

/-- The radial cutoff function `s(2 - |w|²)`. -/
noncomputable def rad (w : ℂ) : ℂ := ((Real.smoothTransition (radArg w) : ℝ) : ℂ)

/-- `s'(2 - |w|²)`. -/
noncomputable def radD (w : ℂ) : ℝ := deriv Real.smoothTransition (radArg w)

theorem radArg_eq (w : ℂ) : radArg w = 2 - ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, radArg]

theorem contDiff_radArg : ContDiff ℝ 1 radArg :=
  contDiff_const.sub ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff))

theorem contDiff_rad : ContDiff ℝ 1 rad :=
  ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := 1)).comp contDiff_radArg)

theorem rad_eq_one {w : ℂ} (h : ‖w‖ < 1) : rad =ᶠ[𝓝 w] fun _ => 1 := by
  have h1 : ∀ᶠ v : ℂ in 𝓝 w, ‖v‖ < 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const h
  refine h1.mono fun v hv => ?_
  have : 1 ≤ radArg v := by
    rw [radArg_eq]
    nlinarith [norm_nonneg v]
  simp only [rad, Real.smoothTransition.one_of_one_le this, ofReal_one]

theorem radArg_neg {w : ℂ} (h : w ∉ Metric.closedBall (0 : ℂ) 2) : radArg w < 0 := by
  have h' : 2 < ‖w‖ := by simpa using h
  rw [radArg_eq]
  nlinarith

theorem hasCompactSupport_rad : HasCompactSupport rad :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun w hw => by
    simp only [rad, Real.smoothTransition.zero_of_nonpos (radArg_neg hw).le, ofReal_zero]

theorem rad_cases (w : ℂ) : dbar rad =ᶠ[𝓝 w] 0 ∨ 1 ≤ ‖w‖ := by
  rcases lt_or_ge ‖w‖ 1 with h | h
  · exact Or.inl (dbar_eventually_zero_of_const (rad_eq_one h))
  · exact Or.inr h

theorem dbar_rad (w : ℂ) : dbar rad w = -(radD w : ℂ) * w := by
  have hre : HasFDerivAt (fun v : ℂ => v.re) reCLM w := reCLM.hasFDerivAt
  have him : HasFDerivAt (fun v : ℂ => v.im) imCLM w := imCLM.hasFDerivAt
  have hq := ((hre.mul hre).add (him.mul him)).const_sub 2
  have hs : HasDerivAt Real.smoothTransition (radD w) (radArg w) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h1 := ofRealCLM.hasFDerivAt.comp w (hs.comp_hasFDerivAt w hq)
  have h2 : fderiv ℝ rad w = _ := h1.fderiv
  unfold dbar
  rw [h2]
  simp
  apply Complex.ext <;> simp <;> ring

theorem deriv_smoothTransition_of_neg {x : ℝ} (h : x < 0) : deriv Real.smoothTransition x = 0 := by
  have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_lt_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
  rw [h1.deriv_eq, deriv_const]

theorem deriv_smoothTransition_of_one_lt {x : ℝ} (h : 1 < x) : deriv Real.smoothTransition x = 0 := by
  have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
    (eventually_gt_nhds h).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
  rw [h1.deriv_eq, deriv_const]

theorem exists_radD_ne_zero : ∃ w, radD w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ x, deriv Real.smoothTransition x = 0 := fun x => by
    rcases lt_or_ge 1 x with hx | hx
    · exact deriv_smoothTransition_of_one_lt hx
    · have h := hcon ((√(2 - x) : ℝ) : ℂ)
      have h2 : radArg ((√(2 - x) : ℝ) : ℂ) = x := by
        rw [radArg, ofReal_re, ofReal_im, Real.mul_self_sqrt (by linarith)]
        ring
      rwa [radD, h2] at h
  have h := is_const_of_deriv_eq_zero ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) h0 0 1
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h
  exact zero_ne_one h

/-- The constant `∫ ∂̄ rad(w) w⁻¹`. -/
noncomputable def radConst : ℂ := ∫ w, dbar rad w • w⁻¹

theorem radConst_ne_zero : radConst ≠ 0 := by
  have h1 : ∀ w, dbar rad w • w⁻¹ = ((-radD w : ℝ) : ℂ) := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · have : radD 0 = 0 := deriv_smoothTransition_of_one_lt (by simp [radArg])
      simp [this]
    · rw [dbar_rad, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hw, mul_one, ofReal_neg]
  have hc : Continuous radD :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp contDiff_radArg.continuous
  have hs : HasCompactSupport radD := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun w hw =>
    deriv_smoothTransition_of_neg (radArg_neg hw)
  obtain ⟨w, hw⟩ := exists_radD_ne_zero
  have hpos : 0 < ∫ w, radD w := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs
    (fun w => Real.smoothTransition.monotone.deriv_nonneg) hw
  unfold radConst
  simp only [h1]
  rw [integral_complex_ofReal, integral_neg]
  exact ofReal_ne_zero.2 (neg_ne_zero.2 hpos.ne')

theorem dbar_comp_smul {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (r : ℝ) (z : ℂ) :
    dbar (fun v => f (r • v)) z = (r : ℂ) * dbar f (r • z) := by
  have h1 : HasFDerivAt (fun v : ℂ => r • v) (r • ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).const_smul r
  have h2 := (hf.differentiable one_ne_zero (r • z)).hasFDerivAt.comp z h1
  have h3 : ∀ v, fderiv ℝ (fun v => f (r • v)) z v = (r : ℂ) * fderiv ℝ f (r • z) v := fun v => by
    rw [show fderiv ℝ (fun v => f (r • v)) z = _ from h2.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, real_smul]
  unfold dbar
  rw [h3, h3]
  simp only [smul_eq_mul]
  ring

/-! ### The integral of a function that is `1` near the spectrum -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem smul_resolvent {a : A} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    z • resolvent a z = 1 + a * resolvent a z := by
  have h := sub_mul_resolvent hz
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  exact sub_eq_iff_eq_add.1 h

theorem smul_resolvent_scaled {a : A} {ρ : ℝ} {w : ℂ} (hw : w ≠ 0) (h : ρ • w ∈ resolventSet ℂ a) :
    (ρ : ℂ) • resolvent a (ρ • w) = w⁻¹ • (1 + a * resolvent a (ρ • w)) := by
  rw [← smul_resolvent h, smul_smul, real_smul]
  congr 1
  field_simp

/-- The substitution `z = ρ w`. -/
theorem J_rad_scaled (a : A) {ρ : ℝ} (hρ : 0 < ρ) :
    J (fun z => rad (ρ⁻¹ • z)) a = ∫ w, dbar rad w • ((ρ : ℂ) • resolvent a (ρ • w)) := by
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have h := Measure.integral_comp_inv_smul (volume : Measure ℂ)
    (fun w : ℂ => dbar rad w • ((ρ : ℂ)⁻¹ • resolvent a (ρ • w))) ρ
  have h1 : J (fun z => rad (ρ⁻¹ • z)) a =
      ∫ z, dbar rad (ρ⁻¹ • z) • ((ρ : ℂ)⁻¹ • resolvent a (ρ • ρ⁻¹ • z)) := by
    unfold J
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [dbar_comp_smul contDiff_rad, smul_inv_smul₀ hρ.ne', smul_smul, ofReal_inv]
    congr 1
    ring
  rw [h1, h, finrank_real_complex, abs_of_pos (pow_pos hρ 2), ← Complex.coe_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [smul_smul]
  congr 1
  push_cast
  field_simp

variable [CompleteSpace A]

/-- Far from `0` the resolvent exists and has norm at most `1`. -/
theorem exists_radius (a : A) : ∃ r : ℝ, ∀ z : ℂ, r ≤ ‖z‖ → z ∈ resolventSet ℂ a ∧ ‖resolvent a z‖ ≤ 1 := by
  have h1 : ∀ᶠ z in cobounded ℂ, ‖resolvent a z‖ < 1 :=
    (spectrum.resolvent_tendsto_cobounded a).norm.eventually_lt_const (by simp)
  have h2 : ∀ᶠ z in cobounded ℂ, IsUnit (resolvent a z) := spectrum.eventually_isUnit_resolvent a
  obtain ⟨r, -, hr⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 (h1.and h2)
  exact ⟨r, fun z hz => ⟨spectrum.isUnit_resolvent.2 (hr hz).2, (hr hz).1.le⟩⟩

theorem tendsto_J_rad (a : A) :
    Tendsto (fun ρ : ℝ => ∫ w, dbar rad w • ((ρ : ℂ) • resolvent a (ρ • w))) atTop
      (𝓝 (∫ w, dbar rad w • (w⁻¹ • (1 : A)))) := by
  obtain ⟨r, hr⟩ := exists_radius a
  have hlarge : ∀ ρ : ℝ, max r 1 ≤ ρ → ∀ w : ℂ, 1 ≤ ‖w‖ → r ≤ ‖ρ • w‖ := fun ρ hρ w hw => by
    have h1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
    have h2 : r ≤ ρ := (le_max_left _ _).trans hρ
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hne : ∀ w : ℂ, 1 ≤ ‖w‖ → w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith)
  have hbi : Integrable fun w : ℂ => dbar rad w • w⁻¹ :=
    integrable_dbar_smul contDiff_rad hasCompactSupport_rad fun w =>
      (rad_cases w).imp id fun h => continuousAt_id.inv₀ (hne w h)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w => ‖dbar rad w • w⁻¹‖ * (‖(1 : A)‖ + ‖a‖)) ?_ ?_ (hbi.norm.mul_const _) ?_
  · filter_upwards [eventually_ge_atTop (max r 1)] with ρ hρ
    refine (continuous_dbar_smul contDiff_rad fun w => (rad_cases w).imp id fun h => ?_).aestronglyMeasurable
    have h1 : ContinuousAt (resolvent a) (ρ • w) :=
      (differentiableAt_resolvent (hr _ (hlarge ρ hρ w h)).1).continuousAt
    have h2 : ContinuousAt (fun v : ℂ => ρ • v) w := (continuous_const_smul ρ).continuousAt
    exact (ContinuousAt.comp (f := fun v : ℂ => ρ • v) (g := resolvent a) h1 h2).const_smul (ρ : ℂ)
  · filter_upwards [eventually_ge_atTop (max r 1)] with ρ hρ
    refine Eventually.of_forall fun w => ?_
    rcases rad_cases w with h | h
    · have h' : dbar rad w = 0 := h.self_of_nhds
      simp [h']
    · obtain ⟨h1, h2⟩ := hr _ (hlarge ρ hρ w h)
      rw [smul_resolvent_scaled (hne w h) h1, smul_smul, norm_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      have h3 : ‖a * resolvent a (ρ • w)‖ ≤ ‖a‖ * 1 :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      linarith
  · refine Eventually.of_forall fun w => ?_
    rcases rad_cases w with h | h
    · have h' : dbar rad w = 0 := h.self_of_nhds
      simp [h']
    · have h1 : Tendsto (fun ρ : ℝ => ρ • w) atTop (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine (tendsto_id.atTop_mul_const (norm_pos_iff.2 (hne w h))).congr' ?_
        filter_upwards [eventually_ge_atTop 0] with ρ hρ
        rw [norm_smul, Real.norm_of_nonneg hρ, id]
      have h2 : Tendsto (fun ρ : ℝ => w⁻¹ • (1 + a * resolvent a (ρ • w))) atTop (𝓝 (w⁻¹ • (1 + a * 0))) :=
        ((((spectrum.resolvent_tendsto_cobounded a).comp h1).const_mul a).const_add 1).const_smul w⁻¹
      rw [mul_zero, add_zero] at h2
      refine (h2.congr' ?_).const_smul (dbar rad w)
      filter_upwards [eventually_ge_atTop (max r 1)] with ρ hρ
      exact (smul_resolvent_scaled (hne w h) (hr _ (hlarge ρ hρ w h)).1).symm

/-- `J φ a = radConst • 1` if `φ` is `1` near the spectrum of `a`. -/
theorem J_eq_radConst {a : A} {φ : ℂ → ℂ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ)
    (h3 : ∀ z ∈ spectrum ℂ a, φ =ᶠ[𝓝 z] fun _ => 1) : J φ a = radConst • (1 : A) := by
  have hφ : IsCutoff a φ := IsCutoff.of_locally_const h1 h2 fun z hz => ⟨1, h3 z hz⟩
  have hconst : ∫ w, dbar rad w • (w⁻¹ • (1 : A)) = radConst • (1 : A) := by
    unfold radConst
    rw [← integral_smul_const]
    simp only [smul_smul, smul_eq_mul]
  rw [← hconst]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (tendsto_J_rad a)
  obtain ⟨r, hr⟩ := exists_radius a
  filter_upwards [eventually_ge_atTop (max r 1)] with ρ hρ
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hρr : r ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hone : ∀ z ∈ spectrum ℂ a, (fun v => rad (ρ⁻¹ • v)) =ᶠ[𝓝 z] fun _ => 1 := fun z hz => by
    have hzr : ‖z‖ < ρ := by
      by_contra hcon
      exact hz (hr z (hρr.trans (not_lt.1 hcon))).1
    have hz1 : ‖ρ⁻¹ • z‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ0).le, inv_mul_lt_iff₀ hρ0, mul_one]
      exact hzr
    exact (continuous_const_smul ρ⁻¹).continuousAt.eventually (rad_eq_one hz1)
  have hψ : IsCutoff a fun v => rad (ρ⁻¹ • v) :=
    IsCutoff.of_locally_const (contDiff_rad.comp (contDiff_const_smul ρ⁻¹))
      (hasCompactSupport_rad.comp_smul (inv_pos.2 hρ0).ne') fun z hz => ⟨1, hone z hz⟩
  rw [← J_rad_scaled a hρ0]
  exact J_congr hφ hψ fun z hz => (h3 z hz).trans (hone z hz).symm

/-! ### The idempotent -/

/-- For `ζ` off the closed support of `φ`, `-J φ a` is `ζ - a` times an element that commutes with everything that
commutes with `a`. -/
theorem exists_partial_inverse {a : A} {φ : ℂ → ℂ} (hφ : IsCutoff a φ) {ζ : ℂ} (hζ : ζ ∉ tsupport φ) :
    ∃ S : A, (∀ x, Commute x a → Commute x S) ∧ (algebraMap ℂ A ζ - a) * S = -J φ a := by
  have hinv : ∀ z ∈ tsupport φ, ContinuousAt (fun z : ℂ => (z - ζ)⁻¹) z := fun z hz =>
    (continuous_id.sub continuous_const).continuousAt.inv₀ (sub_ne_zero.2 fun e : z = ζ => hζ (e ▸ hz))
  have i1 : Integrable fun z => dbar φ z • ((z - ζ)⁻¹ • resolvent a z) :=
    integrable_dbar_smul hφ.contDiff hφ.compact fun z =>
      (hφ.cases z).imp id fun h => (hinv z h.1).smul (differentiableAt_resolvent h.2).continuousAt
  have i2 : Integrable fun z => dbar φ z • ((z - ζ)⁻¹ • (1 : A)) :=
    integrable_dbar_smul hφ.contDiff hφ.compact fun z =>
      (hφ.cases z).imp id fun h => (hinv z h.1).smul continuousAt_const
  refine ⟨∫ z, dbar φ z • ((z - ζ)⁻¹ • resolvent a z), fun x hx => ?_, ?_⟩
  · change x * _ = _ * x
    rw [mul_integral_dbar_smul i1, integral_dbar_smul_mul i1]
    simp only [mul_smul_comm, smul_mul_assoc, (commute_resolvent hx _).eq]
  · have h0 := integral_dbar_inv_eq_zero hφ.contDiff hφ.compact hζ (1 : A)
    unfold J
    rw [mul_integral_dbar_smul i1, ← zero_sub, ← h0, ← integral_sub i2 (integrable_J_integrand hφ)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    rcases hφ.cases z with h | ⟨h1, h2⟩
    · have h' : dbar φ z = 0 := h.self_of_nhds
      simp [h']
    · have hne : z - ζ ≠ 0 := sub_ne_zero.2 fun e => hζ (e ▸ h1)
      have h3 : (algebraMap ℂ A ζ - a) * resolvent a z = 1 - (z - ζ) • resolvent a z := by
        have h4 := sub_mul_resolvent h2
        rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h4 ⊢
        rw [← h4, sub_smul]
        abel
      simp only [mul_smul_comm, h3, smul_sub, inv_smul_smul₀ hne]

/-- **The Riesz idempotent** in a Banach algebra, for a splitting of the spectrum into disjoint compact sets. -/
theorem exists_idempotent {a : A} {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hd : Disjoint K₁ K₂)
    (hs : spectrum ℂ a = K₁ ∪ K₂) :
    ∃ P : A, P * P = P ∧ (∀ x, Commute x a → Commute x P) ∧
      (∀ ζ ∉ K₁, ∃ S : A, (∀ x, Commute x a → Commute x S) ∧ (algebraMap ℂ A ζ - a) * S = P) ∧
      ∀ ζ ∉ K₂, ∃ S : A, (∀ x, Commute x a → Commute x S) ∧ (algebraMap ℂ A ζ - a) * S = 1 - P := by
  obtain ⟨φ, ψ, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hdis⟩ := exists_cutoffs hK₁ hK₂ hd
  have hφK : ∀ z ∈ K₁, z ∈ tsupport φ := fun z hz => by
    by_contra h
    exact one_ne_zero ((a3 z hz).self_of_nhds.symm.trans (image_eq_zero_of_notMem_tsupport h))
  have hψK : ∀ z ∈ K₂, z ∈ tsupport ψ := fun z hz => by
    by_contra h
    exact one_ne_zero ((b3 z hz).self_of_nhds.symm.trans (image_eq_zero_of_notMem_tsupport h))
  have hφ0 : ∀ z ∈ K₂, φ =ᶠ[𝓝 z] fun _ => 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 (Set.disjoint_right.1 hdis (hψK z hz))
  have hψ0 : ∀ z ∈ K₁, ψ =ᶠ[𝓝 z] fun _ => 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 (Set.disjoint_left.1 hdis (hφK z hz))
  have hφ : IsCutoff a φ := IsCutoff.of_locally_const a1 a2 fun z hz =>
    (hs ▸ hz : z ∈ K₁ ∪ K₂).elim (fun h => ⟨1, a3 z h⟩) fun h => ⟨0, hφ0 z h⟩
  have hψ : IsCutoff a ψ := IsCutoff.of_locally_const b1 b2 fun z hz =>
    (hs ▸ hz : z ∈ K₁ ∪ K₂).elim (fun h => ⟨0, hψ0 z h⟩) fun h => ⟨1, b3 z h⟩
  have hsum : J φ a + J ψ a = radConst • (1 : A) := by
    rw [← J_add hφ hψ]
    refine J_eq_radConst (a1.add b1) (a2.add b2) fun z hz => ?_
    rcases (hs ▸ hz : z ∈ K₁ ∪ K₂) with h | h
    · filter_upwards [a3 z h, hψ0 z h] with w h1 h2
      rw [h1, h2, add_zero]
    · filter_upwards [hφ0 z h, b3 z h] with w h1 h2
      rw [h1, h2, zero_add]
  have hc := radConst_ne_zero
  have hQ : radConst⁻¹ • J ψ a = 1 - radConst⁻¹ • J φ a := by
    rw [eq_sub_iff_add_eq', ← smul_add, hsum, inv_smul_smul₀ hc]
  have hzero : radConst⁻¹ • J φ a * (radConst⁻¹ • J ψ a) = 0 := by
    rw [smul_mul_smul_comm, J_mul_J_eq_zero hφ hψ hdis, smul_zero]
  have hPc : ∀ x, Commute x a → Commute x (radConst⁻¹ • J φ a) := fun x hx => (commute_J hφ hx).smul_right _
  have hQc : ∀ x, Commute x a → Commute x (radConst⁻¹ • J ψ a) := fun x hx => (commute_J hψ hx).smul_right _
  have key : ∀ {χ : ℂ → ℂ} {K K' : Set ℂ}, IsCutoff a χ → spectrum ℂ a = K ∪ K' → (∀ z ∈ K', z ∉ tsupport χ) →
      (∀ x, Commute x a → Commute x (radConst⁻¹ • J χ a)) → ∀ ζ ∉ K,
      ∃ S : A, (∀ x, Commute x a → Commute x S) ∧ (algebraMap ℂ A ζ - a) * S = radConst⁻¹ • J χ a := by
    intro χ K K' hχ hK hK' hcomm ζ hζ
    by_cases h : ζ ∈ spectrum ℂ a
    · have hζ' : ζ ∈ K' := (hK ▸ h : ζ ∈ K ∪ K').resolve_left hζ
      obtain ⟨S, hS1, hS2⟩ := exists_partial_inverse hχ (hK' ζ hζ')
      refine ⟨-(radConst⁻¹ • S), fun x hx => ((hS1 x hx).smul_right _).neg_right, ?_⟩
      rw [mul_neg, mul_smul_comm, hS2, smul_neg, neg_neg]
    · refine ⟨resolvent a ζ * (radConst⁻¹ • J χ a), fun x hx => (commute_resolvent hx ζ).mul_right (hcomm x hx), ?_⟩
      rw [← mul_assoc, sub_mul_resolvent (mem_resolventSet_of_notMem h), one_mul]
  refine ⟨radConst⁻¹ • J φ a, ?_, hPc, ?_, ?_⟩
  · rw [hQ, mul_sub, mul_one, sub_eq_zero] at hzero
    exact hzero.symm
  · exact key hφ hs (fun z hz => Set.disjoint_right.1 hdis (hψK z hz)) hPc
  · rw [← hQ]
    exact key hψ (hs.trans (Set.union_comm _ _)) (fun z hz => Set.disjoint_left.1 hdis (hφK z hz)) hQc

end FinInv.Riesz
