import ISP.NecB

/-!
# Theorem 8.1, assembled from parts (a) and (b); the quasinilpotent case

For a `1`-cover `a ⋖ b` with gap `b ⊖ a = ℂ e`, `T e ∈ b = a ⊕ ℂ e` gives `T e - c e ∈ a` for some
`c`, and then `(T − c) b ⊆ a`: the cover has eigenvalue `c`. Inductively `T^n e - c^n e ∈ a`, so
`⟪e, T^n e⟫ = c^n` for a unit vector `e ⊥ a`, and `|c|^n ≤ ‖T^n‖`. If `T` is quasinilpotent,
Gelfand's formula `‖T^n‖^{1/n} → 0` forces `c = 0`. Hence, by (a) and (b), the covers in `[x, y]`
and in `[z, x']` are not `1`-covers, and since every gap has dimension `1` or `∞`
(Lemma 2.1(b)), they are `∞`-covers.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace NecFull

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A one-dimensional gap is spanned by a unit vector. -/
theorem exists_unit_gap {a b : Submodule ℂ H} (h : Module.finrank ℂ ↥(b ⊓ aᗮ) = 1) :
    ∃ e : H, e ∈ b ⊓ aᗮ ∧ ‖e‖ = 1 ∧ ∀ u ∈ b ⊓ aᗮ, ∃ d : ℂ, u = d • e := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h
  have hv0' : (v : H) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  refine ⟨(‖(v : H)‖⁻¹ : ℂ) • (v : H), (b ⊓ aᗮ).smul_mem _ v.2, norm_smul_inv_norm hv0', ?_⟩
  intro u hu
  obtain ⟨c, hc⟩ := hv ⟨u, hu⟩
  have hc' : c • (v : H) = u := congrArg Subtype.val hc
  have hn : ((‖(v : H)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0'
  refine ⟨c * (‖(v : H)‖ : ℂ), ?_⟩
  rw [← hc', smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]

/-- A `1`-cover has an eigenvalue: `(T − c) b ⊆ a` for some `c`. -/
theorem exists_eigen {T : H →L[ℂ] H} {a b : Submodule ℂ H} (hab : IsCoverIn T a b)
    (h1 : Module.finrank ℂ ↥(b ⊓ aᗮ) = 1) : ∃ c : ℂ, ∀ v ∈ b, T v - c • v ∈ a := by
  have := hasOrthogonalProjection_of_isClosed hab.1.1
  obtain ⟨e, heG, -, hspan⟩ := exists_unit_gap h1
  have hdec : ∀ v ∈ b, ∃ d : ℂ, v - a.starProjection v = d • e := fun v hv =>
    hspan _ (Submodule.mem_inf.2 ⟨b.sub_mem hv (hab.2.2.1.le (a.starProjection_apply_mem v)),
      Submodule.sub_starProjection_mem_orthogonal v⟩)
  have heb : e ∈ b := (Submodule.mem_inf.1 heG).1
  obtain ⟨c, hc⟩ := hdec (T e) (hab.2.1.2 e heb)
  have hTe : T e - c • e ∈ a := by
    have h2 : T e - c • e = a.starProjection (T e) := by
      rw [← hc]
      abel
    rw [h2]
    exact a.starProjection_apply_mem _
  refine ⟨c, fun v hv => ?_⟩
  obtain ⟨d, hd⟩ := hdec v hv
  obtain ⟨p, hp⟩ : ∃ p : H, p = a.starProjection v := ⟨_, rfl⟩
  have hpa : p ∈ a := by
    rw [hp]
    exact a.starProjection_apply_mem v
  have hv' : v = p + d • e := by
    rw [hp, ← hd]
    abel
  have key : T v - c • v = (T p - c • p) + d • (T e - c • e) := by
    rw [hv', map_add, map_smul]
    module
  rw [key]
  exact a.add_mem (a.sub_mem (hab.1.2 p hpa) (a.smul_mem c hpa)) (a.smul_mem d hTe)

omit [CompleteSpace H] in
/-- `|c|^n ≤ ‖T^n‖` for the eigenvalue `c` of a `1`-cover. -/
theorem norm_pow_le {T : H →L[ℂ] H} {a b : Submodule ℂ H} (ha : a ∈ Lat T) {c : ℂ}
    (hc : ∀ v ∈ b, T v - c • v ∈ a) {e : H} (heb : e ∈ b) (hea : e ∈ aᗮ) (he1 : ‖e‖ = 1)
    (n : ℕ) : ‖c‖ ^ n ≤ ‖T ^ n‖ := by
  have hmem : ∀ m : ℕ, (T ^ m) e - c ^ m • e ∈ a := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, one_smul, sub_self]
      exact a.zero_mem
    | succ m ih =>
      have hT : (T ^ (m + 1)) e = T ((T ^ m) e) := by
        rw [pow_succ', mul_apply_eq_comp]
      have h1 : (T ^ (m + 1)) e - c ^ (m + 1) • e =
          T ((T ^ m) e - c ^ m • e) + c ^ m • (T e - c • e) := by
        rw [hT, map_sub, map_smul]
        module
      rw [h1]
      exact a.add_mem (ha.2 _ ih) (a.smul_mem _ (hc e heb))
  have hin : ⟪e, (T ^ n) e⟫_ℂ = c ^ n := by
    have h0 : ⟪e, (T ^ n) e - c ^ n • e⟫_ℂ = 0 := (Submodule.mem_orthogonal' a e).1 hea _ (hmem n)
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he1, sub_eq_zero] at h0
    rw [h0]
    simp
  calc ‖c‖ ^ n = ‖⟪e, (T ^ n) e⟫_ℂ‖ := by rw [hin, norm_pow]
    _ ≤ ‖e‖ * ‖(T ^ n) e‖ := norm_inner_le_norm _ _
    _ ≤ ‖e‖ * (‖T ^ n‖ * ‖e‖) := mul_le_mul_of_nonneg_left ((T ^ n).le_opNorm e) (norm_nonneg e)
    _ = ‖T ^ n‖ := by rw [he1, one_mul, mul_one]

/-- Gelfand's formula: if `|c|^n ≤ ‖T^n‖` for every `n` and `T` is quasinilpotent, then `c = 0`. -/
theorem eq_zero_of_norm_pow_le {T : H →L[ℂ] H} (hqn : spectralRadius ℂ T = 0) {c : ℂ}
    (hpow : ∀ n : ℕ, ‖c‖ ^ n ≤ ‖T ^ n‖) : c = 0 := by
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  rw [hqn] at hlim
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal ‖c‖ ≤ ENNReal.ofReal (‖T ^ n‖ ^ (1 / n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    apply ENNReal.ofReal_le_ofReal
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc ‖c‖ = (‖c‖ ^ n) ^ (1 / n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hn',
            Real.rpow_one]
      _ ≤ ‖T ^ n‖ ^ (1 / n : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg (norm_nonneg c) n) (hpow n) (by positivity)
  have h0 : ENNReal.ofReal ‖c‖ ≤ 0 := ge_of_tendsto hlim hle
  exact norm_le_zero_iff.1 (ENNReal.ofReal_eq_zero.1 (le_antisymm h0 zero_le))

/-- For quasinilpotent `T`, every `1`-cover has eigenvalue `0`. -/
theorem eigen_eq_zero {T : H →L[ℂ] H} (hqn : spectralRadius ℂ T = 0) {a b : Submodule ℂ H}
    (h : IsDimOneCover T a b) {c : ℂ} (hc : ∀ v ∈ b, T v - c • v ∈ a) : c = 0 := by
  obtain ⟨e, heG, he1, -⟩ := exists_unit_gap h.2
  exact eq_zero_of_norm_pow_le hqn
    (norm_pow_le h.1.1 hc (Submodule.mem_inf.1 heG).1 (Submodule.mem_inf.1 heG).2 he1)

/-- For quasinilpotent `T` with a `1`-cover `x ⋖ x'` of eigenvalue `μ`, a cover that is not a
`1`-cover with eigenvalue `μ` is an `∞`-cover. -/
theorem isInfCover_of_qn {T : H →L[ℂ] H} (hqn : spectralRadius ℂ T = 0) {x x' a b : Submodule ℂ H}
    {μ : ℂ} (hxx' : IsOneCover T x x' μ) (hab : IsCoverIn T a b) (hno : ¬ IsOneCover T a b μ) :
    IsInfCover T a b := by
  have : (b ⊓ aᗮ).HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed (isClosed_inf hab.2.1.1 (Submodule.isClosed_orthogonal a))
  rcases gaps_b_dim hab with h1 | hinf
  · exfalso
    obtain ⟨c, hc⟩ := exists_eigen hab h1
    have hc0 : c = 0 := eigen_eq_zero hqn ⟨hab, h1⟩ hc
    have hμ0 : μ = 0 := eigen_eq_zero hqn hxx'.1 hxx'.2
    apply hno
    refine ⟨⟨hab, h1⟩, ?_⟩
    rw [hμ0]
    rw [hc0] at hc
    exact hc
  · exact ⟨hab, hinf⟩

end NecFull

open NecFull in
/-- **Theorem 8.1** (version 2), from its parts (a) and (b), including the quasinilpotent case. -/
theorem thm_nec_of (ha : stmt_thm_nec_a.{u}) (hb : stmt_thm_nec_b.{u}) : stmt_thm_nec.{u} := by
  intro H _ _ _ T hfin x x' μ hxx'
  refine ⟨fun y hy hxy hx'y => ha H T hfin x x' μ hxx' y hy hxy hx'y,
    fun z hz hzx' hzx => hb H T hfin x x' μ hxx' z hz hzx' hzx, fun hqn => ⟨?_, ?_⟩⟩
  · intro y hy hxy hx'y a haI b hbI hab
    exact isInfCover_of_qn hqn hxx' hab ((ha H T hfin x x' μ hxx' y hy hxy hx'y).1 a haI b hbI)
  · intro z hz hzx' hzx a haI b hbI hab
    exact isInfCover_of_qn hqn hxx' hab ((hb H T hfin x x' μ hxx' z hz hzx' hzx).1 a haI b hbI)

end ISP
