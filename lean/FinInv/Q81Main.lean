import FinInv.Q81Gap
import FinInv.Q81Small
import FinInv.Base0Main

/-!
# Chains with prescribed spectra of the gaps

The proofs of the statements of `FinInv/SpecQ81.lean` (`small_of_peak` and `peak_of_disc` are in
`FinInv/Q81Small.lean`), a partial answer to Question 8.1 of T. S. Tomar, "Operators with finitely many invariant
subspaces" (Zenodo 10.5281/zenodo.25516295). The result is not in version 1 of that paper. The construction is that of
Theorem 4.1 (`FinInv/Base0Main.lean`), which follows Section 4 of the paper; see the credits there.

* `chain_normalized`: the main statement for a common point `0` and `K_i ⊂ {|z| ≤ 1/8}`. A tower
  (`FinInv/Q81Tower.lean`) whose steps treat each relation `i ≤ i + 1` infinitely often and come close to every point
  of every `K_i` infinitely often; its limit has the lattice `{HL c : 0 ≤ c ≤ n}` (`lat_chain`), and the spectra of the
  gaps are the `K_i` (`gap_eq`, `FinInv/Q81Gap.lean`).
* `chain_spectra : stmt_chain_spectra`. The `K_i` are replaced by `α (K_i - a)` with a small `α > 0`; `smallPoly_image`
  and `mem_gapSpec_affine` describe the effect of this on the hypothesis and on the conclusion.
* `chain_spectra_peak : stmt_chain_spectra_peak`, with `small_of_peak`.
* `real_spectra : stmt_real_spectra`. A bounded set of real numbers has a peak polynomial at every point
  (`peak_of_real`). The necessity of `K_1 ∩ K_2 ≠ ∅` is `FinInv.gapspec_three`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Q81

open Polynomial FinInv.Base0 FinInv.GapSpec ISP ISP.Base41

/-- A sequence of relations that treats each relation `i ≤ i + 1` at infinitely many odd places. -/
theorem exists_rel_chain (n : ℕ) [NeZero n] : ∃ f g : ℕ → Fin n, (∀ m, f m ≤ g m) ∧
    ∀ i b : Fin n, (b : ℕ) = i + 1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ f m = i ∧ g m = b := by
  refine ⟨fun m => if h : (Nat.unpair (m / 2)).1 + 1 < n then ⟨(Nat.unpair (m / 2)).1, Nat.lt_of_succ_lt h⟩ else 0,
    fun m => if h : (Nat.unpair (m / 2)).1 + 1 < n then ⟨(Nat.unpair (m / 2)).1 + 1, h⟩ else 0, fun m => ?_,
    fun i b hb N => ⟨2 * Nat.pair i N + 1, ?_, ?_, ?_⟩⟩
  · dsimp only
    split_ifs with h
    · exact Fin.mk_le_mk.2 (Nat.le_succ _)
    · exact le_rfl
  · have := Nat.right_le_pair i N
    omega
  · rw [Nat.not_even_iff_odd]
    exact ⟨_, rfl⟩
  · have h1 : (2 * Nat.pair i N + 1) / 2 = Nat.pair i N := by omega
    have h2 : (Nat.unpair ((2 * Nat.pair i N + 1) / 2)).1 = i := by rw [h1, Nat.unpair_pair]
    have h3 : (Nat.unpair ((2 * Nat.pair i N + 1) / 2)).1 + 1 < n := by
      rw [h2, ← hb]
      exact b.2
    constructor
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true h3)]
      exact Fin.ext h2
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true h3)]
      refine Fin.ext ?_
      change (Nat.unpair ((2 * Nat.pair i N + 1) / 2)).1 + 1 = b
      rw [h2, hb]

/-- The main statement for sets in normal position. -/
theorem chain_normalized {n : ℕ} [NeZero n] {K : Fin n → Set ℂ} (hKc : ∀ i, IsCompact (K i))
    (hK : ∀ i, IsConnected (K i)) (h0 : ∀ i, (0 : ℂ) ∈ K i) (h8 : ∀ i, ∀ z ∈ K i, ‖z‖ ≤ 1 / 8)
    (hJ : SmallPoly (⋃ i, K i) 0) :
    ∃ (T : ell2 →L[ℂ] ell2) (H : Fin (n + 1) → Submodule ℂ ell2), ChainWithSpectra T H K := by
  have : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨f, g, hfg, hrel⟩ := exists_rel_chain n
  choose ζ hζ1 hζ2 using fun i => exists_points (hK i).nonempty
  let T' : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0) := 0
  obtain ⟨𝒯, h1, h2⟩ := exists_ctower hK h0 h8 hJ T' f g (ζ := fun m i => ζ i m) fun m i => hζ1 i m
  obtain ⟨e⟩ := exists_emb 𝒯.toTower
  have hle : ∀ m, (𝒯.rel m).1 ≤ (𝒯.rel m).2.1 := fun m => by
    rw [h1]
    exact hfg m
  have hinf : ∀ i b : Fin n, (b : ℕ) = i + 1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ 𝒯.rel m = (i, b, b) := fun i b hb N => by
    obtain ⟨m, hm, hodd, e1, e2⟩ := hrel i b hb N
    refine ⟨m, hm, hodd, ?_⟩
    rw [h1]
    dsimp only
    rw [e1, e2]
  refine ⟨e.T, HL e, HL_zero e, HL_last e, strictMono_HL e hle, lat_chain e hinf, fun i =>
    ⟨not_finiteDimensional_HL e hle i, ?_⟩⟩
  refine gap_eq e (cl_lt hle _) (cl_lt hle _) (i := i) (fun j hj hne => ?_) (fun j hj => lt_trans hj (by simp))
    (by simp) (by simp) (hKc i).isClosed (h0 i) fun z hz ε hε N => ?_
  · have h3 : (j : ℕ) < i + 1 := hj
    exact lt_of_le_of_ne (Nat.lt_succ_iff.1 h3) fun h => hne (Fin.ext h)
  · rw [h2]
    exact hζ2 i z hz ε hε N

/-! ### Normal position -/

theorem mem_gapSpec_affine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {c : ℂ}
    (hc : c ≠ 0) (a z : ℂ) (N N' : Submodule ℂ H) :
    z ∈ gapSpec (c⁻¹ • T + a • (1 : H →L[ℂ] H)) N N' ↔ c * (z - a) ∈ gapSpec T N N' := by
  unfold gapSpec
  split_ifs with h
  · rw [← mem_spectrum_affine _ hc]
    have e1 : compression (c⁻¹ • T + a • (1 : H →L[ℂ] H)) (N' ⊓ Nᗮ) =
        c⁻¹ • compression T (N' ⊓ Nᗮ) + a • (1 : ↥(N' ⊓ Nᗮ) →L[ℂ] ↥(N' ⊓ Nᗮ)) := ContinuousLinearMap.ext fun y => by
      change (N' ⊓ Nᗮ).orthogonalProjectionOnto (c⁻¹ • T (y : H) + a • (y : H)) =
        c⁻¹ • (N' ⊓ Nᗮ).orthogonalProjectionOnto (T (y : H)) + a • y
      rw [map_add, map_smul, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [e1]
  · exact Iff.rfl

theorem smallPoly_image {Sig : Set ℂ} {a α : ℂ} (hα : α ≠ 0) (h : SmallPoly Sig a) :
    SmallPoly ((fun z => α * (z - a)) '' Sig) 0 := by
  intro m ε hε p hp
  obtain ⟨q, ⟨s, hs⟩, hq⟩ := h m ε hε (p.comp (C α * (X - C a))) (by simp [eval_comp, hp])
  have e0 : (C α * (X - C a)).comp (C α⁻¹ * X + C a) = X := by
    rw [mul_comp, sub_comp, X_comp, C_comp, C_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1,
      one_mul]
  refine ⟨q.comp (C α⁻¹ * X + C a), ⟨C (α⁻¹ ^ m) * s.comp (C α⁻¹ * X + C a), ?_⟩, ?_⟩
  · have h1 := congrArg (fun r : ℂ[X] => r.comp (C α⁻¹ * X + C a)) hs
    rw [sub_comp, comp_assoc, e0, comp_X, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, mul_pow,
      ← C_pow] at h1
    rw [h1, C_0, sub_zero]
    ring
  · rintro _ ⟨z, hz, rfl⟩
    have e1 : (C α⁻¹ * X + C a).eval (α * (z - a)) = z := by
      rw [eval_add, eval_mul, eval_C, eval_C, eval_X, ← mul_assoc, inv_mul_cancel₀ hα, one_mul, sub_add_cancel]
    rw [eval_comp, e1]
    exact hq z hz

/-- **Chains with prescribed spectra of the gaps.** -/
theorem chain_spectra : stmt_chain_spectra := by
  intro n K a hn hKc hK ha hJ
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, hR⟩ := (isCompact_iUnion hKc).isBounded.subset_closedBall a
  have hR' : ∀ i, ∀ z ∈ K i, ‖z - a‖ ≤ R := fun i z hz => by
    rw [← dist_eq_norm]
    exact hR (Set.mem_iUnion.2 ⟨i, hz⟩)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR' 0 a (ha 0))
  set α : ℝ := 1 / (8 * (R + 1)) with hα
  have hα0 : 0 < α := by positivity
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  let φ : ℂ → ℂ := fun z => (α : ℂ) * (z - a)
  have hφ : Continuous φ := continuous_const.mul (continuous_id.sub continuous_const)
  obtain ⟨T, H, h1, h2, h3, h4, h5⟩ := chain_normalized (K := fun i => φ '' K i) (fun i => (hKc i).image hφ)
    (fun i => (hK i).image φ hφ.continuousOn) (fun i => ⟨a, ha i, by simp [φ]⟩)
    (by
      rintro i _ ⟨z, hz, rfl⟩
      change ‖(α : ℂ) * (z - a)‖ ≤ 1 / 8
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
      calc α * ‖z - a‖ ≤ α * (R + 1) := mul_le_mul_of_nonneg_left ((hR' i z hz).trans (by linarith)) hα0.le
        _ = 1 / 8 := by rw [hα]; field_simp)
    (by
      rw [← Set.image_iUnion]
      exact smallPoly_image hαc hJ)
  refine ⟨(α : ℂ)⁻¹ • T + a • 1, H, h1, h2, h3, (Lat_smul_add T (inv_ne_zero hαc) a).trans h4, fun i =>
    ⟨(h5 i).1, ?_⟩⟩
  ext z
  rw [mem_gapSpec_affine T hαc, (h5 i).2]
  refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
  rintro ⟨w, hw, hwz⟩
  have h6 : w - a = z - a := mul_left_cancel₀ hαc hwz
  rwa [← sub_left_inj.1 h6]

/-- **Chains with prescribed spectra of the gaps**, if a polynomial peaks at a common point. -/
theorem chain_spectra_peak : stmt_chain_spectra_peak := fun n K a hn hKc hK ha hP =>
  chain_spectra n K a hn hKc hK ha (small_of_peak _ a (isCompact_iUnion hKc) hP)

/-- **Real spectra**, chains with three elements. -/
theorem real_spectra : stmt_real_spectra := by
  intro K₁ K₂ hc₁ hK₁ hc₂ hK₂
  constructor
  · rintro ⟨T, N, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨z, hz₁, hz₂⟩ := gapspec_three ell2 T N h1 h2 h3 h4 h5
    rw [h6] at hz₁
    rw [h7] at hz₂
    obtain ⟨x, hx, rfl⟩ := hz₁
    obtain ⟨y, hy, hxy⟩ := hz₂
    rw [Complex.ofReal_injective hxy] at hy
    exact ⟨x, hx, hy⟩
  · rintro ⟨a, ha₁, ha₂⟩
    let K : Fin 2 → Set ℝ := ![K₁, K₂]
    have hc : ∀ i, IsCompact (K i) := Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩
    have hK : ∀ i, IsConnected (K i) := Fin.forall_fin_two.2 ⟨hK₁, hK₂⟩
    have ha : ∀ i, a ∈ K i := Fin.forall_fin_two.2 ⟨ha₁, ha₂⟩
    have hP : PeakPoly (⋃ i, Complex.ofReal '' K i) a := by
      rw [← Set.image_iUnion]
      exact peak_of_real (isCompact_iUnion hc).isBounded a
    obtain ⟨T, H, h1, h2, h3, h4, h5⟩ := chain_spectra_peak 2 (fun i => Complex.ofReal '' K i) a one_le_two
      (fun i => (hc i).image Complex.continuous_ofReal)
      (fun i => (hK i).image _ Complex.continuous_ofReal.continuousOn) (fun i => ⟨a, ha i, rfl⟩) hP
    have h2' : H 2 = ⊤ := h2
    obtain ⟨g1, g2⟩ := h5 0
    obtain ⟨g3, g4⟩ := h5 1
    change ¬ FiniteDimensional ℂ ↥(H 1 ⊓ (H 0)ᗮ) at g1
    change gapSpec T (H 0) (H 1) = Complex.ofReal '' K₁ at g2
    change ¬ FiniteDimensional ℂ ↥(H 2 ⊓ (H 1)ᗮ) at g3
    change gapSpec T (H 1) (H 2) = Complex.ofReal '' K₂ at g4
    rw [h1] at g1 g2
    rw [h2'] at g3 g4
    refine ⟨T, H 1, ?_, ?_, ?_, g1, g3, g2, g4⟩
    · rw [← h1]
      exact h3 (by decide)
    · rw [← h2']
      exact h3 (by decide)
    · rw [h4]
      ext N
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h2')
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, h1⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, h2'⟩

end FinInv.Q81
