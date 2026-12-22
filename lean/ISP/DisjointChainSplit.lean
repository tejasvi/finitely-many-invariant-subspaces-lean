import ISP.DisjointChainAux

/-!
# Adjoining a disjoint chain: the splitting `M = (M ∩ K₁) ⊕ (M ∩ K₂)`

Let `T = T₁ ⊕ 𝒥_n(cA)` on `K₁ ⊕ H^n` (hypotheses of Proposition 5.6) and `M ∈ Lat T`. By
Proposition 4.3 for `B = cA`, both `M₂ = M ∩ K₂` and the closure `D` of the projection of `M` to `K₂`
are of the form `H^{(k)}`: `M₂ = H^{(j)}` and `D = H^{(j')}` with `j ≤ j'`. If `j' ≤ j`, every `z ∈ M`
has `z₂ ∈ M₂`, hence `z₁ ∈ M ∩ K₁`, and `M = (M ∩ K₁) ⊕ (M ∩ K₂)`.

Suppose `j < j'` and put `p = j' − j − 1`. Let `W` be a WOT cluster point of `B^{m_ℓ}/‖B^{m_ℓ}‖`
(Corollary 3.2), along an ultrafilter `U`. For `z ∈ M`, the vectors
`g_ℓ = (T^{m_ℓ+p} z − (0, lowPart_j 𝒥^{m_ℓ+p} z₂)) / (C(m_ℓ+p, p) ‖B^{m_ℓ}‖)` lie in `M`, since
`lowPart_j` takes values in `H^{(j)} = M₂`. Their first coordinates tend to `0` in norm (growth bound),
and their second coordinates are asymptotic to the vector with the single coordinate
`B^{m_ℓ} z_{j+p} / ‖B^{m_ℓ}‖` at `j`, because `z₂ ∈ H^{(j')}`. Hence `g_ℓ` tends weakly along `U`
to `(0, W z_{j+p} e_j)`, which lies in `M` (closed subspaces are weakly closed), so
`W z_{j+p} e_j ∈ H^{(j)}` and `W z_{j+p} = 0`. Thus `z ↦ W z_{j+p}` vanishes on the projection of
`M`, hence on its closure `H^{(j')}`, which contains `x e_{j+p}` for every `x`: `W = 0`, contradicting
`Re ⟨W ξ, ζ⟩ ≥ 1/2`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace DisjointChain

open JordanProof

section Inter

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem interFst_eq_comap (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) :
    interFst M = M.comap (GraphCrit.incl₁ : H₁ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap := by
  ext x
  exact Iff.rfl

theorem interSnd_eq_comap (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) :
    interSnd M = M.comap (GraphCrit.incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap := by
  ext y
  exact Iff.rfl

/-- If every `z ∈ M` has `z₂ ∈ M ∩ H₂`, then `M = (M ∩ H₁) ⊕ (M ∩ H₂)`. -/
theorem split_of_snd {M : Submodule ℂ (WithLp 2 (H₁ × H₂))}
    (h : ∀ z ∈ M, z.snd ∈ interSnd M) : M = prodSub (interFst M) (interSnd M) := by
  ext z
  constructor
  · intro hz
    have h2 := h z hz
    rw [interSnd_eq_comap] at h2
    have h2' : (GraphCrit.incl₂ z.snd : WithLp 2 (H₁ × H₂)) ∈ M := h2
    have e : (GraphCrit.incl₁ z.fst : WithLp 2 (H₁ × H₂)) = z - GraphCrit.incl₂ z.snd := by
      apply GraphCrit.ext_fst_snd
      · show z.fst = z.fst - 0
        rw [sub_zero]
      · show (0 : H₂) = z.snd - z.snd
        rw [sub_self]
    have h1 : (GraphCrit.incl₁ z.fst : WithLp 2 (H₁ × H₂)) ∈ M := by
      rw [e]
      exact M.sub_mem hz h2'
    refine DisjointProof.mem_prodSub.mpr ⟨?_, ?_⟩
    · rw [interFst_eq_comap]
      exact h1
    · rw [interSnd_eq_comap]
      exact h2
  · intro hz
    have hz' := DisjointProof.mem_prodSub.mp hz
    rw [interFst_eq_comap, interSnd_eq_comap] at hz'
    have h1 : (GraphCrit.incl₁ z.fst : WithLp 2 (H₁ × H₂)) ∈ M := hz'.1
    have h2 : (GraphCrit.incl₂ z.snd : WithLp 2 (H₁ × H₂)) ∈ M := hz'.2
    have e : z = GraphCrit.incl₁ z.fst + GraphCrit.incl₂ z.snd := by
      apply GraphCrit.ext_fst_snd
      · show z.fst = z.fst + 0
        rw [add_zero]
      · show z.snd = 0 + z.snd
        rw [zero_add]
    rw [e]
    exact M.add_mem h1 h2

end Inter

section Weak

variable {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- If `g_ℓ ∈ M`, `(g_ℓ)₁ → 0`, `(g_ℓ)₂ − s_ℓ → 0` and `s_ℓ → y` weakly along `U ≤ atTop`, then
`(0, y) ∈ M`. -/
theorem incl₂_mem_of_weak {M : Submodule ℂ (WithLp 2 (K₁ × K₂))}
    (hMc : IsClosed (M : Set (WithLp 2 (K₁ × K₂)))) {g : ℕ → WithLp 2 (K₁ × K₂)}
    (hg : ∀ ℓ, g ℓ ∈ M) {U : Filter ℕ} [U.NeBot] (hUle : U ≤ atTop)
    (hfst : Tendsto (fun ℓ => (g ℓ).fst) atTop (𝓝 0)) {s : ℕ → K₂}
    (hsnd : Tendsto (fun ℓ => (g ℓ).snd - s ℓ) atTop (𝓝 0)) {y : K₂}
    (hs : ∀ w : K₂, Tendsto (fun ℓ => ⟪w, s ℓ⟫_ℂ) U (𝓝 ⟪w, y⟫_ℂ)) :
    (GraphCrit.incl₂ y : WithLp 2 (K₁ × K₂)) ∈ M := by
  refine DisjointProof.mem_of_inner_tendsto (U := U) hMc hg fun w => ?_
  have h1 : Tendsto (fun ℓ => ⟪w.fst, (g ℓ).fst⟫_ℂ) U (𝓝 0) := by
    have h := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w.fst))
      (hfst.mono_left hUle)
    rw [inner_zero_right] at h
    exact h
  have h2 : Tendsto (fun ℓ => ⟪w.snd, (g ℓ).snd - s ℓ⟫_ℂ) U (𝓝 0) := by
    have h := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w.snd))
      (hsnd.mono_left hUle)
    rw [inner_zero_right] at h
    exact h
  have e1 : ∀ ℓ, ⟪w.fst, (g ℓ).fst⟫_ℂ + (⟪w.snd, (g ℓ).snd - s ℓ⟫_ℂ + ⟪w.snd, s ℓ⟫_ℂ) =
      ⟪w, g ℓ⟫_ℂ := by
    intro ℓ
    show _ = ⟪w.fst, (g ℓ).fst⟫_ℂ + ⟪w.snd, (g ℓ).snd⟫_ℂ
    rw [← inner_add_right, sub_add_cancel]
  have e2 : ⟪w, (GraphCrit.incl₂ y : WithLp 2 (K₁ × K₂))⟫_ℂ = 0 + (0 + ⟪w.snd, y⟫_ℂ) := by
    rw [zero_add, zero_add]
    show ⟪w.fst, (0 : K₁)⟫_ℂ + ⟪w.snd, y⟫_ℂ = _
    rw [inner_zero_right, zero_add]
  rw [e2]
  exact (h1.add (h2.add (hs w.snd))).congr e1

end Weak

section Key

variable {H K₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]

/-- The normalized orbit `a (T^k z − (0, lowPart_j 𝒥^k z₂))` with its part in `H^{(j)}` removed. -/
noncomputable def orbitLow (T₁ : K₁ →L[ℂ] K₁) (B : H →L[ℂ] H) (n j : ℕ)
    (z : WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H))) (k : ℕ) (a : ℂ) :
    WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H)) :=
  a • ((blockOp T₁ 0 (jordanOp B n) ^ k) z -
    GraphCrit.incl₂ (lowPart j ((jordanOp B n ^ k) z.snd)))

theorem orbitLow_mem {T₁ : K₁ →L[ℂ] K₁} {B : H →L[ℂ] H} {n : ℕ}
    {M : Submodule ℂ (WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H)))}
    (hM : M ∈ Lat (blockOp T₁ 0 (jordanOp B n))) {j : ℕ} (hM2 : interSnd M = jordanSub H n j)
    {z : WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H))} (hz : z ∈ M) (k : ℕ) (a : ℂ) :
    orbitLow T₁ B n j z k a ∈ M := by
  have h1 : lowPart j ((jordanOp B n ^ k) z.snd) ∈ interSnd M := by
    rw [hM2]
    exact lowPart_mem j _
  rw [interSnd_eq_comap] at h1
  have h1' : (GraphCrit.incl₂ (lowPart j ((jordanOp B n ^ k) z.snd)) :
      WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H))) ∈ M := h1
  rw [orbitLow]
  exact M.smul_mem a (M.sub_mem (DisjointProof.pow_apply_mem_Lat hM hz k) h1')

theorem orbitLow_fst (T₁ : K₁ →L[ℂ] K₁) (B : H →L[ℂ] H) (n j : ℕ)
    (z : WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H))) (k : ℕ) (a : ℂ) :
    (orbitLow T₁ B n j z k a).fst = a • (T₁ ^ k) z.fst := by
  rw [orbitLow, WithLp.smul_fst, WithLp.sub_fst, DisjointProof.blockOp_zero_pow_apply]
  show a • ((T₁ ^ k) z.fst - 0) = a • (T₁ ^ k) z.fst
  rw [sub_zero]

theorem orbitLow_snd (T₁ : K₁ →L[ℂ] K₁) (B : H →L[ℂ] H) (n j : ℕ)
    (z : WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H))) (k : ℕ) (a : ℂ) :
    (orbitLow T₁ B n j z k a).snd =
      a • ((jordanOp B n ^ k) z.snd - lowPart j ((jordanOp B n ^ k) z.snd)) := by
  rw [orbitLow, WithLp.smul_snd, WithLp.sub_snd, DisjointProof.blockOp_zero_pow_apply]
  rfl

variable [CompleteSpace H]

/-- WOT convergence `B^{m_ℓ}/‖B^{m_ℓ}‖ → W`, read in the coordinate `i` of `H^n`. -/
theorem wot_singleAt {B W : H →L[ℂ] H} {m : ℕ → ℕ} {U : Filter ℕ}
    (hU : Tendsto (fun ℓ => (ContinuousLinearMapWOT.ofCLM (‖B ^ m ℓ‖⁻¹ • B ^ m ℓ) :
      H →WOT[ℂ] H)) U (𝓝 (ContinuousLinearMapWOT.ofCLM W)))
    {n : ℕ} (i : Fin n) (x : H) (w : PiLp 2 (fun _ : Fin n => H)) :
    Tendsto (fun ℓ => ⟪w, singleAt i ((((‖B ^ m ℓ‖)⁻¹ : ℝ) : ℂ) • (B ^ m ℓ) x)⟫_ℂ) U
      (𝓝 ⟪w, singleAt i (W x)⟫_ℂ) := by
  have h4 : Tendsto (fun ℓ => ⟪w i, (‖B ^ m ℓ‖⁻¹ • B ^ m ℓ) x⟫_ℂ) U (𝓝 ⟪w i, W x⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hU x (w i)
  rw [inner_singleAt]
  refine h4.congr fun ℓ => ?_
  refine Eq.trans ?_ (inner_singleAt w i _).symm
  rfl

variable [CompleteSpace K₁]

/-- The weak limit argument: if `M ∩ K₂ = H^{(j)}` and the second coordinates of the vectors of `M`
vanish beyond `j + p`, then `W` kills their coordinate `j + p`. -/
theorem top_coord_ker {A : H →L[ℂ] H} (hA1 : ‖A‖ ≤ 1) {T₁ : K₁ →L[ℂ] K₁} {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {C cs c : ℝ} {N : ℕ} (hc : 0 < c) (hcs : 0 ≤ cs)
    (hcsc : cs < c) (hposA : ∀ ℓ, 0 < ‖A ^ m ℓ‖)
    (hratio : ∀ s : ℕ, BddAbove {r : ℝ | ∃ ℓ, s ≤ m ℓ ∧ r = ‖A ^ (m ℓ - s)‖ / ‖A ^ m ℓ‖})
    (hgrowth : ∀ k : ℕ, N ≤ k →
      ‖T₁ ^ k‖ ≤ C * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖)
    {n : ℕ} {M : Submodule ℂ (WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H)))}
    (hM : M ∈ Lat (blockOp T₁ 0 (jordanOp ((c : ℂ) • A) n))) {j p : ℕ} (hjp : j + p < n)
    (hM2 : interSnd M = jordanSub H n j)
    (hvan : ∀ z ∈ M, ∀ t, j + p < t → pad z.snd t = 0)
    {W : H →L[ℂ] H} {U : Filter ℕ} [U.NeBot] (hUle : U ≤ atTop)
    (hU : Tendsto (fun ℓ => (ContinuousLinearMapWOT.ofCLM
        (‖((c : ℂ) • A) ^ m ℓ‖⁻¹ • ((c : ℂ) • A) ^ m ℓ) : H →WOT[ℂ] H)) U
      (𝓝 (ContinuousLinearMapWOT.ofCLM W)))
    {z : WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H))} (hz : z ∈ M) :
    W (pad z.snd (j + p)) = 0 := by
  have hj : j < n := by omega
  have hposB : ∀ ℓ, 0 < ‖((c : ℂ) • A) ^ m ℓ‖ := fun ℓ => by
    rw [norm_smul_pow hc.le]
    exact mul_pos (pow_pos hc _) (hposA ℓ)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ,
      ∀ ℓ, a ℓ = (((m ℓ + p).choose p : ℝ) * ‖((c : ℂ) • A) ^ m ℓ‖)⁻¹ :=
    ⟨fun ℓ => (((m ℓ + p).choose p : ℝ) * ‖((c : ℂ) • A) ^ m ℓ‖)⁻¹, fun ℓ => rfl⟩
  have ha0 : ∀ ℓ, 0 ≤ a ℓ := fun ℓ => by
    rw [ha]
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  -- the first coordinates tend to `0`
  have hfst : Tendsto (fun ℓ =>
      (orbitLow T₁ ((c : ℂ) • A) n j z (m ℓ + p) (a ℓ : ℂ)).fst) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (fst_tendsto hA1 T₁ hm p hc hcs hcsc hposA hratio hgrowth z.fst).congr fun ℓ => ?_
    rw [orbitLow_fst, norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha0 ℓ), ha,
      norm_smul_pow hc.le]
  -- the second coordinates are asymptotic to a vector of `H e_j`
  have hsnd : Tendsto (fun ℓ =>
      (orbitLow T₁ ((c : ℂ) • A) n j z (m ℓ + p) (a ℓ : ℂ)).snd - singleAt (⟨j, hj⟩ : Fin n)
        ((((‖((c : ℂ) • A) ^ m ℓ‖)⁻¹ : ℝ) : ℂ) • (((c : ℂ) • A) ^ m ℓ) (pad z.snd (j + p))))
      atTop (𝓝 0) := by
    refine (high_sub_single_tendsto ((c : ℂ) • A) n z.snd j p hj m hm hposB
      (hvan z hz)).congr fun ℓ => ?_
    rw [orbitLow_snd, ha]
  -- the weak limit lies in `M ∩ K₂ = H^{(j)}`
  have hmem := incl₂_mem_of_weak
    (g := fun ℓ => orbitLow T₁ ((c : ℂ) • A) n j z (m ℓ + p) (a ℓ : ℂ)) hM.1
    (fun ℓ => orbitLow_mem hM hM2 hz (m ℓ + p) (a ℓ : ℂ)) hUle hfst hsnd
    (wot_singleAt hU (⟨j, hj⟩ : Fin n) (pad z.snd (j + p)))
  have h5 : singleAt (⟨j, hj⟩ : Fin n) (W (pad z.snd (j + p))) ∈ jordanSub H n j := by
    rw [← hM2, interSnd_eq_comap]
    exact hmem
  rw [mem_jordanSub] at h5
  have h6 := h5 ⟨j, hj⟩ le_rfl
  rwa [singleAt_apply, ite_eq_left rfl] at h6

end Key

end DisjointChain

end ISP
