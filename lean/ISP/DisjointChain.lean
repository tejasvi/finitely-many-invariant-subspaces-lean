import ISP.DisjointChainReal

/-!
# Proposition 5.6: adjoining a disjoint chain

Let `A` be transitive on a separable infinite-dimensional Hilbert space `H`, with `‖A‖ ≤ 1`,
persistent powers along `m_ℓ → ∞` and bounded ratios `‖A^{m_ℓ−s}‖ / ‖A^{m_ℓ}‖`; let `T₁` on `K₁`
satisfy `‖T₁^k‖ ≤ C k^N c_*^k ∑_{s ≤ N} ‖A^{k−s}‖` for `k ≥ N`, and let `c > c_* ≥ 0`, `n ≥ 1`. Then
every `M ∈ Lat (T₁ ⊕ 𝒥_n(cA))` equals `(M ∩ K₁) ⊕ (M ∩ K₂)`, and if `T₁` realizes `Q`, then
`T₁ ⊕ 𝒥_n(cA)` realizes `Q ⊔ C_n`.

By Proposition 4.3, `Lat 𝒥_n(cA) = {H^{(k)} : k ≤ n}`. For `M ∈ Lat (T₁ ⊕ 𝒥_n(cA))`, write
`M ∩ K₂ = H^{(j)}` and let `H^{(j')}` be the closure of the projection of `M` to `K₂`. If `j < j'`, the
weak limit argument of `ISP.DisjointChain.top_coord_ker` shows that a WOT cluster point `W` of
`(cA)^{m_ℓ}/‖(cA)^{m_ℓ}‖` vanishes on the coordinate `j' − 1` of the projection of `M`, hence on its
closure `H^{(j')}`, so `W = 0`, contradicting `Re ⟨W ξ, ζ⟩ ≥ 1/2` (Corollary 3.2). Hence `j' ≤ j`,
which gives the splitting; the realization statement then follows from the lattice computation of
`ISP.DisjointChain.realizes_sumFam`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

universe u

namespace DisjointChain

open JordanProof

section Main

variable {H K₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]

/-- Persistent powers of `A` give persistent powers of `cA` for `c > 0`. -/
theorem pers_smul {A : H →L[ℂ] H} {m : ℕ → ℕ} {ξ ζ : H} {c : ℝ} (hc : 0 < c)
    (hpers : ∀ ℓ, 0 < ‖A ^ m ℓ‖ ∧ ‖A ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ) :
    ∀ ℓ, 0 < ‖((c : ℂ) • A) ^ m ℓ‖ ∧
      ‖((c : ℂ) • A) ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (((c : ℂ) • A) ^ m ℓ) ξ⟫_ℂ := by
  intro ℓ
  rw [norm_smul_pow hc.le, re_inner_smul_pow]
  refine ⟨mul_pos (pow_pos hc _) (hpers ℓ).1, ?_⟩
  have h := mul_le_mul_of_nonneg_left (hpers ℓ).2 (pow_nonneg hc.le (m ℓ))
  calc c ^ m ℓ * ‖A ^ m ℓ‖ / 2 = c ^ m ℓ * (‖A ^ m ℓ‖ / 2) := by ring
    _ ≤ c ^ m ℓ * RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ := h

/-- `Lat 𝒥_n(cA) = {H^{(k)} : k ≤ n}` (Proposition 4.3 for `cA`). -/
theorem lat_jordan_smul [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H}
    {m : ℕ → ℕ} {ξ ζ : H} {c : ℝ} {n : ℕ} (hinf : ¬ FiniteDimensional ℂ H)
    (hA : IsTransitive A) (hm : Tendsto m atTop atTop) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) (hc : 0 < c)
    (hpers : ∀ ℓ, 0 < ‖A ^ m ℓ‖ ∧ ‖A ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ) (hn : 1 ≤ n) :
    Lat (jordanOp ((c : ℂ) • A) n) = Set.range (fun k : Fin (n + 1) => jordanSub H n k) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hBtrans : IsTransitive ((c : ℂ) • A) := by
    show Lat ((c : ℂ) • A) = {⊥, ⊤}
    rw [lat_smul_eq hcC]
    exact hA
  have hB := pers_smul hc hpers
  refine prop_jordan H ((c : ℂ) • A) hinf hBtrans
    ⟨m, ξ, ζ, 1 / 2, hm, hξ, hζ, by norm_num, fun k => ?_⟩ n hn
  have h1 := (hB k).2
  have h2 : RCLike.re ⟪ζ, (((c : ℂ) • A) ^ m k) ξ⟫_ℂ ≤ ‖⟪ζ, (((c : ℂ) • A) ^ m k) ξ⟫_ℂ‖ :=
    RCLike.re_le_norm _
  rw [norm_inner_symm] at h2
  linarith

/-- The first half of Proposition 5.6: every `M ∈ Lat (T₁ ⊕ 𝒥_n(cA))` splits. -/
theorem split_of_mem_Lat [CompleteSpace H] [CompleteSpace K₁] {A : H →L[ℂ] H} {m : ℕ → ℕ}
    {ξ ζ : H} {T₁ : K₁ →L[ℂ] K₁} {C cs c : ℝ} {N n : ℕ} (hA1 : ‖A‖ ≤ 1)
    (hm : Tendsto m atTop atTop)
    (hpers : ∀ ℓ, 0 < ‖A ^ m ℓ‖ ∧ ‖A ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ)
    (hratio : ∀ s : ℕ, BddAbove {r : ℝ | ∃ ℓ, s ≤ m ℓ ∧ r = ‖A ^ (m ℓ - s)‖ / ‖A ^ m ℓ‖})
    (hcs : 0 ≤ cs)
    (hgrowth : ∀ k : ℕ, N ≤ k →
      ‖T₁ ^ k‖ ≤ C * (k : ℝ) ^ N * cs ^ k * ∑ s ∈ Finset.range (N + 1), ‖A ^ (k - s)‖)
    (hcsc : cs < c)
    (hJ : Lat (jordanOp ((c : ℂ) • A) n) = Set.range (fun k : Fin (n + 1) => jordanSub H n k))
    {M : Submodule ℂ (WithLp 2 (K₁ × PiLp 2 (fun _ : Fin n => H)))}
    (hM : M ∈ Lat (blockOp T₁ 0 (jordanOp ((c : ℂ) • A) n))) :
    M = prodSub (interFst M) (interSnd M) := by
  have hc : 0 < c := lt_of_le_of_lt hcs hcsc
  -- `M ∩ K₂ = H^{(j)}`
  have hM2lat : interSnd M ∈ Lat (jordanOp ((c : ℂ) • A) n) := by
    rw [interSnd_eq_comap]
    exact DisjointProof.comap_incl₂_mem_Lat_zero T₁ _ hM
  rw [hJ] at hM2lat
  obtain ⟨j, hj⟩ := hM2lat
  have hj2 : interSnd M = jordanSub H n j := hj.symm
  -- the closure of the projection of `M` to `K₂` is `H^{(j')}`
  have hDlat := GraphCrit.closure_map_snd_mem_Lat T₁ 0 (jordanOp ((c : ℂ) • A) n) hM
  rw [hJ] at hDlat
  obtain ⟨j', hj'⟩ := hDlat
  have hD : jordanSub H n j' =
      (M.map (WithLp.sndₗ 2 ℂ K₁ (PiLp 2 (fun _ : Fin n => H)))).topologicalClosure := hj'
  have hsndD : ∀ z ∈ M, z.snd ∈ jordanSub H n j' := by
    intro z hz
    rw [hD]
    exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hz)
  -- it suffices to show `j' ≤ j`
  apply split_of_snd
  suffices hjj : j'.val ≤ j.val by
    intro z hz
    rw [hj2]
    have h1 := (mem_jordanSub_pad _).mp (hsndD z hz)
    exact (mem_jordanSub_pad _).mpr fun t ht => h1 t (le_trans hjj ht)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, hp⟩ : ∃ p, j'.val = j.val + p + 1 := ⟨j'.val - j.val - 1, by omega⟩
  have hjp : j.val + p < n := by
    have := j'.isLt
    omega
  have hvan : ∀ z ∈ M, ∀ t, j.val + p < t → pad z.snd t = 0 := by
    intro z hz t ht
    exact (mem_jordanSub_pad _).mp (hsndD z hz) t (by omega)
  -- a WOT cluster point of the normalized powers of `cA` (Corollary 3.2)
  obtain ⟨⟨W, hW⟩, hWprop⟩ := cor_W_gen H ((c : ℂ) • A) m ξ ζ (pers_smul hc hpers)
  have hW1 := (hWprop W hW).1
  obtain ⟨U, hUle, hU⟩ := mapClusterPt_iff_ultrafilter.1 hW
  have hker : ∀ z ∈ M, W (pad z.snd (j.val + p)) = 0 := fun z hz =>
    top_coord_ker hA1 hm hc hcs hcsc (fun ℓ => (hpers ℓ).1) hratio hgrowth hM hjp hj2 hvan
      hUle hU hz
  -- hence `W = 0`
  have hW0 : ∀ x : H, W x = 0 := by
    intro x
    obtain ⟨φ, hφ⟩ : ∃ φ : PiLp 2 (fun _ : Fin n => H) →L[ℂ] H,
        ∀ y : PiLp 2 (fun _ : Fin n => H), φ y = W (pad y (j.val + p)) :=
      ⟨W ∘L (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) ⟨j.val + p, hjp⟩ ∘L
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).toContinuousLinearMap),
        fun y => by
          rw [pad_of_lt _ hjp]
          rfl⟩
    have hle : M.map (WithLp.sndₗ 2 ℂ K₁ (PiLp 2 (fun _ : Fin n => H))) ≤ φ.ker := by
      rintro y ⟨z, hz, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hφ]
      exact hker z hz
    have hcl := Submodule.topologicalClosure_minimal _ hle φ.isClosed_ker
    have hx : singleAt (⟨j.val + p, hjp⟩ : Fin n) x ∈ jordanSub H n j' :=
      singleAt_mem_jordanSub (⟨j.val + p, hjp⟩ : Fin n) (show j.val + p < j'.val by omega) x
    rw [hD] at hx
    have h1 := hcl hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hφ, pad_singleAt, ite_eq_left rfl] at h1
    exact h1
  rw [hW0 ξ, inner_zero_right, map_zero] at hW1
  norm_num at hW1

end Main

end DisjointChain

open DisjointChain JordanProof in
/-- **Proposition 5.6**, general form: every `M ∈ Lat (T₁ ⊕ 𝒥_n(cA))` equals `(M ∩ K₁) ⊕ (M ∩ K₂)`,
and if `T₁` realizes `Q`, then `T₁ ⊕ 𝒥_n(cA)` realizes `Q ⊔ C_n`. -/
theorem prop_disjoint_gen : stmt_prop_disjoint_gen.{u} := by
  intro H K₁ _ _ _ _ _ _ _ A m ξ ζ T₁ C cs c N n hinf hA hA1 hm hξ hζ hpers hratio hcs hgrowth
    hcsc hn
  have hc : 0 < c := lt_of_le_of_lt hcs hcsc
  have hJ := lat_jordan_smul hinf hA hm hξ hζ hc hpers hn
  have hsplit : ∀ M ∈ Lat (blockOp T₁ 0 (jordanOp ((c : ℂ) • A) n)),
      M = prodSub (interFst M) (interSnd M) := fun M hM =>
    split_of_mem_Lat hA1 hm hpers hratio hcs hgrowth hcsc hJ hM
  exact ⟨hsplit, fun Q _ _ Kq hR =>
    realizes_sumFam (exists_ne_zero_of_not_finiteDimensional hinf) hJ hsplit hR⟩

end ISP
