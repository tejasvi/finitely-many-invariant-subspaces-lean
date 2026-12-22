import ISP.DisjointAux

/-!
# Lemma 6.5 (disjointness of `S₁` and `cA`)

Let `A` be transitive on `H`, let `m_n → ∞` be such that `A^{m_n} / ‖A^{m_n}‖` has a nonzero WOT
cluster point `W` and `C₁ = sup_n ‖A^{m_n - 1}‖ / ‖A^{m_n}‖ < ∞`, let `x₁ ∉ ran A`,
`S₁ = [[A, x₁], [0, 0]]` on `K = H ⊕ ℂ`, and `|c| > 1`. Then `Lat S₁ = {0, H ⊕ 0, K}` and
`Lat (S₁ ⊕ cA) = {L₁ ⊕ L₂ : L₁ ∈ Lat S₁, L₂ ∈ {0, H}}`.

Proof. The first statement is `ISP.DisjointProof.lat_S1`. Each `L₁ ⊕ L₂` is closed and invariant.
Conversely let `N ∈ Lat (S₁ ⊕ cA)`, `N₁ = {p : (p, 0) ∈ N} ∈ Lat S₁` and
`N₂ = {y : (0, y) ∈ N}`, which is `cA`-invariant, hence `A`-invariant, so `N₂ ∈ {0, H}`.
* If `N₂ = H`, then `N = N₁ ⊕ H`.
* Let `N₂ = 0`. For `z = (p, y) ∈ N` the vectors
  `g_n = (c^{m_n} ‖A^{m_n}‖)⁻¹ (S₁ ⊕ cA)^{m_n} z` lie in `N`. Their second coordinate is
  `A^{m_n} y / ‖A^{m_n}‖`, and their first coordinate is `(A^{m_n - 1} q, 0)` divided by
  `c^{m_n} ‖A^{m_n}‖`, where `S₁ p = (q, 0)`; its norm is at most `C₁ ‖q‖ / |c|^{m_n} → 0`.
  Along an ultrafilter on `ℕ` finer than `atTop` on which `A^{m_n} / ‖A^{m_n}‖ → W` (WOT), the
  vectors `g_n` tend weakly to `(0, W y)`. Since `N = N^⊥⊥` is weakly closed, `(0, W y) ∈ N`, so
  `W y = 0`. Thus `W` vanishes on the projection `D` of `N` to `H`, whose closure is
  `cA`-invariant, hence `0` or `H`; as `W ≠ 0`, `D = 0`, and `N = N₁ ⊕ 0`.

This argument does not distinguish the three possible values of `N₁`, and it uses neither the
separability nor the infinite dimension of `H`, nor `x₁ ∉ ran A` (which is used for `Lat S₁`).
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

universe u

namespace DisjointProof

/-- Closed subspaces of a Hilbert space are weakly closed: if `g_n ∈ N` and `⟪w, g_n⟫ → ⟪w, v⟫`
along a nontrivial filter for every `w`, then `v ∈ N` (as `N = N^⊥⊥`). -/
theorem mem_of_inner_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {N : Submodule ℂ E} (hN : IsClosed (N : Set E)) {U : Filter ℕ} [U.NeBot]
    {g : ℕ → E} (hg : ∀ n, g n ∈ N) {v : E}
    (hlim : ∀ w : E, Tendsto (fun n => ⟪w, g n⟫_ℂ) U (𝓝 ⟪w, v⟫_ℂ)) : v ∈ N := by
  have hNN : Nᗮᗮ = N := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, hN.submodule_topologicalClosure_eq]
  rw [← hNN, Submodule.mem_orthogonal]
  intro w hw
  have h0 : (fun n => ⟪w, g n⟫_ℂ) = fun _ => (0 : ℂ) :=
    funext fun n => Submodule.inner_left_of_mem_orthogonal (hg n) hw
  have hconst : Tendsto (fun n => ⟪w, g n⟫_ℂ) U (𝓝 0) := by
    rw [h0]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hlim w) hconst

section Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The normalized orbit `(c^k ‖A^k‖)⁻¹ (S₁ ⊕ cA)^k z`. -/
noncomputable def normOrbit (A : H →L[ℂ] H) (x₁ : H) (c : ℂ) (k : ℕ)
    (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) : WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  ((c ^ k)⁻¹ * ((‖A ^ k‖⁻¹ : ℝ) : ℂ)) • (blockOp (S1op A x₁) 0 (c • A) ^ k) z

theorem normOrbit_mem {A : H →L[ℂ] H} {x₁ : H} {c : ℂ}
    {N : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))}
    (hN : N ∈ Lat (blockOp (S1op A x₁) 0 (c • A))) {z : WithLp 2 (WithLp 2 (H × ℂ) × H)}
    (hz : z ∈ N) (k : ℕ) : normOrbit A x₁ c k z ∈ N :=
  N.smul_mem _ (pow_apply_mem_Lat hN hz k)

/-- The second coordinate of the normalized orbit is `A^k z₂ / ‖A^k‖`. -/
theorem normOrbit_snd {A : H →L[ℂ] H} (x₁ : H) {c : ℂ} (hc : c ≠ 0) (k : ℕ)
    (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (normOrbit A x₁ c k z).snd = (‖A ^ k‖⁻¹ • A ^ k) z.snd := by
  have hck : c ^ k ≠ 0 := pow_ne_zero k hc
  have e : (normOrbit A x₁ c k z).snd =
      ((c ^ k)⁻¹ * ((‖A ^ k‖⁻¹ : ℝ) : ℂ)) • ((c • A) ^ k) z.snd := by
    unfold normOrbit
    rw [WithLp.smul_snd, blockOp_zero_pow_apply, WithLp.toLp_snd]
  rw [e, smul_pow]
  calc ((c ^ k)⁻¹ * ((‖A ^ k‖⁻¹ : ℝ) : ℂ)) • (c ^ k • A ^ k) z.snd
      = ((c ^ k)⁻¹ * ((‖A ^ k‖⁻¹ : ℝ) : ℂ) * c ^ k) • (A ^ k) z.snd := by
        rw [smul_apply, smul_smul]
    _ = ((‖A ^ k‖⁻¹ : ℝ) : ℂ) • (A ^ k) z.snd := by
        rw [mul_comm ((c ^ k)⁻¹), mul_assoc, inv_mul_cancel₀ hck, mul_one]
    _ = (‖A ^ k‖⁻¹ • A ^ k) z.snd := by
        rw [smul_apply]
        exact Complex.coe_smul _ _

/-- The first coordinate of the normalized orbit at `k = j + 1`:
`‖(c^{j+1} ‖A^{j+1}‖)⁻¹ S₁^{j+1} z₁‖ ≤ |c|^{-(j+1)} (‖A^j‖ / ‖A^{j+1}‖) ‖q‖`, `S₁ z₁ = (q, 0)`. -/
theorem normOrbit_fst_le (A : H →L[ℂ] H) (x₁ : H) (c : ℂ) (j : ℕ)
    (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    ‖(normOrbit A x₁ c (j + 1) z).fst‖ ≤
      ‖c‖⁻¹ ^ (j + 1) * (‖A ^ j‖ / ‖A ^ (j + 1)‖) * ‖(S1op A x₁ z.fst).fst‖ := by
  have e : (normOrbit A x₁ c (j + 1) z).fst =
      ((c ^ (j + 1))⁻¹ * ((‖A ^ (j + 1)‖⁻¹ : ℝ) : ℂ)) •
        WithLp.toLp 2 ((A ^ j) (S1op A x₁ z.fst).fst, (0 : ℂ)) := by
    unfold normOrbit
    rw [WithLp.smul_fst, blockOp_zero_pow_apply, WithLp.toLp_fst, S1op_pow_succ_apply]
  have hr : (0 : ℝ) ≤ ‖A ^ (j + 1)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rw [e, norm_smul, norm_toLp_zero, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr, ← inv_pow]
  have h1 : ‖(A ^ j) (S1op A x₁ z.fst).fst‖ ≤ ‖A ^ j‖ * ‖(S1op A x₁ z.fst).fst‖ :=
    (A ^ j).le_opNorm _
  have h2 : 0 ≤ ‖c‖⁻¹ ^ (j + 1) * ‖A ^ (j + 1)‖⁻¹ := by positivity
  calc ‖c‖⁻¹ ^ (j + 1) * ‖A ^ (j + 1)‖⁻¹ * ‖(A ^ j) (S1op A x₁ z.fst).fst‖
      ≤ ‖c‖⁻¹ ^ (j + 1) * ‖A ^ (j + 1)‖⁻¹ * (‖A ^ j‖ * ‖(S1op A x₁ z.fst).fst‖) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = ‖c‖⁻¹ ^ (j + 1) * (‖A ^ j‖ / ‖A ^ (j + 1)‖) * ‖(S1op A x₁ z.fst).fst‖ := by
        rw [div_eq_mul_inv]
        ring

end Orbit

section Key

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The weak limit argument: if `N ∈ Lat (S₁ ⊕ cA)` meets `0 ⊕ H` only in `0`, then `W` kills the
second coordinate of every vector of `N`. -/
theorem W_snd_eq_zero {A : H →L[ℂ] H} {m : ℕ → ℕ} {x₁ : H} {c : ℂ} {W : H →L[ℂ] H}
    (hm : Tendsto m atTop atTop) (hc : 1 < ‖c‖) {C₁ : ℝ}
    (hC₁ : ∀ n, ‖A ^ (m n - 1)‖ / ‖A ^ m n‖ ≤ C₁) {U : Filter ℕ} [U.NeBot] (hUle : U ≤ atTop)
    (hU : Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM (‖A ^ m n‖⁻¹ • A ^ m n) : H →WOT[ℂ] H))
      U (𝓝 (ContinuousLinearMapWOT.ofCLM W)))
    {N : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))}
    (hN : N ∈ Lat (blockOp (S1op A x₁) 0 (c • A)))
    (hN₂ : ∀ y : H, WithLp.toLp 2 ((0 : WithLp 2 (H × ℂ)), y) ∈ N → y = 0)
    {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} (hz : z ∈ N) : W z.snd = 0 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc
    linarith
  have hci0 : 0 ≤ ‖c‖⁻¹ := inv_nonneg.mpr (norm_nonneg c)
  have hci1 : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  -- the second coordinates converge weakly to `W z₂`
  have hWlim : ∀ v : H,
      Tendsto (fun n => ⟪v, (‖A ^ m n‖⁻¹ • A ^ m n) z.snd⟫_ℂ) U (𝓝 ⟪v, W z.snd⟫_ℂ) :=
    fun v => (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hU) z.snd v
  -- the first coordinates converge to `0` in norm
  have hlim0 : Tendsto (fun n => C₁ * ‖(S1op A x₁ z.fst).fst‖ * ‖c‖⁻¹ ^ m n) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hci0 hci1).comp hm).const_mul
      (C₁ * ‖(S1op A x₁ z.fst).fst‖)
    rw [mul_zero] at h
    exact h
  have hfst : Tendsto (fun n => (normOrbit A x₁ c (m n) z).fst) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [hm.eventually_ge_atTop 1] with n hn
    obtain ⟨j, hj⟩ : ∃ j, m n = j + 1 := ⟨m n - 1, by omega⟩
    have hCn := hC₁ n
    rw [hj, Nat.add_sub_cancel] at hCn
    rw [hj]
    calc ‖(normOrbit A x₁ c (j + 1) z).fst‖
        ≤ ‖c‖⁻¹ ^ (j + 1) * (‖A ^ j‖ / ‖A ^ (j + 1)‖) * ‖(S1op A x₁ z.fst).fst‖ :=
          normOrbit_fst_le A x₁ c j z
      _ ≤ ‖c‖⁻¹ ^ (j + 1) * C₁ * ‖(S1op A x₁ z.fst).fst‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCn (by positivity))
            (norm_nonneg _)
      _ = C₁ * ‖(S1op A x₁ z.fst).fst‖ * ‖c‖⁻¹ ^ (j + 1) := by ring
  -- hence the normalized orbit converges weakly to `(0, W z₂)`
  have hlim : ∀ w : WithLp 2 (WithLp 2 (H × ℂ) × H),
      Tendsto (fun n => ⟪w, normOrbit A x₁ c (m n) z⟫_ℂ) U
        (𝓝 ⟪w, (WithLp.toLp 2 ((0 : WithLp 2 (H × ℂ)), W z.snd) :
          WithLp 2 (WithLp 2 (H × ℂ) × H))⟫_ℂ) := by
    intro w
    have h1 : Tendsto (fun n => ⟪w.fst, (normOrbit A x₁ c (m n) z).fst⟫_ℂ) U
        (𝓝 ⟪w.fst, (0 : WithLp 2 (H × ℂ))⟫_ℂ) :=
      tendsto_const_nhds.inner (hfst.mono_left hUle)
    have h2 : Tendsto (fun n => ⟪w.snd, (normOrbit A x₁ c (m n) z).snd⟫_ℂ) U
        (𝓝 ⟪w.snd, W z.snd⟫_ℂ) := by
      have e : (fun n => ⟪w.snd, (normOrbit A x₁ c (m n) z).snd⟫_ℂ) =
          fun n => ⟪w.snd, (‖A ^ m n‖⁻¹ • A ^ m n) z.snd⟫_ℂ :=
        funext fun n => by rw [normOrbit_snd x₁ hc0]
      rw [e]
      exact hWlim w.snd
    have e1 : ∀ n, ⟪w.fst, (normOrbit A x₁ c (m n) z).fst⟫_ℂ +
        ⟪w.snd, (normOrbit A x₁ c (m n) z).snd⟫_ℂ = ⟪w, normOrbit A x₁ c (m n) z⟫_ℂ :=
      fun n => rfl
    have e2 : ⟪w, (WithLp.toLp 2 ((0 : WithLp 2 (H × ℂ)), W z.snd) :
        WithLp 2 (WithLp 2 (H × ℂ) × H))⟫_ℂ =
        ⟪w.fst, (0 : WithLp 2 (H × ℂ))⟫_ℂ + ⟪w.snd, W z.snd⟫_ℂ := rfl
    rw [e2]
    exact Tendsto.congr e1 (h1.add h2)
  exact hN₂ _ (mem_of_inner_tendsto hN.1 (fun n => normOrbit_mem hN hz (m n)) hlim)

end Key

section Density

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `W ≠ 0` kills the second coordinates of the vectors of `N ∈ Lat (S₁ ⊕ cA)`, these second
coordinates vanish: their closure is `cA`-invariant, hence `0` or `H`. -/
theorem snd_eq_zero_of_ker {A : H →L[ℂ] H} (hA : IsTransitive A) {x₁ : H} {c : ℂ} (hc0 : c ≠ 0)
    {W : H →L[ℂ] H} (hW0 : W ≠ 0) {N : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))}
    (hN : N ∈ Lat (blockOp (S1op A x₁) 0 (c • A))) (hWz : ∀ z ∈ N, W z.snd = 0)
    {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} (hz : z ∈ N) : z.snd = 0 := by
  have hD := mem_Lat_of_mem_Lat_smul hc0
    (GraphCrit.closure_map_snd_mem_Lat (S1op A x₁) 0 (c • A) hN)
  rcases GraphCrit.eq_bot_or_eq_top hA hD with h | h
  · have h1 : z.snd ∈ (N.map (WithLp.sndₗ 2 ℂ (WithLp 2 (H × ℂ)) H)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hz)
    rw [h, Submodule.mem_bot] at h1
    exact h1
  · exfalso
    apply hW0
    have hker : N.map (WithLp.sndₗ 2 ℂ (WithLp 2 (H × ℂ)) H) ≤ LinearMap.ker (W : H →ₗ[ℂ] H) := by
      intro y hy
      obtain ⟨z', hz', rfl⟩ := Submodule.mem_map.1 hy
      exact LinearMap.mem_ker.mpr (hWz z' hz')
    have h2 := Submodule.topologicalClosure_minimal _ hker W.isClosed_ker
    rw [h] at h2
    ext y
    rw [zero_apply]
    exact LinearMap.mem_ker.mp (h2 Submodule.mem_top)

end Density

end DisjointProof

open DisjointProof in
/-- **Lemma 6.5** (disjointness of `S₁` and `cA`). -/
theorem lem_disjoint : stmt_lem_disjoint.{u} := by
  intro H _ _ _ _ A m x₁ c _ hA hm hWex hbdd hx₁ hc
  obtain ⟨W, hW0, hWc⟩ := hWex
  obtain ⟨C₁, hC₁⟩ := hbdd
  have hC : ∀ n, ‖A ^ (m n - 1)‖ / ‖A ^ m n‖ ≤ C₁ := fun n => hC₁ (Set.mem_range_self n)
  obtain ⟨U, hUle, hU⟩ := mapClusterPt_iff_ultrafilter.mp hWc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc
    linarith
  refine ⟨lat_S1 hA hx₁, ?_⟩
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hN
    refine ⟨_, GraphCrit.comap_incl₁_mem_Lat (S1op A x₁) 0 (c • A) hN, ?_⟩
    rcases GraphCrit.eq_bot_or_eq_top hA
        (mem_Lat_of_mem_Lat_smul hc0 (comap_incl₂_mem_Lat_zero (S1op A x₁) (c • A) hN))
      with h | h
    · -- `N ∩ (0 ⊕ H) = 0`: then `N = N₁ ⊕ 0`
      refine ⟨⊥, Set.mem_insert _ _, ?_⟩
      have hnone : ∀ y : H, WithLp.toLp 2 ((0 : WithLp 2 (H × ℂ)), y) ∈ N → y = 0 := by
        intro y hy
        have hy' : y ∈ N.comap
            (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)).toLinearMap := hy
        rw [h, Submodule.mem_bot] at hy'
        exact hy'
      have hsnd : ∀ z ∈ N, z.snd = 0 := fun z hz =>
        snd_eq_zero_of_ker hA hc0 hW0 hN
          (fun z' hz' => W_snd_eq_zero hm hc hC hUle hU hN hnone hz') hz
      ext z
      rw [mem_prodSub, Submodule.mem_bot]
      constructor
      · intro hz
        refine ⟨?_, hsnd z hz⟩
        show GraphCrit.incl₁ z.fst ∈ N
        rw [GraphCrit.incl₁_apply]
        have e : (WithLp.toLp 2 (z.fst, (0 : H)) : WithLp 2 (WithLp 2 (H × ℂ) × H)) = z :=
          GraphCrit.ext_fst_snd rfl (hsnd z hz).symm
        rw [e]
        exact hz
      · rintro ⟨h1, h2⟩
        have e : z = WithLp.toLp 2 (z.fst, (0 : H)) := GraphCrit.ext_fst_snd rfl h2
        rw [e]
        exact h1
    · -- `N ⊇ 0 ⊕ H`: then `N = N₁ ⊕ H`
      refine ⟨⊤, Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
      have hall : ∀ y : H, (GraphCrit.incl₂ y : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ N := by
        intro y
        have hy : y ∈ N.comap
            (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)).toLinearMap := by
          rw [h]
          exact Submodule.mem_top
        exact hy
      ext z
      rw [mem_prodSub]
      constructor
      · intro hz
        refine ⟨?_, Submodule.mem_top⟩
        show GraphCrit.incl₁ z.fst ∈ N
        have e : (GraphCrit.incl₁ z.fst : WithLp 2 (WithLp 2 (H × ℂ) × H)) =
            z - GraphCrit.incl₂ z.snd := by
          apply GraphCrit.ext_fst_snd
          · show z.fst = z.fst - 0
            rw [sub_zero]
          · show (0 : H) = z.snd - z.snd
            rw [sub_self]
        rw [e]
        exact N.sub_mem hz (hall _)
      · rintro ⟨h1, -⟩
        have e : z = GraphCrit.incl₁ z.fst + GraphCrit.incl₂ z.snd := by
          apply GraphCrit.ext_fst_snd
          · show z.fst = z.fst + 0
            rw [add_zero]
          · show z.snd = 0 + z.snd
            rw [zero_add]
        rw [e]
        exact N.add_mem h1 (hall _)
  · rintro ⟨L₁, hL₁, L₂, hL₂, rfl⟩
    apply prodSub_mem_Lat hL₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL₂
    rcases hL₂ with rfl | rfl
    · exact GraphCrit.bot_mem_Lat _
    · exact GraphCrit.top_mem_Lat _

end ISP
