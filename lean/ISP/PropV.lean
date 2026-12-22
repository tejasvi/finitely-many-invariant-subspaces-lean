import ISP.Spec3
import ISP.ThmD
import ISP.Graph

/-!
# Proposition 5.1 (the lattice `1 ⊕ 2²`)

Let `C` be transitive on an infinite-dimensional Hilbert space `H_c`, `α ∈ ℂ`, `x ≠ 0` and
`y ∉ ran (C^* - ᾱ)`. Then `T (w, s, z) = (α w + x s + ⟨z, y⟩, α s, C z)` on `ℂ_a ⊕ ℂ_b ⊕ H_c`
satisfies `Lat T = {0, ℂ_a, ℂ_a ⊕ ℂ_b, ℂ_a ⊕ H_c, H} ≅ 1 ⊕ 2²`.

The proof is written with Mathlib's inner product, which is conjugate-linear in the first
argument: the paper's `⟨u, γ⟩` is `⟪γ, u⟫`.
1. `Lat (α ⊕ C) = {0, ℂ_b, H_c, ℂ_b ⊕ H_c}` on `ℂ_b ⊕ H_c` (`LatV.lat_inner`). For `N` in it,
   `{z : (0, z) ∈ N}` lies in `Lat C`. If it is `H_c`, then `N` is `H_c` or `ℂ_b ⊕ H_c`. If it is
   `0`, the first coordinate is injective on `N`, so `N = 0` or `N` contains some `(1, w)`; then
   `(α ⊕ C) (1, w) - α (1, w) = (0, C w - α w) ∈ N` gives `C w = α w`, so `w = 0` because `C` has
   no eigenvectors (Lemma 2.1(a)), and `N = ℂ_b`.
2. A closed `M ⊆ ℂ ⊕ E` meeting `ℂ ⊕ 0` only in `0` lies in the graph of a bounded functional
   (`LatV.exists_inner_of_closed`): if `(w₀, u₀) ∈ M` with `w₀ ≠ 0`, then `u₀` is not in the
   closed subspace `K = {u : (0, u) ∈ M}`, so `⟪v, u₀⟫ ≠ 0` for some `v ⊥ K`; and `w₀ u - w u₀ ∈ K`
   for `(w, u) ∈ M`, whence `w = (w₀ / ⟪v, u₀⟫) ⟪v, u⟫`.
3. Let `M ∈ Lat T`. If `(1, 0) ∈ M`, then `M = ℂ_a ⊕ M'` with `M' = {u : (0, u) ∈ M}` in
   `Lat (α ⊕ C)`, which gives the four elements containing `ℂ_a` (`LatV.cases_of_mem`). Otherwise
   `M ∩ ℂ_a = 0`, and by 2 there is `γ` with `w = ⟪γ, u⟫` for `(w, u) ∈ M`. Invariance gives
   `⟪γ, (α ⊕ C) u⟫ = α ⟪γ, u⟫ + x u_b + ⟪y, u_c⟫` for `u` in the projection of `M` to
   `ℂ_b ⊕ H_c`, hence on its closure `N ∈ Lat (α ⊕ C)`. If `N = 0` then `M = 0`; if `(1, 0) ∈ N`
   then `x = 0`; if `N = H_c` then `(C^* - ᾱ) γ_c = y` (`LatV.eq_bot_of_not_mem`).
4. The order relations of `1 ⊕ 2²` hold because `H_c ≠ 0`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace LatV

/-! ### Coordinates and products of subspaces -/

section Coord

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem mem_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} {v : WithLp 2 (H₁ × H₂)} :
    v ∈ prodSub L₁ L₂ ↔ v.fst ∈ L₁ ∧ v.snd ∈ L₂ := Iff.rfl

/-- `H₁ ⊕ L` is closed and invariant under `[[B₁, X], [0, B₂]]` for `L ∈ Lat B₂`. -/
theorem prodSub_top_mem_Lat (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    {L : Submodule ℂ H₂} (hL : L ∈ Lat B₂) :
    prodSub (⊤ : Submodule ℂ H₁) L ∈ Lat (blockOp B₁ X B₂) := by
  refine ⟨?_, fun v hv => mem_prodSub.2 ⟨Submodule.mem_top, ?_⟩⟩
  · have h : ((prodSub (⊤ : Submodule ℂ H₁) L : Submodule ℂ (WithLp 2 (H₁ × H₂))) :
        Set (WithLp 2 (H₁ × H₂))) = (fun v : WithLp 2 (H₁ × H₂) => v.snd) ⁻¹' (L : Set H₂) := by
      ext v
      show v ∈ prodSub (⊤ : Submodule ℂ H₁) L ↔ v.snd ∈ L
      rw [mem_prodSub]
      exact ⟨fun h => h.2, fun h => ⟨Submodule.mem_top, h⟩⟩
    rw [h]
    exact hL.1.preimage GraphCrit.continuous_sndLp
  · rw [GraphCrit.blockOp_snd]
    exact hL.2 _ (mem_prodSub.1 hv).2

/-- `0 ⊕ H₂` is closed and invariant under `[[B₁, 0], [0, B₂]]`. -/
theorem prodSub_bot_top_mem_Lat (B₁ : H₁ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) :
    prodSub (⊥ : Submodule ℂ H₁) (⊤ : Submodule ℂ H₂) ∈ Lat (blockOp B₁ 0 B₂) := by
  refine ⟨?_, fun v hv => mem_prodSub.2 ⟨?_, Submodule.mem_top⟩⟩
  · have h : ((prodSub (⊥ : Submodule ℂ H₁) (⊤ : Submodule ℂ H₂) :
        Submodule ℂ (WithLp 2 (H₁ × H₂))) : Set (WithLp 2 (H₁ × H₂))) =
        (fun v : WithLp 2 (H₁ × H₂) => v.fst) ⁻¹' {0} := by
      ext v
      show v ∈ prodSub (⊥ : Submodule ℂ H₁) (⊤ : Submodule ℂ H₂) ↔ v.fst = 0
      rw [mem_prodSub, Submodule.mem_bot]
      exact ⟨fun h => h.1, fun h => ⟨h, Submodule.mem_top⟩⟩
    rw [h]
    exact isClosed_singleton.preimage GraphCrit.continuous_fstLp
  · have h0 : v.fst = 0 := (Submodule.mem_bot ℂ).1 (mem_prodSub.1 hv).1
    rw [Submodule.mem_bot, GraphCrit.blockOp_fst, h0, map_zero, zero_apply, add_zero]

end Coord

/-! ### Step 1: the lattice of `α ⊕ C` -/

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem smulId_apply (α w : ℂ) : (α • ContinuousLinearMap.id ℂ ℂ) w = α * w := rfl

/-- `(α ⊕ C) (s, z) = (α s, C z)`. -/
theorem innerOp_toLp (α : ℂ) (C : H →L[ℂ] H) (s : ℂ) (z : H) :
    blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C (WithLp.toLp 2 (s, z)) =
      WithLp.toLp 2 (α * s, C z) := by
  rw [GraphCrit.blockOp_toLp, smulId_apply, zero_apply, add_zero]

theorem inner_toLp_right (γ : WithLp 2 (ℂ × H)) (s : ℂ) (z : H) :
    ⟪γ, WithLp.toLp 2 (s, z)⟫_ℂ = ⟪γ.fst, s⟫_ℂ + ⟪γ.snd, z⟫_ℂ := rfl

/-- `Lat (α ⊕ C) = {0, ℂ ⊕ 0, 0 ⊕ H, ℂ ⊕ H}` on `ℂ ⊕ H` when `C` is transitive and has no
eigenvectors. -/
theorem lat_inner {C : H →L[ℂ] H} (hC : IsTransitive C)
    (heig : ∀ (μ : ℂ) (z : H), C z = μ • z → z = 0) (α : ℂ)
    {N : Submodule ℂ (WithLp 2 (ℂ × H))}
    (hN : N ∈ Lat (blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C)) :
    N = ⊥ ∨ N = firstSummand ∨ N = prodSub ⊥ ⊤ ∨ N = ⊤ := by
  -- `{z : (0, z) ∈ N}` is closed and `C`-invariant
  have hK : N.comap (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (ℂ × H)).toLinearMap ∈ Lat C := by
    refine ⟨hN.1.preimage (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (ℂ × H)).continuous,
      fun z hz => ?_⟩
    have h : blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C (WithLp.toLp 2 ((0 : ℂ), z)) =
        WithLp.toLp 2 ((0 : ℂ), C z) := by
      rw [innerOp_toLp, mul_zero]
    show WithLp.toLp 2 ((0 : ℂ), C z) ∈ N
    rw [← h]
    exact hN.2 (WithLp.toLp 2 ((0 : ℂ), z)) hz
  rcases GraphCrit.eq_bot_or_eq_top hC hK with hK0 | hKt
  · -- `N ∩ (0 ⊕ H) = 0`
    have hK0' : ∀ z : H, WithLp.toLp 2 ((0 : ℂ), z) ∈ N → z = 0 := by
      intro z hz
      have h : z ∈ N.comap (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (ℂ × H)).toLinearMap := hz
      rw [hK0, Submodule.mem_bot] at h
      exact h
    by_cases hb : WithLp.toLp 2 ((1 : ℂ), (0 : H)) ∈ N
    · -- `N = ℂ ⊕ 0`
      right; left
      ext v
      rw [GraphCrit.mem_firstSummand]
      constructor
      · intro hv
        apply hK0'
        have h : v - v.fst • WithLp.toLp 2 ((1 : ℂ), (0 : H)) =
            WithLp.toLp 2 ((0 : ℂ), v.snd) := by
          apply GraphCrit.ext_fst_snd
          · show v.fst - v.fst • (1 : ℂ) = 0
            rw [smul_eq_mul, mul_one, sub_self]
          · show v.snd - v.fst • (0 : H) = v.snd
            rw [smul_zero, sub_zero]
        rw [← h]
        exact N.sub_mem hv (N.smul_mem _ hb)
      · intro hv
        have h : v = v.fst • WithLp.toLp 2 ((1 : ℂ), (0 : H)) := by
          apply GraphCrit.ext_fst_snd
          · show v.fst = v.fst • (1 : ℂ)
            rw [smul_eq_mul, mul_one]
          · show v.snd = v.fst • (0 : H)
            rw [smul_zero, hv]
        rw [h]
        exact N.smul_mem _ hb
    · -- `N = 0`: otherwise `N` contains some `(1, w)`, and `w` is an eigenvector of `C`
      left
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_cases hs : v.fst = 0
      · have h2 : v = WithLp.toLp 2 ((0 : ℂ), v.snd) := GraphCrit.ext_fst_snd hs rfl
        have h3 : v.snd = 0 := hK0' v.snd (by rw [← h2]; exact hv)
        exact GraphCrit.ext_fst_snd hs h3
      · exfalso
        apply hb
        have h1 : WithLp.toLp 2 ((1 : ℂ), v.fst⁻¹ • v.snd) ∈ N := by
          have h : WithLp.toLp 2 ((1 : ℂ), v.fst⁻¹ • v.snd) = v.fst⁻¹ • v := by
            apply GraphCrit.ext_fst_snd
            · show (1 : ℂ) = v.fst⁻¹ • v.fst
              rw [smul_eq_mul, inv_mul_cancel₀ hs]
            · rfl
          rw [h]
          exact N.smul_mem _ hv
        have h2 : WithLp.toLp 2 ((0 : ℂ), C (v.fst⁻¹ • v.snd) - α • (v.fst⁻¹ • v.snd)) ∈ N := by
          have h : blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C
              (WithLp.toLp 2 ((1 : ℂ), v.fst⁻¹ • v.snd)) -
              α • WithLp.toLp 2 ((1 : ℂ), v.fst⁻¹ • v.snd) =
              WithLp.toLp 2 ((0 : ℂ), C (v.fst⁻¹ • v.snd) - α • (v.fst⁻¹ • v.snd)) := by
            rw [innerOp_toLp]
            apply GraphCrit.ext_fst_snd
            · show α * 1 - α • (1 : ℂ) = 0
              rw [smul_eq_mul, sub_self]
            · rfl
          rw [← h]
          exact N.sub_mem (hN.2 _ h1) (N.smul_mem _ h1)
        have h3 : v.fst⁻¹ • v.snd = 0 := heig α _ (sub_eq_zero.1 (hK0' _ h2))
        rw [h3] at h1
        exact h1
  · -- `N ⊇ 0 ⊕ H`
    have hKt' : ∀ z : H, WithLp.toLp 2 ((0 : ℂ), z) ∈ N := by
      intro z
      have h : z ∈ N.comap (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (ℂ × H)).toLinearMap := by
        rw [hKt]
        exact Submodule.mem_top
      exact h
    by_cases hb : WithLp.toLp 2 ((1 : ℂ), (0 : H)) ∈ N
    · -- `N = ℂ ⊕ H`
      right; right; right
      rw [Submodule.eq_top_iff']
      intro v
      have h : v = v.fst • WithLp.toLp 2 ((1 : ℂ), (0 : H)) + WithLp.toLp 2 ((0 : ℂ), v.snd) := by
        apply GraphCrit.ext_fst_snd
        · show v.fst = v.fst • (1 : ℂ) + 0
          rw [smul_eq_mul, mul_one, add_zero]
        · show v.snd = v.fst • (0 : H) + v.snd
          rw [smul_zero, zero_add]
      rw [h]
      exact N.add_mem (N.smul_mem _ hb) (hKt' _)
    · -- `N = 0 ⊕ H`
      right; right; left
      ext v
      rw [mem_prodSub, Submodule.mem_bot]
      constructor
      · intro hv
        refine ⟨?_, Submodule.mem_top⟩
        by_contra hs
        apply hb
        have h : WithLp.toLp 2 ((1 : ℂ), (0 : H)) =
            v.fst⁻¹ • (v - WithLp.toLp 2 ((0 : ℂ), v.snd)) := by
          apply GraphCrit.ext_fst_snd
          · show (1 : ℂ) = v.fst⁻¹ • (v.fst - 0)
            rw [sub_zero, smul_eq_mul, inv_mul_cancel₀ hs]
          · show (0 : H) = v.fst⁻¹ • (v.snd - v.snd)
            rw [sub_self, smul_zero]
        rw [h]
        exact N.smul_mem _ (N.sub_mem hv (hKt' _))
      · rintro ⟨hv, -⟩
        have h : v = WithLp.toLp 2 ((0 : ℂ), v.snd) := GraphCrit.ext_fst_snd hv rfl
        rw [h]
        exact hKt' _

end Inner

/-! ### Step 2: closed subspaces transversal to `ℂ ⊕ 0` are graphs of bounded functionals -/

/-- A closed subspace `M ⊆ ℂ ⊕ E` meeting `ℂ ⊕ 0` only in `0` lies in the graph of a bounded
functional: there is `γ ∈ E` with `w = ⟪γ, u⟫` for every `(w, u) ∈ M`. -/
theorem exists_inner_of_closed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {M : Submodule ℂ (WithLp 2 (ℂ × E))}
    (hM : IsClosed (M : Set (WithLp 2 (ℂ × E))))
    (hnone : ∀ w : ℂ, WithLp.toLp 2 (w, (0 : E)) ∈ M → w = 0) :
    ∃ γ : E, ∀ m ∈ M, m.fst = ⟪γ, m.snd⟫_ℂ := by
  by_cases h : ∃ m₀ ∈ M, m₀.fst ≠ 0
  · obtain ⟨m₀, hm₀, hw₀⟩ := h
    obtain ⟨K, hKdef⟩ : ∃ K : Submodule ℂ E,
        K = M.comap (GraphCrit.incl₂ : E →L[ℂ] WithLp 2 (ℂ × E)).toLinearMap := ⟨_, rfl⟩
    have hKmem : ∀ u : E, u ∈ K ↔ WithLp.toLp 2 ((0 : ℂ), u) ∈ M := by
      intro u
      rw [hKdef]
      exact Iff.rfl
    have hK : IsClosed (K : Set E) := by
      rw [hKdef]
      exact hM.preimage (GraphCrit.incl₂ : E →L[ℂ] WithLp 2 (ℂ × E)).continuous
    -- `w₀ u - w u₀ ∈ K` for `(w, u) ∈ M`
    have hmem : ∀ m ∈ M, m₀.fst • m.snd - m.fst • m₀.snd ∈ K := by
      intro m hm
      rw [hKmem]
      have h2 : WithLp.toLp 2 ((0 : ℂ), m₀.fst • m.snd - m.fst • m₀.snd) =
          m₀.fst • m - m.fst • m₀ := by
        apply GraphCrit.ext_fst_snd
        · show (0 : ℂ) = m₀.fst • m.fst - m.fst • m₀.fst
          rw [smul_eq_mul, smul_eq_mul]
          ring
        · rfl
      rw [h2]
      exact M.sub_mem (M.smul_mem _ hm) (M.smul_mem _ hm₀)
    -- `u₀ ∉ K`
    have hnot : m₀.snd ∉ K := by
      intro h
      apply hw₀
      apply hnone
      have h2 : WithLp.toLp 2 (m₀.fst, (0 : E)) = m₀ - WithLp.toLp 2 ((0 : ℂ), m₀.snd) := by
        apply GraphCrit.ext_fst_snd
        · show m₀.fst = m₀.fst - 0
          rw [sub_zero]
        · show (0 : E) = m₀.snd - m₀.snd
          rw [sub_self]
      rw [h2]
      exact M.sub_mem hm₀ ((hKmem _).1 h)
    -- some `v ⊥ K` has `⟪v, u₀⟫ ≠ 0`, since `K = Kᗮᗮ`
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ Kᗮ, ⟪v, m₀.snd⟫_ℂ ≠ 0 := by
      by_contra hcon
      apply hnot
      rw [← hK.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
        Submodule.mem_orthogonal]
      intro u hu
      by_contra hne
      exact hcon ⟨u, hu, hne⟩
    refine ⟨starRingEnd ℂ (m₀.fst / ⟪v, m₀.snd⟫_ℂ) • v, fun m hm => ?_⟩
    have h1 : ⟪v, m₀.fst • m.snd - m.fst • m₀.snd⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' K v).1 hv _ (hmem m hm)
    rw [inner_sub_right, inner_smul_right, inner_smul_right, sub_eq_zero] at h1
    rw [inner_smul_left, starRingEnd_self_apply, div_mul_eq_mul_div, h1, mul_div_assoc,
      div_self hv0, mul_one]
  · refine ⟨0, fun m hm => ?_⟩
    rw [inner_zero_left]
    by_contra hne
    exact h ⟨m, hm, hne⟩

/-! ### Step 3: the lattice of `T` -/

section Main

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The coupling `X (s, z) = x s + ⟨z, y⟩` from `ℂ_b ⊕ H_c` to `ℂ_a`. -/
noncomputable def coupling (x : ℂ) (y : H) : WithLp 2 (ℂ × H) →L[ℂ] ℂ :=
  (x • ContinuousLinearMap.fst ℂ ℂ H + innerSL ℂ y ∘L ContinuousLinearMap.snd ℂ ℂ H) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H).toContinuousLinearMap

theorem coupling_toLp (x : ℂ) (y : H) (s : ℂ) (z : H) :
    coupling x y (WithLp.toLp 2 (s, z)) = x * s + ⟪y, z⟫_ℂ := rfl

theorem opV_eq (α x : ℂ) (y : H) (C : H →L[ℂ] H) :
    opV α x y C = blockOp (α • ContinuousLinearMap.id ℂ ℂ) (coupling x y)
      (blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C) := rfl

/-- The functional `u ↦ ⟪γ, (α ⊕ C) u⟫ - α ⟪γ, u⟫ - X u` on `ℂ_b ⊕ H_c`; the graph of `⟪γ, ·⟫`
over a subspace `D` is `T`-invariant exactly when it vanishes on `D`. -/
noncomputable def defect (α x : ℂ) (y : H) (C : H →L[ℂ] H) (γ : WithLp 2 (ℂ × H)) :
    WithLp 2 (ℂ × H) →L[ℂ] ℂ :=
  innerSL ℂ γ ∘L blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C - α • innerSL ℂ γ - coupling x y

theorem defect_apply (α x : ℂ) (y : H) (C : H →L[ℂ] H) (γ u : WithLp 2 (ℂ × H)) :
    defect α x y C γ u =
      ⟪γ, blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C u⟫_ℂ - α * ⟪γ, u⟫_ℂ - coupling x y u :=
  rfl

/-- `(α ⊕ C) (1, 0) = α (1, 0)`. -/
theorem innerOp_one_zero (α : ℂ) (C : H →L[ℂ] H) :
    blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C (WithLp.toLp 2 ((1 : ℂ), (0 : H))) =
      α • WithLp.toLp 2 ((1 : ℂ), (0 : H)) := by
  apply GraphCrit.ext_fst_snd
  · show (α • ContinuousLinearMap.id ℂ ℂ) 1 + (0 : H →L[ℂ] ℂ) 0 = α • (1 : ℂ)
    rw [smulId_apply, zero_apply, add_zero, smul_eq_mul]
  · show C 0 = α • (0 : H)
    rw [map_zero, smul_zero]

/-- The value of the defect at `(1, 0)` is `-x`. -/
theorem defect_one_zero (α x : ℂ) (y : H) (C : H →L[ℂ] H) (γ : WithLp 2 (ℂ × H)) :
    defect α x y C γ (WithLp.toLp 2 ((1 : ℂ), (0 : H))) = -x := by
  have hc : coupling x y (WithLp.toLp 2 ((1 : ℂ), (0 : H))) = x := by
    rw [coupling_toLp, mul_one, inner_zero_right, add_zero]
  rw [defect_apply, innerOp_one_zero, inner_smul_right, hc]
  ring

/-- If the defect vanishes on `0 ⊕ H_c`, then `(C^* - ᾱ) γ_c = y`. -/
theorem eq_of_defect [CompleteSpace H] {α x : ℂ} {y : H} {C : H →L[ℂ] H}
    {γ : WithLp 2 (ℂ × H)}
    (h : ∀ z : H, defect α x y C γ (WithLp.toLp 2 ((0 : ℂ), z)) = 0) :
    ContinuousLinearMap.adjoint C γ.snd - starRingEnd ℂ α • γ.snd = y := by
  have hz : ∀ z : H,
      ⟪ContinuousLinearMap.adjoint C γ.snd - starRingEnd ℂ α • γ.snd - y, z⟫_ℂ = 0 := by
    intro z
    have h1 := h z
    simp only [defect_apply, innerOp_toLp, inner_toLp_right, coupling_toLp, mul_zero,
      inner_zero_right, zero_add] at h1
    rw [inner_sub_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_smul_left,
      starRingEnd_self_apply]
    exact h1
  have h2 := hz (ContinuousLinearMap.adjoint C γ.snd - starRingEnd ℂ α • γ.snd - y)
  rw [inner_self_eq_zero, sub_eq_zero] at h2
  exact h2

/-- If `M ∈ Lat T` contains `ℂ_a`, it is one of the four elements of `Lat T` containing `ℂ_a`. -/
theorem cases_of_mem {C : H →L[ℂ] H} (hC : IsTransitive C)
    (heig : ∀ (μ : ℂ) (z : H), C z = μ • z → z = 0) {α : ℂ} {X : WithLp 2 (ℂ × H) →L[ℂ] ℂ}
    {M : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H)))}
    (hM : M ∈ Lat (blockOp (α • ContinuousLinearMap.id ℂ ℂ) X
      (blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C)))
    (ha : WithLp.toLp 2 ((1 : ℂ), (0 : WithLp 2 (ℂ × H))) ∈ M) :
    M = firstSummand ∨ M = prodSub ⊤ firstSummand ∨ M = prodSub ⊤ (prodSub ⊥ ⊤) ∨ M = ⊤ := by
  have hall : ∀ w : ℂ, WithLp.toLp 2 (w, (0 : WithLp 2 (ℂ × H))) ∈ M := by
    intro w
    have h : WithLp.toLp 2 (w, (0 : WithLp 2 (ℂ × H))) =
        w • WithLp.toLp 2 ((1 : ℂ), (0 : WithLp 2 (ℂ × H))) := by
      apply GraphCrit.ext_fst_snd
      · show w = w • (1 : ℂ)
        rw [smul_eq_mul, mul_one]
      · show (0 : WithLp 2 (ℂ × H)) = w • (0 : WithLp 2 (ℂ × H))
        rw [smul_zero]
    rw [h]
    exact M.smul_mem _ ha
  -- `M = ℂ_a ⊕ M'` with `M' = {u : (0, u) ∈ M}`
  have hiff : ∀ v : WithLp 2 (ℂ × WithLp 2 (ℂ × H)), v ∈ M ↔ v.snd ∈ M.comap
      (GraphCrit.incl₂ : WithLp 2 (ℂ × H) →L[ℂ] WithLp 2 (ℂ × WithLp 2 (ℂ × H))).toLinearMap := by
    intro v
    constructor
    · intro hv
      show WithLp.toLp 2 ((0 : ℂ), v.snd) ∈ M
      have h : v - WithLp.toLp 2 (v.fst, (0 : WithLp 2 (ℂ × H))) =
          WithLp.toLp 2 ((0 : ℂ), v.snd) := by
        apply GraphCrit.ext_fst_snd
        · show v.fst - v.fst = 0
          exact sub_self _
        · show v.snd - 0 = v.snd
          exact sub_zero _
      rw [← h]
      exact M.sub_mem hv (hall _)
    · intro hv
      have hv' : WithLp.toLp 2 ((0 : ℂ), v.snd) ∈ M := hv
      have h : v = WithLp.toLp 2 (v.fst, (0 : WithLp 2 (ℂ × H))) +
          WithLp.toLp 2 ((0 : ℂ), v.snd) := by
        apply GraphCrit.ext_fst_snd
        · show v.fst = v.fst + 0
          exact (add_zero _).symm
        · show v.snd = 0 + v.snd
          exact (zero_add _).symm
      rw [h]
      exact M.add_mem (hall _) hv'
  rcases lat_inner hC heig α (GraphCrit.comap_incl₂_mem_Lat _ _ _ hM hall) with h | h | h | h
  · left
    ext v
    rw [hiff, h, Submodule.mem_bot, GraphCrit.mem_firstSummand]
  · right; left
    ext v
    rw [hiff, h]
    exact ⟨fun hv => mem_prodSub.2 ⟨Submodule.mem_top, hv⟩, fun hv => (mem_prodSub.1 hv).2⟩
  · right; right; left
    ext v
    rw [hiff, h]
    exact ⟨fun hv => mem_prodSub.2 ⟨Submodule.mem_top, hv⟩, fun hv => (mem_prodSub.1 hv).2⟩
  · right; right; right
    rw [Submodule.eq_top_iff']
    intro v
    rw [hiff, h]
    exact Submodule.mem_top

/-- If `M ∈ Lat T` does not contain `ℂ_a`, then `M = 0`. -/
theorem eq_bot_of_not_mem [CompleteSpace H] {C : H →L[ℂ] H} (hC : IsTransitive C)
    (heig : ∀ (μ : ℂ) (z : H), C z = μ • z → z = 0) {α x : ℂ} {y : H} (hx : x ≠ 0)
    (hy : ∀ g : H, ContinuousLinearMap.adjoint C g - starRingEnd ℂ α • g ≠ y)
    {M : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H)))}
    (hM : M ∈ Lat (blockOp (α • ContinuousLinearMap.id ℂ ℂ) (coupling x y)
      (blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C)))
    (ha : WithLp.toLp 2 ((1 : ℂ), (0 : WithLp 2 (ℂ × H))) ∉ M) : M = ⊥ := by
  have hnone : ∀ w : ℂ, WithLp.toLp 2 (w, (0 : WithLp 2 (ℂ × H))) ∈ M → w = 0 := by
    intro w hw
    by_contra hw0
    apply ha
    have h : WithLp.toLp 2 ((1 : ℂ), (0 : WithLp 2 (ℂ × H))) =
        w⁻¹ • WithLp.toLp 2 (w, (0 : WithLp 2 (ℂ × H))) := by
      apply GraphCrit.ext_fst_snd
      · show (1 : ℂ) = w⁻¹ • w
        rw [smul_eq_mul, inv_mul_cancel₀ hw0]
      · show (0 : WithLp 2 (ℂ × H)) = w⁻¹ • (0 : WithLp 2 (ℂ × H))
        rw [smul_zero]
    rw [h]
    exact M.smul_mem _ hw
  obtain ⟨γ, hγ⟩ := exists_inner_of_closed hM.1 hnone
  have hN := GraphCrit.closure_map_snd_mem_Lat _ _ _ hM
  -- the defect vanishes on the closure of the projection of `M`
  have hF : ∀ u ∈ (M.map (WithLp.sndₗ 2 ℂ ℂ (WithLp 2 (ℂ × H)))).topologicalClosure,
      defect α x y C γ u = 0 := by
    have hsub : ((M.map (WithLp.sndₗ 2 ℂ ℂ (WithLp 2 (ℂ × H))) :
        Submodule ℂ (WithLp 2 (ℂ × H))) : Set (WithLp 2 (ℂ × H))) ⊆
        {u | defect α x y C γ u = 0} := by
      intro v hv
      have hv' : v ∈ M.map (WithLp.sndₗ 2 ℂ ℂ (WithLp 2 (ℂ × H))) := hv
      obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hv'
      have h1 := hγ m hm
      have h2 := hγ _ (hM.2 m hm)
      rw [GraphCrit.blockOp_fst, GraphCrit.blockOp_snd, h1, smulId_apply] at h2
      show defect α x y C γ m.snd = 0
      rw [defect_apply, ← h2]
      ring
    have hcl : IsClosed {u : WithLp 2 (ℂ × H) | defect α x y C γ u = 0} :=
      isClosed_eq (defect α x y C γ).continuous continuous_const
    intro u hu
    have hu' : u ∈ closure ((M.map (WithLp.sndₗ 2 ℂ ℂ (WithLp 2 (ℂ × H))) :
        Submodule ℂ (WithLp 2 (ℂ × H))) : Set (WithLp 2 (ℂ × H))) := by
      rw [← Submodule.topologicalClosure_coe]
      exact hu
    exact closure_minimal hsub hcl hu'
  rcases lat_inner hC heig α hN with h | h | h | h
  · exact GraphCrit.eq_bot_of_map_snd hnone h
  · exfalso
    have h0 := hF (WithLp.toLp 2 ((1 : ℂ), (0 : H)))
      (by rw [h]; exact GraphCrit.mem_firstSummand.2 rfl)
    rw [defect_one_zero, neg_eq_zero] at h0
    exact hx h0
  · exfalso
    apply hy γ.snd
    refine eq_of_defect (fun z => hF _ ?_)
    rw [h]
    exact mem_prodSub.2 ⟨(Submodule.mem_bot ℂ).2 rfl, Submodule.mem_top⟩
  · exfalso
    have h0 := hF (WithLp.toLp 2 ((1 : ℂ), (0 : H))) (by rw [h]; exact Submodule.mem_top)
    rw [defect_one_zero, neg_eq_zero] at h0
    exact hx h0

/-- Every `M ∈ Lat T` is one of `0, ℂ_a, ℂ_a ⊕ ℂ_b, ℂ_a ⊕ H_c, H`. -/
theorem lat_cases [CompleteSpace H] {C : H →L[ℂ] H} (hC : IsTransitive C)
    (heig : ∀ (μ : ℂ) (z : H), C z = μ • z → z = 0) {α x : ℂ} {y : H} (hx : x ≠ 0)
    (hy : ∀ g : H, ContinuousLinearMap.adjoint C g - starRingEnd ℂ α • g ≠ y)
    {M : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H)))}
    (hM : M ∈ Lat (blockOp (α • ContinuousLinearMap.id ℂ ℂ) (coupling x y)
      (blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 C))) :
    M = ⊥ ∨ M = firstSummand ∨ M = prodSub ⊤ firstSummand ∨ M = prodSub ⊤ (prodSub ⊥ ⊤) ∨
      M = ⊤ := by
  by_cases ha : WithLp.toLp 2 ((1 : ℂ), (0 : WithLp 2 (ℂ × H))) ∈ M
  · exact Or.inr (cases_of_mem hC heig hM ha)
  · exact Or.inl (eq_bot_of_not_mem hC heig hx hy hM ha)

end Main

end LatV

/-- **Proposition 5.1** (the lattice `1 ⊕ 2²`). -/
theorem prop_V : stmt_prop_V.{u} := by
  intro H _ _ _ C α x y hfin hC hx hy
  have h2 : 2 ≤ Module.rank ℂ H := by
    have h : ¬ Module.rank ℂ H < Cardinal.aleph0 := fun h =>
      hfin (Module.rank_lt_aleph0_iff.1 h)
    exact (Cardinal.ofNat_lt_aleph0 (n := 2)).le.trans (not_lt.1 h)
  have heig : ∀ (μ : ℂ) (z : H), C z = μ • z → z = 0 := (lem_gaps_a H C hC h2).2.2.1
  have hy' : ∀ g : H, ContinuousLinearMap.adjoint C g - starRingEnd ℂ α • g ≠ y := by
    intro g hg
    apply hy
    rw [LinearMap.mem_range]
    exact ⟨g, hg⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z : H, z ≠ 0 := by
    by_contra hcon
    apply span_singleton_ne_top_of_two_le_rank h2 (0 : H)
    rw [Submodule.eq_top_iff']
    intro z
    have hz : z = 0 := by
      by_contra hz
      exact hcon ⟨z, hz⟩
    rw [hz]
    exact Submodule.zero_mem _
  rw [LatV.opV_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Lat T = {0, ℂ_a, ℂ_a ⊕ ℂ_b, ℂ_a ⊕ H_c, H}`
    ext M
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hM
      exact LatV.lat_cases hC heig hx hy' hM
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact GraphCrit.bot_mem_Lat _
      · exact GraphCrit.firstSummand_mem_Lat _ _ _
      · exact LatV.prodSub_top_mem_Lat _ _ _ (GraphCrit.firstSummand_mem_Lat _ _ _)
      · exact LatV.prodSub_top_mem_Lat _ _ _ (LatV.prodSub_bot_top_mem_Lat _ _)
      · exact GraphCrit.top_mem_Lat _
  · -- `0 < ℂ_a`
    rw [bot_lt_iff_ne_bot]
    intro h
    have h1 : WithLp.toLp 2 ((1 : ℂ), (0 : WithLp 2 (ℂ × H))) ∈
        (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H)))) :=
      GraphCrit.mem_firstSummand.2 rfl
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero (congrArg WithLp.fst h1 : (1 : ℂ) = 0)
  · -- `ℂ_a < ℂ_a ⊕ ℂ_b`
    refine lt_of_le_of_ne ?_ ?_
    · intro v hv
      refine LatV.mem_prodSub.2 ⟨Submodule.mem_top, GraphCrit.mem_firstSummand.2 ?_⟩
      rw [GraphCrit.mem_firstSummand.1 hv, WithLp.zero_snd]
    · intro h
      have h1 : WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((1 : ℂ), (0 : H))) ∈
          prodSub (⊤ : Submodule ℂ ℂ) (firstSummand : Submodule ℂ (WithLp 2 (ℂ × H))) :=
        LatV.mem_prodSub.2 ⟨Submodule.mem_top, GraphCrit.mem_firstSummand.2 rfl⟩
      rw [← h, GraphCrit.mem_firstSummand] at h1
      exact one_ne_zero (congrArg WithLp.fst h1 : (1 : ℂ) = 0)
  · -- `ℂ_a < ℂ_a ⊕ H_c`
    refine lt_of_le_of_ne ?_ ?_
    · intro v hv
      refine LatV.mem_prodSub.2 ⟨Submodule.mem_top, LatV.mem_prodSub.2 ⟨?_, Submodule.mem_top⟩⟩
      rw [Submodule.mem_bot, GraphCrit.mem_firstSummand.1 hv, WithLp.zero_fst]
    · intro h
      have h1 : WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((0 : ℂ), z₀)) ∈
          prodSub (⊤ : Submodule ℂ ℂ) (prodSub (⊥ : Submodule ℂ ℂ) (⊤ : Submodule ℂ H)) :=
        LatV.mem_prodSub.2
          ⟨Submodule.mem_top, LatV.mem_prodSub.2 ⟨(Submodule.mem_bot ℂ).2 rfl, Submodule.mem_top⟩⟩
      rw [← h, GraphCrit.mem_firstSummand] at h1
      exact hz₀ (congrArg WithLp.snd h1)
  · -- `ℂ_a ⊕ ℂ_b ⊄ ℂ_a ⊕ H_c`
    intro h
    have h1 : WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((1 : ℂ), (0 : H))) ∈
        prodSub (⊤ : Submodule ℂ ℂ) (firstSummand : Submodule ℂ (WithLp 2 (ℂ × H))) :=
      LatV.mem_prodSub.2 ⟨Submodule.mem_top, GraphCrit.mem_firstSummand.2 rfl⟩
    have h2 := (LatV.mem_prodSub.1 (LatV.mem_prodSub.1 (h h1)).2).1
    rw [Submodule.mem_bot] at h2
    exact one_ne_zero (h2 : (1 : ℂ) = 0)
  · -- `ℂ_a ⊕ H_c ⊄ ℂ_a ⊕ ℂ_b`
    intro h
    have h1 : WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((0 : ℂ), z₀)) ∈
        prodSub (⊤ : Submodule ℂ ℂ) (prodSub (⊥ : Submodule ℂ ℂ) (⊤ : Submodule ℂ H)) :=
      LatV.mem_prodSub.2
        ⟨Submodule.mem_top, LatV.mem_prodSub.2 ⟨(Submodule.mem_bot ℂ).2 rfl, Submodule.mem_top⟩⟩
    exact hz₀ (GraphCrit.mem_firstSummand.1 (LatV.mem_prodSub.1 (h h1)).2)

end ISP
