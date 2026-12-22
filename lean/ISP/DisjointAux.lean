import ISP.Spec3
import ISP.Graph

/-!
# Auxiliary facts for Lemma 6.5 (disjointness of `S₁` and `cA`)

* `Lat (c • A) ⊆ Lat A` for `c ≠ 0`; orbits of vectors of invariant subspaces stay in them; the zero
  operator on the one-dimensional space `ℂ` is transitive.
* Block operators `[[B₁, 0], [0, B₂]]`: their powers act coordinatewise, `L₁ ⊕ L₂` is invariant for
  `L₁ ∈ Lat B₁`, `L₂ ∈ Lat B₂`, and `{y : (0, y) ∈ N}` lies in `Lat B₂` for `N` in the lattice.
* `S₁ = [[A, x₁], [0, 0]]` on `H ⊕ ℂ`: `S₁ (a, s) = (A a + s x₁, 0)` and `S₁^{k+1} p = (A^k q, 0)`
  where `S₁ p = (q, 0)`.
* `Lat S₁ = {0, H ⊕ 0, H ⊕ ℂ}` for transitive `A` and `x₁ ∉ ran A` (Lemma 4.1 with `B₂ = 0` on `ℂ`:
  another invariant subspace would be the graph of some `Γ` with `1 ∈ D(Γ)` and `A Γ 1 + x₁ = 0`).
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace DisjointProof

section LatFacts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A closed subspace invariant under `c • A` with `c ≠ 0` is invariant under `A`. -/
theorem mem_Lat_of_mem_Lat_smul {A : E →L[ℂ] E} {c : ℂ} (hc : c ≠ 0) {M : Submodule ℂ E}
    (hM : M ∈ Lat (c • A)) : M ∈ Lat A := by
  refine ⟨hM.1, fun x hx => ?_⟩
  have h : (c • A) x ∈ M := hM.2 x hx
  rw [smul_apply] at h
  have e : A x = c⁻¹ • (c • A x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact M.smul_mem _ h

/-- The orbit of a vector of an invariant subspace stays in it. -/
theorem pow_apply_mem_Lat {T : E →L[ℂ] E} {M : Submodule ℂ E} (hM : M ∈ Lat T) {z : E}
    (hz : z ∈ M) : ∀ k : ℕ, (T ^ k) z ∈ M
  | 0 => by rw [pow_zero, one_apply_eq_self]; exact hz
  | k + 1 => by rw [pow_succ', mul_apply_eq_comp]; exact hM.2 _ (pow_apply_mem_Lat hM hz k)

end LatFacts

/-- The zero operator on the one-dimensional space `ℂ` is transitive. -/
theorem isTransitive_zero : IsTransitive (0 : ℂ →L[ℂ] ℂ) := by
  show Lat (0 : ℂ →L[ℂ] ℂ) = {⊥, ⊤}
  ext M
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro _
    exact Ideal.eq_bot_or_top M
  · rintro (rfl | rfl)
    · exact GraphCrit.bot_mem_Lat _
    · exact GraphCrit.top_mem_Lat _

section Block

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem mem_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} {v : WithLp 2 (H₁ × H₂)} :
    v ∈ prodSub L₁ L₂ ↔ v.fst ∈ L₁ ∧ v.snd ∈ L₂ := Iff.rfl

omit [InnerProductSpace ℂ H₁] [InnerProductSpace ℂ H₂] in
/-- `‖(v, 0)‖ = ‖v‖` in `H₁ ⊕ H₂`. -/
theorem norm_toLp_zero (v : H₁) :
    ‖(WithLp.toLp 2 (v, (0 : H₂)) : WithLp 2 (H₁ × H₂))‖ = ‖v‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  have h1 : (WithLp.toLp 2 (v, (0 : H₂)) : WithLp 2 (H₁ × H₂)).fst = v := rfl
  have h2 : (WithLp.toLp 2 (v, (0 : H₂)) : WithLp 2 (H₁ × H₂)).snd = 0 := rfl
  rw [h1, h2, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
    Real.sqrt_sq (norm_nonneg v)]

/-- `[[B₁, 0], [0, B₂]]^k (x, y) = (B₁^k x, B₂^k y)`. -/
theorem blockOp_zero_pow_apply (B₁ : H₁ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) (z : WithLp 2 (H₁ × H₂)) :
    ∀ k : ℕ, (blockOp B₁ 0 B₂ ^ k) z = WithLp.toLp 2 ((B₁ ^ k) z.fst, (B₂ ^ k) z.snd)
  | 0 => by
      rw [pow_zero, pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self]
      rfl
  | k + 1 => by
      rw [pow_succ' (blockOp B₁ 0 B₂) k, mul_apply_eq_comp, blockOp_zero_pow_apply B₁ B₂ z k,
        GraphCrit.blockOp_toLp, zero_apply, add_zero, pow_succ' B₁ k, pow_succ' B₂ k,
        mul_apply_eq_comp, mul_apply_eq_comp]

/-- `L₁ ⊕ L₂ ∈ Lat [[B₁, 0], [0, B₂]]` for `L₁ ∈ Lat B₁` and `L₂ ∈ Lat B₂`. -/
theorem prodSub_mem_Lat {B₁ : H₁ →L[ℂ] H₁} {B₂ : H₂ →L[ℂ] H₂} {L₁ : Submodule ℂ H₁}
    {L₂ : Submodule ℂ H₂} (h₁ : L₁ ∈ Lat B₁) (h₂ : L₂ ∈ Lat B₂) :
    prodSub L₁ L₂ ∈ Lat (blockOp B₁ 0 B₂) := by
  refine ⟨?_, fun z hz => ?_⟩
  · have e : ((prodSub L₁ L₂ : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Set (WithLp 2 (H₁ × H₂))) =
        (fun z : WithLp 2 (H₁ × H₂) => z.fst) ⁻¹' (L₁ : Set H₁) ∩
          (fun z : WithLp 2 (H₁ × H₂) => z.snd) ⁻¹' (L₂ : Set H₂) := by
      ext z
      exact Iff.rfl
    rw [e]
    exact (h₁.1.preimage GraphCrit.continuous_fstLp).inter
      (h₂.1.preimage GraphCrit.continuous_sndLp)
  · have hz' : z.fst ∈ L₁ ∧ z.snd ∈ L₂ := hz
    rw [mem_prodSub, GraphCrit.blockOp_fst, GraphCrit.blockOp_snd, zero_apply, add_zero]
    exact ⟨h₁.2 _ hz'.1, h₂.2 _ hz'.2⟩

/-- For `N ∈ Lat [[B₁, 0], [0, B₂]]`, the subspace `{y : (0, y) ∈ N}` lies in `Lat B₂`. -/
theorem comap_incl₂_mem_Lat_zero (B₁ : H₁ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    {M : Submodule ℂ (WithLp 2 (H₁ × H₂))} (hM : M ∈ Lat (blockOp B₁ 0 B₂)) :
    M.comap (GraphCrit.incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap ∈ Lat B₂ := by
  refine ⟨hM.1.preimage (GraphCrit.incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂)).continuous,
    fun y hy => ?_⟩
  have h : blockOp B₁ 0 B₂ (GraphCrit.incl₂ y) = GraphCrit.incl₂ (B₂ y) := by
    rw [GraphCrit.incl₂_apply, GraphCrit.incl₂_apply, GraphCrit.blockOp_toLp, map_zero,
      zero_apply, add_zero]
  show GraphCrit.incl₂ (B₂ y) ∈ M
  rw [← h]
  exact hM.2 _ hy

end Block

section S1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `S₁ (a, s) = (A a + s x₁, 0)`. -/
theorem S1op_toLp (A : H →L[ℂ] H) (x₁ a : H) (s : ℂ) :
    S1op A x₁ (WithLp.toLp 2 (a, s)) = WithLp.toLp 2 (A a + s • x₁, (0 : ℂ)) := by
  show WithLp.toLp 2 (A a + ContinuousLinearMap.toSpanSingleton ℂ x₁ s, (0 : ℂ →L[ℂ] ℂ) s) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, zero_apply]

/-- `S₁^k (b, 0) = (A^k b, 0)`. -/
theorem S1op_pow_toLp_zero (A : H →L[ℂ] H) (x₁ b : H) :
    ∀ k : ℕ, (S1op A x₁ ^ k) (WithLp.toLp 2 (b, (0 : ℂ))) = WithLp.toLp 2 ((A ^ k) b, (0 : ℂ))
  | 0 => by rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | k + 1 => by
      rw [pow_succ' (S1op A x₁) k, mul_apply_eq_comp, S1op_pow_toLp_zero A x₁ b k, S1op_toLp,
        zero_smul, add_zero, pow_succ' A k, mul_apply_eq_comp]

/-- `S₁^{k+1} p = (A^k q, 0)`, where `S₁ p = (q, 0)`. -/
theorem S1op_pow_succ_apply (A : H →L[ℂ] H) (x₁ : H) (k : ℕ) (p : WithLp 2 (H × ℂ)) :
    (S1op A x₁ ^ (k + 1)) p = WithLp.toLp 2 ((A ^ k) (S1op A x₁ p).fst, (0 : ℂ)) := by
  have e : S1op A x₁ p = WithLp.toLp 2 ((S1op A x₁ p).fst, (0 : ℂ)) := by
    refine GraphCrit.ext_fst_snd rfl ?_
    show (0 : ℂ →L[ℂ] ℂ) p.snd = 0
    exact zero_apply _
  calc (S1op A x₁ ^ (k + 1)) p = (S1op A x₁ ^ k) (S1op A x₁ p) := by
        rw [pow_succ, mul_apply_eq_comp]
    _ = (S1op A x₁ ^ k) (WithLp.toLp 2 ((S1op A x₁ p).fst, (0 : ℂ))) :=
        congrArg (fun v => (S1op A x₁ ^ k) v) e
    _ = WithLp.toLp 2 ((A ^ k) (S1op A x₁ p).fst, (0 : ℂ)) := S1op_pow_toLp_zero A x₁ _ k

/-- **`Lat S₁ = {0, H ⊕ 0, H ⊕ ℂ}`** for transitive `A` and `x₁ ∉ ran A`. -/
theorem lat_S1 {A : H →L[ℂ] H} (hA : IsTransitive A) {x₁ : H}
    (hx₁ : x₁ ∉ LinearMap.range (A : H →ₗ[ℂ] H)) :
    Lat (S1op A x₁) = {⊥, firstSummand, ⊤} := by
  ext M
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hM
    rcases GraphCrit.mem_cases A (ContinuousLinearMap.toSpanSingleton ℂ x₁) 0 hA
        isTransitive_zero hM with h | ⟨Γ, -, hdense, -, heq, -⟩
    · exact h
    · exfalso
      -- the dense domain of `Γ` in `ℂ` contains `1`
      obtain ⟨a, ha, hda⟩ := hdense.exists_dist_lt (1 : ℂ) one_pos
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [dist_zero_right, norm_one] at hda
        exact lt_irrefl _ hda
      have h1 : (1 : ℂ) ∈ Γ.domain := by
        have h := Γ.domain.smul_mem a⁻¹ ha
        rwa [smul_eq_mul, inv_mul_cancel₀ ha0] at h
      have h0 : (0 : ℂ →L[ℂ] ℂ) ((⟨1, h1⟩ : Γ.domain) : ℂ) ∈ Γ.domain := by
        rw [zero_apply]
        exact Γ.domain.zero_mem
      have hzero : ∀ (v : ℂ) (hv : v ∈ Γ.domain), v = 0 → Γ ⟨v, hv⟩ = 0 := by
        rintro v hv rfl
        exact Γ.map_zero
      have hΓ0 := hzero _ h0 (zero_apply _)
      -- the intertwining relation at `y = 1` reads `-A (Γ 1) = x₁`
      have h := heq ⟨1, h1⟩ h0
      rw [hΓ0, zero_sub, ContinuousLinearMap.toSpanSingleton_apply] at h
      apply hx₁
      refine LinearMap.mem_range.mpr ⟨-(Γ ⟨1, h1⟩), ?_⟩
      show A (-(Γ ⟨1, h1⟩)) = x₁
      rw [map_neg, h]
      exact one_smul ℂ x₁
  · rintro (rfl | rfl | rfl)
    · exact GraphCrit.bot_mem_Lat _
    · exact GraphCrit.firstSummand_mem_Lat A (ContinuousLinearMap.toSpanSingleton ℂ x₁) 0
    · exact GraphCrit.top_mem_Lat _

end S1

end DisjointProof

end ISP
