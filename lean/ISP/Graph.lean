import ISP.Spec2

/-!
# Lemma 4.1 (graph criterion)

Let `B₁ ∈ B(H₁)` and `B₂ ∈ B(H₂)` be transitive, `X ∈ B(H₂, H₁)`, and `T = [[B₁, X], [0, B₂]]` on
`H₁ ⊕ H₂`. Then `Lat T` consists of `0`, `H₁ ⊕ 0`, `H₁ ⊕ H₂` and the graphs `{(Γ y, y)}` of the
closed operators `Γ : D(Γ) ⊆ H₂ → H₁` with dense domain, `B₂ D(Γ) ⊆ D(Γ)` and
`Γ B₂ y - B₁ Γ y = X y` for `y ∈ D(Γ)`.

Proof. Let `M ∈ Lat T`. Then `M ∩ (H₁ ⊕ 0)` is invariant, hence `0` or `H₁ ⊕ 0`, and the closure of
the projection `QM` of `M` to `H₂` is `B₂`-invariant, hence `0` or `H₂`.
* If `M ⊇ H₁ ⊕ 0`, then `M = H₁ ⊕ M₂` with `M₂ = {y : (0, y) ∈ M} ∈ Lat B₂`, so `M` is `H₁ ⊕ 0` or
  `H₁ ⊕ H₂`.
* If `M ∩ (H₁ ⊕ 0) = 0` and `QM = 0`, then `M = 0`.
* If `M ∩ (H₁ ⊕ 0) = 0` and `QM` is dense, then `M` is the graph of a closed operator `Γ` with
  `D(Γ) = QM`, and `T (Γ y, y) = (B₁ Γ y + X y, B₂ y) ∈ M` is the stated condition.
Conversely `0`, `H₁ ⊕ 0`, `H₁ ⊕ H₂` and each such graph are closed and invariant.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace GraphCrit

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem bot_mem_Lat (T : H →L[ℂ] H) : (⊥ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.bot_coe]
    exact isClosed_singleton
  · intro x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

theorem top_mem_Lat (T : H →L[ℂ] H) : (⊤ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, fun _ _ => Submodule.mem_top⟩
  rw [Submodule.top_coe]
  exact isClosed_univ

/-- The closure of an invariant subspace is closed and invariant. -/
theorem topologicalClosure_mem_Lat {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, T x ∈ M) : M.topologicalClosure ∈ Lat T := by
  refine ⟨M.isClosed_topologicalClosure, ?_⟩
  have h1 : M ≤ M.topologicalClosure.comap (T : H →ₗ[ℂ] H) := fun x hx =>
    M.le_topologicalClosure (hM x hx)
  have h2 : IsClosed ((M.topologicalClosure.comap (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    M.isClosed_topologicalClosure.preimage T.continuous
  exact fun x hx => M.topologicalClosure_minimal h1 h2 hx

theorem eq_bot_or_eq_top {T : H →L[ℂ] H} (hT : IsTransitive T)
    {M : Submodule ℂ H} (hM : M ∈ Lat T) : M = ⊥ ∨ M = ⊤ := by
  have hT' : Lat T = {⊥, ⊤} := hT
  have h : M ∈ ({⊥, ⊤} : Set (Submodule ℂ H)) := by
    rw [← hT']
    exact hM
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h

end Basic

section Block

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-! ### Coordinates on `H₁ ⊕ H₂` -/

omit [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂] in
/-- A vector of `H₁ ⊕ H₂` is determined by its two coordinates. -/
theorem ext_fst_snd {z w : WithLp 2 (H₁ × H₂)} (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) :
    z = w := by
  have h : WithLp.ofLp z = WithLp.ofLp w := Prod.ext h1 h2
  exact WithLp.ofLp_injective 2 h

theorem continuous_fstLp : Continuous (fun z : WithLp 2 (H₁ × H₂) => z.fst) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).continuous

theorem continuous_sndLp : Continuous (fun z : WithLp 2 (H₁ × H₂) => z.snd) :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).continuous

/-- `(x, y) ↦ (y, x)` is continuous from `H₁ ⊕ H₂` to `H₂ × H₁`. -/
theorem continuous_swapLp : Continuous (fun z : WithLp 2 (H₁ × H₂) => (z.snd, z.fst)) :=
  continuous_sndLp.prodMk continuous_fstLp

/-- `(y, x) ↦ (x, y)` is continuous from `H₂ × H₁` to `H₁ ⊕ H₂`. -/
theorem continuous_toLp_swap : Continuous (fun p : H₂ × H₁ => WithLp.toLp 2 (p.2, p.1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.continuous.comp continuous_swap

/-- The inclusion `x ↦ (x, 0)` of `H₁` into `H₁ ⊕ H₂`. -/
noncomputable def incl₁ : H₁ →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ H₁ H₂

/-- The inclusion `y ↦ (0, y)` of `H₂` into `H₁ ⊕ H₂`. -/
noncomputable def incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ H₁ H₂

theorem incl₁_apply (x : H₁) : (incl₁ x : WithLp 2 (H₁ × H₂)) = WithLp.toLp 2 (x, 0) := rfl

theorem incl₂_apply (y : H₂) : (incl₂ y : WithLp 2 (H₁ × H₂)) = WithLp.toLp 2 (0, y) := rfl

/-! ### The block operator, `H₁ ⊕ 0` and graphs -/

/-- First coordinate of `T (x, y) = (B₁ x + X y, B₂ y)`. -/
theorem blockOp_fst (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (z : WithLp 2 (H₁ × H₂)) : (blockOp B₁ X B₂ z).fst = B₁ z.fst + X z.snd := rfl

/-- Second coordinate of `T (x, y) = (B₁ x + X y, B₂ y)`. -/
theorem blockOp_snd (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (z : WithLp 2 (H₁ × H₂)) : (blockOp B₁ X B₂ z).snd = B₂ z.snd := rfl

theorem blockOp_toLp (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) (x : H₁) (y : H₂) :
    blockOp B₁ X B₂ (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (B₁ x + X y, B₂ y) := rfl

theorem mem_firstSummand {z : WithLp 2 (H₁ × H₂)} :
    z ∈ (firstSummand : Submodule ℂ (WithLp 2 (H₁ × H₂))) ↔ z.snd = 0 :=
  LinearMap.mem_ker

/-- `(x, y) ∈ gr(Γ)` iff `(y, x)` lies in the graph of `Γ` in `H₂ × H₁`. -/
theorem mem_grOp (Γ : H₂ →ₗ.[ℂ] H₁) {z : WithLp 2 (H₁ × H₂)} :
    z ∈ grOp Γ ↔ (z.snd, z.fst) ∈ Γ.graph := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro h
    exact ⟨(z.snd, z.fst), h, rfl⟩

theorem coe_grOp (Γ : H₂ →ₗ.[ℂ] H₁) :
    (grOp Γ : Set (WithLp 2 (H₁ × H₂))) =
      (fun z : WithLp 2 (H₁ × H₂) => (z.snd, z.fst)) ⁻¹' (Γ.graph : Set (H₂ × H₁)) := by
  ext z
  exact mem_grOp Γ

/-- The graph of a closed operator is closed. -/
theorem isClosed_grOp {Γ : H₂ →ₗ.[ℂ] H₁} (hΓ : Γ.IsClosed) :
    IsClosed (grOp Γ : Set (WithLp 2 (H₁ × H₂))) := by
  rw [coe_grOp]
  exact IsClosed.preimage continuous_swapLp hΓ

/-- The subspace `{(y, x) : (x, y) ∈ M}` of `H₂ × H₁`. -/
def swapSub (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Submodule ℂ (H₂ × H₁) :=
  M.comap ((WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.toLinearMap ∘ₗ
    (LinearEquiv.prodComm ℂ H₂ H₁).toLinearMap)

theorem mem_swapSub {M : Submodule ℂ (WithLp 2 (H₁ × H₂))} {y : H₂} {x : H₁} :
    (y, x) ∈ swapSub M ↔ WithLp.toLp 2 (x, y) ∈ M :=
  Iff.rfl

theorem isClosed_swapSub {M : Submodule ℂ (WithLp 2 (H₁ × H₂))}
    (hM : IsClosed (M : Set (WithLp 2 (H₁ × H₂)))) : IsClosed (swapSub M : Set (H₂ × H₁)) :=
  hM.preimage continuous_toLp_swap

/-! ### The converse inclusion -/

theorem firstSummand_mem_Lat (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂) :
    (firstSummand : Submodule ℂ (WithLp 2 (H₁ × H₂))) ∈ Lat (blockOp B₁ X B₂) := by
  refine ⟨?_, fun z hz => ?_⟩
  · have h : ((firstSummand : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Set (WithLp 2 (H₁ × H₂))) =
        (fun z : WithLp 2 (H₁ × H₂) => z.snd) ⁻¹' {0} := by
      ext z
      exact mem_firstSummand
    rw [h]
    exact isClosed_singleton.preimage continuous_sndLp
  · have h0 : z.snd = 0 := mem_firstSummand.1 hz
    exact mem_firstSummand.2 (by rw [blockOp_snd, h0, map_zero])

/-- Each graph of a closed operator satisfying the intertwining relation is closed and invariant. -/
theorem grOp_mem_Lat (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (Γ : H₂ →ₗ.[ℂ] H₁) (hcl : Γ.IsClosed) (hdom : ∀ y ∈ Γ.domain, B₂ y ∈ Γ.domain)
    (heq : ∀ (y : Γ.domain) (hy : B₂ y ∈ Γ.domain), Γ ⟨B₂ y, hy⟩ - B₁ (Γ y) = X y) :
    grOp Γ ∈ Lat (blockOp B₁ X B₂) := by
  refine ⟨isClosed_grOp hcl, fun z hz => ?_⟩
  have hz' : (z.snd, z.fst) ∈ Γ.graph := (mem_grOp Γ).1 hz
  have hd : z.snd ∈ Γ.domain := LinearPMap.mem_domain_of_mem_graph hz'
  have hfst : z.fst = Γ ⟨z.snd, hd⟩ := (LinearPMap.image_iff hd).2 hz'
  have hd2 : B₂ z.snd ∈ Γ.domain := hdom _ hd
  have h : Γ ⟨B₂ z.snd, hd2⟩ - B₁ (Γ ⟨z.snd, hd⟩) = X z.snd := heq ⟨z.snd, hd⟩ hd2
  have key : B₁ z.fst + X z.snd = Γ ⟨B₂ z.snd, hd2⟩ := by
    rw [hfst, ← h]
    abel
  have hmem : (B₂ z.snd, B₁ z.fst + X z.snd) ∈ Γ.graph := (LinearPMap.image_iff hd2).1 key
  exact (mem_grOp Γ).2 hmem

/-! ### The direct inclusion -/

/-- `{x : (x, 0) ∈ M}` is closed and `B₁`-invariant. -/
theorem comap_incl₁_mem_Lat (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    {M : Submodule ℂ (WithLp 2 (H₁ × H₂))} (hM : M ∈ Lat (blockOp B₁ X B₂)) :
    M.comap (incl₁ : H₁ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap ∈ Lat B₁ := by
  refine ⟨hM.1.preimage (incl₁ : H₁ →L[ℂ] WithLp 2 (H₁ × H₂)).continuous, fun x hx => ?_⟩
  have h : blockOp B₁ X B₂ (incl₁ x) = incl₁ (B₁ x) := by
    rw [incl₁_apply, incl₁_apply, blockOp_toLp]
    simp
  show incl₁ (B₁ x) ∈ M
  rw [← h]
  exact hM.2 (incl₁ x) hx

/-- The closure of the projection of `M` to `H₂` is closed and `B₂`-invariant. -/
theorem closure_map_snd_mem_Lat (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    {M : Submodule ℂ (WithLp 2 (H₁ × H₂))} (hM : M ∈ Lat (blockOp B₁ X B₂)) :
    (M.map (WithLp.sndₗ 2 ℂ H₁ H₂)).topologicalClosure ∈ Lat B₂ := by
  refine topologicalClosure_mem_Lat ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
  have h : WithLp.sndₗ 2 ℂ H₁ H₂ (blockOp B₁ X B₂ z) ∈ M.map (WithLp.sndₗ 2 ℂ H₁ H₂) :=
    Submodule.mem_map_of_mem (hM.2 z hz)
  exact h

/-- If `M ⊇ H₁ ⊕ 0`, then `{y : (0, y) ∈ M}` is closed and `B₂`-invariant. -/
theorem comap_incl₂_mem_Lat (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    {M : Submodule ℂ (WithLp 2 (H₁ × H₂))} (hM : M ∈ Lat (blockOp B₁ X B₂))
    (hall : ∀ x : H₁, WithLp.toLp 2 (x, (0 : H₂)) ∈ M) :
    M.comap (incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap ∈ Lat B₂ := by
  refine ⟨hM.1.preimage (incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂)).continuous, fun y hy => ?_⟩
  have h1 : blockOp B₁ X B₂ (incl₂ y) ∈ M := hM.2 (incl₂ y) hy
  have h2 := M.sub_mem h1 (hall (X y))
  have h3 : blockOp B₁ X B₂ (incl₂ y) - WithLp.toLp 2 (X y, (0 : H₂)) = incl₂ (B₂ y) := by
    apply ext_fst_snd
    · show B₁ 0 + X y - X y = 0
      simp
    · show B₂ y - 0 = B₂ y
      exact sub_zero _
  show incl₂ (B₂ y) ∈ M
  rw [← h3]
  exact h2

/-- If `M ⊇ H₁ ⊕ 0`, then `M` is `H₁ ⊕ 0` or `H₁ ⊕ H₂`. -/
theorem eq_firstSummand_or_eq_top (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (hB₂ : IsTransitive B₂) {M : Submodule ℂ (WithLp 2 (H₁ × H₂))}
    (hM : M ∈ Lat (blockOp B₁ X B₂)) (hall : ∀ x : H₁, WithLp.toLp 2 (x, (0 : H₂)) ∈ M) :
    M = firstSummand ∨ M = ⊤ := by
  have hz : ∀ z ∈ M, (incl₂ z.snd : WithLp 2 (H₁ × H₂)) ∈ M := by
    intro z hz
    have h := M.sub_mem hz (hall z.fst)
    have e : z - WithLp.toLp 2 (z.fst, (0 : H₂)) = incl₂ z.snd := by
      apply ext_fst_snd
      · show z.fst - z.fst = 0
        exact sub_self _
      · show z.snd - 0 = z.snd
        exact sub_zero _
    rw [← e]
    exact h
  rcases eq_bot_or_eq_top hB₂ (comap_incl₂_mem_Lat B₁ X B₂ hM hall) with h | h
  · left
    ext z
    constructor
    · intro hzM
      have h' : z.snd ∈ M.comap (incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap := hz z hzM
      rw [h, Submodule.mem_bot] at h'
      exact mem_firstSummand.2 h'
    · intro hz0
      have h0 : z.snd = 0 := mem_firstSummand.1 hz0
      have e : z = WithLp.toLp 2 (z.fst, 0) := ext_fst_snd rfl h0
      rw [e]
      exact hall _
  · right
    rw [Submodule.eq_top_iff']
    intro z
    have e : z = WithLp.toLp 2 (z.fst, 0) + incl₂ z.snd := by
      apply ext_fst_snd
      · show z.fst = z.fst + 0
        exact (add_zero _).symm
      · show z.snd = 0 + z.snd
        exact (zero_add _).symm
    have h2 : (incl₂ z.snd : WithLp 2 (H₁ × H₂)) ∈ M := Submodule.eq_top_iff'.1 h z.snd
    rw [e]
    exact M.add_mem (hall _) h2

/-- If `M ∩ (H₁ ⊕ 0) = 0` and the projection of `M` to `H₂` is `0`, then `M = 0`. -/
theorem eq_bot_of_map_snd {M : Submodule ℂ (WithLp 2 (H₁ × H₂))}
    (hnone : ∀ x : H₁, WithLp.toLp 2 (x, (0 : H₂)) ∈ M → x = 0)
    (hS : (M.map (WithLp.sndₗ 2 ℂ H₁ H₂)).topologicalClosure = ⊥) : M = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hm : WithLp.sndₗ 2 ℂ H₁ H₂ z ∈ M.map (WithLp.sndₗ 2 ℂ H₁ H₂) :=
    Submodule.mem_map_of_mem hz
  have h1 : z.snd ∈ (M.map (WithLp.sndₗ 2 ℂ H₁ H₂)).topologicalClosure :=
    Submodule.le_topologicalClosure _ hm
  rw [hS, Submodule.mem_bot] at h1
  have e : z = WithLp.toLp 2 (z.fst, 0) := ext_fst_snd rfl h1
  have h2 : z.fst = 0 := hnone z.fst (by rw [← e]; exact hz)
  exact ext_fst_snd h2 h1

/-- If `M ∩ (H₁ ⊕ 0) = 0` and the projection of `M` to `H₂` is dense, then `M` is the graph of a
closed densely defined operator satisfying the intertwining relation. -/
theorem graph_case (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    {M : Submodule ℂ (WithLp 2 (H₁ × H₂))} (hM : M ∈ Lat (blockOp B₁ X B₂))
    (hnone : ∀ x : H₁, WithLp.toLp 2 (x, (0 : H₂)) ∈ M → x = 0)
    (hS : (M.map (WithLp.sndₗ 2 ℂ H₁ H₂)).topologicalClosure = ⊤) :
    ∃ Γ : H₂ →ₗ.[ℂ] H₁, Γ.IsClosed ∧ Dense (Γ.domain : Set H₂) ∧
      (∀ y ∈ Γ.domain, B₂ y ∈ Γ.domain) ∧
      (∀ (y : Γ.domain) (hy : B₂ y ∈ Γ.domain), Γ ⟨B₂ y, hy⟩ - B₁ (Γ y) = X y) ∧
      M = grOp Γ := by
  have hg : ∀ (p : H₂ × H₁) (_ : p ∈ swapSub M) (_ : p.fst = 0), p.snd = 0 := by
    rintro ⟨y, x⟩ hp hy
    obtain rfl : y = 0 := hy
    exact hnone x hp
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : H₂ →ₗ.[ℂ] H₁, Γ.graph = swapSub M :=
    ⟨_, Submodule.toLinearPMap_graph_eq _ hg⟩
  have hmem : ∀ (y : H₂) (x : H₁), (y, x) ∈ Γ.graph ↔ WithLp.toLp 2 (x, y) ∈ M := by
    intro y x
    rw [hΓ]
    exact mem_swapSub
  have hdom : ∀ y : H₂, y ∈ Γ.domain ↔ ∃ x : H₁, WithLp.toLp 2 (x, y) ∈ M := by
    intro y
    rw [LinearPMap.mem_domain_iff]
    exact exists_congr fun x => hmem y x
  refine ⟨Γ, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Γ` is closed
    show IsClosed (Γ.graph : Set (H₂ × H₁))
    rw [hΓ]
    exact isClosed_swapSub hM.1
  · -- `D(Γ) = QM` is dense
    have hD : Γ.domain = M.map (WithLp.sndₗ 2 ℂ H₁ H₂) := by
      ext y
      rw [hdom]
      constructor
      · rintro ⟨x, hx⟩
        exact Submodule.mem_map.2 ⟨WithLp.toLp 2 (x, y), hx, rfl⟩
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
        exact ⟨z.fst, hz⟩
    rw [hD]
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 hS
  · -- `B₂ D(Γ) ⊆ D(Γ)`
    intro y hy
    rw [hdom] at hy ⊢
    obtain ⟨x, hx⟩ := hy
    exact ⟨B₁ x + X y, hM.2 (WithLp.toLp 2 (x, y)) hx⟩
  · -- `Γ B₂ y - B₁ Γ y = X y`
    intro y hy
    have h1 : WithLp.toLp 2 (Γ y, (y : H₂)) ∈ M := (hmem (y : H₂) (Γ y)).1 (Γ.mem_graph y)
    have h2 : (B₂ (y : H₂), B₁ (Γ y) + X y) ∈ Γ.graph :=
      (hmem (B₂ (y : H₂)) (B₁ (Γ y) + X y)).2 (hM.2 (WithLp.toLp 2 (Γ y, (y : H₂))) h1)
    have h3 : B₁ (Γ y) + X y = Γ ⟨B₂ y, hy⟩ := (LinearPMap.image_iff hy).2 h2
    rw [← h3]
    abel
  · -- `M = gr(Γ)`
    ext z
    exact ((mem_grOp Γ).trans (hmem z.snd z.fst)).symm

/-- The direct inclusion of the graph criterion. -/
theorem mem_cases (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (hB₁ : IsTransitive B₁) (hB₂ : IsTransitive B₂) {M : Submodule ℂ (WithLp 2 (H₁ × H₂))}
    (hM : M ∈ Lat (blockOp B₁ X B₂)) :
    (M = ⊥ ∨ M = firstSummand ∨ M = ⊤) ∨
      ∃ Γ : H₂ →ₗ.[ℂ] H₁, Γ.IsClosed ∧ Dense (Γ.domain : Set H₂) ∧
        (∀ y ∈ Γ.domain, B₂ y ∈ Γ.domain) ∧
        (∀ (y : Γ.domain) (hy : B₂ y ∈ Γ.domain), Γ ⟨B₂ y, hy⟩ - B₁ (Γ y) = X y) ∧
        M = grOp Γ := by
  rcases eq_bot_or_eq_top hB₁ (comap_incl₁_mem_Lat B₁ X B₂ hM) with h₁ | h₁
  · have hnone : ∀ x : H₁, WithLp.toLp 2 (x, (0 : H₂)) ∈ M → x = 0 := by
      intro x hx
      have h' : x ∈ M.comap (incl₁ : H₁ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap := hx
      rw [h₁, Submodule.mem_bot] at h'
      exact h'
    rcases eq_bot_or_eq_top hB₂ (closure_map_snd_mem_Lat B₁ X B₂ hM) with h₂ | h₂
    · exact Or.inl (Or.inl (eq_bot_of_map_snd hnone h₂))
    · exact Or.inr (graph_case B₁ X B₂ hM hnone h₂)
  · have hall : ∀ x : H₁, WithLp.toLp 2 (x, (0 : H₂)) ∈ M := fun x =>
      Submodule.eq_top_iff'.1 h₁ x
    rcases eq_firstSummand_or_eq_top B₁ X B₂ hB₂ hM hall with h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))

end Block

end GraphCrit

open GraphCrit in
/-- **Lemma 4.1** (graph criterion). -/
theorem lem_graph : stmt_lem_graph.{u} := by
  intro H₁ H₂ _ _ _ _ _ _ B₁ B₂ X hB₁ hB₂
  ext M
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · exact mem_cases B₁ X B₂ hB₁ hB₂
  · rintro ((rfl | rfl | rfl) | ⟨Γ, hcl, -, hdom, heq, rfl⟩)
    · exact bot_mem_Lat _
    · exact firstSummand_mem_Lat B₁ X B₂
    · exact top_mem_Lat _
    · exact grOp_mem_Lat B₁ X B₂ Γ hcl hdom heq

end ISP
