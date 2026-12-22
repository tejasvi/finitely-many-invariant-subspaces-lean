import ISP.Spec2

/-!
# Propositions 7.1 and 7.2 and Theorem 6.2

Proofs of `stmt_prop_split`, `stmt_prop_certificate` and `stmt_thm_visibility` of `ISP.Spec2`,
following the proofs in the paper.

* **Proposition 7.1** (commuting couplings split). For injective `B` and `c ≠ 1`, the operator
  `Γ = ((c - 1) B)⁻¹` on `ran B` has graph `{(y, z) : y = (c - 1) B z}`, the kernel of a bounded
  operator, so `Γ` is closed. Its graph `{(u, v) : v = (c - 1) B u}` in `H ⊕ H` is invariant
  under `[[B, I], [0, c B]]`, and it contains `(x, (c - 1) B x)` but not `(x, 0)` for `x ≠ 0`.
* **Proposition 7.2** (normalized polynomial sequences produce bounded intertwiners). The
  `(1,2)` entries of `T q(T) = q(T) T` give `B₁ Δ_q + X q(B₂) = q(B₁) X + Δ_q B₂`, where the
  diagonal entries of `q(T)` are `q(B₁)` and `q(B₂)` because the inclusion of `H₁` and the
  projection onto `H₂` intertwine `T` with `B₁` and `B₂`. Testing against vectors and passing to
  the limit gives `B₁ W = W B₂`.
* **Theorem 6.2** (visibility criterion). With `Ψ (b, c) = b + c` from `B ⊕ C` to `H`, every
  `N ∈ Lat T` pulls back to a closed invariant subspace `Ψ⁻¹(N)` of `T|_B ⊕ T|_C`, hence to one of
  the six subspaces of hypothesis (d); since `T(N) ⊆ Ψ(Ψ⁻¹(N))`, hypotheses (a)–(c) and the density of
  `A + C` determine `N`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace Sec67

/-! ### Block operators on `H₁ ⊕ H₂` -/

section Block

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem blockOp_apply (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (v : WithLp 2 (H₁ × H₂)) :
    blockOp B₁ X B₂ v = WithLp.toLp 2 (B₁ v.fst + X v.snd, B₂ v.snd) := rfl

theorem entry12_apply (S : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (y : H₂) :
    entry12 S y = (S (WithLp.toLp 2 ((0 : H₁), y))).fst := rfl

theorem mem_firstSummand {v : WithLp 2 (H₁ × H₂)} :
    v ∈ (firstSummand : Submodule ℂ (WithLp 2 (H₁ × H₂))) ↔ v.snd = 0 := Iff.rfl

theorem mem_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} {v : WithLp 2 (H₁ × H₂)} :
    v ∈ prodSub L₁ L₂ ↔ v.fst ∈ L₁ ∧ v.snd ∈ L₂ := Iff.rfl

theorem mem_grOp {Γ : H₂ →ₗ.[ℂ] H₁} {v : WithLp 2 (H₁ × H₂)} :
    v ∈ grOp Γ ↔ (v.snd, v.fst) ∈ Γ.graph := by
  unfold grOp
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro h
    exact ⟨(v.snd, v.fst), h, rfl⟩

end Block

/-! ### Proposition 7.1 -/

section Split

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `Γ = ((c - 1) B)⁻¹` with domain `ran B`, for an injective operator `B`. -/
noncomputable def splitOp (B : H →L[ℂ] H) (hB : Function.Injective B) (c : ℂ) :
    H →ₗ.[ℂ] H where
  domain := LinearMap.range (B : H →ₗ[ℂ] H)
  toFun := (c - 1)⁻¹ • (LinearEquiv.ofInjective (B : H →ₗ[ℂ] H) hB).symm.toLinearMap

theorem splitOp_apply (B : H →L[ℂ] H) (hB : Function.Injective B) (c : ℂ) (x : H)
    (hx : B x ∈ (splitOp B hB c).domain) : splitOp B hB c ⟨B x, hx⟩ = (c - 1)⁻¹ • x := by
  apply hB
  have h1 : B ((LinearEquiv.ofInjective (B : H →ₗ[ℂ] H) hB).symm ⟨B x, hx⟩) = B x :=
    LinearEquiv.ofInjective_symm_apply (f := (B : H →ₗ[ℂ] H)) (h := hB) ⟨B x, hx⟩
  change B ((c - 1)⁻¹ • (LinearEquiv.ofInjective (B : H →ₗ[ℂ] H) hB).symm ⟨B x, hx⟩) =
    B ((c - 1)⁻¹ • x)
  rw [map_smul, map_smul, h1]

theorem mem_graph_splitOp {B : H →L[ℂ] H} (hB : Function.Injective B) {c : ℂ} (hc : c ≠ 1)
    (p : H × H) : p ∈ (splitOp B hB c).graph ↔ p.1 = (c - 1) • B p.2 := by
  have hc' : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, h1, h2⟩
    obtain ⟨x, rfl⟩ :=
      LinearMap.mem_range.mp (show y ∈ LinearMap.range (B : H →ₗ[ℂ] H) from hy)
    have h3 : (c - 1)⁻¹ • x = p.2 := (splitOp_apply B hB c x hy).symm.trans h2
    rw [← h3, map_smul, smul_smul, mul_inv_cancel₀ hc', one_smul]
    exact h1.symm
  · intro h
    have hmem : B ((c - 1) • p.2) ∈ (splitOp B hB c).domain :=
      LinearMap.mem_range_self (B : H →ₗ[ℂ] H) _
    have hp1 : B ((c - 1) • p.2) = p.1 := by rw [map_smul, h]
    refine ⟨⟨B ((c - 1) • p.2), hmem⟩, hp1, ?_⟩
    rw [splitOp_apply B hB c _ hmem, smul_smul, inv_mul_cancel₀ hc', one_smul]

/-- `Γ = ((c - 1) B)⁻¹` is closed: its graph is the kernel of `(y, z) ↦ y - (c - 1) B z`. -/
theorem splitOp_isClosed {B : H →L[ℂ] H} (hB : Function.Injective B) {c : ℂ} (hc : c ≠ 1) :
    (splitOp B hB c).IsClosed := by
  have h : ((splitOp B hB c).graph : Set (H × H)) = {p : H × H | p.1 = (c - 1) • B p.2} := by
    ext p
    exact mem_graph_splitOp hB hc p
  show IsClosed ((splitOp B hB c).graph : Set (H × H))
  rw [h]
  exact isClosed_eq continuous_fst ((B.continuous.comp continuous_snd).const_smul (c - 1))

theorem mem_grOp_splitOp {B : H →L[ℂ] H} (hB : Function.Injective B) {c : ℂ} (hc : c ≠ 1)
    (v : WithLp 2 (H × H)) : v ∈ grOp (splitOp B hB c) ↔ v.snd = (c - 1) • B v.fst :=
  mem_grOp.trans (mem_graph_splitOp hB hc _)

theorem isClosed_grOp_splitOp {B : H →L[ℂ] H} (hB : Function.Injective B) {c : ℂ} (hc : c ≠ 1) :
    IsClosed ((grOp (splitOp B hB c) : Submodule ℂ (WithLp 2 (H × H))) :
      Set (WithLp 2 (H × H))) := by
  have h : ((grOp (splitOp B hB c) : Submodule ℂ (WithLp 2 (H × H))) :
      Set (WithLp 2 (H × H))) = {v | v.snd = (c - 1) • B v.fst} := by
    ext v
    exact mem_grOp_splitOp hB hc v
  rw [h]
  exact isClosed_eq (WithLp.sndL 2 ℂ H H).continuous
    ((B.continuous.comp (WithLp.fstL 2 ℂ H H).continuous).const_smul (c - 1))

end Split

/-! ### Proposition 7.2 -/

section Certificate

/-- If `f A = B f`, then `f q(A) = q(B) f` for every polynomial `q`. -/
theorem aeval_intertwine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : E →L[ℂ] F) (A : E →L[ℂ] E)
    (B : F →L[ℂ] F) (h : ∀ x, f (A x) = B (f x)) (p : Polynomial ℂ) :
    ∀ x, f (Polynomial.aeval A p x) = Polynomial.aeval B p (f x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, map_smul]
  | add p q hp hq =>
    intro x
    simp only [map_add, add_apply, hp, hq]
  | monomial n a ih =>
    intro x
    have e : Polynomial.C a * Polynomial.X ^ (n + 1) =
        Polynomial.C a * Polynomial.X ^ n * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval B), Polynomial.aeval_X,
      Polynomial.aeval_X, mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The `(2,2)` entry of `q([[B₁, X], [0, B₂]])` is `q(B₂)` (and its `(2,1)` entry is `0`). -/
theorem aeval_blockOp_snd (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (p : Polynomial ℂ) (v : WithLp 2 (H₁ × H₂)) :
    (Polynomial.aeval (blockOp B₁ X B₂) p v).snd = Polynomial.aeval B₂ p v.snd :=
  aeval_intertwine (WithLp.sndL 2 ℂ H₁ H₂) (blockOp B₁ X B₂) B₂ (fun _ => rfl) p v

/-- The first column of `q([[B₁, X], [0, B₂]])` is `(q(B₁), 0)`. -/
theorem aeval_blockOp_inl (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (p : Polynomial ℂ) (x : H₁) :
    Polynomial.aeval (blockOp B₁ X B₂) p (WithLp.toLp 2 (x, (0 : H₂))) =
      WithLp.toLp 2 (Polynomial.aeval B₁ p x, (0 : H₂)) := by
  let ι : H₁ →L[ℂ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ H₁ H₂
  have hι : ∀ a, ι a = WithLp.toLp 2 (a, (0 : H₂)) := fun _ => rfl
  have h : ∀ a, ι (B₁ a) = blockOp B₁ X B₂ (ι a) := by
    intro a
    rw [hι, hι, blockOp_apply]
    simp
  have h2 := aeval_intertwine ι B₁ (blockOp B₁ X B₂) h p x
  rw [hι, hι] at h2
  exact h2.symm

/-- Comparison of the `(1,2)` entries of `T q(T) = q(T) T` for `T = [[B₁, X], [0, B₂]]`:
`B₁ Δ_q + X q(B₂) = q(B₁) X + Δ_q B₂`. -/
theorem entry12_aeval (B₁ : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (B₂ : H₂ →L[ℂ] H₂)
    (p : Polynomial ℂ) (y : H₂) :
    B₁ (entry12 (Polynomial.aeval (blockOp B₁ X B₂) p) y) + X (Polynomial.aeval B₂ p y) =
      Polynomial.aeval B₁ p (X y) + entry12 (Polynomial.aeval (blockOp B₁ X B₂) p) (B₂ y) := by
  have hcomm : blockOp B₁ X B₂ * Polynomial.aeval (blockOp B₁ X B₂) p =
      Polynomial.aeval (blockOp B₁ X B₂) p * blockOp B₁ X B₂ := by
    have h1 : Polynomial.aeval (blockOp B₁ X B₂) (Polynomial.X * p) =
        Polynomial.aeval (blockOp B₁ X B₂) (p * Polynomial.X) := by
      rw [mul_comm]
    rwa [map_mul, map_mul, Polynomial.aeval_X] at h1
  have h2 := congrArg (fun S => (S (WithLp.toLp 2 ((0 : H₁), y))).fst) hcomm
  simp only [mul_apply_eq_comp] at h2
  have h3 : blockOp B₁ X B₂ (WithLp.toLp 2 ((0 : H₁), y)) =
      WithLp.toLp 2 (X y, (0 : H₂)) + WithLp.toLp 2 ((0 : H₁), B₂ y) := by
    rw [blockOp_apply, ← WithLp.toLp_add]
    simp
  rw [h3, map_add, aeval_blockOp_inl, blockOp_apply] at h2
  simp only [WithLp.toLp_fst, WithLp.add_fst, aeval_blockOp_snd, WithLp.toLp_snd] at h2
  rw [entry12_apply, entry12_apply]
  exact h2

end Certificate

/-! ### Theorem 6.2 -/

section Visibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem bot_mem_Lat' (T : H →L[ℂ] H) : (⊥ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.bot_coe]
    exact isClosed_singleton
  · intro x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

theorem top_mem_Lat' (T : H →L[ℂ] H) : (⊤ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, fun _ _ => Submodule.mem_top⟩
  rw [Submodule.top_coe]
  exact isClosed_univ

theorem hasOrthogonalProjection_of_isClosed' [CompleteSpace H] {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) : K.HasOrthogonalProjection :=
  have : CompleteSpace K := hK.completeSpace_coe
  inferInstance

/-- On an invariant subspace the compression is the restriction. -/
theorem compression_coe_of_mem {T : H →L[ℂ] H} {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hK : ∀ x ∈ K, T x ∈ K) (x : K) : (compression T K x : H) = T x := by
  have h : compression T K x = ⟨T x, hK x x.2⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) ⟨T x, hK x x.2⟩
  exact congrArg Subtype.val h

theorem mem_of_comap_eq {T : H →L[ℂ] H} {K : Submodule ℂ H}
    (hK : K.comap (T : H →ₗ[ℂ] H) = K) {n : H} (h : T n ∈ K) : n ∈ K := by
  rw [← hK]
  exact Submodule.mem_comap.mpr h

theorem eq_top_of_dense_le {N M : Submodule ℂ H} (hN : IsClosed (N : Set H))
    (hM : Dense (M : Set H)) (h : M ≤ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h1 : closure (M : Set H) ⊆ N := closure_minimal (SetLike.coe_subset_coe.mpr h) hN
  rw [hM.closure_eq] at h1
  exact h1 (Set.mem_univ x)

/-- The map `Ψ (b, c) = b + c` from `B ⊕ C` to `H`. -/
noncomputable def sumMap (B C : Submodule ℂ H) : WithLp 2 (↥B × ↥C) →L[ℂ] H :=
  (B.subtypeL ∘L ContinuousLinearMap.fst ℂ ↥B ↥C +
      C.subtypeL ∘L ContinuousLinearMap.snd ℂ ↥B ↥C) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ↥B ↥C).toContinuousLinearMap

theorem sumMap_apply (B C : Submodule ℂ H) (v : WithLp 2 (↥B × ↥C)) :
    sumMap B C v = (v.fst : H) + (v.snd : H) := rfl

/-- The case analysis of Theorem 6.2: every `N ∈ Lat T` is one of `0, A, B, C, H`. -/
theorem visibility_lat (T : H →L[ℂ] H) (A B C : Submodule ℂ H)
    (hB : B ∈ Lat T) (hC : C ∈ Lat T) (hAB : A ≤ B)
    (hdense : Dense ((A ⊔ C : Submodule ℂ H) : Set H))
    (hker : LinearMap.ker (T : H →ₗ[ℂ] H) = ⊥) (hran : LinearMap.range (T : H →ₗ[ℂ] H) ≤ B ⊔ C)
    (hTB : B.comap (T : H →ₗ[ℂ] H) = B) (hTC : C.comap (T : H →ₗ[ℂ] H) = C)
    [B.HasOrthogonalProjection] [C.HasOrthogonalProjection]
    (hd : Lat (blockOp (compression T B) 0 (compression T C)) =
      {L | ∃ L₁ ∈ ({⊥, A.comap B.subtype, ⊤} : Set (Submodule ℂ B)),
        ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ C)), L = prodSub L₁ L₂})
    (N : Submodule ℂ H) (hN : N ∈ Lat T) : N = ⊥ ∨ N = A ∨ N = B ∨ N = C ∨ N = ⊤ := by
  -- `Ψ⁻¹(N)` is a closed invariant subspace of `T|_B ⊕ T|_C`.
  have hLmem : N.comap (sumMap B C : WithLp 2 (↥B × ↥C) →ₗ[ℂ] H) ∈
      Lat (blockOp (compression T B) 0 (compression T C)) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.comap_coe]
      exact hN.1.preimage (sumMap B C).continuous
    · intro v hv
      rw [Submodule.mem_comap] at hv ⊢
      have h1 : sumMap B C (blockOp (compression T B) 0 (compression T C) v) =
          T (sumMap B C v) := by
        simp only [sumMap_apply, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply,
          add_zero, compression_coe_of_mem hB.2, compression_coe_of_mem hC.2, map_add]
      rw [ContinuousLinearMap.coe_coe, h1]
      exact hN.2 _ hv
  rw [hd, Set.mem_ofPred_eq] at hLmem
  obtain ⟨L₁, hL₁, L₂, hL₂, hLeq⟩ := hLmem
  have key : ∀ (b : B) (c : C), (b : H) + (c : H) ∈ N ↔ b ∈ L₁ ∧ c ∈ L₂ := by
    intro b c
    have h1 : WithLp.toLp 2 (b, c) ∈ N.comap (sumMap B C : WithLp 2 (↥B × ↥C) →ₗ[ℂ] H) ↔
        (b : H) + (c : H) ∈ N := Iff.rfl
    have h2 : WithLp.toLp 2 (b, c) ∈ prodSub L₁ L₂ ↔ b ∈ L₁ ∧ c ∈ L₂ := Iff.rfl
    rw [← h1, hLeq]
    exact h2
  -- Hypothesis (b): `T(N) ⊆ Ψ(Ψ⁻¹(N))`.
  have hTN : ∀ n ∈ N, ∃ (b : B) (c : C), T n = (b : H) + (c : H) ∧ b ∈ L₁ ∧ c ∈ L₂ := by
    intro n hn
    have hmem : T n ∈ B ⊔ C := hran (LinearMap.mem_range_self (T : H →ₗ[ℂ] H) n)
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hmem
    refine ⟨⟨b, hb⟩, ⟨c, hc⟩, hbc.symm, (key ⟨b, hb⟩ ⟨c, hc⟩).mp ?_⟩
    show b + c ∈ N
    rw [hbc]
    exact hN.2 n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL₁ hL₂
  rcases hL₁ with rfl | rfl | rfl <;> rcases hL₂ with rfl | rfl
  · -- `Ψ⁻¹(N) = 0`: then `T(N) = 0`, so `N = 0`.
    left
    rw [Submodule.eq_bot_iff]
    intro n hn
    obtain ⟨b, c, hbc, hb, hc⟩ := hTN n hn
    rw [Submodule.mem_bot] at hb hc
    subst hb
    subst hc
    have h0 : T n = 0 := by simpa using hbc
    have h2 : n ∈ LinearMap.ker (T : H →ₗ[ℂ] H) := LinearMap.mem_ker.mpr h0
    rw [hker, Submodule.mem_bot] at h2
    exact h2
  · -- `Ψ⁻¹(N) = 0 ⊕ C`: then `T(N) ⊆ C`, so `N = C`.
    right; right; right; left
    apply le_antisymm
    · intro n hn
      obtain ⟨b, c, hbc, hb, -⟩ := hTN n hn
      rw [Submodule.mem_bot] at hb
      subst hb
      have h0 : T n = c := by simpa using hbc
      exact mem_of_comap_eq hTC (by rw [h0]; exact c.2)
    · intro c hc
      have h1 := (key 0 ⟨c, hc⟩).mpr ⟨Submodule.zero_mem _, Submodule.mem_top⟩
      simpa using h1
  · -- `Ψ⁻¹(N) = A ⊕ 0`: then `T(N) ⊆ B`, so `N ⊆ B` and `N = A`.
    right; left
    apply le_antisymm
    · intro n hn
      obtain ⟨b, c, hbc, -, hc⟩ := hTN n hn
      rw [Submodule.mem_bot] at hc
      subst hc
      have h0 : T n = b := by simpa using hbc
      have hnB : n ∈ B := mem_of_comap_eq hTB (by rw [h0]; exact b.2)
      have h1 := (key ⟨n, hnB⟩ 0).mp (by simpa using hn)
      exact h1.1
    · intro a ha
      have h1 := (key ⟨a, hAB ha⟩ 0).mpr ⟨ha, Submodule.zero_mem _⟩
      simpa using h1
  · -- `Ψ⁻¹(N) = A ⊕ C`: then `N ⊇ A + C`, which is dense, so `N = H`.
    right; right; right; right
    apply eq_top_of_dense_le hN.1 hdense
    rw [sup_le_iff]
    constructor
    · intro a ha
      have h1 := (key ⟨a, hAB ha⟩ 0).mpr ⟨ha, Submodule.mem_top⟩
      simpa using h1
    · intro c hc
      have h1 := (key 0 ⟨c, hc⟩).mpr ⟨Submodule.zero_mem _, Submodule.mem_top⟩
      simpa using h1
  · -- `Ψ⁻¹(N) = B ⊕ 0`: then `T(N) ⊆ B`, so `N = B`.
    right; right; left
    apply le_antisymm
    · intro n hn
      obtain ⟨b, c, hbc, -, hc⟩ := hTN n hn
      rw [Submodule.mem_bot] at hc
      subst hc
      have h0 : T n = b := by simpa using hbc
      exact mem_of_comap_eq hTB (by rw [h0]; exact b.2)
    · intro b hb
      have h1 := (key ⟨b, hb⟩ 0).mpr ⟨Submodule.mem_top, Submodule.zero_mem _⟩
      simpa using h1
  · -- `Ψ⁻¹(N) = B ⊕ C`: then `N ⊇ A + C`, so `N = H`.
    right; right; right; right
    apply eq_top_of_dense_le hN.1 hdense
    rw [sup_le_iff]
    constructor
    · intro a ha
      have h1 := (key ⟨a, hAB ha⟩ 0).mpr ⟨Submodule.mem_top, Submodule.mem_top⟩
      simpa using h1
    · intro c hc
      have h1 := (key 0 ⟨c, hc⟩).mpr ⟨Submodule.zero_mem _, Submodule.mem_top⟩
      simpa using h1

theorem visibility [CompleteSpace H] (T : H →L[ℂ] H) (A B C : Submodule ℂ H)
    (hA : A ∈ Lat T) (hB : B ∈ Lat T) (hC : C ∈ Lat T) (hAB : A < B) (hBC : B ⊓ C = ⊥)
    (hdense : Dense ((A ⊔ C : Submodule ℂ H) : Set H))
    (hker : LinearMap.ker (T : H →ₗ[ℂ] H) = ⊥) (hran : LinearMap.range (T : H →ₗ[ℂ] H) ≤ B ⊔ C)
    (hTB : B.comap (T : H →ₗ[ℂ] H) = B) (hTC : C.comap (T : H →ₗ[ℂ] H) = C)
    (hd : ∀ [B.HasOrthogonalProjection] [C.HasOrthogonalProjection],
      Lat (blockOp (compression T B) 0 (compression T C)) =
        {L | ∃ L₁ ∈ ({⊥, A.comap B.subtype, ⊤} : Set (Submodule ℂ B)),
          ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ C)), L = prodSub L₁ L₂}) :
    IsPentagon T A B C := by
  have : B.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed' hB.1
  have : C.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed' hC.1
  have hLat : Lat T = {⊥, A, B, C, ⊤} := by
    ext N
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hN
      exact visibility_lat T A B C hB hC hAB.le hdense hker hran hTB hTC hd N hN
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact bot_mem_Lat' T
      · exact hA
      · exact hB
      · exact hC
      · exact top_mem_Lat' T
  have hAle : A ≤ B := hAB.le
  have hCbot : C ≤ B → C = ⊥ := fun h => by
    rw [eq_bot_iff, ← hBC]
    exact le_inf h le_rfl
  have hAtop : C = ⊥ → A = ⊤ := fun h =>
    eq_top_of_dense_le hA.1 hdense (le_of_eq (by rw [h, sup_bot_eq]))
  refine ⟨hLat, hAB, ?_, ?_, ?_, ?_⟩
  · -- `A ⊄ C`: otherwise `A = 0`, so `C` is dense and closed, `C = H` and `B = B ∩ C = 0`.
    intro h
    have hA0 : A = ⊥ := by
      rw [eq_bot_iff, ← hBC]
      exact le_inf hAle h
    have hCtop : C = ⊤ := eq_top_of_dense_le hC.1 hdense (le_of_eq (by rw [hA0, bot_sup_eq]))
    have hB0 : B = ⊥ := by rw [← hBC, hCtop, inf_top_eq]
    rw [hB0] at hAB
    exact not_lt_bot hAB
  · -- `C ⊄ A`: otherwise `C ⊆ B ∩ C = 0`, so `A` is dense and closed and `A = H`.
    intro h
    have hA' := hAtop (hCbot (h.trans hAle))
    rw [hA'] at hAB
    exact not_top_lt hAB
  · -- `B ⊄ C`: otherwise `B = B ∩ C = 0`.
    intro h
    have hB0 : B = ⊥ := by
      rw [eq_bot_iff, ← hBC]
      exact le_inf le_rfl h
    rw [hB0] at hAB
    exact not_lt_bot hAB
  · -- `C ⊄ B`: otherwise `C = 0` and `A = H`.
    intro h
    have hA' := hAtop (hCbot h)
    rw [hA'] at hAB
    exact not_top_lt hAB

end Visibility

end Sec67

/-- **Proposition 7.1** (commuting couplings split). -/
theorem prop_split : stmt_prop_split.{u} := by
  intro H _ _ _ _ B c hB _ hc1
  have hc' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hBx₀ : B x₀ ≠ 0 := fun h => hx₀ (hB (by rw [h, map_zero]))
  have hw : WithLp.toLp 2 (x₀, (0 : H)) ∉ grOp (Sec67.splitOp B hB c) := by
    rw [Sec67.mem_grOp_splitOp hB hc1]
    intro h
    exact smul_ne_zero hc' hBx₀ h.symm
  refine ⟨Sec67.splitOp B hB c, rfl, fun x hx => Sec67.splitOp_apply B hB c x hx,
    Sec67.splitOp_isClosed hB hc1, ?_, ?_, ⟨Sec67.isClosed_grOp_splitOp hB hc1, ?_⟩, ?_, ?_, ?_⟩
  · -- `c B (ran B) ⊆ ran B`
    intro y _
    show (c • B) y ∈ LinearMap.range (B : H →ₗ[ℂ] H)
    exact LinearMap.mem_range.mpr
      ⟨c • y, by simp only [ContinuousLinearMap.coe_coe, map_smul, smul_apply]⟩
  · -- `Γ (c B y) - B Γ y = y`
    intro y hcy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp
      (show (y : H) ∈ LinearMap.range (B : H →ₗ[ℂ] H) from y.2)
    have hx' : B x = (y : H) := hx
    have e1 : Sec67.splitOp B hB c ⟨(c • B) y, hcy⟩ = (c - 1)⁻¹ • (c • (y : H)) := by
      have hmem : B (c • (y : H)) ∈ (Sec67.splitOp B hB c).domain :=
        LinearMap.mem_range_self (B : H →ₗ[ℂ] H) _
      have h2 : (⟨(c • B) y, hcy⟩ : (Sec67.splitOp B hB c).domain) =
          ⟨B (c • (y : H)), hmem⟩ := by
        apply Subtype.ext
        show (c • B) (y : H) = B (c • (y : H))
        rw [smul_apply, map_smul]
      rw [h2, Sec67.splitOp_apply B hB c _ hmem]
    have e2 : Sec67.splitOp B hB c y = (c - 1)⁻¹ • x := by
      have hmem : B x ∈ (Sec67.splitOp B hB c).domain :=
        LinearMap.mem_range_self (B : H →ₗ[ℂ] H) _
      have h2 : y = ⟨B x, hmem⟩ := Subtype.ext hx'.symm
      rw [h2, Sec67.splitOp_apply B hB c _ hmem]
    rw [e1, e2, map_smul, hx', ← smul_sub,
      show c • (y : H) - (y : H) = (c - 1) • (y : H) by rw [sub_smul, one_smul],
      smul_smul, inv_mul_cancel₀ hc', one_smul]
  · -- invariance of the graph
    intro v hv
    rw [Sec67.mem_grOp_splitOp hB hc1] at hv ⊢
    rw [Sec67.blockOp_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, ContinuousLinearMap.id_apply, smul_apply,
      map_add, smul_add]
    have h1 : (c - 1) • B (B v.fst) = B v.snd := by rw [hv, map_smul]
    rw [h1, sub_smul, one_smul]
    abel
  · -- the graph is not `0`
    intro h
    have hv : WithLp.toLp 2 (x₀, (c - 1) • B x₀) ∈ grOp (Sec67.splitOp B hB c) :=
      (Sec67.mem_grOp_splitOp hB hc1 _).mpr rfl
    rw [h, Submodule.mem_bot] at hv
    exact hx₀ (by simpa using congrArg WithLp.fst hv)
  · -- the graph is not `H ⊕ 0`
    intro h
    apply hw
    rw [h]
    exact Sec67.mem_firstSummand.mpr rfl
  · -- the graph is not `H ⊕ H`
    intro h
    apply hw
    rw [h]
    exact Submodule.mem_top

/-- **Proposition 7.2** (normalized polynomial sequences produce bounded intertwiners). -/
theorem prop_certificate : stmt_prop_certificate.{u} := by
  intro H₁ H₂ _ _ _ _ _ _ B₁ B₂ X q W h1 h2 h3
  ext y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine ext_inner_right ℂ (fun x => ?_)
  have ha := h3 y (ContinuousLinearMap.adjoint B₁ x)
  simp only [ContinuousLinearMap.adjoint_inner_right] at ha
  have hb := h3 (B₂ y) x
  have h4 : Filter.Tendsto
      (fun k => Polynomial.aeval B₁ (q k) (X y) - X (Polynomial.aeval B₂ (q k) y))
      Filter.atTop (nhds 0) := by
    have h5 := (h1 (X y)).sub ((X.continuous.tendsto 0).comp (h2 y))
    simpa using h5
  have hd : Filter.Tendsto
      (fun k => ⟪Polynomial.aeval B₁ (q k) (X y) - X (Polynomial.aeval B₂ (q k) y), x⟫_ℂ)
      Filter.atTop (nhds 0) := by
    have h6 : Filter.Tendsto
        (fun k => ⟪Polynomial.aeval B₁ (q k) (X y) - X (Polynomial.aeval B₂ (q k) y), x⟫_ℂ)
        Filter.atTop (nhds ⟪(0 : H₁), x⟫_ℂ) :=
      h4.inner tendsto_const_nhds
    rwa [inner_zero_left] at h6
  have heq : ∀ k, ⟪entry12 (Polynomial.aeval (blockOp B₁ X B₂) (q k)) (B₂ y), x⟫_ℂ +
      ⟪Polynomial.aeval B₁ (q k) (X y) - X (Polynomial.aeval B₂ (q k) y), x⟫_ℂ =
      ⟪B₁ (entry12 (Polynomial.aeval (blockOp B₁ X B₂) (q k)) y), x⟫_ℂ := by
    intro k
    rw [← inner_add_left, eq_sub_of_add_eq (Sec67.entry12_aeval B₁ X B₂ (q k) y)]
    congr 1
    abel
  have hlim := (hb.add hd).congr heq
  rw [add_zero] at hlim
  exact tendsto_nhds_unique ha hlim

/-- **Theorem 6.2** (visibility criterion). -/
theorem thm_visibility : stmt_thm_visibility.{u} := by
  intro H _ _ _ T A B C hA hB hC hAB hBC hdense hker hran hTB hTC hd
  exact Sec67.visibility T A B C hA hB hC hAB hBC hdense hker hran hTB hTC hd

end ISP
