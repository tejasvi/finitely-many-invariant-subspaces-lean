import ISP.Spec

/-!
# Lemma 2.1 and Theorem C (= Proposition 6.1; LaTeX label `thmD`)

Proofs of `stmt_lem_gaps_a`, `stmt_lem_gaps_b`, `stmt_thmD` and `stmt_thmD_fin` of `ISP.Spec`,
following the proofs of Lemma 2.1 and Proposition 6.1 of the paper.
-/

namespace ISP

open scoped InnerProductSpace

universe u

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Basic facts about `Lat` -/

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

theorem isClosed_inf {M N : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hN : IsClosed (N : Set H)) : IsClosed ((M ⊓ N : Submodule ℂ H) : Set H) := by
  rw [Submodule.coe_inf]
  exact hM.inter hN

theorem inf_mem_Lat {T : H →L[ℂ] H} {M N : Submodule ℂ H} (hM : M ∈ Lat T) (hN : N ∈ Lat T) :
    M ⊓ N ∈ Lat T := by
  refine ⟨isClosed_inf hM.1 hN.1, fun x hx => ?_⟩
  rw [Submodule.mem_inf] at hx ⊢
  exact ⟨hM.2 x hx.1, hN.2 x hx.2⟩

theorem sup_invariant {T : H →L[ℂ] H} {M N : Submodule ℂ H} (hM : M ∈ Lat T) (hN : N ∈ Lat T) :
    ∀ x ∈ M ⊔ N, T x ∈ M ⊔ N := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (hM.2 y hy) (hN.2 z hz)

/-- The closure of an invariant subspace lies in `Lat T`. -/
theorem topologicalClosure_mem_Lat {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, T x ∈ M) : M.topologicalClosure ∈ Lat T := by
  refine ⟨M.isClosed_topologicalClosure, ?_⟩
  have h1 : M ≤ M.topologicalClosure.comap (T : H →ₗ[ℂ] H) := fun x hx =>
    M.le_topologicalClosure (hM x hx)
  have h2 : IsClosed ((M.topologicalClosure.comap (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    M.isClosed_topologicalClosure.preimage T.continuous
  exact fun x hx => M.topologicalClosure_minimal h1 h2 hx

/-- An eigenvector spans a closed invariant line. -/
theorem span_singleton_mem_Lat {T : H →L[ℂ] H} {μ : ℂ} {x : H} (hx : T x = μ • x) :
    (ℂ ∙ x) ∈ Lat T := by
  refine ⟨Submodule.closed_of_finiteDimensional _, ?_⟩
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul, hx, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

theorem IsTransitive.eq_bot_or_eq_top {T : H →L[ℂ] H} (hT : IsTransitive T)
    {M : Submodule ℂ H} (hM : M ∈ Lat T) : M = ⊥ ∨ M = ⊤ := by
  have hT' : Lat T = {⊥, ⊤} := hT
  have h : M ∈ ({⊥, ⊤} : Set (Submodule ℂ H)) := by
    rw [← hT']
    exact hM
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h

theorem isTransitive_iff {T : H →L[ℂ] H} :
    IsTransitive T ↔ ∀ M ∈ Lat T, M = ⊥ ∨ M = ⊤ := by
  constructor
  · intro hT M hM
    exact hT.eq_bot_or_eq_top hM
  · intro h
    show Lat T = {⊥, ⊤}
    ext M
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact h M
    · rintro (rfl | rfl)
      · exact bot_mem_Lat T
      · exact top_mem_Lat T

/-- For a transitive operator, an eigenvector spans the whole space. -/
theorem IsTransitive.span_eq_top_of_eigen {T : H →L[ℂ] H} (hT : IsTransitive T) {μ : ℂ}
    {x : H} (hx0 : x ≠ 0) (hx : T x = μ • x) : (ℂ ∙ x) = ⊤ :=
  (hT.eq_bot_or_eq_top (span_singleton_mem_Lat hx)).resolve_left
    (fun h => hx0 (Submodule.span_singleton_eq_bot.mp h))

theorem span_singleton_ne_top_of_two_le_rank (h2 : 2 ≤ Module.rank ℂ H) (x : H) :
    (ℂ ∙ x) ≠ ⊤ := by
  intro h
  have h1 : Module.rank ℂ (ℂ ∙ x) ≤ 1 := by
    have := rank_span_le (R := ℂ) ({x} : Set H)
    rwa [Cardinal.mk_singleton] at this
  rw [h, rank_top] at h1
  exact absurd (lt_of_lt_of_le Cardinal.one_lt_two (h2.trans h1)) (lt_irrefl 1)

/-- A transitive operator on a nonzero space: the space is separable, being the closed span of
the orbit of a nonzero vector. -/
theorem IsTransitive.separableSpace {T : H →L[ℂ] H} (hT : IsTransitive T) {x : H}
    (hx : x ≠ 0) : TopologicalSpace.SeparableSpace H := by
  have hSinv : Set.range (fun k : ℕ => (T ^ k) x) ⊆
      ((Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) x)).comap (T : H →ₗ[ℂ] H) :
        Submodule ℂ H) := by
    rintro _ ⟨k, rfl⟩
    show T ((T ^ k) x) ∈ Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) x)
    apply Submodule.subset_span
    refine ⟨k + 1, ?_⟩
    show (T ^ (k + 1)) x = T ((T ^ k) x)
    rw [pow_succ', mul_apply_eq_comp]
  have hinv : ∀ y ∈ Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) x),
      T y ∈ Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) x) :=
    fun y hy => Submodule.span_le.mpr hSinv hy
  have hxK : x ∈ (Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) x)).topologicalClosure := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨0, ?_⟩
    show (T ^ 0) x = x
    rw [pow_zero, one_apply_eq_self]
  rcases hT.eq_bot_or_eq_top (topologicalClosure_mem_Lat hinv) with h | h
  · rw [h, Submodule.mem_bot] at hxK
    exact absurd hxK hx
  · have hsep : TopologicalSpace.IsSeparable
        ((Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) x)).topologicalClosure : Set H) := by
      rw [Submodule.topologicalClosure_coe]
      exact (Set.countable_range _).isSeparable.span.closure
    rw [h, Submodule.top_coe] at hsep
    exact TopologicalSpace.isSeparable_univ_iff.mp hsep

/-- A transitive operator on a finite-dimensional nonzero space: the dimension is one
(an eigenvector exists since `ℂ` is algebraically closed). -/
theorem IsTransitive.finrank_eq_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {S : V →L[ℂ] V} (hS : IsTransitive S) :
    Module.finrank ℂ V = 1 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (S : Module.End ℂ V)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hSv : S v = c • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  rw [← finrank_top ℂ V, ← hS.span_eq_top_of_eigen hv0 hSv, finrank_span_singleton hv0]

theorem compression_apply (T : H →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (x : K) : compression T K x = K.orthogonalProjectionOnto (T x) := rfl

theorem IsPentagon.mem_Lat_iff {T : H →L[ℂ] H} {A B C : Submodule ℂ H}
    (hP : IsPentagon T A B C) {L : Submodule ℂ H} :
    L ∈ Lat T ↔ L = ⊥ ∨ L = A ∨ L = B ∨ L = C ∨ L = ⊤ := by
  rw [hP.1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

theorem IsPentagon.mem_Lat {T : H →L[ℂ] H} {A B C : Submodule ℂ H}
    (hP : IsPentagon T A B C) : A ∈ Lat T ∧ B ∈ Lat T ∧ C ∈ Lat T :=
  ⟨hP.mem_Lat_iff.mpr (Or.inr (Or.inl rfl)), hP.mem_Lat_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
    hP.mem_Lat_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

section Complete

variable [CompleteSpace H]

theorem hasOrthogonalProjection_of_isClosed {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) :
    K.HasOrthogonalProjection :=
  have : CompleteSpace K := hK.completeSpace_coe
  inferInstance

/-! ### Lemma 2.1(a) -/

theorem gaps_a {T : H →L[ℂ] H} (hT : IsTransitive T) (h2 : 2 ≤ Module.rank ℂ H) :
    Function.Injective T ∧ Dense (Set.range T) ∧
      (∀ (μ : ℂ) (x : H), T x = μ • x → x = 0) ∧
      (∀ (μ : ℂ) (x : H), (ContinuousLinearMap.adjoint T) x = μ • x → x = 0) ∧
      TopologicalSpace.SeparableSpace H := by
  have heig : ∀ (μ : ℂ) (x : H), T x = μ • x → x = 0 := by
    intro μ x hx
    by_contra hx0
    exact span_singleton_ne_top_of_two_le_rank h2 x (hT.span_eq_top_of_eigen hx0 hx)
  obtain ⟨x0, hx0⟩ : ∃ x : H, x ≠ 0 := by
    by_contra hcon
    apply span_singleton_ne_top_of_two_le_rank h2 (0 : H)
    rw [Submodule.eq_top_iff']
    intro y
    have hy : y = 0 := by
      by_contra hy
      exact hcon ⟨y, hy⟩
    rw [hy]
    exact Submodule.zero_mem _
  refine ⟨?_, ?_, heig, ?_, hT.separableSpace hx0⟩
  · -- injective
    intro x y hxy
    have h : T (x - y) = (0 : ℂ) • (x - y) := by
      rw [map_sub, hxy, sub_self, zero_smul]
    exact sub_eq_zero.mp (heig 0 _ h)
  · -- dense range
    have hR : ∀ y ∈ LinearMap.range (T : H →ₗ[ℂ] H), T y ∈ LinearMap.range (T : H →ₗ[ℂ] H) :=
      fun y _ => LinearMap.mem_range_self (T : H →ₗ[ℂ] H) y
    rcases hT.eq_bot_or_eq_top (topologicalClosure_mem_Lat hR) with h | h
    · exfalso
      apply hx0
      apply heig 0 x0
      have hmem : T x0 ∈ (LinearMap.range (T : H →ₗ[ℂ] H)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self (T : H →ₗ[ℂ] H) x0)
      rw [h, Submodule.mem_bot] at hmem
      rw [hmem, zero_smul]
    · have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr h
      rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hd
  · -- the adjoint has no eigenvectors
    intro μ x hx
    by_contra hx0'
    have hL : (ℂ ∙ x)ᗮ ∈ Lat T := by
      refine ⟨Submodule.isClosed_orthogonal _, ?_⟩
      intro y hy
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
      rw [← ContinuousLinearMap.adjoint_inner_left, hx, inner_smul_left, hy, mul_zero]
    have : CompleteSpace (ℂ ∙ x) := FiniteDimensional.complete ℂ _
    rcases hT.eq_bot_or_eq_top hL with h | h
    · rw [Submodule.orthogonal_eq_bot_iff] at h
      exact span_singleton_ne_top_of_two_le_rank h2 x h
    · have hxx : x ∈ (ℂ ∙ x)ᗮ := by
        rw [h]
        exact Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hxx
      exact hx0' hxx

/-! ### Lemma 2.1(b) -/

/-- The compression of `T` to a gap is transitive (`L ↦ L ⊖ M` identifies `[M, N]` with the
lattice of the compression). -/
theorem gaps_b_transitive {T : H →L[ℂ] H} {M N K : Submodule ℂ H} (hcov : IsCoverIn T M N)
    (hK : K = N ⊓ Mᗮ) [K.HasOrthogonalProjection] : IsTransitive (compression T K) := by
  subst hK
  obtain ⟨hM, hN, hMN, hcov⟩ := hcov
  have : M.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hM.1
  have hMK : M ≤ (N ⊓ Mᗮ)ᗮ :=
    M.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le inf_le_right)
  have hPM : ∀ m ∈ M, (N ⊓ Mᗮ).orthogonalProjectionOnto m = 0 := fun m hm =>
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (hMK hm)
  have hdec : ∀ h ∈ N, h - ((N ⊓ Mᗮ).orthogonalProjectionOnto h : H) ∈ M := by
    intro h hh
    have hm : M.starProjection h ∈ M := M.starProjection_apply_mem h
    have hk : h - M.starProjection h ∈ N ⊓ Mᗮ :=
      Submodule.mem_inf.mpr
        ⟨N.sub_mem hh (hMN.le hm), Submodule.sub_starProjection_mem_orthogonal h⟩
    have e1 : ((N ⊓ Mᗮ).orthogonalProjectionOnto h : H) = h - M.starProjection h := by
      have e2 : (N ⊓ Mᗮ).orthogonalProjectionOnto h =
          (N ⊓ Mᗮ).orthogonalProjectionOnto (M.starProjection h) +
            (N ⊓ Mᗮ).orthogonalProjectionOnto (h - M.starProjection h) := by
        rw [← map_add, add_sub_cancel]
      rw [e2, hPM _ hm, zero_add,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, hk⟩ : ↥(N ⊓ Mᗮ))]
    rw [e1, sub_sub_cancel]
    exact hm
  rw [isTransitive_iff]
  intro L hL
  have hL'mem : ∀ y : H, y ∈ N ⊓ L.comap (N ⊓ Mᗮ).orthogonalProjectionOnto.toLinearMap ↔
      y ∈ N ∧ (N ⊓ Mᗮ).orthogonalProjectionOnto y ∈ L := fun y => Iff.rfl
  have hL'Lat : N ⊓ L.comap (N ⊓ Mᗮ).orthogonalProjectionOnto.toLinearMap ∈ Lat T := by
    refine ⟨isClosed_inf hN.1 (hL.1.preimage (N ⊓ Mᗮ).orthogonalProjectionOnto.continuous), ?_⟩
    intro y hy
    rw [hL'mem] at hy ⊢
    obtain ⟨hyN, hyL⟩ := hy
    refine ⟨hN.2 y hyN, ?_⟩
    have e : T y = T (y - ((N ⊓ Mᗮ).orthogonalProjectionOnto y : H)) +
        T ((N ⊓ Mᗮ).orthogonalProjectionOnto y : H) := by
      rw [← map_add, sub_add_cancel]
    rw [e, map_add, hPM _ (hM.2 _ (hdec y hyN)), zero_add]
    have hc := hL.2 _ hyL
    rwa [compression_apply] at hc
  have hML' : M ≤ N ⊓ L.comap (N ⊓ Mᗮ).orthogonalProjectionOnto.toLinearMap := by
    intro m hm
    rw [hL'mem, hPM m hm]
    exact ⟨hMN.le hm, L.zero_mem⟩
  rcases hcov _ hL'Lat hML' inf_le_left with h | h
  · left
    rw [Submodule.eq_bot_iff]
    intro l hl
    have hlL' : (l : H) ∈ N ⊓ L.comap (N ⊓ Mᗮ).orthogonalProjectionOnto.toLinearMap := by
      rw [hL'mem, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact ⟨(Submodule.mem_inf.mp l.2).1, hl⟩
    rw [h] at hlL'
    have hl0 : (l : H) = 0 :=
      inner_self_eq_zero.mp
        (Submodule.inner_right_of_mem_orthogonal hlL' (Submodule.mem_inf.mp l.2).2)
    exact Subtype.ext hl0
  · right
    rw [Submodule.eq_top_iff']
    intro k
    have hkL' : (k : H) ∈ N ⊓ L.comap (N ⊓ Mᗮ).orthogonalProjectionOnto.toLinearMap := by
      rw [h]
      exact (Submodule.mem_inf.mp k.2).1
    rw [hL'mem, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hkL'
    exact hkL'.2

/-- A gap has dimension `1` or is infinite-dimensional. -/
theorem gaps_b_dim {T : H →L[ℂ] H} {M N : Submodule ℂ H} (hcov : IsCoverIn T M N)
    [(N ⊓ Mᗮ).HasOrthogonalProjection] :
    Module.finrank ℂ ↥(N ⊓ Mᗮ) = 1 ∨ ¬ FiniteDimensional ℂ ↥(N ⊓ Mᗮ) := by
  by_cases hfin : FiniteDimensional ℂ ↥(N ⊓ Mᗮ)
  · left
    have : M.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hcov.1.1
    have hne : N ⊓ Mᗮ ≠ ⊥ := by
      intro h
      have h' := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hcov.2.2.1.le
      rw [inf_comm, h, sup_bot_eq] at h'
      exact hcov.2.2.1.ne h'
    have : Nontrivial ↥(N ⊓ Mᗮ) := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact (gaps_b_transitive hcov rfl).finrank_eq_one
  · exact Or.inr hfin

/-! ### Theorem C (Proposition 6.1) -/

/-- The core of Proposition 6.1: `A`, `C` are infinite-dimensional and the sums `A + C`,
`B + C` are dense and not closed. -/
theorem IsPentagon.core {T : H →L[ℂ] H} {A B C : Submodule ℂ H} (hP : IsPentagon T A B C) :
    ¬ FiniteDimensional ℂ ↥A ∧ ¬ FiniteDimensional ℂ ↥C ∧
      Dense ((A ⊔ C : Submodule ℂ H) : Set H) ∧ ¬ IsClosed ((A ⊔ C : Submodule ℂ H) : Set H) ∧
      Dense ((B ⊔ C : Submodule ℂ H) : Set H) ∧
      ¬ IsClosed ((B ⊔ C : Submodule ℂ H) : Set H) := by
  have hAB : A < B := hP.2.1
  have hAC : ¬ A ≤ C := hP.2.2.1
  have hCA : ¬ C ≤ A := hP.2.2.2.1
  have hBC : ¬ B ≤ C := hP.2.2.2.2.1
  have hCB : ¬ C ≤ B := hP.2.2.2.2.2
  obtain ⟨hA, hB, hC⟩ := hP.mem_Lat
  -- `B ∩ C = 0`
  have hBCbot : B ⊓ C = ⊥ := by
    rcases hP.mem_Lat_iff.mp (inf_mem_Lat hB hC) with h | h | h | h | h
    · exact h
    · exact absurd (h.symm.le.trans inf_le_right) hAC
    · exact absurd (h.symm.le.trans inf_le_right) hBC
    · exact absurd (h.symm.le.trans inf_le_left) hCB
    · exact absurd (le_top.trans (h.symm.le.trans inf_le_left)) hCB
  -- an element of `Lat T` containing `A` and `C` is `H`
  have htop : ∀ L ∈ Lat T, A ≤ L → C ≤ L → L = ⊤ := by
    intro L hL hAL hCL
    rcases hP.mem_Lat_iff.mp hL with h | h | h | h | h
    · exact absurd (hCL.trans (h.le.trans bot_le)) hCA
    · exact absurd (hCL.trans h.le) hCA
    · exact absurd (hCL.trans h.le) hCB
    · exact absurd (hAL.trans h.le) hAC
    · exact h
  have hACcl : (A ⊔ C).topologicalClosure = ⊤ :=
    htop _ (topologicalClosure_mem_Lat (sup_invariant hA hC))
      (le_sup_left.trans (A ⊔ C).le_topologicalClosure)
      (le_sup_right.trans (A ⊔ C).le_topologicalClosure)
  have hBCcl : (B ⊔ C).topologicalClosure = ⊤ :=
    htop _ (topologicalClosure_mem_Lat (sup_invariant hB hC))
      (hAB.le.trans (le_sup_left.trans (B ⊔ C).le_topologicalClosure))
      (le_sup_right.trans (B ⊔ C).le_topologicalClosure)
  -- `A + C` is not closed (modular law)
  have hACnc : ¬ IsClosed ((A ⊔ C : Submodule ℂ H) : Set H) := by
    intro hcl
    have h1 : A ⊔ C = ⊤ := hcl.submodule_topologicalClosure_eq.symm.trans hACcl
    have h2 : (A ⊔ C) ⊓ B = A ⊔ C ⊓ B := sup_inf_assoc_of_le C hAB.le
    rw [h1, top_inf_eq, inf_comm, hBCbot, sup_bot_eq] at h2
    exact hAB.ne h2.symm
  -- `B + C` is not closed (bounded projection onto `B` along `C`)
  have hBCnc : ¬ IsClosed ((B ⊔ C : Submodule ℂ H) : Set H) := by
    intro hcl
    have h1 : B ⊔ C = ⊤ := hcl.submodule_topologicalClosure_eq.symm.trans hBCcl
    have htc : Submodule.IsTopCompl B C :=
      Submodule.IsCompl.isTopCompl_of_isClosed (IsCompl.of_eq hBCbot h1) hB.1 hC.1
    apply hACnc
    have hset : ((A ⊔ C : Submodule ℂ H) : Set H) =
        (B.subtypeL ∘L B.projectionOntoL C htc) ⁻¹' (A : Set H) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply]
      constructor
      · intro hx
        obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add, Submodule.projectionOntoL_apply_eq_zero_of_mem_right htc hc, add_zero]
        have hPa : B.projectionOntoL C htc a = ⟨a, hAB.le ha⟩ :=
          Submodule.projectionOntoL_apply_left htc ⟨a, hAB.le ha⟩
        rw [hPa]
        exact ha
      · intro hx
        have hc : x - (B.projectionOntoL C htc x : H) ∈ C := by
          rw [← Submodule.projectionOntoL_apply_eq_zero_iff htc, map_sub,
            Submodule.projectionOntoL_apply_left, sub_self]
        exact Submodule.mem_sup.mpr ⟨_, hx, _, hc, add_sub_cancel _ _⟩
    rw [hset]
    exact hA.1.preimage (B.subtypeL ∘L B.projectionOntoL C htc).continuous
  -- finite-dimensional plus closed is closed
  have hAinf : ¬ FiniteDimensional ℂ ↥A := by
    intro hfin
    apply hACnc
    rw [sup_comm]
    exact Submodule.isClosed_sup_finiteDimensional C A hC.1
  have hCinf : ¬ FiniteDimensional ℂ ↥C := by
    intro hfin
    exact hBCnc (Submodule.isClosed_sup_finiteDimensional B C hB.1)
  exact ⟨hAinf, hCinf, Submodule.dense_iff_topologicalClosure_eq_top.mpr hACcl, hACnc,
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hBCcl, hBCnc⟩

/-- `L ∈ Lat T` implies `Lᗮ ∈ Lat T*`. -/
theorem orthogonal_mem_Lat_adjoint {T : H →L[ℂ] H} {L : Submodule ℂ H} (hL : L ∈ Lat T) :
    Lᗮ ∈ Lat (ContinuousLinearMap.adjoint T) := by
  refine ⟨Submodule.isClosed_orthogonal L, fun y hy => ?_⟩
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hy _ (hL.2 u hu)

/-- `Lat T* = {L^⊥ : L ∈ Lat T}` is again a pentagon, with `B^⊥ ⊂ A^⊥` and `C^⊥`. -/
theorem IsPentagon.adjoint {T : H →L[ℂ] H} {A B C : Submodule ℂ H} (hP : IsPentagon T A B C) :
    IsPentagon (ContinuousLinearMap.adjoint T) Bᗮ Aᗮ Cᗮ := by
  obtain ⟨hA, hB, hC⟩ := hP.mem_Lat
  have := hasOrthogonalProjection_of_isClosed hA.1
  have := hasOrthogonalProjection_of_isClosed hB.1
  have := hasOrthogonalProjection_of_isClosed hC.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext L
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hL
      have := hasOrthogonalProjection_of_isClosed hL.1
      have h1 : Lᗮ ∈ Lat T := by
        have h0 := orthogonal_mem_Lat_adjoint hL
        rwa [ContinuousLinearMap.adjoint_adjoint] at h0
      have hLL : Lᗮᗮ = L := Submodule.orthogonal_orthogonal L
      rcases hP.mem_Lat_iff.mp h1 with h | h | h | h | h
      · right; right; right; right
        rw [← hLL, h, Submodule.bot_orthogonal_eq_top]
      · right; right; left
        rw [← hLL, h]
      · right; left
        rw [← hLL, h]
      · right; right; right; left
        rw [← hLL, h]
      · left
        rw [← hLL, h, Submodule.top_orthogonal_eq_bot]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact bot_mem_Lat _
      · exact orthogonal_mem_Lat_adjoint hB
      · exact orthogonal_mem_Lat_adjoint hA
      · exact orthogonal_mem_Lat_adjoint hC
      · exact top_mem_Lat _
  · exact lt_of_le_of_ne (Submodule.orthogonal_le hP.2.1.le)
      (fun h => hP.2.1.ne (Submodule.orthogonalComplement_eq_orthogonalComplement.mp h).symm)
  · rw [Submodule.orthogonal_le_orthogonal_iff]; exact hP.2.2.2.2.2
  · rw [Submodule.orthogonal_le_orthogonal_iff]; exact hP.2.2.2.2.1
  · rw [Submodule.orthogonal_le_orthogonal_iff]; exact hP.2.2.2.1
  · rw [Submodule.orthogonal_le_orthogonal_iff]; exact hP.2.2.1

theorem thmD_general {T : H →L[ℂ] H} {A B C : Submodule ℂ H} (hP : IsPentagon T A B C) :
    ¬ FiniteDimensional ℂ ↥A ∧ ¬ FiniteDimensional ℂ ↥Bᗮ ∧ ¬ FiniteDimensional ℂ ↥C ∧
      ¬ FiniteDimensional ℂ ↥Cᗮ ∧
      (Module.finrank ℂ ↥(B ⊓ Aᗮ) = 1 ∨ ¬ FiniteDimensional ℂ ↥(B ⊓ Aᗮ)) ∧
      Dense ((A ⊔ C : Submodule ℂ H) : Set H) ∧ ¬ IsClosed ((A ⊔ C : Submodule ℂ H) : Set H) ∧
      Dense ((B ⊔ C : Submodule ℂ H) : Set H) ∧ ¬ IsClosed ((B ⊔ C : Submodule ℂ H) : Set H) ∧
      (∀ [A.HasOrthogonalProjection], IsTransitive (compression T A)) ∧
      TopologicalSpace.SeparableSpace ↥A := by
  obtain ⟨hAinf, hCinf, hACd, hACnc, hBCd, hBCnc⟩ := hP.core
  obtain ⟨hBpinf, hCpinf, -, -, -, -⟩ := hP.adjoint.core
  obtain ⟨hA, hB, hC⟩ := hP.mem_Lat
  have hAB : A < B := hP.2.1
  have hAC : ¬ A ≤ C := hP.2.2.1
  have hCA : ¬ C ≤ A := hP.2.2.2.1
  have hCB : ¬ C ≤ B := hP.2.2.2.2.2
  -- `0 ⊂ A` is a covering pair
  have hcovA : IsCoverIn T ⊥ A := by
    refine ⟨bot_mem_Lat T, hA, bot_lt_iff_ne_bot.mpr (fun h => hAC (h ▸ bot_le)), ?_⟩
    intro L hL _ hLA
    rcases hP.mem_Lat_iff.mp hL with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h.symm.le.trans hLA) (not_le_of_gt hAB)
    · exact absurd (h.symm.le.trans hLA) hCA
    · exact absurd (le_top.trans (h.symm.le.trans hLA)) (not_le_of_gt hAB)
  -- `A ⊂ B` is a covering pair
  have hcovB : IsCoverIn T A B := by
    refine ⟨hA, hB, hAB, ?_⟩
    intro L hL hAL hLB
    rcases hP.mem_Lat_iff.mp hL with h | h | h | h | h
    · exact Or.inl (le_antisymm (h.le.trans bot_le) hAL)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hAL.trans h.le) hAC
    · exact absurd (le_top.trans (h.symm.le.trans hLB)) hCB
  have : (B ⊓ Aᗮ).HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed (isClosed_inf hB.1 (Submodule.isClosed_orthogonal A))
  have hgap := gaps_b_dim hcovB
  have htrans : ∀ [A.HasOrthogonalProjection], IsTransitive (compression T A) := by
    intro _
    exact gaps_b_transitive hcovA (by rw [Submodule.bot_orthogonal_eq_top, inf_top_eq])
  have hsep : TopologicalSpace.SeparableSpace ↥A := by
    have := hasOrthogonalProjection_of_isClosed hA.1
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcovA.2.2.1.ne'
    have ht : IsTransitive (compression T A) := htrans
    exact ht.separableSpace (x := ⟨a, ha⟩) (fun h => ha0 (congrArg Subtype.val h))
  exact ⟨hAinf, hBpinf, hCinf, hCpinf, hgap, hACd, hACnc, hBCd, hBCnc, htrans, hsep⟩

end Complete

end General

/-! ### The four statements -/

theorem lem_gaps_a : stmt_lem_gaps_a.{u} := by
  intro H _ _ _ T hT h2
  exact gaps_a hT h2

theorem lem_gaps_b : stmt_lem_gaps_b.{u} := by
  intro H _ _ _ T M N hcov _
  exact ⟨gaps_b_transitive hcov rfl, gaps_b_dim hcov⟩

theorem thmD : stmt_thmD.{u} := by
  intro H _ _ _ T A B C hP
  exact thmD_general hP

theorem thmD_fin : stmt_thmD_fin.{u} := by
  intro H _ _ _ T A B C hP
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  exact (thmD_general hP).1 inferInstance

end ISP
