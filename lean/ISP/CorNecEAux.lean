import ISP.Spec7

/-!
# Gaps of a lattice `Lat T ≅ 𝒪(P)`: auxiliary facts

* **Comparison of two gaps.** Let `A ≤ B` and `A ≤ A'` be closed subspaces with `B ∩ A' = A` and
  `B ∨ A' = B'` (closed linear span). Then `ξ ↦ P_{A'^⊥} ξ` maps the gap `B ⊖ A` injectively and with
  dense range into `B' ⊖ A'`; hence the two gaps are both finite-dimensional, of the same dimension,
  or both infinite-dimensional. If `A'` and `B` are `T`-invariant, then `(T − μ) B ⊆ A` if and only if
  `(T − μ) B' ⊆ A'`.
* **Down-set lattices.** If `S ↦ M_S` is a lattice isomorphism of `𝒪(P)` onto `Lat T`, then it is an
  order embedding, `M_S ∩ M_{S'} = M_{S ∩ S'}`, `M_S ∨ M_{S'} = M_{S ∪ S'}`, `M_∅ = 0`, `M_P = H`,
  each `S ⋖ S ∪ {p}` gives a cover of `Lat T`, and `Lat T` is finite if `P` is.
* **Eigenvalue of a `1`-cover.** If `x ⋖ x'` is a cover with `x' ⊖ x = ℂ e`, then `T e = λ e + m`
  with `m ∈ x`, and `(T − λ) x' ⊆ x`.
* For incomparable `p`, `q`, the set `{a : a < p ∨ a < q} = (↓p ∪ ↓q) ∖ {p, q}` is a down-set, and so
  are its unions with `{p}` and with `{q}`.
-/

namespace ISP

open scoped InnerProductSpace

namespace CorNecE

section Gap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Comparison of the gaps `B ⊖ A` and `B' ⊖ A'` when `B ∩ A' = A` and `B ∨ A' = B'`. -/
theorem gap_compare {A B A' B' : Submodule ℂ H} [CompleteSpace A] [CompleteSpace A']
    (hAB : A ≤ B) (hAA' : A ≤ A') (hmeet : B ⊓ A' = A)
    (hjoin : (B ⊔ A').topologicalClosure = B') :
    (FiniteDimensional ℂ ↥(B ⊓ Aᗮ) ↔ FiniteDimensional ℂ ↥(B' ⊓ A'ᗮ)) ∧
      Module.finrank ℂ ↥(B ⊓ Aᗮ) = Module.finrank ℂ ↥(B' ⊓ A'ᗮ) := by
  have hBB' : B ≤ B' := hjoin ▸ le_sup_left.trans (Submodule.le_topologicalClosure _)
  have hA'B' : A' ≤ B' := hjoin ▸ le_sup_right.trans (Submodule.le_topologicalClosure _)
  let R : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - A'.starProjection
  have hR : ∀ v, R v = v - A'.starProjection v := fun v => rfl
  have hR0 : ∀ v ∈ A', R v = 0 := fun v hv => by
    rw [hR, (Submodule.starProjection_eq_self_iff).2 hv, sub_self]
  -- `R` maps the first gap into the second one
  have hmaps : ∀ ξ ∈ B ⊓ Aᗮ, R ξ ∈ B' ⊓ A'ᗮ := by
    intro ξ hξ
    refine ⟨?_, ?_⟩
    · rw [hR]
      exact B'.sub_mem (hBB' hξ.1) (hA'B' (A'.starProjection_apply_mem ξ))
    · rw [hR]
      exact A'.sub_starProjection_mem_orthogonal ξ
  -- and it is injective on the first gap
  have hinj0 : ∀ ξ ∈ B ⊓ Aᗮ, R ξ = 0 → ξ = 0 := by
    intro ξ hξ h0
    rw [hR, sub_eq_zero] at h0
    have h1 : ξ ∈ A' := by
      rw [h0]
      exact A'.starProjection_apply_mem ξ
    have h2 : ξ ∈ A := by
      rw [← hmeet]
      exact ⟨hξ.1, h1⟩
    have h3 : ξ ∈ A ⊓ Aᗮ := ⟨h2, hξ.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at h3
    exact (Submodule.mem_bot ℂ).1 h3
  let g : ↥(B ⊓ Aᗮ) →ₗ[ℂ] ↥(B' ⊓ A'ᗮ) :=
    ((R : H →ₗ[ℂ] H).comp (B ⊓ Aᗮ).subtype).codRestrict (B' ⊓ A'ᗮ) (fun ξ => hmaps ξ ξ.2)
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    have h1 : R ξ = 0 := congrArg Subtype.val hξ
    exact Subtype.ext (hinj0 ξ ξ.2 h1)
  -- the range of `R` on the first gap is dense in the second gap
  let W : Submodule ℂ H := (B ⊓ Aᗮ).map (R : H →ₗ[ℂ] H)
  have hdense : B' ⊓ A'ᗮ ≤ W.topologicalClosure := by
    have hZ : B' ≤ W.topologicalClosure.comap (R : H →ₗ[ℂ] H) := by
      rw [← hjoin]
      refine Submodule.topologicalClosure_minimal _ (sup_le (fun b hb => ?_) (fun a ha => ?_)) ?_
      · show R b ∈ W.topologicalClosure
        apply Submodule.le_topologicalClosure
        have hbA : b - A.starProjection b ∈ B ⊓ Aᗮ :=
          ⟨B.sub_mem hb (hAB (A.starProjection_apply_mem b)), A.sub_starProjection_mem_orthogonal b⟩
        refine ⟨b - A.starProjection b, hbA, ?_⟩
        have h0 : R (A.starProjection b) = 0 := hR0 _ (hAA' (A.starProjection_apply_mem b))
        show R (b - A.starProjection b) = R b
        rw [map_sub, h0, sub_zero]
      · show R a ∈ W.topologicalClosure
        rw [hR0 a ha]
        exact Submodule.zero_mem _
      · exact W.isClosed_topologicalClosure.preimage R.continuous
    intro η hη
    have h1 : R η ∈ W.topologicalClosure := hZ hη.1
    have h2 : R η = η := by
      rw [hR, (A'.starProjection_apply_eq_zero_iff).2 hη.2, sub_zero]
    rwa [h2] at h1
  have hsurj : FiniteDimensional ℂ ↥(B ⊓ Aᗮ) → Function.Surjective g := by
    intro hfin
    have hWcl : IsClosed (W : Set H) := W.closed_of_finiteDimensional
    have hW : B' ⊓ A'ᗮ ≤ W := hdense.trans hWcl.submodule_topologicalClosure_eq.le
    intro η
    obtain ⟨ξ, hξ, hξη⟩ := hW η.2
    exact ⟨⟨ξ, hξ⟩, Subtype.ext hξη⟩
  refine ⟨⟨fun hfin => ?_, fun hfin' => ?_⟩, ?_⟩
  · exact Module.Finite.of_surjective g (hsurj hfin)
  · exact FiniteDimensional.of_injective g hg_inj
  · by_cases hfin : FiniteDimensional ℂ ↥(B ⊓ Aᗮ)
    · exact (LinearEquiv.ofBijective g ⟨hg_inj, hsurj hfin⟩).finrank_eq
    · have hfin' : ¬ FiniteDimensional ℂ ↥(B' ⊓ A'ᗮ) := fun h =>
        hfin (FiniteDimensional.of_injective g hg_inj)
      rw [Module.finrank_of_not_finite hfin, Module.finrank_of_not_finite hfin']

omit [CompleteSpace H] in
/-- Transfer of the eigenvalue condition `(T − μ) B ⊆ A` along `B ∩ A' = A`, `B ∨ A' = B'`. -/
theorem eig_transfer (T : H →L[ℂ] H) {A B A' B' : Submodule ℂ H} (hA'cl : IsClosed (A' : Set H))
    (hA'inv : ∀ v ∈ A', T v ∈ A') (hBinv : ∀ v ∈ B, T v ∈ B) (hAA' : A ≤ A')
    (hmeet : B ⊓ A' = A) (hjoin : (B ⊔ A').topologicalClosure = B') (μ : ℂ) :
    (∀ v ∈ B, T v - μ • v ∈ A) ↔ (∀ v ∈ B', T v - μ • v ∈ A') := by
  have hBB' : B ≤ B' := hjoin ▸ le_sup_left.trans (Submodule.le_topologicalClosure _)
  constructor
  · intro h
    let S : H →L[ℂ] H := T - μ • ContinuousLinearMap.id ℂ H
    have hS : ∀ v, S v = T v - μ • v := fun v => rfl
    have hZ : B' ≤ A'.comap (S : H →ₗ[ℂ] H) := by
      rw [← hjoin]
      refine Submodule.topologicalClosure_minimal _ (sup_le (fun v hv => ?_) (fun v hv => ?_)) ?_
      · show S v ∈ A'
        rw [hS]
        exact hAA' (h v hv)
      · show S v ∈ A'
        rw [hS]
        exact A'.sub_mem (hA'inv v hv) (A'.smul_mem μ hv)
      · exact hA'cl.preimage S.continuous
    intro v hv
    have h1 : S v ∈ A' := hZ hv
    rwa [hS] at h1
  · intro h v hv
    have h1 := h v (hBB' hv)
    have h2 : T v - μ • v ∈ B := B.sub_mem (hBinv v hv) (B.smul_mem μ hv)
    rw [← hmeet]
    exact ⟨h2, h1⟩

/-- A `1`-cover has an eigenvalue: if `x' ⊖ x = ℂ e`, then `T e = λ e + m` with `m ∈ x`, and
`(T − λ) x' ⊆ x`. -/
theorem exists_eig {T : H →L[ℂ] H} {x x' : Submodule ℂ H} (hc : IsDimOneCover T x x') :
    ∃ μ, IsOneCover T x x' μ := by
  obtain ⟨hcov, hdim⟩ := hc
  have hx : x ∈ Lat T := hcov.1
  have hx' : x' ∈ Lat T := hcov.2.1
  have hxx' : x ≤ x' := hcov.2.2.1.le
  have : CompleteSpace ↥x := hx.1.completeSpace_coe
  obtain ⟨e, -, hspan⟩ := finrank_eq_one_iff'.1 hdim
  have hTe : T e - x.starProjection (T e) ∈ x' ⊓ xᗮ :=
    ⟨x'.sub_mem (hx'.2 _ e.2.1) (hxx' (x.starProjection_apply_mem _)),
      x.sub_starProjection_mem_orthogonal _⟩
  obtain ⟨c, hc⟩ := hspan ⟨_, hTe⟩
  have hc' : c • (e : H) = T e - x.starProjection (T e) := congrArg Subtype.val hc
  have hTe' : T (e : H) - c • (e : H) = x.starProjection (T e) := by
    rw [hc']
    abel
  refine ⟨c, ⟨hcov, hdim⟩, fun v hv => ?_⟩
  have hvg : v - x.starProjection v ∈ x' ⊓ xᗮ :=
    ⟨x'.sub_mem hv (hxx' (x.starProjection_apply_mem v)), x.sub_starProjection_mem_orthogonal v⟩
  obtain ⟨d, hd⟩ := hspan ⟨_, hvg⟩
  have hd' : d • (e : H) = v - x.starProjection v := congrArg Subtype.val hd
  have hv_eq : v = x.starProjection v + d • (e : H) := by
    rw [hd']
    abel
  have key : T v - c • v =
      (T (x.starProjection v) - c • x.starProjection v) + d • (T (e : H) - c • (e : H)) := by
    conv_lhs => rw [hv_eq]
    simp only [map_add, map_smul]
    module
  rw [key, hTe']
  exact x.add_mem (x.sub_mem (hx.2 _ (x.starProjection_apply_mem v))
    (x.smul_mem c (x.starProjection_apply_mem v))) (x.smul_mem d (x.starProjection_apply_mem _))

end Gap

section Downset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {P : Type*} [PartialOrder P]
  {T : H →L[ℂ] H} {M : Set P → Submodule ℂ H}

theorem lat_inf {N N' : Submodule ℂ H} (hN : N ∈ Lat T) (hN' : N' ∈ Lat T) : N ⊓ N' ∈ Lat T := by
  refine ⟨?_, fun v hv => ⟨hN.2 v hv.1, hN'.2 v hv.2⟩⟩
  rw [Submodule.coe_inf]
  exact hN.1.inter hN'.1

theorem lat_latSup {N N' : Submodule ℂ H} (hN : N ∈ Lat T) (hN' : N' ∈ Lat T) :
    latSup N N' ∈ Lat T := by
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
  have h1 : N ⊔ N' ≤ (latSup N N').comap (T : H →ₗ[ℂ] H) := by
    refine sup_le (fun v hv => ?_) (fun v hv => ?_)
    · exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left (hN.2 v hv))
    · exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_right (hN'.2 v hv))
  have h2 : latSup N N' ≤ (latSup N N').comap (T : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal _ h1
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
  exact fun v hv => h2 hv

theorem bot_mem_lat : (⊥ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Submodule.bot_coe]
    exact isClosed_singleton
  · rw [(Submodule.mem_bot ℂ).1 hv, map_zero]
    exact Submodule.zero_mem _

theorem top_mem_lat : (⊤ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, fun v _ => Submodule.mem_top⟩
  rw [Submodule.top_coe]
  exact isClosed_univ

variable (hM : IsDownsetIso T M)
include hM

theorem mem_lat {S : Set P} (hS : IsLowerSet S) : M S ∈ Lat T := hM.1 S hS

theorem le_iff {S S' : Set P} (hS : IsLowerSet S) (hS' : IsLowerSet S') : M S ≤ M S' ↔ S ⊆ S' :=
  (hM.2.2 S S' hS hS').symm

theorem inf_eq {S S' : Set P} (hS : IsLowerSet S) (hS' : IsLowerSet S') :
    M S ⊓ M S' = M (S ∩ S') := by
  obtain ⟨R, hR, hRe⟩ := hM.2.1 _ (lat_inf (hM.1 S hS) (hM.1 S' hS'))
  have hSS : IsLowerSet (S ∩ S') := hS.inter hS'
  apply le_antisymm
  · rw [← hRe, le_iff hM hR hSS]
    have h1 : M R ≤ M S := by
      rw [hRe]
      exact inf_le_left
    have h2 : M R ≤ M S' := by
      rw [hRe]
      exact inf_le_right
    exact Set.subset_inter ((le_iff hM hR hS).1 h1) ((le_iff hM hR hS').1 h2)
  · exact le_inf ((le_iff hM hSS hS).2 Set.inter_subset_left)
      ((le_iff hM hSS hS').2 Set.inter_subset_right)

theorem latSup_eq {S S' : Set P} (hS : IsLowerSet S) (hS' : IsLowerSet S') :
    latSup (M S) (M S') = M (S ∪ S') := by
  obtain ⟨R, hR, hRe⟩ := hM.2.1 _ (lat_latSup (hM.1 S hS) (hM.1 S' hS'))
  have hSS : IsLowerSet (S ∪ S') := hS.union hS'
  apply le_antisymm
  · show (M S ⊔ M S').topologicalClosure ≤ M (S ∪ S')
    refine Submodule.topologicalClosure_minimal _ (sup_le ?_ ?_) (hM.1 _ hSS).1
    · exact (le_iff hM hS hSS).2 Set.subset_union_left
    · exact (le_iff hM hS' hSS).2 Set.subset_union_right
  · rw [← hRe, le_iff hM hSS hR]
    have h1 : M S ≤ M R := by
      rw [hRe]
      exact le_sup_left.trans (Submodule.le_topologicalClosure _)
    have h2 : M S' ≤ M R := by
      rw [hRe]
      exact le_sup_right.trans (Submodule.le_topologicalClosure _)
    exact Set.union_subset ((le_iff hM hS hR).1 h1) ((le_iff hM hS' hR).1 h2)

/-- `S ⋖ S ∪ {p}` in `𝒪(P)` gives a cover of `Lat T`. -/
theorem cover {p : P} {S : Set P} (hS : IsLowerSet S) (hp : p ∉ S)
    (hpS : IsLowerSet (insert p S)) : IsCoverIn T (M S) (M (insert p S)) := by
  have hle : M S ≤ M (insert p S) := (le_iff hM hS hpS).2 (Set.subset_insert p S)
  refine ⟨hM.1 S hS, hM.1 _ hpS, lt_of_le_of_ne hle (fun h => ?_), fun L hL h1 h2 => ?_⟩
  · exact hp ((le_iff hM hpS hS).1 h.ge (Set.mem_insert p S))
  · obtain ⟨R, hR, rfl⟩ := hM.2.1 L hL
    rw [le_iff hM hS hR] at h1
    rw [le_iff hM hR hpS] at h2
    by_cases hpR : p ∈ R
    · right
      rw [Set.Subset.antisymm h2 (Set.insert_subset hpR h1)]
    · left
      refine congrArg M (Set.Subset.antisymm (fun a ha => ?_) h1)
      rcases Set.mem_insert_iff.1 (h2 ha) with hap | haS
      · exact absurd (hap ▸ ha) hpR
      · exact haS

theorem finite_lat [Finite P] : (Lat T).Finite :=
  (Set.finite_range M).subset (fun N hN => by
    obtain ⟨S, -, hS⟩ := hM.2.1 N hN
    exact ⟨S, hS⟩)

theorem bot_eq : M ∅ = ⊥ := by
  obtain ⟨R, hR, hRe⟩ := hM.2.1 ⊥ bot_mem_lat
  refine eq_bot_iff.2 ?_
  rw [← hRe]
  exact (le_iff hM isLowerSet_empty hR).2 (Set.empty_subset R)

theorem top_eq : M Set.univ = ⊤ := by
  obtain ⟨R, hR, hRe⟩ := hM.2.1 ⊤ top_mem_lat
  refine eq_top_iff.2 ?_
  rw [← hRe]
  exact (le_iff hM hR isLowerSet_univ).2 (Set.subset_univ R)

end Downset

section Below

variable {P : Type*} [PartialOrder P]

/-- The down-set `(↓p ∪ ↓q) ∖ {p, q} = {a : a < p ∨ a < q}`. -/
def below2 (p q : P) : Set P := {a | a < p ∨ a < q}

theorem below2_lower (p q : P) : IsLowerSet (below2 p q) := by
  intro a b hba ha
  rcases ha with ha | ha
  · exact Or.inl (lt_of_le_of_lt hba ha)
  · exact Or.inr (lt_of_le_of_lt hba ha)

theorem left_not_mem_below2 {p q : P} (hpq : ¬ p ≤ q) : p ∉ below2 p q := by
  rintro (h | h)
  · exact lt_irrefl p h
  · exact hpq h.le

theorem right_not_mem_below2 {p q : P} (hqp : ¬ q ≤ p) : q ∉ below2 p q := by
  rintro (h | h)
  · exact hqp h.le
  · exact lt_irrefl q h

theorem insert_left_below2_lower (p q : P) : IsLowerSet (insert p (below2 p q)) := by
  intro a b hba ha
  rcases Set.mem_insert_iff.1 ha with hap | ha
  · rw [hap] at hba
    rcases lt_or_eq_of_le hba with hlt | heq
    · exact Set.mem_insert_of_mem _ (Or.inl hlt)
    · rw [heq]
      exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (below2_lower p q hba ha)

theorem insert_right_below2_lower (p q : P) : IsLowerSet (insert q (below2 p q)) := by
  intro a b hba ha
  rcases Set.mem_insert_iff.1 ha with haq | ha
  · rw [haq] at hba
    rcases lt_or_eq_of_le hba with hlt | heq
    · exact Set.mem_insert_of_mem _ (Or.inr hlt)
    · rw [heq]
      exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (below2_lower p q hba ha)

end Below

end CorNecE

end ISP
