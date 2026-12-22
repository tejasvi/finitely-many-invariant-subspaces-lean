import ISP.CorNecEAux

/-!
# Corollary 8.2(e) and the necessity part of Theorem 8.4 (Theorem D)

Both results are deduced from Theorem 8.1, taken as a hypothesis (`stmt_thm_nec`).

**Corollary 8.2(e).** Let `S ↦ M_S` be a lattice isomorphism of `𝒪(P)` onto `Lat T`. If `S ⊆ S'` are
down-sets not containing `p` with `S ∪ {p}`, `S' ∪ {p}` down-sets, then `M_{S ∪ {p}} ∩ M_{S'} = M_S`
and `M_{S ∪ {p}} ∨ M_{S'} = M_{S' ∪ {p}}`; so the two gaps are compared by `ξ ↦ P_{M_{S'}^⊥} ξ`, which
is injective with dense range: they are both infinite-dimensional or of the same finite dimension, and
the eigenvalue condition `(T − μ) M_{S ∪ {p}} ⊆ M_S` holds for one if and only if it holds for the
other. Arbitrary `S`, `S'` are compared through `S ∩ S'`. For incomparable `p`, `q`, the down-set
`S₀ = (↓p ∪ ↓q) ∖ {p, q}` has the two upper covers `S₀ ∪ {p}` and `S₀ ∪ {q}`; if both were `1`-covers with
eigenvalue `μ`, Theorem 8.1(a) with `x = M_{S₀}`, `x' = M_{S₀ ∪ {p}}` and `y = M_{S₀ ∪ {q}}` would
exclude the `1`-cover `x ⋖ y` with eigenvalue `μ`. (The hypothesis `dim H = ∞` is not needed.)

**Theorem D, necessity.** If `δ(p) = δ(q) = 1` with `p`, `q` incomparable, the cover
`M_{S₀} ⋖ M_{S₀ ∪ {p}}` is a `1`-cover, with some eigenvalue, and the last part of Theorem 8.1 (`T`
quasinilpotent) makes the cover `M_{S₀} ⋖ M_{S₀ ∪ {q}}` an `∞`-cover, a contradiction. If `δ ≡ 1`, then
by induction on `|S|` (removing a maximal element) every `M_S` is finite-dimensional; in particular
`M_P = ℓ²`, which is not.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace CorNecE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : Type*} [PartialOrder P] {T : H →L[ℂ] H} {M : Set P → Submodule ℂ H}

/-- The gaps of `S ⋖ S ∪ {p}` and `S' ⋖ S' ∪ {p}` for down-sets `S ⊆ S'`. -/
theorem compare_sub (hM : IsDownsetIso T M) {p : P} {S S' : Set P} (hS : IsLowerSet S)
    (hS' : IsLowerSet S') (hp' : p ∉ S') (hpS : IsLowerSet (insert p S)) (hSS' : S ⊆ S') :
    (FiniteDimensional ℂ ↥(M (insert p S) ⊓ (M S)ᗮ) ↔
        FiniteDimensional ℂ ↥(M (insert p S') ⊓ (M S')ᗮ)) ∧
      Module.finrank ℂ ↥(M (insert p S) ⊓ (M S)ᗮ) =
        Module.finrank ℂ ↥(M (insert p S') ⊓ (M S')ᗮ) ∧
      ∀ μ : ℂ, (∀ v ∈ M (insert p S), T v - μ • v ∈ M S) ↔
        (∀ v ∈ M (insert p S'), T v - μ • v ∈ M S') := by
  have hmeet : M (insert p S) ⊓ M S' = M S := by
    rw [inf_eq hM hpS hS']
    congr 1
    ext a
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hap | ha, ha'⟩
      · exact absurd (hap ▸ ha') hp'
      · exact ha
    · intro ha
      exact ⟨Or.inr ha, hSS' ha⟩
  have hjoin : (M (insert p S) ⊔ M S').topologicalClosure = M (insert p S') := by
    have h1 : latSup (M (insert p S)) (M S') = M (insert p S ∪ S') := latSup_eq hM hpS hS'
    have h2 : insert p S ∪ S' = insert p S' := by
      ext a
      simp only [Set.mem_union, Set.mem_insert_iff]
      constructor
      · rintro ((hap | ha) | ha)
        · exact Or.inl hap
        · exact Or.inr (hSS' ha)
        · exact Or.inr ha
      · rintro (hap | ha)
        · exact Or.inl (Or.inl hap)
        · exact Or.inr ha
    rw [h2] at h1
    exact h1
  have hAc : CompleteSpace ↥(M S) := (hM.1 S hS).1.completeSpace_coe
  have hA'c : CompleteSpace ↥(M S') := (hM.1 S' hS').1.completeSpace_coe
  have hAB : M S ≤ M (insert p S) := (le_iff hM hS hpS).2 (Set.subset_insert p S)
  have hAA' : M S ≤ M S' := (le_iff hM hS hS').2 hSS'
  obtain ⟨h1, h2⟩ := gap_compare hAB hAA' hmeet hjoin
  exact ⟨h1, h2, fun μ => eig_transfer T (hM.1 S' hS').1 (hM.1 S' hS').2 (hM.1 _ hpS).2 hAA'
    hmeet hjoin μ⟩

/-- Corollary 8.2(e), first part: the gap of `S ⋖ S ∪ {p}` depends only on `p`. -/
theorem part_one (hM : IsDownsetIso T M) {p : P} {S S' : Set P} (hS : IsLowerSet S)
    (hS' : IsLowerSet S') (hp : p ∉ S) (hp' : p ∉ S') (hpS : IsLowerSet (insert p S))
    (hpS' : IsLowerSet (insert p S')) :
    (FiniteDimensional ℂ ↥(M (insert p S) ⊓ (M S)ᗮ) ↔
        FiniteDimensional ℂ ↥(M (insert p S') ⊓ (M S')ᗮ)) ∧
      Module.finrank ℂ ↥(M (insert p S) ⊓ (M S)ᗮ) =
        Module.finrank ℂ ↥(M (insert p S') ⊓ (M S')ᗮ) ∧
      ∀ μ : ℂ, IsOneCover T (M S) (M (insert p S)) μ ↔ IsOneCover T (M S') (M (insert p S')) μ := by
  have hR : IsLowerSet (S ∩ S') := hS.inter hS'
  have hpRS : IsLowerSet (insert p (S ∩ S')) := by
    rw [Set.insert_inter_distrib]
    exact hpS.inter hpS'
  obtain ⟨a1, a2, a3⟩ := compare_sub hM hR hS hp hpRS Set.inter_subset_left
  obtain ⟨b1, b2, b3⟩ := compare_sub hM hR hS' hp' hpRS Set.inter_subset_right
  have hcS := cover hM hS hp hpS
  have hcS' := cover hM hS' hp' hpS'
  refine ⟨a1.symm.trans b1, a2.symm.trans b2, fun μ => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨⟨hcS', ?_⟩, (b3 μ).1 ((a3 μ).2 h2)⟩
    rw [← b2, a2]
    exact h1
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨⟨hcS, ?_⟩, (a3 μ).1 ((b3 μ).2 h2)⟩
    rw [← a2, b2]
    exact h1

/-- If all gaps `S ⋖ S ∪ {p}` are finite-dimensional, then every `M_S` is finite-dimensional
(induction on `|S|`, removing a maximal element). -/
theorem findim_of_gaps [Finite P] (hM : IsDownsetIso T M)
    (hgap : ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
      FiniteDimensional ℂ ↥(M (insert p S) ⊓ (M S)ᗮ)) :
    ∀ S : Set P, IsLowerSet S → FiniteDimensional ℂ ↥(M S) := by
  suffices key : ∀ n : ℕ, ∀ S : Set P, S.ncard = n → IsLowerSet S → FiniteDimensional ℂ ↥(M S) from
    fun S hS => key _ S rfl hS
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih S hn hS
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · rw [hS0, bot_eq hM]
    infer_instance
  · obtain ⟨p, hpS, hpmax⟩ := (Set.toFinite S).exists_maximal hne
    have hS' : IsLowerSet (S \ {p}) := by
      intro a b hba ha
      refine ⟨hS hba ha.1, fun hbp => ?_⟩
      rw [Set.mem_singleton_iff] at hbp
      rw [hbp] at hba
      exact ha.2 (Set.mem_singleton_iff.2 (le_antisymm (hpmax ha.1 hba) hba))
    have hp' : p ∉ S \ {p} := fun h' => h'.2 rfl
    have hins : insert p (S \ {p}) = S := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hpS]
    have hlt : (S \ {p}).ncard < n := by
      rw [← hn]
      exact Set.ncard_sdiff_singleton_lt_of_mem hpS
    have hfin' : FiniteDimensional ℂ ↥(M (S \ {p})) := ih _ hlt (S \ {p}) rfl hS'
    have hinsl : IsLowerSet (insert p (S \ {p})) := by
      rw [hins]
      exact hS
    have hgp := hgap p (S \ {p}) hS' hp' hinsl
    rw [hins] at hgp
    have hc : CompleteSpace ↥(M (S \ {p})) := (hM.1 _ hS').1.completeSpace_coe
    have hle : M (S \ {p}) ≤ M S := (le_iff hM hS' hS).2 Set.sdiff_subset
    have hdec : M (S \ {p}) ⊔ (M (S \ {p}))ᗮ ⊓ M S = M S :=
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rw [← hdec, inf_comm]
    infer_instance

omit [CompleteSpace H] in
theorem hasDim_one {K : Submodule ℂ H} (h : HasDim K 1) :
    FiniteDimensional ℂ K ∧ Module.finrank ℂ K = 1 := by
  rcases h with ⟨h1, -⟩ | ⟨n, hn, hfin, hrank⟩
  · exact absurd h1 ENat.one_ne_top
  · refine ⟨hfin, ?_⟩
    rw [hrank]
    exact_mod_cast hn.symm

/-- `ℓ²` is infinite-dimensional. -/
theorem ell2_not_finiteDimensional : ¬ FiniteDimensional ℂ ell2 := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
    (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent

end CorNecE

open CorNecE

/-- **Corollary 8.2(e)**, from Theorem 8.1. -/
theorem cor_nec_e_of (h : stmt_thm_nec.{u}) : stmt_cor_nec_e.{u} := by
  intro H _ _ _ T P _ _ M _ hM
  refine ⟨fun p S S' hS hS' hp hp' hpS hpS' => part_one hM hS hS' hp hp' hpS hpS', ?_⟩
  intro p q S S' μ hpq hqp hS hS' hp hq hpS hqS' hone hone'
  have hB : IsLowerSet (below2 p q) := below2_lower p q
  have hpB : p ∉ below2 p q := left_not_mem_below2 hpq
  have hqB : q ∉ below2 p q := right_not_mem_below2 hqp
  have hpB' : IsLowerSet (insert p (below2 p q)) := insert_left_below2_lower p q
  have hqB' : IsLowerSet (insert q (below2 p q)) := insert_right_below2_lower p q
  have h1 : IsOneCover T (M (below2 p q)) (M (insert p (below2 p q))) μ :=
    ((part_one hM hS hB hp hpB hpS hpB').2.2 μ).1 hone
  have h2 : IsOneCover T (M (below2 p q)) (M (insert q (below2 p q))) μ :=
    ((part_one hM hS' hB hq hqB hqS' hqB').2.2 μ).1 hone'
  have hfin : (Lat T).Finite := finite_lat hM
  have hx : M (below2 p q) ∈ Lat T := mem_lat hM hB
  have hy : M (insert q (below2 p q)) ∈ Lat T := mem_lat hM hqB'
  have hxy : M (below2 p q) ≤ M (insert q (below2 p q)) :=
    (le_iff hM hB hqB').2 (Set.subset_insert _ _)
  have hx'y : ¬ M (insert p (below2 p q)) ≤ M (insert q (below2 p q)) := by
    rw [le_iff hM hpB' hqB']
    intro hsub
    rcases Set.mem_insert_iff.1 (hsub (Set.mem_insert p _)) with h' | h'
    · exact hpq (le_of_eq h')
    · exact hpB h'
  exact ((h H T hfin _ _ μ h1).1 _ hy hxy hx'y).1 _ ⟨hx, le_rfl, hxy⟩ _ ⟨hy, hxy, le_rfl⟩ h2

/-- **Theorem 8.4** (Theorem D), necessity, from Theorem 8.1. -/
theorem thmD_nec_of (h : stmt_thm_nec.{0}) : stmt_thmD_nec := by
  intro P _ _ δ hδ T M hT hM hdim
  have hfin : (Lat T).Finite := finite_lat hM
  refine ⟨fun p q hp hq => ?_, ?_⟩
  · by_contra hpq
    have hpq' : ¬ p ≤ q := fun h' => hpq (Or.inl h')
    have hqp' : ¬ q ≤ p := fun h' => hpq (Or.inr h')
    have hB : IsLowerSet (below2 p q) := below2_lower p q
    have hpB : p ∉ below2 p q := left_not_mem_below2 hpq'
    have hqB : q ∉ below2 p q := right_not_mem_below2 hqp'
    have hpB' : IsLowerSet (insert p (below2 p q)) := insert_left_below2_lower p q
    have hqB' : IsLowerSet (insert q (below2 p q)) := insert_right_below2_lower p q
    have hdp := hdim p _ hB hpB hpB'
    rw [hp] at hdp
    have hdq := hdim q _ hB hqB hqB'
    rw [hq] at hdq
    obtain ⟨-, hrk⟩ := hasDim_one hdp
    obtain ⟨hqfin, -⟩ := hasDim_one hdq
    obtain ⟨μ, hμ⟩ := exists_eig ⟨cover hM hB hpB hpB', hrk⟩
    have hx : M (below2 p q) ∈ Lat T := mem_lat hM hB
    have hy : M (insert q (below2 p q)) ∈ Lat T := mem_lat hM hqB'
    have hxy : M (below2 p q) ≤ M (insert q (below2 p q)) :=
      (le_iff hM hB hqB').2 (Set.subset_insert _ _)
    have hx'y : ¬ M (insert p (below2 p q)) ≤ M (insert q (below2 p q)) := by
      rw [le_iff hM hpB' hqB']
      intro hsub
      rcases Set.mem_insert_iff.1 (hsub (Set.mem_insert p _)) with h' | h'
      · exact hpq' (le_of_eq h')
      · exact hpB h'
    have hinf := ((h ell2 T hfin _ _ μ hμ).2.2 hT).1 _ hy hxy hx'y _ ⟨hx, le_rfl, hxy⟩ _
      ⟨hy, hxy, le_rfl⟩ (cover hM hB hqB hqB')
    exact hinf.2 hqfin
  · by_contra hno
    have hall : ∀ p, δ p = 1 := fun p => (hδ p).resolve_right (fun h' => hno ⟨p, h'⟩)
    have hgap : ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
        FiniteDimensional ℂ ↥(M (insert p S) ⊓ (M S)ᗮ) := by
      intro p S hS hp hpS
      have hd := hdim p S hS hp hpS
      rw [hall p] at hd
      exact (hasDim_one hd).1
    have htop := findim_of_gaps hM hgap Set.univ isLowerSet_univ
    rw [top_eq hM] at htop
    exact ell2_not_finiteDimensional (LinearEquiv.finiteDimensional Submodule.topEquiv)

end ISP
