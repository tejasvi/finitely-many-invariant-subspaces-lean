import ISP.SpecGenPosDist
import ISP.Main3
import ISP.GenPosC

/-!
# Lemma 9.7(a) with Theorem 8.4: operators in general position for distributive lattices

`genpos_exists_dist_of : stmt_A5_exists → stmt_genpos_exists_dist`. For `M ≅ 𝒪(P)` (`P` finite, nonempty since
`⊥ ≠ ⊤`), Theorem 8.4 (sufficiency, `thmDist_suff`) with `δ ≡ ∞` gives a quasinilpotent `T` on `ℓ²` realizing `P`
through infinite-dimensional `K_p`. The gaps of `Lat T = {K_S : S ∈ 𝒪(P)}` are the spaces `K_p` (`realizes_gap`), so
they are infinite-dimensional, and Lemma 9.7(a) (`lem_genpos_a`) shows that `T` is in general position for
`S ↦ K_S`; transport along `M ≅ 𝒪(P)`.
-/

namespace ISP

open scoped InnerProductSpace

namespace FunctorIII

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [PartialOrder P] [Finite P]

/-- A gap of an operator realizing `P` is one of the spaces `K_p`. -/
theorem realizes_gap {T : H →L[ℂ] H} {K : P → Submodule ℂ H} (hR : Realizes T K) {L L' : Submodule ℂ H}
    (hc : IsCoverIn T L L') : ∃ p, L' ⊓ Lᗮ = K p := by
  have hdi := DistG1.isDownsetIso_of_realizes hR
  obtain ⟨-, -, hO, -, hLat⟩ := hR
  obtain ⟨hL, hL', hlt, hcov⟩ := hc
  rw [hLat] at hL hL'
  obtain ⟨S, hS, rfl⟩ := hL
  obtain ⟨S', hS', rfl⟩ := hL'
  have hsub : S ⊆ S' := (hdi.2.2 S S' hS hS').2 hlt.le
  have hns : ¬ S' ⊆ S := fun h => hlt.not_ge ((hdi.2.2 S' S hS' hS).1 h)
  obtain ⟨p, hpS', hpS⟩ := Set.not_subset.1 hns
  obtain ⟨q, ⟨hqS', hqS⟩, hqmin⟩ := (Set.toFinite (S' \ S)).exists_minimal ⟨p, hpS', hpS⟩
  have hins : IsLowerSet (insert q S) := by
    intro y x hxy hy
    rcases Set.mem_insert_iff.1 hy with hyq | hyS
    · rw [hyq] at hxy
      by_cases hxS : x ∈ S
      · exact Set.mem_insert_of_mem _ hxS
      · have hx : x ∈ S' \ S := ⟨hS' hxy hqS', hxS⟩
        have := le_antisymm hxy (hqmin hx hxy)
        rw [this]
        exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hS hxy hyS)
  have hmem : sumSub K (insert q S) ∈ Lat T := hdi.1 _ hins
  have h1 : sumSub K S ≤ sumSub K (insert q S) := DistG1.sumSub_mono K (Set.subset_insert q S)
  have h2 : sumSub K (insert q S) ≤ sumSub K S' :=
    DistG1.sumSub_mono K (Set.insert_subset hqS' hsub)
  rcases hcov _ hmem h1 h2 with h | h
  · exfalso
    have := (hdi.2.2 (insert q S) S hins hS).2 h.le
    exact hqS (this (Set.mem_insert q S))
  · refine ⟨q, ?_⟩
    rw [← h]
    exact DistG1.sumSub_insert_inf_perp K hO hqS

/-- **Lemma 9.7(a)** with Theorem 8.4 for distributive `M`, from the construction of [10] (`stmt_A5_exists`). -/
theorem genpos_exists_dist_of (hA5 : stmt_A5_exists) : stmt_genpos_exists_dist := by
  intro M _ _ _ hne ⟨P, _, _, ⟨eM⟩⟩
  have hPne : Nonempty P := by
    by_contra hP
    rw [not_nonempty_iff] at hP
    apply hne
    apply eM.injective
    ext x
    exact isEmptyElim x
  obtain ⟨T, K, hqn, hR, hdim⟩ := thmDist_suff hA5 P (fun _ => ⊤) (fun _ => Or.inr rfl)
    (fun p q hp _ => by simp at hp) (let ⟨p⟩ := hPne; ⟨p, rfl⟩)
  have hgaps : ∀ L L' : Submodule ℂ ell2, IsCoverIn T L L' → ¬ FiniteDimensional ℂ ↥(L' ⊓ Lᗮ) := by
    intro L L' hc
    obtain ⟨p, hp⟩ := realizes_gap hR hc
    rw [hp]
    rcases hdim p with ⟨-, h⟩ | ⟨n, hn, -⟩
    · exact h
    · simp at hn
  have hdi := DistG1.isDownsetIso_of_realizes hR
  let f : LowerSet P → ↥(Lat T) := fun S => ⟨sumSub K (S : Set P), hdi.1 _ S.lower⟩
  have hf : ∀ S S', f S ≤ f S' ↔ S ≤ S' := fun S S' =>
    (hdi.2.2 S S' S.lower S'.lower).symm
  have hfs : Function.Surjective f := by
    intro N
    obtain ⟨S, hS, h⟩ := hdi.2.1 N.1 N.2
    exact ⟨⟨S, hS⟩, Subtype.ext h⟩
  let eL : LowerSet P ≃o ↥(Lat T) := OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hfs
  have hgp := lem_genpos_a ell2 P T K hR hqn hgaps
  refine ⟨T, fun m => sumSub K (eM m : Set P), ⟨⟨⟨eM.trans eL, fun m => rfl⟩, hgaps, hne⟩, hqn⟩, ?_⟩
  intro c d hcd
  exact hgp (eM c) (eM d) fun h => hcd (eM.le_iff_le.1 h)

end FunctorIII

end ISP
