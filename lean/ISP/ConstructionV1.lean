import ISP.Main
import ISP.Spec15
import ISP.PentagonLast

/-!
# Proposition 5.1 (last sentence), Lemma 6.5 (its example) and Theorem 6.7 for the operator of the construction

For data satisfying the facts (P1)–(P4) and condition (S) of the construction of [10] (`IsA5Construction`), with
`A` transitive:
* Proposition 5.1, last sentence: `A^*` is not surjective (Lemma 3.4), and for `y ∉ ran A^*` Proposition 5.1 with
  `C = A`, `α = 0`, `x = 1` (so that `ran (A^* − ᾱ) = ran A^*`) gives the lattice `1 ⊕ 2²`. The gaps are
  `ℂ_a = ℂ ⊕ 0 ⊕ 0`, `(ℂ_a ⊕ ℂ_b) ⊖ ℂ_a = 0 ⊕ ℂ ⊕ 0` (one-dimensional) and `(ℂ_a ⊕ ℓ²) ⊖ ℂ_a ⊇ 0 ⊕ 0 ⊕ ℓ²`
  (infinite-dimensional).
* Lemma 6.5 and Theorem 6.7 with its last sentence: their hypotheses on `A` (a nonzero WOT cluster point of
  `A^{m_n} / ‖A^{m_n}‖` and `sup_n ‖A^{m_n − 1}‖ / ‖A^{m_n}‖ < ∞`) are part of the properties `PropsA5S` of `A`,
  and `ℓ²` is separable and infinite-dimensional.
-/

namespace ISP

open scoped InnerProductSpace

namespace ConstructionV1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `ℂ ⊕ 0 ⊆ ℂ ⊕ K` is one-dimensional. -/
theorem finrank_firstSummand {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Module.finrank ℂ (firstSummand : Submodule ℂ (WithLp 2 (ℂ × K))) = 1 := by
  have hEq : (firstSummand : Submodule ℂ (WithLp 2 (ℂ × K))) =
      ℂ ∙ (WithLp.toLp 2 ((1 : ℂ), (0 : K)) : WithLp 2 (ℂ × K)) := by
    apply le_antisymm
    · intro z hz
      have hz2 : z.snd = 0 := AddTopAux.mem_firstSummand.1 hz
      refine Submodule.mem_span_singleton.mpr ⟨z.fst, ?_⟩
      refine AddTopAux.ext_fst_snd ?_ ?_
      · show z.fst • (1 : ℂ) = z.fst
        rw [smul_eq_mul, mul_one]
      · show z.fst • (0 : K) = z.snd
        rw [smul_zero, hz2]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact AddTopAux.mem_firstSummand.2 rfl
  rw [hEq]
  refine finrank_span_singleton fun h => ?_
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg (fun z : WithLp 2 (ℂ × K) => z.fst) h)

/-- `(ℂ_a ⊕ ℂ_b) ⊖ ℂ_a = 0 ⊕ ℂ ⊕ 0` is one-dimensional. -/
theorem finrank_gap_b :
    Module.finrank ℂ ↥((prodSub ⊤ firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H)))) ⊓
      (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H))))ᗮ) = 1 := by
  have hEq : ((prodSub ⊤ firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H)))) ⊓
      (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H))))ᗮ) =
      ℂ ∙ (WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((1 : ℂ), (0 : H))) :
        WithLp 2 (ℂ × WithLp 2 (ℂ × H))) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
      have hzs : z.snd.snd = 0 := AddTopAux.mem_firstSummand.1 (AddTopAux.mem_prodSub.1 hz1).2
      have hzf : z.fst = 0 := by
        have h := Submodule.inner_right_of_mem_orthogonal
          (AddTopAux.mem_firstSummand.2 rfl : (WithLp.toLp 2 (z.fst, (0 : WithLp 2 (ℂ × H))) :
            WithLp 2 (ℂ × WithLp 2 (ℂ × H))) ∈ firstSummand) hz2
        have h' : ⟪z.fst, z.fst⟫_ℂ + ⟪(0 : WithLp 2 (ℂ × H)), z.snd⟫_ℂ = 0 := h
        rw [inner_zero_left, add_zero] at h'
        exact inner_self_eq_zero.mp h'
      refine Submodule.mem_span_singleton.mpr ⟨z.snd.fst, ?_⟩
      refine AddTopAux.ext_fst_snd ?_ (AddTopAux.ext_fst_snd ?_ ?_)
      · show z.snd.fst • (0 : ℂ) = z.fst
        rw [smul_zero, hzf]
      · show z.snd.fst • (1 : ℂ) = z.snd.fst
        rw [smul_eq_mul, mul_one]
      · show z.snd.fst • (0 : H) = z.snd.snd
        rw [smul_zero, hzs]
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf]
      refine ⟨AddTopAux.mem_prodSub.2 ⟨Submodule.mem_top, AddTopAux.mem_firstSummand.2 rfl⟩, ?_⟩
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu2 : u.snd = 0 := AddTopAux.mem_firstSummand.1 hu
      show ⟪u.fst, (0 : ℂ)⟫_ℂ + ⟪u.snd, WithLp.toLp 2 ((1 : ℂ), (0 : H))⟫_ℂ = 0
      rw [hu2, inner_zero_right, inner_zero_left, add_zero]
  rw [hEq]
  refine finrank_span_singleton fun h => ?_
  exact one_ne_zero (show (1 : ℂ) = 0 from
    congrArg (fun z : WithLp 2 (ℂ × WithLp 2 (ℂ × H)) => z.snd.fst) h)

/-- `(ℂ_a ⊕ H) ⊖ ℂ_a ⊇ 0 ⊕ 0 ⊕ H` is infinite-dimensional if `H` is. -/
theorem not_finiteDimensional_gap_c (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ ↥((prodSub ⊤ (prodSub ⊥ ⊤) : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H)))) ⊓
      (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H))))ᗮ) := by
  refine PentagonProof.not_finiteDimensional_of_injective hinf _
    ((AddTopAux.inr₂ : WithLp 2 (ℂ × H) →ₗ[ℂ] WithLp 2 (ℂ × WithLp 2 (ℂ × H))) ∘ₗ
      (AddTopAux.inr₂ : H →ₗ[ℂ] WithLp 2 (ℂ × H)))
    (fun _ _ hab => congrArg (fun z : WithLp 2 (ℂ × WithLp 2 (ℂ × H)) => z.snd.snd) hab)
    (fun y => Submodule.mem_inf.mpr ⟨AddTopAux.mem_prodSub.2 ⟨Submodule.mem_top,
      AddTopAux.mem_prodSub.2 ⟨(Submodule.mem_bot ℂ).2 rfl, Submodule.mem_top⟩⟩, ?_⟩)
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hu2 : u.snd = 0 := AddTopAux.mem_firstSummand.1 hu
  show ⟪u.fst, (0 : ℂ)⟫_ℂ + ⟪u.snd, WithLp.toLp 2 ((0 : ℂ), y)⟫_ℂ = 0
  rw [hu2, inner_zero_right, inner_zero_left, add_zero]

end ConstructionV1

open ConstructionV1 in
/-- **Proposition 5.1**, last sentence, for the operator of the construction. -/
theorem prop_V_construction : stmt_prop_V_construction := by
  intro c hc htr
  have hinf : ¬ FiniteDimensional ℂ ell2 := ThmABProof.ell2_not_finiteDimensional
  have hns := (abasic_construction c hc htr).2.2.2.2.1
  refine ⟨?_, fun y hy => ⟨?_, finrank_firstSummand, finrank_gap_b, not_finiteDimensional_gap_c hinf⟩⟩
  · obtain ⟨y, hy⟩ : ∃ y : ell2, ∀ x, ContinuousLinearMap.adjoint c.A x ≠ y := by
      by_contra hcon
      apply hns
      intro y
      by_contra hy
      exact hcon ⟨y, fun x hx => hy ⟨x, hx⟩⟩
    refine ⟨y, fun hmem => ?_⟩
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hmem
    exact hy x hx
  · exact prop_V ell2 c.A 0 1 y hinf htr one_ne_zero (by rw [map_zero, zero_smul, sub_zero]; exact hy)

/-- **Lemma 6.5**, its example, for the operator of the construction. -/
theorem lem_disjoint_construction : stmt_lem_disjoint_construction := by
  intro c x₁ κ hc htr hx₁ hκ
  obtain ⟨-, m, _, _, hm, -, -, -, hW, hbdd, -⟩ := propsA5S_of_construction c hc htr
  have hsep : TopologicalSpace.SeparableSpace ell2 := ThmABProof.ell2_separableSpace
  exact lem_disjoint ell2 c.A m x₁ κ ThmABProof.ell2_not_finiteDimensional htr hm hW hbdd hx₁ hκ

/-- **Theorem 6.7**, including its last sentence, for the operator of the construction. -/
theorem thm_pentagon_construction : stmt_thm_pentagon_construction := by
  intro c x₁ U hc htr hx₁ hran
  obtain ⟨-, m, _, _, hm, -, -, -, hW, hbdd, -⟩ := propsA5S_of_construction c hc htr
  have hsep : TopologicalSpace.SeparableSpace ell2 := ThmABProof.ell2_separableSpace
  have hinf : ¬ FiniteDimensional ℂ ell2 := ThmABProof.ell2_not_finiteDimensional
  have hP := thm_pentagon ell2 c.A m x₁ U hinf htr hm hW hbdd hx₁ hran
  have hL := thm_pentagon_last ell2 c.A m x₁ U hinf htr hm hW hbdd hx₁ hran
  exact ⟨hP.1, fun V hV => ⟨hP.2 V hV, hL V hV⟩⟩

end ISP
