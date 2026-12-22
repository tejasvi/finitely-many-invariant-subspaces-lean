import ISP.Spec14
import ISP.Construction
import ISP.Abasic
import ISP.Ratios
import ISP.LevelEstimate

/-!
# Theorem 5.7 and Example 5.8 for the operators of the construction of [10]

Let the data `c` satisfy the facts (P1)–(P4), condition (S) (`IsA5Construction c`) and (Q), and let `A` be
transitive. Then `A` has the properties `IsKBase` of §5.3:

* `ℓ²` is infinite-dimensional, and `‖A‖ ≤ 1` is part of (P4);
* `A` is quasinilpotent by Lemma 3.4 under (Q);
* Lemma 3.1 gives persistent powers along `m'_ℓ = m_{ℓ+1}` with the unit vectors `J_1 ξ`, `J_1 ζ`;
* Lemma 3.3 gives, for every `s`, the bounded ratios along `m'_ℓ` (the index `n = ℓ + 1 ≥ 1`).

Theorem 5.7 and Example 5.8, in their general forms, then apply on the separable space `ℓ²`.
-/

namespace ISP

open scoped InnerProductSpace

/-- For data satisfying (P1)–(P4), (S) and (Q) whose operator `A` is transitive, `A` has the properties `IsKBase`
of §5.3. -/
theorem isKBase_construction : stmt_isKBase_construction := by
  intro c hc hQ htr
  obtain ⟨hm, ξ, ζ, hξ, hζ, hpers⟩ := lem_persistent_of level_estimate c hc
  have hnorm : ‖c.A‖ ≤ 1 := hc.2.2.2.2.2.2.2.2.1
  have hqn : spectralRadius ℂ c.A = 0 :=
    (abasic_construction_of abasic_gen.{0} abasic_qn_gen.{0} c hc htr).2.2.2.2.2.2.2 hQ
  refine ⟨ThmABProof.ell2_not_finiteDimensional, htr, hnorm, hqn, fun ℓ => mSeq c.D (ℓ + 1),
    c.J 1 ξ, c.J 1 ζ, hm.comp (Filter.tendsto_add_atTop_nat 1), ?_, ?_,
    fun ℓ => hpers (ℓ + 1) (by omega), ?_⟩
  · rw [LinearIsometry.norm_map]
    exact hξ
  · rw [LinearIsometry.norm_map]
    exact hζ
  · intro s
    obtain ⟨B, hB⟩ := lem_ratios_of level_estimate c hc s
    refine ⟨B, ?_⟩
    rintro r ⟨ℓ, hs, rfl⟩
    exact hB ⟨ℓ + 1, by omega, hs, rfl⟩

/-- **Theorem 5.7** (with Lemma 5.5) for the class `𝒦` built from the operator of data satisfying (P1)–(P4), (S)
and (Q), if it is transitive: the general form applied on `ℓ²`. -/
theorem thm_K_construction_of (hK : stmt_thm_K) : stmt_thm_K_construction := by
  intro c hc hQ htr t ht
  have := ThmABProof.ell2_separableSpace
  exact hK ell2 c.A (isKBase_construction c hc hQ htr) t ht

/-- **Example 5.8** (i) and (iii) for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive:
the general form applied on `ℓ²`. -/
theorem ex_K_construction_of (hE : stmt_ex_K) : stmt_ex_K_construction := by
  intro c hc hQ htr
  have := ThmABProof.ell2_separableSpace
  exact hE ell2 c.A (isKBase_construction c hc hQ htr)

end ISP
