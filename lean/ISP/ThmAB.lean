import ISP.Spec6
import ISP.ThmD
import ISP.Jordan
import ISP.Pentagon

/-!
# Theorem A (first part) and Theorem B for an operator with the properties of §3

Let `A` be an operator on `ℓ²` with the properties `PropsA5S A` (transitive, persistent powers, a
nonzero WOT cluster point of the normalized powers, bounded ratios, `0 ∈ σ(A)`).

* `ℓ²` is infinite-dimensional (the standard Hilbert basis is an infinite orthonormal family), and it
  is separable (the span of the standard Hilbert basis, a countable set, is dense).
* **Theorem A** (first part): Proposition 4.3 applies, since
  `|⟨A^{m_n} ξ, ζ⟩| ≥ Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖ / 2`. Each gap
  `H^{(k+1)} ⊖ H^{(k)}` contains the vectors supported on the coordinate `k`, a copy of `ℓ²`, so it is
  infinite-dimensional.
* **Theorem B**: by Lemma 2.1(a), `A` is injective with dense range; the range is not closed, since
  otherwise `A` would be bijective, hence invertible (open mapping theorem), contradicting
  `0 ∈ σ(A)`. Lemma 6.3 (taken as a hypothesis) gives `x₁ ∉ ran A` and a unitary `U` with
  `U(ran A) = ran [A, x₁]`, and Theorem 6.7 gives `V` and the pentagon.
-/

namespace ISP

open scoped InnerProductSpace

namespace ThmABProof

/-! ### `ℓ²` -/

/-- `ℓ²` is infinite-dimensional. -/
theorem ell2_not_finiteDimensional : ¬ FiniteDimensional ℂ ell2 := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
    (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent

theorem two_le_rank_ell2 : 2 ≤ Module.rank ℂ ell2 :=
  le_trans Cardinal.ofNat_le_aleph0
    (not_lt.mp fun h => ell2_not_finiteDimensional (Module.rank_lt_aleph0_iff.mp h))

/-- `ℓ²` is separable: the span of the standard Hilbert basis, a countable set, is dense. -/
theorem ell2_separableSpace : TopologicalSpace.SeparableSpace ell2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hs : TopologicalSpace.IsSeparable (Set.range (default : HilbertBasis ℕ ℂ ell2)) :=
    (Set.countable_range _).isSeparable
  have h2 := (hs.span (R := ℂ)).closure
  have h3 : closure ((Submodule.span ℂ (Set.range (default : HilbertBasis ℕ ℂ ell2))) :
      Set ell2) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, (default : HilbertBasis ℕ ℂ ell2).dense_span,
      Submodule.top_coe]
  rwa [h3] at h2

/-! ### The gaps of the chain `H^{(k)}` -/

section Gap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The embedding of `H` as the coordinate `i` of `H^n`. -/
noncomputable def singleAt {n : ℕ} (i : Fin n) : H →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin n => H) i

theorem singleAt_apply {n : ℕ} (i : Fin n) (x : H) (j : Fin n) :
    singleAt i x j = if j = i then x else 0 := by
  have h : singleAt i x j = (Pi.single i x : Fin n → H) j := rfl
  rw [h, Pi.single_apply]

/-- The gap `H^{(k+1)} ⊖ H^{(k)}` contains a copy of `H`. -/
theorem gap_not_finiteDimensional (hinf : ¬ FiniteDimensional ℂ H) {n k : ℕ} (hk : k < n) :
    ¬ FiniteDimensional ℂ ↥(jordanSub H n (k + 1) ⊓ (jordanSub H n k)ᗮ) := by
  refine PentagonProof.not_finiteDimensional_of_injective hinf _
    ((singleAt (H := H) (⟨k, hk⟩ : Fin n) : H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) :
      H →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H)) ?_ ?_
  · intro x y hxy
    have h := congrArg (fun z : PiLp 2 (fun _ : Fin n => H) => z ⟨k, hk⟩) hxy
    simpa [singleAt_apply] using h
  · intro x
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [JordanProof.mem_jordanSub]
      intro j hj
      show singleAt (⟨k, hk⟩ : Fin n) x j = 0
      have hjk : ¬ j = ⟨k, hk⟩ := fun hjk => by
        have hjv : j.val = k := by rw [hjk]
        omega
      rw [singleAt_apply, ite_eq_right hjk]
    · rw [Submodule.mem_orthogonal]
      intro z hz
      rw [JordanProof.mem_jordanSub] at hz
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      show ⟪z j, singleAt (⟨k, hk⟩ : Fin n) x j⟫_ℂ = 0
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        rw [hz ⟨k, hk⟩ le_rfl, inner_zero_left]
      · rw [singleAt_apply, ite_eq_right hjk, inner_zero_right]

end Gap

end ThmABProof

open ThmABProof in
/-- **Theorem A**, first part, for an operator with the properties of §3. -/
theorem thmA_first : stmt_thmA_first := by
  intro A hA n hn
  obtain ⟨htr, m, ξ, ζ, hm, hξ, hζ, hpers, -, -, -⟩ := hA
  have hinf : ¬ FiniteDimensional ℂ ell2 := ell2_not_finiteDimensional
  have hsep : TopologicalSpace.SeparableSpace ell2 := ell2_separableSpace
  refine ⟨prop_jordan ell2 A hinf htr ⟨m, ξ, ζ, 1 / 2, hm, hξ, hζ, by norm_num, fun k => ?_⟩ n hn,
    fun k hk => gap_not_finiteDimensional hinf hk⟩
  calc 1 / 2 * ‖A ^ m k‖ = ‖A ^ m k‖ / 2 := by ring
    _ ≤ RCLike.re ⟪ζ, (A ^ m k) ξ⟫_ℂ := (hpers k).2
    _ ≤ ‖⟪ζ, (A ^ m k) ξ⟫_ℂ‖ := RCLike.re_le_norm _
    _ = ‖⟪(A ^ m k) ξ, ζ⟫_ℂ‖ := norm_inner_symm _ _

open ThmABProof in
/-- **Theorem B**, for an operator with the properties of §3, from Lemma 6.3. -/
theorem thmB_of_hotel (hH : stmt_lem_hotel.{0}) : stmt_thmB := by
  intro A hA
  obtain ⟨htr, m, ξ, ζ, hm, hξ, hζ, hpers, hW, hbdd, hnu⟩ := hA
  have hinf : ¬ FiniteDimensional ℂ ell2 := ell2_not_finiteDimensional
  have hsep : TopologicalSpace.SeparableSpace ell2 := ell2_separableSpace
  obtain ⟨hinj, hdense, -, -, -⟩ := lem_gaps_a ell2 A htr two_le_rank_ell2
  have hdense' : Dense (LinearMap.range (A : ell2 →ₗ[ℂ] ell2) : Set ell2) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact hdense
  -- the range of `A` is not closed
  have hnc : ¬ IsClosed (LinearMap.range (A : ell2 →ₗ[ℂ] ell2) : Set ell2) := by
    intro hcl
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hcl
    have h1 : Set.range A = Set.univ := by
      rw [← hcl.closure_eq, hdense.closure_eq]
    exact hnu (ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, Set.range_eq_univ.1 h1⟩)
  -- Lemma 6.3 and Theorem 6.7
  obtain ⟨x₁, U, hx₁, hran⟩ := hH ell2 A hinj hdense' hnc
  obtain ⟨⟨V, hV⟩, hpent⟩ := thm_pentagon ell2 A m x₁ U hinf htr hm hW hbdd hx₁ hran
  exact ⟨x₁, U, (V : ell2 →L[ℂ] WithLp 2 (ell2 × ℂ)), hx₁, hran, hV, hpent _ hV⟩

end ISP
