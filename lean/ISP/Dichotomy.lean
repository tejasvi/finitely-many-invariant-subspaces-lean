import ISP.Spec

/-!
# Proposition 2.3 (dichotomy) and Corollary 2.4, from Lemma 2.1 and Proposition 2.2

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem" (version 1), §2.2.

* If `H` is finite-dimensional, Proposition 2.2 (first part) gives `Lat T ≅ ∏_λ C_{n_λ+1}`, and the
  finite set of eigenvalues is re-indexed by `Fin r`.
* If `H` is infinite-dimensional, take `M` maximal among the finite-dimensional members of `Lat T`
  and `N` minimal among the members of `Lat T` strictly above `M`. Then `M ⊂ N` is a covering pair,
  and the gap `N ⊖ M` is infinite-dimensional (otherwise `N = M ⊕ (N ⊖ M)` would be
  finite-dimensional). Lemma 2.1(b) makes the compression to the gap transitive, and Lemma 2.1(a),
  applied to the compression on the gap (a Hilbert space), makes the gap separable.
* Corollary 2.4: a pentagon or `1 ⊕ 2²` is a finite `Lat T`; in finite dimensions Proposition 2.2
  (third part) excludes both, so the second alternative of the dichotomy holds.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace Dichotomy

section Lat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem bot_mem_lat (T : H →L[ℂ] H) : (⊥ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.bot_coe]
    exact isClosed_singleton
  · intro x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

theorem top_mem_lat (T : H →L[ℂ] H) : (⊤ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.top_coe]
    exact isClosed_univ
  · intro x _
    exact Submodule.mem_top

/-- `N ⊖ M` is closed when `N` is closed. -/
theorem isClosed_gap {M N : Submodule ℂ H} (hN : IsClosed (N : Set H)) :
    IsClosed ((N ⊓ Mᗮ : Submodule ℂ H) : Set H) := by
  rw [Submodule.coe_inf]
  exact hN.inter (Submodule.isClosed_orthogonal M)

end Lat

/-- Re-indexing a product of ordered types along an equivalence of the index types. -/
def piReindex {α β : Type*} (P : α → Type*) [∀ a, LE (P a)] (e : α ≃ β) :
    ((a : α) → P a) ≃o ((b : β) → P (e.symm b)) where
  toEquiv := Equiv.piCongrLeft' P e
  map_rel_iff' := by
    intro f g
    show (∀ b, f (e.symm b) ≤ g (e.symm b)) ↔ ∀ a, f a ≤ g a
    constructor
    · intro h a
      have h' := h (e a)
      rw [Equiv.symm_apply_apply] at h'
      exact h'
    · intro h b
      exact h (e.symm b)

/-- A product of finite chains indexed by a finite type is a product indexed by some `Fin r`. -/
theorem exists_fin_reindex {L S : Type*} [LE L] [Finite S] (g : S → ℕ)
    (iso : L ≃o ((μ : S) → Fin (g μ + 1))) :
    ∃ (r : ℕ) (n : Fin r → ℕ), Nonempty (L ≃o ((i : Fin r) → Fin (n i + 1))) :=
  ⟨Nat.card S, fun i => g ((Finite.equivFin S).symm i),
    ⟨iso.trans (piReindex (fun μ : S => Fin (g μ + 1)) (Finite.equivFin S))⟩⟩

/-- The finite-dimensional alternative, from Proposition 2.2 (first part). -/
theorem fin_case (hm : stmt_prop_matrices.{u}) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) (hfin : (Lat T).Finite) :
    ∃ (r : ℕ) (n : Fin r → ℕ), Nonempty (↥(Lat T) ≃o ((i : Fin r) → Fin (n i + 1))) := by
  obtain ⟨-, ⟨iso⟩⟩ := hm.1 H T hfin
  have : Finite {μ : ℂ // Module.End.HasEigenvalue (T : H →ₗ[ℂ] H) μ} :=
    (Module.End.finite_hasEigenvalue (T : H →ₗ[ℂ] H)).to_subtype
  exact exists_fin_reindex _ iso

/-- The infinite-dimensional alternative, from Lemma 2.1: some gap is infinite-dimensional and
separable, and the compression of `T` to it is transitive. -/
theorem exists_gap (ha : stmt_lem_gaps_a.{u}) (hb : stmt_lem_gaps_b.{u}) (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hfin : (Lat T).Finite) (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ M N : Submodule ℂ H, IsCoverIn T M N ∧ ¬ FiniteDimensional ℂ ↥(N ⊓ Mᗮ) ∧
      TopologicalSpace.SeparableSpace ↥(N ⊓ Mᗮ) ∧
      ∃ _ : (N ⊓ Mᗮ).HasOrthogonalProjection, IsTransitive (compression T (N ⊓ Mᗮ)) := by
  -- `M`: a maximal finite-dimensional member of `Lat T`
  have hSfin : ({M | M ∈ Lat T ∧ FiniteDimensional ℂ ↥M} : Set (Submodule ℂ H)).Finite :=
    hfin.subset (fun M hM => hM.1)
  obtain ⟨M, ⟨hMlat, hMfd⟩, hMmax⟩ := hSfin.exists_maximal ⟨⊥, bot_mem_lat T, inferInstance⟩
  have : FiniteDimensional ℂ ↥M := hMfd
  have hMtop : M < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    rintro rfl
    exact hinf (Module.Finite.equiv Submodule.topEquiv)
  -- `N`: a minimal member of `Lat T` strictly above `M`
  have hUfin : ({N | N ∈ Lat T ∧ M < N} : Set (Submodule ℂ H)).Finite :=
    hfin.subset (fun N hN => hN.1)
  obtain ⟨N, ⟨hNlat, hMN⟩, hNmin⟩ := hUfin.exists_minimal ⟨⊤, top_mem_lat T, hMtop⟩
  have hcov : IsCoverIn T M N := by
    refine ⟨hMlat, hNlat, hMN, ?_⟩
    intro L hL hML hLN
    rcases eq_or_lt_of_le hML with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm hLN (hNmin ⟨hL, h⟩ hLN))
  -- the gap `N ⊖ M` is infinite-dimensional
  have hgap : ¬ FiniteDimensional ℂ ↥(N ⊓ Mᗮ) := by
    intro hfd
    have : CompleteSpace ↥M := hMlat.1.completeSpace_coe
    have hsup : M ⊔ Mᗮ ⊓ N = N :=
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hMN.le
    rw [inf_comm] at hsup
    have hNfd : FiniteDimensional ℂ ↥N := by
      rw [← hsup]
      infer_instance
    exact not_le_of_gt hMN (hMmax ⟨hNlat, hNfd⟩ hMN.le)
  -- the gap is a Hilbert space
  have hKc : IsClosed ((N ⊓ Mᗮ : Submodule ℂ H) : Set H) := isClosed_gap hNlat.1
  have : CompleteSpace ↥(N ⊓ Mᗮ) := hKc.completeSpace_coe
  -- Lemma 2.1(b): the compression to the gap is transitive
  have htr : IsTransitive (compression T (N ⊓ Mᗮ)) := (hb H T M N hcov).1
  -- Lemma 2.1(a), on the gap: the gap is separable
  have hsep : TopologicalSpace.SeparableSpace ↥(N ⊓ Mᗮ) := by
    refine (ha ↥(N ⊓ Mᗮ) (compression T (N ⊓ Mᗮ)) htr ?_).2.2.2.2
    exact le_trans Cardinal.ofNat_le_aleph0
      (not_lt.mp fun h => hgap (Module.rank_lt_aleph0_iff.mp h))
  exact ⟨M, N, hcov, hgap, hsep, inferInstance, htr⟩

end Dichotomy

open Dichotomy

/-- **Proposition 2.3** (dichotomy), from Lemma 2.1 and Proposition 2.2. -/
theorem prop_dichotomy_of (ha : stmt_lem_gaps_a.{u}) (hb : stmt_lem_gaps_b.{u})
    (hm : stmt_prop_matrices.{u}) : stmt_prop_dichotomy.{u} := by
  intro H _ _ _ T hfin
  by_cases hfd : FiniteDimensional ℂ H
  · exact Or.inl ⟨hfd, fin_case hm H T hfin⟩
  · exact Or.inr (exists_gap ha hb H T hfin hfd)

/-- **Corollary 2.4**, from Lemma 2.1 and Proposition 2.2. -/
theorem cor_needtransitive_of (ha : stmt_lem_gaps_a.{u}) (hb : stmt_lem_gaps_b.{u})
    (hm : stmt_prop_matrices.{u}) : stmt_cor_needtransitive.{u} := by
  intro H _ _ _ T hT
  have hfin : (Lat T).Finite := by
    rcases hT with ⟨A, B, C, hP⟩ | ⟨D, X, Y, hO⟩
    · rw [hP.1]
      exact Set.toFinite _
    · rw [hO.1]
      exact Set.toFinite _
  by_cases hfd : FiniteDimensional ℂ H
  · exfalso
    obtain ⟨-, hP5, hO5⟩ := hm.2.2 H T hfin
    rcases hT with ⟨A, B, C, hP⟩ | ⟨D, X, Y, hO⟩
    · exact hP5 A B C hP
    · exact hO5 D X Y hO
  · exact exists_gap ha hb H T hfin hfd

end ISP
