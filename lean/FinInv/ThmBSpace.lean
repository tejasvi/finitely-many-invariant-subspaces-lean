import FinInv.ThmBGen

/-!
# The space of the operator in Theorem B

The three statements after Theorem B (`thmB`) of T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo
10.5281/zenodo.25516295): "The space of `T` is then separable, and `T` can be taken on `ℓ²` if and only if (a) holds for
at least one `i`. If (b) holds for all `i`, then `T` is an operator on a finite-dimensional space, …" The
sentence goes on: "and Theorem B is the result of" Brickman and Fillmore. For this see `ThmB.thmB_fd`
(`FinInv/ThmBSuffMain.lean`).

* `stmt_thmB_separable`: if `LatL T ≅ (L, t)` for a finite labelled lattice, the space of `T` is separable.
* `stmt_thmB_ell2`: for `Σ`, `(L, t)` and a decomposition `(L, t) ≅ ∏_i (L_i, t_i)` as in Theorem B, the following are
  equivalent: there is a bounded operator `T` on `ℓ²` with `σ(T) = Σ` and `LatL T ≅ (L, t)`; (a) holds for some `i`;
  `(L, t)` has an `∞`-cover.
* `stmt_thmB_fin_dim`: if (b) holds for all `i`, the space of every `T` with `LatL T ≅ (L, t)` is finite-dimensional.

Reading of the second statement. "(a) holds for at least one `i`" refers to the given decomposition. The third condition
does not mention the decomposition, so the answer is the same for every decomposition of `(L, t)` as in Theorem B, and
the readings "for the given decomposition" and "for some decomposition" are equivalent.

Encoding. The hypotheses on `Σ`, `(L, t)` and the decomposition are those of `stmt_thmB_suff`
(`FinInv/SpecThmBSuff.lean`), with the data of the decomposition as variables. In the first and the third statement the
space of `T` is in an arbitrary universe, and the spectrum of `T` is not used.

Proofs. `infCover_iff`: `(L, t)` has an `∞`-cover iff the space of `T` is infinite-dimensional; by Lemma 2.1 a gap in a
finite-dimensional space is one-dimensional, and by (L1) (Proposition 2.2) an operator on an infinite-dimensional space
has an `∞`-cover. `exists_a_iff`: (a) holds for some `i` iff `(L, t)` has an `∞`-cover, by (L1) for `t_i`. The operator
on `ℓ²` comes from Theorem B (`thmB_suff`) and a unitary map of its space onto `ℓ²` (`Op.exists_ell2_of`).
-/

namespace FinInv
namespace ThmB

open ISP

universe u

/-- The space of an operator `T` with `LatL T ≅ (L, t)`, `L` finite, is separable. -/
def stmt_thmB_separable : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ), IsLatL T L t →
    TopologicalSpace.SeparableSpace H

/-- For a decomposition of `(L, t)` as in Theorem B: `T` can be taken on `ℓ²` if and only if (a) holds for at least one
`i`, and if and only if `(L, t)` has an `∞`-cover. -/
def stmt_thmB_ell2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ),
    Sig.Nonempty → IsCompact Sig →
    ∀ (c : ℕ) (Sg : Fin c → Set ℂ),
      Function.Injective Sg → (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) →
      (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) →
      ∀ (Li : Fin c → Type) [∀ i, Lattice (Li i)] [∀ i, BoundedOrder (Li i)] [∀ i, Fintype (Li i)]
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) →
        (∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
          ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) →
        ((∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ IsLatL T L t) ↔
          ∃ i, Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∧
        ((∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ IsLatL T L t) ↔ ∃ x y : L, x ⋖ y ∧ t x y = ⊤)

/-- If (b) holds for all `i` in a decomposition of `(L, t)`, the space of every `T` with `LatL T ≅ (L, t)` is
finite-dimensional. The one-point sets `Sg i` need not be the components of the spectrum of `T`; so this is more general
than the statement in the paper. -/
def stmt_thmB_fin_dim : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (c : ℕ) (Sg : Fin c → Set ℂ)
    (Li : Fin c → Type) [∀ i, Lattice (Li i)] [∀ i, BoundedOrder (Li i)] [∀ i, Fintype (Li i)]
    (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
    (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) →
    (∀ i, ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
      ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) →
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H), IsLatL T L t →
      FiniteDimensional ℂ H

/-! ### Proofs -/

/-- If `LatL T ≅ (L, t)`, then `(L, t)` has an `∞`-cover if and only if the space of `T` is infinite-dimensional. -/
theorem infCover_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {t : L → L → WithTop ℂ} (hL : IsLatL T L t) :
    (∃ x y : L, x ⋖ y ∧ t x y = ⊤) ↔ ¬ FiniteDimensional ℂ H := by
  obtain ⟨e, he⟩ := hL
  constructor
  · rintro ⟨x, y, hxy, ht⟩ hfd
    have hcov : IsCoverIn T (e x : Submodule ℂ H) (e y) :=
      Nec.covBy_iff_isCoverIn.1 ((apply_covBy_apply_iff e).2 hxy)
    obtain ⟨-, hdim, huniq⟩ := lem_gaps H T _ _ hcov
    rcases hdim with h1 | h1
    · obtain ⟨μ, hμ, -⟩ := huniq h1
      have h2 := (he x y hxy μ).2 ⟨h1, hμ⟩
      rw [ht] at h2
      exact WithTop.top_ne_coe h2
    · exact h1 inferInstance
  · intro hinf
    have hfin : (Lat T).Finite := Set.finite_coe_iff.1 (Finite.of_equiv L e.toEquiv)
    -- a labelled lattice in the universe of `H`
    obtain ⟨L₂, _, _, _, t₂, hL₂⟩ := latl_exists H T hfin
    obtain ⟨n, c, hc⟩ := ISP.DoubCore.exists_isMaxChain (bot_le : (⊥ : L₂) ≤ ⊤)
    obtain ⟨i, hi, hti⟩ := ((prop_nec H T hinf hfin).2 L₂ t₂ hL₂).1.1 n c hc
    obtain ⟨e₂, he₂⟩ := hL₂
    have hxy := hc.2.2 i hi
    have hxy' : e.symm (e₂ (c i)) ⋖ e.symm (e₂ (c (i + 1))) :=
      (apply_covBy_apply_iff e.symm).2 ((apply_covBy_apply_iff e₂).2 hxy)
    refine ⟨_, _, hxy', ?_⟩
    by_contra h
    obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.1 h
    have h1 := (he _ _ hxy' μ).1 hμ.symm
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    have h2 := (he₂ _ _ hxy μ).2 h1
    rw [hti] at h2
    exact WithTop.top_ne_coe h2

/-- The first statement after Theorem B: the space of `T` is separable. -/
theorem thmB_separable : stmt_thmB_separable.{u} := by
  intro H _ _ _ T L _ _ _ t ⟨e, _⟩
  exact Nec.separable_of_finite (Set.finite_coe_iff.1 (Finite.of_equiv L e.toEquiv))

/-- For a decomposition as in Theorem B, (a) holds for some `i` if and only if `(L, t)` has an `∞`-cover. -/
theorem exists_a_iff {L : Type} [Lattice L] {t : L → L → WithTop ℂ} {c : ℕ} {Sg : Fin c → Set ℂ} {Li : Fin c → Type}
    [∀ i, Lattice (Li i)] [∀ i, BoundedOrder (Li i)] [∀ i, Fintype (Li i)] {ti : ∀ i, Li i → Li i → WithTop ℂ}
    (e : L ≃o ((i : Fin c) → Li i))
    (hl : ∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i))
    (hfac : ∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
      ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
        ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) :
    (∃ i, Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ↔ ∃ x y : L, x ⋖ y ∧ t x y = ⊤ := by
  classical
  constructor
  · rintro ⟨i, hA, -⟩
    obtain ⟨n, d, hd⟩ := ISP.DoubCore.exists_isMaxChain (bot_le : (⊥ : Li i) ≤ ⊤)
    obtain ⟨k, hk, htk⟩ := hA.1 n d hd
    have hcov := hd.2.2 k hk
    -- the cover of the product that changes the coordinate `i` only
    let u : ∀ j, Li j := Function.update (fun _ => ⊥) i (d k)
    let v : ∀ j, Li j := Function.update (fun _ => ⊥) i (d (k + 1))
    have hu : u i = d k := Function.update_self _ _ _
    have hv : v i = d (k + 1) := Function.update_self _ _ _
    have huv : u ⋖ v := by
      refine Pi.covBy_iff.2 ⟨i, by rw [hu, hv]; exact hcov, fun j hj => ?_⟩
      change Function.update (fun _ => ⊥) i (d k) j = Function.update (fun _ => ⊥) i (d (k + 1)) j
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hxy : e.symm u ⋖ e.symm v := (apply_covBy_apply_iff e.symm).2 huv
    refine ⟨_, _, hxy, ?_⟩
    rw [hl _ _ hxy i (by rw [e.apply_symm_apply, e.apply_symm_apply, hu, hv]; exact hcov.lt.ne), e.apply_symm_apply,
      e.apply_symm_apply, hu, hv]
    exact htk
  · rintro ⟨x, y, hxy, ht⟩
    obtain ⟨i, hi, -⟩ := Pi.covBy_iff.1 ((apply_covBy_apply_iff e).2 hxy)
    rcases hfac i with h | ⟨ω, -, -, -, hω⟩
    · exact ⟨i, h⟩
    · rw [hl x y hxy i hi.lt.ne, hω _ _ hi] at ht
      exact absurd ht WithTop.coe_ne_top

/-- The second statement after Theorem B: when `T` can be taken on `ℓ²`. -/
theorem thmB_ell2 : stmt_thmB_ell2 := by
  intro L _ _ _ t Sig hne hc c Sg hinj hcomp hall Li _ _ _ ti e hl hfac
  have h1 := exists_a_iff e hl hfac
  have h2 : (∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ IsLatL T L t) ↔ ∃ x y : L, x ⋖ y ∧ t x y = ⊤ := by
    constructor
    · rintro ⟨T, -, hL⟩
      exact (infCover_iff hL).2 ISP.ThmABProof.ell2_not_finiteDimensional
    · intro h
      obtain ⟨H, _, _, _, T, hσ, hL⟩ :=
        thmB_suff L t Sig hne hc ⟨c, Sg, hinj, hcomp, hall, Li, inferInstance, inferInstance, inferInstance, ti, e, hl,
          hfac⟩
      have := thmB_separable H T L t hL
      exact Op.exists_ell2_of ((infCover_iff hL).1 h) hL hσ
  exact ⟨h2.trans h1.symm, h2⟩

/-- The third statement after Theorem B: if (b) holds for all `i`, the space of `T` is finite-dimensional. -/
theorem thmB_fin_dim : stmt_thmB_fin_dim.{u} := by
  intro L _ _ _ t c Sg Li _ _ _ ti e hl hb H _ _ _ T hL
  by_contra hinf
  obtain ⟨x, y, hxy, ht⟩ := (infCover_iff hL).2 hinf
  obtain ⟨i, hi, -⟩ := Pi.covBy_iff.1 ((apply_covBy_apply_iff e).2 hxy)
  obtain ⟨ω, -, -, -, hω⟩ := hb i
  rw [hl x y hxy i hi.lt.ne, hω _ _ hi] at ht
  exact WithTop.coe_ne_top ht

end ThmB
end FinInv
