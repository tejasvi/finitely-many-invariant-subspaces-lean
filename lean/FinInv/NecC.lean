import FinInv.NecB
import ISP.NecFull

/-!
# Proposition 2.2 and the necessity in Theorem A

Let `T` act on an infinite-dimensional Hilbert space `ℋ` with finite `Lat T`, and let `e : L ≃o Lat T` carry the
labelling `t` of a finite lattice `L` to the labels of `LatL T`. An order isomorphism maps covers to covers, joins to
closed spans of sums and meets to intersections, and a cover `x ⋖ y` is a `μ`-cover iff `e x ⋖ e y` is a cover with
one-dimensional gap and `(T − μ) e y ⊆ e x`.

* `ℋ` is separable (a maximal separable member of `Lat T` is `ℋ`).
* (L1): a maximal chain of `L` gives a maximal chain of `Lat T`, whose gaps are pairwise orthogonal and span `ℋ`, so
  one gap is infinite-dimensional (`ISP.cor_nec_abcd_of`).
* (L2): let `x ⋖ x'` be a `μ`-cover and `s ∈ L`. If `x ⊔ s ≠ x' ⊔ s`, then `x' ≰ x ⊔ s`. With `N' = N + ℂu` one
  has `N' ∨ K = (N ∨ K) + ℂu`, and Theorem 8.1(a) of "Attainable lattices after a counterexample to the invariant
  subspace problem" (`ISP.thm_nec_a`) shows that `x ⊔ s ⋖ (x ⊔ s) ⊔ x' = x' ⊔ s` is a `μ`-cover. Dually (Theorem
  8.1(b)), if `x ⊓ s ≠ x' ⊓ s`, then `x' ⊓ s ≰ x`, and `(x' ⊓ s) ⊓ x = x ⊓ s ⋖ x' ⊓ s` is a `μ`-cover.
* (L3): two `μ`-covers above (or below) the same element coincide (`ISP.cor_nec_abcd_of`).
* (L4): `[x, x'']` has the four elements `x, x', x''` and the preimage of `N + ℂw`.
* The finite labels lie in `σ(T)` by `eq:res`.
-/

namespace FinInv

open ISP

universe u

namespace Nec

section Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
  {L : Type*} [Lattice L] (e : L ≃o ↥(Lat T))

theorem iso_cover {x y : L} : x ⋖ y ↔ IsCoverIn T (e x : Submodule ℂ H) (e y) :=
  (apply_covBy_apply_iff e).symm.trans covBy_iff_isCoverIn

theorem iso_sup (x y : L) : (e (x ⊔ y) : Submodule ℂ H) = latSup (e x : Submodule ℂ H) (e y) := by
  apply le_antisymm
  · have hs : latSup (e x : Submodule ℂ H) (e y) ∈ Lat T := CorNecProof.latSup_mem_Lat (e x).2 (e y).2
    have h1 : x ⊔ y ≤ e.symm ⟨_, hs⟩ :=
      sup_le (e.le_symm_apply.2 (CorNecProof.le_latSup_left (e x : Submodule ℂ H) (e y)))
        (e.le_symm_apply.2 (CorNecProof.le_latSup_right (e x : Submodule ℂ H) (e y)))
    exact e.le_symm_apply.1 h1
  · exact CorNecProof.latSup_le (e (x ⊔ y)).2.1 (e.monotone le_sup_left) (e.monotone le_sup_right)

theorem iso_inf (x y : L) : (e (x ⊓ y) : Submodule ℂ H) = (e x : Submodule ℂ H) ⊓ e y := by
  apply le_antisymm
  · exact le_inf (e.monotone inf_le_left) (e.monotone inf_le_right)
  · have hs : (e x : Submodule ℂ H) ⊓ e y ∈ Lat T := CorNecProof.inf_mem_Lat (e x).2 (e y).2
    have hx : e.symm ⟨_, hs⟩ ≤ x := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact (inf_le_left : (e x : Submodule ℂ H) ⊓ e y ≤ e x)
    have hy : e.symm ⟨_, hs⟩ ≤ y := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact (inf_le_right : (e x : Submodule ℂ H) ⊓ e y ≤ e y)
    have h1 := e.le_iff_le.2 (le_inf hx hy)
    rw [e.apply_symm_apply] at h1
    exact h1

theorem iso_bot [OrderBot L] : (e ⊥ : Submodule ℂ H) = ⊥ := by
  refine le_bot_iff.1 ?_
  have h : (⊥ : L) ≤ e.symm ⟨⊥, GraphCrit.bot_mem_Lat T⟩ := bot_le
  exact e.le_symm_apply.1 h

theorem iso_top [OrderTop L] : (e ⊤ : Submodule ℂ H) = ⊤ := by
  refine top_le_iff.1 ?_
  have h : e.symm ⟨⊤, GraphCrit.top_mem_Lat T⟩ ≤ (⊤ : L) := le_top
  rw [← e.le_iff_le, e.apply_symm_apply] at h
  exact h

theorem iso_label {t : L → L → WithTop ℂ}
    (he : ∀ x y : L, x ⋖ y → IsGapLabel T (e x : Submodule ℂ H) (e y) (t x y)) {x y : L} (hxy : x ⋖ y)
    (μ : ℂ) : t x y = (μ : WithTop ℂ) ↔ IsOneCover T (e x : Submodule ℂ H) (e y) μ :=
  (he x y hxy μ).trans ⟨fun h => ⟨⟨(iso_cover e).1 hxy, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

end Transfer

end Nec

open Nec in
/-- **Proposition 2.2** (`prop:nec`). -/
theorem prop_nec : stmt_prop_nec.{u} := by
  intro H _ _ _ T hinf hfin
  refine ⟨separable_of_finite hfin, fun L _ _ _ t hL => ?_⟩
  obtain ⟨e, he⟩ := hL
  have hnec : stmt_thm_nec.{u} := thm_nec_of thm_nec_a (thm_nec_b_of_a thm_nec_a)
  have hcor := cor_nec_abcd_of hnec H T hinf hfin
  have hlab : ∀ {x y : L}, x ⋖ y → ∀ μ : ℂ,
      (t x y = (μ : WithTop ℂ) ↔ IsOneCover T (e x : Submodule ℂ H) (e y) μ) :=
    fun hxy μ => iso_label e he hxy μ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- (L1)
    intro n c hc
    have hchain : IsCoverChain T ⊥ ⊤ n (fun i => (e (c i) : Submodule ℂ H)) := by
      refine ⟨?_, ?_, fun i hi => (iso_cover e).1 (hc.2.2 i hi)⟩
      · show (e (c 0) : Submodule ℂ H) = ⊥
        rw [hc.1]
        exact iso_bot e
      · show (e (c n) : Submodule ℂ H) = ⊤
        rw [hc.2.1]
        exact iso_top e
    obtain ⟨i, hi, hinfc⟩ := hcor.1 n _ hchain
    refine ⟨i, hi, ?_⟩
    by_contra hne
    obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.1 hne
    have h1 := ((hlab (hc.2.2 i hi) μ).1 hμ.symm).1.2
    exact hinfc.2 (Module.finite_of_finrank_eq_succ h1)
  · -- (L2)
    intro μ x x' s hxx'
    have hone := (hlab hxx'.1 μ).1 hxx'.2
    have hth := hnec H T hfin _ _ μ hone
    constructor
    · intro hne
      have hy := (e (x ⊔ s)).2
      have hxy : (e x : Submodule ℂ H) ≤ e (x ⊔ s) := e.monotone le_sup_left
      have hx'y : ¬ (e x' : Submodule ℂ H) ≤ e (x ⊔ s) := fun h => hne (le_antisymm
        (sup_le_sup_right hxx'.1.le s) (sup_le (e.le_iff_le.1 h) le_sup_right))
      have h3 := (hth.1 _ hy hxy hx'y).2.2 _ ⟨hy, hxy, le_rfl⟩
      rw [← iso_sup e, sup_right_comm, sup_eq_right.2 hxx'.1.le] at h3
      exact ⟨(iso_cover e).2 h3.1.1, (hlab ((iso_cover e).2 h3.1.1) μ).2 h3⟩
    · intro hne
      have hz := (e (x' ⊓ s)).2
      have hzx' : (e (x' ⊓ s) : Submodule ℂ H) ≤ e x' := e.monotone inf_le_left
      have hzx : ¬ (e (x' ⊓ s) : Submodule ℂ H) ≤ e x := fun h => hne (le_antisymm
        (inf_le_inf_right s hxx'.1.le) (le_inf (e.le_iff_le.1 h) inf_le_right))
      have h3 := (hth.2.1 _ hz hzx' hzx).2.2 _ ⟨hz, le_rfl, hzx'⟩
      rw [← iso_inf e, inf_right_comm, inf_eq_right.2 hxx'.1.le] at h3
      exact ⟨(iso_cover e).2 h3.1.1, (hlab ((iso_cover e).2 h3.1.1) μ).2 h3⟩
  · -- (L3), upper covers
    intro μ x y y' h1 h2
    exact e.injective (Subtype.ext (hcor.2.2.1 _ _ _ μ ((hlab h1.1 μ).1 h1.2) ((hlab h2.1 μ).1 h2.2)))
  · -- (L3), lower covers
    intro μ x x' y h1 h2
    exact e.injective (Subtype.ext (hcor.2.2.2.1 _ _ _ μ ((hlab h1.1 μ).1 h1.2) ((hlab h2.1 μ).1 h2.2)))
  · -- (L4)
    intro μ ν x x' x'' h1 h2 hμν
    obtain ⟨K, hK, hxK, hKx'', hKx, hKx', hKx''ne, hcls⟩ :=
      four_of_covers hfin ((hlab h1.1 μ).1 h1.2) ((hlab h2.1 ν).1 h2.2) hμν
    obtain ⟨k, hk⟩ : ∃ k : L, e k = ⟨K, hK⟩ := ⟨e.symm ⟨K, hK⟩, e.apply_symm_apply _⟩
    have hek : (e k : Submodule ℂ H) = K := congrArg Subtype.val hk
    have hIcc : Set.Icc x x'' = {x, x', k, x''} := by
      ext z
      simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxz, hzx''⟩
        rcases hcls _ (e z).2 (e.monotone hxz) (e.monotone hzx'') with h | h | h | h
        · exact Or.inl (e.injective (Subtype.ext h))
        · exact Or.inr (Or.inl (e.injective (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inl (e.injective (Subtype.ext (h.trans hek.symm)))))
        · exact Or.inr (Or.inr (Or.inr (e.injective (Subtype.ext h))))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨le_rfl, h1.1.le.trans h2.1.le⟩
        · exact ⟨h1.1.le, h2.1.le⟩
        · refine ⟨e.le_iff_le.1 ?_, e.le_iff_le.1 ?_⟩
          · rw [hk]
            exact hxK
          · rw [hk]
            exact hKx''
        · exact ⟨h1.1.le.trans h2.1.le, le_rfl⟩
    have hxx' : x ≠ x' := h1.1.lt.ne
    have hx'x'' : x' ≠ x'' := h2.1.lt.ne
    have hxx'' : x ≠ x'' := (h1.1.lt.trans h2.1.lt).ne
    have hkx : k ≠ x := fun h => hKx (by rw [← hek, h])
    have hkx' : k ≠ x' := fun h => hKx' (by rw [← hek, h])
    have hkx'' : k ≠ x'' := fun h => hKx''ne (by rw [← hek, h])
    have hn1 : x ∉ ({x', k, x''} : Set L) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hxx', hkx.symm, hxx''⟩
    have hn2 : x' ∉ ({k, x''} : Set L) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hkx'.symm, hx'x''⟩
    rw [hIcc, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hn1, Set.ncard_insert_of_notMem hn2,
      Set.ncard_pair hkx'']
  · -- finite labels lie in the spectrum
    intro x y μ hxy htμ
    exact mem_spectrum_of_oneCover hfin ((hlab hxy μ).1 htμ)

/-- **Theorem A** (`thmA`), necessity. -/
theorem thmA_nec : stmt_thmA_nec := by
  rintro L _ _ _ t Sig ⟨T, hSig, e, he⟩
  have hfin : (Lat T).Finite := Set.finite_coe_iff.1 (Finite.of_equiv L e.toEquiv)
  have hinf : ¬ FiniteDimensional ℂ ell2 := by
    intro h
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
      (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent
  have h := (prop_nec ell2 T hinf hfin).2 L t ⟨e, he⟩
  rw [← hSig]
  exact h

end FinInv
