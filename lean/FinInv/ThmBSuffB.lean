import FinInv.ThmBSuffB2

/-!
# Theorem B, sufficiency: Case (b), `ProdBHyp`

`prodB_hyp : ProdBHyp` (`FinInv/ThmBSuff0.lean`), Case (b) of the paper's induction. Let `T'` act on `H'` with
`LatL T' ≅ (L', t')`, `S` on a finite-dimensional `H_S` with `σ(S) = {ω}`, `ω ∉ σ(T')` and `LatL S ≅ (L_s, t_s)`, and
`e : L ≃o L' × L_s` with the coordinatewise label rule. Take `T = T' ⊕ S` on `H' ⊕ H_S` (`blockOp T' 0 S`).

* `σ(T) = σ(T') ∪ {ω}` (`spectrum_blockOp`).
* `Lat T' ≅ L'` is finite, so every `N ∈ Lat T` splits as `N ∩ H' ⊕ N ∩ H_S` (`incl₁_fst_mem`, through
  `(T − ω)^k`, `ThmBFin.nOp_nil` and `eq_res`), and `Lat T' × Lat S ≃o Lat T` (`latProd`).
* The composite `L ≃o L' × L_s ≃o Lat T' × Lat S ≃o Lat T` carries `t` to the labels of `LatL T`: a cover of `L`
  changes one coordinate of `L' × L_s`, and the label of the corresponding cover of `Lat T` is that of the cover of
  `Lat T'` or `Lat S` (`isGapLabel_prodSub_fst`, `isGapLabel_prodSub_snd`).
* If `H'` is finite-dimensional, so is `H' ⊕ H_S`.
-/

namespace FinInv
namespace ThmBSuffB

/-- The product of two order isomorphisms. -/
def bProdIso {α β γ δ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ] [PartialOrder δ]
    (f : α ≃o β) (g : γ ≃o δ) : α × γ ≃o β × δ where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    show (f a1, g a2) ≤ (f b1, g b2) ↔ (a1, a2) ≤ (b1, b2)
    rw [Prod.mk_le_mk, Prod.mk_le_mk, f.le_iff_le, g.le_iff_le]

end ThmBSuffB

namespace ThmB

open ISP ISP.GraphCrit ISP.DisjointProof ThmBSuffB

/-- **Case (b)**: the orthogonal sum with an operator on a finite-dimensional space with spectrum `{ω}`,
`ω ∉ σ(T')`. -/
theorem prodB_hyp : ProdBHyp := by
  intro H' _ _ _ T' L' _ _ _ t' hL' HS _ _ _ _ S ω Ls _ _ _ ts hSω hω hLs L _ _ _ t e he
  classical
  obtain ⟨e', he'⟩ := hL'
  obtain ⟨es, hes⟩ := hLs
  have hfin' : (Lat T').Finite := Set.finite_coe_iff.1 (Finite.of_equiv L' e'.toEquiv)
  have hinv : ∀ N ∈ Lat (blockOp T' 0 S), ∀ z ∈ N, (incl₁ z.fst : WithLp 2 (H' × HS)) ∈ N :=
    fun N hN z hz => incl₁_fst_mem hfin' hω hSω hN hz
  let E : L ≃o ↥(Lat (blockOp T' 0 S)) := e.trans ((bProdIso e' es).trans (latProd T' S hinv))
  refine ⟨WithLp 2 (H' × HS), inferInstance, inferInstance, inferInstance, blockOp T' 0 S, ?_,
    ⟨E, fun x y hxy => ?_⟩, fun _ => inferInstance⟩
  · rw [spectrum_blockOp, hSω]
  · have hcov : ((e x).1, (e x).2) ⋖ ((e y).1, (e y).2) := (apply_covBy_apply_iff e).2 hxy
    have hEx : ((E x : ↥(Lat (blockOp T' 0 S))) : Submodule ℂ (WithLp 2 (H' × HS))) =
        prodSub ((e' (e x).1 : ↥(Lat T')) : Submodule ℂ H') ((es (e x).2 : ↥(Lat S)) : Submodule ℂ HS) := rfl
    have hEy : ((E y : ↥(Lat (blockOp T' 0 S))) : Submodule ℂ (WithLp 2 (H' × HS))) =
        prodSub ((e' (e y).1 : ↥(Lat T')) : Submodule ℂ H') ((es (e y).2 : ↥(Lat S)) : Submodule ℂ HS) := rfl
    rw [hEx, hEy]
    rcases Prod.mk_covBy_mk_iff.1 hcov with ⟨hc, h2⟩ | ⟨hc, h1⟩
    · rw [← h2, (he x y hxy).1 h2]
      exact (isGapLabel_prodSub_fst T' S (e' (e x).1).2 (es (e x).2).2 (e'.le_iff_le.2 hc.le) _).2
        (he' _ _ hc)
    · rw [← h1, (he x y hxy).2 h1]
      exact (isGapLabel_prodSub_snd T' S (e' (e x).1).2 (es (e x).2).2 (es.le_iff_le.2 hc.le) _).2
        (hes _ _ hc)

end ThmB
end FinInv
