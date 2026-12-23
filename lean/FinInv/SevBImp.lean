import FinInv.SpecSeveralB

/-!
# Reductions: `stmt_thm_several_b` implies `stmt_thm_several`, and `ISP.stmt_thm_functor_gap_b` implies
`stmt_thm_functor_single`

The conclusion of `stmt_thm_several_b` is that of `stmt_thm_several` with two more conjuncts, and the conclusion of
`stmt_thm_functor_single` consists of conjuncts of the conclusion of `ISP.stmt_thm_functor_gap_b`.
-/

namespace FinInv

open ISP

theorem thm_several_of_b (h : stmt_thm_several_b) : stmt_thm_several := by
  intro H _ _ _ _ D T Hm Sig hD hk0 hΛ hb hσ hgp
  obtain ⟨R, i1, i2, i3, X, S, h1, h2, h3, φ, h4, h5, h6, h7, h8, -, -⟩ := h H D T Hm Sig hD hk0 hΛ hb hσ hgp
  exact ⟨R, i1, i2, i3, X, S, h1, h2, h3, φ, h4, h5, h6, h7, h8⟩

theorem thm_functor_single_of_gap_b (h : stmt_thm_functor_gap_b.{0}) : stmt_thm_functor_single := by
  intro H _ _ _ _ D T Hm r hD hk0 hb hgp hr hkr
  obtain ⟨R, i1, i2, i3, X, S, h1, h2, h3, h4, -, -, -, -, hg⟩ := h H D T Hm r hD hk0 hb hgp hr hkr
  exact ⟨R, i1, i2, i3, X, S, h1, h2, h3, h4, hg⟩

end FinInv
