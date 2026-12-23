import FinInv.SpecSeveralC

/-!
# Reduction: `stmt_thm_several_c` implies `stmt_thm_several_b`

The conclusion of `stmt_thm_several_c` is that of `stmt_thm_several_b` with one more conjunct.
-/

namespace FinInv

theorem thm_several_b_of_c (h : stmt_thm_several_c) : stmt_thm_several_b := by
  intro H _ _ _ _ D T Hm Sig hD hk0 hΛ hb hσ hgp
  obtain ⟨R, i1, i2, i3, X, S, h1, h2, h3, φ, h4, h5, h6, h7, h8, h9, h10, -⟩ :=
    h H D T Hm Sig hD hk0 hΛ hb hσ hgp
  exact ⟨R, i1, i2, i3, X, S, h1, h2, h3, φ, h4, h5, h6, h7, h8, h9, h10⟩

end FinInv
