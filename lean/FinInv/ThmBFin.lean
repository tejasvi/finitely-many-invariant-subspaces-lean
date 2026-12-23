import FinInv.ThmBFinB

/-!
# Theorem B, necessity: the finite-dimensional factors

`finDimHyp : FinDimHyp`. Let `T` act on a nonzero finite-dimensional space `H` with `LatL T ≅ (L, t)` and `σ(T)`
preconnected. Then `σ(T) = {ω}`. Since `Lat T` is finite, `dim ker (T − ω) ≤ 1`; every vector is annihilated by a power
of `T − ω`, so any two invariant subspaces are comparable and `L` is a chain. `L` has at least two elements because
`0 ≠ H` in `Lat T`, and every cover of `Lat T` is a one-dimensional gap `W ⊖ U` with `(T − ω)W ⊆ U`, so every cover of
`L` is an `ω`-cover.
-/

namespace FinInv
namespace ThmB

open ISP ThmBFin

/-- **The finite-dimensional factors** in the necessity of Theorem B: a single eigenvalue `ω`, and `L` a chain with at
least two elements, all of whose covers are `ω`-covers. -/
theorem finDimHyp : FinDimHyp := by
  intro H _ _ _ _ _ T L _ _ _ t hL hc
  obtain ⟨ω, hω⟩ := spectrum_eq_singleton T hc
  obtain ⟨e, he⟩ := hL
  have hfin : (Lat T).Finite := by
    have : Finite ↥(Lat T) := Finite.of_equiv L e.toEquiv
    exact Set.toFinite _
  have hnil := nOp_nil T hω
  have hker := finrank_ker_le_one T ω hfin
  have hbot : (⊥ : Submodule ℂ H) ∈ Lat T := by
    rw [mem_lat_iff]
    intro x hx
    rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    exact Submodule.zero_mem _
  have htop : (⊤ : Submodule ℂ H) ∈ Lat T := (mem_lat_iff T ⊤).2 fun x _ => Submodule.mem_top
  refine ⟨ω, hω, fun x y => ?_, ⟨⟨e.symm ⟨⊥, hbot⟩, e.symm ⟨⊤, htop⟩, fun h => ?_⟩⟩, fun x y hxy => ?_⟩
  · rcases invariant_total (nOp T ω) hnil hker (nOp_mem (e x).2.2 ω) (nOp_mem (e y).2.2 ω) with h | h
    · exact Or.inl (e.le_iff_le.1 h)
    · exact Or.inr (e.le_iff_le.1 h)
  · exact bot_ne_top (congrArg Subtype.val (e.symm.injective h))
  · have hcov : e x ⋖ e y := (apply_covBy_apply_iff e).2 hxy
    obtain ⟨hl, hr⟩ := cover_label T hω (e x).2 (e y).2 hcov.lt fun V hV h1 h2 =>
      hcov.2 (show e x < (⟨V, hV⟩ : ↥(Lat T)) from h1) (show (⟨V, hV⟩ : ↥(Lat T)) < e y from h2)
    exact (he x y hxy ω).2 ⟨hl, hr⟩

end ThmB
end FinInv
