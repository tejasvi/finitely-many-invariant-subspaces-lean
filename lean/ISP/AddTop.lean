import ISP.AddTopA
import ISP.AddTopB

/-!
# Proposition 5.2 (adding a least or greatest element)

Let `T_Q ∈ B(K)` be quasinilpotent and realize the finite poset `Q`, with `K = ⊕_{q ∈ Q} K_q`.

* **(a)** There is `y ∈ K` with `P_{K_S} y ∉ ran T_S^*` for every nonempty down-set `S`; for any
  such `y`, `T = [[0, y^*], [0, T_Q]]` on `ℂ ⊕ K` is quasinilpotent and realizes `1 ⊕ Q`.
* **(b)** There is `x ∈ K` with `P_{K ⊖ K_S} x ∉ ran T^S` for every down-set `S ≠ Q`; for any such
  `x`, `T = [[T_Q, x], [0, 0]]` on `K ⊕ ℂ` is quasinilpotent and realizes `Q ⊕ 1`.

The proofs are in `ISP.AddTopAux` (common lemmas), `ISP.AddTopA` and `ISP.AddTopB`.
-/

namespace ISP

universe u

/-- **Proposition 5.2(a)**. -/
theorem prop_addtop_a : stmt_prop_addtop_a.{u} := by
  intro K _ _ _ Q _ _ TQ Kq hqn hR
  refine ⟨AddTopAux.exists_addBot TQ Kq hqn hR, fun y hy => ⟨?_, AddTopAux.realizesA y TQ Kq hR hy⟩⟩
  exact AddTopAux.spectralRadius_eq_zero_of_pow_succ_le _ TQ (norm_nonneg _)
    (AddTopAux.opA_pow_succ_norm y TQ) hqn

/-- **Proposition 5.2(b)**. -/
theorem prop_addtop_b : stmt_prop_addtop_b.{u} := by
  intro K _ _ _ Q _ _ TQ Kq hqn hR
  refine ⟨AddTopAux.exists_addTop TQ Kq hqn hR, fun x hx => ⟨?_, AddTopAux.realizesB x TQ Kq hR hx⟩⟩
  exact AddTopAux.spectralRadius_eq_zero_of_pow_succ_le _ TQ (norm_nonneg _)
    (AddTopAux.opB_pow_succ_norm x TQ) hqn

end ISP
