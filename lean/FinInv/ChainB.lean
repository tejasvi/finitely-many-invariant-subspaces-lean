import FinInv.ChainA
import FinInv.PosEA

/-!
# The example of chains (introduction), relative to Theorem A

`chain_op_of (hN : stmt_thmA_nec) (hS : stmt_thmA_suff) : stmt_chain_op`.
* ⇒: if `LatL T ≅ (Fin (n + 1), t)` for an operator `T` on `ℓ²`, the necessity in Theorem A (with `Σ = σ(T)`) makes
  `t` admissible, and `chain_adm` gives the conditions.
* ⇐: the conditions make `t` admissible (`chain_adm`); its finite labels, which are among the `s j`, lie in a closed
  disc `closedBall 0 R`, which is compact and connected, and the sufficiency in Theorem A gives the operator.
-/

namespace FinInv
namespace Chain

/-- **The example of chains**, relative to Theorem A. -/
theorem chain_op_of (hN : stmt_thmA_nec) (hS : stmt_thmA_suff) : stmt_chain_op := by
  intro n s t ht
  constructor
  · rintro ⟨T, hT⟩
    have hA := (hN (Fin (n + 1)) t (spectrum ℂ T) ⟨T, rfl, hT⟩).1
    exact (chain_adm n s t ht).1 hA
  · intro hc
    have hA := (chain_adm n s t ht).2 hc
    obtain ⟨R, hR, hball⟩ := Pos.exists_disc s
    have hfin : FinLabelsIn t (Metric.closedBall (0 : ℂ) R) := by
      intro x y μ hxy hμ
      obtain ⟨j, hx, hy, htj⟩ := lab_of_covBy ht hxy
      exact hball j μ (htj.symm.trans hμ)
    obtain ⟨T, -, hT⟩ := hS (Fin (n + 1)) t (Metric.closedBall (0 : ℂ) R) (Pos.disc_compact_connected hR).1
      (Pos.disc_compact_connected hR).2 hA hfin
    exact ⟨T, hT⟩

end Chain

theorem chain_op_of (hN : stmt_thmA_nec) (hS : stmt_thmA_suff) : stmt_chain_op := Chain.chain_op_of hN hS

end FinInv
