import FinInv.Spec

/-!
# Lean statements: the example of chains in the introduction (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), introduction,
"Examples": a chain with the labels `t_1, …, t_n`, from bottom to top, is the labelled lattice of an operator on `ℓ²`
iff at least one `t_j` is `∞` and any two consecutive finite labels are equal.

* `stmt_chain_adm`: a labelling of the chain `0 < 1 < ⋯ < n` is admissible iff at least one label is `∞` and any two
  consecutive finite labels are equal.
* `stmt_chain_op`: the example itself: there is a bounded operator `T` on `ℓ²` with `LatL T ≅ (chain, t)` iff the same
  conditions hold.

Encoding: the chain is `Fin (n + 1)`; `s j` is the label `t_{j+1}` of the cover `j ⋖ j + 1`, and `t` is any labelling of
`Fin (n + 1)` with `t j (j + 1) = s j`. "Consecutive" labels are those of the covers `j ⋖ j + 1` and `j + 1 ⋖ j + 2`;
finite labels separated by an `∞`-cover are not constrained, since (L4) concerns only adjacent covers.
-/

namespace FinInv

open ISP

/-- The conditions of the example: some `s j` is `∞`, and any two consecutive finite labels are equal. -/
def ChainCond {n : ℕ} (s : Fin n → WithTop ℂ) : Prop :=
  (∃ j, s j = ⊤) ∧ ∀ i j : Fin n, i.val + 1 = j.val → s i ≠ ⊤ → s j ≠ ⊤ → s i = s j

/-- A labelling of the chain `0 < 1 < ⋯ < n` with the label `s j` on the cover `j ⋖ j + 1` is admissible iff some label
is `∞` and any two consecutive finite labels are equal. -/
def stmt_chain_adm : Prop :=
  ∀ (n : ℕ) (s : Fin n → WithTop ℂ) (t : Fin (n + 1) → Fin (n + 1) → WithTop ℂ),
    (∀ j : Fin n, t j.castSucc j.succ = s j) → (Admissible (Fin (n + 1)) t ↔ ChainCond s)

/-- **Example** (introduction): a chain with the labels `s 0, …, s (n − 1)`, from bottom to top, is the labelled lattice
of a bounded operator on `ℓ²` iff some label is `∞` and any two consecutive finite labels are equal. -/
def stmt_chain_op : Prop :=
  ∀ (n : ℕ) (s : Fin n → WithTop ℂ) (t : Fin (n + 1) → Fin (n + 1) → WithTop ℂ),
    (∀ j : Fin n, t j.castSucc j.succ = s j) →
      ((∃ T : ell2 →L[ℂ] ell2, IsLatL T (Fin (n + 1)) t) ↔ ChainCond s)

end FinInv
