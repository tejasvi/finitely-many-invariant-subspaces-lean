import FinInv.Spec

/-!
# Lean statements: the examples of `M_k` and of the pentagon with a long side (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295).

* `stmt_ex_Mk_adm`, `stmt_ex_Mk_op`: introduction, "Examples", the paragraph that begins "A chain with the labels",
  second sentence: if `Lat T` is isomorphic to the lattice `M_k` that consists of `k ≥ 3` pairwise incomparable
  elements, a least and a greatest element, then all gaps are infinite-dimensional. `stmt_ex_Mk_adm` is the
  combinatorial content (every admissible labelling of `M_k`, `k ≥ 3`, has only `∞`-covers, by (L2) and (L3)), and
  `stmt_ex_Mk_op` is the statement about operators, on every Hilbert space.
* `stmt_ex_pentagon`: **Example 3.3** (`ex:pentagon`), its second sentence: for `n ≥ 1` let `L` consist of `0`, `1`,
  an element `b` and a chain `a_0 ⋖ a_1 ⋖ ⋯ ⋖ a_n` of elements that are incomparable to `b`. A labelling of `L` is
  admissible iff the covers that involve `0`, `1` or `b` are `∞`-covers and any two consecutive finite labels in the
  chain are equal. The last sentence of the example (the labelling in which all covers `a_{j-1} ⋖ a_j` have the
  label `μ` arises from `M = 2²`) is not stated here; see `FinInv/SpecExRepl.lean`.

Encoding choices (in addition to `FinInv/Spec.lean` and `FinInv/SpecChain.lean`).
* `M_k` is described by its shape (as `ISP.IsMkInterval` in `ISP/Spec7.lean`): `IsMk L` says that there are `k ≥ 3`
  and an injective `m : Fin k → L` with `⊥ < m i < ⊤`, the `m i` pairwise incomparable, and every element of `L`
  equal to `⊥`, `⊤` or some `m i`.
* In `stmt_ex_Mk_op`, "`Lat T` is isomorphic to `M_k`" is an order isomorphism `L ≃o Lat T` for a bounded lattice `L`
  with `IsMk L`, and "all gaps are infinite-dimensional" is: for every cover `N ⋖ N'` of `Lat T` (`ISP.IsCoverIn`),
  the gap `N' ⊓ Nᗮ = N' ⊖ N` is not finite-dimensional.
* The lattice of Example 3.3 is described by its shape: `IsPentChain L n b a` says that `n ≥ 1`, `a : Fin (n + 1) → L`
  is strictly monotone, `b` is incomparable to every `a j`, and every element of `L` is `⊥`, `⊤`, `b` or some `a j`.
  Then `⊥`, `⊤`, `b` and the `a j` are distinct, and the covers of `L` are exactly `⊥ ⋖ a 0`, `a j ⋖ a (j + 1)`,
  `a n ⋖ ⊤`, `⊥ ⋖ b` and `b ⋖ ⊤`. As in `FinInv/SpecChain.lean`, `s j` is the label of `a j ⋖ a (j + 1)` (for
  `j : Fin n`, the cover `a j.castSucc ⋖ a j.succ`), and "consecutive" labels are those of adjacent covers
  `a j ⋖ a (j + 1) ⋖ a (j + 2)`. "The covers that involve `0`, `1` or `b`" are the covers `x ⋖ y` with `x = ⊥`,
  `y = ⊤`, `x = b` or `y = b` (a cover cannot end at `0` or begin at `1`).
-/

namespace FinInv

open ISP

universe u

section ShapeDefs

/-- `L` is isomorphic to `M_k` for some `k ≥ 3`: its elements other than `⊥` and `⊤` are `k ≥ 3` pairwise incomparable
elements `m i`. -/
def IsMk (L : Type*) [PartialOrder L] [BoundedOrder L] : Prop :=
  ∃ (k : ℕ) (m : Fin k → L), 3 ≤ k ∧ Function.Injective m ∧ (∀ i, ⊥ < m i ∧ m i < ⊤) ∧
    (∀ i j, i ≠ j → ¬ m i ≤ m j) ∧ ∀ x : L, x = ⊥ ∨ x = ⊤ ∨ ∃ i, x = m i

/-- `L` is the lattice of Example 3.3: `0`, `1`, an element `b`, and a chain `a 0 < a 1 < ⋯ < a n`, `n ≥ 1`, of
elements incomparable to `b`. -/
def IsPentChain (L : Type*) [PartialOrder L] [BoundedOrder L] (n : ℕ) (b : L) (a : Fin (n + 1) → L) : Prop :=
  1 ≤ n ∧ StrictMono a ∧ (∀ j, ¬ b ≤ a j ∧ ¬ a j ≤ b) ∧ ∀ x : L, x = ⊥ ∨ x = ⊤ ∨ x = b ∨ ∃ j, x = a j

end ShapeDefs

/-- The example of `M_k`, combinatorial part: every admissible labelling of `M_k`, `k ≥ 3`, has only `∞`-covers. -/
def stmt_ex_Mk_adm : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (t : L → L → WithTop ℂ), IsMk L → Admissible L t →
    ∀ x y : L, x ⋖ y → t x y = ⊤

/-- The example of `M_k` (introduction): if `T` is a bounded operator on a Hilbert space and `Lat T` is isomorphic to
`M_k`, `k ≥ 3`, then all gaps of `Lat T` are infinite-dimensional. -/
def stmt_ex_Mk_op : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (L : Type u) [Lattice L] [BoundedOrder L], IsMk L → Nonempty (L ≃o ↥(Lat T)) →
      ∀ N N' : Submodule ℂ H, IsCoverIn T N N' → ¬ FiniteDimensional ℂ ↥(N' ⊓ Nᗮ)

/-- **Example 3.3** (`ex:pentagon`): for the lattice `L` of `0`, `1`, `b` and a chain `a 0 ⋖ ⋯ ⋖ a n`, `n ≥ 1`,
incomparable to `b`, with the label `s j` on `a j ⋖ a (j + 1)`, a labelling is admissible iff the covers that involve
`0`, `1` or `b` are `∞`-covers and any two consecutive finite labels in the chain are equal. -/
def stmt_ex_pentagon : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (n : ℕ) (b : L) (a : Fin (n + 1) → L) (s : Fin n → WithTop ℂ)
    (t : L → L → WithTop ℂ), IsPentChain L n b a → (∀ j : Fin n, t (a j.castSucc) (a j.succ) = s j) →
      (Admissible L t ↔
        (∀ x y : L, x ⋖ y → (x = ⊥ ∨ y = ⊤ ∨ x = b ∨ y = b) → t x y = ⊤) ∧
          ∀ i j : Fin n, i.val + 1 = j.val → s i ≠ ⊤ → s j ≠ ⊤ → s i = s j)

end FinInv
