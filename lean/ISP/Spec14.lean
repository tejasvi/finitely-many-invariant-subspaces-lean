import ISP.Spec10
import ISP.Spec13

/-!
# Lean statements: Theorem 5.7 and Example 5.8 for the operators of the construction of [10] (no proofs)

Paper: "Finite attainable lattices after a counterexample to the invariant subspace problem", version 1, §5.3
(Theorem 5.7, l.661–665; Example 5.8, l.678–692; the same in version 2, except the last sentence of Example 5.8,
which is not stated here). In §5 the operator `A` of [10] is built
under (S) and (Q) (l.510). For data satisfying the facts (P1)–(P4) and condition (S) (`IsA5Construction`,
`ISP/Spec10.lean`) and (Q), whose operator `A` is transitive, `A` has the properties `IsKBase` used in §5.3
(`ISP/Spec13.lean`); hence Theorem 5.7 holds for the class `𝒦` built from `A`. Example 5.8 lists lattices attainable
by Theorem 5.7; of these, (i) and (iii) are stated below for every `A` with the properties `IsKBase` and for the
operator of the construction. (The Boolean lattices of (ii) are products of two-element chains, attainable by the
second part of Theorem A, `ISP/Spec8.lean`.)

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec13.lean`).
* "`𝒪(P)` is attainable on `ℓ²` with the gap dimensions given by `big` (infinite-dimensional where `big` holds,
  one-dimensional elsewhere)" is `AttainsWithGaps P big`: some operator on a separable infinite-dimensional Hilbert
  space (hence unitarily equivalent to one on `ℓ²`) realizes `P`, through subspaces `K_p` of these dimensions; the
  space, the operator and the subspaces are bundled as a `KTriple` (whose scale and chain marks are not used), and
  `P` is identified with the poset of the triple by an order isomorphism.
* In (i), `V = {a < b, a < c}` is `WithBot (Unit ⊕ Unit)` (`1 ⊕` a two-element antichain), with `b = inl ()`,
  `c = inr ()`; its dual `{b < a, c < a}` is `WithTop (Unit ⊕ Unit)`. In (iii), the chain with gaps
  `(1, …, 1, ∞, …, ∞, 1, …, 1)` (`r`, `n ≥ 1` and `s` of them) is `Fin (r + n + s)`.
-/

namespace ISP

open scoped InnerProductSpace

/-- `𝒪(P)` is attainable with the gap dimensions given by `big` (`∞` where `big` holds, `1` elsewhere) on a separable
infinite-dimensional Hilbert space. -/
def AttainsWithGaps (P : Type) [PartialOrder P] (big : P → Prop) : Prop :=
  ∃ (t : KTriple) (e : t.P ≃o P), TopologicalSpace.SeparableSpace t.K ∧ ¬ FiniteDimensional ℂ t.K ∧
    Realizes t.T t.Kp ∧ (∀ p, big (e p) → ¬ FiniteDimensional ℂ (t.Kp p)) ∧
    ∀ p, ¬ big (e p) → Module.finrank ℂ (t.Kp p) = 1

/-- For data satisfying (P1)–(P4), (S) and (Q) whose operator `A` is transitive, `A` has the properties of §5.3
(`IsKBase A`: Lemmas 3.1, 3.3, 3.4 and `‖A‖ ≤ 1`). -/
def stmt_isKBase_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A → IsKBase c.A

/-- **Theorem 5.7** (with Lemma 5.5) for the class `𝒦` built from the operator `A` of data satisfying (P1)–(P4),
(S) and (Q), if `A` is transitive. -/
def stmt_thm_K_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    ∀ t : KTriple, InK c.A t →
      KGood c.A t ∧ (∃ y : t.K, AddBotCond t.T t.Kp y) ∧ (∃ x : t.K, AddTopCond t.T t.Kp x)

/-- **Example 5.8** (i) and (iii), general form: for `A` with the properties `IsKBase` on a separable space,
(i) `𝒪(V) = 1 ⊕ 2²` is attainable with gaps `(1; 1, ∞)` and `(1; ∞, ∞)`, and dually `2² ⊕ 1`; (iii) every chain with
an initial run of `r` and a final run of `s` one-dimensional gaps around a run of `n ≥ 1` infinite-dimensional gaps
is attainable. -/
def stmt_ex_K : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H), IsKBase A →
    AttainsWithGaps (WithBot (Unit ⊕ Unit)) (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) ∧
    AttainsWithGaps (WithBot (Unit ⊕ Unit)) (fun p => p ≠ ⊥) ∧
    AttainsWithGaps (WithTop (Unit ⊕ Unit)) (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit))) ∧
    AttainsWithGaps (WithTop (Unit ⊕ Unit)) (fun p => p ≠ ⊤) ∧
    ∀ r n s : ℕ, 1 ≤ n → AttainsWithGaps (Fin (r + n + s)) (fun p => r ≤ p.val ∧ p.val < r + n)

/-- **Example 5.8** (i) and (iii) for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive
(the space is then built from copies of `ℓ²` and `ℂ`). -/
def stmt_ex_K_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    AttainsWithGaps (WithBot (Unit ⊕ Unit)) (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) ∧
    AttainsWithGaps (WithBot (Unit ⊕ Unit)) (fun p => p ≠ ⊥) ∧
    AttainsWithGaps (WithTop (Unit ⊕ Unit)) (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit))) ∧
    AttainsWithGaps (WithTop (Unit ⊕ Unit)) (fun p => p ≠ ⊤) ∧
    ∀ r n s : ℕ, 1 ≤ n → AttainsWithGaps (Fin (r + n + s)) (fun p => r ≤ p.val ∧ p.val < r + n)

end ISP
