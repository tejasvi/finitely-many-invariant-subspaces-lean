import ISP.KExamplesAux

/-!
# Example 5.8 (i) and (iii) from Theorem 5.7

Let `A` have the properties `IsKBase` on a separable space `H`, and assume Theorem 5.7 for the class `𝒦` built
from `A`. The following triples of `𝒦` attain the lattices of Example 5.8. In each case the gaps are read off from
Theorem 5.7 (infinite-dimensional exactly at the chain points), the space is separable (it is built from `ℂ` and
`H^n` by finite orthogonal sums), and the poset is identified with the target by an order isomorphism.

* (i), gaps `(1; 1, ∞)`: `1 ⊕ ({p} ⊔ C₁)`, from (K1), (K4) with `c = 1`, (K3).
* (i), gaps `(1; ∞, ∞)`: `1 ⊕ (C₁ ⊔ C₁)`, from (K2) with `c = 1`, (K4) with `c = 2`, (K3).
* The duals `({p} ⊔ C₁) ⊕ 1` and `(C₁ ⊔ C₁) ⊕ 1`.
* (iii): `r` steps `1 ⊕ ·` and then `s` steps `· ⊕ 1` applied to `C_n` (from (K2) with `c = 1`); the chain points
  are the positions `r ≤ p < r + n` of `Fin (r + n + s)`.
-/

namespace ISP

open scoped InnerProductSpace

namespace KExamples

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H}

omit [TopologicalSpace.SeparableSpace H] in
/-- `{p} ⊔ C₁` from (K1) and (K4). -/
theorem inK_union_one : InK A (kUnion A kOne 1 1) :=
  InK.union kOne 1 1 InK.one (show (0 : ℝ) < 1 by norm_num) le_rfl

omit [TopologicalSpace.SeparableSpace H] in
/-- `C₁ ⊔ C₁` from (K2) and (K4). -/
theorem inK_union_chain : InK A (kUnion A (kChain A 1 1) 2 1) :=
  InK.union (kChain A 1 1) 2 1 (InK.chain 1 1 one_pos le_rfl) (show (1 : ℝ) < 2 by norm_num)
    le_rfl

/-- Example 5.8 (i), `𝒪(V)` with gaps `(1; 1, ∞)`. -/
theorem ex_V_one (hK : stmt_thm_K) (hA : IsKBase A) :
    AttainsWithGaps (WithBot (Unit ⊕ Unit))
      (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) := by
  have h0 : InK A (kUnion A kOne 1 1) := inK_union_one
  obtain ⟨y, hy⟩ := (hK H A hA _ h0).2.1
  have h1 : InK A (kBot (kUnion A kOne 1 1) y) := InK.bot _ y h0 hy
  refine attains_of_good (hK H A hA _ h1).1 (sep_kBot y (sep_kUnion A 1 1 sep_kOne))
    ⟨some (Sum.inr 0), (chain_kBot_some _ y (Sum.inr 0)).mpr trivial⟩
    (OrderIso.sumCongr (OrderIso.refl Unit) finOneIso).withBotCongr ?_
  rintro (_ | (u | i))
  · exact iff_of_false (fun h => WithBot.bot_ne_coe h) (chain_kBot_none _ y)
  · refine iff_of_false (fun h => ?_) (fun h => ((chain_kBot_some _ y (Sum.inl u)).mp h : False))
    have h' : ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) =
        ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) := h
    exact Sum.inl_ne_inr (WithBot.coe_injective h')
  · exact iff_of_true rfl ((chain_kBot_some _ y (Sum.inr i)).mpr trivial)

/-- Example 5.8 (i), `𝒪(V)` with gaps `(1; ∞, ∞)`. -/
theorem ex_V_two (hK : stmt_thm_K) (hA : IsKBase A) :
    AttainsWithGaps (WithBot (Unit ⊕ Unit)) (fun p => p ≠ ⊥) := by
  have h0 : InK A (kUnion A (kChain A 1 1) 2 1) := inK_union_chain
  obtain ⟨y, hy⟩ := (hK H A hA _ h0).2.1
  have h1 : InK A (kBot (kUnion A (kChain A 1 1) 2 1) y) := InK.bot _ y h0 hy
  refine attains_of_good (hK H A hA _ h1).1 (sep_kBot y (sep_kUnion A 2 1 (sep_kChain A 1 1)))
    ⟨some (Sum.inr 0), (chain_kBot_some _ y (Sum.inr 0)).mpr trivial⟩
    (OrderIso.sumCongr finOneIso finOneIso).withBotCongr ?_
  rintro (_ | (i | i))
  · exact iff_of_false (fun h => h rfl) (chain_kBot_none _ y)
  · exact iff_of_true (fun h => WithBot.coe_ne_bot h)
      ((chain_kBot_some _ y (Sum.inl i)).mpr trivial)
  · exact iff_of_true (fun h => WithBot.coe_ne_bot h)
      ((chain_kBot_some _ y (Sum.inr i)).mpr trivial)

/-- Example 5.8 (i), the dual `{b < a, c < a}` with gaps `(1; 1, ∞)`. -/
theorem ex_W_one (hK : stmt_thm_K) (hA : IsKBase A) :
    AttainsWithGaps (WithTop (Unit ⊕ Unit))
      (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit))) := by
  have h0 : InK A (kUnion A kOne 1 1) := inK_union_one
  obtain ⟨x, hx⟩ := (hK H A hA _ h0).2.2
  have h1 : InK A (kTop (kUnion A kOne 1 1) x) := InK.top _ x h0 hx
  refine attains_of_good (hK H A hA _ h1).1 (sep_kTop x (sep_kUnion A 1 1 sep_kOne))
    ⟨some (Sum.inr 0), (chain_kTop_some _ x (Sum.inr 0)).mpr trivial⟩
    (OrderIso.sumCongr (OrderIso.refl Unit) finOneIso).withTopCongr ?_
  rintro (_ | (u | i))
  · exact iff_of_false (fun h => WithTop.top_ne_coe h) (chain_kTop_none _ x)
  · refine iff_of_false (fun h => ?_) (fun h => ((chain_kTop_some _ x (Sum.inl u)).mp h : False))
    have h' : ((Sum.inl () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit)) =
        ((Sum.inr () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit)) := h
    exact Sum.inl_ne_inr (WithTop.coe_injective h')
  · exact iff_of_true rfl ((chain_kTop_some _ x (Sum.inr i)).mpr trivial)

/-- Example 5.8 (i), the dual `{b < a, c < a}` with gaps `(1; ∞, ∞)`. -/
theorem ex_W_two (hK : stmt_thm_K) (hA : IsKBase A) :
    AttainsWithGaps (WithTop (Unit ⊕ Unit)) (fun p => p ≠ ⊤) := by
  have h0 : InK A (kUnion A (kChain A 1 1) 2 1) := inK_union_chain
  obtain ⟨x, hx⟩ := (hK H A hA _ h0).2.2
  have h1 : InK A (kTop (kUnion A (kChain A 1 1) 2 1) x) := InK.top _ x h0 hx
  refine attains_of_good (hK H A hA _ h1).1 (sep_kTop x (sep_kUnion A 2 1 (sep_kChain A 1 1)))
    ⟨some (Sum.inr 0), (chain_kTop_some _ x (Sum.inr 0)).mpr trivial⟩
    (OrderIso.sumCongr finOneIso finOneIso).withTopCongr ?_
  rintro (_ | (i | i))
  · exact iff_of_false (fun h => h rfl) (chain_kTop_none _ x)
  · exact iff_of_true (fun h => WithTop.coe_ne_top h)
      ((chain_kTop_some _ x (Sum.inl i)).mpr trivial)
  · exact iff_of_true (fun h => WithTop.coe_ne_top h)
      ((chain_kTop_some _ x (Sum.inr i)).mpr trivial)

/-- Example 5.8 (iii): the chain with gaps `(1, …, 1, ∞, …, ∞, 1, …, 1)` (`r`, `n ≥ 1`, `s`). -/
theorem ex_chain (hK : stmt_thm_K) (hA : IsKBase A) (r n s : ℕ) (hn : 1 ≤ n) :
    AttainsWithGaps (Fin (r + n + s)) (fun p => r ≤ p.val ∧ p.val < r + n) := by
  have h0 : InK A (kChain A 1 n) := InK.chain 1 n one_pos hn
  have he0 : ∀ p : (kChain A 1 n).P, (kChain A 1 n).chain p ↔
      0 ≤ ((OrderIso.refl (Fin n)) p).val ∧ ((OrderIso.refl (Fin n)) p).val < n :=
    fun p => iff_of_true trivial ⟨Nat.zero_le _, p.isLt⟩
  obtain ⟨hinr, hsepr, er, her⟩ :=
    botIter_spec hK hA h0 (sep_kChain A 1 n) (OrderIso.refl (Fin n)) he0 r
  obtain ⟨hins, hseps, es, hes⟩ := topIter_spec hK hA hinr hsepr (le_refl (n + r)) er her s
  have hrs : n + r + s = r + n + s := by omega
  have hr : r < n + r + s := by omega
  refine attains_of_good (hK H A hA _ hins).1 hseps ⟨es.symm ⟨r, hr⟩, ?_⟩
    (es.trans (Fin.castOrderIso hrs)) ?_
  · rw [hes, OrderIso.apply_symm_apply es]
    show 0 + r ≤ r ∧ r < n + r
    exact ⟨by omega, by omega⟩
  · intro p
    show r ≤ (es p).val ∧ (es p).val < r + n ↔ (topIter (botIter (kChain A 1 n) r) s).chain p
    rw [hes p]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩

end KExamples

open KExamples in
/-- **Example 5.8** (i) and (iii), from Theorem 5.7. -/
theorem ex_K_of (hK : stmt_thm_K) : stmt_ex_K := by
  intro H _ _ _ _ A hA
  exact ⟨ex_V_one hK hA, ex_V_two hK hA, ex_W_one hK hA, ex_W_two hK hA,
    fun r n s hn => ex_chain hK hA r n s hn⟩

end ISP
