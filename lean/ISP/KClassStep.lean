import ISP.KClassChain

/-!
# The class `𝒦`: the steps (K3) and (K4), Lemma 5.5 and Theorem 5.7

* (K3): by Proposition 5.2, `[[0, y^*], [0, T_Q]]` and `[[T_Q, x], [0, 0]]` are quasinilpotent and realize
  `1 ⊕ Q` and `Q ⊕ 1`; since `‖T^{m+1}‖ ≤ ‖T‖ ‖T_Q^m‖`, the growth bound holds with `|P| + 1`. The new point
  carries `ℂ ⊕ 0` or `0 ⊕ ℂ`, and `0 ⊕ K_q ≅ K_q ≅ K_q ⊕ 0`.
* (K4): Proposition 5.6 (taken as a hypothesis) gives the realization of `P₁ ⊔ C_n` by `T₁ ⊕ 𝒥_n(cA)`;
  `‖(T₁ ⊕ T₂)^k‖ ≤ ‖T₁^k‖ + ‖T₂^k‖` and `c_* < c` give the growth bound with `|P₁| + n`, whence quasinilpotence.
* Lemma 5.5 and Theorem 5.7: induction on `𝒦`; the vectors of (K3) exist by Proposition 5.2.
-/

namespace ISP

open scoped InnerProductSpace

namespace KClass

section Steps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H)
  {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [PartialOrder P] [Finite P]

/-- (K3), first part: `[[0, y^*], [0, T]]` with `y` as in Proposition 5.2(a). -/
theorem kprops_bot (T : K →L[ℂ] K) (Kp : P → Submodule ℂ K) {cs : ℝ} (hcs : 0 ≤ cs)
    (hK : KProps A T Kp cs) {y : K} (hy : AddBotCond T Kp y) :
    KProps A (blockOp (0 : ℂ →L[ℂ] ℂ) (innerSL ℂ y) T) (botFam Kp) cs := by
  obtain ⟨hqn, hR, C, hC⟩ := hK
  obtain ⟨h1, h2⟩ := (prop_addtop_a.{0} K P T Kp hqn hR).2 y hy
  refine ⟨h1, h2, ?_⟩
  rw [show Nat.card (WithBot P) = Nat.card P + 1 from Finite.card_option]
  exact growth_succ A T _ (AddTopAux.opA_pow_succ_norm y T) hcs hC
    fun hN => norm_eq_zero_of_card_eq_zero hR hN _

/-- (K3), second part: `[[T, x], [0, 0]]` with `x` as in Proposition 5.2(b). -/
theorem kprops_top (T : K →L[ℂ] K) (Kp : P → Submodule ℂ K) {cs : ℝ} (hcs : 0 ≤ cs)
    (hK : KProps A T Kp cs) {x : K} (hx : AddTopCond T Kp x) :
    KProps A (blockOp T (ContinuousLinearMap.toSpanSingleton ℂ x) (0 : ℂ →L[ℂ] ℂ)) (topFam Kp) cs := by
  obtain ⟨hqn, hR, C, hC⟩ := hK
  obtain ⟨h1, h2⟩ := (prop_addtop_b.{0} K P T Kp hqn hR).2 x hx
  refine ⟨h1, h2, ?_⟩
  rw [show Nat.card (WithTop P) = Nat.card P + 1 from Finite.card_option]
  exact growth_succ A T _ (AddTopAux.opB_pow_succ_norm x T) hcs hC
    fun hN => norm_eq_zero_of_card_eq_zero hR hN _

end Steps

/-- (K4): `T ⊕ 𝒥_n(cA)` with `c > c_*`, given Proposition 5.6. -/
theorem kprops_union {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (h : stmt_prop_disjoint_gen.{0}) (A : H →L[ℂ] H)
    (hA : IsKBase A) {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [PartialOrder P] [Finite P] (T : K →L[ℂ] K) (Kp : P → Submodule ℂ K) {cs c : ℝ}
    (hcs : 0 ≤ cs) (hK : KProps A T Kp cs) (hc : cs < c) {n : ℕ} (hn : 1 ≤ n) :
    KProps A (blockOp T 0 (jordanOp ((c : ℂ) • A) n)) (sumFam Kp (coordSub H n)) c := by
  obtain ⟨hinf, htr, hA1, hAqn, m, ξ, ζ, hm, hξ, hζ, hp, hbdd⟩ := hA
  obtain ⟨hqn, hR, C, hC⟩ := hK
  have hR' := (h H K A m ξ ζ T C cs c (Nat.card P) n hinf htr hA1 hm hξ hζ hp hbdd hcs hC hc
    hn).2 P Kp hR
  obtain ⟨CJ, hCJ⟩ := jordan_growth A (hcs.trans_lt hc) n
  have hg : ∀ k : ℕ, Nat.card P + n ≤ k →
      ‖blockOp T 0 (jordanOp ((c : ℂ) • A) n) ^ k‖ ≤ (max C 0 + max CJ 0) *
        (k : ℝ) ^ (Nat.card P + n) * c ^ k * ∑ s ∈ Finset.range (Nat.card P + n + 1), ‖A ^ (k - s)‖ := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have h1 := growth_mono A T (Nat.le_add_right _ n) hcs hc.le hC k hk hk1
    have h2 := growth_mono A _ (Nat.le_add_left n _) (hcs.trans hc.le) le_rfl hCJ k hk hk1
    refine (norm_blockOp_zero_pow_le _ _ k).trans ?_
    rw [add_mul, add_mul, add_mul]
    exact add_le_add h1 h2
  refine ⟨spectralRadius_eq_zero_of_growth A hA1 hAqn _ _ _ _ hg, hR', ?_⟩
  rw [show Nat.card (P ⊕ Fin n) = Nat.card P + n by rw [Nat.card_sum, Nat.card_fin]]
  exact ⟨_, hg⟩

end KClass

/-- The step (K3), first part, of Lemma 5.5 and Theorem 5.7. -/
theorem K_bot : stmt_K_bot := by
  intro H _ _ A t y ht hy
  obtain ⟨hcs, hK, hch, hnch⟩ := ht
  refine ⟨hcs, KClass.kprops_bot A t.T t.Kp hcs hK hy, ?_, ?_⟩
  · rintro (_ | q) ⟨q', hq, hq'⟩
    · exact (Option.some_ne_none q' hq.symm).elim
    · have e : q = q' := Option.some_injective _ hq
      subst e
      show ¬ FiniteDimensional ℂ (prodSub (⊥ : Submodule ℂ ℂ) (t.Kp q))
      exact KClass.not_finiteDimensional_prodSub_bot_left (hch q hq')
  · rintro (_ | q) hq
    · show Module.finrank ℂ (firstSummand : Submodule ℂ (WithLp 2 (ℂ × t.K))) = 1
      rw [AddTopAux.firstSummand_eq, KClass.finrank_prodSub_bot_right, finrank_top,
        Module.finrank_self]
    · show Module.finrank ℂ (prodSub (⊥ : Submodule ℂ ℂ) (t.Kp q)) = 1
      rw [KClass.finrank_prodSub_bot_left]
      exact hnch q fun h => hq ⟨q, rfl, h⟩

/-- The step (K3), second part, of Lemma 5.5 and Theorem 5.7. -/
theorem K_top : stmt_K_top := by
  intro H _ _ A t x ht hx
  obtain ⟨hcs, hK, hch, hnch⟩ := ht
  refine ⟨hcs, KClass.kprops_top A t.T t.Kp hcs hK hx, ?_, ?_⟩
  · rintro (_ | q) ⟨q', hq, hq'⟩
    · exact (Option.some_ne_none q' hq.symm).elim
    · have e : q = q' := Option.some_injective _ hq
      subst e
      show ¬ FiniteDimensional ℂ (prodSub (t.Kp q) (⊥ : Submodule ℂ ℂ))
      exact KClass.not_finiteDimensional_prodSub_bot_right (hch q hq')
  · rintro (_ | q) hq
    · show Module.finrank ℂ (prodSub (⊥ : Submodule ℂ t.K) (⊤ : Submodule ℂ ℂ)) = 1
      rw [KClass.finrank_prodSub_bot_left, finrank_top, Module.finrank_self]
    · show Module.finrank ℂ (prodSub (t.Kp q) (⊥ : Submodule ℂ ℂ)) = 1
      rw [KClass.finrank_prodSub_bot_right]
      exact hnch q fun h => hq ⟨q, rfl, h⟩

/-- The step (K4) of Lemma 5.5 and Theorem 5.7, given Proposition 5.6 (general form). -/
theorem K_union_of (h : stmt_prop_disjoint_gen.{0}) : stmt_K_union := by
  intro H _ _ _ _ A t c n hA ht hc hn
  obtain ⟨hcs, hK, hch, hnch⟩ := ht
  refine ⟨hcs.trans hc.le, KClass.kprops_union h A hA t.T t.Kp hcs hK hc hn, ?_, ?_⟩
  · rintro (q | j) hq
    · show ¬ FiniteDimensional ℂ
        (prodSub (t.Kp q) (⊥ : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))))
      exact KClass.not_finiteDimensional_prodSub_bot_right (hch q hq)
    · show ¬ FiniteDimensional ℂ (prodSub (⊥ : Submodule ℂ t.K) (coordSub H n j))
      exact KClass.not_finiteDimensional_prodSub_bot_left
        (KClass.not_finiteDimensional_coordSub hA.1 j)
  · rintro (q | j) hq
    · show Module.finrank ℂ
        (prodSub (t.Kp q) (⊥ : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)))) = 1
      rw [KClass.finrank_prodSub_bot_right]
      exact hnch q hq
    · exact (hq trivial).elim

/-- **Lemma 5.5** and **Theorem 5.7**, given the step (K4) (which follows from Proposition 5.6 by
`K_union_of`). -/
theorem thm_K_of (hU : stmt_K_union) : stmt_thm_K := by
  intro H _ _ _ _ A hA t ht
  have hgood : KGood A t := by
    induction ht with
    | one => exact K_one H A
    | chain c n hc hn => exact K_chain H A c n hA hc hn
    | bot t y _ hy ih => exact K_bot H A t y ih hy
    | top t x _ hx ih => exact K_top H A t x ih hx
    | union t c n _ hc hn ih => exact hU H A t c n hA ih hc hn
  exact ⟨hgood, (prop_addtop_a.{0} t.K t.P t.T t.Kp hgood.2.1.1 hgood.2.1.2.1).1,
    (prop_addtop_b.{0} t.K t.P t.T t.Kp hgood.2.1.1 hgood.2.1.2.1).1⟩

end ISP
