import ISP.DistTestVec
import ISP.Main

/-!
# `TVBase` for the operator of the construction

Assembles `TVBase c.A (c.J 1 u)` under `IsA5Construction c`, `c.SatisfiesQ`, `IsTransitive c.A`,
`c.HasP7`, `u ∉ Set.range (c.T 1)` and `c.SatisfiesSu u`, given Lemma 7.3 at finite stages
(`stmt_W2_construction`):
* `‖c.A‖ ≤ 1` from `IsA5Construction`, `spectralRadius ℂ c.A = 0` and non-surjectivity of
  `c.A^*` from `abasic_construction` (Lemma 3.4);
* `m = mSeq c.D`, with persistent powers and bounded ratios from `lem_persistent` and `lem_ratios`
  (using `mSeq c.D 0 = mSeq c.D 1`);
* test vectors `ψ (k + 2) t = c.J (k + 2) ((c.T (k + 2)^*)^{t−1} ψ₁)` (zero for `n < 2` or
  `t + 1 > m_n`) from `testvectors` (Lemma 7.2), with Lemma 7.3(a), (b) supplied by `hW2`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DistC6

theorem mSeq_zero_eq_one (D : ℕ → ℕ) : mSeq D 0 = mSeq D 1 := rfl

end DistC6

/-- The operator of the construction under (Q) and `(S_u)`, if transitive, has the properties
`TVBase` with the vector `u` (viewed in `ℓ²`), given Lemma 7.3 at finite stages. -/
theorem tvbase_construction_of (hW2 : stmt_W2_construction) : stmt_tvbase_construction := by
  intro c u hc hQ htr hP7 hu hSu
  have hab := abasic_construction c hc htr
  have hA1 : ‖c.A‖ ≤ 1 := hc.2.2.2.2.2.2.2.2.1
  have hqn : spectralRadius ℂ c.A = 0 := hab.2.2.2.2.2.2.2 hQ
  have hns : ¬ Function.Surjective (ContinuousLinearMap.adjoint c.A) := hab.2.2.2.2.1
  have htv := (testvectors c u hc hP7 hu).2
  let ψ1 : ∀ k, 1 ≤ k → Blk c.D (k + 1) := fun k hk => Classical.choose (htv k hk)
  have hψ1_spec : ∀ k (hk : 1 ≤ k), c.testSet u k 1 = {ψ1 k hk} ∧
      ∀ t, 1 ≤ t → t + 1 ≤ mSeq c.D (k + 1) →
        c.testSet u k t = {(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) (ψ1 k hk)} ∧
        ‖(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) (ψ1 k hk)‖ ≤ ‖ψ1 k hk‖ :=
    fun k hk => Classical.choose_spec (htv k hk)
  let ψ : ℕ → ℕ → ell2 := fun n t =>
    match n with
    | 0 => 0
    | 1 => 0
    | k + 2 =>
      if 1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2) then
        c.J (k + 2) ((ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1))
          (ψ1 (k + 1) (Nat.succ_pos k)))
      else 0
  refine ⟨htr, hA1, hqn, hns, mSeq c.D, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lem_persistent c hc).1
  · obtain ⟨ξ, ζ, hξ, hζ, hpers⟩ := (lem_persistent c hc).2
    refine ⟨c.J 1 ξ, c.J 1 ζ, ?_, ?_, fun n => ?_⟩
    · rw [(c.J 1).norm_map]; exact hξ
    · rw [(c.J 1).norm_map]; exact hζ
    · rcases n with _ | n
      · rw [DistC6.mSeq_zero_eq_one]
        exact hpers 1 le_rfl
      · exact hpers (n + 1) (Nat.succ_pos n)
  · intro s
    obtain ⟨B, hB⟩ := lem_ratios c hc s
    refine ⟨B, ?_⟩
    rintro r ⟨n, hsm, rfl⟩
    rcases n with _ | n
    · rw [DistC6.mSeq_zero_eq_one] at hsm ⊢
      exact hB ⟨1, le_rfl, hsm, rfl⟩
    · exact hB ⟨n + 1, Nat.succ_pos n, hsm, rfl⟩
  · intro n t ht
    rcases n with _ | _ | k
    · simp only [ψ, norm_zero, le_rfl]
    · simp only [ψ, norm_zero, le_rfl]
    · have hm2 : 2 ≤ mSeq c.D (k + 2) := (Persist.mSeq_bounds hc.1 (k + 1)).1
      have h1 : ψ (k + 2) 1 = c.J (k + 2) (ψ1 (k + 1) (Nat.succ_pos k)) := by
        simp only [ψ, ite_eq_left (show 1 ≤ 1 ∧ 1 + 1 ≤ mSeq c.D (k + 2) by omega), Nat.sub_self,
          pow_zero, one_apply_eq_self]
      rw [h1]
      by_cases htm : t + 1 ≤ mSeq c.D (k + 2)
      · have ht' : ψ (k + 2) t = c.J (k + 2)
            ((ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1)) (ψ1 (k + 1) (Nat.succ_pos k))) := by
          simp only [ψ, ite_eq_left (And.intro ht htm)]
        rw [ht', (c.J (k + 2)).norm_map, (c.J (k + 2)).norm_map]
        exact ((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).2
      · have ht' : ψ (k + 2) t = 0 := by
          simp only [ψ, ite_eq_right (show ¬ (1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2)) from fun h => htm h.2)]
        rw [ht', norm_zero]
        exact norm_nonneg _
  · intro n t k' hn ht htm hnk'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let ψt : Blk c.D (k + 2) :=
      (ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1)) (ψ1 (k + 1) (Nat.succ_pos k))
    have hmem : ψt ∈ c.testSet u (k + 1) t := by
      rw [((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).1]
      exact Set.mem_singleton _
    have hψ : ψ (k + 2) t = c.J (k + 2) ψt := by
      simp only [ψ, ite_eq_left (And.intro ht htm)]
      rfl
    rw [hψ]
    exact (hW2 c u hc hP7 hu hSu (k + 1) t ψt (Nat.succ_pos k) ht hmem).1 htm k' hnk'
  · intro n s t hn hs hsm ht htm e he
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have htm1 : t + 1 ≤ mSeq c.D (k + 2) := by omega
    let ψt : Blk c.D (k + 2) :=
      (ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1)) (ψ1 (k + 1) (Nat.succ_pos k))
    have hmem : ψt ∈ c.testSet u (k + 1) t := by
      rw [((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm1).1]
      exact Set.mem_singleton _
    have hψ : ψ (k + 2) t = c.J (k + 2) ψt := by
      simp only [ψ, ite_eq_left (And.intro ht htm1)]
      rfl
    rw [hψ]
    exact (hW2 c u hc hP7 hu hSu (k + 1) t ψt (Nat.succ_pos k) ht hmem).2 htm s hs hsm e he

end ISP
