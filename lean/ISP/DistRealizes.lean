import ISP.DistCaseOne

/-!
# Theorem 8.4: assembly of the inductive proof of realization

From the three pieces of the inductive step (`stmt_dist_case_one`, `stmt_dist_step1`, and
`stmt_dist_step2`), we prove `ISP.dist_realizes_of`: for good data `d : DistData P`, `d.op`
realizes `P` through the blocks `blockSub d.κ`.

The only non-trivial part of `Realizes d.op (blockSub d.κ)` is showing that every `M ∈ Lat d.op`
equals `H_S = sumSub (blockSub d.κ) S` for some lower set `S ⊆ P`. We prove by induction on `k`
that every `M ∈ Lat d.op` contained in `H_{rk < k}` has this form for a lower set `S ⊆ {rk < k}`:
* if no element has rank `k`, `{rk < k + 1} = {rk < k}`;
* if `p` has `d.rk p = k`, the induction hypothesis gives `M ∩ H_{rk < k} = H_S`, and
  `M' = M ⊓ H_S^⊥` satisfies `d.IsStep p S M'`, with `M = H_S ⊔ M'`.
* Case 1 (`d.κ p = false`) or strong induction on `d.rk i` using Step 1 followed by Step 2
  (`d.κ p = true`) yields `d.StepDone p S M'`: either `M' = ⊥` (so `M = H_S`), or
  `M' = blockSub d.κ p` with every lower cover of `p` in `S` (so `insert p S` is a lower set and
  `M = H_{insert p S}`).
-/

namespace ISP

open scoped InnerProductSpace

namespace DistG57

open DistG2

section RealizesHelpers

variable {P : Type} [PartialOrder P] [Fintype P]

/-- Inserting `p` into a lower set `S` containing all lower covers of `p` yields a lower set. -/
theorem isLowerSet_insert_of_covBy {S : Set P} {p : P} (hS : IsLowerSet S)
    (hcov : ∀ q, q ⋖ p → q ∈ S) : IsLowerSet (insert p S) := by
  intro a b hba ha
  rcases Set.mem_insert_iff.1 ha with rfl | haS
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · exact Set.mem_insert _ _
    · obtain ⟨c, hbc, hcp⟩ := exists_covBy_of_lt_finite hlt
      exact Set.mem_insert_of_mem _ (hS hbc (hcov c hcp))
  · exact Set.mem_insert_of_mem _ (hS hba haS)

omit [PartialOrder P] in
/-- `H_{insert p S} = H_S ⊔ H_p`. -/
theorem sumSub_insert (κ : P → Bool) (p : P) (S : Set P) :
    sumSub (blockSub κ) (insert p S) = sumSub (blockSub κ) S ⊔ blockSub κ p := by
  rw [sumSub, iSup_insert, sup_comm]
  rfl

omit [PartialOrder P] in
/-- Orthogonal decomposition `M = H_S ⊔ (M ⊓ H_S^⊥)` when `H_S ≤ M`. -/
theorem eq_sup_inf_orthogonal {κ : P → Bool} {S : Set P} {M : Submodule ℂ (DistSp κ)}
    (hle : sumSub (blockSub κ) S ≤ M) :
    M = sumSub (blockSub κ) S ⊔ (M ⊓ (sumSub (blockSub κ) S)ᗮ) := by
  refine le_antisymm ?_ (sup_le hle inf_le_left)
  intro x hx
  have hS : piProjOn (blk κ) S x ∈ sumSub (blockSub κ) S := piProjOn_mem_sumSub κ S x
  have hSc_eq : piProjOn (blk κ) Sᶜ x = x - piProjOn (blk κ) S x :=
    eq_sub_of_add_eq' (piProjOn_add_compl (blk κ) S x)
  have hSc_M : piProjOn (blk κ) Sᶜ x ∈ M := by
    rw [hSc_eq]
    exact M.sub_mem hx (hle hS)
  have hSc_orth : piProjOn (blk κ) Sᶜ x ∈ (sumSub (blockSub κ) S)ᗮ := by
    rw [orthogonal_sumSub_blockSub]
    exact piProjOn_mem_sumSub κ Sᶜ x
  rw [← piProjOn_add_compl (blk κ) S x]
  exact Submodule.add_mem_sup hS ⟨hSc_M, hSc_orth⟩

/-- Verification of `d.IsStep p S (M ⊓ H_S^⊥)` in the induction step. -/
theorem isStep_of_inf (d : DistData P) (hd : d.Good) {p : P} {S : Set P}
    {M : Submodule ℂ (DistSp d.κ)} (hM : M ∈ Lat d.op)
    (hMle : M ≤ sumSub (blockSub d.κ) {q | d.rk q ≤ d.rk p})
    (hS_low : IsLowerSet S) (hS_rk : ∀ q ∈ S, d.rk q < d.rk p)
    (hinter : M ⊓ sumSub (blockSub d.κ) {q | d.rk q < d.rk p} = sumSub (blockSub d.κ) S) :
    d.IsStep p S (M ⊓ (sumSub (blockSub d.κ) S)ᗮ) := by
  have hSleM : sumSub (blockSub d.κ) S ≤ M := hinter ▸ inf_le_left
  refine ⟨hS_low, hS_rk, hM.1.inter (Submodule.isClosed_orthogonal _), ?_, ?_, ?_⟩
  · -- vanishing on `S` and above `rk p`
    rintro x ⟨hxM, hxO⟩ q (hqS | hqgt)
    · rw [orthogonal_sumSub_blockSub] at hxO
      exact mem_sumSub_blockSub_iff.1 hxO q (not_not.2 hqS)
    · exact mem_sumSub_blockSub_iff.1 (hMle hxM) q (not_le_of_gt hqgt)
  · -- invariance under the compression to `{q ∉ S ∧ rk q ≤ rk p}`
    rintro x ⟨hxM, _⟩
    have hproj : piProjOn (blk d.κ) {q | q ∉ S ∧ d.rk q ≤ d.rk p} (d.op x) =
        piProjOn (blk d.κ) Sᶜ (d.op x) :=
      piProjOn_inter_compl_op d (isLowerSet_rk_le d hd (d.rk p)) (hMle hxM)
    rw [hproj]
    have hS_op : piProjOn (blk d.κ) S (d.op x) ∈ sumSub (blockSub d.κ) S :=
      piProjOn_mem_sumSub d.κ S (d.op x)
    have hSc_eq : piProjOn (blk d.κ) Sᶜ (d.op x) = d.op x - piProjOn (blk d.κ) S (d.op x) :=
      eq_sub_of_add_eq' (piProjOn_add_compl (blk d.κ) S (d.op x))
    refine ⟨?_, ?_⟩
    · rw [hSc_eq]
      exact M.sub_mem (hM.2 x hxM) (hSleM hS_op)
    · rw [orthogonal_sumSub_blockSub]
      exact piProjOn_mem_sumSub d.κ Sᶜ (d.op x)
  · -- injectivity of the `p`-coordinate
    rintro x ⟨hxM, hxO⟩ hxp
    have hxH' : x ∈ sumSub (blockSub d.κ) {q | d.rk q < d.rk p} := by
      rw [mem_sumSub_blockSub_iff]
      intro q hq
      have hge : d.rk p ≤ d.rk q := not_lt.1 hq
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hqp : q = p := good_rk_inj d hd heq.symm
        rwa [hqp]
      · exact mem_sumSub_blockSub_iff.1 (hMle hxM) q (not_le_of_gt hgt)
    have hxS : x ∈ sumSub (blockSub d.κ) S := by
      rw [← hinter]
      exact ⟨hxM, hxH'⟩
    have hxbot : x ∈ sumSub (blockSub d.κ) S ⊓ (sumSub (blockSub d.κ) S)ᗮ := ⟨hxS, hxO⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hxbot
    exact (Submodule.mem_bot ℂ).1 hxbot

end RealizesHelpers

end DistG57

open DistG2 DistG57 in
/-- **Theorem 8.4** (sufficiency, realization): from Case 1, Step 1, and Step 2 of the inductive
step, `d.op` realizes `P` through the blocks `blockSub d.κ`. -/
theorem dist_realizes_of (h1 : stmt_dist_case_one) (hs1 : stmt_dist_step1)
    (hs2 : stmt_dist_step2) : stmt_dist_realizes := by
  intro P _ _ d hd
  refine ⟨blockSub_ne_bot d.κ, isClosed_blockSub d.κ, pairwise_orthogonal_blockSub d.κ,
    iSup_blockSub d.κ, ?_⟩
  -- Inductive classification of invariant subspaces supported in `{q | d.rk q < k}`.
  have hind : ∀ k : ℕ, ∀ M ∈ Lat d.op, M ≤ sumSub (blockSub d.κ) {q | d.rk q < k} →
      ∃ S : Set P, IsLowerSet S ∧ (∀ q ∈ S, d.rk q < k) ∧ M = sumSub (blockSub d.κ) S := by
    intro k
    induction k with
    | zero =>
      intro M _ hMle
      refine ⟨∅, isLowerSet_empty, fun _ h => False.elim h, ?_⟩
      have hbot : sumSub (blockSub d.κ) {q | d.rk q < 0} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        refine PiLp.ext fun q => ?_
        exact mem_sumSub_blockSub_iff.1 hx q (Nat.not_lt_zero _)
      have hbot' : sumSub (blockSub d.κ) (∅ : Set P) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        refine PiLp.ext fun q => ?_
        exact mem_sumSub_blockSub_iff.1 hx q (Set.notMem_empty q)
      rw [hbot] at hMle
      rw [hbot']
      exact le_antisymm hMle bot_le
    | succ k ih =>
      intro M hM hMle
      by_cases hex : ∃ p : P, d.rk p = k
      · obtain ⟨p, hp_rk⟩ := hex
        have hset_le : {q : P | d.rk q < k + 1} = {q : P | d.rk q ≤ d.rk p} := by
          ext q
          change d.rk q < k + 1 ↔ d.rk q ≤ d.rk p
          omega
        have hset_lt : {q : P | d.rk q < k} = {q : P | d.rk q < d.rk p} := by
          ext q
          change d.rk q < k ↔ d.rk q < d.rk p
          omega
        set H' : Submodule ℂ (DistSp d.κ) := sumSub (blockSub d.κ) {q | d.rk q < k}
        have hH' : H' ∈ Lat d.op := sumSub_rk_lt_mem_Lat_op d hd k
        have hMH' : M ⊓ H' ∈ Lat d.op :=
          ⟨hM.1.inter hH'.1, fun x hx => ⟨hM.2 x hx.1, hH'.2 x hx.2⟩⟩
        obtain ⟨S, hS_low, hS_rk, hinter⟩ := ih (M ⊓ H') hMH' inf_le_right
        have hS_rkp : ∀ q ∈ S, d.rk q < d.rk p := fun q hq => hp_rk ▸ hS_rk q hq
        have hMle' : M ≤ sumSub (blockSub d.κ) {q | d.rk q ≤ d.rk p} := hset_le ▸ hMle
        have hinter' : M ⊓ sumSub (blockSub d.κ) {q | d.rk q < d.rk p} =
            sumSub (blockSub d.κ) S := hset_lt ▸ hinter
        set M' : Submodule ℂ (DistSp d.κ) := M ⊓ (sumSub (blockSub d.κ) S)ᗮ
        have hstep : d.IsStep p S M' := isStep_of_inf d hd hM hMle' hS_low hS_rkp hinter'
        have hdone : d.StepDone p S M' := by
          cases hp : d.κ p with
          | false => exact h1 P d p S M' hd hstep hp
          | true =>
            have hinf0 : ∀ r : ℕ, ∀ i, d.rk i = r → i ∉ S → d.rk i < d.rk p → d.κ i = true →
                ∀ x ∈ M', x i = 0 := fun r =>
              Nat.strong_induction_on r fun r ihr i hir hiS hirp hiκ =>
                hs1 P d p S M' hd hstep hp i hiS hirp hiκ fun i' hi'S hi'lt hi'κ =>
                  ihr (d.rk i') (by omega) i' rfl hi'S (hi'lt.trans hirp) hi'κ
            exact hs2 P d p S M' hd hstep hp fun i hiS hirp hiκ =>
              hinf0 (d.rk i) i rfl hiS hirp hiκ
        have hSleM : sumSub (blockSub d.κ) S ≤ M := hinter ▸ inf_le_left
        have hM_sup : M = sumSub (blockSub d.κ) S ⊔ M' := eq_sup_inf_orthogonal hSleM
        rcases hdone with hM'bot | ⟨hM'eq, hcov⟩
        · refine ⟨S, hS_low, fun q hq => Nat.lt_succ_of_lt (hS_rk q hq), ?_⟩
          rw [hM_sup, hM'bot, sup_bot_eq]
        · refine ⟨insert p S, isLowerSet_insert_of_covBy hS_low hcov, fun q hq => ?_, ?_⟩
          · rcases Set.mem_insert_iff.1 hq with rfl | hqS
            · omega
            · exact Nat.lt_succ_of_lt (hS_rk q hqS)
          · rw [hM_sup, hM'eq, sumSub_insert]
      · have hset_eq : {q : P | d.rk q < k + 1} = {q : P | d.rk q < k} := by
          ext q
          change d.rk q < k + 1 ↔ d.rk q < k
          have hne : d.rk q ≠ k := fun h => hex ⟨q, h⟩
          omega
        rw [hset_eq] at hMle
        obtain ⟨S, hS_low, hS_rk, hMeq⟩ := ih M hM hMle
        exact ⟨S, hS_low, fun q hq => Nat.lt_succ_of_lt (hS_rk q hq), hMeq⟩
  ext M
  constructor
  · intro hM
    set K : ℕ := (∑ q : P, d.rk q) + 1
    have hMle : M ≤ sumSub (blockSub d.κ) {q | d.rk q < K} := by
      intro x _
      rw [mem_sumSub_blockSub_iff]
      intro q hq
      have hle : d.rk q ≤ ∑ r : P, d.rk r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      exact absurd (show d.rk q < K by omega) hq
    obtain ⟨S, hS_low, -, hMeq⟩ := hind K M hM hMle
    exact ⟨S, hS_low, hMeq⟩
  · rintro ⟨S, hS_low, rfl⟩
    exact sumSub_mem_Lat_op d hS_low

end ISP
