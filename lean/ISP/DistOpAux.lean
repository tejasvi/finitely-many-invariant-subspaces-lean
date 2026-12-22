import ISP.Spec16

/-!
# Theorem 8.4: block coordinates and subspaces on `PiLp 2 E`

Basic coordinate formulas and subspace characterizations for the block Hilbert space `PiLp 2 E`
(`E : ι → Type`, `ι` finite) and `DistSp κ`:
* `piIncl`, `piProj`, `diagBlock`, `piProjOn` (coordinate values, norms, inner products,
  idempotence, self-adjointness);
* `blockSub` and `sumSub (blockSub κ) S` (membership by vanishing coordinates, closedness,
  orthogonal complement, pairwise orthogonality, non-triviality, intersections).
-/

namespace ISP

open scoped InnerProductSpace

namespace DistG2

/-! ### Coordinate inclusions, projections, and diagonal blocks on `PiLp 2 E` -/

section Pi

variable {ι : Type} (E : ι → Type)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

@[simp]
theorem piProj_apply (i : ι) (x : PiLp 2 E) : piProj E i x = x i := rfl

theorem piLp_sum_apply {α : Type*} (s : Finset α) (f : α → PiLp 2 E) (j : ι) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  simpa only [piProj_apply] using map_sum (piProj E j) f s

@[simp]
theorem piIncl_apply_self (i : ι) (v : E i) : piIncl E i v i = v := by
  classical
  change (Pi.single i v : ∀ k, E k) i = v
  exact Pi.single_eq_same i v

theorem piIncl_apply_ne {i j : ι} (h : j ≠ i) (v : E i) : piIncl E i v j = 0 := by
  classical
  change (Pi.single i v : ∀ k, E k) j = 0
  exact Pi.single_eq_of_ne h v

theorem piIncl_apply (i j : ι) (v : E i) [Decidable (j = i)] :
    piIncl E i v j = if h : j = i then h ▸ v else 0 := by
  by_cases h : j = i
  · subst h
    simp [piIncl_apply_self]
  · simp [piIncl_apply_ne E h, h]

theorem piProj_piIncl_self (i : ι) :
    piProj E i ∘L piIncl E i = ContinuousLinearMap.id ℂ (E i) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [piIncl_apply_self]

theorem piProj_piIncl_ne {i j : ι} (h : j ≠ i) : piProj E j ∘L piIncl E i = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [piIncl_apply_ne E h]

@[simp]
theorem diagBlock_apply (X : PiLp 2 E →L[ℂ] PiLp 2 E) (i : ι) (v : E i) :
    diagBlock E X i v = X (piIncl E i v) i := rfl

theorem diagBlock_one (i : ι) :
    diagBlock E (1 : PiLp 2 E →L[ℂ] PiLp 2 E) i = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [diagBlock_apply]

variable [Fintype ι]

theorem diagBlock_smul (c : ℂ) (X : PiLp 2 E →L[ℂ] PiLp 2 E) (i : ι) :
    diagBlock E (c • X) i = c • diagBlock E X i := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [diagBlock_apply]

theorem diagBlock_sub (X Y : PiLp 2 E →L[ℂ] PiLp 2 E) (i : ι) :
    diagBlock E (X - Y) i = diagBlock E X i - diagBlock E Y i := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [diagBlock_apply]

theorem diagBlock_algebraMap (z : ℂ) (i : ι) :
    diagBlock E (algebraMap ℂ (PiLp 2 E →L[ℂ] PiLp 2 E) z) i =
      algebraMap ℂ (E i →L[ℂ] E i) z := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [diagBlock_apply]

theorem norm_piIncl (i : ι) (v : E i) : ‖piIncl E i v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_eq_single i]
  · rw [piIncl_apply_self]
  · intro j _ hji
    rw [piIncl_apply_ne E hji, norm_zero, zero_pow two_ne_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [∀ i, InnerProductSpace ℂ (E i)] in
theorem norm_coord_le (x : PiLp 2 E) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)

theorem inner_piIncl_left (i : ι) (v : E i) (x : PiLp 2 E) :
    ⟪piIncl E i v, x⟫_ℂ = ⟪v, x i⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [piIncl_apply_self]
  · intro j _ hji
    rw [piIncl_apply_ne E hji, inner_zero_left]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem inner_piIncl_right (i : ι) (x : PiLp 2 E) (v : E i) :
    ⟪x, piIncl E i v⟫_ℂ = ⟪x i, v⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [piIncl_apply_self]
  · intro j _ hji
    rw [piIncl_apply_ne E hji, inner_zero_right]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem sum_piIncl_coord (x : PiLp 2 E) : ∑ i, piIncl E i (x i) = x := by
  refine PiLp.ext fun j => ?_
  rw [piLp_sum_apply, Finset.sum_eq_single j]
  · exact piIncl_apply_self E j (x j)
  · intro i _ hij
    exact piIncl_apply_ne E (Ne.symm hij) (x i)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem piProjOn_apply_mem {A : Set ι} {j : ι} (hj : j ∈ A) (x : PiLp 2 E) :
    piProjOn E A x j = x j := by
  classical
  unfold piProjOn
  rw [sum_apply, piLp_sum_apply, Finset.sum_eq_single j]
  · simp [hj, piIncl_apply_self]
  · intro i _ hij
    split_ifs
    · exact piIncl_apply_ne E (Ne.symm hij) (x i)
    · simp
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

theorem piProjOn_apply_notMem {A : Set ι} {j : ι} (hj : j ∉ A) (x : PiLp 2 E) :
    piProjOn E A x j = 0 := by
  classical
  unfold piProjOn
  rw [sum_apply, piLp_sum_apply, Finset.sum_eq_single j]
  · simp [hj]
  · intro i _ hij
    split_ifs
    · exact piIncl_apply_ne E (Ne.symm hij) (x i)
    · simp
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

open Classical in
theorem piProjOn_apply (A : Set ι) (x : PiLp 2 E) (j : ι) :
    piProjOn E A x j = if j ∈ A then x j else 0 := by
  by_cases hj : j ∈ A
  · simp [hj, piProjOn_apply_mem E hj]
  · simp [hj, piProjOn_apply_notMem E hj]

theorem piProjOn_piProjOn_apply (A B : Set ι) (x : PiLp 2 E) :
    piProjOn E A (piProjOn E B x) = piProjOn E (A ∩ B) x := by
  refine PiLp.ext fun j => ?_
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B
  · rw [piProjOn_apply_mem E hA, piProjOn_apply_mem E hB,
      piProjOn_apply_mem E (show j ∈ A ∩ B from ⟨hA, hB⟩)]
  · rw [piProjOn_apply_mem E hA, piProjOn_apply_notMem E hB,
      piProjOn_apply_notMem E (show j ∉ A ∩ B from fun h => hB h.2)]
  · rw [piProjOn_apply_notMem E hA,
      piProjOn_apply_notMem E (show j ∉ A ∩ B from fun h => hA h.1)]
  · rw [piProjOn_apply_notMem E hA,
      piProjOn_apply_notMem E (show j ∉ A ∩ B from fun h => hA h.1)]

theorem piProjOn_idem (A : Set ι) : piProjOn E A ∘L piProjOn E A = piProjOn E A := by
  refine ContinuousLinearMap.ext fun x => ?_
  change piProjOn E A (piProjOn E A x) = piProjOn E A x
  rw [piProjOn_piProjOn_apply, Set.inter_self]

theorem piProjOn_add_compl (A : Set ι) (x : PiLp 2 E) :
    piProjOn E A x + piProjOn E Aᶜ x = x := by
  refine PiLp.ext fun j => ?_
  rw [PiLp.add_apply]
  by_cases hj : j ∈ A
  · rw [piProjOn_apply_mem E hj, piProjOn_apply_notMem E (not_not.2 hj), add_zero]
  · rw [piProjOn_apply_notMem E hj, piProjOn_apply_mem E hj, zero_add]

theorem norm_piProjOn_apply_le (A : Set ι) (x : PiLp 2 E) : ‖piProjOn E A x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ A
  · rw [piProjOn_apply_mem E hj]
  · rw [piProjOn_apply_notMem E hj, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

theorem norm_piProjOn_le (A : Set ι) : ‖piProjOn E A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact norm_piProjOn_apply_le E A x

theorem inner_piProjOn_left (A : Set ι) (x y : PiLp 2 E) :
    ⟪piProjOn E A x, y⟫_ℂ = ⟪x, piProjOn E A y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ A
  · rw [piProjOn_apply_mem E hj, piProjOn_apply_mem E hj]
  · rw [piProjOn_apply_notMem E hj, piProjOn_apply_notMem E hj, inner_zero_left, inner_zero_right]

theorem adjoint_piProjOn [∀ i, CompleteSpace (E i)] (A : Set ι) :
    ContinuousLinearMap.adjoint (piProjOn E A) = piProjOn E A :=
  ((ContinuousLinearMap.eq_adjoint_iff (piProjOn E A) (piProjOn E A)).2
    (inner_piProjOn_left E A)).symm

end Pi

/-! ### `blockSub` and `sumSub (blockSub κ) S` -/

section Blocks

variable {P : Type} [Fintype P]

theorem piIncl_mem_blockSub (κ : P → Bool) (q : P) (v : blk κ q) :
    piIncl (blk κ) q v ∈ blockSub κ q :=
  ⟨v, rfl⟩

theorem mem_blockSub_iff {κ : P → Bool} {q : P} {x : DistSp κ} :
    x ∈ blockSub κ q ↔ ∀ j, j ≠ q → x j = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ j hne
    exact piIncl_apply_ne (blk κ) hne v
  · intro hx
    refine ⟨x q, PiLp.ext fun j => ?_⟩
    change piIncl (blk κ) q (x q) j = x j
    by_cases h : j = q
    · subst h
      exact piIncl_apply_self (blk κ) j (x j)
    · rw [piIncl_apply_ne (blk κ) h, hx j h]

theorem mem_sumSub_blockSub_iff {κ : P → Bool} {S : Set P} {x : DistSp κ} :
    x ∈ sumSub (blockSub κ) S ↔ ∀ q ∉ S, x q = 0 := by
  constructor
  · intro hx
    have hle : sumSub (blockSub κ) S ≤
        ⨅ (q : P) (_ : q ∉ S), LinearMap.ker (piProj (blk κ) q : DistSp κ →ₗ[ℂ] blk κ q) := by
      refine iSup_le fun p => iSup_le fun hp => le_iInf fun q => le_iInf fun hq => ?_
      rintro y ⟨v, rfl⟩
      have hqp : q ≠ p := fun h => hq (h ▸ hp)
      exact piIncl_apply_ne (blk κ) hqp v
    have hmem := hle hx
    intro q hq
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hmem q) hq
  · intro hx
    rw [← sum_piIncl_coord (blk κ) x]
    refine Submodule.sum_mem _ fun q _ => ?_
    by_cases hq : q ∈ S
    · exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq (piIncl_mem_blockSub κ q (x q)))
    · rw [hx q hq, map_zero]
      exact Submodule.zero_mem _

theorem blockSub_eq_sumSub_singleton (κ : P → Bool) (q : P) :
    blockSub κ q = sumSub (blockSub κ) {q} := by
  ext x
  rw [mem_blockSub_iff, mem_sumSub_blockSub_iff]
  rfl

theorem piProjOn_eq_self_iff_mem_sumSub (κ : P → Bool) (S : Set P) (x : DistSp κ) :
    piProjOn (blk κ) S x = x ↔ x ∈ sumSub (blockSub κ) S := by
  rw [mem_sumSub_blockSub_iff]
  constructor
  · intro h q hq
    have := congrArg (fun z : DistSp κ => z q) h
    rw [piProjOn_apply_notMem (blk κ) hq] at this
    exact this.symm
  · intro hx
    refine PiLp.ext fun q => ?_
    by_cases hq : q ∈ S
    · exact piProjOn_apply_mem (blk κ) hq x
    · rw [piProjOn_apply_notMem (blk κ) hq, hx q hq]

theorem piProjOn_mem_sumSub (κ : P → Bool) (S : Set P) (x : DistSp κ) :
    piProjOn (blk κ) S x ∈ sumSub (blockSub κ) S := by
  rw [mem_sumSub_blockSub_iff]
  intro q hq
  exact piProjOn_apply_notMem (blk κ) hq x

theorem isClosed_sumSub_blockSub (κ : P → Bool) (S : Set P) :
    IsClosed (sumSub (blockSub κ) S : Set (DistSp κ)) := by
  have heq : (sumSub (blockSub κ) S : Set (DistSp κ)) = {x | piProjOn (blk κ) S x = x} := by
    ext x
    exact (piProjOn_eq_self_iff_mem_sumSub κ S x).symm
  rw [heq]
  exact isClosed_eq (piProjOn (blk κ) S).continuous continuous_id

theorem isClosed_blockSub (κ : P → Bool) (q : P) : IsClosed (blockSub κ q : Set (DistSp κ)) := by
  rw [blockSub_eq_sumSub_singleton]
  exact isClosed_sumSub_blockSub κ {q}

theorem orthogonal_sumSub_blockSub (κ : P → Bool) (S : Set P) :
    (sumSub (blockSub κ) S)ᗮ = sumSub (blockSub κ) Sᶜ := by
  ext x
  rw [Submodule.mem_orthogonal, mem_sumSub_blockSub_iff]
  constructor
  · intro hx q hq
    have hq' : q ∈ S := not_not.1 hq
    have hmem : piIncl (blk κ) q (x q) ∈ sumSub (blockSub κ) S :=
      Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq' (piIncl_mem_blockSub κ q (x q)))
    have h0 := hx _ hmem
    rw [inner_piIncl_left] at h0
    exact inner_self_eq_zero.1 h0
  · intro hx u hu
    rw [mem_sumSub_blockSub_iff] at hu
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q ∈ S
    · rw [hx q (not_not.2 hq), inner_zero_right]
    · rw [hu q hq, inner_zero_left]

theorem pairwise_orthogonal_blockSub (κ : P → Bool) :
    Pairwise (fun p q => blockSub κ p ⟂ blockSub κ q) := by
  intro p q hpq
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro x hx y hy
  rw [mem_blockSub_iff] at hx hy
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = p
  · rw [hy j (hj ▸ hpq), inner_zero_right]
  · rw [hx j hj, inner_zero_left]

theorem iSup_blockSub (κ : P → Bool) : (⨆ q, blockSub κ q) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ sumSub (blockSub κ) Set.univ := by
    rw [mem_sumSub_blockSub_iff]
    intro q hq
    exact absurd (Set.mem_univ q) hq
  refine (iSup_le fun q => iSup_le fun _ => le_iSup (blockSub κ) q) hx

theorem blockSp_exists_ne_zero : ∀ b : Bool, ∃ v : BlockSp b, v ≠ 0
  | false =>
    show ∃ v : ℂ, v ≠ 0 from ⟨1, one_ne_zero⟩
  | true =>
    show ∃ v : ell2, v ≠ 0 from
      ⟨lp.single 2 (0 : ℕ) (1 : ℂ), fun h0 => by
        have := congrArg (fun z : ell2 => z 0) h0
        rw [lp.single_apply_self] at this
        exact one_ne_zero this⟩

theorem blockSub_ne_bot (κ : P → Bool) (q : P) : blockSub κ q ≠ ⊥ := by
  obtain ⟨v, hv⟩ := blockSp_exists_ne_zero (κ q)
  intro hbot
  have hmem : piIncl (blk κ) q v ∈ (⊥ : Submodule ℂ (DistSp κ)) :=
    hbot ▸ piIncl_mem_blockSub κ q v
  have h0 : piIncl (blk κ) q v = 0 := (Submodule.mem_bot ℂ).1 hmem
  have := congrArg (fun z : DistSp κ => z q) h0
  rw [piIncl_apply_self, PiLp.zero_apply] at this
  exact hv this

theorem sumSub_blockSub_inter (κ : P → Bool) (S T : Set P) :
    sumSub (blockSub κ) S ⊓ sumSub (blockSub κ) T = sumSub (blockSub κ) (S ∩ T) := by
  ext x
  simp only [Submodule.mem_inf, mem_sumSub_blockSub_iff, Set.mem_inter_iff, not_and_or]
  exact ⟨fun ⟨hS, hT⟩ q hq => hq.elim (hS q) (hT q),
    fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩⟩

end Blocks

end DistG2

end ISP
