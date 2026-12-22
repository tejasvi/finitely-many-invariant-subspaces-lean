import ISP.KClassBase

/-!
# The class `𝒦`: the steps (K1) and (K2)

* (K1): `T = 0` on `ℂ` is quasinilpotent, realizes the one-point poset (`Lat 0 = {0, ℂ}`) and satisfies the growth
  bound with `C = 0`; the gap `ℂ` is one-dimensional.
* (K2): `𝒥_n(cA)` with `c > 0`. The subspaces `H ⊗ ℂ e_j` are nonzero, closed, pairwise orthogonal and span `H^n`;
  the lower sets of the chain `Fin n` are the sets `{i < k}`, and `⊕_{i < k} H ⊗ ℂ e_i = H^{(k)}`. Proposition 4.3 for
  `B = cA` (transitive, `Lat (cA) = Lat A`, with persistent powers since `‖(cA)^m‖ = c^m ‖A^m‖`) gives the
  realization. The binomial expansion `(𝒥^m z)_j = ∑_s C(m, s) B^{m−s} z_{j+s}` gives
  `‖𝒥_n(cA)^m‖ ≤ n ∑_{s < n} C(m, s) c^{m−s} ‖A^{m−s}‖`, and `C(m, s) ≤ m^n`, `c^{m−s} ≤ max(1, c⁻¹)^n c^m` give
  the growth bound; quasinilpotence follows from it. The gaps `H ⊗ ℂ e_j ≅ H` are infinite-dimensional.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace KClass

/-! ### (K1) -/

theorem realizes_one : Realizes (0 : ℂ →L[ℂ] ℂ) (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) := by
  have hsup : (⨆ _ : Unit, (⊤ : Submodule ℂ ℂ)) = ⊤ := iSup_const
  refine ⟨fun _ => ?_, fun _ => AddTopAux.isClosed_top_sub ℂ,
    fun p q h => (h (Subsingleton.elim p q)).elim, hsup, ?_⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨1, Submodule.mem_top, one_ne_zero⟩
  · have h0 : Lat (0 : ℂ →L[ℂ] ℂ) = {⊥, ⊤} := DisjointProof.isTransitive_zero
    rw [h0]
    ext M
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨∅, isLowerSet_empty, (AddTopAux.sumSub_empty _).symm⟩
      · exact ⟨Set.univ, isLowerSet_univ,
          (AddTopAux.sumSub_eq_top _ hsup fun _ => Set.mem_univ _).symm⟩
    · rintro ⟨S, _, rfl⟩
      by_cases h : () ∈ S
      · right
        exact AddTopAux.sumSub_eq_top _ hsup fun _ => h
      · left
        have hS : S = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => h hu
        rw [hS]
        exact AddTopAux.sumSub_empty _

/-! ### The subspaces `H ⊗ ℂ e_j` -/

section Coord

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem mem_coordSub {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) (j : Fin n) :
    z ∈ coordSub H n j ↔ ∀ i : Fin n, i ≠ j → z i = 0 := by
  simp [coordSub, Submodule.mem_iInf]

theorem single_mem_coordSub {n : ℕ} (j : Fin n) (v : H) :
    PiLp.single 2 j v ∈ coordSub H n j :=
  (mem_coordSub _ j).2 fun _ hi => PiLp.single_eq_of_ne (β := fun _ : Fin n => H) _ hi v

theorem isClosed_coordSub {n : ℕ} (j : Fin n) :
    IsClosed (coordSub H n j : Set (PiLp 2 (fun _ : Fin n => H))) := by
  have h : (coordSub H n j : Set (PiLp 2 (fun _ : Fin n => H))) =
      ⋂ (i : Fin n) (_ : i ≠ j), {z : PiLp 2 (fun _ : Fin n => H) | z i = 0} := by
    ext z
    simp only [SetLike.mem_coe, mem_coordSub, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n => H) i) continuous_const

theorem isOrtho_coordSub {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    coordSub H n i ⟂ coordSub H n j := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k = i
  · rw [(mem_coordSub v j).1 hv k (by rw [hki]; exact hij), inner_zero_right]
  · rw [(mem_coordSub u i).1 hu k hki, inner_zero_left]

omit [InnerProductSpace ℂ H] in
theorem eq_sum_single {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) :
    z = ∑ j, PiLp.single 2 j (z j) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sum]
  simp only [PiLp.ofLp_single]
  exact (Finset.univ_sum_single _).symm

theorem iSup_coordSub {n : ℕ} : (⨆ j, coordSub H n j) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  rw [eq_sum_single z]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.mem_iSup_of_mem j (single_mem_coordSub j (z j))

theorem isLowerSet_lt {n : ℕ} (k : ℕ) : IsLowerSet {i : Fin n | i.val < k} :=
  fun _ _ hba ha => lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hba) ha

/-- The lower sets of the chain `Fin n` are the sets `{i < k}`, `k ≤ n`. -/
theorem eq_lt_of_isLowerSet {n : ℕ} {S : Set (Fin n)} (hS : IsLowerSet S) :
    ∃ k : ℕ, k ≤ n ∧ S = {i : Fin n | i.val < k} := by
  classical
  have hP : ∃ j : ℕ, ∀ i : Fin n, j ≤ i.val → i ∉ S :=
    ⟨n, fun i hi => absurd i.isLt (not_lt.2 hi)⟩
  refine ⟨Nat.find hP, Nat.find_min' hP fun i hi => absurd i.isLt (not_lt.2 hi), ?_⟩
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hi
    by_contra h
    exact Nat.find_spec hP i (not_lt.1 h) hi
  · intro hi
    have hmin := Nat.find_min hP hi
    obtain ⟨i', hii', hi'S⟩ : ∃ i' : Fin n, i.val ≤ i'.val ∧ i' ∈ S := by
      by_contra hcon
      exact hmin fun i' h1 h2 => hcon ⟨i', h1, h2⟩
    exact hS (Fin.le_iff_val_le_val.2 hii') hi'S

/-- `⊕_{i < k} H ⊗ ℂ e_i = H^{(k)}`. -/
theorem sumSub_coordSub_lt {n : ℕ} (k : ℕ) :
    sumSub (coordSub H n) {i : Fin n | i.val < k} = jordanSub H n k := by
  apply le_antisymm
  · refine (AddTopAux.sumSub_le_iff _ _ _).2 fun i hi z hz => ?_
    rw [JordanProof.mem_jordanSub]
    intro i' hi'
    refine (mem_coordSub z i).1 hz i' fun h => ?_
    rw [h] at hi'
    exact (not_lt.2 hi') hi
  · intro z hz
    rw [eq_sum_single z]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j.val < k
    · exact AddTopAux.le_sumSub (coordSub H n) (show j ∈ {i : Fin n | i.val < k} from hj)
        (single_mem_coordSub j (z j))
    · have hzj : z j = 0 := (JordanProof.mem_jordanSub z).1 hz j (not_lt.1 hj)
      have h0 : (PiLp.single 2 j (z j) : PiLp 2 (fun _ : Fin n => H)) = 0 := by
        rw [hzj]
        apply WithLp.ofLp_injective 2
        simp
      rw [h0]
      exact Submodule.zero_mem _

/-- The gap `H ⊗ ℂ e_j ≅ H` is infinite-dimensional. -/
theorem not_finiteDimensional_coordSub (hinf : ¬ FiniteDimensional ℂ H) {n : ℕ} (j : Fin n) :
    ¬ FiniteDimensional ℂ (coordSub H n j) := by
  intro hfd
  apply hinf
  let f : coordSub H n j →ₗ[ℂ] H := (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) j).comp
    ((WithLp.linearEquiv 2 ℂ (∀ _ : Fin n, H)).toLinearMap.comp (coordSub H n j).subtype)
  have hf : Function.Surjective f := fun v => ⟨⟨PiLp.single 2 j v, single_mem_coordSub j v⟩, by
    show (PiLp.single 2 j v : PiLp 2 (fun _ : Fin n => H)) j = v
    exact PiLp.single_eq_same (β := fun _ : Fin n => H) _ j v⟩
  exact Module.Finite.of_surjective f hf

theorem lat_smul {A : H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) : Lat (c • A) = Lat A :=
  Set.ext fun _ => ⟨DisjointProof.mem_Lat_of_mem_Lat_smul hc, fun hM =>
    ⟨hM.1, fun x hx => by
      rw [smul_apply]
      exact Submodule.smul_mem _ c (hM.2 x hx)⟩⟩

/-- Persistent powers of `A` give persistent powers of `cA` with constant `1/2`. -/
theorem persistent_smul {A : H →L[ℂ] H} {c : ℝ} {m : ℕ → ℕ} {ξ ζ : H}
    (hp : ∀ ℓ, 0 < ‖A ^ m ℓ‖ ∧ ‖A ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ) (ℓ : ℕ) :
    1 / 2 * ‖((c : ℂ) • A) ^ m ℓ‖ ≤ ‖⟪(((c : ℂ) • A) ^ m ℓ) ξ, ζ⟫_ℂ‖ := by
  rw [smul_pow, norm_smul, smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj,
    norm_inner_symm]
  have h1 : ‖A ^ m ℓ‖ / 2 ≤ ‖⟪ζ, (A ^ m ℓ) ξ⟫_ℂ‖ := (hp ℓ).2.trans (RCLike.re_le_norm _)
  have h2 : 0 ≤ ‖(c : ℂ) ^ m ℓ‖ := norm_nonneg _
  nlinarith

end Coord

/-! ### The Jordan block `𝒥_n(cA)` -/

section Jordan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
theorem norm_pad_le {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    ‖JordanProof.pad z j‖ ≤ ‖z‖ := by
  by_cases h : j < n
  · rw [JordanProof.pad_of_lt z h]
    exact PiLp.norm_apply_le z _
  · rw [JordanProof.pad_of_le z (not_lt.1 h), norm_zero]
    exact norm_nonneg _

omit [InnerProductSpace ℂ H] in
theorem norm_le_of_forall_coord {n : ℕ} (x : PiLp 2 (fun _ : Fin n => H)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖x i‖ ≤ M) : ‖x‖ ≤ n * M := by
  have hn : (n : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast Nat.le_mul_self n
  have h1 : ‖x‖ ^ 2 ≤ ((n : ℝ) * M) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = n * M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n * n) * M ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg M)
      _ = ((n : ℝ) * M) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Nat.cast_nonneg n) hM) h1

/-- `‖(𝒥_n(B)^m z)_i‖ ≤ (∑_{s < n} C(m, s) ‖B^{m−s}‖) ‖z‖` for `n ≤ m + 1`. -/
theorem norm_jordanOp_pow_apply_le (B : H →L[ℂ] H) {n m : ℕ} (hnm : n ≤ m + 1)
    (z : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    ‖(jordanOp B n ^ m) z i‖ ≤ (∑ s ∈ Finset.range n, (m.choose s : ℝ) * ‖B ^ (m - s)‖) * ‖z‖ := by
  rw [← JordanProof.pad_fin ((jordanOp B n ^ m) z) i, JordanProof.pad_jordanOp_pow]
  have hsub : ∑ s ∈ Finset.range (m + 1),
        ((m.choose s : ℕ) : ℂ) • (B ^ (m - s)) (JordanProof.pad z ((i : ℕ) + s)) =
      ∑ s ∈ Finset.range n,
        ((m.choose s : ℕ) : ℂ) • (B ^ (m - s)) (JordanProof.pad z ((i : ℕ) + s)) := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 hnm) fun s _ hs => ?_).symm
    rw [Finset.mem_range, not_lt] at hs
    rw [JordanProof.pad_of_le z (by omega), map_zero, smul_zero]
  rw [hsub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_smul, Complex.norm_natCast]
  calc (m.choose s : ℝ) * ‖(B ^ (m - s)) (JordanProof.pad z ((i : ℕ) + s))‖
      ≤ (m.choose s : ℝ) * (‖B ^ (m - s)‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (((B ^ (m - s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_pad_le z _) (norm_nonneg _))) (Nat.cast_nonneg _)
    _ = (m.choose s : ℝ) * ‖B ^ (m - s)‖ * ‖z‖ := by ring

theorem norm_jordanOp_pow_le (B : H →L[ℂ] H) {n m : ℕ} (hnm : n ≤ m + 1) :
    ‖jordanOp B n ^ m‖ ≤ n * ∑ s ∈ Finset.range n, (m.choose s : ℝ) * ‖B ^ (m - s)‖ := by
  have h0 : 0 ≤ ∑ s ∈ Finset.range n, (m.choose s : ℝ) * ‖B ^ (m - s)‖ :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) h0) fun z => ?_
  exact (norm_le_of_forall_coord _ (mul_nonneg h0 (norm_nonneg z))
    (norm_jordanOp_pow_apply_le B hnm z)).trans_eq (mul_assoc _ _ _).symm

/-- The growth bound for `𝒥_n(cA)`, `c > 0`. -/
theorem jordan_growth (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∃ C : ℝ, ∀ k : ℕ, n ≤ k → ‖jordanOp ((c : ℂ) • A) n ^ k‖ ≤
      C * (k : ℝ) ^ n * c ^ k * ∑ s ∈ Finset.range (n + 1), ‖A ^ (k - s)‖ := by
  obtain ⟨D, hD1, hDc⟩ : ∃ D : ℝ, 1 ≤ D ∧ c⁻¹ ≤ D :=
    ⟨max 1 c⁻¹, le_max_left _ _, le_max_right _ _⟩
  have hD0 : 0 < D := by linarith
  refine ⟨n * D ^ n, fun k hk => (norm_jordanOp_pow_le _ (by omega)).trans ?_⟩
  have hterm : ∀ s ∈ Finset.range n, (k.choose s : ℝ) * ‖((c : ℂ) • A) ^ (k - s)‖ ≤
      D ^ n * (k : ℝ) ^ n * c ^ k * ‖A ^ (k - s)‖ := by
    intro s hs
    have hsn : s < n := Finset.mem_range.1 hs
    have hsk : s ≤ k := by omega
    rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have h1 : (k.choose s : ℝ) ≤ (k : ℝ) ^ n := by
      have h2 : k.choose s ≤ k ^ n :=
        (Nat.choose_le_pow k s).trans (Nat.pow_le_pow_right (by omega) hsn.le)
      exact_mod_cast h2
    have h3 : c ^ (k - s) ≤ D ^ n * c ^ k := by
      have e : c ^ (k - s) = c ^ k * c⁻¹ ^ s := by
        rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hc.ne'), ← pow_add,
          Nat.sub_add_cancel hsk]
      rw [e, mul_comm (D ^ n)]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (inv_nonneg.2 hc.le) hDc s).trans
        (pow_le_pow_right₀ hD1 hsn.le)) (by positivity)
    calc (k.choose s : ℝ) * (c ^ (k - s) * ‖A ^ (k - s)‖)
        ≤ (k : ℝ) ^ n * (D ^ n * c ^ k * ‖A ^ (k - s)‖) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (by positivity)
            (by positivity)
      _ = D ^ n * (k : ℝ) ^ n * c ^ k * ‖A ^ (k - s)‖ := by ring
  have hsum : ∑ s ∈ Finset.range n, ‖A ^ (k - s)‖ ≤
      ∑ s ∈ Finset.range (n + 1), ‖A ^ (k - s)‖ := by
    rw [Finset.sum_range_succ]
    linarith [norm_nonneg (A ^ (k - n))]
  calc (n : ℝ) * ∑ s ∈ Finset.range n, (k.choose s : ℝ) * ‖((c : ℂ) • A) ^ (k - s)‖
      ≤ n * ∑ s ∈ Finset.range n, D ^ n * (k : ℝ) ^ n * c ^ k * ‖A ^ (k - s)‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
    _ = n * (D ^ n * (k : ℝ) ^ n * c ^ k) * ∑ s ∈ Finset.range n, ‖A ^ (k - s)‖ := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ n * (D ^ n * (k : ℝ) ^ n * c ^ k) * ∑ s ∈ Finset.range (n + 1), ‖A ^ (k - s)‖ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = n * D ^ n * (k : ℝ) ^ n * c ^ k * ∑ s ∈ Finset.range (n + 1), ‖A ^ (k - s)‖ := by ring

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- `𝒥_n(cA)` realizes the chain `Fin n` through the subspaces `H ⊗ ℂ e_j`. -/
theorem realizes_chain {A : H →L[ℂ] H} (hinf : ¬ FiniteDimensional ℂ H) (htr : IsTransitive A)
    {m : ℕ → ℕ} {ξ ζ : H} (hm : Tendsto m atTop atTop) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (hp : ∀ ℓ, 0 < ‖A ^ m ℓ‖ ∧ ‖A ^ m ℓ‖ / 2 ≤ RCLike.re ⟪ζ, (A ^ m ℓ) ξ⟫_ℂ)
    {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    Realizes (jordanOp ((c : ℂ) • A) n) (coordSub H n) := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have htr' : IsTransitive ((c : ℂ) • A) := by
    show Lat ((c : ℂ) • A) = {⊥, ⊤}
    rw [lat_smul hc0]
    exact htr
  have hJ := prop_jordan H ((c : ℂ) • A) hinf htr'
    ⟨m, ξ, ζ, 1 / 2, hm, hξ, hζ, by norm_num, persistent_smul hp⟩ n hn
  obtain ⟨v, hv⟩ := JordanProof.exists_ne_zero_of_not_finiteDimensional hinf
  refine ⟨fun j => ?_, fun j => isClosed_coordSub j, fun i j hij => isOrtho_coordSub hij,
    iSup_coordSub, ?_⟩
  · rw [Submodule.ne_bot_iff]
    refine ⟨PiLp.single 2 j v, single_mem_coordSub j v, fun h => hv ?_⟩
    have h1 := congrArg (fun z : PiLp 2 (fun _ : Fin n => H) => z j) h
    simpa using h1
  · rw [hJ]
    ext M
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨{i : Fin n | i.val < (k : ℕ)}, isLowerSet_lt _, (sumSub_coordSub_lt _).symm⟩
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨k, hk, rfl⟩ := eq_lt_of_isLowerSet hS
      exact ⟨⟨k, by omega⟩, (sumSub_coordSub_lt k).symm⟩

theorem kprops_chain (A : H →L[ℂ] H) (hA : IsKBase A) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    KProps A (jordanOp ((c : ℂ) • A) n) (coordSub H n) c := by
  obtain ⟨hinf, htr, hA1, hAqn, m, ξ, ζ, hm, hξ, hζ, hp, -⟩ := hA
  obtain ⟨C, hC⟩ := jordan_growth A hc n
  refine ⟨spectralRadius_eq_zero_of_growth A hA1 hAqn _ n C c hC,
    realizes_chain hinf htr hm hξ hζ hp hc hn, C, ?_⟩
  rw [Nat.card_fin]
  exact hC

end Jordan

end KClass

/-- The step (K1) of Lemma 5.5 and Theorem 5.7. -/
theorem K_one : stmt_K_one := by
  intro H _ _ A
  show 0 ≤ (0 : ℝ) ∧ KProps A (0 : ℂ →L[ℂ] ℂ) (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) 0 ∧
    (∀ _p : Unit, False → ¬ FiniteDimensional ℂ (⊤ : Submodule ℂ ℂ)) ∧
    (∀ _p : Unit, ¬ False → Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1)
  refine ⟨le_rfl, ⟨spectrum.spectralRadius_zero, KClass.realizes_one, 0, fun k hk => ?_⟩,
    fun _ h => h.elim, fun _ _ => (finrank_top ℂ ℂ).trans (Module.finrank_self ℂ)⟩
  have hk1 : k ≠ 0 := by
    have h1 : Nat.card Unit = 1 := Nat.card_unique
    omega
  have h0 : (0 : ℂ →L[ℂ] ℂ) ^ k = 0 := zero_pow hk1
  rw [h0, norm_zero]
  simp only [zero_mul, le_refl]

/-- The step (K2) of Lemma 5.5 and Theorem 5.7. -/
theorem K_chain : stmt_K_chain := by
  intro H _ _ _ _ A c n hA hc hn
  show 0 ≤ c ∧ KProps A (jordanOp ((c : ℂ) • A) n) (coordSub H n) c ∧
    (∀ p : Fin n, True → ¬ FiniteDimensional ℂ (coordSub H n p)) ∧
    (∀ p : Fin n, ¬ True → Module.finrank ℂ (coordSub H n p) = 1)
  exact ⟨hc.le, KClass.kprops_chain A hA hc hn,
    fun j _ => KClass.not_finiteDimensional_coordSub hA.1 j, fun _ h => (h trivial).elim⟩

end ISP
