import ISP.DistOpAux

/-!
# Theorem 8.4: `DistData.op`, block upper triangularity, and quasinilpotence

For the operator `T = d.op` of the construction of Theorem 8.4:
* the coordinate formula `(d.op x)_p = D_p x_p + ∑_{p ⋖ q} c_{pq} x_q`, the diagonal blocks `D_p`,
  invariance of `H_S` for every down-set `S`, and the compression identity for `piProjOn`;
* for any block upper triangular operator `X` on `PiLp 2 E` (with respect to an injective rank
  `rk`), injectivity (including on a subset of blocks, feature (F3)), surjectivity, invertibility,
  the spectral inclusion `σ(X) ⊆ ⋃_q σ(X_{qq})`, and quasinilpotence when every diagonal block is
  quasinilpotent;
* quasinilpotence of `d.op` (`ISP.dist_qn`).
-/

namespace ISP

open scoped InnerProductSpace NNReal ENNReal

namespace DistG2

/-! ### `DistData.op` and `DistData.Good` -/

section DistOp

variable {P : Type} [PartialOrder P] [Fintype P]

theorem good_rk_inj (d : DistData P) (hd : d.Good) : Function.Injective d.rk := hd.1

theorem good_rk_lt (d : DistData P) (hd : d.Good) : ∀ p q, p < q → d.rk p < d.rk q := hd.2.1

theorem good_chain (d : DistData P) (hd : d.Good) :
    ∀ p q, d.κ p = false → d.κ q = false → p ≤ q ∨ q ≤ p := hd.2.2.1

theorem good_inf (d : DistData P) (hd : d.Good) :
    ∀ p, d.κ p = true →
      IsTransitive (d.B p) ∧ ‖d.B p‖ ≤ 1 ∧ spectralRadius ℂ (d.B p) = 0 ∧
      ¬ Function.Surjective (ContinuousLinearMap.adjoint (d.B p)) ∧
      TVProps (d.B p) (d.u p) (d.m p) (d.ψ p) ∧ 0 < d.β p ∧ d.β p ≤ 1 := hd.2.2.2.1

theorem good_v_ne_zero (d : DistData P) (hd : d.Good) :
    ∀ p q, p ⋖ q → d.κ p = true → d.κ q = true → d.v p q ≠ 0 := hd.2.2.2.2.1

theorem good_v_not_range (d : DistData P) (hd : d.Good) :
    ∀ p q, p ⋖ q → d.κ p = false → d.κ q = true →
      d.v p q ∉ Set.range (ContinuousLinearMap.adjoint ((d.β q : ℂ) • d.B q)) := hd.2.2.2.2.2.1

theorem good_decay (d : DistData P) (hd : d.Good) :
    ∀ i j, d.κ i = true → d.κ j = true → d.rk i < d.rk j → ∀ a, 1 ≤ a →
      ‖((d.β j : ℂ) • d.B j) ^ a‖ ≤ d.ζ i (Fintype.card P * a) := hd.2.2.2.2.2.2.1

theorem good_zeta (d : DistData P) (hd : d.Good) :
    ∀ i, d.κ i = true → Antitone (d.ζ i) ∧ (∀ s, 0 < d.ζ i s) ∧
      ∀ s, d.ζ i s * 2 ^ s ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
        ∀ r, r ≤ s + Fintype.card P → ∀ M : ℝ,
          (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
          d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * (1 + M) * 2 ^ s ≤ 1 :=
  hd.2.2.2.2.2.2.2

open Classical in
theorem op_apply (d : DistData P) (x : DistSp d.κ) (p : P) :
    d.op x p = diagOp (d.κ p) ((d.β p : ℂ) • d.B p) (x p) +
      ∑ q, if p ⋖ q then coupOp (d.κ p) (d.κ q) (d.u p) (d.v p q) (x q) else 0 := by
  unfold DistData.op
  rw [add_apply, PiLp.add_apply, sum_apply, sum_apply, piLp_sum_apply, piLp_sum_apply]
  congr 1
  · rw [Finset.sum_eq_single p]
    · exact piIncl_apply_self (blk d.κ) p _
    · intro r _ hrp
      exact piIncl_apply_ne (blk d.κ) (Ne.symm hrp) _
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · rw [Finset.sum_eq_single p]
    · rw [sum_apply, piLp_sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs
      · exact piIncl_apply_self (blk d.κ) p _
      · simp
    · intro r _ hrp
      rw [sum_apply, piLp_sum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs
      · exact piIncl_apply_ne (blk d.κ) (Ne.symm hrp) _
      · simp
    · intro hp
      exact absurd (Finset.mem_univ p) hp

theorem diagBlock_op (d : DistData P) (p : P) :
    diagBlock (blk d.κ) d.op p = diagOp (d.κ p) ((d.β p : ℂ) • d.B p) := by
  classical
  refine ContinuousLinearMap.ext fun v => ?_
  rw [diagBlock_apply, op_apply, piIncl_apply_self]
  suffices ∑ q, (if p ⋖ q then coupOp (d.κ p) (d.κ q) (d.u p) (d.v p q) (piIncl (blk d.κ) p v q)
      else 0) = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · rw [piIncl_apply_ne (blk d.κ) h.ne.symm, map_zero]
  · rfl

theorem op_mem_sumSub_of_isLowerSet (d : DistData P) {S : Set P} (hS : IsLowerSet S)
    {x : DistSp d.κ} (hx : x ∈ sumSub (blockSub d.κ) S) :
    d.op x ∈ sumSub (blockSub d.κ) S := by
  classical
  rw [mem_sumSub_blockSub_iff] at hx ⊢
  intro p hp
  rw [op_apply, hx p hp, map_zero, zero_add]
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · have hq : q ∉ S := fun hqS => hp (hS h.le hqS)
    rw [hx q hq, map_zero]
  · rfl

theorem sumSub_mem_Lat_op (d : DistData P) {S : Set P} (hS : IsLowerSet S) :
    sumSub (blockSub d.κ) S ∈ Lat d.op :=
  ⟨isClosed_sumSub_blockSub d.κ S, fun _ hx => op_mem_sumSub_of_isLowerSet d hS hx⟩

theorem piProjOn_compl_op (d : DistData P) {S : Set P} (hS : IsLowerSet S) (x : DistSp d.κ) :
    piProjOn (blk d.κ) Sᶜ (d.op x) = piProjOn (blk d.κ) Sᶜ (d.op (piProjOn (blk d.κ) Sᶜ x)) := by
  have h1 : d.op (piProjOn (blk d.κ) S x) ∈ sumSub (blockSub d.κ) S :=
    op_mem_sumSub_of_isLowerSet d hS (piProjOn_mem_sumSub d.κ S x)
  have h0 : piProjOn (blk d.κ) Sᶜ (d.op (piProjOn (blk d.κ) S x)) = 0 := by
    rw [mem_sumSub_blockSub_iff] at h1
    refine PiLp.ext fun q => ?_
    by_cases hq : q ∈ S
    · exact piProjOn_apply_notMem (blk d.κ) (not_not.2 hq) _
    · rw [piProjOn_apply_mem (blk d.κ) hq, h1 q hq, PiLp.zero_apply]
  conv_lhs => rw [← piProjOn_add_compl (blk d.κ) S x]
  rw [map_add, map_add, h0, zero_add]

theorem piProjOn_inter_compl_op (d : DistData P) {S L : Set P} (hL : IsLowerSet L)
    {x : DistSp d.κ} (hx : x ∈ sumSub (blockSub d.κ) L) :
    piProjOn (blk d.κ) {q | q ∉ S ∧ q ∈ L} (d.op x) = piProjOn (blk d.κ) Sᶜ (d.op x) := by
  have hop := (mem_sumSub_blockSub_iff.1 (op_mem_sumSub_of_isLowerSet d hL hx))
  refine PiLp.ext fun q => ?_
  by_cases hqS : q ∈ S
  · rw [piProjOn_apply_notMem (blk d.κ) (show q ∉ {q | q ∉ S ∧ q ∈ L} from fun h => h.1 hqS),
      piProjOn_apply_notMem (blk d.κ) (not_not.2 hqS)]
  · by_cases hqL : q ∈ L
    · rw [piProjOn_apply_mem (blk d.κ) (show q ∈ {q | q ∉ S ∧ q ∈ L} from ⟨hqS, hqL⟩),
        piProjOn_apply_mem (blk d.κ) hqS]
    · rw [piProjOn_apply_notMem (blk d.κ) (show q ∉ {q | q ∉ S ∧ q ∈ L} from fun h => hqL h.2),
        piProjOn_apply_mem (blk d.κ) hqS, hop q hqL]

theorem isLowerSet_rk_lt (d : DistData P) (hd : d.Good) (k : ℕ) :
    IsLowerSet {q : P | d.rk q < k} := by
  intro a b hab ha
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ha
  · exact (good_rk_lt d hd b a hlt).trans ha

theorem isLowerSet_rk_le (d : DistData P) (hd : d.Good) (k : ℕ) :
    IsLowerSet {q : P | d.rk q ≤ k} := by
  intro a b hab ha
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ha
  · exact (good_rk_lt d hd b a hlt).le.trans ha

theorem sumSub_rk_lt_mem_Lat_op (d : DistData P) (hd : d.Good) (k : ℕ) :
    sumSub (blockSub d.κ) {q : P | d.rk q < k} ∈ Lat d.op :=
  sumSub_mem_Lat_op d (isLowerSet_rk_lt d hd k)

theorem sumSub_rk_le_mem_Lat_op (d : DistData P) (hd : d.Good) (k : ℕ) :
    sumSub (blockSub d.κ) {q : P | d.rk q ≤ k} ∈ Lat d.op :=
  sumSub_mem_Lat_op d (isLowerSet_rk_le d hd k)

end DistOp

/-! ### Spectrum and quasinilpotence helpers -/

theorem eq_zero_of_mem_spectrum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {B : H →L[ℂ] H} (hB : spectralRadius ℂ B = 0) {z : ℂ} (hz : z ∈ spectrum ℂ B) : z = 0 := by
  by_contra hz0
  have hlt : spectralRadius ℂ B < (‖z‖₊ : ℝ≥0∞) := by
    rw [hB]
    exact ENNReal.coe_pos.2 (nnnorm_pos.2 hz0)
  exact spectrum.mem_iff.1 hz
    (spectrum.mem_resolventSet_iff.1 (spectrum.mem_resolventSet_of_spectralRadius_lt hlt))

theorem spectralRadius_eq_zero_of_spectrum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {B : H →L[ℂ] H} (h : ∀ z ∈ spectrum ℂ B, z = 0) : spectralRadius ℂ B = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun z hz => ?_) (zero_le ..)
  rw [h z hz, nnnorm_zero, ENNReal.coe_zero]

theorem spectralRadius_smul_eq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {B : H →L[ℂ] H} (hB : spectralRadius ℂ B = 0) (c : ℂ) : spectralRadius ℂ (c • B) = 0 := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact spectrum.spectralRadius_zero
  · refine spectralRadius_eq_zero_of_spectrum fun z hz => ?_
    by_contra hz0
    have hcz : c⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero hc) hz0
    have huB : IsUnit (algebraMap ℂ (H →L[ℂ] H) (c⁻¹ * z) - B) := by
      have hlt : spectralRadius ℂ B < (‖c⁻¹ * z‖₊ : ℝ≥0∞) := by
        rw [hB]
        exact ENNReal.coe_pos.2 (nnnorm_pos.2 hcz)
      exact spectrum.mem_resolventSet_iff.1 (spectrum.mem_resolventSet_of_spectralRadius_lt hlt)
    have huc : IsUnit (algebraMap ℂ (H →L[ℂ] H) c) :=
      (Ne.isUnit hc).map (algebraMap ℂ (H →L[ℂ] H))
    have heq : algebraMap ℂ (H →L[ℂ] H) z - c • B =
        algebraMap ℂ (H →L[ℂ] H) c * (algebraMap ℂ (H →L[ℂ] H) (c⁻¹ * z) - B) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ hc, Algebra.smul_def]
    exact spectrum.mem_iff.1 hz (heq ▸ huc.mul huB)

/-! ### Block upper triangular operators, spectrum, and quasinilpotence -/

section Triangular

variable {P : Type} (E : P → Type)
  [∀ q, NormedAddCommGroup (E q)] [∀ q, InnerProductSpace ℂ (E q)]

/-- `X` is block upper triangular on `PiLp 2 E` with respect to `rk : P → ℕ`: the `q`-coordinate of
`X v` depends only on the coordinates `j` with `rk q ≤ rk j`. -/
def IsBlockUT (rk : P → ℕ) (X : PiLp 2 E →L[ℂ] PiLp 2 E) : Prop :=
  ∀ (v : PiLp 2 E) (q : P), (∀ j, rk q ≤ rk j → v j = 0) → X v q = 0

variable {E}

theorem IsBlockUT.apply_piIncl_of_lt {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hUT : IsBlockUT E rk X) {p q : P} (hpq : rk p < rk q) (w : E p) :
    X (piIncl E p w) q = 0 := by
  refine hUT (piIncl E p w) q fun j hj => ?_
  have hjp : j ≠ p := fun h => by subst h; omega
  exact piIncl_apply_ne E hjp w

theorem IsBlockUT.apply_eq_diagBlock {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hUT : IsBlockUT E rk X) (hrk : Function.Injective rk) {x : PiLp 2 E} {q : P}
    (hx : ∀ j, rk q < rk j → x j = 0) : X x q = diagBlock E X q (x q) := by
  set v : PiLp 2 E := x - piIncl E q (x q)
  have hv : X v q = 0 := by
    refine hUT v q fun j hj => ?_
    rw [PiLp.sub_apply]
    by_cases hjq : j = q
    · subst hjq
      rw [piIncl_apply_self, sub_self]
    · have hlt : rk q < rk j := lt_of_le_of_ne hj (fun h => hjq (hrk h.symm))
      rw [hx j hlt, piIncl_apply_ne E hjq, sub_self]
  have hx' : x = v + piIncl E q (x q) := (sub_add_cancel x _).symm
  conv_lhs => rw [hx']
  rw [map_add, PiLp.add_apply, hv, zero_add, diagBlock_apply]

variable [Fintype P]

theorem IsBlockUT.algebraMap_sub {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hUT : IsBlockUT E rk X) (z : ℂ) :
    IsBlockUT E rk (algebraMap ℂ (PiLp 2 E →L[ℂ] PiLp 2 E) z - X) := by
  intro v q hv
  rw [sub_apply, PiLp.sub_apply, ContinuousLinearMap.algebraMap_apply, PiLp.smul_apply,
    hv q le_rfl, smul_zero, hUT v q hv, sub_zero]

/-- Generalized (F3): if `X` is block upper triangular, `X x` vanishes on a set `A` of blocks with
injective diagonal blocks, and `x` has no nonzero component outside `A` of rank larger than any
element of `A`, then `x` vanishes on `A`. -/
theorem IsBlockUT.eq_zero_of_support {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hUT : IsBlockUT E rk X) (hrk : Function.Injective rk) (A : Set P) {x : PiLp 2 E}
    (hinj : ∀ q ∈ A, Function.Injective (diagBlock E X q))
    (hX : ∀ q ∈ A, X x q = 0)
    (hout : ∀ q ∈ A, ∀ j, rk q < rk j → j ∉ A → x j = 0) :
    ∀ q ∈ A, x q = 0 := by
  set M : ℕ := (∑ q : P, rk q) + 1
  have hM : ∀ q : P, rk q < M := fun q => by
    have hle : rk q ≤ ∑ r : P, rk r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  have hind : ∀ k : ℕ, ∀ q ∈ A, M - k ≤ rk q → x q = 0 := by
    intro k
    induction k with
    | zero =>
      intro q _ hq
      have := hM q
      omega
    | succ k ih =>
      intro q hq hqk
      by_cases hk : M - k ≤ rk q
      · exact ih q hq hk
      · have habove : ∀ j, rk q < rk j → x j = 0 := by
          intro j hlt
          by_cases hj : j ∈ A
          · exact ih j hj (by omega)
          · exact hout q hq j hlt hj
        have hdiag : diagBlock E X q (x q) = diagBlock E X q 0 := by
          rw [← hUT.apply_eq_diagBlock hrk habove, hX q hq, map_zero]
        exact hinj q hq hdiag
  intro q hq
  exact hind M q hq (by omega)

/-- Feature (F3): a block upper triangular operator with injective diagonal blocks is injective. -/
theorem IsBlockUT.injective {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hUT : IsBlockUT E rk X) (hrk : Function.Injective rk)
    (hinj : ∀ q, Function.Injective (diagBlock E X q)) : Function.Injective X := by
  intro x₁ x₂ h
  have h0 : X (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
  have hcoord := hUT.eq_zero_of_support hrk Set.univ (fun q _ => hinj q)
    (fun q _ => by rw [h0, PiLp.zero_apply]) (fun _ _ _ _ hj => absurd (Set.mem_univ _) hj)
  exact sub_eq_zero.1 (PiLp.ext fun q => hcoord q (Set.mem_univ q))

/-- A block upper triangular operator with surjective diagonal blocks is surjective. -/
theorem IsBlockUT.surjective {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hUT : IsBlockUT E rk X) (hrk : Function.Injective rk)
    (hsurj : ∀ q, Function.Surjective (diagBlock E X q)) : Function.Surjective X := by
  intro y
  set M : ℕ := (∑ q : P, rk q) + 1
  have hM : ∀ q : P, rk q < M := fun q => by
    have hle : rk q ≤ ∑ r : P, rk r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  have hind : ∀ k : ℕ, ∃ x : PiLp 2 E, ∀ q, M - k ≤ rk q → X x q = y q := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun q hq => ?_⟩
      have := hM q
      omega
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      by_cases hk : M ≤ k
      · exact ⟨x, fun q hq => hx q (by omega)⟩
      · by_cases hex : ∃ p : P, rk p = M - (k + 1)
        · obtain ⟨p, hp⟩ := hex
          obtain ⟨w, hw⟩ := hsurj p (y p - X x p)
          refine ⟨x + piIncl E p w, fun q hq => ?_⟩
          by_cases hqp : rk q = M - (k + 1)
          · have heq : q = p := hrk (hqp.trans hp.symm)
            subst heq
            rw [map_add, PiLp.add_apply, ← diagBlock_apply, hw, add_sub_cancel]
          · have hlt : rk p < rk q := by omega
            rw [map_add, PiLp.add_apply, hUT.apply_piIncl_of_lt hlt, add_zero]
            exact hx q (by omega)
        · refine ⟨x, fun q hq => hx q ?_⟩
          have hne : rk q ≠ M - (k + 1) := fun h => hex ⟨q, h⟩
          omega
  obtain ⟨x, hx⟩ := hind M
  exact ⟨x, PiLp.ext fun q => hx q (by omega)⟩

theorem IsBlockUT.isUnit [∀ q, CompleteSpace (E q)] {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hUT : IsBlockUT E rk X) (hrk : Function.Injective rk)
    (hu : ∀ q, IsUnit (diagBlock E X q)) : IsUnit X := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, ?_⟩
  · exact hUT.injective hrk fun q => (ContinuousLinearMap.isUnit_iff_bijective.1 (hu q)).1
  · exact hUT.surjective hrk fun q => (ContinuousLinearMap.isUnit_iff_bijective.1 (hu q)).2

theorem IsBlockUT.spectrum_subset_iUnion [∀ q, CompleteSpace (E q)] {rk : P → ℕ}
    {X : PiLp 2 E →L[ℂ] PiLp 2 E} (hUT : IsBlockUT E rk X) (hrk : Function.Injective rk) :
    spectrum ℂ X ⊆ ⋃ q, spectrum ℂ (diagBlock E X q) := by
  intro z hz
  rw [Set.mem_iUnion]
  by_contra hall
  have hu : ∀ q, IsUnit (diagBlock E (algebraMap ℂ (PiLp 2 E →L[ℂ] PiLp 2 E) z - X) q) := by
    intro q
    rw [diagBlock_sub, diagBlock_algebraMap]
    have hnot : z ∉ spectrum ℂ (diagBlock E X q) := fun h => hall ⟨q, h⟩
    rw [spectrum.mem_iff, not_not] at hnot
    exact hnot
  exact spectrum.mem_iff.1 hz ((hUT.algebraMap_sub z).isUnit hrk hu)

theorem IsBlockUT.spectralRadius_eq_zero [∀ q, CompleteSpace (E q)] {rk : P → ℕ}
    {X : PiLp 2 E →L[ℂ] PiLp 2 E} (hUT : IsBlockUT E rk X) (hrk : Function.Injective rk)
    (hqn : ∀ q, spectralRadius ℂ (diagBlock E X q) = 0) : spectralRadius ℂ X = 0 := by
  refine spectralRadius_eq_zero_of_spectrum fun z hz => ?_
  obtain ⟨q, hzq⟩ := Set.mem_iUnion.1 (hUT.spectrum_subset_iUnion hrk hz)
  exact eq_zero_of_mem_spectrum (hqn q) hzq

end Triangular

/-! ### Quasinilpotence of `DistData.op` -/

theorem op_isBlockUT {P : Type} [PartialOrder P] [Fintype P] (d : DistData P)
    (hrk : ∀ p q, p < q → d.rk p < d.rk q) : IsBlockUT (blk d.κ) d.rk d.op := by
  classical
  intro v p hv
  rw [op_apply, hv p le_rfl, map_zero, zero_add]
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · rw [hv q (hrk p q h.lt).le, map_zero]
  · rfl

theorem spectralRadius_diagOp_eq_zero_aux : ∀ (b : Bool) (A : ell2 →L[ℂ] ell2),
    (b = true → spectralRadius ℂ A = 0) → spectralRadius ℂ (diagOp b A) = 0
  | false, _, _ => spectrum.spectralRadius_zero
  | true, _, hA => hA rfl

theorem spectralRadius_diagOp_eq_zero {P : Type} [PartialOrder P] [Fintype P]
    (d : DistData P) (hd : d.Good) (p : P) :
    spectralRadius ℂ (diagOp (d.κ p) ((d.β p : ℂ) • d.B p)) = 0 :=
  spectralRadius_diagOp_eq_zero_aux (d.κ p) ((d.β p : ℂ) • d.B p) fun h =>
    spectralRadius_smul_eq_zero (good_inf d hd p h).2.2.1 _

end DistG2

open DistG2 in
/-- **Theorem 8.4** (construction): the block upper triangular operator `d.op` is quasinilpotent. -/
theorem dist_qn : stmt_dist_qn := by
  intro P _ _ d hd
  refine (op_isBlockUT d (good_rk_lt d hd)).spectralRadius_eq_zero (good_rk_inj d hd) fun p => ?_
  rw [diagBlock_op]
  exact spectralRadius_diagOp_eq_zero d hd p

end ISP
