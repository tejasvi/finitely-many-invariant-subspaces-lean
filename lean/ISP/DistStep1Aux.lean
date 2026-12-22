import ISP.DistOp
import ISP.DistTriPow

/-!
# Theorem 8.4, Step 1: auxiliary casts, real bounds, and the final-segment operator

Preparation for Step 1 of the proof of sufficiency of Theorem 8.4:
* canonical linear isometries `blockToEll2` (`BlockSp true ≃ₗᵢ ell2`) and `coupFunc`, avoiding
  casts when reading off the row of an infinite block `i`;
* summability and limit lemmas for `s^N · 2^{−s}`, ratio-constant bounds for scaled operators
  `β B`, and weak closedness of closed submodules;
* the compression `C` of `d.op` to `U' = {q ∉ S : rk q ≤ rk p}`, the final segment
  `F = {q ∈ U' : rk i < rk q}`, the final-segment operator `C_F`, and its power bounds obtained
  from `ISP.triangular_pow` and the decay condition (2).
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology DistG2

namespace DistG6

/-! ### `BlockSp` identifications and coupling functionals -/

/-- Canonical linear isometry equivalence `BlockSp b ≃ₗᵢ[ℂ] ell2` when `b = true`. -/
noncomputable def blockToEll2 {b : Bool} (hb : b = true) : BlockSp b ≃ₗᵢ[ℂ] ell2 := by
  subst hb
  exact LinearIsometryEquiv.refl ℂ ell2

/-- The scalar functional appearing in a coupling `coupOp true b u v : BlockSp b →L[ℂ] ell2`. -/
noncomputable def coupFunc : (b : Bool) → ell2 → (BlockSp b →L[ℂ] ℂ)
  | true, v => innerSL ℂ v
  | false, _ => ContinuousLinearMap.id ℂ ℂ

theorem blockToEll2_diagOp {b : Bool} (hb : b = true) (A : ell2 →L[ℂ] ell2) (v : BlockSp b) :
    blockToEll2 hb (diagOp b A v) = A (blockToEll2 hb v) := by
  subst hb
  rfl

theorem blockToEll2_coupOp {a : Bool} (ha : a = true) (b : Bool) (u v : ell2) (w : BlockSp b) :
    blockToEll2 ha (coupOp a b u v w) = coupFunc b v w • u := by
  subst ha
  cases b <;> rfl

theorem diagOp_eq_zero_of_false :
    ∀ {b : Bool} (_ : b = false) (A : ell2 →L[ℂ] ell2), diagOp b A = 0
  | false, _, _ => rfl
  | true, h, _ => Bool.noConfusion h

theorem norm_diagOp_pow_of_true :
    ∀ {b : Bool} (_ : b = true) (A : ell2 →L[ℂ] ell2) (e : ℕ), ‖diagOp b A ^ e‖ = ‖A ^ e‖
  | true, _, _, _ => rfl
  | false, h, _, _ => Bool.noConfusion h

/-! ### Real analysis, `ratioConst`, and weak closedness -/

theorem summable_pow_mul_inv_two_pow (N : ℕ) :
    Summable fun s : ℕ => (s : ℝ) ^ N * (2 ^ s : ℝ)⁻¹ := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N (r := (2 : ℝ)⁻¹) (by norm_num)
  refine h.congr fun s => ?_
  rw [inv_pow]

theorem tendsto_pow_mul_inv_two_pow (N : ℕ) :
    Tendsto (fun s : ℕ => (s : ℝ) ^ N * (2 ^ s : ℝ)⁻¹) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt N (r := (2 : ℝ)) (by norm_num)
  refine h.congr fun s => ?_
  rw [div_eq_mul_inv]

theorem tendsto_succ_pow_mul_inv_two_pow (N : ℕ) :
    Tendsto (fun s : ℕ => ((s : ℝ) + 1) ^ N * (2 ^ s : ℝ)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℕ => 2 * (((s + 1 : ℕ) : ℝ) ^ N * (2 ^ (s + 1) : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hcomp := (tendsto_pow_mul_inv_two_pow N).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, mul_zero] using hcomp.const_mul (2 : ℝ)
  refine h1.congr fun s => ?_
  push_cast
  rw [pow_succ, mul_inv, ← mul_assoc]
  ring

theorem succ_pow_mul_inv_two_pow_le_tsum (N m : ℕ) :
    ((m : ℝ) + 1) ^ N * (2 ^ m : ℝ)⁻¹ ≤ 2 * ∑' s : ℕ, (s : ℝ) ^ N * (2 ^ s : ℝ)⁻¹ := by
  have hsum := summable_pow_mul_inv_two_pow N
  have hle : (((m + 1 : ℕ) : ℝ) ^ N * (2 ^ (m + 1) : ℝ)⁻¹) ≤
      ∑' s : ℕ, (s : ℝ) ^ N * (2 ^ s : ℝ)⁻¹ :=
    hsum.le_tsum (m + 1) fun j _ => by positivity
  have heq : ((m : ℝ) + 1) ^ N * (2 ^ m : ℝ)⁻¹ =
      2 * (((m + 1 : ℕ) : ℝ) ^ N * (2 ^ (m + 1) : ℝ)⁻¹) := by
    push_cast
    rw [pow_succ, mul_inv, ← mul_assoc]
    ring
  rw [heq]
  linarith

theorem tendsto_const_div_two_pow (c : ℝ) :
    Tendsto (fun n : ℕ => c / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) (by norm_num)
  have h' : Tendsto (fun n : ℕ => c * (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_zero] using h.const_mul c
  refine h'.congr fun n => ?_
  ring

theorem tendsto_sub_one_atTop {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => m n - 1) atTop atTop := by
  rw [tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm (b + 1))
  exact eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; omega⟩

theorem norm_smul_pow_eq (B : ell2 →L[ℂ] ell2) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ‖((β : ℂ) • B) ^ k‖ = β ^ k * ‖B ^ k‖ := by
  rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le]

theorem norm_smul_pow_pos {B : ell2 →L[ℂ] ell2} {β : ℝ} (hβ : 0 < β) {k : ℕ}
    (hB : 0 < ‖B ^ k‖) : 0 < ‖((β : ℂ) • B) ^ k‖ := by
  rw [norm_smul_pow_eq B hβ k]
  exact mul_pos (pow_pos hβ k) hB

theorem ratioConst_smul_bddAbove {B : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {β : ℝ} (hβ : 0 < β) {s : ℕ}
    (hbdd : BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖}) :
    BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖((β : ℂ) • B) ^ (m n - s)‖ / ‖((β : ℂ) • B) ^ m n‖} := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨(β ^ s)⁻¹ * M, ?_⟩
  rintro r ⟨n, hsn, rfl⟩
  have h1 : ‖B ^ (m n - s)‖ / ‖B ^ m n‖ ≤ M := hM ⟨n, hsn, rfl⟩
  have hpow : β ^ m n = β ^ (m n - s) * β ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsn]
  have hne : β ^ (m n - s) ≠ 0 := (pow_pos hβ _).ne'
  rw [norm_smul_pow_eq B hβ, norm_smul_pow_eq B hβ, hpow, mul_assoc,
    mul_div_mul_left _ _ hne, mul_comm (β ^ s), ← div_div, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (pow_nonneg hβ.le s))

theorem norm_pow_sub_div_le_ratioConst {B : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {β : ℝ} (hβ : 0 < β)
    {s : ℕ} (hbdd : BddAbove {r : ℝ | ∃ n, s ≤ m n ∧ r = ‖B ^ (m n - s)‖ / ‖B ^ m n‖})
    {n : ℕ} (hsn : s ≤ m n) :
    ‖((β : ℂ) • B) ^ (m n - s)‖ / ‖((β : ℂ) • B) ^ m n‖ ≤
      ratioConst ((β : ℂ) • B) m s :=
  le_csSup (ratioConst_smul_bddAbove hβ hbdd) ⟨n, hsn, rfl⟩

/-- A closed subspace of a complete inner product space is weakly closed along ultrafilters. -/
theorem mem_of_weak_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) {x : ℕ → H}
    (hx : ∀ n, x n ∈ M) {𝒰 : Ultrafilter ℕ} {y : H}
    (hy : ∀ w : H, Tendsto (fun n => ⟪w, x n⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, y⟫_ℂ)) : y ∈ M := by
  have hyoo : y ∈ Mᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have h0 : (fun n => ⟪v, x n⟫_ℂ) = fun _ => (0 : ℂ) := funext fun n => by
      rw [← inner_conj_symm, hv (x n) (hx n), map_zero]
    have ht := hy v
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rwa [Submodule.orthogonal_orthogonal_eq_closure, hM.submodule_topologicalClosure_eq] at hyoo

/-! ### The compression `C`, final segment `F`, and final-segment operator `C_F` -/

section Setup

variable {P : Type} [PartialOrder P] [Fintype P]

/-- The active set `U' = U ∪ {p} = {q ∉ S : rk q ≤ rk p}`. -/
def activeSet (d : DistData P) (p : P) (S : Set P) : Set P :=
  {q | q ∉ S ∧ d.rk q ≤ d.rk p}

/-- The compression `C = P_{U'} T P_{U'}` of `d.op` to `H_{U'}`. -/
noncomputable def compOp (d : DistData P) (p : P) (S : Set P) : DistSp d.κ →L[ℂ] DistSp d.κ :=
  piProjOn (blk d.κ) (activeSet d p S) ∘L d.op ∘L piProjOn (blk d.κ) (activeSet d p S)

/-- The final segment `F = {q ∈ U' : rk i < rk q}` above `i`. -/
noncomputable def finSeg (d : DistData P) (p : P) (S : Set P) (i : P) : Finset P := by
  classical exact Finset.univ.filter fun q => q ∉ S ∧ d.rk i < d.rk q ∧ d.rk q ≤ d.rk p

/-- The final-segment operator `C_F = P_F C P_F`. -/
noncomputable def finOp (d : DistData P) (p : P) (S : Set P) (i : P) :
    DistSp d.κ →L[ℂ] DistSp d.κ :=
  piProjOn (blk d.κ) (finSeg d p S i : Set P) ∘L compOp d p S ∘L
    piProjOn (blk d.κ) (finSeg d p S i : Set P)

/-- The scalar functional `Λ` giving the coupling contribution into row `i` from `F`. -/
noncomputable def rowFunc (d : DistData P) (p : P) (S : Set P) (i : P) : DistSp d.κ →L[ℂ] ℂ := by
  classical exact
    ∑ q ∈ finSeg d p S i,
      if i ⋖ q then coupFunc (d.κ q) (d.v i q) ∘L piProj (blk d.κ) q else 0

/-- The coefficients `γ_s(z) = Λ(C_F^{s − 1} P_F z)` for `s ≥ 1` (`γ_0 = 0`). -/
noncomputable def gammaSeq (d : DistData P) (p : P) (S : Set P) (i : P) (z : DistSp d.κ)
    (s : ℕ) : ℂ :=
  if s = 0 then 0 else rowFunc d p S i ((finOp d p S i ^ (s - 1))
    (piProjOn (blk d.κ) (finSeg d p S i : Set P) z))

omit [PartialOrder P] in
theorem mem_finSeg {d : DistData P} {p : P} {S : Set P} {i q : P} :
    q ∈ finSeg d p S i ↔ q ∉ S ∧ d.rk i < d.rk q ∧ d.rk q ≤ d.rk p := by
  classical
  simp [finSeg]

theorem p_notMem_S {d : DistData P} {p : P} {S : Set P} {M' : Submodule ℂ (DistSp d.κ)}
    (hstep : d.IsStep p S M') : p ∉ S := fun hpS => lt_irrefl _ (hstep.2.1 p hpS)

theorem p_mem_finSeg {d : DistData P} {p : P} {S : Set P} {M' : Submodule ℂ (DistSp d.κ)}
    (hstep : d.IsStep p S M') {i : P} (hip : d.rk i < d.rk p) : p ∈ finSeg d p S i :=
  mem_finSeg.2 ⟨p_notMem_S hstep, hip, le_rfl⟩

omit [PartialOrder P] [Fintype P] in
theorem i_mem_activeSet {d : DistData P} {p : P} {S : Set P} {i : P}
    (hiS : i ∉ S) (hip : d.rk i < d.rk p) : i ∈ activeSet d p S :=
  ⟨hiS, hip.le⟩

omit [PartialOrder P] in
theorem finSeg_subset_activeSet (d : DistData P) (p : P) (S : Set P) (i : P) :
    (finSeg d p S i : Set P) ⊆ activeSet d p S := by
  intro q hq
  have h := mem_finSeg.1 (Finset.mem_coe.1 hq)
  exact ⟨h.1, h.2.2⟩

omit [PartialOrder P] in
theorem i_notMem_finSeg (d : DistData P) (p : P) (S : Set P) (i : P) : i ∉ finSeg d p S i := by
  intro h
  exact lt_irrefl _ (mem_finSeg.1 h).2.1

omit [PartialOrder P] in
theorem two_le_card {d : DistData P} {p i : P} (hip : d.rk i < d.rk p) :
    2 ≤ Fintype.card P := by
  classical
  have hne : i ≠ p := fun h => by subst h; exact lt_irrefl _ hip
  have hsub : ({i, p} : Finset P) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({i, p} : Finset P).card = 2 := Finset.card_pair hne
  simpa only [hcard, Finset.card_univ] using Finset.card_le_card hsub

omit [PartialOrder P] in
theorem card_finSeg_add_one_le (d : DistData P) (p : P) (S : Set P) (i : P) :
    (finSeg d p S i).card + 1 ≤ Fintype.card P := by
  classical
  have hsub : insert i (finSeg d p S i) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (i_notMem_finSeg d p S i), Finset.card_univ] at hcard
  exact hcard

theorem mem_activeSet_of_mem_M' {d : DistData P} {p : P} {S : Set P}
    {M' : Submodule ℂ (DistSp d.κ)} (hstep : d.IsStep p S M') {x : DistSp d.κ}
    (hx : x ∈ M') {q : P} (hq : q ∉ activeSet d p S) : x q = 0 := by
  apply hstep.2.2.2.1 x hx q
  by_cases hqS : q ∈ S
  · exact Or.inl hqS
  · exact Or.inr (lt_of_not_ge fun hle => hq ⟨hqS, hle⟩)

theorem piProjOn_activeSet_eq_self {d : DistData P} {p : P} {S : Set P}
    {M' : Submodule ℂ (DistSp d.κ)} (hstep : d.IsStep p S M') {x : DistSp d.κ}
    (hx : x ∈ M') : piProjOn (blk d.κ) (activeSet d p S) x = x := by
  refine PiLp.ext fun q => ?_
  by_cases hq : q ∈ activeSet d p S
  · exact piProjOn_apply_mem (blk d.κ) hq x
  · rw [piProjOn_apply_notMem (blk d.κ) hq, mem_activeSet_of_mem_M' hstep hx hq]

theorem compOp_mem {d : DistData P} {p : P} {S : Set P} {M' : Submodule ℂ (DistSp d.κ)}
    (hstep : d.IsStep p S M') {x : DistSp d.κ} (hx : x ∈ M') : compOp d p S x ∈ M' := by
  change piProjOn (blk d.κ) (activeSet d p S)
    (d.op (piProjOn (blk d.κ) (activeSet d p S) x)) ∈ M'
  rw [piProjOn_activeSet_eq_self hstep hx]
  exact hstep.2.2.2.2.1 x hx

theorem compOp_pow_mem {d : DistData P} {p : P} {S : Set P} {M' : Submodule ℂ (DistSp d.κ)}
    (hstep : d.IsStep p S M') {x : DistSp d.κ} (hx : x ∈ M') (m : ℕ) :
    (compOp d p S ^ m) x ∈ M' := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact compOp_mem hstep ih

theorem finOp_eq (d : DistData P) (p : P) (S : Set P) (i : P) (x : DistSp d.κ) :
    finOp d p S i x =
      piProjOn (blk d.κ) (finSeg d p S i : Set P)
        (d.op (piProjOn (blk d.κ) (finSeg d p S i : Set P) x)) := by
  have hsub := finSeg_subset_activeSet d p S i
  have hint : activeSet d p S ∩ (finSeg d p S i : Set P) = (finSeg d p S i : Set P) :=
    Set.inter_eq_right.2 hsub
  have hint' : (finSeg d p S i : Set P) ∩ activeSet d p S = (finSeg d p S i : Set P) :=
    Set.inter_eq_left.2 hsub
  change piProjOn (blk d.κ) (finSeg d p S i : Set P)
    (piProjOn (blk d.κ) (activeSet d p S)
      (d.op (piProjOn (blk d.κ) (activeSet d p S)
        (piProjOn (blk d.κ) (finSeg d p S i : Set P) x)))) = _
  rw [piProjOn_piProjOn_apply, hint', piProjOn_piProjOn_apply, hint]

theorem piProjOn_finSeg_compOp {d : DistData P} (hd : d.Good) (p : P) (S : Set P) (i : P)
    (x : DistSp d.κ) :
    piProjOn (blk d.κ) (finSeg d p S i : Set P) (compOp d p S x) =
      finOp d p S i (piProjOn (blk d.κ) (finSeg d p S i : Set P) x) := by
  classical
  rw [finOp_eq, piProjOn_piProjOn_apply, Set.inter_self]
  refine PiLp.ext fun q => ?_
  by_cases hq : q ∈ finSeg d p S i
  · have hqF : q ∈ (finSeg d p S i : Set P) := Finset.mem_coe.2 hq
    have hqU : q ∈ activeSet d p S := finSeg_subset_activeSet d p S i hqF
    rw [piProjOn_apply_mem (blk d.κ) hqF, piProjOn_apply_mem (blk d.κ) hqF]
    change piProjOn (blk d.κ) (activeSet d p S)
      (d.op (piProjOn (blk d.κ) (activeSet d p S) x)) q = _
    rw [piProjOn_apply_mem (blk d.κ) hqU, op_apply, op_apply,
      piProjOn_apply_mem (blk d.κ) hqU, piProjOn_apply_mem (blk d.κ) hqF]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hqr
    · have hir : d.rk i < d.rk r := (mem_finSeg.1 hq).2.1.trans (good_rk_lt d hd q r hqr.lt)
      by_cases hrU : r ∈ activeSet d p S
      · have hrF : r ∈ (finSeg d p S i : Set P) :=
          Finset.mem_coe.2 (mem_finSeg.2 ⟨hrU.1, hir, hrU.2⟩)
        rw [piProjOn_apply_mem (blk d.κ) hrU, piProjOn_apply_mem (blk d.κ) hrF]
      · have hrF : r ∉ (finSeg d p S i : Set P) := fun h =>
          hrU (finSeg_subset_activeSet d p S i h)
        rw [piProjOn_apply_notMem (blk d.κ) hrU, piProjOn_apply_notMem (blk d.κ) hrF]
    · rfl
  · have hqF : q ∉ (finSeg d p S i : Set P) := fun h => hq (Finset.mem_coe.1 h)
    rw [piProjOn_apply_notMem (blk d.κ) hqF, piProjOn_apply_notMem (blk d.κ) hqF]

theorem piProjOn_finSeg_compOp_pow {d : DistData P} (hd : d.Good) (p : P) (S : Set P) (i : P)
    (x : DistSp d.κ) (m : ℕ) :
    piProjOn (blk d.κ) (finSeg d p S i : Set P) ((compOp d p S ^ m) x) =
      (finOp d p S i ^ m) (piProjOn (blk d.κ) (finSeg d p S i : Set P) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, piProjOn_finSeg_compOp hd, ih, pow_succ', mul_apply_eq_comp]

theorem compOp_pow_apply_of_mem_finSeg {d : DistData P} (hd : d.Good) (p : P) (S : Set P) (i : P)
    (x : DistSp d.κ) (m : ℕ) {q : P} (hq : q ∈ finSeg d p S i) :
    (compOp d p S ^ m) x q =
      (finOp d p S i ^ m) (piProjOn (blk d.κ) (finSeg d p S i : Set P) x) q := by
  have hqF : q ∈ (finSeg d p S i : Set P) := Finset.mem_coe.2 hq
  have h := congrArg (fun v : DistSp d.κ => v q) (piProjOn_finSeg_compOp_pow hd p S i x m)
  rwa [piProjOn_apply_mem (blk d.κ) hqF] at h

/-! ### Applying `ISP.triangular_pow` to `finOp` -/

theorem diagBlock_finOp {d : DistData P} (p : P) (S : Set P) (i : P) {q : P}
    (hq : q ∈ finSeg d p S i) :
    diagBlock (blk d.κ) (finOp d p S i) q = diagOp (d.κ q) ((d.β q : ℂ) • d.B q) := by
  have hqF : q ∈ (finSeg d p S i : Set P) := Finset.mem_coe.2 hq
  refine ContinuousLinearMap.ext fun v => ?_
  rw [diagBlock_apply, finOp_eq, piProjOn_apply_mem (blk d.κ) hqF]
  have hpv : piProjOn (blk d.κ) (finSeg d p S i : Set P) (piIncl (blk d.κ) q v) =
      piIncl (blk d.κ) q v := by
    refine PiLp.ext fun r => ?_
    by_cases hr : r = q
    · subst hr
      exact piProjOn_apply_mem (blk d.κ) hqF _
    · by_cases hrF : r ∈ (finSeg d p S i : Set P)
      · exact piProjOn_apply_mem (blk d.κ) hrF _
      · rw [piProjOn_apply_notMem (blk d.κ) hrF, piIncl_apply_ne (blk d.κ) hr]
  rw [hpv, ← diagBlock_apply, diagBlock_op]

/-- Power bound for `C_F` from `ISP.triangular_pow` and the decay condition (2). -/
theorem exists_finOp_pow_bound {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hi : d.κ i = true) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m e : ℕ, 1 ≤ m → 1 ≤ e →
      (finSeg d p S i).card * (e + 1) ≤ m + 1 →
      ‖finOp d p S i ^ m‖ ≤ K * ((m : ℝ) + 1) ^ (finSeg d p S i).card *
        d.ζ i (Fintype.card P * e) := by
  set F := finSeg d p S i
  set N := Fintype.card P
  let g : ℕ → ℝ := fun e => match e with
    | 0 => max 1 (d.ζ i 0)
    | e' + 1 => d.ζ i (N * (e' + 1))
  have hζ := good_zeta d hd i hi
  have hg_anti : Antitone g := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ b' => exact (hζ.1 (Nat.zero_le _)).trans (le_max_right _ _)
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' => exact hζ.1 (Nat.mul_le_mul_left N hab)
  have hdiag : ∀ q ∈ F, ∀ e, ‖diagBlock (blk d.κ) (finOp d p S i) q ^ e‖ ≤ g e := by
    intro q hq e
    rw [diagBlock_finOp p S i hq]
    cases e with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
    | succ e' =>
      by_cases hkq : d.κ q = true
      · rw [norm_diagOp_pow_of_true hkq]
        exact good_decay d hd i q hi hkq (mem_finSeg.1 hq).2.1 (e' + 1) (by omega)
      · have hkf : d.κ q = false := Bool.eq_false_iff.2 hkq
        rw [diagOp_eq_zero_of_false hkf, zero_pow (Nat.succ_ne_zero e'), norm_zero]
        exact (hζ.2.1 _).le
  have h1 : ∀ x : DistSp d.κ, (∀ q ∈ F, x q = 0) → finOp d p S i x = 0 := by
    intro x hx
    rw [finOp_eq]
    have hx0 : piProjOn (blk d.κ) (F : Set P) x = 0 := by
      refine PiLp.ext fun q => ?_
      by_cases hq : q ∈ F
      · rw [piProjOn_apply_mem (blk d.κ) (Finset.mem_coe.2 hq), hx q hq, PiLp.zero_apply]
      · rw [piProjOn_apply_notMem (blk d.κ) (fun h => hq (Finset.mem_coe.1 h)), PiLp.zero_apply]
    rw [hx0, map_zero, map_zero]
  have h2 : ∀ (x : DistSp d.κ) (q : P), q ∉ F → finOp d p S i x q = 0 := fun x q hq => by
    rw [finOp_eq]
    exact piProjOn_apply_notMem (blk d.κ) (fun h => hq (Finset.mem_coe.1 h)) _
  have h3 : ∀ (x : DistSp d.κ) (q : P), q ∈ F →
      (∀ j ∈ F, d.rk q ≤ d.rk j → x j = 0) → finOp d p S i x q = 0 := by
    intro x q hq hx
    rw [finOp_eq, piProjOn_apply_mem (blk d.κ) (Finset.mem_coe.2 hq)]
    refine op_isBlockUT d (good_rk_lt d hd) _ q fun j hj => ?_
    by_cases hjF : j ∈ F
    · rw [piProjOn_apply_mem (blk d.κ) (Finset.mem_coe.2 hjF)]
      exact hx j hjF hj
    · exact piProjOn_apply_notMem (blk d.κ) (fun h => hjF (Finset.mem_coe.1 h)) x
  obtain ⟨K, hK⟩ := triangular_pow P (blk d.κ) d.rk F (finOp d p S i) g (good_rk_inj d hd)
    h1 h2 h3 hg_anti hdiag
  refine ⟨max 0 K, le_max_left _ _, fun m e hm he hcard => ?_⟩
  have hge : g e = d.ζ i (N * e) := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rfl
  calc ‖finOp d p S i ^ m‖ ≤ K * ((m : ℝ) + 1) ^ F.card * g e := hK m e hm hcard
    _ ≤ max 0 K * ((m : ℝ) + 1) ^ F.card * d.ζ i (N * e) := by
      rw [hge]
      refine mul_le_mul_of_nonneg_right ?_ (hζ.2.1 _).le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Arithmetic helper: for `N ≥ 2` and `t ≥ 2 N²`, `e = (t + N − 1)/N` satisfies `e ≥ 1`,
`t ≤ N e`, and `(N − 1)(e + 1) ≤ t`. -/
theorem div_arith {N t : ℕ} (hN : 2 ≤ N) (ht : 2 * N ^ 2 ≤ t) :
    let e := (t + N - 1) / N
    1 ≤ e ∧ t ≤ N * e ∧ (N - 1) * (e + 1) ≤ t := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  intro e
  have hNpos : 0 < k + 2 := by omega
  have hdiv : (k + 2) * e + (t + (k + 2) - 1) % (k + 2) = t + (k + 2) - 1 :=
    Nat.div_add_mod (t + (k + 2) - 1) (k + 2)
  have hmod : (t + (k + 2) - 1) % (k + 2) < k + 2 := Nat.mod_lt _ hNpos
  have ht' : 2 * (k + 2) ^ 2 ≤ t := ht
  have htk : k + 2 ≤ t := by nlinarith
  have he1 : 1 ≤ e := (Nat.le_div_iff_mul_le hNpos).2 (by omega)
  have hle : t ≤ (k + 2) * e := by omega
  have hmul : (k + 2) * ((k + 1) * (e + 1)) ≤ (k + 2) * t := by
    have hNe : (k + 2) * e ≤ t + k + 1 := by omega
    have h2 : (k + 2) * ((k + 1) * (e + 1)) = (k + 1) * ((k + 2) * e + (k + 2)) := by ring
    rw [h2]
    nlinarith
  exact ⟨he1, hle, Nat.le_of_mul_le_mul_left hmul hNpos⟩

/-- Combined power bound on `C_F`: there is `K ≥ 0` such that for every `t ≥ 2 N²`, both
`‖C_F^{t−1}‖ ≤ K t^N ζ^{(i)}_t` and `‖C_F^t‖ ≤ K (t+1)^N ζ^{(i)}_t`. -/
theorem exists_finOp_zeta_bound {d : DistData P} (hd : d.Good) (p : P) (S : Set P) {i : P}
    (hip : d.rk i < d.rk p) (hi : d.κ i = true) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, 2 * Fintype.card P ^ 2 ≤ t →
      ‖finOp d p S i ^ (t - 1)‖ ≤ K * (t : ℝ) ^ Fintype.card P * d.ζ i t ∧
      ‖finOp d p S i ^ t‖ ≤ K * ((t : ℝ) + 1) ^ Fintype.card P * d.ζ i t := by
  have hN : 2 ≤ Fintype.card P := two_le_card hip
  have hF : (finSeg d p S i).card ≤ Fintype.card P - 1 := by
    have := card_finSeg_add_one_le d p S i
    omega
  have hFN : (finSeg d p S i).card ≤ Fintype.card P := by omega
  have hζ := good_zeta d hd i hi
  obtain ⟨K, hK0, hK⟩ := exists_finOp_pow_bound hd p S hi
  refine ⟨K, hK0, fun t ht => ?_⟩
  obtain ⟨he1, hle, hprod⟩ := div_arith hN ht
  set e := (t + Fintype.card P - 1) / Fintype.card P
  have hFe : (finSeg d p S i).card * (e + 1) ≤ t :=
    (Nat.mul_le_mul_right (e + 1) hF).trans hprod
  have ht2 : 2 ≤ t := by nlinarith
  have hζle : d.ζ i (Fintype.card P * e) ≤ d.ζ i t := hζ.1 hle
  constructor
  · have h1 := hK (t - 1) e (by omega) he1 (by omega)
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      have : 1 ≤ t := by omega
      rw [Nat.cast_sub this, Nat.cast_one, sub_add_cancel]
    rw [hcast] at h1
    have hpow : (t : ℝ) ^ (finSeg d p S i).card ≤ (t : ℝ) ^ Fintype.card P :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ t by omega)) hFN
    calc ‖finOp d p S i ^ (t - 1)‖
        ≤ K * (t : ℝ) ^ (finSeg d p S i).card * d.ζ i (Fintype.card P * e) := h1
      _ ≤ K * (t : ℝ) ^ Fintype.card P * d.ζ i t := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hK0) hζle (hζ.2.1 _).le (by positivity)
  · have h1 := hK t e (by omega) he1 (by omega)
    have hpow : ((t : ℝ) + 1) ^ (finSeg d p S i).card ≤ ((t : ℝ) + 1) ^ Fintype.card P :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]) hFN
    calc ‖finOp d p S i ^ t‖
        ≤ K * ((t : ℝ) + 1) ^ (finSeg d p S i).card * d.ζ i (Fintype.card P * e) := h1
      _ ≤ K * ((t : ℝ) + 1) ^ Fintype.card P * d.ζ i t := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hK0) hζle (hζ.2.1 _).le (by positivity)

end Setup

end DistG6

end ISP
