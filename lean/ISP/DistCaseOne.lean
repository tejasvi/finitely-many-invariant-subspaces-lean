import ISP.DistOp
import ISP.ThmD

/-!
# Theorem 8.4: Case 1 (`p ∈ Ξ`) of the inductive step and shared helpers

For the block Hilbert space `DistSp κ` of Theorem 8.4, we provide:
* linear isometry equivalences `toComplex` and `toEll2` identifying `BlockSp false` with `ℂ` and
  `BlockSp true` with `ℓ²`, together with their coordinate identities for `diagOp` and `coupOp`;
* injectivity of `β B` and `(β B)^*`, and transitivity of `c • B`, for transitive `B` on `ℓ²`;
* existence of a lower cover `c ⋖ b` with `a ≤ c` whenever `a < b` in a finite partial order;
* the case `p_N ∈ Ξ` (`d.κ p = false`) of the inductive step (`ISP.dist_case_one_of`), from the
  range exclusion `u_i ∉ ran A_i` contained in `stmt_tv_limits`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DistG57

open DistG2

/-! ### `ℓ²` and transitive operators -/

/-- `ℓ²` is infinite-dimensional. -/
theorem ell2_not_finiteDimensional : ¬ FiniteDimensional ℂ ell2 := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
    (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent

/-- `rank ℂ ℓ² ≥ 2`. -/
theorem two_le_rank_ell2 : 2 ≤ Module.rank ℂ ell2 :=
  le_trans Cardinal.ofNat_le_aleph0
    (not_lt.mp fun h => ell2_not_finiteDimensional (Module.rank_lt_aleph0_iff.mp h))

/-- A nonzero complex multiple of a transitive operator on `ℓ²` is transitive. -/
theorem isTransitive_smul {B : ell2 →L[ℂ] ell2} (hB : IsTransitive B) {c : ℂ} (hc : c ≠ 0) :
    IsTransitive (c • B) := by
  have hLat : Lat (c • B) = Lat B := by
    ext M
    refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have h1 : c • B x ∈ M := h x hx
      have h2 : c⁻¹ • (c • B x) ∈ M := M.smul_mem c⁻¹ h1
      rwa [inv_smul_smul₀ hc] at h2
    · exact M.smul_mem c (h x hx)
  rw [IsTransitive, hLat]
  exact hB

/-- For transitive `B` on `ℓ²` and `β > 0`, `β B` is injective. -/
theorem injective_smul_of_transitive {B : ell2 →L[ℂ] ell2} (hB : IsTransitive B) {β : ℝ}
    (hβ : 0 < β) : Function.Injective ((β : ℂ) • B) := by
  have hinj : Function.Injective B := (lem_gaps_a.{0} ell2 B hB two_le_rank_ell2).1
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  intro x y hxy
  exact hinj (smul_right_injective ell2 hβ0 hxy)

/-- For transitive `B` on `ℓ²` and `β > 0`, `(β B)^*` is injective. -/
theorem adjoint_injective_smul_of_transitive {B : ell2 →L[ℂ] ell2} (hB : IsTransitive B) {β : ℝ}
    (hβ : 0 < β) : Function.Injective (ContinuousLinearMap.adjoint ((β : ℂ) • B)) := by
  have hev' : ∀ (μ : ℂ) (x : ell2), ContinuousLinearMap.adjoint B x = μ • x → x = 0 :=
    (lem_gaps_a.{0} ell2 B hB two_le_rank_ell2).2.2.2.1
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : (β : ℂ) • ContinuousLinearMap.adjoint B x = 0 := by
    have hsm : ContinuousLinearMap.adjoint ((β : ℂ) • B) =
        (starRingEnd ℂ (β : ℂ)) • ContinuousLinearMap.adjoint B :=
      map_smulₛₗ ContinuousLinearMap.adjoint (β : ℂ) B
    rw [hsm, Complex.conj_ofReal] at hx
    exact hx
  have h2 : ContinuousLinearMap.adjoint B x = (0 : ℂ) • x := by
    rw [zero_smul]
    exact (smul_eq_zero.1 h1).resolve_left hβ0
  exact hev' 0 x h2

/-! ### Finite partial orders -/

/-- In a finite partial order, every `a < b` lies below some lower cover `c ⋖ b`. -/
theorem exists_covBy_of_lt_finite {P : Type*} [PartialOrder P] [Finite P] {a b : P} (h : a < b) :
    ∃ c : P, a ≤ c ∧ c ⋖ b := by
  obtain ⟨c, hac, hmax⟩ := ({x : P | x < b}).toFinite.exists_le_maximal h
  refine ⟨c, hac, hmax.1, fun y hcy hyb => ?_⟩
  exact hcy.not_ge (hmax.2 hyb hcy.le)

/-! ### `BlockSp` identifications and `DistData.op` formulas -/

/-- Identification `BlockSp b ≃ₗᵢ[ℂ] ℂ` when `b = false`. -/
noncomputable def toComplex : {b : Bool} → b = false → (BlockSp b ≃ₗᵢ[ℂ] ℂ)
  | false, _ => LinearIsometryEquiv.refl ℂ ℂ

/-- Identification `BlockSp b ≃ₗᵢ[ℂ] ℓ²` when `b = true`. -/
noncomputable def toEll2 : {b : Bool} → b = true → (BlockSp b ≃ₗᵢ[ℂ] ell2)
  | true, _ => LinearIsometryEquiv.refl ℂ ell2

theorem toComplex_diagOp {b : Bool} (hb : b = false) (A : ell2 →L[ℂ] ell2) (v : BlockSp b) :
    toComplex hb (diagOp b A v) = 0 := by
  subst hb; rfl

theorem toEll2_diagOp {b : Bool} (hb : b = true) (A : ell2 →L[ℂ] ell2) (v : BlockSp b) :
    toEll2 hb (diagOp b A v) = A (toEll2 hb v) := by
  subst hb; rfl

theorem toComplex_coupOp_false_false {a b : Bool} (ha : a = false) (hb : b = false)
    (u v : ell2) (z : BlockSp b) :
    toComplex ha (coupOp a b u v z) = toComplex hb z := by
  subst ha; subst hb; rfl

theorem toEll2_coupOp_true_false {a b : Bool} (ha : a = true) (hb : b = false)
    (u v : ell2) (z : BlockSp b) :
    toEll2 ha (coupOp a b u v z) = toComplex hb z • u := by
  subst ha; subst hb; rfl

theorem toComplex_coupOp_false_true {a b : Bool} (ha : a = false) (hb : b = true)
    (u v : ell2) (z : BlockSp b) :
    toComplex ha (coupOp a b u v z) = ⟪v, toEll2 hb z⟫_ℂ := by
  subst ha; subst hb; rfl

theorem toEll2_coupOp_true_true {a b : Bool} (ha : a = true) (hb : b = true)
    (u v : ell2) (z : BlockSp b) :
    toEll2 ha (coupOp a b u v z) = ⟪v, toEll2 hb z⟫_ℂ • u := by
  subst ha; subst hb; rfl

section OpHelpers

variable {P : Type} [PartialOrder P] [Fintype P]

open Classical in
/-- For `q ≠ p`, `(d.op (piIncl p v)) q` is `coupOp … v` if `q ⋖ p` and `0` otherwise. -/
theorem op_piIncl_of_ne (d : DistData P) {p q : P} (hqp : q ≠ p) (v : blk d.κ p) :
    d.op (piIncl (blk d.κ) p v) q =
      if q ⋖ p then coupOp (d.κ q) (d.κ p) (d.u q) (d.v q p) v else 0 := by
  rw [op_apply, piIncl_apply_ne (blk d.κ) hqp, map_zero, zero_add]
  rw [Finset.sum_eq_single p]
  · rw [piIncl_apply_self]
  · intro r _ hrp
    split_ifs
    · rw [piIncl_apply_ne (blk d.κ) hrp, map_zero]
    · rfl
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- On an infinite block (`d.κ q = true`), the diagonal block of `d.op` is injective. -/
theorem diagBlock_op_injective (d : DistData P) (hd : d.Good) {q : P} (hq : d.κ q = true) :
    Function.Injective (diagBlock (blk d.κ) d.op q) := by
  rw [diagBlock_op]
  obtain ⟨hB, -, -, -, -, hβ, -⟩ := good_inf d hd q hq
  have hinj := injective_smul_of_transitive hB hβ
  intro v₁ v₂ hv
  apply (toEll2 hq).injective
  apply hinj
  have h' := congrArg (toEll2 hq) hv
  rwa [toEll2_diagOp hq, toEll2_diagOp hq] at h'

/-- From `stmt_tv_limits`, `d.u q ∉ ran ((d.β q : ℂ) • d.B q)` for every infinite block `q`. -/
theorem u_notMem_range_of_good (hL : stmt_tv_limits) (d : DistData P) (hd : d.Good) {q : P}
    (hq : d.κ q = true) :
    d.u q ∉ Set.range ((d.β q : ℂ) • d.B q) := by
  obtain ⟨hB, hB1, -, -, htv, hβ, hβ1⟩ := good_inf d hd q hq
  obtain ⟨-, -, -, -, -, -, -, hu⟩ := hL (d.B q) (d.u q) (d.m q) (d.ψ q) (d.β q)
    hB hB1 htv hβ hβ1 (Ultrafilter.of Filter.atTop) (Ultrafilter.of_le Filter.atTop)
  exact hu

end OpHelpers

end DistG57

open DistG2 DistG57 in
/-- **Case `p_N ∈ Ξ`** of the inductive step in the proof of Theorem 8.4 (sufficiency): when
`d.κ p = false`, either `M' = ⊥` or `M' = blockSub d.κ p` with every lower cover of `p` in `S`. -/
theorem dist_case_one_of (hL : stmt_tv_limits) : stmt_dist_case_one := by
  classical
  intro P _ _ d p S M' hd hstep hp
  obtain ⟨hS_low, hS_rk, -, hM'_supp, hM'_inv, hM'_inj⟩ := hstep
  by_cases hbot : M' = ⊥
  · exact Or.inl hbot
  right
  -- Pick `w ∈ M'` normalized so that `toComplex hp (w p) = 1`.
  obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff M').1 hbot
  have hx₀p : x₀ p ≠ 0 := fun h => hx₀0 (hM'_inj x₀ hx₀ h)
  set c₀ : ℂ := toComplex hp (x₀ p)
  have hc₀ : c₀ ≠ 0 := fun h => hx₀p ((toComplex hp).injective (by rwa [map_zero]))
  set w : DistSp d.κ := c₀⁻¹ • x₀
  have hw : w ∈ M' := M'.smul_mem c₀⁻¹ hx₀
  have hwp : toComplex hp (w p) = 1 := by
    change toComplex hp ((c₀⁻¹ • x₀) p) = 1
    rw [PiLp.smul_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ hc₀]
  -- Every `x ∈ M'` is a scalar multiple of `w`.
  have hM'_span : ∀ x ∈ M', x = toComplex hp (x p) • w := by
    intro x hx
    have hdiff : x - toComplex hp (x p) • w ∈ M' := M'.sub_mem hx (M'.smul_mem _ hw)
    have hdp : (x - toComplex hp (x p) • w) p = 0 := by
      apply (toComplex hp).injective
      rw [PiLp.sub_apply, PiLp.smul_apply, map_sub, map_smul, map_zero, hwp, smul_eq_mul, mul_one,
        sub_self]
    exact sub_eq_zero.1 (hM'_inj _ hdiff hdp)
  -- Define `U'` and `U`, and note `p ∉ S`.
  set U' : Set P := {q | q ∉ S ∧ d.rk q ≤ d.rk p}
  set U : Set P := {q | q ∉ S ∧ d.rk q < d.rk p}
  have hpS : p ∉ S := fun h => lt_irrefl _ (hS_rk p h)
  have hpU' : p ∈ U' := ⟨hpS, le_rfl⟩
  -- The compression `piProjOn U' (d.op w)` vanishes because its `p`-coordinate is `0`.
  have hCw0 : piProjOn (blk d.κ) U' (d.op w) = 0 := by
    refine hM'_inj _ (hM'_inv w hw) ?_
    rw [piProjOn_apply_mem (blk d.κ) hpU', op_apply]
    have hdiag : diagOp (d.κ p) ((d.β p : ℂ) • d.B p) (w p) = 0 := by
      apply (toComplex hp).injective
      rw [toComplex_diagOp hp, map_zero]
    rw [hdiag, zero_add]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hcov
    · rw [hM'_supp w hw q (Or.inr (good_rk_lt d hd p q hcov.lt)), map_zero]
    · rfl
  -- Decompose `w = g + piIncl p (w p)` with `g = piProjOn U w`.
  set g : DistSp d.κ := piProjOn (blk d.κ) U w
  have hg_out : ∀ q ∉ U, g q = 0 := fun q hq => piProjOn_apply_notMem (blk d.κ) hq w
  have hw_eq : w = g + piIncl (blk d.κ) p (w p) := by
    refine PiLp.ext fun q => ?_
    rw [PiLp.add_apply]
    by_cases hqp : q = p
    · subst hqp
      have hpU : q ∉ U := fun h => lt_irrefl _ h.2
      rw [hg_out q hpU, piIncl_apply_self, zero_add]
    · rw [piIncl_apply_ne (blk d.κ) hqp, add_zero]
      by_cases hqU : q ∈ U
      · exact (piProjOn_apply_mem (blk d.κ) hqU w).symm
      · rw [hg_out q hqU]
        by_cases hqS : q ∈ S
        · exact hM'_supp w hw q (Or.inl hqS)
        · have hge : d.rk p ≤ d.rk q := not_lt.1 fun hlt => hqU ⟨hqS, hlt⟩
          have hgt : d.rk p < d.rk q := lt_of_le_of_ne hge fun h => hqp (good_rk_inj d hd h.symm)
          exact hM'_supp w hw q (Or.inr hgt)
  -- Row equation on `U`: `(d.op g) q + (if q ⋖ p then coupOp … (w p) else 0) = 0`.
  have hrow : ∀ q ∈ U,
      d.op g q + (if q ⋖ p then coupOp (d.κ q) (d.κ p) (d.u q) (d.v q p) (w p) else 0) = 0 := by
    intro q hq
    have hqU' : q ∈ U' := ⟨hq.1, hq.2.le⟩
    have hqp : q ≠ p := fun h => by subst h; exact lt_irrefl _ hq.2
    have h0 : d.op w q = 0 := by
      have := congrArg (fun z : DistSp d.κ => z q) hCw0
      rwa [piProjOn_apply_mem (blk d.κ) hqU', PiLp.zero_apply] at this
    rw [hw_eq, map_add, PiLp.add_apply, op_piIncl_of_ne d hqp (w p)] at h0
    exact h0
  -- Every lower cover of `p` lies in `S`.
  have hcov : ∀ i₀, i₀ ⋖ p → i₀ ∈ S := by
    intro i₀ hi₀
    by_contra hi₀S
    have hi₀U : i₀ ∈ U := ⟨hi₀S, good_rk_lt d hd i₀ p hi₀.lt⟩
    set V : Set P := {r | r ∈ U ∧ i₀ < r}
    have hV_inf : ∀ r ∈ V, d.κ r = true := by
      intro r hr
      cases hrκ : d.κ r with
      | true => rfl
      | false =>
        rcases good_chain d hd r p hrκ hp with hrp | hpr
        · have hrp_lt : r < p := lt_of_le_of_ne hrp fun h => by subst h; exact lt_irrefl _ hr.1.2
          exact absurd hrp_lt (hi₀.2 hr.2)
        · rcases eq_or_lt_of_le hpr with rfl | hlt
          · exact absurd hr.1.2 (lt_irrefl _)
          · exact absurd (good_rk_lt d hd p r hlt) (not_lt_of_ge hr.1.2.le)
    set gV : DistSp d.κ := piProjOn (blk d.κ) V g
    have hgV_zero : ∀ r ∈ V, gV r = 0 := by
      refine (op_isBlockUT d (good_rk_lt d hd)).eq_zero_of_support (good_rk_inj d hd) V
        (fun r hr => diagBlock_op_injective d hd (hV_inf r hr)) ?_
        (fun _ _ j _ hj => piProjOn_apply_notMem (blk d.κ) hj g)
      intro r hr
      have hr_not_cov : ¬ r ⋖ p := fun h => hi₀.2 hr.2 h.lt
      have hgr0 : d.op g r = 0 := by
        have h := hrow r hr.1
        rwa [ite_eq_right hr_not_cov, add_zero] at h
      have heq : d.op gV r = d.op g r := by
        rw [op_apply, op_apply, piProjOn_apply_mem (blk d.κ) hr]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hrj
        · by_cases hjU : j ∈ U
          · have hjV : j ∈ V := ⟨hjU, hr.2.trans hrj.lt⟩
            rw [piProjOn_apply_mem (blk d.κ) hjV]
          · have hjV : j ∉ V := fun h => hjU h.1
            rw [piProjOn_apply_notMem (blk d.κ) hjV, hg_out j hjU]
        · rfl
      rw [heq, hgr0]
    have hg_V : ∀ r ∈ V, g r = 0 := fun r hr => by
      have := hgV_zero r hr
      rwa [piProjOn_apply_mem (blk d.κ) hr] at this
    -- Read the `i₀`-row: every `j` with `i₀ ⋖ j` has `g j = 0`.
    have hi₀_row :
        diagOp (d.κ i₀) ((d.β i₀ : ℂ) • d.B i₀) (g i₀) +
          coupOp (d.κ i₀) (d.κ p) (d.u i₀) (d.v i₀ p) (w p) = 0 := by
      have h := hrow i₀ hi₀U
      rw [ite_eq_left hi₀, op_apply] at h
      have hsum : ∑ j, (if i₀ ⋖ j then
          coupOp (d.κ i₀) (d.κ j) (d.u i₀) (d.v i₀ j) (g j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hcovj
        · by_cases hjU : j ∈ U
          · rw [hg_V j ⟨hjU, hcovj.lt⟩, map_zero]
          · rw [hg_out j hjU, map_zero]
        · rfl
      rwa [hsum, add_zero] at h
    cases hi₀κ : d.κ i₀ with
    | false =>
      have h1 := congrArg (toComplex hi₀κ) hi₀_row
      rw [map_add, map_zero, toComplex_diagOp hi₀κ, toComplex_coupOp_false_false hi₀κ hp,
        zero_add, hwp] at h1
      exact one_ne_zero h1
    | true =>
      have h1 := congrArg (toEll2 hi₀κ) hi₀_row
      rw [map_add, map_zero, toEll2_diagOp hi₀κ, toEll2_coupOp_true_false hi₀κ hp, hwp,
        one_smul] at h1
      have hmem : d.u i₀ ∈ Set.range ((d.β i₀ : ℂ) • d.B i₀) :=
        ⟨-(toEll2 hi₀κ (g i₀)), by
          rw [map_neg]
          exact (eq_neg_iff_add_eq_zero.2 (by rwa [add_comm])).symm⟩
      exact u_notMem_range_of_good hL d hd hi₀κ hmem
  -- Every block in `U` is infinite (since 1-dim blocks form a chain and every lower cover is in `S`).
  have hU_inf : ∀ q ∈ U, d.κ q = true := by
    intro q hq
    cases hqκ : d.κ q with
    | true => rfl
    | false =>
      rcases good_chain d hd q p hqκ hp with hqp | hpq
      · have hqp_lt : q < p := lt_of_le_of_ne hqp fun h => by subst h; exact lt_irrefl _ hq.2
        obtain ⟨q₁, hqq₁, hq₁p⟩ := exists_covBy_of_lt_finite hqp_lt
        exact absurd (hS_low hqq₁ (hcov q₁ hq₁p)) hq.1
      · rcases eq_or_lt_of_le hpq with rfl | hlt
        · exact absurd hq.2 (lt_irrefl _)
        · exact absurd (good_rk_lt d hd p q hlt) (not_lt_of_ge hq.2.le)
  -- Therefore `g = 0` by `IsBlockUT.eq_zero_of_support` on `U`.
  have hgU : ∀ q ∈ U, g q = 0 := by
    refine (op_isBlockUT d (good_rk_lt d hd)).eq_zero_of_support (good_rk_inj d hd) U
      (fun q hq => diagBlock_op_injective d hd (hU_inf q hq)) ?_
      (fun _ _ j _ hj => hg_out j hj)
    intro q hq
    have hq_not_cov : ¬ q ⋖ p := fun h => hq.1 (hcov q h)
    have h := hrow q hq
    rwa [ite_eq_right hq_not_cov, add_zero] at h
  have hg0 : g = 0 := PiLp.ext fun q => by
    by_cases hq : q ∈ U
    · exact hgU q hq
    · exact hg_out q hq
  have hw_incl : w = piIncl (blk d.κ) p (w p) := by
    calc w = g + piIncl (blk d.κ) p (w p) := hw_eq
      _ = piIncl (blk d.κ) p (w p) := by rw [hg0, zero_add]
  refine ⟨?_, hcov⟩
  ext x
  constructor
  · intro hx
    rw [hM'_span x hx, hw_incl, ← map_smul]
    exact piIncl_mem_blockSub d.κ p _
  · rintro ⟨v, rfl⟩
    have hv : v = toComplex hp v • w p := by
      apply (toComplex hp).injective
      rw [map_smul, hwp, smul_eq_mul, mul_one]
    have hxeq : piIncl (blk d.κ) p v = toComplex hp v • w := by
      calc piIncl (blk d.κ) p v = piIncl (blk d.κ) p (toComplex hp v • w p) := congrArg _ hv
        _ = toComplex hp v • piIncl (blk d.κ) p (w p) := map_smul _ _ _
        _ = toComplex hp v • w := by rw [← hw_incl]
    change piIncl (blk d.κ) p v ∈ M'
    rw [hxeq]
    exact M'.smul_mem _ hw

end ISP
