import ISP.FunctorStep1

/-!
# Theorem 9.8 (`thm:functor`), Step 2: the functionals `f_l` and the selection `eq:Sel`

Functionals: pairs `(d_l, b_l)`, `l < q`, with `b_l ⊥ N_{d_l}`, and vectors `f_l ∈ H_{d_l}^⊥` chosen as in Step 2
(`IsFuncs`, from `exists_funcs`). For `w ∈ N_e`, `σ_{a,l} = ⟪f_l, u_a(w)⟫ + ⟪b_l, z^a w⟫` (the paper's `σ_{jal}`, with
the inner product linear in the second argument).

* `sel_claim`: if `T^{*k} v + Σ_{a<k} Σ_l β_{a,l} T^{*a} f_l ∈ H_e^⊥` with `v ∈ H_e`, then `v = 0` and `β_{a,l} = 0`
  whenever `e ≰ d_l` (the orthogonality argument in the proof of `eq:Sel`).
* `sel` (**`eq:Sel`**): for every `ε > 0` there is `h ∈ H_e` with `‖ι(w) - B h‖ < ε` and `⟪f_l, T^a h⟫ = σ_{a,l}`.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem clm_mul_apply (A B : H →L[ℂ] H) (v : H) : (A * B) v = A (B v) := rfl

/-- `⟪(T^*)^a f, h⟫ = ⟪f, T^a h⟫`. -/
theorem inner_adjoint_pow (T : H →L[ℂ] H) (a : ℕ) (f h : H) :
    ⟪(ContinuousLinearMap.adjoint T ^ a) f, h⟫_ℂ = ⟪f, (T ^ a) h⟫_ℂ := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, clm_mul_apply, ih, ContinuousLinearMap.adjoint_inner_left, ← clm_mul_apply, ← pow_succ']

/-- `⟪T^a h, g⟫ = ⟪h, (T^*)^a g⟫`. -/
theorem inner_pow_adjoint (T : H →L[ℂ] H) (a : ℕ) (h g : H) :
    ⟪(T ^ a) h, g⟫_ℂ = ⟪h, (ContinuousLinearMap.adjoint T ^ a) g⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_adjoint_pow, inner_conj_symm]

/-- For a `T`-invariant `K`, `K^⊥` is `T^*`-invariant. -/
theorem adjoint_mem_orthogonal {T : H →L[ℂ] H} {K : Submodule ℂ H} (hK : ∀ y ∈ K, T y ∈ K) {g : H}
    (hg : g ∈ Kᗮ) : ContinuousLinearMap.adjoint T g ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.inner_right_of_mem_orthogonal (hK u hu) hg

variable {M : Type*} [Lattice M] [BoundedOrder M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

/-- The index map `ℕ → M` extending `d : Fin q → M` by `⊤`. -/
def dext {q : ℕ} (d : Fin q → M) : ℕ → M := fun k => if h : k < q then d ⟨k, h⟩ else ⊤

theorem dext_fin {q : ℕ} (d : Fin q → M) (l : Fin q) : dext d l = d l := by
  simp [dext, l.isLt]

/-- The choice of Step 2 (`exists_funcs` for `dext d`). -/
def IsFuncs (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) {q : ℕ} (d : Fin q → M) (f : ℕ → H) : Prop :=
  ∀ l, f l ∈ (Hm (dext d l))ᗮ ∧ ∀ e, ¬ e ≤ dext d l →
    f l ∉ adjRange T (Hm e) ⊔ Submodule.span ℂ (f '' Set.Iio l)

theorem IsFuncs.mem {q : ℕ} {d : Fin q → M} {f : ℕ → H} (hf : IsFuncs T Hm d f) (l : Fin q) :
    f l ∈ (Hm (d l))ᗮ := by
  have := (hf l).1
  rwa [dext_fin] at this

/-- The degree-`0` case: if `Σ_l β_l f_l ∈ adjRange T H_e`, then `β_l = 0` whenever `e ≰ d_l`. -/
theorem funcs_zero (S : GPBase T Hm) {q : ℕ} {d : Fin q → M} {f : ℕ → H} (hf : IsFuncs T Hm d f) {e : M}
    (β : Fin q → ℂ) (hβ : ∑ l, β l • f l ∈ adjRange T (Hm e)) : ∀ l, ¬ e ≤ d l → β l = 0 := by
  classical
  by_contra hne
  push Not at hne
  set Sset := Finset.univ.filter (fun l : Fin q => ¬ e ≤ d l ∧ β l ≠ 0)
  have hS : Sset.Nonempty := by
    obtain ⟨l, hl, hb⟩ := hne
    exact ⟨l, by simp [Sset, hl, hb]⟩
  set l₀ := Sset.max' hS
  have hl₀ : ¬ e ≤ d l₀ ∧ β l₀ ≠ 0 := by
    have := Sset.max'_mem hS
    simpa [Sset] using this
  set A := adjRange T (Hm e) ⊔ Submodule.span ℂ (f '' Set.Iio (l₀ : ℕ))
  have hrest : ∑ l ∈ Finset.univ.erase l₀, β l • f l ∈ A := by
    refine Submodule.sum_mem _ fun l hl => ?_
    have hne' : l ≠ l₀ := Finset.ne_of_mem_erase hl
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨l, hlt, rfl⟩))
    · have hnot : l ∉ Sset := fun hmem => absurd (Sset.le_max' l hmem) (not_le.mpr hgt)
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hnot
      rcases hnot with hc | hb
      · refine Submodule.smul_mem _ _ (Submodule.mem_sup_left (orthogonal_le_adjRange T _ ?_))
        exact Submodule.orthogonal_le ((GenPos.le_iff S _ _).mpr hc) (hf.mem l)
      · rw [hb, zero_smul]; exact A.zero_mem
  have hsum : β l₀ • f l₀ ∈ A := by
    have e' : β l₀ • f l₀ = ∑ l, β l • f l - ∑ l ∈ Finset.univ.erase l₀, β l • f l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]; abel
    rw [e']
    exact A.sub_mem (Submodule.mem_sup_left hβ) hrest
  have hf₀ : f l₀ ∈ A := by
    have := A.smul_mem (β l₀)⁻¹ hsum
    rwa [smul_smul, inv_mul_cancel₀ hl₀.2, one_smul] at this
  have hc₀ : ¬ e ≤ dext d l₀ := by rw [dext_fin]; exact hl₀.1
  exact (hf l₀).2 e hc₀ hf₀

/-- The orthogonality argument in the proof of `eq:Sel`: if `v ∈ H_e` and
`T^{*k} v + Σ_{a<k} Σ_l β_{a,l} T^{*a} f_l ∈ H_e^⊥`, then `v = 0` and `β_{a,l} = 0` whenever `e ≰ d_l`. -/
theorem sel_claim [Finite M] (S : GPBase T Hm) {q : ℕ} {d : Fin q → M} {f : ℕ → H} (hf : IsFuncs T Hm d f)
    (e : M) (k : ℕ) : ∀ v ∈ Hm e, ∀ β : ℕ → Fin q → ℂ,
      (ContinuousLinearMap.adjoint T ^ k) v +
          ∑ a ∈ Finset.range k, ∑ l, β a l • (ContinuousLinearMap.adjoint T ^ a) (f l) ∈ (Hm e)ᗮ →
        v = 0 ∧ ∀ a < k, ∀ l, ¬ e ≤ d l → β a l = 0 := by
  have hcl : IsClosed ((Hm e : Submodule ℂ H) : Set H) := (GenPos.mem_lat S e).1
  have : CompleteSpace ↥(Hm e) := hcl.completeSpace_coe
  induction k with
  | zero =>
    intro v hv β h
    simp only [pow_zero, one_apply_eq_self, Finset.range_zero, Finset.sum_empty, add_zero] at h
    refine ⟨?_, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
    have := Submodule.inner_right_of_mem_orthogonal hv h
    exact inner_self_eq_zero.mp this
  | succ k ih =>
    intro v hv β h
    set g : H := (ContinuousLinearMap.adjoint T ^ k) v +
      ∑ a ∈ Finset.range k, ∑ l, β (a + 1) l • (ContinuousLinearMap.adjoint T ^ a) (f l) with hg_def
    have hexp : (ContinuousLinearMap.adjoint T ^ (k + 1)) v +
        ∑ a ∈ Finset.range (k + 1), ∑ l, β a l • (ContinuousLinearMap.adjoint T ^ a) (f l) =
        ContinuousLinearMap.adjoint T g + ∑ l, β 0 l • f l := by
      rw [Finset.sum_range_succ', hg_def, map_add, map_sum]
      simp only [map_sum, map_smul, pow_succ', clm_mul_apply, pow_zero, one_apply_eq_self]
      abel
    rw [hexp] at h
    obtain ⟨ge, hge, gp, hgp, hgsplit⟩ := Submodule.exists_add_mem_mem_orthogonal (K := Hm e) g
    have hTgp : ContinuousLinearMap.adjoint T gp ∈ (Hm e)ᗮ :=
      adjoint_mem_orthogonal (GenPos.mem_lat S e).2 hgp
    have h1 : ContinuousLinearMap.adjoint T ge + ∑ l, β 0 l • f l ∈ (Hm e)ᗮ := by
      have e1 : ContinuousLinearMap.adjoint T ge + ∑ l, β 0 l • f l =
          (ContinuousLinearMap.adjoint T g + ∑ l, β 0 l • f l) - ContinuousLinearMap.adjoint T gp := by
        rw [hgsplit, map_add]; abel
      rw [e1]
      exact (Hm e)ᗮ.sub_mem h hTgp
    have hadj : ∑ l, β 0 l • f l ∈ adjRange T (Hm e) := by
      refine ⟨-ge, (Hm e).neg_mem hge, ?_⟩
      have e2 : ContinuousLinearMap.adjoint T (-ge) - ∑ l, β 0 l • f l =
          -(ContinuousLinearMap.adjoint T ge + ∑ l, β 0 l • f l) := by
        rw [map_neg]; abel
      rw [e2]
      exact (Hm e)ᗮ.neg_mem h1
    have hβ0 := funcs_zero S hf (fun l => β 0 l) hadj
    have hsum0 : ∑ l, β 0 l • f l ∈ (Hm e)ᗮ := by
      refine Submodule.sum_mem _ fun l _ => ?_
      by_cases hel : e ≤ d l
      · exact (Hm e)ᗮ.smul_mem _ (Submodule.orthogonal_le ((GenPos.le_iff S _ _).mpr hel) (hf.mem l))
      · rw [hβ0 l hel, zero_smul]; exact (Hm e)ᗮ.zero_mem
    have hTge : ContinuousLinearMap.adjoint T ge ∈ (Hm e)ᗮ := by
      have e3 : ContinuousLinearMap.adjoint T ge =
          (ContinuousLinearMap.adjoint T ge + ∑ l, β 0 l • f l) - ∑ l, β 0 l • f l := by abel
      rw [e3]
      exact (Hm e)ᗮ.sub_mem h1 hsum0
    have hge0 : ge = 0 := GenPos.adjoint_restrict_injective S e hge hTge
    have hgperp : g ∈ (Hm e)ᗮ := by rw [hgsplit, hge0, zero_add]; exact hgp
    obtain ⟨hv0, hβ⟩ := ih v hv (fun a l => β (a + 1) l) hgperp
    refine ⟨hv0, fun a ha l hel => ?_⟩
    rcases a with _ | a
    · exact hβ0 l hel
    · exact hβ a (Nat.lt_of_succ_lt_succ ha) l hel

/-- `Λ h = (⟪f_l, T^a h⟫)_{a,l}`. -/
noncomputable def lamOp (T : H →L[ℂ] H) (f : ℕ → H) (n q : ℕ) :
    H →L[ℂ] EuclideanSpace ℂ (Fin (n + 1) × Fin q) :=
  (EuclideanSpace.equiv (Fin (n + 1) × Fin q) ℂ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun al : Fin (n + 1) × Fin q => (innerSL ℂ (f al.2)).comp (T ^ (al.1 : ℕ)))

omit [CompleteSpace H] in
theorem lamOp_apply (T : H →L[ℂ] H) (f : ℕ → H) (n q : ℕ) (h : H) (al : Fin (n + 1) × Fin q) :
    lamOp T f n q h al = ⟪f al.2, (T ^ (al.1 : ℕ)) h⟫_ℂ := rfl

/-- **`eq:Sel`**: for `w ∈ N_e` and `ε > 0` there is `h ∈ H_e` with `‖ι(w) - B h‖ < ε` and
`⟪f_l, T^a h⟫ = ⟪f_l, u_a(w)⟫ + ⟪b_l, z^a w⟫` for all `a ≤ n` and `l < q`. -/
theorem sel [Finite M] (S : GPBase T Hm) {p n : ℕ} {c : Fin p → M} {x : ℕ → H} (hx : IsGens T Hm c x)
    {q : ℕ} {d : Fin q → M} {b : Fin q → Vsp p n} {f : ℕ → H} (hf : IsFuncs T Hm d f)
    (N : M → Submodule ℂ (Vsp p n)) (hNV : ∀ m, N m ≤ Vm c m) (hNz : ∀ m, ∀ s ∈ N m, zop p n s ∈ N m)
    (hNmono : Monotone N) (hb : ∀ l, b l ∈ (N (d l))ᗮ)
    (e : M) {w : Vsp p n} (hw : w ∈ N e) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ Hm e, ‖iota T x w - (T ^ (n + 1)) h‖ < ε ∧
      ∀ (a : Fin (n + 1)) (l : Fin q),
        ⟪f l, (T ^ (a : ℕ)) h⟫_ℂ = ⟪f l, ua T x a w⟫_ℂ + ⟪b l, (zop p n ^ (a : ℕ)) w⟫_ℂ := by
  classical
  have hcl : IsClosed ((Hm e : Submodule ℂ H) : Set H) := (GenPos.mem_lat S e).1
  have : CompleteSpace ↥(Hm e) := hcl.completeSpace_coe
  set EV := EuclideanSpace ℂ (Fin (n + 1) × Fin q)
  set σ : EV := WithLp.toLp 2 fun al : Fin (n + 1) × Fin q =>
    ⟪f al.2, ua T x al.1 w⟫_ℂ + ⟪b al.2, (zop p n ^ (al.1 : ℕ)) w⟫_ℂ with hσ
  set Ψ : H →L[ℂ] WithLp 2 (H × EV) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H EV).symm.toContinuousLinearMap ∘L ((T ^ (n + 1)).prod (lamOp T f n q))
  have hΨ : ∀ h, Ψ h = WithLp.toLp 2 ((T ^ (n + 1)) h, lamOp T f n q h) := fun h => rfl
  set D : Submodule ℂ (WithLp 2 (H × EV)) := (Hm e).map (Ψ : H →ₗ[ℂ] WithLp 2 (H × EV))
  set t : WithLp 2 (H × EV) := WithLp.toLp 2 (iota T x w, σ)
  have hwV : w ∈ Vm c e := hNV e hw
  have hιw : iota T x w ∈ Hm e := iota_mem S hx.mem hwV
  -- `t` lies in the closure of `D`
  have ht : t ∈ D.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    set v := y.fst
    set β := y.snd
    -- `T^{*(n+1)} v + Σ β_{a,l} T^{*a} f_l ∈ H_e^⊥`
    have hZ : (ContinuousLinearMap.adjoint T ^ (n + 1)) v +
        ∑ al : Fin (n + 1) × Fin q, β al • (ContinuousLinearMap.adjoint T ^ (al.1 : ℕ)) (f al.2) ∈ (Hm e)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have h0 := hy (Ψ u) ⟨u, hu, rfl⟩
      rw [WithLp.prod_inner_apply] at h0
      change ⟪(T ^ (n + 1)) u, v⟫_ℂ + ⟪lamOp T f n q u, β⟫_ℂ = 0 at h0
      rw [PiLp.inner_apply] at h0
      rw [inner_add_right, inner_sum, ← inner_pow_adjoint]
      have hsums : ∑ al : Fin (n + 1) × Fin q,
          ⟪u, β al • (ContinuousLinearMap.adjoint T ^ (al.1 : ℕ)) (f al.2)⟫_ℂ =
          ∑ al : Fin (n + 1) × Fin q, ⟪lamOp T f n q u al, β al⟫_ℂ := by
        refine Finset.sum_congr rfl fun al _ => ?_
        rw [inner_smul_right, ← inner_pow_adjoint, lamOp_apply, RCLike.inner_apply, inner_conj_symm, mul_comm]
      rw [hsums]
      exact h0
    obtain ⟨ve, hve, vp, hvp, hvsplit⟩ := Submodule.exists_add_mem_mem_orthogonal (K := Hm e) v
    have hZe : (ContinuousLinearMap.adjoint T ^ (n + 1)) ve +
        ∑ a ∈ Finset.range (n + 1), ∑ l : Fin q,
          (fun a l => if ha : a < n + 1 then β (⟨a, ha⟩, l) else 0) a l •
            (ContinuousLinearMap.adjoint T ^ a) (f l) ∈ (Hm e)ᗮ := by
      have hpow : (ContinuousLinearMap.adjoint T ^ (n + 1)) vp ∈ (Hm e)ᗮ := by
        have key : ∀ j : ℕ, (ContinuousLinearMap.adjoint T ^ j) vp ∈ (Hm e)ᗮ := by
          intro j
          induction j with
          | zero => simpa using hvp
          | succ j ihj =>
            rw [pow_succ', clm_mul_apply]
            exact adjoint_mem_orthogonal (GenPos.mem_lat S e).2 ihj
        exact key (n + 1)
      have hsum_eq : ∑ a ∈ Finset.range (n + 1), ∑ l : Fin q,
          (fun a l => if ha : a < n + 1 then β (⟨a, ha⟩, l) else 0) a l •
            (ContinuousLinearMap.adjoint T ^ a) (f l) =
          ∑ al : Fin (n + 1) × Fin q, β al • (ContinuousLinearMap.adjoint T ^ (al.1 : ℕ)) (f al.2) := by
        rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [a.isLt]
      rw [hsum_eq]
      have e4 : (ContinuousLinearMap.adjoint T ^ (n + 1)) ve +
          ∑ al : Fin (n + 1) × Fin q, β al • (ContinuousLinearMap.adjoint T ^ (al.1 : ℕ)) (f al.2) =
          ((ContinuousLinearMap.adjoint T ^ (n + 1)) v +
            ∑ al : Fin (n + 1) × Fin q, β al • (ContinuousLinearMap.adjoint T ^ (al.1 : ℕ)) (f al.2)) -
          (ContinuousLinearMap.adjoint T ^ (n + 1)) vp := by
        rw [hvsplit, map_add]; abel
      rw [e4]
      exact (Hm e)ᗮ.sub_mem hZ hpow
    obtain ⟨hve0, hβ0⟩ := sel_claim S hf e (n + 1) ve hve _ hZe
    have hβ' : ∀ al : Fin (n + 1) × Fin q, ¬ e ≤ d al.2 → β al = 0 := by
      intro al hel
      have := hβ0 al.1 al.1.isLt al.2 hel
      simpa [al.1.isLt] using this
    -- now `⟪y, t⟫ = 0`
    rw [WithLp.prod_inner_apply]
    have hv1 : ⟪y.fst, iota T x w⟫_ℂ = 0 := by
      change ⟪v, iota T x w⟫_ℂ = 0
      rw [hvsplit, hve0, zero_add]
      exact Submodule.inner_left_of_mem_orthogonal hιw hvp
    have hv2 : ⟪y.snd, σ⟫_ℂ = 0 := by
      change ⟪β, σ⟫_ℂ = 0
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun al _ => ?_
      by_cases hel : e ≤ d al.2
      · have hu : ua T x al.1 w ∈ Hm (d al.2) :=
          (GenPos.le_iff S _ _).mpr hel (ua_mem S hx.mem hwV _)
        have hz : (zop p n ^ (al.1 : ℕ)) w ∈ N (d al.2) := by
          have key : ∀ j : ℕ, (zop p n ^ j) w ∈ N e := by
            intro j
            induction j with
            | zero => simpa using hw
            | succ j ihj => rw [pow_succ', clm_mul_apply]; exact hNz e _ ihj
          exact hNmono hel (key _)
        have h1 : ⟪f al.2, ua T x al.1 w⟫_ℂ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hu (hf.mem al.2)
        have h2 : ⟪b al.2, (zop p n ^ (al.1 : ℕ)) w⟫_ℂ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hz (hb al.2)
        have hσal : σ al = ⟪f al.2, ua T x al.1 w⟫_ℂ + ⟪b al.2, (zop p n ^ (al.1 : ℕ)) w⟫_ℂ := rfl
        rw [hσal, h1, h2, add_zero, inner_zero_right]
      · rw [hβ' al hel, inner_zero_left]
    change ⟪y.fst, iota T x w⟫_ℂ + ⟪y.snd, σ⟫_ℂ = 0
    rw [hv1, hv2, add_zero]
  -- exactness of the second component: a right inverse of `Λ` on `H_e`
  set Λe : ↥(Hm e) →ₗ[ℂ] EV := (lamOp T f n q : H →ₗ[ℂ] EV) ∘ₗ (Hm e).subtype
  set R₂ := LinearMap.range Λe
  have hR₂cl : IsClosed (R₂ : Set EV) := Submodule.closed_of_finiteDimensional R₂
  have hσR : σ ∈ R₂ := by
    have hsnd : Continuous (fun y : WithLp 2 (H × EV) => y.snd) := (WithLp.sndL 2 ℂ H EV).continuous
    have hmem := map_mem_closure hsnd (show t ∈ closure (D : Set (WithLp 2 (H × EV))) by
      rw [← Submodule.topologicalClosure_coe]; exact ht) (t := (R₂ : Set EV)) (by
        rintro _ ⟨h, hh, rfl⟩
        exact ⟨⟨h, hh⟩, rfl⟩)
    rw [hR₂cl.closure_eq] at hmem
    exact hmem
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_rightInverse_of_surjective Λe.rangeRestrict (LinearMap.range_rangeRestrict Λe)
  set ρc : ↥R₂ →L[ℂ] ↥(Hm e) := LinearMap.toContinuousLinearMap ρ
  have hρc : ∀ v : ↥R₂, Λe (ρc v) = v := fun v => by
    have := congrArg (fun F => (F v : EV)) hρ
    simpa [ρc] using this
  set K := ‖(T ^ (n + 1) : H →L[ℂ] H)‖ * ‖ρc‖
  set δ := min (ε / 2) (ε / (2 * (K + 1)))
  have hK : 0 ≤ K := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  have htc : t ∈ closure (D : Set (WithLp 2 (H × EV))) := by
    rw [← Submodule.topologicalClosure_coe]; exact ht
  obtain ⟨u, ⟨h₁, hh₁, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp htc δ hδ
  rw [dist_eq_norm] at hdist
  have hfst : ‖iota T x w - (T ^ (n + 1)) h₁‖ < δ := by
    have := WithLp.norm_fst_le (x := t - Ψ h₁)
    rw [hΨ] at this
    exact lt_of_le_of_lt this hdist
  have hsnd : ‖σ - lamOp T f n q h₁‖ < δ := by
    have := WithLp.norm_snd_le (x := t - Ψ h₁)
    rw [hΨ] at this
    exact lt_of_le_of_lt this hdist
  -- correct `h₁` by `ρ (Λ h₁ - σ)`
  have hΛh₁ : lamOp T f n q h₁ ∈ R₂ := ⟨⟨h₁, hh₁⟩, rfl⟩
  set v₀ : ↥R₂ := ⟨lamOp T f n q h₁ - σ, R₂.sub_mem hΛh₁ hσR⟩
  set h : H := h₁ - (ρc v₀ : H)
  have hhe : h ∈ Hm e := (Hm e).sub_mem hh₁ (ρc v₀).2
  have hΛh : lamOp T f n q h = σ := by
    have h2 : lamOp T f n q (ρc v₀ : H) = lamOp T f n q h₁ - σ := by
      have := hρc v₀
      simpa [Λe] using this
    simp only [h, map_sub, h2, sub_sub_cancel]
  refine ⟨h, hhe, ?_, fun a l => ?_⟩
  · have hv₀ : ‖(v₀ : EV)‖ < δ := by
      rw [show (v₀ : EV) = lamOp T f n q h₁ - σ from rfl, norm_sub_rev]; exact hsnd
    have hbound : ‖(T ^ (n + 1)) (ρc v₀ : H)‖ ≤ K * ‖(v₀ : EV)‖ := by
      calc ‖(T ^ (n + 1)) (ρc v₀ : H)‖ ≤ ‖(T ^ (n + 1) : H →L[ℂ] H)‖ * ‖(ρc v₀ : H)‖ :=
            (T ^ (n + 1)).le_opNorm _
        _ ≤ ‖(T ^ (n + 1) : H →L[ℂ] H)‖ * (‖ρc‖ * ‖v₀‖) := by
            gcongr
            exact ρc.le_opNorm v₀
        _ = K * ‖(v₀ : EV)‖ := by rw [← mul_assoc]; rfl
    have hKδ : K * ‖(v₀ : EV)‖ ≤ ε / 2 := by
      have h3 : K * ‖(v₀ : EV)‖ ≤ (K + 1) * δ := by
        calc K * ‖(v₀ : EV)‖ ≤ (K + 1) * ‖(v₀ : EV)‖ := by
              gcongr; linarith
          _ ≤ (K + 1) * δ := by gcongr
      have h4 : (K + 1) * δ ≤ ε / 2 := by
        have : δ ≤ ε / (2 * (K + 1)) := min_le_right _ _
        calc (K + 1) * δ ≤ (K + 1) * (ε / (2 * (K + 1))) := by gcongr
          _ = ε / 2 := by field_simp
      linarith
    have e5 : iota T x w - (T ^ (n + 1)) h =
        (iota T x w - (T ^ (n + 1)) h₁) + (T ^ (n + 1)) (ρc v₀ : H) := by
      simp only [h, map_sub]; abel
    rw [e5]
    calc ‖(iota T x w - (T ^ (n + 1)) h₁) + (T ^ (n + 1)) (ρc v₀ : H)‖
        ≤ ‖iota T x w - (T ^ (n + 1)) h₁‖ + ‖(T ^ (n + 1)) (ρc v₀ : H)‖ := norm_add_le _ _
      _ < ε := by
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith
  · have := congrArg (fun z : EV => z (a, l)) hΛh
    simpa [lamOp_apply, hσ] using this

end Functor
end ISP
