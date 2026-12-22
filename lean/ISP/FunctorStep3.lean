import ISP.FunctorSynth
import ISP.StrongLimA

/-!
# Theorem 9.8 (`thm:functor`), Step 3: the space `𝓡`

`Pre H M` collects the data of Steps 1 and 2: `T` in general position for `m ↦ H_m` (`GPBase`, `InGenPos`; `T` is
not assumed quasinilpotent here),
generators `X_i` at `c_i ≠ 0` (`i < p`), the paper's `r` as `n + 1`, submodules `N_m ⊆ V_m` (`z`-invariant and
monotone), the `x_i` of Step 1, pairs `(d_l, b_l)` with `b_l ⊥ N_{d_l}` spanning each `V_m ⊖ N_m`, the `f_l` of
Step 2, and pairs `(m_j, w_j)` (`j : J`) with `w_j ∈ N_{m_j}` spanning each `N_m`.

`Seq P` is the recursion of Step 3 (sequence index `k ≥ 0` in place of the paper's `n ≥ 1`): numbers `t_k ≥ k + 1`,
nondecreasing, and vectors `h_{kj} ∈ H_{m_j}` with (R1) `‖(G_{m,t_k} - Q_m) g_{j,a,k'}‖ ≤ 4^{-k}` for `k' < k`,
(R2) `‖T^a ω_{kj}‖ ≤ 4^{-k} t_k^{-1/2}`, `ω_{kj} = ι(w_j) - B h_{kj}`, and (R3) `⟪f_l, T^a h_{kj}⟫ = σ_{j,a,l}`
(the second half of the paper's display `eq:R2`; the paper has no label (R3)).
`exists_seq` constructs it (pitfall of the paper's remark: `t_k` is chosen after the `h_{k'j}`, `k' < k`, and
`h_{kj}` after `t_k`).

The construction from `P` and `Q : Seq P` is in `ISP/FunctorStep3b.lean` and `ISP/FunctorStep3c.lean`:
`E = (H ⊕ V) ⊕ ⊕_{(j,a)} ℓ²(ℕ)`,
`Θ(h, s, γ) = B h + ι(s) + Σ_{j,a,k} γ_{j,a,k} 2^k T^a ω_{kj}`, `𝓡 = (ker Θ)^⊥` with `X = Θ|_𝓡` (the paper's
`ran Θ` with the quotient norm), and `S = P_𝓡 Φ|_𝓡` where `Θ Φ = T Θ` (`theta_phi`). Then `X` is injective,
`X S = T X`, `ran B ⊆ ran X`, and `S` is quasinilpotent if `T` is.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace

/-- The data of Steps 1 and 2. -/
structure Pre (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Type*) [Lattice M] [BoundedOrder M] [Fintype M] where
  T : H →L[ℂ] H
  Hm : M → Submodule ℂ H
  base : GPBase T Hm
  gp : InGenPos T Hm
  p : ℕ
  n : ℕ
  c : Fin p → M
  c_ne : ∀ i, c i ≠ ⊥
  N : M → Submodule ℂ (Vsp p n)
  N_le : ∀ m, N m ≤ Vm c m
  N_z : ∀ m, ∀ s ∈ N m, zop p n s ∈ N m
  N_mono : Monotone N
  x : ℕ → H
  hx : IsGens T Hm c x
  q : ℕ
  d : Fin q → M
  b : Fin q → Vsp p n
  b_perp : ∀ l, b l ∈ (N (d l))ᗮ
  b_span : ∀ m, Vm c m ⊓ (N m)ᗮ ≤ Submodule.span ℂ (b '' {l | d l = m})
  f : ℕ → H
  hf : IsFuncs T Hm d f
  J : Type
  [J_fin : Fintype J]
  [J_dec : DecidableEq J]
  mrel : J → M
  w : J → Vsp p n
  w_mem : ∀ j, w j ∈ N (mrel j)
  w_span : ∀ m, N m ≤ Submodule.span ℂ (w '' {j | mrel j = m})

attribute [instance] Pre.J_fin Pre.J_dec

namespace Pre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]
variable (P : Pre H M)

/-- `B = T^r`. -/
noncomputable def B : H →L[ℂ] H := P.T ^ (P.n + 1)

/-- `H ⊕ V`. -/
abbrev E0 : Type _ := WithLp 2 (H × Vsp P.p P.n)

/-- `[B, ι] : (h, s) ↦ B h + ι(s)`. -/
noncomputable def brk : P.E0 →L[ℂ] H :=
  P.B ∘L WithLp.fstL 2 ℂ H (Vsp P.p P.n) + iota P.T P.x ∘L WithLp.sndL 2 ℂ H (Vsp P.p P.n)

theorem brk_apply (ξ : P.E0) : P.brk ξ = P.B ξ.fst + iota P.T P.x ξ.snd := by
  simp [brk]

/-- `Λ_m = (I - P_m) [B, ι]`. -/
noncomputable def Lam (m : M) : P.E0 →L[ℂ] H := (P.Hm m)ᗮ.starProjection ∘L P.brk

/-- `g_{j,a} = (T^a h_j - u_a(w_j), -z^a w_j)` for vectors `h_j`. -/
noncomputable def gvec (h : P.J → H) (j : P.J) (a : ℕ) : P.E0 :=
  WithLp.toLp 2 ((P.T ^ a) (h j) - ua P.T P.x a (P.w j), -((zop P.p P.n ^ a) (P.w j)))

theorem T_pow_B (a : ℕ) (v : H) : (P.T ^ a) (P.B v) = P.B ((P.T ^ a) v) := by
  have := congrArg (fun F : H →L[ℂ] H => F v) (Commute.pow_pow_self P.T a (P.n + 1)).eq
  simpa only [clm_mul_apply, B] using this

/-- `[B, ι] g_{j,a} = -T^a (ι(w_j) - B h_j)`. -/
theorem brk_gvec (h : P.J → H) (j : P.J) (a : ℕ) :
    P.brk (P.gvec h j a) = -((P.T ^ a) (iota P.T P.x (P.w j) - P.B (h j))) := by
  have e1 : (P.gvec h j a).fst = (P.T ^ a) (h j) - ua P.T P.x a (P.w j) := rfl
  have e2 : (P.gvec h j a).snd = -((zop P.p P.n ^ a) (P.w j)) := rfl
  rw [brk_apply, e1, e2]
  simp only [map_sub, map_neg]
  rw [T_pow_B, Tiota]
  simp only [B]
  abel

/-- The recursion of Step 3. -/
structure Seq where
  t : ℕ → ℝ
  h : ℕ → P.J → H
  t_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ t k
  t_mono : Monotone t
  h_mem : ∀ k j, h k j ∈ P.Hm (P.mrel j)
  R1 : ∀ k k', k' < k → ∀ (m : M) (j : P.J) (a : Fin (P.n + 1)),
    ‖strongLimG (P.Lam m) (t k) (P.gvec (h k') j a) -
      (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (P.gvec (h k') j a)‖ ≤ (1 / 4 : ℝ) ^ k
  R2 : ∀ k j (a : Fin (P.n + 1)),
    ‖(P.T ^ (a : ℕ)) (iota P.T P.x (P.w j) - P.B (h k j))‖ ≤ (1 / 4 : ℝ) ^ k / Real.sqrt (t k)
  R3 : ∀ k j (a : Fin (P.n + 1)) (l : Fin P.q),
    ⟪P.f l, (P.T ^ (a : ℕ)) (h k j)⟫_ℂ =
      ⟪P.f l, ua P.T P.x a (P.w j)⟫_ℂ + ⟪P.b l, (zop P.p P.n ^ (a : ℕ)) (P.w j)⟫_ℂ

/-- The recursion of Step 3 can be carried out. -/
theorem exists_seq : Nonempty P.Seq := by
  classical
  -- the bound on `‖T^a‖`, `a ≤ n`
  set C : ℝ := (∑ a : Fin (P.n + 1), ‖(P.T ^ (a : ℕ) : H →L[ℂ] H)‖) + 1 with hC
  have hCpos : 0 < C := by positivity
  have hTa : ∀ a : Fin (P.n + 1), ‖(P.T ^ (a : ℕ) : H →L[ℂ] H)‖ ≤ C := fun a => by
    have := Finset.single_le_sum (f := fun a : Fin (P.n + 1) => ‖(P.T ^ (a : ℕ) : H →L[ℂ] H)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    linarith
  let Pk : ℕ → (ℕ → ℝ × (P.J → H)) → ℝ × (P.J → H) → Prop := fun k prev th =>
    (k : ℝ) + 1 ≤ th.1 ∧ (∀ k' < k, (prev k').1 ≤ th.1) ∧
    (∀ k' < k, ∀ (m : M) (j : P.J) (a : Fin (P.n + 1)),
      ‖strongLimG (P.Lam m) th.1 (P.gvec (prev k').2 j a) -
        (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (P.gvec (prev k').2 j a)‖ ≤
          (1 / 4 : ℝ) ^ k) ∧
    ∀ j, th.2 j ∈ P.Hm (P.mrel j) ∧
      (∀ a : Fin (P.n + 1), ‖(P.T ^ (a : ℕ)) (iota P.T P.x (P.w j) - P.B (th.2 j))‖ ≤
        (1 / 4 : ℝ) ^ k / Real.sqrt th.1) ∧
      ∀ (a : Fin (P.n + 1)) (l : Fin P.q), ⟪P.f l, (P.T ^ (a : ℕ)) (th.2 j)⟫_ℂ =
        ⟪P.f l, ua P.T P.x a (P.w j)⟫_ℂ + ⟪P.b l, (zop P.p P.n ^ (a : ℕ)) (P.w j)⟫_ℂ
  have hdep : ∀ k (F G : ℕ → ℝ × (P.J → H)) th, (∀ k' < k, F k' = G k') → Pk k F th → Pk k G th := by
    intro k F G th hFG hP
    obtain ⟨h1, h2, h3, h4⟩ := hP
    refine ⟨h1, fun k' hk' => ?_, fun k' hk' => ?_, h4⟩
    · rw [← hFG k' hk']; exact h2 k' hk'
    · rw [← hFG k' hk']; exact h3 k' hk'
  have hex : ∀ k (F : ℕ → ℝ × (P.J → H)), ∃ th, Pk k F th := by
    intro k F
    -- choose `t`
    have hev1 : ∀ᶠ t : ℝ in Filter.atTop, ∀ (k' : Fin k) (m : M) (j : P.J) (a : Fin (P.n + 1)),
        ‖strongLimG (P.Lam m) t (P.gvec (F k').2 j a) -
          (LinearMap.ker (P.Lam m : P.E0 →ₗ[ℂ] H))ᗮ.starProjection (P.gvec (F k').2 j a)‖ ≤
            (1 / 4 : ℝ) ^ k := by
      simp only [Filter.eventually_all]
      intro k' m j a
      have ht := (strong_lim P.E0 H (P.Lam m)).2.1 (P.gvec (F k').2 j a)
      have := (tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually
        (ge_mem_nhds (show (0 : ℝ) < (1 / 4 : ℝ) ^ k by positivity))
      exact this
    have hev2 : ∀ᶠ t : ℝ in Filter.atTop, ((k : ℝ) + 1 ≤ t ∧ ∀ k' : Fin k, (F k').1 ≤ t) := by
      refine (Filter.eventually_ge_atTop _).and ?_
      simp only [Filter.eventually_all]
      intro k'
      exact Filter.eventually_ge_atTop _
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev1.and hev2).exists
    have htpos : 0 < t := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    -- choose the `h_j`
    set ε := (1 / 4 : ℝ) ^ k / Real.sqrt t / C with hε
    have hCne : C ≠ 0 := hCpos.ne'
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
    have hεpos : 0 < ε := by positivity
    have hsel : ∀ j, ∃ hj ∈ P.Hm (P.mrel j), ‖iota P.T P.x (P.w j) - (P.T ^ (P.n + 1)) hj‖ < ε ∧
        ∀ (a : Fin (P.n + 1)) (l : Fin P.q), ⟪P.f l, (P.T ^ (a : ℕ)) hj⟫_ℂ =
          ⟪P.f l, ua P.T P.x a (P.w j)⟫_ℂ + ⟪P.b l, (zop P.p P.n ^ (a : ℕ)) (P.w j)⟫_ℂ :=
      fun j => sel P.base P.hx P.hf P.N P.N_le P.N_z P.N_mono P.b_perp (P.mrel j) (P.w_mem j) hεpos
    choose hv hvmem hvnorm hvR3 using hsel
    refine ⟨(t, hv), ht2, fun k' hk' => ht3 ⟨k', hk'⟩, fun k' hk' m j a => ht1 ⟨k', hk'⟩ m j a,
      fun j => ⟨hvmem j, fun a => ?_, hvR3 j⟩⟩
    calc ‖(P.T ^ (a : ℕ)) (iota P.T P.x (P.w j) - P.B (hv j))‖
        ≤ ‖(P.T ^ (a : ℕ) : H →L[ℂ] H)‖ * ‖iota P.T P.x (P.w j) - P.B (hv j)‖ := (P.T ^ (a : ℕ)).le_opNorm _
      _ ≤ C * ε := by
          gcongr
          · exact hTa a
          · exact (hvnorm j).le
      _ = (1 / 4 : ℝ) ^ k / Real.sqrt (t, hv).1 := by
          show C * ε = (1 / 4 : ℝ) ^ k / Real.sqrt t
          rw [hε]; field_simp
  obtain ⟨F, hF⟩ := exists_seq_dep Pk hdep hex
  refine ⟨⟨fun k => (F k).1, fun k => (F k).2, fun k => (hF k).1, ?_, fun k j => ((hF k).2.2.2 j).1,
    fun k k' hk' m j a => (hF k).2.2.1 k' hk' m j a, fun k j a => ((hF k).2.2.2 j).2.1 a,
    fun k j a l => ((hF k).2.2.2 j).2.2 a l⟩⟩
  intro k k' hkk'
  rcases hkk'.lt_or_eq with hlt | rfl
  · exact (hF k').2.1 k hlt
  · exact le_rfl

end Pre

end Functor
end ISP
