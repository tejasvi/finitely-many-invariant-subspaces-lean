import ISP.FunctorStep5

/-!
# Theorem 9.8 (`thm:functor`), Step 5 (continued)

* `vl_mem_R`: the vectors `(f_l, b_l, 0)` lie in `𝓡 = (ker Θ)^⊥`: they are orthogonal to every `FS N γ` by (R3), and
  by Step 4 at `m = 0` every element of `ker Θ` is a limit of such vectors (`[B, ι] ξ = 0` forces `ξ = 0`);
* `XM_le_orth`: the functional `⟪(f_l, b_l, 0), ·⟫` vanishes on `𝒳_{d_l}`;
* `mem_N_of_mem_XM`: for `s ∈ V_m`, `ι(s) ∈ 𝒳_m` implies `s ∈ N_m`;
* `S_jR`, `S_iotaR`, `S_mem_XM`: `S (jR h) = jR (T h)`, `S (ι(s)) = ι(z s) + jR (u(s))`, and `S 𝒳_m ⊆ 𝒳_m`;
* `iotaR_injective`.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace
open Filter Topology

namespace Pre
namespace Seq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]
variable {P : Pre H M} (Q : P.Seq)

variable (P) in
/-- `(f_l, b_l, 0) ∈ E`. -/
noncomputable def vl (l : Fin P.q) : E (P := P) :=
  WithLp.toLp 2 (WithLp.toLp 2 (P.f l, P.b l), (0 : L2 (Idx P)))

theorem inner_fb_gvec (l : Fin P.q) (k : ℕ) (ja : Idx P) :
    ⟪(WithLp.toLp 2 (P.f l, P.b l) : P.E0), P.gvec (Q.h k) ja.1 ja.2⟫_ℂ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪P.f l, (P.T ^ (ja.2 : ℕ)) (Q.h k ja.1) - ua P.T P.x ja.2 (P.w ja.1)⟫_ℂ +
    ⟪P.b l, -((zop P.p P.n ^ (ja.2 : ℕ)) (P.w ja.1))⟫_ℂ = 0
  rw [inner_sub_right, inner_neg_right, Q.R3 k ja.1 ja.2 l]
  ring

theorem inner_vl_FS (l : Fin P.q) (N : ℕ) (γ : L2 (Idx P)) : ⟪vl P l, Q.FS N γ⟫_ℂ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪(WithLp.toLp 2 (P.f l, P.b l) : P.E0), (Q.FS N γ).fst⟫_ℂ + ⟪(0 : L2 (Idx P)), (Q.FS N γ).snd⟫_ℂ = 0
  rw [inner_zero_left, add_zero, FS_fst, inner_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun ja _ => ?_
  rw [inner_smul_right, Q.inner_fb_gvec, mul_zero]

/-- `(f_l, b_l, 0) ∈ 𝓡`. -/
theorem vl_mem_R (l : Fin P.q) : vl P l ∈ Q.R := by
  rw [R, Submodule.mem_orthogonal]
  intro u hu
  have hu0 : Q.theta u = 0 := hu
  have hθ : Q.theta u ∈ P.Hm ⊥ := by rw [hu0]; exact Submodule.zero_mem _
  have key : ∀ ε > 0, ‖⟪u, vl P l⟫_ℂ‖ ≤ ε * ‖vl P l‖ := by
    intro ε hε
    obtain ⟨N, ξ', hξ', hN⟩ := Q.density ⊥ u hθ hε
    rw [GenPos.hm_bot P.base, Submodule.mem_bot] at hξ'
    have h0 := P.brk_eq_zero hξ'
    rw [h0] at hN
    have hFS : ⟪Q.FS N u.snd, vl P l⟫_ℂ = 0 := by
      rw [← inner_conj_symm, Q.inner_vl_FS, map_zero]
    have hz : (WithLp.toLp 2 ((0 : P.E0), (0 : L2 (Idx P))) : E (P := P)) = 0 := rfl
    have e1 : ⟪u, vl P l⟫_ℂ =
        ⟪u - (WithLp.toLp 2 ((0 : P.E0), (0 : L2 (Idx P))) + Q.FS N u.snd), vl P l⟫_ℂ := by
      rw [hz, zero_add, inner_sub_left, hFS, sub_zero]
    rw [e1]
    calc ‖⟪u - (WithLp.toLp 2 ((0 : P.E0), (0 : L2 (Idx P))) + Q.FS N u.snd), vl P l⟫_ℂ‖
        ≤ ‖u - (WithLp.toLp 2 ((0 : P.E0), (0 : L2 (Idx P))) + Q.FS N u.snd)‖ * ‖vl P l‖ :=
          norm_inner_le_norm _ _
      _ ≤ ε * ‖vl P l‖ := by gcongr
  by_contra hne
  have ha : 0 < ‖⟪u, vl P l⟫_ℂ‖ := norm_pos_iff.mpr hne
  have hv := norm_nonneg (vl P l)
  have h1 := key (‖⟪u, vl P l⟫_ℂ‖ / (2 * (‖vl P l‖ + 1))) (by positivity)
  have h2 : ‖⟪u, vl P l⟫_ℂ‖ / (2 * (‖vl P l‖ + 1)) * ‖vl P l‖ < ‖⟪u, vl P l⟫_ℂ‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `(f_l, b_l, 0)` as an element of `𝓡`. -/
noncomputable def vlR (l : Fin P.q) : ↥Q.R := ⟨vl P l, Q.vl_mem_R l⟩

/-- The functional `⟪(f_l, b_l, 0), ·⟫` vanishes on `𝒳_{d_l}`. -/
theorem XM_le_orth (l : Fin P.q) {m : M} (hl : P.d l = m) : Q.XM m ≤ (ℂ ∙ Q.vlR l)ᗮ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  rintro y ⟨h, hh, hy⟩
  have hy' : (P.T ^ (P.n + 1)) h = Q.X y := hy
  have hyj : y = Q.jR h := Q.X_injective (by rw [X_jR]; exact hy'.symm)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hyj]
  change ⟪Q.vlR l, Q.R.orthogonalProjectionOnto (P.incH h)⟫_ℂ = 0
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪vl P l, P.incH h⟫_ℂ = 0
  rw [vl, incH_apply, WithLp.prod_inner_apply]
  change ⟪(WithLp.toLp 2 (P.f l, P.b l) : P.E0), WithLp.toLp 2 (h, (0 : Vsp P.p P.n))⟫_ℂ +
    ⟪(0 : L2 (Idx P)), (0 : L2 (Idx P))⟫_ℂ = 0
  rw [WithLp.prod_inner_apply, inner_zero_right, add_zero, inner_zero_left, add_zero]
  change ⟪P.f l, h⟫_ℂ = 0
  have hf := P.hf.mem l
  rw [hl] at hf
  exact Submodule.inner_left_of_mem_orthogonal hh hf

/-- For `s ∈ V_m`, `ι(s) ∈ 𝒳_m` implies `s ∈ N_m`. -/
theorem mem_N_of_mem_XM {m : M} {s : Vsp P.p P.n} (hs : s ∈ Vm P.c m) (hX : Q.iotaR s ∈ Q.XM m) :
    s ∈ P.N m := by
  -- `⟪b_l, s⟫ = 0` whenever `d_l = m`
  have hb : ∀ l, P.d l = m → ⟪P.b l, s⟫_ℂ = 0 := by
    intro l hl
    have h1 := Q.XM_le_orth l hl hX
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h1
    change ⟪Q.vlR l, Q.R.orthogonalProjectionOnto (P.incV s)⟫_ℂ = 0 at h1
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h1
    change ⟪vl P l, P.incV s⟫_ℂ = 0 at h1
    rw [vl, incV_apply, WithLp.prod_inner_apply] at h1
    change ⟪(WithLp.toLp 2 (P.f l, P.b l) : P.E0), WithLp.toLp 2 ((0 : H), s)⟫_ℂ +
      ⟪(0 : L2 (Idx P)), (0 : L2 (Idx P))⟫_ℂ = 0 at h1
    rw [WithLp.prod_inner_apply, inner_zero_right, zero_add, inner_zero_left, add_zero] at h1
    exact h1
  -- `V_m ⊖ N_m ⊆ s^⊥`
  have hspan : Submodule.span ℂ (P.b '' {l | P.d l = m}) ≤ (ℂ ∙ s)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [← inner_conj_symm, hb l hl, map_zero]
  obtain ⟨s₁, hs₁, s₂, hs₂, hsplit⟩ := Submodule.exists_add_mem_mem_orthogonal (K := P.N m) s
  have hs₂V : s₂ ∈ Vm P.c m := by
    have : s₂ = s - s₁ := by rw [hsplit]; abel
    rw [this]
    exact (Vm P.c m).sub_mem hs (P.N_le m hs₁)
  have hs₂perp : s₂ ∈ (ℂ ∙ s)ᗮ := hspan (P.b_span m ⟨hs₂V, hs₂⟩)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hs₂perp
  have h12 : ⟪s₁, s₂⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hs₁ hs₂
  have h22 : ⟪s₂, s₂⟫_ℂ = 0 := by
    rw [hsplit, inner_add_left, h12, zero_add] at hs₂perp
    exact hs₂perp
  have hs₂0 : s₂ = 0 := inner_self_eq_zero.mp h22
  rw [hsplit, hs₂0, add_zero]
  exact hs₁

theorem T_B (v : H) : P.T (P.B v) = P.B (P.T v) := by
  have := congrArg (fun F : H →L[ℂ] H => F v) (Commute.self_pow P.T (P.n + 1)).eq
  simpa only [clm_mul_apply, B] using this

/-- `S (jR h) = jR (T h)`. -/
theorem S_jR (h : H) : Q.S (Q.jR h) = Q.jR (P.T h) := by
  apply Q.X_injective
  rw [X_S, X_jR, X_jR, T_B]

/-- `S (ι(s)) = ι(z s) + jR (u(s))`. -/
theorem S_iotaR (s : Vsp P.p P.n) : Q.S (Q.iotaR s) = Q.iotaR (zop P.p P.n s) + Q.jR (uop P.x s) := by
  apply Q.X_injective
  rw [X_S, map_add, X_iotaR, X_iotaR, X_jR, T_iota]
  rfl

/-- `S 𝒳_m ⊆ 𝒳_m`. -/
theorem XM_le_comap_S (m : M) : Q.XM m ≤ (Q.XM m).comap (Q.S : ↥Q.R →ₗ[ℂ] ↥Q.R) := by
  refine Submodule.topologicalClosure_minimal _ ?_ ((Q.isClosed_XM m).preimage Q.S.continuous)
  rintro y ⟨h, hh, hy⟩
  have hy' : (P.T ^ (P.n + 1)) h = Q.X y := hy
  have hyj : y = Q.jR h := Q.X_injective (by rw [X_jR]; exact hy'.symm)
  show Q.S y ∈ Q.XM m
  rw [hyj, S_jR]
  exact Q.jR_mem_XM ((GenPos.mem_lat P.base m).2 h hh)

theorem S_mem_XM {m : M} {y : ↥Q.R} (hy : y ∈ Q.XM m) : Q.S y ∈ Q.XM m := Q.XM_le_comap_S m hy

theorem iotaR_injective : Function.Injective Q.iotaR := by
  refine (injective_iff_map_eq_zero Q.iotaR).mpr fun s hs => ?_
  have hι : iota P.T P.x s = 0 := by rw [← X_iotaR, hs, map_zero]
  have hmem : iota P.T P.x s ∈ LinearMap.range ((P.T ^ (P.n + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔ P.Hm ⊥ := by
    rw [hι]; exact Submodule.zero_mem _
  have hV := gen P.base P.hx hmem
  ext ⟨i, a⟩
  exact hV i a (fun h => P.c_ne i (le_bot_iff.mp h))

end Seq
end Pre

end Functor
end ISP
