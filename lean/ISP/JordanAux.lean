import ISP.Spec

/-!
# Auxiliary facts for Proposition 4.3 (Jordan blocks)

General facts used in the proof of `ISP.prop_jordan`, independent of the Jordan blocks themselves.
* Transitive operators: `Lat T = {0, H}` gives a dichotomy for closed invariant subspaces; a
  transitive operator on an infinite-dimensional space is injective, so `‖B^m‖ > 0` for all `m`.
* `inner_tendsto_zero_of_inf_eq_bot`: a substitute for the weak closedness of closed subspaces.
  If `L`, `M` are closed subspaces of a Hilbert space with `L ∩ M = 0`, `x_k ∈ L` is bounded and
  `x_k - y_k → 0` with `y_k ∈ M`, then `x_k → 0` weakly. This replaces the weak compactness argument
  of the paper.
* Binomial coefficients: `C(N, s) · N ≤ 2p · C(N, p)` for `s < p ≤ N/2`.
* `term_tendsto`: for `s < p`, `C(m_k+p, s) B^{m_k+p-s} w / (C(m_k+p, p) ‖B^{m_k}‖) → 0`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace JordanProof

/-! ### Generic facts about `Lat` and transitive operators -/

section LatFacts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem eq_bot_or_eq_top_of_transitive {T : H →L[ℂ] H} (hT : IsTransitive T)
    {M : Submodule ℂ H} (hM : M ∈ Lat T) : M = ⊥ ∨ M = ⊤ := by
  have hT' : Lat T = {⊥, ⊤} := hT
  have h : M ∈ ({⊥, ⊤} : Set (Submodule ℂ H)) := by
    rw [← hT']
    exact hM
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h

/-- The closure of an invariant subspace is a closed invariant subspace. -/
theorem topologicalClosure_mem_Lat' {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, T x ∈ M) : M.topologicalClosure ∈ Lat T := by
  refine ⟨M.isClosed_topologicalClosure, ?_⟩
  have h1 : M ≤ M.topologicalClosure.comap (T : H →ₗ[ℂ] H) := fun x hx =>
    M.le_topologicalClosure (hM x hx)
  have h2 : IsClosed ((M.topologicalClosure.comap (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    M.isClosed_topologicalClosure.preimage T.continuous
  exact fun x hx => M.topologicalClosure_minimal h1 h2 hx

theorem exists_ne_zero_of_not_finiteDimensional (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ v : H, v ≠ 0 := by
  by_contra hcon
  have hcon' : ∀ x : H, x = 0 := fun x => by
    by_contra hx
    exact hcon ⟨x, hx⟩
  apply hinf
  have htop : (⊤ : Submodule ℂ H) = ⊥ := (Submodule.eq_bot_iff ⊤).mpr fun x _ => hcon' x
  apply Module.finite_def.mpr
  rw [htop]
  exact Submodule.fg_bot

/-- A transitive operator on an infinite-dimensional space is injective (a nonzero vector of the
kernel would span a closed invariant line). -/
theorem injective_of_transitive {B : H →L[ℂ] H} (hB : IsTransitive B)
    (hinf : ¬ FiniteDimensional ℂ H) : Function.Injective B := by
  have key : ∀ x : H, B x = 0 → x = 0 := by
    intro x hx
    by_contra hx0
    have hL : (ℂ ∙ x) ∈ Lat B := by
      refine ⟨Submodule.closed_of_finiteDimensional _, fun y hy => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, hx, smul_zero]
      exact Submodule.zero_mem _
    rcases eq_bot_or_eq_top_of_transitive hB hL with h | h
    · exact hx0 (Submodule.span_singleton_eq_bot.mp h)
    · apply hinf
      apply Module.finite_def.mpr
      rw [← h]
      exact Submodule.fg_span_singleton x
  intro x y hxy
  have h := key (x - y) (by rw [map_sub, hxy, sub_self])
  exact sub_eq_zero.mp h

theorem pow_apply_ne_zero {B : H →L[ℂ] H} (hinj : Function.Injective B) {v : H} (hv : v ≠ 0) :
    ∀ m : ℕ, (B ^ m) v ≠ 0
  | 0 => by rw [pow_zero, one_apply_eq_self]; exact hv
  | m + 1 => by
      rw [pow_succ', mul_apply_eq_comp]
      intro h
      exact pow_apply_ne_zero hinj hv m (hinj (h.trans (map_zero B).symm))

theorem norm_pow_pos {B : H →L[ℂ] H} (hinj : Function.Injective B) {v : H} (hv : v ≠ 0)
    (m : ℕ) : 0 < ‖B ^ m‖ := by
  rw [norm_pos_iff]
  intro h
  apply pow_apply_ne_zero hinj hv m
  rw [h, zero_apply]

theorem pow_apply_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    {M : Submodule ℂ E} (hM : ∀ z ∈ M, T z ∈ M) : ∀ (r : ℕ) (z : E), z ∈ M → (T ^ r) z ∈ M
  | 0, z, hz => by rw [pow_zero, one_apply_eq_self]; exact hz
  | r + 1, z, hz => by
      rw [pow_succ', mul_apply_eq_comp]
      exact hM _ (pow_apply_mem T hM r z hz)

end LatFacts

/-! ### A substitute for the weak closedness of closed subspaces -/

section WeakSubstitute

/-- Let `L`, `M` be closed subspaces of a Hilbert space with `L ∩ M = 0`. If `x_k ∈ L` is bounded
and `x_k - y_k → 0` for some `y_k ∈ M`, then `⟨x_k, w⟩ → 0` for every `w`. (Indeed `L⊥ + M⊥` is
dense, and `⟨x_k, a + b⟩ = ⟨x_k - y_k, b⟩` for `a ∈ L⊥`, `b ∈ M⊥`.) -/
theorem inner_tendsto_zero_of_inf_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L M : Submodule ℂ E}
    (hL : IsClosed (L : Set E)) (hM : IsClosed (M : Set E)) (hLM : L ⊓ M = ⊥)
    {x y : ℕ → E} {R : ℝ} (hx : ∀ k, x k ∈ L) (hy : ∀ k, y k ∈ M) (hR : ∀ k, ‖x k‖ ≤ R)
    (hxy : Tendsto (fun k => x k - y k) atTop (𝓝 0)) (w : E) :
    Tendsto (fun k => ⟪x k, w⟫_ℂ) atTop (𝓝 0) := by
  have hLL : Lᗮᗮ = L := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, hL.submodule_topologicalClosure_eq]
  have hMM : Mᗮᗮ = M := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, hM.submodule_topologicalClosure_eq]
  have hV : (Lᗮ ⊔ Mᗮ)ᗮ = ⊥ := by
    rw [← Submodule.inf_orthogonal, hLL, hMM, hLM]
  have hdense : (Lᗮ ⊔ Mᗮ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hV
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hwcl : w ∈ closure ((Lᗮ ⊔ Mᗮ : Submodule ℂ E) : Set E) := by
    rw [← Submodule.topologicalClosure_coe, hdense]
    exact Submodule.mem_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (2 * (R + 1)) = ε :=
    ⟨ε / (2 * (R + 1)), by positivity, div_mul_cancel₀ ε (by positivity)⟩
  obtain ⟨v, hv, hwv⟩ := Metric.mem_closure_iff.mp hwcl δ₁ hδ₁
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨δ₂, hδ₂, hδ₂e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (2 * (‖b‖ + 1)) = ε :=
    ⟨ε / (2 * (‖b‖ + 1)), by positivity, div_mul_cancel₀ ε (by positivity)⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hxy δ₂ hδ₂
  refine ⟨N, fun k hk => ?_⟩
  have h1 : ⟪x k, a⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (hx k) ha
  have h2 : ⟪y k, b⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (hy k) hb
  have hdecomp : ⟪x k, w⟫_ℂ = ⟪x k, w - (a + b)⟫_ℂ + ⟪x k - y k, b⟫_ℂ := by
    rw [inner_sub_right, inner_add_right, inner_sub_left, h1, h2]
    ring
  have hk1 : ‖x k - y k‖ < δ₂ := by
    have h := hN k hk
    rwa [dist_zero_right] at h
  have hk2 : ‖w - (a + b)‖ < δ₁ := by
    rwa [dist_eq_norm] at hwv
  have e1 : ‖⟪x k, w - (a + b)⟫_ℂ‖ ≤ R * δ₁ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hR k) hk2.le (norm_nonneg _) hR0)
  have e2 : ‖⟪x k - y k, b⟫_ℂ‖ ≤ δ₂ * ‖b‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk1.le (norm_nonneg _))
  have e3 := norm_add_le ⟪x k, w - (a + b)⟫_ℂ ⟪x k - y k, b⟫_ℂ
  rw [dist_zero_right, hdecomp]
  nlinarith [norm_nonneg b]

end WeakSubstitute

/-! ### Binomial coefficients -/

section Binomial

theorem choose_le_choose_add (N r : ℕ) :
    ∀ d : ℕ, r + d ≤ N / 2 → N.choose r ≤ N.choose (r + d)
  | 0, _ => le_refl _
  | d + 1, h => by
      have h1 := choose_le_choose_add N r d (by omega)
      have h2 : N.choose (r + d) ≤ N.choose (r + d + 1) :=
        Nat.choose_le_succ_of_lt_half_left (by omega)
      rw [← Nat.add_assoc]
      exact h1.trans h2

/-- For `s < p ≤ N/2`: `C(N, s) · N ≤ 2p · C(N, p)`. -/
theorem choose_mul_le (N s p : ℕ) (hsp : s < p) (hpN : 2 * p ≤ N) :
    N.choose s * N ≤ 2 * p * N.choose p := by
  have h1 : N.choose s * (N - s) = N.choose (s + 1) * (s + 1) :=
    (Nat.choose_succ_right_eq N s).symm
  have h2 : N.choose (s + 1) ≤ N.choose p := by
    have h := choose_le_choose_add N (s + 1) (p - (s + 1)) (by omega)
    rwa [show s + 1 + (p - (s + 1)) = p by omega] at h
  have h3 : N ≤ 2 * (N - s) := by omega
  calc N.choose s * N ≤ N.choose s * (2 * (N - s)) := Nat.mul_le_mul le_rfl h3
    _ = 2 * (N.choose (s + 1) * (s + 1)) := by rw [← h1]; ring
    _ ≤ 2 * (N.choose p * p) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul h2 (by omega))
    _ = 2 * p * N.choose p := by ring

end Binomial

/-! ### The normalized lower-order terms tend to `0` -/

section Terms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For `s < p ≤ mk`:
`‖C(mk+p, s) B^{mk+p-s} w‖ / (C(mk+p, p) ‖B^{mk}‖) ≤ 2p/(mk+p) · ‖B‖^{p-s} ‖w‖`. -/
theorem term_bound (B : H →L[ℂ] H) {p s mk : ℕ} (hsp : s < p) (hpm : p ≤ mk)
    (hβ : 0 < ‖B ^ mk‖) {a : ℝ} (ha : a = (((mk + p).choose p : ℝ) * ‖B ^ mk‖)⁻¹) (w : H) :
    ‖(a : ℂ) • ((((mk + p).choose s : ℕ) : ℂ) • (B ^ (mk + p - s)) w)‖ ≤
      2 * p / ((mk + p : ℕ) : ℝ) * (‖B‖ ^ (p - s) * ‖w‖) := by
  have hN : (0 : ℝ) < ((mk + p : ℕ) : ℝ) := by
    have h : 0 < mk + p := by omega
    exact_mod_cast h
  have hC : (0 : ℝ) < ((mk + p).choose p : ℝ) := by
    have h : 0 < (mk + p).choose p := Nat.choose_pos (by omega)
    exact_mod_cast h
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hpow : ‖B ^ (mk + p - s)‖ ≤ ‖B‖ ^ (p - s) * ‖B ^ mk‖ := by
    have he : mk + p - s = (p - s) + mk := by omega
    rw [he, pow_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' B (by omega)) (norm_nonneg _))
  have hch : ((mk + p).choose s : ℝ) * ((mk + p : ℕ) : ℝ) ≤
      2 * p * ((mk + p).choose p : ℝ) := by
    have h := choose_mul_le (mk + p) s p hsp (by omega)
    exact_mod_cast h
  have h1 : ‖(a : ℂ) • ((((mk + p).choose s : ℕ) : ℂ) • (B ^ (mk + p - s)) w)‖ ≤
      a * (((mk + p).choose s : ℝ) * (‖B‖ ^ (p - s) * ‖B ^ mk‖ * ‖w‖)) := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ha0
    exact ((B ^ (mk + p - s)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  have h2 : a * (((mk + p).choose s : ℝ) * (‖B‖ ^ (p - s) * ‖B ^ mk‖ * ‖w‖)) =
      ((mk + p).choose s : ℝ) / ((mk + p).choose p : ℝ) * (‖B‖ ^ (p - s) * ‖w‖) := by
    rw [ha, mul_inv]
    have hβ' : ‖B ^ mk‖ * (‖B ^ mk‖)⁻¹ = 1 := mul_inv_cancel₀ hβ.ne'
    calc ((mk + p).choose p : ℝ)⁻¹ * (‖B ^ mk‖)⁻¹ *
          (((mk + p).choose s : ℝ) * (‖B‖ ^ (p - s) * ‖B ^ mk‖ * ‖w‖))
        = ((mk + p).choose s : ℝ) * ((mk + p).choose p : ℝ)⁻¹ * (‖B‖ ^ (p - s) * ‖w‖) *
            (‖B ^ mk‖ * (‖B ^ mk‖)⁻¹) := by ring
      _ = ((mk + p).choose s : ℝ) / ((mk + p).choose p : ℝ) * (‖B‖ ^ (p - s) * ‖w‖) := by
        rw [hβ', mul_one, div_eq_mul_inv]
  have h3 : ((mk + p).choose s : ℝ) / ((mk + p).choose p : ℝ) ≤
      2 * p / ((mk + p : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hC hN]
    linarith
  calc ‖(a : ℂ) • ((((mk + p).choose s : ℕ) : ℂ) • (B ^ (mk + p - s)) w)‖
      ≤ a * (((mk + p).choose s : ℝ) * (‖B‖ ^ (p - s) * ‖B ^ mk‖ * ‖w‖)) := h1
    _ = ((mk + p).choose s : ℝ) / ((mk + p).choose p : ℝ) * (‖B‖ ^ (p - s) * ‖w‖) := h2
    _ ≤ 2 * p / ((mk + p : ℕ) : ℝ) * (‖B‖ ^ (p - s) * ‖w‖) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)

/-- For `s < p`: `C(m_k+p, s) B^{m_k+p-s} w / (C(m_k+p, p) ‖B^{m_k}‖) → 0`. -/
theorem term_tendsto (B : H →L[ℂ] H) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hpos : ∀ k, 0 < ‖B ^ m k‖) {p s : ℕ} (hsp : s < p) (w : H) :
    Tendsto (fun k => (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
      ((((m k + p).choose s : ℕ) : ℂ) • (B ^ (m k + p - s)) w)) atTop (𝓝 0) := by
  have hmp : Tendsto (fun k => m k + p) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right (m k) p) hm
  have hb : Tendsto (fun k => 2 * (p : ℝ) / ((m k + p : ℕ) : ℝ) * (‖B‖ ^ (p - s) * ‖w‖))
      atTop (𝓝 0) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (2 * (p : ℝ))).comp hmp).mul_const
      (‖B‖ ^ (p - s) * ‖w‖)
    rw [zero_mul] at h
    exact h
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hm.eventually_ge_atTop p] with k hk
  exact term_bound B hsp hk (hpos k) rfl w

end Terms

end JordanProof

end ISP
