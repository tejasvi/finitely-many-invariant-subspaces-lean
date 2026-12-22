import ISP.JordanCoord

/-!
# Proposition 4.3: the invariant subspaces of the Jordan blocks `𝒥_n(B)`

Let `B` be a transitive operator on an infinite-dimensional Hilbert space `H` with persistent
powers: `|⟨B^{m_k} ξ, ζ⟩| ≥ c ‖B^{m_k}‖` along `m_k → ∞`. Then the closed invariant subspaces of
`𝒥_n(B) = B ⊗ I + I ⊗ J_n` on `H^n` are exactly the subspaces `H^{(k)}`, `0 ≤ k ≤ n`.

The proof is a variant of the proof in the paper which avoids weak compactness (and does not use
separability).
* For `M ∈ Lat 𝒥_{n+1}(B)` the set `{x | (x, 0, …, 0) ∈ M}` is a closed `B`-invariant subspace, so
  either `M ⊇ H^{(1)}` or `M ∩ H^{(1)} = 0`.
* If `M ⊇ H^{(1)}`, then `M` is the preimage of a closed `𝒥_n(B)`-invariant subspace of the last `n`
  coordinates, and induction on `n` applies.
* If `M ∩ H^{(1)} = 0`, then `M = 0`. Suppose that all vectors of `M` vanish in the coordinates
  `> p`. The `p`-th coordinates of the vectors of `M` form a `B`-invariant subspace; if it is not
  `0`, it is dense, and we pick `z ∈ M` whose `p`-th coordinate `v` is close to `ξ`. By the binomial
  expansion of `𝒥^m z`, the vectors `𝒥^{m_k+p} z / (C(m_k+p, p) ‖B^{m_k}‖) ∈ M` are asymptotic to
  `(B^{m_k} v / ‖B^{m_k}‖, 0, …, 0) ∈ H^{(1)}`. As `H^{(1)}⊥ + M⊥` is dense (its orthogonal
  complement is `H^{(1)} ∩ M = 0`), this forces `⟨B^{m_k} v, ζ⟩ / ‖B^{m_k}‖ → 0`, contradicting
  persistence. Hence all vectors of `M` vanish in the coordinates `≥ p`, and downward induction
  gives `M = 0`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

universe u

namespace JordanProof

section Main

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Main step: let `M ∈ Lat 𝒥_{n+1}(B)` meet `H^{(1)}` trivially, and let all vectors of `M` vanish
in the coordinates `> p`. Then they also vanish in the coordinate `p`. -/
theorem step_lemma (B : H →L[ℂ] H) (hB : IsTransitive B) (m : ℕ → ℕ) (ξ ζ : H) (c : ℝ)
    (hm : Tendsto m atTop atTop) (hζ : ‖ζ‖ = 1) (hc : 0 < c)
    (hpers : ∀ k, c * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖) (hpos : ∀ k, 0 < ‖B ^ m k‖)
    (n : ℕ) (M : Submodule ℂ (PiLp 2 (fun _ : Fin (n + 1) => H)))
    (hMc : IsClosed (M : Set (PiLp 2 (fun _ : Fin (n + 1) => H))))
    (hMi : ∀ z ∈ M, jordanOp B (n + 1) z ∈ M)
    (hM1 : ∀ x : H, single0 n x ∈ M → x = 0)
    (p : ℕ) (hz : ∀ z ∈ M, ∀ j, p < j → pad z j = 0) :
    ∀ z ∈ M, pad z p = 0 := by
  intro z0 hz0M
  by_contra hz0p
  -- the `p`-th coordinates of `M` form a dense subspace
  have hSinv : ∀ x ∈ M.map (padL (n + 1) p), B x ∈ M.map (padL (n + 1) p) := by
    intro x hx
    obtain ⟨w, hwM, rfl⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr ⟨jordanOp B (n + 1) w, hMi w hwM, ?_⟩
    show pad (jordanOp B (n + 1) w) p = B (pad w p)
    rw [pad_jordanOp, hz w hwM (p + 1) (Nat.lt_succ_self p), add_zero]
  have hdense : Dense ((M.map (padL (n + 1) p) : Submodule ℂ H) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    rcases eq_bot_or_eq_top_of_transitive hB (topologicalClosure_mem_Lat' hSinv) with h | h
    · exfalso
      apply hz0p
      have h1 : pad z0 p ∈ (M.map (padL (n + 1) p)).topologicalClosure :=
        (M.map (padL (n + 1) p)).le_topologicalClosure (Submodule.mem_map.mpr ⟨z0, hz0M, rfl⟩)
      rw [h, Submodule.mem_bot] at h1
      exact h1
    · exact h
  obtain ⟨x0, hx0S, hξx0⟩ := hdense.exists_dist_lt ξ (half_pos hc)
  obtain ⟨z, hzM, hzx0⟩ := Submodule.mem_map.mp hx0S
  have hzp : pad z p = x0 := hzx0
  rw [← hzp] at hξx0
  -- the two sequences
  have hconv := x_sub_y_tendsto B n z p m hm hpos (hz z hzM)
  have hL : IsClosed (jordanSub H (n + 1) 1 : Set (PiLp 2 (fun _ : Fin (n + 1) => H))) :=
    isClosed_jordanSub (n + 1) 1
  have hLM : jordanSub H (n + 1) 1 ⊓ M = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf] at hw
    have hw1 : w = single0 n (pad w 0) := eq_single0_of_mem hw.1
    have hw2 : single0 n (pad w 0) ∈ M := by
      rw [← hw1]
      exact hw.2
    rw [hw1, hM1 _ hw2, map_zero]
  have hxL : ∀ k, single0 n ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p)) ∈
      jordanSub H (n + 1) 1 := fun k => single0_mem n _
  have hyM : ∀ k, (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
      (jordanOp B (n + 1) ^ (m k + p)) z ∈ M :=
    fun k => M.smul_mem _ (pow_apply_mem (jordanOp B (n + 1)) hMi (m k + p) z hzM)
  have hU : ∀ k, ‖(((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p)‖ ≤ ‖pad z p‖ := by
    intro k
    have hb := hpos k
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    calc (‖B ^ m k‖)⁻¹ * ‖(B ^ m k) (pad z p)‖
        ≤ (‖B ^ m k‖)⁻¹ * (‖B ^ m k‖ * ‖pad z p‖) :=
          mul_le_mul_of_nonneg_left ((B ^ m k).le_opNorm _) (inv_nonneg.mpr hb.le)
      _ = ‖pad z p‖ := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have hR : ∀ k, ‖single0 n ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p))‖ ≤
      ‖single0 (H := H) n‖ * ‖pad z p‖ := by
    intro k
    exact ((single0 n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hU k) (norm_nonneg _))
  have hlim0 := inner_tendsto_zero_of_inf_eq_bot hL hMc hLM hxL hyM hR hconv (single0 n ζ)
  simp only [inner_single0] at hlim0
  -- the persistence lower bound
  have hlow : ∀ k, c / 2 ≤ ‖⟪(((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p), ζ⟫_ℂ‖ := by
    intro k
    have hb := hpos k
    have hnorm : ‖ξ - pad z p‖ < c / 2 := by rwa [dist_eq_norm] at hξx0
    have e1 : ⟪(B ^ m k) ξ, ζ⟫_ℂ =
        ⟪(B ^ m k) (pad z p), ζ⟫_ℂ + ⟪(B ^ m k) (ξ - pad z p), ζ⟫_ℂ := by
      rw [map_sub, inner_sub_left]
      ring
    have e2 : ‖⟪(B ^ m k) (ξ - pad z p), ζ⟫_ℂ‖ ≤ ‖B ^ m k‖ * (c / 2) := by
      calc ‖⟪(B ^ m k) (ξ - pad z p), ζ⟫_ℂ‖ ≤ ‖(B ^ m k) (ξ - pad z p)‖ * ‖ζ‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖B ^ m k‖ * ‖ξ - pad z p‖ := by
            rw [hζ, mul_one]
            exact (B ^ m k).le_opNorm _
        _ ≤ ‖B ^ m k‖ * (c / 2) := mul_le_mul_of_nonneg_left hnorm.le hb.le
    have e3 : ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖ ≤ ‖⟪(B ^ m k) (pad z p), ζ⟫_ℂ‖ + ‖B ^ m k‖ * (c / 2) := by
      rw [e1]
      have h := norm_add_le ⟪(B ^ m k) (pad z p), ζ⟫_ℂ ⟪(B ^ m k) (ξ - pad z p), ζ⟫_ℂ
      linarith
    have e4 : c / 2 * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) (pad z p), ζ⟫_ℂ‖ := by
      have h := hpers k
      linarith
    have e5 : ⟪(((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p), ζ⟫_ℂ =
        (((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) * ⟪(B ^ m k) (pad z p), ζ⟫_ℂ := by
      rw [inner_smul_left, Complex.conj_ofReal]
    rw [e5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    calc c / 2 = (‖B ^ m k‖)⁻¹ * (c / 2 * ‖B ^ m k‖) := by
          rw [mul_comm (c / 2), ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
      _ ≤ (‖B ^ m k‖)⁻¹ * ‖⟪(B ^ m k) (pad z p), ζ⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_left e4 (inv_nonneg.mpr hb.le)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 (c / 2) (half_pos hc)
  have h1 := hN N le_rfl
  rw [dist_zero_right] at h1
  linarith [hlow N]

/-- A closed `𝒥_{n+1}(B)`-invariant subspace meeting `H^{(1)}` trivially is `0`. -/
theorem main_lemma (B : H →L[ℂ] H) (hB : IsTransitive B) (m : ℕ → ℕ) (ξ ζ : H) (c : ℝ)
    (hm : Tendsto m atTop atTop) (hζ : ‖ζ‖ = 1) (hc : 0 < c)
    (hpers : ∀ k, c * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖) (hpos : ∀ k, 0 < ‖B ^ m k‖)
    (n : ℕ) (M : Submodule ℂ (PiLp 2 (fun _ : Fin (n + 1) => H)))
    (hMc : IsClosed (M : Set (PiLp 2 (fun _ : Fin (n + 1) => H))))
    (hMi : ∀ z ∈ M, jordanOp B (n + 1) z ∈ M)
    (hM1 : ∀ x : H, single0 n x ∈ M → x = 0) : M = ⊥ := by
  have key : ∀ d : ℕ, ∀ z ∈ M, ∀ j, n + 1 - d ≤ j → pad z j = 0 := by
    intro d
    induction d with
    | zero =>
      intro z _ j hj
      exact pad_of_le z (by omega)
    | succ d ih =>
      intro z hz j hj
      by_cases hd : d ≤ n
      · have hstep := step_lemma B hB m ξ ζ c hm hζ hc hpers hpos n M hMc hMi hM1 (n - d)
          (fun z' hz' j' hj' => ih z' hz' j' (by omega))
        rcases Nat.lt_or_ge (n - d) j with hlt | hge
        · exact ih z hz j (by omega)
        · have hj' : j = n - d := by omega
          rw [hj']
          exact hstep z hz
      · exact ih z hz j (by omega)
  rw [Submodule.eq_bot_iff]
  intro z hz
  exact pad_ext fun j => (key (n + 1) z hz j (by omega)).trans (pad_zero _ j).symm

/-- Classification of `Lat 𝒥_n(B)`, by induction on `n`. -/
theorem classification (B : H →L[ℂ] H) (hB : IsTransitive B) (m : ℕ → ℕ) (ξ ζ : H) (c : ℝ)
    (hm : Tendsto m atTop atTop) (hζ : ‖ζ‖ = 1) (hc : 0 < c)
    (hpers : ∀ k, c * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖) (hpos : ∀ k, 0 < ‖B ^ m k‖) :
    ∀ (n : ℕ) (M : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))), M ∈ Lat (jordanOp B n) →
      ∃ k : ℕ, k ≤ n ∧ M = jordanSub H n k := by
  intro n
  induction n with
  | zero =>
    intro M _
    refine ⟨0, le_refl 0, ?_⟩
    ext z
    have hz : z = 0 := pad_ext fun j => by rw [pad_of_le z (Nat.zero_le j), pad_zero]
    rw [mem_jordanSub_pad, hz]
    exact ⟨fun _ j _ => pad_zero 0 j, fun _ => M.zero_mem⟩
  | succ n ih =>
    intro M hM
    obtain ⟨hMc, hMi⟩ := hM
    -- `{x | (x, 0, …, 0) ∈ M}` is a closed `B`-invariant subspace
    have hK : M.comap (single0 (H := H) n : H →ₗ[ℂ] PiLp 2 (fun _ : Fin (n + 1) => H)) ∈
        Lat B := by
      refine ⟨hMc.preimage (single0 n).continuous, fun x hx => ?_⟩
      show single0 n (B x) ∈ M
      rw [← jordanOp_single0]
      exact hMi _ hx
    rcases eq_bot_or_eq_top_of_transitive hB hK with h | h
    · -- `M ∩ H^{(1)} = 0`, hence `M = 0`
      have hM1 : ∀ x : H, single0 n x ∈ M → x = 0 := by
        intro x hx
        have hx' : x ∈ M.comap
            (single0 (H := H) n : H →ₗ[ℂ] PiLp 2 (fun _ : Fin (n + 1) => H)) := hx
        rw [h, Submodule.mem_bot] at hx'
        exact hx'
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [main_lemma B hB m ξ ζ c hm hζ hc hpers hpos n M hMc hMi hM1]
      ext z
      rw [mem_jordanSub_pad, Submodule.mem_bot]
      constructor
      · rintro rfl j _
        exact pad_zero _ j
      · intro hz
        exact pad_ext fun j => (hz j (Nat.zero_le j)).trans (pad_zero _ j).symm
    · -- `M ⊇ H^{(1)}`: pass to the last `n` coordinates
      have hK' : ∀ x : H, single0 n x ∈ M := by
        intro x
        have hx : x ∈ M.comap
            (single0 (H := H) n : H →ₗ[ℂ] PiLp 2 (fun _ : Fin (n + 1) => H)) := by
          rw [h]
          exact Submodule.mem_top
        exact hx
      have hM'c : IsClosed ((M.comap (cons0 (H := H) n : PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin (n + 1) => H)) : Submodule ℂ _) :
            Set (PiLp 2 (fun _ : Fin n => H))) :=
        hMc.preimage (cons0 n).continuous
      have hM'i : ∀ w ∈ M.comap (cons0 (H := H) n : PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin (n + 1) => H)), jordanOp B n w ∈ M.comap (cons0 (H := H) n :
            PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ] PiLp 2 (fun _ : Fin (n + 1) => H)) := by
        intro w hw
        have h1 : jordanOp B (n + 1) (cons0 n w) ∈ M := hMi _ hw
        rw [jordanOp_cons0] at h1
        exact (M.add_mem_iff_left (hK' _)).mp h1
      obtain ⟨k, hk, hkM⟩ := ih _ ⟨hM'c, hM'i⟩
      refine ⟨k + 1, by omega, ?_⟩
      ext z
      rw [mem_jordanSub_pad]
      have hdec : z = single0 n (pad z 0) + cons0 n (tailv z) := decomp z
      have hzM : z ∈ M ↔ tailv z ∈ jordanSub H n k := by
        rw [← hkM]
        constructor
        · intro hz
          show cons0 n (tailv z) ∈ M
          rw [hdec] at hz
          exact (M.add_mem_iff_right (hK' _)).mp hz
        · intro hz
          rw [hdec]
          exact M.add_mem (hK' _) hz
      rw [hzM, mem_jordanSub_pad]
      constructor
      · intro h' j hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [← pad_tailv]
        exact h' j' (by omega)
      · intro h' j hj
        rw [pad_tailv]
        exact h' (j + 1) (by omega)

end Main

end JordanProof

open JordanProof in
/-- **Proposition 4.3** (Jordan blocks): if `B` is transitive on an infinite-dimensional Hilbert
space `H` and has persistent powers, then `Lat 𝒥_n(B) = {H^{(k)} : 0 ≤ k ≤ n}` for every `n ≥ 1`
(separability of `H` and `‖ξ‖ = 1` are not needed). -/
theorem prop_jordan : stmt_prop_jordan.{u} := by
  intro H _ _ _ _ B hinf hB hpers n _
  obtain ⟨m, ξ, ζ, c, hm, _, hζ, hc, hmc⟩ := hpers
  have hinj := injective_of_transitive hB hinf
  obtain ⟨v0, hv0⟩ := exists_ne_zero_of_not_finiteDimensional hinf
  have hpos : ∀ k, 0 < ‖B ^ m k‖ := fun k => norm_pow_pos hinj hv0 (m k)
  ext M
  constructor
  · intro hM
    obtain ⟨k, hk, rfl⟩ := classification B hB m ξ ζ c hm hζ hc hmc hpos n M hM
    exact ⟨⟨k, by omega⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact jordanSub_mem_Lat B n k

end ISP
