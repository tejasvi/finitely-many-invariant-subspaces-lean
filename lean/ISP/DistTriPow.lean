import ISP.Spec16

/-!
# Power bound for block upper triangular operators

Let `X` act on `⊕_{q ∈ P} E_q`, vanish outside a finite set `F ⊆ P`, map into `F`, and be block upper triangular on
`F` with respect to an injective rank `rk : P → ℕ`. If the diagonal blocks satisfy `‖X_{qq}^e‖ ≤ g e` with `g`
nonincreasing, then there exists `K : ℝ` such that `‖X^m‖ ≤ K (m + 1)^{|F|} g e` whenever `m ≥ 1` and
`|F| (e + 1) ≤ m + 1`.

Proof by induction on `|F|`. For `F = ∅`, `X = 0` and `K = 0` works. For `F` nonempty, choose `p ∈ F` minimizing
`rk` and set `F' = F \ {p}`, `P₁ = P_p`, `P₂ = P_{F'}`. Upper triangularity gives `P₂ X P₁ = 0`, so
`X = D + B + Y` with `D = P₁ X P₁`, `B = P₁ X P₂`, `Y = P₂ X P₂`, and
`X^m = D^m + Y^m + ∑_{r < m} D^r B Y^{m − 1 − r}` for `m ≥ 1`. The operator `Y` satisfies the hypotheses on `F'`
with the same diagonal blocks on `F'`. For each `r < m`, either `r ≥ e` (so `‖D^r B‖ ≤ g e ‖B‖` while `‖Y^t‖`
grows at most like `(t + 1)^{|F'|}` from the inductive hypothesis at `e = 0`) or `r < e` (so `|F'| (e + 1) ≤ m − r`
and the inductive hypothesis at `e` bounds `‖Y^{m − 1 − r}‖` by `K' (m + 1)^{|F'|} g e`). Summing over `r < m`
multiplies the bound by `m ≤ m + 1`, raising `(m + 1)^{|F'|}` to `(m + 1)^{|F|}`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DistG4

section RingFormula

variable {R : Type*} [Ring R]

theorem mul_eq_zero_of_mid3 {a b c d e : R} (h : b * c = 0) : (a * b) * (c * d * e) = 0 := by
  rw [mul_assoc c, mul_assoc, ← mul_assoc b, h, zero_mul, mul_zero]

/-- Power expansion for a block upper triangular decomposition `X = D + B + Y` with
`D Y = Y D = Y B = B D = B² = 0`. -/
theorem tri_pow_formula {D B Y : R} (hDY : D * Y = 0) (hYD : Y * D = 0) (hYB : Y * B = 0)
    (hBD : B * D = 0) (hBB : B * B = 0) :
    ∀ m : ℕ, (D + B + Y) ^ (m + 1) =
      D ^ (m + 1) + Y ^ (m + 1) + ∑ r ∈ Finset.range (m + 1), D ^ r * B * Y ^ (m - r) := by
  have hDYk : ∀ k : ℕ, D * Y ^ (k + 1) = 0 := fun k => by
    rw [pow_succ', ← mul_assoc, hDY, zero_mul]
  have hBDk : ∀ k : ℕ, B * D ^ (k + 1) = 0 := fun k => by
    rw [pow_succ', ← mul_assoc, hBD, zero_mul]
  have hYDk : ∀ k : ℕ, Y * D ^ (k + 1) = 0 := fun k => by
    rw [pow_succ', ← mul_assoc, hYD, zero_mul]
  have hBDrB : ∀ r : ℕ, B * (D ^ r * B) = 0 := by
    rintro (_ | r)
    · rw [pow_zero, one_mul, hBB]
    · rw [← mul_assoc, hBDk, zero_mul]
  have hYDrB : ∀ r : ℕ, Y * (D ^ r * B) = 0 := by
    rintro (_ | r)
    · rw [pow_zero, one_mul, hYB]
    · rw [← mul_assoc, hYDk, zero_mul]
  intro m
  induction m with
  | zero =>
    rw [pow_one, pow_one, pow_one, Finset.sum_range_succ', Finset.sum_range_zero, zero_add,
      Nat.sub_zero, pow_zero, pow_zero, one_mul, mul_one]
    abel
  | succ m ih =>
    rw [pow_succ', ih, add_mul, add_mul]
    have h1 : D * (D ^ (m + 1) + Y ^ (m + 1) +
        ∑ r ∈ Finset.range (m + 1), D ^ r * B * Y ^ (m - r)) =
        D ^ (m + 2) + ∑ r ∈ Finset.range (m + 1), D ^ (r + 1) * B * Y ^ (m - r) := by
      rw [mul_add, mul_add, ← pow_succ', hDYk, add_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← pow_succ']
    have h2 : B * (D ^ (m + 1) + Y ^ (m + 1) +
        ∑ r ∈ Finset.range (m + 1), D ^ r * B * Y ^ (m - r)) = B * Y ^ (m + 1) := by
      rw [mul_add, mul_add, hBDk, zero_add, Finset.mul_sum]
      have hz : ∑ r ∈ Finset.range (m + 1), B * (D ^ r * B * Y ^ (m - r)) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [← mul_assoc, hBDrB, zero_mul]
      rw [hz, add_zero]
    have h3 : Y * (D ^ (m + 1) + Y ^ (m + 1) +
        ∑ r ∈ Finset.range (m + 1), D ^ r * B * Y ^ (m - r)) = Y ^ (m + 2) := by
      rw [mul_add, mul_add, hYDk, zero_add, ← pow_succ', Finset.mul_sum]
      have hz : ∑ r ∈ Finset.range (m + 1), Y * (D ^ r * B * Y ^ (m - r)) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [← mul_assoc, hYDrB, zero_mul]
      rw [hz, add_zero]
    have hsum : ∑ r ∈ Finset.range (m + 2), D ^ r * B * Y ^ (m + 1 - r) =
        (∑ r ∈ Finset.range (m + 1), D ^ (r + 1) * B * Y ^ (m - r)) + B * Y ^ (m + 1) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.add_sub_add_right]
    rw [h1, h2, h3, hsum]
    abel

end RingFormula

section StepEstimate

variable {R : Type*} [SeminormedRing R]

/-- Uniform polynomial bound on all powers `Y^t` from a bound valid for `t ≥ n` (at `e = 0`). -/
theorem pow_uniform_bound {Y : R} {n : ℕ} {K' g0 : ℝ} (hK' : 0 ≤ K') (hg0 : 0 ≤ g0)
    (hY : ∀ m : ℕ, 1 ≤ m → n ≤ m + 1 → ‖Y ^ m‖ ≤ K' * ((m : ℝ) + 1) ^ n * g0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℕ, ‖Y ^ t‖ ≤ M * ((t : ℝ) + 1) ^ n := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = max (‖(1 : R)‖ + ∑ i ∈ Finset.range n, ‖Y ^ i‖) (K' * g0) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact le_trans (mul_nonneg hK' hg0) (le_max_right _ _)
  refine ⟨M, hM0, fun t => ?_⟩
  have h1 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ n :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hleM : ‖Y ^ t‖ ≤ ‖(1 : R)‖ + ∑ i ∈ Finset.range n, ‖Y ^ i‖ →
      ‖Y ^ t‖ ≤ M * ((t : ℝ) + 1) ^ n := fun h => by
    calc ‖Y ^ t‖ ≤ ‖(1 : R)‖ + ∑ i ∈ Finset.range n, ‖Y ^ i‖ := h
      _ ≤ M := by rw [hM]; exact le_max_left _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * ((t : ℝ) + 1) ^ n := mul_le_mul_of_nonneg_left h1 hM0
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine hleM ?_
    rw [pow_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · by_cases htn : t < n
    · refine hleM (le_trans ?_ (le_add_of_nonneg_left (norm_nonneg (1 : R))))
      exact Finset.single_le_sum (f := fun i => ‖Y ^ i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr htn)
    · calc ‖Y ^ t‖ ≤ K' * ((t : ℝ) + 1) ^ n * g0 := hY t ht (by omega)
        _ = (K' * g0) * ((t : ℝ) + 1) ^ n := by ring
        _ ≤ M * ((t : ℝ) + 1) ^ n :=
            mul_le_mul_of_nonneg_right (by rw [hM]; exact le_max_right _ _) (by positivity)

/-- The norm estimate for one inductive step: given the expansion `X^{m+1} = D^{m+1} + Y^{m+1} +
∑_{r ≤ m} D^r B Y^{m−r}`, the diagonal bounds on `D` and the inductive bound on `Y`, deduce the
bound on `X^m`. -/
theorem tri_pow_step {X D B Y : R} {n : ℕ} {g : ℕ → ℝ} {K' : ℝ}
    (hg : Antitone g) (hg0 : ∀ e, 0 ≤ g e) (hK' : 0 ≤ K')
    (hX : ∀ m : ℕ, X ^ (m + 1) =
      D ^ (m + 1) + Y ^ (m + 1) + ∑ r ∈ Finset.range (m + 1), D ^ r * B * Y ^ (m - r))
    (hD : ∀ m : ℕ, ‖D ^ (m + 1)‖ ≤ g (m + 1))
    (hDB : ∀ r : ℕ, ‖D ^ r * B‖ ≤ g r * ‖B‖)
    (hY : ∀ m e : ℕ, 1 ≤ m → n * (e + 1) ≤ m + 1 → ‖Y ^ m‖ ≤ K' * ((m : ℝ) + 1) ^ n * g e)
    (hB0 : n = 0 → B = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m e : ℕ, 1 ≤ m → (n + 1) * (e + 1) ≤ m + 1 →
      ‖X ^ m‖ ≤ K * ((m : ℝ) + 1) ^ (n + 1) * g e := by
  obtain ⟨MY, hMY0, hYall⟩ := pow_uniform_bound (Y := Y) (n := n) hK' (hg0 0) fun m hm hle => by
    have hle' : n * (0 + 1) ≤ m + 1 := by omega
    exact hY m 0 hm hle'
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (‖B‖ * MY) (g 0 * ‖B‖ * K') := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact le_trans (mul_nonneg (norm_nonneg B) hMY0) (le_max_left _ _)
  refine ⟨1 + K' + C, by linarith, fun m e hm hle => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hM1 : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m' + 1)]
  have hpow0 : (0 : ℝ) ≤ (((m' + 1 : ℕ) : ℝ) + 1) ^ n := by positivity
  have htermD : ‖D ^ (m' + 1)‖ ≤ 1 * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e := by
    have h1 : 1 * (e + 1) ≤ (n + 1) * (e + 1) := Nat.mul_le_mul_right (e + 1) (Nat.succ_pos n)
    calc ‖D ^ (m' + 1)‖ ≤ g (m' + 1) := hD m'
      _ ≤ g e := hg (by omega)
      _ = 1 * 1 * g e := by ring
      _ ≤ 1 * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e :=
          mul_le_mul_of_nonneg_right (by rw [one_mul, one_mul]; exact one_le_pow₀ hM1) (hg0 e)
  have htermY : ‖Y ^ (m' + 1)‖ ≤ K' * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e := by
    have h1 : n * (e + 1) ≤ (n + 1) * (e + 1) := Nat.mul_le_mul_right (e + 1) (Nat.le_succ n)
    calc ‖Y ^ (m' + 1)‖ ≤ K' * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e :=
          hY (m' + 1) e (Nat.succ_pos m') (by omega)
      _ ≤ K' * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.le_succ n)) hK') (hg0 e)
  have hcross : ∀ r ∈ Finset.range (m' + 1),
      ‖D ^ r * B * Y ^ (m' - r)‖ ≤ C * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e := by
    intro r _
    have ht : ((m' - r : ℕ) : ℝ) + 1 ≤ ((m' + 1 : ℕ) : ℝ) + 1 := by
      have hcast : ((m' - r : ℕ) : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have htpow : (((m' - r : ℕ) : ℝ) + 1) ^ n ≤ (((m' + 1 : ℕ) : ℝ) + 1) ^ n :=
      pow_le_pow_left₀ (by positivity) ht n
    rcases le_or_gt e r with her | hre
    · calc ‖D ^ r * B * Y ^ (m' - r)‖
          ≤ ‖D ^ r * B‖ * ‖Y ^ (m' - r)‖ := norm_mul_le _ _
        _ ≤ (g r * ‖B‖) * (MY * (((m' - r : ℕ) : ℝ) + 1) ^ n) :=
            mul_le_mul (hDB r) (hYall (m' - r)) (norm_nonneg _)
              (mul_nonneg (hg0 r) (norm_nonneg B))
        _ ≤ (g e * ‖B‖) * (MY * (((m' + 1 : ℕ) : ℝ) + 1) ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hg her) (norm_nonneg B))
              (mul_le_mul_of_nonneg_left htpow hMY0)
              (mul_nonneg hMY0 (by positivity)) (mul_nonneg (hg0 e) (norm_nonneg B))
        _ = (‖B‖ * MY) * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e := by ring
        _ ≤ C * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by rw [hC]; exact le_max_left _ _) hpow0) (hg0 e)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hB0 rfl, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg hC0 hpow0) (hg0 e)
      · have hsplit : n * (e + 1) + (e + 1) ≤ (m' + 1) + 1 := by rw [Nat.succ_mul] at hle; exact hle
        have hne : 1 * (e + 1) ≤ n * (e + 1) := Nat.mul_le_mul_right (e + 1) hn
        calc ‖D ^ r * B * Y ^ (m' - r)‖
            ≤ ‖D ^ r * B‖ * ‖Y ^ (m' - r)‖ := norm_mul_le _ _
          _ ≤ (g r * ‖B‖) * (K' * (((m' - r : ℕ) : ℝ) + 1) ^ n * g e) :=
              mul_le_mul (hDB r) (hY (m' - r) e (by omega) (by omega)) (norm_nonneg _)
                (mul_nonneg (hg0 r) (norm_nonneg B))
          _ ≤ (g 0 * ‖B‖) * (K' * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hg (Nat.zero_le r)) (norm_nonneg B))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htpow hK') (hg0 e))
                (mul_nonneg (mul_nonneg hK' (by positivity)) (hg0 e))
                (mul_nonneg (hg0 0) (norm_nonneg B))
          _ = (g 0 * ‖B‖ * K') * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e := by ring
          _ ≤ C * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by rw [hC]; exact le_max_right _ _) hpow0) (hg0 e)
  -- sum the cross terms
  have htermS : ‖∑ r ∈ Finset.range (m' + 1), D ^ r * B * Y ^ (m' - r)‖ ≤
      C * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e := by
    calc ‖∑ r ∈ Finset.range (m' + 1), D ^ r * B * Y ^ (m' - r)‖
        ≤ ∑ r ∈ Finset.range (m' + 1), ‖D ^ r * B * Y ^ (m' - r)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range (m' + 1), C * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e :=
          Finset.sum_le_sum hcross
      _ = ((m' + 1 : ℕ) : ℝ) * (C * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((m' + 1 : ℕ) : ℝ) + 1) * (C * (((m' + 1 : ℕ) : ℝ) + 1) ^ n * g e) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hC0 hpow0) (hg0 e))
      _ = C * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e := by
          rw [pow_succ]
          ring
  rw [hX m']
  calc ‖D ^ (m' + 1) + Y ^ (m' + 1) + ∑ r ∈ Finset.range (m' + 1), D ^ r * B * Y ^ (m' - r)‖
      ≤ ‖D ^ (m' + 1) + Y ^ (m' + 1)‖ +
          ‖∑ r ∈ Finset.range (m' + 1), D ^ r * B * Y ^ (m' - r)‖ := norm_add_le _ _
    _ ≤ (‖D ^ (m' + 1)‖ + ‖Y ^ (m' + 1)‖) +
          ‖∑ r ∈ Finset.range (m' + 1), D ^ r * B * Y ^ (m' - r)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (1 * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e +
          K' * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e) +
          C * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e :=
        add_le_add (add_le_add htermD htermY) htermS
    _ = (1 + K' + C) * (((m' + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * g e := by ring

end StepEstimate

section Projections

variable {P : Type} (E : P → Type) [∀ q, NormedAddCommGroup (E q)]
  [∀ q, InnerProductSpace ℂ (E q)]

omit [∀ q, NormedAddCommGroup (E q)] [∀ q, InnerProductSpace ℂ (E q)] in
theorem pi_ext {x y : PiLp 2 E} (h : ∀ q, x q = y q) : x = y :=
  WithLp.ofLp_injective 2 (funext h)

theorem piProj_apply (i : P) (x : PiLp 2 E) : piProj E i x = x i := rfl

theorem piIncl_apply_same (i : P) (v : E i) : piIncl E i v i = v := by
  classical
  rw [piIncl]
  exact Pi.single_eq_same i v

theorem piIncl_apply_ne {i j : P} (h : j ≠ i) (v : E i) : piIncl E i v j = 0 := by
  classical
  rw [piIncl]
  exact Pi.single_eq_of_ne h v

/-- Coordinate projection onto a single block `E_p`. -/
noncomputable def singleProj (p : P) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  piIncl E p ∘L piProj E p

theorem singleProj_apply_same (p : P) (x : PiLp 2 E) : singleProj E p x p = x p :=
  piIncl_apply_same E p (x p)

theorem singleProj_apply_ne {p q : P} (h : q ≠ p) (x : PiLp 2 E) : singleProj E p x q = 0 :=
  piIncl_apply_ne E h (x p)

theorem singleProj_mul_singleProj (p : P) :
    singleProj E p * singleProj E p = singleProj E p := by
  refine ContinuousLinearMap.ext fun x => pi_ext E fun q => ?_
  by_cases hq : q = p
  · subst hq
    rw [mul_apply_eq_comp, singleProj_apply_same, singleProj_apply_same]
  · rw [mul_apply_eq_comp, singleProj_apply_ne E hq, singleProj_apply_ne E hq]

/-- Lift of the `r`-th power of the diagonal block at `p` back to `⊕_q E_q`. -/
noncomputable def diagLift (X : PiLp 2 E →L[ℂ] PiLp 2 E) (p : P) (r : ℕ) :
    PiLp 2 E →L[ℂ] PiLp 2 E :=
  piIncl E p ∘L (diagBlock E X p ^ r) ∘L piProj E p

theorem diagLift_mul_diagLift (X : PiLp 2 E →L[ℂ] PiLp 2 E) (p : P) (r s : ℕ) :
    diagLift E X p r * diagLift E X p s = diagLift E X p (r + s) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change piIncl E p ((diagBlock E X p ^ r)
    (piProj E p (piIncl E p ((diagBlock E X p ^ s) (piProj E p x))))) =
    piIncl E p ((diagBlock E X p ^ (r + s)) (piProj E p x))
  rw [piProj_apply, piIncl_apply_same, ← mul_apply_eq_comp, ← pow_add]

theorem singleProj_mul_X_mul_singleProj_eq (X : PiLp 2 E →L[ℂ] PiLp 2 E) (p : P) :
    singleProj E p * X * singleProj E p = diagLift E X p 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [diagLift, pow_one]
  rfl

theorem singleProj_mul_X_mul_singleProj_pow (X : PiLp 2 E →L[ℂ] PiLp 2 E) (p : P) :
    ∀ r : ℕ, (singleProj E p * X * singleProj E p) ^ (r + 1) = diagLift E X p (r + 1)
  | 0 => by
    rw [pow_one]
    exact singleProj_mul_X_mul_singleProj_eq E X p
  | r + 1 => by
    rw [pow_succ', singleProj_mul_X_mul_singleProj_pow X p r,
      singleProj_mul_X_mul_singleProj_eq, diagLift_mul_diagLift, Nat.add_comm 1]

variable [Fintype P]

theorem norm_piIncl_apply (i : P) (v : E i) : ‖piIncl E i v‖ = ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, Fintype.sum_eq_single i]
  · rw [piIncl_apply_same, Real.sqrt_sq (norm_nonneg v)]
  · intro j hji
    rw [piIncl_apply_ne E hji, norm_zero, zero_pow two_ne_zero]

theorem norm_piIncl_le (i : P) : ‖piIncl E i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [norm_piIncl_apply, one_mul]

theorem norm_piProj_le (i : P) : ‖piProj E i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x i

theorem piProjOn_apply_of_mem {A : Set P} {q : P} (hq : q ∈ A) (x : PiLp 2 E) :
    piProjOn E A x q = x q := by
  rw [piProjOn, sum_apply]
  change piProj E q (∑ i : P, _) = x q
  rw [map_sum, Fintype.sum_eq_single q]
  · rw [ite_eq_left hq]
    exact piIncl_apply_same E q (x q)
  · intro i hiq
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi]
      exact piIncl_apply_ne E hiq.symm (x i)
    · rw [ite_eq_right hi, zero_apply, map_zero]

theorem piProjOn_apply_of_notMem {A : Set P} {q : P} (hq : q ∉ A) (x : PiLp 2 E) :
    piProjOn E A x q = 0 := by
  rw [piProjOn, sum_apply]
  change piProj E q (∑ i : P, _) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    exact piIncl_apply_ne E (fun e => hq (by rwa [e])) (x i)
  · rw [ite_eq_right hi, zero_apply, map_zero]

theorem piProjOn_empty : piProjOn E (∅ : Set P) = 0 :=
  ContinuousLinearMap.ext fun x => pi_ext E fun _ => piProjOn_apply_of_notMem E id x

theorem singleProj_mul_piProjOn_of_notMem {p : P} {A : Set P} (hp : p ∉ A) :
    singleProj E p * piProjOn E A = 0 := by
  refine ContinuousLinearMap.ext fun x => pi_ext E fun q => ?_
  by_cases hq : q = p
  · subst hq
    rw [mul_apply_eq_comp, singleProj_apply_same, piProjOn_apply_of_notMem E hp]
    rfl
  · rw [mul_apply_eq_comp, singleProj_apply_ne E hq]
    rfl

theorem piProjOn_mul_singleProj_of_notMem {p : P} {A : Set P} (hp : p ∉ A) :
    piProjOn E A * singleProj E p = 0 := by
  refine ContinuousLinearMap.ext fun x => pi_ext E fun q => ?_
  by_cases hq : q ∈ A
  · rw [mul_apply_eq_comp, piProjOn_apply_of_mem E hq,
      singleProj_apply_ne E (fun e => hp (by rwa [← e]))]
    rfl
  · rw [mul_apply_eq_comp, piProjOn_apply_of_notMem E hq]
    rfl

theorem singleProj_add_piProjOn_mem [DecidableEq P] {F : Finset P} {p : P} {q : P} (hq : q ∈ F)
    (x : PiLp 2 E) :
    (singleProj E p + piProjOn E (F.erase p : Set P)) x q = x q := by
  rw [add_apply]
  change singleProj E p x q + piProjOn E (F.erase p : Set P) x q = x q
  by_cases hqp : q = p
  · subst hqp
    have hnot : q ∉ (F.erase q : Set P) := fun h => Finset.notMem_erase q F (Finset.mem_coe.mp h)
    rw [singleProj_apply_same, piProjOn_apply_of_notMem E hnot, add_zero]
  · have hq' : q ∈ (F.erase p : Set P) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqp, hq⟩)
    rw [singleProj_apply_ne E hqp, piProjOn_apply_of_mem E hq', zero_add]

theorem singleProj_add_piProjOn_notMem [DecidableEq P] {F : Finset P} {p : P} (hp : p ∈ F) {q : P}
    (hq : q ∉ F) (x : PiLp 2 E) :
    (singleProj E p + piProjOn E (F.erase p : Set P)) x q = 0 := by
  rw [add_apply]
  change singleProj E p x q + piProjOn E (F.erase p : Set P) x q = 0
  have hqp : q ≠ p := fun e => hq (by rwa [e])
  have hnot : q ∉ (F.erase p : Set P) := fun h =>
    hq (Finset.mem_of_mem_erase (Finset.mem_coe.mp h))
  rw [singleProj_apply_ne E hqp, piProjOn_apply_of_notMem E hnot, add_zero]

theorem norm_diagLift_le (X : PiLp 2 E →L[ℂ] PiLp 2 E) (p : P) (r : ℕ) :
    ‖diagLift E X p r‖ ≤ ‖diagBlock E X p ^ r‖ := by
  calc ‖piIncl E p ∘L (diagBlock E X p ^ r) ∘L piProj E p‖
      ≤ ‖piIncl E p‖ * ‖(diagBlock E X p ^ r) ∘L piProj E p‖ :=
        (piIncl E p).opNorm_comp_le _
    _ ≤ ‖piIncl E p‖ * (‖diagBlock E X p ^ r‖ * ‖piProj E p‖) :=
        mul_le_mul_of_nonneg_left ((diagBlock E X p ^ r).opNorm_comp_le _)
          (norm_nonneg (piIncl E p))
    _ ≤ 1 * (‖diagBlock E X p ^ r‖ * 1) :=
        mul_le_mul (norm_piIncl_le E p)
          (mul_le_mul_of_nonneg_left (norm_piProj_le E p) (norm_nonneg (diagBlock E X p ^ r)))
          (mul_nonneg (norm_nonneg (diagBlock E X p ^ r)) (norm_nonneg (piProj E p))) zero_le_one
    _ = ‖diagBlock E X p ^ r‖ := by ring

theorem norm_D_pow_succ_le (X : PiLp 2 E →L[ℂ] PiLp 2 E) (p : P) (r : ℕ) :
    ‖(singleProj E p * X * singleProj E p) ^ (r + 1)‖ ≤ ‖diagBlock E X p ^ (r + 1)‖ := by
  rw [singleProj_mul_X_mul_singleProj_pow]
  exact norm_diagLift_le E X p (r + 1)

theorem norm_D_pow_mul_B_le (X B : PiLp 2 E →L[ℂ] PiLp 2 E) (p : P)
    (hPB : singleProj E p * B = B) (r : ℕ) :
    ‖(singleProj E p * X * singleProj E p) ^ r * B‖ ≤ ‖diagBlock E X p ^ r‖ * ‖B‖ := by
  have h : (singleProj E p * X * singleProj E p) ^ r * B = diagLift E X p r * B := by
    rcases r with _ | r
    · rw [pow_zero, one_mul, diagLift, pow_zero]
      have h0 : piIncl E p ∘L (1 : E p →L[ℂ] E p) ∘L piProj E p = singleProj E p :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [h0, hPB]
    · rw [singleProj_mul_X_mul_singleProj_pow]
  rw [h]
  exact ((diagLift E X p r).opNorm_comp_le B).trans
    (mul_le_mul_of_nonneg_right (norm_diagLift_le E X p r) (norm_nonneg B))

end Projections

section Induction

variable {P : Type} (E : P → Type) [∀ q, NormedAddCommGroup (E q)]
  [∀ q, InnerProductSpace ℂ (E q)]

/-- `X` vanishes outside `F`, maps into `F`, and is block upper triangular on `F` with respect to
`rk`. -/
def IsTri (rk : P → ℕ) (F : Finset P) (X : PiLp 2 E →L[ℂ] PiLp 2 E) : Prop :=
  (∀ x : PiLp 2 E, (∀ q ∈ F, x q = 0) → X x = 0) ∧
  (∀ (x : PiLp 2 E) (q : P), q ∉ F → X x q = 0) ∧
  (∀ (x : PiLp 2 E) (q : P), q ∈ F → (∀ j ∈ F, rk q ≤ rk j → x j = 0) → X x q = 0)

theorem eq_zero_of_isTri_empty {rk : P → ℕ} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hT : IsTri E rk ∅ X) : X = 0 :=
  ContinuousLinearMap.ext fun x => hT.1 x fun _ h => absurd h (Finset.notMem_empty _)

variable [Fintype P]

theorem piProjOn_mul_X_mul_singleProj_eq_zero [DecidableEq P] {rk : P → ℕ}
    (hrk : Function.Injective rk) {F : Finset P} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hT : IsTri E rk F X) {p : P} (hmin : ∀ j ∈ F, rk p ≤ rk j) :
    piProjOn E (F.erase p : Set P) * X * singleProj E p = 0 := by
  refine ContinuousLinearMap.ext fun x => pi_ext E fun q => ?_
  change piProjOn E (F.erase p : Set P) (X (singleProj E p x)) q = 0
  by_cases hq' : q ∈ (F.erase p : Set P)
  · rw [piProjOn_apply_of_mem E hq']
    obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hq')
    refine hT.2.2 (singleProj E p x) q hqF fun j hjF hqj => ?_
    have hjp : j ≠ p := by
      intro e
      subst e
      exact hqp (hrk (le_antisymm hqj (hmin q hqF)))
    exact singleProj_apply_ne E hjp x
  · exact piProjOn_apply_of_notMem E hq' _

theorem tri_decomp [DecidableEq P] {rk : P → ℕ} (hrk : Function.Injective rk) {F : Finset P}
    {X : PiLp 2 E →L[ℂ] PiLp 2 E} (hT : IsTri E rk F X) {p : P} (hp : p ∈ F)
    (hmin : ∀ j ∈ F, rk p ≤ rk j) :
    X = singleProj E p * X * singleProj E p +
      singleProj E p * X * piProjOn E (F.erase p : Set P) +
      piProjOn E (F.erase p : Set P) * X * piProjOn E (F.erase p : Set P) := by
  have hright : X * (singleProj E p + piProjOn E (F.erase p : Set P)) = X := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [mul_apply_eq_comp]
    have h0 : X (x - (singleProj E p + piProjOn E (F.erase p : Set P)) x) = 0 := by
      refine hT.1 _ fun q hq => ?_
      change x q - (singleProj E p + piProjOn E (F.erase p : Set P)) x q = 0
      rw [singleProj_add_piProjOn_mem E hq x, sub_self]
    rw [map_sub] at h0
    exact (sub_eq_zero.mp h0).symm
  have hleft : (singleProj E p + piProjOn E (F.erase p : Set P)) * X = X := by
    refine ContinuousLinearMap.ext fun x => pi_ext E fun q => ?_
    rw [mul_apply_eq_comp]
    by_cases hq : q ∈ F
    · exact singleProj_add_piProjOn_mem E hq (X x)
    · rw [singleProj_add_piProjOn_notMem E hp hq (X x), hT.2.1 x q hq]
  have hzero := piProjOn_mul_X_mul_singleProj_eq_zero E hrk hT hmin
  calc X = (singleProj E p + piProjOn E (F.erase p : Set P)) * X *
        (singleProj E p + piProjOn E (F.erase p : Set P)) := by rw [hleft, hright]
    _ = (singleProj E p * X * singleProj E p +
          singleProj E p * X * piProjOn E (F.erase p : Set P)) +
        (piProjOn E (F.erase p : Set P) * X * singleProj E p +
          piProjOn E (F.erase p : Set P) * X * piProjOn E (F.erase p : Set P)) := by
        rw [add_mul, add_mul, mul_add, mul_add]
    _ = singleProj E p * X * singleProj E p +
          singleProj E p * X * piProjOn E (F.erase p : Set P) +
          piProjOn E (F.erase p : Set P) * X * piProjOn E (F.erase p : Set P) := by
        rw [hzero, zero_add]

theorem isTri_erase [DecidableEq P] {rk : P → ℕ} {F : Finset P} {X : PiLp 2 E →L[ℂ] PiLp 2 E}
    (hT : IsTri E rk F X) (p : P) :
    IsTri E rk (F.erase p)
      (piProjOn E (F.erase p : Set P) * X * piProjOn E (F.erase p : Set P)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hP : piProjOn E (F.erase p : Set P) x = 0 := by
      refine pi_ext E fun q => ?_
      by_cases hq : q ∈ (F.erase p : Set P)
      · rw [piProjOn_apply_of_mem E hq]
        exact hx q (Finset.mem_coe.mp hq)
      · exact piProjOn_apply_of_notMem E hq x
    change piProjOn E (F.erase p : Set P) (X (piProjOn E (F.erase p : Set P) x)) = 0
    rw [hP, map_zero, map_zero]
  · intro x q hq
    have hq' : q ∉ (F.erase p : Set P) := fun h => hq (Finset.mem_coe.mp h)
    exact piProjOn_apply_of_notMem E hq' _
  · intro x q hq hx
    have hq' : q ∈ (F.erase p : Set P) := Finset.mem_coe.mpr hq
    change piProjOn E (F.erase p : Set P) (X (piProjOn E (F.erase p : Set P) x)) q = 0
    rw [piProjOn_apply_of_mem E hq']
    refine hT.2.2 _ q (Finset.mem_of_mem_erase hq) fun j _ hqj => ?_
    by_cases hj' : j ∈ (F.erase p : Set P)
    · rw [piProjOn_apply_of_mem E hj']
      exact hx j (Finset.mem_coe.mp hj') hqj
    · exact piProjOn_apply_of_notMem E hj' x

theorem diagBlock_erase [DecidableEq P] {F : Finset P} (X : PiLp 2 E →L[ℂ] PiLp 2 E) {p q : P}
    (hq : q ∈ F.erase p) :
    diagBlock E (piProjOn E (F.erase p : Set P) * X * piProjOn E (F.erase p : Set P)) q =
      diagBlock E X q := by
  have hq' : q ∈ (F.erase p : Set P) := Finset.mem_coe.mpr hq
  refine ContinuousLinearMap.ext fun v => ?_
  have hinc : piProjOn E (F.erase p : Set P) (piIncl E q v) = piIncl E q v := by
    refine pi_ext E fun j => ?_
    by_cases hjq : j = q
    · subst hjq
      rw [piProjOn_apply_of_mem E hq']
    · by_cases hj' : j ∈ (F.erase p : Set P)
      · rw [piProjOn_apply_of_mem E hj']
      · rw [piProjOn_apply_of_notMem E hj', piIncl_apply_ne E hjq]
  change piProjOn E (F.erase p : Set P) (X (piProjOn E (F.erase p : Set P) (piIncl E q v))) q =
    X (piIncl E q v) q
  rw [piProjOn_apply_of_mem E hq', hinc]

/-- Induction on `n = |F|`: yields `K ≥ 0` bounding `‖X^m‖` whenever `m ≥ 1` and
`n (e + 1) ≤ m + 1`. -/
theorem tri_pow_card [DecidableEq P] {rk : P → ℕ} (hrk : Function.Injective rk) {g : ℕ → ℝ}
    (hg : Antitone g) :
    ∀ n : ℕ, ∀ (F : Finset P) (X : PiLp 2 E →L[ℂ] PiLp 2 E),
      F.card = n → IsTri E rk F X → (∀ q ∈ F, ∀ e, ‖diagBlock E X q ^ e‖ ≤ g e) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m e : ℕ, 1 ≤ m → n * (e + 1) ≤ m + 1 →
        ‖X ^ m‖ ≤ K * ((m : ℝ) + 1) ^ n * g e := by
  intro n
  induction n with
  | zero =>
    intro F X hcard hT _
    have hF : F = ∅ := Finset.card_eq_zero.mp hcard
    subst hF
    have hX : X = 0 := eq_zero_of_isTri_empty E hT
    refine ⟨0, le_rfl, fun m e hm _ => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h0 : (0 : PiLp 2 E →L[ℂ] PiLp 2 E) ^ (m' + 1) = 0 := zero_pow (Nat.succ_ne_zero m')
    rw [hX, h0, ContinuousLinearMap.opNorm_zero, zero_mul, zero_mul]
  | succ n ih =>
    intro F X hcard hT hdiag
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hpF, hmin⟩ := Finset.exists_min_image F rk hFne
    have hcard' : (F.erase p).card = n := by
      rw [Finset.card_erase_of_mem hpF, hcard]
      rfl
    have hpnot : p ∉ (F.erase p : Set P) := fun h =>
      Finset.notMem_erase p F (Finset.mem_coe.mp h)
    have h12 : singleProj E p * piProjOn E (F.erase p : Set P) = 0 :=
      singleProj_mul_piProjOn_of_notMem E hpnot
    have h21 : piProjOn E (F.erase p : Set P) * singleProj E p = 0 :=
      piProjOn_mul_singleProj_of_notMem E hpnot
    have hg0 : ∀ e, 0 ≤ g e := fun e => le_trans (norm_nonneg _) (hdiag p hpF e)
    obtain ⟨K', hK', hY⟩ := ih (F.erase p)
      (piProjOn E (F.erase p : Set P) * X * piProjOn E (F.erase p : Set P))
      hcard' (isTri_erase E hT p) fun q hq e => by
        rw [diagBlock_erase E X hq]
        exact hdiag q (Finset.mem_of_mem_erase hq) e
    have hdecomp := tri_decomp E hrk hT hpF hmin
    have hPB : singleProj E p * (singleProj E p * X * piProjOn E (F.erase p : Set P)) =
        singleProj E p * X * piProjOn E (F.erase p : Set P) := by
      rw [← mul_assoc, ← mul_assoc, singleProj_mul_singleProj]
    refine tri_pow_step (R := PiLp 2 E →L[ℂ] PiLp 2 E) (X := X)
      (D := singleProj E p * X * singleProj E p)
      (B := singleProj E p * X * piProjOn E (F.erase p : Set P)) (n := n)
      hg hg0 hK' (fun m => ?_) (fun m => ?_) (fun r => ?_) hY (fun hn0 => ?_)
    · conv_lhs => rw [hdecomp]
      exact tri_pow_formula (mul_eq_zero_of_mid3 h12) (mul_eq_zero_of_mid3 h21)
        (mul_eq_zero_of_mid3 h21) (mul_eq_zero_of_mid3 h21) (mul_eq_zero_of_mid3 h21) m
    · exact (norm_D_pow_succ_le E X p m).trans (hdiag p hpF (m + 1))
    · exact (norm_D_pow_mul_B_le E X _ p hPB r).trans
        (mul_le_mul_of_nonneg_right (hdiag p hpF r)
          (norm_nonneg (singleProj E p * X * piProjOn E (F.erase p : Set P))))
    · have hempty : F.erase p = ∅ := Finset.card_eq_zero.mp (hcard'.trans hn0)
      rw [hempty, Finset.coe_empty, piProjOn_empty, mul_zero]

end Induction

end DistG4

open DistG4 in
/-- Power bound for block upper triangular operators on `⊕_{q ∈ P} E_q`. -/
theorem triangular_pow : stmt_triangular_pow := by
  intro P _ E _ _ _ rk F X g hrk h1 h2 h3 hg hdiag
  classical
  obtain ⟨K, -, hK⟩ := tri_pow_card E hrk hg F.card F X rfl ⟨h1, h2, h3⟩ hdiag
  exact ⟨K, hK⟩

end ISP
