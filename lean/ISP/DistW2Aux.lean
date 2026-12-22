import ISP.LevelEstimateAdj
import ISP.PersistentAux2

/-!
# Lemma 7.3 for the construction: auxiliary lemmas

* Elementary real and complex inequalities: the Weierstrass product bound
  `1 − ∑_{i < d} a_i ≤ ∏_{i < d} (1 − a_i) ≤ 1`, the geometric sum
  `∑_{i < d} 2^{-(n + 1 + i)} = 2^{-n} − 2^{-(n + d)}`, and the complex ratio estimate
  `‖α / β − a / b‖ ≤ (8 / 7) (δ + ‖a / b‖ η)` when `‖α − a‖ ≤ δ b`, `|β − b| ≤ η b` and
  `0 ≤ η ≤ 1 / 8`.
* Monotonicity of `mSeq` and iterated embeddings `iterFrom c n d : Blk c.D n → Blk c.D (n + d)`,
  compatible with `c.J` and hence isometric.
* Extraction of a sequence `η'` from `SatisfiesSu u` (`GoodEta`), and the one-level estimates
  `level_step_adj_Su` (via `ISP.level_estimate_adj`) and `A_step_Su` (via contraction telescoping).
-/

namespace ISP

open scoped InnerProductSpace

namespace DistC5

open Persist DistC3

section Pure

theorem weierstrass_le_one {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (d : ℕ) :
    ∏ i ∈ Finset.range d, (1 - a i) ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ]
    have h0 : 0 ≤ 1 - a d := by linarith [(ha d).2]
    have h1 : 1 - a d ≤ 1 := by linarith [(ha d).1]
    calc (∏ i ∈ Finset.range d, (1 - a i)) * (1 - a d)
        ≤ 1 * (1 - a d) := mul_le_mul_of_nonneg_right ih h0
      _ = 1 - a d := one_mul _
      _ ≤ 1 := h1

theorem weierstrass_ge {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (d : ℕ) :
    1 - ∑ i ∈ Finset.range d, a i ≤ ∏ i ∈ Finset.range d, (1 - a i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range d, a i := Finset.sum_nonneg fun i _ => (ha i).1
    have ha0 : 0 ≤ a d := (ha d).1
    have ha1 : 0 ≤ 1 - a d := by linarith [(ha d).2]
    calc 1 - (∑ i ∈ Finset.range d, a i + a d)
        ≤ (1 - ∑ i ∈ Finset.range d, a i) * (1 - a d) := by nlinarith
      _ ≤ (∏ i ∈ Finset.range d, (1 - a i)) * (1 - a d) := mul_le_mul_of_nonneg_right ih ha1

theorem geom_two_sum (n d : ℕ) :
    ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (n + 1 + i))⁻¹ =
      ((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ (n + d))⁻¹ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (n + (d + 1)) = 2 * (2 : ℝ) ^ (n + d) := by
      rw [show n + (d + 1) = n + d + 1 by omega, pow_succ']
    have heq : n + 1 + d = n + (d + 1) := by omega
    rw [heq, hpow, mul_inv]
    ring

theorem complex_ratio_step {a α : ℂ} {b β η δ : ℝ} (hb : 0 < b) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8)
    (h1 : ‖α - a‖ ≤ δ * b) (h2 : |β - b| ≤ η * b) :
    0 < β ∧ ‖α / (β : ℂ) - a / (b : ℂ)‖ ≤ 8 / 7 * (δ + ‖a / (b : ℂ)‖ * η) := by
  have hβlo : 7 / 8 * b ≤ β := by
    have := (abs_le.mp h2).1
    nlinarith
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβlo
  refine ⟨hβpos, ?_⟩
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβpos.ne'
  have he : α / (β : ℂ) - a / (b : ℂ) = ((α - a) - a / (b : ℂ) * ((β - b : ℝ) : ℂ)) / (β : ℂ) := by
    push_cast
    field_simp
    ring
  have hnum : ‖(α - a) - a / (b : ℂ) * ((β - b : ℝ) : ℂ)‖ ≤ (δ + ‖a / (b : ℂ)‖ * η) * b := by
    calc ‖(α - a) - a / (b : ℂ) * ((β - b : ℝ) : ℂ)‖
        ≤ ‖α - a‖ + ‖a / (b : ℂ) * ((β - b : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖α - a‖ + ‖a / (b : ℂ)‖ * |β - b| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ δ * b + ‖a / (b : ℂ)‖ * (η * b) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (δ + ‖a / (b : ℂ)‖ * η) * b := by ring
  have hδ0 : 0 ≤ δ := by
    have h0 : 0 ≤ δ * b := (norm_nonneg _).trans h1
    nlinarith
  have hsum0 : 0 ≤ δ + ‖a / (b : ℂ)‖ * η :=
    add_nonneg hδ0 (mul_nonneg (norm_nonneg _) hη0)
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hβpos.le, div_le_iff₀ hβpos]
  calc ‖(α - a) - a / (b : ℂ) * ((β - b : ℝ) : ℂ)‖
      ≤ (δ + ‖a / (b : ℂ)‖ * η) * b := hnum
    _ = 8 / 7 * (δ + ‖a / (b : ℂ)‖ * η) * (7 / 8 * b) := by ring
    _ ≤ 8 / 7 * (δ + ‖a / (b : ℂ)‖ * η) * β :=
        mul_le_mul_of_nonneg_left hβlo (by positivity)

theorem mSeq_bounds_of_pos {D : ℕ → ℕ} (hD : ∀ n, 1 ≤ n → 3 ≤ D n) {j : ℕ} (hj : 1 ≤ j) :
    2 ≤ mSeq D j ∧ mSeq D j < blockDim D j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact mSeq_bounds hD j'

theorem mSeq_le_add {D : ℕ → ℕ} (hD : ∀ n, 1 ≤ n → 3 ≤ D n) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    mSeq D n ≤ mSeq D (n + d) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    obtain ⟨j', hj'⟩ : ∃ j', n + d = j' + 1 := ⟨n + d - 1, by omega⟩
    have h1 : mSeq D (n + d) ≤ mSeq D (n + d + 1) := by
      rw [hj', mSeq_succ]
      have h2 := three_le_blockDim_succ hD j'
      have h3 := (mSeq_bounds hD j').1
      omega
    exact ih.trans h1

end Pure

section Embed

variable (c : A5Data)

/-- Iterated embedding `K_n → K_{n + d}` along `c.embedBlk`. -/
noncomputable def iterFrom (n : ℕ) : ∀ d : ℕ, Blk c.D n → Blk c.D (n + d)
  | 0 => fun v => v
  | d + 1 => fun v => c.embedBlk (n + d) (iterFrom n d v)

theorem iterFrom_zero (n : ℕ) (v : Blk c.D n) : iterFrom c n 0 v = v := rfl

theorem iterFrom_succ (n d : ℕ) (v : Blk c.D n) :
    iterFrom c n (d + 1) v = c.embedBlk (n + d) (iterFrom c n d v) := rfl

variable {c}

theorem J_iterFrom (hc : IsA5Construction c) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (v : Blk c.D n) :
    c.J (n + d) (iterFrom c n d v) = c.J n v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change c.J (n + d + 1) (c.embedBlk (n + d) (iterFrom c n d v)) = c.J n v
    rw [fact_P4a c hc (n + d) (by omega), ih]

theorem norm_iterFrom (hc : IsA5Construction c) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (v : Blk c.D n) :
    ‖iterFrom c n d v‖ = ‖v‖ := by
  rw [← (c.J (n + d)).norm_map, J_iterFrom hc hn d v, (c.J n).norm_map]

theorem J_iterEmbed (hc : IsA5Construction c) (k : ℕ) (u : Blk c.D 1) :
    c.J (k + 1) (c.iterEmbed k u) = c.J 1 u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change c.J (k + 2) (c.embedBlk (k + 1) (c.iterEmbed k u)) = c.J 1 u
    rw [fact_P4a c hc (k + 1) (by omega), ih]

theorem norm_iterEmbed (hc : IsA5Construction c) (k : ℕ) (u : Blk c.D 1) :
    ‖c.iterEmbed k u‖ = ‖u‖ := by
  rw [← (c.J (k + 1)).norm_map, J_iterEmbed hc k u, (c.J 1).norm_map]

theorem inner_embedBlk (hc : IsA5Construction c) {j : ℕ} (hj : 1 ≤ j) (x y : Blk c.D j) :
    ⟪c.embedBlk j x, c.embedBlk j y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← (c.J (j + 1)).inner_map_map, fact_P4a c hc j hj, fact_P4a c hc j hj, (c.J j).inner_map_map]

theorem norm_embedBlk (hc : IsA5Construction c) {j : ℕ} (hj : 1 ≤ j) (x : Blk c.D j) :
    ‖c.embedBlk j x‖ = ‖x‖ := by
  rw [← (c.J (j + 1)).norm_map, fact_P4a c hc j hj, (c.J j).norm_map]

theorem b_pos (hc : IsA5Construction c) {j : ℕ} (hj : 1 ≤ j) :
    0 < ‖c.T j ^ mSeq c.D j‖ := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hb := mSeq_bounds (fact_D c hc) j'
  exact norm_pos_iff.mpr (T_pow_ne_zero hc j' (mSeq c.D (j' + 1)) hb.2)

end Embed

section SuData

/-- A sequence `η'` extracted from `SatisfiesSu u` for `n ≥ 2` and a test vector `ψ : Blk c.D n`. -/
def GoodEta (c : A5Data) (u : Blk c.D 1) (n : ℕ) (ψ : Blk c.D n) (η' : ℕ → ℝ) : Prop :=
  ∀ j, n + 1 ≤ j →
    0 < η' j ∧ η' j ≤ c.η j ∧
    η' j ≤ ((2 : ℝ) ^ j)⁻¹ ∧
    η' j * ‖ψ‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧
    η' j * ‖u‖ * ‖ψ‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧
    ∀ r, 1 ≤ r → r < blockDim c.D (j - 1) →
      c.τ j * (4 * (blockDim c.D (j - 1) : ℝ) + 6) ≤ η' j * ‖c.T (j - 1) ^ r‖

theorem exists_goodEta {c : A5Data} {u : Blk c.D 1} (hTV : stmt_testvectors)
    (hc : IsA5Construction c) (hP7 : c.HasP7) (hu : u ∉ Set.range (c.T 1))
    (hSu : c.SatisfiesSu u) {k t : ℕ} {ψ : Blk c.D (k + 1)} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (htm : t + 1 ≤ mSeq c.D (k + 1)) (hψ : ψ ∈ c.testSet u k t) :
    ∃ η' : ℕ → ℝ, GoodEta c u (k + 1) ψ η' := by
  obtain ⟨ψ₁, hψ₁set, hψt⟩ := (hTV c u hc hP7 hu).2 k hk
  have hψ₁mem : ψ₁ ∈ c.testSet u k 1 := by
    rw [hψ₁set]
    exact Set.mem_singleton ψ₁
  obtain ⟨hset, hnorm⟩ := hψt t ht htm
  have hψnorm : ‖ψ‖ ≤ ‖ψ₁‖ := by
    rw [hset] at hψ
    rw [Set.mem_singleton_iff.mp hψ]
    exact hnorm
  have hex : ∀ j : ℕ, ∃ ηj : ℝ, k + 2 ≤ j →
      0 < ηj ∧ ηj ≤ c.η j ∧
      ηj ≤ ((2 : ℝ) ^ j)⁻¹ ∧
      ηj * ‖ψ‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧
      ηj * ‖u‖ * ‖ψ‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧
      ∀ r, 1 ≤ r → r < blockDim c.D (j - 1) →
        c.τ j * (4 * (blockDim c.D (j - 1) : ℝ) + 6) ≤ ηj * ‖c.T (j - 1) ^ r‖ := by
    intro j
    by_cases hj : k + 2 ≤ j
    · obtain ⟨ηj, hpos, hle, hbd, hS⟩ := hSu j (by omega)
      have hmain : ηj * (1 + (1 + ‖u‖) * ‖ψ₁‖) ≤ ((2 : ℝ) ^ j)⁻¹ := by
        have h := hbd (k + 1) (by omega) (by omega) ψ₁ hψ₁mem
        simpa only [Nat.add_sub_cancel] using h
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
      have hψ0 : 0 ≤ ‖ψ‖ := norm_nonneg ψ
      have hψ₁0 : 0 ≤ ‖ψ₁‖ := norm_nonneg ψ₁
      have h1 : ηj ≤ ((2 : ℝ) ^ j)⁻¹ := by
        calc ηj = ηj * 1 := (mul_one ηj).symm
          _ ≤ ηj * (1 + (1 + ‖u‖) * ‖ψ₁‖) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hpos.le
          _ ≤ ((2 : ℝ) ^ j)⁻¹ := hmain
      have h2 : ηj * ‖ψ‖ ≤ ((2 : ℝ) ^ j)⁻¹ :=
        (mul_le_mul_of_nonneg_left (by nlinarith : ‖ψ‖ ≤ 1 + (1 + ‖u‖) * ‖ψ₁‖) hpos.le).trans
          hmain
      have h3 : ηj * ‖u‖ * ‖ψ‖ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (by nlinarith : ‖u‖ * ‖ψ‖ ≤ 1 + (1 + ‖u‖) * ‖ψ₁‖)
          hpos.le).trans hmain
      exact ⟨ηj, fun _ => ⟨hpos, hle, h1, h2, h3, hS⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose η' hη' using hex
  exact ⟨η', fun j hj => hη' j hj⟩

theorem goodEta_le_eighth {c : A5Data} {u : Blk c.D 1} {n : ℕ} {ψ : Blk c.D n} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c u n ψ η') {j : ℕ} (hj : n + 1 ≤ j) :
    η' j ≤ 1 / 8 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  exact (hη _ hj).2.1.trans (eta_le hc j')

theorem sum_goodEta_le_eighth {c : A5Data} {u : Blk c.D 1} {n : ℕ} {ψ : Blk c.D n} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c u n ψ η') (d : ℕ) :
    ∑ i ∈ Finset.range d, η' (n + 1 + i) ≤ 1 / 8 := by
  calc ∑ i ∈ Finset.range d, η' (n + 1 + i)
      ≤ ∑ i ∈ Finset.range d, c.η (n + 1 + i) :=
        Finset.sum_le_sum fun i _ => (hη (n + 1 + i) (by omega)).2.1
    _ = ∑ i ∈ Finset.range d, c.η (((n - 1) + i) + 2) :=
        Finset.sum_congr rfl fun i _ => by congr 1; omega
    _ ≤ ∑ j ∈ Finset.range (n - 1), c.η (j + 2) +
          ∑ i ∈ Finset.range d, c.η (((n - 1) + i) + 2) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => eta_nonneg hc j)
    _ = ∑ j ∈ Finset.range (n - 1 + d), c.η (j + 2) :=
        (Finset.sum_range_add (fun j => c.η (j + 2)) (n - 1) d).symm
    _ ≤ 1 / 8 := sum_eta_le hc _

/-- One-level approximation with `Q` at level `j + 1` (`j ≥ n ≥ 2`), bounded via `η' (j + 1)`
and `b_j = ‖T_j^{m_j}‖`. -/
theorem level_step_adj_Su {c : A5Data} {u : Blk c.D 1} {n : ℕ} {ψ : Blk c.D n} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c u n ψ η') {j s : ℕ} (hj : n ≤ j)
    (hs : s + 2 ≤ mSeq c.D j) :
    ∃ Q : Blk c.D (j + 1) →L[ℂ] Blk c.D (j + 1),
      ‖((((c.ε (j + 1)) ^ 2)⁻¹ : ℝ) : ℂ) • c.T (j + 1) ^ (mSeq c.D (j + 1) - s) - Q‖ ≤
        η' (j + 1) * ‖c.T j ^ mSeq c.D j‖ ∧
      ‖Q‖ = ‖c.T j ^ (mSeq c.D j - s)‖ ∧
      (∀ b, Q (c.embedBlk j b) = c.embedBlk j ((c.T j ^ (mSeq c.D j - s)) b)) ∧
      ∀ b, ContinuousLinearMap.adjoint Q (c.embedBlk j b) =
        c.embedBlk j (ContinuousLinearMap.adjoint (c.T j ^ (mSeq c.D j - s)) b) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hb := mSeq_bounds (fact_D c hc) j'
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ :=
    level_estimate_adj c hc (j' + 1) (by omega) (mSeq c.D (j' + 1) - 2 - s)
  have e1 : mSeq c.D (j' + 1) - 2 - s + 2 * blockDim c.D (j' + 1) = mSeq c.D (j' + 2) - s := by
    rw [mSeq_succ]
    omega
  have e2 : mSeq c.D (j' + 1) - 2 - s + 2 = mSeq c.D (j' + 1) - s := by omega
  have hcast : (((c.ε (j' + 2) ^ 2)⁻¹ : ℝ) : ℂ) = ((c.ε (j' + 2) : ℂ) ^ 2)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
  rw [e1] at hQ1
  rw [e2] at hQ2 hQ3 hQ4
  refine ⟨Q, ?_, hQ2, hQ3, fun b => ?_⟩
  · rw [hcast]
    have hτ := tau_nonneg hc j'
    have hp : (4 * ((mSeq c.D (j' + 1) - 2 - s : ℕ) : ℝ) + 6) ≤
        4 * (blockDim c.D (j' + 1) : ℝ) + 6 := by
      have hle : ((mSeq c.D (j' + 1) - 2 - s : ℕ) : ℝ) ≤ blockDim c.D (j' + 1) := by
        exact_mod_cast (show mSeq c.D (j' + 1) - 2 - s ≤ blockDim c.D (j' + 1) by omega)
      linarith
    have hSu := (hη (j' + 2) (by omega)).2.2.2.2.2 (mSeq c.D (j' + 1)) (by omega) hb.2
    calc ‖((c.ε (j' + 2) : ℂ) ^ 2)⁻¹ • c.T (j' + 2) ^ (mSeq c.D (j' + 2) - s) - Q‖
        ≤ (4 * ((mSeq c.D (j' + 1) - 2 - s : ℕ) : ℝ) + 6) * c.τ (j' + 2) := hQ1
      _ ≤ (4 * (blockDim c.D (j' + 1) : ℝ) + 6) * c.τ (j' + 2) :=
          mul_le_mul_of_nonneg_right hp hτ
      _ = c.τ (j' + 2) * (4 * (blockDim c.D (j' + 1) : ℝ) + 6) := mul_comm _ _
      _ ≤ η' (j' + 2) * ‖c.T (j' + 1) ^ mSeq c.D (j' + 1)‖ := hSu
  · rw [adjoint_pow]
    exact hQ4 b

/-- Approximation of `c.A ^ r` by `c.hat j (c.T j ^ r)` for `r ≤ mSeq c.D j` and `j ≥ n ≥ 2`,
using `η' (j + 1)` and `b_j = ‖T_j^{m_j}‖`. -/
theorem A_step_Su {c : A5Data} {u : Blk c.D 1} {n : ℕ} {ψ : Blk c.D n} {η' : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c u n ψ η') {j r : ℕ} (hj : n ≤ j)
    (hr : r ≤ mSeq c.D j) :
    ‖c.A ^ r - c.hat j (c.T j ^ r)‖ ≤ η' (j + 1) * ‖c.T j ^ mSeq c.D j‖ := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hb := mSeq_bounds (fact_D c hc) j'
  have hT1 : ‖c.hat (j' + 1) (c.T (j' + 1))‖ ≤ 1 := by
    rw [(fact_P4b c hc (j' + 1) (by omega) _).1]
    exact fact_P2b c hc (j' + 1) (by omega)
  have hAT : ‖c.A - c.hat (j' + 1) (c.T (j' + 1))‖ ≤ 2 * c.τ (j' + 2) :=
    fact_AT c hc (j' + 1) (by omega)
  have hτ := tau_nonneg hc j'
  have hrle : (r : ℝ) ≤ blockDim c.D (j' + 1) := by
    exact_mod_cast (show r ≤ blockDim c.D (j' + 1) by omega)
  have hd0 : (0 : ℝ) ≤ blockDim c.D (j' + 1) := Nat.cast_nonneg _
  have hSu := (hη (j' + 2) (by omega)).2.2.2.2.2 (mSeq c.D (j' + 1)) (by omega) hb.2
  rw [map_pow]
  calc ‖c.A ^ r - c.hat (j' + 1) (c.T (j' + 1)) ^ r‖
      ≤ (r : ℝ) * ‖c.A - c.hat (j' + 1) (c.T (j' + 1))‖ :=
        norm_pow_sub_pow_le (fact_A1 c hc) hT1 r
    _ ≤ (r : ℝ) * (2 * c.τ (j' + 2)) := mul_le_mul_of_nonneg_left hAT (Nat.cast_nonneg r)
    _ ≤ c.τ (j' + 2) * (4 * (blockDim c.D (j' + 1) : ℝ) + 6) := by
        nlinarith [mul_le_mul_of_nonneg_right hrle hτ]
    _ ≤ η' (j' + 2) * ‖c.T (j' + 1) ^ mSeq c.D (j' + 1)‖ := hSu

end SuData

end DistC5

end ISP
