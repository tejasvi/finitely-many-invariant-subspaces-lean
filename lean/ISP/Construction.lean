import ISP.Spec10
import ISP.ThmAB

/-!
# Lemma 3.4, the properties `PropsA5S`, and Theorems A and B for the operators of the construction of [10]

Let the data `c` satisfy the facts (P1)–(P4) and condition (S) (`IsA5Construction c`).

* `A` is a norm limit of nilpotent operators: `T̂_n^{d_n} = (T_n^{d_n})^ = 0`, and
  `‖A − T̂_{m+1}‖ ≤ 2 τ_{m+2} < ε` once `η_{m+2} < ε/2`, because (S) with `k = 1` gives
  `6 τ_{m+2} ≤ (4 d_{m+1} + 6) τ_{m+2} ≤ η_{m+2} ‖T_{m+1}‖ ≤ η_{m+2}`, and `η_n → 0` since `∑ η_n < ∞`.
* **Lemma 3.4** follows from its general form for transitive `A`; under (Q), the general Neumann-bound argument
  applies with `N_n = T̂_n` and `R_n = ∑_{k < d_n} n^{k+1} ‖T_n^k‖ > 0` (the term `k = 0` is `n ‖T_n^0‖ > 0`, as
  `T_n^0 ≠ 0`), since `‖T̂_n^k‖ = ‖T_n^k‖` and `‖A − T̂_n‖ ≤ 2 τ_{n+1} ≤ 1/(2 R_n)`.
* `PropsA5S A` follows from the primitive properties: Lemma 3.1 (with `m'_n = m_{n+1}`, `ξ' = J_1 ξ`,
  `ζ' = J_1 ζ`), Lemma 3.3 with `s = 1`, and the nilpotent approximation.
* Theorems A and B then apply to `A`; for the second part of Theorem A, (Q) makes `A` quasinilpotent.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace ConstructionProof

variable {c : A5Data}

/-- `d_m ≥ 1`. -/
theorem one_le_blockDim (hD : ∀ n, 1 ≤ n → 3 ≤ c.D n) : ∀ m, 1 ≤ blockDim c.D m
  | 0 => le_rfl
  | m + 1 => by
      have h1 := one_le_blockDim hD m
      have h2 := hD (m + 1) (by omega)
      show 1 ≤ blockDim c.D m * c.D (m + 1)
      calc 1 = 1 * 1 := rfl
        _ ≤ blockDim c.D m * c.D (m + 1) := Nat.mul_le_mul h1 (by omega)

/-- `d_{m+1} ≥ 3`. -/
theorem three_le_blockDim (hD : ∀ n, 1 ≤ n → 3 ≤ c.D n) (m : ℕ) : 3 ≤ blockDim c.D (m + 1) := by
  have h1 := one_le_blockDim hD m
  have h2 := hD (m + 1) (by omega)
  show 3 ≤ blockDim c.D m * c.D (m + 1)
  calc 3 = 1 * 3 := rfl
    _ ≤ blockDim c.D m * c.D (m + 1) := Nat.mul_le_mul h1 h2

/-- `m_n ≥ 2`. -/
theorem two_le_mSeq (hD : ∀ n, 1 ≤ n → 3 ≤ c.D n) : ∀ n, 2 ≤ mSeq c.D n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
      have h := one_le_blockDim hD (n + 1)
      show 2 ≤ mSeq c.D (n + 1) - 2 + 2 * blockDim c.D (n + 1)
      omega

/-- `A` is a norm limit of the nilpotent operators `T̂_n`. -/
theorem nilp_approx (hc : IsA5Construction c) :
    ∀ ε : ℝ, 0 < ε → ∃ (N : ell2 →L[ℂ] ell2) (k : ℕ), N ^ k = 0 ∧ ‖c.A - N‖ < ε := by
  obtain ⟨hD, hT, -, -, hT1, -, -, -, -, hA, hη, hsum, -, hS⟩ := hc
  intro ε hε
  have hlim : Tendsto (fun n => c.η (n + 2)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  have hd3 : 3 ≤ blockDim c.D (m + 1) := three_le_blockDim hD m
  have hS1 : c.τ (m + 2) * (4 * blockDim c.D (m + 1) + 6) ≤ c.η (m + 2) * ‖c.T (m + 1) ^ 1‖ :=
    hS (m + 2) 1 (by omega) le_rfl (show 1 < blockDim c.D (m + 1) by omega)
  have hAm : ‖c.A - c.hat (m + 1) (c.T (m + 1))‖ ≤ 2 * c.τ (m + 2) := hA (m + 1) (by omega)
  have hτ0 : 0 ≤ c.τ (m + 2) := by
    have h0 := norm_nonneg (c.A - c.hat (m + 1) (c.T (m + 1)))
    linarith
  have hTn : ‖c.T (m + 1) ^ 1‖ ≤ 1 := by rw [pow_one]; exact hT1 (m + 1) (by omega)
  have hη0 : 0 ≤ c.η (m + 2) := (hη (m + 2) (by omega)).le
  have hd0 : (0 : ℝ) ≤ (blockDim c.D (m + 1) : ℝ) := Nat.cast_nonneg _
  have h1 : c.τ (m + 2) * 6 ≤ c.τ (m + 2) * (4 * blockDim c.D (m + 1) + 6) :=
    mul_le_mul_of_nonneg_left (by linarith) hτ0
  have h2 : c.η (m + 2) * ‖c.T (m + 1) ^ 1‖ ≤ c.η (m + 2) := by
    calc c.η (m + 2) * ‖c.T (m + 1) ^ 1‖ ≤ c.η (m + 2) * 1 := mul_le_mul_of_nonneg_left hTn hη0
      _ = c.η (m + 2) := mul_one _
  refine ⟨c.hat (m + 1) (c.T (m + 1)), blockDim c.D (m + 1), ?_, ?_⟩
  · rw [← map_pow, (hT (m + 1) (by omega)).1, map_zero]
  · linarith

end ConstructionProof

open ConstructionProof

/-- **Lemma 3.4** for the construction, from its general forms. -/
theorem abasic_construction_of (h1 : stmt_abasic_gen.{0}) (h2 : stmt_abasic_qn_gen.{0}) :
    stmt_abasic_construction := by
  intro c hc htr
  obtain ⟨hinj, hdense, hncl, hnu, hns, hev, hev'⟩ :=
    h1 ell2 c.A ThmABProof.ell2_not_finiteDimensional htr (nilp_approx hc)
  refine ⟨hinj, hdense, hncl, hnu, hns, hev, hev', fun hQ => ?_⟩
  have hD := hc.1
  obtain ⟨-, hT, -, -, -, -, -, hhat, -, hA, -⟩ := hc
  apply h2 ell2 c.A
  intro n hn
  set R : ℝ := ∑ k ∈ Finset.range (blockDim c.D n), (n : ℝ) ^ (k + 1) * ‖c.T n ^ k‖ with hR
  have hd : 0 < blockDim c.D n := one_le_blockDim hD n
  have hRpos : 0 < R := by
    have hterm : 0 < (n : ℝ) ^ (0 + 1) * ‖c.T n ^ 0‖ := by
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact mul_pos (pow_pos hn' _) (norm_pos_iff.mpr ((hT n hn).2 0 hd))
    calc 0 < (n : ℝ) ^ (0 + 1) * ‖c.T n ^ 0‖ := hterm
      _ ≤ R := by
        rw [hR]
        exact Finset.single_le_sum (f := fun k => (n : ℝ) ^ (k + 1) * ‖c.T n ^ k‖)
          (fun k _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (norm_nonneg _))
          (Finset.mem_range.mpr hd)
  refine ⟨c.hat n (c.T n), blockDim c.D n, R, ?_, ?_, hRpos, ?_⟩
  · rw [← map_pow, (hT n hn).1, map_zero]
  · apply le_of_eq
    rw [hR]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_pow, (hhat n hn (c.T n ^ k)).1]
  · have hQn := hQ n hn
    have hAn := hA n hn
    rw [← hR] at hQn
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (c.A - c.hat n (c.T n))]

/-- The operator of the construction has the properties `PropsA5S`, if it is transitive, from the primitive
properties, Lemma 3.1 and Lemma 3.3 for the construction. -/
theorem propsA5S_of_construction_of (hp : stmt_props_of_primitive) (h31 : stmt_lem_persistent)
    (h33 : stmt_lem_ratios) : stmt_propsA5S_of_construction := by
  intro c hc htr
  have hD := hc.1
  obtain ⟨hm, ξ, ζ, hξ, hζ, hpers⟩ := h31 c hc
  refine hp c.A htr ?_ (nilp_approx hc)
  refine ⟨fun n => mSeq c.D (n + 1), c.J 1 ξ, c.J 1 ζ, hm.comp (tendsto_add_atTop_nat 1), ?_, ?_,
    fun n => hpers (n + 1) (by omega), ?_⟩
  · rw [LinearIsometry.norm_map]; exact hξ
  · rw [LinearIsometry.norm_map]; exact hζ
  · obtain ⟨B, hB⟩ := h33 c hc 1
    refine ⟨B, ?_⟩
    rintro r ⟨n, rfl⟩
    exact hB ⟨n + 1, by omega, le_trans (by norm_num) (two_le_mSeq hD (n + 1)), rfl⟩

/-- **Theorem A**, first part, for the construction. -/
theorem thmA_first_construction_of (hA : stmt_thmA_first) (hP : stmt_propsA5S_of_construction) :
    stmt_thmA_first_construction :=
  fun c hc htr => hA c.A (hP c hc htr)

/-- **Theorem A**, second part, for the construction under (Q). -/
theorem thmA_second_construction_of (hA2 : stmt_thmA_second) (hP : stmt_propsA5S_of_construction)
    (h34 : stmt_abasic_construction) : stmt_thmA_second_construction :=
  fun c hc hQ htr => hA2 c.A (hP c hc htr) ((h34 c hc htr).2.2.2.2.2.2.2 hQ)

/-- **Theorem B** for the construction. -/
theorem thmB_construction_of (hB : stmt_thmB) (hP : stmt_propsA5S_of_construction) :
    stmt_thmB_construction :=
  fun c hc htr => hB c.A (hP c hc htr)

end ISP
