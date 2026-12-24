import FinInv.Q81Small
import FinInv.Base0E

/-!
# The joining lemma for a set with small polynomials

`joining_small`: the joining lemma `FinInv.Base0.joining'` with the hypothesis `SmallPoly Σ 0` (`FinInv/SpecQ81.lean`)
in place of the condition that `Σ` lies in a disc with `0` on its boundary. The proof is the same; the small polynomials
are those of `uniform_small` (`FinInv/Q81Small.lean`). The element `T'` of the general statement plays no role here; it
is an element of the zero algebra.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Q81

open Polynomial FinInv.Base0 ISP.Base41

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {S : E →L[ℂ] E} {v : I → E} {d : ℕ}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **The joining lemma** for levels close to `V W V^* + N`, if there are small polynomials on `Σ`. -/
theorem joining_small [Nonempty I] (h : IsLevel S v d) {Sig : Set ℂ} (hJ : SmallPoly Sig 0)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) [Subsingleton A] (T' : A) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (W : Cop E (n + 1) →L[ℂ] Cop E (n + 1))
      (hW : IsLevel W (fun i => (emb 0 (v i) : Cop E (n + 1))) ((n + 2) * d)),
      (∀ i, hW.pr i = pg h (n + 1) i) ∧
      (∀ (i : I) (ξ : Cop E (n + 1)) (g : E), pg h (n + 1) i ξ = ξ → ξ 0 ≠ 0 → h.pr i g = g →
        ∃ q : ℂ[X], X ^ Fintype.card (I × Bool) ∣ q ∧ aeval W q ξ = emb (Fin.last (n + 1)) g) ∧
      ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {E' κ : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] [Fintype κ]
          (V : Cop E (n + 1) →ₗᵢ[ℂ] E') {r : κ → E'} {ν : κ → ℂ}, Orthonormal ℂ r → (∀ k, iadj V (r k) = 0) →
          (∀ k, ν k ∈ Sig) → ∀ {S' : E' →L[ℂ] E'} {v' : I → E'} {d' : ℕ} (hS' : IsLevel S' v' d'),
          ‖S' - (cj V W + dgo r ν)‖ < θ → ‖S' - (gam V S + dgo r ν)‖ ≤ δ ∧
          ∀ U ∈ h.WW (Fintype.card (I × Bool)), ∀ U' ∈ h.WW (Fintype.card (I × Bool)), ∃ q : ℂ[X],
            X ^ Fintype.card (I × Bool) ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧ ‖aeval T' q‖ ≤ ε ∧
            aeval S' q ∈ hS'.WW (Fintype.card (I × Bool)) ∧ ‖aeval S' q - cj V (dl (n + 1) U U')‖ ≤ δ := by
  obtain ⟨n, W, hW, h1, h2, h3, C₀, hC₀, h4⟩ := exists_lift_W h hδ hδ1
  have hε' : 0 < min ε (δ / 8) := lt_min hε (by linarith)
  set m := (n + 2) * d with hm
  obtain ⟨C₁, hC₁, hh2⟩ := uniform_small hJ m (c := C₀) (by linarith) hε'
  set C := C₁ + 1 with hC
  have hC0 : 0 < C := by linarith
  refine ⟨n, W, hW, h1, h2, min (δ / 2) (δ / (8 * C)), by positivity, C, hC0, ?_⟩
  intro E' κ _ _ _ _ V r ν hr hrV hν S' v' d' hS' hθ
  have hθ1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2 := lt_of_lt_of_le hθ (min_le_right _ _)
  refine ⟨?_, fun U hU U' hU' => ?_⟩
  · have e : S' - (gam V S + dgo r ν) = (S' - (cj V W + dgo r ν)) + cj V (W - xop S (n + 1)) := by
      rw [cj_sub, gam]
      abel
    rw [e]
    have := (norm_cj_le V (W - xop S (n + 1))).trans h3
    refine (norm_add_le _ _).trans ?_
    linarith
  · obtain ⟨q₀, hq1, hq2, hq3⟩ := h4 U hU U' hU'
    have hB : 0 < Fintype.card (I × Bool) := Fintype.card_pos
    have hq0 : q₀.coeff 0 = 0 := X_pow_dvd_iff.1 hq1 0 hB
    set p := cut m q₀ with hp
    have hp0 : p.coeff 0 = 0 := by rw [hp, coeff_cut, hq0, ite_self]
    have hpc : ∀ i, ‖p.coeff i‖ ≤ C₀ := fun i => by
      rw [hp, coeff_cut]
      split_ifs
      · exact (norm_coeff_le_wt hq0 i).trans hq2
      · rw [norm_zero]
        linarith
    have hpB : X ^ Fintype.card (I × Bool) ∣ p := X_pow_dvd_iff.2 fun k hk => by
      rw [hp, coeff_cut, X_pow_dvd_iff.1 hq1 k hk, ite_self]
    have hpm : ∀ i, m ≤ i → p.coeff i = 0 := fun i hi => by rw [hp, coeff_cut, ite_eq_right (by omega)]
    obtain ⟨q, hh1, hqp, g1, g2⟩ := hh2 p hp0 hpm hpc
    have g3 : ‖aeval T' q‖ ≤ min ε (δ / 8) := by
      rw [Subsingleton.elim (aeval T' q) 0, norm_zero]
      exact hε'.le
    -- `X ^ B` divides `q`: if `m ≤ B`, then `p = 0`
    have hqB : X ^ Fintype.card (I × Bool) ∣ q := by
      rcases le_total m (Fintype.card (I × Bool)) with hmB | hmB
      · have h9 : p = 0 := by
          ext i
          rw [coeff_zero]
          rcases Nat.lt_or_ge i m with hi | hi
          · exact X_pow_dvd_iff.1 hpB i (by omega)
          · exact hpm i hi
        rw [hqp h9]
        exact dvd_zero _
      · have h9 : q = p + (q - p) := by ring
        rw [h9]
        exact dvd_add hpB ((pow_dvd_pow X hmB).trans hh1)
    have hqc : q.coeff 0 = 0 := X_pow_dvd_iff.1 hqB 0 hB
    -- the value at `W` has not changed
    have hqW : aeval W q = aeval W q₀ := by
      have e1 : aeval W p = aeval W q₀ := by
        rw [aeval_eq_sum_of_pow hW.pow, aeval_eq_sum_of_pow hW.pow]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [hp, coeff_cut, ite_eq_left (Finset.mem_range.1 hl)]
      obtain ⟨g, hg⟩ := hh1
      have e2 : q = p + g * X ^ m := by
        linear_combination hg
      rw [e2, map_add, map_mul, map_pow, aeval_X, hW.pow, mul_zero, add_zero, e1]
    set Δ := cj V (dl (n + 1) U U') with hΔ
    have hΔ1 : ‖Δ‖ ≤ 1 := (norm_cj_le V _).trans (norm_dl_le zero_le_one hU.1 hU'.1)
    set A₀ := cj V W + dgo r ν with hA₀
    have hA₀n : ‖A₀‖ ≤ 1 := norm_cj_add_dgo_le hr hrV zero_le_one hW.norm.le fun k =>
      (hS8 _ (hν k)).trans (by norm_num)
    have hqA : aeval A₀ q - Δ = cj V (aeval W q₀ - dl (n + 1) U U') + dgo r fun k => q.eval (ν k) := by
      rw [hA₀, aeval_add_dgo hr (fun k => by rw [cj_apply, hrV k, map_zero, map_zero])
        (fun k x => by rw [cj_apply]; exact inner_V_r hrV k _) ν hqc, aeval_cj V W hqc, hqW, cj_sub]
      abel
    have h5 : ‖aeval S' q - Δ‖ ≤ δ / 4 := by
      have e : aeval S' q - Δ = (aeval S' q - aeval A₀ q) + (aeval A₀ q - Δ) := by abel
      have h6 : ‖aeval S' q - aeval A₀ q‖ ≤ δ / 8 := by
        refine (price hS'.norm.le hA₀n q).trans ?_
        calc wt q * ‖S' - A₀‖ ≤ C * (δ / (8 * C)) :=
              mul_le_mul (g1.trans (by linarith)) hθ2.le (norm_nonneg _) hC0.le
          _ = δ / 8 := by field_simp
      have h7 : ‖aeval A₀ q - Δ‖ ≤ δ / 8 := by
        rw [hqA]
        exact norm_cj_add_dgo_le hr hrV (by linarith) hq3 fun k => (g2 _ (hν k)).trans (min_le_right _ _)
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    have h6 : ‖aeval S' q‖ ≤ 1 + δ / 4 := by
      have : ‖aeval S' q‖ ≤ ‖aeval S' q - Δ‖ + ‖Δ‖ := by simpa using norm_add_le (aeval S' q - Δ) Δ
      linarith
    set s : ℝ := (1 + δ / 4)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hs2 : s * (1 + δ / 4) = 1 := inv_mul_cancel₀ (by positivity)
    have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hd1 : X ^ Fintype.card (I × Bool) ∣ (s : ℂ) • q := by
      rw [smul_eq_C_mul]
      exact hqB.mul_left _
    refine ⟨(s : ℂ) • q, hd1, ?_, fun z hz => ?_, ?_, hS'.aeval_mem_WW hd1 ?_, ?_⟩
    · rw [wt_smul, hsn]
      nlinarith [wt_nonneg q]
    · rw [eval_smul, smul_eq_mul, norm_mul, hsn]
      have h7 := (g2 z hz).trans (min_le_left _ _)
      nlinarith [norm_nonneg (q.eval z)]
    · rw [map_smul, norm_smul, hsn]
      have h7 := g3.trans (min_le_left _ _)
      nlinarith [norm_nonneg (aeval T' q)]
    · rw [map_smul, norm_smul, hsn]
      nlinarith
    · have e : aeval S' ((s : ℂ) • q) - Δ = (s : ℂ) • (aeval S' q - Δ) - ((1 - s : ℝ) : ℂ) • Δ := by
        rw [map_smul, smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
        abel
      have h7 : ‖((1 - s : ℝ) : ℂ) • Δ‖ ≤ (1 - s) * 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hΔ1 (by linarith)
      have h8 : ‖(s : ℂ) • (aeval S' q - Δ)‖ ≤ δ / 4 := by
        rw [norm_smul, hsn]
        nlinarith [norm_nonneg (aeval S' q - Δ)]
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      nlinarith

end FinInv.Q81
