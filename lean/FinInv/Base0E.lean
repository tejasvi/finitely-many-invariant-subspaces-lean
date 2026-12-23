import FinInv.Base0C
import FinInv.Base0D
import ISP.Base41J

/-!
# One step of the recursion with a diagonal part

`Σ` is a connected compact set with `0 ∈ Σ ⊆ {|z| ≤ 1/8}` and `|z - z₀| ≤ |z₀|` on `Σ` for some `z₀ ≠ 0`. `T'` is an
element of a complex Banach algebra, in the application a bounded operator on a Hilbert space, with `0 ∉ σ(T')` and `|z
- z₀| ≤ |z₀|` on `σ(T')`.

* `joining'`: the joining lemma (`ISP.Base41.joining`) for levels close to `V W V^* + N`, where `N = dgo r ν` is a
  diagonal operator with entries in `Σ` on an orthonormal family orthogonal to the range of `V`. The polynomials `q` are
  in addition small on `Σ` and at `T'`. This corresponds to Proposition 4.5 of T. S. Tomar, "Operators with finitely
  many invariant subspaces". The polynomials of `ISP.Base41.exists_lift_W` are cut off at the order of nilpotency of `W`
  and multiplied by the polynomial of `exists_small`; this does not change their values at `W`.
* `NLink`: a link (`ISP.Base41.Link`) together with the data of a diagonal operator.
* `Good'`: what one step provides, for even `n` (only copies) and for odd `n` (one relation and one point `ζ ∈ Σ`).
  In particular (`lift`) it provides polynomials `q` whose values at the new operator are close to prescribed operators
  on the first and the last copy, with `|q| ≤ 1 / (n + 2)` on `Σ` and `‖q(T')‖ ≤ 1 / (n + 2)`.
  `exists_next'`: such a step exists. For odd `n` it is `ISP.Base41.graph_step` followed by `append_step` with the
  operators of `exists_nil_near_diag`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial ISP.Base41

/-! ### Cutting off polynomials -/

/-- The part of `p` of degree less than `m`. -/
noncomputable def cut (m : ℕ) (p : ℂ[X]) : ℂ[X] := ∑ i ∈ Finset.range m, C (p.coeff i) * X ^ i

theorem coeff_cut (m : ℕ) (p : ℂ[X]) (k : ℕ) : (cut m p).coeff k = if k < m then p.coeff k else 0 := by
  rw [cut, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi.symm, mul_zero]
    · intro h'
      exact absurd (Finset.mem_range.2 h) h'
  · refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [ite_eq_right (by omega), mul_zero]

theorem natDegree_cut_le (m : ℕ) (p : ℂ[X]) : (cut m p).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  rw [coeff_cut, ite_eq_right (by omega)]

theorem norm_coeff_le_wt {p : ℂ[X]} (h0 : p.coeff 0 = 0) (i : ℕ) : ‖p.coeff i‖ ≤ wt p := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h0, norm_zero]
    exact wt_nonneg p
  rcases le_or_gt i p.natDegree with h | h
  · have h1 : (i : ℝ) * ‖p.coeff i‖ ≤ wt p :=
      Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * ‖p.coeff j‖) (fun _ _ => by positivity)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    have h2 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    nlinarith [norm_nonneg (p.coeff i)]
  · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]
    exact wt_nonneg p

/-! ### The joining lemma -/

section Joining

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {S : E →L[ℂ] E} {v : I → E} {d : ℕ}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **The joining lemma** for levels close to `V W V^* + N`. -/
theorem joining' [Nonempty I] (h : IsLevel S v d) {Sig : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hSz : ∀ z ∈ Sig, ‖z - z₀‖ ≤ ‖z₀‖) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) [CompleteSpace A] (T' : A)
    (hT0 : (0 : ℂ) ∉ spectrum ℂ T') (hTz : ∀ z ∈ spectrum ℂ T', ‖z - z₀‖ ≤ ‖z₀‖) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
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
  obtain ⟨hh, hh1, C₁, hC₁, hh2⟩ := exists_small hz₀ hSz (fun z hz => (hS8 z hz).trans (by norm_num)) T' hT0 hTz
    m m (c := C₀) (by linarith) hε'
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
    obtain ⟨g1, g2, g3⟩ := hh2 p hp0 (natDegree_cut_le m q₀) hpc
    set q := p * hh with hq
    have hqB : X ^ Fintype.card (I × Bool) ∣ q := hpB.mul_right _
    have hqc : q.coeff 0 = 0 := X_pow_dvd_iff.1 hqB 0 hB
    -- the value at `W` has not changed
    have hqW : aeval W q = aeval W q₀ := by
      have e1 : aeval W p = aeval W q₀ := by
        rw [aeval_eq_sum_of_pow hW.pow, aeval_eq_sum_of_pow hW.pow]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [hp, coeff_cut, ite_eq_left (Finset.mem_range.1 hl)]
      obtain ⟨g, hg⟩ := hh1
      have e2 : q = p + p * g * X ^ m := by
        rw [hq]
        linear_combination p * hg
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

end Joining

/-! ### Composition of isometries -/

section Comp

variable {F F' F'' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
  [NormedAddCommGroup F''] [InnerProductSpace ℂ F''] [FiniteDimensional ℂ F'']

theorem iadj_comp (V : F →ₗᵢ[ℂ] F') (V' : F' →ₗᵢ[ℂ] F'') (y : F'') :
    iadj (V'.comp V) y = iadj V (iadj V' y) := by
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_iadj, inner_iadj, inner_iadj]
  rfl

theorem cj_comp (V : F →ₗᵢ[ℂ] F') (V' : F' →ₗᵢ[ℂ] F'') (T : F →L[ℂ] F) : cj (V'.comp V) T = cj V' (cj V T) :=
  ContinuousLinearMap.ext fun y => by
    rw [cj_apply, iadj_comp]
    rfl

end Comp

/-! ### The step -/

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- A link together with the data of a diagonal operator: an index set, vectors and entries. -/
structure NLink (L L' : Lv I) extends Link L L' where
  /-- The index set of the orthonormal family. -/
  κ : Type
  [fκ : Fintype κ]
  /-- The orthonormal family. -/
  r : κ → L'.E
  /-- The entries of the diagonal operator. -/
  ν : κ → ℂ

attribute [instance] NLink.fκ

/-- What one step of the recursion provides. The polynomials of the field `lift` are small on `Σ` and at `T'`: both
`|q|` on `Σ` and `‖q(T')‖` are at most `1 / (n + 2)`. -/
structure Good' (Sig : Set ℂ) (T' : A) (n : ℕ) (rel : I × I × I) (ζ : ℂ) (L : Lv I) (lam : ℝ) (L' : Lv I)
    (lam' : ℝ) (K : NLink L L') : Prop where
  ortho : Orthonormal ℂ K.r
  range : ∀ k, iadj K.V (K.r k) = 0
  full : Full K.V K.r
  mem : ∀ k, K.ν k ∈ Sig
  near : ‖L'.S - (gam K.V L.S + dgo K.r K.ν)‖ ≤ lam / 2
  lift : ∃ C : ℝ, 0 < C ∧ C * lam' ≤ 1 / ((n : ℝ) + 2) ∧ ∀ U ∈ L.lev.WW (Fintype.card (I × Bool)),
    ∀ U' ∈ L.lev.WW (Fintype.card (I × Bool)), ∃ q : ℂ[X], X ^ Fintype.card (I × Bool) ∣ q ∧ wt q ≤ C ∧
      (∀ z ∈ Sig, ‖q.eval z‖ ≤ 1 / ((n : ℝ) + 2)) ∧ ‖aeval T' q‖ ≤ 1 / ((n : ℝ) + 2) ∧
      aeval L'.S q ∈ L'.lev.WW (Fintype.card (I × Bool)) ∧ ‖aeval L'.S q - cj K.V (dl (K.n + 1) U U')‖ ≤ lam / 2
  pos : 0 < lam'
  half : lam' ≤ lam / 2
  small : 2 * (L'.d : ℝ) * lam' ≤ (((n : ℝ) + 2) ^ L'.d)⁻¹
  dim : L.d < L'.d
  block : ∀ i x, L.lev.pr i x = x → L'.lev.pr i (jmp K.V x) = jmp K.V x
  perp : ∀ P : I → Prop, (P rel.2.1 → P rel.2.2 → P rel.1) → ∀ u : L.E,
    (∀ j, P j → ∀ g, L.lev.pr j g = g → inner ℂ g u = 0) →
      ∃ u' : L'.E, (∀ j, P j → ∀ g, L'.lev.pr j g = g → inner ℂ g u' = 0) ∧
        ‖u' - jmp K.V u‖ ≤ (1 / 2 : ℝ) ^ (n + 4) * ‖u‖
  test : Even n → ∃ ϖ : ℝ, 0 < ϖ ∧ lam' ≤ ϖ / (4 * ((n : ℝ) + 1)) ∧
    ∀ x y : L'.E, ‖x‖ ≤ (n : ℝ) + 1 → ‖y‖ ≤ (n : ℝ) + 1 →
    (∀ z z' : L.E, ‖lm K.V x - z‖ < 1 / ((n : ℝ) + 1) → ‖lp' K.V y - z'‖ < 1 / ((n : ℝ) + 1) → Linked L.lev z z') →
      ∃ U ∈ L'.lev.WW (Fintype.card (I × Bool)), ϖ ≤ (inner ℂ y (U x)).re
  join : ¬ Even n → ∀ x, L.lev.pr rel.1 x = x → ∃ y y', L'.lev.pr rel.2.1 y = y ∧ L'.lev.pr rel.2.2 y' = y' ∧
    ‖jmp K.V x - (y + y')‖ ≤ (1 / 2 : ℝ) ^ (n + 4) * ‖x‖
  free : ¬ Even n → ∀ j, ∃ k, K.ν k = ζ ∧ L'.lev.pr j (K.r k) = K.r k ∧
    ∀ i, i ≠ j → ∀ x, L'.lev.pr i x = x → inner ℂ x (K.r k) = 0

/-- The step exists. -/
theorem exists_next' [Nonempty I] {Sig : Set ℂ} (hS : IsConnected Sig) (hS0 : (0 : ℂ) ∈ Sig) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hSz : ∀ z ∈ Sig, ‖z - z₀‖ ≤ ‖z₀‖) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) [CompleteSpace A] (T' : A)
    (hT0 : (0 : ℂ) ∉ spectrum ℂ T') (hTz : ∀ z ∈ spectrum ℂ T', ‖z - z₀‖ ≤ ‖z₀‖) (n : ℕ) (rel : I × I × I)
    {ζ : ℂ} (hζ : ζ ∈ Sig)
    (L : Lv I) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃ (L' : Lv I) (lam' : ℝ) (K : NLink L L'), Good' Sig T' n rel ζ L lam L' lam' K := by
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  obtain ⟨N, W, hW, hpr, htr, θ, hθ, C, hC0, hlift⟩ := joining' L.lev hz₀ hSz hS8 T' hT0 hTz (δ := lam / 2)
    (ε := 1 / ((n : ℝ) + 2)) (by linarith) (by linarith) (by positivity)
  have hd := L.lev.pos
  -- a common choice of the next number
  have hnum : ∀ (d' : ℕ) (ϖ : ℝ), 0 < d' → 0 < ϖ → ∃ lam' : ℝ, 0 < lam' ∧ lam' ≤ lam / 2 ∧
      2 * (d' : ℝ) * lam' ≤ (((n : ℝ) + 2) ^ d')⁻¹ ∧ C * lam' ≤ 1 / ((n : ℝ) + 2) ∧ lam' ≤ ϖ := by
    intro d' ϖ hd' hϖ
    have hd'' : (0 : ℝ) < 2 * d' := by
      have : (0 : ℝ) < d' := by exact_mod_cast hd'
      linarith
    refine ⟨min (min (lam / 2) ϖ) (min ((((n : ℝ) + 2) ^ d')⁻¹ / (2 * d')) (1 / ((n : ℝ) + 2) / C)), ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min (by linarith) hϖ) (lt_min (by positivity) (by positivity))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hd''.le).trans (le_of_eq ?_)
      exact mul_div_cancel₀ _ hd''.ne'
    · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC0.le).trans (le_of_eq ?_)
      exact mul_div_cancel₀ _ hC0.ne'
    · exact (min_le_left _ _).trans (min_le_right _ _)
  rcases Nat.even_or_odd n with hn | hn
  · -- only copies
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ϖ, hϖ, hdet⟩ := detect L.lev hW hpr htr hη
    obtain ⟨lam', a1, a2, a3, a4, a5⟩ := hnum ((N + 2) * L.d) (ϖ / (4 * ((n : ℝ) + 1))) hW.pos (by positivity)
    let L' : Lv I := { E := Cop L.E (N + 1), S := W, v := fun i => emb 0 (L.v i), d := (N + 2) * L.d, lev := hW }
    let V : Cop L.E (N + 1) →ₗᵢ[ℂ] L'.E := LinearIsometry.id
    let r : Fin 0 → L'.E := Fin.elim0
    let ν : Fin 0 → ℂ := Fin.elim0
    have hr : Orthonormal ℂ r := ⟨fun i => i.elim0, fun i => i.elim0⟩
    have hrV : ∀ k, iadj V (r k) = 0 := fun k => k.elim0
    have hν : ∀ k, ν k ∈ Sig := fun k => k.elim0
    have hdg : dgo r ν = 0 := by
      rw [dgo]
      exact Finset.sum_eq_zero fun k _ => k.elim0
    have hcj : cj V W = W := ContinuousLinearMap.ext fun x => cj_apply_map V W x
    obtain ⟨b1, b2⟩ := hlift V hr hrV hν hW (by rw [hcj, hdg, add_zero, sub_self, norm_zero]; exact hθ)
    have hV : ∀ x, iadj V x = x := fun x => iadj_apply V x
    refine ⟨L', lam', { n := N, V := V, κ := Fin 0, r := r, ν := ν }, ?_⟩
    refine
      { ortho := hr
        range := hrV
        full := fun x => ?_
        mem := hν
        near := b1
        lift := ⟨C, hC0, a4, b2⟩
        pos := a1
        half := a2
        small := a3
        dim := ?_
        block := fun i x hx => ?_
        perp := fun P _ u hu => ⟨jmp V u, fun j hj g hg => ?_, by rw [sub_self, norm_zero]; positivity⟩
        test := fun _ => ⟨ϖ, hϖ, a5, fun x y hx hy hxy => ?_⟩
        join := fun h => absurd hn h
        free := fun h => absurd hn h }
    · change x = V (iadj V x) + ∑ k : Fin 0, inner ℂ (r k) x • r k
      rw [hV, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
    · change L.d < (N + 2) * L.d
      nlinarith
    · change hW.pr i (jc N x) = jc N x
      rw [hpr]
      exact pg_jc L.lev hx
    · have hg' : pg L.lev (N + 1) j g = g := by
        rw [← hpr]
        exact hg
      exact inner_pg_jc L.lev (hu j hj) hg'
    · refine hdet x y (by rwa [one_div_one_div]) (by rwa [one_div_one_div]) fun z z' hz hz' => hxy z z' ?_ ?_
      · rwa [lm_apply, hV]
      · rwa [lp'_apply, hV]
  · -- copies, one relation and one point of `Σ`
    have hn' : ¬ Even n := Nat.not_even_iff_odd.2 hn
    have hβ : (0 : ℝ) < (1 / 2) ^ (n + 4) := by positivity
    obtain ⟨E₁, i1, i2, i3, V₁, S₁, w₁, hS₁, g0, g1, g2, g3, -⟩ :=
      graph_step hW rel.1 rel.2.1 rel.2.2 (θ := θ / 2) (by linarith) hβ hβ
    have hS₁n : max ‖S₁‖ (1 / 8) < 1 := max_lt hS₁.norm (by norm_num)
    set c₀ : ℝ := (Fintype.card I : ℝ) + 1 with hc₀
    have hc₀0 : 0 < c₀ := by positivity
    set ε₀ : ℝ := min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) / c₀ with hε₀
    have hmin : 0 < min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) := lt_min (by linarith) (by linarith)
    have hε₀0 : 0 < ε₀ := div_pos hmin hc₀0
    obtain ⟨m, hm, V₀, f, ν, i₀, hV₀, hv, hν, hνζ, hclose⟩ := exists_nil_near_diag hS hS0 hζ hε₀0
    have hsmall : (Fintype.card I : ℝ) * ‖V₀ - dgo f ν‖ < min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) := by
      have h2 : (Fintype.card I : ℝ) * ‖V₀ - dgo f ν‖ ≤ (Fintype.card I : ℝ) * ε₀ :=
        mul_le_mul_of_nonneg_left hclose.le (Nat.cast_nonneg _)
      have h3 : c₀ * ε₀ = min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) := mul_div_cancel₀ _ hc₀0.ne'
      rw [hc₀] at h3
      linarith
    obtain ⟨E₂, j1, j2, j3, V₂, r₀, S₂, w₂, hL, hr₀, hr₀V, k0, k1, k2, k3⟩ :=
      append_step hS₁ (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m)) hV₀ hv f.orthonormal (fun k => hS8 _ (hν k))
        (θ := θ / 2) (lt_of_lt_of_le hsmall (min_le_left _ _)) (lt_of_lt_of_le hsmall (min_le_right _ _))
    let V := V₂.comp V₁
    have hr₀V' : ∀ q, iadj V (r₀ q) = 0 := fun q => by rw [iadj_comp, hr₀V, map_zero]
    obtain ⟨m', r, hr, hrV, hrl, hfull, hdg⟩ := exists_full hr₀ hr₀V' fun q => ν q.2
    set ν' : (I × Fin m) ⊕ Fin m' → ℂ := Sum.elim (fun q => ν q.2) fun _ => 0 with hν'
    have hν'S : ∀ k, ν' k ∈ Sig := by
      rintro (q | i)
      · exact hν q.2
      · exact hS0
    have hnear : ‖S₂ - (cj V W + dgo r ν')‖ < θ := by
      have e : S₂ - (cj V W + dgo r ν') = (S₂ - (cj V₂ S₁ + dgo r₀ fun q => ν q.2)) + cj V₂ (S₁ - cj V₁ W) := by
        rw [hdg, cj_comp, cj_sub]
        abel
      have h2 := norm_cj_le V₂ (S₁ - cj V₁ W)
      rw [e]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      linarith
    obtain ⟨b1, b2⟩ := hlift V hr hrV hν'S hL hnear
    obtain ⟨lam', a1, a2, a3, a4, -⟩ := hnum (3 * ((N + 2) * L.d) + 1 + m) 1 hL.pos one_pos
    let L' : Lv I := { E := E₂, S := S₂, v := w₂, d := 3 * ((N + 2) * L.d) + 1 + m, lev := hL }
    refine ⟨L', lam', { n := N, V := V, κ := (I × Fin m) ⊕ Fin m', r := r, ν := ν' }, ?_⟩
    refine
      { ortho := hr
        range := hrV
        full := hfull
        mem := hν'S
        near := b1
        lift := ⟨C, hC0, a4, b2⟩
        pos := a1
        half := a2
        small := a3
        dim := ?_
        block := fun i x hx => ?_
        perp := fun P hP u hu => ?_
        test := fun h => absurd h hn'
        join := fun _ x hx => ?_
        free := fun _ j => ⟨Sum.inl (j, i₀), hνζ, ?_, fun i hi x hx => ?_⟩ }
    · change L.d < 3 * ((N + 2) * L.d) + 1 + m
      nlinarith
    · exact k1 i _ (g1 i (jc N x) (by rw [hpr]; exact pg_jc L.lev hx))
    · obtain ⟨u', c1, c2⟩ := g3 P hP (jc N u) fun j hj g hg => by
        rw [hpr] at hg
        exact inner_pg_jc L.lev (hu j hj) hg
      rw [norm_jc] at c2
      refine ⟨V₂ u', fun j hj g hg => k2 j u' (c1 j hj) g hg, ?_⟩
      change ‖V₂ u' - V₂ (V₁ (jc N u))‖ ≤ _
      rw [← map_sub, V₂.norm_map]
      exact c2
    · obtain ⟨y, y', c1, c2, c3⟩ := g2 (jc N x) (by rw [hpr]; exact pg_jc L.lev hx)
      rw [norm_jc] at c3
      refine ⟨V₂ y, V₂ y', k1 _ _ c1, k1 _ _ c2, ?_⟩
      change ‖V₂ (V₁ (jc N x)) - (V₂ y + V₂ y')‖ ≤ _
      rw [← map_add, ← map_sub, V₂.norm_map]
      exact c3
    · change hL.pr j (r (Sum.inl (j, i₀))) = r (Sum.inl (j, i₀))
      rw [hrl]
      exact (k3 j i₀).1
    · change inner ℂ x (r (Sum.inl (j, i₀))) = 0
      rw [hrl]
      exact (k3 j i₀).2 i hi x hx

end FinInv.Base0
