import ISP.Base41F

/-!
# The joining lemma

`joining`: for a level `S`, `v` on `E` and `0 < δ < 1` there are a number of copies, a level with operator `W` on them,
`θ > 0` and `C` such that the following holds, with `B = 2 |I|`.
* The block projections of `W` are `π_i ⊕ … ⊕ π_i`.
* Transfer: if `ξ` is in the copies of the block `i` and its first component is not `0`, every vector `(0, …, 0, g)`
  with `g` in the block `i` is `q(W) ξ` for a polynomial `q` divisible by `z^B`.
* Lifting: let `S'` be the operator of a level on a space `E'` that contains the copies by an isometry `V`, with
  `‖S' - V W V^*‖ < θ`. Then `S'` is within `δ` of `V (S ⊕ … ⊕ S) V^*`, and for all `U, U' ∈ 𝒲(E)` there is a polynomial
  `q`, divisible by `z^B`, with `|q|_1 ≤ C`, `q(S') ∈ 𝒲(E')` and `‖q(S') - V diag (U, 0, …, 0, U') V^*‖ < δ`.

This is [Ops, Proposition 4.5] for `Σ = {0}` and `ℋ' = 0`, with [Ops, Lemma 4.4] for all blocks at once.

The constants are chosen in the order `τ`, number of copies, `ς`, `W`, `C`, `θ`. The estimate against the first and the
last copy is `norm_qpoly_sub_le` (`ISP/Base41F.lean`); it is linear in `‖W - X‖` and `‖Y - Z‖`, with constants that do
not depend on the number of copies.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {S : E →L[ℂ] E} {v : I → E} {d : ℕ}

theorem norm_entry_le (h : IsLevel S v d) {a : I → ℂ} {c : ℝ} (ha : ∀ i, ‖a i‖ ≤ c) :
    ‖∑ i, a i • (S * h.pr i)‖ ≤ c * ∑ i, ‖S * h.pr i‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)

theorem norm_yg_le (h : IsLevel S v d) {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {a : I → ℕ → ℂ} (ha : ∀ i, ∀ j ≤ m, ‖a i j‖ ≤ 1) :
    ‖yg h τ a m‖ ≤ (∑ i, ‖S * h.pr i‖) + τ := by
  have h0 : 0 ≤ ∑ i, ‖S * h.pr i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖dg fun j : Fin (m + 1) => ∑ i, a i j • (S * h.pr i)‖ ≤ ∑ i, ‖S * h.pr i‖ := norm_dg_le h0 fun j => by
    simpa using norm_entry_le h (a := fun i => a i j) (c := 1) fun i => ha i j (Nat.lt_succ_iff.1 j.2)
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_smul_sh_le hτ))

theorem norm_zg_le (h : IsLevel S v d) {m : ℕ} {a : I → ℕ → ℂ} (ha : ∀ i, ∀ j ≤ m, ‖a i j‖ ≤ 1) :
    ‖zg h a m‖ ≤ ∑ i, ‖S * h.pr i‖ := by
  have h0 : 0 ≤ ∑ i, ‖S * h.pr i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine norm_dl_le h0 ?_ ?_
  · simpa using norm_entry_le h (a := fun i => a i 0) (c := 1) fun i => ha i 0 (Nat.zero_le _)
  · simpa using norm_entry_le h (a := fun i => a i m) (c := 1) fun i => ha i m le_rfl

theorem norm_yg_sub_zg_le (h : IsLevel S v d) {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {a : I → ℕ → ℂ}
    (ha : ∀ i j, 0 < j → j < m → ‖a i j‖ ≤ τ) :
    ‖yg h τ a m - zg h a m‖ ≤ τ * (∑ i, ‖S * h.pr i‖) + τ := by
  have h0 : 0 ≤ ∑ i, ‖S * h.pr i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have e : yg h τ a m - zg h a m = (dg fun j : Fin (m + 1) => (∑ i, a i j • (S * h.pr i)) -
      if j = 0 then ∑ i, a i 0 • (S * h.pr i) else if j = Fin.last m then ∑ i, a i m • (S * h.pr i) else 0) +
        (τ : ℂ) • sh E m := by
    have h1 : (dg fun j : Fin (m + 1) => (∑ i, a i j • (S * h.pr i)) -
        if j = 0 then ∑ i, a i 0 • (S * h.pr i) else if j = Fin.last m then ∑ i, a i m • (S * h.pr i) else 0) =
          dg (fun j : Fin (m + 1) => ∑ i, a i j • (S * h.pr i)) - zg h a m := rfl
    rw [h1, yg]
    abel
  have h2 : ‖dg fun j : Fin (m + 1) => (∑ i, a i j • (S * h.pr i)) -
      if j = 0 then ∑ i, a i 0 • (S * h.pr i) else if j = Fin.last m then ∑ i, a i m • (S * h.pr i) else 0‖ ≤
        τ * ∑ i, ‖S * h.pr i‖ := by
    refine norm_dg_le (mul_nonneg hτ h0) fun j => ?_
    by_cases hj : j = 0
    · rw [ite_eq_left hj, hj, Fin.val_zero, sub_self, norm_zero]
      exact mul_nonneg hτ h0
    · rw [ite_eq_right hj]
      by_cases hj' : j = Fin.last m
      · rw [ite_eq_left hj', hj', Fin.val_last, sub_self, norm_zero]
        exact mul_nonneg hτ h0
      · rw [ite_eq_right hj', sub_zero]
        have h3 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        have h4 : (j : ℕ) < m := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h => hj' (Fin.ext h)
        exact norm_entry_le h fun i => ha i j h3 h4
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h2 (norm_smul_sh_le hτ))

/-- The lifting property of a level `W` on the copies: `U, U' ∈ 𝒲(E)` are approximated by polynomials in `W`. -/
theorem exists_lift_W [Nonempty I] (h : IsLevel S v d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (n : ℕ) (W : Cop E (n + 1) →L[ℂ] Cop E (n + 1))
      (hW : IsLevel W (fun i => (emb 0 (v i) : Cop E (n + 1))) ((n + 2) * d)),
      (∀ i, hW.pr i = pg h (n + 1) i) ∧
      (∀ (i : I) (ξ : Cop E (n + 1)) (g : E), pg h (n + 1) i ξ = ξ → ξ 0 ≠ 0 → h.pr i g = g →
        ∃ q : ℂ[X], X ^ Fintype.card (I × Bool) ∣ q ∧ aeval W q ξ = emb (Fin.last (n + 1)) g) ∧
      ‖W - xop S (n + 1)‖ ≤ δ / 8 ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ U ∈ h.WW (Fintype.card (I × Bool)), ∀ U' ∈ h.WW (Fintype.card (I × Bool)), ∃ q : ℂ[X],
        X ^ Fintype.card (I × Bool) ∣ q ∧ wt q ≤ C ∧ ‖aeval W q - dl (n + 1) U U'‖ ≤ δ / 8 := by
  have hd := h.pos
  -- the numbers `u_h` and the interpolation polynomials
  let eK := Fintype.equivFin (I × Bool)
  let u : I × Bool → ℂ := fun k => (((eK k : ℕ) + 1 : ℕ) : ℂ)⁻¹
  have hu0 : ∀ k, u k ≠ 0 := fun k => inv_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  have hu : Function.Injective u := fun k k' hk => by
    have h1 : (((eK k : ℕ) + 1 : ℕ) : ℂ) = (((eK k' : ℕ) + 1 : ℕ) : ℂ) := inv_injective hk
    have h2 : (eK k : ℕ) = eK k' := by exact_mod_cast Nat.succ_injective (Nat.cast_injective h1)
    exact eK.injective (Fin.ext h2)
  have hu1 : ∀ k, ‖u k‖ ≤ 1 := fun k => by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)
  obtain ⟨L, hL⟩ := exists_interp u hu hu0
  set B := Fintype.card (I × Bool) with hBdef
  obtain ⟨c, hc0, hc⟩ := h.exists_coeff_bound B
  -- the constants
  set κ := ∑ i, ‖S * h.pr i‖ with hκ
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M : I × Bool → ℕ → ℝ := fun k l => ∑ r ∈ Finset.range (B + 1), ‖(L k).coeff r‖ * ((κ + 2) ^ B * (l + B))
  have hM0 : ∀ k l, 0 ≤ M k l := fun k l => Finset.sum_nonneg fun _ _ => by positivity
  set MM := ∑ i : I, ∑ l ∈ Finset.range d, (c * M (i, false) l + c * M (i, true) l) with hMM
  have hMM0 : 0 ≤ MM := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
    add_nonneg (mul_nonneg hc0 (hM0 _ _)) (mul_nonneg hc0 (hM0 _ _))
  set e := δ / (8 * (MM + 1)) with he
  have he0 : 0 < e := by positivity
  have heM : MM * e ≤ δ / 8 := by
    rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have he8 : e ≤ δ / 8 := by
    rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set τ := e / (κ + 1) with hτdef
  have hτ : 0 < τ := by positivity
  have hτκ : τ * κ + τ = e := by
    rw [hτdef]
    field_simp
  have hτ1 : τ ≤ 1 := by nlinarith [mul_nonneg hτ.le hκ0]
  -- the numbers `a^{(i)}_j`
  choose n₀ hn₀ using fun i => exists_cancel hτ (u (i, false)) (u (i, true)) d
  set n := (∑ i, n₀ i) + (2 * d ^ 2 + B) with hn
  have hn1 : ∀ i, n ≥ n₀ i := fun i =>
    (Finset.single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  choose a ha0 ham haτ hprod using fun i => hn₀ i n (hn1 i)
  have ha1 : ∀ i, ∀ j ≤ n + 1, ‖a i j‖ ≤ 1 := fun i j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [ha0]; exact hu1 _
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj1
      · rw [ham]; exact hu1 _
      · exact (haτ i j hj0 (by omega)).trans hτ1
  have hY : yg h τ a (n + 1) ^ (n + 1 + 1) = 0 := yg_pow h τ a hprod
  -- `ς` and `W`
  set e₁ := min e ((1 - ‖S‖) / 2) with he₁
  have hS1 := h.norm
  have he₁0 : 0 < e₁ := lt_min he0 (by linarith)
  set G := gg h a hτ.ne' (n + 1) with hG
  set ς : ℝ := e₁ / (‖G‖ + 1) with hς
  have hς0 : 0 < ς := by positivity
  have hςc : (ς : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hς0.ne'
  set W := wg h a hτ.ne' (n + 1) (ς : ℂ) with hWdef
  have hWX : ‖W - xop S (n + 1)‖ ≤ e₁ := by
    rw [hWdef, wg, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hς0.le, ← hG, hς,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg G]
  have hX : ‖xop S (n + 1)‖ ≤ ‖S‖ := norm_dg_le (norm_nonneg _) fun _ => le_rfl
  have hW1 : ‖W‖ < 1 := by
    have h1 : ‖W‖ ≤ ‖W - xop S (n + 1)‖ + ‖xop S (n + 1)‖ := by
      simpa using norm_add_le (W - xop S (n + 1)) (xop S (n + 1))
    have h2 := min_le_right e ((1 - ‖S‖) / 2)
    linarith
  have hL' := isLevel_wg h a hτ.ne' hY hςc hW1
  have hWd := wg_pow h a hτ.ne' hY (ς : ℂ)
  have hBn : 2 * d ^ 2 + B ≤ (n + 1 + 1) * d := by
    have h1 : 2 * d ^ 2 + B ≤ n := Nat.le_add_left _ _
    nlinarith
  refine ⟨n, W, hL', pr_wg h a hτ.ne' hY hL', fun i ξ g h1 h2 h3 =>
    exists_transfer h a hτ.ne' hY hL' hBn h1 h2 h3, (hWX.trans (min_le_left _ _)).trans he8, ?_⟩
  -- the polynomials
  let Q : I × Bool → ℕ → ℂ[X] := fun k l => qpoly (L k) B d (ς : ℂ) l
  have hest : ∀ (k : I × Bool) (l : ℕ), B ≤ l → ‖aeval W (Q k l) -
      dl (n + 1) (∑ i, (L k).eval (a i 0) • (S ^ l * h.pr i)) (∑ i, (L k).eval (a i (n + 1)) • (S ^ l * h.pr i))‖ ≤
        M k l * e := fun k l hl =>
    norm_qpoly_sub_le h hd hςc hWd (hL k).1 (hL k).2.1 hl (by linarith) hW1.le (hX.trans hS1.le)
      ((norm_yg_le h hτ.le ha1).trans (by linarith)) ((norm_zg_le h ha1).trans (by linarith))
      (hWX.trans (min_le_left _ _))
      ((norm_yg_sub_zg_le h hτ.le fun i j h1 h2 => haτ i j h1 (by omega)).trans hτκ.le)
  have hfirst : ∀ (i : I) (l : ℕ) (b : Bool), ∑ k, (L (i, b)).eval (a k 0) • (S ^ l * h.pr k) =
      if b = false then S ^ l * h.pr i else 0 := fun i l b => by
    have h1 : ∀ k, (L (i, b)).eval (a k 0) = if k = i ∧ b = false then 1 else 0 := fun k => by
      rw [ha0, (hL (i, b)).2.2 (k, false)]
      simp [Prod.ext_iff, eq_comm]
    simp only [h1]
    cases b
    · simp
    · simp
  have hlast : ∀ (i : I) (l : ℕ) (b : Bool), ∑ k, (L (i, b)).eval (a k (n + 1)) • (S ^ l * h.pr k) =
      if b = true then S ^ l * h.pr i else 0 := fun i l b => by
    have h1 : ∀ k, (L (i, b)).eval (a k (n + 1)) = if k = i ∧ b = true then 1 else 0 := fun k => by
      rw [ham, (hL (i, b)).2.2 (k, true)]
      simp [Prod.ext_iff, eq_comm]
    simp only [h1]
    cases b
    · simp
    · simp
  have hestf : ∀ (i : I) (l : ℕ), B ≤ l →
      ‖aeval W (Q (i, false) l) - dl (n + 1) (S ^ l * h.pr i) 0‖ ≤ M (i, false) l * e := fun i l hl => by
    have h1 := hest (i, false) l hl
    rwa [hfirst, hlast, ite_eq_left rfl, ite_eq_right (by decide)] at h1
  have hestt : ∀ (i : I) (l : ℕ), B ≤ l →
      ‖aeval W (Q (i, true) l) - dl (n + 1) 0 (S ^ l * h.pr i)‖ ≤ M (i, true) l * e := fun i l hl => by
    have h1 := hest (i, true) l hl
    rwa [hfirst, hlast, ite_eq_right (by decide), ite_eq_left rfl] at h1
  refine ⟨(∑ i : I, ∑ l ∈ Finset.range d, (c * wt (Q (i, false) l) + c * wt (Q (i, true) l))) + 1, ?_, ?_⟩
  · have : 0 ≤ ∑ i : I, ∑ l ∈ Finset.range d, (c * wt (Q (i, false) l) + c * wt (Q (i, true) l)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        add_nonneg (mul_nonneg hc0 (wt_nonneg _)) (mul_nonneg hc0 (wt_nonneg _))
    linarith
  intro U hU U' hU'
  obtain ⟨t, ht1, ht2, rfl⟩ := hc U hU
  obtain ⟨t', ht1', ht2', rfl⟩ := hc U' hU'
  refine ⟨∑ i : I, ∑ l ∈ Finset.range d, (t i l • Q (i, false) l + t' i l • Q (i, true) l), ?_, ?_, ?_⟩
  · refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun l _ => ?_
    rcases Nat.lt_or_ge l B with hl | hl
    · rw [ht2 i l hl, ht2' i l hl, zero_smul, zero_smul, add_zero]
      exact dvd_zero _
    · rw [smul_eq_C_mul, smul_eq_C_mul]
      exact dvd_add ((dvd_qpoly _ d _ hl).mul_left _) ((dvd_qpoly _ d _ hl).mul_left _)
  · refine le_trans ((wt_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (wt_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => ?_))) (le_add_of_nonneg_right zero_le_one)
    refine (wt_add_le _ _).trans ?_
    rw [wt_smul, wt_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (ht1 i l) (wt_nonneg _))
      (mul_le_mul_of_nonneg_right (ht1' i l) (wt_nonneg _))
  · have e1 : dl (n + 1) (∑ i, ∑ l ∈ Finset.range d, t i l • (S ^ l * h.pr i))
        (∑ i, ∑ l ∈ Finset.range d, t' i l • (S ^ l * h.pr i)) =
        ∑ i, ∑ l ∈ Finset.range d,
          (t i l • dl (n + 1) (S ^ l * h.pr i) 0 + t' i l • dl (n + 1) 0 (S ^ l * h.pr i)) := by
      rw [dl_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dl_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← dl_smul, ← dl_smul, ← dl_add, smul_zero, smul_zero, add_zero, zero_add]
    rw [e1, map_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ heM
    rw [hMM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have e2 : aeval W (t i l • Q (i, false) l + t' i l • Q (i, true) l) -
        (t i l • dl (n + 1) (S ^ l * h.pr i) 0 + t' i l • dl (n + 1) 0 (S ^ l * h.pr i)) =
        t i l • (aeval W (Q (i, false) l) - dl (n + 1) (S ^ l * h.pr i) 0) +
          t' i l • (aeval W (Q (i, true) l) - dl (n + 1) 0 (S ^ l * h.pr i)) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      abel
    rw [e2, add_mul, mul_assoc, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      rcases Nat.lt_or_ge l B with hl | hl
      · rw [ht2 i l hl, norm_zero, zero_mul]
        exact mul_nonneg hc0 (mul_nonneg (hM0 _ _) he0.le)
      · exact mul_le_mul (ht1 i l) (hestf i l hl) (norm_nonneg _) hc0
    · rw [norm_smul]
      rcases Nat.lt_or_ge l B with hl | hl
      · rw [ht2' i l hl, norm_zero, zero_mul]
        exact mul_nonneg hc0 (mul_nonneg (hM0 _ _) he0.le)
      · exact mul_le_mul (ht1' i l) (hestt i l hl) (norm_nonneg _) hc0

/-- **The joining lemma**: the block projections of `W`, the transfer from the first to the last copy, and the lifting
of `U, U' ∈ 𝒲(E)` to polynomials in every level close to `W`. -/
theorem joining [Nonempty I] (h : IsLevel S v d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (n : ℕ) (W : Cop E (n + 1) →L[ℂ] Cop E (n + 1))
      (hW : IsLevel W (fun i => (emb 0 (v i) : Cop E (n + 1))) ((n + 2) * d)),
      (∀ i, hW.pr i = pg h (n + 1) i) ∧
      (∀ (i : I) (ξ : Cop E (n + 1)) (g : E), pg h (n + 1) i ξ = ξ → ξ 0 ≠ 0 → h.pr i g = g →
        ∃ q : ℂ[X], X ^ Fintype.card (I × Bool) ∣ q ∧ aeval W q ξ = emb (Fin.last (n + 1)) g) ∧
      ∃ θ : ℝ, 0 < θ ∧ θ < δ ∧ ∃ C : ℝ, 1 ≤ C ∧
        ∀ {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
          (V : Cop E (n + 1) →ₗᵢ[ℂ] E') {S' : E' →L[ℂ] E'} {v' : I → E'} {d' : ℕ} (hS' : IsLevel S' v' d'),
          ‖S' - cj V W‖ < θ → ‖S' - cj V (xop S (n + 1))‖ < δ ∧
          ∀ U ∈ h.WW (Fintype.card (I × Bool)), ∀ U' ∈ h.WW (Fintype.card (I × Bool)), ∃ q : ℂ[X],
            X ^ Fintype.card (I × Bool) ∣ q ∧ wt q ≤ C ∧ aeval S' q ∈ hS'.WW (Fintype.card (I × Bool)) ∧
            ‖aeval S' q - cj V (dl (n + 1) U U')‖ < δ := by
  obtain ⟨n, W, hW, h1, h2, h3, C, hC1, h4⟩ := exists_lift_W h hδ hδ1
  have hC0 : 0 < C := by linarith
  refine ⟨n, W, hW, h1, h2, min (δ / 2) (δ / (8 * C)), by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by linarith), C, hC1, ?_⟩
  intro E' _ _ _ V S' v' d' hS' hθ
  have hθ1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2 := lt_of_lt_of_le hθ (min_le_right _ _)
  refine ⟨?_, fun U hU U' hU' => ?_⟩
  · have e : S' - cj V (xop S (n + 1)) = (S' - cj V W) + cj V (W - xop S (n + 1)) := by
      rw [cj_sub]
      abel
    rw [e]
    have := (norm_cj_le V (W - xop S (n + 1))).trans h3
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    linarith
  · obtain ⟨q, hq1, hq2, hq3⟩ := h4 U hU U' hU'
    have hB : 0 < Fintype.card (I × Bool) := Fintype.card_pos
    have hq0 : q.coeff 0 = 0 := X_pow_dvd_iff.1 hq1 0 hB
    set Δ := cj V (dl (n + 1) U U') with hΔ
    have hΔ1 : ‖Δ‖ ≤ 1 := (norm_cj_le V _).trans (norm_dl_le zero_le_one hU.1 hU'.1)
    have hW1 : ‖cj V W‖ ≤ 1 := (norm_cj_le V W).trans hW.norm.le
    have h5 : ‖aeval S' q - Δ‖ ≤ δ / 4 := by
      have e : aeval S' q - Δ = (aeval S' q - aeval (cj V W) q) + cj V (aeval W q - dl (n + 1) U U') := by
        rw [cj_sub, aeval_cj V W hq0]
        abel
      have h6 : ‖aeval S' q - aeval (cj V W) q‖ ≤ δ / 8 := by
        refine (price hS'.norm.le hW1 q).trans ?_
        calc wt q * ‖S' - cj V W‖ ≤ C * (δ / (8 * C)) :=
              mul_le_mul hq2 hθ2.le (norm_nonneg _) hC0.le
          _ = δ / 8 := by field_simp
      have h7 := (norm_cj_le V (aeval W q - dl (n + 1) U U')).trans hq3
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
      exact hq1.mul_left _
    refine ⟨(s : ℂ) • q, hd1, ?_, hS'.aeval_mem_WW hd1 ?_, ?_⟩
    · rw [wt_smul, hsn]
      nlinarith [wt_nonneg q]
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
      refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      nlinarith

end ISP.Base41
