import ISP.Base41G
import ISP.Base41H
import ISP.Base41I

/-!
# One step of the recursion

`Lv I` is a level with its space. A `Link L L'` is an isometry `V` of the orthogonal sum of `n + 2` copies of `L.E` into
`L'.E`. From `V` the following maps are defined:
* `jmp V : L.E → L'.E`, the isometry `x ↦ V (2^{-1/2} (x, 0, …, 0, x))`;
* `lm V`, `lp' V : L'.E → L.E`, `√2` times the first and the last component of `V^* y`;
* `gam V G = V (G ⊕ … ⊕ G) V^*`.

`lm V` and `lp' V` are left inverses of `jmp V`; `‖lm V y‖² + ‖lp' V y‖² ≤ 2 ‖y‖²` (`energy`); and the operator
`V diag (U, 0, …, 0, U') V^*` has the quadratic form `½ (⟨U ·, ·⟩ ∘ lm V + ⟨U' ·, ·⟩ ∘ lp' V)` (`average`).

`Good n rel L lam L' lam' K` lists what one step of the recursion provides, for the number `lam` that bounds the errors
of all later steps. For even `n` the step only joins copies, and pairs of vectors are detected. For odd `n` it also
treats one relation `rel = (i, b, c)`. `exists_next`: such a step exists for all data.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial

/-! ### The maps defined by an isometry of the copies -/

theorem sqrt_two_sq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt_two_ne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)

theorem norm_sqrt_two : ‖((√2 : ℝ) : ℂ)‖ = √2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

section Maps

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] {n : ℕ}

theorem Cop.inner_eq (x y : Cop E n) : inner ℂ x y = ∑ k, inner ℂ (x k) (y k) :=
  PiLp.inner_apply (𝕜 := ℂ) (f := fun _ : Fin (n + 1) => E) x y

/-- `2^{-1/2} (x, 0, …, 0, x)`. -/
noncomputable def jc (n : ℕ) (x : E) : Cop E (n + 1) :=
  ((√2 : ℝ) : ℂ)⁻¹ • (emb 0 x + emb (Fin.last (n + 1)) x)

theorem last_ne_zero (n : ℕ) : Fin.last (n + 1) ≠ 0 := (Fin.last_pos).ne'

theorem jc_zero (x : E) : jc n x 0 = ((√2 : ℝ) : ℂ)⁻¹ • x := by
  change ((√2 : ℝ) : ℂ)⁻¹ • ((emb 0 x : Cop E (n + 1)) 0 + (emb (Fin.last (n + 1)) x : Cop E (n + 1)) 0) = _
  rw [emb_self, emb_ne (last_ne_zero n).symm, add_zero]

theorem jc_last (x : E) : jc n x (Fin.last (n + 1)) = ((√2 : ℝ) : ℂ)⁻¹ • x := by
  change ((√2 : ℝ) : ℂ)⁻¹ • ((emb 0 x : Cop E (n + 1)) (Fin.last (n + 1)) +
    (emb (Fin.last (n + 1)) x : Cop E (n + 1)) (Fin.last (n + 1))) = _
  rw [emb_self, emb_ne (last_ne_zero n), zero_add]

theorem jc_mid (x : E) {k : Fin (n + 2)} (h0 : k ≠ 0) (h1 : k ≠ Fin.last (n + 1)) : jc n x k = 0 := by
  change ((√2 : ℝ) : ℂ)⁻¹ • ((emb 0 x : Cop E (n + 1)) k + (emb (Fin.last (n + 1)) x : Cop E (n + 1)) k) = _
  rw [emb_ne h0, emb_ne h1, add_zero, smul_zero]

theorem inner_jc (x : E) (y : Cop E (n + 1)) :
    inner ℂ (jc n x) y = ((√2 : ℝ) : ℂ)⁻¹ * (inner ℂ x (y 0) + inner ℂ x (y (Fin.last (n + 1)))) := by
  have h1 : ∀ j, inner ℂ (emb j x : Cop E (n + 1)) y = inner ℂ x (y j) := fun j => by
    rw [← inner_conj_symm, Cop.inner_emb, inner_conj_symm]
  rw [jc, inner_smul_left, inner_add_left, h1, h1, map_inv₀, Complex.conj_ofReal]

theorem norm_jc (x : E) : ‖jc n x‖ = ‖x‖ := by
  have h1 : inner ℂ (jc n x) (jc n x) = inner ℂ x x := by
    rw [inner_jc, jc_zero, jc_last, inner_smul_right, ← two_mul, ← mul_assoc, mul_comm (((√2 : ℝ) : ℂ)⁻¹), mul_assoc,
      ← mul_assoc (((√2 : ℝ) : ℂ)⁻¹), ← mul_inv, sqrt_two_sq, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  have h2 : ‖jc n x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- `J x = V (2^{-1/2} (x, 0, …, 0, x))`. -/
noncomputable def jmp (V : Cop E (n + 1) →ₗᵢ[ℂ] E') : E →ₗᵢ[ℂ] E' where
  toFun x := V (jc n x)
  map_add' x y := by
    rw [← map_add]
    congr 1
    refine Cop.ext fun k => ?_
    change jc n (x + y) k = jc n x k + jc n y k
    by_cases h0 : k = 0
    · rw [h0, jc_zero, jc_zero, jc_zero, smul_add]
    · by_cases h1 : k = Fin.last (n + 1)
      · rw [h1, jc_last, jc_last, jc_last, smul_add]
      · rw [jc_mid _ h0 h1, jc_mid _ h0 h1, jc_mid _ h0 h1, add_zero]
  map_smul' a x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    refine Cop.ext fun k => ?_
    change jc n (a • x) k = a • jc n x k
    by_cases h0 : k = 0
    · rw [h0, jc_zero, jc_zero, smul_comm]
    · by_cases h1 : k = Fin.last (n + 1)
      · rw [h1, jc_last, jc_last, smul_comm]
      · rw [jc_mid _ h0 h1, jc_mid _ h0 h1, smul_zero]
  norm_map' x := (V.norm_map _).trans (norm_jc x)

theorem jmp_apply (V : Cop E (n + 1) →ₗᵢ[ℂ] E') (x : E) : jmp V x = V (jc n x) := rfl

/-- `L_- y = √2 (V^* y)_0`. -/
noncomputable def lm (V : Cop E (n + 1) →ₗᵢ[ℂ] E') : E' →L[ℂ] E := ((√2 : ℝ) : ℂ) • (prj E 0 ∘L iadj V)

/-- `L_+ y = √2 (V^* y)_{last}`. -/
noncomputable def lp' (V : Cop E (n + 1) →ₗᵢ[ℂ] E') : E' →L[ℂ] E :=
  ((√2 : ℝ) : ℂ) • (prj E (Fin.last (n + 1)) ∘L iadj V)

variable (V : Cop E (n + 1) →ₗᵢ[ℂ] E')

theorem lm_apply (y : E') : lm V y = ((√2 : ℝ) : ℂ) • iadj V y 0 := rfl

theorem lp'_apply (y : E') : lp' V y = ((√2 : ℝ) : ℂ) • iadj V y (Fin.last (n + 1)) := rfl

theorem lm_jmp (x : E) : lm V (jmp V x) = x := by
  rw [lm_apply, jmp_apply, iadj_apply, jc_zero, smul_inv_smul₀ sqrt_two_ne]

theorem lp'_jmp (x : E) : lp' V (jmp V x) = x := by
  rw [lp'_apply, jmp_apply, iadj_apply, jc_last, smul_inv_smul₀ sqrt_two_ne]

theorem energy (y : E') : ‖lm V y‖ ^ 2 + ‖lp' V y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
  have h1 : ‖iadj V y 0‖ ^ 2 + ‖iadj V y (Fin.last (n + 1))‖ ^ 2 ≤ ‖iadj V y‖ ^ 2 := by
    rw [Cop.norm_sq, ← Finset.sum_pair (f := fun k => ‖iadj V y k‖ ^ 2) (last_ne_zero n).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_iadj_le V y) 2
  rw [lm_apply, lp'_apply, norm_smul, norm_smul, norm_sqrt_two, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

theorem inner_cj (T : Cop E (n + 1) →L[ℂ] Cop E (n + 1)) (x y : E') :
    inner ℂ y (cj V T x) = inner ℂ (iadj V y) (T (iadj V x)) := by
  rw [cj_apply, ← inner_conj_symm, ← inner_iadj, inner_conj_symm]

theorem average (U U' : E →L[ℂ] E) (x y : E') : inner ℂ y (cj V (dl (n + 1) U U') x) =
    (2 : ℂ)⁻¹ * (inner ℂ (lm V y) (U (lm V x)) + inner ℂ (lp' V y) (U' (lp' V x))) := by
  have h1 : ∀ (T : E →L[ℂ] E) (a b : E), inner ℂ (((√2 : ℝ) : ℂ) • a) (T (((√2 : ℝ) : ℂ) • b)) =
      2 * inner ℂ a (T b) := fun T a b => by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, sqrt_two_sq]
  rw [inner_cj, Cop.inner_eq, lm_apply, lm_apply, lp'_apply, lp'_apply, h1, h1, ← mul_add, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul]
  generalize iadj V y = a
  generalize iadj V x = b
  rw [← Finset.sum_subset (Finset.subset_univ {(0 : Fin (n + 2)), Fin.last (n + 1)}),
    Finset.sum_pair (last_ne_zero n).symm]
  · rw [dl, dg_apply, dg_apply, ite_eq_left rfl, ite_eq_right (last_ne_zero n), ite_eq_left rfl]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [dl, dg_apply, ite_eq_right hk.1, ite_eq_right hk.2, zero_apply, inner_zero_right]

/-- `Γ(G) = V (G ⊕ … ⊕ G) V^*`. -/
noncomputable def gam (G : E →L[ℂ] E) : E' →L[ℂ] E' := cj V (xop G (n + 1))

theorem gam_jmp (G : E →L[ℂ] E) (x : E) : gam V G (jmp V x) = jmp V (G x) := by
  rw [gam, jmp_apply, jmp_apply, cj_apply_map]
  congr 1
  refine Cop.ext fun k => ?_
  rw [xop_apply]
  by_cases h0 : k = 0
  · rw [h0, jc_zero, jc_zero, map_smul]
  · by_cases h1 : k = Fin.last (n + 1)
    · rw [h1, jc_last, jc_last, map_smul]
    · rw [jc_mid _ h0 h1, jc_mid _ h0 h1, map_zero]

theorem gam_smul (a : ℂ) (G : E →L[ℂ] E) : gam V (a • G) = a • gam V G := cj_smul V a (xop G (n + 1))

theorem gam_add (G G' : E →L[ℂ] E) : gam V (G + G') = gam V G + gam V G' := cj_add V (xop G (n + 1)) (xop G' (n + 1))

theorem gam_mul (G G' : E →L[ℂ] E) : gam V (G * G') = gam V G * gam V G' := cj_mul V (xop G (n + 1)) (xop G' (n + 1))

theorem norm_gam_le (G : E →L[ℂ] E) : ‖gam V G‖ ≤ ‖G‖ :=
  (norm_cj_le V _).trans (norm_dg_le (norm_nonneg _) fun _ => le_rfl)

theorem inner_jmp_gam {G : E →L[ℂ] E} {u : E} (hu : ∀ y, inner ℂ u (G y) = 0) (y : E') :
    inner ℂ (jmp V u) (gam V G y) = 0 := by
  rw [gam, inner_cj, jmp_apply, iadj_apply, inner_jc, xop_apply, xop_apply, hu, hu, add_zero, mul_zero]

theorem inner_jmp_of_iadj {g : E'} (hg : iadj V g = 0) (G : E →L[ℂ] E) (y : E') : inner ℂ g (gam V G y) = 0 := by
  rw [gam, inner_cj, hg, inner_zero_left]

end Maps

/-! ### Levels with their spaces -/

/-- A level with its space. -/
structure Lv (I : Type) [Fintype I] [DecidableEq I] where
  /-- The space. -/
  E : Type
  [grp : NormedAddCommGroup E]
  [inn : InnerProductSpace ℂ E]
  [fin : FiniteDimensional ℂ E]
  /-- The operator. -/
  S : E →L[ℂ] E
  /-- The generators of the blocks. -/
  v : I → E
  /-- The dimension of the blocks. -/
  d : ℕ
  lev : IsLevel S v d

attribute [instance] Lv.grp Lv.inn Lv.fin

variable {I : Type} [Fintype I] [DecidableEq I]

instance (L : Lv I) : CompleteSpace L.E := FiniteDimensional.complete ℂ _

/-- An isometry of `n + 2` copies of the space of `L` into the space of `L'`. -/
structure Link (L L' : Lv I) where
  /-- The number of copies is `n + 2`. -/
  n : ℕ
  /-- The isometry. -/
  V : Cop L.E (n + 1) →ₗᵢ[ℂ] L'.E

/-- What one step of the recursion provides. -/
structure Good (n : ℕ) (rel : I × I × I) (L : Lv I) (lam : ℝ) (L' : Lv I) (lam' : ℝ) (K : Link L L') : Prop where
  near : ‖L'.S - gam K.V L.S‖ ≤ lam / 2
  lift : ∃ C : ℝ, 0 < C ∧ C * lam' ≤ 1 / ((n : ℝ) + 2) ∧ ∀ U ∈ L.lev.WW (Fintype.card (I × Bool)),
    ∀ U' ∈ L.lev.WW (Fintype.card (I × Bool)), ∃ q : ℂ[X], X ^ Fintype.card (I × Bool) ∣ q ∧ wt q ≤ C ∧
      aeval L'.S q ∈ L'.lev.WW (Fintype.card (I × Bool)) ∧ ‖aeval L'.S q - cj K.V (dl (K.n + 1) U U')‖ ≤ lam / 2
  pos : 0 < lam'
  half : lam' ≤ lam / 2
  small : (L'.d : ℝ) * lam' ≤ (((n : ℝ) + 2) ^ L'.d)⁻¹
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
  free : ¬ Even n → ∀ j, ∃ g : L'.E, ‖g‖ = 1 ∧ L'.lev.pr j g = g ∧ iadj K.V g = 0 ∧
    ∀ k, k ≠ j → ∀ x, L'.lev.pr k x = x → inner ℂ x g = 0

theorem pg_jc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S : E →L[ℂ] E}
    {v : I → E} {d n : ℕ} (h : IsLevel S v d) {i : I} {x : E} (hx : h.pr i x = x) :
    pg h (n + 1) i (jc n x) = jc n x := by
  refine Cop.ext fun k => ?_
  rw [pg_apply]
  by_cases h0 : k = 0
  · rw [h0, jc_zero, map_smul, hx]
  · by_cases h1 : k = Fin.last (n + 1)
    · rw [h1, jc_last, map_smul, hx]
    · rw [jc_mid _ h0 h1, map_zero]

theorem inner_pg_jc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S : E →L[ℂ] E}
    {v : I → E} {d n : ℕ} (h : IsLevel S v d) {j : I} {u : E} (hu : ∀ g, h.pr j g = g → inner ℂ g u = 0)
    {g : Cop E (n + 1)} (hg : pg h (n + 1) j g = g) : inner ℂ g (jc n u) = 0 := by
  have h1 : ∀ k, inner ℂ u (g k) = 0 := fun k => by
    have h2 : h.pr j (g k) = g k := congrArg (fun x : Cop E (n + 1) => x k) hg
    rw [← inner_conj_symm, hu _ h2, map_zero]
  rw [← inner_conj_symm, inner_jc, h1, h1, add_zero, mul_zero, map_zero]

/-- The step exists. -/
theorem exists_next [Nonempty I] (n : ℕ) (rel : I × I × I) (L : Lv I) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃ (L' : Lv I) (lam' : ℝ) (K : Link L L'), Good n rel L lam L' lam' K := by
  obtain ⟨N, W, hW, hpr, htr, θ, hθ, -, C, hC, hlift⟩ := joining L.lev (δ := lam / 2) (by linarith) (by linarith)
  have hC0 : 0 < C := by linarith
  have hd := L.lev.pos
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  -- a common choice of the next number
  have hnum : ∀ (d' : ℕ) (ϖ : ℝ), 0 < d' → 0 < ϖ → ∃ lam' : ℝ, 0 < lam' ∧ lam' ≤ lam / 2 ∧
      (d' : ℝ) * lam' ≤ (((n : ℝ) + 2) ^ d')⁻¹ ∧ C * lam' ≤ 1 / ((n : ℝ) + 2) ∧ lam' ≤ ϖ := by
    intro d' ϖ hd' hϖ
    have hd'' : (0 : ℝ) < d' := by exact_mod_cast hd'
    refine ⟨min (min (lam / 2) ϖ) (min ((((n : ℝ) + 2) ^ d')⁻¹ / d') (1 / ((n : ℝ) + 2) / C)), ?_, ?_, ?_, ?_, ?_⟩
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
    have hcj : cj V W = W := ContinuousLinearMap.ext fun x => cj_apply_map V W x
    obtain ⟨b1, b2⟩ := hlift V hW (by rw [hcj, sub_self, norm_zero]; exact hθ)
    have hV : ∀ x, iadj V x = x := fun x => iadj_apply V x
    refine ⟨L', lam', ⟨N, V⟩, ?_⟩
    refine
      { near := b1.le
        lift := ⟨C, hC0, a4, fun U hU U' hU' => ?_⟩
        pos := a1
        half := a2
        small := a3
        dim := ?_
        block := fun i x hx => ?_
        perp := fun P _ u hu => ⟨jmp V u, fun j hj g hg => ?_, by rw [sub_self, norm_zero]; positivity⟩
        test := fun _ => ⟨ϖ, hϖ, a5, fun x y hx hy hxy => ?_⟩
        join := fun h => absurd hn h
        free := fun h => absurd hn h }
    · obtain ⟨q, c1, c2, c3, c4⟩ := b2 U hU U' hU'
      exact ⟨q, c1, c2, c3, c4.le⟩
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
  · -- copies and one relation
    have hn' : ¬ Even n := Nat.not_even_iff_odd.2 hn
    have hβ : (0 : ℝ) < (1 / 2) ^ (n + 4) := by positivity
    obtain ⟨E', i1, i2, i3, V, S', w', hS, g0, g1, g2, g3, g4⟩ := graph_step hW rel.1 rel.2.1 rel.2.2 hθ hβ hβ
    obtain ⟨lam', a1, a2, a3, a4, -⟩ := hnum (3 * ((N + 2) * L.d) + 1) 1 hS.pos one_pos
    let L' : Lv I := { E := E', S := S', v := w', d := 3 * ((N + 2) * L.d) + 1, lev := hS }
    obtain ⟨b1, b2⟩ := hlift V hS g0
    refine ⟨L', lam', ⟨N, V⟩, ?_⟩
    refine
      { near := b1.le
        lift := ⟨C, hC0, a4, fun U hU U' hU' => ?_⟩
        pos := a1
        half := a2
        small := a3
        dim := ?_
        block := fun i x hx => ?_
        perp := fun P hP u hu => ?_
        test := fun h => absurd h hn'
        join := fun _ x hx => ?_
        free := fun _ => g4 }
    · obtain ⟨q, c1, c2, c3, c4⟩ := b2 U hU U' hU'
      exact ⟨q, c1, c2, c3, c4.le⟩
    · change L.d < 3 * ((N + 2) * L.d) + 1
      nlinarith
    · exact g1 i (jc N x) (by rw [hpr]; exact pg_jc L.lev hx)
    · obtain ⟨u', c1, c2⟩ := g3 P hP (jc N u) fun j hj g hg => by
        rw [hpr] at hg
        exact inner_pg_jc L.lev (hu j hj) hg
      rw [norm_jc] at c2
      exact ⟨u', c1, c2⟩
    · obtain ⟨y, y', c1, c2, c3⟩ := g2 (jc N x) (by rw [hpr]; exact pg_jc L.lev hx)
      rw [norm_jc] at c3
      exact ⟨y, y', c1, c2, c3⟩

end ISP.Base41
