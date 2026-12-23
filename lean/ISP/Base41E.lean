import ISP.Base41D

/-!
# The operator `W` on many copies of a level

`E` with `S`, `v` is a level (`IsLevel S v d`, `ISP/Base41D.lean`), and for each `i ∈ I` numbers `a^{(i)}_j` are given
with `∏_j (1 - a^{(i)}_j z) ≡ 1` modulo `z^d`. On the orthogonal sum `Cop E m` of `m + 1` copies of `E` let `X = S ⊕ … ⊕
S` and `(Y ξ)_j = ∑_i a^{(i)}_j S π_i ξ_j + τ ξ_{j-1}` (`yg`).

* `yg_pow`: `Y^{m+1} = 0`, because on the copies of the block `i` the operator `Y` is `yop S τ a^{(i)}`.
* `bbasis`: the vectors `X^r Y^s (v_i, 0, …, 0)`, `i ∈ I`, `r < d`, `s ≤ m`, form a basis of `Cop E m`.
* `wg ς = X + ς G`, where `G` maps `X^{d-1} Y^s (v_i, 0, …, 0)` to `Y^{s+1} (v_i, 0, …, 0)` and the other basis vectors
  to `0`. Then `W^d = ς Y` (`wg_pow`), and for small `ς > 0` the operator `W = wg ς` and the vectors `(v_i, 0, …, 0)`
  form a level (`isLevel_wg`), whose block projections are `π_i ⊕ … ⊕ π_i` (`pr_wg`).
* `exists_transfer`: if `ξ` lies in the copies of the block `i` and its first component is not `0`, every vector
  `(0, …, 0, g)` with `g` in the block `i` is `q(W) ξ` with `z^B ∣ q`, if `2 d^2 + B ≤ (m + 1) d`.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}

theorem dg_mul (G G' : Fin (m + 1) → E →L[ℂ] E) : dg G * dg G' = dg fun j => G j * G' j := rfl

theorem dg_add (G G' : Fin (m + 1) → E →L[ℂ] E) : dg (fun j => G j + G' j) = dg G + dg G' := rfl

theorem dg_smul (c : ℂ) (G : Fin (m + 1) → E →L[ℂ] E) : dg (fun j => c • G j) = c • dg G := rfl

theorem dg_one : dg (fun _ : Fin (m + 1) => (1 : E →L[ℂ] E)) = 1 := rfl

theorem dg_pow (G : Fin (m + 1) → E →L[ℂ] E) (k : ℕ) : dg G ^ k = dg fun j => G j ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact dg_one.symm
  | succ k ih => rw [pow_succ, ih, dg_mul]; simp only [pow_succ]

theorem Cop.sum_comp {ι : Type*} (t : Finset ι) (f : ι → Cop E m) (j : Fin (m + 1)) :
    (∑ k ∈ t, f k) j = ∑ k ∈ t, f k j := map_sum (prj E j) f t

theorem dg_sum {ι : Type*} (t : Finset ι) (G : ι → Fin (m + 1) → E →L[ℂ] E) :
    dg (fun j => ∑ k ∈ t, G k j) = ∑ k ∈ t, dg (G k) := by
  refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
  rw [dg_apply, sum_apply, sum_apply, Cop.sum_comp]
  rfl

section Y

variable [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d) (τ : ℝ) (a : I → ℕ → ℂ)

/-- `(Y ξ)_j = ∑_i a^{(i)}_j S π_i ξ_j + τ ξ_{j-1}`. -/
noncomputable def yg (m : ℕ) : Cop E m →L[ℂ] Cop E m :=
  dg (fun j => ∑ i, a i j • (S * h.pr i)) + (τ : ℂ) • sh E m

/-- `π_i ⊕ … ⊕ π_i`. -/
noncomputable def pg (m : ℕ) (i : I) : Cop E m →L[ℂ] Cop E m := dg fun _ => h.pr i

theorem pg_apply (i : I) (x : Cop E m) (j : Fin (m + 1)) : pg h m i x j = h.pr i (x j) := rfl

theorem sum_pg : ∑ i, pg h m i = 1 := by
  unfold pg
  rw [← dg_sum, h.sum_pr]
  exact dg_one

theorem commute_sh_pg (i : I) : Commute (sh E m) (pg h m i) := by
  refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [clm_mul_apply, clm_mul_apply, sh_zero, pg_apply, sh_zero, map_zero]
  · rw [clm_mul_apply, clm_mul_apply, sh_succ, pg_apply, pg_apply, sh_succ]

theorem commute_xop_pg (i : I) : Commute (xop S m) (pg h m i) := by
  unfold xop pg
  rw [commute_iff_eq, dg_mul, dg_mul, (h.pr_comm i).eq]

theorem entry_mul_pr (j : ℕ) (i : I) : (∑ k, a k j • (S * h.pr k)) * h.pr i = a i j • (S * h.pr i) := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, mul_assoc, h.pr_mul, ite_eq_left rfl]
  · intro k _ hk
    rw [smul_mul_assoc, mul_assoc, h.pr_mul, ite_eq_right hk, mul_zero, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem pr_mul_entry (j : ℕ) (i : I) : h.pr i * (∑ k, a k j • (S * h.pr k)) = a i j • (S * h.pr i) := by
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, ← mul_assoc, ← (h.pr_comm i).eq, mul_assoc, h.pr_mul, ite_eq_left rfl]
  · intro k _ hk
    rw [mul_smul_comm, ← mul_assoc, ← (h.pr_comm i).eq, mul_assoc, h.pr_mul, ite_eq_right hk.symm, mul_zero, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem commute_yg_pg (i : I) : Commute (yg h τ a m) (pg h m i) := by
  refine Commute.add_left ?_ ((commute_sh_pg h i).smul_left _)
  unfold pg
  rw [commute_iff_eq, dg_mul, dg_mul]
  simp only [entry_mul_pr, pr_mul_entry]

theorem commute_xop_yg : Commute (xop S m) (yg h τ a m) := by
  refine Commute.add_right ?_ (Commute.smul_right ?_ _)
  · unfold xop
    rw [commute_iff_eq, dg_mul, dg_mul]
    congr 1
    funext j
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, (h.pr_comm i).eq]
  · refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [clm_mul_apply, clm_mul_apply, sh_zero, xop_apply, sh_zero, map_zero]
    · rw [clm_mul_apply, clm_mul_apply, sh_succ, xop_apply, xop_apply, sh_succ]

/-- On the copies of the block `i`, `Y` is `yop S τ a^{(i)}`. -/
theorem yg_mul_pg (i : I) : yg h τ a m * pg h m i = yop S τ (a i) m * pg h m i := by
  unfold yg yop pg
  rw [add_mul, add_mul, dg_mul, dg_mul]
  simp only [entry_mul_pr, smul_mul_assoc]

theorem yg_pow_mul_pg (i : I) (k : ℕ) : yg h τ a m ^ k * pg h m i = yop S τ (a i) m ^ k * pg h m i := by
  induction k with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ, mul_assoc, yg_mul_pg, ← yg_mul_pg, (commute_yg_pg h τ a i).eq, ← mul_assoc, ih, mul_assoc,
      ← (commute_yg_pg h τ a i).eq, yg_mul_pg, ← mul_assoc, ← pow_succ]

theorem yg_pow (ha : ∀ i, X ^ d ∣ ∏ j ∈ Finset.range (m + 1), (1 - C (a i j) * X) - 1) :
    yg h τ a m ^ (m + 1) = 0 := by
  rw [← mul_one (yg h τ a m ^ (m + 1)), ← sum_pg h, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [yg_pow_mul_pg, yop_pow h.pow τ (ha i), zero_mul]

theorem pg_emb (i : I) (j : Fin (m + 1)) (x : E) : pg h m i (emb j x) = emb j (h.pr i x) := by
  refine Cop.ext fun k => ?_
  rw [pg_apply]
  by_cases hk : k = j
  · rw [hk, emb_self, emb_self]
  · rw [emb_ne hk, emb_ne hk, map_zero]

/-- `X^r Y^s (v_i, 0, …, 0)`. -/
noncomputable def bvec (m : ℕ) (i : I) (r s : ℕ) : Cop E m := (xop S m ^ r) ((yg h τ a m ^ s) (emb 0 (v i)))

theorem bvec_eq_evec (i : I) (r s : ℕ) : bvec h τ a m i r s = evec S τ (a i) m (v i) r s := by
  have h1 : pg h m i (emb 0 (v i)) = emb 0 (v i) := by rw [pg_emb, h.pr_v, ite_eq_left rfl]
  have h2 := DFunLike.congr_fun (yg_pow_mul_pg (m := m) h τ a i s) (emb 0 (v i))
  rw [clm_mul_apply, clm_mul_apply, h1] at h2
  rw [bvec, evec, h2]

theorem pg_bvec (i k : I) (r s : ℕ) : pg h m i (bvec h τ a m k r s) = if k = i then bvec h τ a m k r s else 0 := by
  have h1 := DFunLike.congr_fun
    (((commute_xop_pg (m := m) h i).pow_left r).mul_left ((commute_yg_pg (m := m) h τ a i).pow_left s)).eq (emb 0 (v k))
  change (xop S m ^ r) ((yg h τ a m ^ s) (pg h m i (emb 0 (v k)))) = pg h m i (bvec h τ a m k r s) at h1
  rw [← h1, pg_emb, h.pr_v]
  split_ifs
  · rfl
  · have h2 : (emb 0 (0 : E) : Cop E m) = 0 := Cop.ext fun j => by
      by_cases hj : j = 0
      · rw [hj, emb_self]; rfl
      · rw [emb_ne hj]; rfl
    rw [h2, map_zero, map_zero]

theorem xop_bvec (i : I) (r s : ℕ) : xop S m (bvec h τ a m i r s) = bvec h τ a m i (r + 1) s := by
  rw [bvec, bvec, pow_succ_apply]

theorem yg_bvec (i : I) (r s : ℕ) : yg h τ a m (bvec h τ a m i r s) = bvec h τ a m i r (s + 1) := by
  rw [bvec, bvec, pow_succ_apply]
  exact (DFunLike.congr_fun ((commute_xop_yg h τ a).pow_left r).eq _).symm

theorem bvec_of_ge (i : I) {r : ℕ} (hr : d ≤ r) (s : ℕ) : bvec h τ a m i r s = 0 := by
  rw [bvec, pow_eq_zero_of_ge (xop_pow_eq_zero h.pow) hr]
  rfl

variable {τ}

theorem bvec_span (hτ : τ ≠ 0) (k : ℕ) (hk : k ≤ m + 1) (x : Cop E m)
    (hx : ∀ j : Fin (m + 1), k ≤ (j : ℕ) → x j = 0) :
    x ∈ Submodule.span ℂ (Set.range fun q : (I × Fin d) × Fin (m + 1) => bvec h τ a m q.1.1 q.1.2 q.2) := by
  induction k generalizing x with
  | zero =>
    have h : x = 0 := Cop.ext fun j => hx j (Nat.zero_le _)
    rw [h]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hτ' : (τ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.2 hτ)
    let jk : Fin (m + 1) := ⟨k, hk⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.span (Submodule.mem_top (x := x jk)))
    have h1 : ∑ q : I × Fin d, (((τ : ℂ) ^ k)⁻¹ * g q) • bvec h τ a m q.1 q.2 k ∈
        Submodule.span ℂ (Set.range fun q : (I × Fin d) × Fin (m + 1) => bvec h τ a m q.1.1 q.1.2 q.2) :=
      Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q, jk), rfl⟩)
    have h3 := ih (by omega) (x - ∑ q : I × Fin d, (((τ : ℂ) ^ k)⁻¹ * g q) • bvec h τ a m q.1 q.2 k) fun j hj => by
      change x j - (∑ q : I × Fin d, (((τ : ℂ) ^ k)⁻¹ * g q) • bvec h τ a m q.1 q.2 k) j = 0
      rw [Cop.sum_comp]
      rcases Nat.eq_or_lt_of_le hj with h' | h'
      · have e : j = jk := Fin.ext h'.symm
        rw [e, ← hg, sub_eq_zero]
        refine Finset.sum_congr rfl fun q _ => ?_
        change _ = (((τ : ℂ) ^ k)⁻¹ * g q) • bvec h τ a m q.1 q.2 k jk
        rw [bvec_eq_evec, (evec_comp S τ (a q.1) (v q.1) q.2 k jk).2 rfl, smul_smul, mul_right_comm,
          inv_mul_cancel₀ hτ', one_mul]
      · rw [hx j h', Finset.sum_eq_zero, sub_zero]
        intro q _
        change (((τ : ℂ) ^ k)⁻¹ * g q) • bvec h τ a m q.1 q.2 k j = 0
        rw [bvec_eq_evec, (evec_comp S τ (a q.1) (v q.1) q.2 k j).1 h', smul_zero]
    have h4 := Submodule.add_mem _ h3 h1
    rwa [sub_add_cancel] at h4

theorem bvec_span_top (hτ : τ ≠ 0) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun q : (I × Fin d) × Fin (m + 1) => bvec h τ a m q.1.1 q.1.2 q.2) :=
  fun x _ => bvec_span h a hτ (m + 1) le_rfl x fun j hj => absurd j.2 (not_lt_of_ge hj)

/-- The basis `X^r Y^s (v_i, 0, …, 0)`. -/
noncomputable def bbasis (hτ : τ ≠ 0) (m : ℕ) : Module.Basis ((I × Fin d) × Fin (m + 1)) ℂ (Cop E m) :=
  basisOfTopLeSpanOfCardEqFinrank (fun q => bvec h τ a m q.1.1 q.1.2 q.2) (bvec_span_top h a hτ)
    (by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_cop, h.finrank, mul_comm])

theorem bbasis_apply (hτ : τ ≠ 0) (q : (I × Fin d) × Fin (m + 1)) :
    bbasis h a hτ m q = bvec h τ a m q.1.1 q.1.2 q.2 := by
  rw [bbasis, coe_basisOfTopLeSpanOfCardEqFinrank]

/-- `G`: `X^{d-1} Y^s (v_i, 0, …, 0) ↦ Y^{s+1} (v_i, 0, …, 0)`, and the other basis vectors go to `0`. -/
noncomputable def gg (hτ : τ ≠ 0) (m : ℕ) : Cop E m →L[ℂ] Cop E m :=
  LinearMap.toContinuousLinearMap ((bbasis h a hτ m).constr ℂ fun q =>
    if (q.1.2 : ℕ) + 1 = d then bvec h τ a m q.1.1 0 (q.2 + 1) else 0)

/-- `W = X + ς G`. -/
noncomputable def wg (hτ : τ ≠ 0) (m : ℕ) (ς : ℂ) : Cop E m →L[ℂ] Cop E m := xop S m + ς • gg h a hτ m

variable (hτ : τ ≠ 0)

theorem gg_bvec (i : I) {r s : ℕ} (hr : r < d) (hs : s ≤ m) :
    gg h a hτ m (bvec h τ a m i r s) = if r + 1 = d then bvec h τ a m i 0 (s + 1) else 0 := by
  have h1 := (bbasis h a hτ m).constr_basis ℂ (fun q : (I × Fin d) × Fin (m + 1) =>
    if (q.1.2 : ℕ) + 1 = d then bvec h τ a m q.1.1 0 (q.2 + 1) else 0) ((i, ⟨r, hr⟩), ⟨s, Nat.lt_succ_of_le hs⟩)
  rw [bbasis_apply] at h1
  exact h1

theorem wg_bvec (ς : ℂ) (i : I) {r s : ℕ} (hr : r + 1 < d) (hs : s ≤ m) :
    wg h a hτ m ς (bvec h τ a m i r s) = bvec h τ a m i (r + 1) s := by
  change xop S m _ + ς • gg h a hτ m _ = _
  rw [gg_bvec h a hτ i (by omega) hs, ite_eq_right (by omega), smul_zero, add_zero, xop_bvec]

theorem wg_bvec_last (ς : ℂ) (i : I) {r s : ℕ} (hr : r + 1 = d) (hs : s ≤ m) :
    wg h a hτ m ς (bvec h τ a m i r s) = ς • bvec h τ a m i 0 (s + 1) := by
  change xop S m _ + ς • gg h a hτ m _ = _
  rw [gg_bvec h a hτ i (by omega) hs, ite_eq_left hr, xop_bvec, bvec_of_ge h τ a i hr.ge, zero_add]

theorem wg_pow_bvec (ς : ℂ) (i : I) {r s : ℕ} (hr : r < d) (hs : s ≤ m) :
    (wg h a hτ m ς ^ r) (bvec h τ a m i 0 s) = bvec h τ a m i r s := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ_apply, ih (by omega), wg_bvec h a hτ ς i hr hs]

variable (hY : yg h τ a m ^ (m + 1) = 0)
include hY

/-- `W^d = ς Y`. -/
theorem wg_pow (ς : ℂ) : wg h a hτ m ς ^ d = ς • yg h τ a m := by
  have hd := h.pos
  have h0 : ∀ i, ∀ s ≤ m, (wg h a hτ m ς ^ d) (bvec h τ a m i 0 s) = ς • bvec h τ a m i 0 (s + 1) := by
    intro i s hs
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have h1 : (wg h a hτ m ς ^ (d' + 1)) (bvec h τ a m i 0 s) = ς • bvec h τ a m i 0 (s + 1) := by
      rw [pow_succ_apply, wg_pow_bvec h a hτ ς i (by omega) hs, wg_bvec_last h a hτ ς i hd'.symm hs]
    rwa [← hd'] at h1
  have h1 : ((wg h a hτ m ς ^ d : Cop E m →L[ℂ] Cop E m) : Cop E m →ₗ[ℂ] Cop E m) =
      ((ς • yg h τ a m : Cop E m →L[ℂ] Cop E m) : Cop E m →ₗ[ℂ] Cop E m) := by
    refine (bbasis h a hτ m).ext fun q => ?_
    obtain ⟨⟨i, r⟩, s⟩ := q
    have hs : (s : ℕ) ≤ m := Nat.lt_succ_iff.1 s.2
    rw [bbasis_apply]
    change (wg h a hτ m ς ^ d) (bvec h τ a m i r s) = ς • yg h τ a m (bvec h τ a m i r s)
    rw [yg_bvec, ← wg_pow_bvec h a hτ ς i r.2 hs, ← pow_add_apply, add_comm, pow_add_apply, h0 i s hs, map_smul]
    congr 1
    rcases Nat.lt_or_ge (s : ℕ) m with h' | h'
    · rw [wg_pow_bvec h a hτ ς i r.2 h']
    · have h3 : ∀ r', bvec h τ a m i r' (s + 1) = 0 := fun r' => by
        rw [bvec, pow_apply_eq_zero hY (by omega), map_zero]
      rw [h3, h3, map_zero]
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h1 x

/-- `W^{r + d s} (v_i, 0, …, 0) = ς^s X^r Y^s (v_i, 0, …, 0)`. -/
theorem wg_pow_emb (ς : ℂ) (i : I) {r s : ℕ} (hr : r < d) (hs : s ≤ m) :
    (wg h a hτ m ς ^ (r + d * s)) (emb 0 (v i)) = ς ^ s • bvec h τ a m i r s := by
  rw [pow_add_apply, pow_mul, wg_pow h a hτ hY, _root_.smul_pow]
  change (wg h a hτ m ς ^ r) (ς ^ s • bvec h τ a m i 0 s) = _
  rw [map_smul, wg_pow_bvec h a hτ ς i hr hs]

theorem isLevel_wg {ς : ℂ} (hς : ς ≠ 0) (hn : ‖wg h a hτ m ς‖ < 1) :
    IsLevel (wg h a hτ m ς) (fun i => (emb 0 (v i) : Cop E m)) ((m + 1) * d) := by
  refine IsLevel.of_span (Nat.mul_pos (Nat.succ_pos m) h.pos) ?_ hn ?_ ?_
  · rw [mul_comm, pow_mul, wg_pow h a hτ hY, _root_.smul_pow, hY, smul_zero]
  · rw [finrank_cop, h.finrank]
    ring
  · refine (bvec_span_top h a hτ).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨⟨i, r⟩, s⟩, rfl⟩
    have hs : (s : ℕ) ≤ m := Nat.lt_succ_iff.1 s.2
    have h1 := wg_pow_emb h a hτ hY ς i r.2 hs
    have h2 : (r : ℕ) + d * s < (m + 1) * d := by
      have := Nat.mul_le_mul_left d hs
      have h3 := r.2
      nlinarith
    have h4 : bvec h τ a m i r s = (ς ^ (s : ℕ))⁻¹ • (wg h a hτ m ς ^ ((r : ℕ) + d * s)) (emb 0 (v i)) := by
      rw [h1, inv_smul_smul₀ (pow_ne_zero _ hς)]
    change bvec h τ a m i r s ∈ _
    rw [h4]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨_, h2⟩), rfl⟩)

theorem pr_wg {ς : ℂ} (hL : IsLevel (wg h a hτ m ς) (fun i => (emb 0 (v i) : Cop E m)) ((m + 1) * d)) (i : I) :
    hL.pr i = pg h m i := by
  refine hL.hom_ext fun k l hl => ?_
  have hd := h.pos
  have h1 : l = l % d + d * (l / d) := (Nat.mod_add_div l d).symm
  have h2 : l / d ≤ m := Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hl))
  rw [hL.pr_pow]
  have h3 : (wg h a hτ m ς ^ l) (emb 0 (v k)) = ς ^ (l / d) • bvec h τ a m k (l % d) (l / d) := by
    conv_lhs => rw [h1]
    exact wg_pow_emb h a hτ hY ς k (Nat.mod_lt l hd) h2
  rw [h3, map_smul, pg_bvec]
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The transfer from the first to the last copy. -/
theorem exists_transfer {ς : ℂ}
    (hL : IsLevel (wg h a hτ m ς) (fun i => (emb 0 (v i) : Cop E m)) ((m + 1) * d)) {B : ℕ}
    (hB : 2 * d ^ 2 + B ≤ (m + 1) * d) {i : I} {ξ : Cop E m} (hξ : pg h m i ξ = ξ) (hξ0 : ξ 0 ≠ 0) {g : E}
    (hg : h.pr i g = g) : ∃ q : ℂ[X], X ^ B ∣ q ∧ aeval (wg h a hτ m ς) q ξ = emb (Fin.last m) g := by
  have hd := h.pos
  obtain ⟨p₁, hp₁⟩ := hL.exists_aeval i ξ
  obtain ⟨p₂, hp₂⟩ := hL.exists_aeval i (emb (Fin.last m) g)
  rw [pr_wg h a hτ hY hL, hξ] at hp₁
  rw [pr_wg h a hτ hY hL, pg_emb, hg] at hp₂
  have hb : (wg h a hτ m ς ^ ((m + 1) * d - 1)) (emb 0 (v i)) ≠ 0 :=
    hL.li.ne_zero (i, ⟨(m + 1) * d - 1, by have := hL.pos; omega⟩)
  -- `W^{d^2} = ς^d Y^d`, and `Y^d` acts as a power of `S` on the first and the last place
  have hW2 : wg h a hτ m ς ^ (d ^ 2) = ς ^ d • yg h τ a m ^ d := by
    rw [pow_two, pow_mul, wg_pow h a hτ hY, _root_.smul_pow]
  have hent : ∀ j : ℕ, (∑ k, a k j • (S * h.pr k)) ^ d = 0 := fun j => by
    have e : ∑ k, a k j • (S * h.pr k) = S * ∑ k, a k j • h.pr k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => (mul_smul_comm _ _ _).symm
    have hc : Commute S (∑ k, a k j • h.pr k) :=
      Commute.sum_right _ _ _ fun k _ => (h.pr_comm k).smul_right _
    rw [e, hc.mul_pow, h.pow, zero_mul]
  have hfirst : ∀ (k : ℕ) (z : Cop E m), (yg h τ a m ^ k) z 0 = ((∑ i, a i 0 • (S * h.pr i)) ^ k) (z 0) := by
    intro k z
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ_apply, pow_succ_apply, ← ih]
      change (∑ i, a i 0 • (S * h.pr i)) (((yg h τ a m ^ k) z) 0) + (τ : ℂ) • sh E m ((yg h τ a m ^ k) z) 0 = _
      rw [sh_zero, smul_zero, add_zero]
  have hlast : ∀ (k : ℕ) (x : E), (yg h τ a m ^ k) (emb (Fin.last m) x) =
      emb (Fin.last m) (((∑ i, a i m • (S * h.pr i)) ^ k) x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ_apply, pow_succ_apply, ih]
      generalize ((∑ i, a i m • (S * h.pr i)) ^ k) x = y
      refine Cop.ext fun j => ?_
      change (∑ i, a i j • (S * h.pr i)) (emb (Fin.last m) y j) + (τ : ℂ) • sh E m (emb (Fin.last m) y) j = _
      have h1 : sh E m (emb (Fin.last m) y) j = 0 := by
        refine Fin.cases (sh_zero _) (fun i => ?_) j
        rw [sh_succ, emb_ne (Fin.castSucc_lt_last i).ne]
      rw [h1, smul_zero, add_zero]
      by_cases hj : j = Fin.last m
      · rw [hj, emb_self, emb_self, Fin.val_last]
      · rw [emb_ne hj, emb_ne hj, map_zero]
  have h1 := exists_poly hL.pow hb hB (g := p₁) (p := p₂) (fun x hx => hξ0 ?_) ?_
  · rwa [hp₁, hp₂] at h1
  · rw [hp₁, hW2] at hx
    rw [← hx]
    change ς ^ d • (yg h τ a m ^ d) x 0 = 0
    have h0 : (∑ i, a i 0 • (S * h.pr i)) ^ d = 0 := hent 0
    rw [hfirst, h0, zero_apply, smul_zero]
  · rw [hp₂, hW2]
    change ς ^ d • (yg h τ a m ^ d) (emb (Fin.last m) g) = 0
    rw [hlast, hent, zero_apply]
    have h2 : (emb (Fin.last m) (0 : E) : Cop E m) = 0 := Cop.ext fun j => by
      by_cases hj : j = Fin.last m
      · rw [hj, emb_self]; rfl
      · rw [emb_ne hj]; rfl
    rw [h2, smul_zero]

end Y

end ISP.Base41
