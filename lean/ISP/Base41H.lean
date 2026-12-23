import ISP.Base41F

/-!
# Detection of pairs of vectors

`S`, `v` is a level on `E`, and `W` is the operator of a level on the copies `Cop E m` whose block projections are
`π_i ⊕ … ⊕ π_i`, with the transfer property of `ISP/Base41G.lean`: if `ξ` is in the copies of the block `i` and its
first component is not `0`, then every `(0, …, 0, g)` with `g` in the block `i` is `q(W) ξ` with `z^B ∣ q`.

* `Linked h z z'`: there is a block `i` such that `π_i z ≠ 0` and `z'` is not orthogonal to the block `i`.
* `detect` (compare [Ops, Lemma 4.6]): for `η > 0` there is `ϖ > 0` such that for all `x`, `y` with `‖x‖, ‖y‖ ≤ 1/η` for
  which all `(z, z')` within `η` of `(√2 x_0, √2 y_m)` are linked, some `U ∈ 𝒲(Cop E m)` has `Re ⟨U x, y⟩ ≥ ϖ`. For one
  pair `(x, y)` such a `U` is a multiple of `q(W) π_i`, and the set of these pairs is compact.

Mathlib's inner product is linear in the second variable, so `⟨U x, y⟩` of the paper is `inner ℂ y (U x)`.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial Topology

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {S : E →L[ℂ] E} {v : I → E} {d : ℕ}

/-- `z` has a nonzero component in some block to which `z'` is not orthogonal. -/
def Linked (h : IsLevel S v d) (z z' : E) : Prop := ∃ i g, h.pr i z ≠ 0 ∧ h.pr i g = g ∧ inner ℂ g z' ≠ 0

omit [FiniteDimensional ℂ E] in
theorem Cop.inner_emb {m : ℕ} (y : Cop E m) (j : Fin (m + 1)) (g : E) : inner ℂ y (emb j g) = inner ℂ (y j) g := by
  have h1 : inner ℂ y (emb j g) = ∑ k, inner ℂ (y k) ((emb j g : Cop E m) k) :=
    PiLp.inner_apply (𝕜 := ℂ) (f := fun _ : Fin (m + 1) => E) y (emb j g)
  rw [h1, Finset.sum_eq_single j]
  · rw [emb_self]
  · intro k _ hk
    rw [emb_ne hk, inner_zero_right]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For one pair. -/
theorem detect_one (h : IsLevel S v d) {m : ℕ} {W : Cop E m →L[ℂ] Cop E m} {v' : I → Cop E m} {d' : ℕ}
    (hW : IsLevel W v' d') (hpr : ∀ i, hW.pr i = pg h m i) {B : ℕ}
    (htr : ∀ (i : I) (ξ : Cop E m) (g : E), pg h m i ξ = ξ → ξ 0 ≠ 0 → h.pr i g = g →
      ∃ q : ℂ[X], X ^ B ∣ q ∧ aeval W q ξ = emb (Fin.last m) g) {x y : Cop E m}
    (hxy : Linked h (x 0) (y (Fin.last m))) : ∃ U ∈ hW.WW B, 0 < (inner ℂ y (U x)).re := by
  obtain ⟨i, g, h1, h2, h3⟩ := hxy
  obtain ⟨q, hq, hq'⟩ := htr i (pg h m i x) g (by rw [← hpr, hW.pr_idem]) h1 h2
  set U₀ := aeval W q * hW.pr i with hU₀
  have hU₀x : U₀ x = emb (Fin.last m) g := by rw [hU₀, clm_mul_apply, hpr, hq']
  set z : ℂ := inner ℂ (y (Fin.last m)) g with hz
  have hz0 : z ≠ 0 := fun e => h3 (by rw [← inner_conj_symm, ← hz, e, map_zero])
  have hz1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set c : ℂ := ((‖z‖ * (‖U₀‖ + 1) : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) z with hc
  have hc1 : ‖c‖ = (‖U₀‖ + 1)⁻¹ := by
    rw [hc, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), RCLike.norm_conj]
    field_simp
  refine ⟨c • U₀, ⟨?_, fun k => if k = i then c • q else 0, fun k => ?_, ?_⟩, ?_⟩
  · rw [norm_smul, hc1, inv_mul_le_iff₀ (by positivity)]
    linarith
  · dsimp only
    split_ifs
    · rw [smul_eq_C_mul]
      exact hq.mul_left _
    · exact dvd_zero _
  · rw [Finset.sum_eq_single i]
    · dsimp only
      rw [ite_eq_left rfl, map_smul, smul_mul_assoc]
    · intro k _ hk
      dsimp only
      rw [ite_eq_right hk, map_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [smul_apply, hU₀x, inner_smul_right, Cop.inner_emb, ← hz, hc, mul_assoc, mul_comm ((starRingEnd ℂ) z),
      Complex.mul_conj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    have : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
    positivity

/-- **Detection.** -/
theorem detect (h : IsLevel S v d) {m : ℕ} {W : Cop E m →L[ℂ] Cop E m} {v' : I → Cop E m} {d' : ℕ}
    (hW : IsLevel W v' d') (hpr : ∀ i, hW.pr i = pg h m i) {B : ℕ}
    (htr : ∀ (i : I) (ξ : Cop E m) (g : E), pg h m i ξ = ξ → ξ 0 ≠ 0 → h.pr i g = g →
      ∃ q : ℂ[X], X ^ B ∣ q ∧ aeval W q ξ = emb (Fin.last m) g) {η : ℝ} (hη : 0 < η) :
    ∃ ϖ : ℝ, 0 < ϖ ∧ ∀ x y : Cop E m, ‖x‖ ≤ 1 / η → ‖y‖ ≤ 1 / η →
      (∀ z z' : E, ‖((√2 : ℝ) : ℂ) • x 0 - z‖ < η → ‖((√2 : ℝ) : ℂ) • y (Fin.last m) - z'‖ < η → Linked h z z') →
      ∃ U ∈ hW.WW B, ϖ ≤ (inner ℂ y (U x)).re := by
  have : ProperSpace (Cop E m) := FiniteDimensional.proper ℂ _
  let K : Set (Cop E m × Cop E m) := {p | ‖p.1‖ ≤ 1 / η ∧ ‖p.2‖ ≤ 1 / η ∧
    ∀ z z' : E, ¬ Linked h z z' → η ≤ ‖((√2 : ℝ) : ℂ) • p.1 0 - z‖ ∨ η ≤ ‖((√2 : ℝ) : ℂ) • p.2 (Fin.last m) - z'‖}
  have hc0 : Continuous fun p : Cop E m × Cop E m => ((√2 : ℝ) : ℂ) • p.1 0 :=
    ((prj E 0).continuous.comp continuous_fst).const_smul _
  have hc1 : Continuous fun p : Cop E m × Cop E m => ((√2 : ℝ) : ℂ) • p.2 (Fin.last m) :=
    ((prj E (Fin.last m)).continuous.comp continuous_snd).const_smul _
  have hKc : IsClosed K := by
    refine (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter ?_)
    have e : {p : Cop E m × Cop E m | ∀ z z' : E, ¬ Linked h z z' →
        η ≤ ‖((√2 : ℝ) : ℂ) • p.1 0 - z‖ ∨ η ≤ ‖((√2 : ℝ) : ℂ) • p.2 (Fin.last m) - z'‖} =
        ⋂ (z : E) (z' : E) (_ : ¬ Linked h z z'), ({p | η ≤ ‖((√2 : ℝ) : ℂ) • p.1 0 - z‖} ∪
          {p | η ≤ ‖((√2 : ℝ) : ℂ) • p.2 (Fin.last m) - z'‖}) := by
      ext p
      simp
    change IsClosed {p : Cop E m × Cop E m | ∀ z z' : E, ¬ Linked h z z' →
        η ≤ ‖((√2 : ℝ) : ℂ) • p.1 0 - z‖ ∨ η ≤ ‖((√2 : ℝ) : ℂ) • p.2 (Fin.last m) - z'‖}
    rw [e]
    exact isClosed_iInter fun z => isClosed_iInter fun z' => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (hc0.sub continuous_const).norm).union
        (isClosed_le continuous_const (hc1.sub continuous_const).norm)
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : Cop E m) (1 / η)).prod
      (isCompact_closedBall (0 : Cop E m) (1 / η))).of_isClosed_subset hKc fun p hp => ?_
    exact ⟨mem_closedBall_zero_iff.2 hp.1, mem_closedBall_zero_iff.2 hp.2.1⟩
  have key : ∃ ϖ : ℝ, 0 < ϖ ∧ ∀ p ∈ K, ∃ U ∈ hW.WW B, ϖ ≤ (inner ℂ p.2 (U p.1)).re := by
    refine hK.induction_on (p := fun s => ∃ ϖ : ℝ, 0 < ϖ ∧ ∀ p ∈ s, ∃ U ∈ hW.WW B, ϖ ≤ (inner ℂ p.2 (U p.1)).re)
      ⟨1, one_pos, fun p hp => absurd hp (Set.notMem_empty p)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨ϖ, h1, h2⟩
      exact ⟨ϖ, h1, fun p hp => h2 p (hst hp)⟩
    · rintro s t ⟨ϖ, h1, h2⟩ ⟨ϖ', h1', h2'⟩
      refine ⟨min ϖ ϖ', lt_min h1 h1', fun p hp => ?_⟩
      rcases hp with hp | hp
      · obtain ⟨U, hU, h3⟩ := h2 p hp
        exact ⟨U, hU, (min_le_left _ _).trans h3⟩
      · obtain ⟨U, hU, h3⟩ := h2' p hp
        exact ⟨U, hU, (min_le_right _ _).trans h3⟩
    · rintro p hp
      have h1 : Linked h (((√2 : ℝ) : ℂ) • p.1 0) (((√2 : ℝ) : ℂ) • p.2 (Fin.last m)) := by
        by_contra hcon
        have h2 := hp.2.2 _ _ hcon
        rw [sub_self, sub_self, norm_zero] at h2
        exact h2.elim (fun h => absurd h (not_le.2 hη)) fun h => absurd h (not_le.2 hη)
      have h2 : Linked h (p.1 0) (p.2 (Fin.last m)) := by
        obtain ⟨i, g, h3, h4, h5⟩ := h1
        refine ⟨i, g, fun e => h3 (by rw [map_smul, e, smul_zero]), h4, fun e => h5 (by
          rw [inner_smul_right, e, mul_zero])⟩
      obtain ⟨U, hU, h3⟩ := detect_one h hW hpr htr h2
      have h4 : Continuous fun q : Cop E m × Cop E m => (inner ℂ q.2 (U q.1)).re :=
        Complex.continuous_re.comp (continuous_snd.inner (U.continuous.comp continuous_fst))
      have h5 : ∀ᶠ q in 𝓝[K] p, (inner ℂ p.2 (U p.1)).re / 2 < (inner ℂ q.2 (U q.1)).re :=
        mem_nhdsWithin_of_mem_nhds (h4.continuousAt.eventually_const_lt (by linarith))
      exact ⟨_, h5, (inner ℂ p.2 (U p.1)).re / 2, by linarith, fun q hq => ⟨U, hU, le_of_lt hq⟩⟩
  obtain ⟨ϖ, h1, h2⟩ := key
  refine ⟨ϖ, h1, fun x y hx hy hxy => h2 (x, y) ⟨hx, hy, fun z z' hz => ?_⟩⟩
  by_contra hcon
  push Not at hcon
  exact hz (hxy z z' hcon.1 hcon.2)

end ISP.Base41
