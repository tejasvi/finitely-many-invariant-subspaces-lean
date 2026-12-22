import FinInv.PosD

/-!
# Corollary 1.2 (`cor:posets`): the sufficiency of (i)–(iii), relative to Theorem A

* `exists_disc`: finitely many finite labels lie in a closed disc `closedBall 0 R`, `R ≥ 0`, which is compact and
  connected (`disc_compact_connected`), so it can serve as `Σ` in the sufficiency of Theorem A.
* `labOf τ`: the labelling of `𝒪(P)` that gives a cover `S ⋖ S ∪ {p}` the label `τ(p)`; `downLabel_labOf`:
  `IsDownLabel τ (labOf τ)`.
* `cor_posets_suff_of`: if `τ` satisfies (i)–(iii), then `labOf τ` is admissible (`cor_posets_adm`), its finite labels
  lie in a closed disc, and Theorem A (`stmt_thmA_suff`) gives an operator on `ℓ²` with `LatL T ≅ (𝒪(P), labOf τ)`.
-/

namespace FinInv
namespace Pos

/-- `‖μ‖` for a finite label `μ`, and `0` for `∞`. -/
noncomputable def normLab : WithTop ℂ → ℝ
  | none => 0
  | some μ => ‖μ‖

theorem normLab_nonneg : ∀ x : WithTop ℂ, 0 ≤ normLab x
  | none => le_rfl
  | some μ => norm_nonneg μ

theorem normLab_coe (μ : ℂ) : normLab (μ : WithTop ℂ) = ‖μ‖ := rfl

/-- The finite values of a finite family of labels lie in a closed disc `closedBall 0 R` with `R ≥ 0`. -/
theorem exists_disc {ι : Type*} [Fintype ι] (f : ι → WithTop ℂ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (i : ι) (μ : ℂ), f i = (μ : WithTop ℂ) → μ ∈ Metric.closedBall (0 : ℂ) R := by
  refine ⟨∑ i, normLab (f i), Finset.sum_nonneg fun i _ => normLab_nonneg (f i), fun i μ hi => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← normLab_coe, ← hi]
  exact Finset.single_le_sum (fun j _ => normLab_nonneg (f j)) (Finset.mem_univ i)

theorem disc_compact_connected {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (Metric.closedBall (0 : ℂ) R) ∧ IsConnected (Metric.closedBall (0 : ℂ) R) :=
  ⟨isCompact_closedBall 0 R, (convex_closedBall 0 R).isConnected (Metric.nonempty_closedBall.2 hR)⟩

variable {P : Type*} [PartialOrder P]

open Classical in
/-- The labelling `t(S ⋖ S ∪ {p}) = τ(p)` of `𝒪(P)` (and `∞` on pairs that are not covers). -/
noncomputable def labOf (τ : P → WithTop ℂ) (S S' : LowerSet P) : WithTop ℂ :=
  if h : ∃ p, Adds S S' p then τ (Classical.choose h) else ⊤

theorem downLabel_labOf [Finite P] (τ : P → WithTop ℂ) : IsDownLabel τ (labOf τ) := by
  intro S S' p hcov hpS' hpS
  unfold labOf
  split_ifs with h'
  · exact congrArg τ ((Classical.choose_spec h').eq_of_mem hpS' hpS).symm
  · exact absurd (exists_adds hcov) h'

/-- **Corollary 1.2**, sufficiency of (i)–(iii), relative to the sufficiency in Theorem A. -/
theorem cor_posets_suff_of (hS : stmt_thmA_suff) : stmt_cor_posets_suff := by
  intro P _ _ τ hc
  classical
  have : Fintype (LowerSet P) := Fintype.ofFinite _
  have hd := downLabel_labOf τ
  have hA : Admissible (LowerSet P) (labOf τ) := (cor_posets_adm P τ (labOf τ) hd).2 hc
  obtain ⟨R, hR, hball⟩ := exists_disc τ
  have hfin : FinLabelsIn (labOf τ) (Metric.closedBall (0 : ℂ) R) := by
    intro x y μ hxy hμ
    obtain ⟨p, hp⟩ := exists_adds hxy
    exact hball p μ ((lab_of_adds hd hp).symm.trans hμ)
  obtain ⟨T, -, hT⟩ := hS (LowerSet P) (labOf τ) (Metric.closedBall (0 : ℂ) R) (disc_compact_connected hR).1
    (disc_compact_connected hR).2 hA hfin
  exact ⟨T, labOf τ, hd, hT⟩

end Pos

theorem cor_posets_suff_of (hS : stmt_thmA_suff) : stmt_cor_posets_suff := Pos.cor_posets_suff_of hS

end FinInv
