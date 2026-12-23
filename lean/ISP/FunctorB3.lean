import ISP.FunctorMain
import ISP.FunctorB1
import ISP.FunctorB2

/-!
# Theorem 9.8 (`thm:functor`) for the functor of a gap datum, with part (b): the assembly

`thm_functor_gap_b : stmt_thm_functor_gap_b` (`ISP/SpecFunctorB.lean`). The proof is that of
`Functor.thm_functor_gap_of_pres` (`ISP/FunctorMain.lean`), applied to the presentation of
`FunctorGlue.gap_presentation` (`ISP/FunctorGlueC.lean`): one generator `X_c` for each `c ≠ ⊥` (an enumeration of
`{c ≠ ⊥}`), `N_m = V_m ∩ ker π_m` (`Nsub`), and the isomorphism `psiEquiv`. The presentation is introduced through an
existential statement, as in `gap_presentation`, together with generators of `V` for it.

* The first eight conjuncts are obtained as in `Functor.thm_functor_gap_of_pres`.
* The generator clause: the generators `gV_m` of `V` satisfy the generator conditions in `V` (`FunctorB.vgen_of`,
  `ISP/FunctorB1.lean`) with the exponents `k(m)` and `(gapE D m m').toNat`, and these pass to `𝓡`
  (`FunctorB.genClause_of_vgen`, `ISP/FunctorB2.lean`).
-/

namespace ISP

open ISP.Functor ISP.FunctorGlue ISP.FunctorB

/-- **Theorem 9.8** (`thm:functor`) **for the functor of a gap datum `(M; k, κ)` with `k(0) = 0`, including part
(b)** (generator form). -/
theorem thm_functor_gap_b : stmt_thm_functor_gap_b := by
  intro H _ _ _ _ D T Hm r hD hk0 hbase hgp hr hkr
  classical
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  -- the presentation of `gap_presentation`, together with generators of `V` for it
  obtain ⟨p, c, N, hc, hNV, hNz, hNmono, ψ, hψle, hψ, gV, hV⟩ :
      ∃ (p : ℕ) (c : Fin p → D.M) (N : D.M → Submodule ℂ (Vsp p n)),
        (∀ i, c i ≠ ⊥) ∧ (∀ m, N m ≤ Vm c m) ∧ (∀ m, ∀ s ∈ N m, zop p n s ∈ N m) ∧ Monotone N ∧
        ∃ ψ : PresLat c N ≃ GapLat D,
          (∀ u v, presLE c N u v ↔ gapLE D (ψ u) (ψ v)) ∧
          (∀ u, (ψ u).val.1 = u.val.1 ∧
            Module.finrank ℂ ↥u.val.2 = Module.finrank ℂ ↥(N u.val.1) + (ψ u).val.2) ∧
          ∃ gV : D.M → Vsp p n, VGen c N D.k (fun m m' => (gapE D m m').toNat) gV := by
    let e := Fintype.equivFin {m : D.M // m ≠ ⊥}
    let c : Fin (Fintype.card {m : D.M // m ≠ ⊥}) → D.M := fun i => (e.symm i).val
    have hinj : Function.Injective c := Subtype.val_injective.comp e.symm.injective
    have hne : ∀ i, c i ≠ ⊥ := fun i => (e.symm i).2
    have hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m := by
      intro m hm
      have hm' : m ≠ ⊥ := fun h => hm (by rw [h]; exact hk0)
      refine ⟨e ⟨m, hm'⟩, ?_⟩
      show (e.symm (e ⟨m, hm'⟩)).val = m
      rw [Equiv.symm_apply_apply]
    obtain ⟨gV, hV⟩ := vgen_of hD hkr hinj hgen
    refine ⟨Fintype.card {m : D.M // m ≠ ⊥}, c, Nsub D n c, hne, fun m => inf_le_left,
      fun m _ hs => Nsub_zop hkr c m hs, Nsub_mono hD c, psiEquiv hD hkr hinj hgen,
      psi_le_iff hD hkr hinj hgen, fun u => ⟨rfl, ?_⟩, gV, hV⟩
    show Module.finrank ℂ u.val.2 =
      Module.finrank ℂ (Nsub D n c u.val.1) + (Module.finrank ℂ u.val.2 - Module.finrank ℂ (Nsub D n c u.val.1))
    have := Submodule.finrank_mono u.2.1
    omega
  obtain ⟨x, hx⟩ := exists_gens hbase hgp (cext c)
  -- functionals `b_{(m, ia)} = P_{V_m ⊖ N_m} e_{ia}`, indexed by `Fin q`
  set eL := Fintype.equivFin (D.M × (Fin p × Fin (n + 1))) with heL
  set q := Fintype.card (D.M × (Fin p × Fin (n + 1))) with hq
  let d : Fin q → D.M := fun l => (eL.symm l).1
  let b : Fin q → Vsp p n := fun l =>
    (Vm c (d l) ⊓ (N (d l))ᗮ).starProjection (EuclideanSpace.single (eL.symm l).2 (1 : ℂ))
  have hb_perp : ∀ l, b l ∈ (N (d l))ᗮ := fun l =>
    (Submodule.mem_inf.mp (Submodule.starProjection_apply_mem _ _)).2
  have hb_span : ∀ m, Vm c m ⊓ (N m)ᗮ ≤ Submodule.span ℂ (b '' {l | d l = m}) := by
    intro m
    refine (le_span_starProjection_single (Vm c m ⊓ (N m)ᗮ)).trans (Submodule.span_mono ?_)
    rintro _ ⟨ia, rfl⟩
    refine ⟨eL (m, ia), ?_, ?_⟩
    · show (eL.symm (eL (m, ia))).1 = m
      rw [Equiv.symm_apply_apply]
    · show (Vm c (eL.symm (eL (m, ia))).1 ⊓ (N (eL.symm (eL (m, ia))).1)ᗮ).starProjection
        (EuclideanSpace.single (eL.symm (eL (m, ia))).2 (1 : ℂ)) = _
      rw [Equiv.symm_apply_apply]
  obtain ⟨f, hf⟩ := exists_funcs hbase hgp (dext d)
  -- relations `w_{(m, ia)} = P_{N_m} e_{ia}`
  let w : D.M × (Fin p × Fin (n + 1)) → Vsp p n := fun j =>
    (N j.1).starProjection (EuclideanSpace.single j.2 (1 : ℂ))
  have hw_mem : ∀ j, w j ∈ N j.1 := fun j => Submodule.starProjection_apply_mem _ _
  have hw_span : ∀ m, N m ≤ Submodule.span ℂ (w '' {j | j.1 = m}) := by
    intro m
    refine (le_span_starProjection_single (N m)).trans (Submodule.span_mono ?_)
    rintro _ ⟨ia, rfl⟩
    exact ⟨(m, ia), rfl, rfl⟩
  let P : Pre H D.M :=
    { T := T, Hm := Hm, base := hbase, gp := hgp, p := p, n := n, c := c, c_ne := hc, N := N,
      N_le := hNV, N_z := hNz, N_mono := hNmono, x := x, hx := hx, q := q, d := d, b := b,
      b_perp := hb_perp, b_span := hb_span, f := f, hf := hf, J := D.M × (Fin p × Fin (n + 1)),
      mrel := Prod.fst, w := w, w_mem := hw_mem, w_span := hw_span }
  obtain ⟨Q⟩ := P.exists_seq
  -- separability
  have hsepV : TopologicalSpace.SeparableSpace (Vsp p n) := separableSpace_piLp
  have hsepE0 : TopologicalSpace.SeparableSpace P.E0 := separableSpace_withLp_prod
  have hsep2 : TopologicalSpace.SeparableSpace ell2 := ell2_separableSpace'
  have hsepL2 : TopologicalSpace.SeparableSpace (L2 (Pre.Seq.Idx P)) := separableSpace_piLp
  have hsepE : TopologicalSpace.SeparableSpace (Pre.Seq.E (P := P)) := separableSpace_withLp_prod
  have hsepR : TopologicalSpace.SeparableSpace ↥Q.R := inferInstance
  refine ⟨↥Q.R, inferInstance, inferInstance, Q.completeSpace_R, Q.X, Q.S, hsepR, Q.X_injective,
    ContinuousLinearMap.ext Q.X_S, ?_, Q.S_qn, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨h, rfl⟩
    exact ⟨Q.jR h, (Q.X_jR h)⟩
  · intro L hL
    exact Q.part_a hL
  · intro m L hL hX hY
    exact Q.closX_eq_of hX hY
  · -- the isomorphism with `L(M; k, κ)` and the gap dimensions
    obtain ⟨φ, h1, h2, h3⟩ := Q.hence hD.2.1 ψ hψle hψ
    refine ⟨φ, fun L L' => h1 L L', fun L => h2 L, fun L L' hcov => h3 L L' hcov.2.2.1 hcov.2.2.2⟩
  · -- part (b): the generators `g_m = ι(gV_m)`
    exact genClause_of_vgen (P := P) Q hV

end ISP
