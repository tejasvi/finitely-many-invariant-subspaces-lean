import ISP.FunctorAllB
import ISP.FunctorMain

/-!
# Theorem 5.3 (`thm:functor`) for every functor: the space `𝓡` of the construction

`P : Pre H M` and `Q : P.Seq` are the data of Steps 1 to 3 of the construction for arbitrary increasing `z`-invariant
submodules `N_m ⊆ V_m` (`ISP/FunctorStep3.lean`). The space `𝓡 = Q.R` with `X = Q.X`, `S = Q.S` and `ι = Q.iotaR` has
the properties used in `ISP/FunctorAllB.lean`, by Steps 3 to 6 (`ISP/FunctorStep3b.lean` to `ISP/FunctorMain.lean`).

* `isRangeOf`, `quotModel`, `latModel`: the structures `IsRangeOf`, `QuotModel` and `LatModel` for `𝓡`.
* `exists_pre`: data `P` and `Q` exist for given `T`, `H_m`, `c` and `N_m`. The vectors `x_i` and the functionals `f_l`
  are those of `exists_gens` and `exists_funcs`. The relations and the `b_l` are the orthogonal projections of the unit
  vectors to `N_m` and to `V_m ⊖ N_m`, as in `Functor.thm_functor_gap_of_pres` (`ISP/FunctorMain.lean`).
* `separable`: `𝓡` is separable if `H` is.
-/

namespace ISP
namespace FunctorAll

open ISP.Functor ISP.Functor.Pre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]

theorem isRangeOf {P : Pre H M} (Q : P.Seq) : IsRangeOf (R := ↥Q.R) Q.X Q.S P.T P.Hm (P.n + 1) where
  inj := Q.X_injective
  comm := ContinuousLinearMap.ext Q.X_S
  range_le := by
    rintro _ ⟨h, rfl⟩
    exact ⟨Q.jR h, Q.X_jR h⟩
  funX_le := Q.XM_le_YM
  funX_mem m := ⟨Q.isClosed_XM m, fun _ hy => Q.S_mem_XM hy⟩
  funY_mem m := by
    refine ⟨(GenPos.mem_lat P.base m).1.preimage Q.X.continuous, fun y hy => ?_⟩
    show Q.X (Q.S y) ∈ P.Hm m
    rw [Q.X_S]
    exact (GenPos.mem_lat P.base m).2 _ hy
  funY_mono m m' h := fun _ hy => (GenPos.le_iff P.base m m').2 h hy

theorem quotModel {P : Pre H M} (Q : P.Seq) : QuotModel (R := ↥Q.R) Q.X Q.S P.T P.Hm (P.n + 1) P.c P.N
    (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) where
  mem_Y _ _ hs := Q.iotaR_mem_YM hs
  split m y hy := by
    obtain ⟨x, hx, v, ⟨s, hs, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (Q.YM_le m hy)
    refine ⟨s, hs, ?_⟩
    rw [add_sub_cancel_right]
    exact hx
  mem_X m s hs := ⟨fun h => Q.mem_N_of_mem_XM hs h, fun h => Q.map_N_le_XM m ⟨s, h, rfl⟩⟩
  S_mem _ _ hy := Q.S_mem_XM hy
  S_iota m s hs := by
    have h : Q.S (Q.iotaR s) - Q.iotaR (zop P.p P.n s) = Q.jR (uop P.x s) := by
      rw [Q.S_iotaR, add_sub_cancel_left]
    have h1 : Q.S (Q.iotaR s) - Q.iotaR (zop P.p P.n s) ∈ Q.XM m := by
      rw [h]
      exact Q.jR_mem_XM (uop_mem P.base P.hx.mem hs)
    exact h1
  mono _ _ h := Q.XM_mono h

/-- The gap dimension over the same `m`, in terms of the subspaces `W` of `V`. -/
theorem gap_dim {P : Pre H M} (Q : P.Seq) {L L' : ↥Q.LatS} (hle : L.1 ≤ L'.1) (hm : Q.fib L = Q.fib L') :
    HasDim (L'.1 ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L.1))
      ((Module.finrank ℂ ↥(Q.presEquiv L').1.2 - Module.finrank ℂ ↥(Q.presEquiv L).1.2 : ℕ) : ℕ∞) := by
  have hW : (Q.presEquiv L).1.2 ≤ (Q.presEquiv L').1.2 := ((Q.presEquiv_le_iff L L').1 hle).2
  have hu' : Seq.IsW P (Q.fib L) (Q.presEquiv L').1.2 := by
    rw [hm]; exact (Q.presEquiv L').2
  have hL' : Q.Lfrom (Q.fib L) (Q.presEquiv L').1.2 = L'.1 := by
    rw [hm]; exact Q.Lfrom_presEquiv L'
  exact Or.inr ⟨_, rfl, Q.finrank_gap (Q.presEquiv L).2 hu' hW (Q.Lfrom_presEquiv L) hL'⟩

theorem latModel {P : Pre H M} (Q : P.Seq) : LatModel (R := ↥Q.R) Q.X Q.S P.T P.Hm (P.n + 1) P.c P.N
    (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) Q.presEquiv where
  le_iff L L' := Q.presEquiv_le_iff L L'
  between L := ⟨Q.XM_le_of L.2 (Q.closX_fib L), Q.le_YM_of (Q.closX_fib L)⟩
  mem_W _ _ hs := ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  gap _ _ hle hm := gap_dim Q hle hm
  gap_top L L' hle hm := Or.inl ⟨rfl, Q.not_fd_gap L.2 (Q.closX_fib L) (Q.closX_fib L') hle hm⟩

/-- `𝓡` is separable if `H` is. -/
theorem separable [TopologicalSpace.SeparableSpace H] {P : Pre H M} (Q : P.Seq) :
    TopologicalSpace.SeparableSpace ↥Q.R := by
  have hsepV : TopologicalSpace.SeparableSpace (Vsp P.p P.n) := separableSpace_piLp
  have hsepE0 : TopologicalSpace.SeparableSpace P.E0 := separableSpace_withLp_prod
  have hsep2 : TopologicalSpace.SeparableSpace ell2 := ell2_separableSpace'
  have hsepL2 : TopologicalSpace.SeparableSpace (L2 (Pre.Seq.Idx P)) := separableSpace_piLp
  have hsepE : TopologicalSpace.SeparableSpace (Pre.Seq.E (P := P)) := separableSpace_withLp_prod
  infer_instance

/-- The data of Steps 1 to 3 exist for given `T`, `H_m`, `c` and `N_m`. This is stated in the form: a proposition `C`
that follows from such data holds. -/
theorem exists_pre {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H} (hbase : GPBase T Hm) (hgp : InGenPos T Hm) {p n : ℕ}
    (c : Fin p → M) (N : M → Submodule ℂ (Vsp p n)) (hc : ∀ i, c i ≠ ⊥) (hNV : ∀ m, N m ≤ Vm c m)
    (hNz : ∀ m, ∀ s ∈ N m, zop p n s ∈ N m) (hNmono : Monotone N) {C : Prop}
    (hC : ∀ (x : ℕ → H) (hx : IsGens T Hm c x) (q : ℕ) (d : Fin q → M) (b : Fin q → Vsp p n)
      (b_perp : ∀ l, b l ∈ (N (d l))ᗮ) (b_span : ∀ m, Vm c m ⊓ (N m)ᗮ ≤ Submodule.span ℂ (b '' {l | d l = m}))
      (f : ℕ → H) (hf : IsFuncs T Hm d f) (J : Type) (_ : Fintype J) (_ : DecidableEq J) (mrel : J → M)
      (w : J → Vsp p n) (w_mem : ∀ j, w j ∈ N (mrel j))
      (w_span : ∀ m, N m ≤ Submodule.span ℂ (w '' {j | mrel j = m})),
      Nonempty (Pre.Seq
        { T := T, Hm := Hm, base := hbase, gp := hgp, p := p, n := n, c := c, c_ne := hc, N := N, N_le := hNV,
          N_z := hNz, N_mono := hNmono, x := x, hx := hx, q := q, d := d, b := b, b_perp := b_perp,
          b_span := b_span, f := f, hf := hf, J := J, mrel := mrel, w := w, w_mem := w_mem,
          w_span := w_span : Pre H M }) → C) : C := by
  classical
  obtain ⟨x, hx⟩ := exists_gens hbase hgp (cext c)
  -- the points `m`, repeated for each unit vector of `V`
  let eL := Fintype.equivFin (M × (Fin p × Fin (n + 1)))
  let d : Fin (Fintype.card (M × (Fin p × Fin (n + 1)))) → M := fun l => (eL.symm l).1
  have hspan : ∀ (K : M → Submodule ℂ (Vsp p n)) (m : M), K m ≤ Submodule.span ℂ
      ((fun l => (K (d l)).starProjection (EuclideanSpace.single (eL.symm l).2 (1 : ℂ))) '' {l | d l = m}) := by
    intro K m
    refine (le_span_starProjection_single (K m)).trans (Submodule.span_mono ?_)
    rintro _ ⟨ia, rfl⟩
    refine ⟨eL (m, ia), ?_, ?_⟩
    · show (eL.symm (eL (m, ia))).1 = m
      rw [Equiv.symm_apply_apply]
    · show (K (eL.symm (eL (m, ia))).1).starProjection
        (EuclideanSpace.single (eL.symm (eL (m, ia))).2 (1 : ℂ)) = _
      rw [Equiv.symm_apply_apply]
  obtain ⟨f, hf⟩ := exists_funcs hbase hgp (dext d)
  exact hC x hx _ d _ (fun l => (Submodule.mem_inf.mp (Submodule.starProjection_apply_mem _ _)).2)
    (hspan fun m => Vm c m ⊓ (N m)ᗮ) f hf _ inferInstance inferInstance d _
    (fun l => Submodule.starProjection_apply_mem _ _) (hspan N) (Pre.exists_seq _)

end FunctorAll
end ISP
