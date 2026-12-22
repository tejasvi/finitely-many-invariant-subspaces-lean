import ISP.FunctorStep6

/-!
# Theorem 9.8 (`thm:functor`) for the functor of a gap datum: the assembly

`thm_functor_gap_of_pres : stmt_gap_presentation → stmt_thm_functor_gap`. Given a presentation
(`stmt_gap_presentation`, `ISP/SpecFunctorPres.lean`) of the functor of the gap datum, the data of Steps 1 and 2
are chosen (`exists_gens`, `exists_funcs`, the relations `w_{(m, ia)} = P_{N_m} e_{ia}` and the functionals
`b_{(m, ia)} = P_{V_m ⊖ N_m} e_{ia}`), the recursion of Step 3 is carried out (`exists_seq`), and Steps 3–6 give
`𝓡 = (ker Θ)^⊥`, `X`, `S` with all the properties of `stmt_thm_functor_gap`; the isomorphism with `L(M; k, κ)` is
the composite of `Lat S ≃ PresLat c N` (Step 6) with the isomorphism of the presentation. With
`ISP.gap_presentation : stmt_gap_presentation` (`ISP/FunctorGlueA.lean`–`FunctorGlueC.lean`) this gives
`stmt_thm_functor_gap`.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace
open Filter Topology

/-! ### Separability -/

theorem ell2_separableSpace' : TopologicalSpace.SeparableSpace ell2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hs : TopologicalSpace.IsSeparable (Set.range (default : HilbertBasis ℕ ℂ ell2)) :=
    (Set.countable_range _).isSeparable
  have h2 := (hs.span (R := ℂ)).closure
  have h3 : closure ((Submodule.span ℂ (Set.range (default : HilbertBasis ℕ ℂ ell2))) :
      Set ell2) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, (default : HilbertBasis ℕ ℂ ell2).dense_span,
      Submodule.top_coe]
  rwa [h3] at h2

theorem separableSpace_withLp_prod {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace B] :
    TopologicalSpace.SeparableSpace (WithLp 2 (A × B)) :=
  (Function.Surjective.denseRange (fun x : WithLp 2 (A × B) => ⟨x.ofLp, by simp⟩ :
    Function.Surjective (WithLp.toLp 2 : A × B → WithLp 2 (A × B)))).separableSpace
    (WithLp.prod_continuous_toLp 2 A B)

theorem separableSpace_piLp {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ i, NormedAddCommGroup (B i)]
    [∀ i, TopologicalSpace.SeparableSpace (B i)] : TopologicalSpace.SeparableSpace (PiLp 2 B) :=
  (Function.Surjective.denseRange (fun x : PiLp 2 B => ⟨x.ofLp, by simp⟩ :
    Function.Surjective (WithLp.toLp 2 : (∀ i, B i) → PiLp 2 B))).separableSpace
    (PiLp.continuous_toLp 2 B)


/-! ### The bijection `Lat S ≃ PresLat c N` -/

namespace Pre
namespace Seq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]
variable {P : Pre H M} (Q : P.Seq)

/-- The fibre `m` of `𝓛 ∈ Lat S` (`closX 𝓛 = H_m`). -/
noncomputable def fib (L : ↥Q.LatS) : M := Classical.choose (Q.exists_fiber L.2)

theorem closX_fib (L : ↥Q.LatS) : Q.closX L.1 = P.Hm (Q.fib L) := Classical.choose_spec (Q.exists_fiber L.2)

/-- `𝓛 ↦ (m, ι⁻¹(𝓛) ∩ V_m)`. -/
noncomputable def toPres (L : ↥Q.LatS) : PresLat P.c P.N :=
  ⟨(Q.fib L, Q.Wof L.1 (Q.fib L)), Q.isW_Wof L.2 (Q.closX_fib L)⟩

/-- `(m, W) ↦ 𝒳_m + ι(W)`. -/
noncomputable def ofPres (u : PresLat P.c P.N) : ↥Q.LatS := ⟨Q.Lfrom u.1.1 u.1.2, Q.Lfrom_mem_lat u.2⟩

theorem fib_ofPres (u : PresLat P.c P.N) : Q.fib (Q.ofPres u) = u.1.1 :=
  Q.fiber_unique (Q.closX_fib (Q.ofPres u)) (Q.closX_Lfrom u.2)

/-- `Lat S ≃ PresLat c N` (Step 6). -/
noncomputable def presEquiv : ↥Q.LatS ≃ PresLat P.c P.N where
  toFun := Q.toPres
  invFun := Q.ofPres
  left_inv L := Subtype.ext (Q.Lfrom_Wof L.2 (Q.closX_fib L))
  right_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · exact Q.fib_ofPres u
    · show Q.Wof (Q.Lfrom u.1.1 u.1.2) (Q.fib (Q.ofPres u)) = u.1.2
      rw [Q.fib_ofPres u]
      exact Q.Wof_Lfrom u.2

theorem presEquiv_apply (L : ↥Q.LatS) : (Q.presEquiv L).1 = (Q.fib L, Q.Wof L.1 (Q.fib L)) := rfl

theorem Lfrom_presEquiv (L : ↥Q.LatS) : Q.Lfrom (Q.presEquiv L).1.1 (Q.presEquiv L).1.2 = L.1 :=
  Q.Lfrom_Wof L.2 (Q.closX_fib L)

theorem presEquiv_le_iff (L L' : ↥Q.LatS) :
    L.1 ≤ L'.1 ↔ presLE P.c P.N (Q.presEquiv L) (Q.presEquiv L') := by
  rw [← Q.Lfrom_presEquiv L, ← Q.Lfrom_presEquiv L']
  exact Q.Lfrom_le_iff (Q.presEquiv L).2 (Q.presEquiv L').2


/-- The "Hence" part of Theorem 9.8 for a presentation isomorphism `ψ : PresLat c N ≃ L(M; k, κ)`, stated for the
objects of Steps 5–6. -/
theorem hence {D : GapDatum} {P : Pre H D.M} (Q : P.Seq) (hκ0 : ∀ m : D.M, D.κ m m = 0)
    (ψ : PresLat P.c P.N ≃ GapLat D) (hψle : ∀ u v, presLE P.c P.N u v ↔ gapLE D (ψ u) (ψ v))
    (hψ : ∀ u, (ψ u).val.1 = u.val.1 ∧
      Module.finrank ℂ ↥u.val.2 = Module.finrank ℂ ↥(P.N u.val.1) + (ψ u).val.2) :
    ∃ φ : ↥Q.LatS ≃ GapLat D, (∀ L L' : ↥Q.LatS, L.1 ≤ L'.1 ↔ gapLE D (φ L) (φ L')) ∧
      (∀ L : ↥Q.LatS, Q.XM (φ L).val.1 ≤ L.1 ∧ L.1 ≤ Q.YM (φ L).val.1 ∧
        HasDim (L.1 ⊓ Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) (Q.XM (φ L).val.1)) ((φ L).val.2 : ℕ∞)) ∧
      ∀ L L' : ↥Q.LatS, L.1 < L'.1 → (∀ L'' ∈ Q.LatS, L.1 ≤ L'' → L'' ≤ L'.1 → L'' = L.1 ∨ L'' = L'.1) →
        ((φ L).val.1 = (φ L').val.1 → HasDim (L'.1 ⊓ Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L.1) 1) ∧
        ((φ L).val.1 ≠ (φ L').val.1 → HasDim (L'.1 ⊓ Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L.1) ⊤) := by
  classical
  have hord : ∀ L L' : ↥Q.LatS, L.1 ≤ L'.1 ↔ gapLE D (ψ (Q.presEquiv L)) (ψ (Q.presEquiv L')) :=
    fun L L' => (Q.presEquiv_le_iff L L').trans (hψle _ _)
  have hfib : ∀ L : ↥Q.LatS, (ψ (Q.presEquiv L)).val.1 = Q.fib L := fun L => (hψ _).1
  refine ⟨Q.presEquiv.trans ψ, fun L L' => hord L L', fun L => ?_, fun L L' hlt hcov => ?_⟩
  · show Q.XM (ψ (Q.presEquiv L)).val.1 ≤ L.1 ∧ L.1 ≤ Q.YM (ψ (Q.presEquiv L)).val.1 ∧
      HasDim (L.1 ⊓ Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) (Q.XM (ψ (Q.presEquiv L)).val.1))
        ((ψ (Q.presEquiv L)).val.2 : ℕ∞)
    rw [hfib L]
    refine ⟨Q.XM_le_of L.2 (Q.closX_fib L), Q.le_YM_of (Q.closX_fib L), ?_⟩
    have hNW : IsW P (Q.fib L) (P.N (Q.fib L)) := ⟨le_rfl, P.N_le _, P.N_z _⟩
    have hLfromN : Q.Lfrom (Q.fib L) (P.N (Q.fib L)) = Q.XM (Q.fib L) :=
      le_antisymm (sup_le le_rfl (Q.map_N_le_XM _)) le_sup_left
    obtain ⟨hfd, hfr⟩ := Q.finrank_gap hNW (Q.presEquiv L).2 (Q.presEquiv L).2.1 hLfromN
      (Q.Lfrom_presEquiv L)
    refine Or.inr ⟨(ψ (Q.presEquiv L)).val.2, rfl, hfd, ?_⟩
    rw [hfr, (hψ (Q.presEquiv L)).2]
    show Module.finrank ℂ ↥(P.N (Q.presEquiv L).1.1) + _ - Module.finrank ℂ ↥(P.N (Q.fib L)) = _
    rw [show (Q.presEquiv L).1.1 = Q.fib L from rfl]
    omega
  · constructor
    · intro hsame
      have hm : Q.fib L = Q.fib L' := by rw [← hfib L, ← hfib L']; exact hsame
      have hW : (Q.presEquiv L).1.2 ≤ (Q.presEquiv L').1.2 := ((Q.presEquiv_le_iff L L').mp hlt.le).2
      have hu' : IsW P (Q.fib L) (Q.presEquiv L').1.2 := by
        rw [hm]; exact (Q.presEquiv L').2
      have hL' : Q.Lfrom (Q.fib L) (Q.presEquiv L').1.2 = L'.1 := by
        rw [hm]; exact Q.Lfrom_presEquiv L'
      obtain ⟨hfd, hfr⟩ := Q.finrank_gap (Q.presEquiv L).2 hu' hW (Q.Lfrom_presEquiv L) hL'
      refine Or.inr ⟨1, rfl, hfd, ?_⟩
      rw [hfr, (hψ (Q.presEquiv L)).2, (hψ (Q.presEquiv L')).2]
      have hmm : (ψ (Q.presEquiv L)).val.1 = (ψ (Q.presEquiv L')).val.1 := hsame
      have hle1 : (ψ (Q.presEquiv L)).val.2 ≤ (ψ (Q.presEquiv L')).val.2 := by
        have := ((hord L L').mp hlt.le).2
        rw [hmm, hκ0, zero_add] at this
        exact this
      have hlt1 : (ψ (Q.presEquiv L)).val.2 < (ψ (Q.presEquiv L')).val.2 := by
        refine lt_of_le_of_ne hle1 fun heq => ?_
        have h2 : gapLE D (ψ (Q.presEquiv L')) (ψ (Q.presEquiv L)) := by
          refine ⟨hmm ▸ le_rfl, ?_⟩
          rw [hmm, hκ0, zero_add, ← heq]
        exact not_le_of_gt hlt ((hord L' L).mpr h2)
      have hk : (ψ (Q.presEquiv L)).val.2 + 1 ≤ D.k (ψ (Q.presEquiv L')).val.1 :=
        (Nat.succ_le_of_lt hlt1).trans (ψ (Q.presEquiv L')).property
      obtain ⟨v, hv⟩ : ∃ v : GapLat D,
          v.val = ((ψ (Q.presEquiv L')).val.1, (ψ (Q.presEquiv L)).val.2 + 1) := ⟨⟨_, hk⟩, rfl⟩
      obtain ⟨L'', hL''⟩ : ∃ L'' : ↥Q.LatS, ψ (Q.presEquiv L'') = v :=
        ⟨(Q.presEquiv.trans ψ).symm v, (Q.presEquiv.trans ψ).apply_symm_apply v⟩
      have hv1 : v.val.1 = (ψ (Q.presEquiv L')).val.1 := by rw [hv]
      have hv2 : v.val.2 = (ψ (Q.presEquiv L)).val.2 + 1 := by rw [hv]
      have h1 : L.1 ≤ L''.1 := by
        rw [hord, hL'']
        refine ⟨?_, ?_⟩
        · rw [hv1, hmm]
        · rw [hv2]; omega
      have h2 : L''.1 ≤ L'.1 := by
        rw [hord, hL'']
        refine ⟨?_, ?_⟩
        · rw [hv1]
        · rw [hv1, hv2, hκ0]; omega
      have hNN : Module.finrank ℂ ↥(P.N (Q.presEquiv L').1.1) = Module.finrank ℂ ↥(P.N (Q.presEquiv L).1.1) := by
        rw [show (Q.presEquiv L').1.1 = Q.fib L' from rfl, show (Q.presEquiv L).1.1 = Q.fib L from rfl, hm]
      rcases hcov L''.1 L''.2 h1 h2 with heq | heq
      · have hLL : L'' = L := Subtype.ext heq
        rw [hLL] at hL''
        have := congrArg (fun z : GapLat D => z.val.2) hL''
        simp only [hv2] at this
        omega
      · have hLL : L'' = L' := Subtype.ext heq
        rw [hLL] at hL''
        have := congrArg (fun z : GapLat D => z.val.2) hL''
        simp only [hv2] at this
        omega
    · intro hne
      have hne' : Q.fib L ≠ Q.fib L' := by rw [← hfib L, ← hfib L']; exact hne
      exact Or.inl ⟨rfl, Q.not_fd_gap L.2 (Q.closX_fib L) (Q.closX_fib L') hlt.le hne'⟩

end Seq
end Pre

/-! ### Choices of relations and functionals -/

section Choices

variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]

theorem le_span_starProjection_single {p n : ℕ} (K : Submodule ℂ (Vsp p n)) :
    K ≤ Submodule.span ℂ (Set.range fun ia : Fin p × Fin (n + 1) =>
      K.starProjection (EuclideanSpace.single ia (1 : ℂ))) := by
  intro s hs
  have hexp := (EuclideanSpace.basisFun (Fin p × Fin (n + 1)) ℂ).sum_repr s
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at hexp
  have hP : K.starProjection s = s := (Submodule.starProjection_eq_self_iff).mpr hs
  rw [← hP, ← hexp, map_sum]
  refine Submodule.sum_mem _ fun ia _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ia, rfl⟩)

end Choices

/-! ### The main theorem -/

theorem thm_functor_gap_of_pres (hpres : stmt_gap_presentation) : stmt_thm_functor_gap := by
  intro H _ _ _ _ D T Hm r hD hk0 hbase hgp hr hkr
  classical
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  obtain ⟨p, c, N, hc, hNV, hNz, hNmono, ψ, hψle, hψ⟩ := hpres D hD hk0 n hkr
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
    ContinuousLinearMap.ext Q.X_S, ?_, Q.S_qn, ?_, ?_, ?_⟩
  · rintro _ ⟨h, rfl⟩
    exact ⟨Q.jR h, (Q.X_jR h)⟩
  · intro L hL
    exact Q.part_a hL
  · intro m L hL hX hY
    exact Q.closX_eq_of hX hY
  · -- the isomorphism with `L(M; k, κ)` and the gap dimensions
    obtain ⟨φ, h1, h2, h3⟩ := Q.hence hD.2.1 ψ hψle hψ
    refine ⟨φ, fun L L' => h1 L L', fun L => h2 L, fun L L' hcov => h3 L L' hcov.2.2.1 hcov.2.2.2⟩

end Functor
end ISP
