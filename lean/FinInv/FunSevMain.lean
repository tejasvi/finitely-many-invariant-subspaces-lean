import FinInv.FunSevC

/-!
# Theorem 6.1 for every functor

`thm_several_all : stmt_thm_several_all` (`FinInv/SpecFunSev.lean`), Theorem 6.1 (`thm:several`) of T. S. Tomar,
"Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295). Let `Λ` be the finite set of the
eigenvalues of `z` on the modules `F(m)`, `r ≥ 1` and `r ≥ dim F(m)` for all `m`. Theorem 5.3 (`ISP.thm_functor_all`),
applied to `T - μ` and to the `μ`-primary part of `F` for `μ ∈ Λ`, gives the spaces `𝓡_μ` (`FinInv/FunSevB.lean`), their
intersection `𝓡` has the quotients `𝒴_m / 𝒳_m ≅ F(m)` (`FinInv/FunSevC.lean`), and this determines `Lat (T|_𝓡)`
(`FinInv/FunSevA.lean`). The proof is that of the paper, except for one step of (b): that `T|_𝓡 - ζ` is bijective on
`𝓛 ∈ Lat (T|_𝓡)` for `ζ ∉ Σ`. The paper uses the action of `T - ζ` on the finite-dimensional space `𝒴_m / 𝒳_m`; here,
for `y ∈ 𝓛`, the solution `x ∈ 𝓡` of `(T - ζ) x = y` is shown to be in `𝓛` by means of `Q(T) x = Q(ζ) x + g(T) y`,
where `Q(T) x ∈ 𝒳_m ⊆ 𝓛`, `g(T) y ∈ 𝓛` and `Q(ζ) ≠ 0`.
-/

namespace FinInv

open ISP Polynomial FunSev

universe u v w

/-- `Q(T) H_m` is dense in `H_m`, by (5.1) for the operators `T - μ`. -/
theorem FunSev.closure_map_QL {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : Type w} [Lattice M]
    [BoundedOrder M] [Fintype M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H} (hb : GPBase T Hm) (Λ : Finset ℂ) (r : ℕ)
    (m : M) : ((Hm m).map ((aeval T (QL Λ r) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m := by
  classical
  have key : ∀ s : Finset Λ,
      ((Hm m).map ((aeval T (∏ μ ∈ s, (X - C μ.1) ^ r) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (Hm m).map ((aeval T (∏ μ ∈ (∅ : Finset Λ), (X - C μ.1) ^ r) : H →L[ℂ] H) : H →ₗ[ℂ] H) = Hm m := by
        ext x
        simp
      rw [h1]
      exact (Model.mem_Lat_base hb m).1.submodule_topologicalClosure_eq
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, map_mul, aeval_shift_pow]
      exact Sev.closure_map_mul (GenPos.closure_map_pow_eq (Sev.gpbase_sub_smul hb a.1) m r) ih
  exact key Finset.univ

/-- **Theorem 6.1** (`thm:several`), for every functor. -/
theorem thm_several_all : stmt_thm_several_all.{u, v, w} := by
  classical
  intro H _ _ _ _ M _ _ _ F T Hm Sig hb hσ hgp h0 hF
  -- the eigenvalues
  have hfin : Set.Finite {μ : ℂ | ∃ m, Module.End.HasEigenvalue (F.z m) μ} := by
    have h1 : {μ : ℂ | ∃ m, Module.End.HasEigenvalue (F.z m) μ} = ⋃ m, {μ | Module.End.HasEigenvalue (F.z m) μ} := by
      ext μ
      simp
    rw [h1]
    exact Set.finite_iUnion fun m => Module.End.finite_hasEigenvalue (F.z m)
  let Λ : Finset ℂ := hfin.toFinset
  have hΛ : ∀ m μ, Module.End.HasEigenvalue (F.z m) μ → μ ∈ Λ := fun m μ h => hfin.mem_toFinset.2 ⟨m, h⟩
  have hΛS : ∀ μ ∈ Λ, μ ∈ Sig := fun μ h => by
    obtain ⟨m, hm⟩ := hfin.mem_toFinset.1 h
    exact hF m μ hm
  let r : ℕ := 1 + ∑ m, Module.finrank ℂ (F.obj m)
  have hr : ∀ m, Module.finrank ℂ (F.obj m) ≤ r := fun m =>
    (Finset.single_le_sum (f := fun m => Module.finrank ℂ (F.obj m)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ m)).trans (Nat.le_add_left _ _)
  have hQF : ∀ m, aeval (F.z m) (QL Λ r) = 0 := fun m => aeval_QL (F.z m) (hΛ m) (hr m)
  -- the model
  have hE : ∀ μ : Λ, Nonempty (Dat F T Hm μ.1 r) := fun μ =>
    exists_dat hb (hgp μ.1 (hΛS μ.1 μ.2)) h0 (Nat.le_add_right 1 _)
  let E : ∀ μ : Λ, Dat F T Hm μ.1 r := fun μ => (hE μ).some
  obtain ⟨e, he⟩ := exists_CRT Λ r
  obtain ⟨D⟩ := exists_model E he hQF hb
  have hQ := closure_map_QL hb Λ r
  have hQ0 : ∀ z, (QL Λ r).eval z = 0 → z ∈ Sig := fun z h => hΛS z (QL_root h)
  refine ⟨D.R, inferInstance, inferInstance, inferInstance, D.X, D.S, D.sep, D.inj, ContinuousLinearMap.ext D.comm,
    D.phi hQ hb, D.phi_le_iff hQ hb, D.fst_spec hb, fun m U U' L L' _ hL hL' => D.quot_iso hQ hb hL hL',
    fun L L' hle hne => ⟨D.not_fd hQ hb hle hne, D.gapSpec_eq_Sig hQ hσ hQ0 hb hgp (QL_ne_zero Λ r) hle hne⟩,
    QL Λ r, QL_ne_zero Λ r, hQ0, D.G, ContinuousLinearMap.ext D.X_G, fun m x hx => ?_⟩
  exact D.XX_le_pre hb m _ (D.G_mem m hx)

end FinInv
