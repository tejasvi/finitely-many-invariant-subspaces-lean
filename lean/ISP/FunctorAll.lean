import ISP.FunctorAllC

/-!
# The realization of functors `F : M → Mod`, for every functor with `F(0) = 0`

* `thm_functor_all_lat : stmt_thm_functor_all_lat`: Theorem 9.8 (`thm:functor`) of "Attainable lattices after a
  counterexample to the invariant subspace problem", version 4, for every functor.
* `thm_functor_all : stmt_thm_functor_all`: Theorem 5.3 (`thm:functor`) of "Operators with finitely many invariant
  subspaces". It follows from the first by omitting conjuncts.

The statements are in `ISP/SpecFunctorAll.lean`. The proof: a presentation of `F` by a free module
(`FunctorAll.exists_pres`), the space `𝓡` of the construction for the kernels `N_m` of the presentation
(`FunctorAll.exists_pre` and Steps 3 to 6), the isomorphisms `Φ_m` (`FunctorAll.exists_iso`, `FunctorAll.isFunctorIso`),
and the isomorphism of `Lat(T|_𝓡)` with `L(F)` (`FunctorAll.exists_phi`).
-/

namespace ISP

open ISP.Functor ISP.FunctorAll

/-- **Theorem 9.8** (`thm:functor`) for every functor `F : M → Mod` with `F(0) = 0`. -/
theorem thm_functor_all_lat : stmt_thm_functor_all_lat := by
  intro H _ _ _ _ M _ _ _ F T Hm r hbase hgp h0 hr hz
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  obtain ⟨p, c, π, hπ⟩ := exists_pres F h0 hz
  have hN : ∀ m, (fun m => Vm c m ⊓ LinearMap.ker (π m)) m = Vm c m ⊓ LinearMap.ker (π m) := fun _ => rfl
  refine exists_pre hbase hgp c (fun m => Vm c m ⊓ LinearMap.ker (π m)) hπ.ne (fun _ => inf_le_left)
    (N_z hπ hN) (N_mono hπ hN) ?_
  rintro x hx q d b b_perp b_span f hf J _ _ mrel w w_mem w_span ⟨Q⟩
  have D := quotModel Q
  choose Φ hΦ using fun m => exists_iso hπ hN D m
  exact ⟨↥Q.R, inferInstance, inferInstance, Q.completeSpace_R, Q.X, Q.S, Φ, separable Q, isRangeOf Q,
    isFunctorIso hπ D hΦ, Q.S_qn, fun L hL => Q.part_a hL, fun m L _ hX hY => Q.closX_eq_of hX hY,
    exists_phi hπ hN D (latModel Q) hΦ hz⟩

/-- **Theorem 5.3** (`thm:functor`) for every functor `F : M → Mod` with `F(0) = 0`. -/
theorem thm_functor_all : stmt_thm_functor_all := by
  intro H _ _ _ _ M _ _ _ F T Hm r hbase hgp h0 hr hz
  obtain ⟨R, i1, i2, i3, X, S, Φ, h1, h2, h3, -⟩ := thm_functor_all_lat H M F T Hm r hbase hgp h0 hr hz
  exact ⟨R, i1, i2, i3, X, S, Φ, h1, h2, h3⟩

end ISP
