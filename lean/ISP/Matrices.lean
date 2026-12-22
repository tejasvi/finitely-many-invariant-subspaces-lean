import ISP.Spec
import ISP.MatFin
import ISP.MatJordan

/-!
# Proposition 2.2 (finite dimensions)

`ISP.prop_matrices : ISP.stmt_prop_matrices`.

* Part 1 (`ISP.Mat.part1`, file `ISP/MatFin.lean`): if `Lat T` is finite then every eigenspace is
  at most one-dimensional and `T` is cyclic, and `Lat T ≅ ∏_λ Fin (dim V_λ + 1)` by the structure
  theorem `ISP.Mat.gtIso` (file `ISP/MatLin.lean`).
* Part 2 (`ISP.Mat.part2`): the model operator `⊕_i J_{n_i}(i)` (file `ISP/MatJordan.lean`),
  transported to `EuclideanSpace ℂ (ULift (Fin d))`.
* Part 3 (`ISP.Mat.part3`, file `ISP/MatFin.lean`): distributivity is transported along the order
  isomorphism of part 1; a pentagon is not distributive; `1 ⊕ 2²` has a unique atom, which forces a
  single eigenvalue and hence a chain.
-/

namespace ISP

open Module Module.End

universe u

namespace Mat

/-- Part 2 on a given space of the right dimension. -/
theorem part2_aux {r : ℕ} (n : Fin r → ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (hd : finrank ℂ (JX n) = finrank ℂ V) :
    ∃ T : V →L[ℂ] V, Nonempty (↥(Lat T) ≃o ((i : Fin r) → Fin (n i + 1))) := by
  let e : JX n ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq _ _ hd
  let g : End ℂ V := e.toLinearMap ∘ₗ jordanOp n ∘ₗ e.symm.toLinearMap
  refine ⟨LinearMap.toContinuousLinearMap g, ⟨?_⟩⟩
  have hLat : Lat (LinearMap.toContinuousLinearMap g) =
      (Module.End.invtSubmodule g : Set (Submodule ℂ V)) := lat_eq _
  exact (Set.orderIsoOfEq _ _ hLat).trans ((invtConj e (jordanOp n)).trans (jordanIso n))

/-- **Proposition 2.2, part 2**: every finite product of finite chains is `Lat T` for an operator
on a finite-dimensional space. -/
theorem part2 (r : ℕ) (n : Fin r → ℕ) : ∃ (V : Type u) (_ : NormedAddCommGroup V)
    (_ : InnerProductSpace ℂ V) (_ : FiniteDimensional ℂ V) (T : V →L[ℂ] V),
    Nonempty (↥(Lat T) ≃o ((i : Fin r) → Fin (n i + 1))) := by
  obtain ⟨T, hT⟩ := part2_aux n (EuclideanSpace ℂ (ULift.{u} (Fin (finrank ℂ (JX n)))))
    (by simp)
  exact ⟨_, inferInstance, inferInstance, inferInstance, T, hT⟩

end Mat

/-- **Proposition 2.2** (finite dimensions). -/
theorem prop_matrices : stmt_prop_matrices.{u} :=
  ⟨fun V _ _ _ T hfin => Mat.part1 V T hfin, fun r n => Mat.part2 r n,
    fun V _ _ _ T hfin => Mat.part3 V T hfin⟩

end ISP
