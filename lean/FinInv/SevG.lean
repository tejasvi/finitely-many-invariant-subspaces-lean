import FinInv.SevD

/-!
# Theorem 6.1: every element of `Lat (T|_𝓡)` lies between `𝒳_m` and `𝒴_m` for exactly one `m`

`Q(T) H_m` is dense in `H_m` (`closure_map_Q`), because each `(T − μ)^r H_m` is. Assume the bounded lifts of
`LiftHyp`, and let `Γ_Q : H → 𝓡` be the lift of `Q(T)` (`gQ`). For `L ∈ Lat (T|_𝓡)`, the closure of `L` in `H`
belongs to `Lat T`, so it equals `H_m` for some `m` (`exists_closure_eq`). Then `Γ_Q H_m ⊆ L`, hence `𝒳_m ⊆ L ⊆ 𝒴_m`.
Conversely, `𝒳_m ⊆ L ⊆ 𝒴_m` forces the closure of `L` in `H` to be `H_m` (`closure_eq_of_between`), and so `m` is
unique (`lat_between`).

`mem_of_coords`: let `L` be `T|_𝓡`-invariant with `𝒳_m ⊆ L ⊆ 𝒴_m`, and let `y ∈ 𝒴_m`. Suppose that for every `μ`
some `l_μ ∈ L` has `π_μ y − π_μ l_μ ∈ 𝒳_{μ,m}`. Then `y ∈ L`.
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

lemma closure_map_mul {A B : H →L[ℂ] H} {N : Submodule ℂ H}
    (hA : (N.map (A : H →ₗ[ℂ] H)).topologicalClosure = N) (hB : (N.map (B : H →ₗ[ℂ] H)).topologicalClosure = N) :
    (N.map ((A * B : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = N := by
  have hN : IsClosed (N : Set H) := by
    rw [← hA]
    exact Submodule.isClosed_topologicalClosure _
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ hN
    rintro _ ⟨x, hx, rfl⟩
    have h1 : B x ∈ N := by
      rw [← hB]
      exact Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩
    have h2 : A (B x) ∈ N := by
      rw [← hA]
      exact Submodule.le_topologicalClosure _ ⟨B x, h1, rfl⟩
    exact h2
  · calc N = (N.map (A : H →ₗ[ℂ] H)).topologicalClosure := hA.symm
      _ ≤ _ := by
        refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
        rintro _ ⟨x, hx, rfl⟩
        rw [← hB] at hx
        refine map_mem_closure A.continuous hx ?_
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩

/-- `Q(T) H_m` is dense in `H_m`. -/
lemma closure_map_Q (hb : GPBase T Hm) (m : D.M) :
    ((Hm m).map ((aeval T (Qp D r) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m := by
  classical
  have key : ∀ s : Finset D.Λ,
      ((Hm m).map ((aeval T (∏ μ ∈ s, (X - C μ.1) ^ r) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (Hm m).map ((aeval T (∏ μ ∈ (∅ : Finset D.Λ), (X - C μ.1) ^ r) : H →L[ℂ] H) : H →ₗ[ℂ] H) =
          Hm m := by
        ext x
        simp
      rw [h1]
      exact (hm_mem_lat hb m).1.submodule_topologicalClosure_eq
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, map_mul, aeval_X_sub_C_pow]
      exact closure_map_mul (GenPos.closure_map_pow_eq (gpbase_sub_smul hb a.1) m r) ih
  exact key Finset.univ

section Comb

variable (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r)

/-- `Lat (T|_𝓡)`. -/
noncomputable abbrev LatC : Set (Submodule ℂ ↥(CombR E)) := @Lat ↥(CombR E) _ _ (SC E)

lemma aeval_mem_latC {L : Submodule ℂ ↥(CombR E)} (hLat : ∀ y ∈ L, SC E y ∈ L) (p : ℂ[X])
    {y : ↥(CombR E)} (hy : y ∈ L) : aeval (SC E) p y ∈ L :=
  aeval_mem_of_inv _ hLat p hy

/-- The closure in `H` of an element of `Lat (T|_𝓡)` belongs to `Lat T`. -/
lemma closure_mem_lat {L : Submodule ℂ ↥(CombR E)} (hLat : L ∈ LatC E) :
    (L.map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure ∈ Lat T := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun x hx => ?_⟩
  refine map_mem_closure T.continuous hx ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨SC E y, hLat.2 y hy, XC_SC E y⟩

lemma exists_closure_eq (hb : GPBase T Hm) {L : Submodule ℂ ↥(CombR E)} (hLat : L ∈ LatC E) :
    ∃ m, (L.map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure = Hm m := by
  obtain ⟨e, he⟩ := hb.iso
  obtain ⟨m, hm⟩ := e.surjective ⟨_, closure_mem_lat E hLat⟩
  exact ⟨m, by rw [← he m, hm]⟩

lemma le_YC {L : Submodule ℂ ↥(CombR E)} {m : D.M}
    (hm : (L.map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure = Hm m) : L ≤ YC E m := fun y hy => by
  show XC E y ∈ Hm m
  rw [← hm]
  exact Submodule.le_topologicalClosure _ ⟨y, hy, rfl⟩

/-- An element of `𝒴_m` whose coordinates agree modulo the `𝒳_{μ,m}` with coordinates of elements of `L` lies in
`L`. -/
lemma mem_of_coords (hL : LiftHyp E) {e : D.Λ → ℂ[X]} (he : CRTHyp D r e) (hb : GPBase T Hm)
    {L : Submodule ℂ ↥(CombR E)} (hLat : ∀ y ∈ L, SC E y ∈ L) {m : D.M} (h1 : XCm E m ≤ L)
    (h2 : L ≤ YC E m) {y : ↥(CombR E)} (hy : y ∈ YC E m) (l : D.Λ → ↥(CombR E))
    (hl : ∀ μ, l μ ∈ L) (hyl : ∀ μ, πC E μ y - πC E μ (l μ) ∈ Xe (E μ) m) : y ∈ L := by
  classical
  have hz : (∑ ν : D.Λ, aeval (SC E) (e ν) (l ν)) ∈ L :=
    Submodule.sum_mem _ fun ν _ => aeval_mem_latC E hLat _ (hl ν)
  have hyz : y - ∑ ν : D.Λ, aeval (SC E) (e ν) (l ν) ∈ YC E m := (YC E m).sub_mem hy (h2 hz)
  have key : y - ∑ ν : D.Λ, aeval (SC E) (e ν) (l ν) ∈ L := by
    refine h1 ((mem_XCm_iff E hL he hb hyz).2 fun μ => ?_)
    rw [map_sub, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ), πC_aeval]
    have hA : aeval (Sf (E μ)) (e μ) (πC E μ (l μ)) - πC E μ (l μ) ∈ Xe (E μ) m := by
      have h3 : aeval (Sf (E μ)) (e μ) (πC E μ (l μ)) - πC E μ (l μ) =
          aeval (Sf (E μ)) (e μ - 1) (πC E μ (l μ)) := by
        rw [map_sub, map_one, sub_apply, one_apply_eq_self]
      rw [h3]
      exact aeval_Ye_Xe (E μ) hb (he.2 μ) (πC_mem_Ye E (h2 (hl μ)) μ)
    have hB : ∑ ν ∈ Finset.univ.erase μ, πC E μ (aeval (SC E) (e ν) (l ν)) ∈ Xe (E μ) m :=
      Submodule.sum_mem _ fun ν hν => by
        rw [πC_aeval]
        exact aeval_Ye_Xe (E μ) hb (he.1 ν μ (Finset.ne_of_mem_erase hν).symm) (πC_mem_Ye E (h2 (hl ν)) μ)
    have h4 := Submodule.sub_mem _ (Submodule.sub_mem _ (hyl μ) hA) hB
    convert h4 using 1
    abel
  have h5 := L.add_mem key hz
  rwa [sub_add_cancel] at h5

variable [CompleteSpace H] (hL : LiftHyp E)
include hL

/-- `Γ_Q : H → 𝓡`, the lift of `Q(T)`. -/
noncomputable def gQ : H →L[ℂ] ↥(CombR E) :=
  mkCL E (aeval T (Qp D r) : H →L[ℂ] H)
    (fun ν => Classical.choose (hL H ν _ (fun v => aeval_mem_rangeX (E ν) (dvd_Qp_self ν) v)))
    (fun ν => Classical.choose_spec (hL H ν _ (fun v => aeval_mem_rangeX (E ν) (dvd_Qp_self ν) v)))

lemma XC_gQ (h : H) : XC E (gQ E hL h) = aeval T (Qp D r) h := rfl

lemma gQ_XC (y : ↥(CombR E)) : gQ E hL (XC E y) = aeval (SC E) (Qp D r) y :=
  XC_injective E (by rw [XC_gQ, XC_aeval])

lemma gQ_mem {L : Submodule ℂ ↥(CombR E)} (hLat : L ∈ LatC E) {m : D.M}
    (hm : (L.map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure = Hm m) {h : H} (hh : h ∈ Hm m) :
    gQ E hL h ∈ L := by
  rw [← hm] at hh
  refine (hLat.1.preimage (gQ E hL).continuous).closure_subset_iff.2 ?_ hh
  rintro _ ⟨y, hy, rfl⟩
  show gQ E hL (XC E y) ∈ L
  rw [gQ_XC]
  exact aeval_mem_latC E hLat.2 _ hy

lemma XCm_le {L : Submodule ℂ ↥(CombR E)} (hLat : L ∈ LatC E) {m : D.M}
    (hm : (L.map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure = Hm m) : XCm E m ≤ L := by
  refine Submodule.topologicalClosure_minimal _ ?_ hLat.1
  rintro y ⟨h, hh, hhy⟩
  have hhy' : aeval T (Qp D r) h = XC E y := hhy
  have hy : y = gQ E hL h := XC_injective E (by rw [XC_gQ, hhy'])
  rw [hy]
  exact gQ_mem E hL hLat hm hh

/-- If `𝒳_m ⊆ L ⊆ 𝒴_m`, then the closure of `L` in `H` is `H_m`. -/
lemma closure_eq_of_between (hb : GPBase T Hm) {L : Submodule ℂ ↥(CombR E)} {m : D.M} (h1 : XCm E m ≤ L)
    (h2 : L ≤ YC E m) : (L.map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure = Hm m := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (hm_mem_lat hb m).1
    rintro _ ⟨y, hy, rfl⟩
    exact h2 hy
  · rw [← closure_map_Q (r := r) hb m]
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨h, hh, rfl⟩
    exact Submodule.le_topologicalClosure _
      ⟨gQ E hL h, h1 (Submodule.le_topologicalClosure _ ⟨h, hh, rfl⟩), rfl⟩

/-- Every element of `Lat (T|_𝓡)` lies between `𝒳_m` and `𝒴_m` for exactly one `m`. -/
theorem lat_between (hb : GPBase T Hm) {L : Submodule ℂ ↥(CombR E)} (hLat : L ∈ LatC E) :
    ∃! m : D.M, XCm E m ≤ L ∧ L ≤ YC E m := by
  obtain ⟨m, hm⟩ := exists_closure_eq E hb hLat
  refine ⟨m, ⟨XCm_le E hL hLat hm, le_YC E hm⟩, fun m' hm' => ?_⟩
  have h := closure_eq_of_between E hL hb hm'.1 hm'.2
  rw [hm] at h
  exact le_antisymm ((GenPos.le_iff hb m' m).1 h.ge) ((GenPos.le_iff hb m m').1 h.le)

end Comb

end Sev
end FinInv
