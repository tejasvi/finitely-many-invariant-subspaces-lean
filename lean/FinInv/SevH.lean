import FinInv.SevG

/-!
# Theorem 6.1: `Lat (T|_𝓡) ≅ L(M; (k_μ, κ_μ)_{μ ∈ Λ})`

Fix the bounded lifts (`LiftHyp`) and the polynomials `e_μ` (`CRTHyp`). For `L ∈ Lat (T|_𝓡)` let `m` be the unique
index with `𝒳_m ⊆ L ⊆ 𝒴_m` (`mOf`). For each `μ ∈ Λ`, the space `L_μ = π_μ L + 𝒳_{μ,m}` lies in `Lat Sh_μ` and
between `𝒳_{μ,m}` and `𝒴_{μ,m}` (`LmuL`). Put `Φ(L) = (m, (i_μ)_μ)`, where `i_μ` is the second coordinate of the image
of `L_μ` under the isomorphism `φ_μ` of Theorem 5.3 (`Phi`).

The inverse sends `(m, i)` to `{y ∈ 𝒴_m : π_μ y ∈ W_μ for all μ}` (`LPsi`), where `W_μ = φ_μ⁻¹(m, i_μ)` (`Wg`).
`Φ` is an order isomorphism onto `L(M; (k_μ, κ_μ)_μ)` (`phiIso`), and the closure of `L` in `H` is `H_m`
(`phiIso_clos`).
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ} (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r)

/-- `π_μ L + 𝒳_{μ,m}`. -/
noncomputable abbrev Lmu (L : Submodule ℂ ↥(CombR E)) (μ : D.Λ) (m : D.M) : Submodule ℂ (E μ).R :=
  L.map (πC E μ : ↥(CombR E) →ₗ[ℂ] (E μ).R) ⊔ Xe (E μ) m

lemma Lmu_between (hb : GPBase T Hm) {L : Submodule ℂ ↥(CombR E)} {m : D.M} (h2 : L ≤ YC E m) (μ : D.Λ) :
    Xe (E μ) m ≤ Lmu E L μ m ∧ Lmu E L μ m ≤ Ye (E μ) m := by
  refine ⟨le_sup_right, sup_le ?_ (Xe_le_Ye (E μ) hb m)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact πC_mem_Ye E (h2 hy) μ

lemma Lmu_mem (hb : GPBase T Hm) {L : Submodule ℂ ↥(CombR E)} (hLat : L ∈ LatC E) {m : D.M} (h2 : L ≤ YC E m)
    (μ : D.Λ) : Lmu E L μ m ∈ Lat (E μ).Sh := by
  refine ⟨isClosed_between (E μ) hb m (Lmu_between E hb h2 μ).1 (Lmu_between E hb h2 μ).2, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y, hy, rfl⟩ := ha
  rw [map_add]
  refine Submodule.add_mem_sup ⟨SC E y - μ.1 • y, L.sub_mem (hLat.2 y hy) (L.smul_mem _ hy), ?_⟩
    ((Xe_mem_lat (E μ) hb m).2 b hb')
  show πC E μ (SC E y - μ.1 • y) = (E μ).Sh (πC E μ y)
  rw [map_sub, map_smul, πC_SC, add_apply, smul_apply, one_apply_eq_self, add_sub_cancel_right]

/-- `W_μ = φ_μ⁻¹(m, i_μ)`. -/
noncomputable def Wg (u : GLat D) (μ : D.Λ) : Submodule ℂ (E μ).R :=
  ((E μ).φ.symm ⟨(u.val.1, u.val.2 μ), u.2 μ⟩).val

lemma Wg_mem (u : GLat D) (μ : D.Λ) : Wg E u μ ∈ Lat (E μ).Sh := ((E μ).φ.symm _).2

lemma phi_Wg (u : GLat D) (μ : D.Λ) : (E μ).φ ⟨Wg E u μ, Wg_mem E u μ⟩ = ⟨(u.val.1, u.val.2 μ), u.2 μ⟩ :=
  Equiv.apply_symm_apply _ _

lemma Xe_le_Wg (u : GLat D) (μ : D.Λ) : Xe (E μ) u.val.1 ≤ Wg E u μ := by
  have h := ((E μ).φ_mem ⟨Wg E u μ, Wg_mem E u μ⟩).1
  rw [phi_Wg] at h
  exact h

lemma Wg_le_Ye (u : GLat D) (μ : D.Λ) : Wg E u μ ≤ Ye (E μ) u.val.1 := by
  have h := ((E μ).φ_mem ⟨Wg E u μ, Wg_mem E u μ⟩).2.1
  rw [phi_Wg] at h
  exact h

/-- `{y ∈ 𝒴_m : π_μ y ∈ W_μ for all μ}`. -/
noncomputable def LPsi (u : GLat D) : Submodule ℂ ↥(CombR E) :=
  YC E u.val.1 ⊓ ⨅ μ : D.Λ, (Wg E u μ).comap (πC E μ : ↥(CombR E) →ₗ[ℂ] (E μ).R)

lemma mem_LPsi {u : GLat D} {y : ↥(CombR E)} : y ∈ LPsi E u ↔ y ∈ YC E u.val.1 ∧ ∀ μ, πC E μ y ∈ Wg E u μ := by
  rw [LPsi, Submodule.mem_inf, Submodule.mem_iInf]
  rfl

lemma LPsi_mem (hb : GPBase T Hm) (u : GLat D) : LPsi E u ∈ LatC E := by
  refine ⟨?_, fun y hy => ?_⟩
  · have hset : (LPsi E u : Set ↥(CombR E)) =
        (YC E u.val.1 : Set ↥(CombR E)) ∩ ⋂ μ : D.Λ, (πC E μ) ⁻¹' (Wg E u μ : Set (E μ).R) := by
      ext y
      simp only [SetLike.mem_coe, mem_LPsi, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rw [hset]
    exact (isClosed_YC E hb _).inter (isClosed_iInter fun μ => (Wg_mem E u μ).1.preimage (πC E μ).continuous)
  · obtain ⟨hy1, hy2⟩ := (mem_LPsi E).1 hy
    refine (mem_LPsi E).2 ⟨?_, fun μ => ?_⟩
    · show XC E (SC E y) ∈ Hm u.val.1
      rw [XC_SC]
      exact (hm_mem_lat hb _).2 _ hy1
    · rw [πC_SC, add_apply, smul_apply, one_apply_eq_self]
      exact (Wg E u μ).add_mem ((Wg_mem E u μ).2 _ (hy2 μ)) ((Wg E u μ).smul_mem μ.1 (hy2 μ))

lemma XCm_le_LPsi (hb : GPBase T Hm) (u : GLat D) : XCm E u.val.1 ≤ LPsi E u := fun _ hy =>
  (mem_LPsi E).2 ⟨XCm_le_YC E hb _ hy, fun μ => Xe_le_Wg E u μ (πC_mem_Xe E hb hy μ)⟩

lemma LPsi_le_YC (u : GLat D) : LPsi E u ≤ YC E u.val.1 := inf_le_left

lemma Lmu_LPsi (hL : LiftHyp E) {e : D.Λ → ℂ[X]} (he : CRTHyp D r e) (hb : GPBase T Hm) (u : GLat D) (μ : D.Λ) :
    Lmu E (LPsi E u) μ u.val.1 = Wg E u μ := by
  classical
  apply le_antisymm
  · refine sup_le ?_ (Xe_le_Wg E u μ)
    rintro _ ⟨y, hy, rfl⟩
    exact ((mem_LPsi E).1 hy).2 μ
  · intro w hw
    have hw' : ∀ ν, Pi.single (M := fun ν : D.Λ => (E ν).R) μ w ν ∈ Wg E u ν := by
      intro ν
      by_cases h : ν = μ
      · subst h
        rw [Pi.single_eq_same]
        exact hw
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    obtain ⟨y, hy, hyw⟩ := lift_fam E hL he hb (Pi.single (M := fun ν : D.Λ => (E ν).R) μ w)
      fun ν => Wg_le_Ye E u ν (hw' ν)
    have hyL : y ∈ LPsi E u := (mem_LPsi E).2 ⟨hy, fun ν => by
      have h3 := (Wg E u ν).add_mem (Xe_le_Wg E u ν (hyw ν)) (hw' ν)
      rwa [sub_add_cancel] at h3⟩
    have h1 := hyw μ
    rw [Pi.single_eq_same] at h1
    exact Submodule.mem_sup.2 ⟨πC E μ y, ⟨y, hyL, rfl⟩, -(πC E μ y - w), neg_mem h1, by abel⟩

lemma exists_coord {L : Submodule ℂ ↥(CombR E)} {μ : D.Λ} {m : D.M} {y : ↥(CombR E)}
    (h : πC E μ y ∈ Lmu E L μ m) : ∃ l ∈ L, πC E μ y - πC E μ l ∈ Xe (E μ) m := by
  obtain ⟨a, ⟨l, hl, rfl⟩, b, hb', hab⟩ := Submodule.mem_sup.1 h
  refine ⟨l, hl, ?_⟩
  rw [← hab]
  simpa using hb'

section Iso

variable [CompleteSpace H] (hL : LiftHyp E) (hb : GPBase T Hm)

/-- The index `m` with `𝒳_m ⊆ L ⊆ 𝒴_m`. -/
noncomputable def mOf (L : ↥(LatC E)) : D.M := (lat_between E hL hb L.2).exists.choose

lemma mOf_spec (L : ↥(LatC E)) : XCm E (mOf E hL hb L) ≤ L.val ∧ L.val ≤ YC E (mOf E hL hb L) :=
  (lat_between E hL hb L.2).exists.choose_spec

lemma mOf_eq {L : ↥(LatC E)} {m : D.M} (h1 : XCm E m ≤ L.val) (h2 : L.val ≤ YC E m) : mOf E hL hb L = m :=
  (lat_between E hL hb L.2).unique (mOf_spec E hL hb L) ⟨h1, h2⟩

/-- `L_μ = π_μ L + 𝒳_{μ,m}` as an element of `Lat Sh_μ`. -/
noncomputable def LmuL (L : ↥(LatC E)) (μ : D.Λ) : ↥(Lat (E μ).Sh) :=
  ⟨Lmu E L.val μ (mOf E hL hb L), Lmu_mem E hb L.2 (mOf_spec E hL hb L).2 μ⟩

lemma fst_phi_LmuL (L : ↥(LatC E)) (μ : D.Λ) : ((E μ).φ (LmuL E hL hb L μ)).val.1 = mOf E hL hb L :=
  phi_fst_between (E μ) (L := LmuL E hL hb L μ) (Lmu_between E hb (mOf_spec E hL hb L).2 μ).1
    (Lmu_between E hb (mOf_spec E hL hb L).2 μ).2

/-- `Φ(L) = (m, (i_μ)_μ)`. -/
noncomputable def Phi (L : ↥(LatC E)) : GLat D :=
  ⟨(mOf E hL hb L, fun μ => ((E μ).φ (LmuL E hL hb L μ)).val.2), fun μ => by
    have h := ((E μ).φ (LmuL E hL hb L μ)).2
    rw [fst_phi_LmuL] at h
    exact h⟩

/-- `Ψ(m, i) = {y ∈ 𝒴_m : π_μ y ∈ W_μ for all μ}`. -/
noncomputable def Psi (u : GLat D) : ↥(LatC E) := ⟨LPsi E u, LPsi_mem E hb u⟩

variable {e : D.Λ → ℂ[X]} (he : CRTHyp D r e)
include he

lemma Psi_Phi (L : ↥(LatC E)) : Psi E hb (Phi E hL hb L) = L := by
  have hW : ∀ μ, Wg E (Phi E hL hb L) μ = Lmu E L.val μ (mOf E hL hb L) := by
    intro μ
    have h1 : (⟨((Phi E hL hb L).val.1, (Phi E hL hb L).val.2 μ), (Phi E hL hb L).2 μ⟩ :
        GapLat (gapDatumOf D μ.1)) = (E μ).φ (LmuL E hL hb L μ) :=
      Subtype.ext (Prod.ext (fst_phi_LmuL E hL hb L μ).symm rfl)
    show ((E μ).φ.symm _).val = _
    rw [h1, Equiv.symm_apply_apply]
    rfl
  apply Subtype.ext
  show LPsi E (Phi E hL hb L) = L.val
  apply le_antisymm
  · intro y hy
    obtain ⟨hy1, hy2⟩ := (mem_LPsi E).1 hy
    have hex : ∀ μ, ∃ l ∈ L.val, πC E μ y - πC E μ l ∈ Xe (E μ) (mOf E hL hb L) := by
      intro μ
      have h := hy2 μ
      rw [hW] at h
      exact exists_coord E h
    choose l hl hyl using hex
    exact mem_of_coords E hL he hb L.2.2 (mOf_spec E hL hb L).1 (mOf_spec E hL hb L).2 hy1 l hl hyl
  · intro y hy
    refine (mem_LPsi E).2 ⟨(mOf_spec E hL hb L).2 hy, fun μ => ?_⟩
    rw [hW]
    exact Submodule.mem_sup_left ⟨y, hy, rfl⟩

lemma Phi_Psi (u : GLat D) : Phi E hL hb (Psi E hb u) = u := by
  have hm : mOf E hL hb (Psi E hb u) = u.val.1 := mOf_eq E hL hb (XCm_le_LPsi E hb u) (LPsi_le_YC E u)
  have hj : ∀ μ, ((E μ).φ (LmuL E hL hb (Psi E hb u) μ)).val.2 = u.val.2 μ := by
    intro μ
    have h1 : LmuL E hL hb (Psi E hb u) μ = ⟨Wg E u μ, Wg_mem E u μ⟩ := by
      apply Subtype.ext
      show Lmu E (LPsi E u) μ (mOf E hL hb (Psi E hb u)) = Wg E u μ
      rw [hm]
      exact Lmu_LPsi E hL he hb u μ
    rw [h1, phi_Wg]
  apply Subtype.ext
  exact Prod.ext hm (funext hj)

omit he in
lemma LmuL_mono {L L' : ↥(LatC E)} (h : L ≤ L') :
    mOf E hL hb L ≤ mOf E hL hb L' ∧ ∀ μ, LmuL E hL hb L μ ≤ LmuL E hL hb L' μ := by
  have hc := closure_eq_of_between E hL hb (mOf_spec E hL hb L).1 (mOf_spec E hL hb L).2
  have hc' := closure_eq_of_between E hL hb (mOf_spec E hL hb L').1 (mOf_spec E hL hb L').2
  have hmm : Hm (mOf E hL hb L) ≤ Hm (mOf E hL hb L') := by
    rw [← hc, ← hc']
    exact Submodule.topologicalClosure_mono (Submodule.map_mono h)
  have hm := (GenPos.le_iff hb _ _).1 hmm
  exact ⟨hm, fun μ => sup_le_sup (Submodule.map_mono h) (Xe_mono (E μ) hb hm)⟩

lemma Phi_le_iff {L L' : ↥(LatC E)} : Phi E hL hb L ≤ Phi E hL hb L' ↔ L ≤ L' := by
  constructor
  · rintro ⟨hm, hj⟩
    have hle : ∀ μ, LmuL E hL hb L μ ≤ LmuL E hL hb L' μ := by
      intro μ
      rw [(E μ).φ_le]
      refine ⟨?_, ?_⟩
      · rw [fst_phi_LmuL, fst_phi_LmuL]
        exact hm
      · rw [fst_phi_LmuL, fst_phi_LmuL]
        exact hj μ
    intro y hy
    have hex : ∀ μ, ∃ l ∈ L'.val, πC E μ y - πC E μ l ∈ Xe (E μ) (mOf E hL hb L') :=
      fun μ => exists_coord E (hle μ (Submodule.mem_sup_left ⟨y, hy, rfl⟩))
    choose l hl hyl using hex
    exact mem_of_coords E hL he hb L'.2.2 (mOf_spec E hL hb L').1 (mOf_spec E hL hb L').2
      ((GenPos.le_iff hb _ _).2 hm ((mOf_spec E hL hb L).2 hy)) l hl hyl
  · intro h
    obtain ⟨hm, hle⟩ := LmuL_mono E hL hb h
    refine ⟨hm, fun μ => ?_⟩
    obtain ⟨-, h2⟩ := ((E μ).φ_le _ _).1 (hle μ)
    rw [fst_phi_LmuL, fst_phi_LmuL] at h2
    exact h2

/-- `Lat (T|_𝓡) ≅ L(M; (k_μ, κ_μ)_{μ ∈ Λ})`. -/
noncomputable def phiIso : ↥(LatC E) ≃o GLat D where
  toFun := Phi E hL hb
  invFun := Psi E hb
  left_inv := Psi_Phi E hL hb he
  right_inv := Phi_Psi E hL hb he
  map_rel_iff' := Phi_le_iff E hL hb he

lemma phiIso_fst (L : ↥(LatC E)) : (phiIso E hL hb he L).val.1 = mOf E hL hb L := rfl

lemma phiIso_snd (L : ↥(LatC E)) (μ : D.Λ) :
    (phiIso E hL hb he L).val.2 μ = ((E μ).φ (LmuL E hL hb L μ)).val.2 := rfl

omit he in
/-- The closure of `L` in `H` is `H_m`. -/
lemma mOf_clos (L : ↥(LatC E)) :
    ((L : Submodule ℂ ↥(CombR E)).map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure = Hm (mOf E hL hb L) :=
  closure_eq_of_between E hL hb (mOf_spec E hL hb L).1 (mOf_spec E hL hb L).2

lemma phiIso_clos (L : ↥(LatC E)) :
    ((L : Submodule ℂ ↥(CombR E)).map (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure =
      Hm (phiIso E hL hb he L).val.1 :=
  mOf_clos E hL hb L

end Iso

end Sev
end FinInv
