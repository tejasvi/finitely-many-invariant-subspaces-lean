import FinInv.SpecFunSev
import FinInv.GapSpecB
import FinInv.OpC
import FinInv.ThmBTransfer
import FinInv.SevA
import ISP.GenPosA
import ISP.GenPosG

/-!
# Theorem 6.1 for every functor: the lattice of `T|_𝓡`

`Model F T Hm Q` collects what is needed about the space `𝓡`: a Hilbert space `R` with a bounded injective `X : R → H`,
a bounded `S` with `X S = T X`, a bounded `G : H → R` with `X G = Q(T)`, and for every `m` a linear map `θ_m` of
`𝒴_m = 𝓡 ∩ H_m` onto `F(m)` whose kernel is `𝒳_m`, the closure of `G H_m`, such that `θ_m (S y) = z θ_m y` and
`θ_{m'} y = F(m → m') θ_m y`. So `𝒴_m / 𝒳_m ≅ F(m)`, naturally in `m`.

From this the parts (a), (b) and (c) of Theorem 6.1 (`thm:several`) follow, as in the paper:
* `exists_fst`: for `𝓛 ∈ Lat S` the closure of `X 𝓛` in `H` is some `H_m`, and then `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m`, since
  `G (X y) = Q(S) y ∈ 𝓛` for `y ∈ 𝓛`.
* `phi`: `𝓛 ↦ (m, θ_m 𝓛)` is an isomorphism of `Lat S` onto `L(F)`, with the inverse `(m, U) ↦ θ_m⁻¹ U`. The subspace
  `θ_m⁻¹ U` is closed, because it is the sum of the closed subspace `𝒳_m` and a finite-dimensional one.
* `quot_iso`: `𝓛'/𝓛 ≅ U'/U` for `𝓛 ⊆ 𝓛'` with the same `m`.
* `not_fd`: `𝓛' ⊖ 𝓛` is infinite-dimensional for different `m`, since the gaps of `Lat T` are infinite-dimensional.
* `bij_of_notMem`, `gapSpec_eq_Sig`: for `ζ ∉ Σ` every `𝓛 ∈ Lat S` is mapped by `S - ζ` onto itself, since
  `Q(ζ) (S - ζ)⁻¹ y = G (T - ζ)⁻¹ X y - g(S) y`, where `Q(z) - Q(ζ) = (z - ζ) g(z)`. For `ζ ∈ Σ`, `S - ζ` is not onto
  `𝓛'/𝓛`, by the general position of `T - ζ` (`Op.not_le_map_sup`).
-/

set_option linter.unusedSectionVars false

namespace FinInv
namespace FunSev

open ISP Polynomial

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : Type w} [Lattice M] [BoundedOrder M]
  [Fintype M]

/-- The space `𝓡` with the maps `θ_m : 𝒴_m → F(m)`. -/
structure Model (F : ModFunctor.{v} M) (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (Q : ℂ[X]) where
  /-- The space `𝓡`. -/
  R : Type u
  [grp : NormedAddCommGroup R]
  [ips : InnerProductSpace ℂ R]
  [cpl : CompleteSpace R]
  sep : TopologicalSpace.SeparableSpace R
  /-- The inclusion `𝓡 → H`. -/
  X : R →L[ℂ] H
  /-- The operator `T|_𝓡`. -/
  S : R →L[ℂ] R
  /-- The operator `Q(T) : H → 𝓡`. -/
  G : H →L[ℂ] R
  inj : Function.Injective X
  comm : ∀ y, X (S y) = T (X y)
  X_G : ∀ h, X (G h) = aeval T Q h
  /-- The map `𝒴_m → F(m)`. -/
  θ : ∀ m, ↥(funY X (Hm m)) →ₗ[ℂ] F.obj m
  surj : ∀ m, Function.Surjective (θ m)
  ker : ∀ m (y : ↥(funY X (Hm m))), θ m y = 0 ↔ (y : R) ∈ ((Hm m).map (G : H →ₗ[ℂ] R)).topologicalClosure
  z : ∀ m (y : ↥(funY X (Hm m))) (h : S y ∈ funY X (Hm m)), θ m ⟨S y, h⟩ = F.z m (θ m y)
  nat : ∀ {m m' : M} (h : m ≤ m') (y : ↥(funY X (Hm m))) (hy : (y : R) ∈ funY X (Hm m')),
    θ m' ⟨y, hy⟩ = F.map h (θ m y)

attribute [instance] Model.grp Model.ips Model.cpl

/-- For `m < m'` the gap between `H_m` and `H_{m'}` is infinite-dimensional. -/
theorem not_fd_base {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H} (hb : GPBase T Hm) {m m' : M} (h : m < m') :
    ¬ FiniteDimensional ℂ ↥(Hm m' ⊓ (Hm m)ᗮ) := by
  intro hfd
  obtain ⟨c, hc, hcm⟩ := exists_covBy_le_of_lt h
  have hmem : ∀ a, Hm a ∈ Lat T := fun a => by
    obtain ⟨e, he⟩ := hb.iso
    rw [← he a]
    exact (e a).2
  have hcov : IsCoverIn T (Hm m) (Hm c) := by
    refine ⟨hmem m, hmem c, lt_of_le_of_ne ((GenPos.le_iff hb _ _).2 hc.le) fun he => ?_, fun L hL h1 h2 => ?_⟩
    · exact not_le_of_gt hc.lt ((GenPos.le_iff hb _ _).1 he.ge)
    · obtain ⟨x, rfl⟩ := GenPos.exists_eq hb hL
      rcases hc.eq_or_eq ((GenPos.le_iff hb _ _).1 h1) ((GenPos.le_iff hb _ _).1 h2) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine hb.gaps _ _ hcov ?_
  exact Submodule.finiteDimensional_of_le (inf_le_inf_right _ ((GenPos.le_iff hb _ _).2 hcm))

namespace Model

variable {F : ModFunctor.{v} M} {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H} {Q : ℂ[X]} (D : Model F T Hm Q)

/-- `𝒳_m`: the closure of `G H_m`. -/
noncomputable def XX (m : M) : Submodule ℂ D.R := ((Hm m).map (D.G : H →ₗ[ℂ] D.R)).topologicalClosure

theorem isClosed_XX (m : M) : IsClosed (D.XX m : Set D.R) := Submodule.isClosed_topologicalClosure _

theorem mem_Lat_base (hb : GPBase T Hm) (m : M) : Hm m ∈ Lat T := by
  obtain ⟨e, he⟩ := hb.iso
  rw [← he m]
  exact (e m).2

theorem G_mem (m : M) {h : H} (hh : h ∈ Hm m) : D.G h ∈ D.XX m := Submodule.le_topologicalClosure _ ⟨h, hh, rfl⟩

theorem isClosed_Y (hb : GPBase T Hm) (m : M) : IsClosed (funY D.X (Hm m) : Set D.R) :=
  (mem_Lat_base hb m).1.preimage D.X.continuous

theorem S_Y (hb : GPBase T Hm) {m : M} {y : D.R} (hy : y ∈ funY D.X (Hm m)) : D.S y ∈ funY D.X (Hm m) := by
  change D.X (D.S y) ∈ Hm m
  rw [D.comm]
  exact (mem_Lat_base hb m).2 _ hy

theorem XX_le (hb : GPBase T Hm) (m : M) : D.XX m ≤ funY D.X (Hm m) := by
  refine Submodule.topologicalClosure_minimal _ ?_ (D.isClosed_Y hb m)
  rintro _ ⟨h, hh, rfl⟩
  change D.X (D.G h) ∈ Hm m
  rw [D.X_G]
  exact Op.aeval_mem (mem_Lat_base hb m).2 Q h hh

theorem X_aeval (p : ℂ[X]) (y : D.R) : D.X (aeval D.S p y) = aeval T p (D.X y) :=
  Base0.aeval_intertwine D.X D.comm p y

theorem G_X (y : D.R) : D.G (D.X y) = aeval D.S Q y := D.inj (by rw [D.X_G, D.X_aeval])

/-- `H_m` for the closure of `X 𝓛`. -/
theorem exists_fst (hb : GPBase T Hm) (L : ↥(Lat D.S)) :
    ∃ m, (L.val.map (D.X : D.R →ₗ[ℂ] H)).topologicalClosure = Hm m := by
  obtain ⟨m, hm⟩ := GenPos.exists_eq hb (ThmB.closure_map_mem_Lat (B := D.S) (T := T) D.X D.comm L.2.2)
  exact ⟨m, hm.symm⟩

/-- The first coordinate of `𝓛`. -/
noncomputable def fst (hb : GPBase T Hm) (L : ↥(Lat D.S)) : M := Classical.choose (D.exists_fst hb L)

theorem fst_spec (hb : GPBase T Hm) (L : ↥(Lat D.S)) :
    (L.val.map (D.X : D.R →ₗ[ℂ] H)).topologicalClosure = Hm (D.fst hb L) := Classical.choose_spec (D.exists_fst hb L)

theorem le_Y (hb : GPBase T Hm) (L : ↥(Lat D.S)) : L.val ≤ funY D.X (Hm (D.fst hb L)) := fun y hy => by
  change D.X y ∈ Hm _
  rw [← D.fst_spec hb L]
  exact Submodule.le_topologicalClosure _ ⟨y, hy, rfl⟩

theorem XX_le_L (hb : GPBase T Hm) (L : ↥(Lat D.S)) : D.XX (D.fst hb L) ≤ L.val := by
  refine Submodule.topologicalClosure_minimal _ ?_ L.2.1
  rintro _ ⟨h, hh, rfl⟩
  have h1 : (L.val.map (D.X : D.R →ₗ[ℂ] H)).topologicalClosure ≤ L.val.comap (D.G : H →ₗ[ℂ] D.R) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (L.2.1.preimage D.G.continuous)
    rintro _ ⟨y, hy, rfl⟩
    change D.G (D.X y) ∈ L.val
    rw [D.G_X]
    exact Op.aeval_mem L.2.2 Q y hy
  rw [D.fst_spec hb L] at h1
  exact h1 hh

/-- `θ_m 𝓛`. -/
noncomputable def img (m : M) (L : Submodule ℂ D.R) : Submodule ℂ (F.obj m) :=
  (L.comap (funY D.X (Hm m)).subtype).map (D.θ m)

theorem mem_img {m : M} {L : Submodule ℂ D.R} (hL : D.XX m ≤ L) (y : ↥(funY D.X (Hm m))) :
    D.θ m y ∈ D.img m L ↔ (y : D.R) ∈ L := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have h1 : D.θ m (y - x) = 0 := by rw [map_sub, hxy, sub_self]
    have h2 := hL ((D.ker m _).1 h1)
    have h3 := L.add_mem h2 hx
    change (y : D.R) - x + x ∈ L at h3
    rwa [sub_add_cancel] at h3
  · exact fun h => ⟨y, h, rfl⟩

/-- `θ_m⁻¹ U`. -/
def pre (m : M) (U : Submodule ℂ (F.obj m)) : Submodule ℂ D.R := (U.comap (D.θ m)).map (funY D.X (Hm m)).subtype

theorem mem_pre {m : M} {U : Submodule ℂ (F.obj m)} (y : ↥(funY D.X (Hm m))) : (y : D.R) ∈ D.pre m U ↔ D.θ m y ∈ U := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have h1 : x = y := Subtype.ext hxy
    rwa [← h1]
  · exact fun h => ⟨y, h, rfl⟩

theorem pre_le (m : M) (U : Submodule ℂ (F.obj m)) : D.pre m U ≤ funY D.X (Hm m) := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem XX_le_pre (hb : GPBase T Hm) (m : M) (U : Submodule ℂ (F.obj m)) : D.XX m ≤ D.pre m U := fun y hy => by
  refine (D.mem_pre ⟨y, D.XX_le hb m hy⟩).2 ?_
  rw [(D.ker m ⟨y, D.XX_le hb m hy⟩).2 hy]
  exact U.zero_mem

theorem pre_mem (hb : GPBase T Hm) (m : M) (U : {U : Submodule ℂ (F.obj m) // ∀ v ∈ U, F.z m v ∈ U}) :
    D.pre m U.val ∈ Lat D.S := by
  refine ⟨?_, fun y hy => ?_⟩
  · obtain ⟨s, hs⟩ := (D.θ m).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (D.surj m))
    have hs' : ∀ f, D.θ m (s f) = f := fun f => LinearMap.congr_fun hs f
    let V : Submodule ℂ D.R := U.val.map ((funY D.X (Hm m)).subtype ∘ₗ s)
    have hV : D.pre m U.val = D.XX m ⊔ V := by
      refine le_antisymm (fun y hy => ?_) (sup_le (D.XX_le_pre hb m _) ?_)
      · have hyY := D.pre_le m _ hy
        have h1 := (D.mem_pre ⟨y, hyY⟩).1 hy
        have h2 : D.θ m (⟨y, hyY⟩ - s (D.θ m ⟨y, hyY⟩)) = 0 := by rw [map_sub, hs', sub_self]
        have h3 := (D.ker m _).1 h2
        exact Submodule.mem_sup.2 ⟨_, h3, _, ⟨_, h1, rfl⟩, sub_add_cancel _ _⟩
      · rintro _ ⟨f, hf, rfl⟩
        refine (D.mem_pre (s f)).2 ?_
        rw [hs']
        exact hf
    rw [hV]
    exact Submodule.isClosed_sup_finiteDimensional _ _ (D.isClosed_XX m)
  · have hyY := D.pre_le m _ hy
    refine (D.mem_pre ⟨D.S y, D.S_Y hb hyY⟩).2 ?_
    rw [D.z m ⟨y, hyY⟩]
    exact U.2 _ ((D.mem_pre ⟨y, hyY⟩).1 hy)

theorem img_z (hb : GPBase T Hm) (m : M) (L : ↥(Lat D.S)) : ∀ v ∈ D.img m L.val, F.z m v ∈ D.img m L.val := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨D.S y, D.S_Y hb y.2⟩, L.2.2 _ hy, D.z m y _⟩

variable (hQ : ∀ m, ((Hm m).map ((aeval T Q : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m)
include hQ

/-- A subspace between `𝒳_m` and `𝒴_m` has the first coordinate `m`. -/
theorem fst_eq (hb : GPBase T Hm) {m : M} (L : ↥(Lat D.S)) (h1 : D.XX m ≤ L.val) (h2 : L.val ≤ funY D.X (Hm m)) :
    D.fst hb L = m := by
  have h3 : (L.val.map (D.X : D.R →ₗ[ℂ] H)).topologicalClosure = Hm m := by
    refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ (mem_Lat_base hb m).1) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact h2 hy
    · conv_lhs => rw [← hQ m]
      refine Submodule.topologicalClosure_mono ?_
      rintro _ ⟨h, hh, rfl⟩
      exact ⟨D.G h, h1 (D.G_mem m hh), D.X_G h⟩
  rw [D.fst_spec hb L] at h3
  exact le_antisymm ((GenPos.le_iff hb _ _).1 h3.le) ((GenPos.le_iff hb _ _).1 h3.ge)

/-- The isomorphism `𝓛 ↦ (m, θ_m 𝓛)` of `Lat S` onto `L(F)`. -/
noncomputable def phi (hb : GPBase T Hm) : ↥(Lat D.S) ≃ FunLat F where
  toFun L := ⟨D.fst hb L, ⟨D.img _ L.val, D.img_z hb _ L⟩⟩
  invFun p := ⟨D.pre p.1 p.2.val, D.pre_mem hb p.1 p.2⟩
  left_inv L := Subtype.ext (Submodule.ext fun y => by
    constructor
    · intro hy
      exact (D.mem_img (D.XX_le_L hb L) ⟨y, D.pre_le _ _ hy⟩).1 ((D.mem_pre ⟨y, D.pre_le _ _ hy⟩).1 hy)
    · intro hy
      exact (D.mem_pre ⟨y, D.le_Y hb L hy⟩).2 ((D.mem_img (D.XX_le_L hb L) ⟨y, D.le_Y hb L hy⟩).2 hy))
  right_inv p := by
    obtain ⟨m, U⟩ := p
    have h1 := D.fst_eq hQ hb (m := m) ⟨D.pre m U.val, D.pre_mem hb m U⟩ (D.XX_le_pre hb m _) (D.pre_le m _)
    have h2 : D.img m (D.pre m U.val) = U.val := Submodule.ext fun f => by
      obtain ⟨y, rfl⟩ := D.surj m f
      rw [D.mem_img (D.XX_le_pre hb m _), D.mem_pre]
    have key : ∀ m', m' = m → ∀ h : ∀ v ∈ D.img m' (D.pre m U.val), F.z m' v ∈ D.img m' (D.pre m U.val),
        (⟨m', ⟨D.img m' (D.pre m U.val), h⟩⟩ : FunLat F) = ⟨m, U⟩ := by
      rintro _ rfl h
      exact congrArg (Sigma.mk _) (Subtype.ext h2)
    exact key _ h1 _

/-- `𝓛` in terms of `φ 𝓛 = (m, U)`. -/
theorem mem_iff (hb : GPBase T Hm) {L : ↥(Lat D.S)} {m : M} {U : {U : Submodule ℂ (F.obj m) // ∀ v ∈ U, F.z m v ∈ U}}
    (hL : D.phi hQ hb L = ⟨m, U⟩) : L.val ≤ funY D.X (Hm m) ∧
      ∀ y : ↥(funY D.X (Hm m)), (y : D.R) ∈ L.val ↔ D.θ m y ∈ U.val := by
  have h1 : L = (D.phi hQ hb).symm ⟨m, U⟩ := by rw [← hL, Equiv.symm_apply_apply]
  subst h1
  exact ⟨D.pre_le m _, fun y => D.mem_pre y⟩

theorem phi_le_iff (hb : GPBase T Hm) (L L' : ↥(Lat D.S)) :
    L ≤ L' ↔ funLatLE F (D.phi hQ hb L) (D.phi hQ hb L') := by
  constructor
  · intro h
    have h1 : D.fst hb L ≤ D.fst hb L' := by
      rw [← GenPos.le_iff hb, ← D.fst_spec hb L, ← D.fst_spec hb L']
      exact Submodule.topologicalClosure_mono (Submodule.map_mono h)
    refine ⟨h1, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : (y : D.R) ∈ L'.val := h hy
    refine ⟨⟨y, D.le_Y hb L' hy'⟩, hy', ?_⟩
    exact D.nat h1 y _
  · rintro ⟨h1, h2⟩ y hy
    have hy1 := D.le_Y hb L hy
    have hy2 : y ∈ funY D.X (Hm (D.fst hb L')) := (GenPos.le_iff hb _ _).2 h1 hy1
    refine (D.mem_img (D.XX_le_L hb L') ⟨y, hy2⟩).1 ?_
    have h1' : D.fst hb L ≤ D.fst hb L' := h1
    rw [D.nat h1' ⟨y, hy1⟩ hy2]
    exact h2 ⟨_, (D.mem_img (D.XX_le_L hb L) ⟨y, hy1⟩).2 hy, rfl⟩

/-- (b), first sentence: `𝓛'/𝓛 ≅ U'/U`. -/
theorem quot_iso (hb : GPBase T Hm) {m : M} {U U' : {U : Submodule ℂ (F.obj m) // ∀ v ∈ U, F.z m v ∈ U}}
    {L L' : ↥(Lat D.S)} (hL : D.phi hQ hb L = ⟨m, U⟩) (hL' : D.phi hQ hb L' = ⟨m, U'⟩) :
    ∃ Ψ : (↥L'.val ⧸ L.val.submoduleOf L'.val) ≃ₗ[ℂ] (↥U'.val ⧸ U.val.submoduleOf U'.val),
      ∀ (y : ↥L'.val) (u : ↥U'.val), Ψ (Submodule.Quotient.mk y) = Submodule.Quotient.mk u →
        Ψ (Submodule.Quotient.mk ⟨D.S y, L'.2.2 y y.2⟩) = Submodule.Quotient.mk ⟨F.z m u, U'.2 u u.2⟩ := by
  obtain ⟨-, a2⟩ := D.mem_iff hQ hb hL
  obtain ⟨b1, b2⟩ := D.mem_iff hQ hb hL'
  -- `θ_m` on `𝓛'`
  let t : ↥L'.val →ₗ[ℂ] ↥U'.val :=
    { toFun := fun y => ⟨D.θ m ⟨y, b1 y.2⟩, (b2 ⟨y, b1 y.2⟩).1 y.2⟩
      map_add' := fun x y => Subtype.ext ((D.θ m).map_add ⟨x, b1 x.2⟩ ⟨y, b1 y.2⟩)
      map_smul' := fun a y => Subtype.ext ((D.θ m).map_smul a ⟨y, b1 y.2⟩) }
  let q : ↥L'.val →ₗ[ℂ] (↥U'.val ⧸ U.val.submoduleOf U'.val) := (U.val.submoduleOf U'.val).mkQ ∘ₗ t
  have hq : Function.Surjective q := fun c => by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨y, hy⟩ := D.surj m u.1
    have hy' : (y : D.R) ∈ L'.val := (b2 y).2 (by rw [hy]; exact u.2)
    exact ⟨⟨y, hy'⟩, congrArg (U.val.submoduleOf U'.val).mkQ (show t ⟨y, hy'⟩ = u from Subtype.ext hy)⟩
  have hker : LinearMap.ker q = L.val.submoduleOf L'.val := by
    ext y
    rw [LinearMap.mem_ker]
    change (U.val.submoduleOf U'.val).mkQ (t y) = 0 ↔ (y : D.R) ∈ L.val
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, a2 ⟨y, b1 y.2⟩]
    exact Iff.rfl
  let Ψ := (Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hq)
  have hΨ : ∀ y : ↥L'.val, Ψ (Submodule.Quotient.mk y) = q y := fun y => rfl
  refine ⟨Ψ, fun y u h => ?_⟩
  rw [hΨ] at h ⊢
  have h1 : (Submodule.Quotient.mk (t y) : ↥U'.val ⧸ U.val.submoduleOf U'.val) = Submodule.Quotient.mk u := h
  rw [Submodule.Quotient.eq] at h1
  change (Submodule.Quotient.mk (t _) : ↥U'.val ⧸ U.val.submoduleOf U'.val) = _
  rw [Submodule.Quotient.eq]
  have h2 : D.θ m ⟨y, b1 y.2⟩ - u ∈ U.val := h1
  change D.θ m ⟨D.S y, _⟩ - F.z m u ∈ U.val
  rw [D.z m ⟨y, b1 y.2⟩, ← map_sub]
  exact U.2 _ h2

/-- (b), second sentence: the gap is infinite-dimensional. -/
theorem not_fd [CompleteSpace H] (hb : GPBase T Hm) {L L' : ↥(Lat D.S)} (hle : L ≤ L')
    (hne : D.fst hb L ≠ D.fst hb L') : ¬ FiniteDimensional ℂ ↥(L'.val ⊓ L.valᗮ) := by
  intro hfd
  have h1 : D.fst hb L < D.fst hb L' := lt_of_le_of_ne ((D.phi_le_iff hQ hb L L').1 hle).1 hne
  refine not_fd_base hb h1 ?_
  have : CompleteSpace ↥L.val := L.2.1.completeSpace_coe
  have hcl : CompleteSpace ↥(Hm (D.fst hb L)) := (mem_Lat_base hb _).1.completeSpace_coe
  set K := Hm (D.fst hb L) with hK
  let V : Submodule ℂ H := (L'.val ⊓ L.valᗮ).map (D.X : D.R →ₗ[ℂ] H)
  have h2 : Hm (D.fst hb L') ≤ K ⊔ V := by
    rw [← D.fst_spec hb L']
    refine Submodule.topologicalClosure_minimal _ ?_
      (Submodule.isClosed_sup_finiteDimensional _ _ (mem_Lat_base hb _).1)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := L.val) y
    have hb2 : b ∈ L'.val := by
      have h3 := L'.val.sub_mem hy (hle ha)
      rwa [add_sub_cancel_left] at h3
    exact Submodule.mem_sup.2 ⟨D.X a, D.le_Y hb L ha, D.X b, ⟨b, ⟨hb2, hb'⟩, rfl⟩, (D.X.map_add a b).symm⟩
  have h3 : Hm (D.fst hb L') ⊓ Kᗮ ≤ V.map (Kᗮ.starProjection : H →ₗ[ℂ] H) := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨k, hk, v, hv, rfl⟩ := Submodule.mem_sup.1 (h2 hx)
    refine ⟨v, hv, ?_⟩
    have h4 : Kᗮ.starProjection (k + v) = k + v := Submodule.starProjection_eq_self_iff.2 hx'
    have h5 : Kᗮ.starProjection k = 0 := by
      rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.le_orthogonal_orthogonal _ hk), Submodule.coe_zero]
    rw [map_add, h5, zero_add] at h4
    exact h4
  exact Submodule.finiteDimensional_of_le h3

variable [CompleteSpace H] {Sig : Set ℂ} (hσ : spectrum ℂ T = Sig) (hQ0 : ∀ z, Q.eval z = 0 → z ∈ Sig)
include hσ hQ0

/-- For `ζ ∉ Σ`, `S - ζ` maps every `𝓛 ∈ Lat S` bijectively onto itself. -/
theorem bij_of_notMem (hb : GPBase T Hm) {ζ : ℂ} (hζ : ζ ∉ Sig) (L : ↥(Lat D.S)) : GapSpec.Bij D.S ζ L.val := by
  have hζT : ζ ∉ spectrum ℂ T := by rwa [hσ]
  have hfin : (Lat T).Finite := by
    obtain ⟨e, -⟩ := hb.iso
    exact Set.finite_coe_iff.1 (Finite.of_equiv M e.toEquiv)
  have hζS : ζ ∉ spectrum ℂ D.S := Op.notMem_spectrum_of_poly D.inj D.comm Q (fun x => ⟨D.G x, D.X_G x⟩) hζT
    fun h => hζ (hQ0 ζ h)
  obtain ⟨hi, hs⟩ := ContinuousLinearMap.isUnit_iff_bijective.1 (Op.notMem_spectrum_iff.1 hζS)
  refine ⟨fun x hx => L.val.sub_mem (L.2.2 x hx) (L.val.smul_mem ζ hx), fun x _ hx => hi ?_, fun y hy => ?_⟩
  · rw [map_zero]
    exact hx
  · obtain ⟨x, hx⟩ := hs y
    have hx' : D.S x - ζ • x = y := hx
    refine ⟨x, ?_, hx'⟩
    -- `X x ∈ H_m`
    have h1 : D.X x ∈ Hm (D.fst hb L) := by
      obtain ⟨-, h2, h3⟩ := GapSpec.bij_of_notMem hfin hζT (mem_Lat_base hb (D.fst hb L))
      obtain ⟨a, ha, ha'⟩ := h3 (D.X y) (D.le_Y hb L hy)
      have h4 := (ContinuousLinearMap.isUnit_iff_bijective.1 (Op.notMem_spectrum_iff.1 hζT)).1
      have h5 : D.X x = a := h4 (by
        change T (D.X x) - ζ • D.X x = T a - ζ • a
        rw [ha', ← hx', map_sub, map_smul, D.comm])
      rwa [h5]
    obtain ⟨g, hg⟩ := Op.aeval_eq_eval_add D.S Q ζ
    have h6 := (hg x).2
    rw [← D.G_X] at h6
    have h7 : (D.S - ζ • (1 : D.R →L[ℂ] D.R)) x = y := hx
    rw [h7] at h6
    have h8 : Q.eval ζ • x ∈ L.val := by
      have h9 := L.val.sub_mem (D.XX_le_L hb L (D.G_mem _ h1)) (Op.aeval_mem L.2.2 g y hy)
      rwa [h6, add_sub_cancel_right] at h9
    exact (L.val.smul_mem_iff fun h => hζ (hQ0 ζ h)).1 h8

/-- (b), second sentence: the spectrum of the compression to `𝓛' ⊖ 𝓛` is `Σ`. -/
theorem gapSpec_eq_Sig (hb : GPBase T Hm) (hgp : ∀ z ∈ Sig, InGenPos (T - z • (1 : H →L[ℂ] H)) Hm) (hQne : Q ≠ 0)
    {L L' : ↥(Lat D.S)} (hle : L ≤ L') (hne : D.fst hb L ≠ D.fst hb L') : gapSpec D.S L.val L'.val = Sig := by
  ext ζ
  refine ⟨fun hζ => ?_, fun hζ => ?_⟩
  · by_contra h
    exact GapSpec.notMem_gapSpec L.2.1 L'.2.1 hle (D.bij_of_notMem hQ hσ hQ0 hb h L)
      (D.bij_of_notMem hQ hσ hQ0 hb h L') hζ
  · refine GapSpec.mem_gapSpec L.2.1 L'.2 hle ?_
    have hm : ¬ D.fst hb L' ≤ D.fst hb L := fun h =>
      hne (le_antisymm ((D.phi_le_iff hQ hb L L').1 hle).1 h)
    have hTinv := GenPos.comap_pow_eq (Sev.gpbase_sub_smul hb ζ) (D.fst hb L) 1
    rw [pow_one] at hTinv
    exact Op.not_le_map_sup D.comm hQne hTinv (hgp ζ hζ _ _ hm) L.2.2 (fun r hr => D.le_Y hb L hr)
      fun x hx => ⟨D.G x, D.XX_le_L hb L' (D.G_mem _ hx), D.X_G x⟩

end Model

end FunSev
end FinInv
