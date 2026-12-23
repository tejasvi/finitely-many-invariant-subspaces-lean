import ISP.FunctorAllA

/-!
# Theorem 5.3 (`thm:functor`) for every functor: the quotients `𝒴_m / 𝒳_m` and the lattice `L(F)`

`R` is a Hilbert space with bounded maps `X : R → H` and `S : R → R`, `𝒳_m = funX X T r (H_m)` and `𝒴_m = funY X (H_m)`,
and `ι : V → R` is a linear map on the free module `V` of a presentation of the functor `F` (`Pres`,
`ISP/FunctorAllA.lean`), with `N_m = V_m ∩ ker π_m`. The space `R` is arbitrary here; the properties of `ι` and of the
lattice `Lat S` that are used are bundled in two structures, and `ISP/FunctorAllC.lean` proves them for the space of
the construction.

* `QuotModel`: `ι(V_m) ⊆ 𝒴_m ⊆ 𝒳_m + ι(V_m)`, `ι(s) ∈ 𝒳_m` if and only if `s ∈ N_m` (for `s ∈ V_m`), `S ι(s) - ι(z s) ∈
  𝒳_m`, `S 𝒳_m ⊆ 𝒳_m`, and `𝒳_m` increases with `m`.
* `exists_iso`: an isomorphism `Φ_m : 𝒴_m / 𝒳_m → F(m)` with `Φ_m [y] = π_m(s)` if `s ∈ V_m` and `y - ι(s) ∈ 𝒳_m`.
  Both `s ↦ [ι(s)]` and `π_m` are surjective on `V_m`, and both have the kernel `N_m`.
* `isFunctorIso`: such `Φ_m` carry `S` to `z`, and they are natural in `m`.
* `LatModel`: a bijection `e` of `Lat S` onto the pairs `(m, W)` with `N_m ⊆ W ⊆ V_m`, with its description and the gap
  dimensions in terms of `W`.
* `exists_phi`: the isomorphism `Lat S ≅ L(F)` as in `stmt_thm_functor_all_lat`. For a covering pair over the same `m`
  the dimension is `1` (`LatModel.cover`): by `exists_step` there is an element of `Lat S` strictly above the lower one
  and at most one dimension larger.
-/

namespace ISP
namespace FunctorAll

open ISP.Functor

universe v

/-- Two linear maps onto `B` and `C` with the same kernel give an isomorphism `B ≅ C`. -/
theorem exists_equiv_of_ker_eq {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] (f : A →ₗ[ℂ] B) (g : A →ₗ[ℂ] C) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : LinearMap.ker f = LinearMap.ker g) : ∃ e : B ≃ₗ[ℂ] C, ∀ a, e (f a) = g a := by
  refine ⟨(f.quotKerEquivOfSurjective hf).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h ≪≫ₗ
    g.quotKerEquivOfSurjective hg, fun a => ?_⟩
  have h1 : (f.quotKerEquivOfSurjective hf).symm (f a) = Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1]
  rfl

variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
variable {M : Type*} [PartialOrder M] {p n r : ℕ}
variable {X : R →L[ℂ] H} {S : R →L[ℂ] R} {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}
variable {c : Fin p → M} {N : M → Submodule ℂ (Vsp p n)} {ι : Vsp p n →ₗ[ℂ] R}

/-- The properties of the map `ι : V → R` that determine the quotients `𝒴_m / 𝒳_m`. -/
structure QuotModel (X : R →L[ℂ] H) (S : R →L[ℂ] R) (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (r : ℕ)
    (c : Fin p → M) (N : M → Submodule ℂ (Vsp p n)) (ι : Vsp p n →ₗ[ℂ] R) : Prop where
  mem_Y : ∀ (m : M) (s : Vsp p n), s ∈ Vm c m → ι s ∈ funY X (Hm m)
  split : ∀ (m : M) (y : R), y ∈ funY X (Hm m) →
    ∃ s ∈ (Vm c m : Submodule ℂ (Vsp p n)), y - ι s ∈ funX X T r (Hm m)
  mem_X : ∀ (m : M) (s : Vsp p n), s ∈ Vm c m → (ι s ∈ funX X T r (Hm m) ↔ s ∈ N m)
  S_mem : ∀ (m : M) (y : R), y ∈ funX X T r (Hm m) → S y ∈ funX X T r (Hm m)
  S_iota : ∀ (m : M) (s : Vsp p n), s ∈ Vm c m → S (ι s) - ι (zop p n s) ∈ funX X T r (Hm m)
  mono : ∀ m m' : M, m ≤ m' → funX X T r (Hm m) ≤ funX X T r (Hm m')

/-- `Φ_m [y] = π_m(s)` if `y ≡ ι(s)` modulo `𝒳_m`. -/
def IsPhi {F : ModFunctor.{v} M} (X : R →L[ℂ] H) (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (r : ℕ) (c : Fin p → M)
    (ι : Vsp p n →ₗ[ℂ] R) (π : ∀ m, Vsp p n →ₗ[ℂ] F.obj m) (m : M) (Φ : FunQuot X T r (Hm m) ≃ₗ[ℂ] F.obj m) : Prop :=
  ∀ (y : R) (hy : y ∈ funY X (Hm m)) (s : Vsp p n), s ∈ Vm c m → y - ι s ∈ funX X T r (Hm m) →
    Φ (funCls X T r (Hm m) y hy) = π m s

variable [OrderBot M] {F : ModFunctor.{v} M} {π : ∀ m, Vsp p n →ₗ[ℂ] F.obj m}

theorem exists_iso (hπ : Pres F c π) (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m))
    (D : QuotModel X S T Hm r c N ι) (m : M) :
    ∃ Φ : FunQuot X T r (Hm m) ≃ₗ[ℂ] F.obj m, IsPhi X T Hm r c ι π m Φ := by
  let j : ↥(Vm c m : Submodule ℂ (Vsp p n)) →ₗ[ℂ] ↥(funY X (Hm m)) :=
    (ι.domRestrict (Vm c m)).codRestrict _ fun s => D.mem_Y m s s.2
  let f : ↥(Vm c m : Submodule ℂ (Vsp p n)) →ₗ[ℂ] FunQuot X T r (Hm m) := (Submodule.mkQ _).comp j
  have hfeq : ∀ (y : R) (hy : y ∈ funY X (Hm m)) (s : ↥(Vm c m : Submodule ℂ (Vsp p n))),
      y - ι s ∈ funX X T r (Hm m) → funCls X T r (Hm m) y hy = f s := fun y hy s h =>
    (Submodule.Quotient.eq _).2 h
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, hs, h⟩ := D.split m y hy
    exact ⟨⟨s, hs⟩, (hfeq y hy ⟨s, hs⟩ h).symm⟩
  have hg : Function.Surjective ((π m).domRestrict (Vm c m)) := fun x => by
    obtain ⟨s, hs, h⟩ := hπ.surj m x
    exact ⟨⟨s, hs⟩, h⟩
  have hker : LinearMap.ker f = LinearMap.ker ((π m).domRestrict (Vm c m)) := by
    ext s
    have h1 : f s = 0 ↔ ι (s : Vsp p n) ∈ funX X T r (Hm m) := Submodule.Quotient.mk_eq_zero _
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h1, D.mem_X m s s.2, hN]
    exact ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩
  obtain ⟨e, he⟩ := exists_equiv_of_ker_eq f _ hf hg hker
  refine ⟨e, fun y hy s hs h => ?_⟩
  rw [hfeq y hy ⟨s, hs⟩ h, he]
  rfl

theorem isFunctorIso (hπ : Pres F c π) (D : QuotModel X S T Hm r c N ι)
    {Φ : ∀ m, FunQuot X T r (Hm m) ≃ₗ[ℂ] F.obj m} (hΦ : ∀ m, IsPhi X T Hm r c ι π m (Φ m)) :
    IsFunctorIso F X S T Hm r Φ where
  map_z m y hy hSy := by
    obtain ⟨s, hs, h⟩ := D.split m y hy
    rw [hΦ m y hy s hs h, ← hπ.z]
    refine hΦ m (S y) hSy _ (zop_mem_Vm hs) ?_
    have h1 := (funX X T r (Hm m)).add_mem (D.S_mem m _ h) (D.S_iota m s hs)
    rwa [map_sub, sub_add_sub_cancel] at h1
  natural m m' hmm y hy hy' := by
    obtain ⟨s, hs, h⟩ := D.split m y hy
    rw [hΦ m y hy s hs h, ← hπ.nat hmm s hs]
    exact hΦ m' y hy' s (Vm_mono c hmm hs) (D.mono m m' hmm h)

/-- A bijection `e` of `Lat S` onto the pairs `(m, W)`, with its description and the gap dimensions. -/
structure LatModel (X : R →L[ℂ] H) (S : R →L[ℂ] R) (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (r : ℕ)
    (c : Fin p → M) (N : M → Submodule ℂ (Vsp p n)) (ι : Vsp p n →ₗ[ℂ] R) (e : ↥(Lat S) ≃ PresLat c N) : Prop where
  le_iff : ∀ L L' : ↥(Lat S), L ≤ L' ↔ presLE c N (e L) (e L')
  between : ∀ L : ↥(Lat S), funX X T r (Hm (e L).1.1) ≤ L.val ∧ L.val ≤ funY X (Hm (e L).1.1)
  mem_W : ∀ (L : ↥(Lat S)) (s : Vsp p n), s ∈ Vm c (e L).1.1 → (s ∈ (e L).1.2 ↔ ι s ∈ L.val)
  gap : ∀ L L' : ↥(Lat S), L ≤ L' → (e L).1.1 = (e L').1.1 →
    HasDim (L'.val ⊓ L.valᗮ) ((Module.finrank ℂ ↥(e L').1.2 - Module.finrank ℂ ↥(e L).1.2 : ℕ) : ℕ∞)
  gap_top : ∀ L L' : ↥(Lat S), L ≤ L' → (e L).1.1 ≠ (e L').1.1 → HasDim (L'.val ⊓ L.valᗮ) ⊤

omit [OrderBot M] in
/-- A covering pair over the same `m` has a one-dimensional gap. -/
theorem LatModel.cover {e : ↥(Lat S) ≃ PresLat c N} (G : LatModel X S T Hm r c N ι e) {k : ℕ}
    (hk : ∀ m, ∀ s ∈ (Vm c m : Submodule ℂ (Vsp p n)), (zop p n ^ k) s ∈ N m) (L L' : ↥(Lat S))
    (hcov : IsCoverIn S L.val L'.val) (hm : (e L).1.1 = (e L').1.1) : HasDim (L'.val ⊓ L.valᗮ) 1 := by
  have hle : L ≤ L' := hcov.2.2.1.le
  have hW := ((G.le_iff L L').1 hle).2
  have hWlt : (e L).1.2 < (e L').1.2 := by
    refine lt_of_le_of_ne hW fun h => hcov.2.2.1.ne ?_
    exact congrArg Subtype.val (e.injective (Subtype.ext (Prod.ext hm h)))
  obtain ⟨W, k1, k2, k3, k4⟩ := exists_step hWlt (e L).2.2.2 (e L').2.2.2 (k := k) fun s hs =>
    (e L).2.1 (hk _ s (hm ▸ (e L').2.2.1 hs))
  obtain ⟨L'', hL''⟩ : ∃ L'' : ↥(Lat S), e L'' = ⟨((e L).1.1, W), (e L).2.1.trans k1.le,
      hm ▸ k2.trans (e L').2.2.1, k3⟩ := ⟨e.symm _, e.apply_symm_apply _⟩
  have h1 : L ≤ L'' := (G.le_iff L L'').2 (by rw [hL'']; exact ⟨le_rfl, k1.le⟩)
  have h2 : L'' ≤ L' := (G.le_iff L'' L').2 (by rw [hL'']; exact ⟨hm.le, k2⟩)
  have h3 : W = (e L').1.2 := by
    rcases hcov.2.2.2 L''.val L''.2 h1 h2 with h | h
    · have h4 : L'' = L := Subtype.ext h
      rw [h4] at hL''
      exact absurd (congrArg (fun u : PresLat c N => u.1.2) hL'') k1.ne
    · have h4 : L'' = L' := Subtype.ext h
      rw [h4] at hL''
      exact (congrArg (fun u : PresLat c N => u.1.2) hL'').symm
  have h5 := Submodule.finrank_lt_finrank_of_lt hWlt
  rw [h3] at k4
  have h6 : Module.finrank ℂ ↥(e L').1.2 - Module.finrank ℂ ↥(e L).1.2 = 1 := by omega
  have h7 := G.gap L L' hle hm
  rw [h6] at h7
  exact h7

/-- `Lat S ≅ L(F)`, with the description by `Φ` and the gap dimensions. -/
theorem exists_phi (hπ : Pres F c π) (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m))
    (D : QuotModel X S T Hm r c N ι) {e : ↥(Lat S) ≃ PresLat c N} (G : LatModel X S T Hm r c N ι e)
    {Φ : ∀ m, FunQuot X T r (Hm m) ≃ₗ[ℂ] F.obj m} (hΦ : ∀ m, IsPhi X T Hm r c ι π m (Φ m))
    {k : ℕ} (hk : ∀ m, F.z m ^ k = 0) :
    ∃ φ : ↥(Lat S) ≃ FunLat F,
      (∀ L L' : ↥(Lat S), L ≤ L' ↔ funLatLE F (φ L) (φ L')) ∧
      (∀ L : ↥(Lat S), funX X T r (Hm (φ L).1) ≤ L.val ∧ L.val ≤ funY X (Hm (φ L).1) ∧
        ∀ (y : R) (hy : y ∈ funY X (Hm (φ L).1)),
          y ∈ L.val ↔ Φ (φ L).1 (funCls X T r (Hm (φ L).1) y hy) ∈ (φ L).2.val) ∧
      (∀ L L' : ↥(Lat S), L ≤ L' →
        ((φ L).1 = (φ L').1 → HasDim (L'.val ⊓ L.valᗮ)
          ((Module.finrank ℂ ↥(φ L').2.val - Module.finrank ℂ ↥(φ L).2.val : ℕ) : ℕ∞)) ∧
        ((φ L).1 ≠ (φ L').1 → HasDim (L'.val ⊓ L.valᗮ) ⊤)) ∧
      ∀ L L' : ↥(Lat S), IsCoverIn S L.val L'.val → (φ L).1 = (φ L').1 → HasDim (L'.val ⊓ L.valᗮ) 1 := by
  have hmem : ∀ (L : ↥(Lat S)) (y : R) (hy : y ∈ funY X (Hm (e L).1.1)),
      y ∈ L.val ↔ Φ (e L).1.1 (funCls X T r (Hm (e L).1.1) y hy) ∈ (e L).1.2.map (π (e L).1.1) := by
    intro L y hy
    obtain ⟨s, hs, h⟩ := D.split _ y hy
    have h1 : y ∈ L.val ↔ ι s ∈ L.val := by
      have h4 := (G.between L).1 h
      exact ⟨fun h5 => by simpa using L.val.sub_mem h5 h4, fun h5 => by simpa using L.val.add_mem h4 h5⟩
    rw [hΦ _ y hy s hs h]
    exact h1.trans ((G.mem_W L s hs).symm.trans (mem_iff hN (e L).2.1 (e L).2.2.1 hs))
  refine ⟨e.trans (latEquiv hπ hN), fun L L' => (G.le_iff L L').trans (latEquiv_le_iff hπ hN _ _),
    fun L => ⟨(G.between L).1, (G.between L).2, hmem L⟩,
    fun L L' hle => ⟨fun hm => ?_, fun hm => G.gap_top L L' hle hm⟩, fun L L' hcov hm => ?_⟩
  · have h1 := G.gap L L' hle hm
    have e1 := finrank_eq hπ hN (e L)
    have e2 := finrank_eq hπ hN (e L')
    have hm' : (e L).1.1 = (e L').1.1 := hm
    rw [← hm'] at e2
    have h2 : Module.finrank ℂ ↥(e L').1.2 - Module.finrank ℂ ↥(e L).1.2 =
        Module.finrank ℂ ↥(latEquiv hπ hN (e L')).2.1 - Module.finrank ℂ ↥(latEquiv hπ hN (e L)).2.1 := by omega
    rw [h2] at h1
    exact h1
  · refine G.cover (k := k) (fun m s hs => ?_) L L' hcov hm
    rw [hN]
    refine ⟨zop_pow_mem_Vm hs _, ?_⟩
    show π m ((zop p n ^ k) s) = 0
    rw [hπ.z_pow, hk, LinearMap.zero_apply]

end FunctorAll
end ISP
