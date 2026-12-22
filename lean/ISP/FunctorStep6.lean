import ISP.FunctorStep5b
import ISP.SpecFunctorPres

/-!
# Theorem 9.8 (`thm:functor`), Step 6: the lattice of `S = T|_𝓡`

For `P : Pre H M`, `Q : P.Seq`:
* (a): for `𝓛 ∈ Lat S`, the closure `closX 𝓛` of `X 𝓛` in `H` is in `Lat T`, hence some `H_m` (`exists_fiber`); then
  `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m` (`XM_le_of`, `le_YM_of`); conversely `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m` gives `closX 𝓛 = H_m`
  (`closX_eq_of`); and `m` is unique;
* the closed invariant `𝓛` between `𝒳_m` and `𝒴_m` are the `Lfrom m W = 𝒳_m + ι(W)` for `z`-invariant `W` with
  `N_m ⊆ W ⊆ V_m`, with `W = Wof 𝓛 m = ι⁻¹(𝓛) ∩ V_m` (`Lfrom_Wof`, `Wof_Lfrom`);
* `Lfrom m W ⊆ Lfrom m' W'` iff `m ≤ m'` and `W ⊆ W'` (`Lfrom_le_iff`);
* gaps: `dim (Lfrom m W ⊖ Lfrom m W₀) = dim W - dim W₀` for `W₀ ⊆ W` (`finrank_gap`), and for `m < m'` every
  `𝓛' ⊖ 𝓛` with `𝓛` in the fibre of `m` and `𝓛'` in that of `m'` is infinite-dimensional (`not_fd_gap`).
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace
open Filter Topology

namespace Pre
namespace Seq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]
variable {P : Pre H M} (Q : P.Seq)

/-- The closure in `H` of `X 𝓛`. -/
noncomputable def closX (L : Submodule ℂ ↥Q.R) : Submodule ℂ H :=
  (L.map (Q.X : ↥Q.R →ₗ[ℂ] H)).topologicalClosure

/-- `Lat S` (with the instances of `↥Q.R` made explicit). -/
def LatS : Set (Submodule ℂ ↥Q.R) := @Lat ↥Q.R _ _ Q.S

theorem mem_LatS {L : Submodule ℂ ↥Q.R} :
    L ∈ Q.LatS ↔ IsClosed (L : Set ↥Q.R) ∧ ∀ y ∈ L, Q.S y ∈ L := Iff.rfl

theorem closX_mem_lat {L : Submodule ℂ ↥Q.R} (hL : L ∈ Q.LatS) : Q.closX L ∈ Lat P.T := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun x hx => ?_⟩
  have hsub : L.map (Q.X : ↥Q.R →ₗ[ℂ] H) ≤ (Q.closX L).comap (P.T : H →ₗ[ℂ] H) := by
    rintro _ ⟨y, hy, rfl⟩
    show P.T (Q.X y) ∈ Q.closX L
    rw [← X_S]
    exact Submodule.le_topologicalClosure _ ⟨Q.S y, hL.2 y hy, rfl⟩
  have hcl : IsClosed (((Q.closX L).comap (P.T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage P.T.continuous
  exact Submodule.topologicalClosure_minimal _ hsub hcl hx

theorem exists_fiber {L : Submodule ℂ ↥Q.R} (hL : L ∈ Q.LatS) : ∃ m, Q.closX L = P.Hm m := by
  obtain ⟨m, hm⟩ := GenPos.exists_eq P.base (Q.closX_mem_lat hL)
  exact ⟨m, hm.symm⟩

theorem jR_eq_S_pow (y : ↥Q.R) : Q.jR (Q.X y) = (Q.S ^ (P.n + 1)) y := by
  have h := Q.S_pow_eq 0 y
  rw [zero_add] at h
  rw [h]
  rfl

theorem XM_le_of {L : Submodule ℂ ↥Q.R} (hL : L ∈ Q.LatS) {m : M} (hm : Q.closX L = P.Hm m) :
    Q.XM m ≤ L := by
  have hjR : ∀ h ∈ P.Hm m, Q.jR h ∈ L := by
    intro h hh
    rw [← hm] at hh
    have hcl : h ∈ closure ((L.map (Q.X : ↥Q.R →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
      rw [← Submodule.topologicalClosure_coe]; exact hh
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
    have hlim' : Tendsto (fun k => Q.jR (u k)) atTop (𝓝 (Q.jR h)) := (Q.jR.continuous.tendsto h).comp hlim
    refine hL.1.mem_of_tendsto hlim' (Eventually.of_forall fun k => ?_)
    obtain ⟨y, hy, hyu⟩ := hu k
    have hyu' : Q.X y = u k := hyu
    rw [← hyu', jR_eq_S_pow]
    have key : ∀ j : ℕ, (Q.S ^ j) y ∈ L := by
      intro j
      induction j with
      | zero => simpa using hy
      | succ j ihj => rw [pow_succ', mulApply]; exact hL.2 _ ihj
    exact key _
  refine Submodule.topologicalClosure_minimal _ ?_ hL.1
  rintro y ⟨h, hh, hy⟩
  have hy' : (P.T ^ (P.n + 1)) h = Q.X y := hy
  have hyj : y = Q.jR h := Q.X_injective (by rw [X_jR]; exact hy'.symm)
  rw [hyj]
  exact hjR h hh

theorem le_YM_of {L : Submodule ℂ ↥Q.R} {m : M} (hm : Q.closX L = P.Hm m) : L ≤ Q.YM m := by
  intro y hy
  show Q.X y ∈ P.Hm m
  rw [← hm]
  exact Submodule.le_topologicalClosure _ ⟨y, hy, rfl⟩

theorem closX_eq_of {L : Submodule ℂ ↥Q.R} {m : M} (hX : Q.XM m ≤ L) (hY : L ≤ Q.YM m) :
    Q.closX L = P.Hm m := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (GenPos.mem_lat P.base m).1
    rintro _ ⟨y, hy, rfl⟩
    exact hY hy
  · rw [← GenPos.closure_map_pow_eq P.base m (P.n + 1)]
    refine Submodule.topologicalClosure_mono ?_
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨Q.jR h, hX (Q.jR_mem_XM hh), ?_⟩
    show Q.X (Q.jR h) = _
    rw [X_jR]
    rfl

theorem fiber_unique {L : Submodule ℂ ↥Q.R} {m m' : M} (hm : Q.closX L = P.Hm m)
    (hm' : Q.closX L = P.Hm m') : m = m' := by
  have h : P.Hm m = P.Hm m' := hm.symm.trans hm'
  exact le_antisymm ((GenPos.le_iff P.base m m').mp h.le) ((GenPos.le_iff P.base m' m).mp h.ge)

/-- **(a)** of Theorem 9.8. -/
theorem part_a {L : Submodule ℂ ↥Q.R} (hL : L ∈ Q.LatS) : ∃! m : M, Q.XM m ≤ L ∧ L ≤ Q.YM m := by
  obtain ⟨m, hm⟩ := Q.exists_fiber hL
  refine ⟨m, ⟨Q.XM_le_of hL hm, Q.le_YM_of hm⟩, fun m' hm' => ?_⟩
  exact Q.fiber_unique (Q.closX_eq_of hm'.1 hm'.2) hm

/-- `𝓛 (m, W) = 𝒳_m + ι(W)`. -/
noncomputable def Lfrom (m : M) (W : Submodule ℂ (Vsp P.p P.n)) : Submodule ℂ ↥Q.R :=
  Q.XM m ⊔ W.map (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R)

/-- `W (𝓛) = ι⁻¹(𝓛) ∩ V_m`. -/
noncomputable def Wof (L : Submodule ℂ ↥Q.R) (m : M) : Submodule ℂ (Vsp P.p P.n) :=
  L.comap (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) ⊓ Vm P.c m

variable (P) in
/-- The admissible `W`: `z`-invariant with `N_m ⊆ W ⊆ V_m`. -/
def IsW (m : M) (W : Submodule ℂ (Vsp P.p P.n)) : Prop :=
  P.N m ≤ W ∧ W ≤ Vm P.c m ∧ ∀ s ∈ W, zop P.p P.n s ∈ W

theorem isClosed_Lfrom (m : M) (W : Submodule ℂ (Vsp P.p P.n)) :
    IsClosed ((Q.Lfrom m W : Submodule ℂ ↥Q.R) : Set ↥Q.R) :=
  Submodule.isClosed_sup_finiteDimensional _ _ (Q.isClosed_XM m)

theorem Lfrom_mem_lat {m : M} {W : Submodule ℂ (Vsp P.p P.n)} (hW : IsW P m W) : Q.Lfrom m W ∈ Q.LatS := by
  refine ⟨Q.isClosed_Lfrom m W, fun y hy => ?_⟩
  obtain ⟨x, hx, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s, hs, rfl⟩ := hv
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Q.S_mem_XM hx)) ?_
  change Q.S (Q.iotaR s) ∈ _
  rw [S_iotaR]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ⟨zop P.p P.n s, hW.2.2 s hs, rfl⟩) ?_
  exact Submodule.mem_sup_left (Q.jR_mem_XM (uop_mem P.base P.hx.mem (hW.2.1 hs)))

theorem XM_le_Lfrom (m : M) (W : Submodule ℂ (Vsp P.p P.n)) : Q.XM m ≤ Q.Lfrom m W := le_sup_left

theorem Lfrom_le_YM {m : M} {W : Submodule ℂ (Vsp P.p P.n)} (hW : IsW P m W) : Q.Lfrom m W ≤ Q.YM m := by
  refine sup_le (Q.XM_le_YM m) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact Q.iotaR_mem_YM (hW.2.1 hs)

theorem closX_Lfrom {m : M} {W : Submodule ℂ (Vsp P.p P.n)} (hW : IsW P m W) :
    Q.closX (Q.Lfrom m W) = P.Hm m :=
  Q.closX_eq_of (Q.XM_le_Lfrom m W) (Q.Lfrom_le_YM hW)

theorem isW_Wof {L : Submodule ℂ ↥Q.R} (hL : L ∈ Q.LatS) {m : M} (hm : Q.closX L = P.Hm m) :
    IsW P m (Q.Wof L m) := by
  have hXL := Q.XM_le_of hL hm
  refine ⟨fun s hs => ⟨hXL (Q.map_N_le_XM m ⟨s, hs, rfl⟩), P.N_le m hs⟩, inf_le_right, fun s hs => ?_⟩
  obtain ⟨hsL, hsV⟩ := hs
  refine ⟨?_, zop_mem_Vm hsV⟩
  show Q.iotaR (zop P.p P.n s) ∈ L
  have h1 : Q.S (Q.iotaR s) ∈ L := hL.2 _ hsL
  rw [S_iotaR] at h1
  have h2 : Q.jR (uop P.x s) ∈ L := hXL (Q.jR_mem_XM (uop_mem P.base P.hx.mem hsV))
  have e : Q.iotaR (zop P.p P.n s) = (Q.iotaR (zop P.p P.n s) + Q.jR (uop P.x s)) - Q.jR (uop P.x s) := by abel
  rw [e]
  exact L.sub_mem h1 h2

theorem Lfrom_Wof {L : Submodule ℂ ↥Q.R} (hL : L ∈ Q.LatS) {m : M} (hm : Q.closX L = P.Hm m) :
    Q.Lfrom m (Q.Wof L m) = L := by
  apply le_antisymm
  · refine sup_le (Q.XM_le_of hL hm) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hs.1
  · intro y hy
    obtain ⟨x, hx, v, hv, hxv⟩ := Submodule.mem_sup.mp (Q.YM_le m (Q.le_YM_of hm hy))
    obtain ⟨s, hs, rfl⟩ := hv
    refine Submodule.mem_sup.mpr ⟨x, hx, Q.iotaR s, ⟨s, ⟨?_, hs⟩, rfl⟩, hxv⟩
    show Q.iotaR s ∈ L
    have e : Q.iotaR s = y - x := by rw [← hxv]; abel
    rw [e]
    exact L.sub_mem hy (Q.XM_le_of hL hm hx)

theorem Wof_Lfrom {m : M} {W : Submodule ℂ (Vsp P.p P.n)} (hW : IsW P m W) : Q.Wof (Q.Lfrom m W) m = W := by
  apply le_antisymm
  · rintro s ⟨hsL, hsV⟩
    obtain ⟨x, hx, v, hv, hxv⟩ := Submodule.mem_sup.mp hsL
    obtain ⟨w, hw, rfl⟩ := hv
    have hdiff : Q.iotaR (s - w) ∈ Q.XM m := by
      have hxv' : x + Q.iotaR w = Q.iotaR s := hxv
      have e : Q.iotaR (s - w) = x := by
        rw [map_sub, ← hxv']; abel
      rw [e]; exact hx
    have hN := Q.mem_N_of_mem_XM ((Vm P.c m).sub_mem hsV (hW.2.1 hw)) hdiff
    have e2 : s = (s - w) + w := by abel
    rw [e2]
    exact W.add_mem (hW.1 hN) hw
  · intro s hs
    exact ⟨Submodule.mem_sup_right ⟨s, hs, rfl⟩, hW.2.1 hs⟩

theorem XM_mono {m m' : M} (h : m ≤ m') : Q.XM m ≤ Q.XM m' := by
  refine Submodule.topologicalClosure_mono ?_
  rintro y ⟨u, hu, hy⟩
  exact ⟨u, (GenPos.le_iff P.base m m').mpr h hu, hy⟩

theorem Lfrom_le_iff {m m' : M} {W W' : Submodule ℂ (Vsp P.p P.n)} (hW : IsW P m W) (hW' : IsW P m' W') :
    Q.Lfrom m W ≤ Q.Lfrom m' W' ↔ m ≤ m' ∧ W ≤ W' := by
  constructor
  · intro hle
    have hcl : P.Hm m ≤ P.Hm m' := by
      rw [← Q.closX_Lfrom hW, ← Q.closX_Lfrom hW']
      exact Submodule.topologicalClosure_mono (Submodule.map_mono hle)
    have hmm : m ≤ m' := (GenPos.le_iff P.base m m').mp hcl
    refine ⟨hmm, ?_⟩
    rw [← Q.Wof_Lfrom hW, ← Q.Wof_Lfrom hW']
    rintro s ⟨hsL, hsV⟩
    exact ⟨hle hsL, Vm_mono P.c hmm hsV⟩
  · rintro ⟨hmm, hWW⟩
    exact sup_le_sup (Q.XM_mono hmm) (Submodule.map_mono hWW)

/-- `(𝓛 ⊓ 𝓛₀^⊥)` computed in `E`: its image under the inclusion `𝓡 → E` is `𝓛^E ⊓ (𝓛₀^E)^⊥`. -/
theorem map_inf_orthogonal (L₀ L : Submodule ℂ ↥Q.R) :
    (L ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L₀)).map Q.R.subtype =
      L.map Q.R.subtype ⊓ (L₀.map Q.R.subtype)ᗮ := by
  ext x
  constructor
  · rintro ⟨v, ⟨hvL, hvperp⟩, rfl⟩
    refine ⟨⟨v, hvL, rfl⟩, ?_⟩
    refine (Submodule.mem_orthogonal _ _).mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    have h := (Submodule.mem_orthogonal _ _).mp hvperp u hu
    rw [Submodule.coe_inner] at h
    exact h
  · rintro ⟨⟨v, hvL, rfl⟩, hperp⟩
    refine ⟨v, ⟨hvL, ?_⟩, rfl⟩
    refine (Submodule.mem_orthogonal _ _).mpr ?_
    intro u hu
    rw [Submodule.coe_inner]
    exact (Submodule.mem_orthogonal _ _).mp hperp _ ⟨u, hu, rfl⟩

/-- `dim (𝓛(m, W) ⊖ 𝓛(m, W₀)) = dim W - dim W₀` for admissible `W₀ ⊆ W` (stated for `L₀ = 𝓛(m, W₀)` and
`L = 𝓛(m, W)`; the computation is carried out in `E`). -/
theorem finrank_gap {m : M} {W₀ W : Submodule ℂ (Vsp P.p P.n)} (hW₀ : IsW P m W₀) (hW : IsW P m W)
    (hle : W₀ ≤ W) {L₀ L : Submodule ℂ ↥Q.R} (hL₀ : Q.Lfrom m W₀ = L₀) (hL : Q.Lfrom m W = L) :
    FiniteDimensional ℂ ↥(L ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L₀)) ∧
      Module.finrank ℂ ↥(L ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L₀)) =
        Module.finrank ℂ ↥W - Module.finrank ℂ ↥W₀ := by
  have hL₀c : IsClosed ((L₀ : Submodule ℂ ↥Q.R) : Set ↥Q.R) := by rw [← hL₀]; exact Q.isClosed_Lfrom m W₀
  have hWof : Q.Wof L₀ m = W₀ := by rw [← hL₀]; exact Q.Wof_Lfrom hW₀
  have hmemL : ∀ w ∈ W, Q.iotaR w ∈ L := fun w hw => by
    rw [← hL]; exact Submodule.mem_sup_right ⟨w, hw, rfl⟩
  have hmemL₀ : ∀ w ∈ W₀, Q.iotaR w ∈ L₀ := fun w hw => by
    rw [← hL₀]; exact Submodule.mem_sup_right ⟨w, hw, rfl⟩
  have hXL₀ : Q.XM m ≤ L₀ := by rw [← hL₀]; exact Q.XM_le_Lfrom m W₀
  have hL₀L : L₀ ≤ L := by rw [← hL₀, ← hL]; exact (Q.Lfrom_le_iff hW₀ hW).mpr ⟨le_rfl, hle⟩
  have hLsup : L ≤ Q.XM m ⊔ W.map (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) := by rw [← hL]; rfl
  -- the images in `E`
  set L₀E : Submodule ℂ (E (P := P)) := L₀.map Q.R.subtype with hL₀E
  set LE : Submodule ℂ (E (P := P)) := L.map Q.R.subtype with hLE
  have hL₀Ec : IsClosed ((L₀E : Submodule ℂ (E (P := P))) : Set (E (P := P))) := by
    rw [hL₀E, Submodule.map_coe]
    exact (Submodule.isClosed_orthogonal _).isClosedMap_subtype_val _ hL₀c
  have hKK : L₀Eᗮᗮ = L₀E := by
    have : CompleteSpace ↥L₀E := hL₀Ec.completeSpace_coe
    exact Submodule.orthogonal_orthogonal _
  set ιE : Vsp P.p P.n →ₗ[ℂ] E (P := P) := Q.R.subtype ∘ₗ (Q.iotaR : Vsp P.p P.n →ₗ[ℂ] ↥Q.R) with hιE
  set g : ↥W →ₗ[ℂ] E (P := P) := (L₀Eᗮ.starProjection : E (P := P) →ₗ[ℂ] E (P := P)) ∘ₗ ιE ∘ₗ W.subtype with hg
  have hgapply : ∀ w : ↥W, g w = L₀Eᗮ.starProjection (ιE w) := fun w => rfl
  have hιEL : ∀ w ∈ W, ιE w ∈ LE := fun w hw => ⟨Q.iotaR w, hmemL w hw, rfl⟩
  have hιEL₀ : ∀ w ∈ W₀, ιE w ∈ L₀E := fun w hw => ⟨Q.iotaR w, hmemL₀ w hw, rfl⟩
  have hL₀ELE : L₀E ≤ LE := Submodule.map_mono hL₀L
  have hrange : LinearMap.range g = LE ⊓ L₀Eᗮ := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [hgapply]
      refine ⟨?_, Submodule.starProjection_apply_mem _ _⟩
      have h1 : ιE w - L₀Eᗮ.starProjection (ιE w) ∈ L₀E := hKK.le (Submodule.sub_starProjection_mem_orthogonal _)
      have e : L₀Eᗮ.starProjection (ιE w) = ιE w - (ιE w - L₀Eᗮ.starProjection (ιE w)) := by abel
      rw [e]
      exact LE.sub_mem (hιEL w w.2) (hL₀ELE h1)
    · rintro u ⟨⟨v, hvL, rfl⟩, huperp⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hLsup hvL)
      obtain ⟨s, hs, rfl⟩ := hy
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [hgapply]
      have hu : L₀Eᗮ.starProjection (Q.R.subtype v) = Q.R.subtype v :=
        (Submodule.starProjection_eq_self_iff).mpr huperp
      have hx0 : L₀Eᗮ.starProjection (Q.R.subtype x) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).mpr
          (Submodule.le_orthogonal_orthogonal _ ⟨x, hXL₀ hx, rfl⟩)
      have hxy' : Q.R.subtype x + ιE s = Q.R.subtype v := by
        rw [← hxy, map_add]; rfl
      rw [← hu, ← hxy', map_add, hx0, zero_add]
  have hker : LinearMap.ker g = W₀.comap W.subtype := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hgapply]
    constructor
    · intro h0
      have h1 : ιE w ∈ L₀E := hKK.le ((Submodule.starProjection_apply_eq_zero_iff _).mp h0)
      obtain ⟨v, hv, hve⟩ := h1
      have hve' : v = Q.iotaR (w : Vsp P.p P.n) := Subtype.ext hve
      have h2 : (w : Vsp P.p P.n) ∈ Q.Wof L₀ m := by
        refine ⟨?_, hW.2.1 w.2⟩
        show Q.iotaR (w : Vsp P.p P.n) ∈ L₀
        rw [← hve']; exact hv
      rwa [hWof] at h2
    · intro hw
      exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
        (Submodule.le_orthogonal_orthogonal _ (hιEL₀ w hw))
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hrn
  have hfdE : FiniteDimensional ℂ ↥(LE ⊓ L₀Eᗮ) := by rw [← hrange]; exact LinearMap.finiteDimensional_range g
  have hmap := Q.map_inf_orthogonal L₀ L
  have hfr : Module.finrank ℂ ↥(L ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L₀)) =
      Module.finrank ℂ ↥(LE ⊓ L₀Eᗮ) := by
    rw [← Submodule.finrank_map_subtype_eq Q.R, hmap]
  have hfd : FiniteDimensional ℂ ↥(L ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L₀)) := by
    have e := Submodule.equivMapOfInjective Q.R.subtype Subtype.val_injective
      (L ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L₀))
    have : FiniteDimensional ℂ ↥((L ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L₀)).map Q.R.subtype) := by
      rw [hmap]; exact hfdE
    exact e.symm.finiteDimensional
  exact ⟨hfd, by omega⟩

/-- For `m ≠ m'`, `𝓛 ⊆ 𝓛'` with `closX 𝓛 = H_m`, `closX 𝓛' = H_{m'}`: `𝓛' ⊖ 𝓛` is infinite-dimensional. -/
theorem not_fd_gap {L L' : Submodule ℂ ↥Q.R} (hL : L ∈ Q.LatS) {m m' : M} (hm : Q.closX L = P.Hm m)
    (hm' : Q.closX L' = P.Hm m') (hle : L ≤ L') (hne : m ≠ m') :
    ¬ FiniteDimensional ℂ ↥(L' ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L)) := by
  intro hfd
  have hmm : m < m' := by
    have h1 : P.Hm m ≤ P.Hm m' := by
      rw [← hm, ← hm']
      exact Submodule.topologicalClosure_mono (Submodule.map_mono hle)
    exact lt_of_le_of_ne ((GenPos.le_iff P.base m m').mp h1) hne
  -- `G = X (𝓛' ⊖ 𝓛)` is finite-dimensional, and `H_{m'} ⊆ H_m + G`
  set G : Submodule ℂ H := (L' ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L)).map
    (Q.X : ↥Q.R →ₗ[ℂ] H) with hG
  have hGfd : FiniteDimensional ℂ ↥G := inferInstance
  have hsplit : L' ≤ L ⊔ (L' ⊓ (Submodule.orthogonal (𝕜 := ℂ) (E := ↥Q.R) L)) := by
    intro y hy
    have : CompleteSpace ↥L := hL.1.completeSpace_coe
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.exists_add_mem_mem_orthogonal (𝕜 := ℂ) (K := L) y
    refine Submodule.mem_sup.mpr ⟨a, ha, b, ⟨?_, hb⟩, hab.symm⟩
    have e : b = y - a := by rw [hab]; abel
    rw [e]
    exact L'.sub_mem hy (hle ha)
  have hHm' : P.Hm m' ≤ P.Hm m ⊔ G := by
    rw [← hm', ← hm]
    refine Submodule.topologicalClosure_minimal _ ?_
      (Submodule.isClosed_sup_finiteDimensional _ _ (Submodule.isClosed_topologicalClosure _))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsplit hy)
    rw [LinearMap.map_add]
    exact Submodule.add_mem_sup (Submodule.le_topologicalClosure _ ⟨a, ha, rfl⟩) ⟨b, hb, rfl⟩
  -- the cover `m ⋖ c ≤ m'` of `M` has an infinite-dimensional gap
  obtain ⟨c, hmc, hcov⟩ := GenPos.exists_covBy_le hmm
  have hcov' : IsCoverIn P.T (P.Hm m) (P.Hm c) := GenPos.coverIn_of_covBy P.base hmc
  refine P.base.gaps _ _ hcov' ?_
  have hHmc : CompleteSpace ↥(P.Hm m) := (GenPos.mem_lat P.base m).1.completeSpace_coe
  have hle2 : P.Hm c ⊓ (P.Hm m)ᗮ ≤ G.map ((P.Hm m)ᗮ.starProjection : H →ₗ[ℂ] H) := by
    rintro v ⟨hvc, hvperp⟩
    obtain ⟨a, ha, g, hg, hag⟩ := Submodule.mem_sup.mp
      (hHm' ((GenPos.le_iff P.base c m').mpr hcov hvc))
    refine ⟨g, hg, ?_⟩
    show (P.Hm m)ᗮ.starProjection g = v
    have hv : (P.Hm m)ᗮ.starProjection v = v := (Submodule.starProjection_eq_self_iff).mpr hvperp
    have ha0 : (P.Hm m)ᗮ.starProjection a = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr (Submodule.le_orthogonal_orthogonal _ ha)
    rw [← hv, ← hag, map_add, ha0, zero_add]
  exact Submodule.finiteDimensional_of_le hle2

end Seq
end Pre

end Functor
end ISP
