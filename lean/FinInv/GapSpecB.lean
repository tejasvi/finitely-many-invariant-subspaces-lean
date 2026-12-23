import FinInv.GapSpec
import FinInv.Base0Main
import FinInv.OpF
import FinInv.SevMain

/-!
# The first sentence of Remark 6.2

`gapspec_constructed : stmt_gapspec_constructed` (`FinInv/SpecGapSpec.lean`): the operator in the sufficiency of Theorem
A can be chosen such that the compression to every infinite-dimensional gap has the spectrum `Σ`.

* `mem_gapSpec`: `ζ` is in the spectrum of the compression to `N' ⊖ N` if `N' ⊄ (T - ζ) N' + N`.
* `exists_step`: a cover of `L(M; k, κ)` with equal first coordinates adds `1` at one coordinate `μ`.
* `compress_gap`: `compress_ell2` (`FinInv/OpF.lean`), with a bounded map `P` of `R` onto `ℓ²` that has the kernel `𝓛₀`
  and satisfies `P S = T P`, such that the isomorphism of the interval above `𝓛₀` onto `Lat T` is `M ↦ P M`.
* The operator is that of `Asm.thmA_suff_of_several`. If a gap `N ⋖ N'` is infinite-dimensional, the corresponding
  elements of `L(M; k, κ)` have different first coordinates, and by Theorem 6.1(b) `𝓛' ⊄ (S - ζ) 𝓛' + 𝓛` for `ζ ∈ Σ`;
  this passes to `N` and `N'` by `P`. For `ζ ∉ Σ = σ(T)` see `GapSpec.notMem_gapSpec`.
-/

namespace FinInv
namespace GapSpec

open ISP ISP.FunctorIII Op Asm

universe u

theorem mem_gapSpec {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    {N N' : Submodule ℂ H} (hN : IsClosed (N : Set H)) (hN' : N' ∈ Lat T) (hle : N ≤ N') {ζ : ℂ}
    (h : ¬ N' ≤ N'.map ((T - ζ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔ N) : ζ ∈ gapSpec T N N' := by
  have := hasProj (N := N) hN'.1
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hN'.1).completeSpace_coe
  by_contra hζ
  rw [gapSpec_eq, notMem_spectrum_iff, ContinuousLinearMap.isUnit_iff_bijective] at hζ
  refine h fun y hy => ?_
  obtain ⟨k, hk⟩ := hζ.2 ((N' ⊓ Nᗮ).orthogonalProjectionOnto y)
  rw [comp_apply] at hk
  have h3 := sub_proj_mem_gap hN hle
    (N'.sub_mem hy (N'.sub_mem (hN'.2 _ k.2.1) (N'.smul_mem ζ k.2.1)))
  rw [map_sub, hk, sub_self, Submodule.coe_zero, sub_zero] at h3
  exact Submodule.mem_sup.2 ⟨T k - ζ • (k : H), ⟨k, k.2.1, rfl⟩, _, h3, add_sub_cancel _ _⟩

/-- A cover of `L(M; k, κ)` with equal first coordinates is a step. -/
theorem exists_step {D : GapData} (hD : IsGapData D) {L : Type} [PartialOrder L] (e : L ≃o GLat D) {x y : L}
    (hxy : x ⋖ y)
    (h1 : (e x).val.1 = (e y).val.1) : ∃ μ, GStep D (e x) (e y) μ := by
  classical
  have hle : ∀ μ, (e x).val.2 μ ≤ (e y).val.2 μ := fun μ => by
    have h2 := (e.le_iff_le.2 hxy.le).2 μ
    rwa [h1, (hD μ.1 μ.2).1, zero_add] at h2
  obtain ⟨μ, hμ⟩ : ∃ μ, (e x).val.2 μ < (e y).val.2 μ := by
    by_contra hcon
    push Not at hcon
    refine hxy.lt.ne (e.injective (Subtype.ext (Prod.ext h1 (funext fun μ => ?_))))
    exact le_antisymm (hle μ) (hcon μ)
  let i : D.Λ → ℕ := Function.update (e x).val.2 μ ((e x).val.2 μ + 1)
  have i1 : i μ = (e x).val.2 μ + 1 := Function.update_self _ _ _
  have i2 : ∀ ν, ν ≠ μ → i ν = (e x).val.2 ν := fun ν hν => Function.update_of_ne hν _ _
  have i3 : ∀ ν, i ν ≤ (e y).val.2 ν := fun ν => by
    by_cases hν : ν = μ
    · rw [hν, i1]
      exact hμ
    · rw [i2 ν hν]
      exact hle ν
  let w : GLat D := ⟨((e y).val.1, i), fun ν => (i3 ν).trans ((e y).prop ν)⟩
  have hw1 : gLE D (e x) w := ⟨h1.le, fun ν => by
    refine le_trans ?_ (Nat.le_add_left _ _)
    change (e x).val.2 ν ≤ i ν
    by_cases hν : ν = μ
    · rw [hν, i1]
      exact Nat.le_succ _
    · rw [i2 ν hν]⟩
  have hw2 : gLE D w (e y) := ⟨le_rfl, fun ν => (i3 ν).trans (Nat.le_add_left _ _)⟩
  have hx : x < e.symm w := by
    refine lt_of_le_of_ne (e.le_iff_le.1 (by rw [e.apply_symm_apply]; exact hw1)) fun h => ?_
    have h2 : (e x).val.2 μ = i μ := by
      have h3 : e x = w := by rw [h, e.apply_symm_apply]
      rw [h3]
    rw [i1] at h2
    omega
  have hy : e.symm w = y := by
    have h2 : e.symm w ≤ y := e.le_iff_le.1 (by rw [e.apply_symm_apply]; exact hw2)
    exact h2.eq_or_lt.resolve_right fun h => hxy.2 hx h
  have hyw : (e y).val.2 = i := by
    have h3 : e y = w := by rw [← hy, e.apply_symm_apply]
    exact congrArg (fun u : GLat D => u.val.2) h3
  exact ⟨μ.1, μ.2, h1, by rw [hyw]; exact i1, fun ν hν => by rw [hyw]; exact i2 ν hν⟩

/-- `compress_ell2`, with the map `P` of `R` onto `ℓ²`. -/
theorem compress_gap (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [TopologicalSpace.SeparableSpace R] (S : R →L[ℂ] R) (L₀ : ↥(Lat S)) (Sig : Set ℂ)
    (hres : ∀ ζ ∉ Sig, ∀ L : ↥(Lat S),
      (L : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = L)
    (hnot : ∀ ζ ∈ Sig, ¬ (⊤ : Submodule ℂ R) ≤
      (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ (L₀ : Submodule ℂ R))
    (hinf : ¬ FiniteDimensional ℂ ↥((L₀ : Submodule ℂ R)ᗮ)) :
    ∃ (T : ell2 →L[ℂ] ell2) (Ψ : {M : ↥(Lat S) // L₀ ≤ M} ≃o ↥(Lat T)) (P : R →L[ℂ] ell2), spectrum ℂ T = Sig ∧
      (∀ M M' : {M : ↥(Lat S) // L₀ ≤ M}, M ≤ M' → ∀ μ : ℂ,
        (Module.finrank ℂ ↥((Ψ M' : Submodule ℂ ell2) ⊓ (Ψ M : Submodule ℂ ell2)ᗮ) = 1 ∧
            ∀ x ∈ (Ψ M' : Submodule ℂ ell2), T x - μ • x ∈ (Ψ M : Submodule ℂ ell2)) ↔
          (Module.finrank ℂ ↥((M'.1 : Submodule ℂ R) ⊓ (M.1 : Submodule ℂ R)ᗮ) = 1 ∧
            ∀ x ∈ (M'.1 : Submodule ℂ R), S x - μ • x ∈ (M.1 : Submodule ℂ R))) ∧
      (∀ r, P (S r) = T (P r)) ∧ (∀ r, P r = 0 → r ∈ (L₀ : Submodule ℂ R)) ∧
      ∀ (M : {M : ↥(Lat S) // L₀ ≤ M}) (y : ell2),
        y ∈ (Ψ M : Submodule ℂ ell2) ↔ ∃ x ∈ (M.1 : Submodule ℂ R), P x = y := by
  obtain ⟨U⟩ := exists_unitary_ell2 (↥(L₀ : Submodule ℂ R)ᗮ) hinf
  set K := (L₀ : Submodule ℂ R)ᗮ with hK
  refine ⟨DistG1.conjOp U (compression S K), (compIso L₀.2).symm.trans (latConj U (compression S K)),
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L K.orthogonalProjectionOnto, ?_, ?_, fun r => ?_, fun r hr => ?_,
    fun M y => ?_⟩
  · rw [spectrum_conjOp]
    ext ζ
    by_cases hζ : ζ ∈ Sig
    · exact ⟨fun _ => hζ, fun _ => mem_spectrum_compression L₀.2 (hnot ζ hζ)⟩
    · exact ⟨fun h => absurd h
        (notMem_spectrum_compression L₀.2 (notMem_spectrum_of_res (hres ζ hζ)) (hres ζ hζ L₀)),
        fun h => absurd h hζ⟩
  · intro M M' hMM' μ
    have hMM'' : (M.1 : Submodule ℂ R) ≤ M'.1 := hMM'
    exact (gapCond_conjOp_iff U _ _ _ μ).symm.trans (gapCond_compression_iff L₀.2 M.2 hMM'' μ).symm
  · change U (K.orthogonalProjectionOnto (S r)) = U (compression S K (U.symm (U (K.orthogonalProjectionOnto r))))
    rw [U.symm_apply_apply]
    refine congrArg U ?_
    change K.orthogonalProjectionOnto (S r) = K.orthogonalProjectionOnto (S (K.orthogonalProjectionOnto r : R))
    have h1 : S (r - (K.orthogonalProjectionOnto r : R)) ∈ (L₀ : Submodule ℂ R) :=
      L₀.2.2 _ (sub_proj_mem L₀.2.1 r)
    have h2 : K.orthogonalProjectionOnto (S (r - (K.orthogonalProjectionOnto r : R))) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (Submodule.le_orthogonal_orthogonal _ h1)
    rw [map_sub, map_sub] at h2
    exact sub_eq_zero.1 h2
  · have h1 : U (K.orthogonalProjectionOnto r) = 0 := hr
    exact mem_of_proj_eq_zero L₀.2.1 (U.map_eq_zero_iff.1 h1)
  · change y ∈ DistG1.mapSub U (downSub K (M.1 : Submodule ℂ R)) ↔ _
    rw [DistG1.mem_mapSub, mem_downSub]
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      change U (K.orthogonalProjectionOnto ((U.symm y : K) : R)) = y
      rw [proj_self, U.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      change ((U.symm (U (K.orthogonalProjectionOnto x)) : K) : R) ∈ (M.1 : Submodule ℂ R)
      rw [U.symm_apply_apply]
      have h1 := (M.1 : Submodule ℂ R).sub_mem hx (M.2 (sub_proj_mem L₀.2.1 x))
      rwa [sub_sub_cancel] at h1

end GapSpec

open ISP Asm GapSpec in
/-- **Remark 6.2**, first sentence, as an addition to the sufficiency in Theorem A. -/
theorem gapspec_constructed : stmt_gapspec_constructed := by
  intro L _ _ _ t Sig hcpt hconn hA hfin
  obtain ⟨D, hcard, hD, hΛ, e, he⟩ := (thm_structure L t).1 hA
  -- `Λ ⊆ Σ`
  have hΛS : (↑D.Λ : Set ℂ) ⊆ Sig := by
    intro μ hμ
    rw [hΛ] at hμ
    obtain ⟨x, y, hxy, hxyμ⟩ := hμ
    exact hfin x y μ hxy hxyμ
  -- Theorem 4.1 for `M̂` and Theorem 6.1 for `hat D`
  have hbt : (⊥ : (hat D).M) ≠ ⊤ := WithBot.bot_ne_coe (a := (⊤ : D.M))
  obtain ⟨T₀, Hm, hG, hspec, hgp⟩ := thm_base0 (hat D).M hbt Sig hcpt hconn
  have := ISP.FunctorIII.ell2_separable
  obtain ⟨R, _, _, _, X, S, hsep, -, -, φ, -, hlab, hinf, hres, hnsurj⟩ :=
    Sev.thm_several ell2 (hat D) T₀ Hm Sig (isGapData_hat hD hcard) (fun μ _ => hat_k_bot D μ) hΛS hG hspec hgp
  have := hsep
  -- `L₀ = φ⁻¹(0_M, 0)` and `𝓡` as the top of `Lat S`
  set L₀ : ↥(Lat S) := φ.symm (emb D (gbot D)) with hL₀def
  have hL₀ : φ L₀ = emb D (gbot D) := φ.apply_symm_apply _
  let topL : ↥(Lat S) := ⟨⊤, top_mem_lat S⟩
  have htop : ∀ M : ↥(Lat S), M ≤ topL := fun M => show (M : Submodule ℂ R) ≤ ⊤ from le_top
  have hφtop : (φ topL).val.1 = ⊤ := by
    let x₀ : GLat (hat D) := ⟨(⊤, fun _ => 0), fun _ => Nat.zero_le _⟩
    have h1 : φ (φ.symm x₀) ≤ φ topL := φ.le_iff_le.2 (htop _)
    rw [φ.apply_symm_apply] at h1
    exact eq_top_iff.2 h1.1
  have hφL₀ : (φ L₀).val.1 = ((⊥ : D.M) : WithBot D.M) := by rw [hL₀]; rfl
  have hne1 : (φ L₀).val.1 ≠ (φ topL).val.1 := by
    rw [hφL₀, hφtop]
    intro h'
    exact bot_ne_top_of_card hcard (WithBot.coe_injective (h'.trans WithBot.coe_top.symm))
  -- `S − ζ` is not onto `𝓡/L₀` for `ζ ∈ Σ`
  have hnsurj' : ∀ ζ ∈ Sig, ¬ (⊤ : Submodule ℂ R) ≤
      (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ (L₀ : Submodule ℂ R) :=
    fun ζ hζ => hnsurj ζ hζ L₀ topL (htop L₀) hne1
  -- `L₀ᗮ` is infinite-dimensional
  have : Finite ↥(Lat S) := @Finite.of_equiv _ _ (finite_glat (hat D)) φ.symm.toEquiv
  have : Fintype ↥(Lat S) := Fintype.ofFinite _
  have hinfdim : ¬ FiniteDimensional ℂ ↥((L₀ : Submodule ℂ R)ᗮ) := by
    obtain ⟨n, c, hc0, hcn, hcov⟩ := ISP.DoubCore.exists_isMaxChain (htop L₀)
    have hmono : ∀ i, i ≤ n → L₀ ≤ c i := by
      intro i
      induction i with
      | zero => intro _; rw [hc0]
      | succ i ih => intro hi; exact (ih (by omega)).trans (hcov i (by omega)).le
    obtain ⟨i, hi, hdiff⟩ : ∃ i < n, (φ (c i)).val.1 ≠ (φ (c (i + 1))).val.1 := by
      by_contra hno
      push Not at hno
      have hconst : ∀ i, i ≤ n → (φ (c i)).val.1 = (φ L₀).val.1 := by
        intro i
        induction i with
        | zero => intro _; rw [hc0]
        | succ i ih => intro hi; rw [← hno i (by omega), ih (by omega)]
      exact hne1 (by rw [← hconst n le_rfl, hcn])
    intro hfd
    have hsub : ((c (i + 1) : ↥(Lat S)) : Submodule ℂ R) ⊓ ((c i : ↥(Lat S)) : Submodule ℂ R)ᗮ ≤
        (L₀ : Submodule ℂ R)ᗮ :=
      inf_le_right.trans (Submodule.orthogonal_le (hmono i hi.le))
    exact hinf (c i) (c (i + 1)) (hcov i hi) hdiff (Submodule.finiteDimensional_of_le hsub)
  -- the compression to `L₀ᗮ`, identified with `ℓ²`
  obtain ⟨T, Ψ, P, hTspec, hTlab, hPS, hPker, hΨ⟩ := compress_gap R S L₀ Sig hres hnsurj' hinfdim
  -- the isomorphism `L ≃o Lat T`
  let F : L ≃o {M : ↥(Lat S) // L₀ ≤ M} :=
    e.trans ((intervalIso D).trans (isoSub φ L₀ (emb D (gbot D)) hL₀).symm)
  have hφF : ∀ x : L, φ (F x).1 = emb D (e x) := fun x => φ.apply_symm_apply _
  have hlabT : ∀ x y : L, x ⋖ y → IsGapLabel T (((F.trans Ψ) x : ↥(Lat T)) : Submodule ℂ ell2)
      (((F.trans Ψ) y : ↥(Lat T)) : Submodule ℂ ell2) (t x y) := by
    intro x y hxy μ
    have hFcov : F x ⋖ F y := (apply_covBy_apply_iff F).2 hxy
    have hcovS : (F x).1 ⋖ (F y).1 :=
      ⟨hFcov.lt, fun c h1 h2 => hFcov.2 (c := ⟨c, (F x).2.trans h1.le⟩) h1 h2⟩
    have key : (Module.finrank ℂ ↥(((F y).1 : Submodule ℂ R) ⊓ ((F x).1 : Submodule ℂ R)ᗮ) = 1 ∧
        ∀ z ∈ ((F y).1 : Submodule ℂ R), S z - μ • z ∈ ((F x).1 : Submodule ℂ R)) ↔
        GStep (hat D) (emb D (e x)) (emb D (e y)) μ := by
      rw [← hφF x, ← hφF y]
      exact hlab (F x).1 (F y).1 hcovS μ
    exact (he x y hxy μ).trans ((gstep_emb D _ _ μ).symm.trans (key.symm.trans (hTlab (F x) (F y) hFcov.le μ).symm))
  refine ⟨T, hTspec, ⟨F.trans Ψ, hlabT⟩, fun N N' hcov hNinf => ?_⟩
  have hfinT : (Lat T).Finite := Set.finite_coe_iff.1 (Finite.of_equiv L (F.trans Ψ).toEquiv)
  obtain ⟨x, hx⟩ := (F.trans Ψ).surjective ⟨N, hcov.1⟩
  obtain ⟨y, hy⟩ := (F.trans Ψ).surjective ⟨N', hcov.2.1⟩
  have hxN : (((F.trans Ψ) x : ↥(Lat T)) : Submodule ℂ ell2) = N := congrArg Subtype.val hx
  have hyN : (((F.trans Ψ) y : ↥(Lat T)) : Submodule ℂ ell2) = N' := congrArg Subtype.val hy
  have hxy : x ⋖ y := by
    rw [← apply_covBy_apply_iff (F.trans Ψ), Nec.covBy_iff_isCoverIn, hxN, hyN]
    exact hcov
  -- the first coordinates are different
  have hne : (e x).val.1 ≠ (e y).val.1 := fun h => by
    obtain ⟨μ, hμ⟩ := exists_step hD e hxy h
    have h1 := (hlabT x y hxy μ).1 ((he x y hxy μ).2 hμ)
    rw [hxN, hyN] at h1
    exact hNinf (Module.finite_of_finrank_eq_succ h1.1)
  have hle : (F x).1 ≤ (F y).1 := F.monotone hxy.le
  have hφne : (φ (F x).1).val.1 ≠ (φ (F y).1).val.1 := by
    rw [hφF, hφF]
    exact fun h => hne (WithBot.coe_injective h)
  ext ζ
  refine ⟨fun hζ => ?_, fun hζ => ?_⟩
  · by_contra hζS
    rw [← hTspec] at hζS
    exact notMem_gapSpec hcov.1.1 hcov.2.1.1 hcov.2.2.1.le (bij_of_notMem hfinT hζS hcov.1)
      (bij_of_notMem hfinT hζS hcov.2.1) hζ
  · refine mem_gapSpec hcov.1.1 hcov.2.1 hcov.2.2.1.le fun hsub => hnsurj ζ hζ (F x).1 (F y).1 hle hφne fun r hr => ?_
    have h1 : P r ∈ N' := by
      rw [← hyN]
      exact (hΨ (F y) _).2 ⟨r, hr, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, m, hm, hzm⟩ := Submodule.mem_sup.1 (hsub h1)
    have hz' : z ∈ N' := hz
    rw [← hyN] at hz'
    rw [← hxN] at hm
    obtain ⟨z₁, hz₁, rfl⟩ := (hΨ (F y) _).1 hz'
    obtain ⟨m₁, hm₁, rfl⟩ := (hΨ (F x) _).1 hm
    have h2 : P (r - (S z₁ - ζ • z₁) - m₁) = 0 := by
      rw [map_sub, map_sub, map_sub, map_smul, hPS, ← hzm]
      change (T (P z₁) - ζ • P z₁) + P m₁ - (T (P z₁) - ζ • P z₁) - P m₁ = 0
      abel
    have h3 : r - (S z₁ - ζ • z₁) - m₁ ∈ ((F x).1 : Submodule ℂ R) := (F x).2 (hPker _ h2)
    have h4 := ((F x).1 : Submodule ℂ R).add_mem h3 hm₁
    rw [sub_add_cancel] at h4
    exact Submodule.mem_sup.2 ⟨S z₁ - ζ • z₁, ⟨z₁, hz₁, rfl⟩, _, h4, add_sub_cancel _ _⟩

end FinInv
