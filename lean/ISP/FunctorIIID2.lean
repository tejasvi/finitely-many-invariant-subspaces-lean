import ISP.FunctorIIIC
import ISP.FunctorIIID

/-!
# Theorem 9.1 (iii) ⇒ (i) for distributive `M`

`thm_gap_iii_i_dist_of : stmt_thm_functor_gap → stmt_A5_exists → stmt_thm_gap_iii_i_dist`. If `M ≅ 𝒪(P)`, then
`M ∪ {0} ≅ 𝒪(1 ⊕ P)` (`withBotLowerSetIso`: `1 ⊕ 𝒪(P) ≅ 𝒪(1 ⊕ P)`, `S ↦ {0} ∪ S`), so Lemma 9.7(a) with
Theorem 8.4 (`genpos_exists_dist_of`) gives the operator in general position for `M ∪ {0}`, and the assembly of
`thm_gap_iii_i_of`, restated here with that operator as a hypothesis (`gapRealizable_of_genpos`), applies.
-/

namespace ISP

open scoped InnerProductSpace

namespace FunctorIII

section LowerSets

variable (P : Type*) [PartialOrder P]

/-- `{0} ∪ S` for a lower set `S` of `P`: a lower set of `1 ⊕ P` (`WithBot P`). -/
def botLift (S : LowerSet P) : LowerSet (WithBot P) where
  carrier := insert ⊥ (WithBot.some '' (S : Set P))
  lower' := by
    intro y x hxy hy
    rcases hy with hy | ⟨b, hb, rfl⟩
    · rw [hy] at hxy
      exact Or.inl (le_bot_iff.1 hxy)
    · induction x using WithBot.recBotCoe with
      | bot => exact Or.inl rfl
      | coe a => exact Or.inr ⟨a, S.lower (WithBot.coe_le_coe.1 hxy) hb, rfl⟩

/-- `1 ⊕ 𝒪(P) → 𝒪(1 ⊕ P)`: `0 ↦ ∅`, `S ↦ {0} ∪ S`. -/
def liftLS : WithBot (LowerSet P) → LowerSet (WithBot P)
  | ⊥ => ⊥
  | (S : LowerSet P) => botLift P S

theorem bot_mem_botLift (S : LowerSet P) : (⊥ : WithBot P) ∈ botLift P S := Or.inl rfl

theorem coe_mem_botLift {S : LowerSet P} {a : P} : (a : WithBot P) ∈ botLift P S ↔ a ∈ S := by
  constructor
  · rintro (h | ⟨b, hb, h⟩)
    · exact absurd h WithBot.coe_ne_bot
    · rw [← WithBot.coe_injective h]
      exact hb
  · exact fun h => Or.inr ⟨a, h, rfl⟩

theorem liftLS_le_iff (u v : WithBot (LowerSet P)) : liftLS P u ≤ liftLS P v ↔ u ≤ v := by
  induction u using WithBot.recBotCoe with
  | bot => exact ⟨fun _ => bot_le, fun _ => bot_le⟩
  | coe S =>
    induction v using WithBot.recBotCoe with
    | bot =>
      refine ⟨fun h => absurd (h (bot_mem_botLift P S)) (fun h' => ?_),
        fun h => absurd h (WithBot.bot_lt_coe S).not_ge⟩
      exact h'
    | coe S' =>
      rw [WithBot.coe_le_coe]
      constructor
      · intro h a ha
        exact (coe_mem_botLift P).1 (h ((coe_mem_botLift P).2 ha))
      · intro h x hx
        rcases hx with hx | ⟨b, hb, rfl⟩
        · rw [hx]
          exact bot_mem_botLift P S'
        · exact (coe_mem_botLift P).2 (h hb)

theorem liftLS_surjective : Function.Surjective (liftLS P) := by
  intro T'
  by_cases h : (⊥ : WithBot P) ∈ T'
  · let S : LowerSet P := ⟨{a | (a : WithBot P) ∈ T'}, fun y x hxy hy => T'.lower (WithBot.coe_le_coe.2 hxy) hy⟩
    refine ⟨(S : WithBot (LowerSet P)), ?_⟩
    ext x
    induction x using WithBot.recBotCoe with
    | bot => exact ⟨fun _ => h, fun _ => bot_mem_botLift P S⟩
    | coe a => exact coe_mem_botLift P
  · refine ⟨⊥, ?_⟩
    ext x
    exact ⟨fun hx => absurd hx (Set.notMem_empty x), fun hx => absurd (T'.lower bot_le hx) h⟩

/-- `1 ⊕ 𝒪(P) ≅ 𝒪(1 ⊕ P)`. -/
noncomputable def withBotLowerSetIso : WithBot (LowerSet P) ≃o LowerSet (WithBot P) :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (liftLS P) (liftLS_le_iff P)) (liftLS_surjective P)

end LowerSets

/-- The assembly of `thm_gap_iii_i_of`, with the operator in general position for `M ∪ {0}` as a hypothesis. -/
theorem gapRealizable_of_genpos (hF : stmt_thm_functor_gap.{0}) {L : Type} [Lattice L] [BoundedOrder L]
    [Fintype L] {δ : L → L → Bool} {D : GapDatum} (hD : IsGapDatum D)
    (hG0 : ∃ (T₀ : ell2 →L[ℂ] ell2) (Hm : WithBot D.M → Submodule ℂ ell2), GPSetting T₀ Hm ∧ InGenPos T₀ Hm)
    (instL : Lattice (GapLat D)) (hL : IsGapLat D instL) (hiso : IsGapIso L δ D instL) : GapRealizable L δ := by
  obtain ⟨e, he⟩ := hiso
  have hD' := isGapDatum_botDatum hD
  -- the operator in general position for `M ∪ {0}`
  obtain ⟨T₀, Hm, hGP, hGen⟩ := hG0
  have hr : ∀ m, (botDatum D).k m ≤ max 1 (Finset.univ.sup (botDatum D).k) := fun m =>
    le_max_of_le_right (Finset.le_sup (Finset.mem_univ m))
  have : TopologicalSpace.SeparableSpace ell2 := ell2_separable
  -- Theorem 9.8
  obtain ⟨R, _, _, _, X, S, hsepR, -, -, -, hqn, -, -, φ, hφ, -, hφcov⟩ :=
    hF ell2 (botDatum D) T₀ Hm _ hD' (botDatum_k_bot D) hGP.toGPBase hGen (le_max_left _ _) hr
  have hS0 : spectralRadius ℂ S = 0 := hqn hGP.qn
  have hφs : ∀ x y : GapLat (botDatum D), φ.symm x ≤ φ.symm y ↔ gapLE (botDatum D) x y := fun x y => by
    rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply]
  have he_le : ∀ a b : L, gapLE D (e a) (e b) ↔ a ≤ b := fun a b => (hL _ _).symm.trans e.le_iff_le
  -- the atom `L₀ = φ⁻¹(⊥_M, 0)` and `L ≅ [L₀, 𝓡]`
  let a₀ : GapLat (botDatum D) := embG D (bot0 D)
  let L₀ : Submodule ℂ R := (φ.symm a₀ : Submodule ℂ R)
  have hL₀ : L₀ ∈ Lat S := (φ.symm a₀).2
  have hL₀le : ∀ a : L, L₀ ≤ (φ.symm (embG D (e a)) : Submodule ℂ R) := fun a =>
    (hφs a₀ (embG D (e a))).2 ((embG_le_iff D _ _).2 (gapLE_bot0 D (e a)))
  let Θf : L → {M : ↥(Lat S) // L₀ ≤ (M : Submodule ℂ R)} := fun a => ⟨φ.symm (embG D (e a)), hL₀le a⟩
  have hΘle : ∀ a b, Θf a ≤ Θf b ↔ a ≤ b := fun a b => by
    show φ.symm (embG D (e a)) ≤ φ.symm (embG D (e b)) ↔ a ≤ b
    rw [hφs, embG_le_iff, he_le]
  have hΘsurj : Function.Surjective Θf := by
    rintro ⟨M, hM⟩
    have h1 : gapLE (botDatum D) a₀ (φ M) := by
      have h := (hφ (φ.symm a₀) M).1 hM
      rwa [φ.apply_symm_apply] at h
    obtain ⟨u, hu⟩ := exists_embG D (φ M) h1
    refine ⟨e.symm u, Subtype.ext ?_⟩
    show φ.symm (embG D (e (e.symm u))) = M
    rw [e.apply_symm_apply, hu, φ.symm_apply_apply]
  let Θ : L ≃o {M : ↥(Lat S) // L₀ ≤ (M : Submodule ℂ R)} :=
    OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff Θf hΘle) hΘsurj
  -- covers of `L` are covers of `Lat S`
  have hcovS : ∀ a b : L, a ⋖ b → IsCoverIn S (Θf a).1.1 (Θf b).1.1 := by
    intro a b hab
    refine ⟨(Θf a).1.2, (Θf b).1.2, ?_, fun Y hY h1 h2 => ?_⟩
    · have hle : Θf a ≤ Θf b := (hΘle a b).2 hab.le
      have hnle : ¬ Θf b ≤ Θf a := fun h => hab.lt.not_ge ((hΘle b a).1 h)
      exact lt_of_le_not_ge hle hnle
    · obtain ⟨c, hc⟩ := hΘsurj ⟨⟨Y, hY⟩, (hL₀le a).trans h1⟩
      have hac : a ≤ c := (hΘle a c).1 (by rw [hc]; exact h1)
      have hcb : c ≤ b := (hΘle c b).1 (by rw [hc]; exact h2)
      rcases hab.eq_or_eq hac hcb with rfl | rfl
      · exact Or.inl (congrArg (fun z => z.1.1) hc).symm
      · exact Or.inr (congrArg (fun z => z.1.1) hc).symm
  -- the gaps of `Lat S` at covers of `L`
  have hgapS : ∀ a b : L, a ⋖ b →
      HasDim ((Θf b).1.1 ⊓ ((Θf a).1.1)ᗮ) (if δ a b then 1 else ⊤) := by
    intro a b hab
    have hc := hφcov _ _ (hcovS a b hab)
    simp only [Θf, φ.apply_symm_apply, embG_fst] at hc
    rw [he a b hab]
    by_cases h : (e a).val.1 = (e b).val.1
    · have hg : gapAssign (e a) (e b) = true := @decide_eq_true _ (Classical.propDecidable _) h
      rw [hg]
      exact hc.1 (congrArg _ h)
    · have hg : gapAssign (e a) (e b) = false := @decide_eq_false _ (Classical.propDecidable _) h
      rw [hg]
      exact hc.2 fun h' => h (WithBot.coe_injective h')
  -- the compression `S'` of `S` to `K = L₀^⊥`
  let K : Submodule ℂ R := L₀ᗮ
  let S' : K →L[ℂ] K := compression S K
  have hgapK : ∀ a b : L, a ⋖ b →
      HasDim (downSub K (Θf b).1.1 ⊓ (downSub K (Θf a).1.1)ᗮ) (if δ a b then 1 else ⊤) := by
    intro a b hab
    rw [← hasDim_map_iff K.subtype Subtype.val_injective, map_gap_eq hL₀.1 (hL₀le a)]
    exact hgapS a b hab
  -- `K` is separable and infinite-dimensional
  have hinfK : ¬ FiniteDimensional ℂ K := by
    intro hfin
    obtain ⟨x, y, hxy, hne⟩ := exists_cover_ne hD e he_le e.surjective
    have h := hgapK x y hxy
    have hδ : δ x y = false := by
      rw [he x y hxy]
      exact @decide_eq_false _ (Classical.propDecidable _) hne
    rw [hδ] at h
    rcases h with ⟨-, h⟩ | ⟨n, hn, -⟩
    · exact h inferInstance
    · simp at hn
  have hsepK : TopologicalSpace.SeparableSpace K := inferInstance
  obtain ⟨U⟩ := exists_unitary_ell2 K hinfK
  -- the operator on `ℓ²`
  let T : ell2 →L[ℂ] ell2 := DistG1.conjOp U S'
  have hT0 : spectralRadius ℂ T = 0 := by
    rw [DistG1.spectralRadius_conjOp]
    exact spectralRadius_compression_eq_zero hL₀ hS0
  let ι2 : ↥(Lat S') ≃o ↥(Lat T) :=
    { toFun := fun N => ⟨DistG1.mapSub U N.1, (DistG1.mem_Lat_conjOp U S' _).2
          (by rw [DistG1.mapSub_symm_mapSub]; exact N.2)⟩
      invFun := fun N => ⟨DistG1.mapSub U.symm N.1, (DistG1.mem_Lat_conjOp U S' N.1).1 N.2⟩
      left_inv := fun N => Subtype.ext (DistG1.mapSub_symm_mapSub U N.1)
      right_inv := fun N => Subtype.ext (DistG1.mapSub_mapSub_symm U N.1)
      map_rel_iff' := fun {N N'} => mapSub_le_mapSub_iff U N.1 N'.1 }
  refine ⟨T, (Θ.trans (compIso hL₀).symm).trans ι2, hT0, fun a b hab => ?_⟩
  show HasDim (DistG1.mapSub U (downSub K (Θf b).1.1) ⊓ (DistG1.mapSub U (downSub K (Θf a).1.1))ᗮ) _
  rw [← mapSub_orthogonal, ← mapSub_inf, hasDim_mapSub_iff]
  exact hgapK a b hab

/-- **Theorem 9.1 (iii) ⇒ (i) for distributive `M`**, from Theorem 9.8 (`stmt_thm_functor_gap`) and the construction of
[10] (`stmt_A5_exists`, through Theorem 8.4 and Lemma 9.7(a)). -/
theorem thm_gap_iii_i_dist_of (hF : stmt_thm_functor_gap.{0}) (hA5 : stmt_A5_exists) : stmt_thm_gap_iii_i_dist := by
  intro L _ _ _ δ ⟨D, hD, ⟨P, _, _, ⟨eM⟩⟩, instL, hL, hiso⟩
  refine gapRealizable_of_genpos hF hD ?_ instL hL hiso
  exact genpos_exists_dist_of hA5 (WithBot D.M) (WithBot.bot_ne_coe (a := (⊤ : D.M)))
    ⟨WithBot P, inferInstance, inferInstance, ⟨eM.withBotCongr.trans (withBotLowerSetIso P)⟩⟩

end FunctorIII

/-- **Theorem 9.1 (iii) ⇒ (i)** (`thm:gappatterns`) **for distributive `M`**, relative to Theorem 9.8 for the functor
of a gap datum and the construction of [10] (`stmt_A5_exists`). -/
theorem thm_gap_iii_i_dist_of (hF : stmt_thm_functor_gap.{0}) (hA5 : stmt_A5_exists) : stmt_thm_gap_iii_i_dist :=
  FunctorIII.thm_gap_iii_i_dist_of hF hA5

end ISP
