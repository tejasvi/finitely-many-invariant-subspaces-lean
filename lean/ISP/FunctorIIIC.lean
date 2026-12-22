import ISP.FunctorIIIB

/-!
# Theorem 9.1 (iii) ⇒ (i), from Theorem 9.8 and Lemma 9.7

`thm_gap_iii_i_of`: `stmt_thm_functor_gap → stmt_genpos_exists → stmt_thm_gap_iii_i` (version 4, proof of
(iii) ⇒ (i) after Theorem 9.8). Let `(L, δ) ≅ L(M; k, κ)`.
1. Adjoin a new least element: `(M ∪ {0}; k, κ)` with `k(0) = κ(0, ·) = 0` is a gap datum (`botDatum`).
2. Lemma 9.7 (`stmt_genpos_exists`) gives a quasinilpotent `T₀` on `ℓ²` in general position for `M ∪ {0}`; Theorem
   9.8 (`stmt_thm_functor_gap`, with `r = max(1, max k)`) gives `S = T₀|_𝓡` quasinilpotent with
   `φ : Lat S ≅ L(M ∪ {0}; k, κ)`, the gaps `(m, i) ⋖ (m, i + 1)` one-dimensional and the others
   infinite-dimensional.
3. Let `L₀ = φ⁻¹(⊥_M, 0)`. Then `L ≅ L(M; k, κ) ≅ [L₀, 𝓡]` (`embG`), and `[L₀, 𝓡] ≅ Lat S'` for the compression
   `S'` of `S` to `K = L₀^⊥` (`compIso`), with the same gap dimensions (`map_gap_eq`); `S'` is quasinilpotent.
4. `K` is separable and infinite-dimensional (it contains an `∞`-gap), so it is unitarily equivalent to `ℓ²`
   (`exists_unitary_ell2`); conjugating `S'` gives `T`.
-/

namespace ISP

open scoped InnerProductSpace

namespace FunctorIII

/-- In a finite lattice `L ≅ L(M; k, κ)` (`|M| ≥ 2`) there is a cover whose ends have different first coordinates. -/
theorem exists_cover_ne {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {D : GapDatum} (hD : IsGapDatum D)
    (e : L → GapLat D) (he : ∀ a b, gapLE D (e a) (e b) ↔ a ≤ b) (hes : Function.Surjective e) :
    ∃ x y : L, x ⋖ y ∧ (e x).val.1 ≠ (e y).val.1 := by
  classical
  have : Nontrivial D.M := Fintype.one_lt_card_iff_nontrivial.1 hD.1
  obtain ⟨x₀, hx₀⟩ := hes (bot0 D)
  obtain ⟨t₀, ht₀⟩ := hes ⟨(⊤, 0), Nat.zero_le _⟩
  have htop : (e ⊤).val.1 = ⊤ := by
    have h := (he t₀ ⊤).2 le_top
    rw [ht₀] at h
    exact top_le_iff.1 h.1
  let A : Finset L := Finset.univ.filter fun x => (e x).val.1 = ⊥
  have hx₀A : x₀ ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hx₀]
    rfl
  obtain ⟨x, hxA, hxmax⟩ := Finset.exists_maximal ⟨x₀, hx₀A⟩
  have hxA' : (e x).val.1 = ⊥ := (Finset.mem_filter.1 hxA).2
  have hxt : x < ⊤ := by
    refine lt_of_le_of_ne le_top fun h => ?_
    rw [h, htop] at hxA'
    exact top_ne_bot hxA'
  let B : Finset L := Finset.univ.filter fun y => x < y
  obtain ⟨y, hyB, hymin⟩ := Finset.exists_minimal (s := B) ⟨⊤, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxt⟩⟩
  have hxy : x < y := (Finset.mem_filter.1 hyB).2
  refine ⟨x, y, ⟨hxy, fun c hxc hcy => ?_⟩, fun h => ?_⟩
  · have hcB : c ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxc⟩
    exact (hcy.not_ge (hymin hcB hcy.le))
  · have hyA : y ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ hxA'⟩
    exact hxy.not_ge (hxmax hyA hxy.le)

/-- **Theorem 9.1 (iii) ⇒ (i)** from Theorem 9.8 (`stmt_thm_functor_gap`) and the input from Lemma 9.7
(`stmt_genpos_exists`). -/
theorem thm_gap_iii_i_of (hF : stmt_thm_functor_gap.{0}) (hG : stmt_genpos_exists) : stmt_thm_gap_iii_i := by
  intro L _ _ _ δ ⟨D, hD, instL, hL, e, he⟩
  have hD' := isGapDatum_botDatum hD
  -- Lemma 9.7 for `M ∪ {0}`
  obtain ⟨T₀, Hm, hGP, hGen⟩ := hG (WithBot D.M) (WithBot.bot_ne_coe (a := (⊤ : D.M)))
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

end FunctorIII

/-- **Theorem 9.1 (iii) ⇒ (i)** (`thm:gappatterns`), relative to Theorem 9.8 for the functor of a gap datum and the
input from Lemma 9.7. -/
theorem thm_gap_iii_i_of (hF : stmt_thm_functor_gap.{0}) (hG : stmt_genpos_exists) : stmt_thm_gap_iii_i :=
  FunctorIII.thm_gap_iii_i_of hF hG

end ISP
