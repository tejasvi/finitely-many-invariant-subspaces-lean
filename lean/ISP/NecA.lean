import ISP.Spec7

/-!
# Theorem 8.1(a) (version 2): one-dimensional gaps

Let `Lat T` be finite and `x ⋖ x'` a `1`-cover with eigenvalue `λ`, i.e. `(T - λ) x' ⊆ x`, and let
`y ∈ Lat T` with `x ≤ y` and `x' ≰ y`. We argue with subspaces of `H` and `S = T - λ`.

* Choose `e ∈ x' ∖ x`. Then `x ⊔ ℂe` is closed and `T`-invariant (`S e ∈ x`), so `x' = x ⊔ ℂe` by
  the cover property; and `e ∉ y`, since otherwise `x' ≤ y`.
* For `w ∈ [x, y]`, `w⁺ = w ⊔ ℂe` is closed and invariant, `w⁺ ∩ y = w` (as `e ∉ y`), and
  `w ∨ x' = w⁺`.
* Key step: if `w ∈ [x, y]`, `g ∈ y` and `S g ∈ w`, then `g ∈ w`. Otherwise the spaces
  `w ⊔ ℂ(e + νg)`, `ν ∈ ℂ`, are invariant (`S(e + νg) ∈ w`) and pairwise distinct (their
  intersections with `y` equal `w`), which contradicts the finiteness of `Lat T`.
* No `1`-cover `a ⋖ b` in `[x, y]` has eigenvalue `λ`: a vector `h ∈ b ∖ a` would have `S h ∈ a`.
* Every `M ∈ [x, x' ∨ y]` either lies in `y` or contains a vector `e + g` with `g ∈ y`; in the
  second case `S g ∈ M ∩ y`, so `g ∈ M ∩ y` by the key step, `e ∈ M`, and `M = (M ∩ y)⁺`.
  Hence `[x, x' ∨ y]` consists of the `w` and the `w⁺`, `w ∈ [x, y]`, which gives the order
  isomorphism with `[x, y] × 2`, and `w ⋖ w⁺` is a `1`-cover with eigenvalue `λ`, its gap being
  spanned by `e - P_w e`.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace NecProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Generalities -/

omit [CompleteSpace H] in
theorem mem_sup_span {w : Submodule ℂ H} {v z : H} :
    z ∈ w ⊔ Submodule.span ℂ {v} ↔ ∃ u ∈ w, ∃ t : ℂ, u + t • v = z := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, s, hs, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hs
    exact ⟨u, hu, t, rfl⟩
  · rintro ⟨u, hu, t, rfl⟩
    exact ⟨u, hu, t • v, Submodule.mem_span_singleton.2 ⟨t, rfl⟩, rfl⟩

omit [CompleteSpace H] in
/-- If `w ≤ y` and `v ∉ y`, then `(w ⊔ ℂv) ∩ y = w`. -/
theorem sup_span_inf_eq {w y : Submodule ℂ H} (hwy : w ≤ y) {v : H} (hv : v ∉ y) :
    (w ⊔ Submodule.span ℂ {v}) ⊓ y = w := by
  apply le_antisymm
  · intro z hz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
    obtain ⟨u, hu, t, rfl⟩ := mem_sup_span.1 hz1
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero]
      exact hu
    · exfalso
      apply hv
      have h1 : t • v ∈ y := by
        have e1 : t • v = (u + t • v) - u := by abel
        rw [e1]
        exact y.sub_mem hz2 (hwy hu)
      have h2 := y.smul_mem t⁻¹ h1
      rwa [inv_smul_smul₀ ht] at h2
  · exact le_inf le_sup_left hwy

omit [CompleteSpace H] in
theorem sub_mem_of_mem_Lat {T : H →L[ℂ] H} {M : Submodule ℂ H} (hM : M ∈ Lat T) (μ : ℂ) {v : H}
    (hv : v ∈ M) : T v - μ • v ∈ M :=
  M.sub_mem (hM.2 v hv) (M.smul_mem μ hv)

omit [CompleteSpace H] in
theorem inf_mem_Lat {T : H →L[ℂ] H} {M N : Submodule ℂ H} (hM : M ∈ Lat T) (hN : N ∈ Lat T) :
    M ⊓ N ∈ Lat T := by
  refine ⟨?_, fun z hz => Submodule.mem_inf.2
    ⟨hM.2 z (Submodule.mem_inf.1 hz).1, hN.2 z (Submodule.mem_inf.1 hz).2⟩⟩
  rw [Submodule.coe_inf]
  exact hM.1.inter hN.1

omit [CompleteSpace H] in
/-- `w ⊔ ℂv ∈ Lat T` if `w ∈ Lat T` and `T v ∈ w ⊔ ℂv`. -/
theorem sup_span_mem_Lat {T : H →L[ℂ] H} {w : Submodule ℂ H} (hw : w ∈ Lat T) {v : H}
    (hv : T v ∈ w ⊔ Submodule.span ℂ {v}) : w ⊔ Submodule.span ℂ {v} ∈ Lat T := by
  refine ⟨Submodule.isClosed_sup_finiteDimensional w _ hw.1, fun z hz => ?_⟩
  obtain ⟨u, hu, t, rfl⟩ := mem_sup_span.1 hz
  rw [map_add, map_smul]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hw.2 u hu)) (Submodule.smul_mem _ t hv)

theorem hasOrthogonalProjection_of_isClosed {L : Submodule ℂ H} (hL : IsClosed (L : Set H)) :
    L.HasOrthogonalProjection :=
  have : CompleteSpace L := hL.completeSpace_coe
  inferInstance

/-- The gap of `w ⋖ w ⊔ ℂe` is spanned by `e - P_w e`. -/
theorem finrank_gap {w : Submodule ℂ H} (hw : IsClosed (w : Set H)) {e : H} (hew : e ∉ w) :
    Module.finrank ℂ ↥((w ⊔ Submodule.span ℂ {e}) ⊓ wᗮ) = 1 := by
  have : w.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hw
  have he₁0 : e - w.starProjection e ≠ 0 := by
    intro h
    apply hew
    rw [sub_eq_zero.1 h]
    exact w.starProjection_apply_mem e
  have heq : (w ⊔ Submodule.span ℂ {e}) ⊓ wᗮ = Submodule.span ℂ {e - w.starProjection e} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
      obtain ⟨u, hu, t, rfl⟩ := mem_sup_span.1 hv1
      have h1 : u + t • e - t • (e - w.starProjection e) ∈ w := by
        have e2 : u + t • e - t • (e - w.starProjection e) = u + t • w.starProjection e := by
          rw [smul_sub]
          abel
        rw [e2]
        exact w.add_mem hu (w.smul_mem _ (w.starProjection_apply_mem e))
      have h2 : u + t • e - t • (e - w.starProjection e) ∈ wᗮ :=
        wᗮ.sub_mem hv2 (wᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal (K := w) e))
      have h3 : u + t • e - t • (e - w.starProjection e) = 0 := by
        have h4 := Submodule.mem_inf.2 ⟨h1, h2⟩
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h4
        exact h4
      rw [Submodule.mem_span_singleton]
      exact ⟨t, (sub_eq_zero.1 h3).symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_inf.2 ⟨?_, Submodule.sub_starProjection_mem_orthogonal (K := w) e⟩
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))
        (Submodule.mem_sup_left (w.starProjection_apply_mem e))
  rw [heq]
  exact finrank_span_singleton he₁0

/-! ### The setting of Theorem 8.1(a) -/

section Setting

variable {T : H →L[ℂ] H} {μ : ℂ} {x y : Submodule ℂ H} {e : H}

omit [CompleteSpace H] in
/-- `w ⊔ ℂe ∈ Lat T` for `w ∈ Lat T` containing `x`, as `T e - μ e ∈ x`. -/
theorem plus_mem_Lat (hSe : T e - μ • e ∈ x) {w : Submodule ℂ H} (hw : w ∈ Lat T)
    (hxw : x ≤ w) : w ⊔ Submodule.span ℂ {e} ∈ Lat T := by
  refine sup_span_mem_Lat hw ?_
  rw [← sub_add_cancel (T e) (μ • e)]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hxw hSe))
    (Submodule.mem_sup_right (Submodule.smul_mem _ μ (Submodule.mem_span_singleton_self e)))

omit [CompleteSpace H] in
/-- The key step: if `w ∈ [x, y]`, `g ∈ y` and `(T - μ) g ∈ w`, then `g ∈ w`. -/
theorem key (hfin : (Lat T).Finite) (hSe : T e - μ • e ∈ x) (hey : e ∉ y)
    {w : Submodule ℂ H} (hw : w ∈ Lat T) (hxw : x ≤ w) (hwy : w ≤ y) {g : H} (hg : g ∈ y)
    (hSg : T g - μ • g ∈ w) : g ∈ w := by
  by_contra hgw
  have hvy : ∀ ν : ℂ, e + ν • g ∉ y := fun ν h => hey (by
    have e1 : e = (e + ν • g) - ν • g := by abel
    rw [e1]
    exact y.sub_mem h (y.smul_mem ν hg))
  have hN : ∀ ν : ℂ, w ⊔ Submodule.span ℂ {e + ν • g} ∈ Lat T := fun ν => by
    refine sup_span_mem_Lat hw ?_
    have e1 : T (e + ν • g) = (T e - μ • e) + ν • (T g - μ • g) + μ • (e + ν • g) := by
      rw [map_add, map_smul, smul_sub, smul_add, smul_comm μ ν g]
      abel
    rw [e1]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (hxw hSe))
      (Submodule.mem_sup_left (w.smul_mem ν hSg)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ μ (Submodule.mem_span_singleton_self _)))
  have hinj : Function.Injective (fun ν : ℂ => w ⊔ Submodule.span ℂ {e + ν • g}) := by
    intro ν ν' hνν'
    have hνν'' : w ⊔ Submodule.span ℂ {e + ν • g} = w ⊔ Submodule.span ℂ {e + ν' • g} := hνν'
    by_contra hne
    have h1 : e + ν • g ∈ w ⊔ Submodule.span ℂ {e + ν • g} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have h2 : e + ν' • g ∈ w ⊔ Submodule.span ℂ {e + ν • g} := by
      rw [hνν'']
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have h3 : (ν - ν') • g ∈ (w ⊔ Submodule.span ℂ {e + ν • g}) ⊓ y := by
      refine Submodule.mem_inf.2 ⟨?_, y.smul_mem _ hg⟩
      have e3 : (ν - ν') • g = (e + ν • g) - (e + ν' • g) := by
        rw [sub_smul]
        abel
      rw [e3]
      exact Submodule.sub_mem _ h1 h2
    rw [sup_span_inf_eq hwy (hvy ν)] at h3
    have h4 := w.smul_mem (ν - ν')⁻¹ h3
    rw [inv_smul_smul₀ (sub_ne_zero.2 hne)] at h4
    exact hgw h4
  exact Set.infinite_range_of_injective hinj (hfin.subset (Set.range_subset_iff.2 hN))

omit [CompleteSpace H] in
/-- Every `M ∈ [x, y ⊔ ℂe]` lies in `y` or equals `(M ∩ y) ⊔ ℂe`. -/
theorem classify (hfin : (Lat T).Finite) (hSe : T e - μ • e ∈ x) (hey : e ∉ y) (hy : y ∈ Lat T)
    (hxy : x ≤ y) {M : Submodule ℂ H} (hM : M ∈ Lat T) (hxM : x ≤ M)
    (hMy : M ≤ y ⊔ Submodule.span ℂ {e}) :
    M ≤ y ∨ M = M ⊓ y ⊔ Submodule.span ℂ {e} := by
  by_cases hle : M ≤ y
  · exact Or.inl hle
  right
  obtain ⟨m, hm, hmy⟩ := IsConcreteLE.not_le_iff_exists.1 hle
  obtain ⟨u, hu, t, hut⟩ := mem_sup_span.1 (hMy hm)
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hut
    exact hmy (hut ▸ hu)
  have hg : t⁻¹ • u ∈ y := y.smul_mem _ hu
  have heg : e + t⁻¹ • u ∈ M := by
    have h1 : e + t⁻¹ • u = t⁻¹ • m := by
      rw [← hut, smul_add, inv_smul_smul₀ ht, add_comm]
    rw [h1]
    exact M.smul_mem _ hm
  have hSg : T (t⁻¹ • u) - μ • (t⁻¹ • u) ∈ M ⊓ y := by
    refine Submodule.mem_inf.2 ⟨?_, sub_mem_of_mem_Lat hy μ hg⟩
    have e1 : T (t⁻¹ • u) - μ • (t⁻¹ • u) =
        (T (e + t⁻¹ • u) - μ • (e + t⁻¹ • u)) - (T e - μ • e) := by
      rw [map_add, smul_add]
      abel
    rw [e1]
    exact M.sub_mem (sub_mem_of_mem_Lat hM μ heg) (hxM hSe)
  have hgw : t⁻¹ • u ∈ M ⊓ y :=
    key hfin hSe hey (inf_mem_Lat hM hy) (le_inf hxM hxy) inf_le_right hg hSg
  have heM : e ∈ M := by
    have h1 : e = (e + t⁻¹ • u) - t⁻¹ • u := by abel
    rw [h1]
    exact M.sub_mem heg (Submodule.mem_inf.1 hgw).1
  apply le_antisymm
  · intro m' hm'
    obtain ⟨u', hu', t', rfl⟩ := mem_sup_span.1 (hMy hm')
    have hu'M : u' ∈ M := by
      have h1 : u' = (u' + t' • e) - t' • e := by abel
      rw [h1]
      exact M.sub_mem hm' (M.smul_mem _ heM)
    exact mem_sup_span.2 ⟨u', Submodule.mem_inf.2 ⟨hu'M, hu'⟩, t', rfl⟩
  · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 heM)

end Setting

end NecProof

open NecProof in
/-- **Theorem 8.1(a)** (version 2). -/
theorem thm_nec_a : stmt_thm_nec_a.{u} := by
  intro H _ _ _ T hfin x x' μ hcov y hy hxy hx'y
  obtain ⟨⟨⟨hx, -, hlt, hcover⟩, -⟩, heig⟩ := hcov
  -- the vector `e`
  obtain ⟨e, hex', hex⟩ := IsConcreteLE.exists_of_lt hlt
  have hSe : T e - μ • e ∈ x := heig e hex'
  have hx'eq : x' = x ⊔ Submodule.span ℂ {e} := by
    have hmem : x ⊔ Submodule.span ℂ {e} ∈ Lat T := plus_mem_Lat hSe hx le_rfl
    rcases hcover _ hmem le_sup_left
        (sup_le hlt.le ((Submodule.span_singleton_le_iff_mem _ _).2 hex')) with h | h
    · exfalso
      apply hex
      rw [← h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
    · exact h.symm
  have hey : e ∉ y := fun h => hx'y (by
    rw [hx'eq]
    exact sup_le hxy ((Submodule.span_singleton_le_iff_mem _ _).2 h))
  -- joins
  have hplus : ∀ w ∈ latIcc T x y, latSup w x' = w ⊔ Submodule.span ℂ {e} := fun w hw => by
    unfold latSup
    rw [hx'eq, ← sup_assoc, sup_eq_left.2 hw.2.1]
    exact (plus_mem_Lat hSe hw.1 hw.2.1).1.submodule_topologicalClosure_eq
  have hyplus : latSup x' y = y ⊔ Submodule.span ℂ {e} := by
    have h := hplus y ⟨hy, hxy, le_rfl⟩
    unfold latSup at h ⊢
    rw [sup_comm x' y]
    exact h
  have hinf : ∀ w ∈ latIcc T x y, (w ⊔ Submodule.span ℂ {e}) ⊓ y = w := fun w hw =>
    sup_span_inf_eq hw.2.2 hey
  refine ⟨fun a ha b hb hab => ?_, ?_, fun w hw => ?_⟩
  · -- no `1`-cover with eigenvalue `μ` in `[x, y]`
    obtain ⟨⟨⟨-, -, hablt, -⟩, -⟩, habeig⟩ := hab
    obtain ⟨h, hhb, hha⟩ := IsConcreteLE.exists_of_lt hablt
    exact hha (key hfin hSe hey ha.1 ha.2.1 ha.2.2 (hb.2.2 hhb) (habeig h hhb))
  · -- the order isomorphism
    have hmemF : ∀ w ∈ latIcc T x y, w ∈ latIcc T x (latSup x' y) := fun w hw =>
      ⟨hw.1, hw.2.1, hw.2.2.trans (by rw [hyplus]; exact le_sup_left)⟩
    have hmemT : ∀ w ∈ latIcc T x y, latSup w x' ∈ latIcc T x (latSup x' y) := fun w hw => by
      rw [hplus w hw, hyplus]
      exact ⟨plus_mem_Lat hSe hw.1 hw.2.1, hw.2.1.trans le_sup_left, sup_le_sup_right hw.2.2 _⟩
    let f : ↥(latIcc T x y) × Bool → ↥(latIcc T x (latSup x' y))
      | (w, false) => ⟨w, hmemF w w.2⟩
      | (w, true) => ⟨latSup w x', hmemT w w.2⟩
    have hf : ∀ p q, f p ≤ f q ↔ p ≤ q := by
      rintro ⟨w, _ | _⟩ ⟨w', _ | _⟩
      · show (w : Submodule ℂ H) ≤ w' ↔ _
        rw [Prod.mk_le_mk]
        exact ⟨fun h => ⟨h, le_rfl⟩, fun h => h.1⟩
      · show (w : Submodule ℂ H) ≤ latSup w' x' ↔ _
        rw [Prod.mk_le_mk, hplus w' w'.2]
        constructor
        · intro h
          refine ⟨?_, Bool.false_le _⟩
          show (w : Submodule ℂ H) ≤ w'
          rw [← hinf w' w'.2]
          exact le_inf h w.2.2.2
        · intro h
          exact (show (w : Submodule ℂ H) ≤ w' from h.1).trans le_sup_left
      · show latSup (w : Submodule ℂ H) x' ≤ w' ↔ _
        rw [Prod.mk_le_mk, hplus w w.2]
        constructor
        · intro h
          exfalso
          exact hey (w'.2.2.2 (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))))
        · intro h
          exact absurd h.2 (by decide)
      · show latSup (w : Submodule ℂ H) x' ≤ latSup w' x' ↔ _
        rw [Prod.mk_le_mk, hplus w w.2, hplus w' w'.2]
        constructor
        · intro h
          refine ⟨?_, le_rfl⟩
          show (w : Submodule ℂ H) ≤ w'
          rw [← hinf w w.2, ← hinf w' w'.2]
          exact inf_le_inf_right y h
        · intro h
          exact sup_le_sup_right h.1 _
    have hsurj : Function.Surjective f := by
      rintro ⟨M, hMLat, hxM, hMy⟩
      have hMy' : M ≤ y ⊔ Submodule.span ℂ {e} := by
        rw [← hyplus]
        exact hMy
      rcases classify hfin hSe hey hy hxy hMLat hxM hMy' with h | h
      · exact ⟨(⟨M, hMLat, hxM, h⟩, false), rfl⟩
      · have hw : M ⊓ y ∈ latIcc T x y := ⟨inf_mem_Lat hMLat hy, le_inf hxM hxy, inf_le_right⟩
        refine ⟨(⟨M ⊓ y, hw⟩, true), ?_⟩
        apply Subtype.ext
        show latSup (M ⊓ y) x' = M
        rw [hplus _ hw]
        exact h.symm
    exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hsurj, fun w => ⟨rfl, rfl⟩⟩
  · -- `w ⋖ w ∨ x'` is a `1`-cover with eigenvalue `μ`
    rw [hplus w hw]
    have hwplus := plus_mem_Lat hSe hw.1 hw.2.1
    have hew : e ∉ w := fun h => hey (hw.2.2 h)
    refine ⟨⟨⟨hw.1, hwplus, ?_, ?_⟩, finrank_gap hw.1.1 hew⟩, ?_⟩
    · refine lt_of_le_of_ne le_sup_left fun h => hew ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
    · intro L hL hwL hLw
      have hLy : L ≤ y ⊔ Submodule.span ℂ {e} := hLw.trans (sup_le_sup_right hw.2.2 _)
      rcases classify hfin hSe hey hy hxy hL (hw.2.1.trans hwL) hLy with h | h
      · left
        refine le_antisymm ?_ hwL
        calc L ≤ (w ⊔ Submodule.span ℂ {e}) ⊓ y := le_inf hLw h
          _ = w := hinf w hw
      · right
        have hLy' : L ⊓ y = w := by
          apply le_antisymm
          · calc L ⊓ y ≤ (w ⊔ Submodule.span ℂ {e}) ⊓ y := inf_le_inf_right y hLw
              _ = w := hinf w hw
          · exact le_inf hwL hw.2.2
        rw [h, hLy']
    · intro v hv
      obtain ⟨u, hu, t, rfl⟩ := mem_sup_span.1 hv
      have e1 : T (u + t • e) - μ • (u + t • e) = (T u - μ • u) + t • (T e - μ • e) := by
        rw [map_add, map_smul, smul_add, smul_sub, smul_comm μ t e]
        abel
      rw [e1]
      exact (w : Submodule ℂ H).add_mem (sub_mem_of_mem_Lat hw.1 μ hu)
        ((w : Submodule ℂ H).smul_mem t (hw.2.1 hSe))

end ISP
