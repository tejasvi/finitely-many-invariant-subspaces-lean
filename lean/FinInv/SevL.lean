import FinInv.SevK0

/-!
# Theorem 6.1 (b) in full: the module isomorphism `𝓛(m, U')/𝓛(m, U) ≅ U'/U`

Let `L ≤ L'` in `Lat S` (`S = T|_𝓡`) have the same first coordinate `m`, with `φ L = (m, i)`, `φ L' = (m, i')`, and
`d_μ = i'_μ − i_μ`. For every `μ ∈ Λ`, `L_μ ⊆ L'_μ` in `Lat Sh_μ` (`L_μ = π_μ L + 𝒳_{μ,m}`) have the first
coordinate `m` and the second coordinates `i_μ ≤ i'_μ`, so the Jordan condition (`JordanAt`) gives `h_μ ∈ L'_μ`
whose powers `Sh_μ^a h_μ`, `a < d_μ`, form a basis of `L'_μ / L_μ`, with `Sh_μ^{d_μ} h_μ ∈ L_μ`.

Write `h_μ ≡ π_μ y_μ` modulo `𝒳_{μ,m}` with `y_μ ∈ L'`, and put `g_μ = e_μ(S) y_μ ∈ L'`. Since
`e_μ ≡ 1 (mod (z − μ)^r)` and `(z − ν)^r ∣ e_μ` for `ν ≠ μ`, the coordinates of `(S − μ)^a g_μ` are
`π_μ ≡ Sh_μ^a h_μ` and `π_ν ∈ 𝒳_{ν,m}` (`ν ≠ μ`) modulo `𝒳` (`coord_self`, `coord_ne`). An element of `𝒴_m` whose
coordinates lie in the `L_ν` belongs to `L` (`mem_of_coordsL`); this gives the three generator conditions:
`L' ⊆ L + Σ_μ span {(S − μ)^a g_μ}`, `(S − μ)^{d_μ} g_μ ∈ L`, and linear independence modulo `L`.
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

section Coord

variable (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r)

lemma Xe_le_Lmu (L : Submodule ℂ ↥(CombR E)) (μ : D.Λ) (m : D.M) : Xe (E μ) m ≤ Lmu E L μ m := le_sup_right

lemma πC_mem_Lmu {L : Submodule ℂ ↥(CombR E)} {y : ↥(CombR E)} (hy : y ∈ L) (μ : D.Λ) (m : D.M) :
    πC E μ y ∈ Lmu E L μ m :=
  Submodule.mem_sup_left ⟨y, hy, rfl⟩

lemma exists_lift_coord {L : Submodule ℂ ↥(CombR E)} {μ : D.Λ} {m : D.M} {w : (E μ).R}
    (h : w ∈ Lmu E L μ m) : ∃ l ∈ L, w - πC E μ l ∈ Xe (E μ) m := by
  obtain ⟨a, ⟨l, hl, rfl⟩, b, hb', hab⟩ := Submodule.mem_sup.1 h
  refine ⟨l, hl, ?_⟩
  rw [← hab]
  simpa using hb'

lemma sub_pow_eq_aeval (μ : ℂ) (a : ℕ) :
    (SC E - μ • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^ a = aeval (SC E) ((X - C μ) ^ a) := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

lemma sub_pow_aeval_apply (μ : ℂ) (a : ℕ) (p : ℂ[X]) (y : ↥(CombR E)) :
    ((SC E - μ • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^ a) (aeval (SC E) p y) =
      aeval (SC E) ((X - C μ) ^ a * p) y := by
  rw [sub_pow_eq_aeval, map_mul, mul_apply_eq_comp]

lemma shpow_eq_aeval (μ : D.Λ) (a : ℕ) (x : (E μ).R) :
    ((E μ).Sh ^ a) x = aeval (Sf (E μ)) ((X - C μ.1) ^ a) x := by
  rw [map_pow, aeval_X_sub_C_Sf]

lemma shpow_mem_Xe (hb : GPBase T Hm) (μ : D.Λ) (a : ℕ) {m : D.M} {x : (E μ).R} (hx : x ∈ Xe (E μ) m) :
    ((E μ).Sh ^ a) x ∈ Xe (E μ) m := by
  rw [shpow_eq_aeval]
  exact aeval_mem_of_lat (E μ) (Xe_mem_lat (E μ) hb m) _ hx

variable {e : D.Λ → ℂ[X]}

/-- For `ν ≠ μ`, `π_ν ((S − μ)^a e_μ(S) y) ∈ 𝒳_{ν,m}`. -/
lemma coord_ne (hb : GPBase T Hm) (he : CRTHyp D r e) {m : D.M} {y : ↥(CombR E)} (hy : y ∈ YC E m)
    {μ ν : D.Λ} (hne : ν ≠ μ) (a : ℕ) :
    πC E ν (((SC E - μ.1 • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^ a) (aeval (SC E) (e μ) y)) ∈ Xe (E ν) m := by
  rw [sub_pow_aeval_apply, πC_aeval]
  exact aeval_Ye_Xe (E ν) hb (dvd_mul_of_dvd_right (he.1 μ ν hne) _) (πC_mem_Ye E hy ν)

/-- `π_μ ((S − μ)^a e_μ(S) y) ≡ Sh_μ^a π_μ y` modulo `𝒳_{μ,m}`. -/
lemma coord_self (hb : GPBase T Hm) (he : CRTHyp D r e) {m : D.M} {y : ↥(CombR E)} (hy : y ∈ YC E m)
    (μ : D.Λ) (a : ℕ) :
    πC E μ (((SC E - μ.1 • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^ a) (aeval (SC E) (e μ) y)) -
      ((E μ).Sh ^ a) (πC E μ y) ∈ Xe (E μ) m := by
  have h2 : aeval (Sf (E μ)) ((X - C μ.1) ^ a * e μ) (πC E μ y) -
      aeval (Sf (E μ)) ((X - C μ.1) ^ a) (πC E μ y) =
      aeval (Sf (E μ)) ((X - C μ.1) ^ a * (e μ - 1)) (πC E μ y) := by
    rw [mul_sub, mul_one, map_sub, sub_apply]
  rw [sub_pow_aeval_apply, πC_aeval, shpow_eq_aeval, h2]
  exact aeval_Ye_Xe (E μ) hb (dvd_mul_of_dvd_right (he.2 μ) _) (πC_mem_Ye E hy μ)

end Coord

section Combo

variable (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r)

/-- `G_{μ,a} = (S − μ)^a e_μ(S) y_μ`, in polynomial form. -/
noncomputable def Gv (e : D.Λ → ℂ[X]) (yL : D.Λ → ↥(CombR E)) (μ : D.Λ) (a : ℕ) : ↥(CombR E) :=
  aeval (SC E) ((X - C μ.1) ^ a * e μ) (yL μ)

variable {e : D.Λ → ℂ[X]}

lemma Gv_mem {yL : D.Λ → ↥(CombR E)} {L : Submodule ℂ ↥(CombR E)} (hLat : ∀ y ∈ L, SC E y ∈ L)
    (hyL : ∀ μ, yL μ ∈ L) (μ : D.Λ) (a : ℕ) : Gv E e yL μ a ∈ L :=
  aeval_mem_latC E hLat _ (hyL μ)

lemma Gv_eq (yL : D.Λ → ↥(CombR E)) (μ : D.Λ) (a : ℕ) :
    ((SC E - μ.1 • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^ a) (aeval (SC E) (e μ) (yL μ)) = Gv E e yL μ a :=
  sub_pow_aeval_apply E μ.1 a (e μ) (yL μ)

variable (hb : GPBase T Hm) (he : CRTHyp D r e) {m : D.M} {yL : D.Λ → ↥(CombR E)}
  (hyY : ∀ μ, yL μ ∈ YC E m) {h : ∀ μ : D.Λ, (E μ).R} (hyh : ∀ μ, h μ - πC E μ (yL μ) ∈ Xe (E μ) m)
include hb he hyY

lemma Gv_ne {μ ν : D.Λ} (hne : ν ≠ μ) (a : ℕ) : πC E ν (Gv E e yL μ a) ∈ Xe (E ν) m := by
  have h1 := coord_ne E hb he (hyY μ) hne a
  rwa [Gv_eq] at h1

include hyh in
lemma Gv_self (μ : D.Λ) (a : ℕ) : πC E μ (Gv E e yL μ a) - ((E μ).Sh ^ a) (h μ) ∈ Xe (E μ) m := by
  have h1 := coord_self E hb he (hyY μ) μ a
  rw [Gv_eq] at h1
  have e1 : πC E μ (Gv E e yL μ a) - ((E μ).Sh ^ a) (h μ) =
      (πC E μ (Gv E e yL μ a) - ((E μ).Sh ^ a) (πC E μ (yL μ))) -
        ((E μ).Sh ^ a) (h μ - πC E μ (yL μ)) := by
    rw [map_sub]
    abel
  rw [e1]
  exact Submodule.sub_mem _ h1 (shpow_mem_Xe E hb μ a (hyh μ))

include hyh in
/-- The coordinate `ν` of `Σ_μ Σ_a c_{μ,a} G_{μ,a}` is `Σ_a c_{ν,a} Sh_ν^a h_ν` modulo `𝒳_{ν,m}`. -/
lemma Gv_comb {n : D.Λ → ℕ} (c : ∀ μ : D.Λ, Fin (n μ) → ℂ) (ν : D.Λ) :
    πC E ν (∑ μ, ∑ a, c μ a • Gv E e yL μ (a : ℕ)) - ∑ a, c ν a • ((E ν).Sh ^ (a : ℕ)) (h ν) ∈
      Xe (E ν) m := by
  have hX : ∀ μ ∈ Finset.univ.erase ν, πC E ν (∑ a, c μ a • Gv E e yL μ (a : ℕ)) ∈ Xe (E ν) m :=
    fun μ hμ => by
      rw [map_sum]
      exact Submodule.sum_mem _ fun a _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Gv_ne E hb he hyY (Finset.ne_of_mem_erase hμ).symm a)
  have hY : πC E ν (∑ a, c ν a • Gv E e yL ν (a : ℕ)) - ∑ a, c ν a • ((E ν).Sh ^ (a : ℕ)) (h ν) ∈
      Xe (E ν) m := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun a _ => by
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ (Gv_self E hb he hyY hyh ν a)
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ν), add_sub_right_comm]
  exact Submodule.add_mem _ hY (Submodule.sum_mem _ hX)

end Combo

section Module

variable (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r) [CompleteSpace H] (hL : LiftHyp E) (hb : GPBase T Hm)
  {e : D.Λ → ℂ[X]} (he : CRTHyp D r e)

/-- `d_μ = i'_μ − i_μ`. -/
noncomputable abbrev dJ (L L' : ↥(LatC E)) (μ : D.Λ) : ℕ :=
  (phiIso E hL hb he L').val.2 μ - (phiIso E hL hb he L).val.2 μ

/-- The Jordan generators `h_μ ∈ L'_μ` and their lifts `y_μ ∈ L'`. -/
lemma exists_jordan_data (hJ : ∀ μ : D.Λ, JordanAt (E μ)) {L L' : ↥(LatC E)} (hLL' : L ≤ L')
    (hm : mOf E hL hb L = mOf E hL hb L') :
    ∃ (h : ∀ μ : D.Λ, (E μ).R) (yL : D.Λ → ↥(CombR E)),
      (∀ μ, yL μ ∈ L'.val) ∧ (∀ μ, h μ - πC E μ (yL μ) ∈ Xe (E μ) (mOf E hL hb L)) ∧
      (∀ μ, Lmu E L'.val μ (mOf E hL hb L) ≤ Lmu E L.val μ (mOf E hL hb L) ⊔
        Submodule.span ℂ (Set.range fun a : Fin (dJ E hL hb he L L' μ) => ((E μ).Sh ^ (a : ℕ)) (h μ))) ∧
      (∀ μ, ((E μ).Sh ^ dJ E hL hb he L L' μ) (h μ) ∈ Lmu E L.val μ (mOf E hL hb L)) ∧
      ∀ μ, ∀ coef : Fin (dJ E hL hb he L L' μ) → ℂ,
        ∑ a, coef a • ((E μ).Sh ^ (a : ℕ)) (h μ) ∈ Lmu E L.val μ (mOf E hL hb L) → coef = 0 := by
  have hAB : ∀ μ, LmuL E hL hb L μ ≤ LmuL E hL hb L' μ := (LmuL_mono E hL hb hLL').2
  have hfst : ∀ μ, ((E μ).φ (LmuL E hL hb L μ)).val.1 = ((E μ).φ (LmuL E hL hb L' μ)).val.1 := fun μ => by
    rw [fst_phi_LmuL, fst_phi_LmuL, hm]
  choose h hhB hspan hnil hind using fun μ => hJ μ _ _ (hAB μ) (hfst μ)
  have hhB' : ∀ μ, h μ ∈ Lmu E L'.val μ (mOf E hL hb L') := hhB
  choose yL hyL hyh using fun μ => exists_lift_coord E (hhB' μ)
  refine ⟨h, yL, hyL, fun μ => ?_, fun μ => ?_, hnil, hind⟩
  · rw [hm]
    exact hyh μ
  · have h1 : Lmu E L'.val μ (mOf E hL hb L') ≤ _ := hspan μ
    rwa [← hm] at h1

/-- `(S − μ)^{d_μ} g_μ ∈ L`. -/
lemma nil_part {L L' : ↥(LatC E)} (hm : mOf E hL hb L = mOf E hL hb L') {h : ∀ μ : D.Λ, (E μ).R}
    {yL : D.Λ → ↥(CombR E)} (hyL : ∀ μ, yL μ ∈ L'.val) (hyY : ∀ μ, yL μ ∈ YC E (mOf E hL hb L))
    (hyh : ∀ μ, h μ - πC E μ (yL μ) ∈ Xe (E μ) (mOf E hL hb L))
    (hnil : ∀ μ, ((E μ).Sh ^ dJ E hL hb he L L' μ) (h μ) ∈ Lmu E L.val μ (mOf E hL hb L)) (μ : D.Λ) :
    Gv E e yL μ (dJ E hL hb he L L' μ) ∈ (L : Submodule ℂ ↥(CombR E)) := by
  have hY : Gv E e yL μ (dJ E hL hb he L L' μ) ∈ YC E (mOf E hL hb L) := by
    rw [hm]
    exact (mOf_spec E hL hb L').2 (Gv_mem E L'.2.2 hyL μ _)
  refine mem_of_coordsL E hL hb he L hY fun ν => ?_
  by_cases hνμ : ν = μ
  · rw [hνμ]
    have h3 := Submodule.add_mem _ (Xe_le_Lmu E L.val μ _ (Gv_self E hb he hyY hyh μ (dJ E hL hb he L L' μ)))
      (hnil μ)
    rwa [sub_add_cancel] at h3
  · exact Xe_le_Lmu E L.val ν _ (Gv_ne E hb he hyY hνμ _)

/-- The `(S − μ)^a g_μ`, `a < d_μ`, are linearly independent modulo `L`. -/
lemma indep_part {L L' : ↥(LatC E)} {h : ∀ μ : D.Λ, (E μ).R} {yL : D.Λ → ↥(CombR E)}
    (hyY : ∀ μ, yL μ ∈ YC E (mOf E hL hb L)) (hyh : ∀ μ, h μ - πC E μ (yL μ) ∈ Xe (E μ) (mOf E hL hb L))
    (hind : ∀ μ, ∀ coef : Fin (dJ E hL hb he L L' μ) → ℂ,
      ∑ a, coef a • ((E μ).Sh ^ (a : ℕ)) (h μ) ∈ Lmu E L.val μ (mOf E hL hb L) → coef = 0)
    (coef : ∀ μ : D.Λ, Fin (dJ E hL hb he L L' μ) → ℂ)
    (hcoef : (∑ μ, ∑ a, coef μ a • Gv E e yL μ (a : ℕ)) ∈ (L : Submodule ℂ ↥(CombR E))) : coef = 0 := by
  funext ν
  apply hind ν (coef ν)
  have h2 := Submodule.sub_mem _ (πC_mem_Lmu E hcoef ν (mOf E hL hb L))
    (Xe_le_Lmu E L.val ν _ (Gv_comb E hb he hyY hyh coef ν))
  rwa [sub_sub_cancel] at h2

/-- `L' ⊆ L + Σ_μ span {(S − μ)^a g_μ : a < d_μ}`. -/
lemma span_part {L L' : ↥(LatC E)} (hm : mOf E hL hb L = mOf E hL hb L') {h : ∀ μ : D.Λ, (E μ).R}
    {yL : D.Λ → ↥(CombR E)} (hyL : ∀ μ, yL μ ∈ L'.val) (hyY : ∀ μ, yL μ ∈ YC E (mOf E hL hb L))
    (hyh : ∀ μ, h μ - πC E μ (yL μ) ∈ Xe (E μ) (mOf E hL hb L))
    (hspan : ∀ μ, Lmu E L'.val μ (mOf E hL hb L) ≤ Lmu E L.val μ (mOf E hL hb L) ⊔
      Submodule.span ℂ (Set.range fun a : Fin (dJ E hL hb he L L' μ) => ((E μ).Sh ^ (a : ℕ)) (h μ))) :
    (L' : Submodule ℂ ↥(CombR E)) ≤ (L : Submodule ℂ ↥(CombR E)) ⊔
      ⨆ μ : D.Λ, Submodule.span ℂ (Set.range fun a : Fin (dJ E hL hb he L L' μ) => Gv E e yL μ (a : ℕ)) := by
  intro z hz
  have hzY : z ∈ YC E (mOf E hL hb L) := by
    rw [hm]
    exact (mOf_spec E hL hb L').2 hz
  have hcoord : ∀ μ, ∃ w ∈ Lmu E L.val μ (mOf E hL hb L), ∃ c : Fin (dJ E hL hb he L L' μ) → ℂ,
      πC E μ z = w + ∑ a, c a • ((E μ).Sh ^ (a : ℕ)) (h μ) := fun μ => by
    obtain ⟨w, hw, t, ht, hwt⟩ := Submodule.mem_sup.1 (hspan μ (πC_mem_Lmu E hz μ _))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ht
    exact ⟨w, hw, c, hwt.symm⟩
  choose w hw c hc using hcoord
  have hGY : ∀ (μ : D.Λ) (a : ℕ), Gv E e yL μ a ∈ YC E (mOf E hL hb L) := fun μ a => by
    rw [hm]
    exact (mOf_spec E hL hb L').2 (Gv_mem E L'.2.2 hyL μ a)
  have hrest : z - ∑ μ, ∑ a, c μ a • Gv E e yL μ (a : ℕ) ∈ L.val := by
    refine mem_of_coordsL E hL hb he L ((YC E _).sub_mem hzY (Submodule.sum_mem _ fun μ _ =>
      Submodule.sum_mem _ fun a _ => (YC E _).smul_mem _ (hGY μ a))) fun ν => ?_
    have e3 : πC E ν (z - ∑ μ, ∑ a, c μ a • Gv E e yL μ (a : ℕ)) =
        w ν - (πC E ν (∑ μ, ∑ a, c μ a • Gv E e yL μ (a : ℕ)) -
          ∑ a, c ν a • ((E ν).Sh ^ (a : ℕ)) (h ν)) := by
      rw [map_sub, hc ν]
      abel
    rw [e3]
    exact Submodule.sub_mem _ (hw ν) (Xe_le_Lmu E _ ν _ (Gv_comb E hb he hyY hyh c ν))
  rw [← sub_add_cancel z (∑ μ, ∑ a, c μ a • Gv E e yL μ (a : ℕ))]
  refine Submodule.add_mem_sup hrest (Submodule.sum_mem _ fun μ _ => Submodule.sum_mem _ fun a _ => ?_)
  exact Submodule.mem_iSup_of_mem μ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- **Theorem 6.1 (b)**, the module isomorphism: for `L ≤ L'` in `Lat S` with the same first coordinate, generators
`g_μ ∈ L'` give `L'/L ≅ ⊕_μ ℂ[z]/((z − μ)^{i'_μ − i_μ})`, with `z` acting as `S`. -/
theorem module_clause (hJ : ∀ μ : D.Λ, JordanAt (E μ)) {L L' : ↥(LatC E)} (hLL' : L ≤ L')
    (hm : mOf E hL hb L = mOf E hL hb L') :
    ∃ g : D.Λ → ↥(CombR E), (∀ μ, g μ ∈ (L' : Submodule ℂ ↥(CombR E))) ∧
      (L' : Submodule ℂ ↥(CombR E)) ≤ (L : Submodule ℂ ↥(CombR E)) ⊔
        ⨆ μ : D.Λ, Submodule.span ℂ (Set.range fun a : Fin ((phiIso E hL hb he L').val.2 μ -
            (phiIso E hL hb he L).val.2 μ) =>
          ((SC E - μ.1 • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^ (a : ℕ)) (g μ)) ∧
      (∀ μ : D.Λ, ((SC E - μ.1 • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^
          ((phiIso E hL hb he L').val.2 μ - (phiIso E hL hb he L).val.2 μ)) (g μ) ∈
        (L : Submodule ℂ ↥(CombR E))) ∧
      ∀ coef : ∀ μ : D.Λ, Fin ((phiIso E hL hb he L').val.2 μ - (phiIso E hL hb he L).val.2 μ) → ℂ,
        (∑ μ, ∑ a, coef μ a • ((SC E - μ.1 • (1 : ↥(CombR E) →L[ℂ] ↥(CombR E))) ^ (a : ℕ)) (g μ)) ∈
          (L : Submodule ℂ ↥(CombR E)) → coef = 0 := by
  obtain ⟨h, yL, hyL, hyh, hspan, hnil, hind⟩ := exists_jordan_data E hL hb he hJ hLL' hm
  have hyY : ∀ μ, yL μ ∈ YC E (mOf E hL hb L) := fun μ => by
    rw [hm]
    exact (mOf_spec E hL hb L').2 (hyL μ)
  refine ⟨fun μ => aeval (SC E) (e μ) (yL μ), fun μ => aeval_mem_latC E L'.2.2 _ (hyL μ), ?_, ?_, ?_⟩
  · simp only [Gv_eq]
    exact span_part E hL hb he hm hyL hyY hyh hspan
  · intro μ
    simp only [Gv_eq]
    exact nil_part E hL hb he hm hyL hyY hyh hnil μ
  · intro coef hcoef
    simp only [Gv_eq] at hcoef
    exact indep_part E hL hb he hyY hyh hind coef hcoef

end Module

end Sev
end FinInv
