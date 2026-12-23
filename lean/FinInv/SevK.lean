import FinInv.SevK0

/-!
# Theorem 6.1 (b) in full: the Jordan condition for one eigenvalue

For the output `E` of Theorem 5.3 for `T − μ`, let `B_t = φ⁻¹(m, t)` (`Bt`, `t ≤ k_μ(m)`). The `B_t` increase with
`t`, and `Sh B_{t+1} ⊆ B_t` (`sh_Bt`, from `sh_le_of_step`). If `Sh v ∈ B_t`, then `B_t + ℂ v` is closed and invariant
(`lineLat`), so it is some `B_{t'}` (`up_of_line`). And if `B_t ⊂ C ⊆ B_t + ℂ v`, then `v ∈ C` (`no_mid`).

`jordanAt`: for `A = B_j ≤ B = B_{j'}`, choose `h ∈ B_{j'} ∖ B_{j'−1}`. Then `Sh^a h ∈ B_{j'−a} ∖ B_{j'−a−1}` for
`a < d = j' − j`, so `B ⊆ A + span {Sh^a h : a < d}`, `Sh^d h ∈ A`, and the `Sh^a h` are linearly independent
modulo `A` (the least `a` with a nonzero coefficient would give `Sh^a h ∈ B_{j'−a−1}`).
-/

namespace FinInv
namespace Sev

open ISP

universe u

section NoMid

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- If `A ⊂ C ⊆ A + ℂ v`, then `v ∈ C`. -/
lemma no_mid {A C : Submodule ℂ E} {v : E} (hAC : A < C) (hC : C ≤ A ⊔ ℂ ∙ v) : v ∈ C := by
  obtain ⟨x, hxC, hxA⟩ := IsConcreteLE.exists_of_lt hAC
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hC hxC)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hc : c ≠ 0 := by
    rintro rfl
    apply hxA
    simpa using hy
  have h1 : c • v = (y + c • v) - y := by abel
  have h2 : c • v ∈ C := by
    rw [h1]
    exact C.sub_mem hxC (hAC.le hy)
  have h3 := C.smul_mem c⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3

end NoMid

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

section Jordan

variable {μ : ℂ} (Eμ : EigData T D Hm μ r)

/-- `B_t = φ⁻¹(m, t)` (with `t` cut off at `k_μ(m)`). -/
noncomputable def Bt (m : D.M) (t : ℕ) : ↥(Lat Eμ.Sh) :=
  Eμ.φ.symm ⟨(m, min t (D.k μ m)), min_le_right _ _⟩

lemma phi_Bt (m : D.M) (t : ℕ) : Eμ.φ (Bt Eμ m t) = ⟨(m, min t (D.k μ m)), min_le_right _ _⟩ :=
  Equiv.apply_symm_apply _ _

lemma fst_Bt (m : D.M) (t : ℕ) : (Eμ.φ (Bt Eμ m t)).val.1 = m := by
  rw [phi_Bt]

lemma snd_Bt {m : D.M} {t : ℕ} (ht : t ≤ D.k μ m) : (Eμ.φ (Bt Eμ m t)).val.2 = t := by
  rw [phi_Bt]
  exact min_eq_left ht

lemma fst_between {A W B : ↥(Lat Eμ.Sh)} (hAW : A ≤ W) (hWB : W ≤ B)
    (hf : (Eμ.φ A).val.1 = (Eμ.φ B).val.1) : (Eμ.φ W).val.1 = (Eμ.φ A).val.1 := by
  obtain ⟨h1, -⟩ := (Eμ.φ_le A W).1 hAW
  obtain ⟨h3, -⟩ := (Eμ.φ_le W B).1 hWB
  exact le_antisymm (h3.trans_eq hf.symm) h1

/-- If `Sh v ∈ A`, then `A + ℂ v ∈ Lat Sh`. -/
lemma lineLat {A : ↥(Lat Eμ.Sh)} {v : Eμ.R} (hv : Eμ.Sh v ∈ A.val) : A.val ⊔ ℂ ∙ v ∈ Lat Eμ.Sh := by
  refine ⟨Submodule.isClosed_sup_finiteDimensional _ _ A.2.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb'
  rw [map_add, map_smul]
  exact Submodule.mem_sup_left (A.val.add_mem (A.2.2 a ha) (A.val.smul_mem c hv))

lemma Bt_ne {m : D.M} {t : ℕ} (ht : t + 1 ≤ D.k μ m) : (Bt Eμ m t).val ≠ (Bt Eμ m (t + 1)).val := by
  intro h
  have h2 := congrArg (fun W => (Eμ.φ W).val.2) (Subtype.ext h : Bt Eμ m t = Bt Eμ m (t + 1))
  simp only [snd_Bt Eμ (show t ≤ D.k μ m by omega), snd_Bt Eμ ht] at h2
  omega

variable (hk : ∀ a, D.κ μ a a = 0)
include hk

lemma le_of_snd_le {W W' : ↥(Lat Eμ.Sh)} (hf : (Eμ.φ W).val.1 = (Eμ.φ W').val.1)
    (hs : (Eμ.φ W).val.2 ≤ (Eμ.φ W').val.2) : W ≤ W' := by
  have hk' : ∀ a, (gapDatumOf D μ).κ a a = 0 := hk
  refine (Eμ.φ_le W W').2 ⟨hf.le, ?_⟩
  rw [hf, hk', zero_add]
  exact hs

lemma snd_le_of_le {W W' : ↥(Lat Eμ.Sh)} (hf : (Eμ.φ W).val.1 = (Eμ.φ W').val.1) (h : W ≤ W') :
    (Eμ.φ W).val.2 ≤ (Eμ.φ W').val.2 := by
  have hk' : ∀ a, (gapDatumOf D μ).κ a a = 0 := hk
  obtain ⟨-, h2⟩ := (Eμ.φ_le W W').1 h
  rw [hf, hk', zero_add] at h2
  exact h2

lemma Bt_mono {m : D.M} {s t : ℕ} (hst : s ≤ t) : Bt Eμ m s ≤ Bt Eμ m t :=
  le_of_snd_le Eμ hk (by rw [fst_Bt, fst_Bt]) (by
    rw [phi_Bt, phi_Bt]
    show min s (D.k μ m) ≤ min t (D.k μ m)
    omega)

lemma sh_Bt (hb : GPBase T Hm) {m : D.M} {t : ℕ} (ht : t + 1 ≤ D.k μ m) {x : Eμ.R}
    (hx : x ∈ (Bt Eμ m (t + 1)).val) : Eμ.Sh x ∈ (Bt Eμ m t).val :=
  sh_le_of_step Eμ hb hk (Bt_mono Eμ hk (Nat.le_add_right t 1)) (by rw [fst_Bt, fst_Bt])
    (by rw [snd_Bt Eμ ht, snd_Bt Eμ (show t ≤ D.k μ m by omega)]) x hx

/-- If `Sh v ∈ B_t`, `v ∈ B_u` and `v ∉ B_s` (`t ≤ s < u`), then `B_{s+1} ⊆ B_t + ℂ v`. -/
lemma up_of_line {m : D.M} {t u s : ℕ} (hts : t ≤ s) (hsu : s + 1 ≤ u) (hu : u ≤ D.k μ m) {v : Eμ.R}
    (hv : Eμ.Sh v ∈ (Bt Eμ m t).val) (hvu : v ∈ (Bt Eμ m u).val) (hvs : v ∉ (Bt Eμ m s).val) :
    (Bt Eμ m (s + 1)).val ≤ (Bt Eμ m t).val ⊔ ℂ ∙ v := by
  obtain ⟨W, hW⟩ : ∃ W : ↥(Lat Eμ.Sh), W.val = (Bt Eμ m t).val ⊔ ℂ ∙ v := ⟨⟨_, lineLat Eμ hv⟩, rfl⟩
  have h1 : Bt Eμ m t ≤ W := show (Bt Eμ m t).val ≤ W.val by
    rw [hW]
    exact le_sup_left
  have h2 : W ≤ Bt Eμ m u := show W.val ≤ (Bt Eμ m u).val by
    rw [hW]
    exact sup_le (Bt_mono Eμ hk (by omega)) ((Submodule.span_singleton_le_iff_mem _ _).2 hvu)
  have hfW : (Eμ.φ W).val.1 = m := by
    rw [fst_between Eμ h1 h2 (by rw [fst_Bt, fst_Bt]), fst_Bt]
  have hvW : v ∈ W.val := by
    rw [hW]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  by_cases hs : (Eμ.φ W).val.2 ≤ s
  · exfalso
    have h3 : W ≤ Bt Eμ m s :=
      le_of_snd_le Eμ hk (by rw [hfW, fst_Bt]) (by rw [snd_Bt Eμ (show s ≤ D.k μ m by omega)]; exact hs)
    exact hvs (h3 hvW)
  · have h3 : Bt Eμ m (s + 1) ≤ W :=
      le_of_snd_le Eμ hk (by rw [hfW, fst_Bt]) (by rw [snd_Bt Eμ (show s + 1 ≤ D.k μ m by omega)]; omega)
    rw [← hW]
    exact h3

/-- **The Jordan condition**: for `A ≤ B` in `Lat Sh` with the same first coordinate, `B / A` is `Sh`-cyclic with the
basis `Sh^a h`, `a < (φ B).2 − (φ A).2`. -/
theorem jordanAt (hb : GPBase T Hm) : JordanAt Eμ := by
  classical
  intro A B hAB hfAB
  obtain ⟨m, hm⟩ : ∃ m : D.M, (Eμ.φ A).val.1 = m := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, (Eμ.φ A).val.2 = j := ⟨_, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j', (Eμ.φ B).val.2 = j' := ⟨_, rfl⟩
  have hjj : j ≤ j' := by
    rw [← hj, ← hj']
    exact snd_le_of_le Eμ hk hfAB hAB
  have hjk : j' ≤ D.k μ m := by
    have h1 := (Eμ.φ B).2
    rw [← hfAB, hm, hj'] at h1
    exact h1
  have hA : A = Bt Eμ m j := Eμ.φ.injective (by
    rw [phi_Bt]
    exact Subtype.ext (Prod.ext hm (hj.trans (min_eq_left (hjj.trans hjk)).symm)))
  have hB : B = Bt Eμ m j' := Eμ.φ.injective (by
    rw [phi_Bt]
    exact Subtype.ext (Prod.ext (hfAB.symm.trans hm) (hj'.trans (min_eq_left hjk).symm)))
  rw [hj, hj']
  subst hA hB
  by_cases hd : j' = j
  · subst hd
    refine ⟨0, Submodule.zero_mem _, le_sup_left, by simp, fun coef _ => funext fun a => ?_⟩
    exact absurd a.isLt (by omega)
  have hlt : j < j' := lt_of_le_of_ne hjj (Ne.symm hd)
  have hj1 : j' - 1 + 1 = j' := by omega
  have hne := Bt_ne Eμ (m := m) (t := j' - 1) (by omega)
  have hle := Bt_mono Eμ hk (m := m) (show j' - 1 ≤ j' by omega)
  rw [hj1] at hne
  obtain ⟨h, hh, hh'⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne (show (Bt Eμ m (j' - 1)).val ≤ (Bt Eμ m j').val
    from hle) hne)
  -- `Sh^a h ∈ B_{j'−a}`
  have memb : ∀ a, a ≤ j' - j → (Eμ.Sh ^ a) h ∈ (Bt Eμ m (j' - a)).val := by
    intro a
    induction a with
    | zero =>
      intro _
      simpa using hh
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      have e : j' - a = j' - (a + 1) + 1 := by omega
      rw [e] at h1
      rw [pow_succ', mul_apply_eq_comp]
      exact sh_Bt Eμ hk hb (by omega) h1
  -- `Sh^a h ∉ B_{j'−a−1}`
  have nonmem : ∀ a, a < j' - j → (Eμ.Sh ^ a) h ∉ (Bt Eμ m (j' - a - 1)).val := by
    intro a
    induction a with
    | zero =>
      intro _
      simpa using hh'
    | succ a ih =>
      intro ha hmem
      have hv := memb a (by omega)
      have hvs := ih (by omega)
      rw [pow_succ', mul_apply_eq_comp] at hmem
      have hle2 := up_of_line Eμ hk (m := m) (t := j' - (a + 1) - 1) (u := j' - a) (s := j' - (a + 1) - 1)
        le_rfl (by omega) (by omega) hmem hv (fun h2 => hvs (Bt_mono Eμ hk (by omega) h2))
      have hlt2 : (Bt Eμ m (j' - (a + 1) - 1)).val < (Bt Eμ m (j' - (a + 1) - 1 + 1)).val :=
        lt_of_le_of_ne (Bt_mono Eμ hk (Nat.le_add_right _ 1)) (Bt_ne Eμ (by omega))
      have hvmem := no_mid hlt2 hle2
      have e : j' - (a + 1) - 1 + 1 = j' - a - 1 := by omega
      rw [e] at hvmem
      exact hvs hvmem
  -- `B_{j'} ⊆ B_{j'−a} + span {Sh^b h : b < a}`
  have spanS : ∀ a, a ≤ j' - j → (Bt Eμ m j').val ≤
      (Bt Eμ m (j' - a)).val ⊔ Submodule.span ℂ ((fun b => (Eμ.Sh ^ b) h) '' Set.Iio a) := by
    intro a
    induction a with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact le_sup_left
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      have hv : Eμ.Sh ((Eμ.Sh ^ a) h) ∈ (Bt Eμ m (j' - a - 1)).val := by
        have h3 := memb (a + 1) ha
        rw [pow_succ', mul_apply_eq_comp, show j' - (a + 1) = j' - a - 1 by omega] at h3
        exact h3
      have h2 := up_of_line Eμ hk (m := m) (t := j' - a - 1) (u := j' - a) (s := j' - a - 1) le_rfl (by omega)
        (by omega) hv (memb a (by omega)) (nonmem a (by omega))
      have e : j' - a - 1 + 1 = j' - a := by omega
      rw [e] at h2
      refine h1.trans (sup_le (h2.trans (sup_le ?_ ?_)) ?_)
      · rw [show j' - (a + 1) = j' - a - 1 by omega]
        exact le_sup_left
      · exact le_sup_of_le_right ((Submodule.span_singleton_le_iff_mem _ _).2
          (Submodule.subset_span ⟨a, Set.mem_Iio.2 (Nat.lt_add_one a), rfl⟩))
      · exact le_sup_of_le_right (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_add_right a 1))))
  have ed : j' - (j' - j) = j := by omega
  refine ⟨h, hh, ?_, ?_, ?_⟩
  · have h1 := spanS (j' - j) le_rfl
    rw [ed] at h1
    have hset : (Set.range fun a : Fin (j' - j) => (Eμ.Sh ^ (a : ℕ)) h) =
        (fun b => (Eμ.Sh ^ b) h) '' Set.Iio (j' - j) := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, a.isLt, rfl⟩
      · rintro ⟨b, hb', rfl⟩
        exact ⟨⟨b, hb'⟩, rfl⟩
    rw [hset]
    exact h1
  · have h1 := memb (j' - j) le_rfl
    rw [ed] at h1
    exact h1
  · intro coef hcoef
    have key : ∀ a : ℕ, ∀ ha : a < j' - j, coef ⟨a, ha⟩ = 0 := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a ih =>
        intro ha
        by_contra hc
        have hrest : ∑ b ∈ Finset.univ.erase (⟨a, ha⟩ : Fin (j' - j)), coef b • (Eμ.Sh ^ (b : ℕ)) h ∈
            (Bt Eμ m (j' - a - 1)).val := by
          refine Submodule.sum_mem _ fun b hb' => ?_
          have hba : (b : ℕ) ≠ a := fun h2 => Finset.ne_of_mem_erase hb' (Fin.ext h2)
          rcases lt_or_gt_of_ne hba with h3 | h3
          · have h4 := ih b h3 b.isLt
            simp only [Fin.eta] at h4
            rw [h4, zero_smul]
            exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (Bt_mono Eμ hk (by omega) (memb b (by omega)))
        have hall : ∑ b, coef b • (Eμ.Sh ^ (b : ℕ)) h ∈ (Bt Eμ m (j' - a - 1)).val :=
          Bt_mono Eμ hk (by omega) hcoef
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : Fin (j' - j)))] at hall
        have hterm := Submodule.sub_mem _ hall hrest
        rw [add_sub_cancel_right] at hterm
        have h5 := Submodule.smul_mem _ (coef ⟨a, ha⟩)⁻¹ hterm
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h5
        exact nonmem a ha h5
    funext b
    exact key b b.isLt

end Jordan

end Sev
end FinInv
