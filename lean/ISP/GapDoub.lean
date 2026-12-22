import ISP.SpecGapEx
import ISP.GapCore
import ISP.DoubCore

/-!
# Twisted doublings as gap data with `k ≤ 1`; translation of vertical covers; the kernel of `π`

* `gap_doubling : stmt_gap_doubling`: for `k ≤ 1`, `(C, R)` satisfies (R1)–(R3), `toGap` is a bijection carrying
  `twistLE R` to `gapLE` and `twistedAssign` to `gapAssign`, and `C` is convex if `R = ∅` (by (R2)).
* `gap_cong_translate : stmt_gap_cong_translate`: computed with the join and meet formulas of `ISP/GapCore.lean`.
* `doub_kernel : stmt_doub_kernel`.
-/

namespace ISP
namespace Gap

open DoubCore

variable {D : GapDatum}

lemma k_eq_zero_of_not_mem (hk : ∀ m, D.k m ≤ 1) {m : D.M} (h : m ∉ gapC D) : D.k m = 0 := by
  have := hk m
  have h' : D.k m ≠ 1 := h
  omega

lemma gap_twistCond (hD : IsGapDatum D) (hk : ∀ m, D.k m ≤ 1) : TwistCond (gapC D) (gapR D) := by
  refine ⟨fun c d h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_, ?_, ?_⟩
  · rintro c d c' d' ⟨hc, hd, hcd, hκ⟩ hc' hd' hcc' hdd'
    have hc'' : D.k c' = 1 := hc'
    have hd'' : D.k d' = 1 := hd'
    refine ⟨hc'', hd'', lt_of_le_of_lt hcc' (lt_of_lt_of_le hcd hdd'), ?_⟩
    have h1 := kappa_trans hD hcd.le hdd'
    have h2 := kappa_trans hD hcc' (hcd.le.trans hdd')
    omega
  · intro c u d hc hd hcu hud hu
    have hc' : D.k c = 1 := hc
    have hd' : D.k d = 1 := hd
    have hu0 := k_eq_zero_of_not_mem hk hu
    refine ⟨hc', hd', hcu.trans hud, ?_⟩
    have h1 := kappa_trans hD hcu.le hud.le
    have h2 := k_sub_le hD hcu.le
    have h3 := kappa_le hD (hcu.trans hud).le
    omega
  · rintro c m d ⟨hc, hd, hcd, hκ⟩ hm hcm hmd
    have hm' : D.k m = 1 := hm
    have h1 := kappa_trans hD hcm.le hmd.le
    have h2 := kappa_le hD hcm.le
    have h3 := kappa_le hD hmd.le
    by_cases h : D.κ c m = 1
    · exact Or.inl ⟨hc, hm', hcm, h⟩
    · exact Or.inr ⟨hm', hd, hmd, by omega⟩

lemma toGap_val (u : DoubCarrier D.M (gapC D)) : (toGap D u).val = (u.val.1, cond u.val.2 1 0) := rfl

/-- An element `(m, b)` of a doubling. -/
def dcMk {M : Type*} {C : Set M} (m : M) (b : Bool) (h : m ∈ C ∨ b = false) : DoubCarrier M C := ⟨(m, b), h⟩

lemma toGap_bijective (hk : ∀ m, D.k m ≤ 1) : Function.Bijective (toGap D) := by
  refine ⟨fun u v h => ?_, fun w => ?_⟩
  · have h1 : u.val.1 = v.val.1 := congrArg (fun w : GapLat D => w.val.1) h
    have h2 : cond u.val.2 1 0 = cond v.val.2 (1 : ℕ) 0 := congrArg (fun w : GapLat D => w.val.2) h
    refine Subtype.ext (Prod.ext h1 ?_)
    cases hu : u.val.2 <;> cases hv : v.val.2 <;> simp_all
  · have hi : w.val.2 ≤ D.k w.val.1 := w.prop
    have hk' := hk w.val.1
    rcases Nat.lt_or_ge w.val.2 1 with h0 | h1
    · refine ⟨dcMk w.val.1 false (Or.inr rfl), Subtype.ext ?_⟩
      show (w.val.1, (0 : ℕ)) = w.val
      exact Prod.ext rfl (show (0 : ℕ) = w.val.2 by omega)
    · have hm : w.val.1 ∈ gapC D := show D.k w.val.1 = 1 by omega
      refine ⟨dcMk w.val.1 true (Or.inl hm), Subtype.ext ?_⟩
      show (w.val.1, (1 : ℕ)) = w.val
      exact Prod.ext rfl (show (1 : ℕ) = w.val.2 by omega)

lemma toGap_le_iff (hD : IsGapDatum D) (hk : ∀ m, D.k m ≤ 1) (u v : DoubCarrier D.M (gapC D)) :
    twistLE (gapR D) u v ↔ gapLE D (toGap D u) (toGap D v) := by
  unfold twistLE gapLE
  rw [toGap_val, toGap_val]
  simp only
  constructor
  · rintro ⟨hle, h⟩
    refine ⟨hle, ?_⟩
    cases hu : u.val.2
    · simp
    · cases hv : v.val.2
      · have huC : D.k u.val.1 = 1 := doubCarrier_mem_of_snd_true hu
        by_cases hvC : v.val.1 ∈ gapC D
        · have hR := h hu hvC hv
          simp [hR.2.2.2]
        · have hv0 := k_eq_zero_of_not_mem hk hvC
          rcases hle.eq_or_lt with heq | hlt
          · exact absurd (heq ▸ (huC : u.val.1 ∈ gapC D)) hvC
          · have := (hD.2.2.1 _ _ hlt).1
            simp only [Bool.cond_true, Bool.cond_false]
            omega
      · simp
  · rintro ⟨hle, h⟩
    refine ⟨hle, fun hu hvC hv => ?_⟩
    have huC : D.k u.val.1 = 1 := doubCarrier_mem_of_snd_true hu
    have hvC' : D.k v.val.1 = 1 := hvC
    rw [hu, hv] at h
    simp only [Bool.cond_true, Bool.cond_false, add_zero] at h
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, kappa_self hD] at h
      omega
    · have := kappa_le hD hle
      exact ⟨huC, hvC', hlt, by omega⟩

end Gap

open Gap DoubCore

/-- **`ss:doubling`**: gap data with `k ≤ 1` are twisted doublings. -/
theorem gap_doubling : stmt_gap_doubling := by
  intro D hD hk
  have hTC := gap_twistCond hD hk
  refine ⟨hTC, toGap_bijective hk, toGap_le_iff hD hk, fun u v => ?_, fun hR => ?_⟩
  · unfold twistedAssign gapAssign
    exact decide_eq_decide.mpr Iff.rfl
  · intro a b c ha hc hab hbc
    by_contra hb
    have hab' : a < b := lt_of_le_of_ne hab (fun h => hb (h ▸ ha))
    have hbc' : b < c := lt_of_le_of_ne hbc (fun h => hb (h.symm ▸ hc))
    exact hR a c (hTC.2.2.1 a b c ha hc hab' hbc' hb)

/-- **`ss:doubling`, translation of vertical covers.** -/
theorem gap_cong_translate : stmt_gap_cong_translate := by
  intro D hD instL hL m m' i hmm' hκ h1 h2 x x' y y' b
  have hs : m ⊔ m' = m' := sup_eq_right.mpr hmm'.le
  have ht : m' ⊓ m = m := inf_eq_right.mpr hmm'.le
  have hkl := kappa_le hD hmm'.le
  have hxb : x ⊔ b = y := by
    rw [sup_eq hD hL]
    apply Subtype.ext
    show (m ⊔ m', max (i - D.κ m (m ⊔ m')) (0 - D.κ m' (m ⊔ m'))) = (m', i - D.κ m m')
    rw [hs]
    congr 1
    omega
  have hx'b : x' ⊔ b = y' := by
    rw [sup_eq hD hL]
    apply Subtype.ext
    show (m ⊔ m', max (i + 1 - D.κ m (m ⊔ m')) (0 - D.κ m' (m ⊔ m'))) = (m', i - D.κ m m' + 1)
    rw [hs]
    congr 1
    omega
  have hyx' : y ⊓ x' = x := by
    rw [inf_eq hD hL]
    apply Subtype.ext
    show (m' ⊓ m, min (D.k (m' ⊓ m)) (min (D.κ (m' ⊓ m) m' + (i - D.κ m m')) (D.κ (m' ⊓ m) m + (i + 1)))) =
      (m, i)
    rw [ht, kappa_self hD]
    congr 1
    omega
  have hy'x' : y' ⊓ x' = x' := by
    rw [inf_eq hD hL]
    apply Subtype.ext
    show (m' ⊓ m, min (D.k (m' ⊓ m))
      (min (D.κ (m' ⊓ m) m' + (i - D.κ m m' + 1)) (D.κ (m' ⊓ m) m + (i + 1)))) = (m, i + 1)
    rw [ht, kappa_self hD]
    congr 1
    omega
  refine ⟨hxb, hx'b, hyx', hy'x', fun θ hθ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (hθ.2 x x' b h).1
    rwa [hxb, hx'b] at this
  · have := (hθ.2 y y' x' h).2
    rwa [hyx', hy'x'] at this

/-- **`ss:doubling`, the kernel of the projection.** -/
theorem doub_kernel : stmt_doub_kernel := by
  intro M _ _ C R _ instL instB hT
  have hcong : IsLatCong (fun u v : DoubCarrier M C => doubProj u = doubProj v) := by
    refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, fun x y z hxy => ⟨?_, ?_⟩⟩
    · show doubProj (x ⊔ z) = doubProj (y ⊔ z)
      rw [doubProj_sup hT, doubProj_sup hT, hxy]
    · show doubProj (x ⊓ z) = doubProj (y ⊓ z)
      rw [doubProj_inf hT, doubProj_inf hT, hxy]
  refine ⟨hcong, fun u v w huv huw => ?_, fun c hc x y h => h _ hcong rfl⟩
  have key : ∀ s t : DoubCarrier M C, doubProj s = doubProj t → s.val.2 = t.val.2 → s = t :=
    fun s t h1 h2 => Subtype.ext (Prod.ext h1 h2)
  by_cases h1 : u.val.2 = v.val.2
  · exact Or.inl (key u v huv h1)
  · by_cases h2 : u.val.2 = w.val.2
    · exact Or.inr (Or.inl (key u w huw h2))
    · refine Or.inr (Or.inr (key v w (huv.symm.trans huw) ?_))
      cases hu : u.val.2 <;> cases hv : v.val.2 <;> cases hw : w.val.2 <;> simp_all

end ISP
