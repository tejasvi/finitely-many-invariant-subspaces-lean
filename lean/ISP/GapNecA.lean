import ISP.SpecGapNec
import ISP.CorNec

/-!
# Theorem 9.1 (i) ⇒ (ii): transport along an isomorphism `L ≃o Lat T`

Let `e : L ≃o Lat T` be an order isomorphism of a lattice `L` onto `Lat T`, ordered by inclusion, and write
`E x = e x` for the subspace. Then
* covers of `L` are the covering pairs of `Lat T` (`iso_cover`);
* `E (x ⊔ y)` is the closed span `latSup (E x) (E y)` and `E (x ⊓ y) = E x ⊓ E y` (`iso_sup`, `iso_inf`), and
  `E ⊥ = 0`, `E ⊤ = H`;
* for `x ≤ y`, `e` restricts to an order isomorphism of `[x, y]` onto `latIcc T (E x) (E y)` (`iccIso`).
If `e` carries `δ` to the gap dimensions, `δ a b = 1` iff the gap `E b ⊖ E a` is one-dimensional and `δ a b = ∞` iff
it is infinite-dimensional (`isOneCov_iff`, `isInfCov_iff`).
-/

namespace ISP
namespace GapNec

open CorNecProof

section Lat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}

/-- The covers of the ordered set `Lat T` are its covering pairs. -/
theorem covBy_iff_isCoverIn {a b : ↥(Lat T)} : a ⋖ b ↔ IsCoverIn T (a : Submodule ℂ H) b := by
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨a.2, b.2, Subtype.coe_lt_coe.2 hlt, fun L hL haL hLb => ?_⟩
    by_contra hne
    push Not at hne
    have h1 : a < ⟨L, hL⟩ := lt_of_le_of_ne haL fun h => hne.1 (congrArg Subtype.val h).symm
    have h2 : (⟨L, hL⟩ : ↥(Lat T)) < b := lt_of_le_of_ne hLb fun h => hne.2 (congrArg Subtype.val h)
    exact hno h1 h2
  · rintro ⟨-, -, hlt, hc⟩
    refine ⟨Subtype.coe_lt_coe.1 hlt, fun c hac hcb => ?_⟩
    rcases hc c c.2 hac.le hcb.le with h | h
    · exact hac.ne' (Subtype.ext h)
    · exact hcb.ne (Subtype.ext h)

theorem hasDim_one_iff {K : Submodule ℂ H} : HasDim K 1 ↔ Module.finrank ℂ K = 1 := by
  constructor
  · rintro (⟨h, -⟩ | ⟨n, hn, -, hr⟩)
    · exact absurd h ENat.one_ne_top
    · have hn1 : n = 1 := by exact_mod_cast hn.symm
      rw [hr, hn1]
  · intro h
    exact Or.inr ⟨1, Nat.cast_one.symm, Module.finite_of_finrank_eq_succ h, h⟩

theorem hasDim_top_iff {K : Submodule ℂ H} : HasDim K ⊤ ↔ ¬ FiniteDimensional ℂ K := by
  constructor
  · rintro (⟨-, h⟩ | ⟨n, hn, -, -⟩)
    · exact h
    · exact absurd hn.symm (ENat.natCast_ne_top n)
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- A gap of dimension `1` or `∞` according to `c`. -/
theorem dim_cases {K : Submodule ℂ H} {c : Bool} (h : HasDim K (if c then 1 else ⊤)) :
    (c = true ↔ Module.finrank ℂ K = 1) ∧ (c = false ↔ ¬ FiniteDimensional ℂ K) := by
  cases c
  · have h' : HasDim K ⊤ := h
    have hfd := hasDim_top_iff.1 h'
    exact ⟨⟨fun hc => absurd hc Bool.false_ne_true, fun h1 => absurd (Module.finite_of_finrank_eq_succ h1) hfd⟩,
      ⟨fun _ => hfd, fun _ => rfl⟩⟩
  · have h' : HasDim K 1 := h
    have h1 := hasDim_one_iff.1 h'
    exact ⟨⟨fun _ => h1, fun _ => rfl⟩,
      ⟨fun hc => absurd hc (by decide), fun hfd => absurd (Module.finite_of_finrank_eq_succ h1) hfd⟩⟩

end Lat

/-- `α × 2 ≃o β × 2` from `α ≃o β`. -/
def prodBool {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β) : α × Bool ≃o β × Bool where
  toEquiv := Equiv.prodCongr f.toEquiv (Equiv.refl Bool)
  map_rel_iff' := fun {p q} => by
    show (f p.1, p.2) ≤ (f q.1, q.2) ↔ p ≤ q
    rw [Prod.mk_le_mk, f.le_iff_le]
    rfl

section Iso

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
  {L : Type*} [Lattice L] (e : L ≃o ↥(Lat T))

theorem iso_cover {x y : L} : x ⋖ y ↔ IsCoverIn T (e x : Submodule ℂ H) (e y) :=
  (apply_covBy_apply_iff e).symm.trans covBy_iff_isCoverIn

theorem iso_sup (x y : L) : (e (x ⊔ y) : Submodule ℂ H) = latSup (e x : Submodule ℂ H) (e y) := by
  apply le_antisymm
  · have hs : latSup (e x : Submodule ℂ H) (e y) ∈ Lat T := latSup_mem_Lat (e x).2 (e y).2
    have h1 : x ⊔ y ≤ e.symm ⟨_, hs⟩ :=
      sup_le (e.le_symm_apply.2 (le_latSup_left (e x : Submodule ℂ H) (e y)))
        (e.le_symm_apply.2 (le_latSup_right (e x : Submodule ℂ H) (e y)))
    exact e.le_symm_apply.1 h1
  · exact latSup_le (e (x ⊔ y)).2.1 (e.monotone le_sup_left) (e.monotone le_sup_right)

theorem iso_inf (x y : L) : (e (x ⊓ y) : Submodule ℂ H) = (e x : Submodule ℂ H) ⊓ e y := by
  apply le_antisymm
  · exact le_inf (e.monotone inf_le_left) (e.monotone inf_le_right)
  · have hs : (e x : Submodule ℂ H) ⊓ e y ∈ Lat T := inf_mem_Lat (e x).2 (e y).2
    have hx : e.symm ⟨_, hs⟩ ≤ x := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact (inf_le_left : (e x : Submodule ℂ H) ⊓ e y ≤ e x)
    have hy : e.symm ⟨_, hs⟩ ≤ y := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact (inf_le_right : (e x : Submodule ℂ H) ⊓ e y ≤ e y)
    have h1 := e.le_iff_le.2 (le_inf hx hy)
    rw [e.apply_symm_apply] at h1
    exact h1

theorem iso_bot [OrderBot L] : (e ⊥ : Submodule ℂ H) = ⊥ := by
  refine le_bot_iff.1 ?_
  have h : (⊥ : L) ≤ e.symm ⟨⊥, GraphCrit.bot_mem_Lat T⟩ := bot_le
  exact e.le_symm_apply.1 h

theorem iso_top [OrderTop L] : (e ⊤ : Submodule ℂ H) = ⊤ := by
  refine top_le_iff.1 ?_
  have h : e.symm ⟨⊤, GraphCrit.top_mem_Lat T⟩ ≤ (⊤ : L) := le_top
  rw [← e.le_iff_le, e.apply_symm_apply] at h
  exact h

/-- `[x, y] ≃o latIcc T A B` for `E x = A`, `E y = B`. -/
noncomputable def iccIso (x y : L) {A B : Submodule ℂ H} (hA : (e x : Submodule ℂ H) = A)
    (hB : (e y : Submodule ℂ H) = B) : Set.Icc x y ≃o ↥(latIcc T A B) where
  toFun z := ⟨e z, (e z).2, by rw [← hA]; exact e.monotone z.2.1, by rw [← hB]; exact e.monotone z.2.2⟩
  invFun M := ⟨e.symm ⟨M, M.2.1⟩,
    e.le_symm_apply.2 (show (e x : Submodule ℂ H) ≤ M by rw [hA]; exact M.2.2.1),
    e.symm_apply_le.2 (show (M : Submodule ℂ H) ≤ e y by rw [hB]; exact M.2.2.2)⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv M := Subtype.ext (by
    show ((e (e.symm ⟨M, M.2.1⟩) : ↥(Lat T)) : Submodule ℂ H) = M
    rw [e.apply_symm_apply])
  map_rel_iff' := fun {z z'} => e.le_iff_le

theorem iccIso_val (x y : L) {A B : Submodule ℂ H} (hA : (e x : Submodule ℂ H) = A)
    (hB : (e y : Submodule ℂ H) = B) (z : Set.Icc x y) :
    ((iccIso e x y hA hB z : ↥(latIcc T A B)) : Submodule ℂ H) = e z := rfl

theorem iccIso_symm_val (x y : L) {A B : Submodule ℂ H} (hA : (e x : Submodule ℂ H) = A)
    (hB : (e y : Submodule ℂ H) = B) (M : ↥(latIcc T A B)) :
    (e ((iccIso e x y hA hB).symm M).val : Submodule ℂ H) = M := by
  show ((e (e.symm ⟨M, M.2.1⟩) : ↥(Lat T)) : Submodule ℂ H) = M
  rw [e.apply_symm_apply]

theorem eq_of_coe_eq {a b : L} (h : (e a : Submodule ℂ H) = e b) : a = b :=
  e.injective (Subtype.ext h)

variable {δ : L → L → Bool}
  (hd : ∀ a b : L, a ⋖ b → HasDim ((e b : Submodule ℂ H) ⊓ (e a : Submodule ℂ H)ᗮ) (if δ a b then 1 else ⊤))
include hd

theorem isOneCov_iff {a b : L} (hab : a ⋖ b) :
    IsOneCov δ a b ↔ IsDimOneCover T (e a : Submodule ℂ H) (e b) :=
  ⟨fun h => ⟨(iso_cover e).1 hab, (dim_cases (hd a b hab)).1.1 h.2⟩,
    fun h => ⟨hab, (dim_cases (hd a b hab)).1.2 h.2⟩⟩

theorem isInfCov_iff {a b : L} (hab : a ⋖ b) :
    IsInfCov δ a b ↔ IsInfCover T (e a : Submodule ℂ H) (e b) :=
  ⟨fun h => ⟨(iso_cover e).1 hab, (dim_cases (hd a b hab)).2.1 h.2⟩,
    fun h => ⟨hab, (dim_cases (hd a b hab)).2.2 h.2⟩⟩

end Iso

end GapNec
end ISP
