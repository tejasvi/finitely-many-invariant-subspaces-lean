import FinInv.SpecEx
import FinInv.NecC
import ISP.Matrices

/-!
# The example of `M_k` (introduction): operators

`ex_Mk_op : stmt_ex_Mk_op`, without premises. An order isomorphism `e : L ≃o Lat T` with `IsMk L` carries `⊥` and `⊤`
to the subspaces `0` and `ℋ` and the atoms `m i` to subspaces `e (m i)`, so `Lat T = [0, ℋ]` is an interval of
`Lat T` isomorphic to `M_k` (`ISP.IsMkInterval T ⊥ ⊤`), and `Lat T` is finite since `L` is. Corollary 8.2(d) of the
Lean record of "Attainable lattices after a counterexample to the invariant subspace problem" (`ISP.cor_nec_abcd_of`,
for an infinite-dimensional space and finite `Lat T`) makes every cover of this interval an `∞`-cover. The space is
infinite-dimensional (`not_finiteDimensional_of_isMk`): otherwise `Lat T` would be distributive (Proposition 2.2 of
that record, `ISP.prop_matrices`), but for three atoms `N₀, N₁, N₂` of `M_k`, `N₀ ⊓ (N₁ ⊔ N₂) = N₀` while
`(N₀ ⊓ N₁) ⊔ (N₀ ⊓ N₂) = 0`.
-/

namespace FinInv
namespace Ex

open ISP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem bot_mem_Lat' (T : H →L[ℂ] H) : (⊥ : Submodule ℂ H) ∈ Lat T := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Submodule.bot_coe]
    exact isClosed_singleton
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

theorem top_mem_Lat' (T : H →L[ℂ] H) : (⊤ : Submodule ℂ H) ∈ Lat T :=
  ⟨by rw [Submodule.top_coe]; exact isClosed_univ, fun _ _ => Submodule.mem_top⟩

theorem iso_bot {L : Type*} [Lattice L] [BoundedOrder L] {T : H →L[ℂ] H} (e : L ≃o ↥(Lat T)) :
    ((e ⊥ : ↥(Lat T)) : Submodule ℂ H) = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h : e ⊥ ≤ ⟨⊥, bot_mem_Lat' T⟩ := by
    rw [← e.apply_symm_apply ⟨⊥, bot_mem_Lat' T⟩]
    exact e.monotone bot_le
  exact h

theorem iso_top {L : Type*} [Lattice L] [BoundedOrder L] {T : H →L[ℂ] H} (e : L ≃o ↥(Lat T)) :
    ((e ⊤ : ↥(Lat T)) : Submodule ℂ H) = ⊤ := by
  refine le_antisymm le_top ?_
  have h : (⟨⊤, top_mem_Lat' T⟩ : ↥(Lat T)) ≤ e ⊤ := by
    rw [← e.apply_symm_apply ⟨⊤, top_mem_Lat' T⟩]
    exact e.monotone le_top
  exact h

theorem finite_of_isMk {L : Type*} [Lattice L] [BoundedOrder L] (hMk : IsMk L) : Finite L := by
  obtain ⟨k, m, _, _, _, _, hall⟩ := hMk
  let f : Option (Option (Fin k)) → L := fun o => match o with
    | none => ⊥
    | some none => ⊤
    | some (some i) => m i
  refine Finite.of_surjective f fun x => ?_
  rcases hall x with rfl | rfl | ⟨i, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some none, rfl⟩
  · exact ⟨some (some i), rfl⟩

theorem isMkInterval_of_iso {L : Type*} [Lattice L] [BoundedOrder L] {T : H →L[ℂ] H} (hMk : IsMk L)
    (e : L ≃o ↥(Lat T)) : IsMkInterval T ⊥ ⊤ := by
  obtain ⟨k, m, hk, hinj, hbt, hinc, hall⟩ := hMk
  refine ⟨k, fun i => ((e (m i) : ↥(Lat T)) : Submodule ℂ H), hk, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hinj (e.injective (Subtype.ext hij))
  · ext N
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨hN, -, -⟩
      rcases hall (e.symm ⟨N, hN⟩) with h | h | ⟨i, h⟩
      · left; left
        have := congrArg (fun x => ((e x : ↥(Lat T)) : Submodule ℂ H)) h
        simp only [OrderIso.apply_symm_apply] at this
        rw [this, iso_bot]
      · left; right
        have := congrArg (fun x => ((e x : ↥(Lat T)) : Submodule ℂ H)) h
        simp only [OrderIso.apply_symm_apply] at this
        rw [this, iso_top]
      · right
        refine ⟨i, ?_⟩
        have := congrArg (fun x => ((e x : ↥(Lat T)) : Submodule ℂ H)) h
        simp only [OrderIso.apply_symm_apply] at this
        exact this.symm
    · rintro ((rfl | rfl) | ⟨i, rfl⟩)
      · exact ⟨bot_mem_Lat' T, le_rfl, bot_le⟩
      · exact ⟨top_mem_Lat' T, bot_le, le_rfl⟩
      · exact ⟨(e (m i)).2, bot_le, le_top⟩
  · intro i
    have h1 : e ⊥ < e (m i) := e.strictMono (hbt i).1
    have h2 : e (m i) < e ⊤ := e.strictMono (hbt i).2
    rw [← Subtype.coe_lt_coe, iso_bot] at h1
    rw [← Subtype.coe_lt_coe, iso_top] at h2
    exact ⟨h1, h2⟩
  · intro i j hij hle
    exact hinc i j hij (e.le_iff_le.1 (Subtype.coe_le_coe.1 hle))

theorem inf_mem_Lat' {T : H →L[ℂ] H} {X Y : Submodule ℂ H} (hX : X ∈ Lat T) (hY : Y ∈ Lat T) : X ⊓ Y ∈ Lat T :=
  ⟨by rw [Submodule.coe_inf]; exact hX.1.inter hY.1, fun x hx =>
    Submodule.mem_inf.2 ⟨hX.2 x (Submodule.mem_inf.1 hx).1, hY.2 x (Submodule.mem_inf.1 hx).2⟩⟩

theorem sup_mem_Lat' [FiniteDimensional ℂ H] {T : H →L[ℂ] H} {X Y : Submodule ℂ H} (hX : X ∈ Lat T)
    (hY : Y ∈ Lat T) : X ⊔ Y ∈ Lat T := by
  refine ⟨Submodule.closed_of_finiteDimensional _, fun x hx => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (hX.2 y hy) (hY.2 z hz)

theorem coe_apply_symm {L : Type*} [Lattice L] [BoundedOrder L] {T : H →L[ℂ] H} (e : L ≃o ↥(Lat T))
    {X : Submodule ℂ H} (hX : X ∈ Lat T) : ((e (e.symm ⟨X, hX⟩) : ↥(Lat T)) : Submodule ℂ H) = X := by
  rw [OrderIso.apply_symm_apply]

/-- If `Lat T ≅ M_k`, `k ≥ 3`, and `Lat T` is finite, the space is infinite-dimensional. -/
theorem not_finiteDimensional_of_isMk {L : Type*} [Lattice L] [BoundedOrder L] {T : H →L[ℂ] H} (hMk : IsMk L)
    (e : L ≃o ↥(Lat T)) (hfin : (Lat T).Finite) : ¬ FiniteDimensional ℂ H := by
  intro hfd
  obtain ⟨k, m, hk, _, hbt, hinc, hall⟩ := hMk
  let N : Fin k → Submodule ℂ H := fun i => ((e (m i) : ↥(Lat T)) : Submodule ℂ H)
  have hNmem : ∀ i, N i ∈ Lat T := fun i => (e (m i)).2
  have hmeet : ∀ i j, i ≠ j → N i ⊓ N j = ⊥ := by
    intro i j hij
    have hX := inf_mem_Lat' (hNmem i) (hNmem j)
    set x := e.symm ⟨N i ⊓ N j, hX⟩ with hx
    have hex := coe_apply_symm e hX
    rw [← hx] at hex
    have h1 : x ≤ m i := e.le_iff_le.1 (by
      show ((e x : ↥(Lat T)) : Submodule ℂ H) ≤ N i
      rw [hex]; exact inf_le_left)
    have h2 : x ≤ m j := e.le_iff_le.1 (by
      show ((e x : ↥(Lat T)) : Submodule ℂ H) ≤ N j
      rw [hex]; exact inf_le_right)
    rcases hall x with h | h | ⟨i', h⟩
    · rw [← hex, h, iso_bot]
    · exact absurd (h ▸ h1) (not_le_of_gt (hbt i).2)
    · have hi : i' = i := by
        by_contra hne
        exact hinc i' i hne (h ▸ h1)
      have hj : i' = j := by
        by_contra hne
        exact hinc i' j hne (h ▸ h2)
      exact absurd (hi.symm.trans hj) hij
  have hjoin : ∀ i j, i ≠ j → N i ⊔ N j = ⊤ := by
    intro i j hij
    have hX := sup_mem_Lat' (hNmem i) (hNmem j)
    set x := e.symm ⟨N i ⊔ N j, hX⟩ with hx
    have hex := coe_apply_symm e hX
    rw [← hx] at hex
    have h1 : m i ≤ x := e.le_iff_le.1 (by
      show N i ≤ ((e x : ↥(Lat T)) : Submodule ℂ H)
      rw [hex]; exact le_sup_left)
    have h2 : m j ≤ x := e.le_iff_le.1 (by
      show N j ≤ ((e x : ↥(Lat T)) : Submodule ℂ H)
      rw [hex]; exact le_sup_right)
    rcases hall x with h | h | ⟨i', h⟩
    · exact absurd (h ▸ h1) (not_le_of_gt (hbt i).1)
    · rw [← hex, h, iso_top]
    · have hi : i = i' := by
        by_contra hne
        exact hinc i i' hne (h ▸ h1)
      have hj : j = i' := by
        by_contra hne
        exact hinc j i' hne (h ▸ h2)
      exact absurd (hi.trans hj.symm) hij
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  let j2 : Fin k := ⟨2, by omega⟩
  have h01 : j0 ≠ j1 := fun h => by simp [j0, j1, Fin.ext_iff] at h
  have h02 : j0 ≠ j2 := fun h => by simp [j0, j2, Fin.ext_iff] at h
  have h12 : j1 ≠ j2 := fun h => by simp [j1, j2, Fin.ext_iff] at h
  have hdist := (ISP.prop_matrices.2.2 H T hfin).1 (N j0) (hNmem j0) (N j1) (hNmem j1) (N j2) (hNmem j2)
  rw [hjoin j1 j2 h12, inf_top_eq, hmeet j0 j1 h01, hmeet j0 j2 h02, sup_bot_eq] at hdist
  have hlt : e ⊥ < e (m j0) := e.strictMono (hbt j0).1
  rw [← Subtype.coe_lt_coe, iso_bot] at hlt
  exact absurd hdist (ne_of_gt hlt)

/-- **The example of `M_k`** (introduction): if `Lat T ≅ M_k`, `k ≥ 3`, all gaps are infinite-dimensional. -/
theorem ex_Mk_op : stmt_ex_Mk_op := by
  intro H _ _ _ T L _ _ hMk ⟨e⟩ N N' hNN'
  have : Finite L := finite_of_isMk hMk
  have hfin : (Lat T).Finite := Set.finite_coe_iff.1 (Finite.of_equiv L e.toEquiv)
  have hH : ¬ FiniteDimensional ℂ H := not_finiteDimensional_of_isMk hMk e hfin
  have hMkI := isMkInterval_of_iso hMk e
  have h := (ISP.cor_nec_abcd_of (ISP.thm_nec_of ISP.thm_nec_a (ISP.thm_nec_b_of_a ISP.thm_nec_a)) H T hH
    hfin).2.2.2.2.2 ⊥ ⊤ hMkI N ⟨hNN'.1, bot_le, le_top⟩ N'
    ⟨hNN'.2.1, bot_le, le_top⟩ hNN'
  exact h.2

end Ex

theorem ex_Mk_op : stmt_ex_Mk_op := Ex.ex_Mk_op

end FinInv
