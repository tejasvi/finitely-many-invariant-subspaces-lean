import FinInv.ThmBSuffB1
import FinInv.ThmBFinB
import FinInv.MoreA
import FinInv.OpC
import ISP.DisjointAux

/-!
# Theorem B, sufficiency, Case (b): the orthogonal sum `T' ⊕ S`

Let `T = T' ⊕ S` on `H' ⊕ H_S` (`blockOp T' 0 S`), with `S` on a finite-dimensional space, `σ(S) = {ω}` and
`ω ∉ σ(T')`.

* `spectrum_blockOp`: `σ(T' ⊕ S) = σ(T') ∪ σ(S)`.
* `incl₁_fst_mem`, (`eq:prodlat`): if `Lat T'` is finite, every `N ∈ Lat T` contains `(x, 0)` for each `(x, y) ∈ N`.
  For `(x, y) ∈ N` take `k` with `(S − ω)^k y = 0` (`ThmBFin.nOp_nil`); then `(T − ω)^k (x, y) = ((T' − ω)^k x, 0)`
  lies in `N`, so `(T' − ω)^k x ∈ N' = {x' : (x', 0) ∈ N}`, and `N' ∈ Lat T'` is invariant under `(T' − ω)⁻¹`
  because `(T' − ω) N' = N'` (`eq_res`) and `T' − ω` is injective.
* `latProd`: hence `Lat T' × Lat S ≃o Lat T`, `(A, B) ↦ A ⊕ B`.
* `isGapLabel_prodSub_fst`, `isGapLabel_prodSub_snd`: the label of `A ⊕ B ⋖ A' ⊕ B` in `LatL T` is that of `A ⋖ A'`
  in `LatL T'`, and the label of `A ⊕ B ⋖ A ⊕ B'` is that of `B ⋖ B'` in `LatL S` (`isGapLabel_iff_map`, with
  `x ↦ (x, 0)` and `(x, y) ↦ x`, respectively `y ↦ (0, y)` and `(x, y) ↦ y`).
-/

namespace FinInv
namespace ThmBSuffB

open ISP ISP.GraphCrit ISP.DisjointProof

noncomputable section

variable {H' HS : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup HS]
  [InnerProductSpace ℂ HS]

section Coord

variable (T' : H' →L[ℂ] H') (S : HS →L[ℂ] HS)

theorem fst_blockOp (z : WithLp 2 (H' × HS)) : (blockOp T' 0 S z).fst = T' z.fst := by
  rw [blockOp_fst, zero_apply, add_zero]

theorem snd_blockOp (z : WithLp 2 (H' × HS)) : (blockOp T' 0 S z).snd = S z.snd :=
  blockOp_snd T' 0 S z

theorem blockOp_incl₁ (x : H') :
    blockOp T' 0 S (incl₁ x) = (incl₁ (T' x) : WithLp 2 (H' × HS)) := by
  rw [incl₁_apply, incl₁_apply, blockOp_toLp]
  simp

theorem blockOp_incl₂ (y : HS) :
    blockOp T' 0 S (incl₂ y) = (incl₂ (S y) : WithLp 2 (H' × HS)) := by
  rw [incl₂_apply, incl₂_apply, blockOp_toLp]
  simp

theorem decomp_incl (z : WithLp 2 (H' × HS)) :
    z = (incl₁ z.fst : WithLp 2 (H' × HS)) + (incl₂ z.snd : WithLp 2 (H' × HS)) := by
  apply ext_fst_snd
  · rw [WithLp.add_fst]
    exact (add_zero _).symm
  · rw [WithLp.add_snd]
    exact (zero_add _).symm

theorem comap_incl₁_prodSub (A : Submodule ℂ H') (B : Submodule ℂ HS) :
    (prodSub A B).comap ((incl₁ : H' →L[ℂ] WithLp 2 (H' × HS)) : H' →ₗ[ℂ] WithLp 2 (H' × HS)) = A := by
  ext x
  show x ∈ A ∧ (0 : HS) ∈ B ↔ x ∈ A
  exact and_iff_left B.zero_mem

theorem comap_incl₂_prodSub (A : Submodule ℂ H') (B : Submodule ℂ HS) :
    (prodSub A B).comap ((incl₂ : HS →L[ℂ] WithLp 2 (H' × HS)) : HS →ₗ[ℂ] WithLp 2 (H' × HS)) = B := by
  ext y
  show (0 : H') ∈ A ∧ y ∈ B ↔ y ∈ B
  exact and_iff_right A.zero_mem

theorem comap_incl₂_mem_Lat' {N : Submodule ℂ (WithLp 2 (H' × HS))} (hN : N ∈ Lat (blockOp T' 0 S)) :
    N.comap ((incl₂ : HS →L[ℂ] WithLp 2 (H' × HS)) : HS →ₗ[ℂ] WithLp 2 (H' × HS)) ∈ Lat S := by
  refine ⟨hN.1.preimage (incl₂ : HS →L[ℂ] WithLp 2 (H' × HS)).continuous, fun y hy => ?_⟩
  show (incl₂ (S y) : WithLp 2 (H' × HS)) ∈ N
  rw [← blockOp_incl₂]
  exact hN.2 _ hy

end Coord

section Spectrum

variable [CompleteSpace H'] [CompleteSpace HS] (T' : H' →L[ℂ] H') (S : HS →L[ℂ] HS)

/-- `σ(T' ⊕ S) = σ(T') ∪ σ(S)`. -/
theorem spectrum_blockOp : spectrum ℂ (blockOp T' 0 S) = spectrum ℂ T' ∪ spectrum ℂ S := by
  have key : ∀ ζ : ℂ, ζ ∉ spectrum ℂ (blockOp T' 0 S) ↔ ζ ∉ spectrum ℂ T' ∧ ζ ∉ spectrum ℂ S := by
    intro ζ
    rw [Op.notMem_spectrum_iff, Op.notMem_spectrum_iff, Op.notMem_spectrum_iff,
      ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective,
      ContinuousLinearMap.isUnit_iff_bijective]
    have hC1 : ∀ z : WithLp 2 (H' × HS),
        ((blockOp T' 0 S - ζ • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) z).fst =
          (T' - ζ • (1 : H' →L[ℂ] H')) z.fst := fun z => by
      simp [fst_blockOp]
    have hC2 : ∀ z : WithLp 2 (H' × HS),
        ((blockOp T' 0 S - ζ • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) z).snd =
          (S - ζ • (1 : HS →L[ℂ] HS)) z.snd := fun z => by
      simp [snd_blockOp]
    constructor
    · rintro ⟨hinj, hsurj⟩
      refine ⟨⟨fun x x' hxx => ?_, fun x => ?_⟩, ⟨fun y y' hyy => ?_, fun y => ?_⟩⟩
      · have h : (blockOp T' 0 S - ζ • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS)))
            (incl₁ x : WithLp 2 (H' × HS)) =
            (blockOp T' 0 S - ζ • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) (incl₁ x') :=
          ext_fst_snd ((hC1 (incl₁ x)).trans (hxx.trans (hC1 (incl₁ x')).symm))
            ((hC2 (incl₁ x)).trans (hC2 (incl₁ x')).symm)
        exact congrArg WithLp.fst (hinj h)
      · obtain ⟨z, hz⟩ := hsurj (incl₁ x)
        exact ⟨z.fst, (hC1 z).symm.trans (congrArg WithLp.fst hz)⟩
      · have h : (blockOp T' 0 S - ζ • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS)))
            (incl₂ y : WithLp 2 (H' × HS)) =
            (blockOp T' 0 S - ζ • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) (incl₂ y') :=
          ext_fst_snd ((hC1 (incl₂ y)).trans (hC1 (incl₂ y')).symm)
            ((hC2 (incl₂ y)).trans (hyy.trans (hC2 (incl₂ y')).symm))
        exact congrArg WithLp.snd (hinj h)
      · obtain ⟨z, hz⟩ := hsurj (incl₂ y)
        exact ⟨z.snd, (hC2 z).symm.trans (congrArg WithLp.snd hz)⟩
    · rintro ⟨⟨hAi, hAs⟩, ⟨hBi, hBs⟩⟩
      refine ⟨fun z w hzw => ext_fst_snd (hAi ?_) (hBi ?_), fun w => ?_⟩
      · exact (hC1 z).symm.trans ((congrArg WithLp.fst hzw).trans (hC1 w))
      · exact (hC2 z).symm.trans ((congrArg WithLp.snd hzw).trans (hC2 w))
      · obtain ⟨x, hx⟩ := hAs w.fst
        obtain ⟨y, hy⟩ := hBs w.snd
        exact ⟨WithLp.toLp 2 (x, y), ext_fst_snd ((hC1 _).trans hx) ((hC2 _).trans hy)⟩
  ext ζ
  rw [Set.mem_union]
  have h := key ζ
  tauto

end Spectrum

section Inv

variable [CompleteSpace H'] [CompleteSpace HS] [FiniteDimensional ℂ HS]

omit [CompleteSpace H'] [CompleteSpace HS] [FiniteDimensional ℂ HS] in
theorem fst_pow (T' : H' →L[ℂ] H') (S : HS →L[ℂ] HS) (ω : ℂ) (k : ℕ) (w : WithLp 2 (H' × HS)) :
    (((blockOp T' 0 S - ω • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) ^ k) w).fst =
      ((T' - ω • (1 : H' →L[ℂ] H')) ^ k) w.fst := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    simp [fst_blockOp]

omit [CompleteSpace H'] [CompleteSpace HS] [FiniteDimensional ℂ HS] in
theorem snd_pow (T' : H' →L[ℂ] H') (S : HS →L[ℂ] HS) (ω : ℂ) (k : ℕ) (w : WithLp 2 (H' × HS)) :
    (((blockOp T' 0 S - ω • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) ^ k) w).snd =
      ((S - ω • (1 : HS →L[ℂ] HS)) ^ k) w.snd := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    simp [snd_blockOp]

omit [CompleteSpace HS] [FiniteDimensional ℂ HS] in
theorem nOp_pow_apply (S : HS →L[ℂ] HS) (ω : ℂ) (k : ℕ) (y : HS) :
    (ThmBFin.nOp S ω ^ k) y = ((S - ω • (1 : HS →L[ℂ] HS)) ^ k) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_apply_eq_comp, ih, ThmBFin.nOp_apply]
    simp

/-- (`eq:prodlat`) Every `N ∈ Lat (T' ⊕ S)` contains `(x, 0)` for each `(x, y) ∈ N`. -/
theorem incl₁_fst_mem {T' : H' →L[ℂ] H'} {S : HS →L[ℂ] HS} {ω : ℂ} (hfin : (Lat T').Finite)
    (hω : ω ∉ spectrum ℂ T') (hS : spectrum ℂ S = {ω}) {N : Submodule ℂ (WithLp 2 (H' × HS))}
    (hN : N ∈ Lat (blockOp T' 0 S)) {z : WithLp 2 (H' × HS)} (hz : z ∈ N) :
    (incl₁ z.fst : WithLp 2 (H' × HS)) ∈ N := by
  have hN' : N.comap ((incl₁ : H' →L[ℂ] WithLp 2 (H' × HS)) : H' →ₗ[ℂ] WithLp 2 (H' × HS)) ∈ Lat T' :=
    comap_incl₁_mem_Lat T' 0 S hN
  have hinj : Function.Injective (T' - ω • (1 : H' →L[ℂ] H')) :=
    (ContinuousLinearMap.isUnit_iff_bijective.1 (Op.notMem_spectrum_iff.1 hω)).1
  have hback : ∀ u : H', (T' - ω • (1 : H' →L[ℂ] H')) u ∈
      N.comap ((incl₁ : H' →L[ℂ] WithLp 2 (H' × HS)) : H' →ₗ[ℂ] WithLp 2 (H' × HS)) →
      u ∈ N.comap ((incl₁ : H' →L[ℂ] WithLp 2 (H' × HS)) : H' →ₗ[ℂ] WithLp 2 (H' × HS)) := by
    intro u hu
    have hmap := eq_res H' T' hfin ω hω _ hN'
    rw [← hmap] at hu
    obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.1 hu
    rw [← @hinj w u hwu]
    exact hw
  have hback_pow : ∀ (k : ℕ) (u : H'), ((T' - ω • (1 : H' →L[ℂ] H')) ^ k) u ∈
      N.comap ((incl₁ : H' →L[ℂ] WithLp 2 (H' × HS)) : H' →ₗ[ℂ] WithLp 2 (H' × HS)) →
      u ∈ N.comap ((incl₁ : H' →L[ℂ] WithLp 2 (H' × HS)) : H' →ₗ[ℂ] WithLp 2 (H' × HS)) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rwa [pow_zero, one_apply_eq_self] at hu
    | succ k ih =>
      intro u hu
      rw [pow_succ, mul_apply_eq_comp] at hu
      exact hback u (ih _ hu)
  have hD : ∀ w ∈ N, (blockOp T' 0 S - ω • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) w ∈ N := by
    intro w hw
    rw [sub_apply, smul_apply, one_apply_eq_self]
    exact N.sub_mem (hN.2 w hw) (N.smul_mem ω hw)
  have hDk : ∀ (k : ℕ),
      ((blockOp T' 0 S - ω • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) ^ k) z ∈ N := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_apply_eq_self]
      exact hz
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hD _ ih
  obtain ⟨k, hk⟩ := ThmBFin.nOp_nil S hS z.snd
  have hk' : ((S - ω • (1 : HS →L[ℂ] HS)) ^ k) z.snd = 0 := by
    rw [← nOp_pow_apply]
    exact hk
  have heq : ((blockOp T' 0 S - ω • (1 : WithLp 2 (H' × HS) →L[ℂ] WithLp 2 (H' × HS))) ^ k) z =
      (incl₁ (((T' - ω • (1 : H' →L[ℂ] H')) ^ k) z.fst) : WithLp 2 (H' × HS)) :=
    ext_fst_snd (fst_pow T' S ω k z) ((snd_pow T' S ω k z).trans hk')
  have h1 := hDk k
  rw [heq] at h1
  exact hback_pow k z.fst h1

end Inv

section Iso

variable (T' : H' →L[ℂ] H') (S : HS →L[ℂ] HS)

/-- `(A, B) ↦ A ⊕ B` on `Lat T' × Lat S`. -/
def latProdFun (p : ↥(Lat T') × ↥(Lat S)) : ↥(Lat (blockOp T' 0 S)) :=
  ⟨prodSub (p.1 : Submodule ℂ H') (p.2 : Submodule ℂ HS), prodSub_mem_Lat p.1.2 p.2.2⟩

/-- `N ↦ ({x : (x, 0) ∈ N}, {y : (0, y) ∈ N})`. -/
def latProdInv (N : ↥(Lat (blockOp T' 0 S))) : ↥(Lat T') × ↥(Lat S) :=
  (⟨_, comap_incl₁_mem_Lat T' 0 S N.2⟩, ⟨_, comap_incl₂_mem_Lat' T' S N.2⟩)

/-- **`Lat T' × Lat S ≃o Lat (T' ⊕ S)`**, given (`eq:prodlat`) that every `N ∈ Lat (T' ⊕ S)` is `N ∩ H' ⊕ N ∩ H_S`. -/
def latProd (hinv : ∀ N ∈ Lat (blockOp T' 0 S), ∀ z ∈ N, (incl₁ z.fst : WithLp 2 (H' × HS)) ∈ N) :
    ↥(Lat T') × ↥(Lat S) ≃o ↥(Lat (blockOp T' 0 S)) where
  toFun := latProdFun T' S
  invFun := latProdInv T' S
  left_inv p := Prod.ext (Subtype.ext (comap_incl₁_prodSub _ _)) (Subtype.ext (comap_incl₂_prodSub _ _))
  right_inv N := by
    apply Subtype.ext
    ext z
    show (incl₁ z.fst : WithLp 2 (H' × HS)) ∈ (N : Submodule ℂ (WithLp 2 (H' × HS))) ∧
      (incl₂ z.snd : WithLp 2 (H' × HS)) ∈ (N : Submodule ℂ (WithLp 2 (H' × HS))) ↔
        z ∈ (N : Submodule ℂ (WithLp 2 (H' × HS)))
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (N : Submodule ℂ (WithLp 2 (H' × HS))).add_mem h1 h2
      rwa [← decomp_incl z] at h3
    · intro hz
      have h1 := hinv _ N.2 z hz
      refine ⟨h1, ?_⟩
      have e : (incl₂ z.snd : WithLp 2 (H' × HS)) = z - incl₁ z.fst :=
        eq_sub_of_add_eq' (decomp_incl z).symm
      rw [e]
      exact (N : Submodule ℂ (WithLp 2 (H' × HS))).sub_mem hz h1
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      have h' : prodSub (p.1 : Submodule ℂ H') (p.2 : Submodule ℂ HS) ≤
          prodSub (q.1 : Submodule ℂ H') (q.2 : Submodule ℂ HS) := h
      refine Prod.le_def.2 ⟨?_, ?_⟩
      · show (p.1 : Submodule ℂ H') ≤ q.1
        intro x hx
        have hm : (incl₁ x : WithLp 2 (H' × HS)) ∈ prodSub (p.1 : Submodule ℂ H') (p.2 : Submodule ℂ HS) :=
          mem_prodSub.2 ⟨hx, (p.2 : Submodule ℂ HS).zero_mem⟩
        exact (mem_prodSub.1 (h' hm)).1
      · show (p.2 : Submodule ℂ HS) ≤ q.2
        intro y hy
        have hm : (incl₂ y : WithLp 2 (H' × HS)) ∈ prodSub (p.1 : Submodule ℂ H') (p.2 : Submodule ℂ HS) :=
          mem_prodSub.2 ⟨(p.1 : Submodule ℂ H').zero_mem, hy⟩
        exact (mem_prodSub.1 (h' hm)).2
    · intro h
      obtain ⟨h1, h2⟩ := Prod.le_def.1 h
      have h1' : (p.1 : Submodule ℂ H') ≤ q.1 := h1
      have h2' : (p.2 : Submodule ℂ HS) ≤ q.2 := h2
      show prodSub (p.1 : Submodule ℂ H') (p.2 : Submodule ℂ HS) ≤
        prodSub (q.1 : Submodule ℂ H') (q.2 : Submodule ℂ HS)
      intro z hz
      exact mem_prodSub.2 ⟨h1' (mem_prodSub.1 hz).1, h2' (mem_prodSub.1 hz).2⟩

theorem coe_latProd (hinv : ∀ N ∈ Lat (blockOp T' 0 S), ∀ z ∈ N, (incl₁ z.fst : WithLp 2 (H' × HS)) ∈ N)
    (p : ↥(Lat T') × ↥(Lat S)) :
    ((latProd T' S hinv p : ↥(Lat (blockOp T' 0 S))) : Submodule ℂ (WithLp 2 (H' × HS))) =
      prodSub (p.1 : Submodule ℂ H') (p.2 : Submodule ℂ HS) :=
  rfl

end Iso

section Label

variable [CompleteSpace H'] [CompleteSpace HS] (T' : H' →L[ℂ] H') (S : HS →L[ℂ] HS)

/-- The label of `A ⊕ B ⋖ A' ⊕ B` in `LatL (T' ⊕ S)` is that of `A ⋖ A'` in `LatL T'`. -/
theorem isGapLabel_prodSub_fst {A A' : Submodule ℂ H'} {B : Submodule ℂ HS} (hA : A ∈ Lat T') (hB : B ∈ Lat S)
    (hle : A ≤ A') (l : WithTop ℂ) :
    IsGapLabel (blockOp T' 0 S) (prodSub A B) (prodSub A' B) l ↔ IsGapLabel T' A A' l := by
  have hle' : prodSub A B ≤ prodSub A' B := fun z hz =>
    mem_prodSub.2 ⟨hle (mem_prodSub.1 hz).1, (mem_prodSub.1 hz).2⟩
  have hq : ∀ {A₀ : Submodule ℂ H'}, ∀ z ∈ prodSub A₀ B,
      (incl₁ (WithLp.fstL 2 ℂ H' HS z) : WithLp 2 (H' × HS)) ∈ prodSub A₀ B := fun z hz =>
    mem_prodSub.2 ⟨(mem_prodSub.1 hz).1, B.zero_mem⟩
  have hkey : ∀ z ∈ prodSub A' B, z - (incl₁ (WithLp.fstL 2 ℂ H' HS z) : WithLp 2 (H' × HS)) ∈ prodSub A B := by
    intro z hz
    have e1 : (z - (incl₁ (WithLp.fstL 2 ℂ H' HS z) : WithLp 2 (H' × HS))).fst = 0 := by
      rw [WithLp.sub_fst]
      exact sub_self _
    have e2 : (z - (incl₁ (WithLp.fstL 2 ℂ H' HS z) : WithLp 2 (H' × HS))).snd = z.snd := by
      rw [WithLp.sub_snd]
      exact sub_zero _
    refine mem_prodSub.2 ⟨?_, ?_⟩
    · rw [e1]
      exact A.zero_mem
    · rw [e2]
      exact (mem_prodSub.1 hz).2
  have h := isGapLabel_iff_map (T := blockOp T' 0 S) (incl₁ : H' →L[ℂ] WithLp 2 (H' × HS))
    (WithLp.fstL 2 ℂ H' HS) (fun x => rfl) T' (blockOp_incl₁ T' S) (prodSub_mem_Lat hA hB) hle' (hq) (hq)
    hkey l
  rwa [comap_incl₁_prodSub, comap_incl₁_prodSub] at h

/-- The label of `A ⊕ B ⋖ A ⊕ B'` in `LatL (T' ⊕ S)` is that of `B ⋖ B'` in `LatL S`. -/
theorem isGapLabel_prodSub_snd {A : Submodule ℂ H'} {B B' : Submodule ℂ HS} (hA : A ∈ Lat T') (hB : B ∈ Lat S)
    (hle : B ≤ B') (l : WithTop ℂ) :
    IsGapLabel (blockOp T' 0 S) (prodSub A B) (prodSub A B') l ↔ IsGapLabel S B B' l := by
  have hle' : prodSub A B ≤ prodSub A B' := fun z hz =>
    mem_prodSub.2 ⟨(mem_prodSub.1 hz).1, hle (mem_prodSub.1 hz).2⟩
  have hq : ∀ {B₀ : Submodule ℂ HS}, ∀ z ∈ prodSub A B₀,
      (incl₂ (WithLp.sndL 2 ℂ H' HS z) : WithLp 2 (H' × HS)) ∈ prodSub A B₀ := fun z hz =>
    mem_prodSub.2 ⟨A.zero_mem, (mem_prodSub.1 hz).2⟩
  have hkey : ∀ z ∈ prodSub A B', z - (incl₂ (WithLp.sndL 2 ℂ H' HS z) : WithLp 2 (H' × HS)) ∈ prodSub A B := by
    intro z hz
    have e1 : (z - (incl₂ (WithLp.sndL 2 ℂ H' HS z) : WithLp 2 (H' × HS))).fst = z.fst := by
      rw [WithLp.sub_fst]
      exact sub_zero _
    have e2 : (z - (incl₂ (WithLp.sndL 2 ℂ H' HS z) : WithLp 2 (H' × HS))).snd = 0 := by
      rw [WithLp.sub_snd]
      exact sub_self _
    refine mem_prodSub.2 ⟨?_, ?_⟩
    · rw [e1]
      exact (mem_prodSub.1 hz).1
    · rw [e2]
      exact B.zero_mem
  have h := isGapLabel_iff_map (T := blockOp T' 0 S) (incl₂ : HS →L[ℂ] WithLp 2 (H' × HS))
    (WithLp.sndL 2 ℂ H' HS) (fun y => rfl) S (blockOp_incl₂ T' S) (prodSub_mem_Lat hA hB) hle' (hq) (hq)
    hkey l
  rwa [comap_incl₂_prodSub, comap_incl₂_prodSub] at h

end Label

end

end ThmBSuffB
end FinInv
