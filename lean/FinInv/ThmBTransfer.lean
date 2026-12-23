import FinInv.Base0Main
import FinInv.SevMainC
import FinInv.OpF
import FinInv.ThmBSuffB

/-!
# Splitting of the closed invariant subspaces of `T' ⊕ S`

`Splits T' S` says that every `N ∈ Lat (T' ⊕ S)` contains `(x, 0)` for each `(x, y) ∈ N`; this is (7.1)
(`eq:prodlat`) of T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295),
that is, `Lat (T' ⊕ S) = {N' ⊕ K : N' ∈ Lat T', K ∈ Lat S}`.

* `splits_of_lift`: let `X : R → H` and `G : H → R` be bounded, `X S = T X` and `G X = Q(S)` for a polynomial `Q`
  without zeros on `σ(T')`, and let `Lat T'` be finite. Then `Splits T' T` implies `Splits T' S`. For `N ∈ Lat (T' ⊕ S)`
  the closure `N₁` of `(1 ⊕ X) N` is in `Lat (T' ⊕ T)`, and `Q(T') ⊕ G` maps `(1 ⊕ X) N` into `N` and hence `N₁`
  into `N`. So `(Q(T') x, 0) ∈ N` for `(x, y) ∈ N`. The closure `N'` of the set of these `x` is in `Lat T'`, and
  `Q(T') N' = N'` (`map_aeval_eq`), so `(x, 0) ∈ N`. In the paper this step is part of the proof of the
  sufficiency in Theorem B; the printed argument is a different one and uses the form `N' ⊕ H_m` of the elements of
  `Lat (T' ⊕ T)`.
* `splits_of_onto`: if `P` is bounded and onto and `P S = S₀ P`, then `Splits T' S` implies `Splits T' S₀`.
* `compress_onto`: the compression of `S` to `𝓛₀^⊥`, identified with `ℓ²` (`compress_ell2`), with such a map `P`.
* `prod_split`: if `Splits T' S`, then `LatL (T' ⊕ S)` is the product of `LatL T'` and `LatL S`.
-/

namespace FinInv
namespace ThmB

open Polynomial ISP ISP.GraphCrit ISP.DisjointProof

/-- Every closed invariant subspace of `T' ⊕ S` contains `(x, 0)` for each of its elements `(x, y)`. -/
def Splits {H' H : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T' : H' →L[ℂ] H') (S : H →L[ℂ] H) : Prop :=
  ∀ N ∈ Lat (blockOp T' 0 S), ∀ z ∈ N, (incl₁ z.fst : WithLp 2 (H' × H)) ∈ N

/-- If `Lat T'` is finite and `Q` has no zero on `σ(T')`, then `Q(T') W = W` for all `W ∈ Lat T'`. -/
theorem map_aeval_eq {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {T' : H' →L[ℂ] H'} (hfin : (Lat T').Finite) {Q : ℂ[X]} (hQ : ∀ z ∈ spectrum ℂ T', Q.eval z ≠ 0) {W : Submodule ℂ H'}
    (hW : W ∈ Lat T') : W.map ((aeval T' Q : H' →L[ℂ] H') : H' →ₗ[ℂ] H') = W := by
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∉ spectrum ℂ T') →
      W.map ((aeval T' (s.map fun a => X - C a).prod : H' →L[ℂ] H') : H' →ₗ[ℂ] H') = W := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.map_zero, Multiset.prod_zero, map_one]
      exact Submodule.map_id W
    | cons a s ih =>
      intro h
      have h1 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
      have h2 := eq_res H' T' hfin a (h a (Multiset.mem_cons_self a s)) W hW
      have h3 : ((aeval T' ((a ::ₘ s).map fun a => X - C a).prod : H' →L[ℂ] H') : H' →ₗ[ℂ] H') =
          ((T' - a • (1 : H' →L[ℂ] H') : H' →L[ℂ] H') : H' →ₗ[ℂ] H') ∘ₗ
            ((aeval T' (s.map fun a => X - C a).prod : H' →L[ℂ] H') : H' →ₗ[ℂ] H') := by
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
        rfl
      rw [h3, Submodule.map_comp, h1, h2]
  by_cases hQ0 : Q = 0
  · -- then `σ(T') = ∅` and `H' = 0`
    have hs : Subsingleton (H' →L[ℂ] H') := by
      by_contra hn
      have := not_subsingleton_iff_nontrivial.1 hn
      obtain ⟨z, hz⟩ := spectrum.nonempty T'
      exact hQ z hz (by rw [hQ0, eval_zero])
    have h1 : (aeval T' Q : H' →L[ℂ] H') = 1 := Subsingleton.elim _ _
    rw [h1]
    exact Submodule.map_id W
  have h1 : Q = C Q.leadingCoeff * (Q.roots.map fun a => X - C a).prod :=
    (C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree).symm
  have h2 := key Q.roots fun a ha h => hQ a h ((mem_roots hQ0).1 ha)
  have h3 : ((aeval T' Q : H' →L[ℂ] H') : H' →ₗ[ℂ] H') = Q.leadingCoeff •
      ((aeval T' (Q.roots.map fun a => X - C a).prod : H' →L[ℂ] H') : H' →ₗ[ℂ] H') := by
    conv_lhs => rw [h1, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl
  rw [h3, Submodule.map_smul _ _ _ (leadingCoeff_ne_zero.2 hQ0), h2]

section Transfer

variable {H' H R : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [NormedAddCommGroup R] [InnerProductSpace ℂ R]

/-- The operator `A ⊕ X` between Hilbert sums. -/
noncomputable def sumMap (A : H' →L[ℂ] H') (X : R →L[ℂ] H) : WithLp 2 (H' × R) →L[ℂ] WithLp 2 (H' × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H' H).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.fstL 2 ℂ H' R).prod (X ∘L WithLp.sndL 2 ℂ H' R))

theorem sumMap_apply (A : H' →L[ℂ] H') (X : R →L[ℂ] H) (z : WithLp 2 (H' × R)) :
    sumMap A X z = WithLp.toLp 2 (A z.fst, X z.snd) := rfl

theorem blockOp_apply (T' : H' →L[ℂ] H') (S : R →L[ℂ] R) (z : WithLp 2 (H' × R)) :
    blockOp T' 0 S z = WithLp.toLp 2 (T' z.fst, S z.snd) := by
  have h : blockOp T' 0 S z = WithLp.toLp 2 (T' z.fst + (0 : R →L[ℂ] H') z.snd, S z.snd) := rfl
  rw [h, zero_apply, add_zero]

/-- `q(T' ⊕ S) = q(T') ⊕ q(S)`. -/
theorem aeval_blockOp (T' : H' →L[ℂ] H') (S : R →L[ℂ] R) (q : ℂ[X]) (z : WithLp 2 (H' × R)) :
    aeval (blockOp T' 0 S) q z = WithLp.toLp 2 (aeval T' q z.fst, aeval S q z.snd) := by
  have h1 := Base0.aeval_intertwine (B := blockOp T' 0 S) (T := T') (WithLp.fstL 2 ℂ H' R)
    (fun x => by rw [blockOp_apply]; rfl) q z
  have h2 := Base0.aeval_intertwine (B := blockOp T' 0 S) (T := S) (WithLp.sndL 2 ℂ H' R)
    (fun x => by rw [blockOp_apply]; rfl) q z
  exact (WithLp.linearEquiv 2 ℂ (H' × R)).injective (Prod.ext h1 h2)

/-- The closure of the image of an invariant subspace is closed and invariant. -/
theorem closure_map_mem_Lat {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {B : E →L[ℂ] E} {T : F →L[ℂ] F} (π : E →L[ℂ] F) (h : ∀ x, π (B x) = T (π x))
    {N : Submodule ℂ E} (hN : ∀ x ∈ N, B x ∈ N) : (N.map (π : E →ₗ[ℂ] F)).topologicalClosure ∈ Lat T := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun x hx => ?_⟩
  have h1 : (N.map (π : E →ₗ[ℂ] F)).topologicalClosure ≤
      (N.map (π : E →ₗ[ℂ] F)).topologicalClosure.comap (T : F →ₗ[ℂ] F) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨B y, hN y hy, h y⟩
  exact h1 hx

/-- **Transfer to an operator range.** Let `T'`, `T`, `S` be bounded operators on `H'`, `H`, `R`, where `H'` is complete
and `Lat T'` is finite; `H` and `R` need not be complete. Let `X' : R → H` and `G : H → R` be bounded with `X' S = T X'`
and `G X' = Q(S)`, where `Q` is a polynomial without zeros on `σ(T')`. If every closed invariant subspace of `T' ⊕ T`
contains `(x, 0)` for each of its elements `(x, y)`, the same holds for `T' ⊕ S`.

Proof. Let `N ∈ Lat (T' ⊕ S)` and `(x, y) ∈ N`. The closure `N₁` of `(1 ⊕ X') N` is in `Lat (T' ⊕ T)` and contains
`(x, X' y)`, hence `(x, 0)`. The operator `Q(T') ⊕ G` maps `(1 ⊕ X') N` into `N`, because
`(Q(T') ⊕ G) (1 ⊕ X') = Q(T') ⊕ Q(S) = Q(T' ⊕ S)`. As `N` is closed, it maps `N₁` into `N`, and so `(Q(T') x, 0) ∈ N`.
Let `N'` be the closure of the set of the first components of the elements of `N`, and `K = {x : (x, 0) ∈ N}`. We have
shown that `Q(T') N' ⊆ K`. As `N' ∈ Lat T'`, `Q(T') N' = N'` (`map_aeval_eq`), so `N' ⊆ K`. -/
theorem splits_of_lift [CompleteSpace H'] {T' : H' →L[ℂ] H'} {T : H →L[ℂ] H} {S : R →L[ℂ] R} {X' : R →L[ℂ] H}
    {G : H →L[ℂ] R} {Q : ℂ[X]} (hXS : ∀ r, X' (S r) = T (X' r)) (hGX : ∀ r, G (X' r) = aeval S Q r)
    (hfin : (Lat T').Finite) (hQ : ∀ z ∈ spectrum ℂ T', Q.eval z ≠ 0) (h : Splits T' T) : Splits T' S := by
  intro N hN z hz
  -- `(Q(T') x, 0) ∈ N` for `(x, y) ∈ N`
  have h1 : ∀ z ∈ N, (incl₁ (aeval T' Q z.fst) : WithLp 2 (H' × R)) ∈ N := fun z hz => by
    have h2 := closure_map_mem_Lat (B := blockOp T' 0 S) (T := blockOp T' 0 T) (sumMap (1 : H' →L[ℂ] H') X')
      (fun x => by
        rw [blockOp_apply, blockOp_apply, sumMap_apply, sumMap_apply]
        change WithLp.toLp 2 (T' x.fst, X' (S x.snd)) = WithLp.toLp 2 (T' x.fst, T (X' x.snd))
        rw [hXS]) hN.2
    have h3 := h _ h2 _ (Submodule.le_topologicalClosure _ ⟨z, hz, rfl⟩)
    have h4 : (N.map (sumMap (1 : H' →L[ℂ] H') X' : WithLp 2 (H' × R) →ₗ[ℂ] WithLp 2 (H' × H))).topologicalClosure ≤
        N.comap (sumMap (aeval T' Q) G : WithLp 2 (H' × H) →ₗ[ℂ] WithLp 2 (H' × R)) := by
      refine Submodule.topologicalClosure_minimal _ ?_ (hN.1.preimage (sumMap (aeval T' Q) G).continuous)
      rintro _ ⟨y, hy, rfl⟩
      have h5 := Op.aeval_mem hN.2 Q y hy
      rw [aeval_blockOp, ← hGX] at h5
      exact h5
    have h5 : (WithLp.toLp 2 (aeval T' Q z.fst, G 0) : WithLp 2 (H' × R)) ∈ N := h4 h3
    rw [map_zero] at h5
    exact h5
  have hK : N.comap (incl₁ : H' →L[ℂ] WithLp 2 (H' × R)).toLinearMap ∈ Lat T' := comap_incl₁_mem_Lat T' 0 S hN
  have h2 := closure_map_mem_Lat (B := blockOp T' 0 S) (T := T') (WithLp.fstL 2 ℂ H' R)
    (fun x => by rw [blockOp_apply]; rfl) hN.2
  have h3 : z.fst ∈ (N.map (WithLp.fstL 2 ℂ H' R : WithLp 2 (H' × R) →ₗ[ℂ] H')).topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨z, hz, rfl⟩
  rw [← map_aeval_eq hfin hQ h2] at h3
  obtain ⟨x, hx, hx'⟩ := h3
  have h4 : (N.map (WithLp.fstL 2 ℂ H' R : WithLp 2 (H' × R) →ₗ[ℂ] H')).topologicalClosure ≤
      (N.comap (incl₁ : H' →L[ℂ] WithLp 2 (H' × R)).toLinearMap).comap
        ((aeval T' Q : H' →L[ℂ] H') : H' →ₗ[ℂ] H') := by
    refine Submodule.topologicalClosure_minimal _ ?_ (hK.1.preimage (aeval T' Q : H' →L[ℂ] H').continuous)
    rintro _ ⟨y, hy, rfl⟩
    exact h1 y hy
  have h5 := h4 hx
  rw [← hx']
  exact h5

/-- **Transfer to a quotient.** Let `P : R → H` be bounded and onto with `P S = S₀ P`. If every closed invariant
subspace of `T' ⊕ S` contains `(x, 0)` for each of its elements `(x, y)`, the same holds for `T' ⊕ S₀`.

Proof. For `N ∈ Lat (T' ⊕ S₀)` the preimage `(1 ⊕ P)⁻¹ N` is in `Lat (T' ⊕ S)`. If `(x, y) ∈ N` and `y = P r`, it
contains `(x, r)`, hence `(x, 0)`, and so `(x, 0) ∈ N`. -/
theorem splits_of_onto {T' : H' →L[ℂ] H'} {S : R →L[ℂ] R} {S₀ : H →L[ℂ] H} (P : R →L[ℂ] H)
    (hP : Function.Surjective P) (hPS : ∀ r, P (S r) = S₀ (P r)) (h : Splits T' S) : Splits T' S₀ := by
  intro N hN z hz
  have h1 : N.comap (sumMap (1 : H' →L[ℂ] H') P : WithLp 2 (H' × R) →ₗ[ℂ] WithLp 2 (H' × H)) ∈
      Lat (blockOp T' 0 S) := by
    refine ⟨hN.1.preimage (sumMap (1 : H' →L[ℂ] H') P).continuous, fun x hx => ?_⟩
    have h2 := hN.2 _ hx
    change sumMap (1 : H' →L[ℂ] H') P (blockOp T' 0 S x) ∈ N
    have h3 : sumMap (1 : H' →L[ℂ] H') P (blockOp T' 0 S x) = blockOp T' 0 S₀ (sumMap (1 : H' →L[ℂ] H') P x) := by
      rw [blockOp_apply, blockOp_apply, sumMap_apply, sumMap_apply]
      change WithLp.toLp 2 (T' x.fst, P (S x.snd)) = WithLp.toLp 2 (T' x.fst, S₀ (P x.snd))
      rw [hPS]
    rw [h3]
    exact h2
  obtain ⟨r, hr⟩ := hP z.snd
  have h2 : (WithLp.toLp 2 (z.fst, r) : WithLp 2 (H' × R)) ∈
      N.comap (sumMap (1 : H' →L[ℂ] H') P : WithLp 2 (H' × R) →ₗ[ℂ] WithLp 2 (H' × H)) := by
    change (WithLp.toLp 2 (z.fst, P r) : WithLp 2 (H' × H)) ∈ N
    rw [hr]
    exact hz
  have h3 : (WithLp.toLp 2 (z.fst, P 0) : WithLp 2 (H' × H)) ∈ N := h _ h1 _ h2
  rw [map_zero] at h3
  exact h3

end Transfer

/-! ### The compression to `𝓛₀^⊥` -/

open ISP.FunctorIII Op in
/-- `compress_ell2` (`FinInv/OpF.lean`), with a bounded map `P` of `R` onto `ℓ²` such that `P S = T P`. -/
theorem compress_onto (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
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
      Function.Surjective P ∧ ∀ r, P (S r) = T (P r) := by
  obtain ⟨U⟩ := exists_unitary_ell2 (↥(L₀ : Submodule ℂ R)ᗮ) hinf
  set K := (L₀ : Submodule ℂ R)ᗮ with hK
  refine ⟨DistG1.conjOp U (compression S K), (compIso L₀.2).symm.trans (latConj U (compression S K)),
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L K.orthogonalProjectionOnto, ?_, ?_, fun y => ?_, fun r => ?_⟩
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
  · refine ⟨(U.symm y : K), ?_⟩
    change U (K.orthogonalProjectionOnto ((U.symm y : K) : R)) = y
    rw [proj_self, U.apply_symm_apply]
  · change U (K.orthogonalProjectionOnto (S r)) = U (compression S K (U.symm (U (K.orthogonalProjectionOnto r))))
    rw [U.symm_apply_apply]
    refine congrArg U ?_
    change K.orthogonalProjectionOnto (S r) = K.orthogonalProjectionOnto (S (K.orthogonalProjectionOnto r : R))
    have h1 : S (r - (K.orthogonalProjectionOnto r : R)) ∈ (L₀ : Submodule ℂ R) :=
      L₀.2.2 _ (sub_proj_mem L₀.2.1 r)
    have h2 : K.orthogonalProjectionOnto (S (r - (K.orthogonalProjectionOnto r : R))) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.le_orthogonal_orthogonal _ h1)
    rw [map_sub, map_sub] at h2
    exact sub_eq_zero.1 h2

/-! ### The product -/

open ThmBSuffB in
/-- If `Splits T' S`, then `LatL (T' ⊕ S)` is the product of `LatL T'` and `LatL S`. -/
theorem prod_split {H' HS : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [NormedAddCommGroup HS] [InnerProductSpace ℂ HS] [CompleteSpace HS] {T' : H' →L[ℂ] H'} {S : HS →L[ℂ] HS}
    (hsp : Splits T' S) {L' Ls L : Type} [PartialOrder L'] [PartialOrder Ls] [PartialOrder L] {t' : L' → L' → WithTop ℂ}
    {ts : Ls → Ls → WithTop ℂ} (hL' : IsLatL T' L' t') (hLs : IsLatL S Ls ts) {t : L → L → WithTop ℂ}
    (e : L ≃o L' × Ls) (he : ∀ x y : L, x ⋖ y →
      ((e x).2 = (e y).2 → t x y = t' (e x).1 (e y).1) ∧ ((e x).1 = (e y).1 → t x y = ts (e x).2 (e y).2)) :
    IsLatL (blockOp T' 0 S) L t := by
  obtain ⟨e', he'⟩ := hL'
  obtain ⟨es, hes⟩ := hLs
  let E : L ≃o ↥(Lat (blockOp T' 0 S)) := e.trans ((bProdIso e' es).trans (latProd T' S hsp))
  refine ⟨E, fun x y hxy => ?_⟩
  have hcov : ((e x).1, (e x).2) ⋖ ((e y).1, (e y).2) := (apply_covBy_apply_iff e).2 hxy
  have hEx : ((E x : ↥(Lat (blockOp T' 0 S))) : Submodule ℂ (WithLp 2 (H' × HS))) =
      prodSub ((e' (e x).1 : ↥(Lat T')) : Submodule ℂ H') ((es (e x).2 : ↥(Lat S)) : Submodule ℂ HS) := rfl
  have hEy : ((E y : ↥(Lat (blockOp T' 0 S))) : Submodule ℂ (WithLp 2 (H' × HS))) =
      prodSub ((e' (e y).1 : ↥(Lat T')) : Submodule ℂ H') ((es (e y).2 : ↥(Lat S)) : Submodule ℂ HS) := rfl
  rw [hEx, hEy]
  rcases Prod.mk_covBy_mk_iff.1 hcov with ⟨hc, h2⟩ | ⟨hc, h1⟩
  · rw [← h2, (he x y hxy).1 h2]
    exact (isGapLabel_prodSub_fst T' S (e' (e x).1).2 (es (e x).2).2 (e'.le_iff_le.2 hc.le) _).2 (he' _ _ hc)
  · rw [← h1, (he x y hxy).2 h1]
    exact (isGapLabel_prodSub_snd T' S (e' (e x).1).2 (es (e x).2).2 (es.le_iff_le.2 hc.le) _).2 (hes _ _ hc)

end ThmB
end FinInv
