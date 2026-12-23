import FinInv.SpecConseq
import FinInv.ThmBGen
import FinInv.Base0Use
import FinInv.MoreB
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Consequences of Theorem A, Remark 2.3, and a remark in Question 8.5

The statements are in `FinInv/SpecConseq.lean`.

* `const_adm`, `all_lattices`, `transitive_spectrum`: the constant labelling `∞` is admissible, and Theorem A
  (`thmA_suff`) applies to it; for the lattice with two elements this gives transitive operators with prescribed
  spectrum.
* `hyperinvariant`: Remark 2.3 (`rem_hyper`), since `T` commutes with itself.
* `split_fd`: if `S` acts on a finite-dimensional space, `Splits T' S` follows from `ThmB.splits_of_lift` with the zero
  space in place of `H` and the minimal polynomial of `S` as `Q`; its zeros are eigenvalues of `S`. The other case
  follows by exchanging the two summands.
-/

namespace FinInv

open ISP Polynomial ThmB ISP.GraphCrit

universe u v

/-- The first sentence after Theorem A, on the constant labelling `∞`. -/
theorem const_adm : stmt_const_adm := by
  intro L _ _ _
  refine ⟨?_, fun h => ⟨fun n c hc => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨t, ht⟩ h
    obtain ⟨i, hi, -⟩ := ht.1 0 (fun _ => ⊥) ⟨rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    exact Nat.not_lt_zero i hi
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (hc.1.symm.trans hc.2.1) h
    · exact ⟨0, hn, rfl⟩
  · exact fun μ x x' s hx => absurd hx.2 WithTop.top_ne_coe
  · exact fun μ x y y' hx => absurd hx.2 WithTop.top_ne_coe
  · exact fun μ x x' y hx => absurd hx.2 WithTop.top_ne_coe
  · exact fun μ ν x x' x'' hx => absurd hx.2 WithTop.top_ne_coe

/-- Every finite lattice with at least two elements occurs with every nonempty compact connected set `Σ`. -/
theorem all_lattices : stmt_all_lattices := by
  intro L _ _ _ h Sig hc hS
  exact thmA_suff L _ Sig hc hS ((const_adm L).2 h) fun x y μ _ ht => absurd ht WithTop.top_ne_coe

/-- Every nonempty compact connected set is the spectrum of a transitive operator on `ℓ²`. -/
theorem transitive_spectrum : stmt_transitive_spectrum := by
  intro Sig hc hS
  obtain ⟨T, hσ, e, -⟩ := all_lattices Bool (by decide) Sig hc hS
  refine ⟨T, hσ, Set.Subset.antisymm (fun N hN => ?_) ?_⟩
  · have hbot : ((e false : ↥(Lat T)) : Submodule ℂ ell2) = ⊥ := by
      have h1 : e false ≤ ⟨⊥, ISP.bot_mem_Lat T⟩ := by
        rw [← e.apply_symm_apply ⟨⊥, ISP.bot_mem_Lat T⟩, e.le_iff_le]
        exact Bool.false_le _
      exact le_bot_iff.1 h1
    have htop : ((e true : ↥(Lat T)) : Submodule ℂ ell2) = ⊤ := by
      have h1 : ⟨⊤, Asm.top_mem_lat T⟩ ≤ e true := by
        rw [← e.apply_symm_apply ⟨⊤, Asm.top_mem_lat T⟩, e.le_iff_le]
        exact Bool.le_true _
      exact top_le_iff.1 h1
    have h2 : ((e (e.symm ⟨N, hN⟩) : ↥(Lat T)) : Submodule ℂ ell2) = N := by rw [e.apply_symm_apply]
    rcases h3 : e.symm ⟨N, hN⟩ with _ | _
    · rw [h3, hbot] at h2
      exact Or.inl h2.symm
    · rw [h3, htop] at h2
      exact Or.inr h2.symm
  · rintro _ (rfl | rfl)
    · exact ISP.bot_mem_Lat T
    · exact Asm.top_mem_lat T

/-- **Remark 2.3**, consequence: `Lat T` is the lattice of the hyperinvariant subspaces. -/
theorem hyperinvariant : stmt_hyperinvariant.{u} := by
  intro H _ _ _ T hfin
  exact Set.Subset.antisymm (fun N hN => ⟨hN.1, fun x hx => hN.2 T rfl x hx⟩)
    fun N hN => ⟨hN.1, fun A hA => rem_hyper H T hfin A hA N hN⟩

/-! ### The splitting for operators on finite-dimensional spaces -/

section Split

variable {H' K : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

/-- `Splits T' S` determines `Lat (T' ⊕ S)`. -/
theorem lat_eq_of_splits {T' : H' →L[ℂ] H'} {S : K →L[ℂ] K} (h : Splits T' S) :
    Lat (blockOp T' 0 S) = {N | ∃ N' ∈ Lat T', ∃ K' ∈ Lat S, N = prodSub N' K'} := by
  refine Set.Subset.antisymm (fun N hN => ?_) ?_
  · obtain ⟨p, hp⟩ := (ThmBSuffB.latProd T' S h).surjective ⟨N, hN⟩
    exact ⟨p.1, p.1.2, p.2, p.2.2, (congrArg Subtype.val hp).symm⟩
  · rintro _ ⟨N', hN', K', hK', rfl⟩
    exact DisjointProof.prodSub_mem_Lat hN' hK'

/-- `Splits` for an operator `S` on a finite-dimensional space with `σ(T') ∩ σ(S) = ∅`. -/
theorem splits_of_fd [CompleteSpace H'] [CompleteSpace K] [FiniteDimensional ℂ K] {T' : H' →L[ℂ] H'} {S : K →L[ℂ] K}
    (hfin : (Lat T').Finite) (hd : Disjoint (spectrum ℂ T') (spectrum ℂ S)) : Splits T' S := by
  set f : Module.End ℂ K := (S : K →ₗ[ℂ] K) with hf
  have hpow : ∀ (k : ℕ) (x : K), (S ^ k) x = (f ^ k) x := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change S ((S ^ k) x) = S ((f ^ k) x)
      rw [ih]
  have hQ : ∀ x, aeval S (minpoly ℂ f) x = 0 := fun x => by
    have h1 : aeval S (minpoly ℂ f) x = aeval f (minpoly ℂ f) x := by
      rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, LinearMap.smul_apply, hpow]
    rw [h1, minpoly.aeval]
    rfl
  -- the zeros of the minimal polynomial are in `σ(S)`
  have hz : ∀ z, (minpoly ℂ f).eval z = 0 → z ∈ spectrum ℂ S := fun z h => by
    obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_of_isRoot h).exists_hasEigenvector
    by_contra hzS
    have h1 := (ContinuousLinearMap.isUnit_iff_bijective.1 (Op.notMem_spectrum_iff.1 hzS)).1
    refine hx.2 (h1 ?_)
    rw [map_zero]
    change S x - z • x = 0
    rw [sub_eq_zero]
    exact hx.apply_eq_smul
  have h0 : Splits T' (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0)) := by
    intro N _ z hz
    have h1 : (incl₁ z.fst : WithLp 2 (H' × EuclideanSpace ℂ (Fin 0))) = z :=
      (WithLp.linearEquiv 2 ℂ (H' × EuclideanSpace ℂ (Fin 0))).injective (Prod.ext rfl (Subsingleton.elim _ _))
    rwa [h1]
  exact splits_of_lift (X' := 0) (G := 0) (Q := minpoly ℂ f) (fun _ => Subsingleton.elim _ _)
    (fun r => by rw [hQ]; rfl) hfin (fun z hz' h => Set.disjoint_left.1 hd hz' (hz z h)) h0

/-- The exchange of the two summands. -/
noncomputable def swapL : WithLp 2 (K × H') →L[ℂ] WithLp 2 (H' × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H' K).symm.toContinuousLinearMap ∘L
    ((WithLp.sndL 2 ℂ K H').prod (WithLp.fstL 2 ℂ K H'))

theorem swapL_apply (z : WithLp 2 (K × H')) : swapL z = (WithLp.toLp 2 (z.snd, z.fst) : WithLp 2 (H' × K)) := rfl

/-- `Splits` is symmetric. -/
theorem splits_symm {T' : H' →L[ℂ] H'} {S : K →L[ℂ] K} (h : Splits S T') : Splits T' S := by
  intro N hN z hz
  have h1 : N.comap
      ((swapL : WithLp 2 (K × H') →L[ℂ] WithLp 2 (H' × K)) : WithLp 2 (K × H') →ₗ[ℂ] WithLp 2 (H' × K)) ∈
      Lat (blockOp S 0 T') := by
    refine ⟨hN.1.preimage (swapL : WithLp 2 (K × H') →L[ℂ] WithLp 2 (H' × K)).continuous, fun x hx => ?_⟩
    have h2 := hN.2 _ hx
    change swapL (blockOp S 0 T' x) ∈ N
    have h3 : (swapL (blockOp S 0 T' x) : WithLp 2 (H' × K)) = blockOp T' 0 S (swapL x) := by
      rw [ThmB.blockOp_apply, ThmB.blockOp_apply, swapL_apply, swapL_apply]
      rfl
    rw [h3]
    exact h2
  have h2 : (WithLp.toLp 2 ((0 : H'), z.snd) : WithLp 2 (H' × K)) ∈ N := h _ h1 (WithLp.toLp 2 (z.snd, z.fst)) hz
  have h3 := N.sub_mem hz h2
  have h4 : z - WithLp.toLp 2 ((0 : H'), z.snd) = (incl₁ z.fst : WithLp 2 (H' × K)) := by
    refine (WithLp.linearEquiv 2 ℂ (H' × K)).injective (Prod.ext ?_ ?_)
    · exact sub_zero z.fst
    · exact sub_self z.snd
  rwa [h4] at h3

end Split

/-- The remark in Question 8.5 on operators on finite-dimensional spaces. -/
theorem split_fd : stmt_split_fd.{u, v} := by
  intro H' _ _ _ K _ _ _ T' S hT hS hd hfd
  refine lat_eq_of_splits ?_
  rcases hfd with hfd | hfd
  · exact splits_symm (splits_of_fd hS hd.symm)
  · exact splits_of_fd hT hd

end FinInv
