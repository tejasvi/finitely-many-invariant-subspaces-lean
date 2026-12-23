import FinInv.Base0I
import ISP.DisjointAux
import ISP.Graph

/-!
# The lattice of `T' ⊕ T`

`T'` is a bounded operator on a Hilbert space `ℋ'` with `0 ∉ σ(T')`, and `T` is the limit operator of a tower whose
polynomials are small at `T'` (`FinInv/Base0E.lean`).

* `aeval_intertwine`: `π B = T π` implies `π q(B) = q(T) π` for polynomials `q`.
* `lat_sum`: `Lat (T' ⊕ T) = {N' ⊕ H_c : N' ∈ Lat T', c ∈ M}`, (4.2) (`eq:split-sum`) of T. S. Tomar, "Operators with
  finitely many invariant subspaces". Let `N ∈ Lat (T' ⊕ T)`. For `(v', v) ∈ N` and `(w', w) ⊥ N` one has
  `⟨q(T) v, w⟩ = -⟨q(T') v', w'⟩` for every polynomial `q`, so `exists_pair` gives `c` with `v ∈ H_c` and `w ⊥ H_c`. By
  `exists_index` one `c` serves for all these vectors. So `0 ⊕ H_c ⊆ N`, and `v ∈ H_c` for all `(v', v) ∈ N`. This is
  not the printed argument, which takes the greatest `e` with `0 ⊕ H_e ⊆ N`.
* `thm_base_normalized`: Theorem 4.1 for `Σ` and `T'` in normal position.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial ISP ISP.Base41 ISP.GraphCrit

theorem aeval_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {B : E →L[ℂ] E} {T : F →L[ℂ] F} (π : E →L[ℂ] F) (h : ∀ x, π (B x) = T (π x)) (q : ℂ[X]) (x : E) :
    π (aeval B q x) = aeval T q (π x) := by
  have hpow : ∀ (k : ℕ) (x : E), π ((B ^ k) x) = (T ^ k) (π x) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change π (B ((B ^ k) x)) = T ((T ^ k) (π x))
      rw [h, ih]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, smul_apply, map_smul, hpow]

section Sum

variable {M : Type} [Lattice M] [BoundedOrder M] [Fintype M] [DecidableEq M]

variable {Sig : Set ℂ} {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {T' : H' →L[ℂ] H'} {𝒯 : Tower (Idx M) Sig T'} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emb 𝒯 H)
  (hinf : ∀ i b c : Idx M, i.1 ≤ b.1 ⊔ c.1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ 𝒯.rel m = (i, b, c)) (hM : (⊥ : M) ≠ ⊤)
include hinf hM

/-- **(4.2)**: the closed invariant subspaces of `T' ⊕ T`. -/
theorem lat_sum : Lat (blockOp T' 0 e.T) = {N | ∃ N' ∈ Lat T', ∃ c : M, N = prodSub N' (Hsub e c)} := by
  refine Set.Subset.antisymm (fun N hN => ?_) ?_
  · have hNc : CompleteSpace N := hN.1.completeSpace_coe
    set B := blockOp T' 0 e.T with hB
    have h1 : ∀ x, WithLp.fstL 2 ℂ H' H (B x) = T' (WithLp.fstL 2 ℂ H' H x) := fun x => by
      change (B x).fst = T' x.fst
      rw [hB, blockOp_fst, zero_apply, add_zero]
    have h2 : ∀ x, WithLp.sndL 2 ℂ H' H (B x) = e.T (WithLp.sndL 2 ℂ H' H x) := fun x => blockOp_snd T' 0 e.T x
    obtain ⟨c, h3, h4⟩ := exists_index N (WithLp.sndL 2 ℂ H' H : WithLp 2 (H' × H) →ₗ[ℂ] H) (Hsub e)
      fun u hu w hw => exists_pair e hinf hM (v := u.snd) (w := w.snd) (C := ‖w.fst‖ * ‖u.fst‖) (by positivity)
        fun q _ => by
          have h5 := Submodule.inner_left_of_mem_orthogonal (Op.aeval_mem hN.2 q u hu) hw
          rw [WithLp.prod_inner_apply] at h5
          have h6 : (aeval B q u).fst = aeval T' q u.fst := aeval_intertwine (WithLp.fstL 2 ℂ H' H) h1 q u
          have h7 : (aeval B q u).snd = aeval e.T q u.snd := aeval_intertwine (WithLp.sndL 2 ℂ H' H) h2 q u
          have h8 : inner ℂ w.snd (aeval e.T q u.snd) = -inner ℂ w.fst (aeval T' q u.fst) := by
            rw [← h6, ← h7]
            exact eq_neg_of_add_eq_zero_right h5
          rw [h8, norm_neg]
          refine (norm_inner_le_norm _ _).trans ?_
          rw [mul_assoc, mul_comm ‖u.fst‖]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    -- `0 ⊕ H_c ⊆ N`
    have h5 : ∀ y ∈ Hsub e c, (WithLp.toLp 2 ((0 : H'), y) : WithLp 2 (H' × H)) ∈ N := fun y hy => by
      rw [← N.orthogonal_orthogonal]
      refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
      rw [WithLp.prod_inner_apply]
      change inner ℂ w.fst (0 : H') + inner ℂ w.snd y = 0
      rw [inner_zero_right, zero_add]
      exact Submodule.inner_left_of_mem_orthogonal hy (h4 w hw)
    refine ⟨_, comap_incl₁_mem_Lat T' 0 e.T hN, c, ?_⟩
    ext z
    have hz : z = (WithLp.toLp 2 (z.fst, (0 : H)) : WithLp 2 (H' × H)) + WithLp.toLp 2 ((0 : H'), z.snd) := by
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    change z ∈ N ↔ (WithLp.toLp 2 (z.fst, (0 : H)) : WithLp 2 (H' × H)) ∈ N ∧ z.snd ∈ Hsub e c
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h6 : z.snd ∈ Hsub e c := h3 z h
      refine ⟨?_, h6⟩
      have h7 := N.sub_mem h (h5 _ h6)
      rwa [sub_eq_of_eq_add hz] at h7
    · rw [hz]
      exact N.add_mem h.1 (h5 _ h.2)
  · rintro _ ⟨N', hN', c, rfl⟩
    exact DisjointProof.prodSub_mem_Lat hN' ⟨e.isClosed_HH _, fun _ hy => e.T_mem_HH hy⟩

end Sum

/-- **Theorem 4.1** for `Σ` and `T'` in normal position: `0 ∈ Σ ⊆ {|z| ≤ 1/8}`, `0 ∉ σ(T')`, and `|z - z₀| ≤ |z₀|` on
`Σ` and on `σ(T')`, where `z₀ ≠ 0`. -/
theorem thm_base_normalized (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (hM : (⊥ : M) ≠ ⊤) {Sig : Set ℂ}
    (hSc : IsCompact Sig) (hS : IsConnected Sig) (hS0 : (0 : ℂ) ∈ Sig) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hSz : ∀ z ∈ Sig, ‖z - z₀‖ ≤ ‖z₀‖) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (T' : H' →L[ℂ] H') (hT0 : (0 : ℂ) ∉ spectrum ℂ T')
    (hTz : ∀ z ∈ spectrum ℂ T', ‖z - z₀‖ ≤ ‖z₀‖) :
    ∃ (T : ell2 →L[ℂ] ell2) (Hm : M → Submodule ℂ ell2), GPBase T Hm ∧ spectrum ℂ T = Sig ∧
      (∀ z ∈ Sig, InGenPos (T - z • (1 : ell2 →L[ℂ] ell2)) Hm) ∧
      Lat (blockOp T' 0 T) = {N | ∃ N' ∈ Lat T', ∃ m : M, N = prodSub N' (Hm m)} := by
  classical
  obtain ⟨rel, h1, h2⟩ := exists_rel hM
  obtain ⟨ζ, hζ1, hζ2⟩ := exists_points hS.nonempty
  have : Nonempty (Idx M) := ⟨⟨⊤, hM.symm⟩⟩
  obtain ⟨𝒯, rfl, rfl⟩ := exists_tower hS hS0 hz₀ hSz hS8 T' hT0 hTz rel hζ1
  obtain ⟨e⟩ := exists_emb 𝒯
  exact ⟨e.T, Hsub e, gpBase e h1 h2 hM, spectrum_eq e h1 h2 hM hSc.isClosed hS0 hζ2, fun z hz =>
    inGenPos_sub e h1 h2 hM hζ2 hz, lat_sum e h2 hM⟩

end FinInv.Base0
