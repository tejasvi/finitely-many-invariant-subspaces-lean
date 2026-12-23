import FinInv.Base0H
import FinInv.OpC
import ISP.Base41O

/-!
# The lattice of the limit operator for a general connected set `Σ`

`M` is a finite lattice with `⊥ ≠ ⊤` and `I = {m : M // m ≠ ⊥}`; `Σ` is a compact connected set with `0 ∈ Σ ⊆ {|z| ≤
1/8}` and `|z - z₀| ≤ |z₀|` on `Σ` for some `z₀ ≠ 0`. The statements up to `gpBase` and their proofs follow
`ISP/Base41O.lean`, for the towers of `FinInv/Base0F.lean`.

* `exists_points`: a sequence in `Σ` that comes close to every point of `Σ` at infinitely many odd places.
* `exists_tower`: a tower that treats given relations and given points of `Σ`.
* `exists_index`: one index for all vectors of a subspace and of its orthogonal complement.
* `Hsub e a = HH {i ≤ a}`; `lat_eq`: every closed invariant subspace of `T` is some `H_c`; `gpBase`: the standing
  hypotheses.
* `Lat_smul_add`, `gpBase_congr`: `c T + a` has the same closed invariant subspaces as `T`, for `c ≠ 0`.
* `inGenPos_sub`: `T - z` is in general position for every `z ∈ Σ`. The unit vectors `r_k` of the property `free` of the
  steps are in `H_c`, almost orthogonal to `H_d`, and `(T - z)^* r_k → 0` along a sequence of steps; this contradicts
  the estimate of `lem_genposeq` (`ISP/GenPosD.lean`), applied to `T - z`.
* `spectrum_eq`: `σ(T) = Σ`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial Filter Topology ISP ISP.Base41

/-! ### The sequence of points and the tower -/

theorem exists_points {Sig : Set ℂ} (hS : Sig.Nonempty) : ∃ ζ : ℕ → ℂ, (∀ n, ζ n ∈ Sig) ∧
    ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ m ≥ N, ¬ Even m ∧ ‖ζ m - z‖ < ε := by
  have : Nonempty Sig := hS.to_subtype
  let u := TopologicalSpace.denseSeq Sig
  refine ⟨fun n => (u (Nat.unpair (n / 2)).1 : ℂ), fun n => (u _).2, fun z hz ε hε N => ?_⟩
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq Sig).exists_dist_lt (⟨z, hz⟩ : Sig) hε
  refine ⟨2 * Nat.pair k N + 1, ?_, ?_, ?_⟩
  · have := Nat.right_le_pair k N
    omega
  · rw [Nat.not_even_iff_odd]
    exact ⟨_, rfl⟩
  · have h1 : (2 * Nat.pair k N + 1) / 2 = Nat.pair k N := by omega
    change ‖(u (Nat.unpair ((2 * Nat.pair k N + 1) / 2)).1 : ℂ) - z‖ < ε
    rw [h1, Nat.unpair_pair]
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at hk
    exact hk

theorem exists_tower {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {Sig : Set ℂ} (hS : IsConnected Sig)
    (hS0 : (0 : ℂ) ∈ Sig) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hSz : ∀ z ∈ Sig, ‖z - z₀‖ ≤ ‖z₀‖) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8)
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T' : A)
    (hT0 : (0 : ℂ) ∉ spectrum ℂ T') (hTz : ∀ z ∈ spectrum ℂ T', ‖z - z₀‖ ≤ ‖z₀‖)
    (rel : ℕ → I × I × I) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) : ∃ 𝒯 : Tower I Sig T', 𝒯.rel = rel ∧ 𝒯.ζ = ζ := by
  let St := {p : Lv I × ℝ // 0 < p.2 ∧ p.2 ≤ 1}
  choose L' lam' K hG using fun (n : ℕ) (s : St) =>
    exists_next' hS hS0 hz₀ hSz hS8 T' hT0 hTz n (rel n) (hζ n) s.1.1 s.2.1 s.2.2
  let st : ℕ → St := fun n => Nat.rec (motive := fun _ => St) ⟨(lvZero I, 1), one_pos, le_rfl⟩
    (fun n s => ⟨(L' n s, lam' n s), (hG n s).pos, by have h1 := (hG n s).half; have h2 := s.2.2; linarith⟩) n
  exact ⟨{ L := fun n => (st n).1.1
           lam := fun n => (st n).1.2
           K := fun n => K n (st n)
           rel := rel
           ζ := ζ
           good := fun n => hG n (st n)
           lam_zero_pos := one_pos
           lam_zero_le := le_rfl
           disc := hS8 }, rfl, rfl⟩

theorem exists_emb {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {Sig : Set ℂ}
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T' : A} (𝒯 : Tower I Sig T') :
    Nonempty (Emb 𝒯 ell2) := by
  have hc : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨ι, h1, h2⟩ := exists_embedding (fun n => (𝒯.L n).E) 𝒯.J
    (fun n => by
      rw [(𝒯.L n).lev.finrank, (𝒯.L (n + 1)).lev.finrank]
      exact Nat.mul_lt_mul_of_pos_left (𝒯.good n).dim hc)
    (by rw [(𝒯.L 0).lev.finrank]; exact Nat.mul_pos hc (𝒯.L 0).lev.pos)
  exact ⟨⟨ι, h1, h2⟩⟩

/-! ### Affine functions of an operator -/

section Affine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Lat_smul_add (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) (a : ℂ) : Lat (c • T + a • 1) = Lat T := by
  ext K
  have h1 : ∀ x, (c • T + a • (1 : H →L[ℂ] H)) x = c • T x + a • x := fun _ => rfl
  refine ⟨fun h => ⟨h.1, fun x hx => ?_⟩, fun h => ⟨h.1, fun x hx => ?_⟩⟩
  · have h2 := K.sub_mem (h.2 x hx) (K.smul_mem a hx)
    rw [h1, add_sub_cancel_right] at h2
    exact (K.smul_mem_iff hc).1 h2
  · rw [h1]
    exact K.add_mem (K.smul_mem c (h.2 x hx)) (K.smul_mem a hx)

theorem gpBase_congr {M : Type} [Lattice M] [BoundedOrder M] {T T' : H →L[ℂ] H} {Hm : M → Submodule ℂ H}
    (h : Lat T' = Lat T) (hT : GPBase T Hm) : GPBase T' Hm where
  iso := by
    obtain ⟨e, he⟩ := hT.iso
    exact ⟨e.trans (Set.orderIsoOfEq _ _ h.symm), he⟩
  gaps := fun L L' hL => hT.gaps L L' (by unfold IsCoverIn at hL ⊢; rwa [h] at hL)
  nontriv := hT.nontriv

end Affine

/-! ### A common index -/

/-- A subspace `W` of `E` and its orthogonal complement: if for all `u ∈ W` and `w ⊥ W` there is `c` with `π u ∈ K_c`
and `π w ⊥ K_c`, then one `c` serves for all `u` and `w`. A complex vector space is not a finite union of proper
subspaces; this is used twice. -/
theorem exists_index {ι E H : Type*} [Finite ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (W : Submodule ℂ E) (π : E →ₗ[ℂ] H) (K : ι → Submodule ℂ H)
    (h : ∀ u ∈ W, ∀ w ∈ Wᗮ, ∃ c, π u ∈ K c ∧ π w ∈ (K c)ᗮ) :
    ∃ c, (∀ u ∈ W, π u ∈ K c) ∧ ∀ w ∈ Wᗮ, π w ∈ (K c)ᗮ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, hu'⟩ := Functor.exists_mem_forall_not_mem W
    (fun c : {c : ι // ¬ W ≤ (K c).comap π} => (K c.1).comap π) fun c => c.2
  obtain ⟨w, hw, hw'⟩ := Functor.exists_mem_forall_not_mem Wᗮ
    (fun c : {c : ι // W ≤ (K c).comap π} => ((K c.1)ᗮ).comap π) fun c hc => by
      obtain ⟨w, hw, h1⟩ := hcon c.1 c.2
      exact h1 (hc hw)
  obtain ⟨c, h1, h2⟩ := h u hu w hw
  by_cases hc : W ≤ (K c).comap π
  · exact hw' ⟨c, hc⟩ h2
  · exact hu' ⟨c, hc⟩ h1

/-! ### The lattice -/

section Lattice

variable {M : Type} [Lattice M] [BoundedOrder M] [Fintype M] [DecidableEq M]

variable {Sig : Set ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T' : A}
  {𝒯 : Tower (Idx M) Sig T'} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emb 𝒯 H)

/-- The subspace that belongs to `a ∈ M`. -/
def Hsub (a : M) : Submodule ℂ H := e.HH fun i => i.1 ≤ a

variable (hrel : ∀ n, (𝒯.rel n).1.1 ≤ (𝒯.rel n).2.1.1 ⊔ (𝒯.rel n).2.2.1)
include hrel

theorem closed_le (a : M) : 𝒯.Closed fun i => i.1 ≤ a := fun n h1 h2 => (hrel n).trans (sup_le h1 h2)

theorem le_iff_Hsub (a b : M) : a ≤ b ↔ Hsub e a ≤ Hsub e b := by
  refine ⟨fun h => e.HH_mono fun i hi => hi.trans h, fun h => ?_⟩
  by_cases ha : a = ⊥
  · rw [ha]
    exact bot_le
  by_contra hab
  let i : Idx M := ⟨a, ha⟩
  have h1 : (𝒯.L 0).lev.pr i ((𝒯.L 0).v i) = (𝒯.L 0).v i := by rw [(𝒯.L 0).lev.pr_v, ite_eq_left rfl]
  have h2 : e.ι 0 ((𝒯.L 0).v i) ∈ Hsub e b :=
    h (e.ι_mem_HH (𝒯.block_mem_sub (P := fun i => i.1 ≤ a) (i := i) le_rfl h1))
  have h3 := e.mem_sub_of_mem_HH (closed_le hrel b) h2 i hab
  rw [h1] at h3
  have h4 : (𝒯.L 0).v i ≠ 0 := by
    simpa using (𝒯.L 0).lev.li.ne_zero (i, ⟨0, (𝒯.L 0).lev.pos⟩)
  exact h4 h3

omit hrel in
variable (hinf : ∀ i b c : Idx M, i.1 ≤ b.1 ⊔ c.1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ 𝒯.rel m = (i, b, c)) in
include hinf in
/-- If `w` is orthogonal to the blocks `i ∈ F`, it is orthogonal to all blocks `k ≤ ∨ F`. -/
theorem orth_sup {w : H} (F : Finset (Idx M)) (h : ∀ i ∈ F, e.Orth i w) (k : Idx M)
    (hk : k.1 ≤ F.sup Subtype.val) : e.Orth k w := by
  induction F using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.sup_empty] at hk
    exact absurd (le_bot_iff.1 hk) k.2
  | insert i F _ ih =>
    rw [Finset.sup_insert] at hk
    have hi := h i (Finset.mem_insert_self i F)
    by_cases hF : F.sup Subtype.val = (⊥ : M)
    · rw [hF, sup_bot_eq] at hk
      exact e.orth_of_rel (hinf k i i (hk.trans le_sup_left)) hi hi
    · let c : Idx M := ⟨F.sup Subtype.val, hF⟩
      have hc : e.Orth c w := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) c le_rfl
      exact e.orth_of_rel (hinf k i c hk) hi hc

variable (hinf : ∀ i b c : Idx M, i.1 ≤ b.1 ⊔ c.1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ 𝒯.rel m = (i, b, c))
  (hM : (⊥ : M) ≠ ⊤)
include hinf hM

omit hrel in
theorem exists_pair {v w : H} {C : ℝ} (hC : 0 ≤ C)
    (hvw : ∀ q : ℂ[X], X ^ Fintype.card (Idx M × Bool) ∣ q → ‖inner ℂ w (aeval e.T q v)‖ ≤ C * ‖aeval T' q‖) :
    ∃ c : M, v ∈ Hsub e c ∧ w ∈ (Hsub e c)ᗮ := by
  have : Nonempty (Idx M) := ⟨⟨⊤, hM.symm⟩⟩
  obtain ⟨F, h1, h2⟩ := e.no_pair hC hvw (Cl := fun F i => i.1 ≤ F.sup Subtype.val) fun F i hi =>
    Finset.le_sup (f := Subtype.val) hi
  exact ⟨F.sup Subtype.val, h1, (Submodule.mem_orthogonal _ _).2 fun y hy =>
    e.orth_HH (fun k hk => orth_sup e hinf F h2 k hk) hy⟩

omit hrel in
/-- Every closed invariant subspace is some `H_c`. -/
theorem lat_eq {N : Submodule ℂ H} (hN : N ∈ Lat e.T) : ∃ c : M, Hsub e c = N := by
  have hNc : CompleteSpace N := hN.1.completeSpace_coe
  have hHc : ∀ c : M, CompleteSpace (Hsub e c) := fun c => (e.isClosed_HH _).completeSpace_coe
  obtain ⟨c, h1, h2⟩ := exists_index N LinearMap.id (Hsub e) fun v hv w hw =>
    exists_pair e hinf hM (v := v) (w := w) le_rfl fun q _ => by
      rw [Submodule.inner_left_of_mem_orthogonal (Op.aeval_mem hN.2 q v hv) hw, norm_zero, zero_mul]
  refine ⟨c, le_antisymm ?_ h1⟩
  have h3 := Submodule.orthogonal_le (show Nᗮ ≤ (Hsub e c)ᗮ from h2)
  rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h3

theorem gpBase : GPBase e.T (Hsub e) where
  iso := by
    have hmem : ∀ a : M, Hsub e a ∈ Lat e.T := fun a => ⟨e.isClosed_HH _, fun _ hy => e.T_mem_HH hy⟩
    let f : M → ↥(Lat e.T) := fun a => ⟨Hsub e a, hmem a⟩
    have hf : Function.Bijective f := by
      refine ⟨fun a b hab => ?_, fun N => ?_⟩
      · have h1 : Hsub e a = Hsub e b := congrArg Subtype.val hab
        exact le_antisymm ((le_iff_Hsub e hrel a b).2 h1.le) ((le_iff_Hsub e hrel b a).2 h1.ge)
      · obtain ⟨c, hc⟩ := lat_eq e hinf hM N.2
        exact ⟨c, Subtype.ext hc⟩
    exact ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := fun {a b} => (le_iff_Hsub e hrel a b).symm },
      fun _ => rfl⟩
  gaps := by
    rintro N N' ⟨hN, hN', hlt, -⟩
    obtain ⟨a, rfl⟩ := lat_eq e hinf hM hN
    obtain ⟨b, rfl⟩ := lat_eq e hinf hM hN'
    have hab : a ≤ b := (le_iff_Hsub e hrel a b).2 hlt.le
    have hba : ¬ b ≤ a := fun h => not_le_of_gt hlt ((le_iff_Hsub e hrel b a).1 h)
    have hb : b ≠ ⊥ := fun h => hba (h ▸ bot_le)
    exact e.not_finiteDimensional_gap (closed_le hrel a) (fun i hi => hi.trans hab) (j := ⟨b, hb⟩) le_rfl hba
  nontriv := hM

theorem inGenPos_sub (hζ : ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ m ≥ N, ¬ Even m ∧ ‖𝒯.ζ m - z‖ < ε) {z : ℂ} (hz : z ∈ Sig) :
    InGenPos (e.T - z • (1 : H →L[ℂ] H)) (Hsub e) := by
  intro c d hcd hle
  have hS : GPBase (e.T - z • (1 : H →L[ℂ] H)) (Hsub e) := by
    refine gpBase_congr ?_ (gpBase e hrel hinf hM)
    have h1 := Lat_smul_add e.T one_ne_zero (-z)
    rwa [one_smul, neg_smul, ← sub_eq_add_neg] at h1
  set A := e.T - z • (1 : H →L[ℂ] H) with hA
  obtain ⟨-, -, -, C, hC⟩ := lem_genposeq H M A (Hsub e) hS c d hcd (Or.inl hle)
  have hc : c ≠ ⊥ := fun h => hcd (h ▸ bot_le)
  let j : Idx M := ⟨c, hc⟩
  have hz8 := 𝒯.disc z hz
  -- a large odd `n` for which `ζ_n` is close to `z`
  have hpos : (0 : ℝ) < 1 / (6 * |C| + 4) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨n, hn, hodd, hnear⟩ := hζ z hz (1 / (2 * |C| + 2)) (by positivity) N
  set p : ℝ := (1 / 2) ^ n with hp
  have hp0 : 0 < p := by positivity
  have hpN : p * (6 * |C| + 4) < 1 := by
    have h1 : p ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h2 := lt_of_le_of_lt h1 hN
    rwa [lt_div_iff₀ (by positivity)] at h2
  set η := ‖𝒯.ζ n - z‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  have hηC : η * (2 * |C| + 2) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hnear
  obtain ⟨k, hk1, hk2, hk3⟩ := (𝒯.good n).free hodd j
  set g := (𝒯.K n).r k with hg
  have g1 : ‖g‖ = 1 := (𝒯.good n).ortho.1 k
  have hgc : e.ι (n + 1) g ∈ Hsub e c := e.ι_mem_HH (𝒯.block_mem_sub (P := fun i => i.1 ≤ c) (i := j) le_rfl hk2)
  obtain ⟨y, hy1, hy2⟩ := e.exists_perp (closed_le hrel d) (n := n + 1) (u := g) fun i hi x hx =>
    hk3 i (fun h => hcd (by rw [h] at hi; exact hi)) x hx
  have hyd : y ∈ (Hsub e d)ᗮ := (Submodule.mem_orthogonal _ _).2 hy1
  have hyg : ‖y - e.ι (n + 1) g‖ ≤ p := by
    refine hy2.trans ?_
    rw [g1, mul_one, pow_succ, ← hp]
    linarith
  -- `g` is almost an eigenvector of the adjoint
  have hAg : ∀ x, ‖inner ℂ (e.ι (n + 1) g) (A x)‖ ≤ (p + η) * ‖x‖ := fun x => by
    have h2 : inner ℂ (e.ι (n + 1) g) (e.st n x) = 𝒯.ζ n * inner ℂ (e.ι (n + 1) g) x := by
      refine e.inner_st n (fun y => ?_) x
      rw [add_apply, inner_add_right, inner_jmp_of_iadj _ ((𝒯.good n).range k), zero_add, Tower.Nd,
        inner_dgo (𝒯.good n).ortho, hk1]
    have h3 : inner ℂ (e.ι (n + 1) g) (A x) =
        inner ℂ (e.ι (n + 1) g) ((e.T - e.st n) x) + (𝒯.ζ n - z) * inner ℂ (e.ι (n + 1) g) x := by
      have h4 : A x = (e.T - e.st n) x + e.st n x - z • x := by
        rw [hA]
        change e.T x - z • x = e.T x - e.st n x + e.st n x - z • x
        rw [sub_add_cancel]
      rw [h4, inner_sub_right, inner_add_right, h2, inner_smul_right]
      ring
    have h5 : ‖inner ℂ (e.ι (n + 1) g) ((e.T - e.st n) x)‖ ≤ p * ‖x‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(e.ι _).norm_map, g1, one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((e.norm_T_sub_le n).trans (𝒯.lam_le_pow n)) (norm_nonneg _))
    have h6 : ‖(𝒯.ζ n - z) * inner ℂ (e.ι (n + 1) g) x‖ ≤ η * ‖x‖ := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) hη0
      rw [(e.ι _).norm_map, g1, one_mul]
    rw [h3, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h5 h6)
  have hAn : ‖A‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖z • (1 : H →L[ℂ] H)‖ ≤ 1 / 8 * 1 := by
      rw [norm_smul]
      exact mul_le_mul hz8 ContinuousLinearMap.norm_id_le (norm_nonneg _) (by norm_num)
    linarith [e.norm_T_le]
  have hTg : ‖ContinuousLinearMap.adjoint A (e.ι (n + 1) g)‖ ≤ p + η := by
    set w := ContinuousLinearMap.adjoint A (e.ι (n + 1) g) with hw
    have h5 : ‖w‖ ^ 2 ≤ (p + η) * ‖w‖ := by
      have h6 := hAg w
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hw, inner_self_eq_norm_sq_to_K] at h6
      have h7 : ‖((‖w‖ : ℂ)) ^ 2‖ = ‖w‖ ^ 2 := by rw [norm_pow, Complex.norm_real, norm_norm]
      exact h7.symm.le.trans h6
    rcases eq_or_lt_of_le (norm_nonneg w) with h6 | h6
    · rw [← h6]
      positivity
    · nlinarith
  have hTy : ‖ContinuousLinearMap.adjoint A y‖ ≤ 3 * p + η := by
    have h1 : ContinuousLinearMap.adjoint A y = ContinuousLinearMap.adjoint A (y - e.ι (n + 1) g) +
        ContinuousLinearMap.adjoint A (e.ι (n + 1) g) := by
      rw [← ContinuousLinearMap.map_add, sub_add_cancel]
    have h2 : ‖ContinuousLinearMap.adjoint A (y - e.ι (n + 1) g)‖ ≤ 2 * p := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hAn hyg (norm_nonneg _) (by norm_num)
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hone : 1 - p ≤ ‖inner ℂ (e.ι (n + 1) g) y‖ := by
    have h1 : inner ℂ (e.ι (n + 1) g) y = 1 + inner ℂ (e.ι (n + 1) g) (y - e.ι (n + 1) g) := by
      rw [inner_sub_right, (e.ι _).inner_map_map, inner_self_eq_norm_sq_to_K, g1]
      simp
    have h2 : ‖inner ℂ (e.ι (n + 1) g) (y - e.ι (n + 1) g)‖ ≤ p := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(e.ι _).norm_map, g1, one_mul]
      exact hyg
    have h3 := norm_sub_norm_le (1 : ℂ) (-inner ℂ (e.ι (n + 1) g) (y - e.ι (n + 1) g))
    rw [sub_neg_eq_add, ← h1, norm_neg, norm_one] at h3
    linarith
  have hbound := hC y hyd (e.ι (n + 1) g) hgc
  rw [(e.ι _).norm_map, g1, mul_one] at hbound
  have h4 : C * ‖ContinuousLinearMap.adjoint A y‖ ≤ |C| * (3 * p + η) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hTy (abs_nonneg C))
  have h5 := hone.trans (hbound.trans h4)
  nlinarith

theorem spectrum_eq (hSc : IsClosed Sig) (hS0 : (0 : ℂ) ∈ Sig)
    (hζ : ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ m ≥ N, ¬ Even m ∧ ‖𝒯.ζ m - z‖ < ε) : spectrum ℂ e.T = Sig := by
  refine Set.Subset.antisymm (e.spectrum_subset hSc hS0) fun z hz hres => ?_
  refine inGenPos_sub e hrel hinf hM hζ hz ⊤ ⊥ (fun h => hM (top_le_iff.1 h).symm.symm) fun x _ => ?_
  -- `T - z` would be onto
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hres
  obtain ⟨u, hu⟩ := hres.neg
  rw [neg_sub] at hu
  refine Submodule.mem_sup_left ⟨(↑u⁻¹ : H →L[ℂ] H) x, ?_⟩
  have h1 : (↑u : H →L[ℂ] H) * ↑u⁻¹ = 1 := u.mul_inv
  rw [hu] at h1
  exact DFunLike.congr_fun h1 x

end Lattice

end FinInv.Base0
