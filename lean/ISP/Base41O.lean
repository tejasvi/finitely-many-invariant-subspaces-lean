import ISP.Base41K
import ISP.Base41N
import ISP.GenPosD
import ISP.FunctorBase

/-!
# The lattice of the limit operator

`M` is a finite lattice with `⊥ ≠ ⊤`, and `I = {m : M // m ≠ ⊥}`.

* `exists_rel`: a sequence of relations `(i, b, c)` with `i ≤ b ∨ c` in which each such relation occurs at infinitely
  many odd places.
* `exists_tower`: a tower that treats these relations, and `exists_emb`: compatible isometries into `ℓ²` with dense
  union.
* `Hsub e a = HH {i ≤ a}`: the subspace that belongs to `a ∈ M`. `le_iff_Hsub`: `a ≤ b` if and only if `H_a ⊆ H_b`.
* `exists_pair`: if `⟨q(T) v, w⟩ = 0` for all `q` divisible by `z^B`, then `v ∈ H_c` and `w ⊥ H_c` for some `c ∈ M`.
* `lat_eq`: every closed invariant subspace of `T` is some `H_c`. A single `c` is found by using twice that a complex
  vector space is not a finite union of proper subspaces.
* `gpSetting`, `inGenPos`: the standing hypotheses of the subsection on general position, and general position. For the
  latter, the unit vectors `g` of the property `free` of the steps are in `H_c`, almost orthogonal to `H_d`, and
  `‖T^* g‖ → 0`; this contradicts the estimate of `lem_genposeq` (`ISP/GenPosD.lean`).
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial Filter Topology

/-- The nonzero elements of `M`. -/
abbrev Idx (M : Type) [Lattice M] [BoundedOrder M] : Type := {m : M // m ≠ ⊥}

section Tower

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The first level: one vector for each index, and the operator `0`. -/
noncomputable def lvZero (I : Type) [Fintype I] [DecidableEq I] : Lv I where
  E := EuclideanSpace ℂ I
  S := 0
  v := fun i => EuclideanSpace.single i 1
  d := 1
  lev := by
    refine IsLevel.of_span one_pos (by simp) (by simp) (by simp) ?_
    intro x _
    have h := (EuclideanSpace.basisFun I ℂ).sum_repr x
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
    rw [← h]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, 0), ?_⟩)
    simp

theorem exists_tower [Nonempty I] (rel : ℕ → I × I × I) : ∃ 𝒯 : Tower I, 𝒯.rel = rel := by
  let St := {p : Lv I × ℝ // 0 < p.2 ∧ p.2 ≤ 1}
  choose L' lam' K hG using fun (n : ℕ) (s : St) => exists_next n (rel n) s.1.1 s.2.1 s.2.2
  let st : ℕ → St := fun n => Nat.rec (motive := fun _ => St) ⟨(lvZero I, 1), one_pos, le_rfl⟩
    (fun n s => ⟨(L' n s, lam' n s), (hG n s).pos, by have h1 := (hG n s).half; have h2 := s.2.2; linarith⟩) n
  exact ⟨{ L := fun n => (st n).1.1
           lam := fun n => (st n).1.2
           K := fun n => K n (st n)
           rel := rel
           good := fun n => hG n (st n)
           lam_zero_pos := one_pos
           lam_zero_le := le_rfl }, rfl⟩

theorem exists_emb [Nonempty I] (𝒯 : Tower I) : Nonempty (Emb 𝒯 ell2) := by
  have hc : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨ι, h1, h2⟩ := exists_embedding (fun n => (𝒯.L n).E) 𝒯.J
    (fun n => by
      rw [(𝒯.L n).lev.finrank, (𝒯.L (n + 1)).lev.finrank]
      exact Nat.mul_lt_mul_of_pos_left (𝒯.good n).dim hc)
    (by rw [(𝒯.L 0).lev.finrank]; exact Nat.mul_pos hc (𝒯.L 0).lev.pos)
  exact ⟨⟨ι, h1, h2⟩⟩

end Tower

section Lattice

variable {M : Type} [Lattice M] [BoundedOrder M] [Fintype M] [DecidableEq M]

theorem exists_rel (h : (⊥ : M) ≠ ⊤) : ∃ rel : ℕ → Idx M × Idx M × Idx M,
    (∀ n, (rel n).1.1 ≤ (rel n).2.1.1 ⊔ (rel n).2.2.1) ∧
    ∀ i b c : Idx M, i.1 ≤ b.1 ⊔ c.1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ rel m = (i, b, c) := by
  classical
  let R := {t : Idx M × Idx M × Idx M // t.1.1 ≤ t.2.1.1 ⊔ t.2.2.1}
  let t₀ : R := ⟨(⟨⊤, h.symm⟩, ⟨⊤, h.symm⟩, ⟨⊤, h.symm⟩), le_sup_left⟩
  have hc : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨t₀⟩
  let eR := Fintype.equivFin R
  refine ⟨fun n => (eR.symm ⟨n / 2 % Fintype.card R, Nat.mod_lt _ hc⟩).1, fun n => (eR.symm _).2, fun i b c hi N => ?_⟩
  let t : R := ⟨(i, b, c), hi⟩
  refine ⟨2 * (Fintype.card R * N + eR t) + 1, ?_, ?_, ?_⟩
  · have : N ≤ Fintype.card R * N := Nat.le_mul_of_pos_left N hc
    omega
  · rw [Nat.not_even_iff_odd]
    exact ⟨_, rfl⟩
  · have h1 : (2 * (Fintype.card R * N + eR t) + 1) / 2 % Fintype.card R = eR t := by
      rw [show (2 * (Fintype.card R * N + (eR t : ℕ)) + 1) / 2 = Fintype.card R * N + eR t by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (eR t).2]
    have h2 : (⟨(2 * (Fintype.card R * N + eR t) + 1) / 2 % Fintype.card R, Nat.mod_lt _ hc⟩ : Fin (Fintype.card R)) =
        eR t := Fin.ext h1
    change (eR.symm ⟨_, _⟩).1 = (i, b, c)
    rw [h2, Equiv.symm_apply_apply]

variable {𝒯 : Tower (Idx M)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯 H)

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
theorem exists_pair {v w : H}
    (hvw : ∀ q : ℂ[X], X ^ Fintype.card (Idx M × Bool) ∣ q → inner ℂ w (aeval e.T q v) = 0) :
    ∃ c : M, v ∈ Hsub e c ∧ w ∈ (Hsub e c)ᗮ := by
  have : Nonempty (Idx M) := ⟨⟨⊤, hM.symm⟩⟩
  obtain ⟨F, h1, h2⟩ := e.no_pair hvw (Cl := fun F i => i.1 ≤ F.sup Subtype.val) fun F i hi =>
    Finset.le_sup (f := Subtype.val) hi
  exact ⟨F.sup Subtype.val, h1, (Submodule.mem_orthogonal _ _).2 fun y hy =>
    e.orth_HH (fun k hk => orth_sup e hinf F h2 k hk) hy⟩

omit hrel in
/-- Every closed invariant subspace is some `H_c`. -/
theorem lat_eq {N : Submodule ℂ H} (hN : N ∈ Lat e.T) : ∃ c : M, Hsub e c = N := by
  have hNc : CompleteSpace N := hN.1.completeSpace_coe
  have hHc : ∀ c : M, CompleteSpace (Hsub e c) := fun c => (e.isClosed_HH _).completeSpace_coe
  have hpow : ∀ (k : ℕ) (v : H), v ∈ N → (e.T ^ k) v ∈ N := fun k v hv => by
    induction k with
    | zero => exact hv
    | succ k ih => rw [pow_succ_apply]; exact hN.2 _ ih
  have hpoly : ∀ (q : ℂ[X]) (v : H), v ∈ N → aeval e.T q v ∈ N := fun q v hv => by
    rw [aeval_eq_sum_range, sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [smul_apply]
    exact N.smul_mem _ (hpow k v hv)
  have h1 : ∀ v ∈ N, ∃ c : M, v ∈ Hsub e c ∧ Hsub e c ≤ N := fun v hv => by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hw'⟩ := Functor.exists_mem_forall_not_mem Nᗮ (fun c : {c : M // v ∈ Hsub e c} => (Hsub e c.1)ᗮ)
      fun c hc => hcon c.1 c.2 (by
        have h2 := Submodule.orthogonal_le hc
        rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h2)
    obtain ⟨c, h2, h3⟩ := exists_pair e hinf hM (v := v) (w := w) fun q _ =>
      Submodule.inner_left_of_mem_orthogonal (hpoly q v hv) hw
    exact hw' ⟨c, h2⟩ h3
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hv'⟩ := Functor.exists_mem_forall_not_mem N (fun c : {c : M // Hsub e c ≤ N} => Hsub e c.1)
    fun c hc => hcon c.1 (le_antisymm c.2 hc)
  obtain ⟨c, h2, h3⟩ := h1 v hv
  exact hv' ⟨c, h3⟩ h2

theorem gpSetting : GPSetting e.T (Hsub e) where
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
  qn := e.spectralRadius_T

theorem inGenPos : InGenPos e.T (Hsub e) := by
  intro c d hcd hle
  have hS := gpSetting e hrel hinf hM
  obtain ⟨-, -, -, C, hC⟩ := lem_genposeq H M e.T (Hsub e) hS.toGPBase c d hcd (Or.inl hle)
  have hc : c ≠ ⊥ := fun h => hcd (h ▸ bot_le)
  let j : Idx M := ⟨c, hc⟩
  -- a large odd `n`
  have hpos : (0 : ℝ) < 1 / (3 * |C| + 2) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
  set n := 2 * N + 1 with hn
  have hodd : ¬ Even n := by
    rw [Nat.not_even_iff_odd]
    exact ⟨N, rfl⟩
  set p : ℝ := (1 / 2) ^ n with hp
  have hp0 : 0 < p := by positivity
  have hpN : p * (3 * |C| + 2) < 1 := by
    have h1 : p ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := lt_of_le_of_lt h1 hN
    rwa [lt_div_iff₀ (by positivity)] at h2
  obtain ⟨g, g1, g2, g3, g4⟩ := (𝒯.good n).free hodd j
  have hgc : e.ι (n + 1) g ∈ Hsub e c := e.ι_mem_HH (𝒯.block_mem_sub (P := fun i => i.1 ≤ c) (i := j) le_rfl g2)
  obtain ⟨y, hy1, hy2⟩ := e.exists_perp (closed_le hrel d) (n := n + 1) (u := g) fun k hk x hx =>
    g4 k (fun h => hcd (by rw [h] at hk; exact hk)) x hx
  have hyd : y ∈ (Hsub e d)ᗮ := (Submodule.mem_orthogonal _ _).2 hy1
  have hyg : ‖y - e.ι (n + 1) g‖ ≤ p := by
    refine hy2.trans ?_
    rw [g1, mul_one, pow_succ, ← hp]
    linarith
  -- `‖T^* (ι g)‖` is small
  have hTg : ‖ContinuousLinearMap.adjoint e.T (e.ι (n + 1) g)‖ ≤ 2 * p := by
    have h1 : ∀ x, ‖inner ℂ (e.ι (n + 1) g) (e.T x)‖ ≤ 2 * p * ‖x‖ := fun x => by
      have h2 : inner ℂ (e.ι (n + 1) g) (e.hat (n + 1) (gam (𝒯.K n).V (𝒯.L n).S) x) = 0 :=
        e.inner_hat (n + 1) (fun y => inner_jmp_of_iadj _ g3 _ y) x
      have h3 : inner ℂ (e.ι (n + 1) g) (e.T x) =
          inner ℂ (e.ι (n + 1) g) ((e.T - e.hat n (𝒯.L n).S) x) := by
        rw [sub_apply, inner_sub_right, ← e.hat_succ n, h2, sub_zero]
      rw [h3]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(e.ι _).norm_map, g1, one_mul]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h4 := (e.norm_T_sub_le n).trans (𝒯.lam_le_pow n)
      linarith
    set z := ContinuousLinearMap.adjoint e.T (e.ι (n + 1) g) with hz
    have h5 : ‖z‖ ^ 2 ≤ 2 * p * ‖z‖ := by
      have h6 := h1 z
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hz, inner_self_eq_norm_sq_to_K] at h6
      have h7 : ‖((‖z‖ : ℂ)) ^ 2‖ = ‖z‖ ^ 2 := by rw [norm_pow, Complex.norm_real, norm_norm]
      exact h7.symm.le.trans h6
    rcases eq_or_lt_of_le (norm_nonneg z) with h6 | h6
    · rw [← h6]
      positivity
    · nlinarith
  have hTy : ‖ContinuousLinearMap.adjoint e.T y‖ ≤ 3 * p := by
    have h1 : ContinuousLinearMap.adjoint e.T y = ContinuousLinearMap.adjoint e.T (y - e.ι (n + 1) g) +
        ContinuousLinearMap.adjoint e.T (e.ι (n + 1) g) := by rw [map_sub, sub_add_cancel]
    have h2 : ‖ContinuousLinearMap.adjoint e.T (y - e.ι (n + 1) g)‖ ≤ p := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_of_le_one_left (norm_nonneg _) e.norm_T_le).trans hyg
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
  have h4 : C * ‖ContinuousLinearMap.adjoint e.T y‖ ≤ |C| * (3 * p) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hTy (abs_nonneg C))
  have h5 := hone.trans (hbound.trans h4)
  nlinarith

end Lattice

end ISP.Base41
