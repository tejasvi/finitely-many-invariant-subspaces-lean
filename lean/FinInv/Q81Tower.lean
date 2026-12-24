import FinInv.Q81Step
import FinInv.Base0I

/-!
# Towers with a set `K_j` for every block, and the lattice of the limit

* `CTower`: a tower (`FinInv/Base0F.lean`) whose steps are `Coloured`. `exists_ctower`: such a tower exists, for given
  relations `f_n ≤ g_n` and given points `ζ_{n,j} ∈ K_j`.
* `orth_J`, `orth_HH_of`: for a set `P` of indices that is closed under the relations, a vector of `E_n` orthogonal to
  the blocks `j ∈ P` of `E_n` is orthogonal to the blocks `j ∈ P` of all later levels, hence to `HH P`. This is exact;
  the corresponding statements in `ISP/Base41M.lean` hold only up to small error terms.
* `gam_mem`, `dgo_mem`: how the operators `Γ_n(G)` and the diagonal operators act on the sums of the blocks.
* For `I = {0, …, n - 1}` let `HL c = HH {j < c}`, `0 ≤ c ≤ n`. If the relations are `j ≤ j + 1`, each treated
  infinitely often, a vector orthogonal to the blocks `b` of all levels is orthogonal to the blocks `i ≤ b` (`orth_le`).
  With `Base0.Emb.no_pair` this gives `lat_chain`: every closed invariant subspace of the limit is some `HL c`. The
  `HL c` are strictly increasing (`strictMono_HL`), with infinite-dimensional gaps.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Q81

open Polynomial Filter Topology FinInv.Base0 ISP ISP.Base41

variable {I : Type} [Fintype I] [DecidableEq I] {Kf : I → Set ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- A tower whose steps have colours. -/
structure CTower (I : Type) [Fintype I] [DecidableEq I] (Kf : I → Set ℂ) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] (T' : A) extends Tower I (⋃ j, Kf j) T' where
  /-- The points of the `K_j` that are treated in the step `n`, if `n` is odd. -/
  pt : ℕ → I → ℂ
  /-- The colours. -/
  col : ∀ n, (K n).κ → Option I
  coloured : ∀ n, Coloured Kf n (rel n) (pt n) (L n) (L (n + 1)) (K n) (col n)

theorem exists_ctower [Nonempty I] (hK : ∀ j, IsConnected (Kf j)) (h0K : ∀ j, (0 : ℂ) ∈ Kf j)
    (hK8 : ∀ j, ∀ z ∈ Kf j, ‖z‖ ≤ 1 / 8) (hJ : SmallPoly (⋃ j, Kf j) 0) [Subsingleton A] (T' : A) (f g : ℕ → I)
    {ζ : ℕ → I → ℂ} (hζ : ∀ n j, ζ n j ∈ Kf j) :
    ∃ 𝒯 : CTower I Kf T', 𝒯.rel = (fun n => (f n, g n, g n)) ∧ 𝒯.pt = ζ := by
  let St := {p : Lv I × ℝ // 0 < p.2 ∧ p.2 ≤ 1}
  choose L' lam' K hG col hC using fun (n : ℕ) (s : St) =>
    exists_next_colour hK h0K hK8 hJ T' n (f n) (g n) (hζ n) s.1.1 s.2.1 s.2.2
  let st : ℕ → St := fun n => Nat.rec (motive := fun _ => St) ⟨(lvZero I, 1), one_pos, le_rfl⟩
    (fun n s => ⟨(L' n s, lam' n s), (hG n s).pos, by have h1 := (hG n s).half; have h2 := s.2.2; linarith⟩) n
  exact ⟨{ L := fun n => (st n).1.1
           lam := fun n => (st n).1.2
           K := fun n => K n (st n)
           rel := fun n => (f n, g n, g n)
           ζ := fun _ => 0
           good := fun n => hG n (st n)
           lam_zero_pos := one_pos
           lam_zero_le := le_rfl
           disc := fun z hz => by
             obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz
             exact hK8 j z hj
           pt := ζ
           col := fun n => col n (st n)
           coloured := fun n => hC n (st n) }, rfl, rfl⟩

section Exact

variable {T' : A} (𝒯 : CTower I Kf T')

/-- `P` contains `i` if it contains `b`, for all relations `i ≤ b` that are treated. -/
def CTower.Cl (P : I → Prop) : Prop := ∀ n, P (𝒯.rel n).2.1 → P (𝒯.rel n).1

variable {𝒯} {P P' : I → Prop}

theorem CTower.Cl.closed (hP : 𝒯.Cl P) : 𝒯.toTower.Closed P := fun n h _ => hP n h

/-- `Γ_n(G)` maps the sum of the blocks `j ∈ P` into the sum of the blocks `j ∈ P'` if `G` does. -/
theorem gam_mem (hP : 𝒯.Cl P) (hP' : 𝒯.Cl P') {n : ℕ} {G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E}
    (hG : ∀ x ∈ 𝒯.toTower.sub P n, G x ∈ 𝒯.toTower.sub P' n) {x : (𝒯.L (n + 1)).E}
    (hx : x ∈ 𝒯.toTower.sub P (n + 1)) : gam (𝒯.K n).V G x ∈ 𝒯.toTower.sub P' (n + 1) := by
  rw [gam, cj_apply]
  refine (𝒯.coloured n).up P' (hP' n) _ fun t => ?_
  rw [xop_apply]
  exact hG _ ((𝒯.coloured n).down P (hP n) x hx t)

/-- A vector `r_k` of colour `j ∉ P` is orthogonal to the blocks in `P`. -/
theorem inner_r_eq_zero {n : ℕ} {k : (𝒯.K n).κ} {j : I} (hk : 𝒯.col n k = some j) (hj : ¬ P j) {x : (𝒯.L (n + 1)).E}
    (hx : x ∈ 𝒯.toTower.sub P (n + 1)) : inner ℂ x ((𝒯.K n).r k) = 0 := by
  rw [← (𝒯.L (n + 1)).lev.sum_pr_apply x, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : P i
  · exact ((𝒯.coloured n).some k j hk).2.2 i (fun h => hj (h ▸ hi)) _ ((𝒯.L (n + 1)).lev.pr_idem i x)
  · rw [hx i hi, inner_zero_left]

/-- A diagonal operator whose entries belong to colours `j` with `j ∈ P → j ∈ P'`. -/
theorem dgo_mem {n : ℕ} {μ : (𝒯.K n).κ → ℂ} (hμ : ∀ k, μ k = 0 ∨ ∃ j, 𝒯.col n k = some j ∧ (P j → P' j))
    {x : (𝒯.L (n + 1)).E} (hx : x ∈ 𝒯.toTower.sub P (n + 1)) :
    dgo (𝒯.K n).r μ x ∈ 𝒯.toTower.sub P' (n + 1) := by
  rw [dgo_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  rcases hμ k with h | ⟨j, h1, h2⟩
  · rw [h, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  · by_cases hj : P j
    · exact Submodule.smul_mem _ _ (𝒯.toTower.block_mem_sub (h2 hj) ((𝒯.coloured n).some k j h1).2.1)
    · rw [← inner_conj_symm, inner_r_eq_zero h1 hj hx, map_zero, mul_zero, zero_smul]
      exact Submodule.zero_mem _

/-- A diagonal operator with a constant entry on the vectors without colour. -/
theorem dgo_mem_const (hP : 𝒯.Cl P) {n : ℕ} {μ : (𝒯.K n).κ → ℂ} {c : ℂ} (hμ : ∀ k, 𝒯.col n k = none → μ k = c)
    {x : (𝒯.L (n + 1)).E} (hx : x ∈ 𝒯.toTower.sub P (n + 1)) :
    dgo (𝒯.K n).r μ x ∈ 𝒯.toTower.sub P (n + 1) := by
  have e1 : dgo (𝒯.K n).r (fun _ => c) = c • dgo (𝒯.K n).r fun _ => 1 := by
    rw [dgo_smul]
    simp only [mul_one]
  have e2 : dgo (𝒯.K n).r μ x = dgo (𝒯.K n).r (fun k => μ k - c) x + c • (x - gam (𝒯.K n).V 1 x) := by
    have h1 := DFunLike.congr_fun (𝒯.toTower.gam_one n) x
    have h2 : dgo (𝒯.K n).r (fun _ => 1) x = x - gam (𝒯.K n).V 1 x := eq_sub_of_add_eq' h1
    rw [← h2, ← smul_apply, ← e1, ← add_apply, ← dgo_sub, sub_add_cancel]
  have h1 : ∀ k, μ k - c = 0 ∨ ∃ j, 𝒯.col n k = some j ∧ (P j → P j) := fun k => by
    rcases h : 𝒯.col n k with _ | j
    · exact Or.inl (by rw [hμ k h, sub_self])
    · exact Or.inr ⟨j, rfl, id⟩
  have h2 : gam (𝒯.K n).V 1 x ∈ 𝒯.toTower.sub P (n + 1) := gam_mem hP hP (G := 1) (fun x hx => hx) hx
  have h3 : dgo (𝒯.K n).r (fun k => μ k - c) x ∈ 𝒯.toTower.sub P (n + 1) := dgo_mem h1 hx
  rw [e2]
  exact Submodule.add_mem _ h3 (Submodule.smul_mem _ c (Submodule.sub_mem _ hx h2))

/-- Orthogonality to the blocks `j ∈ P` is preserved by `J_n`. -/
theorem orth_J (hP : 𝒯.Cl P) {n : ℕ} {u : (𝒯.L n).E} (hu : ∀ x ∈ 𝒯.toTower.sub P n, inner ℂ x u = 0) :
    ∀ x ∈ 𝒯.toTower.sub P (n + 1), inner ℂ x (𝒯.toTower.J n u) = 0 := fun x hx => by
  have h1 : ∀ t, inner ℂ u (iadj (𝒯.K n).V x t) = 0 := fun t => by
    rw [← inner_conj_symm, hu _ ((𝒯.coloured n).down P (hP n) x hx t), map_zero]
  rw [← inner_conj_symm, Base0.Tower.J, inner_jmp, inner_jc, h1, h1, add_zero, mul_zero, map_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯.toTower H)

theorem orth_HH_of (hP : 𝒯.Cl P) {n : ℕ} {u : (𝒯.L n).E} (hu : ∀ x ∈ 𝒯.toTower.sub P n, inner ℂ x u = 0) {y : H}
    (hy : y ∈ e.HH P) : inner ℂ y (e.ι n u) = 0 := by
  have key : ∀ m ≥ n, ∃ u' : (𝒯.L m).E, e.ι m u' = e.ι n u ∧ ∀ x ∈ 𝒯.toTower.sub P m, inner ℂ x u' = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨u, rfl, hu⟩
    | succ m _ ih =>
      obtain ⟨u', h1, h2⟩ := ih
      exact ⟨𝒯.toTower.J m u', (e.ι_J m u').trans h1, orth_J hP h2⟩
  refine e.HH_induction (p := fun y => inner ℂ y (e.ι n u) = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) n (fun m hm x hx => ?_) hy
  obtain ⟨u', h1, h2⟩ := key m hm
  rw [← h1, (e.ι m).inner_map_map]
  exact h2 x hx

end Exact

/-! ### The lattice for a chain -/

section Chain

variable {n : ℕ} {Kf : Fin n → Set ℂ} {T' : A} {𝒯 : CTower (Fin n) Kf T'} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯.toTower H)

/-- The closure of the union of the sums of the blocks `j < c`. -/
def HL (c : Fin (n + 1)) : Submodule ℂ H := e.HH fun j : Fin n => (j : ℕ) < c

theorem isClosed_HL (c : Fin (n + 1)) : IsClosed (HL e c : Set H) := e.isClosed_HH _

theorem HL_zero : HL e 0 = ⊥ := by
  refine le_bot_iff.1 fun y hy => ?_
  refine e.HH_induction (p := fun y => y ∈ (⊥ : Submodule ℂ H)) ?_ 0 (fun m _ x hx => ?_) hy
  · have h1 : {y : H | y ∈ (⊥ : Submodule ℂ H)} = {0} := Set.ext fun y => Submodule.mem_bot ℂ
    rw [h1]
    exact isClosed_singleton
  · have h1 : x = 0 := by
      rw [← (𝒯.L m).lev.sum_pr_apply x]
      exact Finset.sum_eq_zero fun i _ => hx i (Nat.not_lt_zero _)
    rw [h1, map_zero]
    exact Submodule.zero_mem _

theorem HL_last : HL e (Fin.last n) = ⊤ := by
  refine top_le_iff.1 fun y _ => ?_
  exact e.closed_induction (p := fun y => y ∈ HL e (Fin.last n)) (isClosed_HL e _) 0
    (fun m _ x => e.ι_mem_HH fun i hi => absurd i.2 hi) y

variable (hle : ∀ m, (𝒯.rel m).1 ≤ (𝒯.rel m).2.1)
include hle

theorem cl_lt (c : ℕ) : 𝒯.Cl fun j => (j : ℕ) < c := fun m h => lt_of_le_of_lt (hle m) h

theorem not_finiteDimensional_HL (i : Fin n) :
    ¬ FiniteDimensional ℂ ↥(HL e i.succ ⊓ (HL e i.castSucc)ᗮ) :=
  e.not_finiteDimensional_gap (cl_lt hle _).closed (fun j hj => lt_trans hj (by simp)) (j := i) (by simp) (by simp)

theorem strictMono_HL : StrictMono (HL e) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => lt_of_le_not_ge (e.HH_mono fun j hj => lt_trans hj (by simp)) fun h => ?_
  refine not_finiteDimensional_HL e hle i ?_
  have h1 : HL e i.succ ⊓ (HL e i.castSucc)ᗮ = ⊥ := by
    refine le_bot_iff.1 fun x hx => ?_
    exact (Submodule.mem_bot ℂ).2 (inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal (h hx.1) hx.2))
  rw [h1]
  infer_instance

omit hle in
variable (hinf : ∀ i b : Fin n, (b : ℕ) = i + 1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ 𝒯.rel m = (i, b, b)) in
include hinf in
/-- If `w` is orthogonal to the blocks `b`, it is orthogonal to the blocks `i ≤ b`. -/
theorem orth_le {w : H} : ∀ (b : ℕ) (hb : b < n), e.Orth ⟨b, hb⟩ w → ∀ (i : ℕ) (hi : i ≤ b),
    e.Orth ⟨i, lt_of_le_of_lt hi hb⟩ w := by
  intro b
  induction b with
  | zero =>
    intro hb h i hi
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact h
  | succ b ih =>
    intro hb h i hi
    rcases Nat.lt_or_ge i (b + 1) with h1 | h1
    · refine ih (Nat.lt_of_succ_lt hb) ?_ i (Nat.lt_succ_iff.1 h1)
      exact e.orth_of_rel (hinf ⟨b, Nat.lt_of_succ_lt hb⟩ ⟨b + 1, hb⟩ rfl) h h
    · obtain rfl : i = b + 1 := le_antisymm hi h1
      exact h

variable (hinf : ∀ i b : Fin n, (b : ℕ) = i + 1 → ∀ N, ∃ m ≥ N, ¬ Even m ∧ 𝒯.rel m = (i, b, b))
include hinf

omit hle in
theorem exists_pair_chain [NeZero n] {v w : H}
    (hvw : ∀ q : ℂ[X], inner ℂ w (aeval e.T q v) = 0) : ∃ c, v ∈ HL e c ∧ w ∈ (HL e c)ᗮ := by
  have : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨F, h1, h2⟩ := e.no_pair (v := v) (w := w) le_rfl (fun q _ => by rw [hvw q, norm_zero, zero_mul])
    (Cl := fun F i => ∃ j ∈ F, i ≤ j) fun F i hi => ⟨i, hi, le_rfl⟩
  have hc : F.sup (fun j : Fin n => (j : ℕ) + 1) < n + 1 := Nat.lt_succ_of_le (Finset.sup_le fun j _ => j.2)
  refine ⟨⟨_, hc⟩, ?_, (Submodule.mem_orthogonal _ _).2 fun y hy => e.orth_HH (fun i hi => ?_) hy⟩
  · refine e.HH_mono (fun i hi => ?_) h1
    obtain ⟨j, hj, hij⟩ := hi
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hij) (Finset.le_sup (f := fun j : Fin n => (j : ℕ) + 1) hj)
  · obtain ⟨j, hj, hij⟩ := Finset.lt_sup_iff.1 hi
    exact orth_le e hinf j j.2 (h2 j hj) i (Nat.lt_succ_iff.1 hij)

omit hle in
/-- Every closed invariant subspace is some `HL c`. -/
theorem lat_chain [NeZero n] : Lat e.T = Set.range (HL e) := by
  refine Set.Subset.antisymm (fun N hN => ?_) ?_
  · have hNc : CompleteSpace N := hN.1.completeSpace_coe
    have hHc : ∀ c, CompleteSpace (HL e c) := fun c => (isClosed_HL e c).completeSpace_coe
    obtain ⟨c, h1, h2⟩ := exists_index N LinearMap.id (HL e) fun v hv w hw =>
      exists_pair_chain e hinf (v := v) (w := w) fun q =>
        Submodule.inner_left_of_mem_orthogonal (Op.aeval_mem hN.2 q v hv) hw
    refine ⟨c, le_antisymm ?_ h1⟩
    have h3 := Submodule.orthogonal_le (show Nᗮ ≤ (HL e c)ᗮ from h2)
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h3
  · rintro _ ⟨c, rfl⟩
    exact ⟨isClosed_HL e c, fun _ hy => e.T_mem_HH hy⟩

end Chain

end FinInv.Q81
