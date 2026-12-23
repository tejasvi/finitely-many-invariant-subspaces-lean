import FinInv.Base0F

/-!
# The subspaces of the limit for a general connected set `Σ`

The statements and proofs are those of `ISP/Base41M.lean`, for the towers of `FinInv/Base0F.lean`, whose links have a
diagonal part. For a set `P` of indices, `𝒯.sub P n` is the sum of the blocks `i ∈ P` of `E_n`, and `e.HH P` is the
closure of the union of the `ι_n (𝒯.sub P n)`.

* `T_mem_HH`: `T` maps `HH P` into itself.
* `exists_perp`: if `P` is closed under the relations that are treated and `u ∈ E_n` is orthogonal to the blocks `i ∈
  P`, there is a vector orthogonal to `HH P` within `¼ 2^{-n} ‖u‖` of `ι_n u`.
* `mem_sub_of_mem_HH`: `ι_n x ∈ HH P` implies `x ∈ 𝒯.sub P n`.
* `not_finiteDimensional_gap`: if `P ⊆ P'` and `j ∈ P' ∖ P`, then `HH P' ⊖ HH P` is infinite-dimensional.
* `orth_of_rel`: if the relation `(i, b, c)` is treated infinitely often, a vector that is orthogonal to the blocks `b`
  and `c` of all levels is orthogonal to the blocks `i` of all levels.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Filter Topology ISP.Base41

variable {I : Type} [Fintype I] [DecidableEq I] {Sig : Set ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {T' : A} (𝒯 : Tower I Sig T')

/-- The sum of the blocks `i ∈ P` of `E_n`. -/
def Tower.sub (P : I → Prop) (n : ℕ) : Submodule ℂ (𝒯.L n).E where
  carrier := {x | ∀ i, ¬ P i → (𝒯.L n).lev.pr i x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' := fun a x hx i hi => by rw [map_smul, hx i hi, smul_zero]

theorem Tower.block_mem_sub {P : I → Prop} {n : ℕ} {i : I} (hi : P i) {x : (𝒯.L n).E}
    (hx : (𝒯.L n).lev.pr i x = x) : x ∈ 𝒯.sub P n := fun k hk => by
  have hne : k ≠ i := fun h => hk (by rw [h]; exact hi)
  rw [← hx]
  exact (𝒯.L n).lev.pr_ne hne x

theorem Tower.J_block {n : ℕ} {i : I} {x : (𝒯.L n).E} (hx : (𝒯.L n).lev.pr i x = x) :
    (𝒯.L (n + 1)).lev.pr i (𝒯.J n x) = 𝒯.J n x := (𝒯.good n).block i x hx

theorem Tower.J_sub {P : I → Prop} {n : ℕ} {x : (𝒯.L n).E} (hx : x ∈ 𝒯.sub P n) :
    𝒯.J n x ∈ 𝒯.sub P (n + 1) := by
  rw [← (𝒯.L n).lev.sum_pr_apply x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : P i
  · exact 𝒯.block_mem_sub hi (𝒯.J_block ((𝒯.L n).lev.pr_idem i x))
  · rw [hx i hi, map_zero]
    exact Submodule.zero_mem _

theorem Tower.S_sub {P : I → Prop} {n : ℕ} {x : (𝒯.L n).E} (hx : x ∈ 𝒯.sub P n) :
    (𝒯.L n).S x ∈ 𝒯.sub P n := fun i hi => by
  have h1 := DFunLike.congr_fun ((𝒯.L n).lev.pr_comm i).eq x
  change (𝒯.L n).S ((𝒯.L n).lev.pr i x) = (𝒯.L n).lev.pr i ((𝒯.L n).S x) at h1
  rw [← h1, hx i hi, map_zero]

section Limit

variable {𝒯} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯 H)

theorem Emb.exists_up_sub {n m : ℕ} (h : n ≤ m) (x : (𝒯.L n).E) : ∃ x' : (𝒯.L m).E, e.ι m x' = e.ι n x ∧
    (∀ i, (𝒯.L n).lev.pr i x = x → (𝒯.L m).lev.pr i x' = x') ∧
    ∀ P : I → Prop, x ∈ 𝒯.sub P n → x' ∈ 𝒯.sub P m := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl, fun _ h => h, fun _ h => h⟩
  | succ m _ ih =>
    obtain ⟨x', h1, h2, h3⟩ := ih
    exact ⟨𝒯.J m x', (e.ι_J m x').trans h1, fun i hi => 𝒯.J_block (h2 i hi), fun P hP => 𝒯.J_sub (h3 P hP)⟩

/-- The union of the `ι_n (𝒯.sub P n)`. -/
def Emb.UU (P : I → Prop) : Submodule ℂ H where
  carrier := {y | ∃ n, ∃ x ∈ 𝒯.sub P n, e.ι n x = y}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
    obtain ⟨x', h1, -, h2⟩ := e.exists_up_sub (le_max_left n m) x
    obtain ⟨y', h3, -, h4⟩ := e.exists_up_sub (le_max_right n m) y
    exact ⟨max n m, x' + y', Submodule.add_mem _ (h2 P hx) (h4 P hy), by rw [map_add, h1, h3]⟩
  smul_mem' := by
    rintro a _ ⟨n, x, hx, rfl⟩
    exact ⟨n, a • x, Submodule.smul_mem _ a hx, map_smul _ _ _⟩

/-- The closure of the union of the `ι_n (𝒯.sub P n)`. -/
def Emb.HH (P : I → Prop) : Submodule ℂ H := (e.UU P).topologicalClosure

theorem Emb.isClosed_HH (P : I → Prop) : IsClosed (e.HH P : Set H) := Submodule.isClosed_topologicalClosure _

theorem Emb.ι_mem_HH {P : I → Prop} {n : ℕ} {x : (𝒯.L n).E} (hx : x ∈ 𝒯.sub P n) : e.ι n x ∈ e.HH P :=
  Submodule.le_topologicalClosure _ ⟨n, x, hx, rfl⟩

theorem Emb.HH_mono {P P' : I → Prop} (h : ∀ i, P i → P' i) : e.HH P ≤ e.HH P' := by
  refine Submodule.topologicalClosure_mono ?_
  rintro _ ⟨n, x, hx, rfl⟩
  exact ⟨n, x, fun i hi => hx i fun h' => hi (h i h'), rfl⟩

theorem Emb.HH_induction {P : I → Prop} {p : H → Prop} (hp : IsClosed {x | p x}) (N : ℕ)
    (h : ∀ m ≥ N, ∀ x ∈ 𝒯.sub P m, p (e.ι m x)) {y : H} (hy : y ∈ e.HH P) : p y := by
  have h1 : (e.UU P : Set H) ⊆ {x | p x} := by
    rintro _ ⟨n, x, hx, rfl⟩
    obtain ⟨x', h1, -, h2⟩ := e.exists_up_sub (le_max_left n N) x
    have h3 := h _ (le_max_right n N) x' (h2 P hx)
    rwa [h1] at h3
  exact closure_minimal h1 hp hy

theorem Emb.T_mem_HH {P : I → Prop} {y : H} (hy : y ∈ e.HH P) : e.T y ∈ e.HH P := by
  refine e.HH_induction (p := fun y => e.T y ∈ e.HH P) ((e.isClosed_HH P).preimage e.T.continuous) 0
    (fun m _ x hx => ?_) hy
  have h1 : Tendsto (fun n => e.st n (e.ι m x)) atTop (𝓝 (e.T (e.ι m x))) :=
    (ContinuousLinearMap.apply ℂ H (e.ι m x)).continuous.continuousAt.tendsto.comp e.tendsto_T
  refine (e.isClosed_HH P).mem_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨x', h2, -, h3⟩ := e.exists_up_sub hn x
  rw [← h2, e.st_self]
  exact e.ι_mem_HH (𝒯.S_sub (h3 P hx))

/-- `P` is closed under the relations that are treated. -/
def Tower.Closed (𝒯 : Tower I Sig T') (P : I → Prop) : Prop :=
  ∀ n, P (𝒯.rel n).2.1 → P (𝒯.rel n).2.2 → P (𝒯.rel n).1

theorem Emb.exists_perp {P : I → Prop} (hP : 𝒯.Closed P) {n : ℕ} {u : (𝒯.L n).E}
    (hu : ∀ j, P j → ∀ g, (𝒯.L n).lev.pr j g = g → inner ℂ g u = 0) :
    ∃ y : H, (∀ x ∈ e.HH P, inner ℂ x y = 0) ∧ ‖y - e.ι n u‖ ≤ 1 / 4 * (1 / 2 : ℝ) ^ n * ‖u‖ := by
  let Q : ℕ → Type := fun k => {u : (𝒯.L (n + k)).E // ∀ j, P j → ∀ g, (𝒯.L (n + k)).lev.pr j g = g → inner ℂ g u = 0}
  have hstep : ∀ k (u : Q k), ∃ u' : Q (k + 1),
      ‖u'.1 - 𝒯.J (n + k) u.1‖ ≤ (1 / 2 : ℝ) ^ (n + k + 4) * ‖u.1‖ := fun k u => by
    obtain ⟨u', h1, h2⟩ := (𝒯.good (n + k)).perp P (hP (n + k)) u.1 u.2
    exact ⟨⟨u', h1⟩, h2⟩
  choose nx hnx using hstep
  let w : ∀ k, Q k := fun k => Nat.rec (motive := Q) ⟨u, hu⟩ (fun k u => nx k u) k
  have hw : ∀ k, ‖(w (k + 1)).1 - 𝒯.J (n + k) (w k).1‖ ≤ (1 / 2 : ℝ) ^ (n + k + 4) * ‖(w k).1‖ := fun k => hnx k (w k)
  have hpow : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hnorm : ∀ k, ‖(w k).1‖ ≤ (2 - (1 / 2 : ℝ) ^ k) * ‖u‖ := fun k => by
    induction k with
    | zero =>
      rw [pow_zero]
      change ‖u‖ ≤ _
      linarith
    | succ k ih =>
      have h1 : ‖(w (k + 1)).1‖ ≤ ‖(w (k + 1)).1 - 𝒯.J (n + k) (w k).1‖ + ‖𝒯.J (n + k) (w k).1‖ := by
        simpa using norm_add_le ((w (k + 1)).1 - 𝒯.J (n + k) (w k).1) (𝒯.J (n + k) (w k).1)
      rw [(𝒯.J (n + k)).norm_map] at h1
      have h2 : (1 / 2 : ℝ) ^ (n + k + 4) ≤ (1 / 2) ^ k * (1 / 16) := by
        have h3 : (1 / 2 : ℝ) ^ (n + k + 4) = (1 / 2) ^ n * ((1 / 2) ^ k * (1 / 16)) := by ring
        rw [h3]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have h4 := hpow k
      have h5 : ‖(w k).1‖ ≤ 2 * ‖u‖ := ih.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have h6 : (1 / 2 : ℝ) ^ (n + k + 4) * ‖(w k).1‖ ≤ (1 / 2) ^ k * (1 / 16) * (2 * ‖u‖) :=
        mul_le_mul h2 h5 (norm_nonneg _) (by positivity)
      have h7 := hw k
      rw [pow_succ]
      nlinarith [norm_nonneg u, mul_nonneg h4.le (norm_nonneg u)]
  let a : ℕ → H := fun k => e.ι (n + k) (w k).1
  have ha : ∀ k, dist (a k) (a (k + 1)) ≤ (1 / 8 * (1 / 2 : ℝ) ^ n * ‖u‖) * (1 / 2) ^ k := fun k => by
    have h1 : a (k + 1) - a k = e.ι (n + k + 1) ((w (k + 1)).1 - 𝒯.J (n + k) (w k).1) := by
      rw [map_sub, e.ι_J]
      rfl
    rw [dist_comm, dist_eq_norm, h1, (e.ι _).norm_map]
    have h2 : ‖(w k).1‖ ≤ 2 * ‖u‖ :=
      (hnorm k).trans (mul_le_mul_of_nonneg_right (by linarith [hpow k]) (norm_nonneg _))
    refine (hw k).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    ring
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2 : ℝ) _ (by norm_num) ha)
  refine ⟨y, fun x hx => ?_, ?_⟩
  · refine e.HH_induction (p := fun x => inner ℂ x y = 0)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) n (fun m hm z hz => ?_) hx
    have h1 : Tendsto (fun k => inner ℂ (e.ι m z) (a k)) atTop (𝓝 (inner ℂ (e.ι m z) y)) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hy
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with k hk
    obtain ⟨z', h2, -, h3⟩ := e.exists_up_sub (hk.trans (Nat.le_add_left k n)) z
    have h4 := h3 P hz
    change 0 = inner ℂ (e.ι m z) (e.ι (n + k) (w k).1)
    rw [← h2, (e.ι _).inner_map_map, ← (𝒯.L (n + k)).lev.sum_pr_apply z', sum_inner]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hi : P i
    · exact (w k).2 i hi _ ((𝒯.L (n + k)).lev.pr_idem i z')
    · rw [h4 i hi, inner_zero_left]
  · have h1 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) _ (by norm_num) ha hy
    have h2 : a 0 = e.ι n u := rfl
    rw [h2, dist_comm, dist_eq_norm] at h1
    refine h1.trans (le_of_eq ?_)
    ring

/-- `E_n ∩ HH P` is the sum of the blocks `i ∈ P` of `E_n`. -/
theorem Emb.mem_sub_of_mem_HH {P : I → Prop} (hP : 𝒯.Closed P) {n : ℕ} {x : (𝒯.L n).E} (hx : e.ι n x ∈ e.HH P) :
    x ∈ 𝒯.sub P n := by
  obtain ⟨x₁, h1, x₂, h2, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := 𝒯.sub P n) x
  have h3 : e.ι n x₂ ∈ e.HH P := by
    have h4 := (e.HH P).sub_mem hx (e.ι_mem_HH h1)
    rwa [map_add, add_sub_cancel_left] at h4
  obtain ⟨y, h5, h6⟩ := e.exists_perp hP (u := x₂) fun j hj g hg =>
    Submodule.inner_right_of_mem_orthogonal (𝒯.block_mem_sub hj hg) h2
  have h7 : ‖x₂‖ ^ 2 ≤ ‖x₂‖ * (1 / 4 * ‖x₂‖) := by
    have h8 : inner ℂ (e.ι n x₂) (e.ι n x₂ - y) = inner ℂ (e.ι n x₂) (e.ι n x₂) := by
      rw [inner_sub_right, h5 _ h3, sub_zero]
    have h9 := norm_inner_le_norm (𝕜 := ℂ) (e.ι n x₂) (e.ι n x₂ - y)
    rw [h8, (e.ι n).inner_map_map, inner_self_eq_norm_sq_to_K, (e.ι n).norm_map, norm_sub_rev] at h9
    have h10 : ‖((‖x₂‖ : ℂ)) ^ 2‖ = ‖x₂‖ ^ 2 := by
      rw [norm_pow, Complex.norm_real, norm_norm]
    have h11 : 1 / 4 * (1 / 2 : ℝ) ^ n * ‖x₂‖ ≤ 1 / 4 * ‖x₂‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    refine le_trans (le_of_eq h10.symm) (h9.trans ?_)
    exact mul_le_mul_of_nonneg_left (h6.trans h11) (norm_nonneg _)
  have h8 : ‖x₂‖ = 0 := by
    by_contra h
    have : 0 < ‖x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    nlinarith
  rw [norm_eq_zero.1 h8, add_zero]
  exact h1

theorem Emb.not_finiteDimensional_gap {P P' : I → Prop} (hP : 𝒯.Closed P) (hPP : ∀ i, P i → P' i) {j : I}
    (hj : P' j) (hj' : ¬ P j) : ¬ FiniteDimensional ℂ ↥(e.HH P' ⊓ (e.HH P)ᗮ) := by
  intro hf
  set G := e.HH P' ⊓ (e.HH P)ᗮ with hG
  have : CompleteSpace (e.HH P) := (e.isClosed_HH P).completeSpace_coe
  let n := Module.finrank ℂ G
  let L := 𝒯.L n
  let f : L.E →ₗ[ℂ] H := ((e.HH P)ᗮ.starProjection : H →ₗ[ℂ] H) ∘ₗ (e.ι n).toLinearMap
  have hf0 : ∀ x, f x = 0 → x ∈ 𝒯.sub P n := fun x hx => by
    refine e.mem_sub_of_mem_HH hP ?_
    have h1 : e.ι n x ∈ (e.HH P)ᗮᗮ := (Submodule.starProjection_apply_eq_zero_iff _).1 hx
    rwa [Submodule.orthogonal_orthogonal] at h1
  have hsub : ∀ l : ℕ, L.lev.pr j ((L.S ^ l) (L.v j)) = (L.S ^ l) (L.v j) := fun l => by
    rw [L.lev.pr_pow, ite_eq_left rfl]
  have hli : LinearIndependent ℂ fun l : Fin L.d => (L.S ^ (l : ℕ)) (L.v j) :=
    L.lev.li.comp (fun l : Fin L.d => (j, l)) fun _ _ h => (Prod.ext_iff.1 h).2
  have hfli : LinearIndependent ℂ (f ∘ fun l : Fin L.d => (L.S ^ (l : ℕ)) (L.v j)) := by
    refine hli.map ?_
    rw [Submodule.disjoint_def]
    intro x hx hx0
    have h1 : Submodule.span ℂ (Set.range fun l : Fin L.d => (L.S ^ (l : ℕ)) (L.v j)) ≤
        LinearMap.ker ((L.lev.pr j : L.E →ₗ[ℂ] L.E) - LinearMap.id) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact sub_eq_zero.2 (hsub l)
    have h2 : L.lev.pr j x = x := sub_eq_zero.1 (h1 hx)
    rw [← h2]
    exact hf0 x hx0 j hj'
  have hmem : ∀ l : Fin L.d, f ((L.S ^ (l : ℕ)) (L.v j)) ∈ G := fun l => by
    have h1 : e.ι n ((L.S ^ (l : ℕ)) (L.v j)) ∈ e.HH P' := e.ι_mem_HH (𝒯.block_mem_sub hj (hsub l))
    have h2 : e.ι n ((L.S ^ (l : ℕ)) (L.v j)) - f ((L.S ^ (l : ℕ)) (L.v j)) ∈ (e.HH P)ᗮᗮ :=
      Submodule.sub_starProjection_mem_orthogonal _
    rw [Submodule.orthogonal_orthogonal] at h2
    have h3 := (e.HH P').sub_mem h1 (e.HH_mono hPP h2)
    rw [sub_sub_cancel] at h3
    exact ⟨h3, Submodule.starProjection_apply_mem _ _⟩
  have hG : LinearIndependent ℂ fun l : Fin L.d => (⟨f ((L.S ^ (l : ℕ)) (L.v j)), hmem l⟩ : G) :=
    LinearIndependent.of_comp G.subtype hfli
  have h1 := hG.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 : n < L.d := 𝒯.lt_dim n
  exact absurd h1 (not_le.2 h2)

/-- `w` is orthogonal to the blocks `i` of all levels. -/
def Emb.Orth (i : I) (w : H) : Prop := ∀ (n : ℕ) (x : (𝒯.L n).E), (𝒯.L n).lev.pr i x = x → inner ℂ (e.ι n x) w = 0

/-- If `(i, b, c)` is treated infinitely often, `w ⊥ b` and `w ⊥ c` imply `w ⊥ i`. -/
theorem Emb.orth_of_rel {i b c : I} (hrel : ∀ N, ∃ m ≥ N, ¬ Even m ∧ 𝒯.rel m = (i, b, c)) {w : H} (hb : e.Orth b w)
    (hc : e.Orth c w) : e.Orth i w := by
  intro n x hx
  have key : ∀ N ≥ n, ‖inner ℂ (e.ι n x) w‖ ≤ (1 / 2 : ℝ) ^ N * (‖x‖ * ‖w‖) := fun N hN => by
    obtain ⟨m, hm, hodd, hr⟩ := hrel N
    obtain ⟨x', h1, h2, -⟩ := e.exists_up_sub (hN.trans hm) x
    have h3 := (𝒯.good m).join hodd
    rw [hr] at h3
    obtain ⟨y, y', h4, h5, h6⟩ := h3 x' (h2 i hx)
    have h7 : inner ℂ (e.ι n x) w = inner ℂ (e.ι (m + 1) (𝒯.J m x' - (y + y'))) w := by
      rw [map_sub, map_add, inner_sub_left, inner_add_left, hb _ y h4, hc _ y' h5, add_zero, sub_zero, e.ι_J, h1]
    have h8 : ‖x'‖ = ‖x‖ := by rw [← (e.ι m).norm_map x', h1, (e.ι n).norm_map]
    rw [h7]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(e.ι _).norm_map, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h6.trans ?_) (norm_nonneg _)
    rw [h8]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm.le.trans (Nat.le_add_right m 4))
  have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * (‖x‖ * ‖w‖)) atTop (𝓝 (0 * (‖x‖ * ‖w‖))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at h1
  have h2 : ‖inner ℂ (e.ι n x) w‖ ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    exact key N hN
  exact norm_le_zero_iff.1 h2

theorem Emb.orth_HH {P : I → Prop} {w : H} (h : ∀ i, P i → e.Orth i w) {y : H} (hy : y ∈ e.HH P) : inner ℂ y w = 0 := by
  refine e.HH_induction (p := fun y => inner ℂ y w = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) 0 (fun m _ x hx => ?_) hy
  rw [← (𝒯.L m).lev.sum_pr_apply x, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : P i
  · exact h i hi m _ ((𝒯.L m).lev.pr_idem i x)
  · rw [hx i hi, map_zero, inner_zero_left]

end Limit

end FinInv.Base0
