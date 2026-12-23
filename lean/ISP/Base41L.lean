import ISP.Base41J
import ISP.FunctorStep3c

/-!
# The limit operator

`Tower I` is a sequence of levels `E_n` with links and the properties `Good` of all steps, and `Emb 𝒯 H` is a family of
isometries `ι_n : E_n → H` into a Hilbert space `H` with `ι_{n+1} ∘ J_n = ι_n` and dense union of the ranges.

* `ch n G m`: for an operator `G` on `E_n` the operator `Γ_{m-1} … Γ_n (G)` on `E_m`, `m ≥ n`.
* `hat n G`: the operator on `H` with `hat n G (ι_m x) = ι_m (ch n G m x)` for `m ≥ n`. It is the strong limit of the
  operators `ι_m (ch n G m) ι_m^*`. The map `hat n` is linear and multiplicative, `‖hat n G‖ ≤ ‖G‖`, and
  `hat (n+1) (Γ_n G) = hat n G`.
* `𝒯.T`: the limit in norm of `hat n S_n`, with `‖T - hat n S_n‖ ≤ λ_n` (`norm_T_sub_le`) and `‖T‖ ≤ 1`.
* `cert`: `hat n (q(S_n))` is within `C λ_n` of `q(T)` if `q(0) = 0` and `|q|_1 ≤ C`.
* `spectralRadius_T`: `T` is quasinilpotent, since `(hat n S_n)^{d_n} = 0` and `d_n λ_n ≤ (n+1)^{-d_n}` for `n ≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace ISP.Base41

open Polynomial Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A sequence of levels with links between them. -/
structure Tower (I : Type) [Fintype I] [DecidableEq I] where
  /-- The levels. -/
  L : ℕ → Lv I
  /-- The numbers `λ_n`. -/
  lam : ℕ → ℝ
  /-- The links. -/
  K : ∀ n, Link (L n) (L (n + 1))
  /-- The relation that is treated in the step `n`, if `n` is odd. -/
  rel : ℕ → I × I × I
  good : ∀ n, Good n (rel n) (L n) (lam n) (L (n + 1)) (lam (n + 1)) (K n)
  lam_zero_pos : 0 < lam 0
  lam_zero_le : lam 0 ≤ 1

/-- The isometry `J_n : E_n → E_{n+1}`. -/
noncomputable def Tower.J (𝒯 : Tower I) (n : ℕ) : (𝒯.L n).E →ₗᵢ[ℂ] (𝒯.L (n + 1)).E := jmp (𝒯.K n).V

theorem Tower.lam_pos (𝒯 : Tower I) (n : ℕ) : 0 < 𝒯.lam n := by
  rcases n with _ | n
  · exact 𝒯.lam_zero_pos
  · exact (𝒯.good n).pos

theorem Tower.lam_le_pow (𝒯 : Tower I) (n : ℕ) : 𝒯.lam n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simpa using 𝒯.lam_zero_le
  | succ n ih =>
    have := (𝒯.good n).half
    rw [pow_succ]
    linarith

theorem Tower.lt_dim (𝒯 : Tower I) (n : ℕ) : n < (𝒯.L n).d := by
  induction n with
  | zero => exact (𝒯.L 0).lev.pos
  | succ n ih =>
    have := (𝒯.good n).dim
    omega

/-- Compatible isometries into `H` with dense union of the ranges. -/
structure Emb (𝒯 : Tower I) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The isometries. -/
  ι : ∀ n, (𝒯.L n).E →ₗᵢ[ℂ] H
  ι_J : ∀ n x, ι (n + 1) (𝒯.J n x) = ι n x
  dense : ∀ (x : H) (ε : ℝ), 0 < ε → ∃ n, ∀ m ≥ n, ∃ y, ‖ι m y - x‖ < ε

/-! ### The operators on the later levels -/

section Chain

variable (𝒯 : Tower I)

/-- `Γ_{m-1} … Γ_n (G)`. -/
noncomputable def ch (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) : (𝒯.L m).E →L[ℂ] (𝒯.L m).E :=
  Nat.leRec (motive := fun m _ => (𝒯.L m).E →L[ℂ] (𝒯.L m).E) G (fun k _ g => gam (𝒯.K k).V g) h

theorem ch_self (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : ch 𝒯 n G n le_rfl = G := Nat.leRec_self _ _

theorem ch_succ (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) :
    ch 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) = gam (𝒯.K m).V (ch 𝒯 n G m h) := Nat.leRec_succ _ _ h

theorem ch_J (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E) :
    ch 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) (𝒯.J m x) = 𝒯.J m (ch 𝒯 n G m h x) := by
  rw [ch_succ]
  exact gam_jmp _ _ _

theorem norm_ch_le (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) : ‖ch 𝒯 n G m h‖ ≤ ‖G‖ := by
  induction m, h using Nat.le_induction with
  | base => rw [ch_self]
  | succ m h ih => rw [ch_succ (h := h)]; exact (norm_gam_le _ _).trans ih

theorem ch_add (n : ℕ) (G G' : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) :
    ch 𝒯 n (G + G') m h = ch 𝒯 n G m h + ch 𝒯 n G' m h := by
  induction m, h using Nat.le_induction with
  | base => rw [ch_self, ch_self, ch_self]
  | succ m h ih => rw [ch_succ (h := h), ch_succ (h := h), ch_succ (h := h), ih, gam_add]

theorem ch_smul (n : ℕ) (a : ℂ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) :
    ch 𝒯 n (a • G) m h = a • ch 𝒯 n G m h := by
  induction m, h using Nat.le_induction with
  | base => rw [ch_self, ch_self]
  | succ m h ih => rw [ch_succ (h := h), ch_succ (h := h), ih, gam_smul]

theorem ch_mul (n : ℕ) (G G' : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) :
    ch 𝒯 n (G * G') m h = ch 𝒯 n G m h * ch 𝒯 n G' m h := by
  induction m, h using Nat.le_induction with
  | base => rw [ch_self, ch_self, ch_self]
  | succ m h ih => rw [ch_succ (h := h), ch_succ (h := h), ch_succ (h := h), ih, gam_mul]

theorem ch_left (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n + 1 ≤ m) :
    ch 𝒯 (n + 1) (gam (𝒯.K n).V G) m h = ch 𝒯 n G m ((Nat.le_succ n).trans h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have h1 := ch_succ 𝒯 n G n le_rfl
    rw [ch_self] at h1
    rw [ch_self]
    exact h1.symm
  | succ m h ih =>
    have h1 := ch_succ 𝒯 n G m ((Nat.le_succ n).trans h)
    rw [ch_succ (h := h), ih]
    exact h1.symm

end Chain

/-! ### The operators on `H` -/

section Limit

variable {𝒯 : Tower I} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯 H)

/-- A vector of `E_n` as a vector of `E_m`, with the action of the operators. -/
theorem Emb.exists_up {n m : ℕ} (h : n ≤ m) (x : (𝒯.L n).E) : ∃ x' : (𝒯.L m).E, e.ι m x' = e.ι n x ∧
    ∀ (k : ℕ) (hk : k ≤ n) (G : (𝒯.L k).E →L[ℂ] (𝒯.L k).E),
      e.ι m (ch 𝒯 k G m (hk.trans h) x') = e.ι n (ch 𝒯 k G n hk x) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl, fun _ _ _ => rfl⟩
  | succ m h ih =>
    obtain ⟨x', h1, h2⟩ := ih
    refine ⟨𝒯.J m x', (e.ι_J m x').trans h1, fun k hk G => ?_⟩
    have h3 := ch_J 𝒯 k G m (hk.trans h) x'
    rw [h3, e.ι_J]
    exact h2 k hk G

/-- What holds on all `ι_m (E_m)`, `m ≥ n`, and is closed holds on `H`. -/
theorem Emb.closed_induction {p : H → Prop} (hp : IsClosed {x | p x}) (n : ℕ) (h : ∀ m ≥ n, ∀ y, p (e.ι m y)) (x : H) :
    p x := by
  have h1 : x ∈ closure {x | p x} := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨k, hk⟩ := e.dense x ε hε
    obtain ⟨y, hy⟩ := hk (max n k) (le_max_right _ _)
    refine ⟨e.ι _ y, h _ (le_max_left _ _) y, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hy
  rwa [hp.closure_eq] at h1

theorem Emb.ext {A B : H →L[ℂ] H} (n : ℕ) (h : ∀ m ≥ n, ∀ y, A (e.ι m y) = B (e.ι m y)) : A = B :=
  ContinuousLinearMap.ext fun x => e.closed_induction (isClosed_eq A.continuous B.continuous) n h x

/-- The adjoint of `ι_n`. -/
noncomputable def Emb.P (n : ℕ) : H →L[ℂ] (𝒯.L n).E := ContinuousLinearMap.adjoint (e.ι n).toContinuousLinearMap

theorem Emb.inner_P (n : ℕ) (x : (𝒯.L n).E) (y : H) : inner ℂ x (e.P n y) = inner ℂ (e.ι n x) y :=
  ContinuousLinearMap.adjoint_inner_right (e.ι n).toContinuousLinearMap x y

theorem Emb.P_ι (n : ℕ) (x : (𝒯.L n).E) : e.P n (e.ι n x) = x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [e.inner_P, (e.ι n).inner_map_map]

theorem Emb.norm_P_le (n : ℕ) (y : H) : ‖e.P n y‖ ≤ ‖y‖ := by
  have h1 : ‖e.P n‖ ≤ 1 := by
    rw [Emb.P, LinearIsometryEquiv.norm_map]
    exact (e.ι n).norm_toContinuousLinearMap_le
  exact ((e.P n).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

theorem Emb.exists_hat (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ ‖G‖ ∧
    ∀ (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E), A (e.ι m x) = e.ι m (ch 𝒯 n G m h x) := by
  let f : ℕ → H →L[ℂ] H := fun k =>
    (e.ι (n + k)).toContinuousLinearMap ∘L ch 𝒯 n G (n + k) (Nat.le_add_right n k) ∘L e.P (n + k)
  have hfa : ∀ k x, f k x = e.ι (n + k) (ch 𝒯 n G (n + k) (Nat.le_add_right n k) (e.P (n + k) x)) := fun _ _ => rfl
  have hfn : ∀ k x, ‖f k x‖ ≤ ‖G‖ * ‖x‖ := fun k x => by
    rw [hfa, (e.ι _).norm_map]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (norm_ch_le 𝒯 n G _ _) (e.norm_P_le _ x) (norm_nonneg _) (norm_nonneg _)
  have hfe : ∀ (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E) (k : ℕ), m ≤ n + k →
      f k (e.ι m x) = e.ι m (ch 𝒯 n G m h x) := fun m h x k hk => by
    obtain ⟨x', h1, h2⟩ := e.exists_up hk x
    rw [hfa, ← h1, e.P_ι]
    exact h2 n h G
  have hfc : ∀ x, CauchySeq fun k => f k x := fun x => by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hc : (0 : ℝ) < 2 * (‖G‖ + 1) := by positivity
    obtain ⟨m₀, hm₀⟩ := e.dense x (ε / (2 * (‖G‖ + 1))) (div_pos hε hc)
    obtain ⟨y, hy⟩ := hm₀ (max n m₀) (le_max_right _ _)
    refine ⟨max n m₀, fun k hk => ?_⟩
    have h1 := hfe _ (le_max_left n m₀) y k (hk.le.trans (Nat.le_add_left _ _))
    have h2 := hfe _ (le_max_left n m₀) y (max n m₀) (Nat.le_add_left _ _)
    have h3 : f k x - f (max n m₀) x = f k (x - e.ι _ y) - f (max n m₀) (x - e.ι _ y) := by
      rw [map_sub, map_sub, h1, h2]
      abel
    rw [dist_eq_norm, h3]
    have h4 : ‖x - e.ι _ y‖ < ε / (2 * (‖G‖ + 1)) := by rwa [norm_sub_rev]
    rw [lt_div_iff₀ hc] at h4
    calc ‖f k (x - e.ι _ y) - f (max n m₀) (x - e.ι _ y)‖ ≤ ‖G‖ * ‖x - e.ι _ y‖ + ‖G‖ * ‖x - e.ι _ y‖ :=
          (norm_sub_le _ _).trans (add_le_add (hfn _ _) (hfn _ _))
      _ < ε := by nlinarith [norm_nonneg (x - e.ι _ y), norm_nonneg G]
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hfc x)
  let A₀ : H →ₗ[ℂ] H :=
    { toFun := g
      map_add' := fun x y => tendsto_nhds_unique (hg (x + y)) (by simpa only [map_add] using (hg x).add (hg y))
      map_smul' := fun a x => tendsto_nhds_unique (hg (a • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (hg x).const_smul a) }
  have hA : ∀ x, ‖A₀ x‖ ≤ ‖G‖ * ‖x‖ := fun x =>
    le_of_tendsto (hg x).norm (Eventually.of_forall fun k => hfn k x)
  refine ⟨A₀.mkContinuous ‖G‖ hA, LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _, fun m h x => ?_⟩
  refine tendsto_nhds_unique (hg (e.ι m x)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (hfe m h x k (hk.trans (Nat.le_add_left _ _))).symm

/-- The operator on `H` defined by an operator `G` on `E_n`. -/
noncomputable def Emb.hat (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : H →L[ℂ] H := Classical.choose (e.exists_hat n G)

theorem Emb.norm_hat_le (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : ‖e.hat n G‖ ≤ ‖G‖ :=
  (Classical.choose_spec (e.exists_hat n G)).1

theorem Emb.hat_ι (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E) :
    e.hat n G (e.ι m x) = e.ι m (ch 𝒯 n G m h x) := (Classical.choose_spec (e.exists_hat n G)).2 m h x

theorem Emb.hat_self (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (x : (𝒯.L n).E) :
    e.hat n G (e.ι n x) = e.ι n (G x) := by
  rw [e.hat_ι n G n le_rfl, ch_self]

theorem Emb.hat_add (n : ℕ) (G G' : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : e.hat n (G + G') = e.hat n G + e.hat n G' :=
  e.ext n fun m hm y => by
    rw [add_apply, e.hat_ι n _ m hm, e.hat_ι n _ m hm, e.hat_ι n _ m hm, ch_add, add_apply, map_add]

theorem Emb.hat_smul (n : ℕ) (a : ℂ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : e.hat n (a • G) = a • e.hat n G :=
  e.ext n fun m hm y => by
    rw [smul_apply, e.hat_ι n _ m hm, e.hat_ι n _ m hm, ch_smul, smul_apply, map_smul]

theorem Emb.hat_sub (n : ℕ) (G G' : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : e.hat n (G - G') = e.hat n G - e.hat n G' := by
  have h : G - G' = G + (-1 : ℂ) • G' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, e.hat_add, e.hat_smul, neg_one_smul, sub_eq_add_neg]

theorem Emb.hat_zero (n : ℕ) : e.hat n 0 = 0 := by
  have h := e.hat_smul n 0 0
  rwa [zero_smul, zero_smul] at h

theorem Emb.hat_mul (n : ℕ) (G G' : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : e.hat n (G * G') = e.hat n G * e.hat n G' :=
  e.ext n fun m hm y => by
    rw [clm_mul_apply, e.hat_ι n _ m hm, e.hat_ι n _ m hm, e.hat_ι n _ m hm, ch_mul]
    rfl

theorem Emb.hat_pow (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (k : ℕ) :
    e.hat n G ^ (k + 1) = e.hat n (G ^ (k + 1)) := by
  induction k with
  | zero => rw [pow_one, pow_one]
  | succ k ih => rw [pow_succ, ih, ← e.hat_mul, ← pow_succ]

theorem Emb.hat_sum (n : ℕ) {κ : Type*} (t : Finset κ) (f : κ → (𝒯.L n).E →L[ℂ] (𝒯.L n).E) :
    e.hat n (∑ k ∈ t, f k) = ∑ k ∈ t, e.hat n (f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact e.hat_zero n
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, e.hat_add, ih]

theorem Emb.aeval_hat (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) {q : ℂ[X]} (hq : q.coeff 0 = 0) :
    aeval (e.hat n G) q = e.hat n (aeval G q) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, e.hat_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e.hat_smul]
  rcases k with _ | k
  · rw [hq, zero_smul, zero_smul]
  · rw [e.hat_pow]

theorem Emb.hat_succ (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : e.hat (n + 1) (gam (𝒯.K n).V G) = e.hat n G :=
  e.ext (n + 1) fun m hm y => by
    rw [e.hat_ι (n + 1) _ m hm, e.hat_ι n _ m ((Nat.le_succ n).trans hm), ch_left]

/-- If `ran G ⊥ u`, then the range of `hat n G` is orthogonal to `ι_n u`. -/
theorem Emb.inner_hat (n : ℕ) {G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E} {u : (𝒯.L n).E} (hu : ∀ y, inner ℂ u (G y) = 0) (x : H) :
    inner ℂ (e.ι n u) (e.hat n G x) = 0 := by
  have key : ∀ m (h : n ≤ m), ∃ u' : (𝒯.L m).E, e.ι m u' = e.ι n u ∧ ∀ y, inner ℂ u' (ch 𝒯 n G m h y) = 0 := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => exact ⟨u, rfl, fun y => by rw [ch_self]; exact hu y⟩
    | succ m h ih =>
      obtain ⟨u', h1, h2⟩ := ih
      refine ⟨𝒯.J m u', (e.ι_J m u').trans h1, fun y => ?_⟩
      rw [ch_succ 𝒯 n G m h]
      exact inner_jmp_gam _ h2 y
  refine e.closed_induction (p := fun x => inner ℂ (e.ι n u) (e.hat n G x) = 0)
    (isClosed_eq (continuous_const.inner (e.hat n G).continuous) continuous_const) n (fun m hm y => ?_) x
  obtain ⟨u', h1, h2⟩ := key m hm
  rw [e.hat_ι n G m hm, ← h1, (e.ι m).inner_map_map, h2]

/-! ### The limit operator -/

theorem Emb.norm_hat_succ_sub_le (n : ℕ) :
    ‖e.hat (n + 1) (𝒯.L (n + 1)).S - e.hat n (𝒯.L n).S‖ ≤ 𝒯.lam n - 𝒯.lam (n + 1) := by
  rw [← e.hat_succ n, ← e.hat_sub]
  refine ((e.norm_hat_le _ _).trans (𝒯.good n).near).trans ?_
  have := (𝒯.good n).half
  linarith

theorem Emb.norm_hat_sub_le {n m : ℕ} (h : n ≤ m) :
    ‖e.hat m (𝒯.L m).S - e.hat n (𝒯.L n).S‖ ≤ 𝒯.lam n - 𝒯.lam m := by
  induction m, h using Nat.le_induction with
  | base => rw [sub_self, norm_zero, sub_self]
  | succ m h ih =>
    have h1 := e.norm_hat_succ_sub_le m
    have h2 := norm_add_le (e.hat (m + 1) (𝒯.L (m + 1)).S - e.hat m (𝒯.L m).S)
      (e.hat m (𝒯.L m).S - e.hat n (𝒯.L n).S)
    rw [sub_add_sub_cancel] at h2
    linarith

theorem Emb.exists_T : ∃ T : H →L[ℂ] H, Tendsto (fun n => e.hat n (𝒯.L n).S) atTop (𝓝 T) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_)
  rw [dist_comm, dist_eq_norm, one_mul]
  have h1 := e.norm_hat_succ_sub_le n
  have h2 := 𝒯.lam_pos (n + 1)
  have h3 := 𝒯.lam_le_pow n
  linarith

/-- The limit operator. -/
noncomputable def Emb.T : H →L[ℂ] H := Classical.choose e.exists_T

theorem Emb.tendsto_T : Tendsto (fun n => e.hat n (𝒯.L n).S) atTop (𝓝 e.T) := Classical.choose_spec e.exists_T

theorem Emb.norm_T_sub_le (n : ℕ) : ‖e.T - e.hat n (𝒯.L n).S‖ ≤ 𝒯.lam n := by
  refine le_of_tendsto (e.tendsto_T.sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have h1 := e.norm_hat_sub_le hm
  have h2 := 𝒯.lam_pos m
  linarith

theorem Emb.norm_hat_S_le (n : ℕ) : ‖e.hat n (𝒯.L n).S‖ ≤ 1 := (e.norm_hat_le _ _).trans (𝒯.L n).lev.norm.le

theorem Emb.norm_T_le : ‖e.T‖ ≤ 1 :=
  le_of_tendsto e.tendsto_T.norm (Eventually.of_forall fun n => e.norm_hat_S_le n)

theorem Emb.cert (n : ℕ) {q : ℂ[X]} (hq : q.coeff 0 = 0) {C : ℝ} (hC : wt q ≤ C) :
    ‖e.hat n (aeval (𝒯.L n).S q) - aeval e.T q‖ ≤ C * 𝒯.lam n := by
  rw [← e.aeval_hat n _ hq]
  refine (price (e.norm_hat_S_le n) e.norm_T_le q).trans ?_
  have h1 := e.norm_T_sub_le n
  rw [norm_sub_rev] at h1
  exact mul_le_mul hC h1 (norm_nonneg _) ((wt_nonneg q).trans hC)

/-- `T` is quasinilpotent. -/
theorem Emb.spectralRadius_T : spectralRadius ℂ e.T = 0 := by
  refine Functor.spectralRadius_eq_zero_of_forall' e.T fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  obtain ⟨k, hk⟩ : ∃ k, (𝒯.L (n + 1)).d = k + 1 := ⟨(𝒯.L (n + 1)).d - 1, by have := (𝒯.L (n + 1)).lev.pos; omega⟩
  refine ⟨k, ?_⟩
  have h1 : e.hat (n + 1) (𝒯.L (n + 1)).S ^ (k + 1) = 0 := by
    rw [e.hat_pow, ← hk, (𝒯.L (n + 1)).lev.pow, e.hat_zero]
  have h2 := norm_pow_sub_pow_le e.norm_T_le (e.norm_hat_S_le (n + 1)) (k + 1)
  rw [h1, sub_zero] at h2
  have h3 := (𝒯.good n).small
  rw [hk] at h3
  have h4 : ((k + 1 : ℕ) : ℝ) * ‖e.T - e.hat (n + 1) (𝒯.L (n + 1)).S‖ ≤ ((k + 1 : ℕ) : ℝ) * 𝒯.lam (n + 1) :=
    mul_le_mul_of_nonneg_left (e.norm_T_sub_le (n + 1)) (Nat.cast_nonneg _)
  refine h2.trans (h4.trans (h3.trans ?_))
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine inv_le_of_inv_le₀ hε ?_
  linarith

end Limit

end ISP.Base41
