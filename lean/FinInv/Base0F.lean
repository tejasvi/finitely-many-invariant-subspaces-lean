import FinInv.Base0E
import ISP.Base41K

/-!
# The limit operator for a general connected set `Σ`

`Tower I Σ T'` is a sequence of levels `E_n` with links that have a diagonal part with entries in `Σ`, and with the
properties `Good'` of all steps. `Emb 𝒯 H` is a family of isometries `ι_n : E_n → H` with `ι_{n+1} ∘ J_n = ι_n` and
dense union of the ranges. The definitions and proofs follow `ISP/Base41L.lean`, which is the case without diagonal
parts. `T'` is an element of a normed algebra; it occurs only in the property `Good'`.

* `ch n G m`: the operator `Γ_{m-1} … Γ_n (G)` on `E_m`, where `Γ_n(G) = V (G ⊕ … ⊕ G) V^*`; `cht n G m` is the same
  with `Γ_n(G) + N_n`, where `N_n` is the diagonal part of the link `n`. The difference of two operators of the second
  kind is of the first kind (`cht_sub`).
* `Emb.exists_lim`: a bounded compatible family of operators on the `E_m`, `m ≥ n`, defines an operator on `H`.
* `hat n G` and `st n`: the operators on `H` defined by `ch n G` and by `cht n S_n`.
* `e.T`: the limit in norm of `st n`, with `‖T - st n‖ ≤ λ_n` and `‖T‖ ≤ 1`.
* `cert`: `hat n (q(S_n))` is within `C λ_n + ε` of `q(T)` if `q(0) = 0`, `|q|_1 ≤ C` and `|q| ≤ ε` on `Σ`.
* `inner_st`: if `u` is orthogonal to the range of `G - z`, the same holds for the operator defined by `cht n G`.
* `spectrum_subset`: `σ(T) ⊆ Σ`. For `z ∉ Σ` and large `n`, the inverse of `S_n - z` is a finite geometric sum; the
  operators `R ↦ Γ_m(R) + (N_m - z)⁻¹` continue it to an inverse of `st n - z`, whose norm is at most `1 / (2 λ_n)`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Base0

open Polynomial Filter Topology ISP.Base41

variable {I : Type} [Fintype I] [DecidableEq I] {Sig : Set ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T' : A}

section Maps

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] {n : ℕ}

theorem gam_sub (V : Cop E (n + 1) →ₗᵢ[ℂ] E') (G G' : E →L[ℂ] E) : gam V (G - G') = gam V G - gam V G' :=
  cj_sub V (xop G (n + 1)) (xop G' (n + 1))

theorem inner_jmp (V : Cop E (n + 1) →ₗᵢ[ℂ] E') (u : E) (a : E') :
    inner ℂ (jmp V u) a = inner ℂ (jc n u) (iadj V a) := (inner_iadj V (jc n u) a).symm

/-- If `⟨u, G y⟩ = z ⟨u, y⟩` for all `y`, the same holds for `J u` and `Γ(G)`. -/
theorem inner_jmp_gam_eq (V : Cop E (n + 1) →ₗᵢ[ℂ] E') {G : E →L[ℂ] E} {u : E} {z : ℂ}
    (hu : ∀ y, inner ℂ u (G y) = z * inner ℂ u y) (y : E') :
    inner ℂ (jmp V u) (gam V G y) = z * inner ℂ (jmp V u) y := by
  rw [inner_jmp, inner_jmp, inner_jc, gam, cj_apply, iadj_apply, inner_jc, xop_apply, xop_apply, hu, hu]
  ring

end Maps

/-- A sequence of levels with links between them. -/
structure Tower (I : Type) [Fintype I] [DecidableEq I] (Sig : Set ℂ) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] (T' : A) where
  /-- The levels. -/
  L : ℕ → Lv I
  /-- The numbers `λ_n`. -/
  lam : ℕ → ℝ
  /-- The links. -/
  K : ∀ n, NLink (L n) (L (n + 1))
  /-- The relation that is treated in the step `n`, if `n` is odd. -/
  rel : ℕ → I × I × I
  /-- The point of `Σ` that is treated in the step `n`, if `n` is odd. -/
  ζ : ℕ → ℂ
  good : ∀ n, Good' Sig T' n (rel n) (ζ n) (L n) (lam n) (L (n + 1)) (lam (n + 1)) (K n)
  lam_zero_pos : 0 < lam 0
  lam_zero_le : lam 0 ≤ 1
  disc : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8

/-- The isometry `J_n : E_n → E_{n+1}`. -/
noncomputable def Tower.J (𝒯 : Tower I Sig T') (n : ℕ) : (𝒯.L n).E →ₗᵢ[ℂ] (𝒯.L (n + 1)).E := jmp (𝒯.K n).V

theorem Tower.lam_pos (𝒯 : Tower I Sig T') (n : ℕ) : 0 < 𝒯.lam n := by
  rcases n with _ | n
  · exact 𝒯.lam_zero_pos
  · exact (𝒯.good n).pos

theorem Tower.lam_le_pow (𝒯 : Tower I Sig T') (n : ℕ) : 𝒯.lam n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simpa using 𝒯.lam_zero_le
  | succ n ih =>
    have := (𝒯.good n).half
    rw [pow_succ]
    linarith

theorem Tower.lt_dim (𝒯 : Tower I Sig T') (n : ℕ) : n < (𝒯.L n).d := by
  induction n with
  | zero => exact (𝒯.L 0).lev.pos
  | succ n ih =>
    have := (𝒯.good n).dim
    omega

/-- Compatible isometries into `H` with dense union of the ranges. -/
structure Emb (𝒯 : Tower I Sig T') (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The isometries. -/
  ι : ∀ n, (𝒯.L n).E →ₗᵢ[ℂ] H
  ι_J : ∀ n x, ι (n + 1) (𝒯.J n x) = ι n x
  dense : ∀ (x : H) (ε : ℝ), 0 < ε → ∃ n, ∀ m ≥ n, ∃ y, ‖ι m y - x‖ < ε

/-! ### The operators on the later levels -/

section Chain

variable (𝒯 : Tower I Sig T')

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

/-- The diagonal part of the link `n`. -/
noncomputable def Tower.Nd (n : ℕ) : (𝒯.L (n + 1)).E →L[ℂ] (𝒯.L (n + 1)).E := dgo (𝒯.K n).r (𝒯.K n).ν

/-- `Γ_n(G) + N_n`, applied repeatedly. -/
noncomputable def cht (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) : (𝒯.L m).E →L[ℂ] (𝒯.L m).E :=
  Nat.leRec (motive := fun m _ => (𝒯.L m).E →L[ℂ] (𝒯.L m).E) G (fun k _ g => gam (𝒯.K k).V g + 𝒯.Nd k) h

theorem cht_self (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : cht 𝒯 n G n le_rfl = G := Nat.leRec_self _ _

theorem cht_succ (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) :
    cht 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) = gam (𝒯.K m).V (cht 𝒯 n G m h) + 𝒯.Nd m := Nat.leRec_succ _ _ h

theorem Tower.dgo_J (n : ℕ) (μ : (𝒯.K n).κ → ℂ) (x : (𝒯.L n).E) : dgo (𝒯.K n).r μ (𝒯.J n x) = 0 :=
  dgo_eq_zero _ _ fun k => inner_V_r (𝒯.good n).range k _

theorem cht_J (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E) :
    cht 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) (𝒯.J m x) = 𝒯.J m (cht 𝒯 n G m h x) := by
  rw [cht_succ, add_apply, Tower.Nd, 𝒯.dgo_J, add_zero]
  exact gam_jmp _ _ _

/-- The norm of `Γ_n(G)` plus a diagonal operator is at most the maximum of the norms. -/
theorem Tower.norm_gam_add_le (n : ℕ) {G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E} {μ : (𝒯.K n).κ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hG : ‖G‖ ≤ c) (hμ : ∀ k, ‖μ k‖ ≤ c) : ‖gam (𝒯.K n).V G + dgo (𝒯.K n).r μ‖ ≤ c :=
  norm_cj_add_dgo_le (𝒯.good n).ortho (𝒯.good n).range hc ((norm_dg_le (norm_nonneg _) fun _ => le_rfl).trans hG) hμ

theorem norm_cht_le (n : ℕ) {G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E} (hG : ‖G‖ ≤ 1) (m : ℕ) (h : n ≤ m) :
    ‖cht 𝒯 n G m h‖ ≤ 1 := by
  induction m, h using Nat.le_induction with
  | base => rwa [cht_self]
  | succ m h ih =>
    rw [cht_succ (h := h)]
    exact 𝒯.norm_gam_add_le m zero_le_one ih fun k => (𝒯.disc _ ((𝒯.good m).mem k)).trans (by norm_num)

theorem cht_sub (n : ℕ) (G G' : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) :
    cht 𝒯 n G m h - cht 𝒯 n G' m h = ch 𝒯 n (G - G') m h := by
  induction m, h using Nat.le_induction with
  | base => rw [cht_self, cht_self, ch_self]
  | succ m h ih =>
    rw [cht_succ (h := h), cht_succ (h := h), ch_succ (h := h), ← ih, add_sub_add_right_eq_sub]
    exact (gam_sub _ _ _).symm

theorem cht_left (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n + 1 ≤ m) :
    cht 𝒯 (n + 1) (gam (𝒯.K n).V G + 𝒯.Nd n) m h = cht 𝒯 n G m ((Nat.le_succ n).trans h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have h1 := cht_succ 𝒯 n G n le_rfl
    rw [cht_self] at h1
    rw [cht_self]
    exact h1.symm
  | succ m h ih =>
    have h1 := cht_succ 𝒯 n G m ((Nat.le_succ n).trans h)
    rw [cht_succ (h := h), ih]
    exact h1.symm

end Chain

/-! ### The operators on `H` -/

section Limit

variable {𝒯 : Tower I Sig T'} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯 H)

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

/-- A family of operators on the levels `m ≥ n` that is compatible with the isometries `J_m`. -/
def Compat (𝒯 : Tower I Sig T') (n : ℕ) (g : ∀ m, n ≤ m → (𝒯.L m).E →L[ℂ] (𝒯.L m).E) : Prop :=
  ∀ m (h : n ≤ m) x, g (m + 1) (h.trans (Nat.le_succ m)) (𝒯.J m x) = 𝒯.J m (g m h x)

theorem Emb.exists_up {n k m : ℕ} {g : ∀ m, n ≤ m → (𝒯.L m).E →L[ℂ] (𝒯.L m).E} (hg : Compat 𝒯 n g) (hk : n ≤ k)
    (h : k ≤ m) (x : (𝒯.L k).E) : ∃ x' : (𝒯.L m).E, e.ι m x' = e.ι k x ∧
      e.ι m (g m (hk.trans h) x') = e.ι k (g k hk x) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl, rfl⟩
  | succ m h ih =>
    obtain ⟨x', h1, h2⟩ := ih
    refine ⟨𝒯.J m x', (e.ι_J m x').trans h1, ?_⟩
    have h3 := hg m (hk.trans h) x'
    rw [h3, e.ι_J]
    exact h2

/-- A bounded compatible family of operators defines an operator on `H`. -/
theorem Emb.exists_lim {n : ℕ} {g : ∀ m, n ≤ m → (𝒯.L m).E →L[ℂ] (𝒯.L m).E} (hg : Compat 𝒯 n g) {b : ℝ} (hb : 0 ≤ b)
    (hgb : ∀ m h, ‖g m h‖ ≤ b) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ b ∧
      ∀ (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E), A (e.ι m x) = e.ι m (g m h x) := by
  let f : ℕ → H →L[ℂ] H := fun k =>
    (e.ι (n + k)).toContinuousLinearMap ∘L g (n + k) (Nat.le_add_right n k) ∘L e.P (n + k)
  have hfa : ∀ k x, f k x = e.ι (n + k) (g (n + k) (Nat.le_add_right n k) (e.P (n + k) x)) := fun _ _ => rfl
  have hfn : ∀ k x, ‖f k x‖ ≤ b * ‖x‖ := fun k x => by
    rw [hfa, (e.ι _).norm_map]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (hgb _ _) (e.norm_P_le _ x) (norm_nonneg _) hb
  have hfe : ∀ (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E) (k : ℕ), m ≤ n + k → f k (e.ι m x) = e.ι m (g m h x) := by
    intro m h x k hk
    obtain ⟨x', h1, h2⟩ := e.exists_up hg h hk x
    rw [hfa, ← h1, e.P_ι]
    exact h2
  have hfc : ∀ x, CauchySeq fun k => f k x := fun x => by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hc : (0 : ℝ) < 2 * (b + 1) := by positivity
    obtain ⟨m₀, hm₀⟩ := e.dense x (ε / (2 * (b + 1))) (div_pos hε hc)
    obtain ⟨y, hy⟩ := hm₀ (max n m₀) (le_max_right _ _)
    refine ⟨max n m₀, fun k hk => ?_⟩
    have h1 := hfe _ (le_max_left n m₀) y k (hk.le.trans (Nat.le_add_left _ _))
    have h2 := hfe _ (le_max_left n m₀) y (max n m₀) (Nat.le_add_left _ _)
    have h3 : f k x - f (max n m₀) x = f k (x - e.ι _ y) - f (max n m₀) (x - e.ι _ y) := by
      rw [map_sub, map_sub, h1, h2]
      abel
    rw [dist_eq_norm, h3]
    have h4 : ‖x - e.ι _ y‖ < ε / (2 * (b + 1)) := by rwa [norm_sub_rev]
    rw [lt_div_iff₀ hc] at h4
    calc ‖f k (x - e.ι _ y) - f (max n m₀) (x - e.ι _ y)‖ ≤ b * ‖x - e.ι _ y‖ + b * ‖x - e.ι _ y‖ :=
          (norm_sub_le _ _).trans (add_le_add (hfn _ _) (hfn _ _))
      _ < ε := by nlinarith [norm_nonneg (x - e.ι _ y)]
  choose a ha using fun x => cauchySeq_tendsto_of_complete (hfc x)
  let A₀ : H →ₗ[ℂ] H :=
    { toFun := a
      map_add' := fun x y => tendsto_nhds_unique (ha (x + y)) (by simpa only [map_add] using (ha x).add (ha y))
      map_smul' := fun s x => tendsto_nhds_unique (ha (s • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (ha x).const_smul s) }
  have hA : ∀ x, ‖A₀ x‖ ≤ b * ‖x‖ := fun x =>
    le_of_tendsto (ha x).norm (Eventually.of_forall fun k => hfn k x)
  refine ⟨A₀.mkContinuous b hA, LinearMap.mkContinuous_norm_le _ hb _, fun m h x => ?_⟩
  refine tendsto_nhds_unique (ha (e.ι m x)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (hfe m h x k (hk.trans (Nat.le_add_left _ _))).symm

theorem Emb.exists_hat (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ ‖G‖ ∧
    ∀ (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E), A (e.ι m x) = e.ι m (ch 𝒯 n G m h x) :=
  e.exists_lim (g := ch 𝒯 n G) (fun m h x => ch_J 𝒯 n G m h x) (norm_nonneg _) fun m h => norm_ch_le 𝒯 n G m h

/-- The operator on `H` defined by an operator `G` on `E_n`. -/
noncomputable def Emb.hat (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : H →L[ℂ] H := Classical.choose (e.exists_hat n G)

theorem Emb.norm_hat_le (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) : ‖e.hat n G‖ ≤ ‖G‖ :=
  (Classical.choose_spec (e.exists_hat n G)).1

theorem Emb.hat_ι (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E) :
    e.hat n G (e.ι m x) = e.ι m (ch 𝒯 n G m h x) := (Classical.choose_spec (e.exists_hat n G)).2 m h x

theorem Emb.hat_self (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (x : (𝒯.L n).E) :
    e.hat n G (e.ι n x) = e.ι n (G x) := by
  rw [e.hat_ι n G n le_rfl, ch_self]

/-! ### The approximating operators and their limit -/

theorem Emb.exists_st (n : ℕ) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧
    ∀ (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E), A (e.ι m x) = e.ι m (cht 𝒯 n (𝒯.L n).S m h x) :=
  e.exists_lim (g := cht 𝒯 n (𝒯.L n).S) (fun m h x => cht_J 𝒯 n _ m h x) zero_le_one fun m h =>
    norm_cht_le 𝒯 n (𝒯.L n).lev.norm.le m h

/-- The operator on `H` that extends `S_n` with the diagonal parts of the later links. -/
noncomputable def Emb.st (n : ℕ) : H →L[ℂ] H := Classical.choose (e.exists_st n)

theorem Emb.norm_st_le (n : ℕ) : ‖e.st n‖ ≤ 1 := (Classical.choose_spec (e.exists_st n)).1

theorem Emb.st_ι (n : ℕ) (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E) :
    e.st n (e.ι m x) = e.ι m (cht 𝒯 n (𝒯.L n).S m h x) := (Classical.choose_spec (e.exists_st n)).2 m h x

theorem Emb.st_self (n : ℕ) (x : (𝒯.L n).E) : e.st n (e.ι n x) = e.ι n ((𝒯.L n).S x) := by
  rw [e.st_ι n n le_rfl, cht_self]

theorem Emb.st_succ_sub (n : ℕ) : e.st (n + 1) - e.st n =
    e.hat (n + 1) ((𝒯.L (n + 1)).S - (gam (𝒯.K n).V (𝒯.L n).S + 𝒯.Nd n)) :=
  e.ext (n + 1) fun m hm y => by
    rw [sub_apply, e.st_ι (n + 1) m hm, e.st_ι n m ((Nat.le_succ n).trans hm), e.hat_ι (n + 1) _ m hm, ← cht_sub,
      cht_left, sub_apply, map_sub]

theorem Emb.norm_st_succ_sub_le (n : ℕ) : ‖e.st (n + 1) - e.st n‖ ≤ 𝒯.lam n - 𝒯.lam (n + 1) := by
  rw [e.st_succ_sub]
  refine ((e.norm_hat_le _ _).trans (𝒯.good n).near).trans ?_
  have := (𝒯.good n).half
  linarith

theorem Emb.norm_st_sub_le {n m : ℕ} (h : n ≤ m) : ‖e.st m - e.st n‖ ≤ 𝒯.lam n - 𝒯.lam m := by
  induction m, h using Nat.le_induction with
  | base => rw [sub_self, norm_zero, sub_self]
  | succ m h ih =>
    have h1 := e.norm_st_succ_sub_le m
    have h2 := norm_add_le (e.st (m + 1) - e.st m) (e.st m - e.st n)
    rw [sub_add_sub_cancel] at h2
    linarith

theorem Emb.exists_T : ∃ T : H →L[ℂ] H, Tendsto e.st atTop (𝓝 T) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_)
  rw [dist_comm, dist_eq_norm, one_mul]
  have h1 := e.norm_st_succ_sub_le n
  have h2 := 𝒯.lam_pos (n + 1)
  have h3 := 𝒯.lam_le_pow n
  linarith

/-- The limit operator. -/
noncomputable def Emb.T : H →L[ℂ] H := Classical.choose e.exists_T

theorem Emb.tendsto_T : Tendsto e.st atTop (𝓝 e.T) := Classical.choose_spec e.exists_T

theorem Emb.norm_T_sub_le (n : ℕ) : ‖e.T - e.st n‖ ≤ 𝒯.lam n := by
  refine le_of_tendsto (e.tendsto_T.sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have h1 := e.norm_st_sub_le hm
  have h2 := 𝒯.lam_pos m
  linarith

theorem Emb.norm_T_le : ‖e.T‖ ≤ 1 := le_of_tendsto e.tendsto_T.norm (Eventually.of_forall fun n => e.norm_st_le n)

/-! ### Polynomials in the limit operator -/

theorem aeval_xop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (G : E →L[ℂ] E) (m : ℕ) (q : ℂ[X]) :
    aeval (xop G m) q = xop (aeval G q) m := by
  refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
  rw [xop_apply, aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, sum_apply, Cop.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  change q.coeff k • (xop G m ^ k) x j = q.coeff k • (G ^ k) (x j)
  rw [xop_pow_apply]

/-- A polynomial without constant term acts on `Γ_n(G) + N_n` part by part. -/
theorem Tower.aeval_gam (𝒯 : Tower I Sig T') (n : ℕ) (G : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) {q : ℂ[X]} (hq : q.coeff 0 = 0) :
    aeval (gam (𝒯.K n).V G + 𝒯.Nd n) q =
      gam (𝒯.K n).V (aeval G q) + dgo (𝒯.K n).r fun k => q.eval ((𝒯.K n).ν k) := by
  rw [Tower.Nd, aeval_add_dgo (𝒯.good n).ortho
    (fun k => by rw [gam, cj_apply, (𝒯.good n).range k, map_zero, map_zero])
    (fun k x => by rw [gam, cj_apply]; exact inner_V_r (𝒯.good n).range k _) _ hq, gam, aeval_cj _ _ hq, aeval_xop]
  rfl

theorem Emb.aeval_st_ι (n m : ℕ) (h : n ≤ m) (q : ℂ[X]) (x : (𝒯.L m).E) :
    aeval (e.st n) q (e.ι m x) = e.ι m (aeval (cht 𝒯 n (𝒯.L n).S m h) q x) := by
  have hpow : ∀ k : ℕ, (e.st n ^ k) (e.ι m x) = e.ι m ((cht 𝒯 n (𝒯.L n).S m h ^ k) x) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ_apply, ih, e.st_ι n m h, pow_succ_apply]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, smul_apply, map_smul, hpow]

theorem Emb.norm_aeval_st_sub_le (n : ℕ) {q : ℂ[X]} (hq : q.coeff 0 = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) : ‖aeval (e.st n) q - e.hat n (aeval (𝒯.L n).S q)‖ ≤ ε := by
  have key : ∀ m (h : n ≤ m), ‖aeval (cht 𝒯 n (𝒯.L n).S m h) q - ch 𝒯 n (aeval (𝒯.L n).S q) m h‖ ≤ ε := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => rwa [cht_self, ch_self, sub_self, norm_zero]
    | succ m h ih =>
      have e1 : aeval (cht 𝒯 n (𝒯.L n).S (m + 1) (h.trans (Nat.le_succ m))) q -
          ch 𝒯 n (aeval (𝒯.L n).S q) (m + 1) (h.trans (Nat.le_succ m)) =
          gam (𝒯.K m).V (aeval (cht 𝒯 n (𝒯.L n).S m h) q - ch 𝒯 n (aeval (𝒯.L n).S q) m h) +
            dgo (𝒯.K m).r fun k => q.eval ((𝒯.K m).ν k) := by
        rw [cht_succ (h := h), ch_succ (h := h), 𝒯.aeval_gam m _ hq, gam_sub]
        abel
      have h2 := 𝒯.norm_gam_add_le m hε ih fun k => hS _ ((𝒯.good m).mem k)
      rw [← e1] at h2
      exact h2
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  refine e.closed_induction (p := fun x => ‖(aeval (e.st n) q - e.hat n (aeval (𝒯.L n).S q)) x‖ ≤ ε * ‖x‖)
    (isClosed_le (ContinuousLinearMap.continuous _).norm (continuous_const.mul continuous_norm)) n
    (fun m hm y => ?_) x
  rw [sub_apply, e.aeval_st_ι n m hm, e.hat_ι n _ m hm, ← map_sub, (e.ι m).norm_map, (e.ι m).norm_map, ← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (key m hm) (norm_nonneg _))

theorem Emb.cert (n : ℕ) {q : ℂ[X]} (hq : q.coeff 0 = 0) {C : ℝ} (hC : wt q ≤ C) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) : ‖e.hat n (aeval (𝒯.L n).S q) - aeval e.T q‖ ≤ C * 𝒯.lam n + ε := by
  have h0 : ‖e.st n - e.T‖ ≤ 𝒯.lam n := by
    rw [norm_sub_rev]
    exact e.norm_T_sub_le n
  have h1 := (price (e.norm_st_le n) e.norm_T_le q).trans
    (mul_le_mul hC h0 (norm_nonneg _) ((wt_nonneg q).trans hC))
  have h2 := e.norm_aeval_st_sub_le n hq hε hS
  have h3 : e.hat n (aeval (𝒯.L n).S q) - aeval e.T q =
      (aeval (e.st n) q - aeval e.T q) - (aeval (e.st n) q - e.hat n (aeval (𝒯.L n).S q)) := by abel
  rw [h3]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-! ### Vectors orthogonal to the range of `G - z` -/

/-- If `⟨u, (S_{n+1})₀ y⟩ = z ⟨u, y⟩` for the operator `(S_{n+1})₀ = Γ_n(S_n) + N_n`, the same holds for `st n`. -/
theorem Emb.inner_st (n : ℕ) {z : ℂ} {u : (𝒯.L (n + 1)).E}
    (hu : ∀ y, inner ℂ u ((gam (𝒯.K n).V (𝒯.L n).S + 𝒯.Nd n) y) = z * inner ℂ u y) (x : H) :
    inner ℂ (e.ι (n + 1) u) (e.st n x) = z * inner ℂ (e.ι (n + 1) u) x := by
  set G := gam (𝒯.K n).V (𝒯.L n).S + 𝒯.Nd n with hG
  have key : ∀ m (h : n + 1 ≤ m), ∃ u' : (𝒯.L m).E, e.ι m u' = e.ι (n + 1) u ∧
      ∀ y, inner ℂ u' (cht 𝒯 (n + 1) G m h y) = z * inner ℂ u' y := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => exact ⟨u, rfl, fun y => by rw [cht_self]; exact hu y⟩
    | succ m h ih =>
      obtain ⟨u', h1, h2⟩ := ih
      refine ⟨𝒯.J m u', (e.ι_J m u').trans h1, fun y => ?_⟩
      have h3 : inner ℂ (𝒯.J m u') (𝒯.Nd m y) = 0 := by
        rw [Tower.Nd, dgo_apply, inner_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h4 : inner ℂ (𝒯.J m u') ((𝒯.K m).r k) = 0 := by
          rw [← inner_conj_symm]
          have h5 : inner ℂ ((𝒯.K m).r k) (𝒯.J m u') = 0 := inner_V_r (𝒯.good m).range k _
          rw [h5, map_zero]
        rw [inner_smul_right, h4, mul_zero]
      rw [cht_succ (h := h), add_apply, inner_add_right, h3, add_zero]
      exact inner_jmp_gam_eq _ h2 y
  refine e.closed_induction (p := fun x => inner ℂ (e.ι (n + 1) u) (e.st n x) = z * inner ℂ (e.ι (n + 1) u) x)
    (isClosed_eq (continuous_const.inner (e.st n).continuous)
      (continuous_const.mul (continuous_const.inner continuous_id))) (n + 1) (fun m hm y => ?_) x
  obtain ⟨u', h1, h2⟩ := key m hm
  rw [e.st_ι n m ((Nat.le_succ n).trans hm), ← cht_left, ← h1, (e.ι m).inner_map_map, (e.ι m).inner_map_map]
  exact h2 y

/-! ### The spectrum -/

/-- The product of two operators that are sums of an operator on the copies and a diagonal operator. -/
theorem Tower.gam_add_mul (𝒯 : Tower I Sig T') (n : ℕ) (A B : (𝒯.L n).E →L[ℂ] (𝒯.L n).E) (μ ν : (𝒯.K n).κ → ℂ) :
    (gam (𝒯.K n).V A + dgo (𝒯.K n).r μ) * (gam (𝒯.K n).V B + dgo (𝒯.K n).r ν) =
      gam (𝒯.K n).V (A * B) + dgo (𝒯.K n).r fun k => μ k * ν k := by
  have hr := (𝒯.good n).range
  have e1 : gam (𝒯.K n).V A * dgo (𝒯.K n).r ν = 0 := ContinuousLinearMap.ext fun x => by
    change gam (𝒯.K n).V A (dgo (𝒯.K n).r ν x) = 0
    rw [dgo_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, gam, cj_apply, hr k, map_zero, map_zero, smul_zero]
  have e2 : dgo (𝒯.K n).r μ * gam (𝒯.K n).V B = 0 := ContinuousLinearMap.ext fun x =>
    dgo_eq_zero _ _ fun k => inner_V_r hr k _
  rw [add_mul, mul_add, mul_add, e1, e2, add_zero, zero_add, dgo_mul (𝒯.good n).ortho, gam_mul]

/-- `Γ_n(1)` plus the diagonal operator with entries `1` is the identity. -/
theorem Tower.gam_one (𝒯 : Tower I Sig T') (n : ℕ) : gam (𝒯.K n).V 1 + dgo (𝒯.K n).r (fun _ => 1) = 1 :=
  ContinuousLinearMap.ext fun x => by
    have h1 := (𝒯.good n).full x
    have h2 : gam (𝒯.K n).V 1 x = (𝒯.K n).V (iadj (𝒯.K n).V x) := by
      rw [gam, cj_apply]
      rfl
    rw [add_apply, h2, dgo_apply]
    simp only [one_mul]
    exact h1.symm

/-- The inverse of `S - z` for a nilpotent contraction `S`, as a finite geometric sum. -/
theorem exists_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : E →L[ℂ] E} {d : ℕ} (hS : S ^ d = 0)
    (hS1 : ‖S‖ ≤ 1) {z : ℂ} {t : ℝ} (ht : 1 ≤ t) (hz : 1 / t ≤ ‖z‖) : ∃ R : E →L[ℂ] E, (S - z • 1) * R = 1 ∧
      R * (S - z • 1) = 1 ∧ ‖R‖ ≤ d * t ^ d := by
  have ht0 : 0 < t := by linarith
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hinv : ‖z⁻¹‖ ≤ t := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ ht0 (by rwa [one_div] at hz)
  set y := z⁻¹ • S with hy
  have hyd : y ^ d = 0 := by rw [hy, _root_.smul_pow, hS, smul_zero]
  have hSy : S - z • 1 = z • (y - 1) := by
    rw [hy, smul_sub, smul_smul, mul_inv_cancel₀ hzne, one_smul]
  refine ⟨-(z⁻¹ • ∑ k ∈ Finset.range d, y ^ k), ?_, ?_, ?_⟩
  · rw [hSy, mul_neg, smul_mul_smul_comm, mul_inv_cancel₀ hzne, one_smul, mul_geom_sum, hyd]
    simp
  · rw [hSy, neg_mul, smul_mul_smul_comm, inv_mul_cancel₀ hzne, one_smul, geom_sum_mul, hyd]
    simp
  · rw [norm_neg, Finset.smul_sum]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ k ∈ Finset.range d, ‖z⁻¹ • y ^ k‖ ≤ t ^ d := fun k hk => by
      have hk' := Finset.mem_range.1 hk
      have h2 : ‖S ^ k‖ ≤ 1 := by
        have h3 := norm_pow_mul_le hS1 k (1 : E →L[ℂ] E)
        rw [mul_one] at h3
        exact h3.trans ContinuousLinearMap.norm_id_le
      rw [hy, _root_.smul_pow, smul_smul, ← pow_succ', norm_smul, norm_pow]
      calc ‖z⁻¹‖ ^ (k + 1) * ‖S ^ k‖ ≤ t ^ (k + 1) * 1 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv _) h2 (norm_nonneg _) (by positivity)
        _ ≤ t ^ d := by
            rw [mul_one]
            exact pow_le_pow_right₀ ht hk'
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]

theorem Emb.spectrum_subset (hSc : IsClosed Sig) (hS0 : (0 : ℂ) ∈ Sig) : spectrum ℂ e.T ⊆ Sig := by
  intro z hz
  by_contra hzS
  -- a large `n`
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl z hzS
  have hdist : ∀ w ∈ Sig, ρ ≤ ‖w - z‖ := fun w hw => by
    by_contra hcon
    refine hρS ?_ hw
    rw [Metric.mem_ball, dist_eq_norm]
    exact not_le.1 hcon
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ρ⁻¹
  set n := n₀ + 1 with hn
  set t : ℝ := (n₀ : ℝ) + 2 with ht
  have ht1 : 1 ≤ t := by
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    linarith
  have ht0 : 0 < t := by linarith
  have htρ : 1 / t ≤ ρ := by
    rw [one_div]
    exact inv_le_of_inv_le₀ hρ (by linarith)
  have hz0 : 1 / t ≤ ‖z‖ := by
    have h1 := hdist 0 hS0
    rw [zero_sub, norm_neg] at h1
    exact htρ.trans h1
  obtain ⟨R₀, hR1, hR2, hR3⟩ := exists_resolvent (𝒯.L n).lev.pow (𝒯.L n).lev.norm.le ht1 hz0
  set b : ℝ := (𝒯.L n).d * t ^ (𝒯.L n).d with hb
  have hd := (𝒯.L n).lev.pos
  have hd1 : (1 : ℝ) ≤ (𝒯.L n).d := by exact_mod_cast hd
  have htd : t ≤ t ^ (𝒯.L n).d := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ _ := pow_le_pow_right₀ ht1 hd
  have hbt : t ≤ b := by
    rw [hb]
    nlinarith [pow_pos ht0 (𝒯.L n).d]
  have hb0 : 0 < b := by linarith
  have hent : ∀ m k, ‖((𝒯.K m).ν k - z)⁻¹‖ ≤ b := fun m k => by
    rw [norm_inv]
    refine (inv_le_of_inv_le₀ ht0 ?_).trans hbt
    rw [← one_div]
    exact htρ.trans (hdist _ ((𝒯.good m).mem k))
  -- the inverses on the later levels
  let g : ∀ m, n ≤ m → (𝒯.L m).E →L[ℂ] (𝒯.L m).E := fun m h =>
    Nat.leRec (motive := fun m _ => (𝒯.L m).E →L[ℂ] (𝒯.L m).E) R₀
      (fun k _ R => gam (𝒯.K k).V R + dgo (𝒯.K k).r fun j => ((𝒯.K k).ν j - z)⁻¹) h
  have g0 : g n le_rfl = R₀ := Nat.leRec_self _ _
  have gs : ∀ m (h : n ≤ m), g (m + 1) (h.trans (Nat.le_succ m)) =
      gam (𝒯.K m).V (g m h) + dgo (𝒯.K m).r fun j => ((𝒯.K m).ν j - z)⁻¹ := fun m h => Nat.leRec_succ _ _ h
  have hgc : Compat 𝒯 n g := fun m h x => by
    rw [gs m h, add_apply, 𝒯.dgo_J, add_zero]
    exact gam_jmp _ _ _
  have hgb : ∀ m h, ‖g m h‖ ≤ b := fun m h => by
    induction m, h using Nat.le_induction with
    | base => rw [g0]; exact hR3
    | succ m h ih =>
      rw [gs m h]
      exact 𝒯.norm_gam_add_le m hb0.le ih fun k => hent m k
  have hginv : ∀ m h, (cht 𝒯 n (𝒯.L n).S m h - z • 1) * g m h = 1 ∧ g m h * (cht 𝒯 n (𝒯.L n).S m h - z • 1) = 1 := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => rw [g0, cht_self]; exact ⟨hR1, hR2⟩
    | succ m h ih =>
      have e1 : cht 𝒯 n (𝒯.L n).S (m + 1) (h.trans (Nat.le_succ m)) - z • 1 =
          gam (𝒯.K m).V (cht 𝒯 n (𝒯.L n).S m h - z • 1) + dgo (𝒯.K m).r fun k => (𝒯.K m).ν k - z := by
        have e2 : gam (𝒯.K m).V (cht 𝒯 n (𝒯.L n).S m h - z • 1) =
            gam (𝒯.K m).V (cht 𝒯 n (𝒯.L n).S m h) - z • gam (𝒯.K m).V 1 := by
          rw [← gam_smul, gam_sub]
        have e3 : (dgo (𝒯.K m).r fun k => (𝒯.K m).ν k - z) = 𝒯.Nd m - z • dgo (𝒯.K m).r fun _ => 1 := by
          rw [Tower.Nd, dgo_smul, dgo_sub]
          simp only [mul_one]
        rw [cht_succ (h := h), e2, e3]
        conv_lhs => rw [← 𝒯.gam_one m]
        rw [smul_add]
        abel
      have hne : ∀ k, (𝒯.K m).ν k - z ≠ 0 := fun k h0 => by
        have h1 := hdist _ ((𝒯.good m).mem k)
        rw [h0, norm_zero] at h1
        linarith
      rw [e1, gs m h, 𝒯.gam_add_mul, 𝒯.gam_add_mul, ih.1, ih.2]
      simp only [mul_inv_cancel₀ (hne _), inv_mul_cancel₀ (hne _)]
      exact ⟨𝒯.gam_one m, 𝒯.gam_one m⟩
  obtain ⟨A, hA, hAι⟩ := e.exists_lim hgc hb0.le hgb
  have hAr : (e.st n - z • 1) * A = 1 := e.ext n fun m hm y => by
    have h1 := DFunLike.congr_fun (hginv m hm).1 y
    change e.st n (A (e.ι m y)) - z • A (e.ι m y) = e.ι m y
    rw [hAι m hm, e.st_ι n m hm, ← map_smul, ← map_sub]
    exact congrArg (e.ι m) h1
  have hAl : A * (e.st n - z • 1) = 1 := e.ext n fun m hm y => by
    have h1 := DFunLike.congr_fun (hginv m hm).2 y
    change A (e.st n (e.ι m y) - z • e.ι m y) = e.ι m y
    rw [e.st_ι n m hm, ← map_smul, ← map_sub, hAι m hm]
    exact congrArg (e.ι m) h1
  -- a small perturbation
  have hsmall : ‖A * (e.T - e.st n)‖ < 1 := by
    have h1 := (𝒯.good n₀).small
    have h2 := e.norm_T_sub_le n
    have h3 : 2 * b * 𝒯.lam n ≤ 1 := by
      have h4 : 0 < t ^ (𝒯.L n).d := by positivity
      have h5 : 2 * ((𝒯.L n).d : ℝ) * 𝒯.lam n ≤ (t ^ (𝒯.L n).d)⁻¹ := h1
      calc 2 * b * 𝒯.lam n = t ^ (𝒯.L n).d * (2 * ((𝒯.L n).d : ℝ) * 𝒯.lam n) := by rw [hb]; ring
        _ ≤ t ^ (𝒯.L n).d * (t ^ (𝒯.L n).d)⁻¹ := mul_le_mul_of_nonneg_left h5 h4.le
        _ = 1 := mul_inv_cancel₀ h4.ne'
    have h4 : ‖A * (e.T - e.st n)‖ ≤ b * 𝒯.lam n :=
      (norm_mul_le _ _).trans (mul_le_mul hA h2 (norm_nonneg _) hb0.le)
    linarith
  have hunit : IsUnit (1 + A * (e.T - e.st n)) := by
    have h1 : ‖-(A * (e.T - e.st n))‖ < 1 := by rwa [norm_neg]
    have h2 := isUnit_one_sub_of_norm_lt_one h1
    rwa [sub_neg_eq_add] at h2
  have hst : IsUnit (e.st n - z • 1) := ⟨⟨_, A, hAr, hAl⟩, rfl⟩
  have hprod : e.T - z • 1 = (e.st n - z • 1) * (1 + A * (e.T - e.st n)) := by
    rw [mul_add, mul_one, ← mul_assoc, hAr, one_mul]
    abel
  have h1 : IsUnit (e.T - z • 1) := by
    rw [hprod]
    exact hst.mul hunit
  refine hz ?_
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, ← neg_sub]
  exact h1.neg

end Limit

end FinInv.Base0
