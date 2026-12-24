import FinInv.Q81Graph
import FinInv.Q81Join
import FinInv.Q81Nil
import FinInv.Q81Append

/-!
# One step of the recursion with a set `K_j` for every block

`I` is finite, `K_j ⊂ {|z| ≤ 1/8}` is connected with `0 ∈ K_j` for `j ∈ I`, and `Σ` is the union of the `K_j`.

* `bl h P`: the sum of the blocks `j ∈ P` of a level.
* `Coloured`: additional properties of a step `Good'` (`FinInv/Base0E.lean`). The vectors `r_k` of the diagonal part
  have a colour in `I` or none (`col`). A vector `r_k` of colour `j` is in the block `j`, orthogonal to the other
  blocks, and its entry is in `K_j`. A vector without colour has the entry `0`. For a set `P` of indices that contains
  `i` if it contains `b`, where `i ≤ b` is the relation of the step, both the inclusion `V` and its adjoint respect the
  sums of the blocks `j ∈ P` (`up`, `down`). For odd `n` there is an entry `ζ_j` of every colour `j`.
* `exists_next_colour`: such a step exists. It is the step `Base0.exists_next'` with `graph_exact`, `exists_nil_family`,
  `append_colour` and `joining_small`. The common point of the property `free` is `0`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Q81

open Polynomial FinInv.Base0 ISP.Base41

variable {I : Type} [Fintype I] [DecidableEq I]

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E}
  {d : ℕ}

/-- The sum of the blocks `j ∈ P`. -/
def bl (h : IsLevel S v d) (P : I → Prop) : Submodule ℂ E where
  carrier := {x | ∀ i, ¬ P i → h.pr i x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' := fun a x hx i hi => by rw [map_smul, hx i hi, smul_zero]

variable {h : IsLevel S v d} {P : I → Prop}

theorem bl_block {i : I} (hi : P i) {x : E} (hx : h.pr i x = x) : x ∈ bl h P := fun k hk => by
  have hne : k ≠ i := fun h => hk (by rw [h]; exact hi)
  rw [← hx]
  exact h.pr_ne hne x

theorem bl_induction {M : Submodule ℂ E} (hM : ∀ j, P j → ∀ g, h.pr j g = g → g ∈ M) {x : E} (hx : x ∈ bl h P) :
    x ∈ M := by
  rw [← h.sum_pr_apply x]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : P j
  · exact hM j hj _ (h.pr_idem j x)
  · rw [hx j hj]
    exact Submodule.zero_mem _

/-- `x` is in the sum of the blocks `j ∈ P` if it is orthogonal to all vectors orthogonal to these blocks. -/
theorem mem_bl_of_inner {x : E}
    (hx : ∀ u, (∀ j, P j → ∀ g, h.pr j g = g → inner ℂ g u = 0) → inner ℂ x u = 0) : x ∈ bl h P := by
  rw [← (bl h P).orthogonal_orthogonal]
  refine (Submodule.mem_orthogonal' _ _).2 fun u hu => hx u fun j hj g hg => ?_
  exact Submodule.inner_right_of_mem_orthogonal (bl_block hj hg) hu

theorem mem_bl_copies {N d' : ℕ} (h : IsLevel S v d) {W : Cop E (N + 1) →L[ℂ] Cop E (N + 1)}
    {w : I → Cop E (N + 1)} (hW : IsLevel W w d') (hpr : ∀ i, hW.pr i = pg h (N + 1) i) {x : Cop E (N + 1)} :
    x ∈ bl hW P ↔ ∀ t, x t ∈ bl h P := by
  refine ⟨fun hx t i hi => ?_, fun hx i hi => ?_⟩
  · have h1 := hx i hi
    rw [hpr] at h1
    exact congrArg (fun x : Cop E (N + 1) => x t) h1
  · rw [hpr]
    exact Cop.ext fun t => hx t i hi

/-- An inclusion that maps blocks into blocks maps the sum of the blocks `j ∈ P` into the sum of the blocks `j ∈ P`. -/
theorem map_mem_bl {F E₁ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] {W : F →L[ℂ] F} {w : I → F} {d₀ : ℕ}
    {hW : IsLevel W w d₀} {S₁ : E₁ →L[ℂ] E₁} {w₁ : I → E₁} {d₁ : ℕ} {hS : IsLevel S₁ w₁ d₁} {V₁ : F →ₗᵢ[ℂ] E₁}
    (g1 : ∀ j x, hW.pr j x = x → hS.pr j (V₁ x) = V₁ x) {P : I → Prop} {x : F} (hx : x ∈ bl hW P) :
    V₁ x ∈ bl hS P := by
  rw [← hW.sum_pr_apply x, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : P j
  · exact bl_block hj (g1 j _ (hW.pr_idem j x))
  · rw [hx j hj, map_zero]
    exact Submodule.zero_mem _

/-- The adjoint of the inclusion maps the sum of the blocks `j ∈ P` into the sum of the blocks `j ∈ P`. -/
theorem iadj_mem_bl {F E₁ E₂ κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] [Fintype κ] {W : F →L[ℂ] F} {w : I → F} {d₀ : ℕ}
    {hW : IsLevel W w d₀} {S₁ : E₁ →L[ℂ] E₁} {w₁ : I → E₁} {d₁ : ℕ} {hS : IsLevel S₁ w₁ d₁} {S₂ : E₂ →L[ℂ] E₂}
    {w₂ : I → E₂} {d₂ : ℕ} {hL : IsLevel S₂ w₂ d₂} {V₁ : F →ₗᵢ[ℂ] E₁} {V₂ : E₁ →ₗᵢ[ℂ] E₂} {r : I × κ → E₂}
    (hr : ∀ q, iadj V₂ (r q) = 0) {P : I → Prop}
    (g3 : ∀ u : F, (∀ j, P j → ∀ g, hW.pr j g = g → inner ℂ g u = 0) →
      ∀ j, P j → ∀ g, hS.pr j g = g → inner ℂ g (V₁ u) = 0)
    (k4 : ∀ j x, hL.pr j x = x → ∃ x₁, hS.pr j x₁ = x₁ ∧ ∃ b : κ → ℂ, x = V₂ x₁ + ∑ k, b k • r (j, k)) {x : E₂}
    (hx : x ∈ bl hL P) : iadj (V₂.comp V₁) x ∈ bl hW P := by
  refine bl_induction (h := hL) (M := (bl hW P).comap (iadj (V₂.comp V₁) : E₂ →ₗ[ℂ] F)) (fun j hj g hg => ?_) hx
  obtain ⟨x₁, hx₁, c, rfl⟩ := k4 j g hg
  have e1 : iadj (V₂.comp V₁) (V₂ x₁ + ∑ k, c k • r (j, k)) = iadj V₁ x₁ := by
    rw [iadj_comp, map_add, map_sum, iadj_apply]
    rw [Finset.sum_eq_zero fun k _ => by rw [map_smul, hr, smul_zero], add_zero]
  change iadj (V₂.comp V₁) (V₂ x₁ + ∑ k, c k • r (j, k)) ∈ bl hW P
  rw [e1]
  refine mem_bl_of_inner fun u hu => ?_
  rw [← inner_conj_symm, inner_iadj, ← inner_conj_symm (V₁ u), g3 u hu j hj x₁ hx₁, map_zero, map_zero]

end Blocks

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Additional properties of a step: the vectors of the diagonal part have colours. -/
structure Coloured (Kf : I → Set ℂ) (n : ℕ) (rel : I × I × I) (ζ : I → ℂ) (L L' : Lv I) (K : NLink L L')
    (col : K.κ → Option I) : Prop where
  some : ∀ k j, col k = some j → K.ν k ∈ Kf j ∧ L'.lev.pr j (K.r k) = K.r k ∧
    ∀ i, i ≠ j → ∀ x, L'.lev.pr i x = x → inner ℂ x (K.r k) = 0
  none : ∀ k, col k = none → K.ν k = 0
  down : ∀ P : I → Prop, (P rel.2.1 → P rel.1) → ∀ x ∈ bl L'.lev P, ∀ t, iadj K.V x t ∈ bl L.lev P
  up : ∀ P : I → Prop, (P rel.2.1 → P rel.1) → ∀ x : Cop L.E (K.n + 1), (∀ t, x t ∈ bl L.lev P) → K.V x ∈ bl L'.lev P
  point : ¬ Even n → ∀ j, ∃ k, col k = Option.some j ∧ K.ν k = ζ j

/-- The step with colours exists. -/
theorem exists_next_colour [Nonempty I] {Kf : I → Set ℂ} (hK : ∀ j, IsConnected (Kf j)) (h0K : ∀ j, (0 : ℂ) ∈ Kf j)
    (hK8 : ∀ j, ∀ z ∈ Kf j, ‖z‖ ≤ 1 / 8) (hJ : SmallPoly (⋃ j, Kf j) 0) [Subsingleton A] (T' : A) (n : ℕ) (i b : I)
    {ζ : I → ℂ} (hζ : ∀ j, ζ j ∈ Kf j) (L : Lv I) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃ (L' : Lv I) (lam' : ℝ) (K : NLink L L'), Good' (⋃ j, Kf j) T' n (i, b, b) 0 L lam L' lam' K ∧
      ∃ col : K.κ → Option I, Coloured Kf n (i, b, b) ζ L L' K col := by
  set Sig : Set ℂ := ⋃ j, Kf j with hSig
  have hS0 : (0 : ℂ) ∈ Sig := Set.mem_iUnion.2 ⟨Classical.arbitrary I, h0K _⟩
  have hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8 := fun z hz => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz
    exact hK8 j z hj
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  obtain ⟨N, W, hW, hpr, htr, θ, hθ, C, hC0, hlift⟩ := joining_small L.lev hJ hS8 T' (δ := lam / 2)
    (ε := 1 / ((n : ℝ) + 2)) (by linarith) (by linarith) (by positivity)
  have hd := L.lev.pos
  -- a common choice of the next number
  have hnum : ∀ (d' : ℕ) (ϖ : ℝ), 0 < d' → 0 < ϖ → ∃ lam' : ℝ, 0 < lam' ∧ lam' ≤ lam / 2 ∧
      2 * (d' : ℝ) * lam' ≤ (((n : ℝ) + 2) ^ d')⁻¹ ∧ C * lam' ≤ 1 / ((n : ℝ) + 2) ∧ lam' ≤ ϖ := by
    intro d' ϖ hd' hϖ
    have hd'' : (0 : ℝ) < 2 * d' := by
      have : (0 : ℝ) < d' := by exact_mod_cast hd'
      linarith
    refine ⟨min (min (lam / 2) ϖ) (min ((((n : ℝ) + 2) ^ d')⁻¹ / (2 * d')) (1 / ((n : ℝ) + 2) / C)), ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min (by linarith) hϖ) (lt_min (by positivity) (by positivity))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hd''.le).trans (le_of_eq ?_)
      exact mul_div_cancel₀ _ hd''.ne'
    · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC0.le).trans (le_of_eq ?_)
      exact mul_div_cancel₀ _ hC0.ne'
    · exact (min_le_left _ _).trans (min_le_right _ _)
  rcases Nat.even_or_odd n with hn | hn
  · -- only copies
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ϖ, hϖ, hdet⟩ := detect L.lev hW hpr htr hη
    obtain ⟨lam', a1, a2, a3, a4, a5⟩ := hnum ((N + 2) * L.d) (ϖ / (4 * ((n : ℝ) + 1))) hW.pos (by positivity)
    let L' : Lv I := { E := Cop L.E (N + 1), S := W, v := fun i => emb 0 (L.v i), d := (N + 2) * L.d, lev := hW }
    let V : Cop L.E (N + 1) →ₗᵢ[ℂ] L'.E := LinearIsometry.id
    let r : Fin 0 → L'.E := Fin.elim0
    let ν : Fin 0 → ℂ := Fin.elim0
    have hr : Orthonormal ℂ r := ⟨fun i => i.elim0, fun i => i.elim0⟩
    have hrV : ∀ k, iadj V (r k) = 0 := fun k => k.elim0
    have hν : ∀ k, ν k ∈ Sig := fun k => k.elim0
    have hdg : dgo r ν = 0 := by
      rw [dgo]
      exact Finset.sum_eq_zero fun k _ => k.elim0
    have hcj : cj V W = W := ContinuousLinearMap.ext fun x => cj_apply_map V W x
    obtain ⟨b1, b2⟩ := hlift V hr hrV hν hW (by rw [hcj, hdg, add_zero, sub_self, norm_zero]; exact hθ)
    have hV : ∀ x, iadj V x = x := fun x => iadj_apply V x
    refine ⟨L', lam', { n := N, V := V, κ := Fin 0, r := r, ν := ν }, ?_, fun k => k.elim0, ?_⟩
    swap
    · refine
        { some := fun k => k.elim0
          none := fun k => k.elim0
          down := fun P _ x hx t => ?_
          up := fun P _ x hx => ?_
          point := fun h => absurd hn h }
      · change iadj V x t ∈ bl L.lev P
        rw [hV]
        exact (mem_bl_copies L.lev hW hpr).1 hx t
      · exact (mem_bl_copies L.lev hW hpr).2 hx
    refine
      { ortho := hr
        range := hrV
        full := fun x => ?_
        mem := hν
        near := b1
        lift := ⟨C, hC0, a4, b2⟩
        pos := a1
        half := a2
        small := a3
        dim := ?_
        block := fun i x hx => ?_
        perp := fun P _ u hu => ⟨jmp V u, fun j hj g hg => ?_, by rw [sub_self, norm_zero]; positivity⟩
        test := fun _ => ⟨ϖ, hϖ, a5, fun x y hx hy hxy => ?_⟩
        join := fun h => absurd hn h
        free := fun h => absurd hn h }
    · change x = V (iadj V x) + ∑ k : Fin 0, inner ℂ (r k) x • r k
      rw [hV, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
    · change L.d < (N + 2) * L.d
      nlinarith
    · change hW.pr i (jc N x) = jc N x
      rw [hpr]
      exact pg_jc L.lev hx
    · have hg' : pg L.lev (N + 1) j g = g := by
        rw [← hpr]
        exact hg
      exact inner_pg_jc L.lev (hu j hj) hg'
    · refine hdet x y (by rwa [one_div_one_div]) (by rwa [one_div_one_div]) fun z z' hz hz' => hxy z z' ?_ ?_
      · rwa [lm_apply, hV]
      · rwa [lp'_apply, hV]
  · -- copies, one relation and one point of every `K_j`
    have hn' : ¬ Even n := Nat.not_even_iff_odd.2 hn
    have hβ : (0 : ℝ) < (1 / 2) ^ (n + 4) := by positivity
    obtain ⟨E₁, i1, i2, i3, V₁, S₁, w₁, hS₁, g0, g1, g2, g3, -⟩ := graph_exact hW i b (θ := θ / 2) (by linarith) hβ
    have hS₁n : max ‖S₁‖ (1 / 8) < 1 := max_lt hS₁.norm (by norm_num)
    set c₀ : ℝ := (Fintype.card I : ℝ) + 1 with hc₀
    have hc₀0 : 0 < c₀ := by positivity
    set ε₀ : ℝ := min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) / c₀ with hε₀
    have hmin : 0 < min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) := lt_min (by linarith) (by linarith)
    have hε₀0 : 0 < ε₀ := div_pos hmin hc₀0
    obtain ⟨m, hm, V₀, f, ν, i₀, i₁, hV₀, hv, hν, hνζ, hν0, hclose⟩ := exists_nil_family hK h0K hζ hε₀0
    have hsmall : ∑ j, ‖V₀ j - dgo f (ν j)‖ < min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) := by
      have h2 : ∑ j, ‖V₀ j - dgo f (ν j)‖ ≤ (Fintype.card I : ℝ) * ε₀ := by
        refine (Finset.sum_le_sum fun j _ => (hclose j).le).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 : c₀ * ε₀ = min (θ / 2) (1 - max ‖S₁‖ (1 / 8)) := mul_div_cancel₀ _ hc₀0.ne'
      rw [hc₀] at h3
      linarith
    obtain ⟨E₂, j1, j2, j3, V₂, r₀, S₂, w₂, hL, hr₀, hr₀V, k0, k1, k2, k3, k4⟩ :=
      append_colour hS₁ (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m)) hV₀ hv f (fun j k => hK8 j _ (hν j k))
        (θ := θ / 2) (lt_of_lt_of_le hsmall (min_le_left _ _)) (lt_of_lt_of_le hsmall (min_le_right _ _))
    let V := V₂.comp V₁
    have hr₀V' : ∀ q, iadj V (r₀ q) = 0 := fun q => by rw [iadj_comp, hr₀V, map_zero]
    obtain ⟨m', r, hr, hrV, hrl, hfull, hdg⟩ := exists_full hr₀ hr₀V' fun q => ν q.1 q.2
    set ν' : (I × Fin m) ⊕ Fin m' → ℂ := Sum.elim (fun q => ν q.1 q.2) fun _ => 0 with hν'
    have hν'S : ∀ k, ν' k ∈ Sig := by
      rintro (q | i)
      · exact Set.mem_iUnion.2 ⟨q.1, hν q.1 q.2⟩
      · exact hS0
    have hnear : ‖S₂ - (cj V W + dgo r ν')‖ < θ := by
      have e : S₂ - (cj V W + dgo r ν') = (S₂ - (cj V₂ S₁ + dgo r₀ fun q => ν q.1 q.2)) + cj V₂ (S₁ - cj V₁ W) := by
        rw [hdg, cj_comp, cj_sub]
        abel
      have h2 := norm_cj_le V₂ (S₁ - cj V₁ W)
      rw [e]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      linarith
    obtain ⟨b1, b2⟩ := hlift V hr hrV hν'S hL hnear
    obtain ⟨lam', a1, a2, a3, a4, -⟩ := hnum (3 * ((N + 2) * L.d) + 1 + m) 1 hL.pos one_pos
    let L' : Lv I := { E := E₂, S := S₂, v := w₂, d := 3 * ((N + 2) * L.d) + 1 + m, lev := hL }
    refine ⟨L', lam', { n := N, V := V, κ := (I × Fin m) ⊕ Fin m', r := r, ν := ν' }, ?_,
      Sum.elim (fun q => some q.1) fun _ => none, ?_⟩
    swap
    · refine
        { some := ?_
          none := ?_
          down := fun P hP x hx t => ?_
          up := fun P _ x hx => ?_
          point := fun _ j => ⟨Sum.inl (j, i₀), rfl, hνζ j⟩ }
      · rintro (q | q) j hj
        · obtain rfl : q.1 = j := Option.some_injective _ hj
          refine ⟨hν q.1 q.2, ?_, fun i hi x hx => ?_⟩
          · change hL.pr q.1 (r (Sum.inl q)) = r (Sum.inl q)
            rw [hrl]
            exact (k3 q.1 q.2).1
          · change inner ℂ x (r (Sum.inl q)) = 0
            rw [hrl]
            exact (k3 q.1 q.2).2 i hi x hx
        · exact absurd hj (by simp)
      · rintro (q | q) hq
        · exact absurd hq (by simp)
        · rfl
      · -- the adjoint of the inclusion
        exact (mem_bl_copies L.lev hW hpr).1 (iadj_mem_bl hr₀V (g3 P hP) k4 hx) t
      · -- the inclusion
        exact map_mem_bl k1 (map_mem_bl g1 ((mem_bl_copies L.lev hW hpr).2 hx))
    refine
      { ortho := hr
        range := hrV
        full := hfull
        mem := hν'S
        near := b1
        lift := ⟨C, hC0, a4, b2⟩
        pos := a1
        half := a2
        small := a3
        dim := ?_
        block := fun i x hx => ?_
        perp := fun P hP u hu => ?_
        test := fun h => absurd h hn'
        join := fun _ x hx => ?_
        free := fun _ j => ⟨Sum.inl (j, i₁), hν0 j, ?_, fun i hi x hx => ?_⟩ }
    · change L.d < 3 * ((N + 2) * L.d) + 1 + m
      nlinarith
    · exact k1 i _ (g1 i (jc N x) (by rw [hpr]; exact pg_jc L.lev hx))
    · refine ⟨V₂ (V₁ (jc N u)), fun j hj g hg => k2 j _ (fun g hg => ?_) g hg, ?_⟩
      · refine g3 P (fun h => hP h h) (jc N u) (fun j hj g hg => ?_) j hj g hg
        rw [hpr] at hg
        exact inner_pg_jc L.lev (hu j hj) hg
      · change ‖V₂ (V₁ (jc N u)) - V₂ (V₁ (jc N u))‖ ≤ _
        rw [sub_self, norm_zero]
        positivity
    · obtain ⟨y, c1, c3⟩ := g2 (jc N x) (by rw [hpr]; exact pg_jc L.lev hx)
      rw [norm_jc] at c3
      refine ⟨V₂ y, 0, k1 _ _ c1, map_zero _, ?_⟩
      change ‖V₂ (V₁ (jc N x)) - (V₂ y + 0)‖ ≤ _
      rw [add_zero, ← map_sub, V₂.norm_map]
      exact c3
    · change hL.pr j (r (Sum.inl (j, i₁))) = r (Sum.inl (j, i₁))
      rw [hrl]
      exact (k3 j i₁).1
    · change inner ℂ x (r (Sum.inl (j, i₁))) = 0
      rw [hrl]
      exact (k3 j i₁).2 i hi x hx

end FinInv.Q81
