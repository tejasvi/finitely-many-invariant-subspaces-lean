import FinInv.Q81Tower
import FinInv.GapSpec

/-!
# The spectra of the gaps of the limit operator

`P'` and `P` are sets of indices that are closed under the relations, and `P = P' ∪ {i}`. The spectrum of the
compression of the limit operator `T` to the gap `HH P ⊖ HH P'` is `K_i`.

* `notMem_gapSpec_of`: let `S`, `A` be operators that map `N` and `N'` into themselves, where `N ⊆ N'`, and suppose
  that `(S - z) A - 1` and `A (S - z) - 1` map `N'` into `N`. If `‖A‖ ‖T - S‖ < 1`, then `z` is not in the spectrum of
  the compression of `T` to `N' ⊖ N`.
* `gap_subset`: `σ ⊆ K_i`. For `z ∉ K_i` and large `n` this is applied to `S = st n`. The operator `A` is the limit of
  the operators `g_m` on `E_m`, where `g_n = (S_n - z)⁻¹`, and `g_{m+1}` is `Γ_m(g_m)` plus the diagonal operator with
  the entries `(ν_k - z)⁻¹` for the vectors `r_k` of colour `i`, `(-z)⁻¹` for the vectors without colour, and `0` for
  the other colours. On the vectors of the other colours `(S - z) A - 1` is `-1`; the colours `j ∈ P`, `j ≠ i`, are in
  `P'`.
* `subset_gap`: `K_i ⊆ σ`. The vectors `r_k` of colour `i` are in `HH P`, orthogonal to `HH P'`, and `(T - z)^* r_k → 0`
  along a sequence of steps for which the entries `ν_k` tend to `z`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Q81

open Polynomial Filter Topology FinInv.Base0 FinInv.GapSpec ISP ISP.Base41

/-! ### A criterion -/

section Criterion

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_compression_le (T : H →L[ℂ] H) (G : Submodule ℂ H) [G.HasOrthogonalProjection] :
    ‖compression T G‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖G.orthogonalProjectionOnto (T (x : H))‖ ≤ _
  exact (G.norm_orthogonalProjectionOnto_apply_le _).trans (T.le_opNorm (x : H))

/-- A small perturbation of an invertible operator is invertible. -/
theorem isUnit_add_of {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] {c B D : K →L[ℂ] K}
    (h1 : c * B = 1) (h2 : B * c = 1) (h3 : ‖B‖ * ‖D‖ < 1) : IsUnit (c + D) := by
  have h4 : ‖-(B * D)‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt (norm_mul_le _ _) h3
  have h5 := isUnit_one_sub_of_norm_lt_one h4
  rw [sub_neg_eq_add] at h5
  have hcu : IsUnit c := ⟨⟨c, B, h1, h2⟩, rfl⟩
  have h6 : c + D = c * (1 + B * D) := by rw [mul_add, mul_one, ← mul_assoc, h1, one_mul]
  rw [h6]
  exact hcu.mul h5

theorem exists_right_inv {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] {c : K →L[ℂ] K} (h : IsUnit c) :
    ∃ B : K →L[ℂ] K, 0 ≤ ‖B‖ ∧ ∀ y, c (B y) = y := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨↑u⁻¹, norm_nonneg _, fun y => DFunLike.congr_fun u.mul_inv y⟩

theorem notMem_gapSpec_of {T S A : H →L[ℂ] H} {N N' : Submodule ℂ H} (hN : IsClosed (N : Set H))
    (hN' : IsClosed (N' : Set H)) (hle : N ≤ N') {z : ℂ} (hS : ∀ x ∈ N, S x ∈ N) (hS' : ∀ x ∈ N', S x ∈ N')
    (hA : ∀ x ∈ N, A x ∈ N) (hA' : ∀ x ∈ N', A x ∈ N') (h1 : ∀ x ∈ N', S (A x) - z • A x - x ∈ N)
    (h2 : ∀ x ∈ N', A (S x - z • x) - x ∈ N) (h3 : ‖A‖ * ‖T - S‖ < 1) : z ∉ gapSpec T N N' := by
  have := hasProj (N := N) hN'
  have : CompleteSpace ↥(N' ⊓ Nᗮ) := (isClosed_gap (N := N) hN').completeSpace_coe
  rw [gapSpec_eq, Op.notMem_spectrum_iff]
  set G := N' ⊓ Nᗮ with hG
  set c := compression S G - z • (1 : G →L[ℂ] G) with hc
  set B := compression A G with hB
  -- two vectors that differ by a vector of `N` have the same projection
  have hpr : ∀ {x y : H}, x - y ∈ N → G.orthogonalProjectionOnto x = G.orthogonalProjectionOnto y := fun h => by
    have h4 := proj_zero (N' := N') h
    rwa [map_sub, sub_eq_zero] at h4
  have hSz : ∀ x ∈ N, S x - z • x ∈ N := fun x hx => N.sub_mem (hS x hx) (N.smul_mem z hx)
  have hBv : ∀ y : G, B y = G.orthogonalProjectionOnto (A y) := fun _ => rfl
  have hcB : c * B = 1 := ContinuousLinearMap.ext fun y => by
    change c (B y) = y
    have h4 := sub_proj_mem_gap (N := N) hN hle (hA' y y.2.1)
    rw [hc, comp_apply, hBv]
    have h5 : S (G.orthogonalProjectionOnto (A y) : H) - z • (G.orthogonalProjectionOnto (A y) : H) - y ∈ N := by
      have h6 := N.sub_mem (h1 y y.2.1) (hSz _ h4)
      have e1 : S (A y) - z • A (y : H) - y - (S (A y - (G.orthogonalProjectionOnto (A y) : H)) -
          z • (A y - (G.orthogonalProjectionOnto (A y) : H))) =
          S (G.orthogonalProjectionOnto (A y) : H) - z • (G.orthogonalProjectionOnto (A y) : H) - y := by
        rw [map_sub, smul_sub]
        abel
      rwa [e1] at h6
    rw [hpr h5]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
  have hBc : B * c = 1 := ContinuousLinearMap.ext fun y => by
    change B (c y) = y
    have h0 : S (y : H) - z • (y : H) ∈ N' := N'.sub_mem (hS' _ y.2.1) (N'.smul_mem z y.2.1)
    have h4 := sub_proj_mem_gap (N := N) hN hle h0
    rw [hc, comp_apply, hBv]
    have h5 : A (G.orthogonalProjectionOnto (S (y : H) - z • (y : H)) : H) - y ∈ N := by
      have h6 := N.sub_mem (h2 y y.2.1) (hA _ h4)
      rw [map_sub A (S (y : H) - z • (y : H)) (G.orthogonalProjectionOnto (S (y : H) - z • (y : H)) : H)] at h6
      have e1 : A (S (y : H) - z • (y : H)) - y - (A (S (y : H) - z • (y : H)) -
          A (G.orthogonalProjectionOnto (S (y : H) - z • (y : H)) : H)) =
          A (G.orthogonalProjectionOnto (S (y : H) - z • (y : H)) : H) - y := by abel
      rwa [e1] at h6
    rw [hpr h5]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
  set D := compression (T - S) G with hD
  have hprod : compression T G - z • (1 : G →L[ℂ] G) = c + D := by
    have e1 : compression T G = compression S G + D := ContinuousLinearMap.ext fun y => by
      change G.orthogonalProjectionOnto (T (y : H)) =
        G.orthogonalProjectionOnto (S (y : H)) + G.orthogonalProjectionOnto (T (y : H) - S (y : H))
      rw [← map_add, add_sub_cancel]
    rw [e1, hc]
    abel
  rw [hprod]
  refine isUnit_add_of hcB hBc (lt_of_le_of_lt ?_ h3)
  exact mul_le_mul (norm_compression_le A G) (norm_compression_le (T - S) G) (ContinuousLinearMap.opNorm_nonneg _)
    (norm_nonneg _)

end Criterion

/-! ### The upper bound -/

section Gap

variable {I : Type} [Fintype I] [DecidableEq I] {Kf : I → Set ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {T' : A} {𝒯 : CTower I Kf T'} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : Emb 𝒯.toTower H) {P P' : I → Prop}

/-- An operator on `H` that is given by operators on the levels which map the sum of the blocks `j ∈ P` into the sum of
the blocks `j ∈ P'` maps `HH P` into `HH P'`. -/
theorem lim_mem {n : ℕ} {B : H →L[ℂ] H} {g : ∀ m, n ≤ m → (𝒯.L m).E →L[ℂ] (𝒯.L m).E}
    (hB : ∀ (m : ℕ) (h : n ≤ m) (x : (𝒯.L m).E), B (e.ι m x) = e.ι m (g m h x))
    (hg : ∀ m h, ∀ x ∈ 𝒯.toTower.sub P m, g m h x ∈ 𝒯.toTower.sub P' m) {y : H} (hy : y ∈ e.HH P) :
    B y ∈ e.HH P' :=
  e.HH_induction (p := fun y => B y ∈ e.HH P') ((e.isClosed_HH P').preimage B.continuous) n
    (fun m hm x hx => by rw [hB m hm]; exact e.ι_mem_HH (hg m hm x hx)) hy

theorem cht_mem (hP : 𝒯.Cl P) (n m : ℕ) (h : n ≤ m) :
    ∀ x ∈ 𝒯.toTower.sub P m, cht 𝒯.toTower n (𝒯.L n).S m h x ∈ 𝒯.toTower.sub P m := by
  induction m, h using Nat.le_induction with
  | base =>
    intro x hx
    rw [cht_self]
    exact 𝒯.toTower.S_sub hx
  | succ m h ih =>
    intro x hx
    rw [cht_succ (h := h), add_apply]
    have h1 : dgo (𝒯.K m).r (𝒯.K m).ν x ∈ 𝒯.toTower.sub P (m + 1) := dgo_mem_const hP (𝒯.coloured m).none hx
    exact Submodule.add_mem _ (gam_mem hP hP ih hx) h1

theorem cht_sub_smul (n m : ℕ) (h : n ≤ m) (z : ℂ) :
    cht 𝒯.toTower n (𝒯.L n).S (m + 1) (h.trans (Nat.le_succ m)) - z • 1 =
      gam (𝒯.K m).V (cht 𝒯.toTower n (𝒯.L n).S m h - z • 1) + dgo (𝒯.K m).r fun k => (𝒯.K m).ν k - z := by
  have e2 : gam (𝒯.K m).V (cht 𝒯.toTower n (𝒯.L n).S m h - z • 1) =
      gam (𝒯.K m).V (cht 𝒯.toTower n (𝒯.L n).S m h) - z • gam (𝒯.K m).V 1 := by
    rw [← gam_smul, gam_sub]
  have e3 : (dgo (𝒯.K m).r fun k => (𝒯.K m).ν k - z) = 𝒯.toTower.Nd m - z • dgo (𝒯.K m).r fun _ => 1 := by
    rw [Tower.Nd, dgo_smul, dgo_sub]
    simp only [mul_one]
  rw [cht_succ (h := h), e2, e3]
  conv_lhs => rw [← 𝒯.toTower.gam_one m]
  rw [smul_add]
  abel

/-- The product of `Γ_m(X) + D(μ)` and `Γ_m(Y) + D(ν)`, minus `1`. -/
theorem mul_sub_one (m : ℕ) (X Y : (𝒯.L m).E →L[ℂ] (𝒯.L m).E) (μ ν : (𝒯.K m).κ → ℂ) :
    (gam (𝒯.K m).V X + dgo (𝒯.K m).r μ) * (gam (𝒯.K m).V Y + dgo (𝒯.K m).r ν) - 1 =
      gam (𝒯.K m).V (X * Y - 1) + dgo (𝒯.K m).r fun k => μ k * ν k - 1 := by
  rw [𝒯.toTower.gam_add_mul, gam_sub, ← dgo_sub]
  conv_lhs => rw [← 𝒯.toTower.gam_one m]
  abel

/-- The entries of the diagonal operators in the construction of the inverse. -/
noncomputable def ent (𝒯 : CTower I Kf T') (i : I) (z : ℂ) (m : ℕ) (k : (𝒯.K m).κ) : ℂ :=
  match 𝒯.col m k with
  | none => (0 - z)⁻¹
  | some j => if j = i then ((𝒯.K m).ν k - z)⁻¹ else 0

theorem ent_none {i : I} {z : ℂ} {m : ℕ} {k : (𝒯.K m).κ} (h : 𝒯.col m k = none) : ent 𝒯 i z m k = (0 - z)⁻¹ := by
  unfold ent
  rw [h]

theorem ent_some {i j : I} {z : ℂ} {m : ℕ} {k : (𝒯.K m).κ} (h : 𝒯.col m k = some j) :
    ent 𝒯 i z m k = if j = i then ((𝒯.K m).ν k - z)⁻¹ else 0 := by
  unfold ent
  rw [h]

theorem ent_mul {i : I} {z : ℂ} (hz : z ∉ Kf i) (h0 : (0 : ℂ) ∈ Kf i) (hPP : ∀ j, P j → j ≠ i → P' j) (m : ℕ)
    (k : (𝒯.K m).κ) : ((𝒯.K m).ν k - z) * ent 𝒯 i z m k - 1 = 0 ∨
      ∃ j, 𝒯.col m k = some j ∧ (P j → P' j) := by
  have hne : ∀ w ∈ Kf i, w - z ≠ 0 := fun w hw h => hz (by rwa [← sub_eq_zero.1 h])
  rcases h : 𝒯.col m k with _ | j
  · left
    rw [ent_none h, (𝒯.coloured m).none k h, mul_inv_cancel₀ (hne 0 h0), sub_self]
  · by_cases hj : j = i
    · left
      have h1 := ((𝒯.coloured m).some k j h).1
      rw [hj] at h1
      rw [ent_some h, ite_eq_left hj, mul_inv_cancel₀ (hne _ h1), sub_self]
    · exact Or.inr ⟨j, rfl, fun h => hPP j h hj⟩

theorem gap_subset (hP : 𝒯.Cl P) (hP' : 𝒯.Cl P') {i : I} (hPP : ∀ j, P j → j ≠ i → P' j) (hle : ∀ j, P' j → P j)
    (hKc : IsClosed (Kf i)) (h0 : (0 : ℂ) ∈ Kf i) : gapSpec e.T (e.HH P') (e.HH P) ⊆ Kf i := by
  intro z hz
  by_contra hzS
  refine absurd hz ?_
  -- a large `n`
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl z hzS
  have hdist : ∀ w ∈ Kf i, ρ ≤ ‖w - z‖ := fun w hw => by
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
    have h1 := hdist 0 h0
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
  have hinv : ∀ w ∈ Kf i, ‖(w - z)⁻¹‖ ≤ b := fun w hw => by
    rw [norm_inv]
    refine (inv_le_of_inv_le₀ ht0 ?_).trans hbt
    rw [← one_div]
    exact htρ.trans (hdist _ hw)
  have hent : ∀ m k, ‖ent 𝒯 i z m k‖ ≤ b := fun m k => by
    rcases h : 𝒯.col m k with _ | j
    · rw [ent_none h]
      exact hinv 0 h0
    · rw [ent_some h]
      split_ifs with hj
      · refine hinv _ ?_
        rw [← hj]
        exact ((𝒯.coloured m).some k j h).1
      · rw [norm_zero]
        exact hb0.le
  -- the inverse on the level `n` respects the blocks
  have hR0 : ∀ Q : I → Prop, ∀ x ∈ 𝒯.toTower.sub Q n, R₀ x ∈ 𝒯.toTower.sub Q n := fun Q x hx j hj => by
    have h1 : (𝒯.L n).lev.pr j * ((𝒯.L n).S - z • 1) = ((𝒯.L n).S - z • 1) * (𝒯.L n).lev.pr j := by
      have h2 : (𝒯.L n).S * (𝒯.L n).lev.pr j = (𝒯.L n).lev.pr j * (𝒯.L n).S := ((𝒯.L n).lev.pr_comm j).eq
      rw [mul_sub, sub_mul, h2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have h2 : (𝒯.L n).lev.pr j * R₀ = R₀ * (𝒯.L n).lev.pr j := by
      calc (𝒯.L n).lev.pr j * R₀ = R₀ * ((𝒯.L n).S - z • 1) * ((𝒯.L n).lev.pr j * R₀) := by rw [hR2, one_mul]
        _ = R₀ * (((𝒯.L n).S - z • 1) * (𝒯.L n).lev.pr j) * R₀ := by simp only [mul_assoc]
        _ = R₀ * (𝒯.L n).lev.pr j * (((𝒯.L n).S - z • 1) * R₀) := by rw [← h1]; simp only [mul_assoc]
        _ = R₀ * (𝒯.L n).lev.pr j := by rw [hR1, mul_one]
    have h3 := DFunLike.congr_fun h2 x
    change (𝒯.L n).lev.pr j (R₀ x) = R₀ ((𝒯.L n).lev.pr j x) at h3
    rw [h3, hx j hj, map_zero]
  -- the operators on the later levels
  let g : ∀ m, n ≤ m → (𝒯.L m).E →L[ℂ] (𝒯.L m).E := fun m h =>
    Nat.leRec (motive := fun m _ => (𝒯.L m).E →L[ℂ] (𝒯.L m).E) R₀
      (fun k _ R => gam (𝒯.K k).V R + dgo (𝒯.K k).r (ent 𝒯 i z k)) h
  have g0 : g n le_rfl = R₀ := Nat.leRec_self _ _
  have gs : ∀ m (h : n ≤ m), g (m + 1) (h.trans (Nat.le_succ m)) =
      gam (𝒯.K m).V (g m h) + dgo (𝒯.K m).r (ent 𝒯 i z m) := fun m h => Nat.leRec_succ _ _ h
  have hgc : Compat 𝒯.toTower n g := fun m h x => by
    rw [gs m h, add_apply, 𝒯.toTower.dgo_J, add_zero]
    exact gam_jmp _ _ _
  have hgb : ∀ m h, ‖g m h‖ ≤ b := fun m h => by
    induction m, h using Nat.le_induction with
    | base => rw [g0]; exact hR3
    | succ m h ih =>
      rw [gs m h]
      exact 𝒯.toTower.norm_gam_add_le m hb0.le ih fun k => hent m k
  have hgm : ∀ Q : I → Prop, 𝒯.Cl Q → ∀ m h, ∀ x ∈ 𝒯.toTower.sub Q m, g m h x ∈ 𝒯.toTower.sub Q m := by
    intro Q hQ m h
    induction m, h using Nat.le_induction with
    | base => rw [g0]; exact hR0 Q
    | succ m h ih =>
      intro x hx
      rw [gs m h, add_apply]
      have h1 : dgo (𝒯.K m).r (ent 𝒯 i z m) x ∈ 𝒯.toTower.sub Q (m + 1) :=
        dgo_mem_const hQ (fun k hk => ent_none hk) hx
      exact Submodule.add_mem _ (gam_mem hQ hQ ih hx) h1
  have hE1 : ∀ m h, ∀ x ∈ 𝒯.toTower.sub P m,
      ((cht 𝒯.toTower n (𝒯.L n).S m h - z • 1) * g m h - 1) x ∈ 𝒯.toTower.sub P' m := by
    intro m h
    induction m, h using Nat.le_induction with
    | base =>
      intro x _
      rw [g0, cht_self, hR1, sub_self]
      exact Submodule.zero_mem _
    | succ m h ih =>
      intro x hx
      rw [cht_sub_smul (h := h), gs m h, mul_sub_one, add_apply]
      have h1 : dgo (𝒯.K m).r (fun k => ((𝒯.K m).ν k - z) * ent 𝒯 i z m k - 1) x ∈ 𝒯.toTower.sub P' (m + 1) :=
        dgo_mem (ent_mul hzS h0 hPP m) hx
      exact Submodule.add_mem _ (gam_mem hP hP' ih hx) h1
  have hE2 : ∀ m h, ∀ x ∈ 𝒯.toTower.sub P m,
      (g m h * (cht 𝒯.toTower n (𝒯.L n).S m h - z • 1) - 1) x ∈ 𝒯.toTower.sub P' m := by
    intro m h
    induction m, h using Nat.le_induction with
    | base =>
      intro x _
      rw [g0, cht_self, hR2, sub_self]
      exact Submodule.zero_mem _
    | succ m h ih =>
      intro x hx
      rw [cht_sub_smul (h := h), gs m h, mul_sub_one, add_apply]
      have h1 : dgo (𝒯.K m).r (fun k => ent 𝒯 i z m k * ((𝒯.K m).ν k - z) - 1) x ∈ 𝒯.toTower.sub P' (m + 1) :=
        dgo_mem (fun k => by rw [mul_comm]; exact ent_mul hzS h0 hPP m k) hx
      exact Submodule.add_mem _ (gam_mem hP hP' ih hx) h1
  obtain ⟨B, hB, hBι⟩ := e.exists_lim hgc hb0.le hgb
  have hst := fun m (h : n ≤ m) x => e.st_ι n m h x
  refine notMem_gapSpec_of (S := e.st n) (A := B) (e.isClosed_HH P') (e.isClosed_HH P) (e.HH_mono hle)
    (fun x hx => lim_mem e hst (cht_mem hP' n) hx) (fun x hx => lim_mem e hst (cht_mem hP n) hx)
    (fun x hx => lim_mem e hBι (hgm P' hP') hx) (fun x hx => lim_mem e hBι (hgm P hP) hx) (fun x hx => ?_)
    (fun x hx => ?_) ?_
  · refine lim_mem e (B := (e.st n - z • 1) * B - 1) (fun m hm y => ?_) hE1 hx
    change e.st n (B (e.ι m y)) - z • B (e.ι m y) - e.ι m y = _
    rw [hBι m hm, hst m hm, ← map_smul, ← map_sub, ← map_sub]
    rfl
  · refine lim_mem e (B := B * (e.st n - z • 1) - 1) (fun m hm y => ?_) hE2 hx
    change B (e.st n (e.ι m y) - z • e.ι m y) - e.ι m y = _
    rw [hst m hm, ← map_smul, ← map_sub, hBι m hm, ← map_sub]
    rfl
  · have h1 := (𝒯.good n₀).small
    have h2 := e.norm_T_sub_le n
    have h3 : 2 * b * 𝒯.lam n ≤ 1 := by
      have h4 : 0 < t ^ (𝒯.L n).d := by positivity
      have h5 : 2 * ((𝒯.L n).d : ℝ) * 𝒯.lam n ≤ (t ^ (𝒯.L n).d)⁻¹ := h1
      calc 2 * b * 𝒯.lam n = t ^ (𝒯.L n).d * (2 * ((𝒯.L n).d : ℝ) * 𝒯.lam n) := by rw [hb]; ring
        _ ≤ t ^ (𝒯.L n).d * (t ^ (𝒯.L n).d)⁻¹ := mul_le_mul_of_nonneg_left h5 h4.le
        _ = 1 := mul_inv_cancel₀ h4.ne'
    have h4 : ‖B‖ * ‖e.T - e.st n‖ ≤ b * 𝒯.lam n := mul_le_mul hB h2 (norm_nonneg _) hb0.le
    linarith

/-! ### The lower bound -/

theorem subset_gap (hP' : 𝒯.Cl P') {i : I} (hi : P i) (hi' : ¬ P' i)
    (hpt : ∀ z ∈ Kf i, ∀ ε > 0, ∀ N, ∃ m ≥ N, ¬ Even m ∧ ‖𝒯.pt m i - z‖ < ε) :
    Kf i ⊆ gapSpec e.T (e.HH P') (e.HH P) := by
  intro z hz
  by_contra hcon
  have := hasProj (N := e.HH P') (e.isClosed_HH P)
  have : CompleteSpace ↥(e.HH P ⊓ (e.HH P')ᗮ) :=
    (isClosed_gap (N := e.HH P') (e.isClosed_HH P)).completeSpace_coe
  rw [gapSpec_eq, Op.notMem_spectrum_iff] at hcon
  set G := e.HH P ⊓ (e.HH P')ᗮ with hG
  obtain ⟨B, hB0, huB⟩ := exists_right_inv hcon
  -- a large odd `m` for which the point of `K_i` is close to `z`
  have hpos : (0 : ℝ) < 1 / (2 * ‖B‖ + 2) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨m, hm, hodd, hnear⟩ := hpt z hz _ hpos N
  obtain ⟨k, hk1, hk2⟩ := (𝒯.coloured m).point hodd i
  obtain ⟨-, hk3, -⟩ := (𝒯.coloured m).some k i hk1
  set r := (𝒯.K m).r k with hr
  have r1 : ‖r‖ = 1 := (𝒯.good m).ortho.1 k
  have hgG : e.ι (m + 1) r ∈ G := by
    refine ⟨e.ι_mem_HH (𝒯.toTower.block_mem_sub hi hk3), (Submodule.mem_orthogonal _ _).2 fun y hy => ?_⟩
    exact orth_HH_of e hP' (fun x hx => inner_r_eq_zero hk1 hi' hx) hy
  set y := B ⟨e.ι (m + 1) r, hgG⟩ with hy
  have hyn : ‖y‖ ≤ ‖B‖ := by
    refine (B.le_opNorm _).trans (le_of_eq ?_)
    have h1 : ‖(⟨e.ι (m + 1) r, hgG⟩ : G)‖ = 1 := by
      change ‖e.ι (m + 1) r‖ = 1
      rw [(e.ι _).norm_map, r1]
    rw [h1, mul_one]
  have h1 := huB ⟨e.ι (m + 1) r, hgG⟩
  rw [← hy, comp_apply] at h1
  have h2 : inner ℂ (e.ι (m + 1) r) (e.T (y : H) - z • (y : H)) = 1 := by
    have h3 : inner ℂ (e.ι (m + 1) r) (G.orthogonalProjectionOnto (e.T (y : H) - z • (y : H)) : H) =
        inner ℂ (e.ι (m + 1) r) (e.T (y : H) - z • (y : H)) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨e.ι (m + 1) r, hgG⟩ : G) _
    rw [← h3, h1, (e.ι _).inner_map_map, inner_self_eq_norm_sq_to_K, r1]
    simp
  have h4 : inner ℂ (e.ι (m + 1) r) (e.st m y) = 𝒯.pt m i * inner ℂ (e.ι (m + 1) r) (y : H) := by
    refine e.inner_st m (fun x => ?_) y
    rw [add_apply, inner_add_right, inner_jmp_of_iadj _ ((𝒯.good m).range k), zero_add, Tower.Nd,
      inner_dgo (𝒯.good m).ortho, hk2]
  have h5 : inner ℂ (e.ι (m + 1) r) (e.T (y : H) - z • (y : H)) =
      inner ℂ (e.ι (m + 1) r) ((e.T - e.st m) y) + (𝒯.pt m i - z) * inner ℂ (e.ι (m + 1) r) (y : H) := by
    have h6 : e.T (y : H) - z • (y : H) = (e.T - e.st m) y + e.st m y - z • (y : H) := by
      rw [sub_apply, sub_add_cancel]
    rw [h6, inner_sub_right, inner_add_right, h4, inner_smul_right]
    ring
  have hyn' : ‖(y : H)‖ ≤ ‖B‖ := hyn
  have h6 : ‖inner ℂ (e.ι (m + 1) r) ((e.T - e.st m) y)‖ ≤ (1 / 2 : ℝ) ^ m * ‖B‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(e.ι _).norm_map, r1, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((e.norm_T_sub_le m).trans (𝒯.toTower.lam_le_pow m)) hyn' (norm_nonneg _) (by positivity))
  have h7 : ‖(𝒯.pt m i - z) * inner ℂ (e.ι (m + 1) r) (y : H)‖ ≤ 1 / (2 * ‖B‖ + 2) * ‖B‖ := by
    rw [norm_mul]
    refine mul_le_mul hnear.le ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) hpos.le
    rw [(e.ι _).norm_map, r1, one_mul]
    exact hyn'
  have h8 : (1 / 2 : ℝ) ^ m * ‖B‖ ≤ 1 / (2 * ‖B‖ + 2) * ‖B‖ := by
    refine mul_le_mul_of_nonneg_right ?_ hB0
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans hN.le
  have h9 : 1 / (2 * ‖B‖ + 2) * ‖B‖ < 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have h10 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ m * ‖B‖ + 1 / (2 * ‖B‖ + 2) * ‖B‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ ≤ _ := by
        rw [← h2, h5]
        exact (norm_add_le _ _).trans (add_le_add h6 h7)
  linarith

/-- **The spectrum of the gap.** -/
theorem gap_eq (hP : 𝒯.Cl P) (hP' : 𝒯.Cl P') {i : I} (hPP : ∀ j, P j → j ≠ i → P' j) (hle : ∀ j, P' j → P j)
    (hi : P i) (hi' : ¬ P' i) (hKc : IsClosed (Kf i)) (h0 : (0 : ℂ) ∈ Kf i)
    (hpt : ∀ z ∈ Kf i, ∀ ε > 0, ∀ N, ∃ m ≥ N, ¬ Even m ∧ ‖𝒯.pt m i - z‖ < ε) :
    gapSpec e.T (e.HH P') (e.HH P) = Kf i :=
  Set.Subset.antisymm (gap_subset e hP hP' hPP hle hKc h0) (subset_gap e hP' hi hi' hpt)

end Gap

end FinInv.Q81
