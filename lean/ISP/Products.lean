import ISP.ProductsTensor
import ISP.ProductsQN
import ISP.Jordan
import ISP.AddTopAux

/-!
# Corollary 4.5 (first part), from spectral separation

Let `B` be transitive with persistent powers and quasinilpotent on a separable infinite-dimensional
`H`, let `N` be a cyclic `n × n` matrix and `T = B ⊗ I + I ⊗ N` on `H ⊗ ℂⁿ`. Assuming spectral
separation (`stmt_spec_sep`), `Lat T = {H ⊗ V : V ∈ Lat N}`.

* `H ⊗ V ∈ Lat T` for `V ∈ Lat N` (`tensorSub_mem_Lat`).
* Let `v` be a cyclic vector of `N` and `v = ∑_λ p_λ` its decomposition along the generalized
  eigenspaces `G_λ`; then `(N - λ)^n p_λ = 0`. Let `U_λ` be the matrix with columns
  `(N - λ)^{n-1-k} p_λ`, `k < n`; then `U_λ J_n = (N - λ) U_λ`, and `R_λ = ran U_λ ⊆ G_λ` is
  `N`-invariant and contains `p_λ`. The `R_λ` are independent, and `⨆ R_λ` is `N`-invariant and
  contains `v`, so it is `ℂⁿ`.
* With `E_λ = H ⊗ R_λ`, closed, `T`-invariant, independent, spanning, and with `T - λ` quasinilpotent
  on `E_λ` (`T - λ = B ⊗ I + I ⊗ (N - λ)`, commuting, the second vanishing on `E_λ` after `n` steps),
  spectral separation gives `M = ⨆_λ (M ∩ E_λ)` for `M ∈ Lat T`.
* For `M' ∈ Lat T` inside `E_λ = (I ⊗ U_λ)(H ⊗ ℂⁿ)`: `I ⊗ U_λ` intertwines `𝒥_n(B) = B ⊗ I + I ⊗ J_n`
  with `T - λ`, so the preimage of `M'` is in `Lat 𝒥_n(B)`, hence `H^{(k)} = H ⊗ span(e_1, …, e_k)` by
  Proposition 4.3, and `M' = H ⊗ U_λ span(e_1, …, e_k)`, an `N`-invariant subspace.
-/

namespace ISP

open scoped InnerProductSpace Matrix

universe u

namespace ProductsProof

/-! ### Finite-dimensional linear algebra -/

section FD

variable {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ)

theorem toLin'_shift_pow (μ : ℂ) (s : ℕ) :
    Matrix.toLin' ((N - μ • 1) ^ s) = (Matrix.toLin' N - μ • 1) ^ s := by
  rw [Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
  rfl

/-- The matrix whose column `k` is `(N - μ)^{n-1-k} p`. -/
noncomputable def chainMat (μ : ℂ) (p : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => (((N - μ • 1) ^ (n - 1 - k.val)) *ᵥ p) i

theorem chainMat_mulVec_single (μ : ℂ) (p : Fin n → ℂ) (k : Fin n) :
    chainMat N μ p *ᵥ Pi.single k 1 = ((N - μ • 1) ^ (n - 1 - k.val)) *ᵥ p := by
  ext i
  simp [chainMat, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem sum_jmat_col {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : Fin n → M) (k : Fin n) :
    ∑ l, jmat n l k • f l = if h : 0 < k.val then f ⟨k.val - 1, by omega⟩ else 0 := by
  by_cases h : 0 < k.val
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨k.val - 1, by omega⟩ : Fin n)]
    · simp [jmat, Nat.sub_add_cancel h]
    · intro l _ hl
      have hl' : ¬ k.val = l.val + 1 := fun h' => hl (Fin.ext (by simp only; omega))
      simp [jmat, hl']
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hl' : ¬ k.val = l.val + 1 := by omega
    simp [jmat, hl']

/-- `U J_n = (N - μ) U` for the chain matrix `U`, if `(N - μ)^n p = 0`. -/
theorem chainMat_mul_jmat (μ : ℂ) (p : Fin n → ℂ) (hp : ((N - μ • 1) ^ n) *ᵥ p = 0) :
    chainMat N μ p * jmat n = (N - μ • 1) * chainMat N μ p := by
  ext i k
  have hR : ((N - μ • 1) * chainMat N μ p) i k =
      (((N - μ • 1) ^ (n - 1 - k.val + 1)) *ᵥ p) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mul_apply, chainMat, Matrix.of_apply, Matrix.mulVec, dotProduct]
  have hL : (chainMat N μ p * jmat n) i k = ∑ l, jmat n l k • chainMat N μ p i l := by
    simp only [Matrix.mul_apply, smul_eq_mul, mul_comm]
  rw [hL, hR, sum_jmat_col]
  have hk := k.isLt
  split_ifs with h
  · have e : n - 1 - (k.val - 1) = n - 1 - k.val + 1 := by omega
    simp only [chainMat, Matrix.of_apply, e]
  · have e : n - 1 - k.val + 1 = n := by omega
    rw [e, hp]
    rfl

/-- `(N - μ)^n U = 0` for the chain matrix `U`, if `(N - μ)^n p = 0`. -/
theorem chainMat_kill (μ : ℂ) (p : Fin n → ℂ) (hp : ((N - μ • 1) ^ n) *ᵥ p = 0) :
    (N - μ • 1) ^ n * chainMat N μ p = 0 := by
  ext i k
  have h1 : ((N - μ • 1) ^ n * chainMat N μ p) i k =
      (((N - μ • 1) ^ n) *ᵥ (((N - μ • 1) ^ (n - 1 - k.val)) *ᵥ p)) i := by
    simp only [Matrix.mul_apply, chainMat, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [h1, Matrix.mulVec_mulVec, pow_mul_comm, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_zero]
  rfl

theorem matLat_iSup {ι : Sort*} {W : ι → Submodule ℂ (Fin n → ℂ)} (hW : ∀ i, W i ∈ matLat N) :
    (⨆ i, W i) ∈ matLat N := fun w hw =>
  Submodule.iSup_induction W (motive := fun w => N *ᵥ w ∈ ⨆ i, W i) hw
    (fun i w hw => Submodule.mem_iSup_of_mem i (hW i w hw))
    (by rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _)
    (fun w w' h h' => by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ h h')

/-- The range of the chain matrix is `N`-invariant. -/
theorem range_chainMat_mem_matLat (μ : ℂ) (p : Fin n → ℂ) (hp : ((N - μ • 1) ^ n) *ᵥ p = 0) :
    LinearMap.range (Matrix.toLin' (chainMat N μ p)) ∈ matLat N := by
  rintro _ ⟨x, rfl⟩
  refine ⟨jmat n *ᵥ x + μ • x, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have e1 : chainMat N μ p *ᵥ (jmat n *ᵥ x) = (N - μ • 1) *ᵥ (chainMat N μ p *ᵥ x) := by
    simp only [Matrix.mulVec_mulVec, chainMat_mul_jmat N μ p hp]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, e1, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  abel

end FD

/-! ### The blocks -/

section Main

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {n : ℕ}

/-- The closed invariant subspaces of `T` inside `H ⊗ ran U`, where `U J_n = (N - μ) U`, are the
`H ⊗ W` with `W ∈ Lat N`. -/
theorem block_classify (B : H →L[ℂ] H) (hinf : ¬ FiniteDimensional ℂ H) (hB : IsTransitive B)
    (hpers : ∃ (m : ℕ → ℕ) (ξ ζ : H) (c : ℝ), Filter.Tendsto m Filter.atTop Filter.atTop ∧
      ‖ξ‖ = 1 ∧ ‖ζ‖ = 1 ∧ 0 < c ∧ ∀ k, c * ‖B ^ m k‖ ≤ ‖⟪(B ^ m k) ξ, ζ⟫_ℂ‖)
    (hn : 1 ≤ n) (N U : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (hUJ : U * jmat n = (N - μ • 1) * U)
    {M : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))} (hM : M ∈ Lat (tensorOp B N))
    (hle : M ≤ tensorSub H n (LinearMap.range (Matrix.toLin' U))) :
    ∃ W ∈ matLat N, M = tensorSub H n W := by
  -- `I ⊗ U` intertwines `𝒥_n(B)` with `T - μ`
  have hint : ∀ z, ampl U (jordanOp B n z) = tensorOp B N (ampl U z) - μ • ampl U z := by
    intro z
    have h1 := congrArg (fun S : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      S z) (commute_bdiag_ampl B U).eq
    simp only [mul_apply_eq_comp] at h1
    have h2 : ampl U (ampl (jmat n) z) = ampl N (ampl U z) - μ • ampl U z := by
      rw [← mul_apply_eq_comp (ampl U) (ampl (jmat n)) z, ← ampl_mul, hUJ, ampl_mul,
        mul_apply_eq_comp, ampl_sub, ampl_smul, ampl_one, sub_apply, smul_apply,
        one_apply_eq_self]
    rw [jordanOp_eq, tensorOp_eq, tensorOp_eq, add_apply, add_apply, map_add, ← h1, h2]
    abel
  -- the preimage of `M` is in `Lat 𝒥_n(B)`
  have hL : M.comap ((ampl U : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) :
      PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H)) ∈ Lat (jordanOp B n) := by
    refine ⟨hM.1.preimage (ampl U).continuous, fun z hz => ?_⟩
    show ampl U (jordanOp B n z) ∈ M
    rw [hint]
    exact M.sub_mem (hM.2 _ hz) (M.smul_mem μ hz)
  rw [prop_jordan H B hinf hB hpers n hn] at hL
  obtain ⟨k, hk⟩ := hL
  have hrange : M ≤ LinearMap.range ((ampl U : PiLp 2 (fun _ : Fin n => H) →L[ℂ]
      PiLp 2 (fun _ : Fin n => H)) : PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H)) := by
    rw [range_ampl]
    exact hle
  have hMeq : M = tensorSub H n ((lowSub n k).map (Matrix.toLin' U)) := by
    have hk' : jordanSub H n k = M.comap ((ampl U : PiLp 2 (fun _ : Fin n => H) →L[ℂ]
        PiLp 2 (fun _ : Fin n => H)) : PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H)) :=
      hk
    rw [← map_ampl_tensorSub, ← jordanSub_eq_tensorSub, hk', Submodule.map_comap_eq_of_le hrange]
  refine ⟨_, ?_, hMeq⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨jmat n *ᵥ x + μ • x,
    Submodule.add_mem _ (jmat_mulVec_mem_lowSub hx) (Submodule.smul_mem _ μ hx), ?_⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have e1 : U *ᵥ (jmat n *ᵥ x) = (N - μ • 1) *ᵥ (U *ᵥ x) := by
    simp only [Matrix.mulVec_mulVec, hUJ]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, e1, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  abel

end Main

end ProductsProof

open ProductsProof in
/-- **Corollary 4.5**, first part (general form), from spectral separation. -/
theorem cor_products_lat_of (hsep : stmt_spec_sep.{u}) : stmt_cor_products_lat.{u} := by
  intro H _ _ _ _ B hinf hB hpers hqn n N hcyc
  ext M
  constructor
  swap
  · rintro ⟨V, hV, rfl⟩
    exact tensorSub_mem_Lat B hV
  intro hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: the space is zero
    have hz : ∀ z : PiLp 2 (fun _ : Fin 0 => H), z = 0 := fun z => by
      ext i
      exact Fin.elim0 i
    refine ⟨⊥, fun v hv => ?_, ?_⟩
    · rw [(Submodule.mem_bot ℂ).1 hv, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    · have h1 : M = ⊥ := eq_bot_iff.2 fun z _ => (Submodule.mem_bot ℂ).2 (hz z)
      have h2 : tensorSub H 0 (⊥ : Submodule ℂ (Fin 0 → ℂ)) = ⊥ :=
        eq_bot_iff.2 fun z _ => (Submodule.mem_bot ℂ).2 (hz z)
      rw [h1, h2]
  -- the generalized eigenspaces of `N`
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' N with hf
  have hfin : Finite {μ : ℂ // f.HasEigenvalue μ} := (Module.End.finite_hasEigenvalue f).to_subtype
  have : Fintype {μ : ℂ // f.HasEigenvalue μ} := Fintype.ofFinite _
  have hGtop : ⨆ μ : {μ : ℂ // f.HasEigenvalue μ}, f.maxGenEigenspace μ.1 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ => ?_
    by_cases hμ : f.HasEigenvalue μ
    · exact le_iSup_of_le (⟨μ, hμ⟩ : {μ : ℂ // f.HasEigenvalue μ}) le_rfl
    · have h1 : ¬ f.HasUnifEigenvalue μ ⊤ := fun h =>
        hμ ((Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos).mp h)
      have h2 : f.maxGenEigenspace μ = ⊥ := by
        by_contra h
        exact h1 h
      rw [h2]
      exact bot_le
  have hGind : iSupIndep fun μ : {μ : ℂ // f.HasEigenvalue μ} => f.maxGenEigenspace μ.1 :=
    (Module.End.independent_maxGenEigenspace f).comp Subtype.val_injective
  -- the components of a cyclic vector
  obtain ⟨v, hv⟩ := hcyc
  obtain ⟨c, hc, hcv⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1
    (hGtop ▸ Submodule.mem_top : v ∈ ⨆ μ : {μ : ℂ // f.HasEigenvalue μ}, f.maxGenEigenspace μ.1)
  have hvsum : ∑ μ, c μ = v := by
    rw [← hcv, Finsupp.sum_fintype]
    intro _
    rfl
  have hf' : ∀ (ν : ℂ) (s : ℕ) (x : Fin n → ℂ), ((f - ν • 1) ^ s) x = ((N - ν • 1) ^ s) *ᵥ x :=
    fun ν s x => by rw [hf, ← toLin'_shift_pow, Matrix.toLin'_apply]
  have hp : ∀ μ : {μ : ℂ // f.HasEigenvalue μ}, ((N - μ.1 • 1) ^ n) *ᵥ c μ = 0 := by
    intro μ
    have h := hc μ
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun,
      Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, hf'] at h
    exact h
  -- the chain matrices and their ranges
  set U : {μ : ℂ // f.HasEigenvalue μ} → Matrix (Fin n) (Fin n) ℂ :=
    fun μ => chainMat N μ.1 (c μ) with hU
  set R : {μ : ℂ // f.HasEigenvalue μ} → Submodule ℂ (Fin n → ℂ) :=
    fun μ => LinearMap.range (Matrix.toLin' (U μ)) with hR
  have hRlat : ∀ μ, R μ ∈ matLat N := fun μ => range_chainMat_mem_matLat N μ.1 (c μ) (hp μ)
  have hRkill : ∀ μ, ∀ r ∈ R μ, ((N - μ.1 • 1) ^ n) *ᵥ r = 0 := by
    rintro μ _ ⟨x, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, chainMat_kill N μ.1 (c μ) (hp μ),
      Matrix.zero_mulVec]
  have hRG : ∀ μ, R μ ≤ f.maxGenEigenspace μ.1 := by
    intro μ r hr
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨n, ?_⟩
    rw [hf']
    exact hRkill μ r hr
  have hRind : iSupIndep R := hGind.mono hRG
  have hpR : ∀ μ, c μ ∈ R μ := by
    intro μ
    refine ⟨Pi.single ⟨n - 1, by omega⟩ 1, ?_⟩
    rw [Matrix.toLin'_apply]
    show chainMat N μ.1 (c μ) *ᵥ Pi.single ⟨n - 1, by omega⟩ 1 = c μ
    rw [chainMat_mulVec_single]
    simp
  have hRtop : ⨆ μ, R μ = ⊤ := by
    have hinvS := matLat_iSup N hRlat
    have hvS : v ∈ ⨆ μ, R μ := by
      rw [← hvsum]
      exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ (hpR μ)
    have hpow : ∀ k : ℕ, (N ^ k) *ᵥ v ∈ ⨆ μ, R μ := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, Matrix.one_mulVec]
        exact hvS
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact hinvS _ ih
    rw [eq_top_iff, ← hv]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 hpow)
  -- spectral separation
  set r := Fintype.card {μ : ℂ // f.HasEigenvalue μ}
  set e := (Fintype.equivFin {μ : ℂ // f.HasEigenvalue μ}).symm
  set Es : Fin r → Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := fun j => tensorSub H n (R (e j))
    with hEs
  have hX : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in Filter.atTop, ‖(bdiag (n := n) B) ^ m‖ ≤ δ ^ m := fun δ hδ =>
    (AddTopAux.norm_pow_le_of_spectralRadius B hqn hδ).mono fun m hm => by
      rw [← bdiag_pow]
      exact (norm_bdiag_le _).trans hm
  have hTsub : ∀ μ : ℂ, tensorOp B N - μ • (1 : PiLp 2 (fun _ : Fin n => H) →L[ℂ] _) =
      bdiag B + ampl (N - μ • 1) := by
    intro μ
    rw [tensorOp_eq, ampl_sub, ampl_smul, ampl_one]
    abel
  have hMsep := hsep (PiLp 2 (fun _ : Fin n => H)) (tensorOp B N) r Es (fun j => (e j).1)
    (fun j => isClosed_tensorSub _) (fun j => (tensorSub_mem_Lat B (hRlat (e j))).2)
    (iSupIndep_tensorSub (hRind.comp e.injective))
    (by rw [hEs, ← tensorSub_iSup, e.iSup_comp (g := R), hRtop, tensorSub_top])
    (fun j j' h => e.injective (Subtype.ext h))
    (fun j => by
      rw [hTsub]
      refine tendsto_norm_pow_restrict _ _ (commute_bdiag_ampl B _) _ n ?_ hX
      intro w hw s hs
      have hle : tensorSub H n (R (e j)) ≤
          LinearMap.ker (((ampl (N - (e j).1 • 1)) ^ s : PiLp 2 (fun _ : Fin n => H) →L[ℂ] _) :
            PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H)) := by
        refine tensorSub_le fun h x hx => ?_
        show ((ampl (N - (e j).1 • 1)) ^ s) (tens h x) = 0
        rw [← ampl_pow, ampl_tens, ← Nat.sub_add_cancel hs, pow_add, ← Matrix.mulVec_mulVec,
          hRkill (e j) x hx, Matrix.mulVec_zero, tens_zero]
      exact hle hw)
    M hM
  -- each block
  have hblock : ∀ j, ∃ W ∈ matLat N, M ⊓ Es j = tensorSub H n W := by
    intro j
    refine block_classify B hinf hB hpers hn N (U (e j)) (e j).1
      (chainMat_mul_jmat N (e j).1 (c (e j)) (hp (e j))) ?_ inf_le_right
    exact ⟨by rw [Submodule.coe_inf]; exact hM.1.inter (isClosed_tensorSub _),
      fun z hz => Submodule.mem_inf.2 ⟨hM.2 z (Submodule.mem_inf.1 hz).1,
        (tensorSub_mem_Lat B (hRlat (e j))).2 z (Submodule.mem_inf.1 hz).2⟩⟩
  choose W hW hMW using hblock
  refine ⟨⨆ j, W j, matLat_iSup N hW, ?_⟩
  calc tensorSub H n (⨆ j, W j) = ⨆ j, tensorSub H n (W j) := tensorSub_iSup _
    _ = ⨆ j, M ⊓ Es j := iSup_congr fun j => (hMW j).symm
    _ = M := hMsep.symm

end ISP
