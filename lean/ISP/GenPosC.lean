import ISP.GenPosB
import ISP.AddTopAux

/-!
# Lemma `lem:genpos`(a): realizing a finite poset implies general position

Let `T` be quasinilpotent, realize the finite nonempty poset `P` through the blocks `K_q`, and have only
infinite-dimensional gaps.

* `gpbase_of_realizes`: `S ↦ K_S` is an isomorphism of the lattice of down-sets onto `Lat T` (`K_S ⊆ K_{S'}` forces
  `S ⊆ S'`, as `K_q ⊥ K_{S'}` for `q ∉ S'` and `K_q ≠ 0`), so the setting `GPBase` holds.
* `genpos_a_main`: let `S ⊄ S'` and suppose `K_S ⊆ T H + K_{S'}`, so `x - Z T x ∈ K_{S'}` on `K_S` for a bounded `Z`
  with values in `K_{S'}^⊥` (`exists_Z`). Put `A = K_{S ∩ S'}` and `W = K_S ⊖ A ≠ 0`; then `W ⊥ K_{S'}`. `Z` vanishes on
  `T A`, hence on its closure `A`. For `u ∈ W`: `u = Z T u = Z P_W T u`, and `P_W T P_W v = P_W T v` for `v ∈ K_S`
  (`A` is invariant and `v - P_W v ∈ A`). So `u_n = P_W T^n x` satisfies `u_n = Z u_{n+1}`, and
  `‖x‖ ≤ ‖Z‖^n ‖T^n‖ ‖x‖` for every `n`, which contradicts `spectralRadius T = 0` (Gelfand's formula) for `x ≠ 0`.
-/

namespace ISP
namespace GenPos

open scoped InnerProductSpace
open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P : Type*} {T : H →L[ℂ] H} {K : P → Submodule ℂ H}

theorem le_sumSub {q : P} {S : Set P} (hq : q ∈ S) : K q ≤ sumSub K S :=
  le_iSup₂ (f := fun q (_ : q ∈ S) => K q) q hq

variable [PartialOrder P]

theorem ortho_sumSub (hR : Realizes T K) {q : P} {S : Set P} (hq : q ∉ S) : K q ⟂ sumSub K S := by
  unfold sumSub
  rw [Submodule.isOrtho_iSup_right]
  intro q'
  rw [Submodule.isOrtho_iSup_right]
  intro hq'
  exact hR.2.2.1 (fun h => hq (by rw [h]; exact hq'))

theorem sumSub_le_iff (hR : Realizes T K) {S S' : Set P} : sumSub K S ≤ sumSub K S' ↔ S ⊆ S' := by
  constructor
  · intro hle q hq
    by_contra hq'
    have h1 : K q ≤ (sumSub K S')ᗮ := Submodule.isOrtho_iff_le.mp (ortho_sumSub hR hq')
    have h2 : K q ≤ sumSub K S' ⊓ (sumSub K S')ᗮ := le_inf ((le_sumSub hq).trans hle) h1
    rw [Submodule.inf_orthogonal_eq_bot, le_bot_iff] at h2
    exact hR.1 q h2
  · intro hSS'
    exact iSup₂_le fun q hq => le_sumSub (hSS' hq)

/-- The setting `GPBase` for `S ↦ K_S` on the lattice of down-sets. -/
theorem gpbase_of_realizes [Nonempty P] (hR : Realizes T K)
    (hgaps : ∀ L L' : Submodule ℂ H, IsCoverIn T L L' → ¬ FiniteDimensional ℂ ↥(L' ⊓ Lᗮ)) :
    GPBase T (fun S : LowerSet P => sumSub K (S : Set P)) := by
  have hmem : ∀ S : LowerSet P, sumSub K (S : Set P) ∈ Lat T := fun S => by
    rw [hR.2.2.2.2]
    exact ⟨S, S.lower, rfl⟩
  let f : LowerSet P → ↥(Lat T) := fun S => ⟨sumSub K (S : Set P), hmem S⟩
  have hf : ∀ S S' : LowerSet P, f S ≤ f S' ↔ S ≤ S' := fun S S' => sumSub_le_iff hR
  have hsurj : Function.Surjective (OrderEmbedding.ofMapLEIff f hf) := by
    rintro ⟨L, hL⟩
    have hL' := hL
    rw [hR.2.2.2.2] at hL'
    obtain ⟨S, hS, rfl⟩ := hL'
    exact ⟨⟨S, hS⟩, rfl⟩
  refine ⟨⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hsurj, fun S => rfl⟩, hgaps, ?_⟩
  intro h
  obtain ⟨p⟩ := ‹Nonempty P›
  have hp : p ∈ ((⊤ : LowerSet P) : Set P) := by simp
  rw [← h] at hp
  simp at hp

theorem finite_lowerSet [Finite P] : Finite (LowerSet P) :=
  Finite.of_injective (fun S : LowerSet P => (S : Set P)) SetLike.coe_injective

variable [CompleteSpace H]

/-- **Lemma `lem:genpos`(a)**, main argument. -/
theorem genpos_a_main [Finite P] [Nonempty P] (hR : Realizes T K) (hqn : spectralRadius ℂ T = 0)
    (hgaps : ∀ L L' : Submodule ℂ H, IsCoverIn T L L' → ¬ FiniteDimensional ℂ ↥(L' ⊓ Lᗮ)) :
    InGenPos T (fun S : LowerSet P => sumSub K (S : Set P)) := by
  have SG := gpbase_of_realizes hR hgaps
  have : Finite (LowerSet P) := finite_lowerSet
  intro S₁ S₂ hS hle
  obtain ⟨Z, hZd, hZ⟩ := exists_Z SG hle
  -- the subspaces `K_{S₁}`, `K_{S₂}`, `A = K_{S₁ ∩ S₂}` and `W = K_{S₁} ⊖ A`
  have hlat1 : sumSub K (S₁ : Set P) ∈ Lat T := mem_lat SG S₁
  have hlat2 : sumSub K (S₂ : Set P) ∈ Lat T := mem_lat SG S₂
  have hlatA : sumSub K ((S₁ ⊓ S₂ : LowerSet P) : Set P) ∈ Lat T := mem_lat SG (S₁ ⊓ S₂)
  have hA1 : sumSub K ((S₁ ⊓ S₂ : LowerSet P) : Set P) ≤ sumSub K (S₁ : Set P) :=
    (sumSub_le_iff hR).mpr (show S₁ ⊓ S₂ ≤ S₁ from inf_le_left)
  have hA2 : sumSub K ((S₁ ⊓ S₂ : LowerSet P) : Set P) ≤ sumSub K (S₂ : Set P) :=
    (sumSub_le_iff hR).mpr (show S₁ ⊓ S₂ ≤ S₂ from inf_le_right)
  set A := sumSub K ((S₁ ⊓ S₂ : LowerSet P) : Set P) with hAdef
  set W := sumSub K (S₁ : Set P) ⊓ Aᗮ with hWdef
  have hWclosed : IsClosed (W : Set H) := hlat1.1.inter (Submodule.isClosed_orthogonal A)
  have : CompleteSpace ↥W := hWclosed.completeSpace_coe
  have : CompleteSpace ↥A := hlatA.1.completeSpace_coe
  have hW1 : W ≤ sumSub K (S₁ : Set P) := inf_le_left
  have hWA : W ≤ Aᗮ := inf_le_right
  -- a nonzero vector of `W`
  obtain ⟨q, hq1, hq2⟩ : ∃ q ∈ (S₁ : Set P), q ∉ (S₂ : Set P) := Set.not_subset.mp
    (show ¬ ((S₁ : Set P) ⊆ S₂) from hS)
  have hqW : K q ≤ W := by
    refine le_inf (le_sumSub hq1) (Submodule.isOrtho_iff_le.mp (ortho_sumSub hR ?_))
    intro h
    exact hq2 h.2
  obtain ⟨x, hxq, hx0⟩ := (Submodule.ne_bot_iff _).mp (hR.1 q)
  have hxW : x ∈ W := hqW hxq
  -- `W ⊥ K_{S₂}`
  have hWperp : W ≤ (sumSub K (S₂ : Set P))ᗮ := by
    rw [← Submodule.isOrtho_iff_le]
    unfold sumSub
    rw [Submodule.isOrtho_iSup_right]
    intro q'
    rw [Submodule.isOrtho_iSup_right]
    intro hq'
    by_cases h1 : q' ∈ (S₁ : Set P)
    · have hle' : K q' ≤ A := le_sumSub (show q' ∈ ((S₁ ⊓ S₂ : LowerSet P) : Set P) from ⟨h1, hq'⟩)
      exact Submodule.isOrtho_iff_le.mpr (hWA.trans (Submodule.orthogonal_le hle'))
    · exact ((ortho_sumSub hR h1).symm).mono_left hW1
  -- `v - P_W v ∈ A` for `v ∈ K_{S₁}`
  have hdecomp : ∀ v ∈ sumSub K (S₁ : Set P), v - W.starProjection v ∈ A := by
    intro v hv
    have ha : A.starProjection v ∈ A := A.starProjection_apply_mem v
    have hb : v - A.starProjection v ∈ W :=
      ⟨(sumSub K (S₁ : Set P)).sub_mem hv (hA1 ha), A.sub_starProjection_mem_orthogonal v⟩
    have hP : W.starProjection v = v - A.starProjection v := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hb
      intro w hw
      rw [sub_sub_cancel]
      exact Submodule.inner_right_of_mem_orthogonal ha (hWA hw)
    rw [hP, sub_sub_cancel]
    exact ha
  -- `P_W` kills `A`
  have hPA : ∀ z ∈ A, W.starProjection z = 0 := by
    intro z hz
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero W.zero_mem
    intro w hw
    rw [sub_zero]
    exact Submodule.inner_right_of_mem_orthogonal hz (hWA hw)
  -- `Z` vanishes on `A`
  have hZA : ∀ y ∈ A, Z y = 0 := by
    have hcl : (A.map (T : H →ₗ[ℂ] H)).topologicalClosure = A := closure_map_eq SG (S₁ ⊓ S₂)
    have hker : A.map (T : H →ₗ[ℂ] H) ≤ LinearMap.ker (Z : H →ₗ[ℂ] H) := by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hZ y (hA1 hy)
      have h2 : Z (T y) ∈ sumSub K (S₂ : Set P) := by
        have h3 := (sumSub K (S₂ : Set P)).sub_mem (hA2 hy) h1
        rwa [sub_sub_cancel] at h3
      have h4 : Z (T y) ∈ sumSub K (S₂ : Set P) ⊓ (sumSub K (S₂ : Set P))ᗮ := ⟨h2, hZd _⟩
      rw [Submodule.inf_orthogonal_eq_bot] at h4
      exact (Submodule.mem_bot ℂ).mp h4
    have hle' : A ≤ LinearMap.ker (Z : H →ₗ[ℂ] H) := by
      rw [← hcl]
      exact Submodule.topologicalClosure_minimal _ hker (ContinuousLinearMap.isClosed_ker Z)
    exact fun y hy => hle' hy
  -- the step `u = Z P_W T u` on `W`
  have hstep : ∀ u ∈ W, u = Z (W.starProjection (T u)) := by
    intro u hu
    have h1 := hZ u (hW1 hu)
    have h2 : u - Z (T u) ∈ (sumSub K (S₂ : Set P))ᗮ :=
      Submodule.sub_mem _ (hWperp hu) (hZd _)
    have h3 : u - Z (T u) ∈ sumSub K (S₂ : Set P) ⊓ (sumSub K (S₂ : Set P))ᗮ := ⟨h1, h2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at h3
    have h4 : u = Z (T u) := sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp h3)
    have hTu : T u ∈ sumSub K (S₁ : Set P) := hlat1.2 u (hW1 hu)
    have h5 : Z (T u - W.starProjection (T u)) = 0 := hZA _ (hdecomp _ hTu)
    rw [map_sub, sub_eq_zero] at h5
    exact h4.trans h5
  -- semi-invariance: `P_W T P_W v = P_W T v` for `v ∈ K_{S₁}`
  have hsemi : ∀ v ∈ sumSub K (S₁ : Set P),
      W.starProjection (T (W.starProjection v)) = W.starProjection (T v) := by
    intro v hv
    have h1 : T (v - W.starProjection v) ∈ A := hlatA.2 _ (hdecomp v hv)
    have h2 := hPA _ h1
    rw [map_sub, map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hpow : ∀ n : ℕ, (T ^ n) x ∈ sumSub K (S₁ : Set P) := fun n =>
    (comap_pow_eq SG S₁ n).ge (hW1 hxW)
  -- `u_n = P_W T^n x` satisfies `u_n = Z u_{n+1}`
  have hrec : ∀ n : ℕ, W.starProjection ((T ^ n) x) = Z (W.starProjection ((T ^ (n + 1)) x)) := by
    intro n
    have hu : W.starProjection ((T ^ n) x) ∈ W := W.starProjection_apply_mem _
    have e : W.starProjection (T (W.starProjection ((T ^ n) x))) =
        W.starProjection ((T ^ (n + 1)) x) := by
      rw [hsemi _ (hpow n), pow_succ']
      rfl
    rw [← e]
    exact hstep _ hu
  have hbound : ∀ n : ℕ, ‖x‖ ≤ ‖Z‖ ^ n * ‖W.starProjection ((T ^ n) x)‖ := by
    intro n
    induction n with
    | zero =>
      have e : (T ^ 0) x = x := by simp
      exact le_of_eq (by rw [e, pow_zero, one_mul, Submodule.starProjection_eq_self_iff.mpr hxW])
    | succ n ih =>
      calc ‖x‖ ≤ ‖Z‖ ^ n * ‖W.starProjection ((T ^ n) x)‖ := ih
        _ = ‖Z‖ ^ n * ‖Z (W.starProjection ((T ^ (n + 1)) x))‖ := by rw [← hrec n]
        _ ≤ ‖Z‖ ^ n * (‖Z‖ * ‖W.starProjection ((T ^ (n + 1)) x)‖) :=
          mul_le_mul_of_nonneg_left (Z.le_opNorm _) (pow_nonneg (norm_nonneg _) _)
        _ = ‖Z‖ ^ (n + 1) * ‖W.starProjection ((T ^ (n + 1)) x)‖ := by ring
  have hbound2 : ∀ n : ℕ, ‖x‖ ≤ ‖Z‖ ^ n * (‖T ^ n‖ * ‖x‖) := by
    intro n
    calc ‖x‖ ≤ ‖Z‖ ^ n * ‖W.starProjection ((T ^ n) x)‖ := hbound n
      _ ≤ ‖Z‖ ^ n * (‖T ^ n‖ * ‖x‖) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
        exact (W.norm_starProjection_apply_le _).trans ((T ^ n).le_opNorm x)
  -- Gelfand's formula gives the contradiction
  set δ : ℝ := 1 / (2 * (‖Z‖ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨n, hn, hn1⟩ :=
    ((AddTopAux.norm_pow_le_of_spectralRadius T hqn hδpos).and (eventually_ge_atTop 1)).exists
  have hZδ : ‖Z‖ * δ ≤ 1 / 2 := by
    have e : ‖Z‖ * δ = ‖Z‖ / (2 * (‖Z‖ + 1)) := by rw [hδ]; ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg Z]
  have hZδ0 : 0 ≤ ‖Z‖ * δ := mul_nonneg (norm_nonneg _) hδpos.le
  have hpow_le : (‖Z‖ * δ) ^ n ≤ 1 / 2 :=
    (pow_le_of_le_one hZδ0 (hZδ.trans (by norm_num)) (by omega)).trans hZδ
  have h2 : ‖Z‖ ^ n * (‖T ^ n‖ * ‖x‖) ≤ ‖Z‖ ^ n * (δ ^ n * ‖x‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _)
  have h2' : ‖Z‖ ^ n * (δ ^ n * ‖x‖) = (‖Z‖ * δ) ^ n * ‖x‖ := by
    rw [mul_pow]
    ring
  have h3 : ‖x‖ ≤ 1 / 2 * ‖x‖ :=
    (hbound2 n).trans (h2.trans (h2'.le.trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg x))))
  have h4 : ‖x‖ = 0 := by linarith [norm_nonneg x]
  exact hx0 (norm_eq_zero.mp h4)

end GenPos

/-- **Lemma `lem:genpos`(a)**, first sentence. -/
theorem lem_genpos_a : stmt_lem_genpos_a := by
  intro H _ _ _ P _ _ _ T K hR hqn hgaps
  exact GenPos.genpos_a_main hR hqn hgaps

end ISP
