import ISP.FunctorStep3

/-!
# Theorem 9.8 (`thm:functor`), Step 3 (continued): `Θ`, `𝓡 = (ker Θ)^⊥`, `X`, `S = T|_𝓡`

For `P : Pre H M` and `Q : P.Seq`:
* `ω_{kj} = ι(w_j) - B h_{kj}` (`om`), `cf (j, a) k = 2^k T^a ω_{kj}` with `‖cf (j,a) k‖ ≤ 2^{-k}`;
* `E = (H ⊕ V) ⊕ L2 (J × {0, …, n})`, `Θ (ξ, γ) = [B, ι] ξ + Σ_{j,a} Σ_k γ_{j,a,k} cf (j,a) k` (`theta`);
* `Φ (h, s, γ) = (T h + u(s) + Σ_{j,k} γ_{j,n,k} 2^k ω_{kj}, z s, γ')` with `γ'_{j,a+1} = γ_{j,a}`, `γ'_{j,0} = 0`;
  `theta_phi`: `Θ Φ = T Θ`;
* `𝓡 = (ker Θ)^⊥` (`R`), `X = Θ|_𝓡` (`X`), `S = P_𝓡 Φ|_𝓡` (`S`): `X` is injective, `X S = T X`, `B H ⊆ X 𝓡`, and `S`
  is quasinilpotent if `T` is.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace

theorem norm_toLp_zero {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) :
    ‖WithLp.toLp 2 (a, (0 : B))‖ = ‖a‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq (norm_nonneg a)]

section SynthComp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem synth_comp (A : H →L[ℂ] H) (c : ℕ → H) (hc : Summable fun k => ‖c k‖)
    (hc' : Summable fun k => ‖A (c k)‖) (v : ell2) : A (synth c hc v) = synth (fun k => A (c k)) hc' v := by
  rw [synth_apply, synth_apply, A.map_tsum (summable_smul_of_norm c hc v)]
  simp only [map_smul]

theorem synth_congr {c c' : ℕ → H} (h : c = c') (hc : Summable fun k => ‖c k‖)
    (hc' : Summable fun k => ‖c' k‖) : synth c hc = synth c' hc' := by
  subst h; rfl

theorem mulApply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) (v : E) :
    (A * B) v = A (B v) := rfl

end SynthComp

namespace Pre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]
variable {P : Pre H M} (Q : P.Seq)

namespace Seq

/-- The index set `J × {0, …, n}` of the `ℓ²` summands. -/
abbrev Idx (P : Pre H M) : Type := P.J × Fin (P.n + 1)

/-- `ω_{kj} = ι(w_j) - B h_{kj}`. -/
noncomputable def om (k : ℕ) (j : P.J) : H := iota P.T P.x (P.w j) - P.B (Q.h k j)

/-- The coefficients `2^k T^a ω_{kj}` of `Θ`. -/
noncomputable def cf (ja : Idx P) (k : ℕ) : H := ((2 : ℂ) ^ k) • (P.T ^ (ja.2 : ℕ)) (Q.om k ja.1)

theorem sqrt_t_ge_one (k : ℕ) : 1 ≤ Real.sqrt (Q.t k) := by
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  apply Real.sqrt_le_sqrt
  have := Q.t_ge k
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem norm_cf_le (ja : Idx P) (k : ℕ) : ‖Q.cf ja k‖ ≤ (1 / 2 : ℝ) ^ k := by
  rw [cf, norm_smul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
  have h1 : ‖(P.T ^ (ja.2 : ℕ)) (Q.om k ja.1)‖ ≤ (1 / 4 : ℝ) ^ k / Real.sqrt (Q.t k) := Q.R2 k ja.1 ja.2
  have h2 : (1 / 4 : ℝ) ^ k / Real.sqrt (Q.t k) ≤ (1 / 4 : ℝ) ^ k :=
    div_le_self (by positivity) (Q.sqrt_t_ge_one k)
  calc (2 : ℝ) ^ k * ‖(P.T ^ (ja.2 : ℕ)) (Q.om k ja.1)‖ ≤ 2 ^ k * (1 / 4 : ℝ) ^ k := by gcongr; linarith
    _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num

theorem summable_cf (ja : Idx P) : Summable fun k => ‖Q.cf ja k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (Q.norm_cf_le ja)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- `Θ₂ γ = Σ_{j,a} Σ_k γ_{j,a,k} 2^k T^a ω_{kj}`. -/
noncomputable def theta2 : L2 (Idx P) →L[ℂ] H :=
  ∑ ja : Idx P, synth (Q.cf ja) (Q.summable_cf ja) ∘L prj ja

theorem theta2_apply (γ : L2 (Idx P)) : Q.theta2 γ = ∑ ja : Idx P, synth (Q.cf ja) (Q.summable_cf ja) (γ ja) := by
  simp [theta2]

/-- `E = (H ⊕ V) ⊕ L2 (J × {0, …, n})`. -/
abbrev E : Type _ := WithLp 2 (P.E0 × L2 (Idx P))

/-- `Θ (ξ, γ) = [B, ι] ξ + Θ₂ γ`. -/
noncomputable def theta : E (P := P) →L[ℂ] H :=
  P.brk ∘L WithLp.fstL 2 ℂ P.E0 (L2 (Idx P)) + Q.theta2 ∘L WithLp.sndL 2 ℂ P.E0 (L2 (Idx P))

theorem theta_apply (e : E (P := P)) : Q.theta e = P.brk e.fst + Q.theta2 e.snd := by
  simp [theta]

/-- `Θ₃ γ = Σ_{j,k} γ_{j,n,k} 2^k ω_{kj}`. -/
noncomputable def theta3 : L2 (Idx P) →L[ℂ] H :=
  ∑ j : P.J, synth (Q.cf (j, 0)) (Q.summable_cf (j, 0)) ∘L prj (j, Fin.last P.n)

theorem theta3_apply (γ : L2 (Idx P)) :
    Q.theta3 γ = ∑ j : P.J, synth (Q.cf (j, 0)) (Q.summable_cf (j, 0)) (γ (j, Fin.last P.n)) := by
  simp [theta3]

variable (P) in
/-- The shift `γ'_{j,a+1} = γ_{j,a}`, `γ'_{j,0} = 0`. -/
noncomputable def shiftA : L2 (Idx P) →L[ℂ] L2 (Idx P) :=
  ∑ ja' : P.J × Fin P.n, inj (ja'.1, ja'.2.succ) ∘L prj (ja'.1, ja'.2.castSucc)

theorem shiftA_apply (γ : L2 (Idx P)) (j : P.J) (b : Fin (P.n + 1)) :
    shiftA P γ (j, b) = ∑ ja' : P.J × Fin P.n,
      if (j, b) = (ja'.1, ja'.2.succ) then γ (ja'.1, ja'.2.castSucc) else 0 := by
  have h0 : shiftA P γ (j, b) = prj (j, b) (shiftA P γ) := rfl
  rw [h0, shiftA, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun ja' _ => ?_
  rw [ContinuousLinearMap.comp_apply, prj_apply, inj_apply, prj_apply]

theorem shiftA_apply_zero (γ : L2 (Idx P)) (j : P.J) : shiftA P γ (j, 0) = 0 := by
  rw [shiftA_apply]
  refine Finset.sum_eq_zero fun ja' _ => ?_
  rw [ite_eq_right]
  intro h
  exact Fin.succ_ne_zero _ (Prod.mk.inj h).2.symm

theorem shiftA_apply_succ (γ : L2 (Idx P)) (j : P.J) (a : Fin P.n) :
    shiftA P γ (j, a.succ) = γ (j, a.castSucc) := by
  classical
  rw [shiftA_apply, Finset.sum_eq_single (j, a)]
  · simp
  · intro ja' _ hne
    rw [ite_eq_right]
    intro h
    apply hne
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1.symm (Fin.succ_injective _ h2.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `Φ (h, s, γ) = (T h + u(s) + Θ₃ γ, z s, γ')`. -/
noncomputable def phi : E (P := P) →L[ℂ] E (P := P) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ P.E0 (L2 (Idx P))).symm.toContinuousLinearMap ∘L
    (((WithLp.prodContinuousLinearEquiv 2 ℂ H (Vsp P.p P.n)).symm.toContinuousLinearMap ∘L
        ((P.T ∘L WithLp.fstL 2 ℂ H (Vsp P.p P.n) ∘L WithLp.fstL 2 ℂ P.E0 (L2 (Idx P)) +
            uop P.x ∘L WithLp.sndL 2 ℂ H (Vsp P.p P.n) ∘L WithLp.fstL 2 ℂ P.E0 (L2 (Idx P)) +
            Q.theta3 ∘L WithLp.sndL 2 ℂ P.E0 (L2 (Idx P))).prod
          (zop P.p P.n ∘L WithLp.sndL 2 ℂ H (Vsp P.p P.n) ∘L WithLp.fstL 2 ℂ P.E0 (L2 (Idx P))))).prod
      (shiftA P ∘L WithLp.sndL 2 ℂ P.E0 (L2 (Idx P))))

theorem phi_fst_fst (e : E (P := P)) :
    (Q.phi e).fst.fst = P.T e.fst.fst + uop P.x e.fst.snd + Q.theta3 e.snd := rfl

theorem phi_fst_snd (e : E (P := P)) : (Q.phi e).fst.snd = zop P.p P.n e.fst.snd := rfl

theorem phi_snd (e : E (P := P)) : (Q.phi e).snd = shiftA P e.snd := rfl

/-- `B Θ₃ γ + Θ₂ γ' = T Θ₂ γ`. -/
theorem key3 (γ : L2 (Idx P)) : P.B (Q.theta3 γ) + Q.theta2 (shiftA P γ) = P.T (Q.theta2 γ) := by
  rw [theta3_apply, theta2_apply, theta2_apply, map_sum, map_sum, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, shiftA_apply_zero, map_zero, zero_add]
  simp only [shiftA_apply_succ]
  -- the last summand
  have hlast : P.T (synth (Q.cf (j, Fin.last P.n)) (Q.summable_cf _) (γ (j, Fin.last P.n))) =
      P.B (synth (Q.cf (j, 0)) (Q.summable_cf _) (γ (j, Fin.last P.n))) := by
    have hcomp : ∀ k, P.T (Q.cf (j, Fin.last P.n) k) = P.B (Q.cf (j, 0) k) := fun k => by
      simp only [cf, map_smul, Fin.val_last, Fin.val_zero, pow_zero, one_apply_eq_self, B]
      rw [← clm_mul_apply, ← pow_succ']
    have hs : Summable fun k => ‖P.T (Q.cf (j, Fin.last P.n) k)‖ := by
      simp_rw [hcomp]
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => P.B.le_opNorm _)
        ((Q.summable_cf _).mul_left _)
    rw [synth_comp P.T _ _ hs, synth_comp P.B _ _ (by simp_rw [← hcomp]; exact hs)]
    exact congrFun (congrArg DFunLike.coe (synth_congr (funext hcomp) _ _)) _
  have hmid : ∀ a : Fin P.n, P.T (synth (Q.cf (j, a.castSucc)) (Q.summable_cf _) (γ (j, a.castSucc))) =
      synth (Q.cf (j, a.succ)) (Q.summable_cf _) (γ (j, a.castSucc)) := by
    intro a
    have hcomp : ∀ k, P.T (Q.cf (j, a.castSucc) k) = Q.cf (j, a.succ) k := fun k => by
      simp only [cf, map_smul, Fin.val_succ, Fin.val_castSucc]
      rw [← clm_mul_apply, ← pow_succ']
    have hs : Summable fun k => ‖P.T (Q.cf (j, a.castSucc) k)‖ := by
      simp_rw [hcomp]; exact Q.summable_cf _
    rw [synth_comp P.T _ _ hs]
    exact congrFun (congrArg DFunLike.coe (synth_congr (funext hcomp) _ _)) _
  rw [hlast]
  simp only [hmid]
  abel

/-- **`Θ Φ = T Θ`**. -/
theorem theta_phi (e : E (P := P)) : Q.theta (Q.phi e) = P.T (Q.theta e) := by
  rw [theta_apply, theta_apply, brk_apply, brk_apply, phi_snd]
  have h1 : (Q.phi e).fst.fst = P.T e.fst.fst + uop P.x e.fst.snd + Q.theta3 e.snd := rfl
  have h2 : (Q.phi e).fst.snd = zop P.p P.n e.fst.snd := rfl
  rw [h1, h2, map_add, map_add, iota_zop, map_add, map_add, ← key3]
  have hTB : P.B (P.T e.fst.fst) = P.T (P.B e.fst.fst) := by
    have := congrArg (fun F : H →L[ℂ] H => F e.fst.fst) (Commute.self_pow P.T (P.n + 1)).eq
    simpa only [clm_mul_apply, B] using this.symm
  rw [hTB]
  simp only [B]
  abel

/-- `𝓡 = (ker Θ)^⊥`. -/
noncomputable def R : Submodule ℂ (E (P := P)) := (LinearMap.ker (Q.theta : E (P := P) →ₗ[ℂ] H))ᗮ

instance completeSpace_R : CompleteSpace ↥Q.R := (Submodule.isClosed_orthogonal _).completeSpace_coe

instance hasOrthogonalProjection_R : Q.R.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace Q.R

/-- `X = Θ|_𝓡`, the inclusion of `𝓡` into `H`. -/
noncomputable def X : ↥Q.R →L[ℂ] H := Q.theta ∘L Q.R.subtypeL

/-- `S = P_𝓡 Φ|_𝓡`, the operator `T|_𝓡`. -/
noncomputable def S : ↥Q.R →L[ℂ] ↥Q.R := Q.R.orthogonalProjectionOnto ∘L Q.phi ∘L Q.R.subtypeL

theorem orthogonal_R : Q.Rᗮ = LinearMap.ker (Q.theta : E (P := P) →ₗ[ℂ] H) := by
  have : CompleteSpace ↥(LinearMap.ker (Q.theta : E (P := P) →ₗ[ℂ] H)) :=
    (ContinuousLinearMap.isClosed_ker Q.theta).completeSpace_coe
  exact Submodule.orthogonal_orthogonal _

/-- `Θ P_𝓡 = Θ`. -/
theorem theta_proj (e : E (P := P)) : Q.theta (Q.R.orthogonalProjectionOnto e : E (P := P)) = Q.theta e := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := Q.R) e
  rw [orthogonal_R] at h
  have h' : Q.theta (e - Q.R.starProjection e) = 0 := h
  rw [map_sub, sub_eq_zero] at h'
  rw [← Submodule.starProjection_apply]
  exact h'.symm

theorem X_apply (x : ↥Q.R) : Q.X x = Q.theta (x : E (P := P)) := rfl

theorem X_injective : Function.Injective Q.X := by
  refine (injective_iff_map_eq_zero Q.X).mpr fun x hx => ?_
  have hk : (x : E (P := P)) ∈ LinearMap.ker (Q.theta : E (P := P) →ₗ[ℂ] H) := hx
  have hr : (x : E (P := P)) ∈ Q.R := x.2
  rw [← orthogonal_R] at hk
  have := Submodule.inner_right_of_mem_orthogonal hr hk
  exact Subtype.ext (inner_self_eq_zero.mp this)

/-- `X S = T X`. -/
theorem X_S (x : ↥Q.R) : Q.X (Q.S x) = P.T (Q.X x) := by
  rw [X_apply, X_apply]
  change Q.theta (Q.R.orthogonalProjectionOnto (Q.phi (x : E (P := P))) : E (P := P)) = _
  rw [theta_proj, theta_phi]

theorem X_S_pow (m : ℕ) (x : ↥Q.R) : Q.X ((Q.S ^ m) x) = (P.T ^ m) (Q.X x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mulApply, X_S, ih, pow_succ', clm_mul_apply]

/-- `B h = X (P_𝓡 (h, 0, 0))`; in particular `B H ⊆ X 𝓡`. -/
theorem B_eq_X (h : H) :
    P.B h = Q.X (Q.R.orthogonalProjectionOnto (WithLp.toLp 2 (WithLp.toLp 2 (h, (0 : Vsp P.p P.n)),
      (0 : L2 (Idx P))))) := by
  rw [X_apply, theta_proj, theta_apply, brk_apply]
  simp

/-- `S^{k+r} x = P_𝓡 (T^k X x, 0, 0)`. -/
theorem S_pow_eq (k : ℕ) (x : ↥Q.R) :
    (Q.S ^ (k + (P.n + 1))) x = Q.R.orthogonalProjectionOnto (WithLp.toLp 2 (WithLp.toLp 2
      ((P.T ^ k) (Q.X x), (0 : Vsp P.p P.n)), (0 : L2 (Idx P)))) := by
  apply Q.X_injective
  rw [X_S_pow, ← B_eq_X, B, ← clm_mul_apply, ← pow_add, show k + (P.n + 1) = P.n + 1 + k by ring]

end Seq

end Pre

end Functor
end ISP
