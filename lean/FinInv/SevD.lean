import FinInv.SevC

/-!
# Theorem 6.1: polynomials in `T`, the lifts `Γ_μ`, and `𝒴_m / 𝒳_m ≅ ⊕_μ 𝒴_{μ,m} / 𝒳_{μ,m}`

* `Sf E = Sh + μ = T|_{𝓡_μ}`. Polynomials in `T` restrict: `X_μ (p(Sf) x) = p(T) (X_μ x)` (`X_aeval`). Every element
  of `Lat Sh` is invariant under `p(Sf)` (`aeval_mem_of_lat`), and `p(Sf) 𝒴_{μ,m} ⊆ 𝒳_{μ,m}` if `(z − μ)^r ∣ p`
  (`aeval_Ye_Xe`).
* `mkCL` builds a bounded map into `𝓡 = CombR E` from compatible bounded maps into `H` and the `𝓡_ν`.
* Assume each bounded map into `H` with range in `𝓡_ν` has a bounded lift into `𝓡_ν` (`LiftHyp`, closed graph
  theorem). Assume also that the polynomials `e_μ` satisfy `(z − ν)^r ∣ e_μ` for `ν ≠ μ` and `(z − μ)^r ∣ e_μ − 1`
  (`CRTHyp`). Then `Γ_μ : 𝓡_μ → 𝓡` lifts `e_μ(T) X_μ` (`gam`).
* Let `𝒴_m = 𝓡 ∩ H_m` (`YC`) and let `𝒳_m` be the closure of `Q(T) H_m` in `𝓡` (`XCm`, `Q = ∏_μ (z − μ)^r`).
  The map `𝒴_m → ⊕_μ 𝒴_{μ,m} / 𝒳_{μ,m}`, `y ↦ (π_μ y)_μ`, is onto (`lift_fam`) and has kernel `𝒳_m`
  (`mem_XCm_iff`).
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

section Gen

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

lemma pow_intertwine (J : V →L[ℂ] W) {A : V →L[ℂ] V} {B : W →L[ℂ] W} (h : ∀ x, J (A x) = B (J x)) (n : ℕ)
    (x : V) : J ((A ^ n) x) = (B ^ n) (J x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, h, ih, pow_succ', mul_apply_eq_comp]

lemma aeval_intertwine (J : V →L[ℂ] W) {A : V →L[ℂ] V} {B : W →L[ℂ] W} (h : ∀ x, J (A x) = B (J x)) (p : ℂ[X])
    (x : V) : J (aeval A p x) = aeval B p (J x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_apply, map_add, hp, hq, map_add, add_apply]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, smul_apply, smul_apply, map_smul, pow_intertwine J h n x]

lemma aeval_mem_of_inv (A : V →L[ℂ] V) {N : Submodule ℂ V} (hA : ∀ x ∈ N, A x ∈ N) (p : ℂ[X]) {x : V}
    (hx : x ∈ N) : aeval A p x ∈ N := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_apply]; exact N.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply]
    refine N.smul_mem a ?_
    induction n with
    | zero => rw [pow_zero, one_apply_eq_self]; exact hx
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hA _ ih

lemma aeval_X_sub_C_pow (A : V →L[ℂ] V) (μ : ℂ) (r : ℕ) :
    aeval A ((X - C μ) ^ r) = (A - μ • (1 : V →L[ℂ] V)) ^ r := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

end Gen

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

lemma aeval_mem_Hm (hb : GPBase T Hm) (p : ℂ[X]) {m : D.M} {x : H} (hx : x ∈ Hm m) : aeval T p x ∈ Hm m :=
  aeval_mem_of_inv T (hm_mem_lat hb m).2 p hx

section One

variable {μ : ℂ} (E : EigData T D Hm μ r)

/-- `T|_{𝓡_μ} = Sh + μ`. -/
noncomputable abbrev Sf : E.R →L[ℂ] E.R := E.Sh + μ • (1 : E.R →L[ℂ] E.R)

lemma X_Sf (x : E.R) : E.X (Sf E x) = T (E.X x) := by
  simp only [Sf, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, X_Sh, sub_add_cancel]

lemma X_aeval (p : ℂ[X]) (x : E.R) : E.X (aeval (Sf E) p x) = aeval T p (E.X x) :=
  aeval_intertwine E.X (X_Sf E) p x

lemma X_mem_of_Ye {m : D.M} {y : E.R} (hy : y ∈ Ye E m) : E.X y ∈ Hm m := hy

lemma aeval_mem_of_lat {N : Submodule ℂ E.R} (hN : N ∈ Lat E.Sh) (p : ℂ[X]) {x : E.R} (hx : x ∈ N) :
    aeval (Sf E) p x ∈ N :=
  aeval_mem_of_inv _ (fun y hy => by simpa using N.add_mem (hN.2 y hy) (N.smul_mem μ hy)) p hx

lemma aeval_X_sub_C_Sf : aeval (Sf E) (X - C μ) = E.Sh := by
  rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, add_sub_cancel_right]

lemma aeval_Ye_Xe (hb : GPBase T Hm) {p : ℂ[X]} (hp : (X - C μ) ^ r ∣ p) {m : D.M} {y : E.R}
    (hy : y ∈ Ye E m) : aeval (Sf E) p y ∈ Xe E m := by
  obtain ⟨q, rfl⟩ := hp
  rw [map_mul, mul_apply_eq_comp, map_pow, aeval_X_sub_C_Sf]
  exact shpow_Ye_le_Xe E m (aeval_mem_of_lat E (Ye_mem_lat E hb m) q hy)

/-- `p(T) H ⊆ 𝓡_μ` if `(z − μ)^r ∣ p`. -/
lemma aeval_mem_rangeX {p : ℂ[X]} (hp : (X - C μ) ^ r ∣ p) (x : H) :
    aeval T p x ∈ LinearMap.range (E.X : E.R →ₗ[ℂ] H) := by
  obtain ⟨q, rfl⟩ := hp
  rw [map_mul, mul_apply_eq_comp, aeval_X_sub_C_pow]
  exact E.ran (LinearMap.mem_range_self _ _)

/-- If `x ∈ H_m` and `(z − μ)^r ∣ p`, then the preimage of `p(T) x` in `𝓡_μ` lies in `𝒳_{μ,m}`. -/
lemma preimage_mem_Xe (hb : GPBase T Hm) {p : ℂ[X]} (hp : (X - C μ) ^ r ∣ p) {m : D.M} {x : H} (hx : x ∈ Hm m)
    {z : E.R} (hz : E.X z = aeval T p x) : z ∈ Xe E m := by
  obtain ⟨q, rfl⟩ := hp
  refine Submodule.le_topologicalClosure _ ⟨aeval T q x, aeval_mem_Hm hb q hx, ?_⟩
  show ((T - μ • (1 : H →L[ℂ] H)) ^ r) (aeval T q x) = E.X z
  rw [hz, map_mul, mul_apply_eq_comp, aeval_X_sub_C_pow]

end One

/-- `Q = ∏_{μ ∈ Λ} (z − μ)^r`. -/
noncomputable def Qp (D : GapData) (r : ℕ) : ℂ[X] := ∏ μ : D.Λ, (X - C μ.1) ^ r

lemma dvd_Qp_self (μ : D.Λ) : (X - C μ.1) ^ r ∣ Qp D r := by
  unfold Qp
  exact Finset.dvd_prod_of_mem (fun ν : D.Λ => (X - C ν.1) ^ r) (Finset.mem_univ μ)

lemma Qp_dvd {P : ℂ[X]} (h : ∀ μ : D.Λ, (X - C μ.1) ^ r ∣ P) : Qp D r ∣ P := by
  unfold Qp
  exact Finset.prod_dvd_of_coprime (fun a _ b _ hab =>
    IsCoprime.pow (pairwise_coprime_X_sub_C (s := fun μ : D.Λ => μ.1) Subtype.val_injective hab))
    fun μ _ => h μ

/-- The polynomials `e_μ` of the Chinese remainder theorem. -/
def CRTHyp (D : GapData) (r : ℕ) (e : D.Λ → ℂ[X]) : Prop :=
  (∀ μ ν : D.Λ, ν ≠ μ → (X - C ν.1) ^ r ∣ e μ) ∧ ∀ μ : D.Λ, (X - C μ.1) ^ r ∣ e μ - 1

lemma Qp_dvd_one_sub {e : D.Λ → ℂ[X]} (he : CRTHyp D r e) : Qp D r ∣ 1 - ∑ μ : D.Λ, e μ := by
  classical
  refine Qp_dvd fun ν => ?_
  have hs : 1 - ∑ μ : D.Λ, e μ = -(e ν - 1) - ∑ μ ∈ Finset.univ.erase ν, e μ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
    ring
  rw [hs]
  exact dvd_sub (dvd_neg.2 (he.2 ν)) (Finset.dvd_sum fun μ hμ => he.1 μ ν (Finset.ne_of_mem_erase hμ).symm)

lemma Qp_dvd_mul {e : D.Λ → ℂ[X]} (he : CRTHyp D r e) (μ : D.Λ) : Qp D r ∣ e μ * (X - C μ.1) ^ r := by
  refine Qp_dvd fun ν => ?_
  by_cases h : ν = μ
  · subst h
    exact dvd_mul_left _ _
  · exact dvd_mul_of_dvd_left (he.1 μ ν h) _

section Comb

variable (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r)

/-- A bounded map into `𝓡` from compatible bounded maps into `H` and into the `𝓡_ν`. -/
noncomputable def mkCL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A : V →L[ℂ] H)
    (ℓ : ∀ ν : D.Λ, V →L[ℂ] (E ν).R) (h : ∀ ν v, (E ν).X (ℓ ν v) = A v) : V →L[ℂ] ↥(CombR E) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H (Comp E)).symm.toContinuousLinearMap ∘L
    (A.prod ((PiLp.continuousLinearEquiv 2 ℂ (fun ν : D.Λ => (E ν).R)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi ℓ))).codRestrict (CombR E) fun v => (mem_combR E).2 fun ν => h ν v

lemma XC_mkCL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A : V →L[ℂ] H)
    (ℓ : ∀ ν : D.Λ, V →L[ℂ] (E ν).R) (h : ∀ ν v, (E ν).X (ℓ ν v) = A v) (v : V) :
    XC E (mkCL E A ℓ h v) = A v := rfl

lemma πC_mkCL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A : V →L[ℂ] H)
    (ℓ : ∀ ν : D.Λ, V →L[ℂ] (E ν).R) (h : ∀ ν v, (E ν).X (ℓ ν v) = A v) (ν : D.Λ) (v : V) :
    πC E ν (mkCL E A ℓ h v) = ℓ ν v := rfl

/-- Bounded lifts into the `𝓡_ν` (closed graph theorem). -/
def LiftHyp : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (ν : D.Λ) (A : V →L[ℂ] H),
    (∀ v, A v ∈ LinearMap.range ((E ν).X : (E ν).R →ₗ[ℂ] H)) → ∃ ℓ : V →L[ℂ] (E ν).R, ∀ v, (E ν).X (ℓ v) = A v

lemma XC_aeval (p : ℂ[X]) (y : ↥(CombR E)) : XC E (aeval (SC E) p y) = aeval T p (XC E y) :=
  aeval_intertwine (XC E) (XC_SC E) p y

lemma πC_aeval (p : ℂ[X]) (ν : D.Λ) (y : ↥(CombR E)) :
    πC E ν (aeval (SC E) p y) = aeval (Sf (E ν)) p (πC E ν y) :=
  aeval_intertwine (πC E ν) (B := Sf (E ν)) (πC_SC E ν) p y

/-- `𝒴_m = 𝓡 ∩ H_m`. -/
noncomputable abbrev YC (m : D.M) : Submodule ℂ ↥(CombR E) := (Hm m).comap (XC E : ↥(CombR E) →ₗ[ℂ] H)

/-- `𝒳_m`: the closure of `Q(T) H_m` in `𝓡`. -/
noncomputable abbrev XCm (m : D.M) : Submodule ℂ ↥(CombR E) :=
  (((Hm m).map ((aeval T (Qp D r) : H →L[ℂ] H) : H →ₗ[ℂ] H)).comap
    (XC E : ↥(CombR E) →ₗ[ℂ] H)).topologicalClosure

lemma πC_mem_Ye {m : D.M} {y : ↥(CombR E)} (hy : y ∈ YC E m) (μ : D.Λ) : πC E μ y ∈ Ye (E μ) m := by
  show (E μ).X (πC E μ y) ∈ Hm m
  rw [X_πC]
  exact hy

lemma isClosed_YC (hb : GPBase T Hm) (m : D.M) : IsClosed (YC E m : Set ↥(CombR E)) :=
  (hm_mem_lat hb m).1.preimage (XC E).continuous

lemma XCm_le_YC (hb : GPBase T Hm) (m : D.M) : XCm E m ≤ YC E m := by
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_YC E hb m)
  rintro y ⟨x, hx, hxy⟩
  have hxy' : aeval T (Qp D r) x = XC E y := hxy
  show XC E y ∈ Hm m
  rw [← hxy']
  exact aeval_mem_Hm hb _ hx

lemma πC_mem_Xe (hb : GPBase T Hm) {m : D.M} {y : ↥(CombR E)} (hy : y ∈ XCm E m) (μ : D.Λ) :
    πC E μ y ∈ Xe (E μ) m := by
  have hcl : IsClosed (Xe (E μ) m : Set (E μ).R) := Submodule.isClosed_topologicalClosure _
  refine (hcl.preimage (πC E μ).continuous).closure_subset_iff.2 ?_ hy
  rintro z ⟨x, hx, hxz⟩
  have hxz' : aeval T (Qp D r) x = XC E z := hxz
  exact preimage_mem_Xe (E μ) hb (dvd_Qp_self μ) hx (by rw [X_πC, hxz'])

variable (hL : LiftHyp E) {e : D.Λ → ℂ[X]} (he : CRTHyp D r e)

include he in
lemma gam_range (μ ν : D.Λ) (v : (E μ).R) :
    ((aeval T (e μ) : H →L[ℂ] H) ∘L (E μ).X) v ∈ LinearMap.range ((E ν).X : (E ν).R →ₗ[ℂ] H) := by
  by_cases h : ν = μ
  · subst h
    exact ⟨aeval (Sf (E ν)) (e ν) v, X_aeval (E ν) (e ν) v⟩
  · exact aeval_mem_rangeX (E ν) (he.1 μ ν h) ((E μ).X v)

/-- `Γ_μ : 𝓡_μ → 𝓡`, the lift of `e_μ(T) X_μ`. -/
noncomputable def gam (μ : D.Λ) : (E μ).R →L[ℂ] ↥(CombR E) :=
  mkCL E ((aeval T (e μ) : H →L[ℂ] H) ∘L (E μ).X)
    (fun ν => Classical.choose (hL (E μ).R ν _ (gam_range E he μ ν)))
    (fun ν => Classical.choose_spec (hL (E μ).R ν _ (gam_range E he μ ν)))

lemma XC_gam (μ : D.Λ) (x : (E μ).R) : XC E (gam E hL he μ x) = aeval T (e μ) ((E μ).X x) := rfl

lemma πC_gam_self (μ : D.Λ) (x : (E μ).R) : πC E μ (gam E hL he μ x) = aeval (Sf (E μ)) (e μ) x :=
  (E μ).inj (by rw [X_πC, XC_gam, X_aeval])

lemma aeval_SC_eq_gam (μ : D.Λ) (y : ↥(CombR E)) : aeval (SC E) (e μ) y = gam E hL he μ (πC E μ y) :=
  XC_injective E (by rw [XC_aeval, XC_gam, X_πC])

lemma gam_mem_XCm (hb : GPBase T Hm) {m : D.M} (μ : D.Λ) {z : (E μ).R} (hz : z ∈ Xe (E μ) m) :
    gam E hL he μ z ∈ XCm E m := by
  have hcl : IsClosed (XCm E m : Set ↥(CombR E)) := Submodule.isClosed_topologicalClosure _
  refine (hcl.preimage (gam E hL he μ).continuous).closure_subset_iff.2 ?_ hz
  rintro w ⟨x, hx, hxw⟩
  have hxw' : ((T - μ.1 • (1 : H →L[ℂ] H)) ^ r) x = (E μ).X w := hxw
  obtain ⟨g, hg⟩ := Qp_dvd_mul he μ
  have key : aeval T (e μ * (X - C μ.1) ^ r) x = aeval T (Qp D r * g) x := by rw [hg]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, aeval_X_sub_C_pow, hxw'] at key
  refine Submodule.le_topologicalClosure _ ⟨aeval T g x, aeval_mem_Hm hb g hx, ?_⟩
  show aeval T (Qp D r) (aeval T g x) = XC E (gam E hL he μ w)
  rw [XC_gam, key]

include hL he in
/-- The map `𝒴_m → ⊕_μ 𝒴_{μ,m} / 𝒳_{μ,m}` is onto. -/
lemma lift_fam (hb : GPBase T Hm) {m : D.M} (w : ∀ μ : D.Λ, (E μ).R) (hw : ∀ μ, w μ ∈ Ye (E μ) m) :
    ∃ y ∈ YC E m, ∀ ν, πC E ν y - w ν ∈ Xe (E ν) m := by
  classical
  refine ⟨∑ μ : D.Λ, gam E hL he μ (w μ), Submodule.sum_mem _ fun μ _ => ?_, fun ν => ?_⟩
  · show XC E (gam E hL he μ (w μ)) ∈ Hm m
    rw [XC_gam]
    exact aeval_mem_Hm hb _ (X_mem_of_Ye (E μ) (hw μ))
  · rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ν), add_sub_right_comm, πC_gam_self]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun μ hμ => ?_)
    · have h1 : aeval (Sf (E ν)) (e ν) (w ν) - w ν = aeval (Sf (E ν)) (e ν - 1) (w ν) := by
        rw [map_sub, map_one, sub_apply, one_apply_eq_self]
      rw [h1]
      exact aeval_Ye_Xe (E ν) hb (he.2 ν) (hw ν)
    · exact preimage_mem_Xe (E ν) hb (he.1 μ ν (Finset.ne_of_mem_erase hμ).symm) (X_mem_of_Ye (E μ) (hw μ))
        (by rw [X_πC, XC_gam])

include hL he in
/-- The kernel of `𝒴_m → ⊕_μ 𝒴_{μ,m} / 𝒳_{μ,m}` is `𝒳_m`. -/
lemma mem_XCm_iff (hb : GPBase T Hm) {m : D.M} {y : ↥(CombR E)} (hy : y ∈ YC E m) :
    y ∈ XCm E m ↔ ∀ μ, πC E μ y ∈ Xe (E μ) m := by
  classical
  refine ⟨fun h μ => πC_mem_Xe E hb h μ, fun hx => ?_⟩
  have hsplit : y = aeval (SC E) (1 - ∑ μ : D.Λ, e μ) y + ∑ μ : D.Λ, aeval (SC E) (e μ) y := by
    rw [map_sub, map_one, map_sum, sub_apply, one_apply_eq_self, sum_apply, sub_add_cancel]
  rw [hsplit]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun μ _ => ?_)
  · obtain ⟨g, hg⟩ := Qp_dvd_one_sub he
    refine Submodule.le_topologicalClosure _ ⟨aeval T g (XC E y), aeval_mem_Hm hb g hy, ?_⟩
    show aeval T (Qp D r) (aeval T g (XC E y)) = XC E (aeval (SC E) (1 - ∑ μ : D.Λ, e μ) y)
    rw [XC_aeval, hg, map_mul, mul_apply_eq_comp]
  · rw [aeval_SC_eq_gam E hL he]
    exact gam_mem_XCm E hL he hb μ (hx μ)

end Comb

end Sev
end FinInv
