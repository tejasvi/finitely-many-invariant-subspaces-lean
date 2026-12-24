import FinInv.FunSevA
import FinInv.OpA
import ISP.FunctorAll

/-!
# Theorem 6.1 for every functor: the primary parts of `F` and the spaces `𝓡_μ`

Let `Λ` be a finite set that contains all eigenvalues of `z` on the modules `F(m)`, and let `r ≥ dim F(m)` for all `m`.

* `aeval_QL`: `Q(z) = 0` on `F(m)` for `Q = ∏_{μ ∈ Λ} (z - μ)^r`, since `F(m)` is the sum of the generalized
  eigenspaces.
* `primFun F μ r`: the functor `F_μ(m) = ker (z - μ)^r ⊆ F(m)`, on which `z - μ` acts; its `r`-th power is `0`.
* `Dat F T Hm μ r`: the output of Theorem 5.3 for `T - μ` and `F_μ`, with the isomorphisms `𝒴_{μ,m} / 𝒳_{μ,m} ≅ F_μ(m)`
  written as maps `th_m : 𝒴_{μ,m} → F(m)` with kernel `𝒳_{μ,m}` and range `F_μ(m)`. `exists_dat`: it exists, by
  `ISP.thm_functor_all`.
* `CombR`, `XC`, `SC`, `πC`, `mkCL`: the intersection `𝓡 = ⋂_μ 𝓡_μ`, as in `FinInv/SevB.lean` and `FinInv/SevD.lean`,
  where the same definitions are made for the functors of gap data.
-/

set_option linter.unusedSectionVars false

namespace FinInv
namespace FunSev

open ISP Polynomial

universe u v w

/-! ### Polynomials -/

theorem lin_pow {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (f : A →ₗ[ℂ] B)
    {a : Module.End ℂ A} {b : Module.End ℂ B} (h : ∀ x, f (a x) = b (f x)) : ∀ (k : ℕ) (x : A),
      f ((a ^ k) x) = (b ^ k) (f x) := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro x
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

theorem lin_aeval {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (f : A →ₗ[ℂ] B)
    {a : Module.End ℂ A} {b : Module.End ℂ B} (h : ∀ x, f (a x) = b (f x)) (p : ℂ[X]) (x : A) :
    f (aeval a p x) = aeval b p (f x) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, lin_pow f h]

theorem aeval_lin_pow {A : Type*} [AddCommGroup A] [Module ℂ A] (a : Module.End ℂ A) (μ : ℂ) (r : ℕ) :
    aeval a ((X - C μ) ^ r) = (a - μ • (1 : Module.End ℂ A)) ^ r := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- `Q = ∏_{μ ∈ Λ} (z - μ)^r`. -/
noncomputable def QL (Λ : Finset ℂ) (r : ℕ) : ℂ[X] := ∏ μ : Λ, (X - C μ.1) ^ r

theorem dvd_QL {Λ : Finset ℂ} {r : ℕ} (μ : Λ) : (X - C μ.1) ^ r ∣ QL Λ r :=
  Finset.dvd_prod_of_mem (fun ν : Λ => (X - C ν.1) ^ r) (Finset.mem_univ μ)

theorem QL_dvd {Λ : Finset ℂ} {r : ℕ} {P : ℂ[X]} (h : ∀ μ : Λ, (X - C μ.1) ^ r ∣ P) : QL Λ r ∣ P :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hab =>
    IsCoprime.pow (pairwise_coprime_X_sub_C (s := fun μ : Λ => μ.1) Subtype.val_injective hab)) fun μ _ => h μ

theorem QL_ne_zero (Λ : Finset ℂ) (r : ℕ) : QL Λ r ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun μ _ => pow_ne_zero _ (X_sub_C_ne_zero μ.1)

theorem QL_root {Λ : Finset ℂ} {r : ℕ} {z : ℂ} (h : (QL Λ r).eval z = 0) : z ∈ Λ := by
  unfold QL at h
  rw [eval_prod] at h
  obtain ⟨μ, -, hμ⟩ := Finset.prod_eq_zero_iff.1 h
  rw [eval_pow, eval_sub, eval_X, eval_C] at hμ
  rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero hμ)]
  exact μ.2

/-- The polynomials `e_μ` of the Chinese remainder theorem. -/
def CRT (Λ : Finset ℂ) (r : ℕ) (e : Λ → ℂ[X]) : Prop :=
  (∀ μ ν : Λ, ν ≠ μ → (X - C ν.1) ^ r ∣ e μ) ∧ ∀ μ : Λ, (X - C μ.1) ^ r ∣ e μ - 1

theorem exists_CRT (Λ : Finset ℂ) (r : ℕ) : ∃ e, CRT Λ r e := by
  classical
  obtain ⟨e, he⟩ := Op.exists_crt (fun μ : Λ => μ.1) Subtype.val_injective r
  refine ⟨e, fun μ ν hne => ?_, fun μ => (he μ).1⟩
  exact dvd_trans (Finset.dvd_prod_of_mem (fun k : Λ => (X - C k.1) ^ r)
    (Finset.mem_erase.2 ⟨hne, Finset.mem_univ ν⟩)) (he μ).2

theorem CRT.one_sub {Λ : Finset ℂ} {r : ℕ} {e : Λ → ℂ[X]} (he : CRT Λ r e) : QL Λ r ∣ 1 - ∑ μ, e μ := by
  classical
  refine QL_dvd fun ν => ?_
  have hs : 1 - ∑ μ : Λ, e μ = -(e ν - 1) - ∑ μ ∈ Finset.univ.erase ν, e μ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
    ring
  rw [hs]
  exact dvd_sub (dvd_neg.2 (he.2 ν)) (Finset.dvd_sum fun μ hμ => he.1 μ ν (Finset.ne_of_mem_erase hμ).symm)

theorem CRT.mul {Λ : Finset ℂ} {r : ℕ} {e : Λ → ℂ[X]} (he : CRT Λ r e) (μ : Λ) :
    QL Λ r ∣ e μ * (X - C μ.1) ^ r := by
  refine QL_dvd fun ν => ?_
  by_cases h : ν = μ
  · subst h
    exact dvd_mul_left _ _
  · exact dvd_mul_of_dvd_left (he.1 μ ν h) _

/-- `Q(z) = 0` if `Λ` contains all eigenvalues of `z` and `r` is at least the dimension. -/
theorem aeval_QL {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (z : Module.End ℂ V) {Λ : Finset ℂ}
    {r : ℕ} (hΛ : ∀ μ, z.HasEigenvalue μ → μ ∈ Λ) (hr : Module.finrank ℂ V ≤ r) : aeval z (QL Λ r) = 0 := by
  have key : (⊤ : Submodule ℂ V) ≤ LinearMap.ker (aeval z (QL Λ r)) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top z]
    refine iSup_le fun μ v hv => ?_
    rw [LinearMap.mem_ker]
    by_cases hμ : μ ∈ Λ
    · rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat,
        LinearMap.mem_ker] at hv
      obtain ⟨p, hp⟩ := (pow_dvd_pow (X - C μ) hr).trans (dvd_QL (Λ := Λ) (r := r) ⟨μ, hμ⟩)
      rw [hp, mul_comm, map_mul, Module.End.mul_apply, aeval_lin_pow, hv, map_zero]
    · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace z μ v).1 hv
      have hinj : ∀ x, (z - μ • (1 : Module.End ℂ V)) x = 0 → x = 0 := fun x hx => by
        by_contra hne
        refine hμ (hΛ μ (Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hne⟩))
        rw [Module.End.mem_eigenspace_iff]
        exact sub_eq_zero.1 hx
      have h0 : ∀ k : ℕ, ((z - μ • (1 : Module.End ℂ V)) ^ k) v = 0 → v = 0 := fun k => by
        induction k with
        | zero => exact fun h => h
        | succ k ih =>
          intro h
          rw [pow_succ', Module.End.mul_apply] at h
          exact ih (hinj _ h)
      rw [h0 k hk, map_zero]
  exact LinearMap.ext fun v => LinearMap.mem_ker.1 (key Submodule.mem_top)

/-! ### The primary parts of a functor -/

variable {M : Type w} [Lattice M] [BoundedOrder M] [Fintype M]

/-- `F_μ(m) = ker (z - μ)^r`. -/
def prim (F : ModFunctor.{v} M) (μ : ℂ) (r : ℕ) (m : M) : Submodule ℂ (F.obj m) :=
  LinearMap.ker ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r)

theorem map_shift (F : ModFunctor.{v} M) (μ : ℂ) {m m' : M} (h : m ≤ m') (x : F.obj m) :
    F.map h ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) x) =
      (F.z m' - μ • (1 : Module.End ℂ (F.obj m'))) (F.map h x) := by
  change F.map h (F.z m x - μ • x) = F.z m' (F.map h x) - μ • F.map h x
  rw [map_sub, map_smul, F.map_z]

theorem map_shift_pow (F : ModFunctor.{v} M) (μ : ℂ) {m m' : M} (h : m ≤ m') (r : ℕ) (x : F.obj m) :
    F.map h (((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r) x) =
      ((F.z m' - μ • (1 : Module.End ℂ (F.obj m'))) ^ r) (F.map h x) := by
  exact lin_pow (F.map h) (map_shift F μ h) r x

/-- The functor `F_μ`, on which `z` acts as `z - μ` does on `F`. -/
def primFun (F : ModFunctor.{v} M) (μ : ℂ) (r : ℕ) : ModFunctor.{v} M where
  obj m := ↥(prim F μ r m)
  z m := (F.z m - μ • (1 : Module.End ℂ (F.obj m))).restrict fun x hx => by
    have hx' : ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r) x = 0 := hx
    change ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r) ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) x) = 0
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx', map_zero]
  map {m m'} h := (F.map h).restrict fun x hx => by
    have hx' : ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r) x = 0 := hx
    change ((F.z m' - μ • (1 : Module.End ℂ (F.obj m'))) ^ r) (F.map h x) = 0
    rw [← map_shift_pow, hx', map_zero]
  map_z h x := Subtype.ext (map_shift F μ h x.1)
  map_id m x := Subtype.ext (F.map_id m x.1)
  map_comp h h' x := Subtype.ext (F.map_comp h h' x.1)

theorem primFun_pow (F : ModFunctor.{v} M) (μ : ℂ) (r : ℕ) (m : M) : (primFun F μ r).z m ^ r = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h : (((primFun F μ r).z m ^ r) x).1 = ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r) x.1 :=
    lin_pow (A := (primFun F μ r).obj m) (B := F.obj m) (prim F μ r m).subtype (fun _ => rfl) r x
  exact h.trans x.2

/-- The inclusion `F_μ(m) → F(m)`. -/
def primInc (F : ModFunctor.{v} M) (μ : ℂ) (r : ℕ) (m : M) : (primFun F μ r).obj m →ₗ[ℂ] F.obj m :=
  (prim F μ r m).subtype

theorem primInc_mem (F : ModFunctor.{v} M) (μ : ℂ) (r : ℕ) (m : M) (x : (primFun F μ r).obj m) :
    primInc F μ r m x ∈ prim F μ r m := x.2

theorem primInc_inj (F : ModFunctor.{v} M) (μ : ℂ) (r : ℕ) (m : M) (x : (primFun F μ r).obj m) :
    primInc F μ r m x = 0 ↔ x = 0 := ⟨fun h => Subtype.ext h, fun h => by rw [h, map_zero]⟩

/-! ### The spaces `𝓡_μ` -/

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The output of Theorem 5.3 for `T - μ` and the primary part `F_μ`. -/
structure Dat (F : ModFunctor.{v} M) (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (μ : ℂ) (r : ℕ) where
  /-- The space `𝓡_μ`. -/
  R : Type u
  [instN : NormedAddCommGroup R]
  [instI : InnerProductSpace ℂ R]
  [instC : CompleteSpace R]
  sep : TopologicalSpace.SeparableSpace R
  /-- The inclusion `𝓡_μ → H`. -/
  X : R →L[ℂ] H
  /-- The operator `(T - μ)|_{𝓡_μ}`. -/
  Sh : R →L[ℂ] R
  rg : IsRangeOf X Sh (T - μ • (1 : H →L[ℂ] H)) Hm r
  /-- The map `𝒴_{μ,m} → F(m)`. -/
  th : ∀ m, ↥(funY X (Hm m)) →ₗ[ℂ] F.obj m
  th_mem : ∀ m y, th m y ∈ prim F μ r m
  th_surj : ∀ m, ∀ f ∈ prim F μ r m, ∃ y, th m y = f
  th_ker : ∀ m (y : ↥(funY X (Hm m))), th m y = 0 ↔ (y : R) ∈ funX X (T - μ • (1 : H →L[ℂ] H)) r (Hm m)
  th_z : ∀ m (y : ↥(funY X (Hm m))) (h : Sh y ∈ funY X (Hm m)), th m ⟨Sh y, h⟩ = F.z m (th m y) - μ • th m y
  th_nat : ∀ {m m' : M} (h : m ≤ m') (y : ↥(funY X (Hm m))) (hy : (y : R) ∈ funY X (Hm m')),
    th m' ⟨y, hy⟩ = F.map h (th m y)

attribute [instance] Dat.instN Dat.instI Dat.instC

theorem exists_dat [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {F : ModFunctor.{v} M} {T : H →L[ℂ] H}
    {Hm : M → Submodule ℂ H} (hb : GPBase T Hm) {μ : ℂ} (hgp : InGenPos (T - μ • (1 : H →L[ℂ] H)) Hm)
    (h0 : Subsingleton (F.obj ⊥)) {r : ℕ} (hr : 1 ≤ r) : Nonempty (Dat F T Hm μ r) := by
  have h0' : Subsingleton ((primFun F μ r).obj ⊥) := ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  obtain ⟨R, _, _, _, X', Sh, Φ, hsep, hrg, hΦ⟩ := thm_functor_all H M (primFun F μ r) (T - μ • (1 : H →L[ℂ] H)) Hm r
    (Sev.gpbase_sub_smul hb μ) hgp h0' hr (primFun_pow F μ r)
  let th : ∀ m, ↥(funY X' (Hm m)) →ₗ[ℂ] F.obj m := fun m =>
    primInc F μ r m ∘ₗ (Φ m).toLinearMap ∘ₗ
      ((funX X' (T - μ • (1 : H →L[ℂ] H)) r (Hm m)).submoduleOf (funY X' (Hm m))).mkQ
  have hth : ∀ m (y : ↥(funY X' (Hm m))), th m y =
      primInc F μ r m (Φ m (funCls X' (T - μ • (1 : H →L[ℂ] H)) r (Hm m) y y.2)) := fun _ _ => rfl
  exact ⟨{ R := R
           sep := hsep
           X := X'
           Sh := Sh
           rg := hrg
           th := th
           th_mem := fun m y => primInc_mem F μ r m _
           th_surj := fun m f hf => by
             obtain ⟨c, hc⟩ := (Φ m).surjective ⟨f, hf⟩
             obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ c
             exact ⟨y, congrArg (primInc F μ r m) hc⟩
           th_ker := fun m y => by
             rw [hth, primInc_inj, LinearEquiv.map_eq_zero_iff]
             exact Submodule.Quotient.mk_eq_zero _
           th_z := fun m y h => by
             rw [hth, hth]
             exact congrArg (primInc F μ r m) (hΦ.map_z m y y.2 h)
           th_nat := fun {m m'} h y hy => by
             rw [hth, hth]
             exact congrArg (primInc F μ r m') (hΦ.natural m m' h y y.2 hy) }⟩

/-! ### The intersection `𝓡 = ⋂_μ 𝓡_μ` -/

variable {F : ModFunctor.{v} M} {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H} {r : ℕ} {Λ : Finset ℂ}
  (E : ∀ μ : Λ, Dat F T Hm μ.1 r)

/-- `⊕_μ 𝓡_μ`. -/
abbrev Comp : Type u := PiLp 2 (fun μ : Λ => (E μ).R)

/-- `H ⊕ ⊕_μ 𝓡_μ`. The coordinate in `H` is kept so that the case `Λ = ∅`, that is, `F = 0`, needs no separate
treatment: then `𝓡 = H`. So the square of the norm of `𝓡` is that of the paper plus `‖h‖²`; for `Λ ≠ ∅` the two norms
are equivalent. -/
abbrev Big : Type u := WithLp 2 (H × Comp E)

/-- The coordinate `(h, r) ↦ h`. -/
noncomputable def cH : Big E →L[ℂ] H := WithLp.fstL 2 ℂ H (Comp E)

/-- The coordinate `(h, r) ↦ r_μ`. -/
noncomputable def cR (μ : Λ) : Big E →L[ℂ] (E μ).R :=
  PiLp.proj 2 (fun ν : Λ => (E ν).R) μ ∘L WithLp.sndL 2 ℂ H (Comp E)

/-- `𝓡 = {(h, r) : X_μ r_μ = h for all μ}`. -/
noncomputable def CombR : Submodule ℂ (Big E) :=
  ⨅ μ : Λ, LinearMap.ker ((((E μ).X ∘L cR E μ - cH E : Big E →L[ℂ] H)) : Big E →ₗ[ℂ] H)

lemma mem_combR {p : Big E} : p ∈ CombR E ↔ ∀ μ : Λ, (E μ).X (cR E μ p) = cH E p := by
  simp only [CombR, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero]

lemma isClosed_combR : IsClosed (CombR E : Set (Big E)) := by
  have : (CombR E : Set (Big E)) = ⋂ μ : Λ, ((E μ).X ∘L cR E μ - cH E) ⁻¹' {0} := by
    ext p
    simp only [SetLike.mem_coe, mem_combR, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero]
  rw [this]
  exact isClosed_iInter fun μ => isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

instance completeSpace_combR [CompleteSpace H] : CompleteSpace ↥(CombR E) :=
  (isClosed_combR E).completeSpace_coe

/-- The inclusion `𝓡 → H`. -/
noncomputable def XC : ↥(CombR E) →L[ℂ] H := cH E ∘L (CombR E).subtypeL

/-- The coordinate `𝓡 → 𝓡_μ`. -/
noncomputable def πC (μ : Λ) : ↥(CombR E) →L[ℂ] (E μ).R := cR E μ ∘L (CombR E).subtypeL

lemma X_πC (μ : Λ) (p : ↥(CombR E)) : (E μ).X (πC E μ p) = XC E p := (mem_combR E).1 p.2 μ

lemma combR_ext {p q : ↥(CombR E)} (hH : XC E p = XC E q) : p = q := by
  have hR : ∀ μ, πC E μ p = πC E μ q := fun μ => (E μ).rg.inj (by rw [X_πC, X_πC, hH])
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ H (Comp E)).injective
  refine Prod.ext hH ?_
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun ν : Λ => (E ν).R)).injective
  funext μ
  exact hR μ

lemma XC_injective : Function.Injective (XC E) := fun _ _ h => combR_ext E h

/-- `T ⊕ ⊕_μ T|_{𝓡_μ}` on `H ⊕ ⊕_μ 𝓡_μ`. -/
noncomputable def SBig : Big E →L[ℂ] Big E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H (Comp E)).symm.toContinuousLinearMap ∘L
    ((T ∘L cH E).prod ((PiLp.continuousLinearEquiv 2 ℂ (fun ν : Λ => (E ν).R)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun μ : Λ => ((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) ∘L cR E μ)))

lemma cH_SBig (p : Big E) : cH E (SBig E p) = T (cH E p) := rfl

lemma cR_SBig (μ : Λ) (p : Big E) :
    cR E μ (SBig E p) = ((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) (cR E μ p) := rfl

lemma X_shift (μ : Λ) (x : (E μ).R) :
    (E μ).X (((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) x) = T ((E μ).X x) := by
  have h := congrArg (fun f => f x) (E μ).rg.comm
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    one_apply_eq_self] at h
  simp only [add_apply, smul_apply, one_apply_eq_self, map_add,
    map_smul, h, sub_add_cancel]

lemma SBig_mem {p : Big E} (hp : p ∈ CombR E) : SBig E p ∈ CombR E := by
  rw [mem_combR] at hp ⊢
  intro μ
  rw [cR_SBig, X_shift, hp μ, cH_SBig]

/-- `T|_𝓡`. -/
noncomputable def SC : ↥(CombR E) →L[ℂ] ↥(CombR E) :=
  (SBig E ∘L (CombR E).subtypeL).codRestrict (CombR E) fun p => SBig_mem E p.2

lemma XC_SC (p : ↥(CombR E)) : XC E (SC E p) = T (XC E p) := rfl

/-- An element of `𝓡` from compatible coordinates. -/
noncomputable def mkC (h : H) (x : ∀ μ : Λ, (E μ).R) (hx : ∀ μ, (E μ).X (x μ) = h) : ↥(CombR E) :=
  ⟨WithLp.toLp 2 (h, WithLp.toLp 2 x), (mem_combR E).2 fun μ => hx μ⟩

/-- A bounded map into `𝓡` from compatible bounded maps into `H` and into the `𝓡_ν`. -/
noncomputable def mkCL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A : V →L[ℂ] H)
    (ℓ : ∀ ν : Λ, V →L[ℂ] (E ν).R) (h : ∀ ν v, (E ν).X (ℓ ν v) = A v) : V →L[ℂ] ↥(CombR E) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H (Comp E)).symm.toContinuousLinearMap ∘L
    (A.prod ((PiLp.continuousLinearEquiv 2 ℂ (fun ν : Λ => (E ν).R)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi ℓ))).codRestrict (CombR E) fun v => (mem_combR E).2 fun ν => h ν v

/-! ### The Hilbert space `𝓡` -/

/-- The Hilbert space `𝓡`. -/
def RC : Type u := ↥(CombR E)

noncomputable instance : NormedAddCommGroup (RC E) := inferInstanceAs (NormedAddCommGroup ↥(CombR E))

noncomputable instance : InnerProductSpace ℂ (RC E) := inferInstanceAs (InnerProductSpace ℂ ↥(CombR E))

instance [CompleteSpace H] : CompleteSpace (RC E) := completeSpace_combR E

/-- The inclusion `𝓡 → H`. -/
noncomputable def XR : RC E →L[ℂ] H := XC E

/-- The operator `T|_𝓡`. -/
noncomputable def SR : RC E →L[ℂ] RC E := SC E

/-- The inclusion `𝓡 → 𝓡_μ`. -/
noncomputable def πR (μ : Λ) : RC E →L[ℂ] (E μ).R := πC E μ

/-- An element of `𝓡` from compatible coordinates. -/
noncomputable def mkR (h : H) (x : ∀ μ : Λ, (E μ).R) (hx : ∀ μ, (E μ).X (x μ) = h) : RC E := mkC E h x hx

/-- A bounded map into `𝓡` from compatible bounded maps. -/
noncomputable def mkRL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A : V →L[ℂ] H)
    (ℓ : ∀ ν : Λ, V →L[ℂ] (E ν).R) (h : ∀ ν v, (E ν).X (ℓ ν v) = A v) : V →L[ℂ] RC E := mkCL E A ℓ h

theorem XR_injective : Function.Injective (XR E) := XC_injective E

theorem XR_SR (p : RC E) : XR E (SR E p) = T (XR E p) := rfl

theorem X_πR (μ : Λ) (p : RC E) : (E μ).X (πR E μ p) = XR E p := X_πC E μ p

theorem πR_SR (μ : Λ) (p : RC E) : πR E μ (SR E p) = ((E μ).Sh + μ.1 • (1 : (E μ).R →L[ℂ] (E μ).R)) (πR E μ p) := rfl

theorem πR_mkR (h : H) (x : ∀ μ : Λ, (E μ).R) (hx : ∀ μ, (E μ).X (x μ) = h) (μ : Λ) : πR E μ (mkR E h x hx) = x μ := rfl

theorem XR_mkRL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A : V →L[ℂ] H) (ℓ : ∀ ν : Λ, V →L[ℂ] (E ν).R)
    (h : ∀ ν v, (E ν).X (ℓ ν v) = A v) (v : V) : XR E (mkRL E A ℓ h v) = A v := rfl

theorem separable_RC [TopologicalSpace.SeparableSpace H] : TopologicalSpace.SeparableSpace (RC E) := by
  have : ∀ μ : Λ, TopologicalSpace.SeparableSpace (E μ).R := fun μ => (E μ).sep
  have : TopologicalSpace.SeparableSpace (Comp E) := Functor.separableSpace_piLp
  have : TopologicalSpace.SeparableSpace (Big E) := Functor.separableSpace_withLp_prod
  exact (TopologicalSpace.IsSeparable.of_separableSpace (CombR E : Set (Big E))).separableSpace

end FunSev
end FinInv
