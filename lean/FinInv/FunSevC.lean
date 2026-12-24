import FinInv.FunSevB

/-!
# Theorem 6.1 for every functor: the maps `𝒴_m → F(m)` for the intersection `𝓡`

For the spaces `𝓡_μ` of `FinInv/FunSevB.lean` and `𝓡 = ⋂_μ 𝓡_μ`, let `θ_m y = ∑_μ th_{μ,m} (π_μ y)` for `y ∈ 𝒴_m = 𝓡 ∩
H_m`, where `π_μ : 𝓡 → 𝓡_μ` is the inclusion. Let `Q = ∏_μ (z - μ)^r`, let `G : H → 𝓡` be the bounded operator `Q(T)`,
and let `e_μ` be the polynomials of the Chinese remainder theorem.

* `th_aeval`: `th_{μ,m} (p(T) y) = p(z) th_{μ,m} y` for polynomials `p`. `exists_XX`: if `(z - μ)^r` divides `p`, then
  `p(T) H_m ⊆ 𝒳_{μ,m}`.
* `theta_surj`: `θ_m` is onto. For `f ∈ F(m)` let `th_{μ,m} y_μ = e_μ(z) f`. Then `∑_μ e_μ(T) y_μ` is in `𝒴_m` and is
  mapped to `∑_μ e_μ(z) f = f`.
* `theta_ker`: the kernel of `θ_m` is the closure of `G H_m`. If `θ_m y = 0`, then `π_μ y ∈ 𝒳_{μ,m}` for all `μ`,
  because `e_μ(z) θ_m y = th_{μ,m} (π_μ y)`. The bounded operators `e_μ(T) : 𝓡_μ → 𝓡` map `𝒳_{μ,m}` into the closure of
  `G H_m`, and `y - ∑_μ e_μ(T) y ∈ G H_m`, since `Q` divides `1 - ∑_μ e_μ`.
* `exists_model`: so there is a `Model` for `Q`.
-/

set_option linter.unusedSectionVars false

namespace FinInv
namespace FunSev

open ISP Polynomial

universe u v w

variable {M : Type w} [Lattice M] [BoundedOrder M] [Fintype M] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {F : ModFunctor.{v} M} {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H} {r : ℕ}

section One

variable {μ : ℂ} (E : Dat F T Hm μ r)

/-- `T|_{𝓡_μ} = Sh + μ`. -/
noncomputable def Sf : E.R →L[ℂ] E.R := E.Sh + μ • (1 : E.R →L[ℂ] E.R)

theorem X_Sf (x : E.R) : E.X (Sf E x) = T (E.X x) := by
  have h : E.X (E.Sh x) = T (E.X x) - μ • E.X x := DFunLike.congr_fun E.rg.comm x
  change E.X (E.Sh x + μ • x) = _
  rw [map_add, map_smul, h, sub_add_cancel]

theorem X_aeval (p : ℂ[X]) (x : E.R) : E.X (aeval (Sf E) p x) = aeval T p (E.X x) :=
  Base0.aeval_intertwine E.X (X_Sf E) p x

theorem Y_aeval (hb : GPBase T Hm) {m : M} (p : ℂ[X]) {y : E.R} (hy : y ∈ funY E.X (Hm m)) :
    aeval (Sf E) p y ∈ funY E.X (Hm m) := by
  change E.X (aeval (Sf E) p y) ∈ Hm m
  rw [X_aeval]
  exact Op.aeval_mem (Model.mem_Lat_base hb m).2 p _ hy

/-- `th_m (p(T) y) = p(z) th_m y`. -/
theorem th_aeval (hb : GPBase T Hm) {m : M} (p : ℂ[X]) (y : ↥(funY E.X (Hm m))) :
    E.th m ⟨aeval (Sf E) p y, Y_aeval E hb p y.2⟩ = aeval (F.z m) p (E.th m y) := by
  have hSf : ∀ x ∈ funY E.X (Hm m), Sf E x ∈ funY E.X (Hm m) := fun x hx => by
    change E.X (Sf E x) ∈ Hm m
    rw [X_Sf]
    exact (Model.mem_Lat_base hb m).2 _ hx
  let s : Module.End ℂ ↥(funY E.X (Hm m)) := (Sf E : E.R →ₗ[ℂ] E.R).restrict hSf
  have h1 : ∀ x, E.th m (s x) = F.z m (E.th m x) := fun x => by
    have hSh : E.Sh x ∈ funY E.X (Hm m) := by
      have h2 := (funY E.X (Hm m)).sub_mem (hSf x x.2) ((funY E.X (Hm m)).smul_mem μ x.2)
      have h3 : Sf E x - μ • (x : E.R) = E.Sh x := add_sub_cancel_right _ _
      rwa [h3] at h2
    have h4 : s x = ⟨E.Sh x, hSh⟩ + μ • x := rfl
    rw [h4, map_add, map_smul, E.th_z m x hSh, sub_add_cancel]
  have h2 : ∀ x : ↥(funY E.X (Hm m)), ((aeval s p x : ↥(funY E.X (Hm m))) : E.R) = aeval (Sf E) p x := fun x => by
    have hpow : ∀ (k : ℕ) (x : ↥(funY E.X (Hm m))), (((s ^ k) x : ↥(funY E.X (Hm m))) : E.R) = (Sf E ^ k) x := by
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply]
        change Sf E ((s ^ k) x : ↥(funY E.X (Hm m))) = Sf E ((Sf E ^ k) x)
        rw [ih]
    rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, smul_apply, Submodule.coe_smul, hpow]
  have h3 : (⟨aeval (Sf E) p y, Y_aeval E hb p y.2⟩ : ↥(funY E.X (Hm m))) = aeval s p y := Subtype.ext (h2 y).symm
  rw [h3]
  exact lin_aeval (E.th m) h1 p y

theorem aeval_shift_pow (r : ℕ) : aeval T ((X - C μ) ^ r) = (T - μ • (1 : H →L[ℂ] H)) ^ r := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- If `(z - μ)^r` divides `p`, then `p(T) h ∈ 𝒳_{μ,m}` for `h ∈ H_m`. -/
theorem exists_XX (hb : GPBase T Hm) {m : M} {p : ℂ[X]} (hp : (X - C μ) ^ r ∣ p) {h : H} (hh : h ∈ Hm m) :
    ∃ u ∈ funX E.X (T - μ • (1 : H →L[ℂ] H)) r (Hm m), E.X u = aeval T p h := by
  obtain ⟨q, rfl⟩ := hp
  have h1 : aeval T ((X - C μ) ^ r * q) h = ((T - μ • (1 : H →L[ℂ] H)) ^ r) (aeval T q h) := by
    rw [map_mul, aeval_shift_pow]
    rfl
  obtain ⟨u, hu⟩ := E.rg.range_le ⟨aeval T q h, rfl⟩
  have hu' : E.X u = ((T - μ • (1 : H →L[ℂ] H)) ^ r) (aeval T q h) := hu
  refine ⟨u, Submodule.le_topologicalClosure _ ⟨aeval T q h, ?_, hu'.symm⟩, by rw [h1, hu']⟩
  exact Op.aeval_mem (Model.mem_Lat_base hb m).2 q h hh

theorem X_range {p : ℂ[X]} (hp : (X - C μ) ^ r ∣ p) (h : H) : ∃ u, E.X u = aeval T p h := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨u, hu⟩ := E.rg.range_le ⟨aeval T q h, rfl⟩
  refine ⟨u, ?_⟩
  rw [map_mul, aeval_shift_pow]
  exact hu

/-- An element of the primary part is fixed by `p(z)` if `(z - μ)^r` divides `p - 1`. -/
theorem prim_fix {m : M} {p : ℂ[X]} (hp : (X - C μ) ^ r ∣ p - 1) {f : F.obj m} (hf : f ∈ prim F μ r m) :
    aeval (F.z m) p f = f := by
  obtain ⟨q, hq⟩ := hp
  have h1 : p = q * (X - C μ) ^ r + 1 := by linear_combination hq
  have hf' : ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r) f = 0 := hf
  rw [h1, map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, aeval_lin_pow, hf', map_zero, zero_add]
  rfl

theorem prim_kill {m : M} {p : ℂ[X]} (hp : (X - C μ) ^ r ∣ p) {f : F.obj m} (hf : f ∈ prim F μ r m) :
    aeval (F.z m) p f = 0 := by
  obtain ⟨q, rfl⟩ := hp
  have hf' : ((F.z m - μ • (1 : Module.End ℂ (F.obj m))) ^ r) f = 0 := hf
  rw [mul_comm, map_mul, Module.End.mul_apply, aeval_lin_pow, hf', map_zero]

end One

section Comb

variable {Λ : Finset ℂ} (E : ∀ μ : Λ, Dat F T Hm μ.1 r)

/-- `π_μ : 𝒴_m → 𝒴_{μ,m}`. -/
noncomputable def pres (m : M) (μ : Λ) : ↥(funY (XR E) (Hm m)) →ₗ[ℂ] ↥(funY (E μ).X (Hm m)) :=
  (πR E μ : RC E →ₗ[ℂ] (E μ).R).restrict fun y hy => by
    change (E μ).X (πR E μ y) ∈ Hm m
    rw [X_πR]
    exact hy

/-- `θ_m : 𝒴_m → F(m)`. -/
noncomputable def theta (m : M) : ↥(funY (XR E) (Hm m)) →ₗ[ℂ] F.obj m := ∑ μ, (E μ).th m ∘ₗ pres E m μ

theorem theta_apply (m : M) (y : ↥(funY (XR E) (Hm m))) : theta E m y = ∑ μ, (E μ).th m (pres E m μ y) := by
  rw [theta, LinearMap.sum_apply]
  rfl

theorem theta_z (hb : GPBase T Hm) (m : M) (y : ↥(funY (XR E) (Hm m))) (h : SR E y ∈ funY (XR E) (Hm m)) :
    theta E m ⟨SR E y, h⟩ = F.z m (theta E m y) := by
  rw [theta_apply, theta_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : (E μ).th m ⟨_, Y_aeval (E μ) hb X (pres E m μ y).2⟩ = F.z m ((E μ).th m (pres E m μ y)) := by
    rw [th_aeval (E μ) hb, aeval_X]
  refine (congrArg _ (Subtype.ext ?_)).trans h1
  change πR E μ (SR E y) = aeval (Sf (E μ)) X (πR E μ y)
  rw [aeval_X, πR_SR]
  rfl

theorem theta_nat {m m' : M} (h : m ≤ m') (y : ↥(funY (XR E) (Hm m))) (hy : (y : RC E) ∈ funY (XR E) (Hm m')) :
    theta E m' ⟨y, hy⟩ = F.map h (theta E m y) := by
  rw [theta_apply, theta_apply, map_sum]
  exact Finset.sum_congr rfl fun μ _ => (E μ).th_nat h (pres E m μ y) (pres E m' μ ⟨y, hy⟩).2

variable {e : Λ → ℂ[X]} (he : CRT Λ r e) (hQ : ∀ m, aeval (F.z m) (QL Λ r) = 0)
include he

/-- `e_ν(z) θ_m y = th_{ν,m} (π_ν y)`. -/
theorem e_theta (m : M) (y : ↥(funY (XR E) (Hm m))) (ν : Λ) :
    aeval (F.z m) (e ν) (theta E m y) = (E ν).th m (pres E m ν y) := by
  rw [theta_apply, map_sum]
  refine (Finset.sum_eq_single ν (fun μ _ hμ => ?_) fun h => absurd (Finset.mem_univ ν) h).trans ?_
  · exact prim_kill (he.1 ν μ hμ) ((E μ).th_mem m _)
  · exact prim_fix (he.2 ν) ((E ν).th_mem m _)

include hQ in
theorem theta_surj (hb : GPBase T Hm) (m : M) : Function.Surjective (theta E m) := by
  classical
  intro f
  -- the components of `f`
  have hf : ∀ ν : Λ, aeval (F.z m) (e ν) f ∈ prim F ν.1 r m := fun ν => by
    change ((F.z m - ν.1 • (1 : Module.End ℂ (F.obj m))) ^ r) (aeval (F.z m) (e ν) f) = 0
    rw [← aeval_lin_pow, ← Module.End.mul_apply, ← map_mul, mul_comm]
    obtain ⟨q, hq⟩ := he.mul ν
    rw [hq, map_mul, hQ m, zero_mul]
    rfl
  choose y hy using fun ν : Λ => (E ν).th_surj m _ (hf ν)
  have hXy : ∀ ν, (E ν).X (y ν) ∈ Hm m := fun ν => (y ν).2
  let h : H := ∑ μ, aeval T (e μ) ((E μ).X (y μ))
  have hh : h ∈ Hm m := Submodule.sum_mem _ fun μ _ => Op.aeval_mem (Model.mem_Lat_base hb m).2 _ _ (hXy μ)
  -- the components of the sum
  have hx : ∀ ν : Λ, ∃ x : ↥(funY (E ν).X (Hm m)), (E ν).X x = h ∧ (E ν).th m x = aeval (F.z m) (e ν) f := fun ν => by
    have h1 : ∀ μ : Λ, ∃ x : ↥(funY (E ν).X (Hm m)), (E ν).X x = aeval T (e μ) ((E μ).X (y μ)) ∧
        (E ν).th m x = if μ = ν then aeval (F.z m) (e ν) f else 0 := fun μ => by
      by_cases hμ : μ = ν
      · subst hμ
        refine ⟨⟨_, Y_aeval (E μ) hb (e μ) (y μ).2⟩, X_aeval (E μ) (e μ) _, ?_⟩
        rw [th_aeval (E μ) hb, hy, ite_eq_left rfl]
        exact prim_fix (he.2 μ) (hf μ)
      · obtain ⟨u, hu, hu'⟩ := exists_XX (E ν) hb (he.1 μ ν (Ne.symm hμ)) (hXy μ)
        refine ⟨⟨u, (E ν).rg.funX_le m hu⟩, hu', ?_⟩
        rw [ite_eq_right hμ]
        exact ((E ν).th_ker m _).2 hu
    choose x hx1 hx2 using h1
    refine ⟨∑ μ, x μ, ?_, ?_⟩
    · rw [Submodule.coe_sum, map_sum]
      exact Finset.sum_congr rfl fun μ _ => hx1 μ
    · rw [map_sum, Finset.sum_congr rfl fun μ _ => hx2 μ, Finset.sum_ite_eq' Finset.univ ν,
        ite_eq_left (Finset.mem_univ ν)]
  choose x hx1 hx2 using hx
  refine ⟨⟨mkR E h (fun ν => x ν) hx1, hh⟩, ?_⟩
  rw [theta_apply]
  have h2 : ∀ ν, pres E m ν ⟨mkR E h (fun ν => x ν) hx1, hh⟩ = x ν := fun ν => Subtype.ext (πR_mkR E h _ hx1 ν)
  rw [Finset.sum_congr rfl fun ν _ => (congrArg _ (h2 ν)).trans (hx2 ν)]
  -- `∑ e_ν(z) f = f`
  obtain ⟨q, hq⟩ := he.one_sub
  have h3 : aeval (F.z m) (∑ ν, e ν) f = f := by
    have h4 : (∑ ν, e ν) = 1 - QL Λ r * q := by rw [← hq, sub_sub_cancel]
    rw [h4, map_sub, map_one, map_mul, hQ m, zero_mul, sub_zero]
    rfl
  rw [map_sum, LinearMap.sum_apply] at h3
  exact h3

variable [CompleteSpace H]

omit he in
/-- The bounded operator `Q(T) : H → 𝓡`. -/
theorem exists_G : ∃ G : H →L[ℂ] RC E, ∀ h, XR E (G h) = aeval T (QL Λ r) h := by
  have h1 : ∀ ν : Λ, ∃ ℓ : H →L[ℂ] (E ν).R, ∀ h, (E ν).X (ℓ h) = aeval T (QL Λ r) h := fun ν =>
    Op.exists_lift (E ν).X (E ν).rg.inj _ fun h => X_range (E ν) (dvd_QL ν) h
  choose ℓ hℓ using h1
  exact ⟨mkRL E (aeval T (QL Λ r)) ℓ hℓ, XR_mkRL E _ ℓ hℓ⟩

/-- The bounded operator `e_μ(T) : 𝓡_μ → 𝓡`. -/
theorem exists_gam (μ : Λ) : ∃ g : (E μ).R →L[ℂ] RC E, ∀ x, XR E (g x) = aeval T (e μ) ((E μ).X x) := by
  have h1 : ∀ ν : Λ, ∃ ℓ : (E μ).R →L[ℂ] (E ν).R, ∀ x,
      (E ν).X (ℓ x) = ((aeval T (e μ) : H →L[ℂ] H) ∘L (E μ).X) x := fun ν =>
    Op.exists_lift (E ν).X (E ν).rg.inj _ fun x => by
      by_cases h : ν = μ
      · subst h
        exact ⟨aeval (Sf (E ν)) (e ν) x, X_aeval (E ν) (e ν) x⟩
      · exact X_range (E ν) (he.1 μ ν h) _
  choose ℓ hℓ using h1
  exact ⟨mkRL E _ ℓ hℓ, XR_mkRL E _ ℓ hℓ⟩

theorem theta_ker (hb : GPBase T Hm) {G : H →L[ℂ] RC E} (hG : ∀ h, XR E (G h) = aeval T (QL Λ r) h) (m : M)
    (y : ↥(funY (XR E) (Hm m))) :
    theta E m y = 0 ↔ (y : RC E) ∈ ((Hm m).map (G : H →ₗ[ℂ] RC E)).topologicalClosure := by
  set K := ((Hm m).map (G : H →ₗ[ℂ] RC E)).topologicalClosure with hK
  have hKc : IsClosed (K : Set (RC E)) := Submodule.isClosed_topologicalClosure _
  constructor
  · intro h0
    -- the components are in `𝒳_{μ,m}`
    have h1 : ∀ ν : Λ, πR E ν y ∈ funX (E ν).X (T - ν.1 • (1 : H →L[ℂ] H)) r (Hm m) := fun ν => by
      have h2 := e_theta E he m y ν
      rw [h0, map_zero] at h2
      exact ((E ν).th_ker m _).1 h2.symm
    -- `e_ν(T) π_ν y ∈ K`
    have h2 : ∀ ν : Λ, aeval (SR E) (e ν) (y : RC E) ∈ K := fun ν => by
      obtain ⟨g, hg⟩ := exists_gam E he ν
      have h3 : aeval (SR E) (e ν) (y : RC E) = g (πR E ν y) := XR_injective E (by
        rw [hg, X_πR]
        exact Base0.aeval_intertwine (XR E) (XR_SR E) (e ν) _)
      rw [h3]
      have h4 : funX (E ν).X (T - ν.1 • (1 : H →L[ℂ] H)) r (Hm m) ≤ K.comap (g : (E ν).R →ₗ[ℂ] RC E) := by
        refine Submodule.topologicalClosure_minimal _ ?_ (hKc.preimage g.continuous)
        rintro w ⟨h, hh, hw⟩
        have hw' : ((T - ν.1 • (1 : H →L[ℂ] H)) ^ r) h = (E ν).X w := hw
        obtain ⟨q, hq⟩ := he.mul ν
        have h5 : g w = G (aeval T q h) := XR_injective E (by
          rw [hg, hG, ← hw', ← aeval_shift_pow, ← mul_apply_eq_comp, ← map_mul, hq, ← mul_apply_eq_comp, ← map_mul])
        change g w ∈ K
        rw [h5]
        exact Submodule.le_topologicalClosure _ ⟨_, Op.aeval_mem (Model.mem_Lat_base hb m).2 q h hh, rfl⟩
      exact h4 (h1 ν)
    -- `y - ∑ e_ν(T) y ∈ G H_m`
    obtain ⟨q, hq⟩ := he.one_sub
    have h3 : (y : RC E) = G (aeval T q (XR E y)) + ∑ ν, aeval (SR E) (e ν) (y : RC E) := by
      refine XR_injective E ?_
      have h4 : aeval T (1 - ∑ ν, e ν) (XR E y) = aeval T (QL Λ r) (aeval T q (XR E y)) := by
        rw [hq, map_mul]
        rfl
      rw [map_add, hG, ← h4, map_sum, map_sub, map_one, map_sum, sub_apply, sum_apply]
      have h5 : ∀ ν, XR E (aeval (SR E) (e ν) (y : RC E)) = aeval T (e ν) (XR E y) := fun ν =>
        Base0.aeval_intertwine (XR E) (XR_SR E) (e ν) _
      rw [Finset.sum_congr rfl fun ν _ => h5 ν]
      exact (sub_add_cancel _ _).symm
    rw [h3]
    refine K.add_mem (Submodule.le_topologicalClosure _ ⟨_, ?_, rfl⟩) (Submodule.sum_mem _ fun ν _ => h2 ν)
    exact Op.aeval_mem (Model.mem_Lat_base hb m).2 q _ y.2
  · intro hy
    rw [theta_apply]
    refine Finset.sum_eq_zero fun ν _ => ((E ν).th_ker m _).2 ?_
    have h1 : K ≤ (funX (E ν).X (T - ν.1 • (1 : H →L[ℂ] H)) r (Hm m)).comap
        (πR E ν : RC E →ₗ[ℂ] (E ν).R) := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((Submodule.isClosed_topologicalClosure _).preimage (πR E ν).continuous)
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨u, hu, hu'⟩ := exists_XX (E ν) hb (dvd_QL ν) hh
      have h2 : πR E ν (G h) = u := (E ν).rg.inj (by rw [X_πR, hG, hu'])
      change πR E ν (G h) ∈ funX (E ν).X (T - ν.1 • (1 : H →L[ℂ] H)) r (Hm m)
      rw [h2]
      exact hu
    exact h1 hy

include E hQ in
/-- The model for `Q = ∏_{μ ∈ Λ} (z - μ)^r`. -/
theorem exists_model [TopologicalSpace.SeparableSpace H] (hb : GPBase T Hm) : Nonempty (Model F T Hm (QL Λ r)) := by
  obtain ⟨G, hG⟩ := exists_G E
  exact ⟨{ R := RC E
           sep := separable_RC E
           X := XR E
           S := SR E
           G := G
           inj := XR_injective E
           comm := XR_SR E
           X_G := hG
           θ := theta E
           surj := theta_surj E he hQ hb
           ker := theta_ker E he hb hG
           z := theta_z E hb
           nat := fun {_ _} h y hy => theta_nat E h y hy }⟩

end Comb

end FunSev
end FinInv
