import ISP.FunctorBase

/-!
# Theorem 9.8 (`thm:functor`), Step 1: the module `V`, the map `ι`, and `eq:Gen`, `eq:Tiota`

The paper's `r ≥ 1` is `n + 1` here. `V = Vsp p n` has the orthonormal basis `z^a X_i` (`i < p`, `a ≤ n`), encoded as
`EuclideanSpace ℂ (Fin p × Fin (n + 1))`; `zop` is the action of `z`; `Vm c m` is `V_m`, spanned by the `z^a X_i`
with `c_i ≤ m`. For vectors `x_i` (`x : ℕ → H`), `iota T x` is `ι : z^a X_i ↦ T^a x_i`, `uop x` is
`u : z^n X_i ↦ x_i`, `z^a X_i ↦ 0` (`a < n`), and `ua T x a` is `u_a`.

* `T_iota`: `T ι(s) = ι(z s) + B u(s)` with `B = T^{n+1}`; `Tiota` (`eq:Tiota`): `T^a ι(s) = ι(z^a s) + B u_a(s)`.
* `gen` (`eq:Gen`): if the `x_i` are chosen as in Step 1 (`exists_gens`), then `ι(s) ∈ B H + H_m` implies `s ∈ V_m`.
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace

theorem clmMulApply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) (v : E) :
    (A * B) v = A (B v) := rfl

/-- `V` (Step 1): orthonormal basis `z^a X_i`, `i < p`, `a ≤ n` (the paper's `r` is `n + 1`). -/
abbrev Vsp (p n : ℕ) : Type := EuclideanSpace ℂ (Fin p × Fin (n + 1))

section V

variable {p n : ℕ}

/-- `z` on `V`: `z (z^a X_i) = z^{a+1} X_i` for `a < n`, and `z (z^n X_i) = 0`. In coordinates,
`(z s)_{i,0} = 0` and `(z s)_{i,a+1} = s_{i,a}`. -/
noncomputable def zop (p n : ℕ) : Vsp p n →L[ℂ] Vsp p n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => WithLp.toLp 2 fun ia : Fin p × Fin (n + 1) =>
        Fin.cases (0 : ℂ) (fun a : Fin n => s (ia.1, a.castSucc)) ia.2
      map_add' := fun s t => by
        ext ⟨i, a⟩
        cases a using Fin.cases <;> simp
      map_smul' := fun c s => by
        ext ⟨i, a⟩
        cases a using Fin.cases <;> simp }

@[simp] theorem zop_apply_zero (s : Vsp p n) (i : Fin p) : zop p n s (i, 0) = 0 := by
  simp [zop]

@[simp] theorem zop_apply_succ (s : Vsp p n) (i : Fin p) (a : Fin n) :
    zop p n s (i, a.succ) = s (i, a.castSucc) := by
  simp [zop]

/-- Lowering the degree: `(lower s)_{i,a} = s_{i,a+1}` for `a < n`, and `(lower s)_{i,n} = 0`. -/
noncomputable def lower (p n : ℕ) : Vsp p n →L[ℂ] Vsp p n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => WithLp.toLp 2 fun ia : Fin p × Fin (n + 1) =>
        Fin.lastCases (0 : ℂ) (fun a : Fin n => s (ia.1, a.succ)) ia.2
      map_add' := fun s t => by
        ext ⟨i, a⟩
        cases a using Fin.lastCases <;> simp
      map_smul' := fun c s => by
        ext ⟨i, a⟩
        cases a using Fin.lastCases <;> simp }

@[simp] theorem lower_apply_last (s : Vsp p n) (i : Fin p) : lower p n s (i, Fin.last n) = 0 := by
  simp [lower]

@[simp] theorem lower_apply_castSucc (s : Vsp p n) (i : Fin p) (a : Fin n) :
    lower p n s (i, a.castSucc) = s (i, a.succ) := by
  simp [lower]

/-- The degree-`0` part of `s`. -/
noncomputable def deg0 (p n : ℕ) : Vsp p n →L[ℂ] Vsp p n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => WithLp.toLp 2 fun ia : Fin p × Fin (n + 1) =>
        Fin.cases (s (ia.1, 0)) (fun _ : Fin n => (0 : ℂ)) ia.2
      map_add' := fun s t => by
        ext ⟨i, a⟩
        cases a using Fin.cases <;> simp
      map_smul' := fun c s => by
        ext ⟨i, a⟩
        cases a using Fin.cases <;> simp }

@[simp] theorem deg0_apply_zero (s : Vsp p n) (i : Fin p) : deg0 p n s (i, 0) = s (i, 0) := by
  simp [deg0]

@[simp] theorem deg0_apply_succ (s : Vsp p n) (i : Fin p) (a : Fin n) : deg0 p n s (i, a.succ) = 0 := by
  simp [deg0]

/-- `s = s_0 + z (lower s)`. -/
theorem eq_deg0_add_zop_lower (s : Vsp p n) : s = deg0 p n s + zop p n (lower p n s) := by
  ext ⟨i, a⟩
  cases a using Fin.cases with
  | zero => simp
  | succ b => simp

/-- `V_m`: spanned by the `z^a X_i` with `c_i ≤ m`. -/
def Vm {M : Type*} [LE M] (c : Fin p → M) (m : M) : Submodule ℂ (Vsp p n) where
  carrier := {s | ∀ i a, ¬ c i ≤ m → s (i, a) = 0}
  add_mem' := fun {s t} hs ht i a h => by simp [hs i a h, ht i a h]
  zero_mem' := fun i a _ => by simp
  smul_mem' := fun c' s hs i a h => by simp [hs i a h]

theorem mem_Vm {M : Type*} [LE M] {c : Fin p → M} {m : M} {s : Vsp p n} :
    s ∈ (Vm c m : Submodule ℂ (Vsp p n)) ↔ ∀ i a, ¬ c i ≤ m → s (i, a) = 0 := Iff.rfl

theorem Vm_mono {M : Type*} [Preorder M] (c : Fin p → M) {m m' : M} (h : m ≤ m') :
    (Vm c m : Submodule ℂ (Vsp p n)) ≤ Vm c m' :=
  fun _ hs i a hi => hs i a fun hc => hi (hc.trans h)

theorem zop_mem_Vm {M : Type*} [LE M] {c : Fin p → M} {m : M} {s : Vsp p n} (hs : s ∈ Vm c m) :
    zop p n s ∈ Vm c m := by
  intro i a hi
  cases a using Fin.cases with
  | zero => simp
  | succ b => simp [hs i _ hi]

theorem zop_pow_mem_Vm {M : Type*} [LE M] {c : Fin p → M} {m : M} {s : Vsp p n} (hs : s ∈ Vm c m) (a : ℕ) :
    (zop p n ^ a) s ∈ Vm c m := by
  induction a with
  | zero => simpa using hs
  | succ a ih => rw [pow_succ', clmMulApply]; exact zop_mem_Vm ih

theorem lower_mem_Vm {M : Type*} [LE M] {c : Fin p → M} {m : M} {s : Vsp p n} (hs : s ∈ Vm c m) :
    lower p n s ∈ Vm c m := by
  intro i a hi
  cases a using Fin.lastCases with
  | last => simp
  | cast b => simp [hs i _ hi]

theorem deg0_mem_Vm_iff {M : Type*} [LE M] {c : Fin p → M} {m : M} {s : Vsp p n} :
    deg0 p n s ∈ Vm c m ↔ ∀ i, ¬ c i ≤ m → s (i, 0) = 0 := by
  constructor
  · intro h i hi
    simpa using h i 0 hi
  · intro h i a hi
    cases a using Fin.cases with
    | zero => simp [h i hi]
    | succ b => simp

end V

section Iota

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {p n : ℕ}

/-- `ι : V → H`, `z^a X_i ↦ T^a x_i`. -/
noncomputable def iota (T : H →L[ℂ] H) (x : ℕ → H) : Vsp p n →L[ℂ] H :=
  ∑ ia : Fin p × Fin (n + 1), (EuclideanSpace.proj ia).smulRight ((T ^ (ia.2 : ℕ)) (x ia.1))

theorem iota_apply (T : H →L[ℂ] H) (x : ℕ → H) (s : Vsp p n) :
    iota T x s = ∑ ia : Fin p × Fin (n + 1), s ia • (T ^ (ia.2 : ℕ)) (x ia.1) := by
  simp [iota]

/-- `u : V → H`, `z^n X_i ↦ x_i` and `z^a X_i ↦ 0` for `a < n`. -/
noncomputable def uop (x : ℕ → H) : Vsp p n →L[ℂ] H :=
  ∑ i : Fin p, (EuclideanSpace.proj (i, Fin.last n)).smulRight (x i)

theorem uop_apply (x : ℕ → H) (s : Vsp p n) : uop x s = ∑ i : Fin p, s (i, Fin.last n) • x i := by
  simp [uop]

/-- `T ι(s) = ι(z s) + B u(s)`, `B = T^{n+1}`. -/
theorem T_iota (T : H →L[ℂ] H) (x : ℕ → H) (s : Vsp p n) :
    T (iota T x s) = iota T x (zop p n s) + (T ^ (n + 1)) (uop x s) := by
  simp only [iota_apply, uop_apply, Fintype.sum_prod_type, map_sum, map_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [zop_apply_zero, zop_apply_succ, zero_smul, zero_add, Fin.val_castSucc, Fin.val_succ,
    Fin.val_last, ← clmMulApply, ← pow_succ']

/-- `ι(z s) = T ι(s) - B u(s)`. -/
theorem iota_zop (T : H →L[ℂ] H) (x : ℕ → H) (s : Vsp p n) :
    iota T x (zop p n s) = T (iota T x s) - (T ^ (n + 1)) (uop x s) := by
  rw [T_iota]; abel

/-- `ι(s_0) = Σ_i s_{i,0} x_i`. -/
theorem iota_deg0 (T : H →L[ℂ] H) (x : ℕ → H) (s : Vsp p n) :
    iota T x (deg0 p n s) = ∑ i : Fin p, s (i, 0) • x i := by
  simp only [iota_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp

/-- `u(lower s) = 0`. -/
theorem uop_lower (x : ℕ → H) (s : Vsp p n) : uop x (lower p n s) = 0 := by
  simp [uop_apply]

/-- `u_a`: `u_0 = 0`, `u_{a+1}(s) = T u_a(s) + u(z^a s)`. -/
noncomputable def ua (T : H →L[ℂ] H) (x : ℕ → H) : ℕ → (Vsp p n →L[ℂ] H)
  | 0 => 0
  | a + 1 => T ∘L ua T x a + uop x ∘L (zop p n ^ a)

/-- **`eq:Tiota`**: `T^a ι(s) = ι(z^a s) + B u_a(s)`. -/
theorem Tiota (T : H →L[ℂ] H) (x : ℕ → H) (s : Vsp p n) (a : ℕ) :
    (T ^ a) (iota T x s) = iota T x ((zop p n ^ a) s) + (T ^ (n + 1)) (ua T x a s) := by
  induction a with
  | zero => simp [ua]
  | succ a ih =>
    have hc : ∀ y, (T ^ (n + 1)) (T y) = T ((T ^ (n + 1)) y) := fun y => by
      rw [← clmMulApply (T ^ (n + 1)) T, ← clmMulApply T (T ^ (n + 1)),
        ← pow_succ, ← pow_succ']
    rw [pow_succ', clmMulApply, ih, map_add, T_iota, pow_succ' (zop p n),
      clmMulApply]
    simp only [ua, add_apply, ContinuousLinearMap.comp_apply, map_add, hc]
    abel

/-- A `T`-invariant subspace is `T^a`-invariant. -/
theorem pow_mem_of_inv {T : H →L[ℂ] H} {K : Submodule ℂ H} (hK : ∀ y ∈ K, T y ∈ K) (a : ℕ) {y : H}
    (hy : y ∈ K) : (T ^ a) y ∈ K := by
  induction a with
  | zero => simpa using hy
  | succ a ih => rw [pow_succ', clmMulApply]; exact hK _ ih

variable {M : Type*} [Lattice M] [BoundedOrder M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

theorem iota_mem (S : GPBase T Hm) {c : Fin p → M} {x : ℕ → H} (hx : ∀ i : Fin p, x i ∈ Hm (c i)) {m : M}
    {s : Vsp p n} (hs : s ∈ Vm c m) : iota T x s ∈ Hm m := by
  rw [iota_apply]
  refine Submodule.sum_mem _ fun ia _ => ?_
  by_cases hc : c ia.1 ≤ m
  · exact (Hm m).smul_mem _ ((GenPos.le_iff S _ _).mpr hc
      (pow_mem_of_inv (GenPos.mem_lat S _).2 _ (hx ia.1)))
  · rw [show s ia = 0 from hs ia.1 ia.2 hc, zero_smul]
    exact (Hm m).zero_mem

theorem uop_mem (S : GPBase T Hm) {c : Fin p → M} {x : ℕ → H} (hx : ∀ i : Fin p, x i ∈ Hm (c i)) {m : M}
    {s : Vsp p n} (hs : s ∈ Vm c m) : uop x s ∈ Hm m := by
  rw [uop_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hc : c i ≤ m
  · exact (Hm m).smul_mem _ ((GenPos.le_iff S _ _).mpr hc (hx i))
  · rw [show s (i, Fin.last n) = 0 from hs i _ hc, zero_smul]
    exact (Hm m).zero_mem

/-- `u_a(s) ∈ H_m` for `s ∈ V_m`. -/
theorem ua_mem (S : GPBase T Hm) {c : Fin p → M} {x : ℕ → H} (hx : ∀ i : Fin p, x i ∈ Hm (c i)) {m : M}
    {s : Vsp p n} (hs : s ∈ Vm c m) (a : ℕ) : ua T x a s ∈ Hm m := by
  induction a with
  | zero => simp [ua]
  | succ a ih =>
    simp only [ua, add_apply, ContinuousLinearMap.comp_apply]
    exact (Hm m).add_mem ((GenPos.mem_lat S m).2 _ ih) (uop_mem S hx (zop_pow_mem_Vm hs a))

/-- The index map `ℕ → M` extending `c : Fin p → M` by `⊥`. -/
def cext (c : Fin p → M) : ℕ → M := fun k => if h : k < p then c ⟨k, h⟩ else ⊥

theorem cext_fin (c : Fin p → M) (i : Fin p) : cext c i = c i := by
  simp [cext, i.isLt]

/-- The choice of Step 1 (`exists_gens` for `cext c`). -/
def IsGens (T : H →L[ℂ] H) (Hm : M → Submodule ℂ H) (c : Fin p → M) (x : ℕ → H) : Prop :=
  ∀ i, x i ∈ Hm (cext c i) ∧ ∀ m, ¬ cext c i ≤ m →
    x i ∉ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm m ⊔ Submodule.span ℂ (x '' Set.Iio i)

theorem IsGens.mem {c : Fin p → M} {x : ℕ → H} (hx : IsGens T Hm c x) (i : Fin p) : x i ∈ Hm (c i) := by
  have := (hx i).1
  rwa [cext_fin] at this

/-- The degree-`0` case of `eq:Gen`: if `Σ_i β_i x_i ∈ T H + H_m`, then `β_i = 0` whenever `c_i ≰ m`. -/
theorem gen_zero (S : GPBase T Hm) {c : Fin p → M} {x : ℕ → H} (hx : IsGens T Hm c x) {m : M}
    (β : Fin p → ℂ) (hβ : ∑ i, β i • x i ∈ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm m) :
    ∀ i, ¬ c i ≤ m → β i = 0 := by
  classical
  by_contra hne
  push Not at hne
  set Sset := Finset.univ.filter (fun i : Fin p => ¬ c i ≤ m ∧ β i ≠ 0)
  have hS : Sset.Nonempty := by
    obtain ⟨i, hi, hb⟩ := hne
    exact ⟨i, by simp [Sset, hi, hb]⟩
  set i₀ := Sset.max' hS
  have hi₀ : ¬ c i₀ ≤ m ∧ β i₀ ≠ 0 := by
    have := Sset.max'_mem hS
    simpa [Sset] using this
  set A := LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm m ⊔ Submodule.span ℂ (x '' Set.Iio (i₀ : ℕ))
  have hrest : ∑ i ∈ Finset.univ.erase i₀, β i • x i ∈ A := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hne' : i ≠ i₀ := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hlt, rfl⟩))
    · have hnot : i ∉ Sset := fun hmem => absurd (Sset.le_max' i hmem) (not_le.mpr hgt)
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hnot
      rcases hnot with hc | hb
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right
          ((GenPos.le_iff S _ _).mpr hc (hx.mem i))))
      · rw [hb, zero_smul]; exact A.zero_mem
  have hsum : β i₀ • x i₀ ∈ A := by
    have e : β i₀ • x i₀ = ∑ i, β i • x i - ∑ i ∈ Finset.univ.erase i₀, β i • x i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; abel
    rw [e]
    exact A.sub_mem (Submodule.mem_sup_left hβ) hrest
  have hx₀ : x i₀ ∈ A := by
    have := A.smul_mem (β i₀)⁻¹ hsum
    rwa [smul_smul, inv_mul_cancel₀ hi₀.2, one_smul] at this
  have hc₀ : ¬ cext c i₀ ≤ m := by rw [cext_fin]; exact hi₀.1
  exact (hx i₀).2 m hc₀ hx₀

/-- **`eq:Gen`**, with `B = T^{n+1}`: if `ι(s) ∈ B H + H_m`, then `s ∈ V_m`. -/
theorem gen [Finite M] (S : GPBase T Hm) {c : Fin p → M} {x : ℕ → H} (hx : IsGens T Hm c x) {m : M}
    {s : Vsp p n}
    (hs : iota T x s ∈ LinearMap.range ((T ^ (n + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔ Hm m) : s ∈ Vm c m := by
  -- induction on the degree bound `k`
  suffices key : ∀ k, k ≤ n + 1 → ∀ s : Vsp p n, (∀ i (a : Fin (n + 1)), k ≤ (a : ℕ) → s (i, a) = 0) →
      iota T x s ∈ LinearMap.range ((T ^ k : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔ Hm m → s ∈ Vm c m from
    key (n + 1) le_rfl s (fun i a ha => absurd a.isLt (not_lt.mpr ha)) hs
  intro k
  induction k with
  | zero =>
    intro _ s hs0 _
    have : s = 0 := by ext ⟨i, a⟩; simpa using hs0 i a (Nat.zero_le _)
    rw [this]
    exact (Vm c m).zero_mem
  | succ k ih =>
    intro hk s hsupp hmem
    have hsplit := eq_deg0_add_zop_lower s
    have hio : iota T x s = iota T x (deg0 p n s) + T (iota T x (lower p n s)) := by
      conv_lhs => rw [hsplit]
      rw [map_add, iota_zop, uop_lower, map_zero, sub_zero]
    have hrange : LinearMap.range ((T ^ (k + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ LinearMap.range (T : H →ₗ[ℂ] H) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨(T ^ k) y, ?_⟩
      show T ((T ^ k) y) = (T ^ (k + 1)) y
      rw [← clmMulApply T (T ^ k), ← pow_succ']
    -- the degree-`0` part lies in `V_m`
    have h0 : iota T x (deg0 p n s) ∈ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm m := by
      have e : iota T x (deg0 p n s) = iota T x s - T (iota T x (lower p n s)) := by rw [hio]; abel
      rw [e]
      exact Submodule.sub_mem _ (sup_le_sup_right hrange _ hmem)
        (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    rw [iota_deg0] at h0
    have hd0 : deg0 p n s ∈ Vm c m := deg0_mem_Vm_iff.mpr (gen_zero S hx (fun i => s (i, 0)) h0)
    have hd0' : iota T x (deg0 p n s) ∈ Hm m := iota_mem S hx.mem hd0
    -- the rest: `T ι(lower s) ∈ T^{k+1} H + H_m`, so `ι(lower s) ∈ T^k H + H_m`
    obtain ⟨y₁, ⟨h, rfl⟩, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp hmem
    have hT : T (iota T x (lower p n s) - (T ^ k) h) ∈ Hm m := by
      have h1 : T ((T ^ k) h) = (T ^ (k + 1)) h := by
        rw [← clmMulApply T (T ^ k), ← pow_succ']
      have hy' : (T ^ (k + 1)) h + y₂ = iota T x s := hy
      have h3 : T (iota T x (lower p n s)) = (T ^ (k + 1)) h + y₂ - iota T x (deg0 p n s) := by
        rw [hy', hio]; abel
      have e : T (iota T x (lower p n s) - (T ^ k) h) = y₂ - iota T x (deg0 p n s) := by
        rw [map_sub, h1, h3]; abel
      rw [e]
      exact (Hm m).sub_mem hy₂ hd0'
    have hl : iota T x (lower p n s) - (T ^ k) h ∈ Hm m := by
      have := (GenPos.comap_eq S m).le hT
      exact this
    have hlmem : iota T x (lower p n s) ∈ LinearMap.range ((T ^ k : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔ Hm m := by
      have e : iota T x (lower p n s) = (T ^ k) h + (iota T x (lower p n s) - (T ^ k) h) := by abel
      rw [e]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) hl
    have hlsupp : ∀ i (a : Fin (n + 1)), k ≤ (a : ℕ) → lower p n s (i, a) = 0 := by
      intro i a ha
      cases a using Fin.lastCases with
      | last => simp
      | cast b =>
        rw [lower_apply_castSucc]
        exact hsupp i _ (by simp only [Fin.val_succ, Fin.val_castSucc] at ha ⊢; omega)
    have hlow := ih (Nat.le_of_succ_le hk) _ hlsupp hlmem
    rw [hsplit]
    exact (Vm c m).add_mem hd0 (zop_mem_Vm hlow)

end Iota

end Functor
end ISP
