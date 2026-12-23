import ISP.SpecFunctorAll
import ISP.SpecFunctorPres

/-!
# Presentations of functors `F : M → Mod`

Step 1 of the proof of Theorem 5.3 (`thm:functor`) of "Operators with finitely many invariant subspaces", for every
functor `F` (`ModFunctor`, `ISP/SpecFunctorAll.lean`) with `F(0) = 0` and `z^{n+1} = 0` on all `F(m)`. The free module
`V` with the basis `z^a X_i`, its operator `z` and its submodules `V_m` are `Vsp p n`, `zop p n` and `Vm c m`
(`ISP/FunctorStep1.lean`).

* `Pres F c π`: the points `c_i` are not `0`, and the linear maps `π_m : V → F(m)` commute with `z`, are natural on
  the `V_m`, and map `V_m` onto `F(m)`.
* `exists_pres`: every such `F` has a presentation. The generators at `m ≠ 0` are a basis of the vector space `F(m)`,
  and `π_m(z^a X_i) = z^a F(c_i → m) g_i` if `c_i ≤ m`, and `0` otherwise (`piF`).
* `latEquiv`: with `N_m = V_m ∩ ker π_m`, the map `(m, W) ↦ (m, π_m(W))` is a bijection of the pairs `(m, W)`, `W` a
  `z`-invariant subspace with `N_m ⊆ W ⊆ V_m` (`PresLat`), onto `L(F)`. It preserves and reflects the order
  (`latEquiv_le_iff`), and `dim W = dim N_m + dim π_m(W)` (`finrank_eq`).
* `exists_step`: if `W ⊂ W'` are `z`-invariant and `z` is nilpotent on `W'` modulo `W`, there is a `z`-invariant `W''`
  with `W ⊂ W'' ⊆ W'` and `dim W'' ≤ dim W + 1`: add to `W` the last vector `z^j s` outside `W`, for some `s ∈ W' ∖ W`.
-/

namespace ISP
namespace FunctorAll

open ISP.Functor

universe v w

variable {M : Type w} [PartialOrder M] {p n : ℕ}

theorem map_z_pow (F : ModFunctor.{v} M) {m m' : M} (h : m ≤ m') (a : ℕ) (x : F.obj m) :
    F.map h ((F.z m ^ a) x) = (F.z m' ^ a) (F.map h x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, F.map_z, ih]

open Classical in
/-- The image in `F(m)` of the generator `g_i ∈ F(c_i)`: `F(c_i → m) g_i`, or `0` if `c_i ≰ m`. -/
noncomputable def gen (F : ModFunctor.{v} M) (c : Fin p → M) (g : ∀ i, F.obj (c i)) (m : M) (i : Fin p) : F.obj m :=
  if h : c i ≤ m then F.map h (g i) else 0

/-- `π_m : V → F(m)`, `z^a X_i ↦ z^a F(c_i → m) g_i`. -/
noncomputable def piF (F : ModFunctor.{v} M) (c : Fin p → M) (g : ∀ i, F.obj (c i)) (n : ℕ) (m : M) :
    Vsp p n →ₗ[ℂ] F.obj m where
  toFun s := ∑ i, ∑ a : Fin (n + 1), s (i, a) • (F.z m ^ (a : ℕ)) (gen F c g m i)
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' x s := by simp [mul_smul, Finset.smul_sum]

theorem piF_apply (F : ModFunctor.{v} M) (c : Fin p → M) (g : ∀ i, F.obj (c i)) (m : M) (s : Vsp p n) :
    piF F c g n m s = ∑ i, ∑ a : Fin (n + 1), s (i, a) • (F.z m ^ (a : ℕ)) (gen F c g m i) := rfl

/-- A presentation of `F` by the free module `V`. -/
structure Pres [OrderBot M] (F : ModFunctor.{v} M) (c : Fin p → M) (π : ∀ m, Vsp p n →ₗ[ℂ] F.obj m) : Prop where
  ne : ∀ i, c i ≠ ⊥
  z : ∀ m s, π m (zop p n s) = F.z m (π m s)
  nat : ∀ {m m' : M} (h : m ≤ m') (s : Vsp p n), s ∈ Vm c m → π m' s = F.map h (π m s)
  surj : ∀ (m : M) (x : F.obj m), ∃ s ∈ (Vm c m : Submodule ℂ (Vsp p n)), π m s = x

theorem piF_zop (F : ModFunctor.{v} M) (c : Fin p → M) (g : ∀ i, F.obj (c i)) (hn : ∀ m, F.z m ^ (n + 1) = 0) (m : M)
    (s : Vsp p n) : piF F c g n m (zop p n s) = F.z m (piF F c g n m s) := by
  rw [piF_apply, piF_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : F.z m (s (i, Fin.last n) • (F.z m ^ ((Fin.last n : Fin (n + 1)) : ℕ)) (gen F c g m i)) = 0 := by
    rw [map_smul, ← Module.End.mul_apply, ← pow_succ', Fin.val_last, hn, LinearMap.zero_apply, smul_zero]
  rw [hlast, zop_apply_zero, zero_smul, zero_add, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zop_apply_succ, map_smul, ← Module.End.mul_apply, ← pow_succ', Fin.val_succ, Fin.val_castSucc]

theorem piF_nat (F : ModFunctor.{v} M) (c : Fin p → M) (g : ∀ i, F.obj (c i)) {m m' : M} (h : m ≤ m') (s : Vsp p n)
    (hs : s ∈ Vm c m) : piF F c g n m' s = F.map h (piF F c g n m s) := by
  rw [piF_apply, piF_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_z_pow]
  by_cases hi : c i ≤ m
  · have e : gen F c g m' i = F.map h (gen F c g m i) := by
      unfold gen
      rw [dite_eq_left hi, dite_eq_left (hi.trans h), F.map_comp]
    rw [e]
  · rw [hs i a hi, zero_smul, zero_smul]

/-- Every functor `F` with `F(0) = 0` and `z^{n+1} = 0` has a presentation. -/
theorem exists_pres [OrderBot M] [Fintype M] (F : ModFunctor.{v} M) (h0 : Subsingleton (F.obj ⊥))
    (hn : ∀ m, F.z m ^ (n + 1) = 0) :
    ∃ (p : ℕ) (c : Fin p → M) (π : ∀ m, Vsp p n →ₗ[ℂ] F.obj m), Pres F c π := by
  classical
  let I := Σ m : {m : M // m ≠ ⊥}, Fin (Module.finrank ℂ (F.obj m.1))
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let c : Fin (Fintype.card I) → M := fun i => (e.symm i).1.1
  let g : ∀ i, F.obj (c i) := fun i => Module.finBasis ℂ (F.obj (e.symm i).1.1) (e.symm i).2
  have key : ∀ (m : M) (x : I) (i : Fin (Fintype.card I)), e.symm i = x →
      gen F c g m i = if h : x.1.1 ≤ m then F.map h (Module.finBasis ℂ (F.obj x.1.1) x.2) else 0 := by
    rintro m _ i rfl
    unfold gen
    congr
  refine ⟨Fintype.card I, c, piF F c g n, fun i => (e.symm i).1.2, piF_zop F c g hn, piF_nat F c g, fun m x => ?_⟩
  by_cases hm : m = ⊥
  · subst hm
    exact ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
  have htop : (⊤ : Submodule ℂ (F.obj m)) ≤ (Vm c m : Submodule ℂ (Vsp (Fintype.card I) n)).map (piF F c g n m) := by
    rw [← (Module.finBasis ℂ (F.obj m)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : e.symm (e ⟨⟨m, hm⟩, j⟩) = ⟨⟨m, hm⟩, j⟩ := e.symm_apply_apply _
    generalize e ⟨⟨m, hm⟩, j⟩ = i at hj
    have hs : ∀ i' a', (WithLp.toLp 2 (fun ia => if ia = (i, 0) then 1 else 0) : Vsp (Fintype.card I) n) (i', a') =
      if (i', a') = (i, (0 : Fin (n + 1))) then (1 : ℂ) else 0 := fun _ _ => rfl
    refine ⟨WithLp.toLp 2 (fun ia => if ia = (i, 0) then 1 else 0), fun i' a' h' => ?_, ?_⟩
    · rw [hs, ite_eq_right]
      rintro he
      have hi : i' = i := (Prod.ext_iff.1 he).1
      refine h' ?_
      show (e.symm i').1.1 ≤ m
      rw [hi, hj]
    · rw [piF_apply, Finset.sum_eq_single i, Finset.sum_eq_single 0]
      · rw [hs, ite_eq_left rfl, one_smul, Fin.val_zero, pow_zero, Module.End.one_apply, key m _ i hj]
        rw [dite_eq_left (le_refl m)]
        exact F.map_id m _
      · intro a _ ha
        rw [hs, ite_eq_right (fun he => ha (Prod.ext_iff.1 he).2), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hs, ite_eq_right (fun he => hi' (Prod.ext_iff.1 he).1), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
  obtain ⟨s, hs, h⟩ := htop (Submodule.mem_top (x := x))
  exact ⟨s, hs, h⟩

section Lattice

variable [OrderBot M] {F : ModFunctor.{v} M} {c : Fin p → M} {π : ∀ m, Vsp p n →ₗ[ℂ] F.obj m}

theorem Pres.z_pow (hπ : Pres F c π) (m : M) (a : ℕ) (s : Vsp p n) :
    π m ((zop p n ^ a) s) = (F.z m ^ a) (π m s) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', pow_succ', clmMulApply, Module.End.mul_apply, hπ.z, ih]

variable {N : M → Submodule ℂ (Vsp p n)}

theorem N_z (hπ : Pres F c π) (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m)) (m : M) :
    ∀ s ∈ N m, zop p n s ∈ N m := by
  intro s hs
  rw [hN] at hs ⊢
  refine ⟨zop_mem_Vm hs.1, ?_⟩
  have h : π m s = 0 := hs.2
  show π m (zop p n s) = 0
  rw [hπ.z, h, map_zero]

theorem N_mono (hπ : Pres F c π) (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m)) : Monotone N := by
  intro m m' hmm s hs
  rw [hN] at hs ⊢
  refine ⟨Vm_mono c hmm hs.1, ?_⟩
  have h : π m s = 0 := hs.2
  show π m' s = 0
  rw [hπ.nat hmm s hs.1, h, map_zero]

omit [OrderBot M] in
/-- For `N_m ⊆ W ⊆ V_m` and `s ∈ V_m`: `s ∈ W` if and only if `π_m(s) ∈ π_m(W)`. -/
theorem mem_iff (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m)) {m : M} {W : Submodule ℂ (Vsp p n)} (h1 : N m ≤ W)
    (h2 : W ≤ Vm c m) {s : Vsp p n} (hs : s ∈ Vm c m) : s ∈ W ↔ π m s ∈ W.map (π m) := by
  refine ⟨fun h => ⟨s, h, rfl⟩, ?_⟩
  rintro ⟨t, ht, e⟩
  have hd : s - t ∈ N m := by
    rw [hN]
    refine ⟨Submodule.sub_mem _ hs (h2 ht), ?_⟩
    show π m (s - t) = 0
    rw [map_sub, e, sub_self]
  have := W.add_mem (h1 hd) ht
  rwa [sub_add_cancel] at this

/-- `(m, W) ↦ (m, π_m(W))`, a bijection onto `L(F)`. -/
noncomputable def latEquiv (hπ : Pres F c π) (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m)) :
    PresLat c N ≃ FunLat F where
  toFun u := ⟨u.1.1, u.1.2.map (π u.1.1), by
    rintro _ ⟨s, hs, rfl⟩
    rw [← hπ.z]
    exact ⟨_, u.2.2.2 s hs, rfl⟩⟩
  invFun q := ⟨(q.1, Vm c q.1 ⊓ q.2.1.comap (π q.1)), by
    refine ⟨?_, inf_le_left, fun s hs => ⟨zop_mem_Vm hs.1, ?_⟩⟩
    · show N q.1 ≤ _
      rw [hN]
      refine inf_le_inf_left _ fun s hs => ?_
      have h : π q.1 s = 0 := hs
      rw [Submodule.mem_comap, h]
      exact Submodule.zero_mem _
    · show π q.1 (zop p n s) ∈ q.2.1
      rw [hπ.z]
      exact q.2.2 _ hs.2⟩
  left_inv u := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show Vm c u.1.1 ⊓ (u.1.2.map (π u.1.1)).comap (π u.1.1) = u.1.2
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      exact (mem_iff hN u.2.1 u.2.2.1 h1).2 h2
    · intro h
      exact ⟨u.2.2.1 h, s, h, rfl⟩
  right_inv q := by
    obtain ⟨m, U, hU⟩ := q
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    show (Vm c m ⊓ U.comap (π m)).map (π m) = U
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs.2
    · intro hx
      obtain ⟨s, hs, rfl⟩ := hπ.surj m x
      exact ⟨s, ⟨hs, hx⟩, rfl⟩

theorem latEquiv_le_iff (hπ : Pres F c π) (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m)) (u u' : PresLat c N) :
    presLE c N u u' ↔ funLatLE F (latEquiv hπ hN u) (latEquiv hπ hN u') := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, h2 hs, hπ.nat h1 s (u.2.2.1 hs)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s hs => ?_⟩
    refine (mem_iff hN u'.2.1 u'.2.2.1 (Vm_mono c h1 (u.2.2.1 hs))).2 ?_
    have h3 : π u'.1.1 s = F.map h1 (π u.1.1 s) := hπ.nat h1 s (u.2.2.1 hs)
    exact (congrArg (· ∈ u'.1.2.map (π u'.1.1)) h3).mpr (h2 ⟨_, ⟨s, hs, rfl⟩, rfl⟩)

omit [OrderBot M] in
theorem finrank_map (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m)) {m : M} {W : Submodule ℂ (Vsp p n)}
    (hW : N m ≤ W) (hW' : W ≤ Vm c m) :
    Module.finrank ℂ ↥W = Module.finrank ℂ ↥(N m) + Module.finrank ℂ ↥(W.map (π m)) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((π m).domRestrict W)
  have h1 : LinearMap.range ((π m).domRestrict W) = W.map (π m) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  have h2 : LinearMap.ker ((π m).domRestrict W) = (N m).comap W.subtype := by
    ext s
    rw [Submodule.mem_comap, hN]
    exact ⟨fun h => ⟨hW' s.2, h⟩, fun h => h.2⟩
  rw [h1, h2, (Submodule.comapSubtypeEquivOfLe hW).finrank_eq] at h
  omega

theorem finrank_eq (hπ : Pres F c π) (hN : ∀ m, N m = Vm c m ⊓ LinearMap.ker (π m)) (u : PresLat c N) :
    Module.finrank ℂ ↥u.1.2 =
      Module.finrank ℂ ↥(N u.1.1) + Module.finrank ℂ ↥(latEquiv hπ hN u).2.1 :=
  finrank_map hN u.2.1 u.2.2.1

end Lattice

/-- A `z`-invariant subspace between `W ⊂ W'` of dimension at most `dim W + 1`, different from `W`. -/
theorem exists_step {W W' : Submodule ℂ (Vsp p n)} (hlt : W < W') (hW : ∀ s ∈ W, zop p n s ∈ W)
    (hW' : ∀ s ∈ W', zop p n s ∈ W') {k : ℕ} (hk : ∀ s ∈ W', (zop p n ^ k) s ∈ W) :
    ∃ W'' : Submodule ℂ (Vsp p n), W < W'' ∧ W'' ≤ W' ∧ (∀ s ∈ W'', zop p n s ∈ W'') ∧
      Module.finrank ℂ ↥W'' ≤ Module.finrank ℂ ↥W + 1 := by
  classical
  obtain ⟨s, hs, hsW⟩ := IsConcreteLE.exists_of_lt hlt
  have hex : ∃ j, (zop p n ^ j) s ∈ W := ⟨k, hk s hs⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => hsW ?_
    have := Nat.find_spec hex
    rwa [h, pow_zero, one_apply_eq_self] at this
  have h1 : (zop p n ^ (j + 1)) s ∈ W := hj ▸ Nat.find_spec hex
  have h2 : (zop p n ^ j) s ∉ W := Nat.find_min hex (by omega)
  have h3 : ∀ i, (zop p n ^ i) s ∈ W' := fun i => by
    induction i with
    | zero => simpa using hs
    | succ i ih => rw [pow_succ', clmMulApply]; exact hW' _ ih
  rw [pow_succ', clmMulApply] at h1
  refine ⟨W ⊔ Submodule.span ℂ {(zop p n ^ j) s}, lt_of_le_of_ne le_sup_left fun h => h2 ?_,
    sup_le hlt.le ?_, ?_, ?_⟩
  · rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact h3 j
  · intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ht
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [map_add, map_smul]
    exact Submodule.mem_sup_left (W.add_mem (hW a ha) (W.smul_mem x h1))
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    have h4 : Module.finrank ℂ ↥(Submodule.span ℂ {(zop p n ^ j) s}) = 1 :=
      finrank_span_singleton fun h => h2 (h ▸ W.zero_mem)
    omega

end FunctorAll
end ISP
