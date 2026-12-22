import ISP.SpecFunctor
import ISP.GenPosA
import ISP.GenPosF
import ISP.GenPosG

/-!
# Theorem 9.8 (`thm:functor`): auxiliary facts and the successive choices of Steps 1 and 2

* `exists_seq_dep`: a sequence chosen term by term, each term depending on the earlier ones.
* `exists_mem_forall_not_mem`: a subspace of a complex vector space is not covered by finitely many subspaces none of
  which contains it.
* `not_le_sup_of_infCodimIn`: if `K ∩ A` has infinite codimension in `K`, then `K ⊄ A + G` for every
  finite-dimensional `G`.
* `adjRange T K = {a : ∃ g ∈ K, T^* g - a ∈ K^⊥}` (for closed invariant `K`, the vectors `a` with
  `P_K a ∈ ran T_K^*`); `adjRangeIn T K K' = K'^⊥ ∩ adjRange T K`.
* `exists_gens` (Step 1): vectors `x_i ∈ H_{c_i}` with `x_i ∉ T H + H_m + span {x_j : j < i}` whenever `c_i ≰ m`.
* `exists_funcs` (Step 2): vectors `f_l ∈ H_{d_l}^⊥` with `f_l ∉ adjRange T H_e + span {f_j : j < l}` whenever
  `e ≰ d_l` (that is, `P_e f_l ∉ ran T_e^* + span {P_e f_j : j < l}`).
-/

namespace ISP
namespace Functor

open scoped InnerProductSpace

/-! ### Choices -/

/-- A sequence chosen term by term: if for every `n` and every sequence `f` there is `a` with `P n f a`, and
`P n f a` depends only on the values `f k`, `k < n`, then some sequence `x` has `P n x (x n)` for all `n`. -/
theorem exists_seq_dep {α : Type*} [Nonempty α] (P : ℕ → (ℕ → α) → α → Prop)
    (hP : ∀ n (f g : ℕ → α) a, (∀ k < n, f k = g k) → P n f a → P n g a)
    (h : ∀ n (f : ℕ → α), ∃ a, P n f a) : ∃ x : ℕ → α, ∀ n, P n x (x n) := by
  classical
  let F : ℕ → (ℕ → α) := fun n => Nat.rec (motive := fun _ => ℕ → α) (fun _ => Classical.arbitrary α)
    (fun k Fk => Function.update Fk k (Classical.choose (h k Fk))) n
  have hF : ∀ n, F (n + 1) = Function.update (F n) n (Classical.choose (h n (F n))) := fun n => rfl
  let x : ℕ → α := fun n => F (n + 1) n
  have hx : ∀ n, x n = Classical.choose (h n (F n)) := fun n => by
    simp only [x, hF, Function.update_self]
  have hFx : ∀ n k, k < n → F n k = x k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro k hk
      rw [hF]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt hkn)]
        exact ih k hkn
      · rw [Function.update_self, hx]
  refine ⟨x, fun n => ?_⟩
  have h1 := Classical.choose_spec (h n (F n))
  rw [← hx] at h1
  exact hP n (F n) x (x n) (hFx n) h1

/-- A subspace of a complex vector space is not covered by finitely many subspaces none of which contains it. -/
theorem exists_mem_forall_not_mem {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : Type*} [Finite ι]
    (K : Submodule ℂ E) (W : ι → Submodule ℂ E) (h : ∀ i, ¬ K ≤ W i) : ∃ x ∈ K, ∀ i, x ∉ W i := by
  have h' : ∀ i, (W i).comap K.subtype ≠ ⊤ := by
    intro i hi
    apply h i
    intro x hx
    have : (⟨x, hx⟩ : K) ∈ (W i).comap K.subtype := by rw [hi]; exact Submodule.mem_top
    exact this
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ h'
  exact ⟨x, x.2, fun i hi => hx i hi⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `K ∩ A` has infinite codimension in `K`, then `K ⊄ A + G` for every finite-dimensional `G`. -/
theorem not_le_sup_of_infCodimIn {K A G : Submodule ℂ H} (hK : InfCodimIn (K ⊓ A) K)
    (hG : FiniteDimensional ℂ ↥G) : ¬ K ≤ A ⊔ G := by
  intro hle
  -- `f : K → H / A`; its range lies in the image of `G`, so it is finite-dimensional.
  let f : ↥K →ₗ[ℂ] H ⧸ A := A.mkQ ∘ₗ K.subtype
  have hrange : LinearMap.range f ≤ LinearMap.range (A.mkQ ∘ₗ G.subtype) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, ha, g, hg, hag⟩ := Submodule.mem_sup.mp (hle k.2)
    refine ⟨⟨g, hg⟩, ?_⟩
    show A.mkQ g = A.mkQ (k : H)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have e : g - (k : H) = -a := by rw [← hag]; abel
    rw [e]
    exact A.neg_mem ha
  have : FiniteDimensional ℂ ↥(LinearMap.range (A.mkQ ∘ₗ G.subtype)) :=
    LinearMap.finiteDimensional_range _
  have : FiniteDimensional ℂ ↥(LinearMap.range f) := Submodule.finiteDimensional_of_le hrange
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  -- `f` is injective on the complement `C` of its kernel, so `C` is finite-dimensional.
  have hinj : Function.Injective (f.domRestrict C) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : (y : ↥K) ∈ LinearMap.ker f := hy
    have h2 : (y : ↥K) ∈ LinearMap.ker f ⊓ C := ⟨h1, y.2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  have : FiniteDimensional ℂ ↥C := by
    have hle' : LinearMap.range (f.domRestrict C) ≤ LinearMap.range f := by
      rintro _ ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    have : FiniteDimensional ℂ ↥(LinearMap.range (f.domRestrict C)) := Submodule.finiteDimensional_of_le hle'
    exact (LinearEquiv.ofInjective _ hinj).symm.finiteDimensional
  refine hK (C.map K.subtype) inferInstance fun k hk => ?_
  have hk' : (⟨k, hk⟩ : ↥K) ∈ LinearMap.ker f ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hk'
  refine Submodule.mem_sup.mpr ⟨(y : H), ⟨y.2, ?_⟩, (z : H), ⟨z, hz, rfl⟩, ?_⟩
  · have : f y = 0 := hy
    simpa [f, Submodule.Quotient.mk_eq_zero] using this
  · rw [← Submodule.coe_add, hyz]

variable [CompleteSpace H]

/-- `adjRange T K = {a : ∃ g ∈ K, T^* g - a ∈ K^⊥}`; for closed `K`, `a ∈ adjRange T K` iff `P_K a ∈ ran T_K^*`. -/
def adjRange (T : H →L[ℂ] H) (K : Submodule ℂ H) : Submodule ℂ H where
  carrier := {a | ∃ g ∈ K, ContinuousLinearMap.adjoint T g - a ∈ Kᗮ}
  zero_mem' := ⟨0, K.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨g, hg, hga⟩ ⟨g', hg', hgb⟩
    refine ⟨g + g', K.add_mem hg hg', ?_⟩
    have e : ContinuousLinearMap.adjoint T (g + g') - (a + b) =
        (ContinuousLinearMap.adjoint T g - a) + (ContinuousLinearMap.adjoint T g' - b) := by
      rw [map_add]; abel
    rw [e]
    exact Kᗮ.add_mem hga hgb
  smul_mem' := by
    rintro c a ⟨g, hg, hga⟩
    refine ⟨c • g, K.smul_mem c hg, ?_⟩
    rw [map_smul, ← smul_sub]
    exact Kᗮ.smul_mem c hga

theorem mem_adjRange {T : H →L[ℂ] H} {K : Submodule ℂ H} {a : H} :
    a ∈ adjRange T K ↔ ∃ g ∈ K, ContinuousLinearMap.adjoint T g - a ∈ Kᗮ := Iff.rfl

theorem orthogonal_le_adjRange (T : H →L[ℂ] H) (K : Submodule ℂ H) : Kᗮ ≤ adjRange T K := by
  intro a ha
  refine ⟨0, K.zero_mem, ?_⟩
  rw [map_zero, zero_sub]
  exact Kᗮ.neg_mem ha

theorem adjRangeIn_eq (T : H →L[ℂ] H) (Kc Kd : Submodule ℂ H) : adjRangeIn T Kc Kd = Kdᗮ ⊓ adjRange T Kc := by
  ext a
  exact Iff.rfl

variable {M : Type*} [Lattice M] [BoundedOrder M] [Finite M] {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

/-- From `lem:codim`: for `c ≰ d` and finite-dimensional `G`, `H_c ⊄ T H + H_d + G`. -/
theorem hc_not_le (S : GPBase T Hm) (hgp : InGenPos T Hm) {c d : M} (hcd : ¬ c ≤ d) {G : Submodule ℂ H}
    (hG : FiniteDimensional ℂ ↥G) : ¬ Hm c ≤ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm d ⊔ G :=
  not_le_sup_of_infCodimIn (GenPos.codim_one S hgp hcd) hG

/-- From `lem:codim`: for `c ≰ d` and finite-dimensional `G`, `H_d^⊥ ⊄ adjRange T H_c + G`. -/
theorem hdperp_not_le (S : GPBase T Hm) (hgp : InGenPos T Hm) {c d : M} (hcd : ¬ c ≤ d) {G : Submodule ℂ H}
    (hG : FiniteDimensional ℂ ↥G) : ¬ (Hm d)ᗮ ≤ adjRange T (Hm c) ⊔ G := by
  have h := GenPos.codim_two S hgp hcd
  rw [adjRangeIn_eq] at h
  exact not_le_sup_of_infCodimIn h hG

/-- **Step 1, the choice of the `x_i`**: for `c : ℕ → M` there are `x_i ∈ H_{c_i}` with
`x_i ∉ T H + H_m + span {x_j : j < i}` whenever `c_i ≰ m`. -/
theorem exists_gens (S : GPBase T Hm) (hgp : InGenPos T Hm) (c : ℕ → M) :
    ∃ x : ℕ → H, ∀ i, x i ∈ Hm (c i) ∧ ∀ m, ¬ c i ≤ m →
      x i ∉ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm m ⊔ Submodule.span ℂ (x '' Set.Iio i) := by
  classical
  refine exists_seq_dep (fun i x a => a ∈ Hm (c i) ∧ ∀ m, ¬ c i ≤ m →
      a ∉ LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm m ⊔ Submodule.span ℂ (x '' Set.Iio i)) ?_ ?_
  · intro n f g a hfg ha
    have himg : f '' Set.Iio n = g '' Set.Iio n := Set.image_congr fun k hk => hfg k hk
    rw [← himg]
    exact ha
  · intro i f
    have : FiniteDimensional ℂ ↥(Submodule.span ℂ (f '' Set.Iio i)) :=
      FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio i).image f)
    obtain ⟨a, ha, hna⟩ := exists_mem_forall_not_mem (Hm (c i))
      (fun m : {m : M // ¬ c i ≤ m} =>
        LinearMap.range (T : H →ₗ[ℂ] H) ⊔ Hm m.1 ⊔ Submodule.span ℂ (f '' Set.Iio i))
      (fun m => hc_not_le S hgp m.2 inferInstance)
    exact ⟨a, ha, fun m hm => hna ⟨m, hm⟩⟩

/-- **Step 2, the choice of the `f_l`**: for `d : ℕ → M` there are `f_l ∈ H_{d_l}^⊥` with
`f_l ∉ adjRange T H_e + span {f_j : j < l}` whenever `e ≰ d_l`. -/
theorem exists_funcs (S : GPBase T Hm) (hgp : InGenPos T Hm) (d : ℕ → M) :
    ∃ f : ℕ → H, ∀ l, f l ∈ (Hm (d l))ᗮ ∧ ∀ e, ¬ e ≤ d l →
      f l ∉ adjRange T (Hm e) ⊔ Submodule.span ℂ (f '' Set.Iio l) := by
  classical
  refine exists_seq_dep (fun l f a => a ∈ (Hm (d l))ᗮ ∧ ∀ e, ¬ e ≤ d l →
      a ∉ adjRange T (Hm e) ⊔ Submodule.span ℂ (f '' Set.Iio l)) ?_ ?_
  · intro n f g a hfg ha
    have himg : f '' Set.Iio n = g '' Set.Iio n := Set.image_congr fun k hk => hfg k hk
    rw [← himg]
    exact ha
  · intro l f
    have : FiniteDimensional ℂ ↥(Submodule.span ℂ (f '' Set.Iio l)) :=
      FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio l).image f)
    obtain ⟨a, ha, hna⟩ := exists_mem_forall_not_mem (Hm (d l))ᗮ
      (fun e : {e : M // ¬ e ≤ d l} => adjRange T (Hm e.1) ⊔ Submodule.span ℂ (f '' Set.Iio l))
      (fun e => hdperp_not_le S hgp e.2 inferInstance)
    exact ⟨a, ha, fun e he => hna ⟨e, he⟩⟩

end Functor
end ISP
