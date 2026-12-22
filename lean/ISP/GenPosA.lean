import ISP.SpecGenPos

/-!
# General position: the display `eq:TinvH`

Setting `GPBase T Hm` (an isomorphism `m ↦ H_m` of the finite lattice `M` onto `Lat T`, all gaps
infinite-dimensional).

* `lat_infinite_of_annihilated`: if `L₀ ⊆ L₁` are closed, `L₁ ⊖ L₀` is infinite-dimensional and `T L₁ ⊆ L₀`, then
  `Lat T` is infinite. Pick `u ≠ 0` and `w ∉ ℂu` in the gap; the subspaces `L₀ + ℂ(u + t w)` (`t ∈ ℂ`) are closed,
  invariant (they lie in `L₁`) and pairwise distinct (their intersections with `L₀^⊥` are the lines `ℂ(u + t w)`).
* `comap_eq`: `T^{-1} H_m` is closed and invariant, hence some `H_{m'}`; if `m < m'`, a cover `m ⋖ m₁ ≤ m'` gives an
  annihilated gap.
* `closure_map_eq`: the closure of `T H_m` is closed and invariant, hence some `H_{m''}`; if `m'' < m`, a cover
  `m'' ≤ m₁ ⋖ m` gives an annihilated gap.
* Powers by induction (`comap_pow_eq`, `closure_map_pow_eq`), and `genpos_TinvH : stmt_genpos_TinvH`.
-/

namespace ISP
namespace GenPos

open scoped InnerProductSpace
open Module

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **An annihilated infinite-dimensional gap gives infinitely many invariant subspaces.** -/
theorem lat_infinite_of_annihilated (T : H →L[ℂ] H) {L₀ L₁ : Submodule ℂ H} (h₀ : IsClosed (L₀ : Set H))
    (hle : L₀ ≤ L₁) (hgap : ¬ FiniteDimensional ℂ ↥(L₁ ⊓ L₀ᗮ)) (hT : ∀ x ∈ L₁, T x ∈ L₀) :
    (Lat T).Infinite := by
  obtain ⟨u, huG, hu0⟩ : ∃ u ∈ L₁ ⊓ L₀ᗮ, u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hgap
    rw [(Submodule.eq_bot_iff _).mpr hcon]
    infer_instance
  obtain ⟨w, hwG, hwu⟩ : ∃ w ∈ L₁ ⊓ L₀ᗮ, w ∉ ℂ ∙ u := by
    by_contra hcon
    push Not at hcon
    exact hgap (Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ u) hcon)
  have hvG : ∀ t : ℂ, u + t • w ∈ L₁ ⊓ L₀ᗮ := fun t =>
    (L₁ ⊓ L₀ᗮ).add_mem huG ((L₁ ⊓ L₀ᗮ).smul_mem t hwG)
  let f : ℂ → Submodule ℂ H := fun t => L₀ ⊔ ℂ ∙ (u + t • w)
  have hspan : ∀ t : ℂ, ℂ ∙ (u + t • w) ≤ L₁ ⊓ L₀ᗮ := fun t => by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hvG t
  have hmem : ∀ t, f t ∈ Lat T := by
    intro t
    refine ⟨Submodule.isClosed_sup_finiteDimensional _ _ h₀, fun x hx => ?_⟩
    have hx1 : x ∈ L₁ := (sup_le hle ((hspan t).trans inf_le_left)) hx
    exact Submodule.mem_sup_left (hT x hx1)
  have key : ∀ t : ℂ, f t ⊓ L₀ᗮ = ℂ ∙ (u + t • w) := by
    intro t
    show (L₀ ⊔ ℂ ∙ (u + t • w)) ⊓ L₀ᗮ = _
    rw [sup_comm, sup_inf_assoc_of_le L₀ ((hspan t).trans inf_le_right), Submodule.inf_orthogonal_eq_bot,
      sup_bot_eq]
  have hinj : Function.Injective f := by
    intro t s hts
    have hsp : ℂ ∙ (u + t • w) = ℂ ∙ (u + s • w) := by rw [← key t, ← key s, hts]
    have h1 : u + s • w ∈ ℂ ∙ (u + t • w) := by
      rw [hsp]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    rw [smul_add, smul_smul] at hc
    have e : (c - 1) • u = (s - c * t) • w := by
      calc (c - 1) • u = (c • u + (c * t) • w) - u - (c * t) • w := by module
        _ = (u + s • w) - u - (c * t) • w := by rw [hc]
        _ = (s - c * t) • w := by module
    by_contra hne
    by_cases hst : s - c * t = 0
    · have hc1 : (c - 1) • u = 0 := by rw [e, hst, zero_smul]
      rcases smul_eq_zero.mp hc1 with h | h
      · have hc' : c = 1 := sub_eq_zero.mp h
        have : s = t := by
          have := sub_eq_zero.mp hst
          rw [this, hc', one_mul]
        exact hne this.symm
      · exact hu0 h
    · apply hwu
      have : w = ((s - c * t)⁻¹ * (c - 1)) • u := by
        rw [mul_smul, e, smul_smul, inv_mul_cancel₀ hst, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- A cover above `a` below `b`, in a finite lattice. -/
theorem exists_covBy_le {N : Type*} [PartialOrder N] [Finite N] {a b : N} (h : a < b) : ∃ c, a ⋖ c ∧ c ≤ b := by
  obtain ⟨c, hc⟩ := Set.Finite.exists_minimal (Set.toFinite {x : N | a < x ∧ x ≤ b}) ⟨b, h, le_rfl⟩
  exact ⟨c, ⟨hc.1.1, fun z hz hzc => not_le_of_gt hzc (hc.2 ⟨hz, hzc.le.trans hc.1.2⟩ hzc.le)⟩, hc.1.2⟩

/-- A cover below `b` above `a`, in a finite lattice. -/
theorem exists_le_covBy {N : Type*} [PartialOrder N] [Finite N] {a b : N} (h : a < b) : ∃ c, a ≤ c ∧ c ⋖ b := by
  obtain ⟨c, hc⟩ := Set.Finite.exists_maximal (Set.toFinite {x : N | a ≤ x ∧ x < b}) ⟨a, le_rfl, h⟩
  exact ⟨c, hc.1.1, ⟨hc.1.2, fun z hcz hzb => not_le_of_gt hcz (hc.2 ⟨hc.1.1.trans hcz.le, hzb⟩ hcz.le)⟩⟩

variable {M : Type*} [Lattice M] [BoundedOrder M]

variable {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H}

theorem mem_lat (S : GPBase T Hm) (m : M) : Hm m ∈ Lat T := by
  obtain ⟨e, he⟩ := S.iso
  rw [← he m]
  exact (e m).2

theorem le_iff (S : GPBase T Hm) (a b : M) : Hm a ≤ Hm b ↔ a ≤ b := by
  obtain ⟨e, he⟩ := S.iso
  rw [← he a, ← he b]
  exact e.le_iff_le

theorem exists_eq (S : GPBase T Hm) {L : Submodule ℂ H} (hL : L ∈ Lat T) : ∃ m, Hm m = L := by
  obtain ⟨e, he⟩ := S.iso
  refine ⟨e.symm ⟨L, hL⟩, ?_⟩
  rw [← he]
  simp

theorem lat_finite [Finite M] (S : GPBase T Hm) : (Lat T).Finite := by
  obtain ⟨e, -⟩ := S.iso
  have : Finite ↥(Lat T) := Finite.of_equiv M e.toEquiv
  exact Set.toFinite _

theorem coverIn_of_covBy (S : GPBase T Hm) {a b : M} (h : a ⋖ b) : IsCoverIn T (Hm a) (Hm b) := by
  refine ⟨mem_lat S a, mem_lat S b, lt_of_le_not_ge ((le_iff S a b).mpr h.le) ?_, fun L hL h1 h2 => ?_⟩
  · rw [le_iff S b a]
    exact not_le_of_gt h.lt
  · obtain ⟨x, rfl⟩ := exists_eq S hL
    rcases h.eq_or_eq ((le_iff S a x).mp h1) ((le_iff S x b).mp h2) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `T^{-1} H_m = H_m`. -/
theorem comap_eq [Finite M] (S : GPBase T Hm) (m : M) : (Hm m).comap (T : H →ₗ[ℂ] H) = Hm m := by
  have hge : Hm m ≤ (Hm m).comap (T : H →ₗ[ℂ] H) := fun x hx => (mem_lat S m).2 x hx
  have hK : (Hm m).comap (T : H →ₗ[ℂ] H) ∈ Lat T :=
    ⟨(mem_lat S m).1.preimage T.continuous, fun x hx => hge hx⟩
  obtain ⟨m', hm'⟩ := exists_eq S hK
  by_contra hne
  have hmm' : m ≤ m' := (le_iff S m m').mp (hm' ▸ hge)
  have hne' : m ≠ m' := fun h => hne (by rw [← hm', ← h])
  obtain ⟨m₁, hcov, hm₁⟩ := exists_covBy_le (lt_of_le_of_ne hmm' hne')
  have hT : ∀ x ∈ Hm m₁, T x ∈ Hm m := fun x hx => by
    have h' : x ∈ Hm m' := (le_iff S m₁ m').mpr hm₁ hx
    rw [hm'] at h'
    exact h'
  exact lat_infinite_of_annihilated T (mem_lat S m).1 ((le_iff S m m₁).mpr hcov.le)
    (S.gaps _ _ (coverIn_of_covBy S hcov)) hT (lat_finite S)

/-- `T H_m` is dense in `H_m`. -/
theorem closure_map_eq [Finite M] (S : GPBase T Hm) (m : M) :
    ((Hm m).map (T : H →ₗ[ℂ] H)).topologicalClosure = Hm m := by
  have hmap : (Hm m).map (T : H →ₗ[ℂ] H) ≤ Hm m := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_lat S m).2 x hx
  have hKle : ((Hm m).map (T : H →ₗ[ℂ] H)).topologicalClosure ≤ Hm m :=
    Submodule.topologicalClosure_minimal _ hmap (mem_lat S m).1
  have hKinv : ((Hm m).map (T : H →ₗ[ℂ] H)).topologicalClosure ≤
      ((Hm m).map (T : H →ₗ[ℂ] H)).topologicalClosure.comap (T : H →ₗ[ℂ] H) := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x, hx, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨T x, hmap ⟨x, hx, rfl⟩, rfl⟩
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  have hK : ((Hm m).map (T : H →ₗ[ℂ] H)).topologicalClosure ∈ Lat T :=
    ⟨Submodule.isClosed_topologicalClosure _, fun x hx => hKinv hx⟩
  obtain ⟨m'', hm''⟩ := exists_eq S hK
  by_contra hne
  have hm''m : m'' ≤ m := (le_iff S m'' m).mp (hm'' ▸ hKle)
  have hne' : m'' ≠ m := fun h => hne (by rw [← hm'', h])
  obtain ⟨m₁, hm₁, hcov⟩ := exists_le_covBy (lt_of_le_of_ne hm''m hne')
  have hT : ∀ x ∈ Hm m, T x ∈ Hm m₁ := fun x hx => by
    have h1 : T x ∈ ((Hm m).map (T : H →ₗ[ℂ] H)).topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩
    rw [← hm''] at h1
    exact (le_iff S m'' m₁).mpr hm₁ h1
  exact lat_infinite_of_annihilated T (mem_lat S m₁).1 ((le_iff S m₁ m).mpr hcov.le)
    (S.gaps _ _ (coverIn_of_covBy S hcov)) hT (lat_finite S)

/-- `T^{-n} H_m = H_m`. -/
theorem comap_pow_eq [Finite M] (S : GPBase T Hm) (m : M) (n : ℕ) :
    (Hm m).comap ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) = Hm m := by
  induction n with
  | zero =>
    ext x
    simp
  | succ n ih =>
    ext x
    have h1 : x ∈ (Hm m).comap ((T ^ (n + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H) ↔ (T ^ n) (T x) ∈ Hm m := by
      rw [Submodule.mem_comap, pow_succ]
      rfl
    have h2 : (T ^ n) (T x) ∈ Hm m ↔ T x ∈ Hm m := by
      conv_rhs => rw [← ih]
      rfl
    rw [h1, h2]
    constructor
    · intro h
      rw [← comap_eq S m]
      exact h
    · intro h
      exact (mem_lat S m).2 x h

/-- `T^n H_m` is dense in `H_m`. -/
theorem closure_map_pow_eq [Finite M] (S : GPBase T Hm) (m : M) (n : ℕ) :
    ((Hm m).map ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure = Hm m := by
  induction n with
  | zero =>
    have : (Hm m).map ((T ^ 0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = Hm m := by
      ext x
      simp
    rw [this]
    exact IsClosed.submodule_topologicalClosure_eq (mem_lat S m).1
  | succ n ih =>
    apply le_antisymm
    · apply Submodule.topologicalClosure_minimal _ _ (mem_lat S m).1
      rintro _ ⟨x, hx, rfl⟩
      have := (comap_pow_eq S m (n + 1)).ge hx
      exact this
    · have hsub : (Hm m).map ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
          ((Hm m).map ((T ^ (n + 1) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure := by
        rintro _ ⟨y, hy, rfl⟩
        have hy' : y ∈ closure (((Hm m).map (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
          rw [← Submodule.topologicalClosure_coe, closure_map_eq S m]
          exact hy
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
        refine map_mem_closure (T ^ n).continuous hy' ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, by rw [pow_succ]; rfl⟩
      calc Hm m = ((Hm m).map ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure := ih.symm
        _ ≤ _ := Submodule.topologicalClosure_minimal _ hsub (Submodule.isClosed_topologicalClosure _)

end GenPos

/-- The display `eq:TinvH`, for all powers of `T`. -/
theorem genpos_TinvH : stmt_genpos_TinvH := by
  intro H _ _ _ M _ _ _ T Hm S m n
  exact ⟨GenPos.comap_pow_eq S m n, GenPos.closure_map_pow_eq S m n⟩

end ISP
