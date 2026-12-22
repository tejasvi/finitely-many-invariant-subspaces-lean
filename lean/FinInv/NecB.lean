import FinInv.NecA
import ISP.NecA

/-!
# Separability, labels in the spectrum, and two finite covers with different eigenvalues

Throughout `T` is a bounded operator on a Hilbert space `ℋ`.

* If `N ⋖ N'` in `Lat T` and `N` is separable, then so is `N' = N + (N' ⊖ N)`, since the gap is separable
  (Lemma 2.1). If `Lat T` is finite, a maximal separable member of `Lat T` has no upper cover, so it is `ℋ`, and `ℋ`
  is separable.
* `eq:res`: if `Lat T` is finite and `(T − μ)N' ⊆ N` for a cover `N ⋖ N'`, then `μ ∈ σ(T)`. Otherwise
  `S = T − μ` is invertible, and the preimages `S^{-k}N = {x : S^k x ∈ N}` are closed, invariant and strictly
  increasing: `N ⊊ N' ⊆ S^{-1}N`, and preimages under the surjective map `S^k` preserve strict inclusions. This gives
  infinitely many members of `Lat T`.
* (L4): let `N ⋖ N'` be a cover with `(T − μ)N' ⊆ N` and `N' ⋖ N''` one with `(T − ν)N'' ⊆ N'`, `μ ≠ ν`, and let
  `N' = N + ℂu`, `(T − ν)v = n + cu` with `v ∈ N'' ∖ N'`, `n ∈ N`. Then `w = v + c(ν − μ)^{-1}u` has
  `(T − ν)w ∈ N`, so `K = N + ℂw` is invariant, and `[N, N'']` consists of `N`, `N'`, `K` and `N''`: a member of
  `[N, N'']` not contained in `N'` has the form `(M ∩ N') + ℂw` (by `ISP.NecProof.classify`, which uses the
  finiteness of `Lat T`), and `M ∩ N'` is `N` or `N'`.
-/

namespace FinInv

open ISP

namespace Nec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}

/-- If `N ⋖ N'` in `Lat T` and `N` is separable, then `N'` is separable. -/
theorem isSeparable_of_cover {N N' : Submodule ℂ H} (hcov : IsCoverIn T N N')
    (hN : TopologicalSpace.IsSeparable (N : Set H)) : TopologicalSpace.IsSeparable (N' : Set H) := by
  have hG : TopologicalSpace.IsSeparable ((N' ⊓ Nᗮ : Submodule ℂ H) : Set H) :=
    @TopologicalSpace.IsSeparable.of_subtype H _ ((N' ⊓ Nᗮ : Submodule ℂ H) : Set H)
      (lem_gaps H T N N' hcov).1
  have : CompleteSpace ↥N := hcov.1.1.completeSpace_coe
  have hsup : N ⊔ Nᗮ ⊓ N' = N' := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hcov.2.2.1.le
  refine ((hN.prod hG).image continuous_add).mono fun x hx => ?_
  have hx' : x ∈ N ⊔ Nᗮ ⊓ N' := by
    rw [hsup]
    exact hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
  exact ⟨(y, z), ⟨hy, Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hz).2, (Submodule.mem_inf.1 hz).1⟩⟩, rfl⟩

/-- If `Lat T` is finite, then `ℋ` is separable. -/
theorem separable_of_finite (hfin : (Lat T).Finite) : TopologicalSpace.SeparableSpace H := by
  let S : Set (Submodule ℂ H) := {M | M ∈ Lat T ∧ TopologicalSpace.IsSeparable (M : Set H)}
  have hS : S.Finite := hfin.subset fun M hM => hM.1
  have h0 : (⊥ : Submodule ℂ H) ∈ S := by
    refine ⟨GraphCrit.bot_mem_Lat T, ?_⟩
    rw [Submodule.bot_coe]
    exact (Set.countable_singleton 0).isSeparable
  obtain ⟨M, hM⟩ := hS.exists_maximal ⟨⊥, h0⟩
  have hMtop : M = ⊤ := by
    by_contra hne
    obtain ⟨K, hK, -⟩ := CorNecProof.exists_cover_le hfin hM.1.1 (GraphCrit.top_mem_Lat T)
      (lt_of_le_of_ne le_top hne)
    have hKS : K ∈ S := ⟨hK.2.1, isSeparable_of_cover hK hM.1.2⟩
    exact lt_irrefl M (lt_of_lt_of_le hK.2.2.1 (hM.2 hKS hK.2.2.1.le))
  have h := hM.1.2
  rw [hMtop, Submodule.top_coe] at h
  exact TopologicalSpace.isSeparable_univ_iff.1 h

omit [CompleteSpace H] in
/-- `eq:res`: if `Lat T` is finite, the eigenvalue of a one-dimensional gap belongs to `σ(T)`. -/
theorem mem_spectrum_of_oneCover (hfin : (Lat T).Finite) {a b : Submodule ℂ H} {μ : ℂ}
    (h : IsOneCover T a b μ) : μ ∈ spectrum ℂ T := by
  by_contra hμ
  obtain ⟨S, hSdef⟩ : ∃ S : H →L[ℂ] H, S = T - μ • (1 : H →L[ℂ] H) := ⟨_, rfl⟩
  have hSu : IsUnit S := by
    have h1 := (spectrum.notMem_iff.1 hμ).neg
    rw [Algebra.algebraMap_eq_smul_one, neg_sub] at h1
    rw [hSdef]
    exact h1
  have hSapp : ∀ v, S v = T v - μ • v := fun v => by
    rw [hSdef]
    simp
  have hSa : ∀ v ∈ a, S v ∈ a := fun v hv => by
    rw [hSapp]
    exact a.sub_mem (h.1.1.1.2 v hv) (a.smul_mem μ hv)
  have hST : Commute S T := by
    rw [hSdef]
    exact (Commute.refl T).sub_left ((Commute.one_left T).smul_left μ)
  have hcomm : ∀ (k : ℕ) (v : H), (S ^ k) (T v) = T ((S ^ k) v) := fun k v =>
    congrArg (fun F : H →L[ℂ] H => F v) (hST.pow_left k).eq
  have hsurj : ∀ k : ℕ, Function.Surjective (S ^ k) := fun k y => by
    obtain ⟨u, hu⟩ := hSu.pow k
    refine ⟨((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y, ?_⟩
    rw [← hu]
    exact congrArg (fun F : H →L[ℂ] H => F y) u.mul_inv
  let Nk : ℕ → Submodule ℂ H := fun k => a.comap ((S ^ k : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hmem : ∀ k, Nk k ∈ Lat T := fun k => by
    refine ⟨h.1.1.1.1.preimage (S ^ k).continuous, fun v hv => ?_⟩
    have hv' : (S ^ k) v ∈ a := hv
    show (S ^ k) (T v) ∈ a
    rw [hcomm]
    exact h.1.1.1.2 _ hv'
  have hmono : StrictMono Nk := strictMono_nat_of_lt_succ fun k => by
    refine lt_of_le_of_ne (fun v hv => ?_) fun hk => ?_
    · have hv' : (S ^ k) v ∈ a := hv
      show (S ^ (k + 1)) v ∈ a
      rw [pow_succ', mul_apply_eq_comp]
      exact hSa _ hv'
    · obtain ⟨v, hvb, hva⟩ := IsConcreteLE.exists_of_lt h.1.1.2.2.1
      obtain ⟨w, rfl⟩ := hsurj k v
      apply hva
      have hw : w ∈ Nk (k + 1) := by
        show (S ^ (k + 1)) w ∈ a
        rw [pow_succ', mul_apply_eq_comp, hSapp]
        exact h.2 _ hvb
      rw [← hk] at hw
      exact hw
  exact Set.infinite_of_injective_forall_mem hmono.injective hmem hfin

omit [CompleteSpace H] in
/-- If `a ⋖ b` in `Lat T`, `v ∈ b ∖ a` and `(T − μ)v ∈ a`, then `b = a + ℂv`. -/
theorem sup_span_eq_of_cover {a b : Submodule ℂ H} (hab : IsCoverIn T a b) {v : H} {μ : ℂ}
    (hSv : T v - μ • v ∈ a) (hvb : v ∈ b) (hva : v ∉ a) : b = a ⊔ Submodule.span ℂ {v} := by
  have hmem := NecProof.plus_mem_Lat hSv hab.1 le_rfl
  rcases hab.2.2.2 _ hmem le_sup_left
      (sup_le hab.2.2.1.le ((Submodule.span_singleton_le_iff_mem _ _).2 hvb)) with h | h
  · exfalso
    apply hva
    rw [← h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  · exact h.symm

omit [CompleteSpace H] in
/-- (L4): a cover `N ⋖ N'` with `(T − μ)N' ⊆ N` followed by a cover `N' ⋖ N''` with `(T − ν)N'' ⊆ N'`,
`μ ≠ ν`, gives exactly one further member `K` of `[N, N'']`. -/
theorem four_of_covers (hfin : (Lat T).Finite) {N N' N'' : Submodule ℂ H} {μ ν : ℂ}
    (h1 : IsOneCover T N N' μ) (h2 : IsOneCover T N' N'' ν) (hμν : μ ≠ ν) :
    ∃ K ∈ Lat T, N ≤ K ∧ K ≤ N'' ∧ K ≠ N ∧ K ≠ N' ∧ K ≠ N'' ∧
      ∀ M ∈ Lat T, N ≤ M → M ≤ N'' → M = N ∨ M = N' ∨ M = K ∨ M = N'' := by
  have hN := h1.1.1.1
  have hN' := h1.1.1.2.1
  have hNN' := h1.1.1.2.2.1
  have hN'N'' := h2.1.1.2.2.1
  obtain ⟨u, huN', huN⟩ := IsConcreteLE.exists_of_lt hNN'
  obtain ⟨v, hvN'', hvN'⟩ := IsConcreteLE.exists_of_lt hN'N''
  have hN'eq : N' = N ⊔ Submodule.span ℂ {u} := sup_span_eq_of_cover h1.1.1 (h1.2 u huN') huN' huN
  have hTv : T v - ν • v ∈ N ⊔ Submodule.span ℂ {u} := by
    rw [← hN'eq]
    exact h2.2 v hvN''
  obtain ⟨n, hn, c, hc⟩ := NecProof.mem_sup_span.1 hTv
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α * (μ - ν) = -c := ⟨c / (ν - μ), by
    rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 hμν.symm)]
    ring⟩
  obtain ⟨w, hw⟩ : ∃ w : H, w = v + α • u := ⟨_, rfl⟩
  have hSw : T w - ν • w ∈ N := by
    have e2 : T w - ν • w = (T v - ν • v) + α • (T u - μ • u) + (α * (μ - ν)) • u := by
      rw [hw, map_add, map_smul]
      module
    have e1 : T w - ν • w = n + α • (T u - μ • u) := by
      rw [e2, ← hc, hα]
      module
    rw [e1]
    exact N.add_mem hn (N.smul_mem α (h1.2 u huN'))
  have hwN'' : w ∈ N'' := by
    rw [hw]
    exact N''.add_mem hvN'' (N''.smul_mem α (hN'N''.le huN'))
  have hwN' : w ∉ N' := fun h => hvN' (by
    have e : v = w - α • u := by
      rw [hw]
      abel
    rw [e]
    exact N'.sub_mem h (N'.smul_mem α huN'))
  have hK : N ⊔ Submodule.span ℂ {w} ∈ Lat T := NecProof.plus_mem_Lat hSw hN le_rfl
  have hKN' : (N ⊔ Submodule.span ℂ {w}) ⊓ N' = N := NecProof.sup_span_inf_eq hNN'.le hwN'
  have hwK : w ∈ N ⊔ Submodule.span ℂ {w} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have hN''eq : N'' = N' ⊔ Submodule.span ℂ {w} :=
    sup_span_eq_of_cover h2.1.1 (hNN'.le hSw) hwN'' hwN'
  refine ⟨N ⊔ Submodule.span ℂ {w}, hK, le_sup_left,
    sup_le (hNN'.trans hN'N'').le ((Submodule.span_singleton_le_iff_mem _ _).2 hwN''), ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h] at hwK
    exact hwN' (hNN'.le hwK)
  · intro h
    rw [h] at hwK
    exact hwN' hwK
  · intro h
    apply huN
    rw [← hKN', h]
    exact Submodule.mem_inf.2 ⟨hN'N''.le huN', huN'⟩
  · intro M hM hNM hMN''
    have hMy : M ≤ N' ⊔ Submodule.span ℂ {w} := by
      rw [← hN''eq]
      exact hMN''
    have hMN' : M ⊓ N' = N ∨ M ⊓ N' = N' :=
      h1.1.1.2.2.2 _ (CorNecProof.inf_mem_Lat hM hN') (le_inf hNM hNN'.le) inf_le_right
    rcases NecProof.classify hfin hSw hwN' hN' hNN'.le hM hNM hMy with h | h
    · rcases h1.1.1.2.2.2 M hM hNM h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases hMN' with h' | h'
      · right
        right
        left
        rw [h, h']
      · right
        right
        right
        rw [h, h', ← hN''eq]

end Nec

end FinInv
