import ISP.Spec7
import ISP.Graph
import ISP.ThmD

/-!
# Auxiliary facts for Corollary 8.2 and Theorem E

General facts about a bounded operator `T` on a Hilbert space and its lattice `Lat T` of closed
invariant subspaces, used to derive Corollary 8.2(a)–(d), its quasinilpotent part, and Theorem E
from Theorem 8.1.

* `a ⊓ b` and the closed span `a ∨ b = latSup a b` of members of `Lat T` are in `Lat T`; `latSup a b`
  is the least closed subspace containing `a` and `b`.
* Each cover is a `1`-cover or an `∞`-cover (Lemma 2.1(b)). A `1`-cover `x ⋖ x'` has an eigenvalue
  `λ`, `(T − λ) x' ⊆ x`; if `T` is quasinilpotent, then `λ = 0`, since `T^m e − λ^m e ∈ x` for
  `e ∈ x' ⊖ x` gives `‖T^m‖ ≥ |λ|^m`, and Gelfand's formula gives `|λ| ≤ r(T) = 0`.
* Gap dimensions add up along chains: if all gaps `c_{i+1} ⊖ c_i` of a chain `c_0 ≤ ⋯ ≤ c_n` of
  closed subspaces are finite-dimensional, so is `c_n ⊖ c_0`.
* In a finite `Lat T`, for `m < c` there is a cover `m ⋖ c'` with `c' ≤ c`.
* The isomorphisms of Theorem 8.1 are onto, so every member of `[x, x' ∨ y]` is `w` or `w ∨ x'`
  for some `w ∈ [x, y]`, and dually.
* A lattice isomorphism `S ↦ M_S` of down-sets onto `Lat T` turns `∩` into `⊓` and `∪` into `∨`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

universe u

namespace CorNecProof

section LatFacts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}

theorem inf_mem_Lat {a b : Submodule ℂ H} (ha : a ∈ Lat T) (hb : b ∈ Lat T) : a ⊓ b ∈ Lat T := by
  refine ⟨?_, fun v hv => Submodule.mem_inf.mpr
    ⟨ha.2 v (Submodule.mem_inf.mp hv).1, hb.2 v (Submodule.mem_inf.mp hv).2⟩⟩
  rw [Submodule.coe_inf]
  exact ha.1.inter hb.1

theorem latSup_mem_Lat {a b : Submodule ℂ H} (ha : a ∈ Lat T) (hb : b ∈ Lat T) :
    latSup a b ∈ Lat T := by
  refine GraphCrit.topologicalClosure_mem_Lat fun v hv => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (ha.2 y hy) (hb.2 z hz)

theorem le_latSup_left (a b : Submodule ℂ H) : a ≤ latSup a b :=
  le_sup_left.trans (a ⊔ b).le_topologicalClosure

theorem le_latSup_right (a b : Submodule ℂ H) : b ≤ latSup a b :=
  le_sup_right.trans (a ⊔ b).le_topologicalClosure

theorem latSup_le {a b c : Submodule ℂ H} (hc : IsClosed (c : Set H)) (hac : a ≤ c)
    (hbc : b ≤ c) : latSup a b ≤ c :=
  (a ⊔ b).topologicalClosure_minimal (sup_le hac hbc) hc

theorem latSup_comm (a b : Submodule ℂ H) : latSup a b = latSup b a := by
  unfold latSup
  rw [sup_comm]

theorem latSup_bot_left {a : Submodule ℂ H} (ha : IsClosed (a : Set H)) : latSup ⊥ a = a :=
  le_antisymm (latSup_le ha bot_le le_rfl) (le_latSup_right ⊥ a)

end LatFacts

section Gaps

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- The gap of a cover is one-dimensional or infinite-dimensional (Lemma 2.1(b)). -/
theorem gap_one_or_inf {a b : Submodule ℂ H} (hcov : IsCoverIn T a b) :
    Module.finrank ℂ ↥(b ⊓ aᗮ) = 1 ∨ ¬ FiniteDimensional ℂ ↥(b ⊓ aᗮ) := by
  have hcl : IsClosed ((b ⊓ aᗮ : Submodule ℂ H) : Set H) := by
    rw [Submodule.coe_inf]
    exact hcov.2.1.1.inter (Submodule.isClosed_orthogonal a)
  have : CompleteSpace ↥(b ⊓ aᗮ) := hcl.completeSpace_coe
  exact (lem_gaps_b H T a b hcov).2

theorem isInfCover_of_not_dimOne {a b : Submodule ℂ H} (hcov : IsCoverIn T a b)
    (h1 : ¬ IsDimOneCover T a b) : IsInfCover T a b :=
  ⟨hcov, (gap_one_or_inf hcov).resolve_left fun hr => h1 ⟨hcov, hr⟩⟩

end Gaps

section Eigen

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- A `1`-cover `x ⋖ x'` has an eigenvalue: `(T − λ) x' ⊆ x` for some `λ`. -/
theorem exists_eigenvalue {x x' : Submodule ℂ H} (h1 : IsDimOneCover T x x') :
    ∃ μ : ℂ, IsOneCover T x x' μ := by
  obtain ⟨hcov, hrank⟩ := h1
  have : CompleteSpace ↥x := hcov.1.1.completeSpace_coe
  have hsup : x ⊔ xᗮ ⊓ x' = x' :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hcov.2.2.1.le
  obtain ⟨e, -, hspan⟩ := finrank_eq_one_iff'.mp hrank
  have hdecomp : ∀ v ∈ x', ∃ a ∈ x, ∃ t : ℂ, v = a + t • (e : H) := by
    intro v hv
    rw [← hsup] at hv
    obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨t, ht⟩ := hspan ⟨g, Submodule.mem_inf.mpr
      ⟨(Submodule.mem_inf.mp hg).2, (Submodule.mem_inf.mp hg).1⟩⟩
    have hgt : g = t • (e : H) := (congrArg Subtype.val ht).symm
    exact ⟨a, ha, t, by rw [hgt]⟩
  obtain ⟨a, ha, c, hc⟩ := hdecomp _ (hcov.2.1.2 _ (Submodule.mem_inf.mp e.2).1)
  refine ⟨c, ⟨hcov, hrank⟩, fun v hv => ?_⟩
  obtain ⟨a', ha', t, rfl⟩ := hdecomp v hv
  have hTe : T (e : H) - c • (e : H) = a := by
    rw [hc]
    abel
  have key : T (a' + t • (e : H)) - c • (a' + t • (e : H)) =
      (T a' - c • a') + t • (T (e : H) - c • (e : H)) := by
    rw [map_add, map_smul, smul_add, smul_sub, smul_smul, smul_smul, mul_comm c t]
    abel
  rw [key, hTe]
  exact x.add_mem (x.sub_mem (hcov.1.2 a' ha') (x.smul_mem c ha')) (x.smul_mem t ha)

/-- If `T` is quasinilpotent, every `1`-cover has eigenvalue `0`. -/
theorem eigenvalue_eq_zero (hqn : spectralRadius ℂ T = 0) {x x' : Submodule ℂ H} {μ : ℂ}
    (h1 : IsOneCover T x x' μ) : μ = 0 := by
  obtain ⟨⟨hcov, hrank⟩, hμ⟩ := h1
  obtain ⟨e, he0, -⟩ := finrank_eq_one_iff'.mp hrank
  have hex' : (e : H) ∈ x' := (Submodule.mem_inf.mp e.2).1
  have hexp : (e : H) ∈ xᗮ := (Submodule.mem_inf.mp e.2).2
  have hne : (e : H) ≠ 0 := fun h => he0 (Subtype.ext h)
  have hpow : ∀ m : ℕ, (T ^ m) (e : H) - μ ^ m • (e : H) ∈ x := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, one_smul, sub_self]
      exact x.zero_mem
    | succ m ih =>
      have key : (T ^ (m + 1)) (e : H) - μ ^ (m + 1) • (e : H) =
          T ((T ^ m) (e : H) - μ ^ m • (e : H)) + μ ^ m • (T (e : H) - μ • (e : H)) := by
        rw [pow_succ' T m, mul_apply_eq_comp, pow_succ μ m, map_sub, map_smul, smul_sub,
          smul_smul]
        abel
      rw [key]
      exact x.add_mem (hcov.1.2 _ ih) (x.smul_mem _ (hμ _ hex'))
  have hpos : 0 < ‖(e : H)‖ := norm_pos_iff.mpr hne
  have hee : ‖⟪(e : H), (e : H)⟫_ℂ‖ = ‖(e : H)‖ ^ 2 := by
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
  have hnorm : ∀ m : ℕ, ‖μ‖ ^ m ≤ ‖T ^ m‖ := by
    intro m
    have h0 : ⟪(e : H), (T ^ m) (e : H) - μ ^ m • (e : H)⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hpow m) hexp
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
    have h1 : ‖μ‖ ^ m * ‖(e : H)‖ ^ 2 ≤ ‖T ^ m‖ * ‖(e : H)‖ ^ 2 := by
      calc ‖μ‖ ^ m * ‖(e : H)‖ ^ 2 = ‖⟪(e : H), (T ^ m) (e : H)⟫_ℂ‖ := by
            rw [h0, norm_mul, norm_pow, hee]
        _ ≤ ‖(e : H)‖ * ‖(T ^ m) (e : H)‖ := norm_inner_le_norm _ _
        _ ≤ ‖(e : H)‖ * (‖T ^ m‖ * ‖(e : H)‖) :=
            mul_le_mul_of_nonneg_left ((T ^ m).le_opNorm _) (norm_nonneg _)
        _ = ‖T ^ m‖ * ‖(e : H)‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right h1 (pow_pos hpos 2)
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  rw [hqn] at hlim
  have hle : ENNReal.ofReal ‖μ‖ ≤ 0 := by
    refine ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    apply ENNReal.ofReal_le_ofReal
    have hn0 : n ≠ 0 := by omega
    calc ‖μ‖ = (‖μ‖ ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (norm_nonneg μ) hn0).symm
      _ ≤ ‖T ^ n‖ ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) (hnorm n) (by positivity)
      _ = ‖T ^ n‖ ^ (1 / n : ℝ) := by rw [one_div]
  have h0 : ‖μ‖ ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hle (zero_le ..))
  exact norm_le_zero_iff.mp h0

/-- For quasinilpotent `T`, every `1`-cover has eigenvalue `0`. -/
theorem oneCover_zero (hqn : spectralRadius ℂ T = 0) {x x' : Submodule ℂ H}
    (h1 : IsDimOneCover T x x') : IsOneCover T x x' 0 := by
  obtain ⟨μ, hμ⟩ := exists_eigenvalue h1
  have h0 := eigenvalue_eq_zero hqn hμ
  rw [h0] at hμ
  exact hμ

end Eigen

section Chains

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem cover_chain_mono {n : ℕ} {c : ℕ → Submodule ℂ H}
    (hc : ∀ i < n, IsCoverIn T (c i) (c (i + 1))) : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j := by
  intro i j hij hjn
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hc j (by omega)).2.2.1.le
    · obtain rfl : i = j + 1 := le_antisymm hij h
      exact le_rfl

/-- Gap dimensions add up along chains: if `c 0 ≤ c 1 ≤ ⋯ ≤ c n` are closed and every gap
`c (i+1) ⊖ c i` is finite-dimensional, then so is `c j ⊖ c 0` for `j ≤ n`. -/
theorem finiteDimensional_chain_gap {n : ℕ} {c : ℕ → Submodule ℂ H}
    (hcl : ∀ i < n, IsClosed (c i : Set H)) (hmono : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j)
    (hfd : ∀ i < n, FiniteDimensional ℂ ↥(c (i + 1) ⊓ (c i)ᗮ)) :
    ∀ j ≤ n, FiniteDimensional ℂ ↥(c j ⊓ (c 0)ᗮ) := by
  intro j hjn
  induction j with
  | zero =>
    rw [Submodule.inf_orthogonal_eq_bot]
    infer_instance
  | succ j ih =>
    have ih' := ih (by omega)
    have hfd' := hfd j (by omega)
    have : CompleteSpace ↥(c j) := (hcl j (by omega)).completeSpace_coe
    have hle : c (j + 1) ⊓ (c 0)ᗮ ≤ (c j ⊓ (c 0)ᗮ) ⊔ (c (j + 1) ⊓ (c j)ᗮ) := by
      intro v hv
      obtain ⟨hv1, hv0⟩ := Submodule.mem_inf.mp hv
      obtain ⟨p, hp, q, hq, rfl⟩ := (c j).exists_add_mem_mem_orthogonal v
      have hq1 : q ∈ c (j + 1) := by
        have := (c (j + 1)).sub_mem hv1 (hmono j (j + 1) (by omega) (by omega) hp)
        rwa [add_sub_cancel_left] at this
      have hp0 : p ∈ (c 0)ᗮ := by
        have hq0 : q ∈ (c 0)ᗮ := Submodule.orthogonal_le (hmono 0 j (by omega) (by omega)) hq
        have := (c 0)ᗮ.sub_mem hv0 hq0
        rwa [add_sub_cancel_right] at this
      exact Submodule.add_mem_sup (Submodule.mem_inf.mpr ⟨hp, hp0⟩)
        (Submodule.mem_inf.mpr ⟨hq1, hq⟩)
    exact Submodule.finiteDimensional_of_le hle

end Chains

section Finite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}

/-- In a finite `Lat T`, for `m < c` there is a cover `m ⋖ c'` with `c' ≤ c`. -/
theorem exists_cover_le (hfin : (Lat T).Finite) {m c : Submodule ℂ H} (hm : m ∈ Lat T)
    (hc : c ∈ Lat T) (hmc : m < c) : ∃ c', IsCoverIn T m c' ∧ c' ≤ c := by
  have hS : ({w | w ∈ Lat T ∧ m < w} : Set (Submodule ℂ H)).Finite :=
    hfin.subset fun w hw => hw.1
  obtain ⟨c', hc'c, hmin⟩ :=
    hS.exists_le_minimal (show c ∈ {w | w ∈ Lat T ∧ m < w} from ⟨hc, hmc⟩)
  refine ⟨c', ⟨hm, hmin.1.1, hmin.1.2, fun L hL hmL hLc' => ?_⟩, hc'c⟩
  rcases eq_or_lt_of_le hmL with h | h
  · exact Or.inl h.symm
  · exact Or.inr (le_antisymm hLc' (hmin.2 ⟨hL, h⟩ hLc'))

end Finite

section Image

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}

/-- Every member of `[x, x' ∨ y]` is `w` or `w ∨ x'` for some `w ∈ [x, y]`. -/
theorem image_a {x x' y : Submodule ℂ H}
    (e : (↥(latIcc T x y) × Bool) ≃o ↥(latIcc T x (latSup x' y)))
    (he : ∀ w : ↥(latIcc T x y), (e (w, false) : Submodule ℂ H) = w ∧
      (e (w, true) : Submodule ℂ H) = latSup (w : Submodule ℂ H) x')
    {v : Submodule ℂ H} (hv : v ∈ latIcc T x (latSup x' y)) :
    ∃ w ∈ latIcc T x y, v = w ∨ v = latSup w x' := by
  obtain ⟨⟨w, b⟩, hwb⟩ := e.surjective ⟨v, hv⟩
  refine ⟨w, w.2, ?_⟩
  cases b with
  | false =>
    left
    rw [← (he w).1, hwb]
  | true =>
    right
    rw [← (he w).2, hwb]

/-- Every member of `[x ∧ z, x']` is `w` or `w ∧ x` for some `w ∈ [z, x']`. -/
theorem image_b {x x' z : Submodule ℂ H}
    (e : (↥(latIcc T z x') × Bool) ≃o ↥(latIcc T (x ⊓ z) x'))
    (he : ∀ w : ↥(latIcc T z x'), (e (w, true) : Submodule ℂ H) = w ∧
      (e (w, false) : Submodule ℂ H) = (w : Submodule ℂ H) ⊓ x)
    {v : Submodule ℂ H} (hv : v ∈ latIcc T (x ⊓ z) x') :
    ∃ w ∈ latIcc T z x', v = w ∨ v = w ⊓ x := by
  obtain ⟨⟨w, b⟩, hwb⟩ := e.surjective ⟨v, hv⟩
  refine ⟨w, w.2, ?_⟩
  cases b with
  | false =>
    right
    rw [← (he w).2, hwb]
  | true =>
    left
    rw [← (he w).1, hwb]

end Image

section Downset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
  {P : Type*} [PartialOrder P] {M : Set P → Submodule ℂ H}

theorem ds_le_iff (hM : IsDownsetIso T M) {S S' : Set P} (hS : IsLowerSet S)
    (hS' : IsLowerSet S') : M S ≤ M S' ↔ S ⊆ S' :=
  (hM.2.2 S S' hS hS').symm

theorem ds_inj (hM : IsDownsetIso T M) {S S' : Set P} (hS : IsLowerSet S) (hS' : IsLowerSet S')
    (h : M S = M S') : S = S' :=
  Set.Subset.antisymm ((ds_le_iff hM hS hS').1 h.le) ((ds_le_iff hM hS' hS).1 h.ge)

theorem ds_inf (hM : IsDownsetIso T M) {S S' : Set P} (hS : IsLowerSet S) (hS' : IsLowerSet S') :
    M S ⊓ M S' = M (S ∩ S') := by
  apply le_antisymm
  · obtain ⟨Z, hZ, hZeq⟩ := hM.2.1 (M S ⊓ M S') (inf_mem_Lat (hM.1 S hS) (hM.1 S' hS'))
    rw [← hZeq]
    apply (ds_le_iff hM hZ (hS.inter hS')).2
    have h1 : M Z ≤ M S := by rw [hZeq]; exact inf_le_left
    have h2 : M Z ≤ M S' := by rw [hZeq]; exact inf_le_right
    exact Set.subset_inter ((ds_le_iff hM hZ hS).1 h1) ((ds_le_iff hM hZ hS').1 h2)
  · exact le_inf ((ds_le_iff hM (hS.inter hS') hS).2 Set.inter_subset_left)
      ((ds_le_iff hM (hS.inter hS') hS').2 Set.inter_subset_right)

theorem ds_sup (hM : IsDownsetIso T M) {S S' : Set P} (hS : IsLowerSet S) (hS' : IsLowerSet S') :
    latSup (M S) (M S') = M (S ∪ S') := by
  apply le_antisymm
  · exact latSup_le (hM.1 _ (hS.union hS')).1 ((ds_le_iff hM hS (hS.union hS')).2
      Set.subset_union_left) ((ds_le_iff hM hS' (hS.union hS')).2 Set.subset_union_right)
  · obtain ⟨Z, hZ, hZeq⟩ :=
      hM.2.1 (latSup (M S) (M S')) (latSup_mem_Lat (hM.1 S hS) (hM.1 S' hS'))
    rw [← hZeq]
    apply (ds_le_iff hM (hS.union hS') hZ).2
    have h1 : M S ≤ M Z := by rw [hZeq]; exact le_latSup_left _ _
    have h2 : M S' ≤ M Z := by rw [hZeq]; exact le_latSup_right _ _
    exact Set.union_subset ((ds_le_iff hM hS hZ).1 h1) ((ds_le_iff hM hS' hZ).1 h2)

/-- The elements strictly below `p` or `q`. -/
def belowTwo (p q : P) : Set P := {r | r < p ∨ r < q}

theorem isLowerSet_belowTwo (p q : P) : IsLowerSet (belowTwo p q) := by
  intro a b hba ha
  rcases ha with ha | ha
  · exact Or.inl (lt_of_le_of_lt hba ha)
  · exact Or.inr (lt_of_le_of_lt hba ha)

theorem isLowerSet_insert_belowTwo_left (p q : P) : IsLowerSet (insert p (belowTwo p q)) := by
  intro a b hba ha
  rcases ha with ha | ha
  · rw [ha] at hba
    rcases lt_or_eq_of_le hba with hlt | heq
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq
  · exact Or.inr (isLowerSet_belowTwo p q hba ha)

theorem isLowerSet_insert_belowTwo_right (p q : P) : IsLowerSet (insert q (belowTwo p q)) := by
  intro a b hba ha
  rcases ha with ha | ha
  · rw [ha] at hba
    rcases lt_or_eq_of_le hba with hlt | heq
    · exact Or.inr (Or.inr hlt)
    · exact Or.inl heq
  · exact Or.inr (isLowerSet_belowTwo p q hba ha)

theorem isLowerSet_insert_inter {p : P} {S R : Set P} (hpS : IsLowerSet (insert p S))
    (hpR : IsLowerSet (insert p R)) : IsLowerSet (insert p (S ∩ R)) := by
  rw [Set.insert_inter_distrib]
  exact hpS.inter hpR

end Downset

/-- Three distinct indices in `Fin k`, `k ≥ 3`. -/
theorem exists_two_others {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    ∃ j l : Fin k, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  have hcard : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.mp hcard
  exact ⟨j, l, (Finset.ne_of_mem_erase hj).symm, (Finset.ne_of_mem_erase hl).symm, hjl⟩

end CorNecProof

end ISP
