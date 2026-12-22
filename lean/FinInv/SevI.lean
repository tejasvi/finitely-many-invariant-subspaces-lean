import FinInv.SevH

/-!
# Theorem 6.1: the covers of `Lat (T|_𝓡)`

* `finrank_gap_one`: if `L ⋖ L'` in `Lat S` and `(S − μ) L' ⊆ L`, the gap `L' ⊖ L` is one-dimensional. Indeed
  `L + ℂx` is closed and invariant for every `x ∈ L' ⊖ L`.
* `sh_le_of_step`: let `A ≤ B` in `Lat Sh_μ` have the same first coordinate under `φ_μ`, with second coordinates
  differing by one. Then `Sh_μ B ⊆ A`. Otherwise `B = Sh_μ B + A`, hence `B = Sh_μ^r B + A ⊆ 𝒳 + A = A`.
* `step_of_cov`: a cover `L ⋖ L'` of `Lat (T|_𝓡)` with `m(L) = m(L')` raises exactly one coordinate `i_μ`, and by one.
  Then `(T − μ) L' ⊆ L` (`sub_smul_mem_of_step`).
* `not_fd_of_ne`: if `L ≤ L'` and `m(L) ≠ m(L')`, then `L' ⊖ L` is infinite-dimensional. Otherwise
  `H_{m(L')} ⊆ H_{m(L)} + F` with `F` finite-dimensional, which is impossible because the gaps of `Lat T` are
  infinite-dimensional (`not_le_sup_fd`).
* `cov_iff`, `cov_ne`: the cover clauses of Theorem 6.1 for the isomorphism `phiIso`.
-/

namespace FinInv
namespace Sev

open ISP Polynomial

universe u

section Gen

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {S : V →L[ℂ] V}

/-- A cover `L ⋖ L'` of `Lat S` with `(S − μ) L' ⊆ L` has a one-dimensional gap. -/
lemma finrank_gap_one {L L' : ↥(Lat S)} (hcov : L ⋖ L') {μ : ℂ} (hμ : ∀ x ∈ L'.val, S x - μ • x ∈ L.val) :
    Module.finrank ℂ ↥(L'.val ⊓ L.valᗮ) = 1 := by
  have hLc : IsClosed (L.val : Set V) := L.2.1
  have : CompleteSpace ↥L.val := hLc.completeSpace_coe
  have hsup : L.val ⊔ L.valᗮ ⊓ L'.val = L'.val := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hcov.le
  have hne : L'.val ⊓ L.valᗮ ≠ ⊥ := by
    intro h0
    rw [inf_comm, h0, sup_bot_eq] at hsup
    exact hcov.lt.ne (Subtype.ext hsup)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxL' : x ∈ L'.val := (Submodule.mem_inf.1 hx).1
  have hxo : x ∈ L.valᗮ := (Submodule.mem_inf.1 hx).2
  have horth : ∀ z ∈ L.val, z ∈ L.valᗮ → z = 0 := fun z hz hz' => by
    have hzz : z ∈ L.val ⊓ L.valᗮ := Submodule.mem_inf.2 ⟨hz, hz'⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hzz
    exact (Submodule.mem_bot ℂ).1 hzz
  have hWc : IsClosed ((L.val ⊔ ℂ ∙ x : Submodule ℂ V) : Set V) :=
    Submodule.isClosed_sup_finiteDimensional _ _ hLc
  have hWinv : ∀ y ∈ L.val ⊔ ℂ ∙ x, S y ∈ L.val ⊔ ℂ ∙ x := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [map_add, map_smul]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (L.2.2 a ha)) (Submodule.smul_mem _ c ?_)
    have h1 : S x - μ • x + μ • x ∈ L.val ⊔ ℂ ∙ x :=
      Submodule.add_mem _ (Submodule.mem_sup_left (hμ x hxL'))
        (Submodule.mem_sup_right (Submodule.smul_mem _ μ (Submodule.mem_span_singleton_self x)))
    rwa [sub_add_cancel] at h1
  have hWmem : (L.val ⊔ ℂ ∙ x) ∈ Lat S := ⟨hWc, hWinv⟩
  have hxW : x ∈ L.val ⊔ ℂ ∙ x := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hLW : L < ⟨_, hWmem⟩ := by
    refine lt_of_le_of_ne (show L.val ≤ L.val ⊔ ℂ ∙ x from le_sup_left) fun h => hx0 (horth x ?_ hxo)
    have h2 : L.val = L.val ⊔ ℂ ∙ x := congrArg Subtype.val h
    rw [h2]
    exact hxW
  have hWL' : (⟨_, hWmem⟩ : ↥(Lat S)) ≤ L' :=
    show L.val ⊔ ℂ ∙ x ≤ L'.val from sup_le hcov.le ((Submodule.span_singleton_le_iff_mem _ _).2 hxL')
  have hWeq : L.val ⊔ ℂ ∙ x = L'.val := by
    by_contra hne'
    exact hcov.2 hLW (lt_of_le_of_ne hWL' fun h => hne' (congrArg Subtype.val h))
  have hspan : L'.val ⊓ L.valᗮ = ℂ ∙ x := by
    apply le_antisymm
    · intro z hz
      have hzW : z ∈ L.val ⊔ ℂ ∙ x := by
        rw [hWeq]
        exact (Submodule.mem_inf.1 hz).1
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hzW
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have ha' : a ∈ L.valᗮ := by
        have h3 : a = z - c • x := by
          rw [← hab]
          abel
        rw [h3]
        exact Submodule.sub_mem _ (Submodule.mem_inf.1 hz).2 (Submodule.smul_mem _ c hxo)
      rw [← hab, horth a ha ha', zero_add]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hx
  rw [hspan]
  exact finrank_span_singleton hx0

end Gen

section Pow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- If `B ⊆ S B + A` and `S A ⊆ A`, then `B ⊆ S^n B + A` for all `n`. -/
lemma le_map_pow_sup (S : V →L[ℂ] V) {A B : Submodule ℂ V} (hA : ∀ a ∈ A, S a ∈ A)
    (h : B ≤ B.map (S : V →ₗ[ℂ] V) ⊔ A) (n : ℕ) : B ≤ B.map ((S ^ n : V →L[ℂ] V) : V →ₗ[ℂ] V) ⊔ A := by
  have hAn : ∀ k : ℕ, ∀ a ∈ A, (S ^ k) a ∈ A := by
    intro k
    induction k with
    | zero => intro a ha; rw [pow_zero, one_apply_eq_self]; exact ha
    | succ k ih => intro a ha; rw [pow_succ', mul_apply_eq_comp]; exact hA _ (ih a ha)
  induction n with
  | zero =>
    intro x hx
    refine Submodule.mem_sup_left ⟨x, hx, ?_⟩
    show (S ^ 0) x = x
    rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    intro x hx
    obtain ⟨y, ⟨b, hb, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 (ih hx)
    obtain ⟨y', ⟨b', hb', rfl⟩, a', ha', hba⟩ := Submodule.mem_sup.1 (h hb)
    refine Submodule.mem_sup.2 ⟨(S ^ (n + 1)) b', ⟨b', hb', rfl⟩, (S ^ n) a' + a, A.add_mem (hAn n a' ha') ha, ?_⟩
    have hba' : S b' + a' = b := hba
    show (S ^ (n + 1)) b' + ((S ^ n) a' + a) = (S ^ n) b + a
    rw [← hba', map_add, pow_succ, mul_apply_eq_comp, add_assoc]

end Pow

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {r : ℕ}

/-- If `m < m'`, then `H_{m'} ⊄ H_m + F` for every finite-dimensional `F`. -/
lemma not_le_sup_fd [CompleteSpace H] (hb : GPBase T Hm) {m m' : D.M} (hlt : m < m') (F : Submodule ℂ H)
    [FiniteDimensional ℂ F] : ¬ Hm m' ≤ Hm m ⊔ F := by
  intro h
  obtain ⟨m₁, hcov, hle⟩ := exists_covBy_le_of_lt hlt
  apply hb.gaps _ _ (GenPos.coverIn_of_covBy hb hcov)
  have : CompleteSpace ↥(Hm m) := (hm_mem_lat hb m).1.completeSpace_coe
  have hsub : Hm m₁ ⊓ (Hm m)ᗮ ≤ F.map ((Hm m)ᗮ.starProjection : H →ₗ[ℂ] H) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.1 (h ((GenPos.le_iff hb m₁ m').2 hle hx1))
    refine ⟨f, hf, ?_⟩
    have h1 : (Hm m)ᗮ.starProjection (a + f) = a + f := Submodule.starProjection_eq_self_iff.2 hx2
    rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero ha, zero_add] at h1
    exact h1
  exact Submodule.finiteDimensional_of_le hsub

section One

variable {μ : ℂ} (Eμ : EigData T D Hm μ r)

/-- Between two elements of `Lat Sh` with equal first coordinates and second coordinates `i, i + 1` there is
nothing else. -/
lemma eig_between_eq (hk : ∀ a, D.κ μ a a = 0) {A B W : ↥(Lat Eμ.Sh)} (hAW : A ≤ W) (hWB : W ≤ B)
    (hfst : (Eμ.φ A).val.1 = (Eμ.φ B).val.1) (hsnd : (Eμ.φ B).val.2 = (Eμ.φ A).val.2 + 1) : W = A ∨ W = B := by
  have hk' : ∀ a, (gapDatumOf D μ).κ a a = 0 := hk
  obtain ⟨h1, h2⟩ := (Eμ.φ_le A W).1 hAW
  obtain ⟨h3, h4⟩ := (Eμ.φ_le W B).1 hWB
  have hfW : (Eμ.φ W).val.1 = (Eμ.φ A).val.1 := le_antisymm (h3.trans_eq hfst.symm) h1
  rw [hfW, hk', zero_add] at h2
  rw [hfW, hfst, hk', zero_add, hsnd] at h4
  rcases Nat.lt_or_ge (Eμ.φ W).val.2 ((Eμ.φ A).val.2 + 1) with h | h
  · exact Or.inl (Eμ.φ.injective (Subtype.ext (Prod.ext hfW (by omega))))
  · exact Or.inr (Eμ.φ.injective (Subtype.ext (Prod.ext (hfW.trans hfst) (by omega))))

/-- With `A, B` as in `eig_between_eq` and `A ≤ B`, `Sh B ⊆ A`. -/
lemma sh_le_of_step (hb : GPBase T Hm) (hk : ∀ a, D.κ μ a a = 0) {A B : ↥(Lat Eμ.Sh)} (hAB : A ≤ B)
    (hfst : (Eμ.φ A).val.1 = (Eμ.φ B).val.1) (hsnd : (Eμ.φ B).val.2 = (Eμ.φ A).val.2 + 1) :
    ∀ x ∈ B.val, Eμ.Sh x ∈ A.val := by
  have hAB' : A.val ≤ B.val := hAB
  have hXA : Xe Eμ (Eμ.φ A).val.1 ≤ A.val := (Eμ.φ_mem A).1
  have hBY : B.val ≤ Ye Eμ (Eμ.φ A).val.1 := by
    rw [hfst]
    exact (Eμ.φ_mem B).2.1
  have hmapB : B.val.map (Eμ.Sh : Eμ.R →ₗ[ℂ] Eμ.R) ≤ B.val := by
    rintro _ ⟨b, hb', rfl⟩
    exact B.2.2 b hb'
  have hWmem : B.val.map (Eμ.Sh : Eμ.R →ₗ[ℂ] Eμ.R) ⊔ A.val ∈ Lat Eμ.Sh := by
    refine ⟨isClosed_between Eμ hb _ (hXA.trans le_sup_right) (sup_le (hmapB.trans hBY) (hAB'.trans hBY)),
      fun x hx => ?_⟩
    obtain ⟨a, ⟨b, hb', rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Eμ.Sh b, B.2.2 b hb', rfl⟩ (A.2.2 c hc)
  rcases eig_between_eq Eμ hk (W := ⟨_, hWmem⟩)
      (show A.val ≤ B.val.map (Eμ.Sh : Eμ.R →ₗ[ℂ] Eμ.R) ⊔ A.val from le_sup_right)
      (show B.val.map (Eμ.Sh : Eμ.R →ₗ[ℂ] Eμ.R) ⊔ A.val ≤ B.val from sup_le hmapB hAB') hfst hsnd with h | h
  · have hv : B.val.map (Eμ.Sh : Eμ.R →ₗ[ℂ] Eμ.R) ⊔ A.val = A.val := congrArg Subtype.val h
    intro x hx
    rw [← hv]
    exact Submodule.mem_sup_left ⟨x, hx, rfl⟩
  · have hv : B.val.map (Eμ.Sh : Eμ.R →ₗ[ℂ] Eμ.R) ⊔ A.val = B.val := congrArg Subtype.val h
    have key := le_map_pow_sup Eμ.Sh A.2.2 hv.ge r
    have hBA : B.val ≤ A.val := by
      refine key.trans (sup_le ?_ le_rfl)
      rintro _ ⟨b, hb', rfl⟩
      exact hXA (shpow_Ye_le_Xe Eμ _ (hBY hb'))
    intro x hx
    exact hBA (B.2.2 x hx)

end One

lemma YC_inv (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r) (hb : GPBase T Hm) {m : D.M} {y : ↥(CombR E)}
    (hy : y ∈ YC E m) : SC E y ∈ YC E m := by
  show XC E (SC E y) ∈ Hm m
  rw [XC_SC]
  exact (hm_mem_lat hb m).2 _ hy

/-- The orthogonal complement in `𝓡`. -/
noncomputable abbrev perpC (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r) (N : Submodule ℂ ↥(CombR E)) :
    Submodule ℂ ↥(CombR E) :=
  @Submodule.orthogonal ℂ ↥(CombR E) _ _ _ N

section Cov

variable (E : ∀ μ : D.Λ, EigData T D Hm μ.1 r) [CompleteSpace H] (hL : LiftHyp E) (hb : GPBase T Hm)
  {e : D.Λ → ℂ[X]} (he : CRTHyp D r e)

include he in
lemma mem_of_coordsL (L : ↥(LatC E)) {y : ↥(CombR E)} (hy : y ∈ YC E (mOf E hL hb L))
    (hc : ∀ μ, πC E μ y ∈ Lmu E L.val μ (mOf E hL hb L)) : y ∈ L.val := by
  choose l hl hyl using fun μ => exists_coord E (hc μ)
  exact mem_of_coords E hL he hb L.2.2 (mOf_spec E hL hb L).1 (mOf_spec E hL hb L).2 hy l hl hyl

/-- A cover with equal first coordinates raises exactly one coordinate, by one. -/
lemma step_of_cov (hD : IsGapData D) {L L' : ↥(LatC E)} (hcov : L ⋖ L') (hm : mOf E hL hb L = mOf E hL hb L') :
    ∃ μ : D.Λ, (phiIso E hL hb he L').val.2 μ = (phiIso E hL hb he L).val.2 μ + 1 ∧
      ∀ ν, ν ≠ μ → (phiIso E hL hb he L').val.2 ν = (phiIso E hL hb he L).val.2 ν := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = phiIso E hL hb he L := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = phiIso E hL hb he L' := ⟨_, rfl⟩
  rw [← hu, ← hv]
  have huv : u ≤ v := by
    rw [hu, hv]
    exact (phiIso E hL hb he).le_iff_le.2 hcov.le
  have hfst : u.val.1 = v.val.1 := by
    rw [hu, hv]
    exact hm
  have hk : ∀ μ : D.Λ, D.κ μ.1 u.val.1 v.val.1 = 0 := fun μ => by
    rw [← hfst]
    exact (hD μ.1 μ.2).1 _
  obtain ⟨-, huv2⟩ := huv
  have hle : ∀ μ, u.val.2 μ ≤ v.val.2 μ := fun μ => by
    have h1 := huv2 μ
    rw [hk μ, zero_add] at h1
    exact h1
  have hne : u ≠ v := by
    intro h
    apply hcov.lt.ne
    apply (phiIso E hL hb he).injective
    rw [← hu, ← hv, h]
  obtain ⟨μ, hμ⟩ : ∃ μ, u.val.2 μ < v.val.2 μ := by
    by_contra hcon
    exact hne (Subtype.ext (Prod.ext hfst (funext fun μ => le_antisymm (hle μ) (not_lt.1 fun h => hcon ⟨μ, h⟩))))
  have hw : ∀ ν, Function.update u.val.2 μ (u.val.2 μ + 1) ν ≤ D.k ν.1 u.val.1 := by
    intro ν
    by_cases h : ν = μ
    · subst h
      rw [Function.update_self, hfst]
      have := v.2 ν
      omega
    · rw [Function.update_of_ne h]
      exact u.2 ν
  obtain ⟨w, hwdef⟩ : ∃ w : GLat D, w = ⟨(u.val.1, Function.update u.val.2 μ (u.val.2 μ + 1)), hw⟩ := ⟨_, rfl⟩
  have hw1 : w.val.1 = u.val.1 := by rw [hwdef]
  have hw2 : ∀ ν, w.val.2 ν = Function.update u.val.2 μ (u.val.2 μ + 1) ν := fun ν => by rw [hwdef]
  have huw : u ≤ w := by
    refine ⟨hw1.ge, fun ν => ?_⟩
    rw [hw1, (hD ν.1 ν.2).1, zero_add, hw2]
    by_cases h : ν = μ
    · subst h
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne h]
  have hwv : w ≤ v := by
    refine ⟨hw1.trans_le hfst.le, fun ν => ?_⟩
    rw [hw1, hk ν, zero_add, hw2]
    by_cases h : ν = μ
    · subst h
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne h]
      exact hle ν
  have hLP : L ≤ (phiIso E hL hb he).symm w := by
    rw [← (phiIso E hL hb he).le_iff_le, OrderIso.apply_symm_apply, ← hu]
    exact huw
  have hPL' : (phiIso E hL hb he).symm w ≤ L' := by
    rw [← (phiIso E hL hb he).le_iff_le, OrderIso.apply_symm_apply, ← hv]
    exact hwv
  have hPne : (phiIso E hL hb he).symm w ≠ L := by
    intro h
    have h2 : w = u := by rw [hu, ← h, OrderIso.apply_symm_apply]
    have h3 := hw2 μ
    rw [h2, Function.update_self] at h3
    omega
  have hPeq : (phiIso E hL hb he).symm w = L' := by
    by_contra hne'
    exact hcov.2 (lt_of_le_of_ne hLP (Ne.symm hPne)) (lt_of_le_of_ne hPL' hne')
  have hwv' : w = v := by rw [hv, ← hPeq, OrderIso.apply_symm_apply]
  refine ⟨μ, ?_, fun ν hν => ?_⟩
  · rw [← hwv', hw2, Function.update_self]
  · rw [← hwv', hw2, Function.update_of_ne hν]

/-- At a unit step in the coordinate `μ`, the spaces `L_ν` for `ν ≠ μ` agree. -/
lemma Lmu_eq_of_snd {L L' : ↥(LatC E)} (hm : mOf E hL hb L = mOf E hL hb L') {ν : D.Λ}
    (hj : (phiIso E hL hb he L').val.2 ν = (phiIso E hL hb he L).val.2 ν) :
    Lmu E L'.val ν (mOf E hL hb L') = Lmu E L.val ν (mOf E hL hb L) := by
  have h : (E ν).φ (LmuL E hL hb L ν) = (E ν).φ (LmuL E hL hb L' ν) :=
    Subtype.ext (Prod.ext (by rw [fst_phi_LmuL, fst_phi_LmuL, hm]) hj.symm)
  exact congrArg Subtype.val ((E ν).φ.injective h).symm

/-- At a unit step in the coordinate `μ`, `(T − μ) L' ⊆ L`. -/
lemma sub_smul_mem_of_step (hD : IsGapData D) {L L' : ↥(LatC E)} (hLL' : L ≤ L')
    (hm : mOf E hL hb L = mOf E hL hb L') {μ : D.Λ}
    (hj : (phiIso E hL hb he L').val.2 μ = (phiIso E hL hb he L).val.2 μ + 1)
    (hj' : ∀ ν, ν ≠ μ → (phiIso E hL hb he L').val.2 ν = (phiIso E hL hb he L).val.2 ν) :
    ∀ y ∈ L'.val, SC E y - μ.1 • y ∈ L.val := by
  intro y hy
  have hyY : y ∈ YC E (mOf E hL hb L) := by
    rw [hm]
    exact (mOf_spec E hL hb L').2 hy
  refine mem_of_coordsL E hL hb he L ((YC E _).sub_mem (YC_inv E hb hyY) ((YC E _).smul_mem _ hyY)) fun ν => ?_
  have hx : πC E ν y ∈ Lmu E L'.val ν (mOf E hL hb L') := Submodule.mem_sup_left ⟨y, hy, rfl⟩
  rw [map_sub, map_smul, πC_SC, add_apply, smul_apply, one_apply_eq_self]
  by_cases hν : ν = μ
  · subst hν
    rw [add_sub_cancel_right]
    have hfst : ((E ν).φ (LmuL E hL hb L ν)).val.1 = ((E ν).φ (LmuL E hL hb L' ν)).val.1 := by
      rw [fst_phi_LmuL, fst_phi_LmuL, hm]
    exact sh_le_of_step (E ν) hb (hD ν.1 ν.2).1 ((LmuL_mono E hL hb hLL').2 ν) hfst hj _ hx
  · rw [Lmu_eq_of_snd E hL hb he hm (hj' ν hν)] at hx
    have hlat := (LmuL E hL hb L ν).2
    exact Submodule.sub_mem _ (Submodule.add_mem _ (hlat.2 _ hx) (Submodule.smul_mem _ _ hx))
      (Submodule.smul_mem _ _ hx)

omit he in
/-- If `L ≤ L'` and `m(L) ≠ m(L')`, the gap `L' ⊖ L` is infinite-dimensional. -/
lemma not_fd_of_ne {L L' : ↥(LatC E)} (h : L ≤ L') (hm : mOf E hL hb L ≠ mOf E hL hb L') :
    ¬ FiniteDimensional ℂ ↥(L'.val ⊓ perpC E L.val) := by
  intro hfd
  have hlt : mOf E hL hb L < mOf E hL hb L' := lt_of_le_of_ne (LmuL_mono E hL hb h).1 hm
  have : CompleteSpace ↥L.val := L.2.1.completeSpace_coe
  have hsup : L.val ⊔ perpC E L.val ⊓ L'.val = L'.val :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (𝕜 := ℂ) (E := ↥(CombR E)) h
  have : FiniteDimensional ℂ ↥(perpC E L.val ⊓ L'.val) := by
    rw [inf_comm]
    exact hfd
  apply not_le_sup_fd hb hlt ((perpC E L.val ⊓ L'.val).map (XC E : ↥(CombR E) →ₗ[ℂ] H))
  rw [← mOf_clos E hL hb L', ← mOf_clos E hL hb L]
  refine Submodule.topologicalClosure_minimal _ ?_
    (Submodule.isClosed_sup_finiteDimensional _ _ (Submodule.isClosed_topologicalClosure _))
  rintro _ ⟨y, hy, rfl⟩
  rw [← hsup] at hy
  obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  exact Submodule.add_mem_sup (Submodule.le_topologicalClosure _ ⟨a, ha, rfl⟩) ⟨g, hg, rfl⟩

/-- Theorem 6.1, covers with a finite label: the gap is one-dimensional with `(T − μ) L' ⊆ L` iff the cover is the
unit step in the coordinate `μ`. -/
theorem cov_iff (hD : IsGapData D) {L L' : ↥(LatC E)} (hcov : L ⋖ L') (μ : ℂ) :
    (Module.finrank ℂ ↥(L'.val ⊓ perpC E L.val) = 1 ∧ ∀ x ∈ L'.val, SC E x - μ • x ∈ L.val) ↔
      ∃ h : μ ∈ D.Λ, (phiIso E hL hb he L).val.1 = (phiIso E hL hb he L').val.1 ∧
        (phiIso E hL hb he L').val.2 ⟨μ, h⟩ = (phiIso E hL hb he L).val.2 ⟨μ, h⟩ + 1 ∧
        ∀ ν : D.Λ, ν ≠ ⟨μ, h⟩ → (phiIso E hL hb he L').val.2 ν = (phiIso E hL hb he L).val.2 ν := by
  constructor
  · rintro ⟨hfin, hS⟩
    have hm : mOf E hL hb L = mOf E hL hb L' := by
      by_contra hne
      exact not_fd_of_ne E hL hb hcov.le hne (FiniteDimensional.of_finrank_pos (by rw [hfin]; exact one_pos))
    obtain ⟨ν, hj, hj'⟩ := step_of_cov E hL hb he hD hcov hm
    have hS' := sub_smul_mem_of_step E hL hb he hD hcov.le hm hj hj'
    have hμν : μ = ν.1 := by
      by_contra hne
      apply hcov.lt.not_ge
      intro x hx
      have h1 := Submodule.sub_mem _ (hS' x hx) (hS x hx)
      have h2 : SC E x - ν.1 • x - (SC E x - μ • x) = (μ - ν.1) • x := by
        rw [sub_smul]
        abel
      rw [h2] at h1
      have h3 := Submodule.smul_mem _ (μ - ν.1)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h3
    subst hμν
    exact ⟨ν.2, hm, hj, hj'⟩
  · rintro ⟨h, hm, hj, hj'⟩
    have hS := sub_smul_mem_of_step E hL hb he hD hcov.le hm hj hj'
    exact ⟨finrank_gap_one hcov hS, hS⟩

/-- Theorem 6.1, the other covers: if the first coordinates differ, the gap is infinite-dimensional. -/
theorem cov_ne {L L' : ↥(LatC E)} (hcov : L ⋖ L')
    (hne : (phiIso E hL hb he L).val.1 ≠ (phiIso E hL hb he L').val.1) :
    ¬ FiniteDimensional ℂ ↥(L'.val ⊓ perpC E L.val) :=
  not_fd_of_ne E hL hb hcov.le hne

end Cov

end Sev
end FinInv
