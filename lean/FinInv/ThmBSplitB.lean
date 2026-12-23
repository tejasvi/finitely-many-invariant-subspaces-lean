import FinInv.ThmBSplitA

/-!
# Theorem B, necessity, `SplitHyp`: the product decomposition along an idempotent

Let `P` be a bounded idempotent commuting with `T` such that every `N ∈ Lat T` is invariant under `P` (by Remark 2.3,
`rem_hyper`, when `Lat T` is finite), and let `T₁`, `T₂` be the restrictions of `T` to `ran P` and `ker P`.

* `label_iff`: for a closed subspace `S`, a bounded `q` with values in `S` that fixes `S`, and `N ≤ N'` in `Lat T`
  with `q N ⊆ N`, `q N' ⊆ N'` and `(1 − q) N' ⊆ N`, the conditions of `IsGapLabel` for `N ⋖ N'` in `H` and for
  `N ∩ S ⋖ N' ∩ S` in `S` agree. This is used for `S = ran P`, `q = P` and for `S = ker P`, `q = 1 − P`; the gaps
  are compared through `finrank_gap_eq_one_iff`, without orthogonality between `ran P` and `ker P`.
* `latSplit`: `Lat T ≃o Lat T₁ × Lat T₂`, `N ↦ (N ∩ ran P, N ∩ ker P)`, with inverse
  `(A, B) ↦ {x : P x ∈ A, x − P x ∈ B}`.
-/

namespace FinInv
namespace ThmBSplit

open ISP

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Comap

variable {T : H →L[ℂ] H}

/-- `N ↦ N ∩ S`, as a subspace of `S`, maps `Lat T` to `Lat T|_S`. -/
theorem comap_mem_Lat (S : Submodule ℂ H) (TS : ↥S →L[ℂ] ↥S) (hTS : ∀ x : ↥S, (TS x : H) = T x)
    {N : Submodule ℂ H} (hN : N ∈ Lat T) : N.comap S.subtype ∈ Lat TS := by
  refine ⟨?_, fun x hx => ?_⟩
  · exact hN.1.preimage continuous_subtype_val
  · show ((TS x : ↥S) : H) ∈ N
    rw [hTS]
    exact hN.2 _ hx

/-- `N ↦ N ∩ S` on `Lat T`. -/
def latComap (S : Submodule ℂ H) (TS : ↥S →L[ℂ] ↥S) (hTS : ∀ x : ↥S, (TS x : H) = T x) (N : ↥(Lat T)) :
    ↥(Lat TS) :=
  ⟨(N : Submodule ℂ H).comap S.subtype, comap_mem_Lat S TS hTS N.2⟩

theorem coe_latComap (S : Submodule ℂ H) (TS : ↥S →L[ℂ] ↥S) (hTS : ∀ x : ↥S, (TS x : H) = T x)
    (N : ↥(Lat T)) : (latComap S TS hTS N : Submodule ℂ ↥S) = (N : Submodule ℂ H).comap S.subtype :=
  rfl

/-- The conditions of `IsGapLabel` for `N ⋖ N'` in `H` and for `N ∩ S ⋖ N' ∩ S` in `S` agree. -/
theorem label_iff [CompleteSpace H] (S : Submodule ℂ H) (hS : IsClosed (S : Set H)) (q : H →L[ℂ] H)
    (hq1 : ∀ x, q x ∈ S) (hq2 : ∀ s ∈ S, q s = s) (TS : ↥S →L[ℂ] ↥S) (hTS : ∀ x : ↥S, (TS x : H) = T x)
    {N N' : Submodule ℂ H} (hN : N ∈ Lat T) (hle : N ≤ N') (hqN : ∀ x ∈ N, q x ∈ N)
    (hqN' : ∀ x ∈ N', q x ∈ N') (hkey : ∀ x ∈ N', x - q x ∈ N) (μ : ℂ) :
    (Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1 ∧ ∀ x ∈ N', T x - μ • x ∈ N) ↔
      (Module.finrank ℂ ↥(N'.comap S.subtype ⊓ (N.comap S.subtype)ᗮ) = 1 ∧
        ∀ x ∈ N'.comap S.subtype, TS x - μ • x ∈ N.comap S.subtype) := by
  have : CompleteSpace ↥S := hS.completeSpace_coe
  have hN1 : IsClosed ((N.comap S.subtype : Submodule ℂ ↥S) : Set ↥S) :=
    hN.1.preimage continuous_subtype_val
  have hle1 : N.comap S.subtype ≤ N'.comap S.subtype := Submodule.comap_mono hle
  rw [finrank_gap_eq_one_iff hN.1 hle, finrank_gap_eq_one_iff hN1 hle1]
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨v, hvN', hvN, hspan⟩
    refine ⟨⟨q v, hq1 v⟩, hqN' v hvN', fun hqv => hvN ?_, fun x hx => ?_⟩
    · have h1 := N.add_mem (show q v ∈ N from hqv) (hkey v hvN')
      rwa [add_sub_cancel] at h1
    · obtain ⟨c, hc⟩ := hspan (x : H) hx
      refine ⟨c, ?_⟩
      have h1 := hqN _ hc
      rw [map_sub, map_smul, hq2 _ x.2] at h1
      show ((x - c • (⟨q v, hq1 v⟩ : ↥S) : ↥S) : H) ∈ N
      rw [Submodule.coe_sub, Submodule.coe_smul]
      exact h1
  · rintro ⟨u, huN', huN, hspan⟩
    refine ⟨(u : H), huN', huN, fun x hx => ?_⟩
    obtain ⟨c, hc⟩ := hspan ⟨q x, hq1 x⟩ (hqN' x hx)
    refine ⟨c, ?_⟩
    have h1 : ((⟨q x, hq1 x⟩ - c • u : ↥S) : H) ∈ N := hc
    rw [Submodule.coe_sub, Submodule.coe_smul] at h1
    have h2 : x - c • (u : H) = (q x - c • (u : H)) + (x - q x) := by abel
    rw [h2]
    exact N.add_mem h1 (hkey x hx)
  · intro h x hx
    show ((TS x - μ • x : ↥S) : H) ∈ N
    rw [Submodule.coe_sub, Submodule.coe_smul, hTS]
    exact h _ hx
  · intro h x hx
    have h1 : T (q x) - μ • q x ∈ N := by
      have h3 : ((TS ⟨q x, hq1 x⟩ - μ • (⟨q x, hq1 x⟩ : ↥S) : ↥S) : H) ∈ N := h ⟨q x, hq1 x⟩ (hqN' x hx)
      rwa [Submodule.coe_sub, Submodule.coe_smul, hTS] at h3
    have h2 : T (x - q x) - μ • (x - q x) ∈ N :=
      N.sub_mem (hN.2 _ (hkey x hx)) (N.smul_mem μ (hkey x hx))
    have e : T x - μ • x = (T (q x) - μ • q x) + (T (x - q x) - μ • (x - q x)) := by
      rw [map_sub, smul_sub]
      abel
    rw [e]
    exact N.add_mem h1 h2

end Comap

section Split

variable {T P : H →L[ℂ] H}

/-- The range of `P`. -/
abbrev rgP (P : H →L[ℂ] H) : Submodule ℂ H := LinearMap.range (P : H →ₗ[ℂ] H)

/-- The kernel of `P`. -/
abbrev krP (P : H →L[ℂ] H) : Submodule ℂ H := LinearMap.ker (P : H →ₗ[ℂ] H)

theorem PP_apply (hPP : P * P = P) (x : H) : P (P x) = P x := by
  have h := congrArg (fun A : H →L[ℂ] H => A x) hPP
  simpa only [mul_apply_eq_comp] using h

theorem PT_apply (hPT : P * T = T * P) (x : H) : P (T x) = T (P x) := by
  have h := congrArg (fun A : H →L[ℂ] H => A x) hPT
  simpa only [mul_apply_eq_comp] using h

theorem mem_rgP_iff (hPP : P * P = P) {x : H} : x ∈ rgP P ↔ P x = x := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 h
    exact PP_apply hPP y
  · intro h
    exact LinearMap.mem_range.2 ⟨x, h⟩

theorem mem_krP_iff {x : H} : x ∈ krP P ↔ P x = 0 := LinearMap.mem_ker

theorem sub_P_mem_krP (hPP : P * P = P) (x : H) : x - P x ∈ krP P := by
  rw [mem_krP_iff, map_sub, PP_apply hPP, sub_self]

theorem isClosed_rgP (hPP : P * P = P) : IsClosed (rgP P : Set H) := by
  have h : (rgP P : Set H) = {x | P x = x} := Set.ext fun x => mem_rgP_iff hPP
  rw [h]
  exact isClosed_eq P.continuous continuous_id

theorem isClosed_krP : IsClosed (krP P : Set H) := by
  have h : (krP P : Set H) = {x | P x = 0} := Set.ext fun x => mem_krP_iff
  rw [h]
  exact isClosed_eq P.continuous continuous_const

/-- `P` as a map onto `ran P`. -/
def pr1 (P : H →L[ℂ] H) : H →L[ℂ] ↥(rgP P) :=
  P.codRestrict (rgP P) fun x => LinearMap.mem_range_self (P : H →ₗ[ℂ] H) x

/-- `1 − P` as a map onto `ker P`. -/
def pr2 (hPP : P * P = P) : H →L[ℂ] ↥(krP P) :=
  (1 - P).codRestrict (krP P) fun x => by
    rw [sub_apply, one_apply_eq_self]
    exact sub_P_mem_krP hPP x

theorem coe_pr1 (x : H) : (pr1 P x : H) = P x := rfl

theorem coe_pr2 (hPP : P * P = P) (x : H) : (pr2 hPP x : H) = x - P x := rfl

variable (hPP : P * P = P) (hPT : P * T = T * P)
  (T₁ : ↥(rgP P) →L[ℂ] ↥(rgP P)) (hT₁ : ∀ x : ↥(rgP P), (T₁ x : H) = T x)
  (T₂ : ↥(krP P) →L[ℂ] ↥(krP P)) (hT₂ : ∀ x : ↥(krP P), (T₂ x : H) = T x)

include hPP hPT hT₁ hT₂ in
/-- `{x : P x ∈ A, x − P x ∈ B}` is in `Lat T` for `A ∈ Lat T₁` and `B ∈ Lat T₂`. -/
theorem join_mem_Lat (A : ↥(Lat T₁)) (B : ↥(Lat T₂)) :
    (A : Submodule ℂ ↥(rgP P)).comap (pr1 P : H →ₗ[ℂ] ↥(rgP P)) ⊓
      (B : Submodule ℂ ↥(krP P)).comap (pr2 hPP : H →ₗ[ℂ] ↥(krP P)) ∈ Lat T := by
  refine ⟨?_, fun x hx => ?_⟩
  · exact (A.2.1.preimage (pr1 P).continuous).inter (B.2.1.preimage (pr2 hPP).continuous)
  · obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · have e : pr1 P (T x) = T₁ (pr1 P x) := by
        apply Subtype.ext
        rw [coe_pr1, hT₁, coe_pr1, PT_apply hPT]
      show pr1 P (T x) ∈ (A : Submodule ℂ ↥(rgP P))
      rw [e]
      exact A.2.2 (pr1 P x) hxA
    · have e : pr2 hPP (T x) = T₂ (pr2 hPP x) := by
        apply Subtype.ext
        rw [coe_pr2, hT₂, coe_pr2, PT_apply hPT, map_sub]
      show pr2 hPP (T x) ∈ (B : Submodule ℂ ↥(krP P))
      rw [e]
      exact B.2.2 (pr2 hPP x) hxB

/-- `(A, B) ↦ {x : P x ∈ A, x − P x ∈ B}`. -/
def latJoin (A : ↥(Lat T₁)) (B : ↥(Lat T₂)) : ↥(Lat T) :=
  ⟨_, join_mem_Lat hPP hPT T₁ hT₁ T₂ hT₂ A B⟩

theorem mem_latJoin_iff (A : ↥(Lat T₁)) (B : ↥(Lat T₂)) (x : H) :
    x ∈ (latJoin hPP hPT T₁ hT₁ T₂ hT₂ A B : Submodule ℂ H) ↔
      pr1 P x ∈ (A : Submodule ℂ ↥(rgP P)) ∧ pr2 hPP x ∈ (B : Submodule ℂ ↥(krP P)) :=
  Submodule.mem_inf

variable (hinv : ∀ N ∈ Lat T, ∀ x ∈ N, P x ∈ N)

include hinv in
theorem latJoin_latComap (N : ↥(Lat T)) :
    latJoin hPP hPT T₁ hT₁ T₂ hT₂ (latComap (rgP P) T₁ hT₁ N) (latComap (krP P) T₂ hT₂ N) = N := by
  apply Subtype.ext
  ext x
  rw [mem_latJoin_iff]
  show P x ∈ (N : Submodule ℂ H) ∧ x - P x ∈ (N : Submodule ℂ H) ↔ x ∈ (N : Submodule ℂ H)
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (N : Submodule ℂ H).add_mem h1 h2
    rwa [add_sub_cancel] at h3
  · intro hx
    have h1 := hinv _ N.2 x hx
    exact ⟨h1, (N : Submodule ℂ H).sub_mem hx h1⟩

theorem latComap_latJoin_fst (A : ↥(Lat T₁)) (B : ↥(Lat T₂)) :
    latComap (rgP P) T₁ hT₁ (latJoin hPP hPT T₁ hT₁ T₂ hT₂ A B) = A := by
  apply Subtype.ext
  ext a
  show (a : H) ∈ (latJoin hPP hPT T₁ hT₁ T₂ hT₂ A B : Submodule ℂ H) ↔ a ∈ (A : Submodule ℂ ↥(rgP P))
  rw [mem_latJoin_iff]
  have e1 : pr1 P (a : H) = a := Subtype.ext ((mem_rgP_iff hPP).1 a.2)
  have e2 : pr2 hPP (a : H) = 0 := by
    apply Subtype.ext
    simp [coe_pr2, (mem_rgP_iff hPP).1 a.2]
  rw [e1, e2]
  exact and_iff_left (B : Submodule ℂ ↥(krP P)).zero_mem

theorem latComap_latJoin_snd (A : ↥(Lat T₁)) (B : ↥(Lat T₂)) :
    latComap (krP P) T₂ hT₂ (latJoin hPP hPT T₁ hT₁ T₂ hT₂ A B) = B := by
  apply Subtype.ext
  ext b
  show (b : H) ∈ (latJoin hPP hPT T₁ hT₁ T₂ hT₂ A B : Submodule ℂ H) ↔ b ∈ (B : Submodule ℂ ↥(krP P))
  rw [mem_latJoin_iff]
  have hb : P (b : H) = 0 := mem_krP_iff.1 b.2
  have e1 : pr1 P (b : H) = 0 := by
    apply Subtype.ext
    simp [coe_pr1, hb]
  have e2 : pr2 hPP (b : H) = b := by
    apply Subtype.ext
    rw [coe_pr2, hb, sub_zero]
  rw [e1, e2]
  exact and_iff_right (A : Submodule ℂ ↥(rgP P)).zero_mem

/-- **`Lat T ≃o Lat T₁ × Lat T₂`**, `N ↦ (N ∩ ran P, N ∩ ker P)`. -/
def latSplit : ↥(Lat T) ≃o ↥(Lat T₁) × ↥(Lat T₂) where
  toFun N := (latComap (rgP P) T₁ hT₁ N, latComap (krP P) T₂ hT₂ N)
  invFun p := latJoin hPP hPT T₁ hT₁ T₂ hT₂ p.1 p.2
  left_inv N := latJoin_latComap hPP hPT T₁ hT₁ T₂ hT₂ hinv N
  right_inv p := Prod.ext (latComap_latJoin_fst hPP hPT T₁ hT₁ T₂ hT₂ p.1 p.2)
    (latComap_latJoin_snd hPP hPT T₁ hT₁ T₂ hT₂ p.1 p.2)
  map_rel_iff' := by
    intro N N'
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (N : Submodule ℂ H).comap (rgP P).subtype ≤ (N' : Submodule ℂ H).comap (rgP P).subtype := h1
      have h2' : (N : Submodule ℂ H).comap (krP P).subtype ≤ (N' : Submodule ℂ H).comap (krP P).subtype := h2
      show (N : Submodule ℂ H) ≤ N'
      intro x hx
      have hPx : P x ∈ (N : Submodule ℂ H) := hinv _ N.2 x hx
      have k1 : P x ∈ (N' : Submodule ℂ H) :=
        h1' (show pr1 P x ∈ (N : Submodule ℂ H).comap (rgP P).subtype from hPx)
      have k2 : x - P x ∈ (N' : Submodule ℂ H) :=
        h2' (show pr2 hPP x ∈ (N : Submodule ℂ H).comap (krP P).subtype from (N : Submodule ℂ H).sub_mem hx hPx)
      have k3 := (N' : Submodule ℂ H).add_mem k1 k2
      rwa [add_sub_cancel] at k3
    · intro h
      have h' : (N : Submodule ℂ H) ≤ N' := h
      exact ⟨show (N : Submodule ℂ H).comap (rgP P).subtype ≤ (N' : Submodule ℂ H).comap (rgP P).subtype from
          Submodule.comap_mono h',
        show (N : Submodule ℂ H).comap (krP P).subtype ≤ (N' : Submodule ℂ H).comap (krP P).subtype from
          Submodule.comap_mono h'⟩

theorem latSplit_fst (N : ↥(Lat T)) :
    ((latSplit hPP hPT T₁ hT₁ T₂ hT₂ hinv N).1 : Submodule ℂ ↥(rgP P)) =
      (N : Submodule ℂ H).comap (rgP P).subtype :=
  rfl

theorem latSplit_snd (N : ↥(Lat T)) :
    ((latSplit hPP hPT T₁ hT₁ T₂ hT₂ hinv N).2 : Submodule ℂ ↥(krP P)) =
      (N : Submodule ℂ H).comap (krP P).subtype :=
  rfl

end Split

end

end ThmBSplit
end FinInv
