import FinInv.RieszC

/-!
# The Riesz decomposition of a bounded operator

`T` is a bounded operator on a complex Hilbert space `H` with `σ(T) = K₁ ∪ K₂`, where `K₁`, `K₂` are closed and
disjoint. `exists_riesz_projection` gives a bounded idempotent `P` with `P T = T P` such that the restriction of `T` to
`ran P` has spectrum `K₁` and the restriction of `T` to `ker P` has spectrum `K₂`.

How it is proved. `P` is the idempotent of `exists_idempotent` (`FinInv/RieszC.lean`) in the algebra of bounded
operators.
* `mem_resolventSet_restrict`: let `V` be the range of an idempotent `E` that commutes with `T`, and let `S` commute
  with `T` and `E` with `(ζ - T) S = E`. Then `S` maps `V` into `V`, and its restriction to `V` is the inverse of
  `ζ - T|_V`. With `E = P` this gives `σ(T|_{ran P}) ⊆ K₁`, and with `E = 1 - P` it gives `σ(T|_{ker P}) ⊆ K₂`.
* `mem_resolventSet_of_restrict`: if `E + F = 1`, and `ζ - T` is invertible on the ranges `V` of `E` and `W` of `F`,
  then `ζ - T` is invertible on `H`; the inverse is `(ζ - T|_V)⁻¹ E + (ζ - T|_W)⁻¹ F`. So a point of `K₁`, which is in
  `σ(T)` and not in `σ(T|_{ker P}) ⊆ K₂`, is in `σ(T|_{ran P})`; likewise for `K₂`.
-/

namespace FinInv.Riesz

section Restrict

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem algebraMap_sub_apply (T : X →L[ℂ] X) (ζ : ℂ) (x : X) :
    (algebraMap ℂ (X →L[ℂ] X) ζ - T) x = ζ • x - T x := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The restriction of `T` to an invariant subspace `V`. -/
def restr (T : X →L[ℂ] X) (V : Submodule ℂ X) (h : ∀ x ∈ V, T x ∈ V) : V →L[ℂ] V :=
  (T.comp V.subtypeL).codRestrict V fun x => h x x.2

theorem coe_restr (T : X →L[ℂ] X) (V : Submodule ℂ X) (h : ∀ x ∈ V, T x ∈ V) (x : V) :
    (restr T V h x : X) = T (x : X) := rfl

/-- An operator that commutes with `E` maps the space of fixed vectors of `E` into itself. -/
theorem map_mem_of_commute {E S : X →L[ℂ] X} {V : Submodule ℂ X} (hV : ∀ x, x ∈ V ↔ E x = x) (hES : Commute E S) :
    ∀ x ∈ V, S x ∈ V := fun x hx => by
  have h : E (S x) = S (E x) := DFunLike.congr_fun hES.eq x
  rw [hV, h, (hV x).1 hx]

theorem mem_resolventSet_restrict {T E S : X →L[ℂ] X} {V : Submodule ℂ X} (hV : ∀ x, x ∈ V ↔ E x = x)
    (hES : Commute E S) (hTS : Commute T S) {ζ : ℂ} (hS : (algebraMap ℂ (X →L[ℂ] X) ζ - T) * S = E)
    {T₁ : V →L[ℂ] V} (hT₁ : ∀ x : V, (T₁ x : X) = T (x : X)) : ζ ∈ resolventSet ℂ T₁ := by
  have h1 : ∀ x, ζ • S x - T (S x) = E x := fun x => by
    rw [← algebraMap_sub_apply]
    exact DFunLike.congr_fun hS x
  have h2 : ∀ x, S (T x) = T (S x) := fun x => (DFunLike.congr_fun hTS.eq x).symm
  have hr := coe_restr S V (map_mem_of_commute hV hES)
  refine spectrum.mem_resolventSet_of_left_right_inverse (b := restr S V (map_mem_of_commute hV hES))
    (c := restr S V (map_mem_of_commute hV hES)) ?_ ?_
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change (((algebraMap ℂ (V →L[ℂ] V) ζ - T₁) (restr S V (map_mem_of_commute hV hES) x) : V) : X) = (x : X)
    rw [algebraMap_sub_apply, Submodule.coe_sub, Submodule.coe_smul, hT₁, hr, h1, (hV _).1 x.2]
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change ((restr S V (map_mem_of_commute hV hES) ((algebraMap ℂ (V →L[ℂ] V) ζ - T₁) x) : V) : X) = (x : X)
    rw [algebraMap_sub_apply, hr, Submodule.coe_sub, Submodule.coe_smul, hT₁, map_sub, map_smul, h2, h1,
      (hV _).1 x.2]

/-- The inverse of `ζ - T`, described on vectors. -/
theorem exists_inverse {T : X →L[ℂ] X} {ζ : ℂ} (hζ : ζ ∈ resolventSet ℂ T) :
    ∃ R : X →L[ℂ] X, (∀ x, ζ • R x - T (R x) = x) ∧ ∀ x, R (ζ • x - T x) = x := by
  refine ⟨resolvent T ζ, fun x => ?_, fun x => ?_⟩
  · rw [← algebraMap_sub_apply]
    exact DFunLike.congr_fun (sub_mul_resolvent hζ) x
  · rw [← algebraMap_sub_apply]
    exact DFunLike.congr_fun (resolvent_mul_sub hζ) x

theorem mem_resolventSet_of_inverse {T R : X →L[ℂ] X} {ζ : ℂ} (h1 : ∀ x, ζ • R x - T (R x) = x)
    (h2 : ∀ x, R (ζ • x - T x) = x) : ζ ∈ resolventSet ℂ T := by
  refine spectrum.mem_resolventSet_of_left_right_inverse (b := R) (c := R) (ContinuousLinearMap.ext fun x => ?_)
    (ContinuousLinearMap.ext fun x => ?_)
  · exact (algebraMap_sub_apply T ζ (R x)).trans (h1 x)
  · exact (congrArg R (algebraMap_sub_apply T ζ x)).trans (h2 x)

/-- For an idempotent `E` that commutes with `T`, an inverse of `ζ - T` on the range `V` of `E` gives an operator `B` on
the whole space with `(ζ - T) B = E` and `B (ζ - T) = E`. -/
theorem exists_extend {T E : X →L[ℂ] X} {V : Submodule ℂ X} (hEV : ∀ x, E x ∈ V) (hET : ∀ x, E (T x) = T (E x))
    {ζ : ℂ} {T₁ : V →L[ℂ] V} (hT₁ : ∀ x : V, (T₁ x : X) = T (x : X)) (hζ : ζ ∈ resolventSet ℂ T₁) :
    ∃ B : X →L[ℂ] X, (∀ x, ζ • B x - T (B x) = E x) ∧ ∀ x, B (ζ • x - T x) = E x := by
  obtain ⟨R, hR1, hR2⟩ := exists_inverse hζ
  obtain ⟨E', hE'⟩ : ∃ E' : X →L[ℂ] V, ∀ x, (E' x : X) = E x := ⟨E.codRestrict V hEV, fun _ => rfl⟩
  refine ⟨V.subtypeL.comp (R.comp E'), fun x => ?_, fun x => ?_⟩
  · have h := congrArg Subtype.val (hR1 (E' x))
    rw [Submodule.coe_sub, Submodule.coe_smul, hT₁, hE'] at h
    exact h
  · have h : E' (ζ • x - T x) = ζ • E' x - T₁ (E' x) := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sub, Submodule.coe_smul, hT₁, hE', hE', map_sub, map_smul, hET]
    change (R (E' (ζ • x - T x)) : X) = E x
    rw [h, hR2, hE']

theorem mem_resolventSet_of_restrict {T E F : X →L[ℂ] X} {V W : Submodule ℂ X} (hV : ∀ x, x ∈ V ↔ E x = x)
    (hW : ∀ x, x ∈ W ↔ F x = x) (hE : E * E = E) (hF : F * F = F) (hEF : E + F = 1) (hET : Commute E T)
    (hFT : Commute F T) {ζ : ℂ} {T₁ : V →L[ℂ] V} {T₂ : W →L[ℂ] W} (hT₁ : ∀ x : V, (T₁ x : X) = T (x : X))
    (hT₂ : ∀ x : W, (T₂ x : X) = T (x : X)) (h1 : ζ ∈ resolventSet ℂ T₁) (h2 : ζ ∈ resolventSet ℂ T₂) :
    ζ ∈ resolventSet ℂ T := by
  obtain ⟨B, b1, b2⟩ := exists_extend (fun x => (hV _).2 (DFunLike.congr_fun hE x))
    (fun x => DFunLike.congr_fun hET.eq x) hT₁ h1
  obtain ⟨C, c1, c2⟩ := exists_extend (fun x => (hW _).2 (DFunLike.congr_fun hF x))
    (fun x => DFunLike.congr_fun hFT.eq x) hT₂ h2
  have hsum : ∀ x, E x + F x = x := fun x => DFunLike.congr_fun hEF x
  refine mem_resolventSet_of_inverse (R := B + C) (fun x => ?_) fun x => ?_
  · rw [add_apply, smul_add, map_add, add_sub_add_comm, b1, c1, hsum]
  · rw [add_apply, b2, c2, hsum]

end Restrict

/-- **The Riesz decomposition**, for closed disjoint `K₁`, `K₂` with `σ(T) = K₁ ∪ K₂`. -/
theorem exists_riesz_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {K₁ K₂ : Set ℂ} (hc₁ : IsClosed K₁) (hc₂ : IsClosed K₂) (hd : Disjoint K₁ K₂)
    (hs : spectrum ℂ T = K₁ ∪ K₂) :
    ∃ P : H →L[ℂ] H, P * P = P ∧ P * T = T * P ∧
      (∃ T₁ : ↥(LinearMap.range (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.range (P : H →ₗ[ℂ] H)),
        (∀ x : ↥(LinearMap.range (P : H →ₗ[ℂ] H)), (T₁ x : H) = T (x : H)) ∧ spectrum ℂ T₁ = K₁) ∧
      ∃ T₂ : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)) →L[ℂ] ↥(LinearMap.ker (P : H →ₗ[ℂ] H)),
        (∀ x : ↥(LinearMap.ker (P : H →ₗ[ℂ] H)), (T₂ x : H) = T (x : H)) ∧ spectrum ℂ T₂ = K₂ := by
  have hK₁ : IsCompact K₁ :=
    (spectrum.isCompact (𝕜 := ℂ) T).of_isClosed_subset hc₁ (hs ▸ Set.subset_union_left)
  have hK₂ : IsCompact K₂ :=
    (spectrum.isCompact (𝕜 := ℂ) T).of_isClosed_subset hc₂ (hs ▸ Set.subset_union_right)
  obtain ⟨P, hP, hcomm, hS₁, hS₂⟩ := exists_idempotent hK₁ hK₂ hd hs
  have hPT : Commute P T := (hcomm T (Commute.refl T)).symm
  have hQ : (1 - P) * (1 - P) = 1 - P := IsIdempotentElem.one_sub (a := P) hP
  have hQT : Commute (1 - P) T := (Commute.one_left T).sub_left hPT
  have hV : ∀ x, x ∈ LinearMap.range (P : H →ₗ[ℂ] H) ↔ P x = x := fun x =>
    ⟨fun ⟨y, hy⟩ => by
      have hy' : P y = x := hy
      rw [← hy']
      exact DFunLike.congr_fun hP y, fun h => ⟨x, h⟩⟩
  have hW : ∀ x, x ∈ LinearMap.ker (P : H →ₗ[ℂ] H) ↔ (1 - P) x = x := fun x => by
    change P x = 0 ↔ x - P x = x
    exact sub_eq_self.symm
  let T₁ := restr T _ (map_mem_of_commute hV hPT)
  let T₂ := restr T _ (map_mem_of_commute hW hQT)
  have hT₁ : ∀ x, (T₁ x : H) = T (x : H) := coe_restr T _ _
  have hT₂ : ∀ x, (T₂ x : H) = T (x : H) := coe_restr T _ _
  have r₁ : ∀ ζ ∉ K₁, ζ ∈ resolventSet ℂ T₁ := fun ζ hζ => by
    obtain ⟨S, c, e⟩ := hS₁ ζ hζ
    exact mem_resolventSet_restrict hV (c P hPT) (c T (Commute.refl T)) e hT₁
  have r₂ : ∀ ζ ∉ K₂, ζ ∈ resolventSet ℂ T₂ := fun ζ hζ => by
    obtain ⟨S, c, e⟩ := hS₂ ζ hζ
    exact mem_resolventSet_restrict hW (c (1 - P) hQT) (c T (Commute.refl T)) e hT₂
  have hall : ∀ ζ ∈ spectrum ℂ T, ζ ∈ resolventSet ℂ T₁ → ζ ∈ resolventSet ℂ T₂ → False := fun ζ hζ h1 h2 =>
    hζ (mem_resolventSet_of_restrict hV hW hP hQ (add_sub_cancel P 1) hPT hQT hT₁ hT₂ h1 h2)
  refine ⟨P, hP, hPT.eq, ⟨T₁, hT₁, Set.Subset.antisymm (fun ζ hζ => ?_) fun ζ hζ h => ?_⟩, T₂, hT₂,
    Set.Subset.antisymm (fun ζ hζ => ?_) fun ζ hζ h => ?_⟩
  · by_contra h
    exact hζ (r₁ ζ h)
  · exact hall ζ (hs ▸ Or.inl hζ) h (r₂ ζ (Set.disjoint_left.1 hd hζ))
  · by_contra h
    exact hζ (r₂ ζ h)
  · exact hall ζ (hs ▸ Or.inr hζ) (r₁ ζ (Set.disjoint_right.1 hd hζ)) h

end FinInv.Riesz
