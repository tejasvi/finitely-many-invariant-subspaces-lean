import ISP.DisjointChainSplit

/-!
# Adjoining a disjoint chain: the realized poset `Q ⊔ C_n`

* For the summands `K_q ⊕ 0` (`q ∈ Q`) and `0 ⊕ L_r` (`r ∈ R`) of `H₁ ⊕ H₂`, indexed by `Q ⊕ R`,
  `K_S = K_{S ∩ Q} ⊕ L_{S ∩ R}`.
* The down-sets of the chain `Fin n` are the initial segments `{r : r < k}`, `k ≤ n`, and
  `H^{(k)} = ⊕_{r < k} H e_r`.
* If `T₁` realizes `Q` through `K_q`, `Lat T₂ = {H^{(k)} : k ≤ n}` and every `M ∈ Lat (T₁ ⊕ T₂)` splits as
  `(M ∩ K₁) ⊕ (M ∩ K₂)`, then `T₁ ⊕ T₂` realizes `Q ⊔ C_n` through `K_q ⊕ 0` and `0 ⊕ H e_r`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DisjointChain

open JordanProof

section Sum

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- `K_S = K_{S ∩ Q} ⊕ L_{S ∩ R}`. -/
theorem sumSub_sumFam {Q R : Type*} (Kq : Q → Submodule ℂ H₁) (Lr : R → Submodule ℂ H₂)
    (S : Set (Q ⊕ R)) :
    sumSub (sumFam Kq Lr) S =
      prodSub (sumSub Kq (Sum.inl ⁻¹' S)) (sumSub Lr (Sum.inr ⁻¹' S)) := by
  apply le_antisymm
  · show (⨆ x ∈ S, sumFam Kq Lr x) ≤ _
    refine iSup₂_le fun x hx => ?_
    rcases x with q | r
    · intro v hv
      have hv' : v.fst ∈ Kq q ∧ v.snd ∈ (⊥ : Submodule ℂ H₂) := hv
      refine DisjointProof.mem_prodSub.mpr ⟨?_, ?_⟩
      · exact (le_iSup₂ (f := fun q (_ : q ∈ Sum.inl ⁻¹' S) => Kq q) q hx) hv'.1
      · rw [(Submodule.mem_bot ℂ).mp hv'.2]
        exact Submodule.zero_mem _
    · intro v hv
      have hv' : v.fst ∈ (⊥ : Submodule ℂ H₁) ∧ v.snd ∈ Lr r := hv
      refine DisjointProof.mem_prodSub.mpr ⟨?_, ?_⟩
      · rw [(Submodule.mem_bot ℂ).mp hv'.1]
        exact Submodule.zero_mem _
      · exact (le_iSup₂ (f := fun r (_ : r ∈ Sum.inr ⁻¹' S) => Lr r) r hx) hv'.2
  · intro v hv
    have hv' : v.fst ∈ sumSub Kq (Sum.inl ⁻¹' S) ∧ v.snd ∈ sumSub Lr (Sum.inr ⁻¹' S) := hv
    have h1 : ∀ x ∈ sumSub Kq (Sum.inl ⁻¹' S),
        (GraphCrit.incl₁ x : WithLp 2 (H₁ × H₂)) ∈ sumSub (sumFam Kq Lr) S := by
      have hle : sumSub Kq (Sum.inl ⁻¹' S) ≤ (sumSub (sumFam Kq Lr) S).comap
          (GraphCrit.incl₁ : H₁ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap := by
        show (⨆ q ∈ Sum.inl ⁻¹' S, Kq q) ≤ _
        refine iSup₂_le fun q hq x hx => ?_
        have hmem : (GraphCrit.incl₁ x : WithLp 2 (H₁ × H₂)) ∈ sumFam Kq Lr (Sum.inl q) :=
          DisjointProof.mem_prodSub.mpr ⟨hx, Submodule.zero_mem _⟩
        exact (le_iSup₂ (f := fun y (_ : y ∈ S) => sumFam Kq Lr y) (Sum.inl q) hq) hmem
      exact fun x hx => hle hx
    have h2 : ∀ y ∈ sumSub Lr (Sum.inr ⁻¹' S),
        (GraphCrit.incl₂ y : WithLp 2 (H₁ × H₂)) ∈ sumSub (sumFam Kq Lr) S := by
      have hle : sumSub Lr (Sum.inr ⁻¹' S) ≤ (sumSub (sumFam Kq Lr) S).comap
          (GraphCrit.incl₂ : H₂ →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap := by
        show (⨆ r ∈ Sum.inr ⁻¹' S, Lr r) ≤ _
        refine iSup₂_le fun r hr y hy => ?_
        have hmem : (GraphCrit.incl₂ y : WithLp 2 (H₁ × H₂)) ∈ sumFam Kq Lr (Sum.inr r) :=
          DisjointProof.mem_prodSub.mpr ⟨Submodule.zero_mem _, hy⟩
        exact (le_iSup₂ (f := fun y (_ : y ∈ S) => sumFam Kq Lr y) (Sum.inr r) hr) hmem
      exact fun y hy => hle hy
    have e : v = GraphCrit.incl₁ v.fst + GraphCrit.incl₂ v.snd := by
      apply GraphCrit.ext_fst_snd
      · show v.fst = v.fst + 0
        rw [add_zero]
      · show v.snd = 0 + v.snd
        rw [zero_add]
    rw [e]
    exact add_mem (h1 _ hv'.1) (h2 _ hv'.2)

theorem isClosed_prodSub {L₁ : Submodule ℂ H₁} {L₂ : Submodule ℂ H₂} (h₁ : IsClosed (L₁ : Set H₁))
    (h₂ : IsClosed (L₂ : Set H₂)) :
    IsClosed ((prodSub L₁ L₂ : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Set (WithLp 2 (H₁ × H₂))) := by
  have e : ((prodSub L₁ L₂ : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Set (WithLp 2 (H₁ × H₂))) =
      (fun z : WithLp 2 (H₁ × H₂) => z.fst) ⁻¹' (L₁ : Set H₁) ∩
        (fun z : WithLp 2 (H₁ × H₂) => z.snd) ⁻¹' (L₂ : Set H₂) := by
    ext z
    exact Iff.rfl
  rw [e]
  exact (h₁.preimage GraphCrit.continuous_fstLp).inter (h₂.preimage GraphCrit.continuous_sndLp)

theorem isClosed_bot_coe : IsClosed ((⊥ : Submodule ℂ H₁) : Set H₁) := by
  rw [Submodule.bot_coe]
  exact isClosed_singleton

theorem prodSub_bot_ne_bot {L : Submodule ℂ H₁} (hL : L ≠ ⊥) :
    prodSub L (⊥ : Submodule ℂ H₂) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L).mp hL
  refine (Submodule.ne_bot_iff _).mpr ⟨GraphCrit.incl₁ x,
    DisjointProof.mem_prodSub.mpr ⟨hx, Submodule.zero_mem _⟩, fun h => hx0 ?_⟩
  have h1 := congrArg (fun v : WithLp 2 (H₁ × H₂) => v.fst) h
  exact h1

theorem bot_prodSub_ne_bot {L : Submodule ℂ H₂} (hL : L ≠ ⊥) :
    prodSub (⊥ : Submodule ℂ H₁) L ≠ ⊥ := by
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff L).mp hL
  refine (Submodule.ne_bot_iff _).mpr ⟨GraphCrit.incl₂ y,
    DisjointProof.mem_prodSub.mpr ⟨Submodule.zero_mem _, hy⟩, fun h => hy0 ?_⟩
  have h1 := congrArg (fun v : WithLp 2 (H₁ × H₂) => v.snd) h
  exact h1

end Sum

section Chain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem mem_coordSub {n : ℕ} {j : Fin n} (z : PiLp 2 (fun _ : Fin n => H)) :
    z ∈ coordSub H n j ↔ ∀ i : Fin n, i ≠ j → z i = 0 := by
  simp [coordSub, Submodule.mem_iInf]

theorem singleAt_mem_coordSub {n : ℕ} (i : Fin n) (x : H) : singleAt i x ∈ coordSub H n i := by
  rw [mem_coordSub]
  intro t ht
  rw [singleAt_apply, ite_eq_right ht]

theorem isClosed_coordSub (n : ℕ) (j : Fin n) :
    IsClosed (coordSub H n j : Set (PiLp 2 (fun _ : Fin n => H))) := by
  have h : (coordSub H n j : Set (PiLp 2 (fun _ : Fin n => H))) =
      ⋂ (i : Fin n) (_ : i ≠ j), {z : PiLp 2 (fun _ : Fin n => H) | z i = 0} := by
    ext z
    simp only [SetLike.mem_coe, mem_coordSub, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n => H) i) continuous_const

theorem coordSub_ne_bot {n : ℕ} (r : Fin n) {v : H} (hv : v ≠ 0) : coordSub H n r ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ⟨singleAt r v, singleAt_mem_coordSub r v, fun h => hv ?_⟩
  have h1 : pad (singleAt r v) r.val = pad (0 : PiLp 2 (fun _ : Fin n => H)) r.val := by rw [h]
  rw [pad_singleAt, ite_eq_left rfl, pad_zero] at h1
  exact h1

theorem coordSub_le_jordanSub {n k : ℕ} (r : Fin n) (hr : r.val < k) :
    coordSub H n r ≤ jordanSub H n k := by
  intro z hz
  rw [mem_coordSub] at hz
  rw [mem_jordanSub]
  intro i hi
  refine hz i fun e => ?_
  rw [e] at hi
  omega

theorem sum_singleAt {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) :
    ∑ r : Fin n, singleAt r (z r) = z := by
  apply pad_ext
  intro t
  rw [pad_sum]
  simp only [pad_singleAt]
  by_cases ht : t < n
  · rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin n), ite_eq_left rfl, pad_of_lt _ ht]
    · intro b _ hb
      exact ite_eq_right fun e => hb (Fin.ext e.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [pad_of_le _ (not_lt.mp ht)]
    refine Finset.sum_eq_zero fun r _ => ite_eq_right ?_
    intro e
    have := r.isLt
    omega

/-- `H^{(k)} = ⊕_{r < k} H e_r`. -/
theorem jordanSub_eq_sumSub (n k : ℕ) :
    jordanSub H n k = sumSub (coordSub H n) {r : Fin n | r.val < k} := by
  apply le_antisymm
  · intro z hz
    rw [mem_jordanSub] at hz
    rw [← sum_singleAt z]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : r.val < k
    · exact (le_iSup₂ (f := fun r (_ : r ∈ {r : Fin n | r.val < k}) => coordSub H n r) r hr)
        (singleAt_mem_coordSub r (z r))
    · rw [hz r (not_lt.mp hr), map_zero]
      exact Submodule.zero_mem _
  · show (⨆ r ∈ {r : Fin n | r.val < k}, coordSub H n r) ≤ _
    exact iSup₂_le fun r hr => coordSub_le_jordanSub r hr

theorem jordanSub_self (n : ℕ) : jordanSub H n n = ⊤ :=
  Submodule.eq_top_iff'.mpr fun z =>
    (mem_jordanSub z).mpr fun i hi => absurd i.isLt (not_lt.mpr hi)

theorem sumSub_coordSub_univ (n : ℕ) : sumSub (coordSub H n) Set.univ = ⊤ := by
  have e : (Set.univ : Set (Fin n)) = {r : Fin n | r.val < n} :=
    Set.ext fun r => ⟨fun _ => r.isLt, fun _ => Set.mem_univ r⟩
  rw [e, ← jordanSub_eq_sumSub, jordanSub_self]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
/-- The down-sets of the chain `Fin n` are the initial segments. -/
theorem isLowerSet_fin {n : ℕ} {S : Set (Fin n)} (hS : IsLowerSet S) :
    ∃ k : ℕ, k ≤ n ∧ S = {r : Fin n | r.val < k} := by
  classical
  by_cases hall : ∀ r : Fin n, r ∈ S
  · exact ⟨n, le_rfl, Set.ext fun r => ⟨fun _ => r.isLt, fun _ => hall r⟩⟩
  · rw [not_forall] at hall
    obtain ⟨r₀, hr₀⟩ := hall
    have hex : ∃ t : ℕ, ∃ ht : t < n, (⟨t, ht⟩ : Fin n) ∉ S := ⟨r₀.val, r₀.isLt, hr₀⟩
    obtain ⟨hk, hkS⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hk.le, Set.ext fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
    · by_contra hlt
      rw [Set.mem_ofPred_eq, not_lt] at hlt
      have hle : (⟨Nat.find hex, hk⟩ : Fin n) ≤ r := Fin.le_iff_val_le_val.mpr hlt
      exact hkS (hS hle hr)
    · have hr' : r.val < Nat.find hex := hr
      have h := Nat.find_min hex hr'
      by_contra hrS
      exact h ⟨r.isLt, hrS⟩

end Chain

section Realize

variable {H K₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]

theorem pairwise_ortho_sumFam {n : ℕ} {Q : Type*} {Kq : Q → Submodule ℂ K₁}
    (hR3 : Pairwise (fun p q => Kq p ⟂ Kq q)) :
    Pairwise (fun x y => sumFam Kq (coordSub H n) x ⟂ sumFam Kq (coordSub H n) y) := by
  intro x y hxy
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  show ⟪u.fst, v.fst⟫_ℂ + ⟪u.snd, v.snd⟫_ℂ = 0
  rcases x with a | r <;> rcases y with b | s
  · have hu' : u.fst ∈ Kq a ∧ u.snd ∈ (⊥ : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))) := hu
    have hv' : v.fst ∈ Kq b ∧ v.snd ∈ (⊥ : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))) := hv
    have hab : a ≠ b := fun e => hxy (congrArg Sum.inl e)
    rw [(hR3 hab).inner_eq hu'.1 hv'.1, (Submodule.mem_bot ℂ).mp hu'.2, inner_zero_left,
      add_zero]
  · have hu' : u.fst ∈ Kq a ∧ u.snd ∈ (⊥ : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))) := hu
    have hv' : v.fst ∈ (⊥ : Submodule ℂ K₁) ∧ v.snd ∈ coordSub H n s := hv
    rw [(Submodule.mem_bot ℂ).mp hv'.1, (Submodule.mem_bot ℂ).mp hu'.2, inner_zero_right,
      inner_zero_left, add_zero]
  · have hu' : u.fst ∈ (⊥ : Submodule ℂ K₁) ∧ u.snd ∈ coordSub H n r := hu
    have hv' : v.fst ∈ Kq b ∧ v.snd ∈ (⊥ : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))) := hv
    rw [(Submodule.mem_bot ℂ).mp hu'.1, (Submodule.mem_bot ℂ).mp hv'.2, inner_zero_left,
      inner_zero_right, add_zero]
  · have hu' : u.fst ∈ (⊥ : Submodule ℂ K₁) ∧ u.snd ∈ coordSub H n r := hu
    have hv' : v.fst ∈ (⊥ : Submodule ℂ K₁) ∧ v.snd ∈ coordSub H n s := hv
    have hrs : r ≠ s := fun e => hxy (congrArg Sum.inr e)
    have hu2 := (mem_coordSub _).mp hu'.2
    have hv2 := (mem_coordSub _).mp hv'.2
    rw [(Submodule.mem_bot ℂ).mp hu'.1, inner_zero_left, zero_add, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = r
    · rw [hv2 i fun e => hrs (hi.symm.trans e), inner_zero_right]
    · rw [hu2 i hi, inner_zero_left]

/-- If `T₁` realizes `Q` through `K_q`, `Lat T₂ = {H^{(k)} : k ≤ n}` and the invariant subspaces of
`T₁ ⊕ T₂` split, then `T₁ ⊕ T₂` realizes `Q ⊔ C_n` through `K_q ⊕ 0` and `0 ⊕ H e_r`. -/
theorem realizes_sumFam {n : ℕ} {T₁ : K₁ →L[ℂ] K₁}
    {T₂ : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)}
    (hH : ∃ v : H, v ≠ 0)
    (hJ : Lat T₂ = Set.range (fun k : Fin (n + 1) => jordanSub H n k))
    (hsplit : ∀ M ∈ Lat (blockOp T₁ 0 T₂), M = prodSub (interFst M) (interSnd M))
    {Q : Type*} [PartialOrder Q] {Kq : Q → Submodule ℂ K₁} (hR : Realizes T₁ Kq) :
    Realizes (blockOp T₁ 0 T₂) (sumFam Kq (coordSub H n)) := by
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hR
  refine ⟨?_, ?_, pairwise_ortho_sumFam hR3, ?_, ?_⟩
  · rintro (q | r)
    · exact prodSub_bot_ne_bot (hR1 q)
    · obtain ⟨v, hv⟩ := hH
      exact bot_prodSub_ne_bot (coordSub_ne_bot r hv)
  · rintro (q | r)
    · exact isClosed_prodSub (hR2 q) isClosed_bot_coe
    · exact isClosed_prodSub isClosed_bot_coe (isClosed_coordSub n r)
  · have e1 : (⨆ x, sumFam Kq (coordSub H n) x) = sumSub (sumFam Kq (coordSub H n)) Set.univ :=
      iSup_univ.symm
    have e2 : sumSub Kq Set.univ = ⊤ := by
      rw [sumSub, iSup_univ]
      exact hR4
    rw [e1, sumSub_sumFam, Set.preimage_univ, Set.preimage_univ, sumSub_coordSub_univ, e2]
    exact Submodule.eq_top_iff'.mpr fun v =>
      DisjointProof.mem_prodSub.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩
  · ext M
    constructor
    · intro hM
      have hs := hsplit M hM
      have h1 : interFst M ∈ Lat T₁ := by
        rw [interFst_eq_comap]
        exact GraphCrit.comap_incl₁_mem_Lat T₁ 0 T₂ hM
      rw [hR5] at h1
      obtain ⟨S₁, hS₁, hS₁eq⟩ := h1
      have h2 : interSnd M ∈ Lat T₂ := by
        rw [interSnd_eq_comap]
        exact DisjointProof.comap_incl₂_mem_Lat_zero T₁ T₂ hM
      rw [hJ] at h2
      obtain ⟨k, hk⟩ := h2
      have hk' : jordanSub H n k = interSnd M := hk
      refine ⟨{x | Sum.elim (fun q => q ∈ S₁) (fun r : Fin n => r.val < k.val) x}, ?_, ?_⟩
      · intro x y hyx hx
        rcases x with a | r <;> rcases y with b | s
        · exact hS₁ (Sum.inl_le_inl_iff.mp hyx) hx
        · exact absurd hyx Sum.not_inr_le_inl
        · exact absurd hyx Sum.not_inl_le_inr
        · have h3 : s.val ≤ r.val := Fin.le_iff_val_le_val.mp (Sum.inr_le_inr_iff.mp hyx)
          have h4 : r.val < k.val := hx
          show s.val < k.val
          omega
      · rw [sumSub_sumFam, hs]
        show prodSub (interFst M) (interSnd M) =
          prodSub (sumSub Kq S₁) (sumSub (coordSub H n) {r : Fin n | r.val < k.val})
        rw [← hS₁eq, ← jordanSub_eq_sumSub, hk']
    · rintro ⟨S, hS, rfl⟩
      rw [sumSub_sumFam]
      have hS₁ : IsLowerSet (Sum.inl ⁻¹' S : Set Q) := fun a b hba ha =>
        hS (Sum.inl_le_inl_iff.mpr hba) ha
      have hS₂ : IsLowerSet (Sum.inr ⁻¹' S : Set (Fin n)) := fun a b hba ha =>
        hS (Sum.inr_le_inr_iff.mpr hba) ha
      obtain ⟨k, hkn, hk⟩ := isLowerSet_fin hS₂
      refine DisjointProof.prodSub_mem_Lat ?_ ?_
      · rw [hR5]
        exact ⟨_, hS₁, rfl⟩
      · rw [hk, ← jordanSub_eq_sumSub, hJ]
        exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, rfl⟩

end Realize

end DisjointChain

end ISP
