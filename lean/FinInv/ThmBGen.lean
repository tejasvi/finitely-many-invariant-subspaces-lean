import FinInv.ThmBTransfer
import FinInv.ThmBSuffMain
import FinInv.RieszMain

/-!
# Theorem B

`thmB_suff : stmt_thmB_suff` (`FinInv/SpecThmBSuff.lean`), the sufficiency in Theorem B (`thmB`) of T. S. Tomar,
"Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), for any number of factors of the
two types (a) and (b), and `thmB_iff`, the theorem as an equivalence, with the necessity `thmB_nec`
(`FinInv/RieszMain.lean`). The three statements after Theorem B in the paper (the space of `T` is separable; when `T`
can be taken on `ℓ²`; the case where (b) holds for all `i`) are not stated in this file.

* `thmA_split`: the sufficiency in Theorem A relative to an operator `T'` with finite lattice, as in Theorem 4.1
  (`thm_base`): the operator `S` on `ℓ²` with `σ(S) = Σ` and `LatL S ≅ (L, t)` can be chosen with `Splits T' S`. The
  proof is that of `Asm.thmA_suff_of_several` with the operator of `thm_base`; by `splits_of_lift` and `splits_of_onto`
  the splitting passes from this operator to its restriction to the operator range of Theorem 6.1 (`thm_several_c`) and
  to the compression.
* `real_prod`: the induction on the number of factors. There is a closed disc of positive radius that contains `Σ`
  and has a point of `Σ` on its boundary: its centre has distance `1` from a point of `Σ`, and its radius is the maximal
  distance from the centre to a point of `Σ`. The factor whose component contains this boundary point is added last, by
  `thmA_split` in case (a), and as a Jordan block (`jordan_hyp`, `incl₁_fst_mem`) in case (b).
-/

namespace FinInv
namespace ThmB

open Polynomial ISP ISP.GraphCrit Asm ThmBSuffA

/-- The sufficiency in Theorem A relative to an operator `T'` with finite lattice. -/
theorem thmA_split (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ)
    (hcpt : IsCompact Sig) (hconn : IsConnected Sig) (hA : Admissible L t) (hfin : FinLabelsIn t Sig) {H' : Type}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {T' : H' →L[ℂ] H'} (hT' : (Lat T').Finite)
    (hdisj : Disjoint (spectrum ℂ T') Sig) {z₀ a : ℂ} (ha : a ∈ Sig) (hpos : 0 < ‖a - z₀‖)
    (hmax : ∀ z ∈ Sig ∪ spectrum ℂ T', ‖z - z₀‖ ≤ ‖a - z₀‖) :
    ∃ S : ell2 →L[ℂ] ell2, spectrum ℂ S = Sig ∧ IsLatL S L t ∧ Splits T' S := by
  obtain ⟨D, hcard, hD, hΛ, e, he⟩ := (thm_structure L t).1 hA
  -- `Λ ⊆ Σ`
  have hΛS : (↑D.Λ : Set ℂ) ⊆ Sig := by
    intro μ hμ
    rw [hΛ] at hμ
    obtain ⟨x, y, hxy, hxyμ⟩ := hμ
    exact hfin x y μ hxy hxyμ
  -- Theorem 4.1 for `M̂` and Theorem 6.1 for `hat D`
  have hbt : (⊥ : (hat D).M) ≠ ⊤ := WithBot.bot_ne_coe (a := (⊤ : D.M))
  obtain ⟨T₀, Hm, hG, hspec, hgp, hlat⟩ :=
    thm_base (hat D).M hbt Sig hcpt hconn H' T' hdisj z₀ a ha hpos hmax
  have := ISP.FunctorIII.ell2_separable
  obtain ⟨R, _, _, _, X', S, hsep, hXinj, hXS, φ, -, hlab, hinf, hres, hnsurj, -, -, Q, -, hQ, G, hXG, -⟩ :=
    Sev.thm_several_c ell2 (hat D) T₀ Hm Sig (isGapData_hat hD hcard) (fun μ _ => hat_k_bot D μ) hΛS hG hspec hgp
  have := hsep
  -- the splitting passes from `T₀` to `S`
  have hsp₀ : Splits T' T₀ := by
    intro N hN z hz
    rw [hlat] at hN
    obtain ⟨N', -, m, rfl⟩ := hN
    exact ⟨hz.1, (Hm m).zero_mem⟩
  have hXS' : ∀ r, X' (S r) = T₀ (X' r) := fun r => DFunLike.congr_fun hXS r
  have hspS : Splits T' S := splits_of_lift hXS'
    (fun r => hXinj ((DFunLike.congr_fun hXG (X' r)).trans (Base0.aeval_intertwine X' hXS' Q r).symm)) hT'
    (fun z hz h => Set.disjoint_left.1 hdisj hz (hQ z h)) hsp₀
  -- `L₀ = φ⁻¹(0_M, 0)` and `𝓡` as the top of `Lat S`
  set L₀ : ↥(Lat S) := φ.symm (emb D (gbot D)) with hL₀def
  have hL₀ : φ L₀ = emb D (gbot D) := φ.apply_symm_apply _
  let topL : ↥(Lat S) := ⟨⊤, top_mem_lat S⟩
  have htop : ∀ M : ↥(Lat S), M ≤ topL := fun M => show (M : Submodule ℂ R) ≤ ⊤ from le_top
  have hφtop : (φ topL).val.1 = ⊤ := by
    let x₀ : GLat (hat D) := ⟨(⊤, fun _ => 0), fun _ => Nat.zero_le _⟩
    have h1 : φ (φ.symm x₀) ≤ φ topL := φ.le_iff_le.2 (htop _)
    rw [φ.apply_symm_apply] at h1
    exact eq_top_iff.2 h1.1
  have hφL₀ : (φ L₀).val.1 = ((⊥ : D.M) : WithBot D.M) := by rw [hL₀]; rfl
  have hne1 : (φ L₀).val.1 ≠ (φ topL).val.1 := by
    rw [hφL₀, hφtop]
    intro h'
    exact bot_ne_top_of_card hcard (WithBot.coe_injective (h'.trans WithBot.coe_top.symm))
  -- `S − ζ` is not onto `𝓡/L₀` for `ζ ∈ Σ`
  have hnsurj' : ∀ ζ ∈ Sig, ¬ (⊤ : Submodule ℂ R) ≤
      (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ (L₀ : Submodule ℂ R) :=
    fun ζ hζ => hnsurj ζ hζ L₀ topL (htop L₀) hne1
  -- `L₀ᗮ` is infinite-dimensional
  have : Finite ↥(Lat S) := @Finite.of_equiv _ _ (finite_glat (hat D)) φ.symm.toEquiv
  have : Fintype ↥(Lat S) := Fintype.ofFinite _
  have hinfdim : ¬ FiniteDimensional ℂ ↥((L₀ : Submodule ℂ R)ᗮ) := by
    obtain ⟨n, c, hc0, hcn, hcov⟩ := ISP.DoubCore.exists_isMaxChain (htop L₀)
    have hmono : ∀ i, i ≤ n → L₀ ≤ c i := by
      intro i
      induction i with
      | zero => intro _; rw [hc0]
      | succ i ih => intro hi; exact (ih (by omega)).trans (hcov i (by omega)).le
    obtain ⟨i, hi, hdiff⟩ : ∃ i < n, (φ (c i)).val.1 ≠ (φ (c (i + 1))).val.1 := by
      by_contra hno
      push Not at hno
      have hconst : ∀ i, i ≤ n → (φ (c i)).val.1 = (φ L₀).val.1 := by
        intro i
        induction i with
        | zero => intro _; rw [hc0]
        | succ i ih => intro hi; rw [← hno i (by omega), ih (by omega)]
      exact hne1 (by rw [← hconst n le_rfl, hcn])
    intro hfd
    have hsub : ((c (i + 1) : ↥(Lat S)) : Submodule ℂ R) ⊓ ((c i : ↥(Lat S)) : Submodule ℂ R)ᗮ ≤
        (L₀ : Submodule ℂ R)ᗮ :=
      inf_le_right.trans (Submodule.orthogonal_le (hmono i hi.le))
    exact hinf (c i) (c (i + 1)) (hcov i hi) hdiff (Submodule.finiteDimensional_of_le hsub)
  -- the compression to `L₀ᗮ`, identified with `ℓ²`
  obtain ⟨T, Ψ, P, hTspec, hTlab, hP, hPS⟩ := compress_onto R S L₀ Sig hres hnsurj' hinfdim
  have hsplit : Splits T' T := splits_of_onto P hP hPS hspS
  -- the isomorphism `L ≃o Lat T`
  let F : L ≃o {M : ↥(Lat S) // L₀ ≤ M} :=
    e.trans ((intervalIso D).trans (isoSub φ L₀ (emb D (gbot D)) hL₀).symm)
  have hφF : ∀ x : L, φ (F x).1 = emb D (e x) := fun x => φ.apply_symm_apply _
  refine ⟨T, hTspec, ⟨F.trans Ψ, fun x y hxy μ => ?_⟩, hsplit⟩
  have hFcov : F x ⋖ F y := (apply_covBy_apply_iff F).2 hxy
  have hcovS : (F x).1 ⋖ (F y).1 :=
    ⟨hFcov.lt, fun c h1 h2 => hFcov.2 (c := ⟨c, (F x).2.trans h1.le⟩) h1 h2⟩
  have key : (Module.finrank ℂ ↥(((F y).1 : Submodule ℂ R) ⊓ ((F x).1 : Submodule ℂ R)ᗮ) = 1 ∧
      ∀ z ∈ ((F y).1 : Submodule ℂ R), S z - μ • z ∈ ((F x).1 : Submodule ℂ R)) ↔
      GStep (hat D) (emb D (e x)) (emb D (e y)) μ := by
    rw [← hφF x, ← hφF y]
    exact hlab (F x).1 (F y).1 hcovS μ
  exact (he x y hxy μ).trans ((gstep_emb D _ _ μ).symm.trans (key.symm.trans (hTlab (F x) (F y) hFcov.le μ).symm))

/-- **The induction**: a product of factors (a) and (b) over pairwise disjoint sets. -/
theorem real_prod : ∀ (c : ℕ) (Li : Fin (c + 1) → Type) [∀ i, Lattice (Li i)] [∀ i, BoundedOrder (Li i)]
    [∀ i, Fintype (Li i)] (ti : ∀ i, Li i → Li i → WithTop ℂ) (Sg : Fin (c + 1) → Set ℂ),
    (∀ i j, i ≠ j → Disjoint (Sg i) (Sg j)) → (∀ i, IsCompact (Sg i) ∧ IsConnected (Sg i)) →
    (∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
      ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
        ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ)) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (T : H →L[ℂ] H),
      spectrum ℂ T = (⋃ i, Sg i) ∧ IsLatL T (∀ i, Li i) (piLab Li ti) := by
  intro c
  induction c with
  | zero =>
    intro Li il ib ift ti Sg _ hcc hfac
    have hU : (⋃ i, Sg i) = Sg 0 := by
      ext z
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Fin.fin_one_eq_zero i] at hi, fun h => ⟨0, h⟩⟩
    have hlab : ∀ x y : ∀ i, Li i, x ⋖ y → piLab Li ti x y = ti 0 (fin1Iso Li x) (fin1Iso Li y) := by
      intro x y hxy
      have hne : x 0 ≠ y 0 := fun h => hxy.lt.ne (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
      exact piLab_eq hxy hne
    rcases hfac 0 with ⟨hadm, hfl⟩ | ⟨ω, hω, hch, hnt, hcov⟩
    · obtain ⟨T, hσ, hL⟩ := thmA_suff_of_base0 thm_base0 (Li 0) (ti 0) (Sg 0) (hcc 0).1 (hcc 0).2 hadm hfl
      exact ⟨ell2, inferInstance, inferInstance, inferInstance, T, by rw [hσ, hU],
        isLatL_congr hL (fin1Iso Li) hlab⟩
    · obtain ⟨H, i1, i2, i3, -, S, hσ, hL⟩ := jordan_hyp ω (Li 0) (ti 0) hch hnt hcov
      exact ⟨H, i1, i2, i3, S, by rw [hσ, hU, hω], isLatL_congr hL (fin1Iso Li) hlab⟩
  | succ c ih =>
    intro Li il ib ift ti Sg hdisj hcc hfac
    -- a point `a` at maximal distance from `z₀`, in the component `j`
    obtain ⟨s₀, hs₀⟩ := (hcc 0).2.nonempty
    have hs₀' : s₀ ∈ ⋃ i, Sg i := Set.mem_iUnion.2 ⟨0, hs₀⟩
    obtain ⟨a, ha, hmax⟩ := (isCompact_iUnion fun i => (hcc i).1).exists_isMaxOn ⟨s₀, hs₀'⟩
      (f := fun z : ℂ => ‖z - (s₀ + 1)‖) (continuous_id.sub continuous_const).norm.continuousOn
    have hmax' : ∀ z ∈ ⋃ i, Sg i, ‖z - (s₀ + 1)‖ ≤ ‖a - (s₀ + 1)‖ := fun z hz => hmax hz
    have hpos : 0 < ‖a - (s₀ + 1)‖ := by
      have h1 := hmax' s₀ hs₀'
      have h2 : s₀ - (s₀ + 1) = -1 := by ring
      rw [h2, norm_neg, norm_one] at h1
      linarith
    obtain ⟨j, haj⟩ := Set.mem_iUnion.1 ha
    -- the other factors
    obtain ⟨H', i1, i2, i3, T', hσ', hL'⟩ := ih (fun k => Li (j.succAbove k)) (fun k => ti (j.succAbove k))
      (fun k => Sg (j.succAbove k)) (fun k k' hkk' => hdisj _ _ (fun h => hkk' (Fin.succAbove_right_injective h)))
      (fun k => hcc _) (fun k => hfac _)
    have hfin : (Lat T').Finite := by
      obtain ⟨e', -⟩ := hL'
      exact Set.finite_coe_iff.1 (Finite.of_equiv _ e'.toEquiv)
    have hd : Disjoint (spectrum ℂ T') (Sg j) := by
      rw [hσ']
      exact Set.disjoint_iUnion_left.2 fun k => hdisj _ _ (Fin.succAbove_ne j k)
    -- the factor `j`
    obtain ⟨HS, s1, s2, s3, S, hσS, hLS, hsp⟩ : ∃ (HS : Type) (_ : NormedAddCommGroup HS) (_ : InnerProductSpace ℂ HS)
        (_ : CompleteSpace HS) (S : HS →L[ℂ] HS), spectrum ℂ S = Sg j ∧ IsLatL S (Li j) (ti j) ∧ Splits T' S := by
      rcases hfac j with ⟨hadm, hfl⟩ | ⟨ω, hω, hch, hnt, hcov⟩
      · obtain ⟨S, h1, h2, h3⟩ := thmA_split (Li j) (ti j) (Sg j) (hcc j).1 (hcc j).2 hadm hfl hfin hd haj hpos
          fun z hz => hmax' z (by
            rcases hz with hz | hz
            · exact Set.mem_iUnion.2 ⟨j, hz⟩
            · rw [hσ'] at hz
              obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
              exact Set.mem_iUnion.2 ⟨_, hk⟩)
        exact ⟨ell2, inferInstance, inferInstance, inferInstance, S, h1, h2, h3⟩
      · obtain ⟨HS, s1, s2, s3, s4, S, h1, h2⟩ := jordan_hyp ω (Li j) (ti j) hch hnt hcov
        refine ⟨HS, s1, s2, s3, S, by rw [h1, hω], h2, fun N hN z hz => ?_⟩
        exact ThmBSuffB.incl₁_fst_mem hfin (fun h => Set.disjoint_left.1 hd h (by rw [hω]; rfl)) h1 hN hz
    -- the product decomposition `∏_i L_i ≅ (∏_k L_{j.succAbove k}) × L_j`
    let f : (∀ i, Li i) ≃o (∀ k, Li (j.succAbove k)) × Li j :=
      (Fin.insertNthOrderIso Li j).symm.trans OrderIso.prodComm
    have hf1 : ∀ x : ∀ i, Li i, (f x).1 = fun k => x (j.succAbove k) := fun _ => rfl
    have hf2 : ∀ x : ∀ i, Li i, (f x).2 = x j := fun _ => rfl
    have hrule : ∀ x y : ∀ i, Li i, x ⋖ y →
        ((f x).2 = (f y).2 → piLab Li ti x y = piLab (fun k => Li (j.succAbove k)) (fun k => ti (j.succAbove k))
          (f x).1 (f y).1) ∧ ((f x).1 = (f y).1 → piLab Li ti x y = ti j (f x).2 (f y).2) := by
      intro x y hxy
      obtain ⟨i, hi, hrest⟩ := Pi.covBy_iff.1 hxy
      refine ⟨fun h2 => ?_, fun h1 => ?_⟩
      · rw [hf2, hf2] at h2
        have hij : i ≠ j := fun h => hi.lt.ne (h ▸ h2)
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        have hcov' : (f x).1 ⋖ (f y).1 := by
          rw [hf1, hf1]
          refine Pi.covBy_iff.2 ⟨k, hi, fun k' hk' => hrest _ fun h => hk' (Fin.succAbove_right_injective h)⟩
        rw [piLab_eq hxy hi.lt.ne, piLab_eq hcov' (by rw [hf1, hf1]; exact hi.lt.ne)]
        rfl
      · have hij : i = j := by
          by_contra hne
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          have := congrFun h1 k
          rw [hf1, hf1] at this
          exact hi.lt.ne this
        subst hij
        rw [hf2, hf2]
        exact piLab_eq hxy hi.lt.ne
    refine ⟨WithLp 2 (H' × HS), inferInstance, inferInstance, inferInstance, blockOp T' 0 S, ?_,
      prod_split hsp hL' hLS f hrule⟩
    rw [ThmBSuffB.spectrum_blockOp, hσS, hσ']
    ext z
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨k, hk⟩ | hz)
      · exact ⟨_, hk⟩
      · exact ⟨j, hz⟩
    · rintro ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij
        exact Or.inr hi
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exact Or.inl ⟨k, hi⟩

/-- **Theorem B** (`thmB`), sufficiency. -/
theorem thmB_suff : stmt_thmB_suff := by
  intro L _ _ _ t Sig hne hc hdata
  obtain ⟨c, Sg, hinj, hcomp, hall, Li, il, ib, ift, ti, e, hl, hfac⟩ := hdata
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := by
    obtain ⟨i, -⟩ := hall z₀ hz₀
    exact ⟨c - 1, by have := i.pos; omega⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (Sg i) (Sg j) := by
    intro i j hij
    obtain ⟨z, -, hz⟩ := hcomp i
    obtain ⟨w, -, hw⟩ := hcomp j
    rw [hz, hw]
    exact disjoint_cc (fun h => hij (hinj (by rw [hz, hw, h])))
  have hcc : ∀ i, IsCompact (Sg i) ∧ IsConnected (Sg i) := by
    intro i
    obtain ⟨z, hz, hzi⟩ := hcomp i
    rw [hzi]
    exact ⟨hc.of_isClosed_subset (isClosed_cc hc.isClosed z) (connectedComponentIn_subset Sig z),
      ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩⟩
  have hU : (⋃ i, Sg i) = Sig := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨w, -, hw⟩ := hcomp i
      rw [hw] at hi
      exact connectedComponentIn_subset Sig w hi
    · intro hz
      obtain ⟨i, hi⟩ := hall z hz
      exact ⟨i, hi ▸ mem_connectedComponentIn hz⟩
  obtain ⟨H, i1, i2, i3, T, hσ, hL⟩ := real_prod c Li ti Sg hdisj hcc hfac
  refine ⟨H, i1, i2, i3, T, by rw [hσ, hU], isLatL_congr hL e fun x y hxy => ?_⟩
  have hc' : e x ⋖ e y := (apply_covBy_apply_iff e).2 hxy
  obtain ⟨i, hi, -⟩ := Pi.covBy_iff.1 hc'
  rw [hl x y hxy i hi.lt.ne, piLab_eq hc' hi.lt.ne]

/-- **Theorem B** (`thmB`): let `(L, t)` be a finite labelled lattice and `Σ ⊂ ℂ` nonempty and compact. There is a
bounded operator `T` on a Hilbert space with `σ(T) = Σ` and `LatL T ≅ (L, t)` if and only if `Σ` has finitely many
connected components `Σ_1, …, Σ_c` and `(L, t) ≅ ∏_i (L_i, t_i)`, where for each `i` (a) `t_i` is admissible and all its
finite labels belong to `Σ_i`, or (b) `Σ_i = {ω}`, and `L_i` is a chain with at least two elements all of whose covers
are `ω`-covers. The Hilbert space is in `Type`; this is no restriction, since a space with an operator with finitely
many closed invariant subspaces is separable and hence isometric to a space in `Type`. -/
theorem thmB_iff (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (t : L → L → WithTop ℂ) (Sig : Set ℂ)
    (hne : Sig.Nonempty) (hc : IsCompact Sig) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (T : H →L[ℂ] H),
      spectrum ℂ T = Sig ∧ IsLatL T L t) ↔
    ∃ (c : ℕ) (Sg : Fin c → Set ℂ),
      Function.Injective Sg ∧ (∀ i, ∃ z ∈ Sig, Sg i = connectedComponentIn Sig z) ∧
      (∀ z ∈ Sig, ∃ i, connectedComponentIn Sig z = Sg i) ∧
      ∃ (Li : Fin c → Type) (_ : ∀ i, Lattice (Li i)) (_ : ∀ i, BoundedOrder (Li i)) (_ : ∀ i, Fintype (Li i))
        (ti : ∀ i, Li i → Li i → WithTop ℂ) (e : L ≃o ((i : Fin c) → Li i)),
        (∀ x y : L, x ⋖ y → ∀ i, e x i ≠ e y i → t x y = ti i (e x i) (e y i)) ∧
        ∀ i, (Admissible (Li i) (ti i) ∧ FinLabelsIn (ti i) (Sg i)) ∨
          ∃ ω : ℂ, Sg i = {ω} ∧ (∀ x y : Li i, x ≤ y ∨ y ≤ x) ∧ Nontrivial (Li i) ∧
            ∀ x y : Li i, x ⋖ y → ti i x y = (ω : WithTop ℂ) :=
  ⟨fun ⟨H, i1, i2, i3, T, hσ, hL⟩ => @thmB_nec H i1 i2 i3 T L _ _ _ t Sig hne hc hσ hL, thmB_suff L t Sig hne hc⟩

end ThmB
end FinInv
