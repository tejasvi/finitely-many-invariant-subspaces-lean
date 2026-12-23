import FinInv.AsmA
import FinInv.AsmI
import FinInv.SpecSeveral
import FinInv.Struct8
import ISP.DoubAdm

/-!
# Theorem A, sufficiency: the assembly

`thmA_suff_of_several (hS : stmt_thm_several) (hC : stmt_compress_ell2) (h : stmt_thm_base0) : stmt_thmA_suff`.
Let `t` be admissible with finite labels in `Σ`.
* Theorem 3.1 (`thm_structure`) gives `(L, t) ≅ L(M; (k_μ, κ_μ)_{μ ∈ Λ})`, with `Λ` the set of finite labels, so
  `Λ ⊆ Σ`.
* Theorem 4.1 for `ℋ' = 0` (`h`), applied to `M̂ = M ∪ {0}`, gives `T` on `ℓ²` with `σ(T) = Σ` and `m ↦ ℋ_m`, and
  Theorem 6.1 (`hS`), applied to the gap data `hat D` on `M̂` (`k_μ(0) = 0`), gives `S = T|_𝓡` with
  `φ : Lat S ≅ L(M̂; …)`.
* `L₀ = φ⁻¹(0_M, 0)`. The interval above `L₀` in `Lat S` is `≅ L(M; …) ≅ L` (`Asm.intervalIso`), the gaps above `L₀`
  include an infinite-dimensional one (the first coordinate changes along a maximal chain from `L₀` to `𝓡`), and
  `S − ζ` is not onto `𝓡/L₀` for `ζ ∈ Σ`, since `(φ L₀).1 = 0_M ≠ 1 = (φ 𝓡).1`.
* `hC` (`stmt_compress_ell2`): the compression of `S` to `L₀ᗮ`, identified with `ℓ²`, has spectrum `Σ`, its lattice is
  the interval above `L₀`, and labels correspond.

The case `Λ = ∅` needs no separate treatment: Theorem 6.1 is stated for all gap data, and then `L(M̂; …)` is `M̂`.

The three premises are proved: `Sev.thm_several` (`FinInv/SevMain.lean`), `compress_ell2` (`FinInv/OpF.lean`) and
`thm_base0` (`FinInv/Base0Main.lean`). The result without a premise is `thmA_suff` (`FinInv/Base0Use.lean`), and a
version relative to a given operator `T'` is `ThmB.thmA_split` (`FinInv/ThmBGen.lean`).
-/

namespace FinInv
namespace Asm

open ISP

/-- The compression to `L₀ᗮ` and the identification of `L₀ᗮ` with `ℓ²`: for `S` on a separable Hilbert space `R` and
`L₀ ∈ Lat S` such that `(S − ζ)L = L` for all `L ∈ Lat S` when `ζ ∉ Σ`, `S − ζ` is not onto `R/L₀` when `ζ ∈ Σ`, and
`L₀ᗮ` is infinite-dimensional, there is `T` on `ℓ²` with `σ(T) = Σ` and an isomorphism of the interval above `L₀` in
`Lat S` onto `Lat T` that preserves the labels of covers (in the form of `IsGapLabel`). -/
def stmt_compress_ell2 : Prop :=
  ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] [TopologicalSpace.SeparableSpace R]
    (S : R →L[ℂ] R) (L₀ : ↥(Lat S)) (Sig : Set ℂ),
    (∀ ζ ∉ Sig, ∀ L : ↥(Lat S),
      (L : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) = L) →
    (∀ ζ ∈ Sig, ¬ (⊤ : Submodule ℂ R) ≤
      (⊤ : Submodule ℂ R).map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ (L₀ : Submodule ℂ R)) →
    ¬ FiniteDimensional ℂ ↥((L₀ : Submodule ℂ R)ᗮ) →
    ∃ (T : ell2 →L[ℂ] ell2) (Ψ : {M : ↥(Lat S) // L₀ ≤ M} ≃o ↥(Lat T)), spectrum ℂ T = Sig ∧
      ∀ M M' : {M : ↥(Lat S) // L₀ ≤ M}, M ≤ M' → ∀ μ : ℂ,
        (Module.finrank ℂ ↥((Ψ M' : Submodule ℂ ell2) ⊓ (Ψ M : Submodule ℂ ell2)ᗮ) = 1 ∧
            ∀ x ∈ (Ψ M' : Submodule ℂ ell2), T x - μ • x ∈ (Ψ M : Submodule ℂ ell2)) ↔
          (Module.finrank ℂ ↥((M'.1 : Submodule ℂ R) ⊓ (M.1 : Submodule ℂ R)ᗮ) = 1 ∧
            ∀ x ∈ (M'.1 : Submodule ℂ R), S x - μ • x ∈ (M.1 : Submodule ℂ R))

theorem finite_glat (D : GapData) : Finite (GLat D) := by
  classical
  let N : ℕ := Finset.univ.sup (fun p : D.Λ × D.M => D.k p.1.1 p.2)
  have hN : ∀ (μ : D.Λ) (m : D.M), D.k μ.1 m ≤ N := fun μ m =>
    Finset.le_sup (f := fun p : D.Λ × D.M => D.k p.1.1 p.2) (Finset.mem_univ (μ, m))
  let f : GLat D → D.M × (D.Λ → Fin (N + 1)) := fun u =>
    (u.val.1, fun μ => ⟨u.val.2 μ, Nat.lt_succ_of_le ((u.prop μ).trans (hN μ u.val.1))⟩)
  refine Finite.of_injective f fun u v huv => ?_
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg Prod.snd huv
  apply Subtype.ext
  refine Prod.ext h1 (funext fun μ => ?_)
  exact congrArg Fin.val (congrFun h2 μ)

/-- An order isomorphism restricts to the elements above `a` and above `φ a`. -/
def isoSub {α β : Type*} [LE α] [LE β] (φ : α ≃o β) (a : α) (b : β) (hb : φ a = b) :
    {x : α // a ≤ x} ≃o {y : β // b ≤ y} where
  toFun x := ⟨φ x, by rw [← hb]; exact φ.le_iff_le.2 x.2⟩
  invFun y := ⟨φ.symm y, φ.le_iff_le.1 (by rw [φ.apply_symm_apply, hb]; exact y.2)⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := fun {x y} => φ.le_iff_le

theorem top_mem_lat {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] (S : R →L[ℂ] R) :
    (⊤ : Submodule ℂ R) ∈ Lat S :=
  ⟨by rw [Submodule.top_coe]; exact isClosed_univ, fun _ _ => Submodule.mem_top⟩

theorem bot_ne_top_of_card {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M] (h : 2 ≤ Fintype.card M) :
    (⊥ : M) ≠ ⊤ := by
  have : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.1 h
  exact bot_ne_top

/-- **Theorem A**, sufficiency, relative to Theorem 6.1 (`stmt_thm_several`), to the compression to `L₀ᗮ` with the
identification with `ℓ²` (`stmt_compress_ell2`), and to Theorem 4.1 for `ℋ' = 0` (`stmt_thm_base0`). -/
theorem thmA_suff_of_several (hS : stmt_thm_several) (hC : stmt_compress_ell2) (h : stmt_thm_base0) :
    stmt_thmA_suff := by
  intro L _ _ _ t Sig hcpt hconn hA hfin
  obtain ⟨D, hcard, hD, hΛ, e, he⟩ := (thm_structure L t).1 hA
  -- `Λ ⊆ Σ`
  have hΛS : (↑D.Λ : Set ℂ) ⊆ Sig := by
    intro μ hμ
    rw [hΛ] at hμ
    obtain ⟨x, y, hxy, hxyμ⟩ := hμ
    exact hfin x y μ hxy hxyμ
  -- Theorem 4.1 for `M̂` and Theorem 6.1 for `hat D`
  have hbt : (⊥ : (hat D).M) ≠ ⊤ := WithBot.bot_ne_coe (a := (⊤ : D.M))
  obtain ⟨T₀, Hm, hG, hspec, hgp⟩ := h (hat D).M hbt Sig hcpt hconn
  have := ISP.FunctorIII.ell2_separable
  obtain ⟨R, _, _, _, X, S, hsep, -, -, φ, -, hlab, hinf, hres, hnsurj⟩ :=
    hS ell2 (hat D) T₀ Hm Sig (isGapData_hat hD hcard) (fun μ _ => hat_k_bot D μ) hΛS hG hspec hgp
  have := hsep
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
  obtain ⟨T, Ψ, hTspec, hTlab⟩ := hC R S L₀ Sig hres hnsurj' hinfdim
  -- the isomorphism `L ≃o Lat T`
  let F : L ≃o {M : ↥(Lat S) // L₀ ≤ M} :=
    e.trans ((intervalIso D).trans (isoSub φ L₀ (emb D (gbot D)) hL₀).symm)
  have hφF : ∀ x : L, φ (F x).1 = emb D (e x) := fun x => φ.apply_symm_apply _
  refine ⟨T, hTspec, F.trans Ψ, fun x y hxy μ => ?_⟩
  have hFcov : F x ⋖ F y := (apply_covBy_apply_iff F).2 hxy
  have hcovS : (F x).1 ⋖ (F y).1 :=
    ⟨hFcov.lt, fun c h1 h2 => hFcov.2 (c := ⟨c, (F x).2.trans h1.le⟩) h1 h2⟩
  have key : (Module.finrank ℂ ↥(((F y).1 : Submodule ℂ R) ⊓ ((F x).1 : Submodule ℂ R)ᗮ) = 1 ∧
      ∀ z ∈ ((F y).1 : Submodule ℂ R), S z - μ • z ∈ ((F x).1 : Submodule ℂ R)) ↔
      GStep (hat D) (emb D (e x)) (emb D (e y)) μ := by
    rw [← hφF x, ← hφF y]
    exact hlab (F x).1 (F y).1 hcovS μ
  exact (he x y hxy μ).trans ((gstep_emb D _ _ μ).symm.trans (key.symm.trans (hTlab (F x) (F y) hFcov.le μ).symm))

end Asm
end FinInv
