import FinInv.SpecNonQnIff
import FinInv.Xi
import ISP.NonQnB
import ISP.GapNecA

/-!
# Gap dimensions of operators with `Lat T ≅ 𝒪(P)`, `P` a finite poset

`nonqn_iff : stmt_nonqn_iff` (`FinInv/SpecNonQnIff.lean`). The necessity is `ISP.prop_nonqn_nec`. For the sufficiency
let `Ξ = δ⁻¹(1)`. By `gap_sets` there is an operator `T` on `ℓ²` with an isomorphism of `𝒪(P)` onto `Lat T` such that
the label of a cover `S ⋖ S ∪ {p}` is finite if and only if `p ∈ Ξ`. A finite label means that the gap is
one-dimensional. A gap of a cover is one-dimensional or infinite-dimensional (`ISP.gaps_b_dim`), and a one-dimensional
gap has a finite label (`exists_label`); so the gaps with the label `∞` are infinite-dimensional.
-/

namespace FinInv

open ISP

/-- A one-dimensional gap `N' ⊖ N` has a finite label. -/
theorem exists_label {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    {N N' : Submodule ℂ H} (hN : N ∈ Lat T) (hN' : N' ∈ Lat T) (hle : N ≤ N')
    (h : Module.finrank ℂ ↥(N' ⊓ Nᗮ) = 1) : ∃ μ : ℂ, ∀ x ∈ N', T x - μ • x ∈ N := by
  have : CompleteSpace N := hN.1.completeSpace_coe
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.1 h
  -- every element of `N'` is the sum of an element of `N` and a multiple of `e`
  have hdec : ∀ x ∈ N', ∃ n ∈ N, ∃ c : ℂ, x = n + c • (e : H) := fun x hx => by
    obtain ⟨n, hn, k, hk, rfl⟩ := N.exists_add_mem_mem_orthogonal x
    have hkN' : k ∈ N' := by
      have h1 := N'.sub_mem hx (hle hn)
      rwa [add_sub_cancel_left] at h1
    obtain ⟨c, hc⟩ := he ⟨k, hkN', hk⟩
    exact ⟨n, hn, c, by rw [← Submodule.coe_smul, hc]⟩
  obtain ⟨n₁, hn₁, μ, hμ⟩ := hdec (T e) (hN'.2 _ e.2.1)
  refine ⟨μ, fun x hx => ?_⟩
  obtain ⟨n, hn, c, rfl⟩ := hdec x hx
  have h1 : T (n + c • (e : H)) - μ • (n + c • (e : H)) = T n + c • n₁ - μ • n := by
    rw [map_add, map_smul, hμ]
    module
  rw [h1]
  exact N.sub_mem (N.add_mem (hN.2 n hn) (N.smul_mem c hn₁)) (N.smul_mem μ hn)

/-- **Gap dimensions, finite posets.** -/
theorem nonqn_iff : stmt_nonqn_iff := by
  intro P _ _ δ hδ
  refine ⟨ISP.prop_nonqn_nec P δ hδ, fun ⟨⟨p₀, hp₀⟩, hch⟩ => ?_⟩
  classical
  have : Fintype P := Fintype.ofFinite P
  have h1top : ∀ p, δ p = 1 ↔ δ p ≠ ⊤ := fun p =>
    ⟨fun h => by
      rw [h]
      exact ENat.one_ne_top, fun h => (hδ p).resolve_right h⟩
  obtain ⟨T, t, ⟨e, he⟩, ht⟩ := (gap_sets P {p | δ p = 1}).2 ⟨fun h => by
      have h1 : p₀ ∈ {p | δ p = 1} := by rw [h]; trivial
      exact (h1top p₀).1 h1 hp₀, fun p _ q _ hpq => hch p q (hpq.mono fun x y h =>
        ⟨h.1, h.2.1, Or.inl h.2.2⟩)⟩
  let M : Set P → Submodule ℂ ell2 := fun S => if h : IsLowerSet S then (e ⟨S, h⟩ : Submodule ℂ ell2) else ⊥
  have hM : ∀ S (h : IsLowerSet S), M S = (e ⟨S, h⟩ : Submodule ℂ ell2) := fun S h => dite_eq_left h
  refine ⟨T, M, ⟨fun S hS => ?_, fun N hN => ?_, fun S S' hS hS' => ?_⟩, fun x S hS hx hS' => ?_⟩
  · rw [hM S hS]
    exact (e ⟨S, hS⟩).2
  · refine ⟨(e.symm ⟨N, hN⟩ : Set P), (e.symm ⟨N, hN⟩).lower, ?_⟩
    rw [hM _ (e.symm ⟨N, hN⟩).lower]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨N, hN⟩)
  · rw [hM S hS, hM S' hS']
    exact (e.le_iff_le (x := ⟨S, hS⟩) (y := ⟨S', hS'⟩)).symm
  · let L : LowerSet P := ⟨S, hS⟩
    let L' : LowerSet P := ⟨insert x S, hS'⟩
    have hcov : L ⋖ L' := Pos.covBy_of_adds ⟨hx, fun _ => Iff.rfl⟩
    have hlab := he L L' hcov
    have hiff := ht L L' x hcov (Set.mem_insert x S) hx
    rw [hM S hS, hM _ hS']
    change HasDim ((e L' : Submodule ℂ ell2) ⊓ (e L : Submodule ℂ ell2)ᗮ) (δ x)
    rcases hδ x with h | h
    · -- the label is finite
      obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.1 (hiff.2 h)
      rw [h]
      exact GapNec.hasDim_one_iff.2 ((hlab μ).1 hμ.symm).1
    · -- the label is `∞`
      have htop : t L L' = ⊤ := by
        by_contra h1
        exact (h1top x).1 (hiff.1 h1) h
      rw [h]
      refine GapNec.hasDim_top_iff.2 ?_
      have hlt : (e L : Submodule ℂ ell2) < e L' := e.lt_iff_lt.2 hcov.lt
      have hc : IsCoverIn T (e L : Submodule ℂ ell2) (e L') := by
        refine ⟨(e L).2, (e L').2, hlt, fun K hK h1 h2 => ?_⟩
        have h3 : e L ⋖ e L' := (apply_covBy_apply_iff e).2 hcov
        rcases h3.eq_or_eq (c := ⟨K, hK⟩) h1 h2 with h4 | h4
        · exact Or.inl (congrArg Subtype.val h4)
        · exact Or.inr (congrArg Subtype.val h4)
      have hcl : IsClosed (((e L' : Submodule ℂ ell2) ⊓ (e L : Submodule ℂ ell2)ᗮ : Submodule ℂ ell2) : Set ell2) :=
        (e L').2.1.inter (Submodule.isClosed_orthogonal _)
      have : CompleteSpace ↥((e L' : Submodule ℂ ell2) ⊓ (e L : Submodule ℂ ell2)ᗮ) := hcl.completeSpace_coe
      refine (gaps_b_dim hc).resolve_left fun h1 => ?_
      obtain ⟨μ, hμ⟩ := exists_label (e L).2 (e L').2 hlt.le h1
      have h2 := (hlab μ).2 ⟨h1, hμ⟩
      rw [htop] at h2
      exact WithTop.top_ne_coe h2

end FinInv
