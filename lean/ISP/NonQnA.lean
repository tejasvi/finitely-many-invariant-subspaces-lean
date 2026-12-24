import ISP.SpecNonQn
import ISP.CorNecE
import ISP.ThmD

/-!
# `prop:nonqn`(i): successive one-dimensional gaps in a three-element interval have the same eigenvalue

`eig_eq_of_chain`: let `a ⋖ b` be a `1`-cover with eigenvalue `μ` and `b ⋖ c` a `1`-cover with eigenvalue `ν`, and
suppose that `a`, `b`, `c` are the only members of `Lat T` between `a` and `c`. Then `μ = ν`.

Proof: take `e` spanning `b ⊖ a` and `w ≠ 0` in `c ⊖ b`, and write `(T − ν) w = m₀ + c₀ e` with `m₀ ∈ a`. If `μ ≠ ν`,
then `v = w + c₀ (ν − μ)⁻¹ e` satisfies `(T − ν) v ∈ a`. With `K = c ⊖ a` and `P_K` the orthogonal projection,
`N = c ∩ P_K⁻¹(ℂ v)` is a closed invariant subspace with `a ⊆ N ⊆ c` (as in the proof of Lemma 2.1(b)), and it
contains `v` but not `e`, so it differs from `a`, `b` and `c`.
-/

open scoped InnerProductSpace

namespace ISP
namespace NonQn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}

omit [CompleteSpace H] in
lemma eq_zero_of_mem_orth {S : Submodule ℂ H} {x : H} (hx : x ∈ S) (hx' : x ∈ Sᗮ) : x = 0 :=
  inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx hx')

/-- **Successive `1`-covers in a three-element interval have the same eigenvalue.** -/
lemma eig_eq_of_chain {a b c : Submodule ℂ H} {μ ν : ℂ} (h1 : IsOneCover T a b μ) (h2 : IsOneCover T b c ν)
    (hint : ∀ L ∈ Lat T, a ≤ L → L ≤ c → L = a ∨ L = b ∨ L = c) : μ = ν := by
  by_contra hne
  obtain ⟨⟨hcov1, hr1⟩, he1⟩ := h1
  obtain ⟨⟨hcov2, hr2⟩, he2⟩ := h2
  have ha : a ∈ Lat T := hcov1.1
  have hc : c ∈ Lat T := hcov2.2.1
  have hab : a ≤ b := hcov1.2.2.1.le
  have hbc : b ≤ c := hcov2.2.2.1.le
  obtain ⟨e, he0, hspan⟩ := finrank_eq_one_iff'.mp hr1
  obtain ⟨w, hw0, -⟩ := finrank_eq_one_iff'.mp hr2
  have heb : (e : H) ∈ b := (Submodule.mem_inf.mp e.2).1
  have hea : (e : H) ∈ aᗮ := (Submodule.mem_inf.mp e.2).2
  have hwc : (w : H) ∈ c := (Submodule.mem_inf.mp w.2).1
  have hwb : (w : H) ∈ bᗮ := (Submodule.mem_inf.mp w.2).2
  have hwa : (w : H) ∈ aᗮ := Submodule.orthogonal_le hab hwb
  have hw0' : (w : H) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have he0' : (e : H) ≠ 0 := fun h => he0 (Subtype.ext h)
  have : CompleteSpace ↥a := ha.1.completeSpace_coe
  have hsup : a ⊔ aᗮ ⊓ b = b := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hab
  have hdecomp : ∀ v ∈ b, ∃ m ∈ a, ∃ t : ℂ, v = m + t • (e : H) := by
    intro v hv
    rw [← hsup] at hv
    obtain ⟨m, hm, g, hg, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨t, ht⟩ := hspan ⟨g, Submodule.mem_inf.mpr
      ⟨(Submodule.mem_inf.mp hg).2, (Submodule.mem_inf.mp hg).1⟩⟩
    have hgt : g = t • (e : H) := (congrArg Subtype.val ht).symm
    exact ⟨m, hm, t, by rw [hgt]⟩
  obtain ⟨m₀, hm₀, c₀, hc₀⟩ := hdecomp _ (he2 _ hwc)
  have hm₁ : T (e : H) - μ • (e : H) ∈ a := he1 _ heb
  have hνμ : ν - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have ht : c₀ / (ν - μ) * (ν - μ) = c₀ := div_mul_cancel₀ c₀ hνμ
  have hTv : T ((w : H) + (c₀ / (ν - μ)) • (e : H)) - ν • ((w : H) + (c₀ / (ν - μ)) • (e : H)) =
      m₀ + (c₀ / (ν - μ)) • (T (e : H) - μ • (e : H)) := by
    have key : T ((w : H) + (c₀ / (ν - μ)) • (e : H)) - ν • ((w : H) + (c₀ / (ν - μ)) • (e : H)) =
        (T (w : H) - ν • (w : H)) + (c₀ / (ν - μ)) • (T (e : H) - μ • (e : H)) -
          (c₀ / (ν - μ) * (ν - μ)) • (e : H) := by
      rw [map_add, map_smul]
      module
    rw [key, hc₀, ht]
    abel
  obtain ⟨v, hvdef⟩ : ∃ v : H, v = (w : H) + (c₀ / (ν - μ)) • (e : H) := ⟨_, rfl⟩
  have hvc : v ∈ c := by
    rw [hvdef]
    exact c.add_mem hwc (c.smul_mem _ (hbc heb))
  have hvK : v ∈ c ⊓ aᗮ := by
    refine Submodule.mem_inf.mpr ⟨hvc, ?_⟩
    rw [hvdef]
    exact aᗮ.add_mem hwa (aᗮ.smul_mem _ hea)
  have hTva : T v - ν • v ∈ a := by
    rw [hvdef, hTv]
    exact a.add_mem hm₀ (a.smul_mem _ hm₁)
  have hwv : (w : H) = v - (c₀ / (ν - μ)) • (e : H) := by
    rw [hvdef]
    abel
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at hwv
    exact hw0' (eq_zero_of_mem_orth (by rw [hwv]; exact b.neg_mem (b.smul_mem _ heb)) hwb)
  -- the projection onto `K = c ⊖ a`
  have hKcl : IsClosed ((c ⊓ aᗮ : Submodule ℂ H) : Set H) := isClosed_inf hc.1 (Submodule.isClosed_orthogonal a)
  have : (c ⊓ aᗮ).HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hKcl
  have : a.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed ha.1
  have hMK : a ≤ (c ⊓ aᗮ)ᗮ := a.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le inf_le_right)
  have hPM : ∀ m ∈ a, (c ⊓ aᗮ).orthogonalProjectionOnto m = 0 := fun m hm =>
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (hMK hm)
  have hac : a ≤ c := hab.trans hbc
  have hdec : ∀ h ∈ c, h - ((c ⊓ aᗮ).orthogonalProjectionOnto h : H) ∈ a := by
    intro h hh
    have hm : a.starProjection h ∈ a := a.starProjection_apply_mem h
    have hk : h - a.starProjection h ∈ c ⊓ aᗮ :=
      Submodule.mem_inf.mpr ⟨c.sub_mem hh (hac hm), Submodule.sub_starProjection_mem_orthogonal h⟩
    have e1 : ((c ⊓ aᗮ).orthogonalProjectionOnto h : H) = h - a.starProjection h := by
      have e2 : (c ⊓ aᗮ).orthogonalProjectionOnto h =
          (c ⊓ aᗮ).orthogonalProjectionOnto (a.starProjection h) +
            (c ⊓ aᗮ).orthogonalProjectionOnto (h - a.starProjection h) := by
        rw [← map_add, add_sub_cancel]
      rw [e2, hPM _ hm, zero_add,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, hk⟩ : ↥(c ⊓ aᗮ))]
    rw [e1, sub_sub_cancel]
    exact hm
  -- the subspace `N = c ∩ P_K⁻¹(ℂ v)`
  obtain ⟨vK, hvK'⟩ : ∃ vK : ↥(c ⊓ aᗮ), (vK : H) = v := ⟨⟨v, hvK⟩, rfl⟩
  have hPv : (c ⊓ aᗮ).orthogonalProjectionOnto v = vK := by
    rw [← hvK']
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self vK
  have hmemN : ∀ y : H, y ∈ c ⊓ (Submodule.span ℂ {vK}).comap (c ⊓ aᗮ).orthogonalProjectionOnto.toLinearMap ↔
      y ∈ c ∧ (c ⊓ aᗮ).orthogonalProjectionOnto y ∈ Submodule.span ℂ {vK} := fun y => Iff.rfl
  have hNLat : c ⊓ (Submodule.span ℂ {vK}).comap (c ⊓ aᗮ).orthogonalProjectionOnto.toLinearMap ∈ Lat T := by
    have hcl : IsClosed (((Submodule.span ℂ {vK}).comap (c ⊓ aᗮ).orthogonalProjectionOnto.toLinearMap :
        Submodule ℂ H) : Set H) := by
      show IsClosed ((c ⊓ aᗮ).orthogonalProjectionOnto ⁻¹'
        ((Submodule.span ℂ {vK} : Submodule ℂ ↥(c ⊓ aᗮ)) : Set ↥(c ⊓ aᗮ)))
      exact (Submodule.closed_of_finiteDimensional (Submodule.span ℂ {vK})).preimage
        (c ⊓ aᗮ).orthogonalProjectionOnto.continuous
    refine ⟨isClosed_inf hc.1 hcl, ?_⟩
    intro y hy
    rw [hmemN] at hy ⊢
    obtain ⟨hyc, hyv⟩ := hy
    refine ⟨hc.2 y hyc, ?_⟩
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hyv
    have hy' : y = (y - ((c ⊓ aᗮ).orthogonalProjectionOnto y : H)) + s • v := by
      rw [← hs, Submodule.coe_smul, hvK', sub_add_cancel]
    have hTy : T y = T (y - ((c ⊓ aᗮ).orthogonalProjectionOnto y : H)) + s • (ν • v + (T v - ν • v)) := by
      conv_lhs => rw [hy']
      rw [map_add, map_smul, add_sub_cancel]
    rw [hTy, map_add, map_smul, map_add, map_smul, hPM _ (ha.2 _ (hdec y hyc)), hPM _ hTva, hPv, zero_add,
      add_zero]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self vK))
  have hle1 : a ≤ c ⊓ (Submodule.span ℂ {vK}).comap (c ⊓ aᗮ).orthogonalProjectionOnto.toLinearMap := by
    intro m hm
    rw [hmemN, hPM m hm]
    exact ⟨hac hm, Submodule.zero_mem _⟩
  have hvN : v ∈ c ⊓ (Submodule.span ℂ {vK}).comap (c ⊓ aᗮ).orthogonalProjectionOnto.toLinearMap := by
    rw [hmemN, hPv]
    exact ⟨hvc, Submodule.mem_span_singleton_self vK⟩
  rcases hint _ hNLat hle1 inf_le_left with hN | hN | hN
  · rw [hN] at hvN
    exact hv0 (eq_zero_of_mem_orth hvN (Submodule.mem_inf.mp hvK).2)
  · rw [hN] at hvN
    have hwb' : (w : H) ∈ b := by
      rw [hwv]
      exact b.sub_mem hvN (b.smul_mem _ heb)
    exact hw0' (eq_zero_of_mem_orth hwb' hwb)
  · have heN : (e : H) ∈ c ⊓ (Submodule.span ℂ {vK}).comap (c ⊓ aᗮ).orthogonalProjectionOnto.toLinearMap := by
      rw [hN]
      exact hbc heb
    rw [hmemN] at heN
    have heK : (e : H) ∈ c ⊓ aᗮ := Submodule.mem_inf.mpr ⟨hbc heb, hea⟩
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, heK⟩ : ↥(c ⊓ aᗮ))] at heN
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp heN.2
    have hs' : s • v = (e : H) := by
      rw [← hvK']
      exact congrArg Subtype.val hs
    have hsw : s • (w : H) ∈ b := by
      have : s • (w : H) = (e : H) - (s * (c₀ / (ν - μ))) • (e : H) := by
        rw [hwv, smul_sub, hs', smul_smul]
      rw [this]
      exact b.sub_mem heb (b.smul_mem _ heb)
    have hsw0 : s • (w : H) = 0 := eq_zero_of_mem_orth hsw (bᗮ.smul_mem s hwb)
    rcases smul_eq_zero.mp hsw0 with hs0 | hw00
    · rw [hs0, zero_smul] at hs'
      exact he0' hs'.symm
    · exact hw0' hw00

end NonQn
end ISP
