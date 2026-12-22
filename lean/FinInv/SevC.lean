import FinInv.SevB

/-!
# Theorem 6.1, per eigenvalue: the spaces `𝒳_{μ,m} ⊆ 𝒴_{μ,m}` of `𝓡_μ`

For the output `E` of Theorem 5.3 for `T − μ` (`EigData`), let `𝒴_{μ,m} = 𝓡_μ ∩ H_m` (`Ye`) and `𝒳_{μ,m}` the closure
of `(T − μ)^r H_m` in `𝓡_μ` (`Xe`). Both belong to `Lat Sh` (`Ye_mem_lat`, `Xe_mem_lat`), `𝒳 ⊆ 𝒴`, they increase with
`m`, `Sh^r 𝒴 ⊆ 𝒳` (`shpow_Ye_le_Xe`), and `𝒴/𝒳` is finite-dimensional (`fin_Ye_Xe`), so every subspace between them is
closed (`isClosed_between`). An element of `Lat Sh` between `𝒳_{μ,m}` and `𝒴_{μ,m}` has first coordinate `m` under
the isomorphism `φ` of Theorem 5.3 (`phi_fst_between`).
-/

namespace FinInv
namespace Sev

open ISP

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {D : GapData}
  {Hm : D.M → Submodule ℂ H} {μ : ℂ} {r : ℕ} (E : EigData T D Hm μ r)

/-- `𝒴_{μ,m} = 𝓡_μ ∩ H_m`. -/
abbrev Ye (m : D.M) : Submodule ℂ E.R := funY E.X (Hm m)

/-- `𝒳_{μ,m}`: the closure of `(T − μ)^r H_m` in `𝓡_μ`. -/
noncomputable abbrev Xe (m : D.M) : Submodule ℂ E.R := funX E.X (T - μ • (1 : H →L[ℂ] H)) r (Hm m)

lemma hm_mem_lat (hb : GPBase T Hm) (m : D.M) : Hm m ∈ Lat T := by
  obtain ⟨e, he⟩ := hb.iso
  rw [← he m]
  exact (e m).2

lemma X_Sh (x : E.R) : E.X (E.Sh x) = T (E.X x) - μ • E.X x := by
  have h := congrArg (fun f => f x) E.comm
  simpa using h

lemma X_Sh_pow (n : ℕ) (x : E.R) :
    E.X ((E.Sh ^ n) x) = ((T - μ • (1 : H →L[ℂ] H)) ^ n) (E.X x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    have h := congrArg (fun f => f ((E.Sh ^ n) x)) E.comm
    simpa using h

lemma Ye_mem_lat (hb : GPBase T Hm) (m : D.M) : Ye E m ∈ Lat E.Sh := by
  obtain ⟨hc, hi⟩ := hm_mem_lat hb m
  refine ⟨hc.preimage E.X.continuous, fun x hx => ?_⟩
  show E.X (E.Sh x) ∈ Hm m
  rw [X_Sh]
  exact (Hm m).sub_mem (hi _ hx) ((Hm m).smul_mem μ hx)

lemma Xe_mem_lat (hb : GPBase T Hm) (m : D.M) : Xe E m ∈ Lat E.Sh := by
  obtain ⟨_, hi⟩ := hm_mem_lat hb m
  refine ⟨Submodule.isClosed_topologicalClosure _, fun x hx => ?_⟩
  have hinv : ∀ y ∈ ((Hm m).map (((T - μ • (1 : H →L[ℂ] H)) ^ r : H →L[ℂ] H) : H →ₗ[ℂ] H)).comap
      (E.X : E.R →ₗ[ℂ] H), E.Sh y ∈ ((Hm m).map (((T - μ • (1 : H →L[ℂ] H)) ^ r : H →L[ℂ] H) :
        H →ₗ[ℂ] H)).comap (E.X : E.R →ₗ[ℂ] H) := by
    intro y hy
    obtain ⟨h, hh, hyh⟩ := hy
    refine ⟨T h - μ • h, (Hm m).sub_mem (hi h hh) ((Hm m).smul_mem μ hh), ?_⟩
    show ((T - μ • (1 : H →L[ℂ] H)) ^ r) (T h - μ • h) = E.X (E.Sh y)
    rw [X_Sh]
    have hyh' : ((T - μ • (1 : H →L[ℂ] H)) ^ r) h = E.X y := hyh
    have hc : (T - μ • (1 : H →L[ℂ] H)) ^ r * (T - μ • (1 : H →L[ℂ] H)) =
        (T - μ • (1 : H →L[ℂ] H)) * (T - μ • (1 : H →L[ℂ] H)) ^ r := (Commute.self_pow _ r).eq.symm
    have := congrArg (fun f => f h) hc
    simp only [mul_apply_eq_comp] at this
    rw [show T h - μ • h = (T - μ • (1 : H →L[ℂ] H)) h by simp, this, hyh']
    simp
  exact map_mem_closure E.Sh.continuous hx (fun y hy => hinv y hy)

lemma Xe_le_Ye (hb : GPBase T Hm) (m : D.M) : Xe E m ≤ Ye E m := by
  obtain ⟨hc, _⟩ := Ye_mem_lat E hb m
  refine Submodule.topologicalClosure_minimal _ ?_ hc
  rintro y ⟨h, hh, hyh⟩
  have hyh' : ((T - μ • (1 : H →L[ℂ] H)) ^ r) h = E.X y := hyh
  show E.X y ∈ Hm m
  rw [← hyh']
  have hT : ∀ n : ℕ, ∀ x ∈ Hm m, ((T - μ • (1 : H →L[ℂ] H)) ^ n) x ∈ Hm m := by
    obtain ⟨_, hi⟩ := hm_mem_lat hb m
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', mul_apply_eq_comp]
      have := ih x hx
      simpa using (Hm m).sub_mem (hi _ this) ((Hm m).smul_mem μ this)
  exact hT r h hh

lemma shpow_Ye_le_Xe (m : D.M) {y : E.R} (hy : y ∈ Ye E m) : (E.Sh ^ r) y ∈ Xe E m :=
  Submodule.le_topologicalClosure _ ⟨E.X y, hy, (X_Sh_pow E r y).symm⟩

lemma Ye_mono (hb : GPBase T Hm) {m m' : D.M} (h : m ≤ m') : Ye E m ≤ Ye E m' :=
  fun _ hy => (GenPos.le_iff hb m m').2 h hy

lemma Xe_mono (hb : GPBase T Hm) {m m' : D.M} (h : m ≤ m') : Xe E m ≤ Xe E m' :=
  Submodule.topologicalClosure_mono (Submodule.comap_mono (Submodule.map_mono ((GenPos.le_iff hb m m').2 h)))

/-- An element of `Lat Sh` between `𝒳_{μ,m}` and `𝒴_{μ,m}` has first coordinate `m`. -/
lemma phi_fst_between {L : ↥(Lat E.Sh)} {m : D.M} (h1 : Xe E m ≤ L.val) (h2 : L.val ≤ Ye E m) :
    (E.φ L).val.1 = m := by
  obtain ⟨m', -, huniq⟩ := E.part_a L.val L.2
  have a := huniq m ⟨h1, h2⟩
  have b := huniq (E.φ L).val.1 ⟨(E.φ_mem L).1, (E.φ_mem L).2.1⟩
  rw [a, b]

lemma fin_Ye_Xe (hb : GPBase T Hm) (m : D.M) : FiniteDimensional ℂ ↥(Ye E m ⊓ (Xe E m)ᗮ) := by
  obtain ⟨L, hL⟩ : ∃ L : ↥(Lat E.Sh), L.val = Ye E m := ⟨⟨_, Ye_mem_lat E hb m⟩, rfl⟩
  have hfst := phi_fst_between E (L := L) (by rw [hL]; exact Xe_le_Ye E hb m) hL.le
  have hdim := (E.φ_mem L).2.2
  rw [hfst, hL] at hdim
  rcases hdim with ⟨htop, -⟩ | ⟨n, -, hfin, -⟩
  · exact absurd htop (ENat.natCast_ne_top _)
  · exact hfin

/-- Every subspace between `𝒳_{μ,m}` and `𝒴_{μ,m}` is closed. -/
lemma isClosed_between (hb : GPBase T Hm) (m : D.M) {W : Submodule ℂ E.R} (h1 : Xe E m ≤ W)
    (h2 : W ≤ Ye E m) : IsClosed (W : Set E.R) := by
  have hXc : IsClosed (Xe E m : Set E.R) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace ↥(Xe E m) := hXc.completeSpace_coe
  have := fin_Ye_Xe E hb m
  have : FiniteDimensional ℂ ↥((Xe E m)ᗮ ⊓ W) :=
    Submodule.finiteDimensional_of_le (fun x hx =>
      Submodule.mem_inf.2 ⟨h2 (Submodule.mem_inf.1 hx).2, (Submodule.mem_inf.1 hx).1⟩)
  rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h1]
  exact Submodule.isClosed_sup_finiteDimensional _ _ hXc

end Sev
end FinInv
