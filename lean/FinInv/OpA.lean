import FinInv.MoreA

/-!
# Operator plumbing for Theorem A: `eq:res`, the closed graph lift, and the CRT polynomials

* `eq_res_of_gpBase`: `eq:res` in the setting `ISP.GPBase` of §5, `(T − ζ) ℋ_m = ℋ_m` for `ζ ∉ σ(T)`.
* `exists_lift` (closed graph theorem): if `X : R → H` is bounded and injective, `A : E → H` is bounded and
  `ran A ⊆ ran X`, then `X⁻¹ A : E → R` is bounded. With `A = p(T)` this gives the bounded maps `X_i⁻¹ p(T)` of the
  proof of Theorem 6.1.
* `exists_crt`, `prod_dvd_sum_sub_one`: for distinct `λ_i` and `r ≥ 0` there are polynomials `e_i` with
  `e_i ≡ 1 (mod (z − λ_i)^r)` and `e_i ∈ ∏_{j ≠ i} (z − λ_j)^r ℂ[z]`, and then `∏_i (z − λ_i)^r` divides
  `∑_i e_i − 1` (Bezout for the pairwise coprime `(z − λ_i)^r`).
-/

namespace FinInv

open ISP Polynomial Filter Topology

namespace Op

section Shift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `eq:res` in the setting of §5: `(T − ζ) ℋ_m = ℋ_m` for `ζ ∉ σ(T)`. -/
theorem eq_res_of_gpBase [CompleteSpace H] {M : Type*} [Lattice M] [BoundedOrder M] [Finite M]
    {T : H →L[ℂ] H} {Hm : M → Submodule ℂ H} (h : GPBase T Hm) {ζ : ℂ} (hζ : ζ ∉ spectrum ℂ T) (m : M) :
    (Hm m).map ((T - ζ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) = Hm m :=
  eq_res H T (GenPos.lat_finite h) ζ hζ (Hm m) (GenPos.mem_lat h m)

end Shift

section Lift

variable {E R H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup R] [NormedSpace ℂ R] [CompleteSpace R] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Closed graph theorem: if `X : R → H` is injective and `ran A ⊆ ran X`, then `X⁻¹ A` is bounded. -/
theorem exists_lift (X : R →L[ℂ] H) (hX : Function.Injective X) (A : E →L[ℂ] H) (hA : ∀ x, ∃ y, X y = A x) :
    ∃ B : E →L[ℂ] R, ∀ x, X (B x) = A x := by
  choose f hf using hA
  let g : E →ₗ[ℂ] R :=
    { toFun := f
      map_add' := fun x y => hX (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun c x => hX (by rw [map_smul, hf, hf, map_smul, RingHom.id_apply]) }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u x y hu hgu => ?_, fun x => hf x⟩
  apply hX
  have h1 : Tendsto (fun n => X (g (u n))) atTop (𝓝 (X y)) := (X.continuous.tendsto y).comp hgu
  have e : (fun n => X (g (u n))) = fun n => A (u n) := funext fun n => hf (u n)
  have h2 : Tendsto (fun n => X (g (u n))) atTop (𝓝 (A x)) := by
    rw [e]
    exact (A.continuous.tendsto x).comp hu
  rw [tendsto_nhds_unique h1 h2]
  exact (hf x).symm

end Lift

section CRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- CRT polynomials: `e_i ≡ 1 (mod (z − λ_i)^r)` and `∏_{j ≠ i} (z − λ_j)^r ∣ e_i`. -/
theorem exists_crt (lam : ι → ℂ) (hinj : Function.Injective lam) (r : ℕ) :
    ∃ e : ι → ℂ[X], ∀ i, (X - C (lam i)) ^ r ∣ e i - 1 ∧
      (∏ j ∈ Finset.univ.erase i, (X - C (lam j)) ^ r) ∣ e i := by
  have hcop : ∀ i, ∃ a b : ℂ[X],
      a * (X - C (lam i)) ^ r + b * ∏ j ∈ Finset.univ.erase i, (X - C (lam j)) ^ r = 1 := fun i => by
    have h : IsCoprime ((X - C (lam i)) ^ r) (∏ j ∈ Finset.univ.erase i, (X - C (lam j)) ^ r) :=
      IsCoprime.prod_right fun j hj => by
        have h1 : IsCoprime (X - C (lam i)) (X - C (lam j)) :=
          pairwise_coprime_X_sub_C hinj (Finset.ne_of_mem_erase hj).symm
        exact h1.pow
    exact h
  choose a b hab using hcop
  refine ⟨fun i => b i * ∏ j ∈ Finset.univ.erase i, (X - C (lam j)) ^ r, fun i => ⟨⟨-a i, ?_⟩, dvd_mul_left _ _⟩⟩
  linear_combination hab i

/-- `∏_i (z − λ_i)^r` divides `∑_i e_i − 1`. -/
theorem prod_dvd_sum_sub_one (lam : ι → ℂ) (hinj : Function.Injective lam) (r : ℕ) (e : ι → ℂ[X])
    (he : ∀ i, (X - C (lam i)) ^ r ∣ e i - 1 ∧ (∏ j ∈ Finset.univ.erase i, (X - C (lam j)) ^ r) ∣ e i) :
    (∏ i, (X - C (lam i)) ^ r) ∣ (∑ i, e i) - 1 := by
  refine Fintype.prod_dvd_of_coprime (fun i j hij => ?_) fun i => ?_
  · have h1 : IsCoprime (X - C (lam i)) (X - C (lam j)) := pairwise_coprime_X_sub_C hinj hij
    exact h1.pow
  · have hsplit : (∑ j, e j) - 1 = (e i - 1) + ∑ j ∈ Finset.univ.erase i, e j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [hsplit]
    refine dvd_add (he i).1 (Finset.dvd_sum fun j hj => ?_)
    have hij : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ i⟩
    exact dvd_trans (Finset.dvd_prod_of_mem (fun k => (X - C (lam k)) ^ r) hij) (he j).2

end CRT

end Op

end FinInv
