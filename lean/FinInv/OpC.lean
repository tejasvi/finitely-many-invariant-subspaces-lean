import FinInv.OpA

/-!
# The spectrum on an operator range (Theorem 6.1(b), spectrum part)

Let `V : R → ℋ` be bounded and injective, `S` bounded on `R` with `V S = T V` (so `S = T|_{V R}`), and let `Q` be a
polynomial with `Q(T) ℋ ⊆ V R`.

* `notMem_spectrum_of_poly` (the `Q(ζ)` trick): if `ζ ∉ σ(T)` and `Q(ζ) ≠ 0`, then `ζ ∉ σ(S)`. For `y ∈ R` let
  `x = (T − ζ)^{-1} V y`; writing `Q = Q(ζ) + g (z − ζ)`, `Q(ζ) x = Q(T) x − g(T) V y ∈ V R`, so `x = V r` and
  `(S − ζ) r = y`; injectivity of `S − ζ` comes from that of `T − ζ`.
* `not_le_map_sup`: let `K, K'` be subspaces of `ℋ` with `(T − ζ)^{-1} K = K` and `K' ⊄ (T − ζ) ℋ + K`, and let
  `L, L'` be subspaces of `R` with `S L ⊆ L`, `V L ⊆ K` and `Q(T) K' ⊆ V L'`, `Q ≠ 0`. Then
  `L' ⊄ (S − ζ) L' + L`, that is, `S − ζ` does not induce a surjective operator on `L'/L`. Indeed, otherwise
  `L' ⊆ (S − ζ)^n L' + L` for all `n`; with `Q = (z − ζ)^q Q_1`, `Q_1(ζ) ≠ 0`, this gives
  `(T − ζ)^q Q_1(T) x ∈ (T − ζ)^{q+1} ℋ + K` for `x ∈ K'`, hence `Q_1(T) x ∈ (T − ζ) ℋ + K`, and
  `Q_1 = Q_1(ζ) + h (z − ζ)` gives `x ∈ (T − ζ) ℋ + K`.
-/

namespace FinInv

open ISP Polynomial

namespace Op

section Poly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `ζ ∉ σ(A)` iff `A − ζ` is invertible. -/
theorem notMem_spectrum_iff {A : H →L[ℂ] H} {ζ : ℂ} :
    ζ ∉ spectrum ℂ A ↔ IsUnit (A - ζ • (1 : H →L[ℂ] H)) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro h
    have h1 := h.neg
    rwa [neg_sub] at h1
  · intro h
    have h1 := h.neg
    rwa [neg_sub] at h1

/-- `P(T) = P(ζ) + (T − ζ) h(T) = P(ζ) + h(T) (T − ζ)` for some polynomial `h`. -/
theorem aeval_eq_eval_add (T : H →L[ℂ] H) (P : ℂ[X]) (ζ : ℂ) : ∃ h : ℂ[X], ∀ x,
    aeval T P x = P.eval ζ • x + (T - ζ • (1 : H →L[ℂ] H)) (aeval T h x) ∧
    aeval T P x = P.eval ζ • x + aeval T h ((T - ζ • (1 : H →L[ℂ] H)) x) := by
  obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (a := ζ) (p := P)
  obtain ⟨c, hc⟩ : ∃ c, c = P.eval ζ := ⟨_, rfl⟩
  rw [← hc] at hh ⊢
  have hP : P = C c + (X - C ζ) * h := by
    rw [← hh]
    ring
  refine ⟨h, fun x => ⟨?_, ?_⟩⟩
  · rw [hP]
    simp only [map_add, map_mul, aeval_C, aeval_X, map_sub, Algebra.algebraMap_eq_smul_one]
    rfl
  · rw [hP, mul_comm (X - C ζ) h]
    simp only [map_add, map_mul, aeval_C, aeval_X, map_sub, Algebra.algebraMap_eq_smul_one]
    rfl

/-- A `T`-invariant subspace is invariant under every `p(T)`. -/
theorem aeval_mem {T : H →L[ℂ] H} {W : Submodule ℂ H} (hW : ∀ w ∈ W, T w ∈ W) (p : ℂ[X]) :
    ∀ w ∈ W, aeval T p w ∈ W := by
  refine Polynomial.induction_on p (fun a w hw => ?_) (fun p q hp hq w hw => ?_) (fun n a ih w hw => ?_)
  · rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact W.smul_mem a hw
  · rw [map_add]
    exact W.add_mem (hp w hw) (hq w hw)
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ih _ (hW w hw)

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] {T : H →L[ℂ] H} {V : R →L[ℂ] H}
  {S : R →L[ℂ] R}

/-- `S − ζ` does not induce a surjective operator on `L'/L` (Theorem 6.1(b), `ζ ∈ Σ`). -/
theorem not_le_map_sup (hVS : ∀ r, V (S r) = T (V r)) {ζ : ℂ} {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    {K K' : Submodule ℂ H} (hTinv : K.comap ((T - ζ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) = K)
    (hgp : ¬ K' ≤ LinearMap.range ((T - ζ • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) ⊔ K)
    {L L' : Submodule ℂ R} (hLS : ∀ r ∈ L, S r ∈ L) (hLK : ∀ r ∈ L, V r ∈ K)
    (hQL' : ∀ x ∈ K', ∃ r ∈ L', V r = aeval T Q x) :
    ¬ L' ≤ L'.map ((S - ζ • (1 : R →L[ℂ] R) : R →L[ℂ] R) : R →ₗ[ℂ] R) ⊔ L := by
  intro h
  apply hgp
  obtain ⟨g, hg⟩ : ∃ g : ℂ[X], g = Q /ₘ (X - C ζ) ^ rootMultiplicity ζ Q := ⟨_, rfl⟩
  have hQfac : (X - C ζ) ^ rootMultiplicity ζ Q * g = Q := by
    rw [hg]
    exact pow_mul_divByMonic_rootMultiplicity_eq Q ζ
  have hgζ : g.eval ζ ≠ 0 := by
    rw [hg]
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero ζ hQ0
  obtain ⟨q, hq⟩ : ∃ q, q = rootMultiplicity ζ Q := ⟨_, rfl⟩
  rw [← hq] at hQfac
  obtain ⟨A, hA⟩ : ∃ A : R →L[ℂ] R, A = S - ζ • 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : H →L[ℂ] H, B = T - ζ • 1 := ⟨_, rfl⟩
  rw [← hA] at h
  rw [← hB] at hTinv ⊢
  have hVA : ∀ r, V (A r) = B (V r) := fun r => by
    rw [hA, hB]
    simp [hVS]
  have hAL : ∀ r ∈ L, A r ∈ L := fun r hr => by
    have e : A r = S r - ζ • r := by
      rw [hA]
      simp
    rw [e]
    exact L.sub_mem (hLS r hr) (L.smul_mem ζ hr)
  have hApow : ∀ n : ℕ, ∀ l ∈ L, (A ^ n) l ∈ L := by
    intro n
    induction n with
    | zero =>
      intro l hl
      rw [pow_zero]
      exact hl
    | succ n ih =>
      intro l hl
      rw [pow_succ', mul_apply_eq_comp]
      exact hAL _ (ih l hl)
  have hVpow : ∀ (n : ℕ) (r : R), V ((A ^ n) r) = (B ^ n) (V r) := by
    intro n
    induction n with
    | zero =>
      intro r
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih =>
      intro r
      rw [pow_succ', mul_apply_eq_comp, hVA, ih, pow_succ', mul_apply_eq_comp]
  have hBinv : ∀ n : ℕ, ∀ x, (B ^ n) x ∈ K → x ∈ K := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero] at hx
      exact hx
    | succ n ih =>
      intro x hx
      rw [pow_succ, mul_apply_eq_comp] at hx
      have h2 : x ∈ K.comap (B : H →ₗ[ℂ] H) := ih _ hx
      rwa [hTinv] at h2
  have hstep : ∀ n : ℕ, ∀ r ∈ L', ∃ r' ∈ L', ∃ l ∈ L, r = (A ^ n) r' + l := by
    intro n
    induction n with
    | zero =>
      intro r hr
      exact ⟨r, hr, 0, L.zero_mem, by simp⟩
    | succ n ih =>
      intro r hr
      obtain ⟨r', hr', l, hl, hrl⟩ := ih r hr
      obtain ⟨a, ha, l', hl', hal⟩ := Submodule.mem_sup.1 (h hr')
      obtain ⟨r'', hr'', har⟩ := ha
      have har' : A r'' = a := har
      refine ⟨r'', hr'', (A ^ n) l' + l, L.add_mem (hApow n l' hl') hl, ?_⟩
      rw [hrl, ← hal, ← har', map_add, pow_succ, mul_apply_eq_comp]
      abel
  have haevalB : aeval T (X - C ζ) = B := by
    rw [hB, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hQx : ∀ x, aeval T Q x = (B ^ q) (aeval T g x) := fun x => by
    rw [← hQfac, map_mul, map_pow, haevalB, mul_apply_eq_comp]
  obtain ⟨g', hg'⟩ := aeval_eq_eval_add T g ζ
  intro x hx
  obtain ⟨r, hr, hVr⟩ := hQL' x hx
  obtain ⟨r', -, l, hl, hrl⟩ := hstep (q + 1) r hr
  have h1 : (B ^ q) (aeval T g x - B (V r')) = V l := by
    rw [map_sub, ← hQx, ← hVr, hrl, map_add, hVpow, pow_succ, mul_apply_eq_comp]
    abel
  have h2 : aeval T g x - B (V r') ∈ K := hBinv q _ (by
    rw [h1]
    exact hLK l hl)
  have h3 : g.eval ζ • x ∈ LinearMap.range (B : H →ₗ[ℂ] H) ⊔ K := by
    have e : g.eval ζ • x = B (V r' - aeval T g' x) + (aeval T g x - B (V r')) := by
      rw [(hg' x).1, ← hB, map_sub]
      abel
    rw [e]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ h2
  have h4 := (LinearMap.range (B : H →ₗ[ℂ] H) ⊔ K).smul_mem (g.eval ζ)⁻¹ h3
  rwa [inv_smul_smul₀ hgζ] at h4

end Poly

section Spec

variable {H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] {T : H →L[ℂ] H} {V : R →L[ℂ] H}
  {S : R →L[ℂ] R}

/-- The `Q(ζ)` trick: `ζ ∉ σ(S)` if `ζ ∉ σ(T)` and `Q(ζ) ≠ 0` (Theorem 6.1(b), `ζ ∉ Σ`). -/
theorem notMem_spectrum_of_poly (hV : Function.Injective V) (hVS : ∀ r, V (S r) = T (V r)) (Q : ℂ[X])
    (hQ : ∀ x, ∃ r, V r = aeval T Q x) {ζ : ℂ} (hζ : ζ ∉ spectrum ℂ T) (hQζ : Q.eval ζ ≠ 0) :
    ζ ∉ spectrum ℂ S := by
  rw [notMem_spectrum_iff] at hζ ⊢
  obtain ⟨hTi, hTs⟩ := ContinuousLinearMap.isUnit_iff_bijective.1 hζ
  have hVSz : ∀ r, V ((S - ζ • (1 : R →L[ℂ] R)) r) = (T - ζ • (1 : H →L[ℂ] H)) (V r) := fun r => by
    simp [hVS]
  have hW : ∀ w ∈ LinearMap.range (V : R →ₗ[ℂ] H), T w ∈ LinearMap.range (V : R →ₗ[ℂ] H) := by
    rintro _ ⟨r, rfl⟩
    exact ⟨S r, hVS r⟩
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨fun r r' hrr => hV (hTi ?_), fun y => ?_⟩
  · rw [← hVSz, ← hVSz, hrr]
  · obtain ⟨x, hx⟩ := hTs (V y)
    obtain ⟨g, hg⟩ := aeval_eq_eval_add T Q ζ
    obtain ⟨r₁, hr₁⟩ := hQ x
    obtain ⟨r₂, hr₂⟩ := aeval_mem hW g (V y) ⟨y, rfl⟩
    have hr₂' : V r₂ = aeval T g (V y) := hr₂
    have hxr : V ((Q.eval ζ)⁻¹ • (r₁ - r₂)) = x := by
      rw [map_smul, map_sub, hr₁, hr₂', ← hx, (hg x).2, add_sub_cancel_right, inv_smul_smul₀ hQζ]
    refine ⟨(Q.eval ζ)⁻¹ • (r₁ - r₂), hV ?_⟩
    rw [hVSz, hxr, hx]

end Spec

end Op

end FinInv
