import ISP.FunctorB0
import ISP.FunctorGlueC

/-!
# Theorem 9.8 (b): the generators in `V`

For a gap datum `(M; k, κ)`, generators `c : Fin p → M` (injective, every `m` with `k(m) ≠ 0` among them), and
`N_m = V_m ∩ ker π_m` (`FunctorGlue.Nsub`), let `gV_m = sect c m δ₀` be the generator `X_i` with `c_i = m`
(`gV_m = 0` if there is none).

* `cf m s b` is the coefficient `b` of `π_m(s) ∈ ℂ[z]/(z^{k(m)})`, `0` for `b ≥ k(m)`. Multiplication by `z^a` shifts
  the coefficients by `a`, cut off at `k(m)` (`cf_zop_pow`), and `π_m(z^a gV_m) = z^a` (`cf_zop_pow_gV`).
* `vgen_of`: `gV` satisfies the generator conditions `VGen` with the exponents `k(m)` and
  `e(m, m') = (gapE D m m').toNat`.
  * Spanning: `s ≡ ∑_{a < k(m)} cf m s a · z^a gV_m` modulo `N_m`.
  * Nilpotency and independence: from the coefficients of `π_m`.
  * Naturality: `π_{m'}(gV_m) = z^{e(m, m')} = π_{m'}(z^{e(m, m')} gV_{m'})` (`piM_le`).
-/

open ISP.Functor ISP.FunctorGlue

namespace ISP
namespace FunctorB

variable {D : GapDatum} {p n : ℕ}

/-- The coefficient `b` of `π_m(s)` (`0` for `b > n`). -/
noncomputable def cf (D : GapDatum) (c : Fin p → D.M) (m : D.M) (s : Vsp p n) (b : ℕ) : ℂ :=
  if h : b < n + 1 then piM D c m s ⟨b, h⟩ else 0

lemma cf_of_lt (c : Fin p → D.M) (m : D.M) (s : Vsp p n) {b : ℕ} (h : b < n + 1) :
    cf D c m s b = piM D c m s ⟨b, h⟩ := by
  simp [cf, h]

lemma cf_of_not_lt (c : Fin p → D.M) (m : D.M) (s : Vsp p n) {b : ℕ} (h : ¬ b < n + 1) : cf D c m s b = 0 := by
  simp [cf, h]

lemma cf_fin (c : Fin p → D.M) (m : D.M) (s : Vsp p n) (b : Fin (n + 1)) : cf D c m s b.val = piM D c m s b :=
  cf_of_lt c m s b.isLt

lemma cf_ge (c : Fin p → D.M) (m : D.M) (s : Vsp p n) {b : ℕ} (hb : D.k m ≤ b) : cf D c m s b = 0 := by
  by_cases h : b < n + 1
  · rw [cf_of_lt c m s h]
    exact piM_ge c m s (b := ⟨b, h⟩) hb
  · exact cf_of_not_lt c m s h

lemma cf_sub (c : Fin p → D.M) (m : D.M) (s t : Vsp p n) (b : ℕ) :
    cf D c m (s - t) b = cf D c m s b - cf D c m t b := by
  by_cases h : b < n + 1
  · simp [cf, h]
  · simp [cf, h]

lemma cf_smul (c : Fin p → D.M) (m : D.M) (x : ℂ) (s : Vsp p n) (b : ℕ) :
    cf D c m (x • s) b = x * cf D c m s b := by
  by_cases h : b < n + 1
  · simp [cf, h]
  · simp [cf, h]

lemma cf_sum (c : Fin p → D.M) (m : D.M) {ι : Type*} (t : Finset ι) (f : ι → Vsp p n) (b : ℕ) :
    cf D c m (∑ i ∈ t, f i) b = ∑ i ∈ t, cf D c m (f i) b := by
  by_cases h : b < n + 1
  · simp [cf, h]
  · simp [cf, h]

lemma piM_eq_zero_iff (c : Fin p → D.M) (m : D.M) (s : Vsp p n) :
    piM D c m s = 0 ↔ ∀ b, cf D c m s b = 0 := by
  constructor
  · intro h b
    by_cases hb : b < n + 1
    · rw [cf_of_lt c m s hb, h]
      rfl
    · exact cf_of_not_lt c m s hb
  · intro h
    funext b
    rw [← cf_fin]
    exact h b

lemma cf_zop (hkn : ∀ m, D.k m ≤ n + 1) (c : Fin p → D.M) (m : D.M) (s : Vsp p n) (b : ℕ) :
    cf D c m (zop p n s) b = if 1 ≤ b ∧ b < D.k m then cf D c m s (b - 1) else 0 := by
  by_cases hb : b < n + 1
  · rw [cf_of_lt c m _ hb, piM_zop hkn c m s ⟨b, hb⟩]
    dsimp only
    split_ifs with h1
    · rw [cf_of_lt c m s (show b - 1 < n + 1 by omega)]
    · rfl
  · have := hkn m
    have h1 : ¬ (1 ≤ b ∧ b < D.k m) := by omega
    rw [ite_eq_right h1]
    exact cf_of_not_lt c m _ hb

/-- Multiplication by `z^a` shifts the coefficients by `a`, cut off at `k(m)`. -/
lemma cf_zop_pow (hkn : ∀ m, D.k m ≤ n + 1) (c : Fin p → D.M) (m : D.M) (s : Vsp p n) (a : ℕ) :
    ∀ b, cf D c m ((zop p n ^ a) s) b = if a ≤ b ∧ b < D.k m then cf D c m s (b - a) else 0 := by
  induction a with
  | zero =>
    intro b
    rw [pow_zero, one_apply_eq_self]
    split_ifs with hb
    · rw [Nat.sub_zero]
    · exact cf_ge c m s (by omega)
  | succ a ih =>
    intro b
    rw [pow_succ', mul_apply_eq_comp, cf_zop hkn]
    split_ifs with h1 h2 h2
    · rw [ih, ite_eq_left (show a ≤ b - 1 ∧ b - 1 < D.k m by omega)]
      congr 1
      omega
    · rw [ih, ite_eq_right (show ¬ (a ≤ b - 1 ∧ b - 1 < D.k m) by omega)]
    · exfalso
      omega
    · rfl

/-- `δ₀`: the coefficient vector of `1 ∈ ℂ[z]/(z^{n+1})`. -/
def delta0 (n : ℕ) : Fin (n + 1) → ℂ := fun b => if b.val = 0 then 1 else 0

/-- The generator `X_i` with `c_i = m` (`0` if there is none). -/
noncomputable def gV (c : Fin p → D.M) (m : D.M) : Vsp p n := sect c m (delta0 n)

lemma cf_gV (hD : IsGapDatum D) {c : Fin p → D.M} (hinj : Function.Injective c)
    (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) (m : D.M) (b : ℕ) :
    cf D c m (gV (n := n) c m) b = if b = 0 ∧ 0 < D.k m then 1 else 0 := by
  by_cases hb : b < n + 1
  · rw [cf_of_lt c m _ hb, gV, piM_sect hD hinj hgen m (delta0 n) ⟨b, hb⟩]
    unfold delta0
    dsimp only
    split_ifs with h1 h2 h3 h3 <;> first | rfl | omega
  · rw [ite_eq_right (show ¬ (b = 0 ∧ 0 < D.k m) by omega)]
    exact cf_of_not_lt c m _ hb

/-- `π_m(z^a gV_m) = z^a`. -/
lemma cf_zop_pow_gV (hD : IsGapDatum D) (hkn : ∀ m, D.k m ≤ n + 1) {c : Fin p → D.M}
    (hinj : Function.Injective c) (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) (m : D.M) (a b : ℕ) :
    cf D c m ((zop p n ^ a) (gV c m)) b = if b = a ∧ a < D.k m then 1 else 0 := by
  rw [cf_zop_pow hkn c m _ a b, cf_gV hD hinj hgen m]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | omega

lemma toNat_gapE (m m' : D.M) : (gapE D m m').toNat = eps D m m' := by
  by_cases h : D.k m ≤ D.k m' + D.κ m m'
  · have h1 : gapE D m m' = ((eps D m m' : ℕ) : ℤ) := by
      unfold gapE eps
      omega
    rw [h1]
    simp
  · have h1 : eps D m m' = 0 := by
      unfold eps
      omega
    rw [h1, Int.toNat_eq_zero]
    unfold gapE
    omega

/-- The generators `gV` satisfy the generator conditions in `V`. -/
theorem vgen_of (hD : IsGapDatum D) (hkn : ∀ m, D.k m ≤ n + 1) {c : Fin p → D.M} (hinj : Function.Injective c)
    (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) :
    ∃ g : D.M → Vsp p n, VGen c (Nsub D n c) D.k (fun m m' => (gapE D m m').toNat) g := by
  classical
  have hmem : ∀ m, gV (n := n) c m ∈ Vm c m := fun m => sect_mem_Vm c m (delta0 n)
  have hz := cf_zop_pow_gV hD hkn hinj hgen
  refine ⟨gV c, ⟨hmem, fun m s hs => ?_, fun m => ?_, fun m coef hcoef => ?_, fun m m' hmm => ?_⟩⟩
  · -- spanning
    have hsum : (∑ a : Fin (D.k m), cf D c m s a • (zop p n ^ (a : ℕ)) (gV c m)) ∈
        Submodule.span ℂ (Set.range fun a : Fin (D.k m) => (zop p n ^ (a : ℕ)) (gV c m)) :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hN : s - ∑ a : Fin (D.k m), cf D c m s a • (zop p n ^ (a : ℕ)) (gV c m) ∈ Nsub D n c m := by
      refine mem_Nsub.2 ⟨(Vm c m).sub_mem hs
        ((Vm c m).sum_mem fun a _ => (Vm c m).smul_mem _ (zop_pow_mem_Vm (hmem m) _)), ?_⟩
      refine (piM_eq_zero_iff c m _).2 fun b => ?_
      rw [cf_sub, cf_sum]
      simp only [cf_smul, hz]
      by_cases hb : b < D.k m
      · rw [Finset.sum_eq_single (⟨b, hb⟩ : Fin (D.k m))]
        · simp [hb]
        · intro a _ ha
          have hne : ¬ (b = (a : ℕ) ∧ (a : ℕ) < D.k m) := fun h => ha (Fin.ext h.1.symm)
          rw [ite_eq_right hne, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [cf_ge c m s (show D.k m ≤ b by omega), Finset.sum_eq_zero, sub_zero]
        intro a _
        have hne : ¬ (b = (a : ℕ) ∧ (a : ℕ) < D.k m) := fun h => hb (h.1 ▸ a.isLt)
        rw [ite_eq_right hne, mul_zero]
    have hs' : s = (s - ∑ a : Fin (D.k m), cf D c m s a • (zop p n ^ (a : ℕ)) (gV c m)) +
        ∑ a : Fin (D.k m), cf D c m s a • (zop p n ^ (a : ℕ)) (gV c m) := by
      abel
    rw [hs']
    exact Submodule.add_mem_sup hN hsum
  · -- nilpotency
    refine mem_Nsub.2 ⟨zop_pow_mem_Vm (hmem m) _, (piM_eq_zero_iff c m _).2 fun b => ?_⟩
    rw [hz, ite_eq_right (fun h => lt_irrefl _ h.2)]
  · -- independence
    have h0 := (piM_eq_zero_iff c m _).1 (mem_Nsub.1 hcoef).2
    funext a
    have h1 := h0 a
    rw [cf_sum] at h1
    simp only [cf_smul, hz] at h1
    rw [Finset.sum_eq_single a] at h1
    · simpa using h1
    · intro a' _ ha'
      have hne : ¬ ((a : ℕ) = (a' : ℕ) ∧ (a' : ℕ) < D.k m) := fun h => ha' (Fin.ext h.1.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · -- naturality
    show gV c m - (zop p n ^ (gapE D m m').toNat) (gV c m') ∈ Nsub D n c m'
    rw [toNat_gapE]
    refine mem_Nsub.2 ⟨(Vm c m').sub_mem (Vm_mono c hmm (hmem m)) (zop_pow_mem_Vm (hmem m') _),
      (piM_eq_zero_iff c m' _).2 fun b => ?_⟩
    have hke := k_le_add_eps (D := D) m m'
    rw [cf_sub, hz]
    by_cases hb : b < n + 1
    · rw [cf_of_lt c m' _ hb, piM_le hD c hmm (hmem m) ⟨b, hb⟩]
      dsimp only
      split_ifs with h1 h2 h2
      · rw [← cf_fin, cf_gV hD hinj hgen m]
        dsimp only
        split_ifs with h3 <;> first | rw [sub_self] | omega
      · rw [← cf_fin, cf_gV hD hinj hgen m]
        dsimp only
        split_ifs with h3 <;> first | rw [sub_self] | omega
      · omega
      · rw [sub_self]
    · have := hkn m'
      rw [cf_of_not_lt c m' _ hb, ite_eq_right (show ¬ (b = eps D m m' ∧ eps D m m' < D.k m') by omega),
        sub_self]

end FunctorB
end ISP
