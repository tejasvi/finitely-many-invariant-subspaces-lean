import ISP.SpecFunctorPres
import ISP.GapCore

/-!
# A presentation of the functor of a gap datum: coefficient maps

Let `(M; k, κ)` be a gap datum and `c : Fin p → M` generators. For `m ∈ M` the map `π_m : V → ℂ^{n+1}` sends `s` to the
coefficients of `π_m(s) ∈ ℂ[z]/(z^{k(m)})`, where `π_m(z^a X_i) = z^{a + e(c_i, m)}` for `c_i ≤ m` (`piM`): coefficient
`b < k(m)` is the sum of the `s_{i,a}` with `c_i ≤ m` and `a + e(c_i, m) = b`, and `e(a, b) = k(b) − k(a) + κ(a, b)`
(`eps`).
* `piM_zop`: `π_m(z s)` is `π_m(s)` shifted by one and cut off at `k(m)` (from `sum_mul_zop`).
* `piM_le`: for `s ∈ V_m` and `m ≤ m'`, `π_{m'}(s)` is `π_m(s)` shifted by `e(m, m')` and cut off at `k(m')`, the map
  `F(m → m')` (from `eps_trans`, the composition law of `e`).
* `piM_sect`: if `c` is injective and every `m` with `k(m) ≠ 0` is a generator, `π_m(sect m f)` is `f` cut off at
  `k(m)`, where `sect m f` puts `f` on the generator `m`.
* `Ui k i`: the coefficient vectors supported in `[k − i, k)`, of dimension `i` (`finrank_Ui`).
-/

open ISP.Functor ISP.Gap

namespace ISP
namespace FunctorGlue

variable {D : GapDatum} {p n : ℕ}

/-- `e(a, b) = k(b) − k(a) + κ(a, b)`, as a natural number. -/
def eps (D : GapDatum) (a b : D.M) : ℕ := D.k b + D.κ a b - D.k a

lemma eps_self (hD : IsGapDatum D) (a : D.M) : eps D a a = 0 := by
  unfold eps
  rw [kappa_self hD]
  omega

lemma k_le_add_eps (a b : D.M) : D.k b ≤ D.k a + eps D a b := by
  unfold eps
  omega

lemma eps_trans (hD : IsGapDatum D) {a b b' : D.M} (h1 : a ≤ b) (h2 : b ≤ b') :
    eps D a b' = min (D.k b') (eps D a b + eps D b b') := by
  have t := kappa_trans hD h1 h2
  have s1 := k_sub_le hD h1
  have s2 := k_sub_le hD h2
  have l1 := kappa_le hD h1
  have l2 := kappa_le hD h2
  unfold eps
  omega

/-- The row of coefficient `b` of `π_m`: `1` at `(i, a)` iff `c_i ≤ m`, `a + e(c_i, m) = b` and `b < k(m)`. -/
noncomputable def wrow (D : GapDatum) (c : Fin p → D.M) (m : D.M) (b : Fin (n + 1)) (ia : Fin p × Fin (n + 1)) :
    ℂ :=
  haveI := Classical.propDecidable (c ia.1 ≤ m)
  if c ia.1 ≤ m then (if ia.2.val + eps D (c ia.1) m = b.val ∧ b.val < D.k m then 1 else 0) else 0

/-- `π_m : V → ℂ^{n+1}`, the coefficients of `π_m(s) ∈ ℂ[z]/(z^{k(m)})`. -/
noncomputable def piM (D : GapDatum) (c : Fin p → D.M) (m : D.M) : Vsp p n →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun s b := ∑ ia, wrow D c m b ia * s ia
  map_add' s t := by
    ext b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a s := by
    ext b
    simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ia _ => ?_
    ring

lemma piM_apply (c : Fin p → D.M) (m : D.M) (s : Vsp p n) (b : Fin (n + 1)) :
    piM D c m s b = ∑ ia, wrow D c m b ia * s ia := rfl

lemma wrow_of_le {c : Fin p → D.M} {m : D.M} (b : Fin (n + 1)) (ia : Fin p × Fin (n + 1)) (hc : c ia.1 ≤ m)
    (h : ia.2.val + eps D (c ia.1) m = b.val ∧ b.val < D.k m) : wrow D c m b ia = 1 := by
  unfold wrow
  rw [ite_eq_left hc, ite_eq_left h]

lemma wrow_of_not {c : Fin p → D.M} {m : D.M} (b : Fin (n + 1)) (ia : Fin p × Fin (n + 1))
    (h : ¬ (c ia.1 ≤ m ∧ ia.2.val + eps D (c ia.1) m = b.val ∧ b.val < D.k m)) : wrow D c m b ia = 0 := by
  unfold wrow
  by_cases hc : c ia.1 ≤ m
  · rw [ite_eq_left hc, ite_eq_right (fun h' => h ⟨hc, h'⟩)]
  · rw [ite_eq_right hc]

lemma piM_ge (c : Fin p → D.M) (m : D.M) (s : Vsp p n) {b : Fin (n + 1)} (hb : D.k m ≤ b.val) :
    piM D c m s b = 0 := by
  rw [piM_apply]
  refine Finset.sum_eq_zero fun ia _ => ?_
  rw [wrow_of_not b ia (fun h => by omega), zero_mul]

/-- `lowerF w (i, a) = w (i, a + 1)` for `a < n`, and `0` for `a = n`. -/
def lowerF (w : Fin p × Fin (n + 1) → ℂ) (ia : Fin p × Fin (n + 1)) : ℂ :=
  if h : ia.2.val < n then w (ia.1, ⟨ia.2.val + 1, by omega⟩) else 0

lemma sum_mul_zop (w : Fin p × Fin (n + 1) → ℂ) (s : Vsp p n) :
    ∑ ia, w ia * zop p n s ia = ∑ ia, lowerF w ia * s ia := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have hlast : lowerF w (i, Fin.last n) = 0 := by simp [lowerF]
  rw [hlast, zero_mul, add_zero, zop_apply_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zop_apply_succ]
  congr 1
  unfold lowerF
  rw [dite_eq_left (by simp)]
  congr 1

/-- `π_m(z s)`: the coefficients of `π_m(s)` shifted by one, cut off at `k(m)`. -/
lemma piM_zop (hkn : ∀ m, D.k m ≤ n + 1) (c : Fin p → D.M) (m : D.M) (s : Vsp p n) (b : Fin (n + 1)) :
    piM D c m (zop p n s) b =
      if 1 ≤ b.val ∧ b.val < D.k m then piM D c m s ⟨b.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
      else 0 := by
  have hk := hkn m
  rw [piM_apply, sum_mul_zop]
  split_ifs with h
  · rw [piM_apply]
    refine Finset.sum_congr rfl fun ia _ => ?_
    congr 1
    have ha := ia.2.isLt
    unfold lowerF
    by_cases hn : ia.2.val < n
    · rw [dite_eq_left hn]
      by_cases h1 : c ia.1 ≤ m ∧ ia.2.val + eps D (c ia.1) m = b.val - 1 ∧ b.val - 1 < D.k m
      · rw [wrow_of_le b (ia.1, ⟨ia.2.val + 1, by omega⟩) h1.1
            (by show ia.2.val + 1 + eps D (c ia.1) m = b.val ∧ b.val < D.k m; omega),
          wrow_of_le _ ia h1.1 (by show ia.2.val + eps D (c ia.1) m = b.val - 1 ∧ b.val - 1 < D.k m; omega)]
      · rw [wrow_of_not b (ia.1, ⟨ia.2.val + 1, by omega⟩) (fun h' => h1 ⟨h'.1, by
            have h2 : ia.2.val + 1 + eps D (c ia.1) m = b.val ∧ b.val < D.k m := h'.2
            omega⟩), wrow_of_not _ ia h1]
    · rw [dite_eq_right hn, wrow_of_not _ ia (fun h' => by
        have h2 : ia.2.val + eps D (c ia.1) m = b.val - 1 ∧ b.val - 1 < D.k m := h'.2
        omega)]
  · refine Finset.sum_eq_zero fun ia _ => ?_
    unfold lowerF
    by_cases hn : ia.2.val < n
    · rw [dite_eq_left hn, wrow_of_not b (ia.1, ⟨ia.2.val + 1, by omega⟩) (fun h' => h (by
        have h2 : ia.2.val + 1 + eps D (c ia.1) m = b.val ∧ b.val < D.k m := h'.2
        omega)), zero_mul]
    · rw [dite_eq_right hn, zero_mul]

/-- `F(m → m')`: for `s ∈ V_m` and `m ≤ m'`, `π_{m'}(s)` is `π_m(s)` shifted by `e(m, m')`, cut off at `k(m')`. -/
lemma piM_le (hD : IsGapDatum D) (c : Fin p → D.M) {m m' : D.M} (hmm : m ≤ m') {s : Vsp p n} (hs : s ∈ Vm c m)
    (b : Fin (n + 1)) :
    piM D c m' s b =
      if eps D m m' ≤ b.val ∧ b.val < D.k m' then
        piM D c m s ⟨b.val - eps D m m', lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
      else 0 := by
  have hke := k_le_add_eps (D := D) m m'
  split_ifs with h
  · rw [piM_apply, piM_apply]
    refine Finset.sum_congr rfl fun ia _ => ?_
    by_cases hc : c ia.1 ≤ m
    · congr 1
      have hc' : c ia.1 ≤ m' := le_trans hc hmm
      have ht := eps_trans hD hc hmm
      by_cases h1 : ia.2.val + eps D (c ia.1) m' = b.val ∧ b.val < D.k m'
      · rw [wrow_of_le b ia hc' h1, wrow_of_le _ ia hc (by
          show ia.2.val + eps D (c ia.1) m = b.val - eps D m m' ∧ b.val - eps D m m' < D.k m
          omega)]
      · rw [wrow_of_not b ia (fun h' => h1 h'.2), wrow_of_not _ ia (fun h' => h1 (by
          have h2 : ia.2.val + eps D (c ia.1) m = b.val - eps D m m' ∧ b.val - eps D m m' < D.k m := h'.2
          omega))]
    · rw [(mem_Vm.mp hs) ia.1 ia.2 hc, mul_zero, mul_zero]
  · rw [piM_apply]
    refine Finset.sum_eq_zero fun ia _ => ?_
    by_cases hc : c ia.1 ≤ m
    · have ht := eps_trans hD hc hmm
      rw [wrow_of_not b ia (fun h' => h (by omega)), zero_mul]
    · rw [(mem_Vm.mp hs) ia.1 ia.2 hc, mul_zero]

/-- `f` placed on the generators equal to `m`. -/
noncomputable def sect (c : Fin p → D.M) (m : D.M) (f : Fin (n + 1) → ℂ) : Vsp p n := by
  classical exact WithLp.toLp 2 (fun ia : Fin p × Fin (n + 1) => if c ia.1 = m then f ia.2 else 0)

lemma sect_mem_Vm (c : Fin p → D.M) (m : D.M) (f : Fin (n + 1) → ℂ) :
    sect c m f ∈ (Vm c m : Submodule ℂ (Vsp p n)) := by
  intro i a hi
  unfold sect
  rw [PiLp.toLp_apply]
  split_ifs with h
  · exact absurd (h ▸ le_rfl) hi
  · rfl

lemma piM_sect (hD : IsGapDatum D) {c : Fin p → D.M} (hinj : Function.Injective c)
    (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) (m : D.M) (f : Fin (n + 1) → ℂ) (b : Fin (n + 1)) :
    piM D c m (sect c m f) b = if b.val < D.k m then f b else 0 := by
  classical
  split_ifs with hb
  · obtain ⟨i₀, hi₀⟩ := hgen m (by omega)
    rw [piM_apply]
    have hterm : ∀ ia : Fin p × Fin (n + 1),
        wrow D c m b ia * sect c m f ia = if ia = (i₀, b) then f b else 0 := by
      intro ia
      have hsect : sect c m f ia = if c ia.1 = m then f ia.2 else 0 := by
        unfold sect
        rw [PiLp.toLp_apply]
      rw [hsect]
      by_cases hc : c ia.1 = m
      · have h1 : ia.1 = i₀ := hinj (hc.trans hi₀.symm)
        have he : eps D (c ia.1) m = 0 := by rw [hc]; exact eps_self hD m
        rw [ite_eq_left hc]
        by_cases ha : ia.2 = b
        · have : ia = (i₀, b) := Prod.ext h1 ha
          rw [wrow_of_le b ia (le_of_eq hc) (by rw [he, ha]; exact ⟨rfl, hb⟩), ite_eq_left this, ha, one_mul]
        · have hne : ia ≠ (i₀, b) := fun h => ha (congrArg Prod.snd h)
          rw [wrow_of_not b ia (fun h' => ha (Fin.ext (by rw [he] at h'; omega))), ite_eq_right hne, zero_mul]
      · have hne : ia ≠ (i₀, b) := fun h => hc (by rw [h]; exact hi₀)
        rw [ite_eq_right hc, mul_zero, ite_eq_right hne]
    rw [Finset.sum_congr rfl fun ia _ => hterm ia, Finset.sum_ite_eq']
    simp
  · exact piM_ge c m _ (by omega)

/-- Coefficient vectors supported in `[k − i, k)`. -/
def Ui (n k i : ℕ) : Submodule ℂ (Fin (n + 1) → ℂ) where
  carrier := {f | ∀ b : Fin (n + 1), (b.val < k - i ∨ k ≤ b.val) → f b = 0}
  add_mem' := fun {f g} hf hg b hb => by simp [hf b hb, hg b hb]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a f hf b hb => by simp [hf b hb]

lemma mem_Ui {k i : ℕ} {f : Fin (n + 1) → ℂ} :
    f ∈ Ui n k i ↔ ∀ b : Fin (n + 1), (b.val < k - i ∨ k ≤ b.val) → f b = 0 := Iff.rfl

/-- `Ui n k i ≃ ℂ^i` for `i ≤ k ≤ n + 1`. -/
noncomputable def uiEquiv {k i : ℕ} (hik : i ≤ k) (hk : k ≤ n + 1) : Ui n k i ≃ₗ[ℂ] (Fin i → ℂ) where
  toFun f j := f.1 ⟨k - i + j.val, by omega⟩
  invFun g := ⟨fun b => if h : k - i ≤ b.val ∧ b.val < k then g ⟨b.val - (k - i), by omega⟩ else 0, by
    intro b hb
    exact dite_eq_right (by omega)⟩
  map_add' f g := by
    ext j
    rfl
  map_smul' a f := by
    ext j
    rfl
  left_inv f := by
    apply Subtype.ext
    funext b
    show (if h : k - i ≤ b.val ∧ b.val < k then f.1 ⟨k - i + (b.val - (k - i)), by omega⟩ else 0) = f.1 b
    split_ifs with h
    · have hb' : (⟨k - i + (b.val - (k - i)), by omega⟩ : Fin (n + 1)) = b := by
        apply Fin.ext
        show k - i + (b.val - (k - i)) = b.val
        omega
      rw [hb']
    · exact (f.2 b (by omega)).symm
  right_inv g := by
    funext j
    show (if h : k - i ≤ k - i + j.val ∧ k - i + j.val < k then g ⟨k - i + j.val - (k - i), by omega⟩ else 0) = g j
    rw [dite_eq_left (by omega)]
    have hj : (⟨k - i + j.val - (k - i), by omega⟩ : Fin i) = j := by
      apply Fin.ext
      show k - i + j.val - (k - i) = j.val
      omega
    rw [hj]

lemma finrank_Ui {k i : ℕ} (hik : i ≤ k) (hk : k ≤ n + 1) : Module.finrank ℂ (Ui n k i) = i := by
  rw [(uiEquiv hik hk).finrank_eq, Module.finrank_fin_fun]

end FunctorGlue
end ISP
