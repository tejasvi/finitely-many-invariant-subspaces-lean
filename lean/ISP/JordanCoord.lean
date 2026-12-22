import ISP.Spec2
import ISP.JordanAux

/-!
# The Jordan blocks `𝒥_n(B)` in coordinates

Coordinate computations for `𝒥_n(B) = B ⊗ I + I ⊗ J_n` on `H^n = PiLp 2 (Fin n → H)`, used in the
proof of Proposition 4.3.
* `pad z j`: the coordinates of `z ∈ H^n`, indexed by `ℕ` and extended by `0`;
  `(𝒥_n(B) z)_j = B z_j + z_{j+1}`.
* `H^{(k)} = jordanSub H n k` is closed and `𝒥_n(B)`-invariant.
* `single0`: `x ↦ (x, 0, …, 0)`; `cons0`: `w ↦ (0, w)`; `tailv`: `z ↦ (z_1, …, z_n)`, with
  `𝒥_{n+1}(B) (0, w) = (0, 𝒥_n(B) w) + (w_0, 0, …, 0)`.
* Binomial expansion: `(𝒥^m z)_j = ∑_s C(m, s) B^{m-s} z_{j+s}` (as `𝒥_n(0)` and `𝒥_n(B) - 𝒥_n(0)`
  commute).
* `x_sub_y_tendsto`: if `z` vanishes in the coordinates `> p`, then
  `𝒥^{m_k+p} z / (C(m_k+p, p) ‖B^{m_k}‖) - (B^{m_k} z_p / ‖B^{m_k}‖, 0, …, 0) → 0`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace JordanProof

/-! ### Coordinates on `H^n` -/

section Pad

variable {H : Type*} [NormedAddCommGroup H]

/-- The coordinates of `z ∈ H^n`, indexed by `ℕ` and extended by `0`. -/
def pad {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) : H :=
  if h : j < n then z ⟨j, h⟩ else 0

theorem pad_of_lt {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) {j : ℕ} (h : j < n) :
    pad z j = z ⟨j, h⟩ := by
  simp [pad, h]

theorem pad_of_le {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) {j : ℕ} (h : n ≤ j) :
    pad z j = 0 := by
  simp [pad, not_lt.mpr h]

theorem pad_fin {n : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) : pad z i = z i := by
  simp [pad]

theorem pad_ext {n : ℕ} {z w : PiLp 2 (fun _ : Fin n => H)} (h : ∀ j, pad z j = pad w j) :
    z = w := by
  ext i
  have hi := h i
  rwa [pad_fin, pad_fin] at hi

theorem pad_zero (n j : ℕ) : pad (0 : PiLp 2 (fun _ : Fin n => H)) j = 0 := by
  by_cases h : j < n <;> simp [pad, h]

theorem pad_add {n : ℕ} (z w : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad (z + w) j = pad z j + pad w j := by
  by_cases h : j < n <;> simp [pad, h]

theorem pad_sub {n : ℕ} (z w : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad (z - w) j = pad z j - pad w j := by
  by_cases h : j < n <;> simp [pad, h]

/-- Convergence in `H^n` from convergence of the coordinates. -/
theorem tendsto_zero_of_pad {n : ℕ} (f : ℕ → PiLp 2 (fun _ : Fin n => H))
    (h : ∀ j, Tendsto (fun k => pad (f k) j) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (f k).ofLp) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hi := h i
    simp only [pad_fin] at hi
    exact hi
  have h2 := ((PiLp.continuous_toLp 2 (fun _ : Fin n => H)).tendsto 0).comp h1
  simpa [Function.comp_def] using h2

/-- `z ↦ (z_1, …, z_n)`, from `H^{n+1}` to `H^n`. -/
def tailv {n : ℕ} (z : PiLp 2 (fun _ : Fin (n + 1) => H)) : PiLp 2 (fun _ : Fin n => H) :=
  WithLp.toLp 2 (fun i : Fin n => z i.succ)

theorem pad_tailv {n : ℕ} (z : PiLp 2 (fun _ : Fin (n + 1) => H)) (j : ℕ) :
    pad (tailv z) j = pad z (j + 1) := by
  by_cases hj : j < n
  · rw [pad_of_lt _ hj, pad_of_lt z (show j + 1 < n + 1 by omega)]
    rfl
  · rw [pad_of_le _ (not_lt.mp hj), pad_of_le z (show n + 1 ≤ j + 1 by omega)]

end Pad

section Coordinates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem pad_smul {n : ℕ} (c : ℂ) (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad (c • z) j = c • pad z j := by
  by_cases h : j < n <;> simp [pad, h]

/-- `z ↦ z_j` as a linear map. -/
def padL (n j : ℕ) : PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ] H where
  toFun z := pad z j
  map_add' z w := pad_add z w j
  map_smul' c z := by
    simp only [RingHom.id_apply]
    exact pad_smul c z j

theorem pad_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PiLp 2 (fun _ : Fin n => H))
    (j : ℕ) : pad (∑ i ∈ s, f i) j = ∑ i ∈ s, pad (f i) j :=
  map_sum (padL n j) f s

/-! ### The operator `𝒥_n(B)` in coordinates -/

theorem jordanOp_apply (B : H →L[ℂ] H) (n : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    jordanOp B n z i = B (z i) + (if h : i.val + 1 < n then z ⟨i.val + 1, h⟩ else 0) := by
  by_cases h : i.val + 1 < n
  · simp [jordanOp, jordanCLM, h]
  · simp [jordanOp, jordanCLM, h]

theorem pad_jordanOp (B : H →L[ℂ] H) (n : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad (jordanOp B n z) j = B (pad z j) + pad z (j + 1) := by
  by_cases hj : j < n
  · rw [pad_of_lt (jordanOp B n z) hj, pad_of_lt z hj, jordanOp_apply]
    by_cases hj1 : j + 1 < n
    · rw [pad_of_lt z hj1]
      simp [hj1]
    · rw [pad_of_le z (not_lt.mp hj1)]
      simp [hj1]
  · rw [pad_of_le (jordanOp B n z) (not_lt.mp hj), pad_of_le z (not_lt.mp hj),
      pad_of_le z (show n ≤ j + 1 by omega), map_zero, add_zero]

/-! ### The subspaces `H^{(k)}` -/

theorem mem_jordanSub {n k : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) :
    z ∈ jordanSub H n k ↔ ∀ i : Fin n, k ≤ i.val → z i = 0 := by
  simp [jordanSub, Submodule.mem_iInf]

theorem mem_jordanSub_pad {n k : ℕ} (z : PiLp 2 (fun _ : Fin n => H)) :
    z ∈ jordanSub H n k ↔ ∀ j, k ≤ j → pad z j = 0 := by
  rw [mem_jordanSub]
  constructor
  · intro h j hj
    by_cases hjn : j < n
    · rw [pad_of_lt z hjn]
      exact h ⟨j, hjn⟩ hj
    · exact pad_of_le z (not_lt.mp hjn)
  · intro h i hi
    rw [← pad_fin]
    exact h i hi

theorem isClosed_jordanSub (n k : ℕ) :
    IsClosed (jordanSub H n k : Set (PiLp 2 (fun _ : Fin n => H))) := by
  have h : (jordanSub H n k : Set (PiLp 2 (fun _ : Fin n => H))) =
      ⋂ (i : Fin n) (_ : k ≤ i.val), {z : PiLp 2 (fun _ : Fin n => H) | z i = 0} := by
    ext z
    simp only [SetLike.mem_coe, mem_jordanSub, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n => H) i) continuous_const

theorem jordanSub_mem_Lat (B : H →L[ℂ] H) (n k : ℕ) :
    jordanSub H n k ∈ Lat (jordanOp B n) := by
  refine ⟨isClosed_jordanSub n k, fun z hz => ?_⟩
  rw [mem_jordanSub_pad] at hz ⊢
  intro j hj
  rw [pad_jordanOp, hz j hj, hz (j + 1) (by omega), map_zero, add_zero]

/-! ### The embedding `x ↦ (x, 0, …, 0)` -/

/-- The embedding `x ↦ (x, 0, …, 0)` of `H` onto `H^{(1)} ⊆ H^{n+1}`. -/
noncomputable def single0 (n : ℕ) : H →L[ℂ] PiLp 2 (fun _ : Fin (n + 1) => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) => H) 0

theorem single0_apply (n : ℕ) (x : H) (i : Fin (n + 1)) :
    single0 n x i = if i = 0 then x else 0 := by
  have h : single0 n x i = (Pi.single (0 : Fin (n + 1)) x : Fin (n + 1) → H) i := rfl
  rw [h, Pi.single_apply]

theorem pad_single0 (n : ℕ) (x : H) (j : ℕ) :
    pad (single0 n x) j = if j = 0 then x else 0 := by
  by_cases hj : j < n + 1
  · rw [pad_of_lt _ hj, single0_apply]
    simp [Fin.ext_iff]
  · rw [pad_of_le _ (not_lt.mp hj), ite_eq_right (show j ≠ 0 by omega)]

theorem jordanOp_single0 (B : H →L[ℂ] H) (n : ℕ) (x : H) :
    jordanOp B (n + 1) (single0 n x) = single0 n (B x) := by
  apply pad_ext
  intro j
  simp only [pad_jordanOp, pad_single0]
  by_cases hj : j = 0 <;> simp [hj]

theorem single0_mem (n : ℕ) (x : H) : single0 n x ∈ jordanSub H (n + 1) 1 := by
  rw [mem_jordanSub_pad]
  intro j hj
  rw [pad_single0, ite_eq_right (show j ≠ 0 by omega)]

theorem eq_single0_of_mem {n : ℕ} {w : PiLp 2 (fun _ : Fin (n + 1) => H)}
    (hw : w ∈ jordanSub H (n + 1) 1) : w = single0 n (pad w 0) := by
  rw [mem_jordanSub_pad] at hw
  apply pad_ext
  intro j
  rw [pad_single0]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, hj]
  · rw [ite_eq_right hj]
    exact hw j (by omega)

theorem inner_single0 (n : ℕ) (a b : H) : ⟪single0 n a, single0 n b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [single0_apply, Fin.succ_ne_zero]

/-! ### The shift `w ↦ (0, w)` and the tail `z ↦ (z_1, …, z_n)` -/

/-- `w ↦ (0, w_0, …, w_{n-1})`, from `H^n` to `H^{n+1}`. -/
noncomputable def cons0 (n : ℕ) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin (n + 1) => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i : Fin (n + 1) =>
      if h : i.val = 0 then (0 : (Fin n → H) →L[ℂ] H)
      else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H)
        ⟨i.val - 1, by have := i.isLt; omega⟩) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).toContinuousLinearMap

theorem cons0_apply (n : ℕ) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin (n + 1)) :
    cons0 n w i = if i.val = 0 then 0 else pad w (i.val - 1) := by
  by_cases h : i.val = 0
  · have h' : i = 0 := Fin.val_eq_zero_iff.mp h
    rw [ite_eq_left h]
    simp [cons0, h', PiLp.coe_continuousLinearEquiv]
  · have h' : i ≠ 0 := fun hi => h (Fin.val_eq_zero_iff.mpr hi)
    rw [ite_eq_right h, pad_of_lt w (show i.val - 1 < n by have := i.isLt; omega)]
    simp [cons0, h', PiLp.coe_continuousLinearEquiv]

theorem pad_cons0 (n : ℕ) (w : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad (cons0 n w) j = if j = 0 then 0 else pad w (j - 1) := by
  by_cases hj : j < n + 1
  · rw [pad_of_lt _ hj]
    exact cons0_apply n w ⟨j, hj⟩
  · rw [pad_of_le _ (not_lt.mp hj), ite_eq_right (show j ≠ 0 by omega),
      pad_of_le w (show n ≤ j - 1 by omega)]

theorem decomp {n : ℕ} (z : PiLp 2 (fun _ : Fin (n + 1) => H)) :
    z = single0 n (pad z 0) + cons0 n (tailv z) := by
  apply pad_ext
  intro j
  rw [pad_add, pad_single0, pad_cons0]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp
  · rw [ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 0 by omega), zero_add,
      pad_tailv]
    congr 1
    omega

theorem jordanOp_cons0 (B : H →L[ℂ] H) (n : ℕ) (w : PiLp 2 (fun _ : Fin n => H)) :
    jordanOp B (n + 1) (cons0 n w) = cons0 n (jordanOp B n w) + single0 n (pad w 0) := by
  apply pad_ext
  intro j
  simp only [pad_add, pad_jordanOp, pad_cons0, pad_single0]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp
  · have h1 : j ≠ 0 := by omega
    have h2 : j - 1 + 1 = j := by omega
    simp [h1, h2]

/-! ### Binomial expansion of `𝒥_n(B)^m` -/

theorem pad_shift (n : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad (jordanOp (0 : H →L[ℂ] H) n z) j = pad z (j + 1) := by
  rw [pad_jordanOp, zero_apply, zero_add]

theorem pad_diag (B : H →L[ℂ] H) (n : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad ((jordanOp B n - jordanOp (0 : H →L[ℂ] H) n) z) j = B (pad z j) := by
  rw [sub_apply, pad_sub, pad_jordanOp B n z j, pad_shift, add_sub_cancel_right]

theorem pad_shift_pow (n : ℕ) :
    ∀ (s : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ),
      pad ((jordanOp (0 : H →L[ℂ] H) n ^ s) z) j = pad z (j + s)
  | 0, z, j => by simp only [pow_zero, one_apply_eq_self, add_zero]
  | s + 1, z, j => by
      rw [pow_succ, mul_apply_eq_comp, pad_shift_pow n s (jordanOp (0 : H →L[ℂ] H) n z) j,
        pad_shift, add_assoc]

theorem pad_diag_pow (B : H →L[ℂ] H) (n : ℕ) :
    ∀ (r : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ),
      pad (((jordanOp B n - jordanOp (0 : H →L[ℂ] H) n) ^ r) z) j = (B ^ r) (pad z j)
  | 0, z, j => by simp only [pow_zero, one_apply_eq_self]
  | r + 1, z, j => by
      rw [pow_succ (jordanOp B n - jordanOp (0 : H →L[ℂ] H) n) r, mul_apply_eq_comp,
        pad_diag_pow B n r ((jordanOp B n - jordanOp (0 : H →L[ℂ] H) n) z) j, pad_diag,
        pow_succ B r, mul_apply_eq_comp]

theorem commute_shift (B : H →L[ℂ] H) (n : ℕ) :
    Commute (jordanOp (0 : H →L[ℂ] H) n) (jordanOp B n) := by
  show jordanOp (0 : H →L[ℂ] H) n * jordanOp B n = jordanOp B n * jordanOp 0 n
  refine ContinuousLinearMap.ext fun z => ?_
  apply pad_ext
  intro j
  simp only [mul_apply_eq_comp, pad_jordanOp, zero_apply, zero_add]

/-- `(𝒥^m z)_j = ∑_s C(m, s) B^{m-s} z_{j+s}`. -/
theorem pad_jordanOp_pow (B : H →L[ℂ] H) (n m : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (j : ℕ) :
    pad ((jordanOp B n ^ m) z) j =
      ∑ s ∈ Finset.range (m + 1), ((m.choose s : ℕ) : ℂ) • (B ^ (m - s)) (pad z (j + s)) := by
  have hc : Commute (jordanOp (0 : H →L[ℂ] H) n) (jordanOp B n - jordanOp 0 n) :=
    (commute_shift B n).sub_right (Commute.refl _)
  have hJ : jordanOp B n = jordanOp (0 : H →L[ℂ] H) n + (jordanOp B n - jordanOp 0 n) := by
    abel
  rw [hJ, hc.add_pow, sum_apply, pad_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.natCast_apply,
    ← Nat.cast_smul_eq_nsmul ℂ, pad_shift_pow, pad_diag_pow, pad_smul, map_smul]

/-- If `z` vanishes in the coordinates `> p`, then `(𝒥^{mk+p} z)_j` is a sum over `s < p` plus the
leading term `C(mk+p, p) B^{mk} z_{j+p}`. -/
theorem pad_pow_split (B : H →L[ℂ] H) (n : ℕ) (z : PiLp 2 (fun _ : Fin n => H)) (p mk j : ℕ)
    (hz : ∀ j', p < j' → pad z j' = 0) :
    pad ((jordanOp B n ^ (mk + p)) z) j =
      ∑ s ∈ Finset.range p, (((mk + p).choose s : ℕ) : ℂ) • (B ^ (mk + p - s)) (pad z (j + s)) +
        (((mk + p).choose p : ℕ) : ℂ) • (B ^ mk) (pad z (j + p)) := by
  rw [pad_jordanOp_pow]
  have hsub : Finset.range (p + 1) ⊆ Finset.range (mk + p + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hzero : ∀ s ∈ Finset.range (mk + p + 1), s ∉ Finset.range (p + 1) →
      (((mk + p).choose s : ℕ) : ℂ) • (B ^ (mk + p - s)) (pad z (j + s)) = 0 := by
    intro s _ hs'
    rw [Finset.mem_range, not_lt] at hs'
    rw [hz (j + s) (by omega), map_zero, smul_zero]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_range_succ, Nat.add_sub_cancel]

/-! ### The normalized iterates are asymptotic to a vector of `H^{(1)}` -/

/-- The vectors `𝒥^{m_k+p} z / (C(m_k+p, p) ‖B^{m_k}‖)` are asymptotic to
`(B^{m_k} z_p / ‖B^{m_k}‖, 0, …, 0)` when `z` vanishes in the coordinates `> p`. -/
theorem x_sub_y_tendsto (B : H →L[ℂ] H) (n : ℕ) (z : PiLp 2 (fun _ : Fin (n + 1) => H)) (p : ℕ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hpos : ∀ k, 0 < ‖B ^ m k‖)
    (hz : ∀ j, p < j → pad z j = 0) :
    Tendsto (fun k => single0 n ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p)) -
      (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (jordanOp B (n + 1) ^ (m k + p)) z)
      atTop (𝓝 0) := by
  apply tendsto_zero_of_pad
  intro j
  have hform : ∀ k, pad (single0 n ((((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p)) -
      (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
        (jordanOp B (n + 1) ^ (m k + p)) z) j =
      -∑ s ∈ Finset.range p, (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
        ((((m k + p).choose s : ℕ) : ℂ) • (B ^ (m k + p - s)) (pad z (j + s))) := by
    intro k
    have hcp : ((m k + p).choose p : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hreal : (((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ * ((m k + p).choose p : ℝ) =
        (‖B ^ m k‖)⁻¹ := by
      rw [mul_inv, mul_comm _ (‖B ^ m k‖)⁻¹, mul_assoc, inv_mul_cancel₀ hcp, mul_one]
    have hscal : (((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) =
        (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) *
          (((m k + p).choose p : ℕ) : ℂ) := by
      rw [← hreal, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hlead : (if j = 0 then (((‖B ^ m k‖)⁻¹ : ℝ) : ℂ) • (B ^ m k) (pad z p) else 0) =
        (((((m k + p).choose p : ℝ) * ‖B ^ m k‖)⁻¹ : ℝ) : ℂ) •
          ((((m k + p).choose p : ℕ) : ℂ) • (B ^ m k) (pad z (j + p))) := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [ite_eq_left rfl, zero_add, smul_smul, ← hscal]
      · rw [ite_eq_right (show j ≠ 0 by omega), hz (j + p) (by omega), map_zero, smul_zero,
          smul_zero]
    rw [pad_sub, pad_single0, pad_smul, pad_pow_split B (n + 1) z p (m k) j hz, smul_add, hlead,
      Finset.smul_sum]
    abel
  refine Tendsto.congr (fun k => (hform k).symm) ?_
  have h := (tendsto_finsetSum (Finset.range p) (fun s hs =>
    term_tendsto B m hm hpos (Finset.mem_range.mp hs) (pad z (j + s)))).neg
  rw [Finset.sum_const_zero, neg_zero] at h
  exact h

end Coordinates

end JordanProof

end ISP
