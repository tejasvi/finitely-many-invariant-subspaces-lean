import ISP.Spec5

/-!
# Rank-one perturbation of a diagonal operator: the secular function

Let `λ_k > 0` with `λ_{k+1} ≤ 4^{-(k+1)} λ_k`, let `t_k = hotelT k` (so `t_0 = 1`,
`t_k = 2^{k-1}`, and `t_k = ∑_{j<k} t_j` for `k ≥ 1`), and put `w_k = λ_k t_k`. The secular
function is `g(μ) = ∑_j w_j / (μ - λ_j)`.

On each interval `I_k = (λ_k, λ_{k-1})` (with `I_0 = (λ_0, ∞)`) the function `g` is strictly
decreasing; the equation `g(μ) = 1` has a root `μ_k ∈ I_k` (intermediate value theorem between
`a_k = λ_k + λ_k t_k / (1 + 2 t_k)`, where `g ≥ 1`, and `b_k = 2 λ_k` (`k ≥ 1`) resp.
`b_0 = λ_0 + ∑_j w_j`, where `g ≤ 1`), and this root is unique. In particular
`λ_k < μ_k ≤ c λ_k` with `c = max(2, (λ_0 + ∑_j w_j) / λ_0)`.
-/

namespace ISP.Secular

open Filter Topology Finset

/-- The hypotheses on the sequence `λ`: positivity and fast decay. -/
structure Hyp (lam : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < lam k
  dec : ∀ k, lam (k + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) * lam k

/-- The weights `w_k = λ_k t_k`. -/
noncomputable def w (lam : ℕ → ℝ) (k : ℕ) : ℝ := lam k * hotelT k

/-- The secular function `g(μ) = ∑_j w_j / (μ - λ_j)`. -/
noncomputable def g (lam : ℕ → ℝ) (μ : ℝ) : ℝ := ∑' j, w lam j / (μ - lam j)

/-- `μ` lies in the interval `I_k = (λ_k, λ_{k-1})` (with `I_0 = (λ_0, ∞)`). -/
def InI (lam : ℕ → ℝ) (k : ℕ) (μ : ℝ) : Prop := lam k < μ ∧ ∀ j < k, μ < lam j

/-- The total weight `∑_j w_j`. -/
noncomputable def S (lam : ℕ → ℝ) : ℝ := ∑' j, w lam j

/-- The distance `a_k - λ_k = λ_k t_k / (1 + 2 t_k)`. -/
noncomputable def dd (lam : ℕ → ℝ) (k : ℕ) : ℝ := lam k * hotelT k / (1 + 2 * hotelT k)

/-- The left end point `a_k = λ_k + λ_k t_k / (1 + 2 t_k)`. -/
noncomputable def aa (lam : ℕ → ℝ) (k : ℕ) : ℝ := lam k + dd lam k

/-- The right end point: `b_0 = λ_0 + ∑_j w_j` and `b_k = 2 λ_k` for `k ≥ 1`. -/
noncomputable def bb (lam : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then lam 0 + S lam else 2 * lam k

/-- A lower comparison sequence for the terms of `g(a_k)`. -/
noncomputable def lowSeq (k j : ℕ) : ℝ :=
  if j < k then -(2 * hotelT j) else if j = k then 1 + 2 * hotelT k else 0

/-- An upper comparison sequence for the terms of `g(2 λ_k)` (without the tail `2^{-j-1}`). -/
noncomputable def upSeq (k j : ℕ) : ℝ :=
  if j < k then -hotelT j else if j = k then hotelT k else 0

lemma hotelT_pos (k : ℕ) : 0 < hotelT k := by
  unfold hotelT
  split_ifs <;> positivity

lemma hotelT_succ (k : ℕ) : hotelT (k + 1) = 2 ^ k := by
  simp [hotelT]

lemma hotelT_le (k : ℕ) : hotelT k ≤ 2 ^ k := by
  rcases k with _ | k
  · simp [hotelT]
  · rw [hotelT_succ]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)

lemma sum_hotelT (k : ℕ) : ∑ j ∈ range (k + 1), hotelT j = hotelT (k + 1) := by
  induction k with
  | zero => simp [hotelT]
  | succ k ih =>
    rw [sum_range_succ, ih, hotelT_succ k, hotelT_succ (k + 1)]
    ring

lemma sum_hotelT_le (k : ℕ) : ∑ j ∈ range k, hotelT j ≤ hotelT k := by
  rcases k with _ | k
  · simp [hotelT]
  · exact (sum_hotelT k).le

lemma quarter_pow_mul (m : ℕ) : (1 / 4 : ℝ) ^ (m + 1) * 2 ^ m = (1 / 2) ^ (m + 2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc (1 / 4 : ℝ) ^ (m + 1 + 1) * 2 ^ (m + 1)
        = ((1 / 4 : ℝ) ^ (m + 1) * 2 ^ m) * (1 / 2) := by ring
      _ = (1 / 2) ^ (m + 1 + 2) := by rw [ih]; ring

lemma InI_lt {lam : ℕ → ℝ} {k l : ℕ} {μ μ' : ℝ} (h1 : InI lam k μ) (h2 : InI lam l μ')
    (hkl : k < l) : μ' < μ :=
  (h2.2 k hkl).trans h1.1

lemma bb_of_ne {lam : ℕ → ℝ} {k : ℕ} (hk : k ≠ 0) : bb lam k = 2 * lam k := by
  simp [bb, hk]

lemma bb_zero {lam : ℕ → ℝ} : bb lam 0 = lam 0 + S lam := by
  simp [bb]

namespace Hyp

variable {lam : ℕ → ℝ} (h : Hyp lam)
include h

lemma succ_lt (k : ℕ) : lam (k + 1) < lam k := by
  have h1 : (1 / 4 : ℝ) ^ (k + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  calc lam (k + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) * lam k := h.dec k
    _ < 1 * lam k := mul_lt_mul_of_pos_right h1 (h.pos k)
    _ = lam k := one_mul _

lemma strictAnti : StrictAnti lam := strictAnti_nat_of_succ_lt h.succ_lt

lemma anti : Antitone lam := h.strictAnti.antitone

lemma le_quarter (k : ℕ) : lam (k + 1) ≤ 1 / 4 * lam k := by
  have h1 : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := pow_one _
  calc lam (k + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) * lam k := h.dec k
    _ ≤ 1 / 4 * lam k := mul_le_mul_of_nonneg_right h1 (h.pos k).le

lemma le_geom (k : ℕ) : lam k ≤ lam 0 * (1 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc lam (k + 1) ≤ 1 / 4 * lam k := h.le_quarter k
      _ ≤ 1 / 4 * (lam 0 * (1 / 4 : ℝ) ^ k) := by gcongr
      _ = lam 0 * (1 / 4 : ℝ) ^ (k + 1) := by ring

/-- For `j < k`, `4 λ_k ≤ λ_j`. -/
lemma four_mul_le {j k : ℕ} (hjk : j < k) : 4 * lam k ≤ lam j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := h.le_quarter m
  have h2 : lam m ≤ lam j := h.anti (by omega)
  linarith

/-- For `k < j`, `λ_j ≤ 4^{-j} λ_k`. -/
lemma le_pow_mul {j k : ℕ} (hkj : k < j) : lam j ≤ (1 / 4 : ℝ) ^ j * lam k := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  calc lam (m + 1) ≤ (1 / 4 : ℝ) ^ (m + 1) * lam m := h.dec m
    _ ≤ (1 / 4 : ℝ) ^ (m + 1) * lam k :=
        mul_le_mul_of_nonneg_left (h.anti (by omega)) (by positivity)

lemma tendsto_zero : Tendsto lam atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => lam 0 * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (lam 0)
  exact squeeze_zero (fun k => (h.pos k).le) h.le_geom h1

lemma exists_lt {μ : ℝ} (hμ : 0 < μ) : ∃ k, lam k < μ :=
  (h.tendsto_zero.eventually (gt_mem_nhds hμ)).exists

lemma w_pos (k : ℕ) : 0 < w lam k := mul_pos (h.pos k) (hotelT_pos k)

lemma w_le (k : ℕ) : w lam k ≤ lam 0 * (1 / 2 : ℝ) ^ k := by
  have h0 : 0 ≤ lam 0 * (1 / 4 : ℝ) ^ k := (mul_pos (h.pos 0) (by positivity)).le
  calc w lam k = lam k * hotelT k := rfl
    _ ≤ (lam 0 * (1 / 4 : ℝ) ^ k) * 2 ^ k :=
        mul_le_mul (h.le_geom k) (hotelT_le k) (hotelT_pos k).le h0
    _ = lam 0 * (1 / 2 : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow]; norm_num

lemma summable_w : Summable (w lam) :=
  Summable.of_nonneg_of_le (fun k => (h.w_pos k).le) h.w_le
    (summable_geometric_two.mul_left (lam 0))

lemma summable_lam : Summable lam :=
  Summable.of_nonneg_of_le (fun k => (h.pos k).le) h.le_geom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (lam 0))

lemma summable_g {μ : ℝ} (hμ : 0 < μ) : Summable fun j => w lam j / (μ - lam j) := by
  have hev : ∀ᶠ j in atTop, lam j < μ / 2 :=
    h.tendsto_zero.eventually (gt_mem_nhds (by linarith))
  refine Summable.of_norm_bounded_eventually_nat (h.summable_w.mul_left (2 / μ)) ?_
  filter_upwards [hev] with j hj
  have hd : μ / 2 ≤ μ - lam j := by linarith
  have hd' : 0 < μ - lam j := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (h.w_pos j) hd')]
  calc w lam j / (μ - lam j) ≤ w lam j / (μ / 2) :=
        div_le_div_of_nonneg_left (h.w_pos j).le (by linarith) hd
    _ = 2 / μ * w lam j := by rw [div_div_eq_mul_div]; ring

lemma summable_g_sq {μ : ℝ} (hμ : 0 < μ) : Summable fun j => w lam j / (μ - lam j) ^ 2 := by
  have hev : ∀ᶠ j in atTop, lam j < μ / 2 :=
    h.tendsto_zero.eventually (gt_mem_nhds (by linarith))
  refine Summable.of_norm_bounded_eventually_nat (h.summable_w.mul_left (4 / μ ^ 2)) ?_
  filter_upwards [hev] with j hj
  have hd : μ / 2 ≤ μ - lam j := by linarith
  have hd2 : (μ / 2) ^ 2 ≤ (μ - lam j) ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h.w_pos j).le (sq_nonneg _))]
  calc w lam j / (μ - lam j) ^ 2 ≤ w lam j / (μ / 2) ^ 2 :=
        div_le_div_of_nonneg_left (h.w_pos j).le (by positivity) hd2
    _ = 4 / μ ^ 2 * w lam j := by rw [div_pow, div_div_eq_mul_div]; ring

lemma InI_pos {k : ℕ} {μ : ℝ} (hk : InI lam k μ) : 0 < μ := (h.pos k).trans hk.1

lemma InI_ne {k : ℕ} {μ : ℝ} (hk : InI lam k μ) (j : ℕ) : μ ≠ lam j := by
  rcases lt_or_ge j k with hjk | hjk
  · exact (hk.2 j hjk).ne
  · exact (lt_of_le_of_lt (h.anti hjk) hk.1).ne'

lemma InI_mul_pos {k : ℕ} {μ μ' : ℝ} (h1 : InI lam k μ) (h2 : InI lam k μ') (j : ℕ) :
    0 < (μ - lam j) * (μ' - lam j) := by
  rcases lt_or_ge j k with hjk | hjk
  · have a1 := h1.2 j hjk
    have a2 := h2.2 j hjk
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have a0 := h.anti hjk
    have a1 := h1.1
    have a2 := h2.1
    exact mul_pos (by linarith) (by linarith)

/-- `g` is strictly decreasing on each interval `I_k`. -/
lemma g_lt {k : ℕ} {μ μ' : ℝ} (h1 : InI lam k μ) (h2 : InI lam k μ') (hlt : μ < μ') :
    g lam μ' < g lam μ := by
  have key : ∀ j, w lam j / (μ' - lam j) < w lam j / (μ - lam j) := by
    intro j
    have hm := h.InI_mul_pos h1 h2 j
    have hne1 : μ - lam j ≠ 0 := fun h0 => by rw [h0, zero_mul] at hm; exact lt_irrefl _ hm
    have hne2 : μ' - lam j ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; exact lt_irrefl _ hm
    rw [← sub_pos, div_sub_div _ _ hne1 hne2]
    have e : w lam j * (μ' - lam j) - (μ - lam j) * w lam j = w lam j * (μ' - μ) := by ring
    rw [e]
    exact div_pos (mul_pos (h.w_pos j) (by linarith)) hm
  show ∑' j, w lam j / (μ' - lam j) < ∑' j, w lam j / (μ - lam j)
  exact Summable.tsum_lt_tsum (i := 0) (fun j => (key j).le) (key 0)
    (h.summable_g (h.InI_pos h2)) (h.summable_g (h.InI_pos h1))

/-- Uniqueness of the root of `g = 1` in each interval `I_k`. -/
lemma root_unique {k : ℕ} {μ μ' : ℝ} (h1 : InI lam k μ) (h2 : InI lam k μ')
    (hg1 : g lam μ = 1) (hg2 : g lam μ' = 1) : μ = μ' := by
  rcases lt_trichotomy μ μ' with hlt | heq | hgt
  · have := h.g_lt h1 h2 hlt
    linarith
  · exact heq
  · have := h.g_lt h2 h1 hgt
    linarith

/-- Every `μ > 0` different from all `λ_j` lies in one of the intervals `I_k`. -/
lemma exists_InI {μ : ℝ} (hμ : 0 < μ) (hne : ∀ j, μ ≠ lam j) : ∃ k, InI lam k μ := by
  classical
  have hex : ∃ k, lam k < μ := h.exists_lt hμ
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  have h1 : ¬ lam j < μ := Nat.find_min hex hj
  exact lt_of_le_of_ne (not_lt.1 h1) (hne j)

lemma S_pos : 0 < S lam :=
  h.summable_w.tsum_pos (fun j => (h.w_pos j).le) 0 (h.w_pos 0)

lemma lam0_le_S : lam 0 ≤ S lam := by
  have h0 : w lam 0 = lam 0 := by simp [w, hotelT]
  calc lam 0 = w lam 0 := h0.symm
    _ ≤ S lam := h.summable_w.le_tsum 0 (fun j _ => (h.w_pos j).le)

lemma dd_pos (k : ℕ) : 0 < dd lam k :=
  div_pos (mul_pos (h.pos k) (hotelT_pos k)) (by linarith [hotelT_pos k])

lemma dd_lt (k : ℕ) : dd lam k < lam k / 2 := by
  have hl := h.pos k
  have ht := hotelT_pos k
  unfold dd
  rw [div_lt_iff₀ (by linarith)]
  have e : lam k / 2 * (1 + 2 * hotelT k) = lam k * hotelT k + lam k / 2 := by ring
  rw [e]
  linarith

lemma aa_gt (k : ℕ) : lam k < aa lam k := by
  unfold aa
  linarith [h.dd_pos k]

lemma aa_lt_two (k : ℕ) : aa lam k < 2 * lam k := by
  unfold aa
  linarith [h.dd_lt k, h.pos k]

lemma aa_le_bb (k : ℕ) : aa lam k ≤ bb lam k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [bb_zero]
    have h1 := h.dd_lt 0
    have h2 := h.lam0_le_S
    have h3 := h.pos 0
    unfold aa
    linarith
  · rw [bb_of_ne (by omega)]
    exact (h.aa_lt_two k).le

/-- On `[a_k, b_k]` all the points `λ_j` are at distance at least `a_k - λ_k`. -/
lemma sep (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Icc (aa lam k) (bb lam k)) (j : ℕ) :
    dd lam k ≤ |μ - lam j| := by
  rcases lt_or_ge j k with hjk | hjk
  · have h4 := h.four_mul_le hjk
    have hdl := h.dd_lt k
    have hl := h.pos k
    have hμb := hμ.2
    rw [bb_of_ne (by omega)] at hμb
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · have h0 := h.anti hjk
    have hd := h.dd_pos k
    have hμa := hμ.1
    unfold aa at hμa
    rw [abs_of_pos (by linarith)]
    linarith

lemma continuousOn_g (k : ℕ) : ContinuousOn (g lam) (Set.Icc (aa lam k) (bb lam k)) := by
  have hd := h.dd_pos k
  show ContinuousOn (fun μ => ∑' j, w lam j / (μ - lam j)) _
  refine continuousOn_tsum (u := fun j => w lam j / dd lam k) (fun j => ?_)
    (h.summable_w.div_const _) (fun j μ hμ => ?_)
  · refine continuousOn_const.div₀ (continuousOn_id.sub continuousOn_const) (fun μ hμ => ?_)
    have := h.sep k hμ j
    intro h0
    rw [h0, abs_zero] at this
    linarith
  · show ‖w lam j / (μ - lam j)‖ ≤ w lam j / dd lam k
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (h.w_pos j)]
    exact div_le_div_of_nonneg_left (h.w_pos j).le hd (h.sep k hμ j)

lemma one_le_g_aa (k : ℕ) : 1 ≤ g lam (aa lam k) := by
  have hd := h.dd_pos k
  have hdl := h.dd_lt k
  have hlk := h.pos k
  have ha_pos : 0 < aa lam k := by unfold aa; linarith
  have hle : ∀ j, lowSeq k j ≤ w lam j / (aa lam k - lam j) := by
    intro j
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · have e1 : lowSeq k j = -(2 * hotelT j) := by simp [lowSeq, hjk]
      rw [e1]
      have h4 := h.four_mul_le hjk
      have hneg : aa lam k - lam j < 0 := by unfold aa; linarith
      rw [le_div_iff_of_neg hneg]
      have e : -(2 * hotelT j) * (aa lam k - lam j)
          = lam j * hotelT j + hotelT j * (lam j - 2 * aa lam k) := by ring
      rw [e]
      have h5 : 0 ≤ hotelT j * (lam j - 2 * aa lam k) :=
        mul_nonneg (hotelT_pos j).le (by unfold aa; linarith)
      show lam j * hotelT j ≤ _
      linarith
    · rw [hjk]
      have e1 : lowSeq k k = 1 + 2 * hotelT k := by simp [lowSeq]
      rw [e1]
      have e2 : aa lam k - lam k = dd lam k := by unfold aa; ring
      rw [e2]
      apply le_of_eq
      unfold dd w
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (mul_pos (h.pos k) (hotelT_pos k)).ne']
    · have e1 : lowSeq k j = 0 := by
        simp [lowSeq, show ¬ j < k by omega, show j ≠ k by omega]
      rw [e1]
      have h0 : lam j < lam k := h.strictAnti hjk
      exact div_nonneg (h.w_pos j).le (by unfold aa; linarith)
  have hsum : HasSum (lowSeq k) (∑ j ∈ range (k + 1), lowSeq k j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      simp only [mem_range, not_lt] at hj
      simp [lowSeq, show ¬ j < k by omega, show j ≠ k by omega])
  have hval : ∑ j ∈ range (k + 1), lowSeq k j
      = 1 + 2 * hotelT k - 2 * ∑ j ∈ range k, hotelT j := by
    rw [sum_range_succ, sum_congr rfl (fun j hj =>
      (by simp [lowSeq, mem_range.1 hj] : lowSeq k j = -(2 * hotelT j)))]
    have hkk : lowSeq k k = 1 + 2 * hotelT k := by simp [lowSeq]
    rw [hkk, sum_neg_distrib, ← mul_sum]
    ring
  have h3 := hasSum_le hle hsum (h.summable_g ha_pos).hasSum
  rw [hval] at h3
  have h5 := sum_hotelT_le k
  show 1 ≤ ∑' j, w lam j / (aa lam k - lam j)
  linarith

lemma g_bb_le (k : ℕ) : g lam (bb lam k) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [bb_zero]
    have hS := h.S_pos
    have hterm : ∀ j, w lam j / (lam 0 + S lam - lam j) ≤ w lam j / S lam := fun j =>
      div_le_div_of_nonneg_left (h.w_pos j).le hS (by linarith [h.anti (Nat.zero_le j)])
    have h1 := Summable.tsum_le_tsum hterm (h.summable_g (by linarith [h.pos 0]))
      (h.summable_w.div_const _)
    have e : (∑' j, w lam j) / S lam = 1 := div_self hS.ne'
    rw [tsum_div_const, e] at h1
    exact h1
  · have hk0 : k ≠ 0 := by omega
    rw [bb_of_ne hk0]
    have hlk := h.pos k
    have hle : ∀ j, w lam j / (2 * lam k - lam j) ≤ upSeq k j + (1 / 2 : ℝ) ^ (j + 1) := by
      intro j
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have e1 : upSeq k j = -hotelT j := by simp [upSeq, hjk]
        rw [e1]
        have h4 := h.four_mul_le hjk
        have hneg : 2 * lam k - lam j < 0 := by linarith
        have h6 : w lam j / (2 * lam k - lam j) ≤ -hotelT j := by
          rw [div_le_iff_of_neg hneg]
          have e : -hotelT j * (2 * lam k - lam j) = lam j * hotelT j - 2 * (lam k * hotelT j) := by
            ring
          rw [e]
          have h7 : 0 ≤ lam k * hotelT j := (mul_pos hlk (hotelT_pos j)).le
          show _ ≤ lam j * hotelT j
          linarith
        linarith
      · rw [hjk]
        have e1 : upSeq k k = hotelT k := by simp [upSeq]
        rw [e1]
        have e2 : w lam k / (2 * lam k - lam k) = hotelT k := by
          have e3 : 2 * lam k - lam k = lam k := by ring
          rw [e3]
          unfold w
          exact mul_div_cancel_left₀ _ hlk.ne'
        rw [e2]
        have hp' : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        linarith
      · have e1 : upSeq k j = 0 := by
          simp [upSeq, show ¬ j < k by omega, show j ≠ k by omega]
        rw [e1, zero_add]
        have h0 : lam j < lam k := h.strictAnti hjk
        have h1 : w lam j / (2 * lam k - lam j) ≤ w lam j / lam k :=
          div_le_div_of_nonneg_left (h.w_pos j).le hlk (by linarith)
        refine h1.trans ?_
        rw [div_le_iff₀ hlk]
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        have h2 := h.le_pow_mul hjk
        unfold w
        rw [hotelT_succ]
        calc lam (m + 1) * 2 ^ m ≤ ((1 / 4 : ℝ) ^ (m + 1) * lam k) * 2 ^ m :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ((1 / 4 : ℝ) ^ (m + 1) * 2 ^ m) * lam k := by ring
          _ = (1 / 2 : ℝ) ^ (m + 1 + 1) * lam k := by rw [quarter_pow_mul]
    have hA : HasSum (upSeq k) 0 := by
      have h1 : HasSum (upSeq k) (∑ j ∈ range (k + 1), upSeq k j) :=
        hasSum_sum_of_ne_finset_zero (fun j hj => by
          simp only [mem_range, not_lt] at hj
          simp [upSeq, show ¬ j < k by omega, show j ≠ k by omega])
      convert h1 using 1
      rw [sum_range_succ, sum_congr rfl (fun j hj =>
        (by simp [upSeq, mem_range.1 hj] : upSeq k j = -hotelT j))]
      have hkk : upSeq k k = hotelT k := by simp [upSeq]
      rw [hkk, sum_neg_distrib]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [sum_hotelT m]
      ring
    have hG : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) 1 := by
      have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_left (1 / 2)
      convert h1 using 1
      · funext j
        ring
      · norm_num
    have h3 := hasSum_le hle (h.summable_g (by linarith)).hasSum (hA.add hG)
    rw [zero_add] at h3
    exact h3

lemma exists_root (k : ℕ) : ∃ μ ∈ Set.Icc (aa lam k) (bb lam k), g lam μ = 1 :=
  intermediate_value_Icc' (h.aa_le_bb k) (h.continuousOn_g k) ⟨h.g_bb_le k, h.one_le_g_aa k⟩

/-- The roots `μ_k ∈ I_k` of `g = 1`, with `μ_k ≤ c λ_k`. -/
theorem roots : ∃ (mu : ℕ → ℝ) (C : ℝ), 0 < C ∧ (∀ k, InI lam k (mu k)) ∧
    (∀ k, g lam (mu k) = 1) ∧ (∀ k, mu k ≤ C * lam k) := by
  choose mu hmu hg using h.exists_root
  refine ⟨mu, max 2 ((lam 0 + S lam) / lam 0), lt_max_of_lt_left (by norm_num),
    fun k => ?_, hg, fun k => ?_⟩
  · have h1 := (hmu k).1
    have h2 := (hmu k).2
    refine ⟨lt_of_lt_of_le (h.aa_gt k) h1, fun j hj => ?_⟩
    rw [bb_of_ne (by omega)] at h2
    have h4 := h.four_mul_le hj
    have h5 := h.pos k
    linarith
  · have h2 := (hmu k).2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [bb_zero] at h2
      calc mu 0 ≤ lam 0 + S lam := h2
        _ = (lam 0 + S lam) / lam 0 * lam 0 := (div_mul_cancel₀ _ (h.pos 0).ne').symm
        _ ≤ max 2 ((lam 0 + S lam) / lam 0) * lam 0 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (h.pos 0).le
    · rw [bb_of_ne (by omega)] at h2
      calc mu k ≤ 2 * lam k := h2
        _ ≤ max 2 ((lam 0 + S lam) / lam 0) * lam k :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos k).le

end Hyp

end ISP.Secular
