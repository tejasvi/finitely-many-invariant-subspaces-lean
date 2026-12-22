import ISP.Spec16

/-!
# Choice of the data for Theorem 8.4 (`stmt_dist_data_exists`) and top-level assemblies

Given `stmt_tv_supply` (operators with the properties `TVBase` and prescribed decay of powers), on every finite poset
`P` whose prescribed one-dimensional blocks (`κ p = false`) form a chain, we construct `d : DistData P` with `d.κ = κ`
and `d.Good`:

* A linear extension `e : Fin N ≃ P` (`N = |P|`, `e i < e j → i < j`) is built by induction on `N`, peeling off a
  minimal element at each step; `rk p = (e.symm p).val`.
* Given `(B, u, m, ψ, β)` with `TVProps` and `0 < β ≤ 1`, `‖((β : ℂ) • B)^s‖ > 0` for all `s` (as `m n → ∞` and
  `‖B^{m n}‖ > 0`), and for each `s` the set `{n | m n ≤ s + 2}` is finite. Defining
  `ζ₀ s = min (‖A^s‖ / 2^s) (1 / (Cmax s * (1 + Mmax s) * 2^s))` and taking running minima `ζ 0 = ζ₀ 0`,
  `ζ (s + 1) = min (ζ s) (ζ₀ (s + 1))` gives a positive antitone sequence satisfying condition (3) of `DistData.Good`.
* Along `k = 0, …, N`, the blocks `e k` with `κ (e k) = true` are chosen sequentially by applying `stmt_tv_supply` to
  `ρ a = (1 + ∑_{i < k, κ (e i)} (ζ_i (N * a))⁻¹)⁻¹ > 0`, which bounds `‖A_k^a‖` by every earlier `ζ_i (N * a)`.
* Couplings `v p q` are chosen as `lp.single 2 0 1 ≠ 0` between infinite blocks, and outside `ran A_q^*` (which is not
  surjective since `B_q^*` is not surjective and `β_q > 0`) when `p` is one-dimensional and `q` is infinite.

We also record the top-level assemblies `tv_supply_of`, `thmDist_suff_of`, and `thmDist_of` connecting `Spec16`'s
interfaces to `stmt_thmDist` (Theorem D) using `stmt_thmD_nec` (`ISP/Spec7.lean`).
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace DistG8

/-! ### Linear extension of a finite poset -/

/-- Every finite poset admits an order-preserving bijection `Fin N ≃ P` (`e i < e j → i < j`). -/
theorem exists_linExt_aux : ∀ (n : ℕ) (P : Type) [PartialOrder P] [Fintype P],
    Fintype.card P = n → ∃ e : Fin n ≃ P, ∀ i j : Fin n, e i < e j → i < j
  | 0, P, _, _, hcard => by
      have : IsEmpty P := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨Equiv.equivOfIsEmpty (Fin 0) P, fun i => Fin.elim0 i⟩
  | n + 1, P, _, _, hcard => by
      classical
      have hne : (Finset.univ : Finset P).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ, hcard]; omega
      obtain ⟨p₀, -, hmin⟩ := Finset.univ.exists_minimal hne
      have hmin' : ∀ q : P, ¬ q < p₀ := fun q hq => not_le_of_gt hq (hmin (Finset.mem_univ q) hq.le)
      let Q := {q : P // q ≠ p₀}
      have hcardQ : Fintype.card Q = n := by
        have h1 : Fintype.card Q = Fintype.card P - Fintype.card {q : P // q = p₀} :=
          Fintype.card_subtype_compl (fun q : P => q = p₀)
        have h2 : Fintype.card {q : P // q = p₀} = 1 := Fintype.card_unique
        omega
      obtain ⟨e', he'⟩ := exists_linExt_aux n Q hcardQ
      let f : Fin (n + 1) → P := Fin.cases p₀ (fun i => (e' i).val)
      have hf_inj : Function.Injective f := by
        intro a b
        refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
        · rfl
        · exfalso; exact (e' j).property hab.symm
        · exfalso; exact (e' i).property hab
        · congr 1; exact e'.injective (Subtype.ext hab)
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
      refine ⟨Equiv.ofBijective f hf_bij, fun a b => ?_⟩
      change f a < f b → a < b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
      · exact absurd hab (lt_irrefl _)
      · exact Fin.succ_pos j
      · exfalso; exact hmin' (e' i).val hab
      · exact Fin.succ_lt_succ_iff.mpr (he' i j hab)

theorem exists_linExt (P : Type) [PartialOrder P] [Fintype P] :
    ∃ e : Fin (Fintype.card P) ≃ P, ∀ i j : Fin (Fintype.card P), e i < e j → i < j :=
  exists_linExt_aux (Fintype.card P) P rfl

/-! ### Running-minimum sequence `ζ` for condition (3) -/

/-- Running minimum of a sequence of reals. -/
def runMin (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | s + 1 => min (runMin f s) (f (s + 1))

theorem runMin_le (f : ℕ → ℝ) : ∀ s, runMin f s ≤ f s
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

theorem runMin_antitone (f : ℕ → ℝ) : Antitone (runMin f) :=
  antitone_nat_of_succ_le fun _ => min_le_left _ _

theorem runMin_pos {f : ℕ → ℝ} (hf : ∀ s, 0 < f s) : ∀ s, 0 < runMin f s
  | 0 => hf 0
  | s + 1 => lt_min (runMin_pos hf s) (hf (s + 1))

/-- Under `TVProps` and `0 < β`, every power `((β : ℂ) • B)^s` has positive norm. -/
theorem norm_smul_pow_pos {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2} {β : ℝ}
    (hTV : TVProps B u m ψ) (hβ : 0 < β) (s : ℕ) : 0 < ‖((β : ℂ) • B) ^ s‖ := by
  obtain ⟨hm, ⟨_, _, _, _, hpos⟩, -⟩ := hTV
  obtain ⟨n, hn⟩ := (hm.eventually (Filter.eventually_ge_atTop s)).exists
  have hBm : 0 < ‖B ^ m n‖ := (hpos n).1
  have hBs : 0 < ‖B ^ s‖ := by
    by_contra h
    have h0 : B ^ s = 0 := norm_le_zero_iff.mp (not_lt.mp h)
    have hpow : B ^ m n = B ^ s * B ^ (m n - s) := by rw [← pow_add, Nat.add_sub_of_le hn]
    rw [hpow, h0, zero_mul, norm_zero] at hBm
    exact lt_irrefl 0 hBm
  rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  exact mul_pos (pow_pos hβ s) hBs

/-- Existence of a sequence `ζ` satisfying condition (3) of `DistData.Good`. -/
theorem exists_zeta (N : ℕ) {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2} {β : ℝ}
    (hTV : TVProps B u m ψ) (hβ : 0 < β) :
    ∃ ζ : ℕ → ℝ, Antitone ζ ∧ (∀ s, 0 < ζ s) ∧
      ∀ s, ζ s * 2 ^ s ≤ ‖((β : ℂ) • B) ^ s‖ ∧
        ∀ r, r ≤ s + N → ∀ M : ℝ,
          (M = 0 ∨ ∃ n, 2 ≤ n ∧ m n ≤ s + 2 ∧ M = ‖ψ n 1‖) →
          ζ s * ratioConst ((β : ℂ) • B) m r * (1 + M) * 2 ^ s ≤ 1 := by
  have hm := hTV.1
  have hK : ∀ s, ∃ K : ℕ, ∀ n, K ≤ n → s + 2 < m n := fun s =>
    Filter.eventually_atTop.mp (hm.eventually (Filter.eventually_gt_atTop (s + 2)))
  choose K hK using hK
  let Mmax : ℕ → ℝ := fun s => ∑ n ∈ Finset.range (K s), ‖ψ n 1‖
  have hMmax_nonneg : ∀ s, 0 ≤ Mmax s := fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMmax_ge : ∀ s n, 2 ≤ n → m n ≤ s + 2 → ‖ψ n 1‖ ≤ Mmax s := by
    intro s n _ hmn
    have hnK : n < K s := by
      by_contra h
      exact absurd (hK s n (not_lt.mp h)) (not_lt.mpr hmn)
    exact Finset.single_le_sum (f := fun i => ‖ψ i 1‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr hnK)
  let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  let Cmax : ℕ → ℝ := fun s => 1 + ∑ r ∈ Finset.range (s + N + 1), max 0 (ratioConst A m r)
  have hCmax_pos : ∀ s, 0 < Cmax s := fun s =>
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hCmax_ge : ∀ s r, r ≤ s + N → ratioConst A m r ≤ Cmax s := by
    intro s r hr
    have h1 : max 0 (ratioConst A m r) ≤ ∑ i ∈ Finset.range (s + N + 1), max 0 (ratioConst A m i) :=
      Finset.single_le_sum (f := fun i => max 0 (ratioConst A m i)) (fun _ _ => le_max_left _ _)
        (Finset.mem_range.mpr (by omega))
    linarith [le_max_right (0 : ℝ) (ratioConst A m r)]
  let ζ₀ : ℕ → ℝ := fun s => min (‖A ^ s‖ / 2 ^ s) (1 / (Cmax s * (1 + Mmax s) * 2 ^ s))
  have hζ₀_pos : ∀ s, 0 < ζ₀ s := fun s =>
    lt_min (div_pos (norm_smul_pow_pos hTV hβ s) (by positivity))
      (div_pos zero_lt_one (mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax_nonneg s])) (by positivity)))
  refine ⟨runMin ζ₀, runMin_antitone ζ₀, runMin_pos hζ₀_pos, fun s => ?_⟩
  have hle : runMin ζ₀ s ≤ ζ₀ s := runMin_le ζ₀ s
  have h1 : runMin ζ₀ s ≤ ‖A ^ s‖ / 2 ^ s := hle.trans (min_le_left _ _)
  have h2 : runMin ζ₀ s ≤ 1 / (Cmax s * (1 + Mmax s) * 2 ^ s) := hle.trans (min_le_right _ _)
  refine ⟨(le_div_iff₀ (by positivity)).mp h1, fun r hr M hM => ?_⟩
  have hM0 : 0 ≤ M := by
    rcases hM with rfl | ⟨_, _, _, rfl⟩
    · exact le_rfl
    · exact norm_nonneg _
  have hMle : M ≤ Mmax s := by
    rcases hM with rfl | ⟨n, hn2, hmn, rfl⟩
    · exact hMmax_nonneg s
    · exact hMmax_ge s n hn2 hmn
  rcases le_or_gt (ratioConst A m r) 0 with hrc | hrc
  · have hnonpos : runMin ζ₀ s * ratioConst A m r * (1 + M) * 2 ^ s ≤ 0 := by
      have hpos1 : 0 ≤ runMin ζ₀ s := (runMin_pos hζ₀_pos s).le
      have hpos2 : 0 ≤ (1 + M) * 2 ^ s := by positivity
      have hnp : runMin ζ₀ s * ratioConst A m r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos1 hrc
      nlinarith
    linarith
  · have hden : 0 < Cmax s * (1 + Mmax s) * 2 ^ s :=
      mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax_nonneg s])) (by positivity)
    have hmul : runMin ζ₀ s * (Cmax s * (1 + Mmax s) * 2 ^ s) ≤ 1 := (le_div_iff₀ hden).mp h2
    have hstep : runMin ζ₀ s * ratioConst A m r * (1 + M) * 2 ^ s ≤
        runMin ζ₀ s * (Cmax s * (1 + Mmax s) * 2 ^ s) := by
      have hpos_z : 0 ≤ runMin ζ₀ s := (runMin_pos hζ₀_pos s).le
      have h1' : ratioConst A m r * (1 + M) ≤ Cmax s * (1 + Mmax s) :=
        mul_le_mul (hCmax_ge s r hr) (by linarith) (by linarith) (hCmax_pos s).le
      have h2' : ratioConst A m r * (1 + M) * 2 ^ s ≤ Cmax s * (1 + Mmax s) * 2 ^ s :=
        mul_le_mul_of_nonneg_right h1' (by positivity)
      have := mul_le_mul_of_nonneg_left h2' hpos_z
      linarith
    exact hstep.trans hmul

/-! ### Sequential choice of blocks along `Fin N` -/

/-- One block's chosen data `(B, u, m, ψ, β, ζ)`. -/
structure BlockChoice where
  B : ell2 →L[ℂ] ell2
  u : ell2
  m : ℕ → ℕ
  ψ : ℕ → ℕ → ell2
  β : ℝ
  ζ : ℕ → ℝ

/-- Default dummy block choice for one-dimensional positions. -/
noncomputable def dummyBlock : BlockChoice where
  B := 0
  u := 0
  m := fun _ => 0
  ψ := fun _ _ => 0
  β := 1
  ζ := fun _ => 1

/-- The validity predicate for an infinite block choice. -/
def BlockGood (N : ℕ) (b : BlockChoice) : Prop :=
  IsTransitive b.B ∧ ‖b.B‖ ≤ 1 ∧ spectralRadius ℂ b.B = 0 ∧
  ¬ Function.Surjective (ContinuousLinearMap.adjoint b.B) ∧
  TVProps b.B b.u b.m b.ψ ∧ 0 < b.β ∧ b.β ≤ 1 ∧
  Antitone b.ζ ∧ (∀ s, 0 < b.ζ s) ∧
  ∀ s, b.ζ s * 2 ^ s ≤ ‖((b.β : ℂ) • b.B) ^ s‖ ∧
    ∀ r, r ≤ s + N → ∀ M : ℝ,
      (M = 0 ∨ ∃ n, 2 ≤ n ∧ b.m n ≤ s + 2 ∧ M = ‖b.ψ n 1‖) →
      b.ζ s * ratioConst ((b.β : ℂ) • b.B) b.m r * (1 + M) * 2 ^ s ≤ 1

/-- Inductive choice of blocks for indices `< k` in `Fin N`. -/
theorem exists_blocks_prefix (hsup : stmt_tv_supply) (N : ℕ) (κ : Fin N → Bool) :
    ∀ k ≤ N, ∃ f : Fin N → BlockChoice,
      (∀ i : Fin N, i.val < k → κ i = true → BlockGood N (f i)) ∧
      (∀ i j : Fin N, i.val < k → j.val < k → κ i = true → κ j = true → i < j →
        ∀ a, 1 ≤ a → ‖(((f j).β : ℂ) • (f j).B) ^ a‖ ≤ (f i).ζ (N * a))
  | 0, _ => ⟨fun _ => dummyBlock, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      classical
      obtain ⟨f, hfG, hfD⟩ := exists_blocks_prefix hsup N κ k (by omega)
      let j₀ : Fin N := ⟨k, hk⟩
      by_cases hκ : κ j₀ = true
      · let prev : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.val < k ∧ κ i = true
        let ρ : ℕ → ℝ := fun a => (1 + ∑ i ∈ prev, ((f i).ζ (N * a))⁻¹)⁻¹
        have hρ_pos : ∀ a, 0 < ρ a := fun a => inv_pos.mpr <|
          add_pos_of_pos_of_nonneg zero_lt_one <| Finset.sum_nonneg fun i hi => by
            have hmem := (Finset.mem_filter.mp hi).2
            exact inv_nonneg.mpr ((hfG i hmem.1 hmem.2).2.2.2.2.2.2.2.2.1 (N * a)).le
        have hρ_le : ∀ i ∈ prev, ∀ a, ρ a ≤ (f i).ζ (N * a) := by
          intro i hi a
          have hmem := (Finset.mem_filter.mp hi).2
          have hpos : 0 < (f i).ζ (N * a) := (hfG i hmem.1 hmem.2).2.2.2.2.2.2.2.2.1 (N * a)
          have hsum : ((f i).ζ (N * a))⁻¹ ≤ ∑ l ∈ prev, ((f l).ζ (N * a))⁻¹ :=
            Finset.single_le_sum (f := fun l => ((f l).ζ (N * a))⁻¹)
              (fun l hl => inv_nonneg.mpr
                ((hfG l (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2).2.2.2.2.2.2.2.2.1 _).le) hi
          have hle : ((f i).ζ (N * a))⁻¹ ≤ 1 + ∑ l ∈ prev, ((f l).ζ (N * a))⁻¹ := by linarith
          calc ρ a = (1 + ∑ l ∈ prev, ((f l).ζ (N * a))⁻¹)⁻¹ := rfl
            _ ≤ (((f i).ζ (N * a))⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hpos) hle
            _ = (f i).ζ (N * a) := inv_inv _
        obtain ⟨B, u, β, ⟨htr, hB1, hqn, hns, m, ψ, hTV⟩, hβ0, hβ1, hdec⟩ := hsup ρ hρ_pos
        obtain ⟨ζ, hζa, hζp, hζ3⟩ := exists_zeta N hTV hβ0
        let bnew : BlockChoice := ⟨B, u, m, ψ, β, ζ⟩
        have hbG : BlockGood N bnew := ⟨htr, hB1, hqn, hns, hTV, hβ0, hβ1, hζa, hζp, hζ3⟩
        let f' : Fin N → BlockChoice := Function.update f j₀ bnew
        refine ⟨f', fun i hi hκi => ?_, fun i j hi hj hκi hκj hij a ha => ?_⟩
        · by_cases hEq : i = j₀
          · subst hEq; simp [f', hbG]
          · have hik : i.val < k := by
              have : i.val ≠ k := fun h => hEq (Fin.ext h)
              omega
            simpa [f', Function.update_of_ne hEq] using hfG i hik hκi
        · by_cases hjEq : j = j₀
          · subst hjEq
            have hik : i.val < k := hij
            have hiNe : i ≠ j₀ := ne_of_lt hij
            have hiMem : i ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik, hκi⟩
            simpa [f', Function.update_of_ne hiNe] using (hdec a ha).trans (hρ_le i hiMem a)
          · have hjk : j.val < k := by
              have : j.val ≠ k := fun h => hjEq (Fin.ext h)
              omega
            have hik : i.val < k := lt_trans hij hjk
            have hiNe : i ≠ j₀ := fun h => by
              have hval : i.val = k := congrArg Fin.val h
              omega
            simpa [f', Function.update_of_ne hiNe, Function.update_of_ne hjEq] using
              hfD i j hik hjk hκi hκj hij a ha
      · refine ⟨f, fun i hi hκi => ?_, fun i j hi hj hκi hκj hij a ha => ?_⟩
        · have hik : i.val < k := by
            have : i.val ≠ k := fun h => hκ (by convert hκi using 2; exact Fin.ext h.symm)
            omega
          exact hfG i hik hκi
        · have hjk : j.val < k := by
            have : j.val ≠ k := fun h => hκ (by convert hκj using 2; exact Fin.ext h.symm)
            omega
          exact hfD i j (lt_trans hij hjk) hjk hκi hκj hij a ha

/-- A fixed nonzero vector in `ℓ²`. -/
noncomputable def nonzeroEll2 : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)

theorem nonzeroEll2_ne_zero : nonzeroEll2 ≠ 0 := by
  intro h
  have h0 : nonzeroEll2 0 = (0 : ℂ) := by rw [h]; rfl
  simp [nonzeroEll2, lp.single_apply] at h0

/-- If `B^*` is not surjective and `β > 0`, then `((β : ℂ) • B)^*` is not surjective. -/
theorem exists_notMem_range_adjoint_smul {B : ell2 →L[ℂ] ell2} {β : ℝ}
    (hns : ¬ Function.Surjective (ContinuousLinearMap.adjoint B)) :
    ∃ v : ell2, v ∉ Set.range (ContinuousLinearMap.adjoint ((β : ℂ) • B)) := by
  by_contra h
  apply hns
  intro y
  have hy : y ∈ Set.range (ContinuousLinearMap.adjoint ((β : ℂ) • B)) := by
    by_contra hy; exact h ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hy
  refine ⟨(β : ℂ) • x, ?_⟩
  rw [map_smulₛₗ, Complex.conj_ofReal] at hx
  rw [map_smul]
  exact hx

end DistG8

open DistG8

/-- **Choice of the data** for Theorem 8.4 (`stmt_dist_data_exists`). -/
theorem dist_data_exists : stmt_dist_data_exists := by
  intro hsup P _ _ κ hchain
  classical
  obtain ⟨e, he⟩ := exists_linExt P
  let N := Fintype.card P
  obtain ⟨f, hfG, hfD⟩ := exists_blocks_prefix hsup N (fun i => κ (e i)) N le_rfl
  let vfun : P → P → ell2 := fun p q =>
    if h1 : κ p = true ∧ κ q = true then nonzeroEll2
    else if h2 : κ p = false ∧ κ q = true then
      Classical.choose (exists_notMem_range_adjoint_smul
        (β := (f (e.symm q)).β)
        (hfG (e.symm q) (e.symm q).isLt (by simpa using h2.2)).2.2.2.1)
    else 0
  let d : DistData P :=
    { κ := κ
      rk := fun p => (e.symm p).val
      B := fun p => (f (e.symm p)).B
      β := fun p => (f (e.symm p)).β
      u := fun p => (f (e.symm p)).u
      m := fun p => (f (e.symm p)).m
      ψ := fun p => (f (e.symm p)).ψ
      v := vfun
      ζ := fun p => (f (e.symm p)).ζ }
  refine ⟨d, rfl, ?_, ?_, hchain, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h
    exact e.symm.injective (Fin.ext h)
  · intro p q hpq
    have hlt : e (e.symm p) < e (e.symm q) := by simpa using hpq
    exact he (e.symm p) (e.symm q) hlt
  · intro p hp
    have hG := hfG (e.symm p) (e.symm p).isLt (by simpa using hp)
    exact ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1⟩
  · intro p q _ hp hq
    show vfun p q ≠ 0
    simp only [vfun]
    split_ifs with h1 h2
    · exact nonzeroEll2_ne_zero
    · exact absurd ⟨hp, hq⟩ h1
    · exact absurd ⟨hp, hq⟩ h1
  · intro p q _ hp hq
    show vfun p q ∉ Set.range (ContinuousLinearMap.adjoint ((d.β q : ℂ) • d.B q))
    simp only [vfun]
    split_ifs with h1 h2
    · exact absurd (hp.symm.trans h1.1) Bool.false_ne_true
    · exact Classical.choose_spec (exists_notMem_range_adjoint_smul
        (β := (f (e.symm q)).β)
        (hfG (e.symm q) (e.symm q).isLt (by simpa using h2.2)).2.2.2.1)
    · exact absurd ⟨hp, hq⟩ h2
  · intro i j hi hj hij a ha
    exact hfD (e.symm i) (e.symm j) (e.symm i).isLt (e.symm j).isLt (by simpa using hi)
      (by simpa using hj) hij a ha
  · intro i hi
    have hG := hfG (e.symm i) (e.symm i).isLt (by simpa using hi)
    exact ⟨hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2⟩

/-- `stmt_tv_supply` from `stmt_A5_exists`, `stmt_decay_construction` and `stmt_tvbase_construction`. -/
theorem tv_supply_of (hA5 : stmt_A5_exists) (hdec : stmt_decay_construction)
    (htvb : stmt_tvbase_construction) : stmt_tv_supply := by
  intro ρ hρ
  obtain ⟨c, u, β, hc, hQ, htr, hP7, hu, hSu, hβ0, hβ1, hdp⟩ := hA5 ρ hρ
  exact ⟨c.A, c.J 1 u, β, htvb c u hc hQ htr hP7 hu hSu, hβ0, hβ1,
    hdec c β ρ hc hβ0 hβ1 hdp⟩

/-- **Theorem 8.4** (Theorem D), sufficiency, from `stmt_tv_supply` and the G-track theorems. -/
theorem thmDist_suff_of (hsup : stmt_tv_supply) (hqn : stmt_dist_qn) (hreal : stmt_dist_realizes)
    (htr : stmt_dist_transport) : stmt_thmDist_suff := by
  intro P _ _ δ hδ hchain hinf
  classical
  let : Fintype P := Fintype.ofFinite P
  let κ : P → Bool := fun p => decide (δ p = ⊤)
  have hκ_eq : ∀ p, (if κ p then (⊤ : ℕ∞) else 1) = δ p := by
    intro p
    rcases hδ p with h | h <;> simp [κ, h]
  have hκ_chain : ∀ p q, κ p = false → κ q = false → p ≤ q ∨ q ≤ p := by
    intro p q hp hq
    have hp1 : δ p = 1 := by
      rcases hδ p with h | h
      · exact h
      · simp [κ, h] at hp
    have hq1 : δ q = 1 := by
      rcases hδ q with h | h
      · exact h
      · simp [κ, h] at hq
    exact hchain p q hp1 hq1
  have hκ_inf : ∃ p, κ p = true := by
    obtain ⟨p, hp⟩ := hinf
    exact ⟨p, by simp [κ, hp]⟩
  obtain ⟨d, hdκ, hdG⟩ := dist_data_exists hsup P κ hκ_chain
  have hd_inf : ∃ p, d.κ p = true := hdκ ▸ hκ_inf
  obtain ⟨T', K, hT'qn, hT'real, hT'dim⟩ := htr P d.κ d.op hd_inf (hqn P d hdG) (hreal P d hdG)
  refine ⟨T', K, hT'qn, hT'real, fun p => ?_⟩
  have hdim := hT'dim p
  rw [hdκ, hκ_eq p] at hdim
  exact hdim

/-- **Theorem D** (Theorem 8.4), full iff, from necessity (`stmt_thmD_nec`), sufficiency (`stmt_thmDist_suff`),
and `stmt_realizes_downsetIso`. -/
theorem thmDist_of (hnec : stmt_thmD_nec) (hsuff : stmt_thmDist_suff)
    (hiso : stmt_realizes_downsetIso) : stmt_thmDist := by
  intro P _ _ δ hδ
  constructor
  · rintro ⟨T, M, hqn, hM, hgap⟩
    exact hnec P δ hδ T M hqn hM hgap
  · rintro ⟨hchain, hinf⟩
    obtain ⟨T, K, hqn, hreal, hdim⟩ := hsuff P δ hδ hchain hinf
    obtain ⟨hiso', hgap'⟩ := hiso ell2 P T K hreal
    refine ⟨T, sumSub K, hqn, hiso', fun p S hS hpS hSp => ?_⟩
    rw [hgap' p S hS hpS hSp]
    exact hdim p

end ISP
