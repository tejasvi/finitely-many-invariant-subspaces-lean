import ISP.Spec18

/-!
# Order duality and maximal chain helpers for admissible assignments

Shared helpers for maximal chains in finite posets and order duality of admissibility,
translation classes, and semimodularity.
-/

namespace ISP

namespace DoubThm

/-! ### Finite poset intervals and maximal chains -/

/-- Number of elements in the closed interval `[a, b]` of a finite poset. -/
noncomputable def intervalCard {L : Type*} [PartialOrder L] [Fintype L] (a b : L) : ℕ := by
  classical exact (Finset.univ.filter (fun x : L => a ≤ x ∧ x ≤ b)).card

lemma intervalCard_lt_left {L : Type*} [PartialOrder L] [Fintype L] {a m b : L}
    (ham : a < m) (hmb : m ≤ b) : intervalCard m b < intervalCard a b := by
  classical
  unfold intervalCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · simp [le_trans ham.le hmb]
    · simp [not_le_of_gt ham]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨le_trans ham.le hx.1, hx.2⟩

lemma intervalCard_lt_right {L : Type*} [PartialOrder L] [Fintype L] {a c b : L}
    (hac : a ≤ c) (hcb : c < b) : intervalCard a c < intervalCard a b := by
  classical
  unfold intervalCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, ?_, ?_⟩
    · simp [le_trans hac hcb.le]
    · simp [not_le_of_gt hcb]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, le_trans hx.2 hcb.le⟩

/-- In a finite poset, if `a < b` then there is an element `m` covering `a` with `m ≤ b`. -/
lemma exists_covBy_le {L : Type*} [PartialOrder L] [Fintype L] {a b : L} (hab : a < b) :
    ∃ m : L, a ⋖ m ∧ m ≤ b := by
  suffices h : ∀ k : ℕ, ∀ x y : L, intervalCard x y = k → x < y → ∃ m : L, x ⋖ m ∧ m ≤ y from
    h (intervalCard a b) a b rfl hab
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y hk hxy
    by_cases hmid : ∃ c : L, x < c ∧ c < y
    · rcases hmid with ⟨c, hxc, hcy⟩
      have hlt : intervalCard x c < k := hk ▸ intervalCard_lt_right hxc.le hcy
      obtain ⟨m, hxm, hmc⟩ := ih (intervalCard x c) hlt x c rfl hxc
      exact ⟨m, hxm, le_trans hmc hcy.le⟩
    · refine ⟨y, ⟨hxy, fun c hxc hcy => hmid ⟨c, hxc, hcy⟩⟩, le_rfl⟩

/-- Prepending `a` to a chain `c`. -/
def chainCons {L : Type*} (a : L) (c : ℕ → L) : ℕ → L
  | 0 => a
  | i + 1 => c i

lemma isMaxChain_cons {L : Type*} [PartialOrder L] {a m b : L} {n : ℕ} {c : ℕ → L}
    (ham : a ⋖ m) (hc : IsMaxChain m b n c) :
    IsMaxChain a b (n + 1) (chainCons a c) := by
  refine ⟨rfl, hc.2.1, fun i hi => ?_⟩
  cases i with
  | zero =>
    change a ⋖ c 0
    rwa [hc.1]
  | succ k =>
    exact hc.2.2 k (Nat.lt_of_succ_lt_succ hi)

/-- Tail of a maximal chain after removing the first step. -/
lemma isMaxChain_tail {L : Type*} [PartialOrder L] {a b : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a b (n + 1) c) :
    IsMaxChain (c 1) b n (fun i => c (i + 1)) :=
  ⟨rfl, hc.2.1, fun i hi => hc.2.2 (i + 1) (Nat.succ_lt_succ hi)⟩

/-- Every interval `[a, b]` (`a ≤ b`) in a finite poset has a maximal chain. -/
lemma exists_maxChain {L : Type*} [PartialOrder L] [Fintype L] {a b : L} (hab : a ≤ b) :
    ∃ n c, IsMaxChain a b n c := by
  suffices h : ∀ k : ℕ, ∀ x y : L, intervalCard x y = k → x ≤ y → ∃ n c, IsMaxChain x y n c from
    h (intervalCard a b) a b rfl hab
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y hk hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact ⟨0, fun _ => x, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · obtain ⟨m, hxm, hmy⟩ := exists_covBy_le hlt
      have hcard : intervalCard m y < k := hk ▸ intervalCard_lt_left hxm.lt hmy
      obtain ⟨n, c, hc⟩ := ih (intervalCard m y) hcard m y rfl hmy
      exact ⟨n + 1, chainCons x c, isMaxChain_cons hxm hc⟩

/-- Elements of a maximal chain are monotone in the index on `[0, n]`. -/
lemma isMaxChain_mono {L : Type*} [PartialOrder L] {a b : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a b n c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : c i ≤ c j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      exact le_trans (ih hik (Nat.le_of_succ_le hj)) (hc.2.2 k (Nat.lt_of_succ_le hj)).le

/-- Elements of a maximal chain are strictly increasing on `[0, n]`. -/
lemma isMaxChain_strictMono {L : Type*} [PartialOrder L] {a b : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a b n c) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : c i < c j :=
  lt_of_lt_of_le (hc.2.2 i (lt_of_lt_of_le hij hj)).lt
    (isMaxChain_mono hc (Nat.succ_le_of_lt hij) hj)

/-- A maximal chain of `[a, a]` has length `0`. -/
lemma isMaxChain_length_zero_of_eq {L : Type*} [PartialOrder L] {a : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a a n c) : n = 0 := by
  by_contra hn
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hlt : c 0 < c n := isMaxChain_strictMono hc hpos le_rfl
  rw [hc.1, hc.2.1] at hlt
  exact lt_irrefl a hlt

/-- Concatenation of two chains `c₁` (length `n₁`) and `c₂` (length `n₂`). -/
def chainConcat {L : Type*} (n₁ : ℕ) (c₁ c₂ : ℕ → L) : ℕ → L :=
  fun i => if i ≤ n₁ then c₁ i else c₂ (i - n₁)

lemma isMaxChain_concat {L : Type*} [PartialOrder L] {a b d : L} {n₁ n₂ : ℕ} {c₁ c₂ : ℕ → L}
    (h₁ : IsMaxChain a b n₁ c₁) (h₂ : IsMaxChain b d n₂ c₂) :
    IsMaxChain a d (n₁ + n₂) (chainConcat n₁ c₁ c₂) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [chainConcat, h₁.1]
  · unfold chainConcat
    by_cases hn₂ : n₂ = 0
    · subst hn₂
      simp [h₁.2.1, h₂.1.symm.trans h₂.2.1]
    · have hnot : ¬ n₁ + n₂ ≤ n₁ := by omega
      simp [hnot, h₂.2.1]
  · intro i hi
    unfold chainConcat
    by_cases h1 : i < n₁
    · have h1' : i ≤ n₁ := le_of_lt h1
      have h2' : i + 1 ≤ n₁ := h1
      simp only [h1', h2', ↓reduceIte]
      exact h₁.2.2 i h1
    · by_cases h2 : i = n₁
      · subst h2
        have hnot : ¬ i + 1 ≤ i := by omega
        simp only [le_rfl, ↓reduceIte, hnot, Nat.add_sub_cancel_left]
        rw [h₁.2.1, ← h₂.1]
        exact h₂.2.2 0 (by omega)
      · have hn1 : ¬ i ≤ n₁ := by omega
        have hn2 : ¬ i + 1 ≤ n₁ := by omega
        simp only [hn1, hn2, ↓reduceIte]
        have hsub : i + 1 - n₁ = (i - n₁) + 1 := by omega
        rw [hsub]
        exact h₂.2.2 (i - n₁) (by omega)

/-- `SameClass` preserves being a `1`-cover. -/
lemma SameClass.isOneCov_iff {L : Type*} [Lattice L] {δ : L → L → Bool} {e f : L × L}
    (h : SameClass L δ e f) : IsOneCov δ e.1 e.2 ↔ IsOneCov δ f.1 f.2 := by
  induction h with
  | rel _ _ hrel => exact ⟨fun _ => hrel.2.1, fun _ => hrel.1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Order duality for admissibility, translation classes, and semimodularity -/

/-- Dual cover assignment on `Lᵒᵈ`. -/
def dualAssign {L : Type*} (δ : L → L → Bool) (a b : Lᵒᵈ) : Bool :=
  δ (OrderDual.ofDual b) (OrderDual.ofDual a)

lemma covBy_dual_iff {L : Type*} [PartialOrder L] {a b : Lᵒᵈ} :
    a ⋖ b ↔ OrderDual.ofDual b ⋖ OrderDual.ofDual a := by
  constructor
  · intro h
    refine ⟨OrderDual.ofDual_lt_ofDual.mpr h.lt, fun c hbc hca => ?_⟩
    exact h.2 (OrderDual.ofDual_lt_ofDual.mp hca) (OrderDual.ofDual_lt_ofDual.mp hbc)
  · intro h
    refine ⟨OrderDual.ofDual_lt_ofDual.mp h.lt, fun c hac hcb => ?_⟩
    exact h.2 (OrderDual.ofDual_lt_ofDual.mpr hcb) (OrderDual.ofDual_lt_ofDual.mpr hac)

lemma isOneCov_dual_iff {L : Type*} [PartialOrder L] {δ : L → L → Bool} {a b : Lᵒᵈ} :
    IsOneCov (dualAssign δ) a b ↔ IsOneCov δ (OrderDual.ofDual b) (OrderDual.ofDual a) :=
  and_congr covBy_dual_iff Iff.rfl

lemma isInfCov_dual_iff {L : Type*} [PartialOrder L] {δ : L → L → Bool} {a b : Lᵒᵈ} :
    IsInfCov (dualAssign δ) a b ↔ IsInfCov δ (OrderDual.ofDual b) (OrderDual.ofDual a) :=
  and_congr covBy_dual_iff Iff.rfl

/-- Reversing a maximal chain of `Lᵒᵈ` yields a maximal chain of `L`. -/
def revChain {L : Type*} (n : ℕ) (c : ℕ → Lᵒᵈ) : ℕ → L :=
  fun i => OrderDual.ofDual (c (n - i))

lemma isMaxChain_rev {L : Type*} [PartialOrder L] {a b : Lᵒᵈ} {n : ℕ} {c : ℕ → Lᵒᵈ}
    (hc : IsMaxChain a b n c) :
    IsMaxChain (OrderDual.ofDual b) (OrderDual.ofDual a) n (revChain n c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [revChain, hc.2.1]
  · simp [revChain, hc.1]
  · intro i hi
    unfold revChain
    have hidx : n - i = (n - 1 - i) + 1 := by omega
    have hidx' : n - (i + 1) = n - 1 - i := by omega
    rw [hidx, hidx']
    exact covBy_dual_iff.mp (hc.2.2 (n - 1 - i) (by omega))

/-- Reversing a maximal chain of `L` yields a maximal chain of `Lᵒᵈ`. -/
def revChainToDual {L : Type*} (n : ℕ) (c : ℕ → L) : ℕ → Lᵒᵈ :=
  fun i => OrderDual.toDual (c (n - i))

lemma isMaxChain_revToDual {L : Type*} [PartialOrder L] {a b : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a b n c) :
    IsMaxChain (OrderDual.toDual b) (OrderDual.toDual a) n (revChainToDual n c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [revChainToDual, hc.2.1]
  · simp [revChainToDual, hc.1]
  · intro i hi
    unfold revChainToDual
    have hidx : n - i = (n - 1 - i) + 1 := by omega
    have hidx' : n - (i + 1) = n - 1 - i := by omega
    rw [hidx, hidx', covBy_dual_iff]
    exact hc.2.2 (n - 1 - i) (by omega)

/-- Order-dual transport of an order isomorphism `Icc a b × Bool ≃o Icc c d` to `Lᵒᵈ`. -/
def dualProdIso {L : Type*} [PartialOrder L] {a b c d : Lᵒᵈ}
    (e : Set.Icc (OrderDual.ofDual b) (OrderDual.ofDual a) × Bool ≃o
      Set.Icc (OrderDual.ofDual d) (OrderDual.ofDual c)) :
    Set.Icc a b × Bool ≃o Set.Icc c d where
  toFun p :=
    let q := e (⟨OrderDual.ofDual p.1.val,
      OrderDual.ofDual_le_ofDual.mpr p.1.2.2, OrderDual.ofDual_le_ofDual.mpr p.1.2.1⟩, !p.2)
    ⟨OrderDual.toDual q.val, OrderDual.ofDual_le_ofDual.mp q.2.2, OrderDual.ofDual_le_ofDual.mp q.2.1⟩
  invFun q :=
    let p := e.symm ⟨OrderDual.ofDual q.val,
      OrderDual.ofDual_le_ofDual.mpr q.2.2, OrderDual.ofDual_le_ofDual.mpr q.2.1⟩
    (⟨OrderDual.toDual p.1.val,
      OrderDual.ofDual_le_ofDual.mp p.1.2.2, OrderDual.ofDual_le_ofDual.mp p.1.2.1⟩, !p.2)
  left_inv p := by
    rcases p with ⟨⟨w, hw⟩, flg⟩
    dsimp only
    set x : Set.Icc (OrderDual.ofDual b) (OrderDual.ofDual a) × Bool :=
      (⟨OrderDual.ofDual w, OrderDual.ofDual_le_ofDual.mpr hw.2,
        OrderDual.ofDual_le_ofDual.mpr hw.1⟩, !flg)
    have hq : (⟨OrderDual.ofDual (OrderDual.toDual (e x).val),
        OrderDual.ofDual_le_ofDual.mpr (OrderDual.ofDual_le_ofDual.mp (e x).2.1),
        OrderDual.ofDual_le_ofDual.mpr (OrderDual.ofDual_le_ofDual.mp (e x).2.2)⟩ :
        Set.Icc (OrderDual.ofDual d) (OrderDual.ofDual c)) = e x := Subtype.ext rfl
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [hq, e.symm_apply_apply]
      rfl
    · dsimp only
      rw [hq, e.symm_apply_apply]
      cases flg <;> rfl
  right_inv q := by
    rcases q with ⟨w, hw⟩
    dsimp only
    set r := e.symm ⟨OrderDual.ofDual w,
      OrderDual.ofDual_le_ofDual.mpr hw.2, OrderDual.ofDual_le_ofDual.mpr hw.1⟩ with hr
    have h1 : (⟨OrderDual.ofDual (OrderDual.toDual r.1.val),
        OrderDual.ofDual_le_ofDual.mpr (OrderDual.ofDual_le_ofDual.mp r.1.2.1),
        OrderDual.ofDual_le_ofDual.mpr (OrderDual.ofDual_le_ofDual.mp r.1.2.2)⟩, !!r.2) = r := by
      rcases r with ⟨⟨u, hu⟩, b⟩
      cases b <;> rfl
    apply Subtype.ext
    dsimp only
    rw [h1, hr, e.apply_symm_apply]
    rfl
  map_rel_iff' := by
    intro ⟨⟨w₁, hw₁⟩, b₁⟩ ⟨⟨w₂, hw₂⟩, b₂⟩
    dsimp only [Equiv.coe_fn_mk]
    have h1 : (⟨OrderDual.toDual (e (⟨OrderDual.ofDual w₁,
        OrderDual.ofDual_le_ofDual.mpr hw₁.2, OrderDual.ofDual_le_ofDual.mpr hw₁.1⟩, !b₁)).val,
        OrderDual.ofDual_le_ofDual.mp (e _).2.2,
        OrderDual.ofDual_le_ofDual.mp (e _).2.1⟩ : Set.Icc c d) ≤
        ⟨OrderDual.toDual (e (⟨OrderDual.ofDual w₂,
        OrderDual.ofDual_le_ofDual.mpr hw₂.2, OrderDual.ofDual_le_ofDual.mpr hw₂.1⟩, !b₂)).val,
        OrderDual.ofDual_le_ofDual.mp (e _).2.2,
        OrderDual.ofDual_le_ofDual.mp (e _).2.1⟩ ↔
      e (⟨OrderDual.ofDual w₂,
        OrderDual.ofDual_le_ofDual.mpr hw₂.2, OrderDual.ofDual_le_ofDual.mpr hw₂.1⟩, !b₂) ≤
      e (⟨OrderDual.ofDual w₁,
        OrderDual.ofDual_le_ofDual.mpr hw₁.2, OrderDual.ofDual_le_ofDual.mpr hw₁.1⟩, !b₁) := Iff.rfl
    rw [h1, e.le_iff_le]
    cases b₁ <;> cases b₂ <;> simp
    all_goals exact OrderDual.ofDual_le_ofDual

/-- Admissibility is self-dual under `OrderDual`. -/
lemma isAdmissible_dual {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) : IsAdmissible Lᵒᵈ (dualAssign δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c hc
    have hrev : IsMaxChain (⊥ : L) ⊤ n (revChain n c) := isMaxChain_rev hc
    obtain ⟨i, hi, hinf⟩ := hAdm.1 n (revChain n c) hrev
    refine ⟨n - 1 - i, by omega, ?_⟩
    rw [isInfCov_dual_iff]
    have h1 : n - i = (n - 1 - i) + 1 := by omega
    have h2 : n - (i + 1) = n - 1 - i := by omega
    simpa [revChain, h1, h2] using hinf
  · intro a b ⟨n₁, c₁, hc₁, h1⟩ n₂ c₂ hc₂ i hi
    have hrev₁ := isMaxChain_rev hc₁
    have hrev₁_one : ∀ j < n₁, IsOneCov δ (revChain n₁ c₁ j) (revChain n₁ c₁ (j + 1)) := by
      intro j hj
      have h1' : n₁ - j = (n₁ - 1 - j) + 1 := by omega
      have h2' : n₁ - (j + 1) = n₁ - 1 - j := by omega
      simpa [revChain, h1', h2'] using isOneCov_dual_iff.mp (h1 (n₁ - 1 - j) (by omega))
    have hrev₂ := isMaxChain_rev hc₂
    have hall := hAdm.2.1 _ _ ⟨n₁, revChain n₁ c₁, hrev₁, hrev₁_one⟩ n₂ (revChain n₂ c₂) hrev₂
    have hspec := hall (n₂ - 1 - i) (by omega)
    have h1' : n₂ - (n₂ - 1 - i) = i + 1 := by omega
    have h2' : n₂ - (n₂ - 1 - i + 1) = i := by omega
    rw [isOneCov_dual_iff]
    simpa [revChain, h1', h2'] using hspec
  · intro x x' y hxx' hxy hx'y
    have hxx'L : IsOneCov δ (OrderDual.ofDual x') (OrderDual.ofDual x) :=
      isOneCov_dual_iff.mp hxx'
    have hA4 := hAdm.2.2.2 (OrderDual.ofDual x') (OrderDual.ofDual x) (OrderDual.ofDual y)
      hxx'L (OrderDual.ofDual_le_ofDual.mpr hxy) (fun h => hx'y (OrderDual.ofDual_le_ofDual.mp h))
    refine ⟨?_, ?_, ?_⟩
    · intro a b hxa hby hab
      exact hA4.1 (OrderDual.ofDual b) (OrderDual.ofDual a)
        (OrderDual.ofDual_le_ofDual.mpr hby) (OrderDual.ofDual_le_ofDual.mpr hxa)
        (covBy_dual_iff.mp hab)
    · rcases hA4.2.1 with ⟨e, heF, heT⟩
      have hinf : OrderDual.ofDual (x' ⊔ y) = OrderDual.ofDual y ⊓ OrderDual.ofDual x' := by
        simp [inf_comm]
      let e' : Set.Icc (OrderDual.ofDual y) (OrderDual.ofDual x) × Bool ≃o
          Set.Icc (OrderDual.ofDual (x' ⊔ y)) (OrderDual.ofDual x) :=
        e.trans (Set.orderIsoOfEq _ _ (by rw [hinf]))
      refine ⟨dualProdIso e', ?_, ?_⟩
      · intro ⟨w, hw⟩
        have hval := heT ⟨OrderDual.ofDual w,
          OrderDual.ofDual_le_ofDual.mpr hw.2, OrderDual.ofDual_le_ofDual.mpr hw.1⟩
        exact congrArg OrderDual.toDual hval
      · intro ⟨w, hw⟩
        have hval := heF ⟨OrderDual.ofDual w,
          OrderDual.ofDual_le_ofDual.mpr hw.2, OrderDual.ofDual_le_ofDual.mpr hw.1⟩
        exact congrArg OrderDual.toDual hval
    · intro w hxw hwy
      rw [isOneCov_dual_iff]
      exact hA4.2.2 (OrderDual.ofDual w) (OrderDual.ofDual_le_ofDual.mpr hwy)
        (OrderDual.ofDual_le_ofDual.mpr hxw)
  · intro x x' z hxx' hzx' hzx
    have hxx'L : IsOneCov δ (OrderDual.ofDual x') (OrderDual.ofDual x) :=
      isOneCov_dual_iff.mp hxx'
    have hA3 := hAdm.2.2.1 (OrderDual.ofDual x') (OrderDual.ofDual x) (OrderDual.ofDual z)
      hxx'L (OrderDual.ofDual_le_ofDual.mpr hzx') (fun h => hzx (OrderDual.ofDual_le_ofDual.mp h))
    refine ⟨?_, ?_, ?_⟩
    · intro a b hza hbx' hab
      exact hA3.1 (OrderDual.ofDual b) (OrderDual.ofDual a)
        (OrderDual.ofDual_le_ofDual.mpr hbx') (OrderDual.ofDual_le_ofDual.mpr hza)
        (covBy_dual_iff.mp hab)
    · rcases hA3.2.1 with ⟨e, heF, heT⟩
      have hsup : OrderDual.ofDual (z ⊓ x) = OrderDual.ofDual x ⊔ OrderDual.ofDual z := by
        simp [sup_comm]
      let e' : Set.Icc (OrderDual.ofDual x') (OrderDual.ofDual z) × Bool ≃o
          Set.Icc (OrderDual.ofDual x') (OrderDual.ofDual (z ⊓ x)) :=
        e.trans (Set.orderIsoOfEq _ _ (by rw [hsup]))
      refine ⟨dualProdIso e', ?_, ?_⟩
      · intro ⟨w, hw⟩
        have hval := heT ⟨OrderDual.ofDual w,
          OrderDual.ofDual_le_ofDual.mpr hw.2, OrderDual.ofDual_le_ofDual.mpr hw.1⟩
        exact congrArg OrderDual.toDual hval
      · intro ⟨w, hw⟩
        have hval := heF ⟨OrderDual.ofDual w,
          OrderDual.ofDual_le_ofDual.mpr hw.2, OrderDual.ofDual_le_ofDual.mpr hw.1⟩
        exact congrArg OrderDual.toDual hval
    · intro w hzw hwx'
      rw [isOneCov_dual_iff]
      exact hA3.2.2 (OrderDual.ofDual w) (OrderDual.ofDual_le_ofDual.mpr hwx')
        (OrderDual.ofDual_le_ofDual.mpr hzw)

/-- Duality between `IsUpperSemimod` on `Lᵒᵈ` and `IsLowerSemimod` on `L`. -/
lemma isUpperSemimod_dual_iff {L : Type*} [Lattice L] :
    IsUpperSemimod Lᵒᵈ ↔ IsLowerSemimod L := by
  constructor
  · intro h v a b hav hbv hab
    have h1 : OrderDual.toDual v ⋖ OrderDual.toDual a := covBy_dual_iff.mpr hav
    have h2 : OrderDual.toDual v ⋖ OrderDual.toDual b := covBy_dual_iff.mpr hbv
    have hne : OrderDual.toDual a ≠ OrderDual.toDual b := fun heq => hab (OrderDual.toDual.injective heq)
    exact covBy_dual_iff.mp (h _ _ _ h1 h2 hne)
  · intro h u a b hua hub hab
    have h1 := covBy_dual_iff.mp hua
    have h2 := covBy_dual_iff.mp hub
    have hne : OrderDual.ofDual a ≠ OrderDual.ofDual b := fun heq => hab (OrderDual.ofDual.injective heq)
    exact covBy_dual_iff.mpr (h _ _ _ h1 h2 hne)

/-- Duality for `SameClass`. -/
lemma sameClass_dual_iff {L : Type*} [Lattice L] {δ : L → L → Bool} {e₁ e₂ : L × L} :
    SameClass Lᵒᵈ (dualAssign δ) (OrderDual.toDual e₁.2, OrderDual.toDual e₁.1)
      (OrderDual.toDual e₂.2, OrderDual.toDual e₂.1) ↔ SameClass L δ e₁ e₂ := by
  constructor
  · intro h
    suffices hgen : ∀ x y : Lᵒᵈ × Lᵒᵈ, SameClass Lᵒᵈ (dualAssign δ) x y →
        SameClass L δ (OrderDual.ofDual x.2, OrderDual.ofDual x.1)
          (OrderDual.ofDual y.2, OrderDual.ofDual y.1) from hgen _ _ h
    intro x y hxy
    induction hxy with
    | rel u v hrel =>
      refine Relation.EqvGen.rel _ _ ⟨isOneCov_dual_iff.mp hrel.1, isOneCov_dual_iff.mp hrel.2.1, ?_⟩
      rcases hrel.2.2 with hup | hdown
      · exact Or.inr ⟨covBy_dual_iff.mp hup.1, covBy_dual_iff.mp hup.2.1,
          OrderDual.ofDual_le_ofDual.mpr hup.2.2.1,
          fun h => hup.2.2.2.1 (OrderDual.ofDual_le_ofDual.mp h),
          congrArg OrderDual.ofDual hup.2.2.2.2⟩
      · exact Or.inl ⟨covBy_dual_iff.mp hdown.1, covBy_dual_iff.mp hdown.2.1,
          OrderDual.ofDual_le_ofDual.mpr hdown.2.2.1,
          fun h => hdown.2.2.2.1 (OrderDual.ofDual_le_ofDual.mp h),
          congrArg OrderDual.ofDual hdown.2.2.2.2⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel u v hrel =>
      refine Relation.EqvGen.rel _ _ ⟨isOneCov_dual_iff.mpr hrel.1, isOneCov_dual_iff.mpr hrel.2.1, ?_⟩
      rcases hrel.2.2 with hup | hdown
      · exact Or.inr ⟨covBy_dual_iff.mpr hup.1, covBy_dual_iff.mpr hup.2.1,
          OrderDual.toDual_le_toDual.mpr hup.2.2.1,
          fun h => hup.2.2.2.1 (OrderDual.toDual_le_toDual.mp h),
          congrArg OrderDual.toDual hup.2.2.2.2⟩
      · exact Or.inl ⟨covBy_dual_iff.mpr hdown.1, covBy_dual_iff.mpr hdown.2.1,
          OrderDual.toDual_le_toDual.mpr hdown.2.2.1,
          fun h => hdown.2.2.2.1 (OrderDual.toDual_le_toDual.mp h),
          congrArg OrderDual.toDual hdown.2.2.2.2⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

lemma badPairFree_of_dual {L : Type*} [Lattice L] {δ : L → L → Bool}
    (hBP : BadPairFree Lᵒᵈ (dualAssign δ)) : BadPairFree L δ := by
  rintro ⟨f, g, hf, hg, hfg, hle⟩
  refine hBP ⟨(OrderDual.toDual g.2, OrderDual.toDual g.1),
    (OrderDual.toDual f.2, OrderDual.toDual f.1),
    isOneCov_dual_iff.mpr hg, isOneCov_dual_iff.mpr hf,
    sameClass_dual_iff.mpr (Relation.EqvGen.symm _ _ hfg),
    OrderDual.toDual_le_toDual.mpr hle⟩

end DoubThm

end ISP
