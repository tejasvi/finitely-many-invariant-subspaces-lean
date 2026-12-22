import ISP.Spec18

/-!
# Admissible assignments, maximal chains, and order duality

This file develops reusable foundations for admissible cover assignments on finite lattices:
- Maximal chains in finite partial orders (`exists_isMaxChain`, monotonicity, duality).
- Order-duality of `IsAdmissible` (`isAdmissible_dual_iff`), uniqueness of upper/lower `1`-covers,
  `∞`-covers in the upper/lower copies of `(A3)`/`(A4)`.
- Invariance of `IsAdmissible` and `BadPairFree` under order isomorphisms preserving assignments.
-/

namespace ISP
namespace DoubCore

/-! ### 1. Basic order utilities and maximal chains -/

/-- Order-dual cover assignment `δᵒᵈ(a, b) = δ(b, a)`. -/
def dualAssign {L : Type*} (δ : L → L → Bool) : Lᵒᵈ → Lᵒᵈ → Bool :=
  fun a b => δ (OrderDual.ofDual b) (OrderDual.ofDual a)

/-- Order-dual relation `Rᵒᵈ(a, b) = R(b, a)`. -/
def dualRel {M : Type*} (R : M → M → Prop) : Mᵒᵈ → Mᵒᵈ → Prop :=
  fun a b => R (OrderDual.ofDual b) (OrderDual.ofDual a)

/-- Order-dual subset `Cᵒᵈ = ofDual ⁻¹' C`. -/
def dualSet {M : Type*} (C : Set M) : Set Mᵒᵈ :=
  OrderDual.ofDual ⁻¹' C

lemma covBy_dual_iff {L : Type*} [PartialOrder L] {a b : Lᵒᵈ} :
    a ⋖ b ↔ OrderDual.ofDual b ⋖ OrderDual.ofDual a := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hac hcb => h2 (c := OrderDual.toDual c) hcb hac⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hac hcb => h2 (c := OrderDual.ofDual c) hcb hac⟩

lemma isOneCov_dual_iff {L : Type*} [PartialOrder L] {δ : L → L → Bool} {a b : Lᵒᵈ} :
    IsOneCov (dualAssign δ) a b ↔ IsOneCov δ (OrderDual.ofDual b) (OrderDual.ofDual a) := by
  simp only [IsOneCov, dualAssign, covBy_dual_iff]

lemma isInfCov_dual_iff {L : Type*} [PartialOrder L] {δ : L → L → Bool} {a b : Lᵒᵈ} :
    IsInfCov (dualAssign δ) a b ↔ IsInfCov δ (OrderDual.ofDual b) (OrderDual.ofDual a) := by
  simp only [IsInfCov, dualAssign, covBy_dual_iff]

lemma orderIso_covBy_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {a b : α} : e a ⋖ e b ↔ a ⋖ b := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨e.lt_iff_lt.mp h1, fun c hac hcb => ?_⟩
    exact h2 (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)
  · rintro ⟨h1, h2⟩
    refine ⟨e.lt_iff_lt.mpr h1, fun c hac hcb => ?_⟩
    have h1' : a < e.symm c := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hac
    have h2' : e.symm c < b := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hcb
    exact h2 h1' h2'

lemma isMaxChain_le_of_le {L : Type*} [PartialOrder L] {a b : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a b n c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : c i ≤ c j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hj)) (hc.2.2 k hj).le

lemma isMaxChain_lt_of_lt {L : Type*} [PartialOrder L] {a b : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a b n c) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : c i < c j := by
  cases j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ k =>
    exact lt_of_le_of_lt
      (isMaxChain_le_of_le hc (Nat.lt_succ_iff.mp hij) (Nat.le_of_succ_le hj))
      (hc.2.2 k hj).lt

lemma isMaxChain_eq_zero_of_eq {L : Type*} [PartialOrder L] {a : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain a a n c) : n = 0 := by
  by_contra h
  have hlt : c 0 < c n := isMaxChain_lt_of_lt hc (Nat.pos_of_ne_zero h) le_rfl
  rw [hc.1, hc.2.1] at hlt
  exact lt_irrefl a hlt

lemma isMaxChain_dual {L : Type*} [PartialOrder L] {a b : Lᵒᵈ} {n : ℕ} {c : ℕ → Lᵒᵈ}
    (hc : IsMaxChain a b n c) :
    IsMaxChain (OrderDual.ofDual b) (OrderDual.ofDual a) n
      (fun i => OrderDual.ofDual (c (n - i))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hc.2.1]
  · simp [hc.1]
  · intro i hi
    have hstep : c (n - (i + 1)) ⋖ c (n - (i + 1) + 1) := hc.2.2 (n - (i + 1)) (by omega)
    have heq : n - (i + 1) + 1 = n - i := by omega
    rw [heq] at hstep
    exact covBy_dual_iff.mp hstep

lemma exists_covBy_le {L : Type*} [PartialOrder L] [Fintype L] {a b : L} (hab : a < b) :
    ∃ m : L, a ⋖ m ∧ m ≤ b := by
  classical
  suffices ∀ k : ℕ, ∀ x : L, a < x →
      (Finset.univ.filter (fun z : L => a < z ∧ z ≤ x)).card ≤ k →
      ∃ m : L, a ⋖ m ∧ m ≤ x from
    this (Finset.univ.filter (fun z : L => a < z ∧ z ≤ b)).card b hab le_rfl
  intro k
  induction k with
  | zero =>
    intro x hax hcard
    have hpos : 0 < (Finset.univ.filter (fun z : L => a < z ∧ z ≤ x)).card :=
      Finset.card_pos.mpr ⟨x, by simp [hax]⟩
    omega
  | succ k ih =>
    intro x hax hcard
    by_cases hcov : a ⋖ x
    · exact ⟨x, hcov, le_rfl⟩
    · have hmid : ∃ z : L, a < z ∧ z < x := by
        by_contra h
        exact hcov ⟨hax, fun z haz hzx => h ⟨z, haz, hzx⟩⟩
      rcases hmid with ⟨z, haz, hzx⟩
      have hss : Finset.univ.filter (fun w : L => a < w ∧ w ≤ z) ⊂
          Finset.univ.filter (fun w : L => a < w ∧ w ≤ x) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨hw.1, le_trans hw.2 hzx.le⟩
        · have hxmem : x ∈ Finset.univ.filter (fun w : L => a < w ∧ w ≤ x) := by simp [hax]
          rw [← heq] at hxmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxmem
          exact not_le_of_gt hzx hxmem.2
      have hltcard := Finset.card_lt_card hss
      rcases ih z haz (by omega) with ⟨m, hm, hmz⟩
      exact ⟨m, hm, le_trans hmz hzx.le⟩

/-- Every interval `[a, b]` (`a ≤ b`) in a finite partial order admits a maximal chain. -/
theorem exists_isMaxChain {L : Type*} [PartialOrder L] [Fintype L] {a b : L} (hab : a ≤ b) :
    ∃ n c, IsMaxChain a b n c := by
  classical
  suffices ∀ k : ℕ, ∀ x : L, x ≤ b →
      (Finset.univ.filter (fun z : L => x ≤ z ∧ z ≤ b)).card ≤ k →
      ∃ n c, IsMaxChain x b n c from
    this (Finset.univ.filter (fun z : L => a ≤ z ∧ z ≤ b)).card a hab le_rfl
  intro k
  induction k with
  | zero =>
    intro x hxb hcard
    have hpos : 0 < (Finset.univ.filter (fun z : L => x ≤ z ∧ z ≤ b)).card :=
      Finset.card_pos.mpr ⟨x, by simp [hxb]⟩
    omega
  | succ k ih =>
    intro x hxb hcard
    rcases eq_or_lt_of_le hxb with rfl | hlt
    · exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · rcases exists_covBy_le hlt with ⟨m, hxm, hmb⟩
      have hss : Finset.univ.filter (fun z : L => m ≤ z ∧ z ≤ b) ⊂
          Finset.univ.filter (fun z : L => x ≤ z ∧ z ≤ b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨le_trans hxm.le hz.1, hz.2⟩
        · have hxmem : x ∈ Finset.univ.filter (fun z : L => x ≤ z ∧ z ≤ b) := by simp [hxb]
          rw [← heq] at hxmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxmem
          exact not_le_of_gt hxm.lt hxmem.1
      have hltcard := Finset.card_lt_card hss
      rcases ih m hmb (by omega) with ⟨n, c, hc0, hcn, hstep⟩
      refine ⟨n + 1, fun i => match i with | 0 => x | j + 1 => c j, rfl, hcn, ?_⟩
      intro i hi
      cases i with
      | zero => simpa [hc0] using hxm
      | succ j => exact hstep j (Nat.succ_lt_succ_iff.mp hi)

/-! ### 2. Basic properties of `IsAdmissible`, `BadPairFree`, and `AdmLatIso` -/

/-- Transport an order isomorphism `β × Bool ≃o γ` along order-reversing bijections. -/
lemma exists_dual_prod_iso {α β γ δ : Type*} [PartialOrder α] [PartialOrder β]
    [PartialOrder γ] [PartialOrder δ]
    (φ : α ≃ β) (hφ : ∀ w w', φ w ≤ φ w' ↔ w' ≤ w)
    (ψ : δ ≃ γ) (hψ : ∀ q q', ψ q ≤ ψ q' ↔ q' ≤ q)
    (e : (β × Bool) ≃o γ) :
    ∃ e' : (α × Bool) ≃o δ, ∀ p, e' p = ψ.symm (e (φ p.1, !p.2)) := by
  have hψ' : ∀ X Y, ψ.symm X ≤ ψ.symm Y ↔ Y ≤ X := fun X Y => by
    rw [← hψ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hbool : ∀ b b' : Bool, ((!b) ≤ (!b')) ↔ b' ≤ b := by
    intro b b'; cases b <;> cases b' <;> decide
  refine ⟨{ toFun := fun p => ψ.symm (e (φ p.1, !p.2))
            invFun := fun q => (φ.symm (e.symm (ψ q)).1, !(e.symm (ψ q)).2)
            left_inv := fun p => by
              simp only [Equiv.apply_symm_apply, OrderIso.symm_apply_apply,
                Equiv.symm_apply_apply, Bool.not_not, Prod.mk.eta]
            right_inv := fun q => by
              simp only [Equiv.apply_symm_apply, Bool.not_not, Prod.mk.eta,
                OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
            map_rel_iff' := by
              intro p p'
              show ψ.symm (e (φ p.1, !p.2)) ≤ ψ.symm (e (φ p'.1, !p'.2)) ↔ p ≤ p'
              rw [hψ', OrderIso.le_iff_le, Prod.mk_le_mk, hφ, hbool, Prod.le_def] }, fun _ => rfl⟩

/-- Order-dual equivalence of `(A3)` and `(A4)`. -/
lemma adm_A3_dual_iff_A4 {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool} :
    (∀ x x' y : Lᵒᵈ, IsOneCov (dualAssign δ) x x' → x ≤ y → ¬ x' ≤ y →
      (∀ a b, x ≤ a → b ≤ y → a ⋖ b → dualAssign δ a b = false) ∧
      (∃ e : Set.Icc x y × Bool ≃o Set.Icc x (x' ⊔ y),
        (∀ w : Set.Icc x y, (e (w, false)).val = w.val) ∧
        (∀ w : Set.Icc x y, (e (w, true)).val = w.val ⊔ x')) ∧
      ∀ w : Lᵒᵈ, x ≤ w → w ≤ y → IsOneCov (dualAssign δ) w (w ⊔ x')) ↔
    (∀ x x' z : L, IsOneCov δ x x' → z ≤ x' → ¬ z ≤ x →
      (∀ a b, z ≤ a → b ≤ x' → a ⋖ b → δ a b = false) ∧
      (∃ e : Set.Icc z x' × Bool ≃o Set.Icc (z ⊓ x) x',
        (∀ w : Set.Icc z x', (e (w, false)).val = w.val ⊓ x) ∧
        (∀ w : Set.Icc z x', (e (w, true)).val = w.val)) ∧
      ∀ w : L, z ≤ w → w ≤ x' → IsOneCov δ (w ⊓ x) w) := by
  constructor
  · intro hA3 x x' z hxx' hzx' hnzx
    rcases hA3 (OrderDual.toDual x') (OrderDual.toDual x) (OrderDual.toDual z)
        (isOneCov_dual_iff.mpr hxx') hzx' hnzx with ⟨hinf, ⟨e, he0, he1⟩, hcov⟩
    refine ⟨fun a b hza hbx' hab =>
      hinf (OrderDual.toDual b) (OrderDual.toDual a) hbx' hza (covBy_dual_iff.mpr hab), ?_,
      fun w hzw hwx' => isOneCov_dual_iff.mp (hcov (OrderDual.toDual w) hwx' hzw)⟩
    let φ : Set.Icc z x' ≃ Set.Icc (OrderDual.toDual x') (OrderDual.toDual z) :=
      { toFun := fun w => ⟨OrderDual.toDual w.val, w.prop.2, w.prop.1⟩
        invFun := fun w => ⟨OrderDual.ofDual w.val, w.prop.2, w.prop.1⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let ψ : Set.Icc (z ⊓ x) x' ≃
        Set.Icc (OrderDual.toDual x') (OrderDual.toDual x ⊔ OrderDual.toDual z) :=
      { toFun := fun q => ⟨OrderDual.toDual q.val, q.prop.2, by
          change x ⊓ z ≤ q.val; rw [inf_comm]; exact q.prop.1⟩
        invFun := fun q => ⟨OrderDual.ofDual q.val, by
          have hq : x ⊓ z ≤ OrderDual.ofDual q.val := q.prop.2
          rw [inf_comm] at hq; exact hq, q.prop.1⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rcases exists_dual_prod_iso φ (fun _ _ => Iff.rfl) ψ (fun _ _ => Iff.rfl) e with ⟨e', he'⟩
    refine ⟨e', fun w => ?_, fun w => ?_⟩
    · rw [he' (w, false)]
      change OrderDual.ofDual (e (φ w, true)).val = w.val ⊓ x
      rw [he1]; rfl
    · rw [he' (w, true)]
      change OrderDual.ofDual (e (φ w, false)).val = w.val
      rw [he0]; rfl
  · intro hA4 x x' y hxx' hxy hnx'y
    rcases hA4 (OrderDual.ofDual x') (OrderDual.ofDual x) (OrderDual.ofDual y)
        (isOneCov_dual_iff.mp hxx') hxy hnx'y with ⟨hinf, ⟨e, he0, he1⟩, hcov⟩
    refine ⟨fun a b hxa hby hab =>
      hinf (OrderDual.ofDual b) (OrderDual.ofDual a) hby hxa (covBy_dual_iff.mp hab), ?_,
      fun w hxw hwy => isOneCov_dual_iff.mpr (hcov (OrderDual.ofDual w) hwy hxw)⟩
    let φ : Set.Icc x y ≃ Set.Icc (OrderDual.ofDual y) (OrderDual.ofDual x) :=
      { toFun := fun w => ⟨OrderDual.ofDual w.val, w.prop.2, w.prop.1⟩
        invFun := fun w => ⟨OrderDual.toDual w.val, w.prop.2, w.prop.1⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let ψ : Set.Icc x (x' ⊔ y) ≃
        Set.Icc (OrderDual.ofDual y ⊓ OrderDual.ofDual x') (OrderDual.ofDual x) :=
      { toFun := fun q => ⟨OrderDual.ofDual q.val, by
          have hq : OrderDual.ofDual x' ⊓ OrderDual.ofDual y ≤ OrderDual.ofDual q.val := q.prop.2
          rw [inf_comm] at hq; exact hq, q.prop.1⟩
        invFun := fun q => ⟨OrderDual.toDual q.val, q.prop.2, by
          change OrderDual.ofDual x' ⊓ OrderDual.ofDual y ≤ q.val
          rw [inf_comm]; exact q.prop.1⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rcases exists_dual_prod_iso φ (fun _ _ => Iff.rfl) ψ (fun _ _ => Iff.rfl) e with ⟨e', he'⟩
    refine ⟨e', fun w => ?_, fun w => ?_⟩
    · rw [he' (w, false)]
      change OrderDual.toDual (e (φ w, true)).val = w.val
      rw [he1]; rfl
    · rw [he' (w, true)]
      change OrderDual.toDual (e (φ w, false)).val = w.val ⊔ x'
      rw [he0]; rfl

/-- Admissibility is self-dual under order reversal. -/
theorem isAdmissible_dual_iff {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool} :
    IsAdmissible Lᵒᵈ (dualAssign δ) ↔ IsAdmissible L δ := by
  have hA1 : (∀ n c, IsMaxChain (⊥ : Lᵒᵈ) ⊤ n c →
        ∃ i < n, IsInfCov (dualAssign δ) (c i) (c (i + 1))) ↔
      (∀ n c, IsMaxChain (⊥ : L) ⊤ n c → ∃ i < n, IsInfCov δ (c i) (c (i + 1))) := by
    constructor
    · intro h n c hc
      let c' : ℕ → Lᵒᵈ := fun i => OrderDual.toDual (c (n - i))
      have hc' : IsMaxChain (⊥ : Lᵒᵈ) ⊤ n c' := by
        refine ⟨by simp [c', hc.2.1], by simp [c', hc.1], fun i hi => ?_⟩
        have hstep := hc.2.2 (n - (i + 1)) (by omega)
        have heq : n - (i + 1) + 1 = n - i := by omega
        rw [heq] at hstep; exact covBy_dual_iff.mpr hstep
      rcases h n c' hc' with ⟨i, hi, hinf⟩
      refine ⟨n - (i + 1), by omega, ?_⟩
      have heq : n - (i + 1) + 1 = n - i := by omega
      simpa [c', heq] using isInfCov_dual_iff.mp hinf
    · intro h n c hc
      rcases h n _ (isMaxChain_dual hc) with ⟨i, hi, hinf⟩
      refine ⟨n - (i + 1), by omega, ?_⟩
      apply isInfCov_dual_iff.mpr
      have heq : n - (i + 1) + 1 = n - i := by omega
      rw [heq]; exact hinf
  have hA2 : (∀ a b : Lᵒᵈ,
        (∃ n c, IsMaxChain a b n c ∧ ∀ i < n, IsOneCov (dualAssign δ) (c i) (c (i + 1))) →
        ∀ n c, IsMaxChain a b n c → ∀ i < n, IsOneCov (dualAssign δ) (c i) (c (i + 1))) ↔
      (∀ a b : L,
        (∃ n c, IsMaxChain a b n c ∧ ∀ i < n, IsOneCov δ (c i) (c (i + 1))) →
        ∀ n c, IsMaxChain a b n c → ∀ i < n, IsOneCov δ (c i) (c (i + 1))) := by
    constructor
    · intro h a b ⟨n, c, hc, h1⟩ m d hd i hi
      let c' : ℕ → Lᵒᵈ := fun j => OrderDual.toDual (c (n - j))
      have hc' : IsMaxChain (OrderDual.toDual b) (OrderDual.toDual a) n c' := by
        refine ⟨by simp [c', hc.2.1], by simp [c', hc.1], fun j hj => ?_⟩
        have hstep := hc.2.2 (n - (j + 1)) (by omega)
        have heq : n - (j + 1) + 1 = n - j := by omega
        rw [heq] at hstep; exact covBy_dual_iff.mpr hstep
      have h1' : ∀ j < n, IsOneCov (dualAssign δ) (c' j) (c' (j + 1)) := fun j hj => by
        apply isOneCov_dual_iff.mpr
        have heq : n - (j + 1) + 1 = n - j := by omega
        simpa [c', heq] using h1 (n - (j + 1)) (by omega)
      let d' : ℕ → Lᵒᵈ := fun j => OrderDual.toDual (d (m - j))
      have hd' : IsMaxChain (OrderDual.toDual b) (OrderDual.toDual a) m d' := by
        refine ⟨by simp [d', hd.2.1], by simp [d', hd.1], fun j hj => ?_⟩
        have hstep := hd.2.2 (m - (j + 1)) (by omega)
        have heq : m - (j + 1) + 1 = m - j := by omega
        rw [heq] at hstep; exact covBy_dual_iff.mpr hstep
      have hres := isOneCov_dual_iff.mp (h _ _ ⟨n, c', hc', h1'⟩ m d' hd' (m - (i + 1)) (by omega))
      have heq1 : m - (m - (i + 1) + 1) = i := by omega
      have heq2 : m - (m - (i + 1)) = i + 1 := by omega
      simpa [d', heq1, heq2] using hres
    · intro h a b ⟨n, c, hc, h1⟩ m d hd i hi
      have h1' : ∀ j < n, IsOneCov δ (OrderDual.ofDual (c (n - j)))
          (OrderDual.ofDual (c (n - (j + 1)))) := fun j hj => by
        have hstep := isOneCov_dual_iff.mp (h1 (n - (j + 1)) (by omega))
        have heq : n - (j + 1) + 1 = n - j := by omega
        simpa [heq] using hstep
      have hres := h _ _ ⟨n, _, isMaxChain_dual hc, h1'⟩ m _ (isMaxChain_dual hd)
        (m - (i + 1)) (by omega)
      have heq1 : m - (m - (i + 1) + 1) = i := by omega
      have heq2 : m - (m - (i + 1)) = i + 1 := by omega
      apply isOneCov_dual_iff.mpr; simpa [heq1, heq2] using hres
  have hA34 := @adm_A3_dual_iff_A4 L _ _ δ
  have hA43 := (@adm_A3_dual_iff_A4 Lᵒᵈ _ _ (dualAssign δ)).symm
  unfold IsAdmissible
  tauto

/-- Under `(A3)`, no element has two distinct upper `1`-covers. -/
theorem unique_upper_oneCov {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) {x a b : L} (ha : IsOneCov δ x a) (hb : IsOneCov δ x b) :
    a = b := by
  by_contra hne
  have hnab : ¬ a ≤ b := fun hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hne rfl
    · exact hb.1.2 ha.1.lt hlt
  have hfalse := (hAdm.2.2.1 x a b ha hb.1.le hnab).1 x b le_rfl le_rfl hb.1
  rw [hb.2] at hfalse
  exact Bool.noConfusion hfalse

/-- Under `(A4)`, no element has two distinct lower `1`-covers. -/
theorem unique_lower_oneCov {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) {x a b : L} (ha : IsOneCov δ a x) (hb : IsOneCov δ b x) :
    a = b := by
  have h := unique_upper_oneCov (isAdmissible_dual_iff.mpr hAdm)
    (isOneCov_dual_iff.mpr ha) (isOneCov_dual_iff.mpr hb)
  exact congrArg OrderDual.ofDual h

/-- In `(A3)`, every cover of the upper copy `[x', x' ⊔ y]` is an `∞`-cover. -/
theorem upper_copy_infCov {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) {x x' y u v : L}
    (hxx' : IsOneCov δ x x') (hxy : x ≤ y) (hnx'y : ¬ x' ≤ y)
    (hx'u : x' ≤ u) (hv : v ≤ x' ⊔ y) (huv : u ⋖ v) : δ u v = false := by
  rcases hAdm.2.2.1 x x' y hxx' hxy hnx'y with ⟨_, ⟨e, he0, he1⟩, hcov⟩
  have hvmem : v ∈ Set.Icc x (x' ⊔ y) := ⟨le_trans hxx'.1.le (le_trans hx'u huv.le), hv⟩
  set p := e.symm ⟨v, hvmem⟩
  have hp : (e p).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvmem⟩)
  cases hb : p.2 with
  | false =>
    have hveq : v = p.1.val := by
      have := he0 p.1; rw [← hb] at this; exact hp.symm.trans this
    exact absurd (le_trans hx'u (le_trans huv.le (hveq ▸ p.1.prop.2))) hnx'y
  | true =>
    have hveq : v = p.1.val ⊔ x' := by
      have := he1 p.1; rw [← hb] at this; exact hp.symm.trans this
    have hw1 : IsOneCov δ p.1.val v := hveq ▸ hcov p.1.val p.1.prop.1 p.1.prop.2
    have hnuw : ¬ u ≤ p.1.val := fun huw =>
      hnx'y (le_trans hx'u (le_trans huw p.1.prop.2))
    exact (hAdm.2.2.2 p.1.val v u hw1 huv.le hnuw).1 u v le_rfl le_rfl huv

/-- In `(A4)`, every cover of the lower copy `[z ⊓ x, x]` is an `∞`-cover. -/
theorem lower_copy_infCov {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) {x x' z u v : L}
    (hxx' : IsOneCov δ x x') (hzx' : z ≤ x') (hnzx : ¬ z ≤ x)
    (hzu : z ⊓ x ≤ u) (hvx : v ≤ x) (huv : u ⋖ v) : δ u v = false := by
  have hle : OrderDual.toDual u ≤ OrderDual.toDual x ⊔ OrderDual.toDual z := by
    change x ⊓ z ≤ u; rw [inf_comm]; exact hzu
  exact upper_copy_infCov (isAdmissible_dual_iff.mpr hAdm)
    (isOneCov_dual_iff.mpr hxx') hzx' hnzx hvx hle (covBy_dual_iff.mpr huv)

/-- The constant assignment `∞` on any lattice with `⊥ ≠ ⊤` is admissible. -/
theorem isAdmissible_of_all_inf {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hnt : (⊥ : L) ≠ ⊤) (hinf : ∀ a b : L, a ⋖ b → δ a b = false) :
    IsAdmissible L δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c hc
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
      subst h0; exact hnt (hc.1.symm.trans hc.2.1)
    exact ⟨0, hn, hc.2.2 0 hn, hinf _ _ (hc.2.2 0 hn)⟩
  · intro a b ⟨n, c, hc, h1⟩ m d hd i hi
    cases n with
    | zero =>
      have hab : a = b := hc.1.symm.trans hc.2.1
      subst hab
      have hm : m = 0 := isMaxChain_eq_zero_of_eq hd
      omega
    | succ k =>
      have hfalse := hinf _ _ (h1 0 (Nat.zero_lt_succ k)).1
      rw [(h1 0 (Nat.zero_lt_succ k)).2] at hfalse
      exact Bool.noConfusion hfalse
  · intro _ _ _ h1 _ _
    have hfalse := hinf _ _ h1.1; rw [h1.2] at hfalse; exact Bool.noConfusion hfalse
  · intro _ _ _ h1 _ _
    have hfalse := hinf _ _ h1.1; rw [h1.2] at hfalse; exact Bool.noConfusion hfalse

/-- Helper transferring `(A3)` along an order isomorphism preserving cover assignments. -/
lemma isAdmissible_A3_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁]
    [Lattice L₂] [BoundedOrder L₂] {δ₁ : L₁ → L₁ → Bool} {δ₂ : L₂ → L₂ → Bool}
    (e : L₁ ≃o L₂) (hδ : ∀ a b, a ⋖ b → δ₁ a b = δ₂ (e a) (e b))
    (hA3 : ∀ x x' y : L₁, IsOneCov δ₁ x x' → x ≤ y → ¬ x' ≤ y →
      (∀ a b, x ≤ a → b ≤ y → a ⋖ b → δ₁ a b = false) ∧
      (∃ f : Set.Icc x y × Bool ≃o Set.Icc x (x' ⊔ y),
        (∀ w : Set.Icc x y, (f (w, false)).val = w.val) ∧
        (∀ w : Set.Icc x y, (f (w, true)).val = w.val ⊔ x')) ∧
      ∀ w : L₁, x ≤ w → w ≤ y → IsOneCov δ₁ w (w ⊔ x')) :
    ∀ x x' y : L₂, IsOneCov δ₂ x x' → x ≤ y → ¬ x' ≤ y →
      (∀ a b, x ≤ a → b ≤ y → a ⋖ b → δ₂ a b = false) ∧
      (∃ f : Set.Icc x y × Bool ≃o Set.Icc x (x' ⊔ y),
        (∀ w : Set.Icc x y, (f (w, false)).val = w.val) ∧
        (∀ w : Set.Icc x y, (f (w, true)).val = w.val ⊔ x')) ∧
      ∀ w : L₂, x ≤ w → w ≤ y → IsOneCov δ₂ w (w ⊔ x') := by
  have he_cov : ∀ a b : L₂, a ⋖ b ↔ e.symm a ⋖ e.symm b := fun a b =>
    (orderIso_covBy_iff e.symm).symm
  have hδ' : ∀ a b : L₂, a ⋖ b → δ₂ a b = δ₁ (e.symm a) (e.symm b) := fun a b hab => by
    have := hδ (e.symm a) (e.symm b) ((he_cov a b).mp hab)
    simpa using this.symm
  intro x x' y h1 hxy hnx'y
  have h1' : IsOneCov δ₁ (e.symm x) (e.symm x') :=
    ⟨(he_cov _ _).mp h1.1, by rw [← hδ' _ _ h1.1, h1.2]⟩
  have hxy' : e.symm x ≤ e.symm y := e.symm.le_iff_le.mpr hxy
  have hnx'y' : ¬ e.symm x' ≤ e.symm y := fun h => hnx'y (e.symm.le_iff_le.mp h)
  rcases hA3 _ _ _ h1' hxy' hnx'y' with ⟨hinf, ⟨f, hf0, hf1⟩, hcov⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b hxa hby hab
    rw [hδ' a b hab]
    exact hinf _ _ (e.symm.le_iff_le.mpr hxa) (e.symm.le_iff_le.mpr hby) ((he_cov a b).mp hab)
  · let g₁ : Set.Icc x y ≃o Set.Icc (e.symm x) (e.symm y) :=
      { toFun := fun w => ⟨e.symm w.val, e.symm.le_iff_le.mpr w.prop.1,
          e.symm.le_iff_le.mpr w.prop.2⟩
        invFun := fun w => ⟨e w.val, by simpa using e.le_iff_le.mpr w.prop.1,
          by simpa using e.le_iff_le.mpr w.prop.2⟩
        left_inv := fun w => Subtype.ext (e.apply_symm_apply w.val)
        right_inv := fun w => Subtype.ext (e.symm_apply_apply w.val)
        map_rel_iff' := fun {a b} => e.symm.le_iff_le }
    let g₂ : Set.Icc (e.symm x) (e.symm x' ⊔ e.symm y) ≃o Set.Icc x (x' ⊔ y) :=
      { toFun := fun w => ⟨e w.val, by simpa using e.le_iff_le.mpr w.prop.1, by
          have := e.le_iff_le.mpr w.prop.2; simpa [map_sup] using this⟩
        invFun := fun w => ⟨e.symm w.val, e.symm.le_iff_le.mpr w.prop.1, by
          have := e.symm.le_iff_le.mpr w.prop.2; simpa [map_sup] using this⟩
        left_inv := fun w => Subtype.ext (e.symm_apply_apply w.val)
        right_inv := fun w => Subtype.ext (e.apply_symm_apply w.val)
        map_rel_iff' := fun {a b} => e.le_iff_le }
    let g₁p : Set.Icc x y × Bool ≃o Set.Icc (e.symm x) (e.symm y) × Bool :=
      { toFun := fun p => (g₁ p.1, p.2)
        invFun := fun p => (g₁.symm p.1, p.2)
        left_inv := fun p => Prod.ext (g₁.left_inv p.1) rfl
        right_inv := fun p => Prod.ext (g₁.right_inv p.1) rfl
        map_rel_iff' := fun {p q} => by simp [Prod.le_def] }
    refine ⟨g₁p.trans (f.trans g₂), fun w => ?_, fun w => ?_⟩
    · show e (f (g₁ w, false)).val = w.val
      rw [hf0]; exact e.apply_symm_apply w.val
    · show e (f (g₁ w, true)).val = w.val ⊔ x'
      rw [hf1, map_sup]; simp [g₁]
  · intro w hxw hwy
    have hw := hcov (e.symm w) (e.symm.le_iff_le.mpr hxw) (e.symm.le_iff_le.mpr hwy)
    have hsup : e (e.symm w ⊔ e.symm x') = w ⊔ x' := by rw [map_sup]; simp
    have hcov' : w ⋖ w ⊔ x' := by
      have := (orderIso_covBy_iff e).mpr hw.1; simpa [hsup] using this
    exact ⟨hcov', by rw [hδ' _ _ hcov', map_sup, hw.2]⟩

/-- Invariance of `IsAdmissible` along an order isomorphism preserving cover assignments. -/
theorem isAdmissible_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁]
    [Lattice L₂] [BoundedOrder L₂] {δ₁ : L₁ → L₁ → Bool} {δ₂ : L₂ → L₂ → Bool}
    (e : L₁ ≃o L₂) (hδ : ∀ a b, a ⋖ b → δ₁ a b = δ₂ (e a) (e b))
    (hAdm : IsAdmissible L₁ δ₁) : IsAdmissible L₂ δ₂ := by
  have he_cov : ∀ a b : L₂, a ⋖ b ↔ e.symm a ⋖ e.symm b := fun a b =>
    (orderIso_covBy_iff e.symm).symm
  have hδ' : ∀ a b : L₂, a ⋖ b → δ₂ a b = δ₁ (e.symm a) (e.symm b) := fun a b hab => by
    have := hδ (e.symm a) (e.symm b) ((he_cov a b).mp hab)
    simpa using this.symm
  have hchain : ∀ {a b : L₂} {n c}, IsMaxChain a b n c →
      IsMaxChain (e.symm a) (e.symm b) n (fun i => e.symm (c i)) := fun hc =>
    ⟨by simp [hc.1], by simp [hc.2.1], fun i hi => (he_cov _ _).mp (hc.2.2 i hi)⟩
  refine ⟨?_, ?_, isAdmissible_A3_of_orderIso e hδ hAdm.2.2.1, ?_⟩
  · intro n c hc
    have hc' : IsMaxChain (⊥ : L₁) ⊤ n (fun i => e.symm (c i)) := by
      have h := hchain hc; rwa [map_bot, map_top] at h
    rcases hAdm.1 n _ hc' with ⟨i, hi, hcov, hval⟩
    exact ⟨i, hi, hc.2.2 i hi, by rw [hδ' _ _ (hc.2.2 i hi), hval]⟩
  · intro a b ⟨n, c, hc, h1⟩ m d hd i hi
    have h1' : ∀ j < n, IsOneCov δ₁ (e.symm (c j)) (e.symm (c (j + 1))) := fun j hj =>
      ⟨(he_cov _ _).mp (h1 j hj).1, by rw [← hδ' _ _ (h1 j hj).1, (h1 j hj).2]⟩
    have hres := hAdm.2.1 (e.symm a) (e.symm b) ⟨n, _, hchain hc, h1'⟩ m _ (hchain hd) i hi
    exact ⟨hd.2.2 i hi, by rw [hδ' _ _ (hd.2.2 i hi), hres.2]⟩
  · exact adm_A3_dual_iff_A4.mp
      (isAdmissible_A3_of_orderIso e.dual
        (fun a b hab => hδ _ _ (covBy_dual_iff.mp hab))
        (isAdmissible_dual_iff.mpr hAdm).2.2.1)

/-- Invariance of `HasBadPair` along an order isomorphism preserving cover assignments. -/
lemma hasBadPair_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {δ₁ : L₁ → L₁ → Bool} {δ₂ : L₂ → L₂ → Bool}
    (e : L₁ ≃o L₂) (hδ : ∀ a b, a ⋖ b → δ₁ a b = δ₂ (e a) (e b))
    (h : HasBadPair L₁ δ₁) : HasBadPair L₂ δ₂ := by
  have hone : ∀ p : L₁ × L₁, IsOneCov δ₁ p.1 p.2 → IsOneCov δ₂ (e p.1) (e p.2) := fun p hp =>
    ⟨(orderIso_covBy_iff e).mpr hp.1, by rw [← hδ _ _ hp.1, hp.2]⟩
  have hsame : ∀ p q : L₁ × L₁, SameClass L₁ δ₁ p q →
      SameClass L₂ δ₂ (e p.1, e p.2) (e q.1, e q.2) := by
    intro p q hpq
    induction hpq with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ⟨hone a hab.1, hone b hab.2.1, ?_⟩
      rcases hab.2.2 with hup | hdn
      · left
        refine ⟨(orderIso_covBy_iff e).mpr hup.1, (orderIso_covBy_iff e).mpr hup.2.1,
          e.le_iff_le.mpr hup.2.2.1, fun hle => hup.2.2.2.1 (e.le_iff_le.mp hle), ?_⟩
        rw [hup.2.2.2.2, map_sup]
      · right
        refine ⟨(orderIso_covBy_iff e).mpr hdn.1, (orderIso_covBy_iff e).mpr hdn.2.1,
          e.le_iff_le.mpr hdn.2.2.1, fun hle => hdn.2.2.2.1 (e.le_iff_le.mp hle), ?_⟩
        rw [hdn.2.2.2.2, map_inf]
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  rcases h with ⟨f, g, hf, hg, hfg, hle⟩
  exact ⟨(e f.1, e f.2), (e g.1, e g.2), hone f hf, hone g hg, hsame f g hfg, e.le_iff_le.mpr hle⟩

/-- Invariance of `BadPairFree` along an order isomorphism preserving cover assignments. -/
theorem badPairFree_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {δ₁ : L₁ → L₁ → Bool} {δ₂ : L₂ → L₂ → Bool}
    (e : L₁ ≃o L₂) (hδ : ∀ a b, a ⋖ b → δ₁ a b = δ₂ (e a) (e b))
    (h : BadPairFree L₁ δ₁) : BadPairFree L₂ δ₂ := by
  intro hbad
  have hδ' : ∀ a b, a ⋖ b → δ₂ a b = δ₁ (e.symm a) (e.symm b) := fun a b hab => by
    have hab' : e.symm a ⋖ e.symm b := (orderIso_covBy_iff e.symm).mpr hab
    simpa using (hδ _ _ hab').symm
  exact h (hasBadPair_of_orderIso e.symm hδ' hbad)

theorem admLatIso_isAdmissible {A B : AdmLat} (hIso : AdmLatIso A B)
    (hAdm : IsAdmissible A.L A.δ) : IsAdmissible B.L B.δ := by
  rcases hIso with ⟨e, hδ⟩; exact isAdmissible_of_orderIso e hδ hAdm

theorem admLatIso_badPairFree {A B : AdmLat} (hIso : AdmLatIso A B)
    (hBPF : BadPairFree A.L A.δ) : BadPairFree B.L B.δ := by
  rcases hIso with ⟨e, hδ⟩; exact badPairFree_of_orderIso e hδ hBPF

end DoubCore
end ISP
