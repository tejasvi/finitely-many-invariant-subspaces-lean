import FinInv.SpecExRepl
import FinInv.ExD
import FinInv.Struct1
import ISP.GapEx1

/-!
# Example 3.2, and the last sentence of Example 3.3

The statements are in `FinInv/SpecExRepl.lean`.

* `exists_kappa`: for every `k`, `κ_μ(m, m') = k_μ(m)` for `m < m'` gives gap data.
* `gLE_repl`: if for `m < m'` one of `k_μ(m)`, `k_μ(m')` is `0`, for each `μ ∈ Λ`, then `κ` is determined, and
  `(m, i) ≤ (m', j)` iff `m < m'`, or `m = m'` and `i ≤ j`. So `L(M; k, κ)` is `M` with each element `m` replaced by the
  product of the chains with `k_μ(m) + 1` elements.
* `exists_iso`: so a poset `L` with maps `g : L → M` and `idx` that describe its order in this way and take all values
  is isomorphic to `L(M; k, κ)`. In the examples such maps are given explicitly.
-/

namespace FinInv
namespace Ex

open ISP

/-- Gap data for a given `k`. -/
theorem exists_kappa (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (Λ : Finset ℂ) (k : ℂ → M → ℕ) :
    ∃ κ, IsGapData { M := M, Λ := Λ, k := k, κ := κ } := by
  classical
  refine ⟨fun μ m m' => if m < m' then k μ m else 0, fun μ _ => ⟨fun m => ite_eq_right (lt_irrefl m), fun m m' h => ?_,
    fun m m' m'' h h' => ?_⟩⟩
  · change k μ m - k μ m' ≤ (if m < m' then k μ m else 0) ∧ (if m < m' then k μ m else 0) ≤ k μ m
    rw [ite_eq_left h]
    omega
  · change (if m < m'' then k μ m else 0) = min (k μ m) ((if m < m' then k μ m else 0) + if m' < m'' then k μ m' else 0)
    rw [ite_eq_left h, ite_eq_left h', ite_eq_left (h.trans h')]
    omega

variable {D : GapData}

/-- The order of `L(M; k, κ)` if no two comparable elements have positive `k`. -/
theorem gLE_repl (hD : IsGapData D) (hk : ∀ μ ∈ D.Λ, ∀ m m' : D.M, m < m' → D.k μ m = 0 ∨ D.k μ m' = 0) (u v : GLat D) :
    gLE D u v ↔ u.val.1 < v.val.1 ∨ (u.val.1 = v.val.1 ∧ ∀ μ, u.val.2 μ ≤ v.val.2 μ) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, fun μ => ?_⟩
      have h3 := h2 μ
      rwa [h, (hD μ.1 μ.2).1, zero_add] at h3
  · rintro (h | ⟨h, h2⟩)
    · refine ⟨h.le, fun μ => ?_⟩
      have h3 := ((hD μ.1 μ.2).2.1 _ _ h).1
      have h4 := u.prop μ
      rcases hk μ.1 μ.2 _ _ h with h5 | h5 <;> omega
    · exact ⟨h.le, fun μ => (h2 μ).trans (Nat.le_add_left _ _)⟩

/-- A description of `L(M; k, κ)` if no two comparable elements have positive `k`. -/
theorem exists_iso (hD : IsGapData D) (hk : ∀ μ ∈ D.Λ, ∀ m m' : D.M, m < m' → D.k μ m = 0 ∨ D.k μ m' = 0) {L : Type}
    [PartialOrder L] (g : L → D.M) (idx : L → ℂ → ℕ) (hidx : ∀ x, ∀ μ ∈ D.Λ, idx x μ ≤ D.k μ (g x))
    (hord : ∀ x y, x ≤ y ↔ g x < g y ∨ (g x = g y ∧ ∀ μ ∈ D.Λ, idx x μ ≤ idx y μ))
    (hsurj : ∀ (m : D.M) (i : ℂ → ℕ), (∀ μ ∈ D.Λ, i μ ≤ D.k μ m) → ∃ x, g x = m ∧ ∀ μ ∈ D.Λ, idx x μ = i μ) :
    ∃ e : L ≃o GLat D, ∀ x, (e x).val.1 = g x ∧ ∀ μ : D.Λ, (e x).val.2 μ = idx x μ.1 := by
  classical
  let f : L → GLat D := fun x => ⟨(g x, fun μ => idx x μ.1), fun μ => hidx x μ.1 μ.2⟩
  have hf : ∀ x y, gLE D (f x) (f y) ↔ x ≤ y := fun x y => by
    rw [gLE_repl hD hk, hord]
    exact or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h μ hμ => h ⟨μ, hμ⟩, fun h μ => h μ.1 μ.2⟩)
  have hinj : Function.Injective f := fun x y h =>
    le_antisymm ((hf x y).1 (by rw [h]; exact Struct.gLE_refl _)) ((hf y x).1 (by rw [h]; exact Struct.gLE_refl _))
  have hs : Function.Surjective f := fun u => by
    obtain ⟨x, h1, h2⟩ := hsurj u.val.1 (fun μ => if h : μ ∈ D.Λ then u.val.2 ⟨μ, h⟩ else 0) fun μ hμ => by
      rw [dite_eq_left_of_eq_true (eq_true hμ)]
      exact u.prop ⟨μ, hμ⟩
    refine ⟨x, Subtype.ext (Prod.ext h1 (funext fun μ => ?_))⟩
    change idx x μ.1 = u.val.2 μ
    rw [h2 μ.1 μ.2, dite_eq_left_of_eq_true (eq_true μ.2)]
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hs⟩, map_rel_iff' := fun {x y} => hf x y },
    fun x => ⟨rfl, fun _ => rfl⟩⟩

/-- `v` arises from `u` by adding `1` at the coordinate `μ ∈ Λ`. -/
def GStep' (u v : GLat D) (μ : ℂ) (h : μ ∈ D.Λ) : Prop :=
  u.val.1 = v.val.1 ∧ v.val.2 ⟨μ, h⟩ = u.val.2 ⟨μ, h⟩ + 1 ∧ ∀ ν : D.Λ, ν ≠ ⟨μ, h⟩ → v.val.2 ν = u.val.2 ν

/-! ### Example 3.2 -/

theorem m3_hk (Λ : Finset ℂ) (κ : ℂ → M3 → M3 → ℕ) : ∀ μ ∈ (m3Data Λ κ).Λ, ∀ m m' : (m3Data Λ κ).M, m < m' →
    (m3Data Λ κ).k μ m = 0 ∨ (m3Data Λ κ).k μ m' = 0 := by
  intro μ _ (m : M3) (m' : M3) h
  change (if m = M3.p then 1 else 0) = 0 ∨ (if m' = M3.p then 1 else 0) = 0
  by_cases h1 : m = M3.p
  · right
    rw [ite_eq_right fun h2 : m' = M3.p => h.ne (h1.trans h2.symm)]
  · left
    rw [ite_eq_right h1]

/-- The first coordinate for `M3x`. -/
def xg (x : M3x) : M3 := (Gap.m3F x).1

/-- The second coordinate for `M3x`. -/
def xi (x : M3x) : ℕ := (Gap.m3F x).2

theorem xg_ord : ∀ x y : M3x, M3x.le' x y = true ↔ (M3.le' (xg x) (xg y) = true ∧ xg x ≠ xg y) ∨
    (xg x = xg y ∧ xi x ≤ xi y) := by decide

theorem xi_le : ∀ x : M3x, xi x ≤ if xg x = M3.p then 1 else 0 := by decide

theorem xg_surj : ∀ (m : M3) (i : Fin 2), (i : ℕ) ≤ (if m = M3.p then 1 else 0) → ∃ x, xg x = m ∧ xi x = i := by decide

theorem xg_step : ∀ x y : M3x, (xg x = xg y ∧ xi y = xi x + 1) ↔ x = M3x.p0 ∧ y = M3x.p1 := by decide

theorem m3_lt_iff (x y : M3) : x < y ↔ M3.le' x y = true ∧ x ≠ y := lt_iff_le_and_ne

theorem ex_M3_one : stmt_ex_M3_one := by
  intro μ
  refine ⟨exists_kappa M3 {μ} _, fun κ hD => ⟨?_, ?_⟩⟩
  · have hlt : M3.p < (⊤ : M3) := by
      rw [m3_lt_iff]
      decide
    have h := (hD μ (Finset.mem_singleton_self μ)).2.1 M3.p ⊤ hlt
    have h1 : (m3Data {μ} κ).k μ M3.p = 1 := rfl
    have h2 : (m3Data {μ} κ).k μ ⊤ = 0 := rfl
    have h3 : (m3Data {μ} κ).κ μ M3.p ⊤ = κ μ M3.p ⊤ := rfl
    rw [h1, h2, h3] at h
    omega
  · obtain ⟨e, he⟩ := exists_iso hD (m3_hk {μ} κ) (L := M3x) xg (fun x _ => xi x) (fun x _ _ => xi_le x)
      (fun x y => by
        refine (xg_ord x y).trans (or_congr (m3_lt_iff _ _).symm (and_congr Iff.rfl ?_))
        exact ⟨fun h _ _ => h, fun h => h μ (Finset.mem_singleton_self μ)⟩)
      (fun (m : M3) i hi => by
        have h1 : i μ ≤ if m = M3.p then 1 else 0 := hi μ (Finset.mem_singleton_self μ)
        have h2 : i μ < 2 := lt_of_le_of_lt h1 (by split_ifs <;> omega)
        obtain ⟨x, hx1, hx2⟩ := xg_surj m ⟨i μ, h2⟩ h1
        refine ⟨x, hx1, fun ν hν => ?_⟩
        rw [Finset.mem_singleton.1 hν]
        exact hx2)
    refine ⟨e, fun x y _ ν => ?_⟩
    unfold m3xLab
    constructor
    · intro h
      by_cases h1 : x = M3x.p0 ∧ y = M3x.p1
      swap
      · rw [ite_eq_right h1] at h
        exact absurd h WithTop.top_ne_coe
      rw [ite_eq_left h1] at h
      have hν : μ = ν := WithTop.coe_inj.1 h
      subst hν
      obtain ⟨h2, h3⟩ := (xg_step x y).2 h1
      refine ⟨Finset.mem_singleton_self μ, ?_, ?_, fun ν' hν' => ?_⟩
      · rw [(he x).1, (he y).1, h2]
      · rw [(he x).2, (he y).2, h3]
      · exact absurd (Subtype.ext (Finset.mem_singleton.1 ν'.2)) hν'
    · rintro ⟨h1, h2, h3, -⟩
      rw [(he x).1, (he y).1] at h2
      rw [(he x).2, (he y).2] at h3
      rw [ite_eq_left ((xg_step x y).1 ⟨h2, h3⟩), Finset.mem_singleton.1 h1]

/-- The first coordinate for `M3y`. -/
def yg : M3y → M3
  | .bot => .bot
  | .s00 => .p
  | .s10 => .p
  | .s01 => .p
  | .s11 => .p
  | .q => .q
  | .r => .r
  | .top => .top

/-- The coordinate at `μ` for `M3y`. -/
def y1 (x : M3y) : ℕ := if x = .s10 ∨ x = .s11 then 1 else 0

/-- The coordinate at `ν` for `M3y`. -/
def y2 (x : M3y) : ℕ := if x = .s01 ∨ x = .s11 then 1 else 0

theorem yg_ord : ∀ x y : M3y, M3y.le' x y = true ↔ (M3.le' (yg x) (yg y) = true ∧ yg x ≠ yg y) ∨
    (yg x = yg y ∧ y1 x ≤ y1 y ∧ y2 x ≤ y2 y) := by decide

theorem y_le : ∀ x : M3y, (y1 x ≤ if yg x = M3.p then 1 else 0) ∧ y2 x ≤ if yg x = M3.p then 1 else 0 := by decide

theorem yg_surj : ∀ (m : M3) (i j : Fin 2), (i : ℕ) ≤ (if m = M3.p then 1 else 0) →
    (j : ℕ) ≤ (if m = M3.p then 1 else 0) → ∃ x, yg x = m ∧ y1 x = i ∧ y2 x = j := by decide

theorem y_step1 : ∀ x y : M3y, (yg x = yg y ∧ y1 y = y1 x + 1 ∧ y2 y = y2 x) ↔
    (x = M3y.s00 ∧ y = M3y.s10) ∨ (x = M3y.s01 ∧ y = M3y.s11) := by decide

theorem y_step2 : ∀ x y : M3y, (yg x = yg y ∧ y2 y = y2 x + 1 ∧ y1 y = y1 x) ↔
    (x = M3y.s00 ∧ y = M3y.s01) ∨ (x = M3y.s10 ∧ y = M3y.s11) := by decide

theorem y_disj : ∀ x y : M3y, (x = M3y.s00 ∧ y = M3y.s01) ∨ (x = M3y.s10 ∧ y = M3y.s11) →
    ¬ ((x = M3y.s00 ∧ y = M3y.s10) ∨ (x = M3y.s01 ∧ y = M3y.s11)) := by decide

theorem ex_M3_two : stmt_ex_M3_two := by
  intro μ ν hμν
  refine ⟨exists_kappa M3 _ _, fun κ hD => ?_⟩
  set Λ : Finset ℂ := {μ, ν} with hΛ
  have hμ : μ ∈ Λ := by simp [hΛ]
  have hν : ν ∈ Λ := by simp [hΛ]
  have hall : ∀ ξ ∈ Λ, ξ = μ ∨ ξ = ν := fun ξ h => by simpa [hΛ] using h
  let idx : M3y → ℂ → ℕ := fun x ξ => if ξ = μ then y1 x else y2 x
  have i1 : ∀ x, idx x μ = y1 x := fun x => ite_eq_left rfl
  have i2 : ∀ x, idx x ν = y2 x := fun x => ite_eq_right hμν.symm
  obtain ⟨e, he⟩ := exists_iso hD (m3_hk Λ κ) (L := M3y) yg idx
    (fun x ξ hξ => by
      rcases hall ξ hξ with rfl | rfl
      · rw [i1]
        exact (y_le x).1
      · rw [i2]
        exact (y_le x).2)
    (fun x y => by
      refine (yg_ord x y).trans (or_congr (m3_lt_iff _ _).symm (and_congr Iff.rfl ⟨fun h ξ hξ => ?_, fun h => ?_⟩))
      · rcases hall ξ hξ with rfl | rfl
        · rw [i1, i1]
          exact h.1
        · rw [i2, i2]
          exact h.2
      · have h1 := h μ hμ
        have h2 := h ν hν
        rw [i1, i1] at h1
        rw [i2, i2] at h2
        exact ⟨h1, h2⟩)
    (fun (m : M3) i hi => by
      have h1 : i μ ≤ if m = M3.p then 1 else 0 := hi μ hμ
      have h2 : i ν ≤ if m = M3.p then 1 else 0 := hi ν hν
      have h3 : i μ < 2 := lt_of_le_of_lt h1 (by split_ifs <;> omega)
      have h4 : i ν < 2 := lt_of_le_of_lt h2 (by split_ifs <;> omega)
      obtain ⟨x, hx1, hx2, hx3⟩ := yg_surj m ⟨i μ, h3⟩ ⟨i ν, h4⟩ h1 h2
      refine ⟨x, hx1, fun ξ hξ => ?_⟩
      rcases hall ξ hξ with rfl | rfl
      · rw [i1]
        exact hx2
      · rw [i2]
        exact hx3)
  -- the steps at `μ` and at `ν`
  have s1 : ∀ x y, GStep' (e x) (e y) μ hμ ↔ (x = M3y.s00 ∧ y = M3y.s10) ∨ (x = M3y.s01 ∧ y = M3y.s11) := fun x y => by
    rw [← y_step1]
    unfold GStep'
    rw [(he x).1, (he y).1, (he x).2, (he y).2]
    refine and_congr Iff.rfl (and_congr (by rw [i1, i1]) ⟨fun h => ?_, fun h ξ hξ => ?_⟩)
    · have h1 := h ⟨ν, hν⟩ fun h => hμν (congrArg Subtype.val h).symm
      rwa [(he x).2, (he y).2, i2, i2] at h1
    · have h2 : ξ.1 = ν := (hall ξ.1 ξ.2).resolve_left fun h => hξ (Subtype.ext h)
      rw [(he x).2, (he y).2, h2, i2, i2, h]
  have s2 : ∀ x y, GStep' (e x) (e y) ν hν ↔ (x = M3y.s00 ∧ y = M3y.s01) ∨ (x = M3y.s10 ∧ y = M3y.s11) := fun x y => by
    rw [← y_step2]
    unfold GStep'
    rw [(he x).1, (he y).1, (he x).2, (he y).2]
    refine and_congr Iff.rfl (and_congr (by rw [i2, i2]) ⟨fun h => ?_, fun h ξ hξ => ?_⟩)
    · have h1 := h ⟨μ, hμ⟩ fun h => hμν (congrArg Subtype.val h)
      rwa [(he x).2, (he y).2, i1, i1] at h1
    · have h2 : ξ.1 = μ := (hall ξ.1 ξ.2).resolve_right fun h => hξ (Subtype.ext h)
      rw [(he x).2, (he y).2, h2, i1, i1, h]
  refine ⟨e, fun x y _ ξ => ?_⟩
  unfold m3yLab
  constructor
  · intro h
    split_ifs at h with h1 h2
    · have hξ : μ = ξ := WithTop.coe_inj.1 h
      subst hξ
      exact ⟨hμ, (s1 x y).2 h1⟩
    · have hξ : ν = ξ := WithTop.coe_inj.1 h
      subst hξ
      exact ⟨hν, (s2 x y).2 h2⟩
    · exact absurd h WithTop.top_ne_coe
  · rintro ⟨h1, h2⟩
    rcases hall ξ h1 with rfl | rfl
    · rw [ite_eq_left ((s1 x y).1 h2)]
    · have h3 := (s2 x y).1 h2
      rw [ite_eq_right (y_disj x y h3), ite_eq_left h3]

/-! ### The last sentence of Example 3.3 -/

theorem sq_hk (μ : ℂ) (n : ℕ) (κ : ℂ → Bool × Bool → Bool × Bool → ℕ) : ∀ ν ∈ (sqData μ n κ).Λ,
    ∀ m m' : (sqData μ n κ).M, m < m' → (sqData μ n κ).k ν m = 0 ∨ (sqData μ n κ).k ν m' = 0 := by
  intro ν _ (m : Bool × Bool) (m' : Bool × Bool) h
  change (if m = (true, false) then n else 0) = 0 ∨ (if m' = (true, false) then n else 0) = 0
  by_cases h1 : m = (true, false)
  · right
    rw [ite_eq_right fun h2 : m' = (true, false) => h.ne (h1.trans h2.symm)]
  · left
    rw [ite_eq_right h1]

theorem ex_pentagon_last : stmt_ex_pentagon_last := by
  classical
  intro μ n _
  refine ⟨exists_kappa (Bool × Bool) {μ} _, fun κ hD L _ _ b a t hP hA ht => ?_⟩
  have hmono := hP.2.1
  have hinc := hP.2.2.1
  have hcases := hP.2.2.2
  have hba := pent_bot_lt_a hP
  have hat := pent_a_lt_top hP
  have hb0 := pent_bot_lt_b hP
  have hb1 := pent_b_lt_top hP
  have hab := pent_a_ne_b hP
  -- the coordinates
  let g : L → Bool × Bool := fun x => if x = ⊥ then (false, false) else if x = ⊤ then (true, true) else
    if x = b then (false, true) else (true, false)
  let idx : L → ℕ := fun x => if h : ∃ j, x = a j then (h.choose : ℕ) else 0
  have g0 : g ⊥ = (false, false) := ite_eq_left rfl
  have g1 : g ⊤ = (true, true) := by
    change (if (⊤ : L) = ⊥ then _ else _) = _
    rw [ite_eq_right (hb0.trans hb1).ne', ite_eq_left rfl]
  have g2 : g b = (false, true) := by
    change (if b = ⊥ then _ else _) = _
    rw [ite_eq_right hb0.ne', ite_eq_right hb1.ne, ite_eq_left rfl]
  have g3 : ∀ j, g (a j) = (true, false) := fun j => by
    change (if a j = ⊥ then _ else _) = _
    rw [ite_eq_right (hba j).ne', ite_eq_right (hat j).ne, ite_eq_right (hab j)]
  have x3 : ∀ j, idx (a j) = j := fun j => by
    have h : ∃ i, a j = a i := ⟨j, rfl⟩
    change (if h : ∃ i, a j = a i then (h.choose : ℕ) else 0) = _
    rw [dite_eq_left_of_eq_true (eq_true h), ← hmono.injective h.choose_spec]
  have x0 : ∀ x, (∀ j, x ≠ a j) → idx x = 0 := fun x hx => by
    change (if h : ∃ i, x = a i then (h.choose : ℕ) else 0) = _
    rw [dite_eq_right_of_eq_false (eq_false fun ⟨j, hj⟩ => hx j hj)]
  have xbot : idx ⊥ = 0 := x0 _ fun j => (hba j).ne
  have xtop : idx ⊤ = 0 := x0 _ fun j => (hat j).ne'
  have xb : idx b = 0 := x0 _ fun j => (hab j).symm
  have hμ : μ ∈ (sqData μ n κ).Λ := Finset.mem_singleton_self μ
  have hord : ∀ x y : L, x ≤ y ↔ g x < g y ∨ (g x = g y ∧ idx x ≤ idx y) := by
    intro x y
    rcases hcases x with rfl | rfl | rfl | ⟨i, rfl⟩ <;> rcases hcases y with rfl | rfl | rfl | ⟨j, rfl⟩
    · simp
    · simp [g0, g1]
    · simp [g0, g2]
    · simp [g0, g3]
    · simp [g0, g1, (hb0.trans hb1).ne']
    · simp
    · simp [g1, g2, hb1.ne]
    · simp [g1, g3, (hat j).ne]
    · simp [g0, g2, hb0.ne']
    · simp [g1, g2]
    · simp
    · simp [g2, g3, (hinc j).1]
    · simp [g0, g3, (hba i).ne']
    · simp [g1, g3]
    · simp [g2, g3, (hinc i).2]
    · simp [g3, x3, hmono.le_iff_le]
  obtain ⟨e, he⟩ := exists_iso hD (sq_hk μ n κ) (L := L) g (fun x _ => idx x)
    (fun x ν _ => by
      change idx x ≤ if g x = (true, false) then n else 0
      rcases hcases x with rfl | rfl | rfl | ⟨i, rfl⟩
      · rw [xbot]
        exact Nat.zero_le _
      · rw [xtop]
        exact Nat.zero_le _
      · rw [xb]
        exact Nat.zero_le _
      · rw [x3, g3, ite_eq_left rfl]
        exact Nat.le_of_lt_succ i.2)
    (fun x y => (hord x y).trans (or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h _ _ => h, fun h => h μ hμ⟩)))
    (fun (m : Bool × Bool) i hi => by
      have h1 : i μ ≤ if m = (true, false) then n else 0 := hi μ hμ
      have key : ∀ x, g x = m → idx x = i μ → ∃ x, g x = m ∧ ∀ ν ∈ (sqData μ n κ).Λ, idx x = i ν := fun x h2 h3 =>
        ⟨x, h2, fun ν hν => by rw [Finset.mem_singleton.1 hν, h3]⟩
      rcases m with ⟨_ | _, _ | _⟩
      · exact key ⊥ g0 (by rw [xbot]; exact (show i μ = 0 by simpa using h1).symm)
      · exact key b g2 (by rw [xb]; exact (show i μ = 0 by simpa using h1).symm)
      · have h2 : i μ ≤ n := by simpa using h1
        exact key (a ⟨i μ, Nat.lt_succ_of_le h2⟩) (g3 _) (x3 _)
      · exact key ⊤ g1 (by rw [xtop]; exact (show i μ = 0 by simpa using h1).symm))
  have hinf := pent_inf_covers hP hA
  refine ⟨e, fun x y hxy ν => ?_⟩
  constructor
  · intro h
    obtain ⟨j, rfl, rfl⟩ := pent_mu_chain hP hinf ⟨hxy, h⟩
    rw [ht j] at h
    have hν : μ = ν := WithTop.coe_inj.1 h
    subst hν
    refine ⟨hμ, ?_, ?_, fun ν' hν' => ?_⟩
    · rw [(he _).1, (he _).1, g3, g3]
    · rw [(he _).2, (he _).2, x3, x3]
      rfl
    · exact absurd (Subtype.ext (Finset.mem_singleton.1 ν'.2)) hν'
  · rintro ⟨h1, h2, h3, -⟩
    rw [(he x).1, (he y).1] at h2
    replace h2 : (g x : Bool × Bool) = g y := h2
    rw [(he x).2, (he y).2] at h3
    have hν : ν = μ := Finset.mem_singleton.1 h1
    subst hν
    obtain ⟨j, rfl⟩ : ∃ j, y = a j := by
      by_contra hcon
      push Not at hcon
      rw [x0 y hcon] at h3
      omega
    rw [g3] at h2
    obtain ⟨i, rfl⟩ : ∃ i, x = a i := by
      rcases hcases x with rfl | rfl | rfl | h
      · rw [g0] at h2
        exact absurd h2 (by decide)
      · rw [g1] at h2
        exact absurd h2 (by decide)
      · rw [g2] at h2
        exact absurd h2 (by decide)
      · exact h
    rw [x3, x3] at h3
    have hi : (i : ℕ) < n := by have := j.2; omega
    have e1 : i = (⟨i, hi⟩ : Fin n).castSucc := rfl
    have e2 : j = (⟨i, hi⟩ : Fin n).succ := Fin.ext h3
    rw [e1, e2]
    exact ht ⟨i, hi⟩

end Ex

/-- **Example 3.2**, first part. -/
theorem ex_M3_one : stmt_ex_M3_one := Ex.ex_M3_one

/-- **Example 3.2**, second part. -/
theorem ex_M3_two : stmt_ex_M3_two := Ex.ex_M3_two

/-- **Example 3.3**, last sentence. -/
theorem ex_pentagon_last : stmt_ex_pentagon_last := Ex.ex_pentagon_last

end FinInv
