import FinInv.SpecEx
import ISP.SpecGapEx

/-!
# Lean statements: Example 3.2, and the last sentence of Example 3.3 (no proofs)

Paper: T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), Section 3.

* `stmt_ex_M3_one`, `stmt_ex_M3_two`: **Example 3.2** (`ex:M3`). Let `M = M₃` be the lattice with three atoms `a, b, c`.
  * `Λ = {μ}`, `k_μ(a) = 1` and `k_μ = 0` otherwise: then `κ_μ(a, 1) = 1`, and `L(M; k_μ, κ_μ)` is `M₃` with the atom
    `a` replaced by a `μ`-cover `a₀ ⋖ a₁`; the other covers have the label `∞`.
  * `Λ = {μ, ν}`, `μ ≠ ν`, `k_μ(a) = k_ν(a) = 1` and all other values `0`: then `a` is replaced by the four-element
    lattice `2²`, whose covers have the labels `μ` and `ν`.
* `stmt_ex_pentagon_last`: the last sentence of **Example 3.3** (`ex:pentagon`): the labelling in which all covers
  `a_{j-1} ⋖ a_j` have the label `μ` is obtained from `M = 2²` with `k_μ(a) = n` at one atom `a` and `k_μ = 0`
  otherwise.

Encoding choices (in addition to `FinInv/Spec.lean` and `FinInv/SpecEx.lean`).
* `M₃` is `ISP.M3` with the atoms `p, q, r`; the atom `a` is `p`. `M₃` with `p` replaced by a chain `p₀ < p₁` is
  `ISP.M3x`, and `M₃` with `p` replaced by `2²` is `M3y` below, with `s₀₀ < s₁₀, s₀₁ < s₁₁` in place of `p`. The
  labellings are `m3xLab μ` and `m3yLab μ ν`.
* The examples give the function `k` only; `κ` is determined by it on the pairs `m < m'`, which are the only ones
  used. So the statements say that there is `κ` such that
  `(k, κ)` are gap data, and that for every such `κ` the labelled lattice `L(M; k, κ)` is the one described.
  "`(L, t) ≅ L(M; …)`" is `IsGLatIso`.
* The lattice `2²` is `Bool × Bool`, and the atom `a` is `(true, false)`. The lattice of Example 3.3 is described by its
  shape (`IsPentChain`). "The labelling in which all covers `a_{j-1} ⋖ a_j` have the label `μ`" is the admissible
  labelling with this property; by the second sentence of the example all other covers have the label `∞`.
-/

namespace FinInv

open ISP

/-- `M₃` with one atom replaced by the lattice `2²` with the elements `s₀₀ < s₁₀, s₀₁ < s₁₁`. -/
inductive M3y : Type
  | bot | s00 | s10 | s01 | s11 | q | r | top
  deriving DecidableEq

namespace M3y

instance : Fintype M3y := Fintype.ofList [bot, s00, s10, s01, s11, q, r, top] (fun x => by cases x <;> decide)

/-- The order of `M3y`. -/
def le' : M3y → M3y → Bool
  | bot, _ => true
  | _, top => true
  | s00, s00 => true
  | s00, s10 => true
  | s00, s01 => true
  | s00, s11 => true
  | s10, s10 => true
  | s10, s11 => true
  | s01, s01 => true
  | s01, s11 => true
  | s11, s11 => true
  | q, q => true
  | r, r => true
  | _, _ => false

/-- Joins of incomparable elements of `M3y`. -/
def supInc : M3y → M3y → M3y
  | s10, s01 => s11
  | s01, s10 => s11
  | _, _ => top

/-- Meets of incomparable elements of `M3y`. -/
def infInc : M3y → M3y → M3y
  | s10, s01 => s00
  | s01, s10 => s00
  | _, _ => bot

/-- The join of `M3y`. -/
def sup' (x y : M3y) : M3y := if le' x y then y else if le' y x then x else supInc x y

/-- The meet of `M3y`. -/
def inf' (x y : M3y) : M3y := if le' x y then x else if le' y x then y else infInc x y

theorem le'_refl : ∀ x, le' x x = true := by decide
theorem le'_trans : ∀ x y z, le' x y = true → le' y z = true → le' x z = true := by decide
theorem le'_antisymm : ∀ x y, le' x y = true → le' y x = true → x = y := by decide
theorem le'_sup_left : ∀ x y, le' x (sup' x y) = true := by decide
theorem le'_sup_right : ∀ x y, le' y (sup' x y) = true := by decide
theorem sup'_le : ∀ x y z, le' x z = true → le' y z = true → le' (sup' x y) z = true := by decide
theorem inf'_le_left : ∀ x y, le' (inf' x y) x = true := by decide
theorem inf'_le_right : ∀ x y, le' (inf' x y) y = true := by decide
theorem le'_inf : ∀ x y z, le' x y = true → le' x z = true → le' x (inf' y z) = true := by decide
theorem le'_bot : ∀ x, le' bot x = true := by decide
theorem le'_top : ∀ x, le' x top = true := by decide

instance : Lattice M3y where
  le x y := le' x y = true
  le_refl := le'_refl
  le_trans := le'_trans
  le_antisymm := le'_antisymm
  sup := sup'
  le_sup_left := le'_sup_left
  le_sup_right := le'_sup_right
  sup_le := sup'_le
  inf := inf'
  inf_le_left := inf'_le_left
  inf_le_right := inf'_le_right
  le_inf := le'_inf

instance : BoundedOrder M3y where
  bot := bot
  bot_le := le'_bot
  top := top
  le_top := le'_top

end M3y

/-- The labelling of `M3x` with the label `μ` on `p₀ ⋖ p₁` and `∞` on all other covers. -/
def m3xLab (μ : ℂ) (x y : M3x) : WithTop ℂ :=
  if x = M3x.p0 ∧ y = M3x.p1 then (μ : WithTop ℂ) else ⊤

/-- The labelling of `M3y` with the label `μ` on `s₀₀ ⋖ s₁₀` and `s₀₁ ⋖ s₁₁`, the label `ν` on `s₀₀ ⋖ s₀₁` and `s₁₀ ⋖
s₁₁`, and `∞` on all other covers. -/
def m3yLab (μ ν : ℂ) (x y : M3y) : WithTop ℂ :=
  if (x = M3y.s00 ∧ y = M3y.s10) ∨ (x = M3y.s01 ∧ y = M3y.s11) then (μ : WithTop ℂ)
  else if (x = M3y.s00 ∧ y = M3y.s01) ∨ (x = M3y.s10 ∧ y = M3y.s11) then (ν : WithTop ℂ) else ⊤

/-- Data on `M₃` for the labels in `Λ`, with `k_μ(p) = 1` and `k_μ = 0` otherwise, for all `μ`. -/
def m3Data (Λ : Finset ℂ) (κ : ℂ → M3 → M3 → ℕ) : GapData where
  M := M3
  Λ := Λ
  k := fun _ m => if m = M3.p then 1 else 0
  κ := κ

/-- Data on `2²` for one label, with `k_μ(a) = n` at the atom `a = (true, false)` and `k_μ = 0` otherwise. -/
noncomputable def sqData (μ : ℂ) (n : ℕ) (κ : ℂ → Bool × Bool → Bool × Bool → ℕ) : GapData where
  M := Bool × Bool
  Λ := {μ}
  k := fun _ m => if m = (true, false) then n else 0
  κ := κ

/-- **Example 3.2** (`ex:M3`), first part: one label. -/
def stmt_ex_M3_one : Prop :=
  ∀ μ : ℂ, (∃ κ, IsGapData (m3Data {μ} κ)) ∧
    ∀ κ, IsGapData (m3Data {μ} κ) → κ μ M3.p ⊤ = 1 ∧
      ∃ e : M3x ≃o GLat (m3Data {μ} κ), IsGLatIso M3x (m3xLab μ) (m3Data {μ} κ) e

open Classical in
/-- **Example 3.2** (`ex:M3`), second part: two labels. -/
def stmt_ex_M3_two : Prop :=
  ∀ μ ν : ℂ, μ ≠ ν → (∃ κ, IsGapData (m3Data {μ, ν} κ)) ∧
    ∀ κ, IsGapData (m3Data {μ, ν} κ) →
      ∃ e : M3y ≃o GLat (m3Data {μ, ν} κ), IsGLatIso M3y (m3yLab μ ν) (m3Data {μ, ν} κ) e

/-- **Example 3.3** (`ex:pentagon`), last sentence. -/
def stmt_ex_pentagon_last : Prop :=
  ∀ (μ : ℂ) (n : ℕ), 1 ≤ n → (∃ κ, IsGapData (sqData μ n κ)) ∧
    ∀ κ, IsGapData (sqData μ n κ) →
      ∀ (L : Type) [Lattice L] [BoundedOrder L] (b : L) (a : Fin (n + 1) → L) (t : L → L → WithTop ℂ),
        IsPentChain L n b a → Admissible L t → (∀ j : Fin n, t (a j.castSucc) (a j.succ) = (μ : WithTop ℂ)) →
          ∃ e : L ≃o GLat (sqData μ n κ), IsGLatIso L t (sqData μ n κ) e

end FinInv
