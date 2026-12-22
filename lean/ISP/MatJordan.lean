import ISP.MatLin

/-!
# The model operator `⊕_i J_{n_i}(i)`

On `JX n = ⊕_{i < r} ℂ^{n_i}` the operator `jordanOp n` acts on the block `i` by
`(f x)_j = i x_j + x_{j+1}` (a Jordan block with eigenvalue `i`). Its lattice of invariant
subspaces is `∏_i Fin (n i + 1)` (`ISP.Mat.jordanIso`).
-/

namespace ISP

namespace Mat

open Module Module.End

section Jordan

variable {r : ℕ} (n : Fin r → ℕ)

/-- The model space `⊕_i ℂ^{n_i}`. -/
abbrev JX : Type := (i : Fin r) → (Fin (n i) → ℂ)

/-- The eigenvalue of the `i`-th block. -/
noncomputable def lam (i : Fin r) : ℂ := ((i : ℕ) : ℂ)

lemma lam_injective : Function.Injective (lam (r := r)) := by
  intro i j h
  have h' : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := h
  exact Fin.ext (by exact_mod_cast h')

/-- `⊕_i J_{n_i}(i)`: on the block `i`, `(f x)_j = i x_j + x_{j+1}` (with `x_{n_i} = 0`). -/
noncomputable def jordanOp : End ℂ (JX n) where
  toFun x i j := lam i * x i j + (if h : (j : ℕ) + 1 < n i then x i ⟨(j : ℕ) + 1, h⟩ else 0)
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma jordanOp_apply (x : JX n) (i : Fin r) (j : Fin (n i)) :
    jordanOp n x i j =
      lam i * x i j + (if h : (j : ℕ) + 1 < n i then x i ⟨(j : ℕ) + 1, h⟩ else 0) :=
  rfl

lemma jordan_sub_apply (i : Fin r) (x : JX n) (l : Fin r) (j : Fin (n l)) :
    ((jordanOp n - lam i • (1 : End ℂ (JX n))) x) l j =
      (lam l - lam i) * x l j + (if h : (j : ℕ) + 1 < n l then x l ⟨(j : ℕ) + 1, h⟩ else 0) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, jordanOp_apply]
  ring

/-- `(f - i)^k` kills the vectors supported on the first `k` coordinates of the block `i`. -/
lemma pow_sub_apply_eq_zero (i : Fin r) : ∀ k : ℕ, ∀ x : JX n, (∀ l, l ≠ i → x l = 0) →
    (∀ j : Fin (n i), k ≤ (j : ℕ) → x i j = 0) →
    ((jordanOp n - lam i • (1 : End ℂ (JX n))) ^ k) x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x h1 h2
    rw [pow_zero, Module.End.one_apply]
    funext l j
    by_cases hl : l = i
    · subst hl
      exact h2 j (Nat.zero_le _)
    · simp [h1 l hl]
  | succ k ih =>
    intro x h1 h2
    rw [pow_succ, Module.End.mul_apply]
    apply ih
    · intro l hl
      funext j
      rw [jordan_sub_apply, h1 l hl]
      simp
    · intro j hj
      rw [jordan_sub_apply, sub_self, zero_mul, zero_add]
      by_cases h : (j : ℕ) + 1 < n i
      · rw [dite_eq_left h]
        exact h2 ⟨(j : ℕ) + 1, h⟩ (by show k + 1 ≤ (j : ℕ) + 1; omega)
      · rw [dite_eq_right h]

/-- The `i`-th block `ℂ^{n_i} ⊆ ⊕_l ℂ^{n_l}`. -/
abbrev W (i : Fin r) : Submodule ℂ (JX n) :=
  LinearMap.range (LinearMap.single ℂ (fun l : Fin r => Fin (n l) → ℂ) i)

lemma W_le (i : Fin r) : W n i ≤ (jordanOp n).maxGenEigenspace (lam i) := by
  rintro _ ⟨y, rfl⟩
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨n i, pow_sub_apply_eq_zero n i (n i) _ ?_ ?_⟩
  · intro l hl
    rw [LinearMap.single_apply]
    exact Pi.single_eq_of_ne (M := fun l : Fin r => Fin (n l) → ℂ) hl y
  · intro j hj
    exact absurd j.2 (not_lt.mpr hj)

lemma iSup_W : ⨆ i, W n i = ⊤ := LinearMap.iSup_range_single _ _

lemma finrank_W (i : Fin r) : finrank ℂ (W n i) = n i := by
  have hinj : Function.Injective (LinearMap.single ℂ (fun l : Fin r => Fin (n l) → ℂ) i) := by
    intro a b h
    have := congrFun h i
    simpa using this
  rw [LinearMap.finrank_range_of_inj hinj]
  exact Module.finrank_fin_fun ℂ

lemma maxGen_jordan (i : Fin r) : (jordanOp n).maxGenEigenspace (lam i) = W n i := by
  have h := iSup_inf_eq (jordanOp n) lam lam_injective (W n) (W_le n) i
  rwa [iSup_W, top_inf_eq] at h

lemma geo_jordan (i : Fin r) : finrank ℂ ((jordanOp n).eigenspace (lam i)) ≤ 1 := by
  have hV := maxGen_jordan n i
  have hE : ∀ x ∈ (jordanOp n).eigenspace (lam i), (∀ l, l ≠ i → x l = 0) ∧
      ∀ (m : ℕ) (h : m + 1 < n i), x i ⟨m + 1, h⟩ = 0 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hxW : x ∈ W n i := hV ▸ Module.End.eigenspace_le_maxGenEigenspace hx
      obtain ⟨y, rfl⟩ := hxW
      intro l hl
      rw [LinearMap.single_apply]
      exact Pi.single_eq_of_ne (M := fun l : Fin r => Fin (n l) → ℂ) hl y
    · intro m h
      have hfx := congrFun (congrFun (Module.End.mem_eigenspace_iff.mp hx) i) ⟨m, by omega⟩
      simpa [jordanOp_apply, h] using hfx
  by_cases h0 : n i = 0
  · have hbot : (jordanOp n).eigenspace (lam i) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      funext l j
      by_cases hl : l = i
      · subst hl
        exact absurd j.2 (by omega)
      · exact congrFun ((hE x hx).1 l hl) j
    rw [hbot, finrank_bot]
    exact zero_le_one
  · have hpos : 0 < n i := Nat.pos_of_ne_zero h0
    let π : JX n →ₗ[ℂ] ℂ :=
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n i) => ℂ) ⟨0, hpos⟩) ∘ₗ
        (LinearMap.proj (R := ℂ) (φ := fun l : Fin r => Fin (n l) → ℂ) i)
    have hinj : Function.Injective (π.domRestrict ((jordanOp n).eigenspace (lam i))) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, hx⟩ hπ
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hπ
      have hπ' : x i ⟨0, hpos⟩ = 0 := hπ
      rw [Submodule.mem_bot, Submodule.mk_eq_zero]
      funext l j
      by_cases hl : l = i
      · subst hl
        rcases j with ⟨_ | m, hj⟩
        · exact hπ'
        · exact (hE x hx).2 m hj
      · exact congrFun ((hE x hx).1 l hl) j
    calc finrank ℂ ((jordanOp n).eigenspace (lam i)) ≤ finrank ℂ ℂ :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = 1 := Module.finrank_self ℂ

lemma iSup_maxGen_jordan : ⨆ i : Fin r, (jordanOp n).maxGenEigenspace (lam i) = ⊤ := by
  rw [eq_top_iff, ← iSup_W n]
  exact iSup_mono (W_le n)

/-- The model operator realizes `∏_i Fin (n i + 1)`. -/
noncomputable def jordanIso : ↥(jordanOp n).invtSubmodule ≃o ((i : Fin r) → Fin (n i + 1)) :=
  (gtIso (jordanOp n) lam lam_injective (iSup_maxGen_jordan n) (geo_jordan n)).trans
    (piCongrRightIso fun i => Fin.castOrderIso (by rw [maxGen_jordan n i, finrank_W]))

end Jordan

end Mat

end ISP
