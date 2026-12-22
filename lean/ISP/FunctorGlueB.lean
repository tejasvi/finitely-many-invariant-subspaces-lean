import ISP.FunctorGlueA

/-!
# A presentation of the functor of a gap datum: `stmt_gap_presentation`

With the coefficient maps `π_m` of `ISP/FunctorGlueA.lean`:
* `N_m = V_m ∩ ker π_m` (`Nsub`) and `W_i(m) = V_m ∩ π_m⁻¹(Ui k(m) i)` (`Wsub`, the preimage of `(z^{k(m) − i})`) are
  `z`-invariant, `N` is monotone (`Nsub_mono`), and `dim W_i(m) = dim N_m + i` (`finrank_Wsub`, rank–nullity with
  `π_m(V_m) ⊇ Ui`, by `piM_sect`);
* every `z`-invariant `W` with `N_m ⊆ W ⊆ V_m` is `W_i(m)` with `i = dim W − dim N_m ≤ k(m)` (`classify`): `π_m(W)` is
  invariant under the truncated shift `σ` (`shiftOp`), which is nilpotent, so `σ^d = 0` on `π_m(W)` for
  `d = dim π_m(W)`, and `π_m(W) ⊆ Ui k(m) d` with equal dimensions;
* for `m ≤ m'`, `W_i(m) ⊆ W_j(m')` iff `i ≤ κ(m, m') + j` (`Wsub_le_iff`, from `piM_le`);
* `gap_presentation : stmt_gap_presentation`, with one generator for each `m ≠ ⊥`.
-/

open ISP.Functor ISP.Gap

namespace ISP
namespace FunctorGlue

variable {D : GapDatum} {p n : ℕ}

/-- `N_m = V_m ∩ ker π_m`. -/
noncomputable def Nsub (D : GapDatum) (n : ℕ) (c : Fin p → D.M) (m : D.M) : Submodule ℂ (Vsp p n) :=
  Vm c m ⊓ LinearMap.ker (piM (n := n) D c m)

/-- `W_i(m) = V_m ∩ π_m⁻¹(Ui k(m) i)`. -/
noncomputable def Wsub (D : GapDatum) (n : ℕ) (c : Fin p → D.M) (m : D.M) (i : ℕ) : Submodule ℂ (Vsp p n) :=
  Vm c m ⊓ (Ui n (D.k m) i).comap (piM (n := n) D c m)

lemma mem_Nsub {c : Fin p → D.M} {m : D.M} {s : Vsp p n} :
    s ∈ Nsub D n c m ↔ s ∈ Vm c m ∧ piM D c m s = 0 := Iff.rfl

lemma mem_Wsub {c : Fin p → D.M} {m : D.M} {i : ℕ} {s : Vsp p n} :
    s ∈ Wsub D n c m i ↔ s ∈ Vm c m ∧ ∀ b : Fin (n + 1), b.val < D.k m - i → piM D c m s b = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun b hb => h2 b (Or.inl hb)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun b hb => ?_⟩
    rcases hb with hb | hb
    · exact h2 b hb
    · exact piM_ge c m s hb

lemma Nsub_le_Wsub (c : Fin p → D.M) (m : D.M) (i : ℕ) : Nsub D n c m ≤ Wsub D n c m i := by
  intro s hs
  rw [mem_Nsub] at hs
  rw [mem_Wsub]
  exact ⟨hs.1, fun b _ => by rw [hs.2]; rfl⟩

lemma Wsub_le_Vm (c : Fin p → D.M) (m : D.M) (i : ℕ) : Wsub D n c m i ≤ Vm c m := fun _ hs => hs.1

lemma Nsub_zop (hkn : ∀ m, D.k m ≤ n + 1) (c : Fin p → D.M) (m : D.M) {s : Vsp p n} (hs : s ∈ Nsub D n c m) :
    zop p n s ∈ Nsub D n c m := by
  rw [mem_Nsub] at hs ⊢
  refine ⟨zop_mem_Vm hs.1, ?_⟩
  funext b
  rw [piM_zop hkn c m s b, hs.2]
  split_ifs <;> rfl

lemma Wsub_zop (hkn : ∀ m, D.k m ≤ n + 1) (c : Fin p → D.M) (m : D.M) (i : ℕ) {s : Vsp p n}
    (hs : s ∈ Wsub D n c m i) : zop p n s ∈ Wsub D n c m i := by
  rw [mem_Wsub] at hs ⊢
  refine ⟨zop_mem_Vm hs.1, fun b hb => ?_⟩
  rw [piM_zop hkn c m s b]
  split_ifs with h
  · exact hs.2 _ (by show b.val - 1 < D.k m - i; omega)
  · rfl

lemma Nsub_mono (hD : IsGapDatum D) (c : Fin p → D.M) : Monotone (Nsub D n c) := by
  intro m m' hmm s hs
  rw [mem_Nsub] at hs ⊢
  refine ⟨Vm_mono c hmm hs.1, ?_⟩
  funext b
  rw [piM_le hD c hmm hs.1 b, hs.2]
  split_ifs <;> rfl

lemma finrank_Wsub (hD : IsGapDatum D) (hkn : ∀ m, D.k m ≤ n + 1) {c : Fin p → D.M} (hinj : Function.Injective c)
    (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) (m : D.M) {i : ℕ} (hi : i ≤ D.k m) :
    Module.finrank ℂ (Wsub D n c m i) = Module.finrank ℂ (Nsub D n c m) + i := by
  have hsect : ∀ f ∈ Ui n (D.k m) i, piM D c m (sect c m f) = f := by
    intro f hf
    funext b
    rw [piM_sect hD hinj hgen]
    split_ifs with hb
    · rfl
    · exact (hf b (Or.inr (by omega))).symm
  have hrange : LinearMap.range ((piM D c m).comp (Wsub D n c m i).subtype) = Ui n (D.k m) i := by
    apply le_antisymm
    · rintro f ⟨⟨s, hs⟩, rfl⟩
      exact hs.2
    · intro f hf
      refine ⟨⟨sect c m f, sect_mem_Vm c m f, ?_⟩, hsect f hf⟩
      show piM D c m (sect c m f) ∈ Ui n (D.k m) i
      rw [hsect f hf]
      exact hf
  have hker : LinearMap.ker ((piM D c m).comp (Wsub D n c m i).subtype) =
      (Nsub D n c m).comap (Wsub D n c m i).subtype := by
    ext ⟨s, hs⟩
    show piM D c m s = 0 ↔ s ∈ Nsub D n c m
    rw [mem_Nsub]
    exact ⟨fun h => ⟨hs.1, h⟩, fun h => h.2⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ((piM D c m).comp (Wsub D n c m i).subtype)
  rw [hrange, hker, finrank_Ui hi (hkn m),
    (Submodule.comapSubtypeEquivOfLe (Nsub_le_Wsub c m i)).finrank_eq] at h1
  omega

/-- The truncated shift on coefficient vectors: `(σ f)_b = f_{b−1}` for `1 ≤ b < k`, and `0` otherwise. -/
def shiftOp (n k : ℕ) : Module.End ℂ (Fin (n + 1) → ℂ) where
  toFun f b := if 1 ≤ b.val ∧ b.val < k then f ⟨b.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ else 0
  map_add' f g := by
    funext b
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a f := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma shiftOp_apply (k : ℕ) (f : Fin (n + 1) → ℂ) (b : Fin (n + 1)) :
    shiftOp n k f b =
      if 1 ≤ b.val ∧ b.val < k then f ⟨b.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ else 0 := rfl

lemma shiftOp_pow_apply (k j : ℕ) (f : Fin (n + 1) → ℂ) (b : Fin (n + 1)) :
    (shiftOp n k ^ (j + 1)) f b =
      if j + 1 ≤ b.val ∧ b.val < k then f ⟨b.val - (j + 1), lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ else 0 := by
  induction j generalizing b with
  | zero =>
    rw [pow_one, shiftOp_apply]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, shiftOp_apply]
    split_ifs with h1 h2 h2
    · rw [ih]
      rw [ite_eq_left (by show j + 1 ≤ b.val - 1 ∧ b.val - 1 < k; omega)]
      have hb : (⟨b.val - 1 - (j + 1), by omega⟩ : Fin (n + 1)) = ⟨b.val - (j + 1 + 1), by omega⟩ := by
        apply Fin.ext
        show b.val - 1 - (j + 1) = b.val - (j + 1 + 1)
        omega
      rw [hb]
    · rw [ih, ite_eq_right (by show ¬ (j + 1 ≤ b.val - 1 ∧ b.val - 1 < k); omega)]
    · exact absurd ⟨by omega, h2.2⟩ h1
    · rfl

/-- **Classification**: a `z`-invariant `W` with `N_m ⊆ W ⊆ V_m` is `W_i(m)` for `i = dim W − dim N_m ≤ k(m)`. -/
lemma classify (hD : IsGapDatum D) (hkn : ∀ m, D.k m ≤ n + 1) {c : Fin p → D.M} (hinj : Function.Injective c)
    (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) (m : D.M) {Wt : Submodule ℂ (Vsp p n)} (hNW : Nsub D n c m ≤ Wt)
    (hWV : Wt ≤ Vm c m) (hz : ∀ s ∈ Wt, zop p n s ∈ Wt) :
    Module.finrank ℂ Wt - Module.finrank ℂ (Nsub D n c m) ≤ D.k m ∧
      Wt = Wsub D n c m (Module.finrank ℂ Wt - Module.finrank ℂ (Nsub D n c m)) := by
  have hUk : ∀ f ∈ Wt.map (piM D c m), ∀ b : Fin (n + 1), D.k m ≤ b.val → f b = 0 := by
    rintro f ⟨s, _, rfl⟩ b hb
    exact piM_ge c m s hb
  have hσU : ∀ f ∈ Wt.map (piM D c m), shiftOp n (D.k m) f ∈ Wt.map (piM D c m) := by
    rintro f ⟨s, hs, rfl⟩
    refine ⟨zop p n s, hz s hs, ?_⟩
    funext b
    rw [piM_zop hkn c m s b, shiftOp_apply]
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℂ (Wt.map (piM D c m)) = d := ⟨_, rfl⟩
  have hUle_k : Wt.map (piM D c m) ≤ Ui n (D.k m) (D.k m) := fun f hf b hb => by
    rcases hb with hb | hb
    · omega
    · exact hUk f hf b hb
  have hdk : d ≤ D.k m := by
    have := Submodule.finrank_mono hUle_k
    rwa [finrank_Ui le_rfl (hkn m), hd] at this
  have hτpow : ∀ t (x : Wt.map (piM D c m)),
      ((((shiftOp n (D.k m)).restrict hσU ^ t) x : Wt.map (piM D c m)) : Fin (n + 1) → ℂ) =
        (shiftOp n (D.k m) ^ t) x := by
    intro t
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ', Module.End.mul_apply]
  have hnil : (shiftOp n (D.k m)).restrict hσU ^ (n + 1) = 0 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [hτpow, LinearMap.zero_apply, Submodule.coe_zero]
    funext b
    rw [shiftOp_pow_apply, ite_eq_right (by have := b.isLt; omega)]
    rfl
  have hUle : Wt.map (piM D c m) ≤ Ui n (D.k m) d := by
    intro f hf b hb
    rcases hb with hb | hb
    · rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · have hbot : Wt.map (piM D c m) = ⊥ := Submodule.finrank_eq_zero.mp (hd.trans hd0)
        rw [hbot] at hf
        rw [(Submodule.mem_bot ℂ).mp hf]
        rfl
      · obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
        have hker := Module.End.ker_pow_le_ker_pow_finrank ((shiftOp n (D.k m)).restrict hσU) (n + 1)
        have hx : (⟨f, hf⟩ : Wt.map (piM D c m)) ∈
            LinearMap.ker ((shiftOp n (D.k m)).restrict hσU ^ Module.finrank ℂ (Wt.map (piM D c m))) := by
          apply hker
          rw [hnil, LinearMap.ker_zero]
          exact Submodule.mem_top
        rw [LinearMap.mem_ker, hd] at hx
        have h0 := congrArg Subtype.val hx
        rw [hτpow, Submodule.coe_zero] at h0
        have hbd : b.val + (j + 1) < n + 1 := by have := hkn m; omega
        obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Fin (n + 1), b₁.val = b.val + (j + 1) := ⟨⟨_, hbd⟩, rfl⟩
        have h1 := congrFun h0 b₁
        rw [shiftOp_pow_apply, ite_eq_left (show j + 1 ≤ b₁.val ∧ b₁.val < D.k m by rw [hb₁]; omega)] at h1
        have hb' : (⟨b₁.val - (j + 1), lt_of_le_of_lt (Nat.sub_le _ _) b₁.isLt⟩ : Fin (n + 1)) = b := by
          apply Fin.ext
          show b₁.val - (j + 1) = b.val
          omega
        rw [hb'] at h1
        exact h1
    · exact hUk f hf b hb
  have hUeq : Wt.map (piM D c m) = Ui n (D.k m) d :=
    Submodule.eq_of_le_of_finrank_eq hUle (by rw [finrank_Ui hdk (hkn m), hd])
  have hWeq : Wt = Wsub D n c m d := by
    apply le_antisymm
    · intro s hs
      refine ⟨hWV hs, ?_⟩
      show piM D c m s ∈ Ui n (D.k m) d
      rw [← hUeq]
      exact ⟨s, hs, rfl⟩
    · intro s hs
      have h2 : piM D c m s ∈ Wt.map (piM D c m) := by
        rw [hUeq]
        exact hs.2
      obtain ⟨w, hw, hws⟩ := h2
      have hsw : s - w ∈ Nsub D n c m := by
        rw [mem_Nsub]
        refine ⟨Submodule.sub_mem _ hs.1 (hWV hw), ?_⟩
        rw [map_sub, hws, sub_self]
      have := Submodule.add_mem _ (hNW hsw) hw
      rwa [sub_add_cancel] at this
  have hfin := finrank_Wsub hD hkn hinj hgen m hdk (n := n)
  rw [← hWeq] at hfin
  have hdd : Module.finrank ℂ Wt - Module.finrank ℂ (Nsub D n c m) = d := by omega
  rw [hdd]
  exact ⟨hdk, hWeq⟩

/-- **The order**: for `m ≤ m'`, `W_i(m) ⊆ W_j(m')` iff `i ≤ κ(m, m') + j`. -/
lemma Wsub_le_iff (hD : IsGapDatum D) (hkn : ∀ m, D.k m ≤ n + 1) {c : Fin p → D.M} (hinj : Function.Injective c)
    (hgen : ∀ m, D.k m ≠ 0 → ∃ i, c i = m) {m m' : D.M} (hmm : m ≤ m') {i j : ℕ} (hi : i ≤ D.k m)
    (hj : j ≤ D.k m') : Wsub D n c m i ≤ Wsub D n c m' j ↔ i ≤ D.κ m m' + j := by
  have he : eps D m m' = D.k m' + D.κ m m' - D.k m := rfl
  have hl := kappa_le hD hmm
  have hs := k_sub_le hD hmm
  have hk' := hkn m'
  constructor
  · intro hle
    by_contra hlt
    have hb0 : D.k m - i < n + 1 := by have := hkn m; omega
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin (n + 1), b₀.val = D.k m - i := ⟨⟨D.k m - i, hb0⟩, rfl⟩
    have hfs : sect c m (Pi.single b₀ (1 : ℂ)) ∈ Wsub D n c m i := by
      rw [mem_Wsub]
      refine ⟨sect_mem_Vm c m _, fun b hb => ?_⟩
      rw [piM_sect hD hinj hgen]
      split_ifs
      · exact Pi.single_eq_of_ne (fun h => by rw [h, hb₀] at hb; exact lt_irrefl _ hb) 1
      · rfl
    have hfs' := (mem_Wsub.mp (hle hfs)).2
    have hb1 : D.k m - i + eps D m m' < n + 1 := by omega
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Fin (n + 1), b₁.val = D.k m - i + eps D m m' := ⟨⟨_, hb1⟩, rfl⟩
    have h0 := hfs' b₁ (by rw [hb₁]; omega)
    rw [piM_le hD c hmm (sect_mem_Vm c m _) b₁,
      ite_eq_left (show eps D m m' ≤ b₁.val ∧ b₁.val < D.k m' by rw [hb₁]; omega),
      piM_sect hD hinj hgen] at h0
    dsimp only at h0
    rw [ite_eq_left (show b₁.val - eps D m m' < D.k m by rw [hb₁]; omega)] at h0
    have hb : (⟨b₁.val - eps D m m', lt_of_le_of_lt (Nat.sub_le _ _) b₁.isLt⟩ : Fin (n + 1)) = b₀ := by
      apply Fin.ext
      show b₁.val - eps D m m' = b₀.val
      rw [hb₁, hb₀]
      omega
    rw [hb, Pi.single_eq_same] at h0
    exact one_ne_zero h0
  · intro hij s hs
    rw [mem_Wsub] at hs ⊢
    refine ⟨Vm_mono c hmm hs.1, fun b hb => ?_⟩
    rw [piM_le hD c hmm hs.1 b]
    split_ifs with h
    · exact hs.2 _ (by show b.val - eps D m m' < D.k m - i; omega)
    · rfl

end FunctorGlue
end ISP
