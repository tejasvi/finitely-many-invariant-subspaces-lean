import ISP.Spec8
import ISP.JordanCoord

/-!
# Corollary 4.5: the operators `B ⊗ I`, `I ⊗ A` and the subspaces `H ⊗ V` of `H ⊗ ℂⁿ`

On `H ⊗ ℂⁿ = PiLp 2 (Fin n → H)`:
* `h ⊗ v = (v_i h)_i` (`tens`), `I ⊗ A = tensorOp 0 A` (`ampl`) and `B ⊗ I = tensorOp B 0` (`bdiag`), so
  that `tensorOp B N = B ⊗ I + I ⊗ N`, `(I ⊗ A)(h ⊗ v) = h ⊗ A v`, `I ⊗ A` is multiplicative in `A`, and
  `B ⊗ I` commutes with `I ⊗ A`;
* `H ⊗ V` (`tensorSub`) is closed: it is the fixed space of `I ⊗ P` for a projection `P` onto `V`; it
  commutes with suprema; `(I ⊗ A)(H ⊗ V) = H ⊗ AV`; `H ⊗ V` and `H ⊗ W` are disjoint if `V` and `W` are
  (use a projection onto `V` vanishing on `W`); `H ⊗ V ∈ Lat (B ⊗ I + I ⊗ N)` if `N V ⊆ V`;
* `𝒥_n(B) = B ⊗ I + I ⊗ J_n` and `H^{(k)} = H ⊗ span(e_1, …, e_k)`.
-/

namespace ISP

open scoped InnerProductSpace Matrix

namespace ProductsProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

local notation "Hn" => PiLp 2 (fun _ : Fin n => H)

/-! ### Elementary tensors and the operators `I ⊗ A`, `B ⊗ I` -/

/-- `h ⊗ v = (v_i h)_i`. -/
def tens (h : H) (v : Fin n → ℂ) : PiLp 2 (fun _ : Fin n => H) :=
  WithLp.toLp 2 (fun i => v i • h)

theorem tens_apply (h : H) (v : Fin n → ℂ) (i : Fin n) : tens h v i = v i • h := rfl

theorem tens_add (h : H) (v w : Fin n → ℂ) : tens h (v + w) = tens h v + tens h w := by
  ext i
  simp [tens, add_smul]

theorem tens_smul (h : H) (c : ℂ) (v : Fin n → ℂ) : tens h (c • v) = c • tens h v := by
  ext i
  simp [tens, mul_smul]

theorem tens_smul_left (h : H) (c : ℂ) (v : Fin n → ℂ) : tens (c • h) v = c • tens h v := by
  ext i
  simp [tens, smul_comm (v i) c h]

theorem tens_zero (h : H) : tens h (0 : Fin n → ℂ) = 0 := by
  ext i
  simp [tens]

theorem tens_zero_left (v : Fin n → ℂ) : tens (0 : H) v = 0 := by
  ext i
  simp [tens]

/-- `z = ∑_i z_i ⊗ e_i`. -/
theorem sum_tens_single (z : PiLp 2 (fun _ : Fin n => H)) :
    z = ∑ i, tens (z i) (Pi.single i 1) := by
  ext j
  simp [tens, Pi.single_apply]

theorem tensorOp_apply (B : H →L[ℂ] H) (N : Matrix (Fin n) (Fin n) ℂ)
    (z : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    tensorOp B N z i = B (z i) + ∑ j, N i j • z j := by
  simp [tensorOp, tensorCLM]

/-- `I ⊗ A`. -/
noncomputable def ampl (A : Matrix (Fin n) (Fin n) ℂ) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  tensorOp 0 A

/-- `B ⊗ I`. -/
noncomputable def bdiag (B : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  tensorOp B 0

theorem ampl_apply (A : Matrix (Fin n) (Fin n) ℂ) (z : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    ampl A z i = ∑ j, A i j • z j := by
  rw [ampl, tensorOp_apply, zero_apply, zero_add]

theorem bdiag_apply (B : H →L[ℂ] H) (z : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    bdiag (n := n) B z i = B (z i) := by
  rw [bdiag, tensorOp_apply]
  simp

theorem tensorOp_eq (B : H →L[ℂ] H) (N : Matrix (Fin n) (Fin n) ℂ) :
    tensorOp B N = bdiag B + ampl N := by
  ext z i
  rw [tensorOp_apply, add_apply, PiLp.add_apply, bdiag_apply, ampl_apply]

theorem ampl_tens (A : Matrix (Fin n) (Fin n) ℂ) (h : H) (v : Fin n → ℂ) :
    ampl A (tens h v) = tens h (A *ᵥ v) := by
  ext i
  rw [ampl_apply, tens_apply]
  simp only [tens_apply, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]

theorem bdiag_tens (B : H →L[ℂ] H) (h : H) (v : Fin n → ℂ) :
    bdiag B (tens h v) = tens (B h) v := by
  ext i
  rw [bdiag_apply, tens_apply, tens_apply, map_smul]

theorem tensorOp_tens (B : H →L[ℂ] H) (N : Matrix (Fin n) (Fin n) ℂ) (h : H) (v : Fin n → ℂ) :
    tensorOp B N (tens h v) = tens (B h) v + tens h (N *ᵥ v) := by
  rw [tensorOp_eq, add_apply, bdiag_tens, ampl_tens]

theorem ampl_mul (A A' : Matrix (Fin n) (Fin n) ℂ) :
    ampl (H := H) (A * A') = ampl A * ampl A' := by
  ext z i
  rw [ampl_apply, mul_apply_eq_comp, ampl_apply]
  simp only [ampl_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem ampl_one : ampl (H := H) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext z i
  rw [ampl_apply, one_apply_eq_self]
  simp [Matrix.one_apply]

theorem ampl_sub (A A' : Matrix (Fin n) (Fin n) ℂ) :
    ampl (H := H) (A - A') = ampl A - ampl A' := by
  ext z i
  simp only [ampl_apply, sub_apply, PiLp.sub_apply, Matrix.sub_apply, sub_smul,
    Finset.sum_sub_distrib]

theorem ampl_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ampl (H := H) (c • A) = c • ampl A := by
  ext z i
  simp only [ampl_apply, smul_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

theorem ampl_pow (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ampl (H := H) (A ^ k) = ampl A ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ampl_one]
  | succ k ih => rw [pow_succ, pow_succ, ampl_mul, ih]

theorem bdiag_mul (B B' : H →L[ℂ] H) : bdiag (n := n) (B * B') = bdiag B * bdiag B' := by
  ext z i
  rw [bdiag_apply, mul_apply_eq_comp, mul_apply_eq_comp, bdiag_apply, bdiag_apply]

theorem bdiag_one : bdiag (n := n) (1 : H →L[ℂ] H) = 1 := by
  ext z i
  rw [bdiag_apply, one_apply_eq_self, one_apply_eq_self]

theorem bdiag_pow (B : H →L[ℂ] H) (k : ℕ) : bdiag (n := n) (B ^ k) = bdiag B ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, bdiag_one]
  | succ k ih => rw [pow_succ, pow_succ, bdiag_mul, ih]

theorem commute_bdiag_ampl (B : H →L[ℂ] H) (A : Matrix (Fin n) (Fin n) ℂ) :
    Commute (bdiag B) (ampl A) := by
  ext z i
  rw [mul_apply_eq_comp, mul_apply_eq_comp, bdiag_apply, ampl_apply, ampl_apply, map_sum]
  simp only [map_smul, bdiag_apply]

theorem norm_bdiag_le (B : H →L[ℂ] H) : ‖bdiag (n := n) B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have h : ‖bdiag (n := n) B z‖ ^ 2 ≤ (‖B‖ * ‖z‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [bdiag_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-! ### The subspaces `H ⊗ V` -/

theorem tens_mem {V : Submodule ℂ (Fin n → ℂ)} (h : H) {v : Fin n → ℂ} (hv : v ∈ V) :
    tens h v ∈ tensorSub H n V :=
  Submodule.subset_span ⟨h, v, hv, rfl⟩

theorem tensorSub_mono {V W : Submodule ℂ (Fin n → ℂ)} (hVW : V ≤ W) :
    tensorSub H n V ≤ tensorSub H n W :=
  Submodule.span_mono fun _ ⟨h, v, hv, hz⟩ => ⟨h, v, hVW hv, hz⟩

/-- A submodule contains `H ⊗ V` as soon as it contains the `h ⊗ v`, `v ∈ V`. -/
theorem tensorSub_le {V : Submodule ℂ (Fin n → ℂ)} {M : Submodule ℂ (PiLp 2 (fun _ : Fin n => H))}
    (hM : ∀ (h : H) (v : Fin n → ℂ), v ∈ V → tens h v ∈ M) : tensorSub H n V ≤ M := by
  rw [tensorSub, Submodule.span_le]
  rintro z ⟨h, v, hv, rfl⟩
  exact hM h v hv

theorem tensorSub_top : tensorSub H n (⊤ : Submodule ℂ (Fin n → ℂ)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  rw [sum_tens_single z]
  exact Submodule.sum_mem _ fun i _ => tens_mem _ Submodule.mem_top

theorem tensorSub_iSup {ι : Sort*} (V : ι → Submodule ℂ (Fin n → ℂ)) :
    tensorSub H n (⨆ i, V i) = ⨆ i, tensorSub H n (V i) := by
  apply le_antisymm
  · refine tensorSub_le fun h v hv => ?_
    refine Submodule.iSup_induction V (motive := fun v => tens h v ∈ ⨆ i, tensorSub H n (V i)) hv
      (fun i w hw => Submodule.mem_iSup_of_mem i (tens_mem h hw)) ?_ fun w w' hw hw' => ?_
    · rw [tens_zero]
      exact Submodule.zero_mem _
    · rw [tens_add]
      exact Submodule.add_mem _ hw hw'
  · exact iSup_le fun i => tensorSub_mono (le_iSup V i)

/-- `(I ⊗ A)(H ⊗ V) = H ⊗ AV`. -/
theorem map_ampl_tensorSub (A : Matrix (Fin n) (Fin n) ℂ) (V : Submodule ℂ (Fin n → ℂ)) :
    (tensorSub H n V).map ((ampl (H := H) A : Hn →L[ℂ] Hn) : Hn →ₗ[ℂ] Hn) =
      tensorSub H n (V.map (Matrix.toLin' A)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine tensorSub_le fun h v hv => ?_
    show ampl A (tens h v) ∈ tensorSub H n (V.map (Matrix.toLin' A))
    rw [ampl_tens]
    exact tens_mem h ⟨v, hv, Matrix.toLin'_apply A v⟩
  · refine tensorSub_le fun h w hw => ?_
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨tens h v, tens_mem h hv, ?_⟩
    show ampl A (tens h v) = tens h (Matrix.toLin' A v)
    rw [ampl_tens, Matrix.toLin'_apply]

theorem range_ampl (A : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.range ((ampl (H := H) A : Hn →L[ℂ] Hn) : Hn →ₗ[ℂ] Hn) =
      tensorSub H n (LinearMap.range (Matrix.toLin' A)) := by
  rw [LinearMap.range_eq_map, ← tensorSub_top, map_ampl_tensorSub, ← LinearMap.range_eq_map]

/-- A matrix projecting onto `V` along a complement `W`. -/
theorem exists_proj {V W : Submodule ℂ (Fin n → ℂ)} (hVW : IsCompl V W) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, (∀ v, P *ᵥ v ∈ V) ∧ (∀ v ∈ V, P *ᵥ v = v) ∧
      ∀ w ∈ W, P *ᵥ w = 0 := by
  refine ⟨LinearMap.toMatrix' (V.projection W hVW), fun v => ?_, fun v hv => ?_, fun w hw => ?_⟩
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_mem hVW v
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_of_mem_left hVW hv
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact (Submodule.projection_apply_eq_zero_iff hVW).2 hw

/-- `H ⊗ V` is the fixed space of `I ⊗ P` for a projection `P` onto `V`. -/
theorem tensorSub_eq_ker {V : Submodule ℂ (Fin n → ℂ)} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ v, P *ᵥ v ∈ V) (hP' : ∀ v ∈ V, P *ᵥ v = v) :
    tensorSub H n V = LinearMap.ker ((ampl (H := H) P - 1 : Hn →L[ℂ] Hn) : Hn →ₗ[ℂ] Hn) := by
  apply le_antisymm
  · refine tensorSub_le fun h v hv => ?_
    show (ampl (H := H) P - 1 : Hn →L[ℂ] Hn) (tens h v) = 0
    rw [sub_apply, one_apply_eq_self, ampl_tens, hP' v hv, sub_self]
  · intro z hz
    have hz' : ampl P z = z := by
      have h1 : (ampl (H := H) P - 1 : Hn →L[ℂ] Hn) z = 0 := hz
      rwa [sub_apply, one_apply_eq_self, sub_eq_zero] at h1
    rw [← hz', sum_tens_single z, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [ampl_tens]
      exact tens_mem _ (hP _)

theorem isClosed_tensorSub (V : Submodule ℂ (Fin n → ℂ)) :
    IsClosed (tensorSub H n V : Set (PiLp 2 (fun _ : Fin n => H))) := by
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  obtain ⟨P, hP, hP', -⟩ := exists_proj hVW
  rw [tensorSub_eq_ker hP hP']
  exact ContinuousLinearMap.isClosed_ker _

theorem disjoint_tensorSub {V W : Submodule ℂ (Fin n → ℂ)} (hVW : Disjoint V W) :
    Disjoint (tensorSub H n V) (tensorSub H n W) := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (V ⊔ W)
  have hcompl : IsCompl V (W ⊔ C') :=
    ⟨hVW.disjoint_sup_right_of_disjoint_sup_left hC'.disjoint,
      codisjoint_iff.2 (by rw [← sup_assoc]; exact hC'.codisjoint.eq_top)⟩
  obtain ⟨P, hP, hP', hP0⟩ := exists_proj hcompl
  rw [Submodule.disjoint_def]
  intro z hzV hzW
  have h1 : ampl P z = z := by
    have h2 := (tensorSub_eq_ker (H := H) hP hP').le hzV
    have h3 : (ampl (H := H) P - 1 : Hn →L[ℂ] Hn) z = 0 := h2
    rwa [sub_apply, one_apply_eq_self, sub_eq_zero] at h3
  have h4 : tensorSub H n W ≤ LinearMap.ker ((ampl (H := H) P : Hn →L[ℂ] Hn) : Hn →ₗ[ℂ] Hn) := by
    refine tensorSub_le fun h w hw => ?_
    show ampl P (tens h w) = 0
    rw [ampl_tens, hP0 w (Submodule.mem_sup_left hw), tens_zero]
  have h5 : ampl P z = 0 := h4 hzW
  rw [← h1, h5]

theorem iSupIndep_tensorSub {ι : Type*} {V : ι → Submodule ℂ (Fin n → ℂ)} (hV : iSupIndep V) :
    iSupIndep fun i => tensorSub H n (V i) := by
  rw [iSupIndep_def]
  intro i
  have e : (⨆ (j) (_ : j ≠ i), tensorSub H n (V j)) = tensorSub H n (⨆ (j) (_ : j ≠ i), V j) := by
    rw [tensorSub_iSup]
    exact iSup_congr fun j => (tensorSub_iSup _).symm
  rw [e]
  exact disjoint_tensorSub ((iSupIndep_def.1 hV) i)

/-- `H ⊗ V ∈ Lat (B ⊗ I + I ⊗ N)` if `N V ⊆ V`. -/
theorem tensorSub_mem_Lat (B : H →L[ℂ] H) {N : Matrix (Fin n) (Fin n) ℂ}
    {V : Submodule ℂ (Fin n → ℂ)} (hV : V ∈ matLat N) : tensorSub H n V ∈ Lat (tensorOp B N) := by
  refine ⟨isClosed_tensorSub V, ?_⟩
  have hle : tensorSub H n V ≤ (tensorSub H n V).comap
      (tensorOp B N : PiLp 2 (fun _ : Fin n => H) →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H)) := by
    refine tensorSub_le fun h v hv => ?_
    show tensorOp B N (tens h v) ∈ tensorSub H n V
    rw [tensorOp_tens]
    exact Submodule.add_mem _ (tens_mem _ hv) (tens_mem _ (hV v hv))
  exact fun z hz => hle hz

/-! ### Jordan blocks -/

/-- The Jordan block `J_n`, `J_n e_{i+1} = e_i`, `J_n e_0 = 0`. -/
def jmat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

theorem sum_jmat {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : Fin n → M) (i : Fin n) :
    ∑ j, jmat n i j • f j = if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0 := by
  by_cases h : i.val + 1 < n
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
    · simp [jmat]
    · intro j _ hj
      have hj' : ¬ j.val = i.val + 1 := fun h' => hj (Fin.ext h')
      simp [jmat, hj']
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj' : ¬ j.val = i.val + 1 := fun h' => h (h' ▸ j.isLt)
    simp [jmat, hj']

theorem jordanOp_eq (B : H →L[ℂ] H) (n : ℕ) : jordanOp B n = tensorOp B (jmat n) := by
  ext z i
  rw [JordanProof.jordanOp_apply, tensorOp_apply, sum_jmat]

/-- `span(e_0, …, e_{k-1}) ⊆ ℂⁿ`: the vectors whose coordinates `i ≥ k` vanish. -/
def lowSub (n k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ (i : Fin n) (_ : k ≤ i.val), LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)

theorem mem_lowSub {k : ℕ} {v : Fin n → ℂ} : v ∈ lowSub n k ↔ ∀ i : Fin n, k ≤ i.val → v i = 0 := by
  simp [lowSub, Submodule.mem_iInf]

theorem jmat_mulVec_mem_lowSub {k : ℕ} {v : Fin n → ℂ} (hv : v ∈ lowSub n k) :
    jmat n *ᵥ v ∈ lowSub n k := by
  rw [mem_lowSub] at hv ⊢
  intro i hi
  have e : (jmat n *ᵥ v) i = ∑ j, jmat n i j • v j := by
    simp [Matrix.mulVec, dotProduct, smul_eq_mul]
  rw [e, sum_jmat]
  split_ifs with h
  · exact hv _ (show k ≤ i.val + 1 by omega)
  · rfl

theorem jordanSub_eq_tensorSub (n k : ℕ) : jordanSub H n k = tensorSub H n (lowSub n k) := by
  apply le_antisymm
  · intro z hz
    rw [JordanProof.mem_jordanSub] at hz
    rw [sum_tens_single z]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : k ≤ i.val
    · rw [hz i hi, tens_zero_left]
      exact Submodule.zero_mem _
    · refine tens_mem _ (mem_lowSub.2 fun j hj => ?_)
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  · refine tensorSub_le fun h v hv => ?_
    rw [JordanProof.mem_jordanSub]
    intro i hi
    rw [tens_apply, mem_lowSub.1 hv i hi, zero_smul]

end ProductsProof

end ISP
