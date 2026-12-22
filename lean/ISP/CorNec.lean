import ISP.CorNecAux

/-!
# Corollary 8.2(a)–(d), its quasinilpotent part, and Theorem E, from Theorem 8.1

The three theorems of this file take Theorem 8.1 (`stmt_thm_nec`) as a hypothesis.

* (a) Gap dimensions add up along chains: a maximal chain of `Lat T` all of whose covers were
  finite-dimensional would make `dim H` finite; if one maximal chain of `[a, b]` consists of
  `1`-covers, `b ⊖ a` is finite-dimensional, so every cover of another maximal chain is finite
  dimensional, hence a `1`-cover (Lemma 2.1(b)).
* (b) If `x ⋖ x'` and `x ⋖ x''` are distinct `1`-covers with eigenvalue `λ`, Theorem 8.1(a) with
  `y = x''` forbids the `1`-cover `x ⋖ x''` with eigenvalue `λ`; dually with Theorem 8.1(b).
* (c) For `Lat T = {0, 𝒜, ℬ, 𝒞, H}`, a `1`-cover `0 ⋖ 𝒜` gives `[0, 𝒜 ∨ 𝒞] = Lat T` as the image of
  `[0, 𝒞] × 2`, which misses `ℬ`; similarly for `0 ⋖ 𝒞`, and dually for `ℬ ⋖ H` and `𝒞 ⋖ H`.
* (d) In `[a, b] ≅ M_k`, a `1`-cover `a ⋖ m_i` makes `[a, m_i ∨ m_j] = [a, b]` the image of
  `[a, m_j] × 2`, which misses a third atom `m_l`; dually for `m_i ⋖ b`.
* For quasinilpotent `T`, every `1`-cover has eigenvalue `0`; so a member of `Lat T` has at most one
  upper and one lower `1`-cover. An interval all of whose covers are `1`-covers is then a chain: two
  incomparable members `c`, `d` would give two upper covers of `c ⊓ d` inside the interval. For
  `Lat T ≅ 𝒪(P)`, Theorem 8.1 moves a `1`-cover `S ⋖ S ∪ {p}` to `R ⋖ R ∪ {p}` for `R ⊇ S` and for
  `R ⊆ S`; for incomparable `p`, `q` with `1`-covers this gives two upper `1`-covers of
  `{r : r < p ∨ r < q}`.
* Theorem E collects Theorem 8.1(a), (b), part (d) and the quasinilpotent statement.
-/

namespace ISP

open scoped InnerProductSpace

universe u

namespace CorNecProof

section Nec

variable (h : stmt_thm_nec.{u}) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {T : H →L[ℂ] H} (hfin : (Lat T).Finite)
include h hfin

/-- Corollary 8.2(b), upper covers. -/
theorem upper_unique {x x' x'' : Submodule ℂ H} {μ : ℂ} (h' : IsOneCover T x x' μ)
    (h'' : IsOneCover T x x'' μ) : x' = x'' := by
  by_contra hne
  have hc' := h'.1.1
  have hc'' := h''.1.1
  have hnle : ¬ x' ≤ x'' := by
    intro hle
    rcases hc''.2.2.2 x' hc'.2.1 hc'.2.2.1.le hle with h1 | h1
    · exact hc'.2.2.1.ne h1.symm
    · exact hne h1
  exact ((h H T hfin x x' μ h').1 x'' hc''.2.1 hc''.2.2.1.le hnle).1 x
    ⟨hc''.1, le_rfl, hc''.2.2.1.le⟩ x'' ⟨hc''.2.1, hc''.2.2.1.le, le_rfl⟩ h''

/-- Corollary 8.2(b), lower covers. -/
theorem lower_unique {x x'' x' : Submodule ℂ H} {μ : ℂ} (h' : IsOneCover T x x' μ)
    (h'' : IsOneCover T x'' x' μ) : x = x'' := by
  by_contra hne
  have hc' := h'.1.1
  have hc'' := h''.1.1
  have hnle : ¬ x'' ≤ x := by
    intro hle
    rcases hc''.2.2.2 x hc'.1 hle hc'.2.2.1.le with h1 | h1
    · exact hne h1
    · exact hc'.2.2.1.ne h1
  exact ((h H T hfin x x' μ h').2.1 x'' hc''.1 hc''.2.2.1.le hnle).1 x''
    ⟨hc''.1, le_rfl, hc''.2.2.1.le⟩ x' ⟨hc''.2.1, hc''.2.2.1.le, le_rfl⟩ h''

/-- For quasinilpotent `T`, a member of `Lat T` has at most one upper `1`-cover. -/
theorem qn_upper_unique (hqn : spectralRadius ℂ T = 0) {x x' x'' : Submodule ℂ H}
    (h1 : IsDimOneCover T x x') (h2 : IsDimOneCover T x x'') : x' = x'' :=
  upper_unique h hfin (oneCover_zero hqn h1) (oneCover_zero hqn h2)

/-- For quasinilpotent `T`, a member of `Lat T` has at most one lower `1`-cover. -/
theorem qn_lower_unique (hqn : spectralRadius ℂ T = 0) {x x'' x' : Submodule ℂ H}
    (h1 : IsDimOneCover T x x') (h2 : IsDimOneCover T x'' x') : x = x'' :=
  lower_unique h hfin (oneCover_zero hqn h1) (oneCover_zero hqn h2)

/-- Corollary 8.2(c): in a pentagon only the middle cover of the long side can be a `1`-cover. -/
theorem pentagon_covers {A B C : Submodule ℂ H} (hP : IsPentagon T A B C) :
    IsInfCover T ⊥ A ∧ IsInfCover T B ⊤ ∧ IsInfCover T ⊥ C ∧ IsInfCover T C ⊤ := by
  obtain ⟨hLat, hAB, hAC, hCA, hBC, hCB⟩ := hP
  have mem : ∀ L, L ∈ Lat T ↔ L = ⊥ ∨ L = A ∨ L = B ∨ L = C ∨ L = ⊤ := by
    intro L
    rw [hLat]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hbot : (⊥ : Submodule ℂ H) ∈ Lat T := (mem ⊥).2 (Or.inl rfl)
  have hA : A ∈ Lat T := (mem A).2 (Or.inr (Or.inl rfl))
  have hB : B ∈ Lat T := (mem B).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hC : C ∈ Lat T := (mem C).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have htop : (⊤ : Submodule ℂ H) ∈ Lat T := (mem ⊤).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hBA : ¬ B ≤ A := not_le_of_gt hAB
  have hA0 : A ≠ ⊥ := fun h0 => hAC (by rw [h0]; exact bot_le)
  have hC0 : C ≠ ⊥ := fun h0 => hCA (by rw [h0]; exact bot_le)
  have hBT : B ≠ ⊤ := fun h0 => hCB (by rw [h0]; exact le_top)
  have hCT : C ≠ ⊤ := fun h0 => hBC (by rw [h0]; exact le_top)
  -- `A ∨ C = H` and `B ∧ C = 0`
  have hsupAC : latSup A C = ⊤ := by
    have h1 := le_latSup_left A C
    have h2 := le_latSup_right A C
    rcases (mem _).1 (latSup_mem_Lat hA hC) with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h1 h2
    · exact absurd (le_bot_iff.mp h1) hA0
    · exact absurd h2 hCA
    · exact absurd h2 hCB
    · exact absurd h1 hAC
    · exact h0
  have hinfBC : B ⊓ C = ⊥ := by
    have h1 : B ⊓ C ≤ B := inf_le_left
    have h2 : B ⊓ C ≤ C := inf_le_right
    rcases (mem _).1 (inf_mem_Lat hB hC) with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h1 h2
    · exact h0
    · exact absurd h2 hAC
    · exact absurd h2 hBC
    · exact absurd h1 hCB
    · exact (hBC (le_top.trans h2)).elim
  -- the four covers
  have cov1 : IsCoverIn T ⊥ A := by
    refine ⟨hbot, hA, bot_lt_iff_ne_bot.mpr hA0, fun L hL _ hLA => ?_⟩
    rcases (mem L).1 hL with h0 | h0 | h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0
    · rw [h0] at hLA
      exact absurd hLA hBA
    · rw [h0] at hLA
      exact absurd hLA hCA
    · rw [h0] at hLA
      exact (hBA (le_top.trans hLA)).elim
  have cov2 : IsCoverIn T B ⊤ := by
    refine ⟨hB, htop, lt_top_iff_ne_top.mpr hBT, fun L hL hBL _ => ?_⟩
    rcases (mem L).1 hL with h0 | h0 | h0 | h0 | h0
    · rw [h0] at hBL
      exact absurd (le_bot_iff.mp (hAB.le.trans hBL)) hA0
    · rw [h0] at hBL
      exact absurd hBL hBA
    · exact Or.inl h0
    · rw [h0] at hBL
      exact absurd hBL hBC
    · exact Or.inr h0
  have cov3 : IsCoverIn T ⊥ C := by
    refine ⟨hbot, hC, bot_lt_iff_ne_bot.mpr hC0, fun L hL _ hLC => ?_⟩
    rcases (mem L).1 hL with h0 | h0 | h0 | h0 | h0
    · exact Or.inl h0
    · rw [h0] at hLC
      exact absurd hLC hAC
    · rw [h0] at hLC
      exact absurd hLC hBC
    · exact Or.inr h0
    · rw [h0] at hLC
      exact (hBC (le_top.trans hLC)).elim
  have cov4 : IsCoverIn T C ⊤ := by
    refine ⟨hC, htop, lt_top_iff_ne_top.mpr hCT, fun L hL hCL _ => ?_⟩
    rcases (mem L).1 hL with h0 | h0 | h0 | h0 | h0
    · rw [h0] at hCL
      exact absurd (le_bot_iff.mp hCL) hC0
    · rw [h0] at hCL
      exact absurd hCL hCA
    · rw [h0] at hCL
      exact absurd hCL hCB
    · exact Or.inl h0
    · exact Or.inr h0
  -- none of them is a `1`-cover
  have n1 : ¬ IsDimOneCover T ⊥ A := by
    intro h1
    obtain ⟨μ, hμ⟩ := exists_eigenvalue h1
    obtain ⟨-, ⟨e, he⟩, -⟩ := (h H T hfin ⊥ A μ hμ).1 C hC bot_le hAC
    have hBmem : B ∈ latIcc T ⊥ (latSup A C) := ⟨hB, bot_le, by rw [hsupAC]; exact le_top⟩
    obtain ⟨w, hw, hBw⟩ := image_a e he hBmem
    obtain ⟨hwL, -, hwC⟩ := hw
    rcases hBw with hBw | hBw
    · exact hBC (by rw [hBw]; exact hwC)
    · rcases (mem w).1 hwL with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hBw hwC
      · exact hAB.ne (hBw.trans (latSup_bot_left hA.1)).symm
      · exact hAC hwC
      · exact hBC hwC
      · exact hCB (by rw [hBw]; exact le_latSup_left _ _)
      · exact hBC (le_top.trans hwC)
  have n2 : ¬ IsDimOneCover T B ⊤ := by
    intro h1
    obtain ⟨μ, hμ⟩ := exists_eigenvalue h1
    obtain ⟨-, ⟨e, he⟩, -⟩ := (h H T hfin B ⊤ μ hμ).2.1 C hC le_top hCB
    have hAmem : A ∈ latIcc T (B ⊓ C) ⊤ := ⟨hA, by rw [hinfBC]; exact bot_le, le_top⟩
    obtain ⟨w, hw, hAw⟩ := image_b e he hAmem
    obtain ⟨hwL, hCw, -⟩ := hw
    rcases hAw with hAw | hAw
    · exact hCA (by rw [hAw]; exact hCw)
    · rcases (mem w).1 hwL with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hAw hCw
      · exact hC0 (le_bot_iff.mp hCw)
      · exact hCA hCw
      · exact hCB hCw
      · exact hA0 (by rw [hAw, inf_comm]; exact hinfBC)
      · exact hAB.ne (by rw [hAw, top_inf_eq])
  have n3 : ¬ IsDimOneCover T ⊥ C := by
    intro h1
    obtain ⟨μ, hμ⟩ := exists_eigenvalue h1
    obtain ⟨-, ⟨e, he⟩, -⟩ := (h H T hfin ⊥ C μ hμ).1 A hA bot_le hCA
    have hBmem : B ∈ latIcc T ⊥ (latSup C A) :=
      ⟨hB, bot_le, by rw [latSup_comm, hsupAC]; exact le_top⟩
    obtain ⟨w, hw, hBw⟩ := image_a e he hBmem
    rcases hBw with hBw | hBw
    · exact hBA (by rw [hBw]; exact hw.2.2)
    · exact hCB (by rw [hBw]; exact le_latSup_right _ _)
  have n4 : ¬ IsDimOneCover T C ⊤ := by
    intro h1
    obtain ⟨μ, hμ⟩ := exists_eigenvalue h1
    obtain ⟨-, ⟨e, he⟩, -⟩ := (h H T hfin C ⊤ μ hμ).2.1 B hB le_top hBC
    have hAmem : A ∈ latIcc T (C ⊓ B) ⊤ :=
      ⟨hA, by rw [inf_comm, hinfBC]; exact bot_le, le_top⟩
    obtain ⟨w, hw, hAw⟩ := image_b e he hAmem
    rcases hAw with hAw | hAw
    · exact hBA (by rw [hAw]; exact hw.2.1)
    · exact hAC (by rw [hAw]; exact inf_le_right)
  exact ⟨isInfCover_of_not_dimOne cov1 n1, isInfCover_of_not_dimOne cov2 n2,
    isInfCover_of_not_dimOne cov3 n3, isInfCover_of_not_dimOne cov4 n4⟩

section Mk

variable {a b : Submodule ℂ H} {k : ℕ} {m : Fin k → Submodule ℂ H}

omit h hfin [CompleteSpace H] in
theorem mk_mem (hIcc : latIcc T a b = {a, b} ∪ Set.range m) (i : Fin k) : m i ∈ latIcc T a b := by
  rw [hIcc]
  exact Or.inr ⟨i, rfl⟩

omit h hfin [CompleteSpace H] in
theorem mk_top_mem (hIcc : latIcc T a b = {a, b} ∪ Set.range m) : b ∈ latIcc T a b := by
  rw [hIcc]
  exact Or.inl (Or.inr rfl)

/-- In `[a, b] ≅ M_k`, no `a ⋖ m i` is a `1`-cover. -/
theorem mk_bot_not_one (hk : 3 ≤ k) (hIcc : latIcc T a b = {a, b} ∪ Set.range m)
    (hbd : ∀ i, a < m i ∧ m i < b) (hinc : ∀ i j, i ≠ j → ¬ m i ≤ m j) (i : Fin k) {μ : ℂ}
    (hμ : IsOneCover T a (m i) μ) : False := by
  have hle_iff : ∀ i j, m i ≤ m j → i = j := fun i j hij => by_contra fun hne => hinc i j hne hij
  obtain ⟨j, l, hij, hil, hjl⟩ := exists_two_others hk i
  obtain ⟨-, ⟨e, he⟩, -⟩ :=
    (h H T hfin a (m i) μ hμ).1 (m j) (mk_mem hIcc j).1 (hbd j).1.le (hinc i j hij)
  have hsup : latSup (m i) (m j) = b := by
    have hmem : latSup (m i) (m j) ∈ latIcc T a b :=
      ⟨latSup_mem_Lat (mk_mem hIcc i).1 (mk_mem hIcc j).1,
        (hbd i).1.le.trans (le_latSup_left _ _),
        latSup_le (mk_top_mem hIcc).1.1 (hbd i).2.le (hbd j).2.le⟩
    rw [hIcc] at hmem
    rcases hmem with (h' | h') | ⟨l', h'⟩
    · exact absurd ((le_latSup_left (m i) (m j)).trans h'.le) (not_le_of_gt (hbd i).1)
    · exact h'
    · have e1 := hle_iff i l' (by rw [h']; exact le_latSup_left _ _)
      have e2 := hle_iff j l' (by rw [h']; exact le_latSup_right _ _)
      exact absurd (e1.trans e2.symm) hij
  have hl : m l ∈ latIcc T a (latSup (m i) (m j)) := by
    rw [hsup]
    exact mk_mem hIcc l
  obtain ⟨w, hw, hlw⟩ := image_a e he hl
  rcases hlw with hlw | hlw
  · exact hjl (hle_iff l j (by rw [hlw]; exact hw.2.2)).symm
  · exact hil (hle_iff i l (by rw [hlw]; exact le_latSup_right _ _))

/-- In `[a, b] ≅ M_k`, no `m i ⋖ b` is a `1`-cover. -/
theorem mk_top_not_one (hk : 3 ≤ k) (hIcc : latIcc T a b = {a, b} ∪ Set.range m)
    (hbd : ∀ i, a < m i ∧ m i < b) (hinc : ∀ i j, i ≠ j → ¬ m i ≤ m j) (i : Fin k) {μ : ℂ}
    (hμ : IsOneCover T (m i) b μ) : False := by
  have hle_iff : ∀ i j, m i ≤ m j → i = j := fun i j hij => by_contra fun hne => hinc i j hne hij
  obtain ⟨j, l, hij, hil, hjl⟩ := exists_two_others hk i
  obtain ⟨-, ⟨e, he⟩, -⟩ :=
    (h H T hfin (m i) b μ hμ).2.1 (m j) (mk_mem hIcc j).1 (hbd j).2.le (hinc j i (Ne.symm hij))
  have hinf : m i ⊓ m j = a := by
    have hmem : m i ⊓ m j ∈ latIcc T a b :=
      ⟨inf_mem_Lat (mk_mem hIcc i).1 (mk_mem hIcc j).1, le_inf (hbd i).1.le (hbd j).1.le,
        inf_le_left.trans (hbd i).2.le⟩
    rw [hIcc] at hmem
    rcases hmem with (h' | h') | ⟨l', h'⟩
    · exact h'
    · have h'' : m i ⊓ m j = b := h'
      have hbi : b ≤ m i := by
        rw [← h'']
        exact inf_le_left
      exact absurd hbi (not_le_of_gt (hbd i).2)
    · have e1 := hle_iff l' i (by rw [h']; exact inf_le_left)
      have e2 := hle_iff l' j (by rw [h']; exact inf_le_right)
      exact absurd (e1.symm.trans e2) hij
  have hl : m l ∈ latIcc T (m i ⊓ m j) b := by
    rw [hinf]
    exact mk_mem hIcc l
  obtain ⟨w, hw, hlw⟩ := image_b e he hl
  rcases hlw with hlw | hlw
  · exact hjl (hle_iff j l (by rw [hlw]; exact hw.2.1))
  · exact hil (hle_iff l i (by rw [hlw]; exact inf_le_right)).symm

end Mk

/-- Corollary 8.2(d): in an interval isomorphic to `M_k`, `k ≥ 3`, every cover is an `∞`-cover. -/
theorem mk_covers_inf {a b : Submodule ℂ H} (hMk : IsMkInterval T a b) :
    ∀ c ∈ latIcc T a b, ∀ d ∈ latIcc T a b, IsCoverIn T c d → IsInfCover T c d := by
  obtain ⟨k, m, hk, -, hIcc, hbd, hinc⟩ := hMk
  intro c hc d hd hcov
  refine isInfCover_of_not_dimOne hcov fun h1 => ?_
  obtain ⟨μ, hμ⟩ := exists_eigenvalue h1
  have hcd : c < d := hcov.2.2.1
  have hdb : d ≤ b := hd.2.2
  rw [hIcc] at hc hd
  rcases hc with (hca | hcb) | ⟨i, hci⟩
  · rcases hd with (hda | hdb') | ⟨j, hdj⟩
    · rw [hca, hda] at hcd
      exact lt_irrefl _ hcd
    · have i0 : Fin k := ⟨0, by omega⟩
      have hdb'' : d = b := hdb'
      rw [hca, hdb''] at hcov
      rcases hcov.2.2.2 (m i0) (mk_mem hIcc i0).1 (hbd i0).1.le (hbd i0).2.le with h' | h'
      · exact (hbd i0).1.ne' h'
      · exact (hbd i0).2.ne h'
    · rw [hca, ← hdj] at hμ
      exact mk_bot_not_one h hfin hk hIcc hbd hinc j hμ
  · have hcb' : c = b := hcb
    rw [hcb'] at hcd
    exact lt_irrefl _ (hcd.trans_le hdb)
  · rcases hd with (hda | hdb') | ⟨j, hdj⟩
    · rw [← hci, hda] at hcd
      exact lt_irrefl _ (hcd.trans (hbd i).1)
    · have hdb'' : d = b := hdb'
      rw [← hci, hdb''] at hμ
      exact mk_top_not_one h hfin hk hIcc hbd hinc i hμ
    · rw [← hci, ← hdj] at hcd
      have hij : i = j := by_contra fun hne => hinc i j hne hcd.le
      rw [hij] at hcd
      exact lt_irrefl _ hcd

/-- The quasinilpotent part: an interval all of whose covers are `1`-covers is a chain. -/
theorem interval_chain (hqn : spectralRadius ℂ T = 0) {a b : Submodule ℂ H}
    (hall : ∀ c ∈ latIcc T a b, ∀ d ∈ latIcc T a b, IsCoverIn T c d → IsDimOneCover T c d)
    {c d : Submodule ℂ H} (hc : c ∈ latIcc T a b) (hd : d ∈ latIcc T a b) : c ≤ d ∨ d ≤ c := by
  by_contra hcd
  rw [not_or] at hcd
  obtain ⟨hncd, hndc⟩ := hcd
  have hm : c ⊓ d ∈ Lat T := inf_mem_Lat hc.1 hd.1
  have hmI : c ⊓ d ∈ latIcc T a b := ⟨hm, le_inf hc.2.1 hd.2.1, inf_le_left.trans hc.2.2⟩
  have hmc : c ⊓ d < c :=
    lt_of_le_of_ne inf_le_left fun h' => hncd (by rw [← h']; exact inf_le_right)
  have hmd : c ⊓ d < d :=
    lt_of_le_of_ne inf_le_right fun h' => hndc (by rw [← h']; exact inf_le_left)
  obtain ⟨c', hc'cov, hc'c⟩ := exists_cover_le hfin hm hc.1 hmc
  obtain ⟨d', hd'cov, hd'd⟩ := exists_cover_le hfin hm hd.1 hmd
  have hc'I : c' ∈ latIcc T a b :=
    ⟨hc'cov.2.1, hmI.2.1.trans hc'cov.2.2.1.le, hc'c.trans hc.2.2⟩
  have hd'I : d' ∈ latIcc T a b :=
    ⟨hd'cov.2.1, hmI.2.1.trans hd'cov.2.2.1.le, hd'd.trans hd.2.2⟩
  have heq : c' = d' :=
    qn_upper_unique h hfin hqn (hall _ hmI _ hc'I hc'cov) (hall _ hmI _ hd'I hd'cov)
  have hc'm : c' ≤ c ⊓ d := le_inf hc'c (by rw [heq]; exact hd'd)
  exact not_lt_of_ge hc'm hc'cov.2.2.1

section Downset

variable {P : Type*} [PartialOrder P] {M : Set P → Submodule ℂ H} (hM : IsDownsetIso T M)
include hM

/-- Theorem 8.1(a) moves a `1`-cover `S ⋖ S ∪ {p}` up to `R ⋖ R ∪ {p}` for `S ⊆ R`. -/
theorem transfer_up {p : P} {S R : Set P} (hS : IsLowerSet S) (hR : IsLowerSet R)
    (hpS : IsLowerSet (insert p S)) (hpRn : p ∉ R) (hSR : S ⊆ R)
    {μ : ℂ} (h1 : IsOneCover T (M S) (M (insert p S)) μ) :
    IsOneCover T (M R) (M (insert p R)) μ := by
  have hy : M R ∈ Lat T := hM.1 R hR
  have hxy : M S ≤ M R := (ds_le_iff hM hS hR).2 hSR
  have hx'y : ¬ M (insert p S) ≤ M R := fun hle =>
    hpRn ((ds_le_iff hM hpS hR).1 hle (Set.mem_insert p S))
  have key := ((h H T hfin _ _ μ h1).1 (M R) hy hxy hx'y).2.2 (M R) ⟨hy, hxy, le_rfl⟩
  have e : latSup (M R) (M (insert p S)) = M (insert p R) := by
    rw [ds_sup hM hR hpS]
    congr 1
    ext r
    simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro (hr | hr | hr)
      · exact Or.inr hr
      · exact Or.inl hr
      · exact Or.inr (hSR hr)
    · rintro (hr | hr)
      · exact Or.inr (Or.inl hr)
      · exact Or.inl hr
  rw [e] at key
  exact key

/-- Theorem 8.1(b) moves a `1`-cover `S ⋖ S ∪ {p}` down to `R ⋖ R ∪ {p}` for `R ⊆ S`. -/
theorem transfer_down {p : P} {S R : Set P} (hS : IsLowerSet S)
    (hpS : IsLowerSet (insert p S)) (hpR : IsLowerSet (insert p R)) (hpSn : p ∉ S) (hRS : R ⊆ S)
    {μ : ℂ} (h1 : IsOneCover T (M S) (M (insert p S)) μ) :
    IsOneCover T (M R) (M (insert p R)) μ := by
  have hz : M (insert p R) ∈ Lat T := hM.1 _ hpR
  have hzx' : M (insert p R) ≤ M (insert p S) :=
    (ds_le_iff hM hpR hpS).2 (Set.insert_subset_insert hRS)
  have hzx : ¬ M (insert p R) ≤ M S := fun hle =>
    hpSn ((ds_le_iff hM hpR hS).1 hle (Set.mem_insert p R))
  have key := ((h H T hfin _ _ μ h1).2.1 (M (insert p R)) hz hzx' hzx).2.2 (M (insert p R))
    ⟨hz, le_rfl, hzx'⟩
  have e : M (insert p R) ⊓ M S = M R := by
    rw [ds_inf hM hpR hS]
    congr 1
    ext r
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hr | hr, hrS⟩
      · rw [hr] at hrS
        exact absurd hrS hpSn
      · exact hr
    · intro hr
      exact ⟨Or.inr hr, hRS hr⟩
  rw [e] at key
  exact key

/-- The quasinilpotent part of Corollary 8.2(e): elements of `P` with `1`-dimensional gaps are
comparable. -/
theorem downset_chain (hqn : spectralRadius ℂ T = 0) {p q : P} {S S' : Set P}
    (hS : IsLowerSet S) (hS' : IsLowerSet S') (hpS : p ∉ S) (hqS' : q ∉ S')
    (hpSi : IsLowerSet (insert p S)) (hqSi : IsLowerSet (insert q S'))
    (h1 : IsDimOneCover T (M S) (M (insert p S))) (h2 : IsDimOneCover T (M S') (M (insert q S'))) :
    p ≤ q ∨ q ≤ p := by
  by_contra hpq
  rw [not_or] at hpq
  obtain ⟨hnpq, hnqp⟩ := hpq
  have e1 := oneCover_zero hqn h1
  have e2 := oneCover_zero hqn h2
  have hB := isLowerSet_belowTwo p q
  have hpB : p ∉ belowTwo p q := fun hp => Or.elim hp (lt_irrefl p) fun h' => hnpq h'.le
  have hqB : q ∉ belowTwo p q := fun hq => Or.elim hq (fun h' => hnqp h'.le) (lt_irrefl q)
  have hpBi := isLowerSet_insert_belowTwo_left p q
  have hqBi := isLowerSet_insert_belowTwo_right p q
  have f1 := transfer_down h hfin hM hS hpSi (isLowerSet_insert_inter hpSi hpBi) hpS
    Set.inter_subset_left e1
  have f2 := transfer_up h hfin hM (hS.inter hB) hB (isLowerSet_insert_inter hpSi hpBi) hpB
    Set.inter_subset_right f1
  have g1 := transfer_down h hfin hM hS' hqSi (isLowerSet_insert_inter hqSi hqBi) hqS'
    Set.inter_subset_left e2
  have g2 := transfer_up h hfin hM (hS'.inter hB) hB (isLowerSet_insert_inter hqSi hqBi) hqB
    Set.inter_subset_right g1
  have heq := ds_inj hM hpBi hqBi (upper_unique h hfin f2 g2)
  have hp : p ∈ insert q (belowTwo p q) := by
    rw [← heq]
    exact Set.mem_insert p _
  rcases hp with hp | hp
  · exact hnpq hp.le
  · exact hpB hp

end Downset

end Nec

section Chains

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- Corollary 8.2(a), first part: every maximal chain of `Lat T` contains an `∞`-cover. -/
theorem chain_has_inf (hinf : ¬ FiniteDimensional ℂ H) {n : ℕ} {c : ℕ → Submodule ℂ H}
    (hc : IsCoverChain T ⊥ ⊤ n c) : ∃ i < n, IsInfCover T (c i) (c (i + 1)) := by
  obtain ⟨h0, hn, hcov⟩ := hc
  by_contra hno
  have hfd : ∀ i < n, FiniteDimensional ℂ ↥(c (i + 1) ⊓ (c i)ᗮ) := by
    intro i hi
    by_contra hnf
    exact hno ⟨i, hi, hcov i hi, hnf⟩
  have key := finiteDimensional_chain_gap (fun i hi => (hcov i hi).1.1) (cover_chain_mono hcov)
    hfd n le_rfl
  rw [hn, h0, Submodule.bot_orthogonal_eq_top, inf_top_eq] at key
  exact hinf (LinearEquiv.finiteDimensional Submodule.topEquiv)

/-- Corollary 8.2(a), second part: if one maximal chain of `[a, b]` consists of `1`-covers, so do
all maximal chains of `[a, b]`. -/
theorem chain_all_one {a b : Submodule ℂ H} {n m : ℕ} {c d : ℕ → Submodule ℂ H}
    (hc : IsCoverChain T a b n c) (hd : IsCoverChain T a b m d)
    (hall : ∀ i < n, IsDimOneCover T (c i) (c (i + 1))) :
    ∀ i < m, IsDimOneCover T (d i) (d (i + 1)) := by
  obtain ⟨hc0, hcn, hccov⟩ := hc
  obtain ⟨hd0, hdm, hdcov⟩ := hd
  have hfd : ∀ i < n, FiniteDimensional ℂ ↥(c (i + 1) ⊓ (c i)ᗮ) := fun i hi =>
    Module.finite_of_finrank_pos (by rw [(hall i hi).2]; exact one_pos)
  have hgap : FiniteDimensional ℂ ↥(b ⊓ aᗮ) := by
    have := finiteDimensional_chain_gap (fun i hi => (hccov i hi).1.1) (cover_chain_mono hccov)
      hfd n le_rfl
    rwa [hcn, hc0] at this
  intro i hi
  have hdmono := cover_chain_mono hdcov
  have hle : d (i + 1) ⊓ (d i)ᗮ ≤ b ⊓ aᗮ := by
    refine inf_le_inf ?_ (Submodule.orthogonal_le ?_)
    · rw [← hdm]
      exact hdmono (i + 1) m (by omega) le_rfl
    · rw [← hd0]
      exact hdmono 0 i (by omega) (by omega)
  have : FiniteDimensional ℂ ↥(d (i + 1) ⊓ (d i)ᗮ) := Submodule.finiteDimensional_of_le hle
  rcases gap_one_or_inf (hdcov i hi) with hr | hr
  · exact ⟨hdcov i hi, hr⟩
  · exact absurd this hr

end Chains

end CorNecProof

open CorNecProof in
/-- **Corollary 8.2(a)–(d)** (version 2), from Theorem 8.1. -/
theorem cor_nec_abcd_of (h : stmt_thm_nec.{u}) : stmt_cor_nec_abcd.{u} := by
  intro H _ _ _ T hinf hfin
  exact ⟨fun n c hc => chain_has_inf hinf hc,
    fun a b n m c d hc hd hall => chain_all_one hc hd hall,
    fun x x' x'' μ h1 h2 => upper_unique h hfin h1 h2,
    fun x x'' x' μ h1 h2 => lower_unique h hfin h1 h2,
    fun A B C hP => pentagon_covers h hfin hP,
    fun a b hMk => mk_covers_inf h hfin hMk⟩

open CorNecProof in
/-- **Corollary 8.2**, last sentence (version 2), from Theorem 8.1. -/
theorem cor_nec_qn_of (h : stmt_thm_nec.{u}) : stmt_cor_nec_qn.{u} := by
  intro H _ _ _ T _ hfin hqn
  exact ⟨fun x x' x'' h1 h2 => qn_upper_unique h hfin hqn h1 h2,
    fun x x'' x' h1 h2 => qn_lower_unique h hfin hqn h1 h2,
    fun a b hall c hc d hd => interval_chain h hfin hqn hall hc hd,
    fun P _ _ M hM p q S S' hS hS' hpS hqS' hpSi hqSi h1 h2 =>
      downset_chain h hfin hM hqn hS hS' hpS hqS' hpSi hqSi h1 h2⟩

open CorNecProof in
/-- **Theorem E** (one-dimensional gaps; version 2), from Theorem 8.1. -/
theorem thmE_of (h : stmt_thm_nec.{u}) : stmt_thmE.{u} := by
  intro H _ _ _ T hfin
  refine ⟨fun x x' μ hx => ⟨fun y hy hxy hx'y => ?_, fun z hz hzx' hzx => ?_⟩,
    fun a b hMk => mk_covers_inf h hfin hMk,
    fun hqn => ⟨fun x x' x'' h1 h2 => qn_upper_unique h hfin hqn h1 h2,
      fun x x'' x' h1 h2 => qn_lower_unique h hfin hqn h1 h2⟩⟩
  · obtain ⟨h1, h2, -⟩ := (h H T hfin x x' μ hx).1 y hy hxy hx'y
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2, -⟩ := (h H T hfin x x' μ hx).2.1 z hz hzx' hzx
    exact ⟨h2, h1⟩

end ISP
