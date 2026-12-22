import ISP.Spec14

/-!
# Example 5.8: auxiliary constructions

* `attains_of_good`: a triple with the conclusions of Theorem 5.7 on a separable space, with at least one chain
  point, attains its lattice, with infinite-dimensional gaps at the chain points and one-dimensional gaps elsewhere.
* Order isomorphisms `Fin 1 ≃o Unit`, `WithBot (Fin m) ≃o Fin (m + 1)` (`⊥ ↦ 0`, `i ↦ i + 1`) and
  `WithTop (Fin m) ≃o Fin (m + 1)` (`⊤ ↦ m`, `i ↦ i`).
* Separability of the spaces of the triples of (K1)–(K4).
* The chain points of the triples of (K3) and (K4).
* Iterated (K3) steps `botIter`, `topIter`, with the vectors of (K3) chosen by `Classical.epsilon`; their membership
  in `𝒦` and the positions of their chain points.
-/

namespace ISP

open scoped InnerProductSpace

namespace KExamples

section Attains

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A triple with the conclusions of Theorem 5.7, on a separable space and with a chain point, attains its lattice
with infinite-dimensional gaps at the chain points and one-dimensional gaps elsewhere. -/
theorem attains_of_good {A : H →L[ℂ] H} {t : KTriple} (hgood : KGood A t)
    (hsep : TopologicalSpace.SeparableSpace t.K) (hex : ∃ p, t.chain p)
    {P : Type} [PartialOrder P] {big : P → Prop} (e : t.P ≃o P) (he : ∀ p, big (e p) ↔ t.chain p) :
    AttainsWithGaps P big := by
  obtain ⟨-, hprops, hinf, hfin⟩ := hgood
  obtain ⟨p₀, hp₀⟩ := hex
  refine ⟨t, e, hsep, fun hfd => hinf p₀ hp₀ ?_, hprops.2.1, fun p hp => hinf p ((he p).mp hp),
    fun p hp => hfin p fun hc => hp ((he p).mpr hc)⟩
  exact FiniteDimensional.finiteDimensional_submodule (t.Kp p₀)

end Attains

section Iso

/-- `Fin 1 ≃o Unit`. -/
noncomputable def finOneIso : Fin 1 ≃o Unit where
  toEquiv := Equiv.ofUnique (Fin 1) Unit
  map_rel_iff' := fun {a b} =>
    iff_of_true (le_of_eq (Subsingleton.elim _ _)) (le_of_eq (Subsingleton.elim a b))

/-- `⊥ ↦ 0`, `i ↦ i + 1`. -/
def withBotFinFun (m : ℕ) : WithBot (Fin m) → Fin (m + 1)
  | none => 0
  | some i => i.succ

/-- `⊤ ↦ m`, `i ↦ i`. -/
def withTopFinFun (m : ℕ) : WithTop (Fin m) → Fin (m + 1)
  | none => Fin.last m
  | some i => i.castSucc

theorem withBotFinFun_strictMono (m : ℕ) : StrictMono (withBotFinFun m) := by
  intro a b hab
  rcases a with _ | i
  · rcases b with _ | j
    · exact absurd hab (lt_irrefl _)
    · exact Fin.succ_pos j
  · rcases b with _ | j
    · exact absurd hab not_lt_bot
    · exact Fin.succ_lt_succ_iff.mpr (WithBot.coe_lt_coe.mp hab)

theorem withTopFinFun_strictMono (m : ℕ) : StrictMono (withTopFinFun m) := by
  intro a b hab
  rcases a with _ | i
  · exact absurd hab not_top_lt
  · rcases b with _ | j
    · exact Fin.castSucc_lt_last i
    · exact Fin.castSucc_lt_castSucc_iff.mpr (WithTop.coe_lt_coe.mp hab)

theorem withBotFinFun_surjective (m : ℕ) : Function.Surjective (withBotFinFun m) := by
  intro j
  induction j using Fin.cases with
  | zero => exact ⟨none, rfl⟩
  | succ i => exact ⟨some i, rfl⟩

theorem withTopFinFun_surjective (m : ℕ) : Function.Surjective (withTopFinFun m) := by
  intro j
  induction j using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some i, rfl⟩

/-- `WithBot (Fin m) ≃o Fin (m + 1)`: `⊥ ↦ 0` and `i ↦ i + 1`. -/
noncomputable def withBotFin (m : ℕ) : WithBot (Fin m) ≃o Fin (m + 1) :=
  StrictMono.orderIsoOfSurjective (withBotFinFun m) (withBotFinFun_strictMono m)
    (withBotFinFun_surjective m)

/-- `WithTop (Fin m) ≃o Fin (m + 1)`: `⊤ ↦ m` and `i ↦ i`. -/
noncomputable def withTopFin (m : ℕ) : WithTop (Fin m) ≃o Fin (m + 1) :=
  StrictMono.orderIsoOfSurjective (withTopFinFun m) (withTopFinFun_strictMono m)
    (withTopFinFun_surjective m)

theorem withBotFin_bot_val (m : ℕ) : (withBotFin m ⊥).val = 0 := rfl

theorem withBotFin_coe_val (m : ℕ) (i : Fin m) : (withBotFin m i).val = i.val + 1 := rfl

theorem withTopFin_top_val (m : ℕ) : (withTopFin m ⊤).val = m := rfl

theorem withTopFin_coe_val (m : ℕ) (i : Fin m) : (withTopFin m i).val = i.val := rfl

end Iso

section Chain

/-- The (K3) step `1 ⊕ Q`, with a vector as in (K3) when one exists. -/
noncomputable def kBotAuto (t : KTriple) : KTriple :=
  kBot t (Classical.epsilon fun y : t.K => AddBotCond t.T t.Kp y)

/-- The (K3) step `Q ⊕ 1`, with a vector as in (K3) when one exists. -/
noncomputable def kTopAuto (t : KTriple) : KTriple :=
  kTop t (Classical.epsilon fun x : t.K => AddTopCond t.T t.Kp x)

/-- `r` steps `1 ⊕ ·`. -/
noncomputable def botIter (t : KTriple) : ℕ → KTriple
  | 0 => t
  | r + 1 => kBotAuto (botIter t r)

/-- `s` steps `· ⊕ 1`. -/
noncomputable def topIter (t : KTriple) : ℕ → KTriple
  | 0 => t
  | s + 1 => kTopAuto (topIter t s)

theorem chain_kBot_none (t : KTriple) (y : t.K) : ¬ (kBot t y).chain (none : WithBot t.P) := by
  rintro ⟨q, hq, -⟩
  exact WithBot.bot_ne_coe hq

theorem chain_kBot_some (t : KTriple) (y : t.K) (q : t.P) :
    (kBot t y).chain (some q : WithBot t.P) ↔ t.chain q := by
  constructor
  · rintro ⟨q', hq', hc⟩
    have e : q = q' := Option.some.inj hq'
    rw [e]
    exact hc
  · intro hc
    exact ⟨q, rfl, hc⟩

theorem chain_kTop_none (t : KTriple) (x : t.K) : ¬ (kTop t x).chain (none : WithTop t.P) := by
  rintro ⟨q, hq, -⟩
  exact WithTop.top_ne_coe hq

theorem chain_kTop_some (t : KTriple) (x : t.K) (q : t.P) :
    (kTop t x).chain (some q : WithTop t.P) ↔ t.chain q := by
  constructor
  · rintro ⟨q', hq', hc⟩
    have e : q = q' := Option.some.inj hq'
    rw [e]
    exact hc
  · intro hc
    exact ⟨q, rfl, hc⟩

theorem chain_kBotAuto_none (t : KTriple) : ¬ (kBotAuto t).chain (none : WithBot t.P) :=
  chain_kBot_none t _

theorem chain_kBotAuto_some (t : KTriple) (q : t.P) :
    (kBotAuto t).chain (some q : WithBot t.P) ↔ t.chain q :=
  chain_kBot_some t _ q

theorem chain_kTopAuto_none (t : KTriple) : ¬ (kTopAuto t).chain (none : WithTop t.P) :=
  chain_kTop_none t _

theorem chain_kTopAuto_some (t : KTriple) (q : t.P) :
    (kTopAuto t).chain (some q : WithTop t.P) ↔ t.chain q :=
  chain_kTop_some t _ q

end Chain

section Separable

theorem sep_kOne : TopologicalSpace.SeparableSpace kOne.K := by
  show TopologicalSpace.SeparableSpace ℂ
  infer_instance

theorem sep_kBot {t : KTriple} (y : t.K) (h : TopologicalSpace.SeparableSpace t.K) :
    TopologicalSpace.SeparableSpace (kBot t y).K := by
  show TopologicalSpace.SeparableSpace (WithLp 2 (ℂ × t.K))
  infer_instance

theorem sep_kTop {t : KTriple} (x : t.K) (h : TopologicalSpace.SeparableSpace t.K) :
    TopologicalSpace.SeparableSpace (kTop t x).K := by
  show TopologicalSpace.SeparableSpace (WithLp 2 (t.K × ℂ))
  infer_instance

theorem sep_kBotAuto {t : KTriple} (h : TopologicalSpace.SeparableSpace t.K) :
    TopologicalSpace.SeparableSpace (kBotAuto t).K :=
  sep_kBot _ h

theorem sep_kTopAuto {t : KTriple} (h : TopologicalSpace.SeparableSpace t.K) :
    TopologicalSpace.SeparableSpace (kTopAuto t).K :=
  sep_kTop _ h

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

theorem sep_kChain (A : H →L[ℂ] H) (c : ℝ) (n : ℕ) :
    TopologicalSpace.SeparableSpace (kChain A c n).K := by
  show TopologicalSpace.SeparableSpace (PiLp 2 (fun _ : Fin n => H))
  infer_instance

theorem sep_kUnion (A : H →L[ℂ] H) {t : KTriple} (c : ℝ) (n : ℕ)
    (h : TopologicalSpace.SeparableSpace t.K) :
    TopologicalSpace.SeparableSpace (kUnion A t c n).K := by
  show TopologicalSpace.SeparableSpace (WithLp 2 (t.K × PiLp 2 (fun _ : Fin n => H)))
  infer_instance

end Separable

section Iter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H}

theorem inK_kBotAuto (hK : stmt_thm_K) (hA : IsKBase A) {t : KTriple} (ht : InK A t) :
    InK A (kBotAuto t) :=
  InK.bot t _ ht (Classical.epsilon_spec (hK H A hA t ht).2.1)

theorem inK_kTopAuto (hK : stmt_thm_K) (hA : IsKBase A) {t : KTriple} (ht : InK A t) :
    InK A (kTopAuto t) :=
  InK.top t _ ht (Classical.epsilon_spec (hK H A hA t ht).2.2)

/-- `r` steps `1 ⊕ ·` stay in `𝒦`, keep the space separable and shift the chain points up by `r`. -/
theorem botIter_spec (hK : stmt_thm_K) (hA : IsKBase A) {t : KTriple} (ht : InK A t)
    (hsep : TopologicalSpace.SeparableSpace t.K) {m a b : ℕ} (e : t.P ≃o Fin m)
    (he : ∀ p, t.chain p ↔ a ≤ (e p).val ∧ (e p).val < b) (r : ℕ) :
    InK A (botIter t r) ∧ TopologicalSpace.SeparableSpace (botIter t r).K ∧
      ∃ e' : (botIter t r).P ≃o Fin (m + r),
        ∀ p, (botIter t r).chain p ↔ a + r ≤ (e' p).val ∧ (e' p).val < b + r := by
  induction r with
  | zero => exact ⟨ht, hsep, e, he⟩
  | succ r ih =>
    obtain ⟨hin, hsep', e', he'⟩ := ih
    show InK A (kBotAuto (botIter t r)) ∧
      TopologicalSpace.SeparableSpace (kBotAuto (botIter t r)).K ∧
      ∃ e'' : WithBot (botIter t r).P ≃o Fin (m + r + 1),
        ∀ p : WithBot (botIter t r).P, (kBotAuto (botIter t r)).chain p ↔
          a + (r + 1) ≤ (e'' p).val ∧ (e'' p).val < b + (r + 1)
    refine ⟨inK_kBotAuto hK hA hin, sep_kBotAuto hsep',
      e'.withBotCongr.trans (withBotFin (m + r)), ?_⟩
    rintro (_ | q)
    · refine iff_of_false (chain_kBotAuto_none _) fun h => ?_
      have h1 : a + (r + 1) ≤ (withBotFin (m + r) ⊥).val := h.1
      rw [withBotFin_bot_val] at h1
      omega
    · have hc := (chain_kBotAuto_some (botIter t r) q).trans (he' q)
      have hv := withBotFin_coe_val (m + r) (e' q)
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hc.mp h
        have h3 : a + (r + 1) ≤ (withBotFin (m + r) (e' q)).val ∧
            (withBotFin (m + r) (e' q)).val < b + (r + 1) := ⟨by omega, by omega⟩
        exact h3
      · intro h
        have h3 : a + (r + 1) ≤ (withBotFin (m + r) (e' q)).val ∧
            (withBotFin (m + r) (e' q)).val < b + (r + 1) := h
        obtain ⟨h1, h2⟩ := h3
        exact hc.mpr ⟨by omega, by omega⟩

/-- `s` steps `· ⊕ 1` stay in `𝒦`, keep the space separable and keep the chain points (which lie below the new
points when `b ≤ m`). -/
theorem topIter_spec (hK : stmt_thm_K) (hA : IsKBase A) {t : KTriple} (ht : InK A t)
    (hsep : TopologicalSpace.SeparableSpace t.K) {m a b : ℕ} (hbm : b ≤ m) (e : t.P ≃o Fin m)
    (he : ∀ p, t.chain p ↔ a ≤ (e p).val ∧ (e p).val < b) (s : ℕ) :
    InK A (topIter t s) ∧ TopologicalSpace.SeparableSpace (topIter t s).K ∧
      ∃ e' : (topIter t s).P ≃o Fin (m + s),
        ∀ p, (topIter t s).chain p ↔ a ≤ (e' p).val ∧ (e' p).val < b := by
  induction s with
  | zero => exact ⟨ht, hsep, e, he⟩
  | succ s ih =>
    obtain ⟨hin, hsep', e', he'⟩ := ih
    show InK A (kTopAuto (topIter t s)) ∧
      TopologicalSpace.SeparableSpace (kTopAuto (topIter t s)).K ∧
      ∃ e'' : WithTop (topIter t s).P ≃o Fin (m + s + 1),
        ∀ p : WithTop (topIter t s).P, (kTopAuto (topIter t s)).chain p ↔
          a ≤ (e'' p).val ∧ (e'' p).val < b
    refine ⟨inK_kTopAuto hK hA hin, sep_kTopAuto hsep',
      e'.withTopCongr.trans (withTopFin (m + s)), ?_⟩
    rintro (_ | q)
    · refine iff_of_false (chain_kTopAuto_none _) fun h => ?_
      have h1 : (withTopFin (m + s) ⊤).val < b := h.2
      rw [withTopFin_top_val] at h1
      omega
    · have hc := (chain_kTopAuto_some (topIter t s) q).trans (he' q)
      have hv := withTopFin_coe_val (m + s) (e' q)
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hc.mp h
        have h3 : a ≤ (withTopFin (m + s) (e' q)).val ∧ (withTopFin (m + s) (e' q)).val < b :=
          ⟨by omega, by omega⟩
        exact h3
      · intro h
        have h3 : a ≤ (withTopFin (m + s) (e' q)).val ∧ (withTopFin (m + s) (e' q)).val < b := h
        obtain ⟨h1, h2⟩ := h3
        exact hc.mpr ⟨by omega, by omega⟩

end Iter

end KExamples

end ISP
