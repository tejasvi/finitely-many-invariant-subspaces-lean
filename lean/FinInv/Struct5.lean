import FinInv.Struct4

/-!
# Theorem 3.1, "only if", Step 2: independence of the congruences `θ_μ`, by the median lemma

With the median `m(x, y, z) = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)` (so `m(u, u, v) = u`, `m(u, v, v) = v`,
`m(u, z, u) = u`), let `α` be a congruence with `u α v` and `u = z_0, …, z_n = v` a path of single steps. The elements
`w_j = m(u, z_j, v)` form a path from `u` to `v` whose steps lie in the congruence of the original step and in `α`
(each `w_j` is `α`-related to `m(u, z_j, u) = u`).
* `th_inter`: `θ_μ ∩ θ_ν = 0` for `μ ≠ ν`, since a nontrivial congruence relates the two elements of some cover, which
  would be a `μ`-cover and a `ν`-cover.
* `thc_inter`: `θ_μ ∩ θ^μ = 0` (`α = θ_μ`, a path with labels `≠ μ`: each step is trivial by `th_inter`).
* `inter_thc`: `⋂_{μ ∈ Λ} θ^μ = 0` for `Λ ≠ ∅` (`labs t` is the finite set `Λ` of finite labels): by induction on
  the set of labels of a path, using `α = θ^μ` to make the `μ`-steps trivial.
-/

namespace FinInv
namespace Struct

open ISP ISP.Gap

variable {L : Type*} [Lattice L] {t : L → L → WithTop ℂ}

/-- The median `m(x, y, z) = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)`. -/
def med (x y z : L) : L := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)

lemma med_left (u v : L) : med u u v = u :=
  le_antisymm (sup_le (sup_le inf_le_left inf_le_left) inf_le_right)
    ((inf_idem u).ge.trans (le_sup_left.trans le_sup_left))

lemma med_right (u v : L) : med u v v = v :=
  le_antisymm (sup_le (sup_le inf_le_right inf_le_left) inf_le_left)
    ((inf_idem v).ge.trans (le_sup_right.trans le_sup_left))

lemma med_same (u z : L) : med u z u = u :=
  le_antisymm (sup_le (sup_le inf_le_left inf_le_right) inf_le_left) ((inf_idem u).ge.trans le_sup_right)

lemma med_cong {θ : L → L → Prop} (hθ : IsLatCong θ) {x x' y y' z z' : L} (hx : θ x x') (hy : θ y y')
    (hz : θ z z') : θ (med x y z) (med x' y' z') :=
  latCong_sup hθ (latCong_sup hθ (latCong_inf hθ hx hy) (latCong_inf hθ hy hz)) (latCong_inf hθ hz hx)

omit [Lattice L] in
/-- A map sending each step to a path (or to a single point) sends paths to paths. -/
lemma rtg_map {R P : L → L → Prop} (f : L → L)
    (h : ∀ a b, R a b → f a = f b ∨ Relation.ReflTransGen P (f a) (f b)) {a b : L}
    (hab : Relation.ReflTransGen R a b) : Relation.ReflTransGen P (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases h _ _ hbc with h' | h'
    · rw [← h']; exact ih
    · exact ih.trans h'

omit [Lattice L] in
lemma rtg_eq_of_false {R : L → L → Prop} (hR : ∀ a b, ¬ R a b) {a b : L} (h : Relation.ReflTransGen R a b) :
    a = b := by
  induction h with
  | refl => rfl
  | tail _ hbc _ => exact absurd hbc (hR _ _)

/-- Along a path from `u` to `v`, `m(u, ·, v)` takes values `α`-related to `u` for every congruence `α ∋ (u, v)`. -/
lemma med_rel {α : L → L → Prop} (hα : IsLatCong α) {u v : L} (huv : α u v) (z : L) : α (med u z v) u := by
  have := med_cong hα (hα.1.refl u) (hα.1.refl z) (hα.1.symm huv)
  rwa [med_same] at this

lemma th_single (μ : ℂ) {a b : L} (h : MStep t μ a b) : Th t μ a b := Relation.ReflTransGen.single h

/-- The finite set `Λ` of the finite labels of `t`. -/
noncomputable def labs [Fintype L] (t : L → L → WithTop ℂ) : Finset ℂ := by
  classical
  exact (Finset.univ.filter (fun p : L × L => p.1 ⋖ p.2 ∧ t p.1 p.2 ≠ ⊤)).image
    (fun p => (t p.1 p.2).untopD 0)

lemma mem_labs [Fintype L] {μ : ℂ} : μ ∈ labs t ↔ ∃ x y : L, IsMuCov t μ x y := by
  classical
  unfold labs
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hc, hne⟩, rfl⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hne
    refine ⟨x, y, hc, ?_⟩
    rw [← ha, WithTop.untopD_coe]
  · rintro ⟨x, y, hc, ht⟩
    exact ⟨x, y, ⟨hc, by rw [ht]; exact WithTop.coe_ne_top⟩, by rw [ht, WithTop.untopD_coe]⟩

/-- A single step whose label lies in `S`. -/
def SStep (t : L → L → WithTop ℂ) (S : Finset ℂ) (a b : L) : Prop := ∃ ν ∈ S, MStep t ν a b

lemma mstep_mem [Fintype L] {ν : ℂ} {a b : L} (h : MStep t ν a b) : ν ∈ labs t := by
  rcases h with h | h
  · exact mem_labs.2 ⟨a, b, h⟩
  · exact mem_labs.2 ⟨b, a, h⟩

variable [BoundedOrder L]

/-- `θ_μ ∩ θ_ν = 0` for `μ ≠ ν`. -/
lemma th_inter [Fintype L] (hA : Admissible L t) {μ ν : ℂ} (hne : μ ≠ ν) {a b : L} (h1 : Th t μ a b)
    (h2 : Th t ν a b) : a = b := by
  by_contra hab
  have c1 := th_cong hA μ
  have c2 := th_cong hA ν
  have hγ : IsLatCong (fun x y => Th t μ x y ∧ Th t ν x y) :=
    ⟨⟨fun x => ⟨c1.1.refl x, c2.1.refl x⟩, fun h => ⟨c1.1.symm h.1, c2.1.symm h.2⟩,
      fun h h' => ⟨c1.1.trans h.1 h'.1, c2.1.trans h.2 h'.2⟩⟩,
      fun x y z h => ⟨⟨(c1.2 x y z h.1).1, (c2.2 x y z h.2).1⟩, ⟨(c1.2 x y z h.1).2, (c2.2 x y z h.2).2⟩⟩⟩
  have hab' : Th t μ a b ∧ Th t ν a b := ⟨h1, h2⟩
  have hlo : Th t μ (a ⊓ b) b ∧ Th t ν (a ⊓ b) b := by
    have := (hγ.2 a b b hab').2
    rwa [inf_idem] at this
  have hhi : Th t μ (a ⊔ b) b ∧ Th t ν (a ⊔ b) b := by
    have := (hγ.2 a b b hab').1
    rwa [sup_idem] at this
  have hext : Th t μ (a ⊓ b) (a ⊔ b) ∧ Th t ν (a ⊓ b) (a ⊔ b) := hγ.1.trans hlo (hγ.1.symm hhi)
  have hlt : a ⊓ b < a ⊔ b := by
    refine lt_of_le_of_ne (inf_le_left.trans le_sup_left) fun he => hab ?_
    exact le_antisymm (le_sup_left.trans (he.symm.le.trans inf_le_right))
      (le_sup_right.trans (he.symm.le.trans inf_le_left))
  obtain ⟨q, hq, hqle⟩ := exists_covBy_le_of_lt hlt
  have hγq := rel_convex hγ hext hq.le hqle
  exact mucov_ne hne (mucov_of_th hA hγq.1 hq) (mucov_of_th hA hγq.2 hq)

/-- `θ_μ ∩ θ^μ = 0`. -/
lemma thc_inter [Fintype L] (hA : Admissible L t) {μ : ℂ} {u v : L} (h1 : Th t μ u v) (h2 : Thc t μ u v) :
    u = v := by
  have hα := th_cong hA μ
  have hpath := rtg_map (R := NStep t μ) (P := fun _ _ : L => False) (fun z => med u z v) (fun a b hab => by
    left
    obtain ⟨ν, hν, hab⟩ := hab
    have e1 := med_cong (th_cong hA ν) ((th_cong hA ν).1.refl u) (th_single ν hab)
      ((th_cong hA ν).1.refl v)
    have e2 : Th t μ (med u a v) (med u b v) := hα.1.trans (med_rel hα h1 a) (hα.1.symm (med_rel hα h1 b))
    exact th_inter hA (Ne.symm hν) e2 e1) h2
  have := rtg_eq_of_false (fun _ _ h => h) hpath
  simp only [med_left, med_right] at this
  exact this

/-- `⋂_{μ ∈ Λ} θ^μ = 0`, along paths with labels in `S`. -/
lemma inter_thc_aux [Fintype L] (hA : Admissible L t) (S : Finset ℂ) :
    ∀ u v : L, (∀ μ ∈ labs t, Thc t μ u v) → Relation.ReflTransGen (SStep t S) u v → u = v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro u v _ h
    exact rtg_eq_of_false (fun _ _ ⟨_, hν, _⟩ => by simp at hν) h
  | @insert μ S hμS ih =>
    intro u v hall hpath
    by_cases hμ : μ ∈ labs t
    · have hα := thc_cong hA μ
      have huv := hall μ hμ
      have hpath' := rtg_map (R := SStep t (insert μ S)) (P := SStep t S) (fun z => med u z v) (fun a b hab => by
        obtain ⟨ν, hν, hab⟩ := hab
        have e1 := med_cong (th_cong hA ν) ((th_cong hA ν).1.refl u) (th_single ν hab)
          ((th_cong hA ν).1.refl v)
        rcases Finset.mem_insert.1 hν with hνμ | hνS
        · left
          rw [hνμ] at e1
          exact thc_inter hA e1 (hα.1.trans (med_rel hα huv a) (hα.1.symm (med_rel hα huv b)))
        · right
          exact rtg_mono (fun _ _ h => ⟨ν, hνS, h⟩) e1) hpath
      simp only [med_left, med_right] at hpath'
      exact ih u v hall hpath'
    · refine ih u v hall (rtg_mono (fun a b ⟨ν, hν, hab⟩ => ⟨ν, ?_, hab⟩) hpath)
      rcases Finset.mem_insert.1 hν with hνμ | hνS
      · rw [← hνμ] at hμ
        exact absurd (mstep_mem hab) hμ
      · exact hνS

/-- `⋂_{μ ∈ Λ} θ^μ = 0` for `Λ ≠ ∅`. -/
lemma inter_thc [Fintype L] (hA : Admissible L t) (hne : (labs t).Nonempty) {u v : L}
    (h : ∀ μ ∈ labs t, Thc t μ u v) : u = v := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  exact inter_thc_aux hA (labs t) u v h (rtg_mono (fun a b ⟨ν, _, hab⟩ => ⟨ν, mstep_mem hab, hab⟩) (h μ₀ hμ₀))

end Struct
end FinInv
