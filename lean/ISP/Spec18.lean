import ISP.Spec7

/-!
# Lean statements: admissible assignments and doubling (Section 9 of version 3 of the paper; no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 3 (§9,
"Admissible assignments and doubling", `main.tex` l.1547–1734, with the definition of admissibility at
l.1523–1527). None of these results uses the operator of the preprint [11] (Claude (Anthropic), "A counterexample
to the invariant subspace problem on ℓ²", Hexagon 2612.00240; [10] in version 2 and [7] in version 1).

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec7.lean`).
* A finite lattice is a type `L : Type` with `[Lattice L] [BoundedOrder L] [Fintype L]`. Covers are `a ⋖ b`
  (`CovBy a b`). An assignment of `1` or `∞` to covers is a function `δ : L → L → Bool` (`true` for `1`-covers,
  `false` for `∞`-covers; only values on covers are used).
* Admissibility (`IsAdmissible L δ`) encodes conditions (A1)–(A4) (l.1523–1527, l.1554–1557): the two statements
  of Corollary 8.2(a) and the lattice-theoretic conclusions of Theorem 8.1(a),(b) for quasinilpotent operators.
* Twisted doubling `M[C; R]` (l.1679–1685) has carrier `DoubCarrier M C = {p : M × Bool // p.1 ∈ C ∨ p.2 = false}`,
  with projection `doubProj u = u.val.1` and order `u ≤ v ↔ π u ≤ π v ∧ (u.2 = true → π v ∈ C → v.2 = false →
  R (π u) (π v))`; Day's doubling `M[C]` is the special case `R = fun _ _ => False` (where (R2) is convexity of
  `C`). The lattice structure on `M[C; R]` is proved in Proposition 9.5 (and on `M[C]` for Theorem 9.1); the
  statements below package the lattice and its projection directly on `DoubCarrier M C`.
* `AdmLat` bundles a finite lattice `L : Type` with an assignment `δ`; `IsDoubGen` is the inductive predicate of
  assignments obtained up to isomorphism from the constant assignment `∞` on a lattice with `|L| ≥ 2` by finitely
  many convex doublings satisfying (D1)–(D3).
* Upper semimodularity is the Birkhoff cover condition `u ⋖ a → u ⋖ b → a ≠ b → a ⋖ a ⊔ b` (equivalent to the
  general condition on finite lattices, and used directly in the proofs of Proposition 9.3 and Theorem 9.4); lower
  semimodularity is dual. Every finite modular lattice satisfies both.
* In Theorem 9.4(ii), the computer-search clause for `|L| ≤ 13` is not stated.
-/

namespace ISP

section DoublingDefs

/-! ### Finite-lattice cover assignments and admissibility -/

/-- `a ⋖ b` is a `1`-cover under `δ`. -/
def IsOneCov {L : Type*} [PartialOrder L] (δ : L → L → Bool) (a b : L) : Prop :=
  a ⋖ b ∧ δ a b = true

/-- `a ⋖ b` is an `∞`-cover under `δ`. -/
def IsInfCov {L : Type*} [PartialOrder L] (δ : L → L → Bool) (a b : L) : Prop :=
  a ⋖ b ∧ δ a b = false

/-- A maximal chain `a = c 0 ⋖ c 1 ⋖ ⋯ ⋖ c n = b` of `[a, b]`. -/
def IsMaxChain {L : Type*} [PartialOrder L] (a b : L) (n : ℕ) (c : ℕ → L) : Prop :=
  c 0 = a ∧ c n = b ∧ ∀ i < n, c i ⋖ c (i + 1)

/-- **Admissibility** (conditions (A1)–(A4), l.1523–1527 and l.1554–1557) for an assignment `δ` on the covers of a
finite lattice `L`:
- (A1) every maximal chain of `L` contains an `∞`-cover;
- (A2) if one maximal chain of `[a, b]` consists of `1`-covers, then all do;
- (A3) for every `1`-cover `x ⋖ x'` and `y ≥ x` with `¬ x' ≤ y`, every cover in `[x, y]` is an `∞`-cover,
  `(w, 0) ↦ w`, `(w, 1) ↦ w ⊔ x'` is an order isomorphism `[x, y] × 2 ≃o [x, x' ⊔ y]`, and every `w ⋖ w ⊔ x'` is a
  `1`-cover;
- (A4) dually for `z ≤ x'` with `¬ z ≤ x`. -/
def IsAdmissible (L : Type*) [Lattice L] [BoundedOrder L] (δ : L → L → Bool) : Prop :=
  (∀ n c, IsMaxChain (⊥ : L) ⊤ n c → ∃ i < n, IsInfCov δ (c i) (c (i + 1))) ∧
  (∀ a b, (∃ n c, IsMaxChain a b n c ∧ ∀ i < n, IsOneCov δ (c i) (c (i + 1))) →
    ∀ n c, IsMaxChain a b n c → ∀ i < n, IsOneCov δ (c i) (c (i + 1))) ∧
  (∀ x x' y : L, IsOneCov δ x x' → x ≤ y → ¬ x' ≤ y →
    (∀ a b, x ≤ a → b ≤ y → a ⋖ b → δ a b = false) ∧
    (∃ e : Set.Icc x y × Bool ≃o Set.Icc x (x' ⊔ y),
      (∀ w : Set.Icc x y, (e (w, false)).val = w.val) ∧
      (∀ w : Set.Icc x y, (e (w, true)).val = w.val ⊔ x')) ∧
    ∀ w : L, x ≤ w → w ≤ y → IsOneCov δ w (w ⊔ x')) ∧
  ∀ x x' z : L, IsOneCov δ x x' → z ≤ x' → ¬ z ≤ x →
    (∀ a b, z ≤ a → b ≤ x' → a ⋖ b → δ a b = false) ∧
    (∃ e : Set.Icc z x' × Bool ≃o Set.Icc (z ⊓ x) x',
      (∀ w : Set.Icc z x', (e (w, false)).val = w.val ⊓ x) ∧
      (∀ w : Set.Icc z x', (e (w, true)).val = w.val)) ∧
    ∀ w : L, z ≤ w → w ≤ x' → IsOneCov δ (w ⊓ x) w

/-- Order-convex subset of a poset. -/
def IsConvex {L : Type*} [PartialOrder L] (C : Set L) : Prop :=
  ∀ a b c : L, a ∈ C → c ∈ C → a ≤ b → b ≤ c → b ∈ C

/-- Conditions (D1)–(D3) of Theorem 9.1 on a convex subset `C` of `(M, δ)`. -/
def DoubCond {M : Type*} [PartialOrder M] (δ : M → M → Bool) (C : Set M) : Prop :=
  ∀ p q : M, IsOneCov δ p q →
    ¬ (p ∈ C ∧ q ∈ C) ∧
    ((∃ c ∈ C, p ≤ c ∧ ¬ q ≤ c) → p ∈ C) ∧
    ((∃ c ∈ C, c ≤ q ∧ ¬ c ≤ p) → q ∈ C)

/-- Conditions (R1)–(R3) of twisted doubling (l.1679–1682) on `C ⊆ M` and `R : M → M → Prop`. -/
def TwistCond {M : Type*} [PartialOrder M] (C : Set M) (R : M → M → Prop) : Prop :=
  (∀ c d, R c d → c ∈ C ∧ d ∈ C ∧ c < d) ∧
  (∀ c d c' d', R c d → c' ∈ C → d' ∈ C → c' ≤ c → d ≤ d' → R c' d') ∧
  (∀ c u d, c ∈ C → d ∈ C → c < u → u < d → u ∉ C → R c d) ∧
  ∀ c m d, R c d → m ∈ C → c < m → m < d → R c m ∨ R m d

/-! ### Carrier, order, and induced assignment of `M[C; R]` and `M[C]` -/

/-- The underlying set `(M \ C) ⊔ (C × {0, 1})` of a doubling `M[C]` or twisted doubling `M[C; R]`, represented as
`{p : M × Bool // p.1 ∈ C ∨ p.2 = false}` (with `(m, false)` for `m ∉ C`, and `(c, false)`, `(c, true)` for
`c ∈ C`). -/
def DoubCarrier (M : Type*) (C : Set M) : Type _ :=
  {p : M × Bool // p.1 ∈ C ∨ p.2 = false}

/-- The projection `π : M[C; R] → M`. -/
def doubProj {M : Type*} {C : Set M} (u : DoubCarrier M C) : M := u.val.1

/-- The order relation of `M[C; R]` (l.1682–1684): `u ≤ v` iff `π u ≤ π v`, except that `(c, 1) ≤ (d, 0)` (with
`c, d ∈ C`) holds iff `(c, d) ∈ R`. For `R = fun _ _ => False` this is Day's doubling `M[C]`. -/
def twistLE {M : Type*} [PartialOrder M] {C : Set M} (R : M → M → Prop) (u v : DoubCarrier M C) : Prop :=
  u.val.1 ≤ v.val.1 ∧ (u.val.2 = true → v.val.1 ∈ C → v.val.2 = false → R u.val.1 v.val.1)

/-- The vertical cover `f_c = ((c, 0), (c, 1))` for `c ∈ C`. -/
def doubBot {M : Type*} {C : Set M} (c : M) (hc : c ∈ C) : DoubCarrier M C := ⟨(c, false), Or.inl hc⟩

/-- The top element `(c, 1)` of the vertical cover `f_c` for `c ∈ C`. -/
def doubTop {M : Type*} {C : Set M} (c : M) (hc : c ∈ C) : DoubCarrier M C := ⟨(c, true), Or.inl hc⟩

/-- The induced assignment on Day's doubling `M[C]`: `1` on new covers `(c, 0) ⋖ (c, 1)` and `δ_M` on lifts. -/
noncomputable def doubAssign {M : Type*} {C : Set M} (δ : M → M → Bool) (u v : DoubCarrier M C) : Bool := by
  classical exact if u.val.1 = v.val.1 then true else δ u.val.1 v.val.1

/-- The assignment `δ_R` on `M[C; R]`: `1` on vertical covers `f_c` (`π u = π v`) and `∞` on all other covers. -/
noncomputable def twistedAssign {M : Type*} {C : Set M} (u v : DoubCarrier M C) : Bool := by
  classical exact decide (u.val.1 = v.val.1)

/-- A lattice structure on `DoubCarrier M C` whose order is `twistLE R`, with `doubProj` a lattice homomorphism. -/
def IsTwistedLat {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M} (R : M → M → Prop)
    (instL : Lattice (DoubCarrier M C)) (_instB : BoundedOrder (DoubCarrier M C)) : Prop :=
  (∀ u v : DoubCarrier M C, instL.le u v ↔ twistLE R u v) ∧
  (∀ u v : DoubCarrier M C, doubProj (instL.sup u v) = doubProj u ⊔ doubProj v) ∧
  (∀ u v : DoubCarrier M C, doubProj (instL.inf u v) = doubProj u ⊓ doubProj v)

/-- The graph `G(C, R)` on `C` (l.1685): an edge `{c, d}` whenever `(c < d ∨ d < c)` and neither `(c, d)` nor
`(d, c)` lies in `R`. -/
def TwistAdj {M : Type*} [PartialOrder M] (C : Set M) (R : M → M → Prop) (c d : M) : Prop :=
  c ∈ C ∧ d ∈ C ∧ ((c < d ∧ ¬ R c d) ∨ (d < c ∧ ¬ R d c))

/-! ### Bundled finite lattices, doubling-generated assignments, translates and bad pairs -/

/-- A finite lattice `L : Type` equipped with a cover assignment `δ`. -/
structure AdmLat where
  L : Type
  [instLat : Lattice L]
  [instBO : BoundedOrder L]
  [instFin : Fintype L]
  δ : L → L → Bool

attribute [instance] AdmLat.instLat AdmLat.instBO AdmLat.instFin

/-- Isomorphism of finite lattices with cover assignments. -/
def AdmLatIso (A B : AdmLat) : Prop :=
  ∃ e : A.L ≃o B.L, ∀ a b : A.L, a ⋖ b → A.δ a b = B.δ (e a) (e b)

/-- **Doubling-generated** assignments (l.1592–1594): obtained up to isomorphism from the constant assignment `∞` on
a finite lattice with `|L| ≥ 2` by finitely many convex doublings `M ↦ M[C]` satisfying (D1)–(D3). -/
inductive IsDoubGen : AdmLat → Prop
  | base (A : AdmLat) : 2 ≤ Fintype.card A.L → (∀ a b : A.L, a ⋖ b → A.δ a b = false) → IsDoubGen A
  | step (M A : AdmLat) (C : Set M.L) (instL : Lattice (DoubCarrier M.L C))
      (instB : BoundedOrder (DoubCarrier M.L C)) (instF : Fintype (DoubCarrier M.L C)) :
      IsDoubGen M → IsConvex C → DoubCond M.δ C →
      IsTwistedLat (fun _ _ => False) instL instB →
      AdmLatIso (@AdmLat.mk (DoubCarrier M.L C) instL instB instF (doubAssign M.δ)) A →
      IsDoubGen A

/-- Up-translation of a cover `e₁ = (c, d)` to `e₂ = (y, y ⊔ d)` (`y ≥ c`, `¬ d ≤ y`). -/
def IsUpTrans {L : Type*} [Lattice L] (e₁ e₂ : L × L) : Prop :=
  e₁.1 ⋖ e₁.2 ∧ e₂.1 ⋖ e₂.2 ∧ e₁.1 ≤ e₂.1 ∧ ¬ e₁.2 ≤ e₂.1 ∧ e₂.2 = e₂.1 ⊔ e₁.2

/-- Down-translation of a cover `e₁ = (c, d)` to `e₂ = (z ⊓ c, z)` (`z ≤ d`, `¬ z ≤ c`). -/
def IsDownTrans {L : Type*} [Lattice L] (e₁ e₂ : L × L) : Prop :=
  e₁.1 ⋖ e₁.2 ∧ e₂.1 ⋖ e₂.2 ∧ e₂.2 ≤ e₁.2 ∧ ¬ e₂.2 ≤ e₁.1 ∧ e₂.1 = e₂.2 ⊓ e₁.1

/-- The equivalence relation on `1`-covers generated by translation (its classes are `Π(e)`, l.1599–1601). -/
def SameClass (L : Type*) [Lattice L] (δ : L → L → Bool) : (L × L) → (L × L) → Prop :=
  Relation.EqvGen fun e₁ e₂ =>
    IsOneCov δ e₁.1 e₁.2 ∧ IsOneCov δ e₂.1 e₂.2 ∧ (IsUpTrans e₁ e₂ ∨ IsDownTrans e₁ e₂)

/-- A **bad pair** (l.1609–1610): two `1`-covers `f = (f⁻, f⁺)` and `g = (g⁻, g⁺)` in the same class `Π(e)` with
`f⁺ ≤ g⁻`. -/
def HasBadPair (L : Type*) [Lattice L] (δ : L → L → Bool) : Prop :=
  ∃ f g : L × L, IsOneCov δ f.1 f.2 ∧ IsOneCov δ g.1 g.2 ∧ SameClass L δ f g ∧ f.2 ≤ g.1

/-- An assignment is **bad-pair-free** if no translation class of `1`-covers contains a bad pair. -/
def BadPairFree (L : Type*) [Lattice L] (δ : L → L → Bool) : Prop :=
  ¬ HasBadPair L δ

/-- Upper semimodularity on a finite lattice (Birkhoff cover condition: `u ⋖ a, u ⋖ b, a ≠ b ⇒ a ⋖ a ⊔ b`). -/
def IsUpperSemimod (L : Type*) [Lattice L] : Prop :=
  ∀ u a b : L, u ⋖ a → u ⋖ b → a ≠ b → a ⋖ a ⊔ b

/-- Lower semimodularity on a finite lattice (dual Birkhoff cover condition: `a ⋖ v, b ⋖ v, a ≠ b ⇒ a ⊓ b ⋖ a`). -/
def IsLowerSemimod (L : Type*) [Lattice L] : Prop :=
  ∀ v a b : L, a ⋖ v → b ⋖ v → a ≠ b → a ⊓ b ⋖ a

/-- The `14`-element twisted doubling `H_2 = 2^3[C; R]` of Example 9.6 (l.1709–1713): `M = Fin 3 → Bool`,
`C` = the six atoms and coatoms (`x ≠ ⊥ ∧ x ≠ ⊤`), `R = {(1, 13)}` where `1` is the atom `fun i => decide (i = 0)`
and `13` is the coatom `fun i => decide (i ≠ 2)` above it. -/
def h2C : Set (Fin 3 → Bool) := {x | x ≠ ⊥ ∧ x ≠ ⊤}

def h2R (c d : Fin 3 → Bool) : Prop :=
  c = (fun i => decide (i = 0)) ∧ d = (fun i => decide (i ≠ 2))

end DoublingDefs

/-! ### Section 9 statements -/

/-- **Theorem 9.1** (version 3, `thm:F3`, l.1559–1567): for a finite lattice `M` and convex `C ⊆ M`, Day's doubling
`M[C]` is a lattice with `π` a lattice homomorphism; if `(M, δ_M)` is admissible, then `(M[C], δ)` is admissible iff
`C` satisfies (D1)–(D3). -/
def stmt_thm_F3 : Prop :=
  ∀ (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (δ : M → M → Bool) (C : Set M),
    IsConvex C →
    ∃ (instL : Lattice (DoubCarrier M C)) (instB : BoundedOrder (DoubCarrier M C)),
      IsTwistedLat (fun _ _ => False) instL instB ∧
      (IsAdmissible M δ →
        (@IsAdmissible (DoubCarrier M C) instL instB (doubAssign δ) ↔ DoubCond δ C))

/-- **Lemma 9.2** (version 3, `lem:badpairinv`, l.1612–1614): every doubling-generated assignment is bad-pair-free. -/
def stmt_lem_badpairinv : Prop :=
  ∀ A : AdmLat, IsDoubGen A → BadPairFree A.L A.δ

/-- **Proposition 9.3** (version 3, `prop:S1semimod`, l.1624–1627): if `(L, δ)` is admissible and `L` is upper or
lower semimodular (for instance modular), then `(L, δ)` is bad-pair-free; in fact every maximal chain of `L` contains
exactly one cover from each class `Π(e)`. -/
def stmt_prop_S1semimod : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (δ : L → L → Bool),
    IsAdmissible L δ → (IsUpperSemimod L ∨ IsLowerSemimod L) →
    BadPairFree L δ ∧
    ∀ (e : L × L), IsOneCov δ e.1 e.2 →
      ∀ n c, IsMaxChain (⊥ : L) ⊤ n c →
        ∃! i : Fin n, SameClass L δ e (c i.val, c (i.val + 1))

/-- **Proposition 9.5** (version 3, `prop:twisted`, l.1686–1690): under (R1)–(R3), `M[C; R]` is a lattice and `π` is
a lattice homomorphism; if `|M| ≥ 2`, `δ_R` is admissible, the classes of its `1`-covers are `{f_c : c ∈ K}` for the
connected components `K` of `G(C, R)`, `f_c⁺ ≤ f_d⁻ ↔ (c, d) ∈ R`, and if some component of `G(C, R)` contains a pair
in `R`, then `δ_R` is not doubling-generated. -/
def stmt_prop_twisted : Prop :=
  ∀ (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (C : Set M) (R : M → M → Prop),
    TwistCond C R →
    ∃ (instL : Lattice (DoubCarrier M C)) (instB : BoundedOrder (DoubCarrier M C))
      (instF : Fintype (DoubCarrier M C)),
      IsTwistedLat R instL instB ∧
      (2 ≤ Fintype.card M →
        @IsAdmissible (DoubCarrier M C) instL instB twistedAssign ∧
        (∀ (c d : M) (hc : c ∈ C) (hd : d ∈ C),
          @SameClass (DoubCarrier M C) instL twistedAssign
            (doubBot c hc, doubTop c hc) (doubBot d hd, doubTop d hd) ↔
          Relation.ReflTransGen (TwistAdj C R) c d) ∧
        (∀ (c d : M) (hc : c ∈ C) (hd : d ∈ C),
          instL.le (doubTop c hc) (doubBot d hd) ↔ R c d) ∧
        ((∃ c d, R c d ∧ Relation.ReflTransGen (TwistAdj C R) c d) →
          ¬ IsDoubGen (@AdmLat.mk (DoubCarrier M C) instL instB instF twistedAssign)))

/-- **Example 9.6** (version 3, `ex:H2`, l.1709–1713): `h2C` and `h2R` on `2^3 = Fin 3 → Bool` satisfy (R1)–(R3);
`H_2 = 2^3[h2C; h2R]` is a `14`-element lattice whose assignment `δ_R` is admissible and not doubling-generated. -/
def stmt_ex_H2 : Prop :=
  TwistCond h2C h2R ∧
  ∃ (instL : Lattice (DoubCarrier (Fin 3 → Bool) h2C))
    (instB : BoundedOrder (DoubCarrier (Fin 3 → Bool) h2C))
    (instF : Fintype (DoubCarrier (Fin 3 → Bool) h2C)),
    IsTwistedLat h2R instL instB ∧
    @Fintype.card (DoubCarrier (Fin 3 → Bool) h2C) instF = 14 ∧
    @IsAdmissible (DoubCarrier (Fin 3 → Bool) h2C) instL instB twistedAssign ∧
    ¬ IsDoubGen (@AdmLat.mk (DoubCarrier (Fin 3 → Bool) h2C) instL instB instF twistedAssign)

/-- **Theorem 9.4** (version 3, `thm:doubling`, l.1643–1653, without the computer-search clause `|L| ≤ 13`):
(i) every doubling-generated assignment is admissible and bad-pair-free;
(ii) if every admissible assignment on every quotient lattice of `L` (including `L`) is bad-pair-free, then every
admissible assignment on `L` is doubling-generated; this holds if `L` is upper or lower semimodular (in particular
modular);
(iii) there is an admissible assignment on a `14`-element lattice that is not doubling-generated. -/
def stmt_thm_doubling : Prop :=
  (∀ A : AdmLat, IsDoubGen A → IsAdmissible A.L A.δ ∧ BadPairFree A.L A.δ) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L],
    (∀ (Q : Type) [Lattice Q] [BoundedOrder Q] [Fintype Q] (φ : LatticeHom L Q),
      Function.Surjective φ → ∀ δQ, IsAdmissible Q δQ → BadPairFree Q δQ) →
    ∀ δ, IsAdmissible L δ → IsDoubGen ⟨L, δ⟩) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L],
    (IsUpperSemimod L ∨ IsLowerSemimod L) →
    ∀ δ, IsAdmissible L δ → IsDoubGen ⟨L, δ⟩) ∧
  (∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] [IsModularLattice L],
    ∀ δ, IsAdmissible L δ → IsDoubGen ⟨L, δ⟩) ∧
  ∃ A : AdmLat, Fintype.card A.L = 14 ∧ IsAdmissible A.L A.δ ∧ ¬ IsDoubGen A

end ISP
