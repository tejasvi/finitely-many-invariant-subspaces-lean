import ISP.Spec17
import ISP.KConstruction
import ISP.KClassStep
import ISP.DisjointChain
import ISP.WotCluster

/-!
# Corollary 3.2 and Proposition 5.6 for the operators of the construction of [10]

Let the data `c` satisfy the facts (P1)–(P4) and condition (S) (`IsA5Construction c`), and let `A` be transitive.

* **Corollary 3.2**: Lemma 3.1 gives unit vectors `ξ`, `ζ ∈ K_1` with persistent powers along `m_{n+1}`. The general
  form, applied on `ℓ²` to `J_1 ξ` and `J_1 ζ`, gives a WOT cluster point and the properties of all of them; its last
  clause (for transitive `A`) gives `ker W = 0` and `ran W` dense.
* **Proposition 5.6**, under (Q): `A` has the properties `IsKBase` of §5.3, and Theorem 5.7 gives, for
  `(P₁, T₁, c_*) ∈ 𝒦`, that `c_* ≥ 0`, that `‖T₁^k‖ ≤ C k^N c_*^k ∑_{s ≤ N} ‖A^{k−s}‖` for `k ≥ N = |P₁|`, and that
  `T₁` realizes `P₁`. The general form then applies on the separable space `ℓ²`.
-/

namespace ISP

open scoped InnerProductSpace

/-- **Corollary 3.2** for the operator of the construction, if it is transitive. -/
theorem cor_W_construction : stmt_cor_W_construction := by
  intro c hc htr
  obtain ⟨-, ξ, ζ, hξ, hζ, hpers⟩ := lem_persistent_of level_estimate c hc
  have hp : ∀ n, 0 < ‖c.A ^ mSeq c.D (n + 1)‖ ∧
      ‖c.A ^ mSeq c.D (n + 1)‖ / 2 ≤ RCLike.re ⟪c.J 1 ζ, (c.A ^ mSeq c.D (n + 1)) (c.J 1 ξ)⟫_ℂ :=
    fun n => hpers (n + 1) (by omega)
  obtain ⟨hex, hall⟩ :=
    cor_W_gen.{0} ell2 c.A (fun n => mSeq c.D (n + 1)) (c.J 1 ξ) (c.J 1 ζ) hp
  refine ⟨ξ, ζ, hξ, hζ, hp, hex, fun W hW => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall W hW
  exact ⟨h1, h2, h3 htr⟩

/-- **Proposition 5.6** for the operator of the construction, under (Q), if it is transitive. -/
theorem prop_disjoint_construction : stmt_prop_disjoint_construction := by
  intro c hc hQ htr t κ n ht hκ hn
  have := ThmABProof.ell2_separableSpace
  obtain ⟨hinf, -, hnorm, -, m, ξ, ζ, hm, hξ, hζ, hpers, hrat⟩ := isKBase_construction c hc hQ htr
  obtain ⟨hcs, ⟨-, hreal, C, hC⟩, -, -⟩ :=
    (thm_K_construction_of (thm_K_of (K_union_of prop_disjoint_gen.{0})) c hc hQ htr t ht).1
  obtain ⟨hdec, hrl⟩ := prop_disjoint_gen.{0} ell2 t.K c.A m ξ ζ t.T C t.cstar κ (Nat.card t.P) n
    hinf htr hnorm hm hξ hζ hpers hrat hcs hC hκ hn
  exact ⟨hdec, hrl t.P t.Kp hreal⟩

end ISP
