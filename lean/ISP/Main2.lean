import ISP.Main
import ISP.PentagonLast
import ISP.DisjointChain
import ISP.KClassStep
import ISP.KConstruction
import ISP.KExamples
import ISP.ConstructionV1
import ISP.ConstructionV2

/-!
# Theorem 6.7 (last sentence), Proposition 5.6, the class `𝒦` and the results for the construction of [10], assembled

The last sentence of Theorem 6.7 (general form) is in `ISP/PentagonLast.lean`, Proposition 5.6 (general form) in
`ISP/DisjointChain*.lean`, and the induction steps of Lemma 5.5 and Theorem 5.7 for the class `𝒦` (Definition 5.4) in
`ISP/KClass*.lean`; the step (K4) uses Proposition 5.6, and Theorem 5.7 is assembled below. Example 5.8 (i) and (iii)
follow from Theorem 5.7 (`ISP/KExamples*.lean`). For data satisfying the description of the construction of [10] in
§2.3, (P1)–(P4), (S) and (Q) whose operator is transitive, `ISP/KConstruction.lean` gives the properties used in §5.3,
hence Theorem 5.7 and Example 5.8 for that operator (assembled below), and `ISP/ConstructionV1.lean` gives the last
sentence of Proposition 5.1, the example of Lemma 6.5 and Theorem 6.7 for that operator, and
`ISP/ConstructionV2.lean` gives Corollary 3.2 and Proposition 5.6 for that operator.
-/

namespace ISP

/-- The induction step (K4) of Lemma 5.5 and Theorem 5.7, from Proposition 5.6. -/
theorem K_union : stmt_K_union :=
  K_union_of prop_disjoint_gen.{0}

/-- **Lemma 5.5** and **Theorem 5.7** (the class `𝒦`), general form. -/
theorem thm_K : stmt_thm_K :=
  thm_K_of K_union

/-- **Theorem 5.7** for the class `𝒦` built from the operator of the construction. -/
theorem thm_K_construction : stmt_thm_K_construction :=
  thm_K_construction_of thm_K

/-- **Example 5.8** (i) and (iii), general form. -/
theorem ex_K : stmt_ex_K :=
  ex_K_of thm_K

/-- **Example 5.8** (i) and (iii) for the operator of the construction. -/
theorem ex_K_construction : stmt_ex_K_construction :=
  ex_K_construction_of ex_K

end ISP
