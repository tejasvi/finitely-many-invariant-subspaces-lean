import ISP.FunctorMain
import ISP.FunctorGlueC
import ISP.FunctorIIIC
import ISP.FunctorIIID2
import ISP.FunctorIIIE

/-!
# Theorem 9.8 and its consequences

Theorem 9.8 for the functor of a gap datum (`thm_functor_gap`) follows from the presentation of the functor
(`gap_presentation`). With it:
* Theorem 9.1 (iii) ⇒ (i) holds relative to the input from Lemma 9.7 (`thm_gap_iii_i`), and, for gap data whose
  lattice `M` is distributive, relative to the construction of [10] (`thm_gap_iii_i_dist`);
* the gap assignments of Corollary 9.2(a), the first assignment of Corollary 9.2(b), and Examples 9.3 and 9.4 are
  realized by quasinilpotent operators on `ℓ²`, relative to the construction of [10] (`gapcases_a_real`,
  `gapcases_b_real`, `ex_H2_real`, `ex_sixteen_real`).
-/

namespace ISP

/-- **Theorem 9.8** (`thm:functor`) for the functor of a gap datum. -/
theorem thm_functor_gap : stmt_thm_functor_gap := Functor.thm_functor_gap_of_pres gap_presentation

/-- **Theorem 9.1 (iii) ⇒ (i)**, relative to the input from Lemma 9.7. -/
theorem thm_gap_iii_i (hG : stmt_genpos_exists) : stmt_thm_gap_iii_i := thm_gap_iii_i_of thm_functor_gap hG

/-- **Theorem 9.1 (iii) ⇒ (i)** for gap data whose lattice `M` is distributive, relative to the construction
of [10]. -/
theorem thm_gap_iii_i_dist (hA5 : stmt_A5_exists) : stmt_thm_gap_iii_i_dist :=
  thm_gap_iii_i_dist_of thm_functor_gap hA5

/-- **Corollary 9.2(a)**. -/
theorem gapcases_a_real : stmt_gapcases_a_real := gapcases_a_real_of thm_functor_gap

/-- **Corollary 9.2(b)**, first assignment. -/
theorem gapcases_b_real : stmt_gapcases_b_real := gapcases_b_real_of thm_functor_gap

/-- **Example 9.3**. -/
theorem ex_H2_real : stmt_ex_H2_real := ex_H2_real_of thm_functor_gap

/-- **Example 9.4**. -/
theorem ex_sixteen_real : stmt_ex_sixteen_real := ex_sixteen_real_of thm_functor_gap

end ISP
