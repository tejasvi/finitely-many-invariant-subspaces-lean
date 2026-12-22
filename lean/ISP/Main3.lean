import ISP.Main2
import ISP.DistDecay
import ISP.DistTestVec
import ISP.HatStar
import ISP.DistW2
import ISP.DistTVBase
import ISP.DistTransport
import ISP.DistOp
import ISP.DistLimits
import ISP.DistTriPow
import ISP.DistStep1
import ISP.DistStep2
import ISP.DistRealizes
import ISP.DistDataExists

/-!
# Theorem D (Theorem 8.4), sufficiency and full equivalence, and §7, assembled

For the construction of [10] (`ISP/Spec16.lean`), Lemma 7.1 is in `ISP/DistDecay.lean`, Lemma 7.2 in
`ISP/DistTestVec.lean`, the adjoint compatibility of `B ↦ B̂` in `ISP/HatStar.lean`, the adjoint level estimate in
`ISP/LevelEstimateAdj.lean`, Lemma 7.3 at finite stages in `ISP/DistW2*.lean`, and `TVBase` for the operator of the
construction in `ISP/DistTVBase.lean`.

For the general construction of Theorem 8.4 (`ISP/Spec16.lean`), the transport to `ℓ²` and the down-set lattice
isomorphism are in `ISP/DistTransport.lean`, the block operator and its quasinilpotence in `ISP/DistOp*.lean`, the
ultrafilter limit operators of Lemma 7.3 and Remark 7.4 in `ISP/DistLimits.lean`, the power bound for block upper
triangular operators in `ISP/DistTriPow.lean`, the case `p_N ∈ Ξ`, Step 1, Step 2 and the induction on initial
segments in `ISP/DistCaseOne.lean`, `ISP/DistStep1*.lean`, `ISP/DistStep2.lean` and `ISP/DistRealizes.lean`, and
the choice of data in `ISP/DistDataExists.lean`. They are assembled below into Theorem D (Theorem 8.4), both in
general form (from `stmt_tv_supply`) and relative to `stmt_A5_exists` (the paper's input from [10] via (P5)–(P7)).
-/

namespace ISP

/-- **Lemma 7.3** (a), (b) for the construction under `(S_u)`, at finite stages. -/
theorem w2_construction : stmt_W2_construction :=
  w2_construction_of testvectors hat_star

/-- The operator of the construction under (Q) and `(S_u)`, if transitive, has the properties `TVBase`. -/
theorem tvbase_construction : stmt_tvbase_construction :=
  tvbase_construction_of w2_construction

/-- **Lemma 7.1** (prescribed decay of powers with `TVBase`), relative to `stmt_A5_exists`. -/
theorem tv_supply (hA5 : stmt_A5_exists) : stmt_tv_supply :=
  tv_supply_of hA5 decay_construction tvbase_construction

/-- The case `p_N ∈ Ξ` of the proof of Theorem 8.4. -/
theorem dist_case_one : stmt_dist_case_one :=
  dist_case_one_of tv_limits

/-- Step 1 of the proof of Theorem 8.4. -/
theorem dist_step1 : stmt_dist_step1 :=
  dist_step1_of tv_limits weak_lim

/-- The operator `DistData.op` of Theorem 8.4 realizes `P` through the blocks. -/
theorem dist_realizes : stmt_dist_realizes :=
  dist_realizes_of dist_case_one dist_step1 dist_step2

/-- **Theorem 8.4** (Theorem D), sufficiency, general form (from `stmt_tv_supply`). -/
theorem thmDist_suff_of_supply (hsup : stmt_tv_supply) : stmt_thmDist_suff :=
  thmDist_suff_of hsup dist_qn dist_realizes dist_transport

/-- **Theorem D** (Theorem 8.4), full iff, general form (from `stmt_tv_supply`). -/
theorem thmDist_of_supply (hsup : stmt_tv_supply) : stmt_thmDist :=
  thmDist_of thmD_nec (thmDist_suff_of_supply hsup) realizes_downsetIso

/-- **Theorem 8.4** (Theorem D), sufficiency, relative to `stmt_A5_exists` (the input from [10]). -/
theorem thmDist_suff (hA5 : stmt_A5_exists) : stmt_thmDist_suff :=
  thmDist_suff_of_supply (tv_supply hA5)

/-- **Theorem D** (Theorem 8.4), full iff, relative to `stmt_A5_exists` (the input from [10]). -/
theorem thmDist (hA5 : stmt_A5_exists) : stmt_thmDist :=
  thmDist_of thmD_nec (thmDist_suff hA5) realizes_downsetIso

end ISP
