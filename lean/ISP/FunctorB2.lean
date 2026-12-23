import ISP.FunctorB0
import ISP.FunctorStep5b

/-!
# Theorem 9.8 (b): the generator conditions pass from `V` to `𝓡`

Let `P` be the data of Steps 1 and 2 of the proof of Theorem 9.8 and `Q` a choice of the sequences of Step 3, with
`𝓡`, `X`, `S`, `ι = iotaR : V → 𝓡`, `𝒳_m = XM m` and `𝒴_m = YM m` (these are `funX X T r H_m` and `funY X H_m` for
`r = n + 1`). If `gV_m` satisfy the generator conditions in `V` (`VGen`), then `g_m = ι(gV_m)` satisfy them in `𝓡`
(`GenClause`).

* Key step (`S_pow_iotaR_sub_mem`): `S^a ι(s) − ι(z^a s) ∈ 𝒳_m` for `s ∈ V_m`, by induction on `a`, since
  `S ι(s) = ι(z s) + jR (u(s))` with `u(s) ∈ H_m`, `jR (H_m) ⊆ 𝒳_m`, and `S 𝒳_m ⊆ 𝒳_m`.
* `ι(V_m) ⊆ 𝒴_m`, `𝒴_m ⊆ 𝒳_m + ι(V_m)`, `ι(N_m) ⊆ 𝒳_m`, and `ι(s) ∈ 𝒳_m` implies `s ∈ N_m` for `s ∈ V_m`; with the key
  step these turn the five conditions in `V` into the five conditions in `𝓡`.
-/

open ISP.Functor ISP.Functor.Pre

namespace ISP
namespace FunctorB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Type*} [Lattice M] [BoundedOrder M] [Fintype M]

theorem funX_eq {P : Pre H M} (Q : P.Seq) (m : M) : funX (R := ↥Q.R) Q.X P.T (P.n + 1) (P.Hm m) = Q.XM m := rfl

theorem funY_eq {P : Pre H M} (Q : P.Seq) (m : M) : funY (R := ↥Q.R) Q.X (P.Hm m) = Q.YM m := rfl

/-- `S^a ι(s) − ι(z^a s) ∈ 𝒳_m` for `s ∈ V_m`. -/
theorem S_pow_iotaR_sub_mem {P : Pre H M} (Q : P.Seq) {m : M} {s : Vsp P.p P.n} (hs : s ∈ Vm P.c m) (a : ℕ) :
    (Q.S ^ a) (Q.iotaR s) - Q.iotaR ((zop P.p P.n ^ a) s) ∈ Q.XM m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : (Q.S ^ (a + 1)) (Q.iotaR s) - Q.iotaR ((zop P.p P.n ^ (a + 1)) s) =
        Q.S ((Q.S ^ a) (Q.iotaR s) - Q.iotaR ((zop P.p P.n ^ a) s)) +
          Q.jR (uop P.x ((zop P.p P.n ^ a) s)) := by
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, map_sub, Q.S_iotaR]
      abel
    rw [h1]
    exact (Q.XM m).add_mem (Q.XM_le_comap_S m ih)
      (Q.jR_mem_XM (uop_mem P.base P.hx.mem (zop_pow_mem_Vm hs a)))

/-- `ι(s) ∈ 𝒳_m` for `s ∈ N_m`. -/
theorem iotaR_mem_XM_of_mem_N {P : Pre H M} (Q : P.Seq) {m : M} {s : Vsp P.p P.n} (hs : s ∈ P.N m) :
    Q.iotaR s ∈ Q.XM m :=
  Q.map_N_le_XM m ⟨s, hs, rfl⟩

/-- **Theorem 9.8 (b)**, generator form: the generator conditions in `V` give those in `𝓡`, with `g_m = ι(gV_m)`. -/
theorem genClause_of_vgen {P : Pre H M} (Q : P.Seq) {k : M → ℕ} {e : M → M → ℕ} {gV : M → Vsp P.p P.n}
    (hV : VGen P.c P.N k e gV) : GenClause (R := ↥Q.R) Q.X Q.S P.T (P.n + 1) P.Hm k e := by
  refine ⟨fun m => Q.iotaR (gV m), fun m => ?_⟩
  show Q.iotaR (gV m) ∈ Q.YM m ∧
    Q.YM m ≤ Q.XM m ⊔ Submodule.span ℂ (Set.range fun a : Fin (k m) => (Q.S ^ (a : ℕ)) (Q.iotaR (gV m))) ∧
    (Q.S ^ k m) (Q.iotaR (gV m)) ∈ Q.XM m ∧
    (∀ coef : Fin (k m) → ℂ, ∑ a, coef a • (Q.S ^ (a : ℕ)) (Q.iotaR (gV m)) ∈ Q.XM m → coef = 0) ∧
    ∀ m' : M, m ≤ m' → Q.iotaR (gV m) - (Q.S ^ e m m') (Q.iotaR (gV m')) ∈ Q.XM m'
  have hkey : ∀ a : ℕ, (Q.S ^ a) (Q.iotaR (gV m)) - Q.iotaR ((zop P.p P.n ^ a) (gV m)) ∈ Q.XM m :=
    S_pow_iotaR_sub_mem Q (hV.mem m)
  refine ⟨Q.iotaR_mem_YM (hV.mem m), fun y hy => ?_, ?_, fun coef hc => ?_, fun m' hmm' => ?_⟩
  · -- `𝒴_m ⊆ 𝒳_m + span {S^a g_m}`
    obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 (Q.YM_le m hy)
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨n0, hn0, t, ht, hvt⟩ := Submodule.mem_sup.1 (hV.span m hv)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ht
    have hsplit : x + Q.iotaR v =
        (x + Q.iotaR n0 - ∑ a : Fin (k m), c a • ((Q.S ^ (a : ℕ)) (Q.iotaR (gV m)) -
          Q.iotaR ((zop P.p P.n ^ (a : ℕ)) (gV m)))) +
        ∑ a : Fin (k m), c a • (Q.S ^ (a : ℕ)) (Q.iotaR (gV m)) := by
      rw [← hvt, map_add, map_sum]
      simp only [map_smul, smul_sub, Finset.sum_sub_distrib]
      abel
    show x + Q.iotaR v ∈ _
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · refine (Q.XM m).sub_mem ((Q.XM m).add_mem hx (iotaR_mem_XM_of_mem_N Q hn0)) ?_
      exact Submodule.sum_mem _ fun a _ => (Q.XM m).smul_mem _ (hkey a)
    · exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · -- `S^{k(m)} g_m ∈ 𝒳_m`
    have h := (Q.XM m).add_mem (hkey (k m)) (iotaR_mem_XM_of_mem_N Q (hV.nil m))
    rwa [sub_add_cancel] at h
  · -- independence modulo `𝒳_m`
    apply hV.indep m coef
    have hsV : ∑ a, coef a • (zop P.p P.n ^ (a : ℕ)) (gV m) ∈ Vm P.c m :=
      Submodule.sum_mem _ fun a _ => (Vm P.c m).smul_mem _ (zop_pow_mem_Vm (hV.mem m) a)
    refine Q.mem_N_of_mem_XM hsV ?_
    have h2 : Q.iotaR (∑ a, coef a • (zop P.p P.n ^ (a : ℕ)) (gV m)) =
        ∑ a, coef a • (Q.S ^ (a : ℕ)) (Q.iotaR (gV m)) -
          ∑ a, coef a • ((Q.S ^ (a : ℕ)) (Q.iotaR (gV m)) - Q.iotaR ((zop P.p P.n ^ (a : ℕ)) (gV m))) := by
      rw [map_sum]
      simp only [map_smul, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [h2]
    exact (Q.XM m).sub_mem hc (Submodule.sum_mem _ fun a _ => (Q.XM m).smul_mem _ (hkey a))
  · -- naturality
    have hkey' := S_pow_iotaR_sub_mem Q (hV.mem m') (e m m')
    have hN := iotaR_mem_XM_of_mem_N Q (hV.nat m m' hmm')
    have h3 : Q.iotaR (gV m) - (Q.S ^ e m m') (Q.iotaR (gV m')) =
        Q.iotaR (gV m - (zop P.p P.n ^ e m m') (gV m')) -
          ((Q.S ^ e m m') (Q.iotaR (gV m')) - Q.iotaR ((zop P.p P.n ^ e m m') (gV m'))) := by
      rw [map_sub]
      abel
    rw [h3]
    exact (Q.XM m').sub_mem hN hkey'

end FunctorB
end ISP
