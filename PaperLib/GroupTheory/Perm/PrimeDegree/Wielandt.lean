/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Perm.PrimeDegree.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Wielandt's Normalizer Quotient Theorem for Prime-Degree Permutation Groups

This module proves Wielandt's normalizer quotient theorem for transitive permutation groups of
prime degree under standard Lean axioms: if $A \le \mathrm{Sym}(\Omega)$ acts pretransitively on
a finite set $\Omega$ of prime cardinality $q$, then $N_{\mathrm{Sym}(\Omega)}(A) / A$ is cyclic
of order dividing $q - 1$.

## Main results

- `Equiv.Perm.wielandt_normalizer_quotient`: if $A \le \mathrm{Sym}(\Omega)$ acts
  pretransitively on a finite set $\Omega$ of prime cardinality $q$, then
  $N_{\mathrm{Sym}(\Omega)}(A) / A$ is cyclic and its cardinality divides $q - 1$.
- `Equiv.Perm.wielandt_intermediate_quotient_dvd`: for any intermediate subgroup
  $A \le G \le N_{\mathrm{Sym}(\Omega)}(A)$, the quotient $G / A$ is cyclic and its cardinality
  divides $q - 1$.
- `Equiv.Perm.wielandt_normalizer_quotient_witness_alternating_fin_five`: concrete witness on
  `Fin 5` with $A = \mathrm{Alt}(\mathrm{Fin}\,5)$, where $N_{\mathrm{Sym}(\mathrm{Fin}\,5)}(A) / A$
  is cyclic of order $2 \mid 5 - 1$.

## References

- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, `ISBN:978-0-12-749650-4`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer, 1996, `doi:10.1007/978-1-4612-0731-3`.
- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007,
  `ISBN:978-0-8218-4342-0`.
- P. M. Neumann, *Transitive permutation groups of prime degree*, Lecture Notes in Mathematics
  **319**, Springer, 1973, 520–535, `doi:10.1007/bfb0065209`.
* Arda Demirhan, Jacob Miller, Yixu Qiu, Thomas J. Tucker, Zheng Zhu, *Transitive and
  non-transitive subgroups of permutation groups*, arXiv:2311.11497 (2023) (source licensed
  under CC BY 4.0).

## Tags

permutation group, prime degree, Wielandt theorem, normalizer quotient, Frattini argument
-/

public section

namespace Equiv.Perm

private lemma factorization_prime_eq_one_of_dvd_factorial
    {q n : ℕ} (hq : q.Prime) (hn_pos : 0 < n) (hqn : q ∣ n) (hnf : n ∣ Nat.factorial q) :
    n.factorization q = 1 := by
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hge : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hn_ne hqn
  have hle : n.factorization q ≤ 1 := by
    refine Nat.le_of_not_lt fun hgt ↦ ?_
    have hq2_dvd : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hn_ne).mpr hgt
    have hq2_fac : q * q ∣ q * Nat.factorial (q - 1) := by
      simpa [sq, Nat.mul_factorial_pred hq.ne_zero] using hq2_dvd.trans hnf
    have hq_pred : q ∣ Nat.factorial (q - 1) := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2_fac
    have hle_pred : q ≤ q - 1 := (Nat.Prime.dvd_factorial hq).mp hq_pred
    have hq_pos : 0 < q := hq.pos
    omega
  exact le_antisymm hle hge

private lemma isPretransitive_zpowers_of_orderOf_prime_card
    {Ω : Type*} [Finite Ω] {q : ℕ} [Fact q.Prime] (hq : Nat.card Ω = q)
    (g : Equiv.Perm Ω) (hg : orderOf g = q) :
    MulAction.IsPretransitive (Subgroup.zpowers g) Ω := by
  classical
  have hfin : Fintype Ω := Fintype.ofFinite Ω
  have hcard : Fintype.card Ω = q := by rw [← Nat.card_eq_fintype_card, hq]
  have hprime : Nat.Prime (Fintype.card Ω) := hcard ▸ Fact.out
  have hg_cyc : g.IsCycle := Equiv.Perm.isCycle_of_prime_order'' hprime (hg.trans hcard.symm)
  have hg_supp : g.supportFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← hg_cyc.orderOf, hg, hcard]
  refine ⟨fun x y ↦ ?_⟩
  have hx : g x ≠ x := mem_supportFinset_iff.mp (hg_supp ▸ Finset.mem_univ x)
  have hy : g y ≠ y := mem_supportFinset_iff.mp (hg_supp ▸ Finset.mem_univ y)
  obtain ⟨k, hk⟩ := hg_cyc.sameCycle hx hy
  exact ⟨⟨g ^ k, Subgroup.zpow_mem_zpowers g k⟩, hk⟩

/-- **Wielandt's Normalizer Quotient Theorem**: if $A \le \mathrm{Sym}(\Omega)$ acts
pretransitively on a finite set $\Omega$ of prime cardinality $q$, then the normalizer quotient
$N_{\mathrm{Sym}(\Omega)}(A) / A$ is cyclic and its cardinality divides $q - 1$. -/
theorem wielandt_normalizer_quotient
    {Ω : Type*} [Finite Ω] {q : ℕ} [Fact q.Prime] (hq : Nat.card Ω = q)
    (A : Subgroup (Equiv.Perm Ω)) (hA : MulAction.IsPretransitive A Ω) :
    IsCyclic (↥(Subgroup.normalizer A) ⧸ A.subgroupOf (Subgroup.normalizer A)) ∧
      Nat.card (↥(Subgroup.normalizer A) ⧸ A.subgroupOf (Subgroup.normalizer A)) ∣ q - 1 := by
  have hq_prime : q.Prime := Fact.out
  have hne_omega : Nonempty Ω := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : Nat.card Ω = 0 := Nat.card_of_isEmpty
    have hpos : 0 < q := hq_prime.pos
    omega
  -- Step 1: Sylow q-subgroups of A and N = N_{Sym(Ω)}(A) have order q.
  let N : Subgroup (Equiv.Perm Ω) := Subgroup.normalizer A
  have hperm_card : Nat.card (Equiv.Perm Ω) = Nat.factorial q := by
    rw [Nat.card_perm, hq]
  have hqA : q ∣ Nat.card A := by
    have h := TauCeti.natCard_dvd_natCard_of_isPretransitive (X := Ω) A
    rwa [hq] at h
  have hAf : Nat.card A ∣ Nat.factorial q := by
    simpa [hperm_card] using Subgroup.card_subgroup_dvd_card A
  have hAN : A ≤ N := Subgroup.le_normalizer
  have hqN : q ∣ Nat.card N := hqA.trans (Subgroup.card_dvd_of_le hAN)
  have hNf : Nat.card N ∣ Nat.factorial q := by
    simpa [hperm_card] using Subgroup.card_subgroup_dvd_card N
  have hA_fact : (Nat.card A).factorization q = 1 :=
    factorization_prime_eq_one_of_dvd_factorial hq_prime (Nat.card_pos (α := A)) hqA hAf
  have hN_fact : (Nat.card N).factorization q = 1 :=
    factorization_prime_eq_one_of_dvd_factorial hq_prime (Nat.card_pos (α := N)) hqN hNf
  let Q : Sylow q A := default
  have hQ_card : Nat.card Q = q := by
    rw [Q.card_eq_multiplicity, hA_fact, pow_one]
  let Q' : Subgroup N := (Q : Subgroup A).map (Subgroup.inclusion hAN)
  have hQ'_card : Nat.card Q' = q := by
    have eQ : Q ≃* Q' :=
      Subgroup.equivMapOfInjective (Q : Subgroup A) (Subgroup.inclusion hAN)
        (Subgroup.inclusion_injective hAN)
    rw [← Nat.card_congr eQ.toEquiv, hQ_card]
  -- Step 2: Frattini argument gives N = K ⊔ A_N and N / A_N ≃* K / (A_N ⊓ K) for K = N_N(Q').
  let A_N : Subgroup N := A.subgroupOf N
  have hQ'_le : Q' ≤ A_N := by
    rintro x ⟨a, _, rfl⟩
    exact a.property
  let Q_syl : Sylow q N := Sylow.ofCard Q' (by rw [hQ'_card, hN_fact, pow_one])
  have hfrattini : Subgroup.normalizer Q' ⊔ A_N = ⊤ :=
    Sylow.normalizer_sup_eq_top' Q_syl hQ'_le
  let K : Subgroup N := Subgroup.normalizer Q'
  have htop_map :
      (A_N.subgroupOf (⊤ : Subgroup N)).map Subgroup.topEquiv.toMonoidHom = A_N := by
    ext x
    refine ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩
  let e_iso : ↥K ⧸ A_N.subgroupOf K ≃* ↥N ⧸ A_N :=
    (QuotientGroup.quotientInfEquivProdNormalQuotient K A_N).trans
      ((QuotientGroup.equivQuotientSubgroupOfOfEq rfl hfrattini).trans
        (QuotientGroup.congr (A_N.subgroupOf (⊤ : Subgroup N)) A_N
          Subgroup.topEquiv htop_map))
  -- Step 3: A generator g of Q' has order q, so ⟨g⟩ is transitive and self-centralizing.
  have hQ'_cyc : IsCyclic Q' := isCyclic_of_prime_card hQ'_card
  obtain ⟨t, ht⟩ := hQ'_cyc.exists_generator
  let g : Equiv.Perm Ω := (((t : Q') : N) : Equiv.Perm Ω)
  have hg_ord : orderOf g = q := by
    have hgt : orderOf g = orderOf t :=
      (Subgroup.orderOf_coe ((t : Q') : N)).trans (Subgroup.orderOf_coe t)
    have hdvd : orderOf t ∣ q := hQ'_card ▸ orderOf_dvd_natCard t
    rcases hq_prime.eq_one_or_self_of_dvd (orderOf t) hdvd with ht1 | htq
    · exfalso
      have ht_eq : t = 1 := orderOf_eq_one_iff.mp ht1
      have hQ'_sub : Subsingleton Q' := by
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨ix, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ht x)
        obtain ⟨iy, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ht y)
        simp [ht_eq]
      have h1 : Nat.card Q' = 1 := Nat.card_unique
      rw [hQ'_card] at h1
      exact hq_prime.ne_one h1
    · exact hgt.trans htq
  have hg_trans : MulAction.IsPretransitive (Subgroup.zpowers g) Ω :=
    isPretransitive_zpowers_of_orderOf_prime_card hq g hg_ord
  have hcent := centralizer_zpowers_eq_of_isPretransitive g hg_trans
  -- Step 4: The conjugation action φ : K →* MulAut Q' has ker φ ≤ A_N ⊓ K.
  let φ : K →* MulAut Q' := Q'.normalizerMonoidHom
  have hker_le : φ.ker ≤ A_N.subgroupOf K := by
    intro k hk
    rw [Q'.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff] at hk
    have hcomm_t : (t : N) * (k : N) = (k : N) * (t : N) := hk (t : N) t.property
    have hcomm_g : Commute (((k : N) : Equiv.Perm Ω)) g := by
      have h := congrArg (fun x : N ↦ (x : Equiv.Perm Ω)) hcomm_t
      exact h.symm
    have hk_cent : (((k : N) : Equiv.Perm Ω)) ∈
        Subgroup.centralizer (Subgroup.zpowers g : Set (Equiv.Perm Ω)) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro z ⟨m, rfl⟩
      exact (hcomm_g.zpow_right m).symm
    rw [hcent, Subgroup.mem_zpowers_iff] at hk_cent
    obtain ⟨m, hm⟩ := hk_cent
    have hg_mem : g ∈ A := hQ'_le t.property
    have hk_mem : (((k : N) : Equiv.Perm Ω)) ∈ A := by
      rw [← hm]
      exact A.zpow_mem hg_mem m
    exact hk_mem
  -- Step 5: Conclude K / (A_N ⊓ K) and N / A_N are cyclic of order dividing q - 1.
  let ψ : (↥K ⧸ φ.ker) →* (↥K ⧸ A_N.subgroupOf K) :=
    QuotientGroup.map φ.ker (A_N.subgroupOf K) (MonoidHom.id K)
      (by simpa [Subgroup.comap_id] using hker_le)
  have hψ_surj : Function.Surjective ψ :=
    QuotientGroup.map_surjective_of_surjective φ.ker (A_N.subgroupOf K) (MonoidHom.id K)
      QuotientGroup.mk_surjective (by simpa [Subgroup.comap_id] using hker_le)
  let e_ker : (↥K ⧸ φ.ker) ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
  let e_aut : MulAut Q' ≃* (ZMod q)ˣ :=
    (IsCyclic.mulAutMulEquiv Q').trans
      (Units.mapEquiv (ZMod.ringEquivCongr hQ'_card).toMulEquiv)
  have hAut_cyc : IsCyclic (MulAut Q') :=
    isCyclic_of_injective e_aut.toMonoidHom e_aut.injective
  have hRange_cyc : IsCyclic φ.range :=
    isCyclic_of_injective φ.range.subtype Subtype.val_injective
  have hK_quot_cyc : IsCyclic (↥K ⧸ A_N.subgroupOf K) :=
    isCyclic_of_surjective (ψ.comp e_ker.symm.toMonoidHom)
      (hψ_surj.comp e_ker.symm.surjective)
  have hN_quot_cyc : IsCyclic (↥N ⧸ A_N) :=
    isCyclic_of_surjective e_iso.toMonoidHom e_iso.surjective
  have hAut_card : Nat.card (MulAut Q') = q - 1 := by
    rw [Nat.card_congr e_aut.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]
  have hRange_dvd : Nat.card φ.range ∣ q - 1 := by
    rw [← hAut_card]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hK_quot_dvd : Nat.card (↥K ⧸ A_N.subgroupOf K) ∣ Nat.card (↥K ⧸ φ.ker) := by
    let e_q := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
    have hmul := Subgroup.card_mul_index ψ.ker
    rw [Subgroup.index_eq_card] at hmul
    exact ⟨Nat.card ψ.ker, by rw [← Nat.card_congr e_q.toEquiv, ← hmul, mul_comm]⟩
  have hN_quot_dvd : Nat.card (↥N ⧸ A_N) ∣ q - 1 := by
    rw [← Nat.card_congr e_iso.toEquiv]
    refine hK_quot_dvd.trans ?_
    rw [Nat.card_congr e_ker.toEquiv]
    exact hRange_dvd
  exact ⟨hN_quot_cyc, hN_quot_dvd⟩

/-- For any intermediate subgroup $A \le G \le N_{\mathrm{Sym}(\Omega)}(A)$ where $A$ acts
pretransitively on a finite set $\Omega$ of prime cardinality $q$, the quotient $G / A$ is cyclic
and its cardinality divides $q - 1$. -/
theorem wielandt_intermediate_quotient_dvd
    {Ω : Type*} [Finite Ω] {q : ℕ} [Fact q.Prime] (hq : Nat.card Ω = q)
    (A G : Subgroup (Equiv.Perm Ω)) (hA : MulAction.IsPretransitive A Ω)
    (hAG : A ≤ G) (hGN : G ≤ Subgroup.normalizer A) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hGN
    IsCyclic (↥G ⧸ A.subgroupOf G) ∧ Nat.card (↥G ⧸ A.subgroupOf G) ∣ q - 1 := by
  let _ := Subgroup.normal_subgroupOf_of_le_normalizer hGN
  let N : Subgroup (Equiv.Perm Ω) := Subgroup.normalizer A
  obtain ⟨hN_cyc, hN_dvd⟩ := wielandt_normalizer_quotient hq A hA
  let ι : (↥G ⧸ A.subgroupOf G) →* (↥N ⧸ A.subgroupOf N) :=
    QuotientGroup.quotientMapSubgroupOfOfLe le_rfl hGN
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [MonoidHom.mem_ker, QuotientGroup.quotientMapSubgroupOfOfLe_mk,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx
      exact (QuotientGroup.eq_one_iff _).mpr hx
  have hG_cyc : IsCyclic (↥G ⧸ A.subgroupOf G) :=
    isCyclic_of_injective ι hι_inj
  have hcard_AG : Nat.card (A.subgroupOf G) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAG).toEquiv
  have hcard_AN : Nat.card (A.subgroupOf N) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
  have hmul_G : Nat.card A * Nat.card (↥G ⧸ A.subgroupOf G) = Nat.card G := by
    rw [← hcard_AG, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hmul_N : Nat.card A * Nat.card (↥N ⧸ A.subgroupOf N) = Nat.card N := by
    rw [← hcard_AN, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hGN_dvd : Nat.card G ∣ Nat.card N := Subgroup.card_dvd_of_le hGN
  have hG_dvd_N : Nat.card (↥G ⧸ A.subgroupOf G) ∣ Nat.card (↥N ⧸ A.subgroupOf N) := by
    rw [← Nat.mul_dvd_mul_iff_left (Nat.card_pos (α := A)), hmul_G, hmul_N]
    exact hGN_dvd
  exact ⟨hG_cyc, hG_dvd_N.trans hN_dvd⟩

/-- Concrete witness on `Fin 5`: for $A = \mathrm{Alt}(\mathrm{Fin}\,5) \le
\mathrm{Sym}(\mathrm{Fin}\,5)$, $A$ acts pretransitively on $\mathrm{Fin}\,5$, its normalizer
quotient $N_{\mathrm{Sym}(\mathrm{Fin}\,5)}(A) / A$ is cyclic of order $2$, and $2 \mid 5 - 1$. -/
theorem wielandt_normalizer_quotient_witness_alternating_fin_five :
    let A : Subgroup (Equiv.Perm (Fin 5)) := alternatingGroup (Fin 5)
    MulAction.IsPretransitive A (Fin 5) ∧
      IsCyclic (↥(Subgroup.normalizer A) ⧸ A.subgroupOf (Subgroup.normalizer A)) ∧
      Nat.card (↥(Subgroup.normalizer A) ⧸ A.subgroupOf (Subgroup.normalizer A)) = 2 ∧
      Nat.card (↥(Subgroup.normalizer A) ⧸ A.subgroupOf (Subgroup.normalizer A)) ∣ 5 - 1 := by
  let A : Subgroup (Equiv.Perm (Fin 5)) := alternatingGroup (Fin 5)
  have hrot : finRotate 5 ∈ A := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hA_trans : MulAction.IsPretransitive A (Fin 5) := by
    refine ⟨fun x y ↦ ?_⟩
    let r : A := ⟨finRotate 5, hrot⟩
    refine ⟨r ^ ((y.val + 5 - x.val) % 5), ?_⟩
    change (finRotate 5 ^ ((y.val + 5 - x.val) % 5)) x = y
    fin_cases x <;> fin_cases y <;> decide
  have h5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨hcyc, hdvd⟩ := wielandt_normalizer_quotient (Nat.card_fin 5) A hA_trans
  let N : Subgroup (Equiv.Perm (Fin 5)) := Subgroup.normalizer A
  have hA_norm : A.Normal := alternatingGroup.normal
  have hN_top : N = ⊤ := Subgroup.normalizer_eq_top A
  have eN : N ≃* Equiv.Perm (Fin 5) :=
    (MulEquiv.subgroupCongr hN_top).trans Subgroup.topEquiv
  have hcardN : Nat.card N = 120 := by
    rw [Nat.card_congr eN.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  have hcardAN : Nat.card (A.subgroupOf N) = 60 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv]
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
    have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide
    rw [hperm] at h2
    dsimp only [A]
    omega
  have hmul := Subgroup.card_mul_index (A.subgroupOf N)
  rw [Subgroup.index_eq_card, hcardAN, hcardN] at hmul
  have hcard2 : Nat.card (↥N ⧸ A.subgroupOf N) = 2 := by omega
  exact ⟨hA_trans, hcyc, hcard2, hdvd⟩

end Equiv.Perm
