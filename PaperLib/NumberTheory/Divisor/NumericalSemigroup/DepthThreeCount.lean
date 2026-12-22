module

public import PaperLib.NumberTheory.Divisor.NumericalSemigroup.DeepGenusBound
public import PaperLib.NumberTheory.Divisor.NumericalSemigroup.ZhaoSummability

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Enumeration of Depth-Three Semigroups and Zhai's Asymptotic Genus Theorem

This module defines `PaperLib.AddSubmonoid.depthThreeSemigroupsOfGenus g`, the stratum of numerical
semigroups `S` of genus `g` satisfying `c(S) ≤ 3 m(S)`, establishes Zhao's exact Fibonacci fiber
enumeration across `(M, (L, U₀) ∈ zhaoConfigSet M)`, and combines dominated convergence for
`summable_zhaoWeight` with `tendsto_ncard_deepSemigroupsOfGenus_div_goldenRatio_pow` to prove
Zhai's asymptotic genus theorem `N(g) / φ^g → (φ / √5) * (1 + ∑' M, zhaoWeight M) > 0`.

## Main definitions

- `PaperLib.AddSubmonoid.depthThreeSemigroupsOfGenus`: numerical semigroups `S` of genus `g` whose
  conductor satisfies `S.numericalConductor ≤ 3 * S.numericalMultiplicity`.

## Main results

- `PaperLib.AddSubmonoid.ordinaryNumericalSemigroup_mem_depthThreeSemigroupsOfGenus`,
  `PaperLib.AddSubmonoid.numericalSemigroupsOfGenus_eq_union_depthThree_deep`,
  `PaperLib.AddSubmonoid.disjoint_depthThree_deepSemigroupsOfGenus`: base witness and disjoint
  partition `𝒮_g = depthThreeSemigroupsOfGenus g ∪ deepSemigroupsOfGenus g`.
- `PaperLib.AddSubmonoid.ncard_depthThreeSemigroupsOfGenus`: exact Fibonacci-weighted enumeration of
  `depthThreeSemigroupsOfGenus g`.
- `PaperLib.AddSubmonoid.tendsto_ncard_depthThreeSemigroupsOfGenus_div_goldenRatio_pow`,
  `PaperLib.AddSubmonoid.zhai_genusCount_tendsto`,
  `PaperLib.AddSubmonoid.zhai_genusCount_limit_pos`: Zhai's asymptotic genus limit and positivity of
  the limiting constant.

## References

- Y. Zhao, *Constructing numerical semigroups of a given genus*, Semigroup Forum **80** (2010),
  no. 2, 242–254.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

open AddSubmonoid

namespace PaperLib.AddSubmonoid

section StratumPartition

/-- The set of numerical semigroups `S` of genus `g` whose conductor does not exceed three
multiplicities (`c(S) ≤ 3 m(S)`). -/
def depthThreeSemigroupsOfGenus (g : ℕ) : Set (AddSubmonoid ℕ) :=
  {S ∈ numericalSemigroupsOfGenus g | S.numericalConductor ≤ 3 * S.numericalMultiplicity}

/-- Membership criterion for `PaperLib.AddSubmonoid.depthThreeSemigroupsOfGenus`. -/
theorem mem_depthThreeSemigroupsOfGenus_iff {g : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ depthThreeSemigroupsOfGenus g ↔
      S ∈ numericalSemigroupsOfGenus g ∧ S.numericalConductor ≤ 3 * S.numericalMultiplicity :=
  Iff.rfl

/-- For every `g : ℕ`, `ordinaryNumericalSemigroup g` belongs to `depthThreeSemigroupsOfGenus g`. -/
theorem ordinaryNumericalSemigroup_mem_depthThreeSemigroupsOfGenus (g : ℕ) :
    ordinaryNumericalSemigroup g ∈ depthThreeSemigroupsOfGenus g := by
  refine ⟨⟨isNumericalSemigroup_ordinaryNumericalSemigroup g,
    numericalGenus_ordinaryNumericalSemigroup g⟩, ?_⟩
  rw [numericalConductor_ordinaryNumericalSemigroup,
    numericalMultiplicity_ordinaryNumericalSemigroup]
  split_ifs
  · omega
  · omega

/-- For every `g : ℕ`, `numericalSemigroupsOfGenus g` is the union of
`depthThreeSemigroupsOfGenus g` and `deepSemigroupsOfGenus g`. -/
theorem numericalSemigroupsOfGenus_eq_union_depthThree_deep (g : ℕ) :
    numericalSemigroupsOfGenus g = depthThreeSemigroupsOfGenus g ∪ deepSemigroupsOfGenus g := by
  ext S
  simp only [Set.mem_union, mem_depthThreeSemigroupsOfGenus_iff, mem_deepSemigroupsOfGenus_iff]
  constructor
  · intro hS
    by_cases hle : S.numericalConductor ≤ 3 * S.numericalMultiplicity
    · exact Or.inl ⟨hS, hle⟩
    · exact Or.inr ⟨hS, by omega⟩
  · rintro (⟨hS, _⟩ | ⟨hS, _⟩)
    · exact hS
    · exact hS

/-- `depthThreeSemigroupsOfGenus g` and `deepSemigroupsOfGenus g` are disjoint. -/
theorem disjoint_depthThree_deepSemigroupsOfGenus (g : ℕ) :
    Disjoint (depthThreeSemigroupsOfGenus g) (deepSemigroupsOfGenus g) := by
  rw [Set.disjoint_left]
  intro S h1 h2
  rw [mem_depthThreeSemigroupsOfGenus_iff] at h1
  rw [mem_deepSemigroupsOfGenus_iff] at h2
  omega

end StratumPartition

section FibonacciEnumeration

private theorem sum_range_sub_choose_eq_fib_succ (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (N - k).choose k = Nat.fib (N + 1) := by
  rw [Nat.fib_succ_eq_sum_choose, ← Finset.Nat.sum_antidiagonal_swap]
  simp_rw [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ m.choose k) N]

private def mkDepthTwo (m : ℕ) (U : Finset ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ n = m ∨ (m < n ∧ n < 2 * m ∧ n - m ∉ U) ∨ 2 * m ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa only [zero_add] using hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa only [add_zero] using ha
      · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem mkDepthTwo_props {m : ℕ} (hm : 2 ≤ m) {U : Finset ℕ}
    (hU : U ⊆ Finset.Icc 1 (m - 1)) :
    let S := mkDepthTwo m U
    S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 2 * m ∧
      (∀ r ∈ Finset.Ico 1 m, kunzCoord S r = if r ∈ U then 1 else 0) ∧
      S.numericalGenus = m - 1 + U.card := by
  intro S
  have hmem_iff : ∀ n, n ∈ S ↔ n = 0 ∨ n = m ∨
      (m < n ∧ n < 2 * m ∧ n - m ∉ U) ∨ 2 * m ≤ n := fun _ ↦ Iff.rfl
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound S).mpr
      ⟨2 * m, fun n hn ↦ (hmem_iff n).mpr (Or.inr (Or.inr (Or.inr hn)))⟩
  have hcond : S.numericalConductor ≤ 2 * m :=
    (numericalConductor_le_iff hS).mpr
      fun n hn ↦ (hmem_iff n).mpr (Or.inr (Or.inr (Or.inr hn)))
  have hmult : S.numericalMultiplicity = m := by
    refine le_antisymm
      (numericalMultiplicity_le ((hmem_iff m).mpr (Or.inr (Or.inl rfl))) (by omega)) ?_
    have hm_mem := (hmem_iff S.numericalMultiplicity).mp (numericalMultiplicity_mem hS)
    have hm_pos := numericalMultiplicity_pos hS
    omega
  have hkunz : ∀ r ∈ Finset.Ico 1 m, kunzCoord S r = if r ∈ U then 1 else 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have h2m_mem : (1 + 1) * S.numericalMultiplicity + r ∈ S := by
      rw [hmult]
      exact (hmem_iff _).mpr (Or.inr (Or.inr (Or.inr (by omega))))
    have hle1 : kunzCoord S r ≤ 1 := kunzCoord_le_of_add_one_mul_add_mem h2m_mem
    by_cases hrU : r ∈ U
    · rw [ite_eq_left hrU]
      have hnot1 : 1 * S.numericalMultiplicity + r ∉ S := by
        rw [hmult, one_mul, hmem_iff]
        rintro (h0 | h1 | ⟨_, _, hnotU⟩ | h3)
        · omega
        · omega
        · exact hnotU (by simpa using hrU)
        · omega
      have hge1 := (mul_add_notMem_iff_le_kunzCoord hS hr.1 (hmult ▸ hr.2) 1).mp hnot1
      omega
    · rw [ite_eq_right hrU]
      refine Nat.eq_zero_of_le_zero (kunzCoord_le_of_add_one_mul_add_mem ?_)
      rw [zero_add, one_mul, hmult, hmem_iff]
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by simpa using hrU⟩))
  have hgen : S.numericalGenus = m - 1 + U.card := by
    rw [← sum_Ico_kunzCoord_add_one_eq_numericalGenus hS, hmult,
      Finset.sum_congr rfl (fun r hr ↦ by rw [hkunz r hr]),
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id]
    have hflt : (Finset.Ico 1 m).filter (· ∈ U) = U := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
      have hxI := Finset.mem_Icc.mp (hU hx)
      omega
    rw [hflt, add_comm]
  exact ⟨hS, hmult, hcond, hkunz, hgen⟩

private theorem ncard_conductor_le_two_mul_multiplicity (g : ℕ) :
    {S ∈ numericalSemigroupsOfGenus g |
      S.numericalConductor ≤ 2 * S.numericalMultiplicity}.ncard = Nat.fib (g + 1) := by
  classical
  set D₂ := {S ∈ numericalSemigroupsOfGenus g | S.numericalConductor ≤ 2 * S.numericalMultiplicity}
  have hfin : D₂.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  rcases eq_or_ne g 0 with rfl | hg0
  · have hD0 : D₂ = {⊤} := by
      ext S
      simp only [D₂, numericalSemigroupsOfGenus_zero, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
      subst h
      refine ⟨rfl, ?_⟩
      rw [numericalConductor_top]
      exact Nat.zero_le _
    rw [hD0, Set.ncard_singleton, Nat.fib_one]
  · have hg : 1 ≤ g := Nat.pos_of_ne_zero hg0
    let Params := (Finset.range (g + 1)).sigma
      (fun k ↦ (Finset.Icc 1 (g - k)).powersetCard k)
    have hcard_P : Params.card = Nat.fib (g + 1) := by
      dsimp only [Params]
      rw [Finset.card_sigma, ← sum_range_sub_choose_eq_fib_succ g]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Nat.card_Icc]
      have hsub : g - k + 1 - 1 = g - k := by omega
      rw [hsub]
    rw [Set.ncard_eq_toFinset_card _ hfin, ← hcard_P]
    symm
    refine Finset.card_bij (fun p _ ↦ mkDepthTwo (g + 1 - p.1) p.2) ?_ ?_ ?_
    · rintro ⟨k, U⟩ hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hp
      dsimp only at hp
      have hk_le : k ≤ g - k := by
        have hle := Finset.card_le_card hp.2.1
        rw [Nat.card_Icc] at hle
        omega
      have hm2 : 2 ≤ g + 1 - k := by omega
      have hU_sub : U ⊆ Finset.Icc 1 (g + 1 - k - 1) := by
        have heq : g + 1 - k - 1 = g - k := by omega
        rw [heq]
        exact hp.2.1
      obtain ⟨hS, hm, hcond, _, hgen⟩ := mkDepthTwo_props hm2 hU_sub
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨hS, ?_⟩, hm.symm ▸ hcond⟩
      rw [hgen, hp.2.2]
      omega
    · rintro ⟨k₁, U₁⟩ hp₁ ⟨k₂, U₂⟩ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hp₁ hp₂
      dsimp only at hp₁ hp₂ heq
      have hk₁ : k₁ ≤ g - k₁ := by
        have hle := Finset.card_le_card hp₁.2.1
        rw [Nat.card_Icc] at hle
        omega
      have hk₂ : k₂ ≤ g - k₂ := by
        have hle := Finset.card_le_card hp₂.2.1
        rw [Nat.card_Icc] at hle
        omega
      have heq1 : g + 1 - k₁ - 1 = g - k₁ := by omega
      have heq2 : g + 1 - k₂ - 1 = g - k₂ := by omega
      obtain ⟨_, hm₁, _, hk_fn₁, _⟩ := mkDepthTwo_props (by omega : 2 ≤ g + 1 - k₁)
        (heq1.symm ▸ hp₁.2.1)
      obtain ⟨_, hm₂, _, hk_fn₂, _⟩ := mkDepthTwo_props (by omega : 2 ≤ g + 1 - k₂)
        (heq2.symm ▸ hp₂.2.1)
      have hm_eq : g + 1 - k₁ = g + 1 - k₂ := by
        rw [← hm₁, ← hm₂, heq]
      have hk_eq : k₁ = k₂ := by omega
      subst hk_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext r
      have hiff : ∀ {A B : Finset ℕ},
          (∀ x ∈ A, x ∈ Finset.Ico 1 (g + 1 - k₁)) →
          (∀ x ∈ Finset.Ico 1 (g + 1 - k₁), (if x ∈ A then 1 else 0) = (if x ∈ B then 1 else 0)) →
          A ⊆ B := by
        intro A B hsub hval x hxA
        have hv := hval x (hsub x hxA)
        rw [ite_eq_left hxA] at hv
        by_cases hxB : x ∈ B
        · exact hxB
        · rw [ite_eq_right hxB] at hv
          omega
      have hval_eq : ∀ x ∈ Finset.Ico 1 (g + 1 - k₁),
          (if x ∈ U₁ then 1 else 0) = (if x ∈ U₂ then 1 else 0) := by
        intro x hx
        rw [← hk_fn₁ x hx, ← hk_fn₂ x hx, heq]
      have hsub₁ : ∀ x ∈ U₁, x ∈ Finset.Ico 1 (g + 1 - k₁) := fun x hx ↦ by
        have hxI := Finset.mem_Icc.mp (hp₁.2.1 hx)
        exact Finset.mem_Ico.mpr ⟨hxI.1, by omega⟩
      have hsub₂ : ∀ x ∈ U₂, x ∈ Finset.Ico 1 (g + 1 - k₁) := fun x hx ↦ by
        have hxI := Finset.mem_Icc.mp (hp₂.2.1 hx)
        exact Finset.mem_Ico.mpr ⟨hxI.1, by omega⟩
      exact ⟨fun h ↦ hiff hsub₁ hval_eq h,
        fun h ↦ hiff hsub₂ (fun x hx ↦ (hval_eq x hx).symm) h⟩
    · intro S hSm
      rw [Set.Finite.mem_toFinset] at hSm
      set m := S.numericalMultiplicity
      have hm_le : m ≤ g + 1 := numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hSm.1
      have hm2 : 2 ≤ m := by
        have hm_pos := numericalMultiplicity_pos hSm.1.1
        by_contra hlt2
        have hm1 : m = 1 := by omega
        have htop : S = ⊤ := top_unique fun n _ ↦ by
          have h1 : 1 ∈ S := hm1 ▸ numericalMultiplicity_mem hSm.1.1
          simpa using S.nsmul_mem h1 n
        have hgen0 : S.numericalGenus = 0 := by rw [htop, numericalGenus_top]
        rw [hSm.1.2] at hgen0
        omega
      let U := (Finset.Icc 1 (m - 1)).filter (fun r ↦ m + r ∉ S)
      have hkunz_S : ∀ r ∈ Finset.Ico 1 m, kunzCoord S r = if r ∈ U then 1 else 0 := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        have h2m : (1 + 1) * m + r ∈ S :=
          mem_of_numericalConductor_le hSm.1.1 (hSm.2.trans (by omega))
        have hle1 : kunzCoord S r ≤ 1 := kunzCoord_le_of_add_one_mul_add_mem h2m
        have hrU_iff : r ∈ U ↔ m + r ∉ S := by
          simp only [U, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hr.1, by omega⟩, h⟩⟩
        by_cases hrU : r ∈ U
        · rw [ite_eq_left hrU]
          have hnot1 : 1 * m + r ∉ S := by simpa only [one_mul] using hrU_iff.mp hrU
          have hge1 := (mul_add_notMem_iff_le_kunzCoord hSm.1.1 hr.1 hr.2 1).mp hnot1
          omega
        · rw [ite_eq_right hrU]
          have hmem1 : (0 + 1) * m + r ∈ S := by
            simpa only [zero_add, one_mul, not_not] using mt hrU_iff.mpr hrU
          exact Nat.eq_zero_of_le_zero (kunzCoord_le_of_add_one_mul_add_mem hmem1)
      have hU_sub : U ⊆ Finset.Icc 1 (m - 1) := Finset.filter_subset _ _
      obtain ⟨hS_mk, hm_mk, _, hk_mk, hgen_mk⟩ := mkDepthTwo_props hm2 hU_sub
      have hS_eq : mkDepthTwo m U = S :=
        eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS_mk hSm.1.1 hm_mk
          (fun r hr ↦ by
            rw [hm_mk] at hr
            rw [hk_mk r hr, hkunz_S r hr])
      have hgen_eq : m - 1 + U.card = g := by rw [← hgen_mk, hS_eq, hSm.1.2]
      let k := U.card
      have hm_k : g + 1 - k = m := by omega
      have hsub_k : g - k = m - 1 := by omega
      refine ⟨⟨k, U⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
        dsimp only
        exact ⟨by omega, hsub_k.symm ▸ hU_sub, rfl⟩
      · dsimp only
        rwa [hm_k]

private def zhaoCarrierPred (M : ℕ) (L U₀ : Finset ℕ) (m : ℕ) (U_tail : Finset ℕ) (n : ℕ) : Prop :=
  n = 0 ∨ n = m ∨
    (m < n ∧ n < 2 * m ∧ n - m ∉ U₀ ∪ U_tail) ∨
    n = 2 * m ∨
    (2 * m < n ∧ n ≤ 2 * m + M ∧ n - 2 * m ∉ L) ∨
    2 * m + M < n

private theorem zhaoCarrierPred_ge {M : ℕ} {L U₀ : Finset ℕ} {m : ℕ} {U_tail : Finset ℕ} {n : ℕ}
    (hn : zhaoCarrierPred M L U₀ m U_tail n) (hne0 : n ≠ 0) : m ≤ n := by
  dsimp only [zhaoCarrierPred] at hn
  omega

private theorem zhaoCarrierPred_mid {M : ℕ} {L U₀ : Finset ℕ} {m : ℕ} {U_tail : Finset ℕ} {n : ℕ}
    (hn : zhaoCarrierPred M L U₀ m U_tail n) (hgt : m < n) (hlt : n < 2 * m) :
    n - m ∉ U₀ ∪ U_tail := by
  rcases hn with rfl | rfl | ⟨_, _, hnot⟩ | rfl | ⟨h, _⟩ | h
  · omega
  · omega
  · exact hnot
  · omega
  · omega
  · omega

private def mkZhao {M : ℕ} {L U₀ : Finset ℕ} (_hM : 1 ≤ M) (hp : (L, U₀) ∈ zhaoConfigSet M)
    {m : ℕ} (hm : M + 1 ≤ m) (U_tail : Finset ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | zhaoCarrierPred M L U₀ m U_tail n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rcases mem_zhaoConfigSet.mp hp with ⟨_, _, _, hLU, hsum⟩
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa only [zero_add] using hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa only [add_zero] using ha
      · have hma : m ≤ a := zhaoCarrierPred_ge ha ha0
        have hmb : m ≤ b := zhaoCarrierPred_ge hb hb0
        by_cases hgt : 2 * m + M < a + b
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hgt))))
        · by_cases heq2m : a + b = 2 * m
          · exact Or.inr (Or.inr (Or.inr (Or.inl heq2m)))
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩))))
            have ha_lt2m : a < 2 * m := by omega
            have hb_lt2m : b < 2 * m := by omega
            rcases eq_or_lt_of_le hma with rfl | ha_gt
            · have hb_not := zhaoCarrierPred_mid hb (by omega) hb_lt2m
              have hsub_eq : m + b - 2 * m = b - m := by omega
              rw [hsub_eq]
              exact fun hL ↦ hb_not (Finset.mem_union_left _ (hLU hL))
            · rcases eq_or_lt_of_le hmb with rfl | hb_gt
              · have ha_not := zhaoCarrierPred_mid ha ha_gt ha_lt2m
                have hsub_eq : a + m - 2 * m = a - m := by omega
                rw [hsub_eq]
                exact fun hL ↦ ha_not (Finset.mem_union_left _ (hLU hL))
              · have ha_not := zhaoCarrierPred_mid ha ha_gt ha_lt2m
                have hb_not := zhaoCarrierPred_mid hb hb_gt hb_lt2m
                have ha_sdiff : a - m ∈ Finset.Icc 1 M \ U₀ :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                    fun h ↦ ha_not (Finset.mem_union_left _ h)⟩
                have hb_sdiff : b - m ∈ Finset.Icc 1 M \ U₀ :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                    fun h ↦ hb_not (Finset.mem_union_left _ h)⟩
                have hsub_eq : a + b - 2 * m = (a - m) + (b - m) := by omega
                rw [hsub_eq]
                exact hsum (a - m) ha_sdiff (b - m) hb_sdiff

private theorem mkZhao_props {M : ℕ} {L U₀ : Finset ℕ} (hM : 1 ≤ M)
    (hp : (L, U₀) ∈ zhaoConfigSet M) {m : ℕ} (hm : M + 1 ≤ m) {U_tail : Finset ℕ}
    (hUtail : U_tail ⊆ Finset.Icc (M + 1) (m - 1)) :
    let S := mkZhao hM hp hm U_tail
    S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m ∧ S.numericalConductor = 2 * m + M + 1 ∧
      (∀ r ∈ Finset.Ico 1 m, kunzCoord S r =
        if r ≤ M then (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)
        else (if r ∈ U_tail then 1 else 0)) ∧
      S.numericalGenus = m - 1 + L.card + U₀.card + U_tail.card := by
  intro S
  rcases mem_zhaoConfigSet.mp hp with ⟨hL_I, hU₀_I, hM_L, hLU, _⟩
  have hmem_iff : ∀ n, n ∈ S ↔ zhaoCarrierPred M L U₀ m U_tail n := fun _ ↦ Iff.rfl
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound S).mpr
      ⟨2 * m + M + 1, fun n hn ↦
        (hmem_iff n).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))⟩
  have hmult : S.numericalMultiplicity = m := by
    refine le_antisymm
      (numericalMultiplicity_le ((hmem_iff m).mpr (Or.inr (Or.inl rfl))) (by omega)) ?_
    have hm_mem := (hmem_iff S.numericalMultiplicity).mp (numericalMultiplicity_mem hS)
    have hm_pos := numericalMultiplicity_pos hS
    exact zhaoCarrierPred_ge hm_mem (by omega)
  have hF_not : 2 * m + M ∉ S := by
    rw [hmem_iff]
    rintro (h0 | h1 | ⟨_, h2, _⟩ | h3 | ⟨_, _, hnotL⟩ | h5)
    · omega
    · omega
    · omega
    · omega
    · exact hnotL (by simpa using hM_L)
    · omega
  have hcond : S.numericalConductor = 2 * m + M + 1 := by
    apply le_antisymm
    · exact (numericalConductor_le_iff hS).mpr fun n hn ↦
        (hmem_iff n).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · by_contra hlt
      exact hF_not (mem_of_numericalConductor_le hS (by omega))
  have hnot1_iff : ∀ r ∈ Finset.Ico 1 m, 1 * S.numericalMultiplicity + r ∉ S ↔
      r ∈ U₀ ∪ U_tail := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [hmult, one_mul, hmem_iff]
    constructor
    · intro hnot
      by_contra hmemU
      exact hnot (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by simpa using hmemU⟩)))
    · intro hmemU hn
      exact zhaoCarrierPred_mid hn (by omega) (by omega) (by simpa using hmemU)
  have hnot2_iff : ∀ r ∈ Finset.Icc 1 M, 2 * S.numericalMultiplicity + r ∉ S ↔ r ∈ L := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [hmult, hmem_iff]
    constructor
    · intro hnot
      by_contra hrL
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega,
        by simpa using hrL⟩)))))
    · intro hrL hn
      rcases hn with h0 | h1 | ⟨_, h2, _⟩ | h3 | ⟨_, _, hnotL⟩ | h5
      · omega
      · omega
      · omega
      · omega
      · exact hnotL (by simpa using hrL)
      · omega
  have hkunz : ∀ r ∈ Finset.Ico 1 m, kunzCoord S r =
      if r ≤ M then (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)
      else (if r ∈ U_tail then 1 else 0) := by
    intro r hr
    have hr' := Finset.mem_Ico.mp hr
    have hr_ltS : r < S.numericalMultiplicity := hmult ▸ hr'.2
    by_cases hrM : r ≤ M
    · rw [ite_eq_left hrM]
      have hrI : r ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hr'.1, hrM⟩
      have hnot_Ut : r ∉ U_tail := fun h ↦ by
        have := Finset.mem_Icc.mp (hUtail h)
        omega
      have hle2 : kunzCoord S r ≤ 2 := kunzCoord_le_of_add_one_mul_add_mem (by
        rw [hmult, hmem_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
      have hk1 : 1 ≤ kunzCoord S r ↔ r ∈ U₀ := by
        rw [← mul_add_notMem_iff_le_kunzCoord hS hr'.1 hr_ltS 1, hnot1_iff r hr, Finset.mem_union]
        exact ⟨fun h ↦ h.resolve_right hnot_Ut, Or.inl⟩
      have hk2 : 2 ≤ kunzCoord S r ↔ r ∈ L := by
        rw [← mul_add_notMem_iff_le_kunzCoord hS hr'.1 hr_ltS 2, hnot2_iff r hrI]
      by_cases hrL : r ∈ L
      · have hrU : r ∈ U₀ := hLU hrL
        have hge2 := hk2.mpr hrL
        rw [ite_eq_left hrL, ite_eq_left hrU]
        omega
      · have hlt2 : ¬ 2 ≤ kunzCoord S r := mt hk2.mp hrL
        rw [ite_eq_right hrL, zero_add]
        by_cases hrU : r ∈ U₀
        · have hge1 := hk1.mpr hrU
          rw [ite_eq_left hrU]
          omega
        · have hlt1 : ¬ 1 ≤ kunzCoord S r := mt hk1.mp hrU
          rw [ite_eq_right hrU]
          omega
    · rw [ite_eq_right hrM]
      have hnot_U₀ : r ∉ U₀ := fun h ↦ by
        have := Finset.mem_Icc.mp (hU₀_I h)
        omega
      have hle1 : kunzCoord S r ≤ 1 := kunzCoord_le_of_add_one_mul_add_mem (by
        rw [hmult, hmem_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
      have hk1 : 1 ≤ kunzCoord S r ↔ r ∈ U_tail := by
        rw [← mul_add_notMem_iff_le_kunzCoord hS hr'.1 hr_ltS 1, hnot1_iff r hr, Finset.mem_union]
        exact ⟨fun h ↦ h.resolve_left hnot_U₀, Or.inr⟩
      by_cases hrUt : r ∈ U_tail
      · have hge1 := hk1.mpr hrUt
        rw [ite_eq_left hrUt]
        omega
      · have hlt1 : ¬ 1 ≤ kunzCoord S r := mt hk1.mp hrUt
        rw [ite_eq_right hrUt]
        omega
  have hgen : S.numericalGenus = m - 1 + L.card + U₀.card + U_tail.card := by
    rw [← sum_Ico_kunzCoord_add_one_eq_numericalGenus hS, hmult]
    have hsplit : Finset.Ico 1 m = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (m - 1) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (m - 1)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [Finset.mem_Icc] at hr1 hr2
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
      Finset.sum_congr rfl (fun r hr ↦ hkunz r hr), hsplit, Finset.sum_union hdisj]
    have hs1 : ∑ r ∈ Finset.Icc 1 M,
        (if r ≤ M then (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)
          else if r ∈ U_tail then 1 else 0) = L.card + U₀.card := by
      have hc : ∀ r ∈ Finset.Icc 1 M,
          (if r ≤ M then (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)
            else if r ∈ U_tail then 1 else 0) =
          (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0) :=
        fun r hr ↦ ite_eq_left (Finset.mem_Icc.mp hr).2
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
        Nat.cast_id, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hL_I, Finset.inter_eq_right.mpr hU₀_I]
    have hs2 : ∑ r ∈ Finset.Icc (M + 1) (m - 1),
        (if r ≤ M then (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)
          else if r ∈ U_tail then 1 else 0) = U_tail.card := by
      have hc : ∀ r ∈ Finset.Icc (M + 1) (m - 1),
          (if r ≤ M then (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)
            else if r ∈ U_tail then 1 else 0) = (if r ∈ U_tail then 1 else 0) := by
        intro r hr
        have hgt : ¬ r ≤ M := by
          have := (Finset.mem_Icc.mp hr).1
          omega
        exact ite_eq_right hgt
      rw [Finset.sum_congr rfl hc, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hUtail]
    rw [hs1, hs2]
    omega
  exact ⟨hS, hmult, hcond, hkunz, hgen⟩

private theorem kunzCoord_mem_zhao_fiber {g M : ℕ} {L U₀ : Finset ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g)
    (hcond : S.numericalConductor = 2 * S.numericalMultiplicity + M + 1)
    (hc3 : S.numericalConductor ≤ 3 * S.numericalMultiplicity)
    (hL : (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = L)
    (hU₀ : (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = U₀) :
    let m := S.numericalMultiplicity
    let U_tail := (Finset.Icc (M + 1) (m - 1)).filter (fun r ↦ 1 ≤ kunzCoord S r)
    M + 1 ≤ m ∧ U_tail ⊆ Finset.Icc (M + 1) (m - 1) ∧
      (∀ r ∈ Finset.Ico 1 m, kunzCoord S r =
        if r ≤ M then (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)
        else (if r ∈ U_tail then 1 else 0)) := by
  intro m U_tail
  have hm : M + 1 ≤ m := by omega
  refine ⟨hm, Finset.filter_subset _ _, fun r hr ↦ ?_⟩
  have hr' := Finset.mem_Ico.mp hr
  by_cases hrM : r ≤ M
  · rw [ite_eq_left hrM]
    have hrI : r ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hr'.1, hrM⟩
    have hle2 : kunzCoord S r ≤ 2 := kunzCoord_le_of_add_one_mul_add_mem
      (mem_of_numericalConductor_le hS.1 (by omega))
    have hk2 : 2 ≤ kunzCoord S r ↔ r ∈ L := by
      rw [← hL, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hrI, h⟩, fun h ↦ h.2⟩
    have hk1 : 1 ≤ kunzCoord S r ↔ r ∈ U₀ := by
      rw [← hU₀, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hrI, h⟩, fun h ↦ h.2⟩
    by_cases hrL : r ∈ L
    · have hge2 := hk2.mpr hrL
      have hrU : r ∈ U₀ := hk1.mp (by omega)
      rw [ite_eq_left hrL, ite_eq_left hrU]
      omega
    · have hlt2 := mt hk2.mp hrL
      rw [ite_eq_right hrL, zero_add]
      by_cases hrU : r ∈ U₀
      · have hge1 := hk1.mpr hrU
        rw [ite_eq_left hrU]
        omega
      · have hlt1 := mt hk1.mp hrU
        rw [ite_eq_right hrU]
        omega
  · rw [ite_eq_right hrM]
    have hrI : r ∈ Finset.Icc (M + 1) (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle1 : kunzCoord S r ≤ 1 := kunzCoord_le_of_add_one_mul_add_mem
      (mem_of_numericalConductor_le hS.1 (by omega))
    have hk1 : 1 ≤ kunzCoord S r ↔ r ∈ U_tail := by
      simp only [U_tail, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hrI, h⟩, fun h ↦ h.2⟩
    by_cases hrUt : r ∈ U_tail
    · have hge1 := hk1.mpr hrUt
      rw [ite_eq_left hrUt]
      omega
    · have hlt1 := mt hk1.mp hrUt
      rw [ite_eq_right hrUt]
      omega

private theorem card_zhao_fiber_eq {g M : ℕ} (hM : 1 ≤ M) {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ zhaoConfigSet M) :
    {S ∈ numericalSemigroupsOfGenus g |
      S.numericalConductor ≤ 3 * S.numericalMultiplicity ∧
      S.numericalConductor = 2 * S.numericalMultiplicity + M + 1 ∧
      (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = p.1 ∧
      (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = p.2}.ncard =
      if M + p.1.card + p.2.card ≤ g then
        Nat.fib (g - (M + p.1.card + p.2.card) + 1)
      else 0 := by
  classical
  rcases p with ⟨L, U₀⟩
  dsimp only
  set Fib := {S ∈ numericalSemigroupsOfGenus g |
    S.numericalConductor ≤ 3 * S.numericalMultiplicity ∧
    S.numericalConductor = 2 * S.numericalMultiplicity + M + 1 ∧
    (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = L ∧
    (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = U₀}
  have hfin : Fib.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  set W := M + L.card + U₀.card
  by_cases hW : W ≤ g
  · rw [ite_eq_left hW]
    set N := g - W
    let Params := (Finset.range (N + 1)).sigma
      (fun j ↦ (Finset.Icc 1 (N - j)).powersetCard j)
    have hcard_P : Params.card = Nat.fib (N + 1) := by
      dsimp only [Params]
      rw [Finset.card_sigma, ← sum_range_sub_choose_eq_fib_succ N]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_powersetCard, Nat.card_Icc]
      have hsub : N - j + 1 - 1 = N - j := by omega
      rw [hsub]
    rw [Set.ncard_eq_toFinset_card _ hfin, ← hcard_P]
    symm
    refine Finset.card_bij
      (fun q _ ↦ mkZhao hM hp (by omega : M + 1 ≤ M + 1 + (N - q.1)) (q.2.image (· + M)))
      ?_ ?_ ?_
    · rintro ⟨j, V⟩ hq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hq
      dsimp only at hq
      set m := M + 1 + (N - j)
      have hj_le : j ≤ N - j := by
        have hle := Finset.card_le_card hq.2.1
        rw [Nat.card_Icc] at hle
        omega
      let U_tail := V.image (· + M)
      have hUt_sub : U_tail ⊆ Finset.Icc (M + 1) (m - 1) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
        have hvI := Finset.mem_Icc.mp (hq.2.1 hv)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hUt_card : U_tail.card = j := by
        dsimp only [U_tail]
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), hq.2.2]
      obtain ⟨hS, hm_eq, hcond, hkunz, hgen⟩ :=
        mkZhao_props hM hp (by omega : M + 1 ≤ m) hUt_sub
      rcases mem_zhaoConfigSet.mp hp with ⟨hL_I, hU₀_I, _, hLU, _⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨hS, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [hgen, hUt_card]
        dsimp only [m, N, W] at *
        omega
      · rw [hm_eq, hcond]
        omega
      · rw [hm_eq, hcond]
      · ext r
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hrI, hge2⟩ ↦ ?_, fun hrL ↦ ⟨hL_I hrL, ?_⟩⟩
        · have hr' := Finset.mem_Icc.mp hrI
          rw [hkunz r (Finset.mem_Ico.mpr ⟨hr'.1, by omega⟩), ite_eq_left hr'.2] at hge2
          by_cases h : r ∈ L
          · exact h
          · rw [ite_eq_right h] at hge2
            split_ifs at hge2
            · omega
            · omega
        · have hr' := Finset.mem_Icc.mp (hL_I hrL)
          rw [hkunz r (Finset.mem_Ico.mpr ⟨hr'.1, by omega⟩), ite_eq_left hr'.2,
            ite_eq_left hrL, ite_eq_left (hLU hrL)]
      · ext r
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hrI, hge1⟩ ↦ ?_, fun hrU ↦ ⟨hU₀_I hrU, ?_⟩⟩
        · have hr' := Finset.mem_Icc.mp hrI
          rw [hkunz r (Finset.mem_Ico.mpr ⟨hr'.1, by omega⟩), ite_eq_left hr'.2] at hge1
          by_cases h : r ∈ U₀
          · exact h
          · have hnL : r ∉ L := fun hl ↦ h (hLU hl)
            rw [ite_eq_right hnL, ite_eq_right h] at hge1
            omega
        · have hr' := Finset.mem_Icc.mp (hU₀_I hrU)
          rw [hkunz r (Finset.mem_Ico.mpr ⟨hr'.1, by omega⟩), ite_eq_left hr'.2,
            ite_eq_left hrU]
          omega
    · rintro ⟨j₁, V₁⟩ hq₁ ⟨j₂, V₂⟩ hq₂ heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hq₁ hq₂
      dsimp only at hq₁ hq₂ heq
      have hj₁ : j₁ ≤ N - j₁ := by
        have hle := Finset.card_le_card hq₁.2.1
        rw [Nat.card_Icc] at hle
        omega
      have hj₂ : j₂ ≤ N - j₂ := by
        have hle := Finset.card_le_card hq₂.2.1
        rw [Nat.card_Icc] at hle
        omega
      have hUt_of : ∀ {j : ℕ} {V : Finset ℕ}, j ≤ N - j → V ⊆ Finset.Icc 1 (N - j) →
          V.image (· + M) ⊆ Finset.Icc (M + 1) (M + 1 + (N - j) - 1) := by
        intro j V _ hV r hr
        rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
        have hvI := Finset.mem_Icc.mp (hV hv)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨_, hm₁, _, hk₁, _⟩ := mkZhao_props hM hp
        (Nat.le_add_right (M + 1) (N - j₁)) (hUt_of hj₁ hq₁.2.1)
      obtain ⟨_, hm₂, _, hk₂, _⟩ := mkZhao_props hM hp
        (Nat.le_add_right (M + 1) (N - j₂)) (hUt_of hj₂ hq₂.2.1)
      have hm_eq : M + 1 + (N - j₁) = M + 1 + (N - j₂) := by
        rw [← hm₁, ← hm₂, heq]
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      have himg_eq : V₁.image (· + M) = V₂.image (· + M) := by
        have hiff : ∀ {A B : Finset ℕ},
            A ⊆ Finset.Icc (M + 1) (M + 1 + (N - j₁) - 1) →
            (∀ r ∈ Finset.Icc (M + 1) (M + 1 + (N - j₁) - 1),
              (if r ∈ A then 1 else 0) = (if r ∈ B then 1 else 0)) →
            A ⊆ B := by
          intro A B hA hval r hrA
          have hv := hval r (hA hrA)
          rw [ite_eq_left hrA] at hv
          by_cases hrB : r ∈ B
          · exact hrB
          · rw [ite_eq_right hrB] at hv
            omega
        have hval : ∀ r ∈ Finset.Icc (M + 1) (M + 1 + (N - j₁) - 1),
            (if r ∈ V₁.image (· + M) then 1 else 0) = (if r ∈ V₂.image (· + M) then 1 else 0) := by
          intro r hr
          have hr' := Finset.mem_Icc.mp hr
          have hr_ico : r ∈ Finset.Ico 1 (M + 1 + (N - j₁)) :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hnot_le : ¬ r ≤ M := by omega
          have hkeq : kunzCoord (mkZhao hM hp (Nat.le_add_right (M + 1) (N - j₁))
                (V₁.image (· + M))) r =
              kunzCoord (mkZhao hM hp (Nat.le_add_right (M + 1) (N - j₁))
                (V₂.image (· + M))) r := by rw [heq]
          rw [hk₁ r hr_ico, hk₂ r hr_ico, ite_eq_right hnot_le, ite_eq_right hnot_le] at hkeq
          exact hkeq
        exact Finset.Subset.antisymm
          (hiff (hUt_of hj₁ hq₁.2.1) hval)
          (hiff (hUt_of hj₁ hq₂.2.1) (fun r hr ↦ (hval r hr).symm))
      ext v
      constructor
      · intro hv
        rcases Finset.mem_image.mp (himg_eq ▸ Finset.mem_image_of_mem (· + M) hv) with
          ⟨w, hw, hw_eq⟩
        exact (show w = v by omega) ▸ hw
      · intro hv
        rcases Finset.mem_image.mp (himg_eq.symm ▸ Finset.mem_image_of_mem (· + M) hv) with
          ⟨w, hw, hw_eq⟩
        exact (show w = v by omega) ▸ hw
    · intro S hSm
      rw [Set.Finite.mem_toFinset] at hSm
      rcases hSm with ⟨hSg, hc3, hcond_S, hL_S, hU₀_S⟩
      obtain ⟨hm_gt, hUt_sub, hkunz_S⟩ := kunzCoord_mem_zhao_fiber hSg hcond_S hc3 hL_S hU₀_S
      set m := S.numericalMultiplicity
      set U_tail := (Finset.Icc (M + 1) (m - 1)).filter (fun r ↦ 1 ≤ kunzCoord S r)
      obtain ⟨hS_mk, hm_mk, _, hk_mk, hgen_mk⟩ := mkZhao_props hM hp hm_gt hUt_sub
      have hS_eq : mkZhao hM hp hm_gt U_tail = S :=
        eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS_mk hSg.1 hm_mk
          (fun r hr ↦ by
            rw [hm_mk] at hr
            rw [hk_mk r hr, hkunz_S r hr])
      have hgen_eq : m - 1 + L.card + U₀.card + U_tail.card = g := by
        rw [← hgen_mk, hS_eq, hSg.2]
      let j := U_tail.card
      let V := U_tail.image (· - M)
      have hm_eq_N : M + 1 + (N - j) = m := by
        dsimp only [N, W, j]
        omega
      have hV_sub : V ⊆ Finset.Icc 1 (N - j) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
        have hrI := Finset.mem_Icc.mp (hUt_sub hr)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hV_card : V.card = j := by
        dsimp only [V, j]
        refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
        have haI := Finset.mem_Icc.mp (hUt_sub ha)
        have hbI := Finset.mem_Icc.mp (hUt_sub hb)
        omega
      have hV_img : V.image (· + M) = U_tail := by
        ext r
        simp only [V, Finset.mem_image]
        constructor
        · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
          have huI := Finset.mem_Icc.mp (hUt_sub hu)
          have hu_eq : u - M + M = u := by omega
          rwa [hu_eq]
        · intro hr
          have hrI := Finset.mem_Icc.mp (hUt_sub hr)
          exact ⟨r - M, ⟨r, hr, rfl⟩, by omega⟩
      refine ⟨⟨j, V⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
        dsimp only
        exact ⟨by omega, hV_sub, hV_card⟩
      · dsimp only
        have hmk_eq : mkZhao hM hp (by omega : M + 1 ≤ M + 1 + (N - j)) (V.image (· + M)) =
            mkZhao hM hp hm_gt U_tail := by
          obtain ⟨hS₁, hm₁, _, hk₁, _⟩ := mkZhao_props hM hp
            (by omega : M + 1 ≤ M + 1 + (N - j)) (hV_img.symm ▸ hm_eq_N.symm ▸ hUt_sub)
          refine eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS₁ hS_mk
            (hm₁.trans (hm_eq_N.trans hm_mk.symm)) fun r hr ↦ ?_
          rw [hm₁] at hr
          have hr' : r ∈ Finset.Ico 1 m := hm_eq_N ▸ hr
          rw [hk₁ r hr, hk_mk r hr', hV_img]
        exact hmk_eq.trans hS_eq
  · rw [ite_eq_right hW, Set.ncard_eq_zero (s := Fib) hfin]
    ext S
    simp only [Fib, Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hSg hc3 hcond_S hL_S hU₀_S
    obtain ⟨hm_gt, hUt_sub, hkunz_S⟩ := kunzCoord_mem_zhao_fiber hSg hcond_S hc3 hL_S hU₀_S
    obtain ⟨hS_mk, hm_mk, _, hk_mk, hgen_mk⟩ := mkZhao_props hM hp hm_gt hUt_sub
    have hS_eq : mkZhao hM hp hm_gt _ = S :=
      eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS_mk hSg.1 hm_mk
        (fun r hr ↦ by
          rw [hm_mk] at hr
          rw [hk_mk r hr, hkunz_S r hr])
    have hgen_eq : S.numericalMultiplicity - 1 + L.card + U₀.card +
        ((Finset.Icc (M + 1) (S.numericalMultiplicity - 1)).filter
          (fun r ↦ 1 ≤ kunzCoord S r)).card = g := by
      rw [← hgen_mk, hS_eq, hSg.2]
    omega

/-- **Zhao's depth-three genus enumeration**: for every genus `g : ℕ`, the number of numerical
semigroups `S` of genus `g` with `c(S) ≤ 3 m(S)` is given by `F_{g+1}` plus the Fibonacci-weighted
sum over `1 ≤ M ≤ g` and `(L, U₀) ∈ zhaoConfigSet M`. -/
theorem ncard_depthThreeSemigroupsOfGenus (g : ℕ) :
    (depthThreeSemigroupsOfGenus g).ncard =
      Nat.fib (g + 1) +
        ∑ M ∈ Finset.range (g + 1),
          ∑ p ∈ zhaoConfigSet M,
            if M + p.1.card + p.2.card ≤ g then
              Nat.fib (g - (M + p.1.card + p.2.card) + 1)
            else 0 := by
  classical
  set D₂ := {S ∈ numericalSemigroupsOfGenus g | S.numericalConductor ≤ 2 * S.numericalMultiplicity}
  set D₃only := {S ∈ numericalSemigroupsOfGenus g |
    2 * S.numericalMultiplicity < S.numericalConductor ∧
    S.numericalConductor ≤ 3 * S.numericalMultiplicity}
  have hfin₂ : D₂.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  have hfin₃ : D₃only.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  have hunion : depthThreeSemigroupsOfGenus g = D₂ ∪ D₃only := by
    ext S
    simp only [mem_depthThreeSemigroupsOfGenus_iff, D₂, D₃only, Set.mem_union, Set.mem_sep_iff]
    constructor
    · rintro ⟨hS, hc3⟩
      by_cases hc2 : S.numericalConductor ≤ 2 * S.numericalMultiplicity
      · exact Or.inl ⟨hS, hc2⟩
      · exact Or.inr ⟨hS, by omega, hc3⟩
    · rintro (⟨hS, hc2⟩ | ⟨hS, _, hc3⟩)
      · exact ⟨hS, by omega⟩
      · exact ⟨hS, hc3⟩
  have hdisj : Disjoint D₂ D₃only := by
    rw [Set.disjoint_left]
    intro S h1 h2
    have hc1 := h1.2
    have hc2 := h2.2.1
    omega
  rw [hunion, Set.ncard_union_eq hdisj hfin₂ hfin₃, ncard_conductor_le_two_mul_multiplicity]
  congr 1
  let tag : AddSubmonoid ℕ → Σ M : ℕ, Finset ℕ × Finset ℕ := fun S ↦
    let m := S.numericalMultiplicity
    let M := S.numericalConductor - 1 - 2 * m
    ⟨M, ((Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r),
      (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r))⟩
  let AllPairs := (Finset.range (g + 1)).sigma zhaoConfigSet
  have hmaps : ∀ S ∈ hfin₃.toFinset, tag S ∈ AllPairs := by
    intro S hSm
    rw [Set.Finite.mem_toFinset] at hSm
    rcases hSm with ⟨hSg, hc_gt, hc_le⟩
    set m := S.numericalMultiplicity
    have hm_pos := numericalMultiplicity_pos hSg.1
    have hm_mem := numericalMultiplicity_mem hSg.1
    have hF_not : S.numericalConductor - 1 ∉ S :=
      numericalConductor_sub_one_notMem (by omega)
    have h2m_mem : 2 * m ∈ S := by
      simpa [two_mul] using S.add_mem hm_mem hm_mem
    have hF_ne2m : S.numericalConductor - 1 ≠ 2 * m := fun heq ↦ hF_not (heq ▸ h2m_mem)
    set M := S.numericalConductor - 1 - 2 * m
    have hM_pos : 1 ≤ M := by omega
    have hM_lt_m : M < m := by omega
    have hm_le : m ≤ g + 1 := numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hSg
    have hM_le_g : M ≤ g := by omega
    rw [Finset.mem_sigma, Finset.mem_range, mem_zhaoConfigSet]
    dsimp only [tag]
    refine ⟨by omega, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨hM_pos, le_rfl⟩, ?_⟩
      rw [← mul_add_notMem_iff_le_kunzCoord hSg.1 hM_pos hM_lt_m 2]
      have heqF : 2 * m + M = S.numericalConductor - 1 := by omega
      rwa [heqF]
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, by omega⟩
    · intro a ha b hb hab
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at ha hb
      rw [Finset.mem_filter] at hab
      have haI := Finset.mem_Icc.mp ha.1
      have hbI := Finset.mem_Icc.mp hb.1
      have habI := Finset.mem_Icc.mp hab.1
      have hka0 : ¬ 1 ≤ kunzCoord S a := ha.2 ha.1
      have hkb0 : ¬ 1 ≤ kunzCoord S b := hb.2 hb.1
      have hma : m + a ∈ S := by
        have h := mt (mul_add_notMem_iff_le_kunzCoord hSg.1 haI.1 (by omega) 1).mp hka0
        rwa [one_mul, not_not] at h
      have hmb : m + b ∈ S := by
        have h := mt (mul_add_notMem_iff_le_kunzCoord hSg.1 hbI.1 (by omega) 1).mp hkb0
        rwa [one_mul, not_not] at h
      have heq : 2 * m + (a + b) = (m + a) + (m + b) := by ring
      have hnot2 := (mul_add_notMem_iff_le_kunzCoord hSg.1 habI.1 (by omega) 2).mpr hab.2
      exact hnot2 (heq ▸ S.add_mem hma hmb)
  rw [Set.ncard_eq_toFinset_card _ hfin₃, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [zhaoConfigSet_zero, Finset.sum_empty, Finset.sum_empty]
  · have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← card_zhao_fiber_eq hM_pos hp]
    have hfin_fib : {S ∈ numericalSemigroupsOfGenus g |
        S.numericalConductor ≤ 3 * S.numericalMultiplicity ∧
        S.numericalConductor = 2 * S.numericalMultiplicity + M + 1 ∧
        (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = p.1 ∧
        (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = p.2}.Finite :=
      (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
    rw [Set.ncard_eq_toFinset_card _ hfin_fib]
    congr 1
    ext S
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, D₃only, Set.mem_sep_iff, tag,
      Sigma.ext_iff, heq_eq_eq, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hSg, hc_gt, hc3⟩, hM_eq, hL_eq, hU_eq⟩
      subst hM_eq
      exact ⟨hSg, hc3, by omega, hL_eq, hU_eq⟩
    · rintro ⟨hSg, hc3, hcond_eq, hL_eq, hU_eq⟩
      have hM_eq : S.numericalConductor - 1 - 2 * S.numericalMultiplicity = M := by omega
      refine ⟨⟨hSg, by omega, hc3⟩, hM_eq, ?_, ?_⟩
      · rw [hM_eq]
        exact hL_eq
      · rw [hM_eq]
        exact hU_eq

end FibonacciEnumeration

section ZhaiAsymptoticsProof

private theorem fib_succ_le_goldenRatio_pow :
    ∀ n : ℕ, (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ n
  | 0 => by norm_num
  | 1 => by
    simp only [Nat.reduceAdd, Nat.fib_two, Nat.cast_one, pow_one]
    exact Real.one_lt_goldenRatio.le
  | n + 2 => by
    have hrec : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    rw [show n + 2 + 1 = n + 3 by omega, hrec, Nat.cast_add]
    have h1 := fib_succ_le_goldenRatio_pow n
    have h2 := fib_succ_le_goldenRatio_pow (n + 1)
    calc
      (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 2) : ℝ)
          ≤ Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 1) := add_le_add h1 h2
      _ = Real.goldenRatio ^ n * (Real.goldenRatio + 1) := by ring
      _ = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 := by rw [← Real.goldenRatio_sq]
      _ = Real.goldenRatio ^ (n + 2) := by ring

private theorem tendsto_fib_succ_div_goldenRatio_pow :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / Real.goldenRatio ^ n)
      Filter.atTop (nhds (Real.goldenRatio / √5)) := by
  have hEq : (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / Real.goldenRatio ^ n) =
      fun n : ℕ ↦
        (Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ n) / √5 := by
    ext n
    have hφ : Real.goldenRatio ^ n ≠ 0 := pow_ne_zero n Real.goldenRatio_ne_zero
    rw [Real.coe_fib_eq, div_right_comm, sub_div, pow_succ', mul_div_cancel_right₀ _ hφ,
      pow_succ', mul_div_assoc, ← div_pow]
  rw [hEq]
  have habs : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_neg Real.goldenConj_neg, abs_of_pos Real.goldenRatio_pos,
      div_lt_one Real.goldenRatio_pos]
    linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr habs
  simpa using ((tendsto_const_nhds.sub (hpow.const_mul Real.goldenConj)).div_const √5)

private theorem tsum_sub_sum_range_le {h B : ℕ → ℝ} (hh : Summable h) (hB : Summable B)
    (hh0 : ∀ i, 0 ≤ h i) (hhB : ∀ i, h i ≤ B i) (N : ℕ) :
    0 ≤ (∑' i, h i) - ∑ i ∈ Finset.range N, h i ∧
      (∑' i, h i) - ∑ i ∈ Finset.range N, h i ≤ (∑' i, B i) - ∑ i ∈ Finset.range N, B i := by
  have hsplit : ∀ {f : ℕ → ℝ} (hf : Summable f),
      (∑' i, f i) - ∑ i ∈ Finset.range N, f i =
        ∑' i, (f i - if i ∈ Finset.range N then f i else 0) := by
    intro f hf
    let f₀ : ℕ → ℝ := fun i ↦ if i ∈ Finset.range N then f i else 0
    have hf₀ : Summable f₀ :=
      summable_of_ne_finset_zero (s := Finset.range N) (fun i hi ↦ ite_eq_right hi)
    have htsum₀ : (∑' i, f₀ i) = ∑ i ∈ Finset.range N, f i := by
      rw [tsum_eq_sum (s := Finset.range N) (fun i hi ↦ ite_eq_right hi)]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
    rw [← htsum₀, ← hf.tsum_sub hf₀]
  rw [hsplit hh, hsplit hB]
  let h_rem : ℕ → ℝ := fun i ↦ h i - if i ∈ Finset.range N then h i else 0
  let B_rem : ℕ → ℝ := fun i ↦ B i - if i ∈ Finset.range N then B i else 0
  have hh_rem : Summable h_rem :=
    hh.sub (summable_of_ne_finset_zero (s := Finset.range N) (fun i hi ↦ ite_eq_right hi))
  have hB_rem : Summable B_rem :=
    hB.sub (summable_of_ne_finset_zero (s := Finset.range N) (fun i hi ↦ ite_eq_right hi))
  refine ⟨tsum_nonneg fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ Finset.range N
    · rw [ite_eq_left hi, sub_self]
    · rw [ite_eq_right hi, sub_zero]
      exact hh0 i
  · have hdiff_nn : 0 ≤ ∑' i, (B_rem i - h_rem i) := tsum_nonneg fun i ↦ by
      dsimp only [B_rem, h_rem]
      by_cases hi : i ∈ Finset.range N
      · rw [ite_eq_left hi, ite_eq_left hi, sub_self, sub_self, sub_self]
      · rw [ite_eq_right hi, ite_eq_right hi, sub_zero, sub_zero]
        exact sub_nonneg.mpr (hhB i)
    rw [hB_rem.tsum_sub hh_rem] at hdiff_nn
    linarith

private theorem tendsto_sum_finset {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {l : α → ℝ}
    (h : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun g ↦ ∑ a ∈ s, f a g) Filter.atTop (nhds (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private theorem tendsto_tsum_nat_of_dominated {F : ℕ → ℕ → ℝ} {L B : ℕ → ℝ}
    (hF0 : ∀ g i, 0 ≤ F g i) (hFB : ∀ g i, F g i ≤ B i) (hB : Summable B)
    (hlim : ∀ i, Filter.Tendsto (fun g ↦ F g i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun g ↦ ∑' i, F g i) Filter.atTop (nhds (∑' i, L i)) := by
  have hL0 : ∀ i, 0 ≤ L i := fun i ↦ ge_of_tendsto' (hlim i) (fun g ↦ hF0 g i)
  have hLB : ∀ i, L i ≤ B i := fun i ↦ le_of_tendsto' (hlim i) (fun g ↦ hFB g i)
  have hL_sum : Summable L := Summable.of_nonneg_of_le hL0 hLB hB
  have hF_sum : ∀ g, Summable (F g) := fun g ↦ Summable.of_nonneg_of_le (hF0 g) (hFB g) hB
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB_lim : Filter.Tendsto (fun N ↦ ∑ i ∈ Finset.range N, B i) Filter.atTop
      (nhds (∑' i, B i)) := hB.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hB_lim
  obtain ⟨N, hN⟩ := hB_lim (ε / 3) (by positivity)
  have htail_B : |(∑ i ∈ Finset.range N, B i) - ∑' i, B i| < ε / 3 := by
    simpa [Real.dist_eq] using hN N le_rfl
  have htail_B' : (∑' i, B i) - ∑ i ∈ Finset.range N, B i < ε / 3 :=
    (abs_lt.mp htail_B).1 |> fun h ↦ by linarith
  have hfin_lim : Filter.Tendsto (fun g ↦ ∑ i ∈ Finset.range N, F g i) Filter.atTop
      (nhds (∑ i ∈ Finset.range N, L i)) :=
    tendsto_sum_finset (Finset.range N) (fun i _ ↦ hlim i)
  rw [Metric.tendsto_atTop] at hfin_lim
  obtain ⟨G₀, hG₀⟩ := hfin_lim (ε / 3) (by positivity)
  refine ⟨G₀, fun g hg ↦ ?_⟩
  have hfin_dist : |(∑ i ∈ Finset.range N, F g i) - ∑ i ∈ Finset.range N, L i| < ε / 3 := by
    simpa [Real.dist_eq] using hG₀ g hg
  have hrem_F := tsum_sub_sum_range_le (hF_sum g) hB (hF0 g) (hFB g) N
  have hrem_L := tsum_sub_sum_range_le hL_sum hB hL0 hLB N
  rw [Real.dist_eq, abs_lt]
  obtain ⟨hfd1, hfd2⟩ := abs_lt.mp hfin_dist
  exact ⟨by linarith [hrem_F.1, hrem_L.2], by linarith [hrem_F.2, hrem_L.1]⟩

/-- Asymptotic Fibonacci density of `depthThreeSemigroupsOfGenus g`:
`lim_{g → ∞} |depthThreeSemigroupsOfGenus g| / φ^g = (φ / √5) * (1 + ∑' M, zhaoWeight M)`. -/
theorem tendsto_ncard_depthThreeSemigroupsOfGenus_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦ ((depthThreeSemigroupsOfGenus g).ncard : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop
      (nhds ((Real.goldenRatio / √5) * (1 + ∑' M : ℕ, zhaoWeight M))) := by
  let F : ℕ → ℕ → ℝ := fun g M ↦
    if M ≤ g then
      (∑ p ∈ zhaoConfigSet M,
        if M + p.1.card + p.2.card ≤ g then
          (Nat.fib (g - (M + p.1.card + p.2.card) + 1) : ℝ)
        else 0) / Real.goldenRatio ^ g
    else 0
  have hF0 : ∀ g M, 0 ≤ F g M := by
    intro g M
    dsimp only [F]
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by
        split_ifs
        · exact Nat.cast_nonneg _
        · exact le_rfl) (pow_nonneg Real.goldenRatio_pos.le g)
    · exact le_rfl
  have hFB : ∀ g M, F g M ≤ zhaoWeight M := by
    intro g M
    dsimp only [F]
    split_ifs with hMg
    · rw [zhaoWeight_def, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← div_eq_mul_inv]
      set W := M + p.1.card + p.2.card
      split_ifs with hWg
      · have hfib := fib_succ_le_goldenRatio_pow (g - W)
        have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
        calc
          (Nat.fib (g - W + 1) : ℝ) / Real.goldenRatio ^ g
              ≤ Real.goldenRatio ^ (g - W) / Real.goldenRatio ^ g :=
                div_le_div_of_nonneg_right hfib hφ_pos.le
          _ = Real.goldenRatio ^ (-((W : ℕ) : ℤ)) := by
                rw [← zpow_natCast Real.goldenRatio (g - W), ← zpow_natCast Real.goldenRatio g,
                  ← zpow_sub₀ Real.goldenRatio_ne_zero]
                congr 1
                omega
      · rw [zero_div]
        exact zpow_nonneg Real.goldenRatio_pos.le _
    · exact zhaoWeight_nonneg M
  have hF_lim : ∀ M, Filter.Tendsto (fun g ↦ F g M) Filter.atTop
      (nhds ((Real.goldenRatio / √5) * zhaoWeight M)) := by
    intro M
    rw [zhaoWeight_def, Finset.mul_sum]
    have hterm_lim : ∀ p ∈ zhaoConfigSet M,
        Filter.Tendsto
          (fun g : ℕ ↦
            (if M + p.1.card + p.2.card ≤ g then
              (Nat.fib (g - (M + p.1.card + p.2.card) + 1) : ℝ)
            else 0) / Real.goldenRatio ^ g)
          Filter.atTop
          (nhds ((Real.goldenRatio / √5) *
            Real.goldenRatio ^ (-((M + p.1.card + p.2.card : ℕ) : ℤ)))) := by
      intro p _
      set W := M + p.1.card + p.2.card
      have hshift : Filter.Tendsto
          (fun k : ℕ ↦
            ((Nat.fib (k + 1) : ℝ) / Real.goldenRatio ^ k) *
              Real.goldenRatio ^ (-((W : ℕ) : ℤ)))
          Filter.atTop
          (nhds ((Real.goldenRatio / √5) * Real.goldenRatio ^ (-((W : ℕ) : ℤ)))) :=
        tendsto_fib_succ_div_goldenRatio_pow.mul_const _
      have hsub_lim : Filter.Tendsto (fun g : ℕ ↦ g - W) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + W, fun g hg ↦ by omega⟩
      refine (hshift.comp hsub_lim).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop W] with g hg
      dsimp only [Function.comp_apply]
      rw [ite_eq_left hg]
      have hzpow : Real.goldenRatio ^ (-((W : ℕ) : ℤ)) =
          Real.goldenRatio ^ (g - W) / Real.goldenRatio ^ g := by
        rw [← zpow_natCast Real.goldenRatio (g - W), ← zpow_natCast Real.goldenRatio g,
          ← zpow_sub₀ Real.goldenRatio_ne_zero]
        congr 1
        omega
      have hpos : Real.goldenRatio ^ (g - W) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
      rw [hzpow, div_mul_div_cancel₀ hpos]
    refine (tendsto_sum_finset (zhaoConfigSet M) hterm_lim).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M] with g hg
    dsimp only [F]
    rw [ite_eq_left hg, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [div_eq_mul_inv]
  have htsum_lim := tendsto_tsum_nat_of_dominated hF0 hFB summable_zhaoWeight hF_lim
  rw [tsum_mul_left] at htsum_lim
  have hcomb := tendsto_fib_succ_div_goldenRatio_pow.add htsum_lim
  have hrhs : Real.goldenRatio / √5 + (Real.goldenRatio / √5) * (∑' M, zhaoWeight M) =
      (Real.goldenRatio / √5) * (1 + ∑' M, zhaoWeight M) := by ring
  rw [hrhs] at hcomb
  refine hcomb.congr fun g ↦ ?_
  have htsum_eq : (∑' M, F g M) = ∑ M ∈ Finset.range (g + 1), F g M := by
    refine tsum_eq_sum (s := Finset.range (g + 1)) fun M hM ↦ ?_
    rw [Finset.mem_range, not_lt] at hM
    dsimp only [F]
    have hnot : ¬ M ≤ g := by omega
    exact ite_eq_right hnot
  rw [htsum_eq, ncard_depthThreeSemigroupsOfGenus g, Nat.cast_add, add_div]
  congr 1
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  rw [← div_eq_mul_inv]
  have hMg : M ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
  dsimp only [F]
  rw [ite_eq_left hMg, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs
  · rfl
  · exact Nat.cast_zero.symm

/-- Positivity of Zhai's asymptotic constant `(φ / √5) * (1 + ∑' M, zhaoWeight M) > 0`. -/
theorem zhai_genusCount_limit_pos :
    0 < (Real.goldenRatio / √5) * (1 + ∑' M : ℕ, zhaoWeight M) := by
  have hφ : 0 < Real.goldenRatio / √5 := div_pos Real.goldenRatio_pos (by positivity)
  have hsum : 0 ≤ ∑' M : ℕ, zhaoWeight M := tsum_nonneg zhaoWeight_nonneg
  exact mul_pos hφ (by linarith)

/-- **Zhai's asymptotic genus theorem**: `N(g) / φ^g` converges to
`(φ / √5) * (1 + ∑' M, zhaoWeight M)` as `g → ∞`. -/
theorem zhai_genusCount_tendsto :
    Filter.Tendsto
      (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop
      (nhds ((Real.goldenRatio / √5) * (1 + ∑' M : ℕ, zhaoWeight M))) := by
  have hcomb := tendsto_ncard_depthThreeSemigroupsOfGenus_div_goldenRatio_pow.add
    tendsto_ncard_deepSemigroupsOfGenus_div_goldenRatio_pow
  rw [add_zero] at hcomb
  refine hcomb.congr fun g ↦ ?_
  have hfin3 : (depthThreeSemigroupsOfGenus g).Finite :=
    (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  have hfind : (deepSemigroupsOfGenus g).Finite :=
    (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ (mem_deepSemigroupsOfGenus_iff.mp h).1)
  rw [← add_div, ← Nat.cast_add,
    ← Set.ncard_union_eq (disjoint_depthThree_deepSemigroupsOfGenus g) hfin3 hfind,
    ← numericalSemigroupsOfGenus_eq_union_depthThree_deep g,
    ← numericalSemigroupGenusCount_def]

end ZhaiAsymptoticsProof

end PaperLib.AddSubmonoid
