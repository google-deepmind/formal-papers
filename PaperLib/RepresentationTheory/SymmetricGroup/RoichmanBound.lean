module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanBulk
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanCorner
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanEdge
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanFinite
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanRimHook
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.RimHook
import TauCeti.RepresentationTheory.Symmetric.Partitions
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Roichman's Character Ratio Bound: Strong Induction Assembly

This module completes the unconditional proof of Roichman's (1996) uniform character ratio bound
`PaperLib.Roichman.roichman_spechtChar_bound_proof` under standard Lean axioms.

Combining:
- the finite base case `PaperLib.Roichman.exists_pos_roichman_of_lt` (`RoichmanFinite`),
- the bulk-regime bound `PaperLib.Roichman.roichman_bulk_bound` (`RoichmanBulk`),
- the exact standard-shape (`d = 1`) bound via `TauCeti.spechtChar_singletonSecondRow`, and
- the edge-regime Type 1 / Type 2 / Type 3 rim-hook dimension estimates (`RoichmanEdge`),

we establish Roichman's inequality for all `n ≥ 5`, `μ ⊢ n`, and `σ ∈ S_n` by strong induction
on `n` via one-step Murnaghan–Nakayama (`TauCeti.spechtChar_eq_sum_rimHook`) for cycles of length
`r ≤ n - 2 * d - 1` and direct single-cycle `rimHookWeight` bounds for `r ≥ n - 2 * d`.

## References

- Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open TauCeti

/-! ### 1. Cycle Extraction and `d = 1` Base Case -/

/-- Extracting a single cycle `r ∈ σ.cycleType` yields a permutation `σ' : Equiv.Perm (Fin (n - r))`
whose partition satisfies `σ.partition.parts = r ::ₘ σ'.partition.parts` and whose support satisfies
`σ'.supportFinset.card + r = σ.supportFinset.card`. -/
private theorem exists_perm_erase_cycle {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (hr : r ∈ σ.cycleType) :
    ∃ σ' : Equiv.Perm (Fin (n - r)),
      σ.partition.parts = r ::ₘ σ'.partition.parts ∧
        σ'.supportFinset.card + r = σ.supportFinset.card := by
  have hr2 : 2 ≤ r := Equiv.Perm.two_le_of_mem_cycleType hr
  let ρ : n.Partition := (partitionEquivConjClasses n).symm (ConjClasses.mk σ)
  have hρ_parts : ρ.parts = σ.partition.parts := parts_partitionEquivConjClasses_symm_mk n σ
  have hr_ρ : r ∈ ρ.parts := by
    rw [hρ_parts, Equiv.Perm.parts_partition]
    exact Multiset.mem_add.mpr (Or.inl hr)
  let ρ' : (n - r).Partition :=
    Nat.Partition.partitionWithPartEquiv (by omega) (Nat.Partition.le_of_mem_parts hr_ρ) ⟨ρ, hr_ρ⟩
  have hρ_cons : ρ.parts = r ::ₘ ρ'.parts := by
    simp only [ρ', Nat.Partition.partitionWithPartEquiv_apply_parts, Multiset.cons_erase hr_ρ]
  obtain ⟨σ', hσ'⟩ := ConjClasses.mk_surjective (partitionEquivConjClasses (n - r) ρ')
  have hσ'_parts : σ'.partition.parts = ρ'.parts := by
    have h1 := parts_partitionEquivConjClasses_symm_mk (n - r) σ'
    rw [hσ', Equiv.symm_apply_apply] at h1
    exact h1.symm
  have hparts : σ.partition.parts = r ::ₘ σ'.partition.parts := by
    rw [← hρ_parts, hρ_cons, hσ'_parts]
  have hcyc : σ.cycleType = r ::ₘ σ'.cycleType := by
    rw [← Equiv.Perm.filter_parts_partition_eq_cycleType,
      ← Equiv.Perm.filter_parts_partition_eq_cycleType, hparts, Multiset.filter_cons_of_pos _ hr2]
  have hsupp : σ'.supportFinset.card + r = σ.supportFinset.card := by
    have := congrArg Multiset.sum hcyc
    simp only [Equiv.Perm.sum_cycleType, Multiset.sum_cons] at this
    omega
  exact ⟨σ', hparts, hsupp⟩

/-- Removing additional cycles from `rimHookWeight` can only decrease it (one-step version). -/
private theorem rimHookWeight_cons_le_singleton (D : YoungDiagram) (r : ℕ) (rs : List ℕ) :
    PaperLib.Roichman.rimHookWeight D (r :: rs) ≤ PaperLib.Roichman.rimHookWeight D [r] := by
  rw [PaperLib.Roichman.rimHookWeight_cons, PaperLib.Roichman.rimHookWeight_cons]
  refine Finset.sum_le_sum fun ν _ => ?_
  simpa [rimHookWeight_nil] using rimHookWeight_le_standardCount ν rs

/-- Exact handling of the standard shape `d = 1` (`(n - 1, 1)`) for `n ≥ 5` and
`0 < c ≤ 1 / 1000`. -/
private theorem roichman_case_d_eq_one {n : ℕ} (hn : 5 ≤ n) {μ : n.Partition}
    (hrow0 : (YoungDiagram.ofPartition μ).rowLen 0 = n - 1)
    {c q : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 1000) (σ : Equiv.Perm (Fin n)) :
    |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
      (max (max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
        (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))) q) ^
        (c * (σ.supportFinset.card : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm3 : 3 ≤ m := by omega
  set D := YoungDiagram.ofPartition μ
  have hDcard : D.card = m + 2 := YoungDiagram.card_ofPartition μ
  have hrow0' : D.rowLen 0 = m + 1 := by omega
  have hrow1 : D.rowLen 1 = 1 := by
    have hle : D.rowLen 0 + D.rowLen 1 ≤ D.card := PaperLib.Roichman.rowLen_zero_add_one_le_card D
    have hge : 1 ≤ D.rowLen 1 := by
      by_contra h0
      have hr1 : D.rowLen 1 = 0 := by omega
      have hcard_eq : D.card = D.rowLen 0 := by
        rw [D.card_eq_sum_range_rowLen (N := D.colLen 0) le_rfl]
        have hcol1 : D.colLen 0 ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have : 0 < D.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
          omega
        have hcol_ge : 1 ≤ D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < D.rowLen 0))
        have hcol_eq : D.colLen 0 = 1 := by omega
        rw [hcol_eq, Finset.sum_range_one]
      omega
    omega
  have hrow_ge2 : ∀ i, 2 ≤ i → D.rowLen i = 0 := by
    intro i hi
    by_contra hne
    have hmem : (i, 0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have h20 : (2, 0) ∈ D := D.isLowerSet (Prod.mk_le_mk.mpr ⟨hi, le_rfl⟩) hmem
    have hcol3 : 3 ≤ D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h20
    have hcol_le := PaperLib.Roichman.colLen_zero_sub_one_le_card_sub_rowLen_zero D
    omega
  have hμ_eq : μ = Nat.Partition.singletonSecondRow m := by
    apply YoungDiagram.ofPartition_injective
    set E := YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow m)
    have hEcard : E.card = m + 2 := YoungDiagram.card_ofPartition _
    have hE1 : E.rowLen 1 = 1 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_one m
    have hE2 : E.rowLen 2 = 0 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_two m
    have hE0 : E.rowLen 0 = m + 1 := by
      have hcol2 : E.colLen 0 = 2 := by
        have hge : 2 ≤ E.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < E.rowLen 1))
        have hle : E.colLen 0 ≤ 2 := by
          by_contra hgt
          push Not at hgt
          have : 0 < E.rowLen 2 := YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
          omega
        omega
      have hsum := E.card_eq_sum_range_rowLen (N := E.colLen 0) le_rfl
      rw [hcol2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      omega
    have hE_ge2 : ∀ i, 2 ≤ i → E.rowLen i = 0 := fun i hi =>
      Nat.eq_zero_of_le_zero ((E.rowLen_anti 2 i hi).trans hE2.le)
    refine le_antisymm ?_ ?_
    · refine YoungDiagram.le_of_forall_rowLen_le fun i => ?_
      rcases i with _ | _ | i
      · exact le_of_eq (hrow0'.trans hE0.symm)
      · exact le_of_eq (hrow1.trans hE1.symm)
      · rw [hrow_ge2 (i + 2) (by omega), hE_ge2 (i + 2) (by omega)]
    · refine YoungDiagram.le_of_forall_rowLen_le fun i => ?_
      rcases i with _ | _ | i
      · exact le_of_eq (hE0.trans hrow0'.symm)
      · exact le_of_eq (hE1.trans hrow1.symm)
      · rw [hrow_ge2 (i + 2) (by omega), hE_ge2 (i + 2) (by omega)]
  set b : ℝ := max (max ((D.rowLen 0 : ℝ) / ((m + 2 : ℕ) : ℝ))
    ((D.colLen 0 : ℝ) / ((m + 2 : ℕ) : ℝ))) q
  have hb_ge : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ b := by
    have h1 : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
        (D.rowLen 0 : ℝ) / ((m + 2 : ℕ) : ℝ) := by rw [hrow0']
    rw [h1]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hbase_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
  have hbase_le1 : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : m + 1 ≤ m + 2)
  have hb_rpow :
      (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (c * (σ.supportFinset.card : ℝ)) ≤
        b ^ (c * (σ.supportFinset.card : ℝ)) :=
    Real.rpow_le_rpow hbase_pos.le hb_ge (mul_nonneg hc0.le (Nat.cast_nonneg _))
  have hchar1 : (spechtChar μ 1 : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    rw [hμ_eq, spechtChar_one, finrank_spechtModule_singletonSecondRow]
    push_cast
    rfl
  have hfix_card : (Finset.univ.filter fun x : Fin (m + 2) => σ x = x).card +
      σ.supportFinset.card = m + 2 := by
    have hcompl : (Finset.univ.filter fun x : Fin (m + 2) => σ x = x) = σ.supportFinsetᶜ := by
      ext x; simp [Equiv.Perm.mem_supportFinset_iff]
    rw [hcompl, Finset.card_compl, Fintype.card_fin]
    have hle : σ.supportFinset.card ≤ m + 2 := by
      have := Finset.card_le_univ σ.supportFinset; simpa using this
    omega
  have hcharσ : (spechtChar μ σ : ℝ) =
      ((m + 2 - σ.supportFinset.card : ℕ) : ℝ) - 1 := by
    rw [hμ_eq, spechtChar_singletonSecondRow]
    have h1 :
        (Finset.univ.filter fun x : Fin (m + 2) => σ x = x).card =
          m + 2 - σ.supportFinset.card := by
      omega
    rw [h1]
    push_cast
    ring
  have hk_le : σ.supportFinset.card ≤ m + 2 := by omega
  by_cases hder : σ.supportFinset.card = m + 2
  · have hlhs : |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| = 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [hcharσ, hchar1, hder, Nat.sub_self, Nat.cast_zero, zero_sub, abs_div, abs_neg, abs_one,
        abs_of_pos (by positivity)]
    rw [hlhs]
    have hlhs_le : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      exact_mod_cast (by omega : 4 ≤ m + 1)
    have hbase_exp : Real.exp (-1 / ((m + 1 : ℕ) : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      have h1 : 1 + 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := by
        have := Real.add_one_le_exp (1 / ((m + 1 : ℕ) : ℝ))
        linarith
      have hinv : (Real.exp (1 / ((m + 1 : ℕ) : ℝ)))⁻¹ ≤
          (1 + 1 / ((m + 1 : ℕ) : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) h1
      rw [← Real.exp_neg] at hinv
      have hfrac : (1 + 1 / ((m + 1 : ℕ) : ℝ))⁻¹ = ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
        have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp
        ring
      have hneg : -(1 / ((m + 1 : ℕ) : ℝ)) = -1 / ((m + 1 : ℕ) : ℝ) := by ring
      rwa [hneg, hfrac] at hinv
    have hrpow_ge : (1 / 4 : ℝ) ≤
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (c * (σ.supportFinset.card : ℝ)) := by
      have hexp_ge : Real.exp (-2 * c) ≤
          (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (c * (σ.supportFinset.card : ℝ)) := by
        calc
          Real.exp (-2 * c)
            ≤ Real.exp ((-1 / ((m + 1 : ℕ) : ℝ)) * (c * (σ.supportFinset.card : ℝ))) := by
                apply Real.exp_le_exp.mpr
                rw [hder]
                have hm_ratio : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
                  rw [div_le_iff₀ (by positivity)]
                  exact_mod_cast (by omega : m + 2 ≤ 2 * (m + 1))
                have h1 : (-1 / ((m + 1 : ℕ) : ℝ)) * (c * ((m + 2 : ℕ) : ℝ)) =
                    -c * (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by ring
                rw [h1]
                nlinarith
          _ = (Real.exp (-1 / ((m + 1 : ℕ) : ℝ))) ^ (c * (σ.supportFinset.card : ℝ)) :=
                Real.exp_mul _ _
          _ ≤ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (c * (σ.supportFinset.card : ℝ)) :=
                Real.rpow_le_rpow (Real.exp_pos _).le hbase_exp
                  (mul_nonneg hc0.le (Nat.cast_nonneg _))
      have h1 : (1 / 4 : ℝ) ≤ Real.exp (-2 * c) := by
        have := Real.add_one_le_exp (-2 * c)
        linarith
      exact h1.trans hexp_ge
    exact hlhs_le.trans (hrpow_ge.trans hb_rpow)
  · have hk_le' : σ.supportFinset.card ≤ m + 1 := by omega
    have hnum_nonneg : (0 : ℝ) ≤ ((m + 2 - σ.supportFinset.card : ℕ) : ℝ) - 1 := by
      have : 1 ≤ m + 2 - σ.supportFinset.card := by omega
      have hR : (1 : ℝ) ≤ ((m + 2 - σ.supportFinset.card : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlhs : |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| =
        1 - (σ.supportFinset.card : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [hcharσ, hchar1, abs_div, abs_of_nonneg hnum_nonneg, abs_of_pos (by positivity)]
      have hnat : (m + 2 - σ.supportFinset.card) + σ.supportFinset.card = m + 2 := by omega
      have hR : ((m + 2 - σ.supportFinset.card : ℕ) : ℝ) + (σ.supportFinset.card : ℝ) =
          ((m + 1 : ℕ) : ℝ) + 1 := by
        have h' : ((m + 2 - σ.supportFinset.card : ℕ) : ℝ) + (σ.supportFinset.card : ℝ) =
            ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [h']
        push_cast
        ring
      have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      linarith
    rw [hlhs]
    have hstep1 : 1 - (σ.supportFinset.card : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        1 - (σ.supportFinset.card : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) := by
      have hdiv : (σ.supportFinset.card : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          (σ.supportFinset.card : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (by exact_mod_cast (by omega : m + 1 ≤ m + 2))
      linarith [mul_one_div (σ.supportFinset.card : ℝ) ((m + 2 : ℕ) : ℝ)]
    have hstep2 : 1 - (σ.supportFinset.card : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) ≤
        (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ σ.supportFinset.card :=
      PaperLib.Roichman.one_sub_mul_le_one_sub_pow
        (div_le_one (by positivity) |>.mpr (by exact_mod_cast (by omega : 1 ≤ m + 2)))
        σ.supportFinset.card
    have hbase_eq : 1 - 1 / ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp; ring
    rw [hbase_eq] at hstep2
    have hstep3 : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ σ.supportFinset.card ≤
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (c * (σ.supportFinset.card : ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 ?_
      nlinarith [Nat.cast_nonneg (α := ℝ) σ.supportFinset.card]
    exact hstep1.trans (hstep2.trans (hstep3.trans hb_rpow))

/-! ### 2. Edge-Regime Inductive Step Helpers -/

private lemma one_sub_sub_div_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (1 : ℝ) - ((n - k : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) / (n : ℝ) := by
  rw [one_sub_div (by positivity)]
  congr 1
  have hR : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : k + (n - k) = n)
  linarith

private lemma q_le_one_sub_div {n d : ℕ} (hn : 0 < n) (hd : 1000 * d ≤ n) :
    (999 / 1000 : ℝ) ≤ 1 - (d : ℝ) / (n : ℝ) := by
  have h1 : (d : ℝ) / (n : ℝ) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1000 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    linarith
  linarith

/-- Type 1 (`0 ∈ rimHookRows`) contribution in Subcase A1 (`r ≤ n - 2 * d - 1`). -/
private theorem roichman_edge_small_S1 {n r : ℕ} {c : ℝ}
    (hn : 5 ≤ n) (hc_pos : 0 < c) (hc_le_1000 : c ≤ 1 / 1000)
    (μ' : n.Partition) (σ : Equiv.Perm (Fin n)) (σ' : Equiv.Perm (Fin (n - r)))
    (S1 : Finset (n - r).Partition)
    (hS1 : ∀ τ, τ ∈ S1 ↔ (YoungDiagram.ofPartition μ').IsRimHook (YoungDiagram.ofPartition τ) ∧
      0 ∈ (YoungDiagram.ofPartition μ').rimHookRows (YoungDiagram.ofPartition τ))
    (hr2 : 2 ≤ r) (hr_sub : r ≤ n - 2 * (n - (YoungDiagram.ofPartition μ').rowLen 0) - 1)
    (hd2 : 2 ≤ n - (YoungDiagram.ofPartition μ').rowLen 0)
    (hd_small : 1000 * (n - (YoungDiagram.ofPartition μ').rowLen 0) ≤ n)
    (hsupp' : σ'.supportFinset.card + r = σ.supportFinset.card)
    (ih : ∀ m < n, 5 ≤ m → ∀ (τ : m.Partition) (π : Equiv.Perm (Fin m)),
      |(spechtChar τ π : ℝ) / (spechtChar τ 1 : ℝ)| ≤
        (max (max (((YoungDiagram.ofPartition τ).rowLen 0 : ℝ) / (m : ℝ))
          (((YoungDiagram.ofPartition τ).colLen 0 : ℝ) / (m : ℝ))) (999 / 1000 : ℝ)) ^
          (c * (π.supportFinset.card : ℝ))) :
    let D := YoungDiagram.ofPartition μ'
    let d := n - D.rowLen 0
    let α : ℝ := 1 - (d : ℝ) / (n : ℝ)
    ∑ τ ∈ S1, |(spechtChar τ σ' : ℝ)| ≤
      α * α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) := by
  classical
  intro D d α
  have hd2' : 2 ≤ d := hd2
  have hd_small' : 1000 * d ≤ n := hd_small
  have hr_sub' : r ≤ n - 2 * d - 1 := hr_sub
  let q : ℝ := 999 / 1000
  have hq0 : (0 : ℝ) < q := by norm_num [q]
  have hDcard : D.card = n := YoungDiagram.card_ofPartition μ'
  have hrow_le_n : D.rowLen 0 ≤ n := by
    have := PaperLib.Roichman.rowLen_zero_add_one_le_card D; omega
  have hfpos : (0 : ℝ) < (standardCount D : ℝ) :=
    Nat.cast_pos.mpr (PaperLib.Roichman.standardCount_pos D)
  have hα_eq : α = (D.rowLen 0 : ℝ) / (n : ℝ) := one_sub_sub_div_eq (by omega) hrow_le_n
  have hα_ge_q : q ≤ α := q_le_one_sub_div (by omega) hd_small'
  have hα_pos : 0 < α := lt_of_lt_of_le hq0 hα_ge_q
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) n)]
  let m := n - r
  have hm5 : 5 ≤ m := by omega
  have hm_lt : m < n := by omega
  have hcard1 : S1.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun τ₁ hτ₁ τ₂ hτ₂ => ?_
    obtain ⟨hrim₁, h0_1⟩ := (hS1 τ₁).mp hτ₁
    obtain ⟨hrim₂, h0_2⟩ := (hS1 τ₂).mp hτ₂
    have h1_mem : YoungDiagram.ofPartition τ₁ ∈ rimHookRemovals D r := by
      have hcard₁ : (YoungDiagram.ofPartition τ₁).card = m := YoungDiagram.card_ofPartition τ₁
      exact PaperLib.Roichman.mem_rimHookRemovals.mpr ⟨hrim₁, by omega⟩
    have h2_mem : YoungDiagram.ofPartition τ₂ ∈ rimHookRemovals D r := by
      have hcard₂ : (YoungDiagram.ofPartition τ₂).card = m := YoungDiagram.card_ofPartition τ₂
      exact PaperLib.Roichman.mem_rimHookRemovals.mpr ⟨hrim₂, by omega⟩
    have hrows1 : D.rimHookRows (YoungDiagram.ofPartition τ₁) = {0} := by
      obtain ⟨a, b, _, hab⟩ := hrim₁.exists_rimHookRows_eq_Icc
      have ha : a = 0 := by
        have h0 : 0 ∈ Finset.Icc a b := by rw [← hab]; exact h0_1
        have := Finset.mem_Icc.mp h0; omega
      subst ha
      have hb0 : b = 0 := by
        by_contra hb_ne
        have h1in : 1 ∈ D.rimHookRows (YoungDiagram.ofPartition τ₁) := by
          rw [hab, Finset.mem_Icc]; omega
        have := PaperLib.Roichman.lt_of_type3_rimHook h1_mem h0_1 h1in
        omega
      subst hb0; simpa using hab
    have hrows2 : D.rimHookRows (YoungDiagram.ofPartition τ₂) = {0} := by
      obtain ⟨a, b, _, hab⟩ := hrim₂.exists_rimHookRows_eq_Icc
      have ha : a = 0 := by
        have h0 : 0 ∈ Finset.Icc a b := by rw [← hab]; exact h0_2
        have := Finset.mem_Icc.mp h0; omega
      subst ha
      have hb0 : b = 0 := by
        by_contra hb_ne
        have h1in : 1 ∈ D.rimHookRows (YoungDiagram.ofPartition τ₂) := by
          rw [hab, Finset.mem_Icc]; omega
        have := PaperLib.Roichman.lt_of_type3_rimHook h2_mem h0_2 h1in
        omega
      subst hb0; simpa using hab
    exact YoungDiagram.ofPartition_injective
      (PaperLib.Roichman.eq_of_rimHookRows_eq_singleton_zero h1_mem h2_mem hrows1 hrows2)
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard1 with ⟨τ₀, hsub⟩
  by_cases hτ₀ : τ₀ ∈ S1
  · have hS1_eq : S1 = {τ₀} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hτ₀)
    rw [hS1_eq, Finset.sum_singleton]
    obtain ⟨hrim, h0_mem⟩ := (hS1 τ₀).mp hτ₀
    set E := YoungDiagram.ofPartition τ₀
    change D.IsRimHook E at hrim
    have hEcard : E.card = m := YoungDiagram.card_ofPartition τ₀
    have hE_rem : E ∈ rimHookRemovals D r :=
      PaperLib.Roichman.mem_rimHookRemovals.mpr ⟨hrim, by omega⟩
    have hrows : D.rimHookRows E = {0} := by
      obtain ⟨a, b, _, hab⟩ := hrim.exists_rimHookRows_eq_Icc
      have ha : a = 0 := by
        have h0 : 0 ∈ Finset.Icc a b := by rw [← hab]; exact h0_mem
        have := Finset.mem_Icc.mp h0; omega
      subst ha
      have hb0 : b = 0 := by
        by_contra hb_ne
        have h1in : 1 ∈ D.rimHookRows E := by rw [hab, Finset.mem_Icc]; omega
        have := PaperLib.Roichman.lt_of_type3_rimHook hE_rem h0_mem h1in
        omega
      subst hb0; simpa using hab
    have hE_row0 : E.rowLen 0 + r = D.rowLen 0 := by
      have := hrim.card_add_rowLen (a := 0) (b := 0) (by simpa using hrows)
      omega
    have hE_col0 : E.colLen 0 ≤ E.rowLen 0 := by
      have h1 := PaperLib.Roichman.colLen_zero_sub_one_le_card_sub_rowLen_zero E
      omega
    have hE_edge_le : max (max ((E.rowLen 0 : ℝ) / (m : ℝ))
        ((E.colLen 0 : ℝ) / (m : ℝ))) q ≤ α := by
      have hrc : (E.colLen 0 : ℝ) / (m : ℝ) ≤ (E.rowLen 0 : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hE_col0) (by positivity)
      rw [max_eq_left hrc, max_le_iff]
      refine ⟨?_, hα_ge_q⟩
      rw [hα_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : E.rowLen 0 * n ≤ D.rowLen 0 * m := by
        have hE0 : E.rowLen 0 = D.rowLen 0 - r := by omega
        have hm_eq : m = n - r := rfl
        have h1 : (D.rowLen 0 - r) * n + r * n = D.rowLen 0 * n := by
          calc
            (D.rowLen 0 - r) * n + r * n = (D.rowLen 0 - r + r) * n := by ring
            _ = D.rowLen 0 * n := by rw [Nat.sub_add_cancel (by omega)]
        have h2 : D.rowLen 0 * (n - r) + D.rowLen 0 * r = D.rowLen 0 * n := by
          calc
            D.rowLen 0 * (n - r) + D.rowLen 0 * r = D.rowLen 0 * (n - r + r) := by ring
            _ = D.rowLen 0 * n := by rw [Nat.sub_add_cancel (by omega)]
        have h3 : D.rowLen 0 * r ≤ r * n := by
          rw [mul_comm r n]; exact Nat.mul_le_mul_right r hrow_le_n
        rw [hE0, hm_eq]; omega
      exact_mod_cast hnat
    have hIH := ih m hm_lt hm5 τ₀ σ'
    have hfE_eq : (spechtChar τ₀ 1 : ℝ) = (standardCount E : ℝ) := by
      rw [spechtChar_one, finrank_spechtModule]; rfl
    have hfE_pos : (0 : ℝ) < (standardCount E : ℝ) :=
      Nat.cast_pos.mpr (PaperLib.Roichman.standardCount_pos E)
    rw [abs_div, hfE_eq, abs_of_pos hfE_pos, div_le_iff₀ hfE_pos] at hIH
    have hbase_posE : (0 : ℝ) ≤ max (max ((E.rowLen 0 : ℝ) / (m : ℝ))
        ((E.colLen 0 : ℝ) / (m : ℝ))) q :=
      le_trans hq0.le (le_max_right _ _)
    have hIH' : |(spechtChar τ₀ σ' : ℝ)| ≤
        α ^ (c * (σ'.supportFinset.card : ℝ)) * (standardCount E : ℝ) :=
      hIH.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hbase_posE hE_edge_le (mul_nonneg hc_pos.le (Nat.cast_nonneg _)))
        hfE_pos.le)
    have hT1 := PaperLib.Roichman.standardCount_le_of_rimHookRows_zero hE_rem hrows
    rw [hDcard] at hT1
    have hexp_ge :
        1 + c * (σ.supportFinset.card : ℝ) ≤ (r : ℝ) + c * (σ'.supportFinset.card : ℝ) := by
      have hkR : (σ'.supportFinset.card : ℝ) + (r : ℝ) = (σ.supportFinset.card : ℝ) := by
        exact_mod_cast hsupp'
      have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      nlinarith
    calc
      |(spechtChar τ₀ σ' : ℝ)|
        ≤ α ^ (c * (σ'.supportFinset.card : ℝ)) * (standardCount E : ℝ) := hIH'
      _ ≤ α ^ (c * (σ'.supportFinset.card : ℝ)) * (α ^ r * (standardCount D : ℝ)) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = α ^ ((r : ℝ) + c * (σ'.supportFinset.card : ℝ)) * (standardCount D : ℝ) := by
          rw [← mul_assoc, mul_comm (α ^ (c * _)), ← Real.rpow_natCast α r, ← Real.rpow_add hα_pos]
      _ ≤ α ^ (1 + c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le1 hexp_ge) hfpos.le
      _ = α * α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) := by
          rw [Real.rpow_add hα_pos, Real.rpow_one]
  · have hS1_eq : S1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hτ₀ (Finset.mem_singleton.mp (hsub hx) ▸ hx)
    rw [hS1_eq, Finset.sum_empty]
    positivity

/-- Type 2 (`0 ∉ rimHookRows`) contribution in Subcase A1 (`r ≤ n - 2 * d - 1`). -/
private theorem roichman_edge_small_S2 {n r : ℕ} {c : ℝ}
    (hn : 5 ≤ n) (hc_pos : 0 < c) (hc_le_1000 : c ≤ 1 / 1000)
    (μ' : n.Partition) (σ : Equiv.Perm (Fin n)) (σ' : Equiv.Perm (Fin (n - r)))
    (S2 : Finset (n - r).Partition)
    (hS2 : ∀ τ, τ ∈ S2 ↔ (YoungDiagram.ofPartition μ').IsRimHook (YoungDiagram.ofPartition τ) ∧
      0 ∉ (YoungDiagram.ofPartition μ').rimHookRows (YoungDiagram.ofPartition τ))
    (hrow_ge_col : (YoungDiagram.ofPartition μ').colLen 0 ≤ (YoungDiagram.ofPartition μ').rowLen 0)
    (hr2 : 2 ≤ r) (hr_sub : r ≤ n - 2 * (n - (YoungDiagram.ofPartition μ').rowLen 0) - 1)
    (hd2 : 2 ≤ n - (YoungDiagram.ofPartition μ').rowLen 0)
    (hd_small : 1000 * (n - (YoungDiagram.ofPartition μ').rowLen 0) ≤ n)
    (hsupp' : σ'.supportFinset.card + r = σ.supportFinset.card)
    (ih : ∀ m < n, 5 ≤ m → ∀ (τ : m.Partition) (π : Equiv.Perm (Fin m)),
      |(spechtChar τ π : ℝ) / (spechtChar τ 1 : ℝ)| ≤
        (max (max (((YoungDiagram.ofPartition τ).rowLen 0 : ℝ) / (m : ℝ))
          (((YoungDiagram.ofPartition τ).colLen 0 : ℝ) / (m : ℝ))) (999 / 1000 : ℝ)) ^
          (c * (π.supportFinset.card : ℝ))) :
    let D := YoungDiagram.ofPartition μ'
    let d := n - D.rowLen 0
    let α : ℝ := 1 - (d : ℝ) / (n : ℝ)
    ∑ τ ∈ S2, |(spechtChar τ σ' : ℝ)| ≤
      ((d : ℝ) / (n : ℝ)) * α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) := by
  classical
  intro D d α
  have hd2' : 2 ≤ d := hd2
  have hd_small' : 1000 * d ≤ n := hd_small
  have hr_sub' : r ≤ n - 2 * d - 1 := hr_sub
  let q : ℝ := 999 / 1000
  have hq0 : (0 : ℝ) < q := by norm_num [q]
  have hDcard : D.card = n := YoungDiagram.card_ofPartition μ'
  have hrow_le_n : D.rowLen 0 ≤ n := by
    have := PaperLib.Roichman.rowLen_zero_add_one_le_card D; omega
  have hk_le_n : σ.supportFinset.card ≤ n := by
    have := Finset.card_le_univ σ.supportFinset; simpa using this
  have hα_eq : α = (D.rowLen 0 : ℝ) / (n : ℝ) := one_sub_sub_div_eq (by omega) hrow_le_n
  have hα_ge_q : q ≤ α := q_le_one_sub_div (by omega) hd_small'
  have hα_pos : 0 < α := lt_of_lt_of_le hq0 hα_ge_q
  let m := n - r
  have hm5 : 5 ≤ m := by omega
  have hm_lt : m < n := by omega
  by_cases hr_le_d : r ≤ d
  · have hS2_term : ∀ τ ∈ S2, |(spechtChar τ σ' : ℝ)| ≤
        (2 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ)) *
          (standardCount (YoungDiagram.ofPartition τ) : ℝ) := by
      intro τ hτ
      obtain ⟨hrim, h0_not⟩ := (hS2 τ).mp hτ
      set E := YoungDiagram.ofPartition τ
      have hEcard : E.card = m := YoungDiagram.card_ofPartition τ
      have hE_row0 : E.rowLen 0 = D.rowLen 0 :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows hrim.le h0_not
      have hE_col0 : E.colLen 0 ≤ E.rowLen 0 := by
        have hcol : E.colLen 0 ≤ D.colLen 0 := YoungDiagram.colLen_le_of_le hrim.le 0
        have hrgc : D.colLen 0 ≤ D.rowLen 0 := hrow_ge_col
        omega
      have hE_edge_eq : max (max ((E.rowLen 0 : ℝ) / (m : ℝ))
          ((E.colLen 0 : ℝ) / (m : ℝ))) q = (D.rowLen 0 : ℝ) / (m : ℝ) := by
        have hrc : (E.colLen 0 : ℝ) / (m : ℝ) ≤ (E.rowLen 0 : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hE_col0) (by positivity)
        have hge_α : α ≤ (D.rowLen 0 : ℝ) / (m : ℝ) := by
          rw [hα_eq]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by positivity) (by exact_mod_cast (by omega : m ≤ n))
        rw [max_eq_left hrc, hE_row0, max_eq_left (hα_ge_q.trans hge_α)]
      have hIH := ih m hm_lt hm5 τ σ'
      have hfE_eq : (spechtChar τ 1 : ℝ) = (standardCount E : ℝ) := by
        rw [spechtChar_one, finrank_spechtModule]; rfl
      have hfE_pos : (0 : ℝ) < (standardCount E : ℝ) :=
        Nat.cast_pos.mpr (PaperLib.Roichman.standardCount_pos E)
      rw [abs_div, hfE_eq, abs_of_pos hfE_pos, div_le_iff₀ hfE_pos, hE_edge_eq] at hIH
      have hratio : ((D.rowLen 0 : ℝ) / (m : ℝ)) = α * ((n : ℝ) / (m : ℝ)) := by
        rw [hα_eq]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      have hnm_le : (n : ℝ) / (m : ℝ) ≤ Real.exp (2 * (r : ℝ) / (n : ℝ)) := by
        have hm_ge : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
        have h1 : (n : ℝ) / (m : ℝ) ≤ 1 + 2 * (r : ℝ) / (n : ℝ) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hnm_eq : (n : ℝ) / (m : ℝ) = 1 + (r : ℝ) / (m : ℝ) := by
            have : (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : m + r = n)
            field_simp; linarith
          rw [hnm_eq]
          have hdiv : (r : ℝ) / (m : ℝ) ≤ 2 * (r : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hm_pos hn_pos]
            nlinarith [Nat.cast_nonneg (α := ℝ) r]
          linarith
        exact h1.trans (by linarith [Real.add_one_le_exp (2 * (r : ℝ) / (n : ℝ))])
      have hfactor1 :
          ((n : ℝ) / (m : ℝ)) ^ (c * (σ'.supportFinset.card : ℝ)) ≤ (500 / 499 : ℝ) ^ r := by
        have hexp_le : (2 * (r : ℝ) / (n : ℝ)) * (c * (σ'.supportFinset.card : ℝ)) ≤
            (2 * c) * (r : ℝ) := by
          have hk'_le : (σ'.supportFinset.card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : σ'.supportFinset.card ≤ n)
          have hdiv_le : (σ'.supportFinset.card : ℝ) / (n : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).mpr hk'_le
          have h1 : (2 * (r : ℝ) / (n : ℝ)) * (c * (σ'.supportFinset.card : ℝ)) =
              ((2 * c) * (r : ℝ)) * ((σ'.supportFinset.card : ℝ) / (n : ℝ)) := by ring
          rw [h1]
          nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc_pos.le)
            (Nat.cast_nonneg (α := ℝ) r)]
        have hexp_2c : Real.exp (2 * c) ≤ 500 / 499 := by
          have h1 : 1 - 2 * c ≤ Real.exp (-(2 * c)) := by
            have := Real.add_one_le_exp (-(2 * c)); linarith
          have h2 : (499 / 500 : ℝ) ≤ Real.exp (-(2 * c)) := by linarith
          rw [Real.exp_neg] at h2
          have hinv := inv_anti₀ (by norm_num) h2
          rw [inv_inv] at hinv
          norm_num at hinv
          exact hinv
        calc
          ((n : ℝ) / (m : ℝ)) ^ (c * (σ'.supportFinset.card : ℝ))
            ≤ (Real.exp (2 * (r : ℝ) / (n : ℝ))) ^ (c * (σ'.supportFinset.card : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hnm_le
                (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
          _ = Real.exp ((2 * (r : ℝ) / (n : ℝ)) * (c * (σ'.supportFinset.card : ℝ))) :=
              (Real.exp_mul _ _).symm
          _ ≤ Real.exp ((2 * c) * (r : ℝ)) := Real.exp_le_exp.mpr hexp_le
          _ = (Real.exp (2 * c)) ^ (r : ℝ) := Real.exp_mul _ _
          _ = (Real.exp (2 * c)) ^ r := Real.rpow_natCast _ _
          _ ≤ (500 / 499 : ℝ) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le hexp_2c r
      have hfactor2 :
          α ^ (c * (σ'.supportFinset.card : ℝ)) ≤
            (1000 / 999 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ)) := by
        have hkR : (σ'.supportFinset.card : ℝ) + (r : ℝ) = (σ.supportFinset.card : ℝ) := by
          exact_mod_cast hsupp'
        have hsplit_α : α ^ (c * (σ.supportFinset.card : ℝ)) =
            α ^ (c * (σ'.supportFinset.card : ℝ)) * α ^ (c * (r : ℝ)) := by
          rw [← Real.rpow_add hα_pos, ← mul_add, hkR]
        have hinv_α : α⁻¹ ≤ 1000 / 999 := by
          have h := inv_anti₀ hq0 hα_ge_q
          norm_num [q] at h
          exact h
        have hinv_pow : (α⁻¹) ^ (c * (r : ℝ)) ≤ (1000 / 999 : ℝ) ^ r := by
          calc
            (α⁻¹) ^ (c * (r : ℝ))
              ≤ (1000 / 999 : ℝ) ^ (c * (r : ℝ)) :=
                Real.rpow_le_rpow (inv_nonneg.mpr hα_pos.le) hinv_α
                  (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
            _ ≤ (1000 / 999 : ℝ) ^ (r : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
            _ = (1000 / 999 : ℝ) ^ r := Real.rpow_natCast _ _
        have hmul : α ^ (c * (σ'.supportFinset.card : ℝ)) =
            (α⁻¹) ^ (c * (r : ℝ)) * α ^ (c * (σ.supportFinset.card : ℝ)) := by
          rw [hsplit_α, Real.inv_rpow hα_pos.le]
          have hne : α ^ (c * (r : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
          field_simp
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hinv_pow (by positivity)
      have hpow_comb :
          ((D.rowLen 0 : ℝ) / (m : ℝ)) ^ (c * (σ'.supportFinset.card : ℝ)) ≤
            (2 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ)) := by
        rw [hratio, Real.mul_rpow hα_pos.le (by positivity)]
        calc
          α ^ (c * (σ'.supportFinset.card : ℝ)) *
              ((n : ℝ) / (m : ℝ)) ^ (c * (σ'.supportFinset.card : ℝ))
            ≤ ((1000 / 999 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ))) * (500 / 499 : ℝ) ^ r :=
              mul_le_mul hfactor2 hfactor1 (by positivity) (by positivity)
          _ = ((1000 / 999 : ℝ) * (500 / 499 : ℝ)) ^ r * α ^ (c * (σ.supportFinset.card : ℝ)) := by
              rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
      exact hIH.trans (mul_le_mul_of_nonneg_right hpow_comb hfE_pos.le)
    have hsum_f :
        ∑ τ ∈ S2, (standardCount (YoungDiagram.ofPartition τ) : ℝ) ≤
          (2 * (d : ℝ) / (n : ℝ)) ^ r * (standardCount D : ℝ) := by
      have hinj_sum :
          ∑ τ ∈ S2, (standardCount (YoungDiagram.ofPartition τ) : ℝ) ≤
          ∑ ν ∈ (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν),
            (standardCount ν : ℝ) := by
        have heq :
            ∑ τ ∈ S2, (standardCount (YoungDiagram.ofPartition τ) : ℝ) =
            ∑ ν ∈ S2.image YoungDiagram.ofPartition, (standardCount ν : ℝ) := by
          rw [Finset.sum_image]
          intro a _ b _ h; exact YoungDiagram.ofPartition_injective h
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
        intro ν hν
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hν
        obtain ⟨hrim, h0_not⟩ := (hS2 τ).mp hτ
        have hcardτ : (YoungDiagram.ofPartition τ).card = m := YoungDiagram.card_ofPartition τ
        exact Finset.mem_filter.mpr
          ⟨PaperLib.Roichman.mem_rimHookRemovals.mpr ⟨hrim, by omega⟩, h0_not⟩
      have hT2 := PaperLib.Roichman.sum_standardCount_type2_le (D := D) (r := r) (by omega)
      rw [hDcard] at hT2
      exact hinj_sum.trans hT2
    have h4d_pow : (2 : ℝ) ^ r * (2 * (d : ℝ) / (n : ℝ)) ^ r ≤ (d : ℝ) / (n : ℝ) := by
      have h1 : (2 : ℝ) ^ r * (2 * (d : ℝ) / (n : ℝ)) ^ r = (4 * (d : ℝ) / (n : ℝ)) ^ r := by
        rw [← mul_pow]; congr 1; ring
      rw [h1]
      have hle1 : 4 * (d : ℝ) / (n : ℝ) ≤ 4 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1000 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_small'
        linarith
      have hsplit_r : r = (r - 1) + 1 := by omega
      have hr1 : 1 ≤ r - 1 := by omega
      calc
        (4 * (d : ℝ) / (n : ℝ)) ^ r
          = (4 * (d : ℝ) / (n : ℝ)) ^ (r - 1) * (4 * (d : ℝ) / (n : ℝ)) := by
              conv_lhs => rw [hsplit_r, pow_succ]
        _ ≤ (4 / 1000 : ℝ) ^ (r - 1) * (4 * (d : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle1 _) (by positivity)
        _ ≤ (4 / 1000 : ℝ) ^ 1 * (4 * (d : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr1) (by positivity)
        _ ≤ (d : ℝ) / (n : ℝ) := by
              have hnn : (0 : ℝ) ≤ (d : ℝ) / (n : ℝ) := by positivity
              have heq : (4 / 1000 : ℝ) ^ 1 * (4 * (d : ℝ) / (n : ℝ)) =
                  (16 / 1000 : ℝ) * ((d : ℝ) / (n : ℝ)) := by ring
              linarith
    calc
      ∑ τ ∈ S2, |(spechtChar τ σ' : ℝ)|
        ≤ ∑ τ ∈ S2, ((2 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ)) *
              (standardCount (YoungDiagram.ofPartition τ) : ℝ)) := Finset.sum_le_sum hS2_term
      _ = ((2 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ))) *
            ∑ τ ∈ S2, (standardCount (YoungDiagram.ofPartition τ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ r * α ^ (c * (σ.supportFinset.card : ℝ))) *
            ((2 * (d : ℝ) / (n : ℝ)) ^ r * (standardCount D : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ = ((2 : ℝ) ^ r * (2 * (d : ℝ) / (n : ℝ)) ^ r) *
            (α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ)) := by ring
      _ ≤ ((d : ℝ) / (n : ℝ)) * (α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ)) :=
            mul_le_mul_of_nonneg_right h4d_pow (by positivity)
      _ = ((d : ℝ) / (n : ℝ)) * α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) := by
            ring
  · have hempty : S2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨hrim, h0_not⟩ := (hS2 τ).mp hτ
      have hrow0 : (YoungDiagram.ofPartition τ).rowLen 0 = D.rowLen 0 :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows hrim.le h0_not
      have hcardτ : (YoungDiagram.ofPartition τ).card = m := YoungDiagram.card_ofPartition τ
      have hle := PaperLib.Roichman.rowLen_zero_add_one_le_card (YoungDiagram.ofPartition τ)
      omega
    rw [hempty, Finset.sum_empty]
    positivity

/-- Subcase A2 (`r ≥ n - 2 * d`): direct single-step bound via Type 1 + Type 3 rim hooks. -/
private theorem roichman_edge_large_cycle {n r : ℕ} {c : ℝ}
    (hn : 5 ≤ n) (hc_pos : 0 < c) (hc_le_1000 : c ≤ 1 / 1000)
    (μ' : n.Partition) (σ : Equiv.Perm (Fin n)) (hr_mem : r ∈ σ.cycleType)
    (hr_big : n - 2 * (n - (YoungDiagram.ofPartition μ').rowLen 0) ≤ r)
    (hd2 : 2 ≤ n - (YoungDiagram.ofPartition μ').rowLen 0)
    (hd_small : 1000 * (n - (YoungDiagram.ofPartition μ').rowLen 0) ≤ n) :
    let D := YoungDiagram.ofPartition μ'
    let d := n - D.rowLen 0
    let α : ℝ := 1 - (d : ℝ) / (n : ℝ)
    |(spechtChar μ' σ : ℝ)| ≤ α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) := by
  classical
  intro D d α
  have hd2' : 2 ≤ d := hd2
  have hd_small' : 1000 * d ≤ n := hd_small
  have hr_big' : n - 2 * d ≤ r := hr_big
  let q : ℝ := 999 / 1000
  have hq0 : (0 : ℝ) < q := by norm_num [q]
  have hDcard : D.card = n := YoungDiagram.card_ofPartition μ'
  have hfpos : (0 : ℝ) < (standardCount D : ℝ) :=
    Nat.cast_pos.mpr (PaperLib.Roichman.standardCount_pos D)
  have hk_le_n : σ.supportFinset.card ≤ n := by
    have := Finset.card_le_univ σ.supportFinset; simpa using this
  have hα_ge_q : q ≤ α := q_le_one_sub_div (by omega) hd_small'
  have hα_pos : 0 < α := lt_of_lt_of_le hq0 hα_ge_q
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) n)]
  let rest := (σ.cycleType.erase r).toList
  have hrs : ((r :: rest : List ℕ) : Multiset ℕ) = σ.cycleType := by
    change r ::ₘ (rest : Multiset ℕ) = σ.cycleType
    simp only [rest, Multiset.coe_toList]
    exact Multiset.cons_erase hr_mem
  have hmn : |(spechtChar μ' σ : ℝ)| ≤ (PaperLib.Roichman.rimHookWeight D [r] : ℝ) := by
    have h1 := PaperLib.Roichman.abs_spechtChar_le_rimHookWeight μ' σ (r :: rest) hrs
    have h2 := rimHookWeight_cons_le_singleton D r rest
    exact_mod_cast h1.trans (Nat.cast_le.mpr h2)
  have hsplit : (PaperLib.Roichman.rimHookWeight D [r] : ℝ) =
      (∑ ν ∈ (rimHookRemovals D r).filter (fun ν => D.rimHookRows ν = {0}),
          (standardCount ν : ℝ)) +
      (∑ ν ∈ (rimHookRemovals D r).filter
          (fun ν => 0 ∈ D.rimHookRows ν ∧ 1 ∈ D.rimHookRows ν),
          (standardCount ν : ℝ)) := by
    rw [PaperLib.Roichman.rimHookWeight_cons]
    simp only [PaperLib.Roichman.rimHookWeight_nil, Nat.cast_sum]
    have hdisj : Disjoint
        ((rimHookRemovals D r).filter (fun ν => D.rimHookRows ν = {0}))
        ((rimHookRemovals D r).filter (fun ν => 0 ∈ D.rimHookRows ν ∧ 1 ∈ D.rimHookRows ν)) := by
      rw [Finset.disjoint_left]
      intro ν h1 h2
      have heq := (Finset.mem_filter.mp h1).2
      have h1in := (Finset.mem_filter.mp h2).2.2
      rw [heq, Finset.mem_singleton] at h1in
      omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ν
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hν
      obtain ⟨hrim, hcard⟩ := PaperLib.Roichman.mem_rimHookRemovals.mp hν
      obtain ⟨a, b, hab_le, hab⟩ := hrim.exists_rimHookRows_eq_Icc
      have ha0 : a = 0 := by
        by_contra ha_ne
        have h0not : 0 ∉ D.rimHookRows ν := by rw [hab, Finset.mem_Icc]; omega
        have hrow0 := YoungDiagram.rowLen_eq_of_notMem_rimHookRows hrim.le h0not
        have hle := PaperLib.Roichman.rowLen_zero_add_one_le_card ν
        omega
      subst ha0
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · left; exact ⟨hν, by simpa using hab⟩
      · right
        refine ⟨hν, ?_, ?_⟩ <;> (rw [hab, Finset.mem_Icc]; omega)
    · rintro (⟨hν, _⟩ | ⟨hν, _⟩) <;> exact hν
  have hα_ck : α ^ (c * (n : ℝ)) ≤ α ^ (c * (σ.supportFinset.card : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le1
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_le_n) hc_pos.le)
  have hT1_sum :
      ∑ ν ∈ (rimHookRemovals D r).filter (fun ν => D.rimHookRows ν = {0}),
          (standardCount ν : ℝ) ≤
        (1 / 2 : ℝ) * α ^ (c * (n : ℝ)) * (standardCount D : ℝ) := by
    set U1 := (rimHookRemovals D r).filter (fun ν => D.rimHookRows ν = {0})
    have hcard1 : U1.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun ν₁ hν₁ ν₂ hν₂ => ?_
      exact PaperLib.Roichman.eq_of_rimHookRows_eq_singleton_zero
        (Finset.mem_filter.mp hν₁).1 (Finset.mem_filter.mp hν₂).1
        (Finset.mem_filter.mp hν₁).2 (Finset.mem_filter.mp hν₂).2
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard1 with ⟨ν₀, hsub⟩
    by_cases hν₀ : ν₀ ∈ U1
    · have hU1_eq : U1 = {ν₀} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hν₀)
      rw [hU1_eq, Finset.sum_singleton]
      have hbd := PaperLib.Roichman.standardCount_le_of_rimHookRows_zero
        (Finset.mem_filter.mp hν₀).1 (Finset.mem_filter.mp hν₀).2
      rw [hDcard] at hbd
      have hrem_ge : (3 / 4 : ℝ) * (n : ℝ) + c * (n : ℝ) ≤ (r : ℝ) := by
        have hrR : (n : ℝ) - 2 * (d : ℝ) ≤ (r : ℝ) := by
          have : (n - 2 * d : ℕ) ≤ r := hr_big'
          have hR : ((n - 2 * d : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
          have hsub_nat : (n - 2 * d) + 2 * d = n := by omega
          have hsubR : ((n - 2 * d : ℕ) : ℝ) + 2 * (d : ℝ) = (n : ℝ) := by exact_mod_cast hsub_nat
          linarith
        have hdR : 1000 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_small'
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hα_34 : α ^ ((3 / 4 : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
        have h1 : α ≤ Real.exp (-(d : ℝ) / (n : ℝ)) := by
          dsimp [α]
          have h := Real.add_one_le_exp (-(d : ℝ) / (n : ℝ))
          have hneg : -(d : ℝ) / (n : ℝ) = -((d : ℝ) / (n : ℝ)) := neg_div _ _
          linarith
        have h2 : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
          have he : (5 / 2 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
            have := Real.add_one_le_exp (3 / 2 : ℝ); linarith
          rw [Real.exp_neg]
          have hinv := inv_anti₀ (by norm_num) he
          linarith
        calc
          α ^ ((3 / 4 : ℝ) * (n : ℝ))
            ≤ (Real.exp (-(d : ℝ) / (n : ℝ))) ^ ((3 / 4 : ℝ) * (n : ℝ)) :=
                Real.rpow_le_rpow hα_pos.le h1 (by positivity)
          _ = Real.exp ((-(d : ℝ) / (n : ℝ)) * ((3 / 4 : ℝ) * (n : ℝ))) :=
                (Real.exp_mul _ _).symm
          _ = Real.exp (-(3 / 4 : ℝ) * (d : ℝ)) := by
                congr 1
                have hn0 : (n : ℝ) ≠ 0 := by positivity
                field_simp
          _ ≤ Real.exp (-(3 / 2 : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2'
                linarith
          _ ≤ 1 / 2 := h2
      have hpow_le : α ^ r ≤ (1 / 2 : ℝ) * α ^ (c * (n : ℝ)) := by
        rw [← Real.rpow_natCast α r]
        calc
          α ^ (r : ℝ)
            ≤ α ^ ((3 / 4 : ℝ) * (n : ℝ) + c * (n : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le1 hrem_ge
          _ = α ^ ((3 / 4 : ℝ) * (n : ℝ)) * α ^ (c * (n : ℝ)) := Real.rpow_add hα_pos _ _
          _ ≤ (1 / 2 : ℝ) * α ^ (c * (n : ℝ)) := mul_le_mul_of_nonneg_right hα_34 (by positivity)
      exact hbd.trans (mul_le_mul_of_nonneg_right hpow_le hfpos.le)
    · have hU1_eq : U1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact hν₀ (Finset.mem_singleton.mp (hsub hx) ▸ hx)
      rw [hU1_eq, Finset.sum_empty]
      positivity
  have hT3_sum :
      ∑ ν ∈ (rimHookRemovals D r).filter
          (fun ν => 0 ∈ D.rimHookRows ν ∧ 1 ∈ D.rimHookRows ν),
          (standardCount ν : ℝ) ≤
        (1 / 4 : ℝ) * α ^ (c * (n : ℝ)) * (standardCount D : ℝ) := by
    have hT3 := PaperLib.Roichman.sum_standardCount_type3_le (D := D) (r := r) (by omega) (by omega)
    rw [hDcard] at hT3
    have hα_cn_ge : (1 / 10 : ℝ) ^ d ≤ α ^ (c * (n : ℝ)) := by
      have hα_exp : Real.exp (-2 * (d : ℝ) / (n : ℝ)) ≤ α := by
        have h1 : α⁻¹ ≤ 1 + 2 * (d : ℝ) / (n : ℝ) := by
          have hdn : (d : ℝ) / (n : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : 1000 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_small'
            linarith
          rw [inv_le_iff_one_le_mul₀ hα_pos]
          have hident : (1 + 2 * (d : ℝ) / (n : ℝ)) * α =
              1 + ((d : ℝ) / (n : ℝ)) * (1 - 2 * ((d : ℝ) / (n : ℝ))) := by
            dsimp [α]; ring
          rw [hident]
          nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) n)]
        have h2 : α⁻¹ ≤ Real.exp (2 * (d : ℝ) / (n : ℝ)) :=
          h1.trans (by linarith [Real.add_one_le_exp (2 * (d : ℝ) / (n : ℝ))])
        have hinv := inv_anti₀ (inv_pos.mpr hα_pos) h2
        rw [inv_inv, ← Real.exp_neg] at hinv
        have hneg : -(2 * (d : ℝ) / (n : ℝ)) = -2 * (d : ℝ) / (n : ℝ) := by ring
        rwa [hneg] at hinv
      have h10 : (1 / 10 : ℝ) ≤ Real.exp (-2 * c) := by
        have := Real.add_one_le_exp (-2 * c); linarith
      calc
        (1 / 10 : ℝ) ^ d
          ≤ (Real.exp (-2 * c)) ^ d := pow_le_pow_left₀ (by norm_num) h10 d
        _ = Real.exp ((d : ℕ) * (-2 * c)) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp ((-2 * (d : ℝ) / (n : ℝ)) * (c * (n : ℝ))) := by
              congr 1
              have hn0 : (n : ℝ) ≠ 0 := by positivity
              field_simp
        _ = (Real.exp (-2 * (d : ℝ) / (n : ℝ))) ^ (c * (n : ℝ)) := Real.exp_mul _ _
        _ ≤ α ^ (c * (n : ℝ)) :=
              Real.rpow_le_rpow (Real.exp_pos _).le hα_exp
                (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
    have hd_200 : (d : ℝ) * (1 / 200 : ℝ) ^ d ≤ (1 / 4 : ℝ) * (1 / 10 : ℝ) ^ d := by
      have h4d : 4 * (d : ℝ) ≤ (20 : ℝ) ^ d := by
        exact_mod_cast PaperLib.Roichman.four_mul_le_twenty_pow (by omega : 1 ≤ d)
      have hpos20 : (0 : ℝ) < (20 : ℝ) ^ d := by positivity
      have hdiv : (d : ℝ) / (20 : ℝ) ^ d ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hpos20 (by norm_num)]; linarith
      have hsplit_200 : (1 / 200 : ℝ) ^ d = (1 / (20 : ℝ) ^ d) * (1 / 10 : ℝ) ^ d := by
        rw [← one_div_pow, ← mul_pow]; congr 1; norm_num
      rw [hsplit_200, ← mul_assoc, mul_one_div]
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    exact hT3.trans (mul_le_mul_of_nonneg_right
      (hd_200.trans (mul_le_mul_of_nonneg_left hα_cn_ge (by norm_num))) hfpos.le)
  calc
    |(spechtChar μ' σ : ℝ)|
      ≤ (PaperLib.Roichman.rimHookWeight D [r] : ℝ) := hmn
    _ ≤ (1 / 2 : ℝ) * α ^ (c * (n : ℝ)) * (standardCount D : ℝ) +
          (1 / 4 : ℝ) * α ^ (c * (n : ℝ)) * (standardCount D : ℝ) := by
          rw [hsplit]; exact add_le_add hT1_sum hT3_sum
    _ ≤ α ^ (c * (n : ℝ)) * (standardCount D : ℝ) := by
          have hnn : (0 : ℝ) ≤ α ^ (c * (n : ℝ)) * (standardCount D : ℝ) := by positivity
          linarith
    _ ≤ α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) :=
          mul_le_mul_of_nonneg_right hα_ck hfpos.le

/-! ### 3. Main Strong-Induction Theorem (`PaperLib.Roichman.roichman_spechtChar_bound_proof`) -/

/-- **Unconditional proof of Roichman's character ratio bound** under standard Lean axioms. -/
theorem roichman_spechtChar_bound_proof :
    ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ q < 1 ∧
      ∀ ⦃n : ℕ⦄, 5 ≤ n → ∀ (μ : n.Partition) (σ : Equiv.Perm (Fin n)),
        |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
          (max (max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
            (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))) q) ^
            (c * (σ.supportFinset.card : ℝ)) := by
  classical
  let N₀ : ℕ := 80000 * 2 ^ 17
  let q : ℝ := 999 / 1000
  have hq0 : (0 : ℝ) < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  obtain ⟨c₀, hc₀_pos, hfin⟩ := exists_pos_roichman_of_lt N₀ hq0 hq1
  let c : ℝ := min (1 / (10 ^ 11 : ℝ)) (min c₀ (1 / 1000 : ℝ))
  have hc_pos : 0 < c := lt_min (by norm_num) (lt_min hc₀_pos (by norm_num))
  have hc_le_B : c ≤ 1 / (10 ^ 11 : ℝ) := min_le_left _ _
  have hc_le_c0 : c ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_1000 : c ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, q, hc_pos, hq0, hq1, ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn μ σ
    by_cases hltN : n < N₀
    · have hbase := hfin hn hltN μ σ
      set b : ℝ := max (max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
        (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))) q
      have hb_pos : 0 < b := lt_of_lt_of_le hq0 (le_max_right _ _)
      have hb_le1 : b ≤ 1 := by
        set D := YoungDiagram.ofPartition μ
        have hDcard : D.card = n := YoungDiagram.card_ofPartition μ
        have hr_le : D.rowLen 0 ≤ n := by
          have := PaperLib.Roichman.rowLen_zero_add_one_le_card D; omega
        have hc_le : D.colLen 0 ≤ n := by
          have := PaperLib.Roichman.colLen_zero_sub_one_le_card_sub_rowLen_zero D
          have h1 : 1 ≤ D.rowLen 0 := by
            by_contra h0
            have hz : D.rowLen 0 = 0 := by omega
            have hcard0 : D.card = 0 := by
              rw [D.card_eq_sum_range_rowLen (N := D.colLen 0) le_rfl]
              refine Finset.sum_eq_zero fun i _ =>
                Nat.eq_zero_of_le_zero ((D.rowLen_anti 0 i (Nat.zero_le i)).trans hz.le)
            omega
          omega
        refine max_le (max_le ?_ ?_) hq1.le
        · rw [div_le_one (by positivity)]; exact_mod_cast hr_le
        · rw [div_le_one (by positivity)]; exact_mod_cast hc_le
      have hexp : c * (σ.supportFinset.card : ℝ) ≤ c₀ * (σ.supportFinset.card : ℝ) :=
        mul_le_mul_of_nonneg_right hc_le_c0 (Nat.cast_nonneg _)
      exact hbase.trans (Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le1 hexp)
    · have hN : N₀ ≤ n := by omega
      have hwlog : ∀ (μ' : n.Partition),
          (YoungDiagram.ofPartition μ').colLen 0 ≤ (YoungDiagram.ofPartition μ').rowLen 0 →
          |(spechtChar μ' σ : ℝ) / (spechtChar μ' 1 : ℝ)| ≤
            (max (max (((YoungDiagram.ofPartition μ').rowLen 0 : ℝ) / (n : ℝ))
              (((YoungDiagram.ofPartition μ').colLen 0 : ℝ) / (n : ℝ))) q) ^
              (c * (σ.supportFinset.card : ℝ)) := by
        intro μ' hrow_ge_col
        set D := YoungDiagram.ofPartition μ'
        have hDcard : D.card = n := YoungDiagram.card_ofPartition μ'
        have h1eq : (spechtChar μ' 1 : ℝ) = (standardCount D : ℝ) := by
          rw [spechtChar_one, finrank_spechtModule]; rfl
        have hfpos : (0 : ℝ) < (standardCount D : ℝ) :=
          Nat.cast_pos.mpr (PaperLib.Roichman.standardCount_pos D)
        by_cases hk0 : σ.supportFinset.card = 0
        · have hσ1 : σ = 1 := Equiv.Perm.supportFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hk0)
          subst hσ1; simp
        · by_cases hk1 : σ.supportFinset.card = 1
          · exfalso
            have hsum : σ.cycleType.sum = 1 := by rw [Equiv.Perm.sum_cycleType]; exact hk1
            by_cases h0 : σ.cycleType = 0
            · rw [h0, Multiset.sum_zero] at hsum; omega
            · obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero h0
              have := Equiv.Perm.two_le_of_mem_cycleType hr
              have := Multiset.le_sum_of_mem hr
              omega
          · by_cases hk2 : σ.supportFinset.card = 2
            · have hswap := abs_spechtChar_div_le_of_support_two (by omega) μ' hk2
              set b : ℝ := max (max ((D.rowLen 0 : ℝ) / (n : ℝ)) ((D.colLen 0 : ℝ) / (n : ℝ))) q
              have hle_b : max ((D.rowLen 0 : ℝ) / (n : ℝ)) ((D.colLen 0 : ℝ) / (n : ℝ)) ≤ b :=
                le_max_left _ _
              have hb_pos : 0 < b := lt_of_lt_of_le hq0 (le_max_right _ _)
              have hb_le1 : b ≤ 1 := by
                have hr_le : D.rowLen 0 ≤ n := by
                  have := PaperLib.Roichman.rowLen_zero_add_one_le_card D; omega
                refine max_le (max_le ?_ ?_) hq1.le
                · rw [div_le_one (by positivity)]; exact_mod_cast hr_le
                · rw [div_le_one (by positivity)]; exact_mod_cast (hrow_ge_col.trans hr_le)
              have hrpow : b ≤ b ^ (c * (σ.supportFinset.card : ℝ)) := by
                conv_lhs => rw [← Real.rpow_one b]
                refine Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le1 ?_
                rw [hk2]; norm_num; linarith
              exact hswap.trans (hle_b.trans hrpow)
            · set d := n - D.rowLen 0
              have hrow_le_n : D.rowLen 0 ≤ n := by
                have := PaperLib.Roichman.rowLen_zero_add_one_le_card D; omega
              by_cases hd0 : d = 0
              · have hbase1 : max (max ((D.rowLen 0 : ℝ) / (n : ℝ))
                    ((D.colLen 0 : ℝ) / (n : ℝ))) q = 1 := by
                  have hr1 : (D.rowLen 0 : ℝ) / (n : ℝ) = 1 := by
                    have : D.rowLen 0 = n := by omega
                    rw [this, div_self (by positivity)]
                  have hc1 : (D.colLen 0 : ℝ) / (n : ℝ) ≤ 1 := by
                    rw [div_le_one (by positivity)]; exact_mod_cast (hrow_ge_col.trans hrow_le_n)
                  rw [hr1, max_eq_left hc1, max_eq_left hq1.le]
                rw [hbase1, Real.one_rpow]
                exact abs_spechtChar_div_le_one μ' σ
              · by_cases hd1 : d = 1
                · have hrow_d1 : (YoungDiagram.ofPartition μ').rowLen 0 = n - 1 := by
                    change D.rowLen 0 = n - 1; omega
                  exact roichman_case_d_eq_one hn hrow_d1 hc_pos hc_le_1000 σ
                · by_cases hbulk : n < 1000 * d
                  · have hrow_bulk : 1000 * D.rowLen 0 ≤ 999 * n := by omega
                    have hcol_bulk : 1000 * D.colLen 0 ≤ 999 * n := by omega
                    have hbd := roichman_bulk_bound hN μ' hrow_bulk hcol_bulk σ
                    set b : ℝ := max (max ((D.rowLen 0 : ℝ) / (n : ℝ))
                      ((D.colLen 0 : ℝ) / (n : ℝ))) q
                    have hq_le_b : q ≤ b := le_max_right _ _
                    have h1 : (q : ℝ) ^ ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) ≤
                        q ^ (c * (σ.supportFinset.card : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le
                        (mul_le_mul_of_nonneg_right hc_le_B (Nat.cast_nonneg _))
                    have h2 : q ^ (c * (σ.supportFinset.card : ℝ)) ≤
                        b ^ (c * (σ.supportFinset.card : ℝ)) :=
                      Real.rpow_le_rpow hq0.le hq_le_b
                        (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
                    exact hbd.trans (h1.trans h2)
                  · have hd2 : 2 ≤ d := by omega
                    have hd_small : 1000 * d ≤ n := by omega
                    set α : ℝ := 1 - (d : ℝ) / (n : ℝ)
                    have hα_eq : α = (D.rowLen 0 : ℝ) / (n : ℝ) :=
                      one_sub_sub_div_eq (by omega) hrow_le_n
                    have hα_ge_q : q ≤ α := q_le_one_sub_div (by omega) hd_small
                    have hmax_eq : max (max ((D.rowLen 0 : ℝ) / (n : ℝ))
                        ((D.colLen 0 : ℝ) / (n : ℝ))) q = α := by
                      have h1 : (D.colLen 0 : ℝ) / (n : ℝ) ≤ (D.rowLen 0 : ℝ) / (n : ℝ) :=
                        div_le_div_of_nonneg_right (by exact_mod_cast hrow_ge_col) (by positivity)
                      rw [max_eq_left h1, ← hα_eq, max_eq_left hα_ge_q]
                    rw [hmax_eq, abs_div, h1eq, abs_of_pos hfpos, div_le_iff₀ hfpos]
                    have hcyc_ne : σ.cycleType ≠ 0 := by
                      intro h0
                      have hsum := Equiv.Perm.sum_cycleType σ
                      rw [h0, Multiset.sum_zero] at hsum; omega
                    obtain ⟨r, hr_mem⟩ := Multiset.exists_mem_of_ne_zero hcyc_ne
                    have hr2 : 2 ≤ r := Equiv.Perm.two_le_of_mem_cycleType hr_mem
                    by_cases hsubA1 : r ≤ n - 2 * d - 1
                    · set m := n - r
                      obtain ⟨σ', hparts, hsupp'⟩ := exists_perm_erase_cycle σ hr_mem
                      have hmn := spechtChar_eq_sum_rimHook (m := m) (r := r) μ' σ σ' hparts
                      have habs_le : |(spechtChar μ' σ : ℝ)| ≤
                          ∑ τ ∈ (Finset.univ : Finset m.Partition).filter
                              (fun τ => D.IsRimHook (YoungDiagram.ofPartition τ)),
                            |(spechtChar τ σ' : ℝ)| := by
                        rw [hmn]
                        push_cast
                        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                        refine Finset.sum_le_sum fun τ _ => ?_
                        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                      set S := (Finset.univ : Finset m.Partition).filter
                        (fun τ => D.IsRimHook (YoungDiagram.ofPartition τ))
                      set S1 := S.filter (fun τ => 0 ∈ D.rimHookRows (YoungDiagram.ofPartition τ))
                      set S2 := S.filter (fun τ => 0 ∉ D.rimHookRows (YoungDiagram.ofPartition τ))
                      have hS_split : ∑ τ ∈ S, |(spechtChar τ σ' : ℝ)| =
                          (∑ τ ∈ S1, |(spechtChar τ σ' : ℝ)|) +
                            ∑ τ ∈ S2, |(spechtChar τ σ' : ℝ)| :=
                        (Finset.sum_filter_add_sum_filter_not S
                          (fun τ => 0 ∈ D.rimHookRows (YoungDiagram.ofPartition τ)) _).symm
                      have hS1_iff : ∀ τ, τ ∈ S1 ↔
                          (YoungDiagram.ofPartition μ').IsRimHook (YoungDiagram.ofPartition τ) ∧
                          0 ∈ (YoungDiagram.ofPartition μ').rimHookRows
                            (YoungDiagram.ofPartition τ) := fun τ => by
                        simp [S1, S, D]
                      have hS2_iff : ∀ τ, τ ∈ S2 ↔
                          (YoungDiagram.ofPartition μ').IsRimHook (YoungDiagram.ofPartition τ) ∧
                          0 ∉ (YoungDiagram.ofPartition μ').rimHookRows
                            (YoungDiagram.ofPartition τ) := fun τ => by
                        simp [S2, S, D]
                      have hS1_le := roichman_edge_small_S1 hn hc_pos hc_le_1000 μ' σ σ'
                        S1 hS1_iff hr2 hsubA1 hd2 hd_small hsupp' ih
                      have hS2_le := roichman_edge_small_S2 hn hc_pos hc_le_1000 μ' σ σ'
                        S2 hS2_iff hrow_ge_col hr2 hsubA1 hd2 hd_small hsupp' ih
                      calc
                        |(spechtChar μ' σ : ℝ)|
                          ≤ (∑ τ ∈ S1, |(spechtChar τ σ' : ℝ)|) +
                              ∑ τ ∈ S2, |(spechtChar τ σ' : ℝ)| := by
                              rw [← hS_split]; exact habs_le
                        _ ≤ α * α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) +
                              ((d : ℝ) / (n : ℝ)) * α ^ (c * (σ.supportFinset.card : ℝ)) *
                                (standardCount D : ℝ) := add_le_add hS1_le hS2_le
                        _ = (α + (d : ℝ) / (n : ℝ)) * α ^ (c * (σ.supportFinset.card : ℝ)) *
                              (standardCount D : ℝ) := by ring
                        _ = α ^ (c * (σ.supportFinset.card : ℝ)) * (standardCount D : ℝ) := by
                              dsimp [α]; ring
                    · have hr_big : n - 2 * (n - (YoungDiagram.ofPartition μ').rowLen 0) ≤ r := by
                        change n - 2 * d ≤ r; omega
                      exact roichman_edge_large_cycle hn hc_pos hc_le_1000 μ' σ hr_mem hr_big
                        hd2 hd_small
      rcases le_total ((YoungDiagram.ofPartition μ).colLen 0)
          ((YoungDiagram.ofPartition μ).rowLen 0) with hle | hle
      · exact hwlog μ hle
      · have hconj_row : (YoungDiagram.ofPartition μ.conjugate).rowLen 0 =
            (YoungDiagram.ofPartition μ).colLen 0 := by simp
        have hconj_col : (YoungDiagram.ofPartition μ.conjugate).colLen 0 =
            (YoungDiagram.ofPartition μ).rowLen 0 := by simp
        have hres := hwlog μ.conjugate (by omega)
        rw [hconj_row, hconj_col, max_comm (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))]
          at hres
        have hchar_eq : |(spechtChar μ.conjugate σ : ℝ) / (spechtChar μ.conjugate 1 : ℝ)| =
            |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| := by
          rw [spechtChar_conjugate, spechtChar_conjugate, map_one, Units.val_one, one_mul,
            Int.cast_mul, mul_div_assoc, abs_mul]
          have hsgn : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsgn, one_mul]
        rwa [hchar_eq] at hres

end PaperLib.Roichman
