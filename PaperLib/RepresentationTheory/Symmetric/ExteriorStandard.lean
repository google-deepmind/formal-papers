module

public import PaperLib.RepresentationTheory.RepresentationRing.LambdaRing
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Standard

import PaperLib.RepresentationTheory.Symmetric.HookCharacter
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.OfMulAction.Charpoly
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

/-!
# Stanley's Hook Generating Function and Exterior Powers of the Standard Representation

This module establishes Stanley's hook character generating function for arbitrary partitions via
the Murnaghan–Nakayama rule and identifies all exterior powers of the standard representation of
the symmetric group $S_n$ with hook Specht modules over $\mathbb{Q}$ and $\mathbb{C}$:

1. **Stanley's hook character generating function for arbitrary partitions**: For every
   commutative ring $R$, every $n \ge 1$, and every partition $\rho \vdash n$,
   $$(1 - X) \sum_{s = 0}^{n - 1} \chi^{(n - s, 1^s)}(\rho) \, (-X)^s
   = \prod_{q \in \rho} (1 - X^q)$$
   in $R[X]$, together with its specialization at any $x \in R$. The proof proceeds by strong
   induction on $n$ via Murnaghan–Nakayama rim-hook removal on hook shapes.
2. **Reversed characteristic polynomial of the standard representation**: Using the splitting
   $\mathbb{Q}[S_n] \simeq \mathbf{1} \oplus V_{\mathrm{std}}$ and the cycle-type formula for
   $\det(I - X \sigma)$ on the permutation representation, canceling $1 - X$ in $\mathbb{Q}[X]$
   gives
   $$(-1)^k [X^k] \det\bigl(I - X \, \rho_{\mathrm{std}}(\sigma)\bigr)
   = \chi^{(n - k, 1^k)}(\sigma) \qquad (0 \le k < n).$$
3. **Exterior powers of the standard representation and sign identification**: Combining the
   exterior-power trace formula with character determination in characteristic zero yields
   $\bigwedge^k V_{\mathrm{std}} \cong S^{(n - k, 1^k)}$ for $0 \le k < n$ ($n \ge 1$), hence
   $\bigwedge^k S^{(n - 1, 1)} \cong S^{(n - k, 1^k)}$ for $n \ge 2$ over both $\mathbb{Q}$ and
   $\mathbb{C}$, as well as $S^{(1^n)} \cong \mathrm{sgn}$ over $\mathbb{Q}$ and $\mathbb{C}$.
4. **Non-vacuity and sharpness witnesses**: Concrete verifications in $S_3$ and $S_4$, including
   Stanley's generating function on the non-hook partition $(2, 2) \vdash 4$ and the exterior
   square $\bigwedge^2 S^{(3, 1)} \cong S^{(2, 1, 1)}$.

## Main declarations

* `Nat.Partition.one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow`,
  `Nat.Partition.one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow`: Stanley's hook
  character generating function for arbitrary partitions in $R[X]$ and at $x \in R$.
* `Representation.coeff_reverse_charpoly_standardRepresentation`: signed coefficients of the
  reversed characteristic polynomial of the standard representation as hook Specht characters.
* `Representation.nonempty_equiv_exteriorPower_standardRepresentation`,
  `Representation.nonempty_equiv_exteriorPower_spechtModule_hookPartition_one`,
  `Representation.nonempty_equiv_spechtModule_ones_ofLinearCharacter_sign`,
  `Representation.nonempty_equiv_exteriorPower_top_standardRepresentation`: rational
  representation equivalences for exterior powers of $V_{\mathrm{std}}$ and $S^{(n - 1, 1)}$ and
  the sign character identification of $S^{(1^n)}$.
* `FDRep.nonempty_iso_exteriorPower_spechtModule_hookPartition_one`,
  `FDRep.nonempty_iso_exteriorPower_spechtModuleℂ_hookPartition_one`,
  `FDRep.nonempty_iso_spechtModule_ones_ofLinearCharacter_sign`,
  `FDRep.nonempty_iso_spechtModuleℂ_ones_ofLinearCharacter_sign`,
  `FDRep.nonempty_iso_exteriorPower_top_spechtModuleℂ_hookPartition_one`: bundled `FDRep`
  isomorphisms over $\mathbb{Q}$ and $\mathbb{C}$.
* `Nat.Partition.one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow_twoTwo`,
  `Nat.Partition.one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow_twoTwo`,
  `Nat.Partition.one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow_twoTwo_eval_two`,
  `Nat.Partition.one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow_indiscrete_three`,
  `Representation.nonempty_equiv_exteriorPower_two_spechtModule_four_one`,
  `Representation.nonempty_equiv_exteriorPower_two_standardRepresentation_three`,
  `FDRep.nonempty_iso_exteriorPower_two_spechtModuleℂ_four_one`,
  `FDRep.finrank_exteriorPower_two_spechtModuleℂ_four_one`: non-vacuity and sharpness witnesses
  on $S_3$ and $S_4$.

## References

* John Cullinan, *Unisingular Specht Modules*, arXiv:2406.16558 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open CategoryTheory YoungDiagram
open PaperLib.Nat.Partition PaperLib.RepresentationTheory.Symmetric
open scoped BigOperators

/-! ### Stanley's Hook Character Generating Function for Arbitrary Partitions -/

namespace Nat.Partition

private theorem rowLen_hookPartition_lt_iff_of_eq {m r s i : ℕ} (hr : 1 ≤ r) (hs : s < m) :
    (ofPartition (hookPartition m s)).rowLen i <
      (ofPartition (hookPartition (m + r) s)).rowLen i ↔ i = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [rowLen_ofPartition_hookPartition_zero hs,
      rowLen_ofPartition_hookPartition_zero (by omega)]
    omega
  · rw [rowLen_ofPartition_hookPartition_of_pos hs hi,
      rowLen_ofPartition_hookPartition_of_pos (by omega) hi]
    split_ifs <;> omega

private theorem isRimHook_ofPartition_hookPartition_of_eq {m r s : ℕ}
    (hr : 1 ≤ r) (hs : s < m) :
    (ofPartition (hookPartition (m + r) s)).IsRimHook (ofPartition (hookPartition m s)) where
  le := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [rowLen_ofPartition_hookPartition_zero hs,
        rowLen_ofPartition_hookPartition_zero (by omega)]
      omega
    · rw [rowLen_ofPartition_hookPartition_of_pos hs hi,
        rowLen_ofPartition_hookPartition_of_pos (by omega) hi]
  ne h := by
    have h0 := congrArg (fun d : YoungDiagram ↦ d.rowLen 0) h
    rw [rowLen_ofPartition_hookPartition_zero hs,
      rowLen_ofPartition_hookPartition_zero (by omega)] at h0
    omega
  ordConnected := ⟨fun i hi j hj k hk ↦ by
    simp only [Set.mem_ofPred_eq, rowLen_hookPartition_lt_iff_of_eq hr hs] at hi hj ⊢
    obtain ⟨hk1, hk2⟩ := hk
    omega⟩
  rowLen_succ i hi hi' := by
    rw [rowLen_hookPartition_lt_iff_of_eq hr hs] at hi hi'
    omega

private theorem rimHookRows_ofPartition_hookPartition_of_eq {m r s : ℕ}
    (hr : 1 ≤ r) (hs : s < m) :
    (ofPartition (hookPartition (m + r) s)).rimHookRows
      (ofPartition (hookPartition m s)) = {0} := by
  ext i
  rw [YoungDiagram.mem_rimHookRows, Finset.mem_singleton,
    rowLen_hookPartition_lt_iff_of_eq hr hs]

private theorem rimHookHeight_ofPartition_hookPartition_of_eq {m r s : ℕ}
    (hr : 1 ≤ r) (hs : s < m) :
    (ofPartition (hookPartition (m + r) s)).rimHookHeight
      (ofPartition (hookPartition m s)) = 0 := by
  have hrows := rimHookRows_ofPartition_hookPartition_of_eq hr hs
  rw [← Finset.Icc_self (0 : ℕ)] at hrows
  rw [YoungDiagram.rimHookHeight_eq_sub hrows]

private theorem rowLen_hookPartition_lt_iff_of_sub {m r s i : ℕ}
    (hr : r ≤ s) (hs : s < m + r) :
    (ofPartition (hookPartition m (s - r))).rowLen i <
      (ofPartition (hookPartition (m + r) s)).rowLen i ↔ s - r + 1 ≤ i ∧ i ≤ s := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [rowLen_ofPartition_hookPartition_zero (by omega),
      rowLen_ofPartition_hookPartition_zero hs]
    omega
  · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) hi,
      rowLen_ofPartition_hookPartition_of_pos hs hi]
    split_ifs <;> omega

private theorem isRimHook_ofPartition_hookPartition_of_sub {m r s : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ s) (hs : s < m + r) :
    (ofPartition (hookPartition (m + r) s)).IsRimHook
      (ofPartition (hookPartition m (s - r))) where
  le := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [rowLen_ofPartition_hookPartition_zero (by omega),
        rowLen_ofPartition_hookPartition_zero hs]
      omega
    · rw [rowLen_ofPartition_hookPartition_of_pos (by omega) hi,
        rowLen_ofPartition_hookPartition_of_pos hs hi]
      split_ifs <;> omega
  ne h := by
    have hs1 : 1 ≤ s := by omega
    have hrow := congrArg (fun d : YoungDiagram ↦ d.rowLen s) h
    rw [rowLen_ofPartition_hookPartition_of_pos (by omega) hs1,
      rowLen_ofPartition_hookPartition_of_pos hs hs1] at hrow
    split_ifs at hrow <;> omega
  ordConnected := ⟨fun i hi j hj k hk ↦ by
    simp only [Set.mem_ofPred_eq, rowLen_hookPartition_lt_iff_of_sub hr hs] at hi hj ⊢
    obtain ⟨hk1, hk2⟩ := hk
    omega⟩
  rowLen_succ i hi hi' := by
    rw [rowLen_hookPartition_lt_iff_of_sub hr hs] at hi hi'
    have hi1 : 1 ≤ i := by omega
    have hi2 : 1 ≤ i + 1 := by omega
    rw [rowLen_ofPartition_hookPartition_of_pos hs hi2,
      rowLen_ofPartition_hookPartition_of_pos (by omega) hi1]
    split_ifs <;> omega

private theorem rimHookRows_ofPartition_hookPartition_of_sub {m r s : ℕ}
    (hr : r ≤ s) (hs : s < m + r) :
    (ofPartition (hookPartition (m + r) s)).rimHookRows
      (ofPartition (hookPartition m (s - r))) = Finset.Icc (s - r + 1) s := by
  ext i
  rw [YoungDiagram.mem_rimHookRows, Finset.mem_Icc,
    rowLen_hookPartition_lt_iff_of_sub hr hs]

private theorem rimHookHeight_ofPartition_hookPartition_of_sub {m r s : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ s) (hs : s < m + r) :
    (ofPartition (hookPartition (m + r) s)).rimHookHeight
      (ofPartition (hookPartition m (s - r))) = r - 1 := by
  rw [YoungDiagram.rimHookHeight_eq_sub (rimHookRows_ofPartition_hookPartition_of_sub hr hs)]
  omega

private theorem isRimHook_ofPartition_hookPartition_iff {m r s u : ℕ}
    (hr : 1 ≤ r) (hs : s < m + r) (hu : u < m) :
    (ofPartition (hookPartition (m + r) s)).IsRimHook (ofPartition (hookPartition m u)) ↔
      (s < m ∧ u = s) ∨ (r ≤ s ∧ u = s - r) := by
  refine ⟨fun hrim ↦ ?_, ?_⟩
  · have hu_le_s : u ≤ s := by
      by_contra! hsu
      have hu1 : 1 ≤ u := by omega
      have hle := YoungDiagram.rowLen_le_of_le hrim.le u
      rw [rowLen_ofPartition_hookPartition_of_pos hu hu1,
        rowLen_ofPartition_hookPartition_of_pos hs hu1] at hle
      split_ifs at hle <;> omega
    have hs_le_ur : s ≤ u + r := by
      have hle := YoungDiagram.rowLen_le_of_le hrim.le 0
      rw [rowLen_ofPartition_hookPartition_zero hu,
        rowLen_ofPartition_hookPartition_zero hs] at hle
      omega
    by_cases hus : u = s
    · exact Or.inl ⟨by omega, hus⟩
    by_cases hsur : s = u + r
    · exact Or.inr ⟨by omega, by omega⟩
    have h0 : (ofPartition (hookPartition m u)).rowLen 0 <
        (ofPartition (hookPartition (m + r) s)).rowLen 0 := by
      rw [rowLen_ofPartition_hookPartition_zero hu,
        rowLen_ofPartition_hookPartition_zero hs]
      omega
    have hs1 : 1 ≤ s := by omega
    have hs_row : (ofPartition (hookPartition m u)).rowLen s <
        (ofPartition (hookPartition (m + r) s)).rowLen s := by
      rw [rowLen_ofPartition_hookPartition_of_pos hu hs1,
        rowLen_ofPartition_hookPartition_of_pos hs hs1]
      split_ifs <;> omega
    have h1 : (ofPartition (hookPartition m u)).rowLen 1 <
        (ofPartition (hookPartition (m + r) s)).rowLen 1 :=
      hrim.ordConnected.out' h0 hs_row ⟨Nat.zero_le 1, hs1⟩
    have hsucc := hrim.rowLen_succ 0 h0 h1
    rw [rowLen_ofPartition_hookPartition_of_pos hs le_rfl,
      rowLen_ofPartition_hookPartition_zero hu] at hsucc
    split_ifs at hsucc
    omega
  · rintro (⟨hsm, rfl⟩ | ⟨hrs, rfl⟩)
    · exact isRimHook_ofPartition_hookPartition_of_eq hr hsm
    · exact isRimHook_ofPartition_hookPartition_of_sub hr hrs hs

private theorem spechtCharValue_hookPartition_cons {m r s : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : s < m + r)
    (ρ : (m + r).Partition) (ν : m.Partition) (hρ : ρ.parts = r ::ₘ ν.parts) :
    TauCeti.spechtCharValue (hookPartition (m + r) s) ρ =
      (if s < m then TauCeti.spechtCharValue (hookPartition m s) ν else 0) +
        (if r ≤ s then (-1 : ℤ) ^ (r - 1) *
          TauCeti.spechtCharValue (hookPartition m (s - r)) ν else 0) := by
  classical
  rw [TauCeti.spechtCharValue_eq_sum_rimHook (hookPartition (m + r) s) ρ ν hρ]
  have hfilt : (Finset.univ.filter fun τ : m.Partition ↦
      (ofPartition (hookPartition (m + r) s)).IsRimHook (ofPartition τ)) =
    (hookPartitions m).filter fun τ : m.Partition ↦
      (ofPartition (hookPartition (m + r) s)).IsRimHook (ofPartition τ) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hookPartitions]
    refine ⟨fun hrim ↦ ⟨?_, hrim⟩, And.right⟩
    refine (isHook_iff_rowLen_one_le_one (by omega) τ).mpr ?_
    have h1 := YoungDiagram.rowLen_le_of_le hrim.le 1
    have h2 := (isHook_hookPartition hs).rowLen_of_pos_le_one le_rfl
    omega
  rw [hfilt, Finset.sum_filter, sum_hookPartitions]
  have hterm : ∀ u ∈ Finset.range m,
      (if (ofPartition (hookPartition (m + r) s)).IsRimHook (ofPartition (hookPartition m u)) then
        (-1 : ℤ) ^ (ofPartition (hookPartition (m + r) s)).rimHookHeight
            (ofPartition (hookPartition m u)) *
          TauCeti.spechtCharValue (hookPartition m u) ν
      else 0) =
      (if s < m ∧ u = s then TauCeti.spechtCharValue (hookPartition m u) ν else 0) +
        (if r ≤ s ∧ u = s - r then (-1 : ℤ) ^ (r - 1) *
          TauCeti.spechtCharValue (hookPartition m u) ν else 0) := fun u hu ↦ by
    have hu_lt : u < m := Finset.mem_range.mp hu
    rw [isRimHook_ofPartition_hookPartition_iff hr hs hu_lt]
    by_cases h1 : s < m ∧ u = s
    · have h2 : ¬ (r ≤ s ∧ u = s - r) := fun h ↦ by omega
      obtain ⟨hsm, rfl⟩ := h1
      rw [ite_eq_left (Or.inl ⟨hsm, rfl⟩), ite_eq_left ⟨hsm, rfl⟩, ite_eq_right h2,
        rimHookHeight_ofPartition_hookPartition_of_eq hr hsm, pow_zero, one_mul, add_zero]
    · by_cases h2 : r ≤ s ∧ u = s - r
      · obtain ⟨hrs, rfl⟩ := h2
        rw [ite_eq_left (Or.inr ⟨hrs, rfl⟩), ite_eq_right h1, ite_eq_left ⟨hrs, rfl⟩,
          rimHookHeight_ofPartition_hookPartition_of_sub hr hrs hs, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases hsm : s < m
    · rw [ite_eq_left hsm]
      have hcongr : ∑ u ∈ Finset.range m,
          (if s < m ∧ u = s then TauCeti.spechtCharValue (hookPartition m u) ν else 0) =
          ∑ u ∈ Finset.range m,
            (if u = s then TauCeti.spechtCharValue (hookPartition m u) ν else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases hus : u = s
          · rw [ite_eq_left ⟨hsm, hus⟩, ite_eq_left hus]
          · rw [ite_eq_right fun h ↦ hus h.2, ite_eq_right hus]
      rw [hcongr, Finset.sum_ite_eq' (Finset.range m) s, ite_eq_left (Finset.mem_range.mpr hsm)]
    · rw [ite_eq_right hsm]
      exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun h ↦ hsm h.1
  · by_cases hrs : r ≤ s
    · rw [ite_eq_left hrs]
      have hcongr : ∑ u ∈ Finset.range m,
          (if r ≤ s ∧ u = s - r then
            (-1 : ℤ) ^ (r - 1) * TauCeti.spechtCharValue (hookPartition m u) ν
          else 0) =
          ∑ u ∈ Finset.range m,
            (if u = s - r then
              (-1 : ℤ) ^ (r - 1) * TauCeti.spechtCharValue (hookPartition m u) ν
            else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases hus : u = s - r
          · rw [ite_eq_left ⟨hrs, hus⟩, ite_eq_left hus]
          · rw [ite_eq_right fun h ↦ hus h.2, ite_eq_right hus]
      rw [hcongr, Finset.sum_ite_eq' (Finset.range m) (s - r),
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_right hrs]
      exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun h ↦ hrs h.1

private theorem sum_hookPartition_spechtCharValue_mul_neg_X_pow_cons {m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ρ : (m + r).Partition) (ν : m.Partition)
    (hρ : ρ.parts = r ::ₘ ν.parts) :
    (∑ s ∈ Finset.range (m + r),
        Polynomial.C (TauCeti.spechtCharValue (hookPartition (m + r) s) ρ) *
          (-Polynomial.X) ^ s) =
      (1 - Polynomial.X ^ r) *
        (∑ u ∈ Finset.range m,
          Polynomial.C (TauCeti.spechtCharValue (hookPartition m u) ν) *
            (-Polynomial.X) ^ u) := by
  have hsplit : ∀ s ∈ Finset.range (m + r),
      Polynomial.C (TauCeti.spechtCharValue (hookPartition (m + r) s) ρ) *
        (-Polynomial.X) ^ s =
      (if s < m then
        Polynomial.C (TauCeti.spechtCharValue (hookPartition m s) ν) * (-Polynomial.X) ^ s
      else 0) +
        (if r ≤ s then
          Polynomial.C ((-1 : ℤ) ^ (r - 1) *
            TauCeti.spechtCharValue (hookPartition m (s - r)) ν) * (-Polynomial.X) ^ s
        else 0) := fun s hs ↦ by
    rw [spechtCharValue_hookPartition_cons hm hr (Finset.mem_range.mp hs) ρ ν hρ]
    by_cases hsm : s < m <;> by_cases hrs : r ≤ s
    · rw [ite_eq_left hsm, ite_eq_left hrs, ite_eq_left hsm, ite_eq_left hrs, map_add, add_mul]
    · rw [ite_eq_left hsm, ite_eq_right hrs, ite_eq_left hsm, ite_eq_right hrs, add_zero, add_zero]
    · rw [ite_eq_right hsm, ite_eq_left hrs, ite_eq_right hsm, ite_eq_left hrs, zero_add, zero_add]
    · rw [ite_eq_right hsm, ite_eq_right hrs, ite_eq_right hsm, ite_eq_right hrs,
        add_zero, map_zero, zero_mul, add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hsum1 : (∑ s ∈ Finset.range (m + r),
      if s < m then
        Polynomial.C (TauCeti.spechtCharValue (hookPartition m s) ν) * (-Polynomial.X) ^ s
      else 0) =
      ∑ u ∈ Finset.range m,
        Polynomial.C (TauCeti.spechtCharValue (hookPartition m u) ν) * (-Polynomial.X) ^ u := by
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hr_eq : (r - 1) + r = 2 * (r - 1) + 1 := by omega
  have hpow : ∀ u : ℕ,
      Polynomial.C ((-1 : ℤ) ^ (r - 1)) * (-Polynomial.X : Polynomial ℤ) ^ (u + r) =
        -((-Polynomial.X) ^ u * Polynomial.X ^ r) := fun u ↦ by
    rw [pow_add, show (-Polynomial.X : Polynomial ℤ) = (-1) * Polynomial.X by ring,
      mul_pow, mul_pow, Polynomial.C_pow, Polynomial.C_neg, map_one,
      show (-1 : Polynomial ℤ) ^ (r - 1) *
          ((-1) ^ u * Polynomial.X ^ u * ((-1) ^ r * Polynomial.X ^ r)) =
        ((-1 : Polynomial ℤ) ^ (r - 1) * (-1) ^ r) *
          ((-1) ^ u * Polynomial.X ^ u * Polynomial.X ^ r) by ring,
      ← pow_add, hr_eq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
  have hsum2 : (∑ s ∈ Finset.range (m + r),
      if r ≤ s then
        Polynomial.C ((-1 : ℤ) ^ (r - 1) *
          TauCeti.spechtCharValue (hookPartition m (s - r)) ν) * (-Polynomial.X) ^ s
      else 0) =
      -((∑ u ∈ Finset.range m,
          Polynomial.C (TauCeti.spechtCharValue (hookPartition m u) ν) * (-Polynomial.X) ^ u) *
        Polynomial.X ^ r) := by
    rw [← Finset.sum_filter]
    have hbij : ∑ s ∈ (Finset.range (m + r)).filter (fun s ↦ r ≤ s),
        Polynomial.C ((-1 : ℤ) ^ (r - 1) *
          TauCeti.spechtCharValue (hookPartition m (s - r)) ν) * (-Polynomial.X) ^ s =
        ∑ u ∈ Finset.range m,
          -(Polynomial.C (TauCeti.spechtCharValue (hookPartition m u) ν) *
            (-Polynomial.X) ^ u * Polynomial.X ^ r) := by
      refine Finset.sum_bij (fun s _ ↦ s - r)
        (fun s hs ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
          omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          simp only [Finset.mem_filter] at hs₁ hs₂
          omega)
        (fun u hu ↦ by
          simp only [Finset.mem_range] at hu
          refine ⟨u + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
          omega)
        (fun s hs ↦ ?_)
      simp only [Finset.mem_filter] at hs
      have hsr : s = (s - r) + r := (Nat.sub_add_cancel hs.2).symm
      conv_lhs => rhs; rw [hsr]
      rw [map_mul, mul_assoc, mul_left_comm (Polynomial.C ((-1 : ℤ) ^ (r - 1))), hpow (s - r)]
      ring
    rw [hbij, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [hsum1, hsum2]
  ring

private theorem exists_partition_cons_of_one_lt_card {n : ℕ} (ρ : n.Partition)
    (hcard : 1 < ρ.parts.card) :
    ∃ (m r : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ r) (_ : m + r = n) (ν : m.Partition),
      ρ.parts = r ::ₘ ν.parts := by
  obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < ρ.parts.card)
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt (ρ.parts_pos hr_mem)
  have hrn : r ≤ n := Nat.Partition.le_of_mem_parts hr_mem
  let ν₀ : (n - r).Partition := Nat.Partition.partitionWithPartEquiv hr1 hrn ⟨ρ, hr_mem⟩
  have hν₀_parts : ν₀.parts = ρ.parts.erase r :=
    Nat.Partition.partitionWithPartEquiv_apply_parts hr1 hrn ⟨ρ, hr_mem⟩
  have hcons₀ : ρ.parts = r ::ₘ ν₀.parts := by rw [hν₀_parts, Multiset.cons_erase hr_mem]
  have hm1 : 1 ≤ n - r := by
    have hcard_pos : 0 < ν₀.parts.card := by
      have hc := congrArg Multiset.card hcons₀
      rw [Multiset.card_cons] at hc
      omega
    obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    have hq_pos := ν₀.parts_pos hq
    have hq_le := Multiset.le_sum_of_mem hq
    rw [ν₀.parts_sum] at hq_le
    omega
  obtain ⟨m, hm_eq⟩ : ∃ m, n - r = m := ⟨n - r, rfl⟩
  subst hm_eq
  exact ⟨n - r, r, hm1, hr1, by omega, ν₀, hcons₀⟩

private theorem one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow_int
    {n : ℕ} (hn : 1 ≤ n) (ρ : n.Partition) :
    (1 - Polynomial.X) * ∑ s ∈ Finset.range n,
        Polynomial.C (TauCeti.spechtCharValue (hookPartition n s) ρ) *
          (-Polynomial.X) ^ s =
      (ρ.parts.map fun q ↦ (1 : Polynomial ℤ) - Polynomial.X ^ q).prod := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hne : ρ.parts ≠ 0 := fun h0 ↦ by
      have hs := ρ.parts_sum
      rw [h0, Multiset.sum_zero] at hs
      omega
    have hcard_pos : 0 < ρ.parts.card := Multiset.card_pos.mpr hne
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hcard_pos) with hcard1 | hcard2
    · obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp hcard1.symm
      have hrn : r = n := by
        have hs := ρ.parts_sum
        rw [hr, Multiset.sum_singleton] at hs
        exact hs
      subst hrn
      have hρ_eq : ρ = indiscrete r := Nat.Partition.ext (by
        rw [hr, indiscrete_parts (by omega)])
      rw [hρ_eq, indiscrete_parts (by omega), Multiset.map_singleton, Multiset.prod_singleton]
      have hsum : (∑ s ∈ Finset.range r,
          Polynomial.C (TauCeti.spechtCharValue (hookPartition r s) (indiscrete r)) *
            (-Polynomial.X) ^ s) =
          ∑ s ∈ Finset.range r, Polynomial.X ^ s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [spechtCharValue_hookPartition_indiscrete (Finset.mem_range.mp hs),
          Polynomial.C_pow, Polynomial.C_neg, map_one, ← mul_pow, neg_one_mul, neg_neg]
      rw [hsum, mul_comm, geom_sum_mul_neg]
    · obtain ⟨m, r, hm1, hr1, rfl, ν, hcons⟩ := exists_partition_cons_of_one_lt_card ρ hcard2
      rw [sum_hookPartition_spechtCharValue_mul_neg_X_pow_cons hm1 hr1 ρ ν hcons,
        hcons, Multiset.map_cons, Multiset.prod_cons,
        ← ih m (by omega) hm1 ν]
      ring

/-- **Stanley's hook character generating function in $R[X]$**: for every commutative ring $R$,
every $n \ge 1$, and every partition $\rho \vdash n$,
$$(1 - X) \sum_{s = 0}^{n - 1} \chi^{(n - s, 1^s)}(\rho) \, (-X)^s
= \prod_{q \in \rho} (1 - X^q).$$ -/
theorem one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow
    {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (ρ : n.Partition) :
    (1 - Polynomial.X) * ∑ s ∈ Finset.range n,
        Polynomial.C (TauCeti.spechtCharValue (hookPartition n s) ρ : R) *
          (-Polynomial.X) ^ s =
      (ρ.parts.map fun q ↦ (1 : Polynomial R) - Polynomial.X ^ q).prod := by
  have hint := one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow_int hn ρ
  have hmap := congrArg (Polynomial.mapRingHom (Int.castRingHom R)) hint
  simp only [map_mul, map_sub, map_one, map_sum, map_pow, map_neg, map_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.coe_mapRingHom, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Int.coe_castRingHom] at hmap
  exact hmap

/-- **Stanley's hook character generating function evaluated at $x \in R$**: for every
commutative ring $R$, every $n \ge 1$, every partition $\rho \vdash n$, and every $x \in R$,
$$(1 - x) \sum_{s = 0}^{n - 1} \chi^{(n - s, 1^s)}(\rho) \, (-x)^s
= \prod_{q \in \rho} (1 - x^q).$$ -/
theorem one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow
    {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (ρ : n.Partition) (x : R) :
    (1 - x) * ∑ s ∈ Finset.range n,
        (TauCeti.spechtCharValue (hookPartition n s) ρ : R) * (-x) ^ s =
      (ρ.parts.map fun q ↦ (1 : R) - x ^ q).prod := by
  have hpoly := one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow (R := R) hn ρ
  have heval := congrArg (Polynomial.evalRingHom x) hpoly
  simp only [map_mul, map_sub, map_one, map_sum, map_pow, map_neg, map_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.coe_evalRingHom,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at heval
  exact heval

end Nat.Partition

/-! ### Reversed Characteristic Polynomial and Exterior Powers of the Standard Representation -/

namespace Representation

private theorem one_sub_X_mul_reverse_charpoly_standardRepresentation
    {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (1 - Polynomial.X) * (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.reverse =
      (σ.fullCycleType.map fun d ↦ (1 : Polynomial ℚ) - Polynomial.X ^ d).prod := by
  have hunit : IsUnit (Fintype.card (Fin n) : ℚ) :=
    IsUnit.mk0 (Fintype.card (Fin n) : ℚ) (by simp; omega)
  let e := TauCeti.ofMulActionEquivProdAugmentation ℚ (Equiv.Perm (Fin n)) (Fin n) hunit
  have hconj : e.toLinearEquiv.conj
      (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Fin n) σ) =
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap (TauCeti.standardRepresentation ℚ (Fin n) σ) := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change (e.toLinearEquiv : _ → _)
        (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Fin n) σ
          (e.toLinearEquiv.symm v)) = _
    have h1 : (e.toLinearEquiv : _ → _)
          (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Fin n) σ
            (e.toLinearEquiv.symm v)) =
        (e.toLinearMap : _ → _)
          (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Fin n) σ
            (e.toLinearEquiv.symm v)) := rfl
    have h2 : (e.toLinearMap : _ → _) (e.toLinearEquiv.symm v) = v :=
      e.toLinearEquiv.apply_symm_apply v
    rw [h1, hinter, h2]
    ext <;> simp
  have hchar : (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Fin n) σ).charpoly =
      (Polynomial.X - 1) * (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly := by
    rw [← LinearEquiv.charpoly_conj e.toLinearEquiv, hconj, LinearMap.charpoly_prodMap]
    change (1 : Module.End ℚ ℚ).charpoly * _ = _
    rw [LinearMap.charpoly_one, Module.finrank_self, pow_one]
  have hrev_lhs :
      (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Fin n) σ).charpoly.reverse =
      (1 - Polynomial.X) * (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.reverse := by
    rw [hchar, Polynomial.reverse_mul_of_domain, ← pow_one (Polynomial.X - 1 : Polynomial ℚ),
      Polynomial.reverse_X_sub_one_pow, pow_one]
  have hrev_rhs :
      (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Fin n) σ).charpoly.reverse =
      (σ.fullCycleType.map fun d ↦ (1 : Polynomial ℚ) - Polynomial.X ^ d).prod := by
    rw [Representation.reverse_charpoly_ofMulAction]
    have hperm : (MulAction.toPerm σ : Equiv.Perm (Fin n)) = σ := rfl
    rw [hperm]
  exact hrev_lhs.symm.trans hrev_rhs

/-- **Signed coefficients of the reversed characteristic polynomial of the standard
representation**: for every $n \ge 1$, every $0 \le k < n$, and every $\sigma \in S_n$,
$$(-1)^k [X^k] \det\bigl(I - X \, \rho_{\mathrm{std}}(\sigma)\bigr)
= \chi^{(n - k, 1^k)}(\sigma).$$ -/
theorem coeff_reverse_charpoly_standardRepresentation
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) (σ : Equiv.Perm (Fin n)) :
    (-1 : ℚ) ^ k * (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.reverse.coeff k =
      (TauCeti.spechtChar (hookPartition n k) σ : ℚ) := by
  let ρ : n.Partition := (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)
  have hparts : ρ.parts = σ.fullCycleType := by
    rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.fullCycleType_def]
  have hstan := Nat.Partition.one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow
    (R := ℚ) hn ρ
  rw [hparts, ← one_sub_X_mul_reverse_charpoly_standardRepresentation hn σ] at hstan
  have hpoly : (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.reverse =
      ∑ s ∈ Finset.range n,
        Polynomial.C (TauCeti.spechtCharValue (hookPartition n s) ρ : ℚ) *
          (-Polynomial.X) ^ s :=
    mul_left_cancel₀ Polynomial.one_sub_X_ne_zero hstan.symm
  have hcoeff := congrArg (Polynomial.lcoeff ℚ k) hpoly
  rw [map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply] at hcoeff
  have hsum : (∑ s ∈ Finset.range n,
      (Polynomial.C (TauCeti.spechtCharValue (hookPartition n s) ρ : ℚ) *
        (-Polynomial.X) ^ s).coeff k) =
      (TauCeti.spechtCharValue (hookPartition n k) ρ : ℚ) * (-1 : ℚ) ^ k := by
    have hterm : ∀ s ∈ Finset.range n,
        (Polynomial.C (TauCeti.spechtCharValue (hookPartition n s) ρ : ℚ) *
          (-Polynomial.X) ^ s).coeff k =
        if s = k then
          (TauCeti.spechtCharValue (hookPartition n k) ρ : ℚ) * (-1 : ℚ) ^ k
        else 0 := fun s _ ↦ by
      rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hsk : s = k
      · subst hsk
        simp
      · rw [ite_eq_right (Ne.symm hsk), ite_eq_right hsk, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range n) k,
      ite_eq_left (Finset.mem_range.mpr hk)]
  change (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.reverse.coeff k = _ at hcoeff
  rw [hcoeff, hsum, ← TauCeti.spechtChar_eq_value]
  calc
    (-1 : ℚ) ^ k * (((TauCeti.spechtChar (hookPartition n k) σ : ℤ) : ℚ) *
        (-1 : ℚ) ^ k)
      = ((-1 : ℚ) * (-1 : ℚ)) ^ k *
          ((TauCeti.spechtChar (hookPartition n k) σ : ℤ) : ℚ) := by
        rw [mul_pow]; ring
    _ = ((TauCeti.spechtChar (hookPartition n k) σ : ℤ) : ℚ) := by
        rw [neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Exterior powers of the rational standard representation**: for every $n \ge 1$ and
$0 \le k < n$, the $k$-th exterior power of `TauCeti.standardRepresentation ℚ (Fin n)` is
equivalent to the rational Specht module $S^{(n - k, 1^k)}$. -/
theorem nonempty_equiv_exteriorPower_standardRepresentation
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    Nonempty (((TauCeti.standardRepresentation ℚ (Fin n)).exteriorPower k).Equiv
      (TauCeti.spechtModule (R := ℚ) (hookPartition n k)).ρ) := by
  let V : FDRep ℚ (Equiv.Perm (Fin n)) := FDRep.of (TauCeti.standardRepresentation ℚ (Fin n))
  have hchar : (V.exteriorPower k).character =
      (TauCeti.spechtModule (R := ℚ) (hookPartition n k)).character := by
    funext σ
    rw [FDRep.character_exteriorPower_eq_sign_coeff_reverse_charpoly V k σ,
      FDRep.of_ρ', coeff_reverse_charpoly_standardRepresentation hn hk σ,
      TauCeti.spechtChar_cast]
  obtain ⟨iso⟩ := FDRep.nonempty_iso_of_character_eq (V.exteriorPower k)
    (TauCeti.spechtModule (R := ℚ) (hookPartition n k)) hchar
  exact ⟨FDRep.isoToEquiv iso⟩

/-- **Exterior powers of the hook Specht module $S^{(n - 1, 1)}$ over $\mathbb{Q}$**: for every
$n \ge 2$ and $0 \le k < n$,
$$\bigwedge^k S^{(n - 1, 1)} \cong S^{(n - k, 1^k)}$$
as rational representations of $S_n$. -/
theorem nonempty_equiv_exteriorPower_spechtModule_hookPartition_one
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    Nonempty ((Representation.exteriorPower
        (TauCeti.spechtModule (R := ℚ) (hookPartition n 1)).ρ k).Equiv
      (TauCeti.spechtModule (R := ℚ) (hookPartition n k)).ρ) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨e₁_ext⟩ := nonempty_equiv_exteriorPower_standardRepresentation hn1 (by omega : 1 < n)
  let e₁ : (TauCeti.standardRepresentation ℚ (Fin n)).Equiv
      (TauCeti.spechtModule (R := ℚ) (hookPartition n 1)).ρ :=
    (Representation.exteriorPowerOneEquiv (TauCeti.standardRepresentation ℚ (Fin n))).symm.trans
      e₁_ext
  obtain ⟨ek⟩ := nonempty_equiv_exteriorPower_standardRepresentation hn1 hk
  exact ⟨(e₁.exteriorPower k).symm.trans ek⟩

/-- **Sign character identification of $S^{(1^n)}$ over $\mathbb{Q}$**: for every
$n \in \mathbb{N}$, the rational Specht module $S^{(1^n)}$ is equivalent to the one-dimensional
sign representation `Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin n))`. -/
theorem nonempty_equiv_spechtModule_ones_ofLinearCharacter_sign (n : ℕ) :
    Nonempty (Representation.Equiv
      (TauCeti.spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones n)).ρ
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin n)))) := by
  refine Representation.nonempty_equiv_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.character_ρ, ← TauCeti.spechtChar_cast, TauCeti.spechtChar_ones,
    Representation.char_ofLinearCharacter, TauCeti.coe_signLinearCharacter_apply]

/-- **Top exterior power of the rational standard representation**: for every $n \ge 1$, the
$(n - 1)$-st exterior power of `TauCeti.standardRepresentation ℚ (Fin n)` is equivalent to the
one-dimensional sign representation. -/
theorem nonempty_equiv_exteriorPower_top_standardRepresentation
    {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TauCeti.standardRepresentation ℚ (Fin n)).exteriorPower (n - 1)).Equiv
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin n)))) := by
  obtain ⟨e₁⟩ := nonempty_equiv_exteriorPower_standardRepresentation hn (by omega : n - 1 < n)
  rw [hookPartition_sub_one hn] at e₁
  obtain ⟨e₂⟩ := nonempty_equiv_spechtModule_ones_ofLinearCharacter_sign n
  exact ⟨e₁.trans e₂⟩

end Representation

namespace FDRep

/-- **Exterior powers of the hook Specht module $S^{(n - 1, 1)}$ in `FDRep ℚ`**: for every
$n \ge 2$ and $0 \le k < n$,
$$\bigwedge^k S^{(n - 1, 1)} \cong S^{(n - k, 1^k)}$$
in `FDRep ℚ (Equiv.Perm (Fin n))`. -/
theorem nonempty_iso_exteriorPower_spechtModule_hookPartition_one
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    Nonempty (FDRep.exteriorPower
        (TauCeti.spechtModule (R := ℚ) (hookPartition n 1)) k ≅
      TauCeti.spechtModule (R := ℚ) (hookPartition n k)) := by
  obtain ⟨e⟩ := Representation.nonempty_equiv_exteriorPower_spechtModule_hookPartition_one hn hk
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  have hdef := congrArg (fun X : FDRep ℚ (Equiv.Perm (Fin n)) ↦ X.character σ)
    (FDRep.exteriorPower_def (TauCeti.spechtModule (R := ℚ) (hookPartition n 1)) k)
  rw [FDRep.character_of, Representation.char_iso e, FDRep.character_ρ] at hdef
  exact hdef

/-- **Exterior powers of the complex hook Specht module $S_{\mathbb{C}}^{(n - 1, 1)}$**: for
every $n \ge 2$ and $0 \le k < n$,
$$\bigwedge^k S_{\mathbb{C}}^{(n - 1, 1)} \cong S_{\mathbb{C}}^{(n - k, 1^k)}$$
in `FDRep ℂ (Equiv.Perm (Fin n))`. -/
theorem nonempty_iso_exteriorPower_spechtModuleℂ_hookPartition_one
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    Nonempty (FDRep.exteriorPower
        (TauCeti.spechtModuleℂ (hookPartition n 1)) k ≅
      TauCeti.spechtModuleℂ (hookPartition n k)) := by
  have hn1 : 1 ≤ n := by omega
  let Vℚ : FDRep ℚ (Equiv.Perm (Fin n)) :=
    TauCeti.spechtModule (R := ℚ) (hookPartition n 1)
  let Vℂ : FDRep ℂ (Equiv.Perm (Fin n)) :=
    TauCeti.spechtModuleℂ (hookPartition n 1)
  obtain ⟨e₁_ext⟩ :=
    Representation.nonempty_equiv_exteriorPower_standardRepresentation hn1 (by omega : 1 < n)
  let e₁ : (TauCeti.standardRepresentation ℚ (Fin n)).Equiv Vℚ.ρ :=
    (Representation.exteriorPowerOneEquiv (TauCeti.standardRepresentation ℚ (Fin n))).symm.trans
      e₁_ext
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.character_exteriorPower_eq_sign_coeff_reverse_charpoly Vℂ k σ,
    TauCeti.character_spechtModuleℂ_intCast]
  have hconj : e₁.toLinearEquiv.conj (TauCeti.standardRepresentation ℚ (Fin n) σ) = Vℚ.ρ σ := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e₁.isIntertwining' σ) (e₁.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change e₁.toLinearEquiv
        ((TauCeti.standardRepresentation ℚ (Fin n) σ) (e₁.toLinearEquiv.symm v)) = _
    have hcoe : e₁.toLinearEquiv
          ((TauCeti.standardRepresentation ℚ (Fin n) σ) (e₁.toLinearEquiv.symm v)) =
        e₁.toLinearMap
          ((TauCeti.standardRepresentation ℚ (Fin n) σ) (e₁.toLinearEquiv.symm v)) := rfl
    rw [hcoe, hinter]
    change Vℚ.ρ σ (e₁.toLinearEquiv (e₁.toLinearEquiv.symm v)) = Vℚ.ρ σ v
    rw [LinearEquiv.apply_symm_apply]
  have hcharpoly_ℚ : (Vℚ.ρ σ).charpoly =
      (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj]
  have hcharpoly_ℂ : (Vℂ.ρ σ).charpoly =
      (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.map (algebraMap ℚ ℂ) := by
    have hV : Vℂ = FDRep.of (Representation.baseChange ℂ Vℚ.ρ) :=
      TauCeti.spechtModuleℂ_def (hookPartition n 1)
    have hcp := congrArg (fun X : FDRep ℂ (Equiv.Perm (Fin n)) ↦ (X.ρ σ).charpoly) hV
    rw [FDRep.of_ρ' (Representation.baseChange ℂ Vℚ.ρ), Representation.baseChange_apply,
      LinearMap.charpoly_baseChange, hcharpoly_ℚ] at hcp
    exact hcp
  have hmonic : (TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.Monic :=
    LinearMap.charpoly_monic _
  have hrev_coeff : (Vℂ.ρ σ).charpoly.reverse.coeff k =
      algebraMap ℚ ℂ ((TauCeti.standardRepresentation ℚ (Fin n) σ).charpoly.reverse.coeff k) := by
    rw [hcharpoly_ℂ, Polynomial.coeff_reverse, hmonic.natDegree_map, Polynomial.coeff_map,
      ← Polynomial.coeff_reverse]
  rw [hrev_coeff]
  have hrat := Representation.coeff_reverse_charpoly_standardRepresentation hn1 hk σ
  have hmap := congrArg (algebraMap ℚ ℂ) hrat
  simpa only [map_mul, map_pow, map_neg, map_one, eq_ratCast, Rat.cast_intCast] using hmap

/-- **Sign character identification of $S^{(1^n)}$ in `FDRep ℚ`**: for every $n \in \mathbb{N}$,
$$S^{(1^n)} \cong \mathrm{ofLinearCharacter}(\mathrm{sgn})$$
in `FDRep ℚ (Equiv.Perm (Fin n))`. -/
theorem nonempty_iso_spechtModule_ones_ofLinearCharacter_sign (n : ℕ) :
    Nonempty (TauCeti.spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones n) ≅
      FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin n))) := by
  obtain ⟨e⟩ := Representation.nonempty_equiv_spechtModule_ones_ofLinearCharacter_sign n
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [← FDRep.character_ρ, Representation.char_iso e,
    Representation.char_ofLinearCharacter, FDRep.char_ofLinearCharacter]

/-- **Sign character identification of $S_{\mathbb{C}}^{(1^n)}$ in `FDRep ℂ`**: for every
$n \in \mathbb{N}$,
$$S_{\mathbb{C}}^{(1^n)} \cong \mathrm{ofLinearCharacter}(\mathrm{sgn})$$
in `FDRep ℂ (Equiv.Perm (Fin n))`. -/
theorem nonempty_iso_spechtModuleℂ_ones_ofLinearCharacter_sign (n : ℕ) :
    Nonempty (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones n) ≅
      FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_ones,
    FDRep.char_ofLinearCharacter, TauCeti.coe_signLinearCharacter_apply]

/-- **Top exterior power of the complex standard representation**: for every $n \ge 2$,
$$\bigwedge^{n - 1} S_{\mathbb{C}}^{(n - 1, 1)} \cong \mathrm{ofLinearCharacter}(\mathrm{sgn})$$
in `FDRep ℂ (Equiv.Perm (Fin n))`. -/
theorem nonempty_iso_exteriorPower_top_spechtModuleℂ_hookPartition_one
    {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (FDRep.exteriorPower
        (TauCeti.spechtModuleℂ (hookPartition n 1)) (n - 1) ≅
      FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))) := by
  obtain ⟨iso₁⟩ :=
    nonempty_iso_exteriorPower_spechtModuleℂ_hookPartition_one hn (by omega : n - 1 < n)
  rw [hookPartition_sub_one (by omega)] at iso₁
  obtain ⟨iso₂⟩ := nonempty_iso_spechtModuleℂ_ones_ofLinearCharacter_sign n
  exact ⟨iso₁.trans iso₂⟩

end FDRep

/-! ### Non-Vacuity and Sharpness Witnesses on $S_3$ and $S_4$ -/

namespace Nat.Partition

/-- Concrete $S_4$ polynomial witness for Stanley's hook character generating function on the
non-hook partition $(2, 2) \vdash 4$:
$$(1 - X) \sum_{s = 0}^3 \chi^{(4 - s, 1^s)}((2, 2)) \, (-X)^s = (1 - X^2)^2.$$ -/
theorem one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow_twoTwo
    {R : Type*} [CommRing R] :
    (1 - Polynomial.X) * ∑ s ∈ Finset.range 4,
        Polynomial.C (TauCeti.spechtCharValue (hookPartition 4 s) twoTwo : R) *
          (-Polynomial.X) ^ s =
      ((1 : Polynomial R) - Polynomial.X ^ 2) ^ 2 := by
  rw [one_sub_X_mul_sum_hookPartition_spechtCharValue_mul_neg_X_pow (by decide) twoTwo,
    twoTwo_parts]
  simp [sq]

/-- Concrete $S_4$ evaluation witness for Stanley's hook character generating function on $(2, 2)$:
$$(1 - x) \sum_{s = 0}^3 \chi^{(4 - s, 1^s)}((2, 2)) \, (-x)^s = (1 - x^2)^2.$$ -/
theorem one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow_twoTwo
    {R : Type*} [CommRing R] (x : R) :
    (1 - x) * ∑ s ∈ Finset.range 4,
        (TauCeti.spechtCharValue (hookPartition 4 s) twoTwo : R) * (-x) ^ s =
      (1 - x ^ 2) ^ 2 := by
  rw [one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow (by decide) twoTwo x,
    twoTwo_parts]
  simp [sq]

/-- Concrete integer witness on $(2, 2) \vdash 4$ at $x = 2$:
$$(1 - 2) \sum_{s = 0}^3 \chi^{(4 - s, 1^s)}((2, 2)) \, (-2)^s = 9.$$ -/
theorem one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow_twoTwo_eval_two :
    (1 - (2 : ℤ)) * ∑ s ∈ Finset.range 4,
        TauCeti.spechtCharValue (hookPartition 4 s) twoTwo * (-2 : ℤ) ^ s = 9 := by
  have h := one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow_twoTwo (R := ℤ) (2 : ℤ)
  simp only [Int.cast_id] at h
  rw [h]
  norm_num

/-- Concrete $S_3$ evaluation witness for Stanley's hook character generating function on the
full-cycle partition $(3) \vdash 3$:
$$(1 - x) \sum_{s = 0}^2 \chi^{(3 - s, 1^s)}((3)) \, (-x)^s = 1 - x^3.$$ -/
theorem one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow_indiscrete_three
    {R : Type*} [CommRing R] (x : R) :
    (1 - x) * ∑ s ∈ Finset.range 3,
        (TauCeti.spechtCharValue (hookPartition 3 s) (indiscrete 3) : R) * (-x) ^ s =
      1 - x ^ 3 := by
  rw [one_sub_mul_sum_hookPartition_spechtCharValue_mul_neg_pow (by decide) (indiscrete 3) x,
    indiscrete_parts (by decide)]
  simp

end Nat.Partition

namespace Representation

/-- Concrete $S_4$ exterior-square witness over $\mathbb{Q}$:
$\bigwedge^2 S^{(3, 1)} \cong S^{(2, 1, 1)}$. -/
theorem nonempty_equiv_exteriorPower_two_spechtModule_four_one :
    Nonempty ((Representation.exteriorPower (TauCeti.spechtModule (R := ℚ)
        (hookPartition 4 1)).ρ 2).Equiv
      (TauCeti.spechtModule (R := ℚ) (hookPartition 4 2)).ρ) :=
  nonempty_equiv_exteriorPower_spechtModule_hookPartition_one (n := 4) (k := 2)
    (by decide) (by decide)

/-- Concrete $S_3$ top-exterior-power witness over $\mathbb{Q}$:
$\bigwedge^2 V_{\mathrm{std}} \cong \mathrm{sgn}$. -/
theorem nonempty_equiv_exteriorPower_two_standardRepresentation_three :
    Nonempty (((TauCeti.standardRepresentation ℚ (Fin 3)).exteriorPower 2).Equiv
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin 3)))) :=
  nonempty_equiv_exteriorPower_top_standardRepresentation (by decide)

end Representation

namespace FDRep

/-- Concrete $S_4$ exterior-square witness over $\mathbb{C}$:
$\bigwedge^2 S_{\mathbb{C}}^{(3, 1)} \cong S_{\mathbb{C}}^{(2, 1, 1)}$ in
`FDRep ℂ (Equiv.Perm (Fin 4))`. -/
theorem nonempty_iso_exteriorPower_two_spechtModuleℂ_four_one :
    Nonempty (FDRep.exteriorPower
        (TauCeti.spechtModuleℂ (hookPartition 4 1)) 2 ≅
      TauCeti.spechtModuleℂ (hookPartition 4 2)) :=
  nonempty_iso_exteriorPower_spechtModuleℂ_hookPartition_one (by decide) (by decide)

/-- Concrete dimension witness on $S_4$:
$\dim_{\mathbb{C}} \bigwedge^2 S_{\mathbb{C}}^{(3, 1)} = 3$. -/
theorem finrank_exteriorPower_two_spechtModuleℂ_four_one :
    Module.finrank ℂ (FDRep.exteriorPower
      (TauCeti.spechtModuleℂ (hookPartition 4 1)) 2) = 3 := by
  rw [FDRep.finrank_exteriorPower, TauCeti.finrank_spechtModuleℂ,
    finrank_spechtModule_hookPartition (by decide)]
  decide

end FDRep
