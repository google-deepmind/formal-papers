/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.Reversal
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.Expand

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bizley's Formula for Rational-Slope Subdiagonal and Primitive Lattice Paths

Generating-function proof of Bizley's (1954) enumeration formulas for subdiagonal, primitive
subdiagonal, and maximum-flaw East–North lattice paths from `(0, 0)` to `(g * a, g * b)` when
`Nat.Coprime a b` and `0 < a + b`.

## Main declarations

- `Combinatorics.bizleyTerm`, `Combinatorics.bizleyPartitionWeight`, `Combinatorics.bizleyH`,
  `Combinatorics.bizleyE`, `Combinatorics.bizleyH_eq_weightedFinsuppAntidiag`,
  `Combinatorics.nat_mul_bizleyTerm_eq_nat`: rational Catalan weights `c_i`, partition weights
  `c_λ`, complete/elementary symmetric specializations `H_g` and `E_g`, multiplicity-vector
  reformulation, and integrality of `i * c_i`.
- `Combinatorics.SubdiagonalPath`, `Combinatorics.PrimitiveSubdiagonalPath`,
  `Combinatorics.firstReturnEquiv`: first-return decomposition splitting every nonempty subdiagonal
  path into a primitive prefix and a subdiagonal suffix, tracking `nonTermBPCount`.
- `Combinatorics.subdiagSeries`, `Combinatorics.primSubdiagSeries`,
  `Combinatorics.bizleyCatSeries`, `Combinatorics.bizleyHSeries`,
  `Combinatorics.bizleyAltESeries`: generating series in `ℚ⟦X⟧`, finite-truncation logarithmic
  derivative `(1 - V) * d⁄dX C = d⁄dX V`, partition double-counting ODEs for `H` and `S`, and the
  symmetric-function orthogonality identity `∑ (-1)^i E_i H_{g - i} = 0`.
- `Combinatorics.mul_bizleyH_eq_sum`, `Combinatorics.mul_card_subdiagonal_eq_sum`,
  `Combinatorics.card_subdiagonal_eq_bizleyH`, `Combinatorics.card_primitiveSubdiagonal_eq_bizleyE`,
  `Combinatorics.card_maxFlawCount_eq_bizleyE`, `Combinatorics.card_hasMaxFlaws_eq_bizleyE`,
  `Combinatorics.bizleyH_isNat`, `Combinatorics.bizleyE_isInt`: Bizley's recurrence, theorems, and
  integrality.
- `Combinatorics.bizleyH_three_two_two`, `Combinatorics.bizleyE_three_two_two`,
  `Combinatorics.bizleyH_three_two_three`, `Combinatorics.bizleyE_three_two_three`,
  `Combinatorics.card_subdiagonal_two_two_one_ne_bizleyH`: concrete `(3, 2)` evaluations and
  coprimality sharpness witness.

## References

* Federico Firoozi, Jonathan Jedwab, Amarpreet Rattan, *Combinatorial enumeration of lattice
  paths by flaws with respect to a linear boundary of rational slope*, arXiv:2406.09590 (2024)
  (source licensed under CC BY 4.0).
-/

open scoped Finset

namespace Combinatorics

public section

/-! ### Bizley Rational Catalan Weights and Partition Sums -/

/-- The `i`-th rational Catalan term `c_i = ((i * (a + b)).choose (i * a)) / (i * (a + b))` in `ℚ`.
-/
@[expose] def bizleyTerm (a b i : ℕ) : ℚ :=
  ((i * (a + b)).choose (i * a) : ℚ) / ((i * (a + b) : ℕ) : ℚ)

/-- Definitional characterization of `bizleyTerm`. -/
theorem bizleyTerm_def (a b i : ℕ) :
    bizleyTerm a b i = ((i * (a + b)).choose (i * a) : ℚ) / ((i * (a + b) : ℕ) : ℚ) := rfl

/-- At `i = 1`, `bizleyTerm a b 1` equals `((a + b).choose a : ℚ) / (a + b : ℚ)`. -/
@[simp, grind =] theorem bizleyTerm_one (a b : ℕ) :
    bizleyTerm a b 1 = ((a + b).choose a : ℚ) / ((a + b : ℕ) : ℚ) := by
  simp [bizleyTerm_def]

/-- Partition weight `c_μ = ∏_{i=1}^g c_i^{m_i} / m_i!` for `μ : g.Partition`, where `m_i` is the
multiplicity of part `i` in `μ`. -/
@[expose] def bizleyPartitionWeight (a b g : ℕ) (μ : g.Partition) : ℚ :=
  ∏ i ∈ Finset.Icc 1 g, bizleyTerm a b i ^ μ.parts.count i / ((μ.parts.count i).factorial : ℚ)

/-- Definitional characterization of `bizleyPartitionWeight`. -/
theorem bizleyPartitionWeight_def (a b g : ℕ) (μ : g.Partition) :
    bizleyPartitionWeight a b g μ =
      ∏ i ∈ Finset.Icc 1 g,
        bizleyTerm a b i ^ μ.parts.count i / ((μ.parts.count i).factorial : ℚ) := rfl

/-- Bizley complete symmetric sum `H_g = ∑_{μ ⊢ g} c_μ` (`H_0 = 1`). -/
@[expose] def bizleyH (a b g : ℕ) : ℚ :=
  ∑ μ : g.Partition, bizleyPartitionWeight a b g μ

/-- Definitional characterization of `bizleyH`. -/
theorem bizleyH_def (a b g : ℕ) :
    bizleyH a b g = ∑ μ : g.Partition, bizleyPartitionWeight a b g μ := rfl

/-- Bizley elementary symmetric sum `E_g = ∑_{μ ⊢ g} (-1)^{g - l(μ)} c_μ` (`E_0 = 1`). -/
@[expose] def bizleyE (a b g : ℕ) : ℚ :=
  ∑ μ : g.Partition, (-1 : ℚ) ^ (g - μ.parts.card) * bizleyPartitionWeight a b g μ

/-- Definitional characterization of `bizleyE`. -/
theorem bizleyE_def (a b g : ℕ) :
    bizleyE a b g =
      ∑ μ : g.Partition, (-1 : ℚ) ^ (g - μ.parts.card) * bizleyPartitionWeight a b g μ := rfl

/-- Base value `H_0 = 1`. -/
@[simp, grind =] theorem bizleyH_zero (a b : ℕ) : bizleyH a b 0 = 1 := by
  simp [bizleyH_def, bizleyPartitionWeight_def]

/-- Base value `E_0 = 1`. -/
@[simp, grind =] theorem bizleyE_zero (a b : ℕ) : bizleyE a b 0 = 1 := by
  simp [bizleyE_def, bizleyPartitionWeight_def]

/-- Value at `g = 1`: `H_1 = bizleyTerm a b 1`. -/
@[simp, grind =] theorem bizleyH_one (a b : ℕ) : bizleyH a b 1 = bizleyTerm a b 1 := by
  simp [bizleyH_def, bizleyPartitionWeight_def]

/-- Value at `g = 1`: `E_1 = bizleyTerm a b 1`. -/
@[simp, grind =] theorem bizleyE_one (a b : ℕ) : bizleyE a b 1 = bizleyTerm a b 1 := by
  simp [bizleyE_def, bizleyPartitionWeight_def]

private theorem sum_mul_count_parts {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Finset.Icc 1 n, i * p.parts.count i = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun x hx ↦ by
    rw [Multiset.mem_toFinset] at hx
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩
  rw [(Finset.sum_subset hsub fun x _ hx ↦ by
      rw [Multiset.mem_toFinset] at hx
      rw [Multiset.count_eq_zero.mpr hx, mul_zero]).symm,
    Finset.sum_congr rfl fun _ _ ↦ (mul_comm _ _).trans (smul_eq_mul ..).symm,
    ← Finset.sum_multiset_count p.parts, p.parts_sum]

private theorem count_sum_replicate (n : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, Multiset.replicate (f i) i).count j =
      if j ∈ Finset.Icc 1 n then f j else 0 := by
  simp only [Multiset.count_sum', Multiset.count_replicate]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj]) (fun h ↦ absurd hj h)]; simp
  · exact Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ j from fun h ↦ hj (h ▸ hb)]

/-- Multiplicity-vector (`Finset.weightedFinsuppAntidiag`) reformulation of `bizleyH a b g`. -/
theorem bizleyH_eq_weightedFinsuppAntidiag (a b g : ℕ) :
    bizleyH a b g =
      ∑ c ∈ (Finset.Icc 1 g).weightedFinsuppAntidiag (fun i ↦ ⟨max 1 i, by omega⟩) g,
        ∏ i ∈ Finset.Icc 1 g, (bizleyTerm a b i) ^ (c i) / ((c i).factorial : ℚ) := by
  rw [bizleyH_def]
  let wt : ℕ → ℕ+ := fun i ↦ ⟨max 1 i, by omega⟩
  let toAntidiag (p : Nat.Partition g) : ℕ →₀ ℕ :=
    Finsupp.onFinset (Finset.Icc 1 g) (fun i ↦ p.parts.count i) fun i hi ↦ by
      have hmem : i ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hi)
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩
  have hto_mem (p : Nat.Partition g) :
      toAntidiag p ∈ (Finset.Icc 1 g).weightedFinsuppAntidiag wt g := by
    rw [Finset.mem_weightedFinsuppAntidiag]
    refine ⟨Finsupp.support_onFinset_subset, (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      (sum_mul_count_parts p)⟩
    simp only [wt, toAntidiag, Finsupp.onFinset_apply, PNat.mk_coe,
      max_eq_right (Finset.mem_Icc.mp hi).1]
  let ofAntidiag (c : ℕ →₀ ℕ) (hc : c ∈ (Finset.Icc 1 g).weightedFinsuppAntidiag wt g) :
      Nat.Partition g :=
    ⟨∑ i ∈ Finset.Icc 1 g, Multiset.replicate (c i) i, by
      intro x hx; rw [Multiset.mem_sum] at hx; rcases hx with ⟨i, hi, hxi⟩
      rw [Multiset.mem_replicate] at hxi; have := (Finset.mem_Icc.mp hi).1; omega, by
      rw [Multiset.sum_sum]
      exact (Finset.sum_congr rfl fun i hi ↦ by
        simp only [Multiset.sum_replicate, smul_eq_mul, wt, PNat.mk_coe,
          max_eq_right (Finset.mem_Icc.mp hi).1, mul_comm]).trans
        (Finset.mem_weightedFinsuppAntidiag.mp hc).2⟩
  refine Finset.sum_nbij' (fun p ↦ toAntidiag p)
    (fun c ↦ if hc : c ∈ (Finset.Icc 1 g).weightedFinsuppAntidiag wt g
      then ofAntidiag c hc else default)
    (fun p _ ↦ hto_mem p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ by simp [toAntidiag])
  · intro p _; rw [dite_eq_left (hto_mem p)]; apply Nat.Partition.ext; ext j
    simp only [ofAntidiag, count_sum_replicate, toAntidiag, Finsupp.onFinset_apply]
    split_ifs with hj
    · rfl
    · exact (Multiset.count_eq_zero.mpr fun hmem ↦
        hj (Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩)).symm
  · intro c hc; rw [dite_eq_left hc]; ext j
    simp only [toAntidiag, Finsupp.onFinset_apply, ofAntidiag, count_sum_replicate]
    split_ifs with hj
    · rfl
    · by_contra hne
      exact hj ((Finset.mem_weightedFinsuppAntidiag.mp hc).1
        (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

/-- Whenever `Nat.Coprime a b`, `0 < a + b`, and `1 ≤ i`, `a + b` divides
`(i * (a + b)).choose (i * a)`. -/
theorem add_dvd_choose_mul (a b i : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b) (hi : 1 ≤ i) :
    a + b ∣ (i * (a + b)).choose (i * a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : b = 1 := by simpa using hcop
    subst hb; simp
  · have hpos1 : 0 < i * (a + b) := Nat.mul_pos hi hab
    have hpos2 : 0 < i * a := Nat.mul_pos hi ha
    have hch := Nat.add_one_mul_choose_eq (i * (a + b) - 1) (i * a - 1)
    rw [Nat.sub_add_cancel hpos1, Nat.sub_add_cancel hpos2] at hch
    have hdvd : a + b ∣ a * (i * (a + b)).choose (i * a) := by
      refine ⟨(i * (a + b) - 1).choose (i * a - 1), ?_⟩
      exact Nat.eq_of_mul_eq_mul_left hi (by linarith)
    have hcop' : Nat.Coprime (a + b) a := by
      rw [add_comm]
      exact Nat.coprime_add_self_left.mpr hcop.symm
    exact hcop'.dvd_of_dvd_mul_left hdvd

/-- Whenever `Nat.Coprime a b`, `0 < a + b`, and `1 ≤ i`, the scaled rational Catalan term
`i * bizleyTerm a b i` is a natural number. -/
theorem nat_mul_bizleyTerm_eq_nat (a b i : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b)
    (hi : 1 ≤ i) :
    (i : ℚ) * bizleyTerm a b i = (((i * (a + b)).choose (i * a) / (a + b) : ℕ) : ℚ) := by
  have hdvd := add_dvd_choose_mul a b i hcop hab hi
  have hcast : (((i * (a + b)).choose (i * a) / (a + b) : ℕ) : ℚ) * ((a + b : ℕ) : ℚ) =
      ((i * (a + b)).choose (i * a) : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hab0 : ((a + b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : a + b ≠ 0)
  rw [bizleyTerm_def, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hi0, div_eq_iff hab0]
  exact hcast.symm

/-! ### First-Return Decomposition of Subdiagonal Lattice Paths -/

/-- Subdiagonal lattice paths from `(0, 0)` to `(g * a, g * b)` relative to slope `b / a`. -/
abbrev SubdiagonalPath (a b g : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) // IsSubdiagonal a b P}

/-- Primitive subdiagonal lattice paths from `(0, 0)` to `(g * a, g * b)` relative to slope `b / a`.
-/
abbrev PrimitiveSubdiagonalPath (a b g : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a,
    g * b) // IsPrimitiveSubdiagonal a b P}

private theorem length_diag_path (a b g : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b)) :
    P.steps.length = g * (a + b) := by
  have hlen := P.length_eq
  have hmul : ((g : ℤ) * a - 0) + ((g : ℤ) * b - 0) = ((g * (a + b) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hmul, Int.toNat_natCast] at hlen
  exact hlen

private theorem exists_first_return_index {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (P : SubdiagonalPath a b g) :
    ∃ k ∈ Finset.Icc 1 (g * (a + b)),
      pointElevation a b (P.val.vertex k) = 0 ∧
      ∀ m, 0 < m → m < k → pointElevation a b (P.val.vertex m) < 0 := by
  let S := (Finset.Icc 1 (g * (a + b))).filter fun k ↦ pointElevation a b (P.val.vertex k) = 0
  have hL : P.val.steps.length = g * (a + b) := length_diag_path a b g P.val
  have hpos : 0 < g * (a + b) := Nat.mul_pos hg hab
  have hmemL : g * (a + b) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩, ?_⟩
    rw [← hL, P.val.vertex_length]
    exact pointElevation_endPoint_diag a b g
  let k := S.min' ⟨g * (a + b), hmemL⟩
  have hkmem := Finset.mem_filter.mp (S.min'_mem ⟨g * (a + b), hmemL⟩)
  refine ⟨k, hkmem.1, hkmem.2, fun m hm0 hmk ↦ ?_⟩
  have hle : pointElevation a b (P.val.vertex m) ≤ 0 := P.property m
  have hne : pointElevation a b (P.val.vertex m) ≠ 0 := by
    intro hm0'
    have hm_le : m ≤ g * (a + b) := le_trans (le_of_lt hmk) (Finset.mem_Icc.mp hkmem.1).2
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0, hm_le⟩, hm0'⟩
    have := S.min'_le m hmS
    omega
  omega

private noncomputable def firstReturnStep {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (P : SubdiagonalPath a b g) : ℕ :=
  ((Finset.Icc 1 (g * (a + b))).filter fun k ↦
    pointElevation a b (P.val.vertex k) = 0).min' ⟨g * (a + b), by
      have hL := length_diag_path a b g P.val
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg hab, le_rfl⟩, ?_⟩
      rw [← hL, P.val.vertex_length]
      exact pointElevation_endPoint_diag a b g⟩

private theorem firstReturnStep_spec {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (P : SubdiagonalPath a b g) :
    1 ≤ firstReturnStep hg hab P ∧
      firstReturnStep hg hab P ≤ g * (a + b) ∧
      pointElevation a b (P.val.vertex (firstReturnStep hg hab P)) = 0 ∧
      ∀ m, 0 < m → m < firstReturnStep hg hab P →
        pointElevation a b (P.val.vertex m) < 0 := by
  let S := (Finset.Icc 1 (g * (a + b))).filter fun k ↦ pointElevation a b (P.val.vertex k) = 0
  have hL : P.val.steps.length = g * (a + b) := length_diag_path a b g P.val
  have hne : S.Nonempty := ⟨g * (a + b), Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg hab, le_rfl⟩,
      by rw [← hL, P.val.vertex_length]; exact pointElevation_endPoint_diag a b g⟩⟩
  have hmem := Finset.mem_filter.mp (S.min'_mem hne)
  have hicc := Finset.mem_Icc.mp hmem.1
  refine ⟨hicc.1, hicc.2, hmem.2, fun m hm0 hmk ↦ ?_⟩
  have hle : pointElevation a b (P.val.vertex m) ≤ 0 := P.property m
  have hmne : pointElevation a b (P.val.vertex m) ≠ 0 := by
    intro hm0'
    have hmS : m ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm0, le_trans hmk.le hicc.2⟩, hm0'⟩
    have := S.min'_le m hmS
    change firstReturnStep hg hab P ≤ m at this
    omega
  omega

private theorem firstReturnStep_eq_mul {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) (P : SubdiagonalPath a b g) :
    ∃ i ∈ Finset.Icc 1 g,
      firstReturnStep hg hab P = i * (a + b) ∧
      P.val.vertex (firstReturnStep hg hab P) = ((i : ℤ) * a, (i : ℤ) * b) := by
  obtain ⟨hk1, hkL, helev, _⟩ := firstReturnStep_spec hg hab P
  have hL : P.val.steps.length = g * (a + b) := length_diag_path a b g P.val
  obtain ⟨i, hi1, hi2⟩ :=
    (pointElevation_vertex_eq_zero_iff_of_coprime hab hcop P.val _).mp helev
  have hsum := P.val.vertex_fst_add_snd (by omega : firstReturnStep hg hab P ≤ P.val.steps.length)
  rw [zero_add, hi1, hi2] at hsum
  have hmul : firstReturnStep hg hab P = i * (a + b) := by
    have : ((firstReturnStep hg hab P : ℕ) : ℤ) = ((i * (a + b) : ℕ) : ℤ) := by
      push_cast; linarith
    exact Nat.cast_injective this
  have hi_pos : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp at hmul; omega
    · exact hpos
  have hi_le : i ≤ g := by nlinarith
  exact ⟨i, Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩, hmul, Prod.ext hi1 hi2⟩

private noncomputable def firstReturnIdx {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) (P : SubdiagonalPath a b g) : Finset.Icc 1 g :=
  ⟨firstReturnStep hg hab P / (a + b), by
    obtain ⟨i, hi, hmul, _⟩ := firstReturnStep_eq_mul hg hab hcop P
    rw [hmul, Nat.mul_div_cancel i hab]
    exact hi⟩

private theorem firstReturn_vertex_eq {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) (P : SubdiagonalPath a b g) :
    P.val.vertex (firstReturnStep hg hab P) =
      (((firstReturnIdx hg hab hcop P).val : ℤ) * a,
       ((firstReturnIdx hg hab hcop P).val : ℤ) * b) := by
  obtain ⟨i, _, hmul, hv⟩ := firstReturnStep_eq_mul hg hab hcop P
  have hi : (firstReturnIdx hg hab hcop P).val = i := by
    dsimp only [firstReturnIdx]
    rw [hmul, Nat.mul_div_cancel i hab]
  rw [hi]
  exact hv

private theorem firstReturn_prefix_endPoint {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) (P : SubdiagonalPath a b g) :
    PaperLib.CylindricPartition.endPoint (0, 0) (P.val.steps.take (firstReturnStep hg hab P)) =
      (((firstReturnIdx hg hab hcop P).val : ℤ) * a,
       ((firstReturnIdx hg hab hcop P).val : ℤ) * b) := by
  rw [← PaperLib.CylindricPartition.LatticePath.vertex_def]
  exact firstReturn_vertex_eq hg hab hcop P

private theorem firstReturn_suffix_endPoint {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) (P : SubdiagonalPath a b g) :
    PaperLib.CylindricPartition.endPoint (0, 0) (P.val.steps.drop (firstReturnStep hg hab P)) =
      (((g - (firstReturnIdx hg hab hcop P).val : ℕ) : ℤ) * a,
       ((g - (firstReturnIdx hg hab hcop P).val : ℕ) : ℤ) * b) := by
  have hi_le : (firstReturnIdx hg hab hcop P).val ≤ g :=
    (Finset.mem_Icc.mp (firstReturnIdx hg hab hcop P).property).2
  have htail := (P.val.tail (firstReturnStep hg hab P)).endPoint_eq
  rw [P.val.tail_steps, firstReturn_vertex_eq hg hab hcop P] at htail
  simp only [PaperLib.CylindricPartition.endPoint_def, zero_add] at htail ⊢
  have h1 := congrArg Prod.fst htail
  have h2 := congrArg Prod.snd htail
  dsimp only at h1 h2
  rw [Int.natCast_sub hi_le]
  ext <;> dsimp only <;> linarith

private theorem firstReturn_prefix_isPrimitive {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) (P : SubdiagonalPath a b g) :
    IsPrimitiveSubdiagonal a b
      (⟨P.val.steps.take (firstReturnStep hg hab P),
        firstReturn_prefix_endPoint hg hab hcop P⟩ :
          PaperLib.CylindricPartition.LatticePath (0, 0)
            (((firstReturnIdx hg hab hcop P).val : ℤ) * a,
             ((firstReturnIdx hg hab hcop P).val : ℤ) * b)) := by
  let P₁ : PaperLib.CylindricPartition.LatticePath (0, 0)
      (((firstReturnIdx hg hab hcop P).val : ℤ) * a,
       ((firstReturnIdx hg hab hcop P).val : ℤ) * b) :=
    ⟨P.val.steps.take (firstReturnStep hg hab P), firstReturn_prefix_endPoint hg hab hcop P⟩
  obtain ⟨hk1, hkL, _, hlt⟩ := firstReturnStep_spec hg hab P
  have hL : P.val.steps.length = g * (a + b) := length_diag_path a b g P.val
  have hlen1 : P₁.steps.length = firstReturnStep hg hab P := by
    change (P.val.steps.take (firstReturnStep hg hab P)).length = _
    exact List.length_take_of_le (by omega)
  change IsPrimitiveSubdiagonal a b P₁
  rw [isPrimitiveSubdiagonal_def, hlen1]
  refine ⟨by omega, fun m hm0 hmk ↦ ?_⟩
  have hv : P₁.vertex m = P.val.vertex m := by
    simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, P₁, List.take_take,
      Nat.min_eq_left hmk.le]
  rw [hv]
  exact hlt m hm0 hmk

private theorem firstReturn_suffix_isSubdiagonal {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) (P : SubdiagonalPath a b g) :
    IsSubdiagonal a b
      (⟨P.val.steps.drop (firstReturnStep hg hab P),
        firstReturn_suffix_endPoint hg hab hcop P⟩ :
          PaperLib.CylindricPartition.LatticePath (0, 0)
            (((g - (firstReturnIdx hg hab hcop P).val : ℕ) : ℤ) * a,
             ((g - (firstReturnIdx hg hab hcop P).val : ℕ) : ℤ) * b)) := by
  let P₂ : PaperLib.CylindricPartition.LatticePath (0, 0)
      (((g - (firstReturnIdx hg hab hcop P).val : ℕ) : ℤ) * a,
       ((g - (firstReturnIdx hg hab hcop P).val : ℕ) : ℤ) * b) :=
    ⟨P.val.steps.drop (firstReturnStep hg hab P), firstReturn_suffix_endPoint hg hab hcop P⟩
  change IsSubdiagonal a b P₂
  rw [isSubdiagonal_def]
  intro m
  have hv : P.val.vertex (firstReturnStep hg hab P + m) =
      (((firstReturnIdx hg hab hcop P).val : ℤ) * a + (P₂.vertex m).1,
       ((firstReturnIdx hg hab hcop P).val : ℤ) * b + (P₂.vertex m).2) := by
    rw [← P.val.vertex_tail (firstReturnStep hg hab P) m,
      PaperLib.CylindricPartition.LatticePath.vertex_def,
        PaperLib.CylindricPartition.LatticePath.tail_steps,
      PaperLib.CylindricPartition.endPoint_def, firstReturn_vertex_eq hg hab hcop P]
    simp only [PaperLib.CylindricPartition.LatticePath.vertex_def,
      PaperLib.CylindricPartition.endPoint_def, zero_add, P₂]
  have hpe : pointElevation a b (P.val.vertex (firstReturnStep hg hab P + m)) =
      pointElevation a b (P₂.vertex m) := by
    rw [hv]; simp only [pointElevation_def]; ring
  rw [← hpe]
  exact P.property (firstReturnStep hg hab P + m)

private theorem firstReturn_concat_endPoint {a b g : ℕ} (i : Finset.Icc 1 g)
    (P₁ : PrimitiveSubdiagonalPath a b i.val) (P₂ : SubdiagonalPath a b (g - i.val)) :
    PaperLib.CylindricPartition.endPoint (0, 0) (P₁.val.steps ++ P₂.val.steps) =
      ((g : ℤ) * a, (g : ℤ) * b) := by
  have hi_le : i.val ≤ g := (Finset.mem_Icc.mp i.property).2
  have h1 := P₁.val.endPoint_eq
  have h2 := P₂.val.endPoint_eq
  rw [PaperLib.CylindricPartition.endPoint_append, h1]
  simp only [PaperLib.CylindricPartition.endPoint_def, zero_add] at h2 ⊢
  have h2x := congrArg Prod.fst h2
  have h2y := congrArg Prod.snd h2
  have hsub_a : ((g - i.val : ℕ) : ℤ) * a = (g : ℤ) * a - (i.val : ℤ) * a := by
    rw [Int.natCast_sub hi_le]; ring
  have hsub_b : ((g - i.val : ℕ) : ℤ) * b = (g : ℤ) * b - (i.val : ℤ) * b := by
    rw [Int.natCast_sub hi_le]; ring
  dsimp only at h2x h2y
  ext <;> dsimp only <;> linarith

private theorem firstReturn_concat_isSubdiagonal {a b g : ℕ} (i : Finset.Icc 1 g)
    (P₁ : PrimitiveSubdiagonalPath a b i.val) (P₂ : SubdiagonalPath a b (g - i.val)) :
    IsSubdiagonal a b
      (⟨P₁.val.steps ++ P₂.val.steps, firstReturn_concat_endPoint i P₁ P₂⟩ :
        PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b)) := by
  let P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) :=
    ⟨P₁.val.steps ++ P₂.val.steps, firstReturn_concat_endPoint i P₁ P₂⟩
  change IsSubdiagonal a b P
  rw [isSubdiagonal_def]
  intro m
  rcases le_or_gt m P₁.val.steps.length with hm | hm
  · have hv : P.vertex m = P₁.val.vertex m := by
      simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, P,
        List.take_append_of_le_length hm]
    rw [hv]
    exact P₁.property.isSubdiagonal (pointElevation_endPoint_diag a b i.val).le m
  · have htake : P.steps.take m = P₁.val.steps ++ P₂.val.steps.take (m - P₁.val.steps.length) := by
      simp only [P, List.take_append, List.take_of_length_le hm.le]
    have hv : P.vertex m =
        ((i.val : ℤ) * a + (P₂.val.vertex (m - P₁.val.steps.length)).1,
         (i.val : ℤ) * b + (P₂.val.vertex (m - P₁.val.steps.length)).2) := by
      rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake,
        PaperLib.CylindricPartition.endPoint_append,
        P₁.val.endPoint_eq]
      simp only [PaperLib.CylindricPartition.endPoint_def, zero_add,
        PaperLib.CylindricPartition.LatticePath.vertex_def]
    have hpe : pointElevation a b (P.vertex m) =
        pointElevation a b (P₂.val.vertex (m - P₁.val.steps.length)) := by
      rw [hv]; simp only [pointElevation_def]; ring
    rw [hpe]
    exact P₂.property (m - P₁.val.steps.length)

private theorem firstReturnStep_concat {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (i : Finset.Icc 1 g) (P₁ : PrimitiveSubdiagonalPath a b i.val)
    (P₂ : SubdiagonalPath a b (g - i.val)) :
    firstReturnStep hg hab
        (⟨⟨P₁.val.steps ++ P₂.val.steps, firstReturn_concat_endPoint i P₁ P₂⟩,
          firstReturn_concat_isSubdiagonal i P₁ P₂⟩ : SubdiagonalPath a b g) =
      i.val * (a + b) := by
  let P : SubdiagonalPath a b g :=
    ⟨⟨P₁.val.steps ++ P₂.val.steps, firstReturn_concat_endPoint i P₁ P₂⟩,
      firstReturn_concat_isSubdiagonal i P₁ P₂⟩
  let S := (Finset.Icc 1 (g * (a + b))).filter fun k ↦ pointElevation a b (P.val.vertex k) = 0
  change S.min' _ = i.val * (a + b)
  have hlen1 : P₁.val.steps.length = i.val * (a + b) := length_diag_path a b i.val P₁.val
  have hi_icc := Finset.mem_Icc.mp i.property
  have hv_len : P.val.vertex (i.val * (a + b)) = ((i.val : ℤ) * a, (i.val : ℤ) * b) := by
    rw [PaperLib.CylindricPartition.LatticePath.vertex_def]
    change PaperLib.CylindricPartition.endPoint (0, 0) ((P₁.val.steps ++ P₂.val.steps).take
        (i.val * (a +
      b))) = _
    rw [← hlen1, List.take_append_of_le_length le_rfl, List.take_length, P₁.val.endPoint_eq]
  have hmem : i.val * (a + b) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hi_icc.1 hab,
      Nat.mul_le_mul_right (a + b) hi_icc.2⟩, ?_⟩
    rw [hv_len]
    exact pointElevation_diag a b i.val
  refine le_antisymm (S.min'_le (i.val * (a + b)) hmem) ?_
  by_contra hlt
  have hlt' : S.min' ⟨i.val * (a + b), hmem⟩ < i.val * (a + b) := Nat.lt_of_not_le hlt
  have hsmem := Finset.mem_filter.mp (S.min'_mem ⟨i.val * (a + b), hmem⟩)
  have hspos : 0 < S.min' ⟨i.val * (a + b), hmem⟩ := (Finset.mem_Icc.mp hsmem.1).1
  have hv_lt : P.val.vertex (S.min' ⟨i.val * (a + b), hmem⟩) =
      P₁.val.vertex (S.min' ⟨i.val * (a + b), hmem⟩) := by
    rw [PaperLib.CylindricPartition.LatticePath.vertex_def,
      PaperLib.CylindricPartition.LatticePath.vertex_def]
    change PaperLib.CylindricPartition.endPoint (0, 0)
        ((P₁.val.steps ++ P₂.val.steps).take (S.min' ⟨i.val * (a + b), hmem⟩)) = _
    rw [List.take_append_of_le_length (by omega)]
  have hneg := ((isPrimitiveSubdiagonal_def a b P₁.val).mp P₁.property).2 _ hspos (by omega)
  rw [← hv_lt, hsmem.2] at hneg
  exact lt_irrefl 0 hneg

end

public section

/-- First-return decomposition equivalence for `1 ≤ g`, `Nat.Coprime a b`, and `0 < a + b`:
every subdiagonal path from `(0, 0)` to `(g * a, g * b)` splits uniquely at its first positive
boundary point `(i * a, i * b)` (`1 ≤ i ≤ g`) into a primitive subdiagonal prefix of order `i` and
a subdiagonal suffix of order `g - i`. -/
noncomputable def firstReturnEquiv {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) :
    SubdiagonalPath a b g ≃
      Σ i : Finset.Icc 1 g, PrimitiveSubdiagonalPath a b i.val × SubdiagonalPath a b (g -
          i.val) where
  toFun P :=
    ⟨firstReturnIdx hg hab hcop P,
      ⟨⟨P.val.steps.take (firstReturnStep hg hab P), firstReturn_prefix_endPoint hg hab hcop P⟩,
        firstReturn_prefix_isPrimitive hg hab hcop P⟩,
      ⟨⟨P.val.steps.drop (firstReturnStep hg hab P), firstReturn_suffix_endPoint hg hab hcop P⟩,
        firstReturn_suffix_isSubdiagonal hg hab hcop P⟩⟩
  invFun p :=
    ⟨⟨p.2.1.val.steps ++ p.2.2.val.steps, firstReturn_concat_endPoint p.1 p.2.1 p.2.2⟩,
      firstReturn_concat_isSubdiagonal p.1 p.2.1 p.2.2⟩
  left_inv P := by
    apply Subtype.ext; apply PaperLib.CylindricPartition.LatticePath.ext
    exact List.take_append_drop _ _
  right_inv p := by
    rcases p with ⟨i, P₁, P₂⟩
    let Q : SubdiagonalPath a b g :=
      ⟨⟨P₁.val.steps ++ P₂.val.steps, firstReturn_concat_endPoint i P₁ P₂⟩,
        firstReturn_concat_isSubdiagonal i P₁ P₂⟩
    have hk : firstReturnStep hg hab Q = i.val * (a + b) :=
      firstReturnStep_concat hg hab i P₁ P₂
    have hi : firstReturnIdx hg hab hcop Q = i := by
      apply Subtype.ext; dsimp only [firstReturnIdx]; rw [hk, Nat.mul_div_cancel _ hab]
    have hlen1 : P₁.val.steps.length = i.val * (a + b) := length_diag_path a b i.val P₁.val
    have hs1 : Q.val.steps.take (firstReturnStep hg hab Q) = P₁.val.steps := by
      rw [hk, ← hlen1]; exact List.take_left
    have hs2 : Q.val.steps.drop (firstReturnStep hg hab Q) = P₂.val.steps := by
      rw [hk, ← hlen1]; exact List.drop_left
    have haux : ∀ (j : Finset.Icc 1 g) (_hj : j = i)
        (A₁ : PrimitiveSubdiagonalPath a b j.val) (A₂ : SubdiagonalPath a b (g - j.val)),
        A₁.val.steps = P₁.val.steps → A₂.val.steps = P₂.val.steps →
        (⟨j, (A₁, A₂)⟩ : Σ k : Finset.Icc 1 g,
          PrimitiveSubdiagonalPath a b k.val × SubdiagonalPath a b (g - k.val)) =
              ⟨i, (P₁, P₂)⟩ := by
      rintro j rfl A₁ A₂ h1 h2
      congr 1; exact Prod.ext (Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext h1))
        (Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext h2))
    exact haux _ hi _ _ hs1 hs2

/-- Step sequence of `(firstReturnEquiv hg hab hcop).symm p`. -/
@[simp, grind =] theorem firstReturnEquiv_symm_steps {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b)
    (p : Σ i : Finset.Icc 1 g,
      PrimitiveSubdiagonalPath a b i.val × SubdiagonalPath a b (g - i.val)) :
    ((firstReturnEquiv hg hab hcop).symm p).val.steps = p.2.1.val.steps ++ p.2.2.val.steps := by
  unfold firstReturnEquiv
  rfl

end

public section

/-- First-return decomposition reduces `nonTermBPCount` by exactly `1` on the subdiagonal suffix.
-/
theorem nonTermBPCount_firstReturnEquiv_symm {a b g : ℕ} (hg : 1 ≤ g) (hab : 0 < a + b)
    (hcop : Nat.Coprime a b)
    (p : Σ i : Finset.Icc 1 g,
      PrimitiveSubdiagonalPath a b i.val × SubdiagonalPath a b (g - i.val)) :
    nonTermBPCount a b ((firstReturnEquiv hg hab hcop).symm p).val =
      nonTermBPCount a b p.2.2.val + 1 := by
  rcases p with ⟨i, P₁, P₂⟩
  let Q := ((firstReturnEquiv hg hab hcop).symm ⟨i, P₁, P₂⟩).val
  have hQ_steps : Q.steps = P₁.val.steps ++ P₂.val.steps :=
    firstReturnEquiv_symm_steps hg hab hcop ⟨i, P₁, P₂⟩
  have hlen1 : P₁.val.steps.length = i.val * (a + b) := length_diag_path a b i.val P₁.val
  have hlen2 : P₂.val.steps.length = (g - i.val) * (a + b) :=
      length_diag_path a b (g - i.val) P₂.val
  have hlenQ : Q.steps.length = P₁.val.steps.length + P₂.val.steps.length := by
    rw [hQ_steps, List.length_append]
  have hi_pos : 0 < P₁.val.steps.length := by
    rw [hlen1]; exact Nat.mul_pos (Finset.mem_Icc.mp i.property).1 hab
  rw [nonTermBPCount_def, nonTermBPCount_def]
  let S₁ := (Finset.range P₂.val.steps.length).filter fun t ↦
    pointElevation a b (P₂.val.vertex t) = 0
  let S := (Finset.range Q.steps.length).filter fun m ↦ pointElevation a b (Q.vertex m) = 0
  change S.card = S₁.card + 1
  have hpe_shift (vx vy : ℤ) :
      pointElevation a b ((i.val : ℤ) * a + vx, (i.val : ℤ) * b + vy) =
        pointElevation a b (vx, vy) := by
    simp only [pointElevation_def]; ring
  have hshift : insert 0 (S₁.image (fun t ↦ P₁.val.steps.length + t)) = S := by
    ext m
    simp only [S, S₁, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨t, ⟨htL, hte⟩, rfl⟩)
      · exact ⟨by omega, by rw [Q.vertex_zero, pointElevation_zero]⟩
      · refine ⟨by omega, ?_⟩
        rw [PaperLib.CylindricPartition.LatticePath.vertex_def, hQ_steps, List.take_append,
          List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          PaperLib.CylindricPartition.endPoint_append, P₁.val.endPoint_eq,
            PaperLib.CylindricPartition.endPoint_def]
        dsimp only
        rw [hpe_shift]
        simp only [PaperLib.CylindricPartition.LatticePath.vertex_def,
          PaperLib.CylindricPartition.endPoint_def,
          zero_add] at hte
        exact hte
    · rintro ⟨hmL, hme⟩
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact Or.inl rfl
      · rcases lt_or_ge m P₁.val.steps.length with hmlt | hmge
        · have hv : Q.vertex m = P₁.val.vertex m := by
            simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, hQ_steps,
              List.take_append_of_le_length hmlt.le]
          have hneg := ((isPrimitiveSubdiagonal_def a b P₁.val).mp P₁.property).2 m hmpos hmlt
          rw [← hv, hme] at hneg
          exact absurd hneg (lt_irrefl 0)
        · refine Or.inr ⟨m - P₁.val.steps.length, ⟨by omega, ?_⟩, by omega⟩
          have htake : Q.steps.take m =
              P₁.val.steps ++ P₂.val.steps.take (m - P₁.val.steps.length) := by
            rw [hQ_steps, List.take_append, List.take_of_length_le hmge]
          have hvv : Q.vertex m =
              ((i.val : ℤ) * a + (P₂.val.vertex (m - P₁.val.steps.length)).1,
               (i.val : ℤ) * b + (P₂.val.vertex (m - P₁.val.steps.length)).2) := by
            rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake,
              PaperLib.CylindricPartition.endPoint_append, P₁.val.endPoint_eq]
            simp only [PaperLib.CylindricPartition.endPoint_def, zero_add,
              PaperLib.CylindricPartition.LatticePath.vertex_def]
          rw [hvv, hpe_shift] at hme
          exact hme
  have h0not : 0 ∉ S₁.image (fun t ↦ P₁.val.steps.length + t) := by
    simp only [Finset.mem_image]; rintro ⟨t, _, ht⟩; omega
  rw [← hshift, Finset.card_insert_of_notMem h0not,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

/-! ### Generating Series and Differential Equations -/

/-- Subdiagonal-path generating series `U(X) = ∑_{g ≥ 0} |SubdiagonalPath a b g| X^g` over `ℚ`. -/
@[expose] noncomputable def subdiagSeries (a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun g ↦ (Fintype.card (SubdiagonalPath a b g) : ℚ)

/-- Definitional characterization of `subdiagSeries`. -/
theorem subdiagSeries_def (a b : ℕ) :
    subdiagSeries a b = PowerSeries.mk fun g ↦ (Fintype.card (SubdiagonalPath a b g) : ℚ) := rfl

/-- Coefficient formula for `subdiagSeries`. -/
@[simp, grind =] theorem coeff_subdiagSeries (a b g : ℕ) :
    PowerSeries.coeff g (subdiagSeries a b) = (Fintype.card (SubdiagonalPath a b g) : ℚ) := by
  rw [subdiagSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `subdiagSeries a b` is `1`. -/
@[simp, grind =] theorem constantCoeff_subdiagSeries (a b : ℕ) :
    PowerSeries.constantCoeff (subdiagSeries a b) = 1 := by
  rw [subdiagSeries_def, PowerSeries.constantCoeff_mk]
  have huniq : Fintype.card (SubdiagonalPath a b 0) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨[], by simp [PaperLib.CylindricPartition.endPoint_def]⟩, fun i ↦ by
      simp [PaperLib.CylindricPartition.LatticePath.vertex_def,
        PaperLib.CylindricPartition.endPoint_def]⟩,
      fun P ↦ ?_⟩
    apply Subtype.ext; apply PaperLib.CylindricPartition.LatticePath.ext
    exact List.length_eq_zero_iff.mp ((length_diag_path a b 0 P.val).trans (zero_mul _))
  norm_cast

/-- Primitive-subdiagonal generating series `V(X) = ∑_{g ≥ 1} |PrimitiveSubdiagonalPath a b g| X^g`
over `ℚ`. -/
@[expose] noncomputable def primSubdiagSeries (a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun g ↦ (Fintype.card (PrimitiveSubdiagonalPath a b g) : ℚ)

/-- Definitional characterization of `primSubdiagSeries`. -/
theorem primSubdiagSeries_def (a b : ℕ) :
    primSubdiagSeries a b =
      PowerSeries.mk fun g ↦ (Fintype.card (PrimitiveSubdiagonalPath a b g) : ℚ) := rfl

/-- Coefficient formula for `primSubdiagSeries`. -/
@[simp, grind =] theorem coeff_primSubdiagSeries (a b g : ℕ) :
    PowerSeries.coeff g (primSubdiagSeries a b) =
      (Fintype.card (PrimitiveSubdiagonalPath a b g) : ℚ) := by
  rw [primSubdiagSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `primSubdiagSeries a b` is `0`. -/
@[simp, grind =] theorem constantCoeff_primSubdiagSeries (a b : ℕ) :
    PowerSeries.constantCoeff (primSubdiagSeries a b) = 0 := by
  rw [primSubdiagSeries_def, PowerSeries.constantCoeff_mk]
  have hemp : IsEmpty (PrimitiveSubdiagonalPath a b 0) := ⟨fun P ↦ by
    have h0 := P.property.1
    have hL : P.val.steps.length = 0 := length_diag_path a b 0 P.val |>.trans (zero_mul _)
    omega⟩
  simp

/-- Rational Catalan generating series `C(X) = ∑_{g ≥ 1} c_g X^g` over `ℚ`. -/
@[expose] noncomputable def bizleyCatSeries (a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun g ↦ if g = 0 then 0 else bizleyTerm a b g

/-- Definitional characterization of `bizleyCatSeries`. -/
theorem bizleyCatSeries_def (a b : ℕ) :
    bizleyCatSeries a b = PowerSeries.mk fun g ↦ if g = 0 then 0 else bizleyTerm a b g := rfl

/-- Coefficient formula for `bizleyCatSeries`. -/
@[simp, grind =] theorem coeff_bizleyCatSeries (a b g : ℕ) :
    PowerSeries.coeff g (bizleyCatSeries a b) = if g = 0 then 0 else bizleyTerm a b g := by
  rw [bizleyCatSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `bizleyCatSeries a b` is `0`. -/
@[simp, grind =] theorem constantCoeff_bizleyCatSeries (a b : ℕ) :
    PowerSeries.constantCoeff (bizleyCatSeries a b) = 0 := by
  rw [bizleyCatSeries_def, PowerSeries.constantCoeff_mk, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- Generating series `H(X) = ∑_{g ≥ 0} H_g X^g` over `ℚ`. -/
@[expose] noncomputable def bizleyHSeries (a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (bizleyH a b)

/-- Definitional characterization of `bizleyHSeries`. -/
theorem bizleyHSeries_def (a b : ℕ) :
    bizleyHSeries a b = PowerSeries.mk (bizleyH a b) := rfl

/-- Coefficient formula for `bizleyHSeries`. -/
@[simp, grind =] theorem coeff_bizleyHSeries (a b g : ℕ) :
    PowerSeries.coeff g (bizleyHSeries a b) = bizleyH a b g := by
  rw [bizleyHSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `bizleyHSeries a b` is `1`. -/
@[simp, grind =] theorem constantCoeff_bizleyHSeries (a b : ℕ) :
    PowerSeries.constantCoeff (bizleyHSeries a b) = 1 := by
  rw [bizleyHSeries_def, PowerSeries.constantCoeff_mk, bizleyH_zero]

/-- Alternating elementary generating series `S(X) = ∑_{g ≥ 0} (-1)^g E_g X^g` over `ℚ`. -/
@[expose] noncomputable def bizleyAltESeries (a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun g ↦ (-1 : ℚ) ^ g * bizleyE a b g

/-- Definitional characterization of `bizleyAltESeries`. -/
theorem bizleyAltESeries_def (a b : ℕ) :
    bizleyAltESeries a b = PowerSeries.mk fun g ↦ (-1 : ℚ) ^ g * bizleyE a b g := rfl

/-- Coefficient formula for `bizleyAltESeries`. -/
@[simp, grind =] theorem coeff_bizleyAltESeries (a b g : ℕ) :
    PowerSeries.coeff g (bizleyAltESeries a b) = (-1 : ℚ) ^ g * bizleyE a b g := by
  rw [bizleyAltESeries_def, PowerSeries.coeff_mk]

/-- Constant term of `bizleyAltESeries a b` is `1`. -/
@[simp, grind =] theorem constantCoeff_bizleyAltESeries (a b : ℕ) :
    PowerSeries.constantCoeff (bizleyAltESeries a b) = 1 := by
  rw [bizleyAltESeries_def, PowerSeries.constantCoeff_mk, pow_zero, one_mul, bizleyE_zero]

private theorem multiset_card_le_sum_of_pos {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    omega

private theorem coeff_bizleyAltESeries_eq_sum (a b g : ℕ) :
    PowerSeries.coeff g (bizleyAltESeries a b) =
      ∑ μ : g.Partition, (-1 : ℚ) ^ μ.parts.card * bizleyPartitionWeight a b g μ := by
  rw [coeff_bizleyAltESeries, bizleyE_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hle : μ.parts.card ≤ g :=
    le_trans (multiset_card_le_sum_of_pos fun x hx ↦ μ.parts_pos hx) μ.parts_sum.le
  have hsq : ((-1 : ℚ) ^ (g - μ.parts.card)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpow : (-1 : ℚ) ^ g * (-1 : ℚ) ^ (g - μ.parts.card) = (-1 : ℚ) ^ μ.parts.card := by
    calc
      (-1 : ℚ) ^ g * (-1 : ℚ) ^ (g - μ.parts.card)
          = (-1 : ℚ) ^ (μ.parts.card + (g - μ.parts.card)) * (-1 : ℚ) ^ (g - μ.parts.card) := by
            rw [Nat.add_sub_cancel' hle]
      _ = (-1 : ℚ) ^ μ.parts.card * ((-1 : ℚ) ^ (g - μ.parts.card)) ^ 2 := by
            rw [pow_add, sq]; ring
      _ = (-1 : ℚ) ^ μ.parts.card := by rw [hsq, mul_one]
  rw [← mul_assoc, hpow]

private theorem subdiagSeries_mul_one_sub_primSubdiagSeries (a b : ℕ) (hcop : Nat.Coprime a b)
    (hab : 0 < a + b) :
    subdiagSeries a b * (1 - primSubdiagSeries a b) = 1 := by
  have heq : subdiagSeries a b = 1 + primSubdiagSeries a b * subdiagSeries a b := by
    ext g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · rw [map_add, PowerSeries.coeff_one, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_primSubdiagSeries,
        constantCoeff_subdiagSeries, zero_mul, add_zero]
    · rw [map_add, PowerSeries.coeff_one, ite_eq_right_of_eq_false _ _ (eq_false hg.ne'), zero_add,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (primSubdiagSeries a b) *
            PowerSeries.coeff j (subdiagSeries a b)),
        Finset.sum_range_succ', Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_primSubdiagSeries, zero_mul, add_zero, coeff_subdiagSeries]
      have hcard := Fintype.card_congr (firstReturnEquiv (a := a) (b := b) (g := g) hg hab hcop)
      rw [Fintype.card_sigma] at hcard
      have hcast : (Fintype.card (SubdiagonalPath a b g) : ℚ) =
          ∑ i ∈ (Finset.Icc 1 g).attach,
            (Fintype.card (PrimitiveSubdiagonalPath a b i.val) : ℚ) *
            (Fintype.card (SubdiagonalPath a b (g - i.val)) : ℚ) := by
        push_cast [hcard]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.card_prod]; push_cast; rfl
      rw [hcast, Finset.sum_attach (Finset.Icc 1 g) (fun i ↦
        (Fintype.card (PrimitiveSubdiagonalPath a b i) : ℚ) *
        (Fintype.card (SubdiagonalPath a b (g - i)) : ℚ))]
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun i₁ h₁ i₂ h₂ _ ↦ by
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
        (fun i hi ↦ ?_)
      have hi1 := (Finset.mem_Icc.mp hi).1
      rw [Nat.sub_add_cancel hi1, coeff_primSubdiagSeries, coeff_subdiagSeries]
  calc
    subdiagSeries a b * (1 - primSubdiagSeries a b)
        = subdiagSeries a b - primSubdiagSeries a b * subdiagSeries a b := by ring
    _ = 1 := by nth_rw 1 [heq]; ring

private theorem coeff_primSubdiagSeries_pow (a b : ℕ) (hcop : Nat.Coprime a b)
    (hab : 0 < a + b) (r g : ℕ) :
    PowerSeries.coeff g (primSubdiagSeries a b ^ r) =
      ((Finset.univ.filter fun P : SubdiagonalPath a b g ↦
        nonTermBPCount a b P.val = r).card : ℚ) := by
  induction r generalizing g with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have hfilter : (Finset.univ.filter fun P : SubdiagonalPath a b 0 ↦
          nonTermBPCount a b P.val = 0) = Finset.univ := by
        refine Finset.filter_true_of_mem fun P _ ↦ ?_
        have hL : P.val.steps.length = 0 := length_diag_path a b 0 P.val |>.trans (zero_mul _)
        rw [nonTermBPCount_def, hL, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
      rw [hfilter, Finset.card_univ]
      have h0 := coeff_subdiagSeries a b 0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_subdiagSeries] at h0
      exact h0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg.ne')]
      have hfilter : (Finset.univ.filter fun P : SubdiagonalPath a b g ↦
          nonTermBPCount a b P.val = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        have hmem := (Finset.mem_filter.mp hP).2
        have hL : 0 < P.val.steps.length := by
          rw [length_diag_path a b g P.val]; exact Nat.mul_pos hg hab
        have hpos := nonTermBPCount_pos a b P.val hL
        omega
      rw [hfilter, Finset.card_empty, Nat.cast_zero]
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (primSubdiagSeries a b) *
        PowerSeries.coeff j (primSubdiagSeries a b ^ r))]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_primSubdiagSeries, zero_mul]
      have hfilter : (Finset.univ.filter fun P : SubdiagonalPath a b 0 ↦
          nonTermBPCount a b P.val = r + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        have hmem := (Finset.mem_filter.mp hP).2
        have hL : P.val.steps.length = 0 := length_diag_path a b 0 P.val |>.trans (zero_mul _)
        rw [nonTermBPCount_def, hL, Finset.range_zero, Finset.filter_empty,
          Finset.card_empty] at hmem
        omega
      rw [hfilter, Finset.card_empty, Nat.cast_zero]
    · rw [Finset.sum_range_succ', Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_primSubdiagSeries, zero_mul, add_zero]
      let e := firstReturnEquiv (a := a) (b := b) (g := g) hg hab hcop
      let T : Type :=
        Σ i : Finset.Icc 1 g,
          PrimitiveSubdiagonalPath a b i.val ×
            {P₂ : SubdiagonalPath a b (g - i.val) // nonTermBPCount a b P₂.val = r}
      let eSub : {P : SubdiagonalPath a b g // nonTermBPCount a b P.val = r + 1} ≃ T :=
        { toFun := fun P ↦ ⟨(e P.val).1, (e P.val).2.1, ⟨(e P.val).2.2, by
            have hnt := nonTermBPCount_firstReturnEquiv_symm hg hab hcop (e P.val)
            rw [e.symm_apply_apply] at hnt
            have hP := P.property; omega⟩⟩
          invFun := fun p ↦ ⟨e.symm ⟨p.1, p.2.1, p.2.2.val⟩, by
            rw [nonTermBPCount_firstReturnEquiv_symm]; exact congrArg (· + 1) p.2.2.property⟩
          left_inv := fun P ↦ Subtype.ext (e.symm_apply_apply P.val)
          right_inv := fun p ↦ by
            rcases p with ⟨i, P₁, ⟨P₂, hP₂⟩⟩
            have haux : ∀ (y : Σ k : Finset.Icc 1 g,
                PrimitiveSubdiagonalPath a b k.val × SubdiagonalPath a b (g - k.val))
                (_hy : y = ⟨i, P₁, P₂⟩) (hp : nonTermBPCount a b y.2.2.val = r),
                (⟨y.1, y.2.1, ⟨y.2.2, hp⟩⟩ : T) = ⟨i, P₁, ⟨P₂, hP₂⟩⟩ := by
              rintro y rfl _; rfl
            exact haux _ (e.apply_symm_apply ⟨i, P₁, P₂⟩) _ }
      have hcard := Fintype.card_congr eSub
      rw [Fintype.card_subtype] at hcard; rw [hcard]
      have hTcard : (Fintype.card T : ℚ) =
          ∑ i ∈ Finset.Icc 1 g,
            (Fintype.card (PrimitiveSubdiagonalPath a b i) : ℚ) *
            ((Finset.univ.filter fun P₂ : SubdiagonalPath a b (g - i) ↦
              nonTermBPCount a b P₂.val = r).card : ℚ) := by
        rw [Fintype.card_sigma]; push_cast
        rw [← Finset.sum_attach (Finset.Icc 1 g) (fun i ↦
          (Fintype.card (PrimitiveSubdiagonalPath a b i) : ℚ) *
          ((Finset.univ.filter fun P₂ : SubdiagonalPath a b (g - i) ↦
            nonTermBPCount a b P₂.val = r).card : ℚ))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.card_prod]; push_cast; congr 2; rw [Fintype.card_subtype]
      rw [hTcard]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1⟩)
        (fun k hk ↦ ?_)
      rw [coeff_primSubdiagSeries, ih (g - (k + 1))]

private theorem coeff_primSubdiagSeries_pow_eq_zero_of_lt (a b : ℕ) {r g : ℕ} (hgr : g < r) :
    PowerSeries.coeff g (primSubdiagSeries a b ^ r) = 0 := by
  induction r generalizing g with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · dsimp only
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_primSubdiagSeries,
        zero_mul]
    · rw [ih (by omega : j < r), mul_zero]

private theorem coeff_bizleyCatSeries_eq_sum_trunc (a b : ℕ) (hcop : Nat.Coprime a b)
    (hab : 0 < a + b) {m N : ℕ} (hmN : m ≤ N) :
    PowerSeries.coeff m (bizleyCatSeries a b) =
      PowerSeries.coeff m
        (∑ r ∈ Finset.Icc 1 N, (r : ℚ)⁻¹ • primSubdiagSeries a b ^ r) := by
  rw [map_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [coeff_bizleyCatSeries, ite_eq_left_of_eq_true _ _ (eq_true rfl), Finset.sum_eq_zero]
    intro r hr
    rw [PowerSeries.coeff_smul, coeff_primSubdiagSeries_pow_eq_zero_of_lt a b
      (Finset.mem_Icc.mp hr).1, smul_zero]
  · rw [coeff_bizleyCatSeries, ite_eq_right_of_eq_false _ _ (eq_false hmpos.ne')]
    have hsum := sum_inv_nonTermBPCount_subdiagonal a b m hmpos hab
    have hterm : ((m * (a + b)).choose (m * a) : ℚ) / ((m : ℚ) * ((a : ℚ) + (b : ℚ))) =
        bizleyTerm a b m := by
      rw [bizleyTerm_def]; push_cast; rfl
    rw [hterm] at hsum
    rw [← hsum]
    have hfib :
        ∑ P ∈ (Finset.univ : Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (m * a,
          m * b))).filter
            (fun P ↦ IsSubdiagonal a b P), (nonTermBPCount a b P : ℚ)⁻¹ =
          ∑ r ∈ Finset.Icc 1 N,
            ((Finset.univ.filter fun P : SubdiagonalPath a b m ↦
              nonTermBPCount a b P.val = r).card : ℚ) * (r : ℚ)⁻¹ := by
      have heq :
          ∑ P ∈ (Finset.univ :
              Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (m * a, m * b))).filter
              (fun P ↦ IsSubdiagonal a b P), (nonTermBPCount a b P : ℚ)⁻¹ =
            ∑ P : SubdiagonalPath a b m, (nonTermBPCount a b P.val : ℚ)⁻¹ := by
        exact Finset.sum_subtype
          ((Finset.univ : Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (m * a,
            m * b))).filter
            fun P ↦ IsSubdiagonal a b P)
          (fun _ ↦ by simp) (fun P ↦ (nonTermBPCount a b P : ℚ)⁻¹)
      rw [heq]
      have hmaps : ∀ P : SubdiagonalPath a b m, P ∈ (Finset.univ : Finset (SubdiagonalPath a b m)) →
          nonTermBPCount a b P.val ∈ Finset.Icc 1 N := by
        intro P _
        have hL : 0 < P.val.steps.length := by
          rw [length_diag_path a b m P.val]; exact Nat.mul_pos hmpos hab
        have hpos := nonTermBPCount_pos a b P.val hL
        have hle_m : nonTermBPCount a b P.val ≤ m := by
          by_contra hgt
          have hcard := coeff_primSubdiagSeries_pow a b hcop hab (nonTermBPCount a b P.val) m
          rw [coeff_primSubdiagSeries_pow_eq_zero_of_lt a b (by omega)] at hcard
          have h0 : (Finset.univ.filter fun Q : SubdiagonalPath a b m ↦
              nonTermBPCount a b Q.val = nonTermBPCount a b P.val).card = 0 := by
            exact_mod_cast hcard.symm
          have hmem : P ∈ Finset.univ.filter fun Q : SubdiagonalPath a b m ↦
              nonTermBPCount a b Q.val = nonTermBPCount a b P.val :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ P, rfl⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty P hmem
        exact Finset.mem_Icc.mpr ⟨hpos, le_trans hle_m hmN⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun P ↦ (nonTermBPCount a b P.val : ℚ)⁻¹)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hc :
          ∑ P ∈ (Finset.univ : Finset (SubdiagonalPath a b m)).filter
              (fun P ↦ nonTermBPCount a b P.val = r), (nonTermBPCount a b P.val : ℚ)⁻¹ =
            ∑ _P ∈ (Finset.univ : Finset (SubdiagonalPath a b m)).filter
              (fun P ↦ nonTermBPCount a b P.val = r), (r : ℚ)⁻¹ :=
        Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_primSubdiagSeries_pow a b hcop hab r m,
      mul_comm]

private theorem one_sub_prim_mul_deriv_cat (a b : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    (1 - primSubdiagSeries a b) * PowerSeries.derivative (bizleyCatSeries a b) =
      PowerSeries.derivative (primSubdiagSeries a b) := by
  ext n
  let N := n + 1
  let L : PowerSeries ℚ := ∑ r ∈ Finset.Icc 1 N, (r : ℚ)⁻¹ • primSubdiagSeries a b ^ r
  have hagree : ∀ m ≤ N, PowerSeries.coeff m (bizleyCatSeries a b) = PowerSeries.coeff m L :=
    fun m hm ↦ coeff_bizleyCatSeries_eq_sum_trunc a b hcop hab hm
  have hderiv_agree : ∀ m ≤ n,
      PowerSeries.coeff m (PowerSeries.derivative (bizleyCatSeries a b)) =
        PowerSeries.coeff m (PowerSeries.derivative L) := fun m hm ↦ by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hagree (m + 1) (by omega)]
  have hmul_agree :
      PowerSeries.coeff n
          ((1 - primSubdiagSeries a b) * PowerSeries.derivative (bizleyCatSeries a b)) =
        PowerSeries.coeff n ((1 - primSubdiagSeries a b) * PowerSeries.derivative L) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
    have hj : j ≤ n := (Finset.mem_antidiagonal.mp hij) ▸ Nat.le_add_left j i
    rw [hderiv_agree j hj]
  rw [hmul_agree]
  have hdL : PowerSeries.derivative L =
      (∑ k ∈ Finset.range N, primSubdiagSeries a b ^ k) *
        PowerSeries.derivative (primSubdiagSeries a b) := by
    dsimp only [L]
    rw [map_sum]
    have hterm : ∀ r ∈ Finset.Icc 1 N,
        PowerSeries.derivative ((r : ℚ)⁻¹ • primSubdiagSeries a b ^ r) =
          primSubdiagSeries a b ^ (r - 1) * PowerSeries.derivative (primSubdiagSeries a b) := by
      intro r hr
      have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hr).1; omega)
      rw [Derivation.map_smul, PowerSeries.derivative_pow, Algebra.smul_def,
        PowerSeries.algebraMap_eq]
      calc
        PowerSeries.C (r : ℚ)⁻¹ *
            ((r : PowerSeries ℚ) * primSubdiagSeries a b ^ (r - 1) *
              PowerSeries.derivative (primSubdiagSeries a b))
            = (PowerSeries.C (r : ℚ)⁻¹ * PowerSeries.C (r : ℚ)) *
                (primSubdiagSeries a b ^ (r - 1) *
                  PowerSeries.derivative (primSubdiagSeries a b)) := by rw [map_natCast]; ring
        _ = primSubdiagSeries a b ^ (r - 1) * PowerSeries.derivative (primSubdiagSeries a b) := by
          rw [← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ h₁ r₂ h₂ _ ↦ by
        have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hdL, ← mul_assoc, mul_neg_geom_sum, sub_mul, one_mul, map_sub]
  have hvan : PowerSeries.coeff n
      (primSubdiagSeries a b ^ N * PowerSeries.derivative (primSubdiagSeries a b)) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro ⟨i, j⟩ hij
    have hi : i < N := by have := Finset.mem_antidiagonal.mp hij; omega
    rw [coeff_primSubdiagSeries_pow_eq_zero_of_lt a b hi, zero_mul]
  rw [hvan, sub_zero]

private theorem deriv_subdiagSeries (a b : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    PowerSeries.derivative (subdiagSeries a b) =
      PowerSeries.derivative (bizleyCatSeries a b) * subdiagSeries a b := by
  have hmul := subdiagSeries_mul_one_sub_primSubdiagSeries a b hcop hab
  have hd := congrArg PowerSeries.derivative hmul
  rw [Derivation.leibniz, PowerSeries.derivative_one, map_sub, PowerSeries.derivative_one,
    zero_sub, smul_eq_mul, smul_eq_mul] at hd
  have hstep : (1 - primSubdiagSeries a b) * PowerSeries.derivative (subdiagSeries a b) =
      subdiagSeries a b * PowerSeries.derivative (primSubdiagSeries a b) :=
    eq_of_sub_eq_zero (by rw [← hd]; ring)
  rw [← one_sub_prim_mul_deriv_cat a b hcop hab] at hstep
  have hstep' := congrArg (subdiagSeries a b * ·) hstep
  calc
    PowerSeries.derivative (subdiagSeries a b)
        = (subdiagSeries a b * (1 - primSubdiagSeries a b)) *
            PowerSeries.derivative (subdiagSeries a b) := by rw [hmul, one_mul]
    _ = subdiagSeries a b * ((1 - primSubdiagSeries a b) *
          PowerSeries.derivative (subdiagSeries a b)) := by ring
    _ = subdiagSeries a b * (subdiagSeries a b *
          ((1 - primSubdiagSeries a b) * PowerSeries.derivative (bizleyCatSeries a b))) := hstep'
    _ = (subdiagSeries a b * (1 - primSubdiagSeries a b)) *
          (PowerSeries.derivative (bizleyCatSeries a b) * subdiagSeries a b) := by ring
    _ = PowerSeries.derivative (bizleyCatSeries a b) * subdiagSeries a b := by rw [hmul, one_mul]

private theorem mul_count_bizleyPartitionWeight (a b g i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ g)
    (μ : {p : g.Partition // i ∈ p.parts}) :
    (μ.val.parts.count i : ℚ) * bizleyPartitionWeight a b g μ.val =
      bizleyTerm a b i *
        bizleyPartitionWeight a b (g - i) (Nat.Partition.partitionWithPartEquiv hi1 hi2 μ) := by
  let q := Nat.Partition.partitionWithPartEquiv hi1 hi2 μ
  have hparts : μ.val.parts = i ::ₘ q.parts := (Multiset.cons_erase μ.property).symm
  have hsub : Finset.Icc 1 (g - i) ⊆ Finset.Icc 1 g :=
    Finset.Icc_subset_Icc_right (Nat.sub_le g i)
  have hprod_split :
      bizleyPartitionWeight a b (g - i) q =
        ∏ j ∈ Finset.Icc 1 g,
          bizleyTerm a b j ^ q.parts.count j / ((q.parts.count j).factorial : ℚ) := by
    rw [bizleyPartitionWeight_def]
    refine Finset.prod_subset hsub fun j hj1 hj2 ↦ ?_
    have hj_gt : g - i < j := by
      have := Finset.mem_Icc.mp hj1
      by_contra hle
      exact hj2 (Finset.mem_Icc.mpr ⟨this.1, Nat.le_of_not_lt hle⟩)
    have hnot : j ∉ q.parts := fun hm ↦ by have := Nat.Partition.le_of_mem_parts hm; omega
    rw [Multiset.count_eq_zero.mpr hnot, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [bizleyPartitionWeight_def, hprod_split]
  have himem : i ∈ Finset.Icc 1 g := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
  rw [← Finset.mul_prod_erase (Finset.Icc 1 g) _ himem,
    ← Finset.mul_prod_erase (Finset.Icc 1 g) _ himem]
  have hrest :
      ∏ j ∈ (Finset.Icc 1 g).erase i,
          bizleyTerm a b j ^ μ.val.parts.count j / ((μ.val.parts.count j).factorial : ℚ) =
        ∏ j ∈ (Finset.Icc 1 g).erase i,
          bizleyTerm a b j ^ q.parts.count j / ((q.parts.count j).factorial : ℚ) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hparts, Multiset.count_cons_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, hparts, Multiset.count_cons_self]
  set m := q.parts.count i
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  let P := ∏ j ∈ (Finset.Icc 1 g).erase i,
    bizleyTerm a b j ^ q.parts.count j / ((q.parts.count j).factorial : ℚ)
  calc
    ((m + 1 : ℕ) : ℚ) * (bizleyTerm a b i ^ m * bizleyTerm a b i /
        (((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ)) * P)
        = bizleyTerm a b i *
            (((m + 1 : ℕ) : ℚ) * bizleyTerm a b i ^ m /
              (((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ)) * P) := by ring
    _ = bizleyTerm a b i * (bizleyTerm a b i ^ m / (m.factorial : ℚ) * P) := by
        rw [mul_div_mul_left _ _ hm1]

private noncomputable def bizleyWeightedSeries (a b : ℕ) (w : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun g ↦ ∑ μ : g.Partition, w ^ μ.parts.card * bizleyPartitionWeight a b g μ

private theorem deriv_bizleyWeightedSeries (a b : ℕ) (w : ℚ) :
    PowerSeries.derivative (bizleyWeightedSeries a b w) =
      (w • PowerSeries.derivative (bizleyCatSeries a b)) * bizleyWeightedSeries a b w := by
  ext n
  let g := n + 1
  rw [PowerSeries.coeff_derivative]
  nth_rw 1 [bizleyWeightedSeries]
  rw [PowerSeries.coeff_mk, Finset.sum_mul]
  have hsum_parts : ∀ μ : g.Partition,
      (w ^ μ.parts.card * bizleyPartitionWeight a b g μ) * (g : ℚ) =
        ∑ i ∈ Finset.Icc 1 g,
          (i : ℚ) * (w ^ μ.parts.card *
            ((μ.parts.count i : ℚ) * bizleyPartitionWeight a b g μ)) := by
    intro μ
    have hq : (g : ℚ) = ∑ i ∈ Finset.Icc 1 g, (i : ℚ) * (μ.parts.count i : ℚ) := by
      exact_mod_cast (sum_mul_count_parts μ).symm
    rw [hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← Nat.cast_succ]
  change ∑ μ : g.Partition, (w ^ μ.parts.card * bizleyPartitionWeight a b g μ) * (g : ℚ) = _
  rw [Finset.sum_congr rfl fun μ _ ↦ hsum_parts μ, Finset.sum_comm]
  have hi_term : ∀ i ∈ Finset.Icc 1 g,
      ∑ μ : g.Partition,
          (i : ℚ) * (w ^ μ.parts.card *
            ((μ.parts.count i : ℚ) * bizleyPartitionWeight a b g μ)) =
        w * ((i : ℚ) * bizleyTerm a b i) *
          PowerSeries.coeff (g - i) (bizleyWeightedSeries a b w) := by
    intro i hi
    have hicc := Finset.mem_Icc.mp hi
    have hfilt :
        ∑ μ : g.Partition,
            (i : ℚ) * (w ^ μ.parts.card *
              ((μ.parts.count i : ℚ) * bizleyPartitionWeight a b g μ)) =
          ∑ μ : {μ : g.Partition // i ∈ μ.parts},
            (i : ℚ) * (w ^ μ.val.parts.card *
              ((μ.val.parts.count i : ℚ) * bizleyPartitionWeight a b g μ.val)) := by
      have heq :
          ∑ μ : g.Partition,
              (i : ℚ) * (w ^ μ.parts.card *
                ((μ.parts.count i : ℚ) * bizleyPartitionWeight a b g μ)) =
            ∑ μ : g.Partition,
              (if i ∈ μ.parts then
                (i : ℚ) * (w ^ μ.parts.card *
                  ((μ.parts.count i : ℚ) * bizleyPartitionWeight a b g μ)) else 0) := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        split_ifs with hm
        · rfl
        · rw [Multiset.count_eq_zero.mpr hm, Nat.cast_zero, zero_mul, mul_zero, mul_zero]
      rw [heq, ← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun μ : g.Partition ↦ i ∈ μ.parts)
        (fun μ ↦ by simp) _
    rw [hfilt]
    have heq2 :
        ∑ μ : {μ : g.Partition // i ∈ μ.parts},
            (i : ℚ) * (w ^ μ.val.parts.card *
              ((μ.val.parts.count i : ℚ) * bizleyPartitionWeight a b g μ.val)) =
          ∑ q : (g - i).Partition,
            (w * ((i : ℚ) * bizleyTerm a b i)) *
              (w ^ q.parts.card * bizleyPartitionWeight a b (g - i) q) := by
      refine Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv hicc.1 hicc.2) _ _ fun μ ↦ ?_
      have hcard : μ.val.parts.card =
          (Nat.Partition.partitionWithPartEquiv hicc.1 hicc.2 μ).parts.card + 1 := by
        have hlen := congrArg Multiset.card (Multiset.cons_erase μ.property)
        rw [Multiset.card_cons] at hlen; exact hlen.symm
      rw [hcard, pow_succ, mul_count_bizleyPartitionWeight a b g i hicc.1 hicc.2 μ]; ring
    rw [heq2, ← Finset.mul_sum, bizleyWeightedSeries, PowerSeries.coeff_mk]
  rw [Finset.sum_congr rfl hi_term, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (w • PowerSeries.derivative (bizleyCatSeries a b)) *
        PowerSeries.coeff j (bizleyWeightedSeries a b w))]
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun i₁ h₁ i₂ h₂ _ ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
    (fun i hi ↦ ?_)
  have hi1 := (Finset.mem_Icc.mp hi).1
  have hisucc : i - 1 + 1 = i := Nat.sub_add_cancel hi1
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_derivative, hisucc, coeff_bizleyCatSeries,
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : i ≠ 0)),
    show n - (i - 1) = g - i by dsimp only [g]; omega, smul_eq_mul]
  have hic : (i : ℚ) = ((i - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast hisucc.symm
  rw [hic]; ring

private theorem bizleyHSeries_eq_weighted (a b : ℕ) :
    bizleyHSeries a b = bizleyWeightedSeries a b 1 := by
  ext g; simp [bizleyWeightedSeries, bizleyH_def]

private theorem bizleyAltESeries_eq_weighted (a b : ℕ) :
    bizleyAltESeries a b = bizleyWeightedSeries a b (-1) := by
  ext g; rw [coeff_bizleyAltESeries_eq_sum, bizleyWeightedSeries, PowerSeries.coeff_mk]

private theorem deriv_bizleyHSeries (a b : ℕ) :
    PowerSeries.derivative (bizleyHSeries a b) =
      PowerSeries.derivative (bizleyCatSeries a b) * bizleyHSeries a b := by
  rw [bizleyHSeries_eq_weighted, deriv_bizleyWeightedSeries, one_smul]

private theorem deriv_bizleyAltESeries (a b : ℕ) :
    PowerSeries.derivative (bizleyAltESeries a b) =
      -(PowerSeries.derivative (bizleyCatSeries a b) * bizleyAltESeries a b) := by
  rw [bizleyAltESeries_eq_weighted, deriv_bizleyWeightedSeries, neg_one_smul, neg_mul]

/-- Formal generating-series product identity `bizleyHSeries a b * bizleyAltESeries a b = 1`. -/
theorem bizleyHSeries_mul_bizleyAltESeries (a b : ℕ) :
    bizleyHSeries a b * bizleyAltESeries a b = 1 := by
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, PowerSeries.derivative_one, deriv_bizleyHSeries,
      deriv_bizleyAltESeries, smul_eq_mul, smul_eq_mul]
    ring
  · simp

/-- Fundamental symmetric-function recurrence: for `1 ≤ g`,
`∑_{i=0}^g (-1)^i E_i H_{g - i} = 0`. -/
theorem sum_neg_one_pow_mul_bizleyE_mul_bizleyH (a b g : ℕ) (hg : 1 ≤ g) :
    ∑ i ∈ Finset.range (g + 1), (-1 : ℚ) ^ i * bizleyE a b i * bizleyH a b (g - i) = 0 := by
  have hmul := congrArg (PowerSeries.coeff g) (bizleyHSeries_mul_bizleyAltESeries a b)
  rw [mul_comm, PowerSeries.coeff_one,
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : g ≠ 0)),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (bizleyAltESeries a b) *
        PowerSeries.coeff j (bizleyHSeries a b))] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_bizleyAltESeries, coeff_bizleyHSeries]

private theorem subdiagSeries_eq_bizleyHSeries (a b : ℕ) (hcop : Nat.Coprime a b)
    (hab : 0 < a + b) :
    subdiagSeries a b = bizleyHSeries a b := by
  have hus : subdiagSeries a b * bizleyAltESeries a b = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, PowerSeries.derivative_one, deriv_subdiagSeries a b hcop hab,
        deriv_bizleyAltESeries, smul_eq_mul, smul_eq_mul]
      ring
    · simp
  have hhs := bizleyHSeries_mul_bizleyAltESeries a b
  calc
    subdiagSeries a b = subdiagSeries a b * (bizleyHSeries a b * bizleyAltESeries a b) := by
      rw [hhs, mul_one]
    _ = (subdiagSeries a b * bizleyAltESeries a b) * bizleyHSeries a b := by ring
    _ = bizleyHSeries a b := by rw [hus, one_mul]

private theorem one_sub_primSubdiagSeries_eq_bizleyAltESeries (a b : ℕ)
    (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    1 - primSubdiagSeries a b = bizleyAltESeries a b := by
  have h1 := subdiagSeries_mul_one_sub_primSubdiagSeries a b hcop hab
  have hus : subdiagSeries a b * bizleyAltESeries a b = 1 := by
    rw [subdiagSeries_eq_bizleyHSeries a b hcop hab, bizleyHSeries_mul_bizleyAltESeries]
  calc
    1 - primSubdiagSeries a b
        = (1 - primSubdiagSeries a b) * (subdiagSeries a b * bizleyAltESeries a b) := by
          rw [hus, mul_one]
    _ = (subdiagSeries a b * (1 - primSubdiagSeries a b)) * bizleyAltESeries a b := by ring
    _ = bizleyAltESeries a b := by rw [h1, one_mul]

/-! ### Bizley's Enumeration Theorems and Integrality -/

/-- Recurrence identity for `bizleyH`: for every `a b g : ℕ`,
`g * bizleyH a b g = ∑ i ∈ Finset.Icc 1 g, i * bizleyTerm a b i * bizleyH a b (g - i)`. -/
theorem mul_bizleyH_eq_sum (a b g : ℕ) :
    (g : ℚ) * bizleyH a b g =
      ∑ i ∈ Finset.Icc 1 g, (i : ℚ) * bizleyTerm a b i * bizleyH a b (g - i) := by
  rcases g with _ | n
  · simp
  · have h := congrArg (PowerSeries.coeff n) (deriv_bizleyHSeries a b)
    rw [PowerSeries.coeff_derivative, coeff_bizleyHSeries, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (PowerSeries.derivative (bizleyCatSeries a b)) *
          PowerSeries.coeff j (bizleyHSeries a b))] at h
    rw [Nat.cast_succ, mul_comm ((n : ℚ) + 1), h]
    symm
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ h₁ i₂ h₂ _ ↦ by
        have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
      (fun i hi ↦ ?_)
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hisucc : i - 1 + 1 = i := Nat.sub_add_cancel hi1
    rw [PowerSeries.coeff_derivative, hisucc, coeff_bizleyCatSeries,
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : i ≠ 0)),
      show n - (i - 1) = n + 1 - i by omega, coeff_bizleyHSeries]
    have hic : (i : ℚ) = ((i - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast hisucc.symm
    rw [hic]; ring

/-- **Bizley's first theorem**: whenever `Nat.Coprime a b` and `0 < a + b`, the number of
subdiagonal East–North paths from `(0, 0)` to `(g * a, g * b)` equals `bizleyH a b g`. -/
theorem card_subdiagonal_eq_bizleyH (a b g : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        IsSubdiagonal a b P} : ℚ) = bizleyH a b g := by
  have h := congrArg (PowerSeries.coeff g) (subdiagSeries_eq_bizleyHSeries a b hcop hab)
  simpa using h

/-- **Bizley's cyclic-maxima recurrence** for coprime subdiagonal paths: for `Nat.Coprime a b`
and `0 < a + b`, `g * (a + b) * |SubdiagonalPath a b g|` equals
`∑ i ∈ Finset.Icc 1 g, (i * (a + b)).choose (i * a) * |SubdiagonalPath a b (g - i)|`. -/
theorem mul_card_subdiagonal_eq_sum (a b g : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    g * (a + b) * Fintype.card (SubdiagonalPath a b g) =
      ∑ i ∈ Finset.Icc 1 g,
        (i * (a + b)).choose (i * a) * Fintype.card (SubdiagonalPath a b (g - i)) := by
  have hq : ((g * (a + b) * Fintype.card (SubdiagonalPath a b g) : ℕ) : ℚ) =
      ((∑ i ∈ Finset.Icc 1 g,
        (i * (a + b)).choose (i * a) * Fintype.card (SubdiagonalPath a b (g - i)) : ℕ) : ℚ) := by
    have hmul := congrArg (· * ((a + b : ℕ) : ℚ)) (mul_bizleyH_eq_sum a b g)
    rw [← card_subdiagonal_eq_bizleyH a b g hcop hab] at hmul
    push_cast
    rw [show (g : ℚ) * ((a : ℚ) + (b : ℚ)) * (Fintype.card (SubdiagonalPath a b g) : ℚ) =
        (g : ℚ) * (Fintype.card (SubdiagonalPath a b g) : ℚ) * ((a + b : ℕ) : ℚ) by
          push_cast; ring,
      hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hab0 : ((a + b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hab.ne'
    have hinv : (i : ℚ) * bizleyTerm a b i * ((a + b : ℕ) : ℚ) =
        ((i * (a + b)).choose (i * a) : ℚ) := by
      rw [bizleyTerm_def, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hi0,
        div_mul_cancel₀ _ hab0]
    rw [← card_subdiagonal_eq_bizleyH a b (g - i) hcop hab]
    have heq : (i : ℚ) * bizleyTerm a b i *
        (Fintype.card (SubdiagonalPath a b (g - i)) : ℚ) * ((a + b : ℕ) : ℚ) =
        ((i : ℚ) * bizleyTerm a b i * ((a + b : ℕ) : ℚ)) *
          (Fintype.card (SubdiagonalPath a b (g - i)) : ℚ) := by ring
    exact heq.trans (by rw [hinv])
  exact_mod_cast hq

/-- **Bizley's second theorem (primitive form)**: whenever `Nat.Coprime a b`, `0 < a + b`, and
`1 ≤ g`, the number of primitive subdiagonal paths from `(0, 0)` to `(g * a, g * b)` equals
`(-1)^(g + 1) * bizleyE a b g`. -/
theorem card_primitiveSubdiagonal_eq_bizleyE (a b g : ℕ) (hcop : Nat.Coprime a b)
    (hab : 0 < a + b) (hg : 1 ≤ g) :
    (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        IsPrimitiveSubdiagonal a b P} : ℚ) = (-1 : ℚ) ^ (g + 1) * bizleyE a b g := by
  have h := congrArg (PowerSeries.coeff g)
    (one_sub_primSubdiagSeries_eq_bizleyAltESeries a b hcop hab)
  rw [map_sub, PowerSeries.coeff_one,
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : g ≠ 0)),
    zero_sub, coeff_primSubdiagSeries, coeff_bizleyAltESeries] at h
  have hneg := congrArg Neg.neg h
  rw [neg_neg] at hneg
  rw [hneg]; ring

/-- **Bizley's second theorem (max-flaw form)**: whenever `Nat.Coprime a b`, `0 < a + b`, and
`1 ≤ g`, the number of paths from `(0, 0)` to `(g * a, g * b)` with `g * (a + b) - 1` flaws equals
`(-1)^(g + 1) * bizleyE a b g`. -/
theorem card_maxFlawCount_eq_bizleyE (a b g : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b)
    (hg : 1 ≤ g) :
    (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        flawCount a b P = g * (a + b) - 1} : ℚ) = (-1 : ℚ) ^ (g + 1) * bizleyE a b g := by
  have hrev := card_primitiveSubdiagonal_eq_card_maxFlawCount a b g hg hab
  have hcast : (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
      flawCount a b P = g * (a + b) - 1} : ℚ) =
      (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
      IsPrimitiveSubdiagonal a b P} : ℚ) := by
    exact_mod_cast hrev.symm
  exact hcast.trans (card_primitiveSubdiagonal_eq_bizleyE a b g hcop hab hg)

/-- **Bizley's second theorem (`HasMaxFlaws` form)**: whenever `Nat.Coprime a b`, `0 < a + b`,
and `1 ≤ g`, the number of `HasMaxFlaws` paths from `(0, 0)` to `(g * a, g * b)` equals
`(-1)^(g + 1) * bizleyE a b g`. -/
theorem card_hasMaxFlaws_eq_bizleyE (a b g : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b)
    (hg : 1 ≤ g) :
    (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
        HasMaxFlaws a b P} : ℚ) = (-1 : ℚ) ^ (g + 1) * bizleyE a b g := by
  have hrev := card_primitiveSubdiagonal_eq_card_hasMaxFlaws a b g
  have hcast : (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
      HasMaxFlaws a b P} : ℚ) =
      (Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
      IsPrimitiveSubdiagonal a b P} : ℚ) := by
    exact_mod_cast hrev.symm
  exact hcast.trans (card_primitiveSubdiagonal_eq_bizleyE a b g hcop hab hg)

/-- Integrality of `bizleyH a b g` when `Nat.Coprime a b` and `0 < a + b`. -/
theorem bizleyH_isNat (a b g : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    ∃ n : ℕ, (n : ℚ) = bizleyH a b g :=
  ⟨Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a,
    g * b) // IsSubdiagonal a b P},
    card_subdiagonal_eq_bizleyH a b g hcop hab⟩

/-- Integrality of `bizleyE a b g` when `Nat.Coprime a b` and `0 < a + b`. -/
theorem bizleyE_isInt (a b g : ℕ) (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    ∃ n : ℤ, (n : ℚ) = bizleyE a b g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, by simp⟩
  · let c : ℕ := Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b) //
      IsPrimitiveSubdiagonal a b P}
    have hc := card_primitiveSubdiagonal_eq_bizleyE a b g hcop hab hg
    refine ⟨(-1 : ℤ) ^ (g + 1) * (c : ℤ), ?_⟩
    push_cast
    rw [hc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

/-! ### Non-Vacuity and Sharpness Witnesses -/

private theorem bizleyTerm_three_two :
    bizleyTerm 3 2 1 = 2 ∧ bizleyTerm 3 2 2 = 21 ∧ bizleyTerm 3 2 3 = 1001 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [bizleyTerm_def, Nat.choose]

/-- Exact evaluation for `(a, b) = (3, 2)`, `g = 2`: `bizleyH 3 2 2 = 23`. -/
theorem bizleyH_three_two_two : bizleyH 3 2 2 = 23 := by
  have h := mul_bizleyH_eq_sum 3 2 2
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  simp only [show 2 - 1 = 1 by rfl, Nat.sub_self, bizleyH_zero, bizleyH_one,
    bizleyTerm_three_two.1, bizleyTerm_three_two.2.1] at h
  norm_num at h; linarith

/-- Exact evaluation for `(a, b) = (3, 2)`, `g = 2`: `bizleyE 3 2 2 = -19`. -/
theorem bizleyE_three_two_two : bizleyE 3 2 2 = -19 := by
  have h := sum_neg_one_pow_mul_bizleyE_mul_bizleyH 3 2 2 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 2 - 1 = 1 by rfl, Nat.sub_self, bizleyE_zero, bizleyE_one, bizleyH_zero, bizleyH_one,
    bizleyH_three_two_two, bizleyTerm_three_two.1] at h
  norm_num at h; linarith

/-- Exact evaluation for `(a, b) = (3, 2)`, `g = 3`: `bizleyH 3 2 3 = 377`. -/
theorem bizleyH_three_two_three : bizleyH 3 2 3 = 377 := by
  have h := mul_bizleyH_eq_sum 3 2 3
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h
  simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self,
    bizleyH_zero, bizleyH_one, bizleyH_three_two_two,
    bizleyTerm_three_two.1, bizleyTerm_three_two.2.1, bizleyTerm_three_two.2.2] at h
  norm_num at h; linarith

/-- Exact evaluation for `(a, b) = (3, 2)`, `g = 3`: `bizleyE 3 2 3 = 293`. -/
theorem bizleyE_three_two_three : bizleyE 3 2 3 = 293 := by
  have h := sum_neg_one_pow_mul_bizleyE_mul_bizleyH 3 2 3 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self,
    bizleyE_zero, bizleyE_one, bizleyE_three_two_two, bizleyH_zero, bizleyH_one,
    bizleyH_three_two_two, bizleyH_three_two_three, bizleyTerm_three_two.1] at h
  norm_num at h; linarith

/-- Sharpness witness for coprimality in `card_subdiagonal_eq_bizleyH`: for `(a, b) = (2, 2)` and
`g = 1`, the subdiagonal path count is `2`, whereas `bizleyH 2 2 1 = 3 / 2`. -/
theorem card_subdiagonal_two_two_one_ne_bizleyH :
    (Fintype.card (SubdiagonalPath 2 2 1) : ℚ) ≠ bizleyH 2 2 1 := by
  let e : SubdiagonalPath 2 2 1 ≃
      {P : PaperLib.CylindricPartition.LatticePath (0, 0) ((2 : ℕ),
        (2 : ℕ)) // IsStaircaseDyck P} :=
    { toFun := fun P ↦ ⟨⟨P.val.steps, by simpa using P.val.endPoint_eq⟩, fun k ↦ by
        have hk := P.property k; rw [pointElevation_def] at hk
        change (P.val.vertex k).2 ≤ (P.val.vertex k).1; omega⟩
      invFun := fun P ↦ ⟨⟨P.val.steps, by simpa using P.val.endPoint_eq⟩, fun k ↦ by
        have hk := P.property k; rw [pointElevation_def]
        change (P.val.vertex k).2 * 2 - (P.val.vertex k).1 * 2 ≤ 0; omega⟩
      left_inv := fun _ ↦ Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext rfl) }
  have hc : Fintype.card (SubdiagonalPath 2 2 1) = 2 := by
    rw [Fintype.card_congr e, card_staircaseDyck 2, catalan_two]
  rw [hc, bizleyH_one, bizleyTerm_one]; norm_num [Nat.choose]

end

end Combinatorics
