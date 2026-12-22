module

public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Digital `(t, m, s)`-Nets, Digital `(t, s)`-Sequences, and Niederreiter's Theorem

This module develops the foundational theory of base-`b` elementary intervals, `(t, m, s)`-nets,
`(t, s)`-sequences, digital nets and digital sequences over `ZMod b`, Niederreiter's linear
independence quality parameter `d`, and the fundamental equivalence linking the quality parameter
`t` of a digital `(t, m, s)`-net over a prime field `ZMod b` to `m - d`.

## Main declarations

- `QMC.elemInterval`, `QMC.volume_real_elemInterval`, `QMC.mem_elemInterval_iff_realDigit`:
  base-`b` elementary intervals in `[0, 1)^s`, their Lebesgue volume, and their digit
  characterization.
- `QMC.IsTMSNet`, `QMC.IsTMSNet.mono`, `QMC.IsTMSNet.projPoints`, `QMC.minQualityParam`,
  `QMC.IsStrictTMSNet`, `QMC.IsTSSequence`, `QMC.IsStrictTSSequence`: `(t, m, s)`-nets,
  coordinate projections, minimum quality parameter, and `(t, s)`-sequences.
- `QMC.digitVec`, `QMC.digitVecEquiv`, `QMC.digitalNetCoord`, `QMC.digitalNetPoint`,
  `QMC.digitalSeqDigit`, `QMC.IsDigitalSeqNonDegenerate`, `QMC.digitalSeqCoord`,
  `QMC.digitalSeqPoint`, `QMC.subMatrix`, `QMC.IsDigitalTSSequence`: digital construction of
  nets and sequences from generating matrices over `ZMod b`.
- `QMC.IsLinearIndepRows`, `QMC.linearIndepParam`, `QMC.projMatrices`,
  `QMC.digitalNetPoint_projMatrices`: Niederreiter's linear independence parameter for generating
  matrices and compatibility with coordinate projections.
- `QMC.isTMSNet_digitalNetPoint_iff`, `QMC.minQualityParam_digitalNetPoint`,
  `QMC.isStrictTMSNet_digitalNetPoint_iff`: Niederreiter's equivalence for digital nets over
  `ZMod b` (`[Fact b.Prime]`).
- `QMC.isTMSNet_subMatrix_of_isDigitalTSSequence`,
  `QMC.le_linearIndepParam_subMatrix_of_isDigitalTSSequence`: finite initial segments of digital
  `(t, s)`-sequences yield digital `(t, m, s)`-nets with `m - t ≤ linearIndepParam`.
- `QMC.digitalNet_zmod2_strictWitness`, `QMC.digitalNet_zmod2_zero_not_isTMSNet`: nontrivial
  positive `(0, 2, 2)`-net and negative zero-matrix witnesses over `ZMod 2`.

## References

* Vishnupriya Anupindi, Peter Kritzer, *Reduced digital nets*, arXiv:2501.13659 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace QMC

/-! ### 1. Base-`b` elementary intervals -/

/-- Base-`b` elementary interval `∏_{j} [a_j / b^{d_j}, (a_j + 1) / b^{d_j})` in `Fin s → ℝ`. -/
noncomputable def elemInterval (b s : ℕ) (a d : Fin s → ℕ) : Set (Fin s → ℝ) :=
  NumberTheory.Discrepancy.axisBox
    (fun j ↦ (a j : ℝ) / (b : ℝ) ^ (d j))
    (fun j ↦ ((a j : ℝ) + 1) / (b : ℝ) ^ (d j))

/-- Definitional unfolding of `elemInterval`. -/
lemma elemInterval_def (b s : ℕ) (a d : Fin s → ℕ) :
    elemInterval b s a d =
      NumberTheory.Discrepancy.axisBox
        (fun j ↦ (a j : ℝ) / (b : ℝ) ^ (d j))
        (fun j ↦ ((a j : ℝ) + 1) / (b : ℝ) ^ (d j)) := rfl

/-- Coordinatewise membership characterization of `elemInterval`. -/
@[simp, grind =]
lemma mem_elemInterval {b s : ℕ} {a d : Fin s → ℕ} {x : Fin s → ℝ} :
    x ∈ elemInterval b s a d ↔
      ∀ j, x j ∈ Set.Ico ((a j : ℝ) / (b : ℝ) ^ (d j))
        (((a j : ℝ) + 1) / (b : ℝ) ^ (d j)) := by
  rw [elemInterval_def, NumberTheory.Discrepancy.mem_axisBox]

/-- Every base-`b` elementary interval is Borel measurable. -/
@[measurability]
lemma measurableSet_elemInterval (b s : ℕ) (a d : Fin s → ℕ) :
    MeasurableSet (elemInterval b s a d) := by
  rw [elemInterval_def]
  exact NumberTheory.Discrepancy.measurableSet_axisBox _ _

/-- Elementary intervals with `0 ≤ a_j < b^{d_j}` lie inside the half-open unit cube `[0, 1)^s`. -/
lemma elemInterval_subset_halfOpenUnitCube {b s : ℕ} (hb : 0 < b) {a d : Fin s → ℕ}
    (ha : ∀ j, a j < b ^ d j) : elemInterval b s a d ⊆ halfOpenUnitCube s := by
  intro x hx
  rw [halfOpenUnitCube_def, Set.mem_pi]
  intro j _
  obtain ⟨hlo, hhi⟩ := mem_elemInterval.1 hx j
  have hbp : (0 : ℝ) < (b : ℝ) ^ (d j) := by positivity
  have ha_le : (a j : ℝ) + 1 ≤ (b : ℝ) ^ (d j) := by exact_mod_cast (ha j)
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hbp.le) hlo, ?_⟩
  exact hhi.trans_le ((div_le_one hbp).2 ha_le)

/-- Lebesgue volume of a base-`b` elementary interval is `b ^ (-(∑ j, d j))`. -/
theorem volume_real_elemInterval {b s : ℕ} (hb : 0 < b) (a d : Fin s → ℕ) :
    MeasureTheory.volume.real (elemInterval b s a d) = 1 / (b : ℝ) ^ (∑ j, d j) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hle : ∀ j : Fin s,
      (a j : ℝ) / (b : ℝ) ^ (d j) ≤ ((a j : ℝ) + 1) / (b : ℝ) ^ (d j) := fun j ↦ by
    gcongr; linarith
  rw [elemInterval_def, NumberTheory.Discrepancy.volume_real_axisBox hle]
  have hterm : ∀ j : Fin s,
      ((a j : ℝ) + 1) / (b : ℝ) ^ (d j) - (a j : ℝ) / (b : ℝ) ^ (d j) =
        1 / (b : ℝ) ^ (d j) := fun j ↦ by
    have hpow : (b : ℝ) ^ (d j) ≠ 0 := by positivity
    field_simp; ring
  simp_rw [hterm, one_div, Finset.prod_inv_distrib, ← Finset.prod_pow_eq_pow_sum]

/-- A point `x ∈ [0, 1)^s` belongs to `elemInterval b s a d` if and only if for every coordinate
`j`, its first `d j` fractional base-`b` digits match the reversed base-`b` digits of `a j`. -/
theorem mem_elemInterval_iff_realDigit {b s : ℕ} (hb : 1 < b) {a d : Fin s → ℕ}
    (ha : ∀ j, a j < b ^ d j) {x : Fin s → ℝ} (hx : x ∈ halfOpenUnitCube s) :
    x ∈ elemInterval b s a d ↔
      ∀ j (r : Fin (d j)), realDigit b (x j) r.val = digit b (a j) (d j - 1 - r.val) := by
  rw [halfOpenUnitCube_def, Set.mem_pi] at hx
  rw [mem_elemInterval]
  constructor
  · intro h j r
    have hmem := h j
    have hhi : x j < ((a j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d j) := by
      push_cast; exact hmem.2
    exact realDigit_of_mem_cell hb r.isLt hmem.1 hhi
  · intro h j
    have hxj : x j ∈ Set.Ico (0 : ℝ) 1 := hx j (Set.mem_univ j)
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbp : (0 : ℝ) < (b : ℝ) ^ (d j) := by positivity
    let n : ℕ := Nat.floor (x j * (b : ℝ) ^ (d j))
    have hn_le : (n : ℝ) ≤ x j * (b : ℝ) ^ (d j) :=
      Nat.floor_le (mul_nonneg hxj.1 hbp.le)
    have hn_gt : x j * (b : ℝ) ^ (d j) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_lt : n < b ^ (d j) := by
      have hmul : x j * (b : ℝ) ^ (d j) < (b : ℝ) ^ (d j) := by
        simpa using mul_lt_mul_of_pos_right hxj.2 hbp
      have hcast : (n : ℝ) < ((b ^ (d j) : ℕ) : ℝ) := by
        push_cast; exact hn_le.trans_lt hmul
      exact Nat.cast_lt.1 hcast
    have hx1 : (n : ℝ) / (b : ℝ) ^ (d j) ≤ x j := (div_le_iff₀ hbp).2 hn_le
    have hx2 : x j < ((n + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d j) := by
      rw [lt_div_iff₀ hbp]; push_cast; exact hn_gt
    have hdig : ∀ k < d j, digit b n k = digit b (a j) k := by
      intro k hk
      let r : Fin (d j) := ⟨d j - 1 - k, by omega⟩
      have hcell := realDigit_of_mem_cell hb r.isLt hx1 hx2
      have hsub : d j - 1 - r.val = k := by simp [r]; omega
      rw [hsub] at hcell
      have hr := h j r
      rw [hsub] at hr
      exact hcell.symm.trans hr
    have hna : n = a j := by
      rw [← sum_digit_mul_pow hb hn_lt, ← sum_digit_mul_pow hb (ha j)]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hdig k (Finset.mem_range.1 hk)]
    refine ⟨?_, ?_⟩
    · rw [← hna]; exact hx1
    · rw [← hna]; push_cast at hx2; exact hx2

/-! ### 2. `(t, m, s)`-nets, projections, quality parameter, and `(t, s)`-sequences -/

/-- A point set `P` of `b ^ m` points in `[0, 1)^s` is a `(t, m, s)`-net in base `b` if `1 ≤ s`,
`t ≤ m`, and every base-`b` elementary interval of volume `b ^ (-(m - t))` contains `b ^ t`
points of `P`. -/
def IsTMSNet (b t m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) : Prop :=
  1 ≤ s ∧ t ≤ m ∧ (∀ k, P k ∈ halfOpenUnitCube s) ∧
    ∀ a d : Fin s → ℕ, (∀ j, a j < b ^ d j) → ∑ j, d j = m - t →
      NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) = b ^ t

/-- Characterization of `IsTMSNet` by its defining clauses. -/
lemma isTMSNet_iff (b t m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) :
    IsTMSNet b t m s P ↔
      1 ≤ s ∧ t ≤ m ∧ (∀ k, P k ∈ halfOpenUnitCube s) ∧
        ∀ a d : Fin s → ℕ, (∀ j, a j < b ^ d j) → ∑ j, d j = m - t →
          NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) = b ^ t :=
  Iff.rfl

/-- Dimension lower bound `1 ≤ s` for a `(t, m, s)`-net. -/
lemma IsTMSNet.one_le_dim {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) : 1 ≤ s := h.1

/-- Quality bound `t ≤ m` for a `(t, m, s)`-net. -/
lemma IsTMSNet.le {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) : t ≤ m := h.2.1

/-- Every point of a `(t, m, s)`-net lies in `[0, 1)^s`. -/
lemma IsTMSNet.mem_halfOpenUnitCube {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) (k : Fin (b ^ m)) : P k ∈ halfOpenUnitCube s := h.2.2.1 k

/-- Exact elementary-interval point count for a `(t, m, s)`-net. -/
lemma IsTMSNet.pointCount_elemInterval {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) {a d : Fin s → ℕ} (ha : ∀ j, a j < b ^ d j)
    (hd : ∑ j, d j = m - t) :
    NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) = b ^ t :=
  h.2.2.2 a d ha hd

private lemma sum_update_add {s : ℕ} (f : Fin s → ℕ) (j₀ : Fin s) (δ : ℕ) :
    ∑ j : Fin s, Function.update f j₀ (f j₀ + δ) j = (∑ j : Fin s, f j) + δ := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (Function.update f j₀ (f j₀ + δ))
    (Finset.mem_univ j₀)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)
  have hrest : ∑ j ∈ Finset.univ.erase j₀, Function.update f j₀ (f j₀ + δ) j =
      ∑ j ∈ Finset.univ.erase j₀, f j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [← h1, hrest, Function.update_self]
  omega

/-- Monotonicity in the quality parameter: every `(t, m, s)`-net is a `(t', m, s)`-net whenever
`1 < b` and `t ≤ t' ≤ m`. -/
theorem IsTMSNet.mono {b t t' m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) (hb : 1 < b) (htt' : t ≤ t') (ht'm : t' ≤ m) :
    IsTMSNet b t' m s P := by
  classical
  refine ⟨h.one_le_dim, ht'm, h.mem_halfOpenUnitCube, fun a d ha hd ↦ ?_⟩
  let j₀ : Fin s := ⟨0, h.one_le_dim⟩
  let δ : ℕ := t' - t
  let d' : Fin s → ℕ := Function.update d j₀ (d j₀ + δ)
  let a_c : ℕ → Fin s → ℕ := fun c ↦ Function.update a j₀ (a j₀ * b ^ δ + c)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbp : (0 : ℝ) < (b : ℝ) ^ (d j₀ + δ) := by positivity
  have hd'_sum : ∑ j : Fin s, d' j = m - t := by
    rw [sum_update_add, hd]
    have hle : t ≤ m := h.le
    omega
  have ha_c : ∀ c < b ^ δ, ∀ j, a_c c j < b ^ d' j := by
    intro c hc j
    rcases eq_or_ne j j₀ with rfl | hj
    · simp only [a_c, d', Function.update_self, pow_add]
      have h1 : a j₀ * b ^ δ + c < (a j₀ + 1) * b ^ δ := by nlinarith
      exact h1.trans_le (Nat.mul_le_mul_right _ (ha j₀))
    · simp only [a_c, d', Function.update_of_ne hj]
      exact ha j
  have hmem_iff : ∀ x : Fin s → ℝ,
      x ∈ elemInterval b s a d ↔
        ∃ c ∈ Finset.range (b ^ δ), x ∈ elemInterval b s (a_c c) d' := by
    intro x
    rw [mem_elemInterval]
    constructor
    · intro hx
      have hx0 := hx j₀
      have hbd0 : (0 : ℝ) < (b : ℝ) ^ (d j₀) := by positivity
      have hmul_lo : ((a j₀ * b ^ δ : ℕ) : ℝ) ≤ x j₀ * (b : ℝ) ^ (d j₀ + δ) := by
        push_cast
        rw [pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hbd0).1 hx0.1) (by positivity)
      have hmul_hi : x j₀ * (b : ℝ) ^ (d j₀ + δ) < (((a j₀ + 1) * b ^ δ : ℕ) : ℝ) := by
        push_cast
        rw [pow_add]
        calc x j₀ * ((b : ℝ) ^ d j₀ * (b : ℝ) ^ δ)
            = (x j₀ * (b : ℝ) ^ d j₀) * (b : ℝ) ^ δ := by ring
          _ < ((a j₀ : ℝ) + 1) * (b : ℝ) ^ δ := by
              gcongr
              exact (lt_div_iff₀ hbd0).1 hx0.2
      let n : ℕ := Nat.floor (x j₀ * (b : ℝ) ^ (d j₀ + δ))
      have hn_ge : a j₀ * b ^ δ ≤ n :=
        Nat.le_floor (by simpa using hmul_lo)
      have hn_lt : n < (a j₀ + 1) * b ^ δ := by
        have hfl_le : (n : ℝ) ≤ x j₀ * (b : ℝ) ^ (d j₀ + δ) :=
          Nat.floor_le (le_trans (Nat.cast_nonneg _) hmul_lo)
        exact Nat.cast_lt.1 (hfl_le.trans_lt hmul_hi)
      have hadd_mul : (a j₀ + 1) * b ^ δ = a j₀ * b ^ δ + b ^ δ := by ring
      refine ⟨n - a j₀ * b ^ δ, Finset.mem_range.2 (by omega), ?_⟩
      rw [mem_elemInterval]
      intro j
      rcases eq_or_ne j j₀ with rfl | hj
      · simp only [a_c, d', Function.update_self]
        rw [show a j₀ * b ^ δ + (n - a j₀ * b ^ δ) = n by omega]
        refine ⟨(div_le_iff₀ hbp).2 (Nat.floor_le (le_trans (Nat.cast_nonneg _) hmul_lo)), ?_⟩
        rw [lt_div_iff₀ hbp]
        exact Nat.lt_floor_add_one _
      · simp only [a_c, d', Function.update_of_ne hj]
        exact hx j
    · rintro ⟨c, hc, hx⟩
      rw [Finset.mem_range] at hc
      rw [mem_elemInterval] at hx
      intro j
      rcases eq_or_ne j j₀ with rfl | hj
      · have hxj := hx j₀
        simp only [a_c, d'] at hxj
        rw [Function.update_self, Function.update_self] at hxj
        have h1 : (a j₀ : ℝ) / (b : ℝ) ^ d j₀ ≤
            ((a j₀ * b ^ δ + c : ℕ) : ℝ) / (b : ℝ) ^ (d j₀ + δ) := by
          rw [div_le_div_iff₀ (by positivity) hbp, pow_add]
          push_cast; nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity,
            show (0 : ℝ) ≤ (b : ℝ) ^ d j₀ by positivity]
        have h2 : (((a j₀ * b ^ δ + c : ℕ) : ℝ) + 1) / (b : ℝ) ^ (d j₀ + δ) ≤
            ((a j₀ : ℝ) + 1) / (b : ℝ) ^ d j₀ := by
          rw [div_le_div_iff₀ hbp (by positivity), pow_add]
          have hc1 : ((c + 1 : ℕ) : ℝ) ≤ ((b ^ δ : ℕ) : ℝ) := by exact_mod_cast hc
          push_cast at hc1 ⊢; nlinarith [show (0 : ℝ) ≤ (b : ℝ) ^ d j₀ by positivity]
        exact ⟨h1.trans hxj.1, hxj.2.trans_le h2⟩
      · simpa [a_c, d', Function.update_of_ne hj] using hx j
  have hdisj : Set.Pairwise (Finset.range (b ^ δ) : Set ℕ) fun c₁ c₂ ↦
      Disjoint (Finset.univ.filter fun k ↦ P k ∈ elemInterval b s (a_c c₁) d')
        (Finset.univ.filter fun k ↦ P k ∈ elemInterval b s (a_c c₂) d') := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    have h1 := (mem_elemInterval.1 (Finset.mem_filter.1 hk₁).2) j₀
    have h2 := (mem_elemInterval.1 (Finset.mem_filter.1 hk₂).2) j₀
    simp only [a_c, d', Function.update_self] at h1 h2
    push_cast at h1 h2
    have hlt12 : ((a j₀ * b ^ δ + c₁ : ℕ) : ℝ) < ((a j₀ * b ^ δ + c₂ : ℕ) : ℝ) + 1 := by
      push_cast
      exact ((div_le_iff₀ hbp).1 h1.1).trans_lt ((lt_div_iff₀ hbp).1 h2.2)
    have hlt21 : ((a j₀ * b ^ δ + c₂ : ℕ) : ℝ) < ((a j₀ * b ^ δ + c₁ : ℕ) : ℝ) + 1 := by
      push_cast
      exact ((div_le_iff₀ hbp).1 h2.1).trans_lt ((lt_div_iff₀ hbp).1 h1.2)
    have hnat12 : a j₀ * b ^ δ + c₁ < a j₀ * b ^ δ + c₂ + 1 := by exact_mod_cast hlt12
    have hnat21 : a j₀ * b ^ δ + c₂ < a j₀ * b ^ δ + c₁ + 1 := by exact_mod_cast hlt21
    exact hne (by omega)
  have hfilter : Finset.univ.filter (fun k ↦ P k ∈ elemInterval b s a d) =
      (Finset.range (b ^ δ)).biUnion
        (fun c ↦ Finset.univ.filter fun k ↦ P k ∈ elemInterval b s (a_c c) d') := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact hmem_iff (P k)
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilter, Finset.card_biUnion hdisj]
  have hsum_eq : ∑ c ∈ Finset.range (b ^ δ),
      (Finset.univ.filter fun k ↦ P k ∈ elemInterval b s (a_c c) d').card =
      ∑ _ ∈ Finset.range (b ^ δ), b ^ t := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [← NumberTheory.Discrepancy.pointCount_eq_card_filter]
    exact h.pointCount_elemInterval (ha_c c (Finset.mem_range.1 hc)) hd'_sum
  rw [hsum_eq, Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add,
    show δ + t = t' by omega]

/-- Every `b ^ m`-point set in `[0, 1)^s` (`1 ≤ s`) is trivially an `(m, m, s)`-net. -/
theorem isTMSNet_self {b m s : ℕ} (hs : 1 ≤ s) {P : Fin (b ^ m) → Fin s → ℝ}
    (hP : ∀ k, P k ∈ halfOpenUnitCube s) : IsTMSNet b m m s P := by
  classical
  refine ⟨hs, le_rfl, hP, fun a d ha hd ↦ ?_⟩
  rw [Nat.sub_self, Finset.sum_eq_zero_iff] at hd
  have ha0 : ∀ j, a j = 0 := fun j ↦ by
    have hdj : d j = 0 := hd j (Finset.mem_univ j)
    have haj := ha j
    rw [hdj, pow_zero] at haj
    omega
  have hfilter : Finset.univ.filter (fun k ↦ P k ∈ elemInterval b s a d) = Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, mem_elemInterval]
    intro j
    have hmem := hP k
    rw [halfOpenUnitCube_def, Set.mem_pi] at hmem
    have hdj : d j = 0 := hd j (Finset.mem_univ j)
    simpa [ha0 j, hdj] using hmem j (Set.mem_univ j)
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilter, Finset.card_univ,
    Fintype.card_fin]

/-- Coordinate projection of an `N`-point configuration in `ℝ^s` onto a coordinate subset
`u : Finset (Fin s)`. -/
def projPoints {N s : ℕ} (P : Fin N → Fin s → ℝ) (u : Finset (Fin s)) :
    Fin N → Fin u.card → ℝ :=
  fun k i ↦ P k (u.orderEmbOfFin rfl i)

/-- Definitional unfolding of `projPoints`. -/
lemma projPoints_def {N s : ℕ} (P : Fin N → Fin s → ℝ) (u : Finset (Fin s)) :
    projPoints P u = fun k i ↦ P k (u.orderEmbOfFin rfl i) := rfl

/-- Evaluation of a projected point configuration at coordinate `i`. -/
@[simp, grind =]
lemma projPoints_apply {N s : ℕ} (P : Fin N → Fin s → ℝ) (u : Finset (Fin s))
    (k : Fin N) (i : Fin u.card) :
    projPoints P u k i = P k (u.orderEmbOfFin rfl i) := rfl

/-- Coordinate projections preserve membership in the half-open unit cube. -/
lemma projPoints_mem_halfOpenUnitCube {N s : ℕ} {P : Fin N → Fin s → ℝ}
    (hP : ∀ k, P k ∈ halfOpenUnitCube s) (u : Finset (Fin s)) (k : Fin N) :
    projPoints P u k ∈ halfOpenUnitCube u.card := by
  rw [halfOpenUnitCube_def, Set.mem_pi]
  intro i _
  have hk := hP k
  rw [halfOpenUnitCube_def, Set.mem_pi] at hk
  exact hk (u.orderEmbOfFin rfl i) (Set.mem_univ _)

/-- Any nonempty coordinate projection of a `(t, m, s)`-net is a `(t, m, |u|)`-net. -/
theorem IsTMSNet.projPoints {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    {u : Finset (Fin s)} (hu : u.Nonempty) (h : IsTMSNet b t m s P) :
    IsTMSNet b t m u.card (QMC.projPoints P u) := by
  classical
  refine ⟨Finset.Nonempty.card_pos hu, h.le,
    projPoints_mem_halfOpenUnitCube h.mem_halfOpenUnitCube u, fun a' d' ha' hd' ↦ ?_⟩
  let e : Fin u.card ≃o u := u.orderIsoOfFin rfl
  let a : Fin s → ℕ := fun j ↦ if hj : j ∈ u then a' (e.symm ⟨j, hj⟩) else 0
  let d : Fin s → ℕ := fun j ↦ if hj : j ∈ u then d' (e.symm ⟨j, hj⟩) else 0
  have ha : ∀ j, a j < b ^ d j := fun j ↦ by
    by_cases hj : j ∈ u
    · simp only [a, d, hj, ↓reduceDIte]
      exact ha' _
    · simp [a, d, hj]
  have hd : ∑ j : Fin s, d j = m - t := by
    have hsplit : ∑ j : Fin s, d j = ∑ j ∈ u, d j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ u) d]
      have h1 : Finset.univ.filter (· ∈ u) = u := by ext j; simp
      have h2 : ∑ j ∈ Finset.univ.filter (· ∉ u), d j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [d, hj]
      rw [h1, h2, add_zero]
    rw [hsplit, ← Finset.sum_coe_sort u d, ← Equiv.sum_comp e.toEquiv (fun x : u ↦ d x.val)]
    have hterm : ∀ i : Fin u.card, d (e.toEquiv i).val = d' i := fun i ↦ by
      change d (e i).val = d' i
      simp only [d, (e i).property, ↓reduceDIte]
      congr 1
      exact e.symm_apply_apply i
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hd']
  have hcnt : ∀ k : Fin (b ^ m),
      QMC.projPoints P u k ∈ elemInterval b u.card a' d' ↔ P k ∈ elemInterval b s a d := by
    intro k
    simp only [mem_elemInterval]
    constructor
    · intro hk j
      by_cases hj : j ∈ u
      · let i := e.symm ⟨j, hj⟩
        have hki := hk i
        have hei : u.orderEmbOfFin rfl i = j := by
          rw [← Finset.coe_orderIsoOfFin_apply u rfl i]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
        simpa [a, d, hj, i, hei] using hki
      · have hpk := h.mem_halfOpenUnitCube k
        rw [halfOpenUnitCube_def, Set.mem_pi] at hpk
        simpa [a, d, hj] using hpk j (Set.mem_univ j)
    · intro hk i
      have hmem := (e i).property
      have hki := hk (e i).val
      have hei : u.orderEmbOfFin rfl i = (e i).val :=
        (Finset.coe_orderIsoOfFin_apply u rfl i).symm
      have hesymm : e.symm ⟨(e i).val, hmem⟩ = i := e.symm_apply_apply i
      simpa [a, d, hmem, hei, hesymm] using hki
  have hfilter : Finset.univ.filter (fun k ↦ QMC.projPoints P u k ∈ elemInterval b u.card a' d') =
      Finset.univ.filter (fun k ↦ P k ∈ elemInterval b s a d) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcnt k
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilter,
    ← NumberTheory.Discrepancy.pointCount_eq_card_filter]
  exact h.pointCount_elemInterval ha hd

/-- Minimum quality parameter `t` for which `P` is a `(t, m, s)`-net in base `b`. -/
noncomputable def minQualityParam (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) : ℕ :=
  sInf {t : ℕ | IsTMSNet b t m s P}

/-- Definitional unfolding of `minQualityParam`. -/
lemma minQualityParam_def (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) :
    minQualityParam b m s P = sInf {t : ℕ | IsTMSNet b t m s P} := rfl

/-- Any `b ^ m`-point set in `[0, 1)^s` (`1 ≤ s`) achieves its `minQualityParam`. -/
theorem isTMSNet_minQualityParam {b m s : ℕ} (hs : 1 ≤ s) {P : Fin (b ^ m) → Fin s → ℝ}
    (hP : ∀ k, P k ∈ halfOpenUnitCube s) :
    IsTMSNet b (minQualityParam b m s P) m s P := by
  rw [minQualityParam_def]
  exact Nat.sInf_mem (s := {t : ℕ | IsTMSNet b t m s P}) ⟨m, isTMSNet_self hs hP⟩

/-- Upper bound on `minQualityParam` from any valid quality parameter `t`. -/
lemma minQualityParam_le {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) : minQualityParam b m s P ≤ t :=
  Nat.sInf_le h

/-- A point set `P` is a strict `(t, m, s)`-net in base `b` if it is a `(t, m, s)`-net and not a
`(t - 1, m, s)`-net when `0 < t`. -/
def IsStrictTMSNet (b t m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) : Prop :=
  IsTMSNet b t m s P ∧ (0 < t → ¬ IsTMSNet b (t - 1) m s P)

/-- Characterization of `IsStrictTMSNet`. -/
lemma isStrictTMSNet_iff (b t m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) :
    IsStrictTMSNet b t m s P ↔ IsTMSNet b t m s P ∧ (0 < t → ¬ IsTMSNet b (t - 1) m s P) :=
  Iff.rfl

/-- For `1 < b`, `1 ≤ s`, and `P` in `[0, 1)^s`, `P` is a strict `(t, m, s)`-net if and only if
its minimum quality parameter equals `t`. -/
theorem isStrictTMSNet_iff_minQualityParam_eq {b t m s : ℕ} (hb : 1 < b) (hs : 1 ≤ s)
    {P : Fin (b ^ m) → Fin s → ℝ} (hP : ∀ k, P k ∈ halfOpenUnitCube s) :
    IsStrictTMSNet b t m s P ↔ minQualityParam b m s P = t := by
  constructor
  · intro h
    have hle : minQualityParam b m s P ≤ t := minQualityParam_le h.1
    by_contra hne
    have hlt : minQualityParam b m s P < t := lt_of_le_of_ne hle hne
    have hpos : 0 < t := by omega
    have hnet : IsTMSNet b (t - 1) m s P :=
      (isTMSNet_minQualityParam hs hP).mono hb (by omega) (by have := h.1.le; omega)
    exact h.2 hpos hnet
  · rintro rfl
    refine ⟨isTMSNet_minQualityParam hs hP, fun hpos hprev ↦ ?_⟩
    have hle : minQualityParam b m s P ≤ minQualityParam b m s P - 1 := minQualityParam_le hprev
    omega

/-- An infinite sequence `S : ℕ → Fin s → ℝ` is a `(t, s)`-sequence in base `b` if `1 ≤ s` and
every `b ^ m`-block `r ↦ S (k * b ^ m + r)` (`m ≥ t`, `k ∈ ℕ`) is a `(t, m, s)`-net. -/
def IsTSSequence (b t s : ℕ) (S : ℕ → Fin s → ℝ) : Prop :=
  1 ≤ s ∧ ∀ m ≥ t, ∀ k : ℕ, IsTMSNet b t m s (fun r : Fin (b ^ m) ↦ S (k * b ^ m + r.val))

/-- Characterization of `IsTSSequence`. -/
lemma isTSSequence_iff (b t s : ℕ) (S : ℕ → Fin s → ℝ) :
    IsTSSequence b t s S ↔
      1 ≤ s ∧ ∀ m ≥ t, ∀ k : ℕ, IsTMSNet b t m s (fun r : Fin (b ^ m) ↦ S (k * b ^ m + r.val)) :=
  Iff.rfl

/-- Dimension lower bound `1 ≤ s` for a `(t, s)`-sequence. -/
lemma IsTSSequence.one_le_dim {b t s : ℕ} {S : ℕ → Fin s → ℝ}
    (hS : IsTSSequence b t s S) : 1 ≤ s := hS.1

/-- The first `b ^ m` points (`m ≥ t`) of a `(t, s)`-sequence form a `(t, m, s)`-net. -/
lemma IsTSSequence.isTMSNet {b t m s : ℕ} {S : ℕ → Fin s → ℝ}
    (hS : IsTSSequence b t s S) (hm : t ≤ m) :
    IsTMSNet b t m s (fun r : Fin (b ^ m) ↦ S r.val) := by
  simpa using hS.2 m hm 0

/-- Strict `(t, s)`-sequence predicate. -/
def IsStrictTSSequence (b t s : ℕ) (S : ℕ → Fin s → ℝ) : Prop :=
  IsTSSequence b t s S ∧ (0 < t → ¬ IsTSSequence b (t - 1) s S)

/-- Characterization of `IsStrictTSSequence`. -/
lemma isStrictTSSequence_iff (b t s : ℕ) (S : ℕ → Fin s → ℝ) :
    IsStrictTSSequence b t s S ↔ IsTSSequence b t s S ∧ (0 < t → ¬ IsTSSequence b (t - 1) s S) :=
  Iff.rfl

/-! ### 3. Digital nets and digital sequences over `ZMod b` -/

/-- Base-`b` `m`-digit vector of `k` over `ZMod b`. -/
def digitVec (b m k : ℕ) : Fin m → ZMod b :=
  fun r ↦ (digit b k r.val : ZMod b)

/-- Definitional unfolding of `digitVec`. -/
lemma digitVec_def (b m k : ℕ) :
    digitVec b m k = fun r : Fin m ↦ (digit b k r.val : ZMod b) := rfl

/-- Coordinate evaluation of `digitVec`. -/
@[simp, grind =]
lemma digitVec_apply (b m k : ℕ) (r : Fin m) :
    digitVec b m k r = (digit b k r.val : ZMod b) := rfl

/-- Zero index produces the zero digit vector. -/
@[simp, grind =]
lemma digitVec_zero (b m : ℕ) : digitVec b m 0 = 0 := by
  ext r; simp

/-- Bijection between `Fin (b ^ m)` and `Fin m → ZMod b` for `1 < b` via base-`b` digits. -/
noncomputable def digitVecEquiv (b m : ℕ) (hb : 1 < b) : Fin (b ^ m) ≃ (Fin m → ZMod b) where
  toFun k := digitVec b m k.val
  invFun v := ⟨∑ r : Fin m, (v r).val * b ^ r.val, by
    have : NeZero b := ⟨by omega⟩
    let g : ℕ → ℕ := fun r ↦ if hr : r < m then (v ⟨r, hr⟩).val else 0
    have hsum : ∑ r : Fin m, (v r).val * b ^ r.val = ∑ r ∈ Finset.range m, g r * b ^ r := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [g, r.isLt]
    rw [hsum]
    exact sum_lt_pow_of_digits_lt (by omega) fun r hr ↦ by
      simp only [g, hr, ↓reduceDIte]
      exact ZMod.val_lt (v ⟨r, hr⟩)⟩
  left_inv k := by
    have : NeZero b := ⟨by omega⟩
    ext
    dsimp only
    have hterm : ∀ r : Fin m, (digitVec b m k.val r).val * b ^ r.val =
        digit b k.val r.val * b ^ r.val :=
      fun r ↦ by
        rw [digitVec_apply, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt (by omega) k.val r.val)]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ digit b k.val r * b ^ r) m]
    exact sum_digit_mul_pow hb k.isLt
  right_inv v := by
    have : NeZero b := ⟨by omega⟩
    ext r
    dsimp only
    rw [digitVec_apply]
    let g : ℕ → ℕ := fun j ↦ if hj : j < m then (v ⟨j, hj⟩).val else 0
    have hsum : ∑ j : Fin m, (v j).val * b ^ j.val = ∑ j ∈ Finset.range m, g j * b ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.isLt]
    rw [hsum, digit_sum_mul_pow (by omega)
      (fun j hj ↦ by simp only [g, hj, ↓reduceDIte]; exact ZMod.val_lt _) r.isLt]
    simp only [g, r.isLt, ↓reduceDIte, ZMod.natCast_zmod_val]

/-- Application formula for `digitVecEquiv`. -/
@[simp, grind =]
lemma digitVecEquiv_apply (b m : ℕ) (hb : 1 < b) (k : Fin (b ^ m)) :
    digitVecEquiv b m hb k = digitVec b m k.val := rfl

/-- Inverse application formula for `digitVecEquiv`. -/
lemma digitVecEquiv_symm_apply (b m : ℕ) (hb : 1 < b) (v : Fin m → ZMod b) :
    ((digitVecEquiv b m hb).symm v).val = ∑ r : Fin m, (v r).val * b ^ r.val := rfl

/-- Single coordinate of a digital net point generated by `C : Matrix (Fin m) (Fin m) (ZMod b)`. -/
noncomputable def digitalNetCoord (b m : ℕ) (C : Matrix (Fin m) (Fin m) (ZMod b)) (k : ℕ) : ℝ :=
  ∑ i : Fin m, (((C.mulVec (digitVec b m k)) i).val : ℝ) / (b : ℝ) ^ (i.val + 1)

/-- Definitional unfolding of `digitalNetCoord`. -/
lemma digitalNetCoord_def (b m : ℕ) (C : Matrix (Fin m) (Fin m) (ZMod b)) (k : ℕ) :
    digitalNetCoord b m C k =
      ∑ i : Fin m, (((C.mulVec (digitVec b m k)) i).val : ℝ) / (b : ℝ) ^ (i.val + 1) := rfl

/-- Zero index produces `0` for `digitalNetCoord`. -/
@[simp, grind =]
lemma digitalNetCoord_zero (b m : ℕ) (C : Matrix (Fin m) (Fin m) (ZMod b)) :
    digitalNetCoord b m C 0 = 0 := by
  simp [digitalNetCoord_def]

/-- Every coordinate of a digital net point lies in `[0, 1)` when `1 < b`. -/
lemma digitalNetCoord_mem_Ico {b m : ℕ} (hb : 1 < b) (C : Matrix (Fin m) (Fin m) (ZMod b))
    (k : ℕ) : digitalNetCoord b m C k ∈ Set.Ico (0 : ℝ) 1 := by
  have : NeZero b := ⟨by omega⟩
  let ξ : ℕ → ℕ := fun i ↦ if hi : i < m then ((C.mulVec (digitVec b m k)) ⟨i, hi⟩).val else 0
  have hsum : digitalNetCoord b m C k = ∑ r ∈ Finset.range m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) := by
    rw [digitalNetCoord_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ξ, i.isLt]
  rw [hsum]
  exact sum_b_adic_mem_Ico hb ξ fun a ha ↦ by
    simp only [ξ, ha, ↓reduceDIte]
    exact ZMod.val_lt _

/-- Fractional base-`b` digits of `digitalNetCoord b m C k`. -/
theorem realDigit_digitalNetCoord {b m : ℕ} (hb : 1 < b) (C : Matrix (Fin m) (Fin m) (ZMod b))
    (k a : ℕ) :
    realDigit b (digitalNetCoord b m C k) a =
      if ha : a < m then ((C.mulVec (digitVec b m k)) ⟨a, ha⟩).val else 0 := by
  have : NeZero b := ⟨by omega⟩
  let ξ : ℕ → ℕ := fun i ↦ if hi : i < m then ((C.mulVec (digitVec b m k)) ⟨i, hi⟩).val else 0
  have hsum : digitalNetCoord b m C k = ∑ r ∈ Finset.range m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) := by
    rw [digitalNetCoord_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ξ, i.isLt]
  rw [hsum]
  exact realDigit_sum_b_adic hb ξ
    (fun r hr ↦ by simp only [ξ, hr, ↓reduceDIte]; exact ZMod.val_lt _)
    (fun r hr ↦ by simp [ξ, Nat.not_lt_of_ge hr]) a

/-- The `k`-th point in `[0, 1)^s` of the digital net generated by `C`. -/
noncomputable def digitalNetPoint (b m s : ℕ) (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b))
    (k : Fin (b ^ m)) : Fin s → ℝ :=
  fun j ↦ digitalNetCoord b m (C j) k.val

/-- Definitional unfolding of `digitalNetPoint`. -/
lemma digitalNetPoint_def (b m s : ℕ) (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b))
    (k : Fin (b ^ m)) :
    digitalNetPoint b m s C k = fun j ↦ digitalNetCoord b m (C j) k.val := rfl

/-- Coordinatewise evaluation of `digitalNetPoint`. -/
@[simp, grind =]
lemma digitalNetPoint_apply (b m s : ℕ) (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b))
    (k : Fin (b ^ m)) (j : Fin s) :
    digitalNetPoint b m s C k j = digitalNetCoord b m (C j) k.val := rfl

/-- Every digital net point lies in the half-open unit cube `[0, 1)^s`. -/
lemma digitalNetPoint_mem_halfOpenUnitCube {b m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) (k : Fin (b ^ m)) :
    digitalNetPoint b m s C k ∈ halfOpenUnitCube s := by
  rw [halfOpenUnitCube_def, Set.mem_pi]
  intro j _
  rcases lt_trichotomy b 1 with hb0 | rfl | hb1
  · have hb0' : b = 0 := by omega
    subst hb0'
    simp [digitalNetPoint_apply, digitalNetCoord_def]
  · have hzero : digitalNetPoint 1 m s C k j = 0 := by
      simp only [digitalNetPoint_apply, digitalNetCoord_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hv : ((C j).mulVec (digitVec 1 m k.val) i).val = 0 := by
        have := ZMod.val_lt ((C j).mulVec (digitVec 1 m k.val) i)
        omega
      simp [hv]
    rw [hzero]
    simp
  · exact digitalNetCoord_mem_Ico hb1 (C j) k.val

/-- The `i`-th base-`b` digit (in `ZMod b`) of the `k`-th digital sequence point for generator
matrix `C : ℕ → ℕ → ZMod b`. -/
def digitalSeqDigit (b : ℕ) (C : ℕ → ℕ → ZMod b) (k i : ℕ) : ZMod b :=
  ∑ r ∈ Finset.range (digitLen b k), C i r * (digit b k r : ZMod b)

/-- Definitional unfolding of `digitalSeqDigit`. -/
lemma digitalSeqDigit_def (b : ℕ) (C : ℕ → ℕ → ZMod b) (k i : ℕ) :
    digitalSeqDigit b C k i =
      ∑ r ∈ Finset.range (digitLen b k), C i r * (digit b k r : ZMod b) := rfl

/-- Zero index produces digit `0` in `digitalSeqDigit`. -/
@[simp, grind =]
lemma digitalSeqDigit_zero_left (b : ℕ) (C : ℕ → ℕ → ZMod b) (i : ℕ) :
    digitalSeqDigit b C 0 i = 0 := by
  simp [digitalSeqDigit_def]

/-- Truncation of `digitalSeqDigit` to `Finset.range M` whenever `k < b ^ M` and `1 < b`. -/
lemma digitalSeqDigit_eq_sum_range {b M : ℕ} (hb : 1 < b) (C : ℕ → ℕ → ZMod b) {k : ℕ}
    (hk : k < b ^ M) (i : ℕ) :
    digitalSeqDigit b C k i = ∑ r ∈ Finset.range M, C i r * (digit b k r : ZMod b) := by
  rw [digitalSeqDigit_def]
  exact Finset.sum_subset (Finset.range_mono (digitLen_le_of_lt_pow hk)) fun r _ hr ↦ by
    rw [Finset.mem_range, not_lt] at hr
    rw [digit_eq_zero_of_ge_digitLen hb hr, Nat.cast_zero, mul_zero]

/-- Non-degeneracy predicate ensuring infinitely many digits are strictly less than `b - 1`
(i.e. `≠ -1` in `ZMod b`) in every coordinate and for every index `k`. -/
def IsDigitalSeqNonDegenerate (b s : ℕ) (C : Fin s → ℕ → ℕ → ZMod b) : Prop :=
  ∀ j k N, ∃ i ≥ N, digitalSeqDigit b (C j) k i ≠ -1

/-- Characterization of `IsDigitalSeqNonDegenerate`. -/
lemma isDigitalSeqNonDegenerate_iff (b s : ℕ) (C : Fin s → ℕ → ℕ → ZMod b) :
    IsDigitalSeqNonDegenerate b s C ↔ ∀ j k N, ∃ i ≥ N, digitalSeqDigit b (C j) k i ≠ -1 :=
  Iff.rfl

/-- Any generator family whose columns have finite support yields a non-degenerate digital
sequence for `1 < b`. -/
theorem isDigitalSeqNonDegenerate_of_finite_col_support {b s : ℕ} (hb : 1 < b)
    {C : Fin s → ℕ → ℕ → ZMod b} (hsupp : ∀ j r, ∃ I, ∀ i ≥ I, C j i r = 0) :
    IsDigitalSeqNonDegenerate b s C := by
  intro j k N
  have hfin : ∀ S : Finset ℕ, ∃ I ≥ N, ∀ r ∈ S, ∀ i ≥ I, C j i r = 0 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨N, le_rfl, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩
    | insert a S _ ih =>
      obtain ⟨I₁, hI₁N, hS⟩ := ih
      obtain ⟨I₂, ha⟩ := hsupp j a
      refine ⟨max I₁ I₂, le_trans hI₁N (le_max_left _ _), fun r hr i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hr with rfl | hrS
      · exact ha i (le_trans (le_max_right _ _) hi)
      · exact hS r hrS i (le_trans (le_max_left _ _) hi)
  obtain ⟨I, hIN, hzero⟩ := hfin (Finset.range (digitLen b k))
  refine ⟨I, hIN, ?_⟩
  rw [digitalSeqDigit_def, Finset.sum_eq_zero fun r hr ↦ by rw [hzero r hr I le_rfl, zero_mul]]
  have : NeZero b := ⟨by omega⟩
  intro h
  have h1 : ((1 : ℕ) : ZMod b) = 0 := by
    rw [Nat.cast_one, ← neg_eq_zero, ← h]
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb] at hval
  omega

private lemma summable_b_adic_digits {b : ℕ} (hb : 1 < b) (ξ : ℕ → ℕ) (hξ : ∀ i, ξ i < b) :
    Summable fun i : ℕ ↦ (ξ i : ℝ) / (b : ℝ) ^ (i + 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hr_lt : (1 : ℝ) / (b : ℝ) < 1 := by rw [div_lt_one hbpos]; exact_mod_cast hb
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left ((b : ℝ) / (b : ℝ)))
  have hle : (ξ i : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hξ i).le
  calc (ξ i : ℝ) / (b : ℝ) ^ (i + 1)
      ≤ (b : ℝ) / (b : ℝ) ^ (i + 1) := by gcongr
    _ = ((b : ℝ) / (b : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ i := by
        rw [pow_succ', one_div_pow]; field_simp

private lemma tsum_b_adic_mem_Ico {b : ℕ} (hb : 1 < b) (ξ : ℕ → ℕ)
    (hξ : ∀ i, ξ i < b) (hnd : ∃ i, ξ i < b - 1) :
    ∑' i : ℕ, (ξ i : ℝ) / (b : ℝ) ^ (i + 1) ∈ Set.Ico (0 : ℝ) 1 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsum := summable_b_adic_digits hb ξ hξ
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  obtain ⟨i₀, hi₀⟩ := hnd
  have hgeom : ∑' i : ℕ, (((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (i + 1)) = 1 := by
    have hr_lt : (1 : ℝ) / (b : ℝ) < 1 := by rw [div_lt_one hbpos]; exact hb1
    have hrew : (fun i : ℕ ↦ ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (i + 1)) =
        fun i : ℕ ↦ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ i := by
      ext i; rw [pow_succ', one_div_pow]; field_simp
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
    have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    rw [hsub]; field_simp
  have hsum_max : Summable fun i : ℕ ↦ ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (i + 1) :=
    summable_b_adic_digits hb (fun _ ↦ b - 1) (fun _ ↦ by omega)
  have hle_all : ∀ i, (ξ i : ℝ) / (b : ℝ) ^ (i + 1) ≤ ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (i + 1) :=
    fun i ↦ by gcongr; exact_mod_cast Nat.le_sub_one_of_lt (hξ i)
  have hlt_i0 : (ξ i₀ : ℝ) / (b : ℝ) ^ (i₀ + 1) < ((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (i₀ + 1) :=
    div_lt_div_of_pos_right (by exact_mod_cast hi₀) (by positivity)
  calc ∑' i : ℕ, (ξ i : ℝ) / (b : ℝ) ^ (i + 1)
      < ∑' i : ℕ, (((b - 1 : ℕ) : ℝ) / (b : ℝ) ^ (i + 1)) :=
        Summable.tsum_lt_tsum hle_all hlt_i0 hsum hsum_max
    _ = 1 := hgeom

private lemma realDigit_tsum_b_adic {b : ℕ} (hb : 1 < b) (ξ : ℕ → ℕ)
    (hξ : ∀ i, ξ i < b) (hnd : ∀ N, ∃ i ≥ N, ξ i < b - 1) (a : ℕ) :
    realDigit b (∑' i : ℕ, (ξ i : ℝ) / (b : ℝ) ^ (i + 1)) a = ξ a := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  let x : ℝ := ∑' i : ℕ, (ξ i : ℝ) / (b : ℝ) ^ (i + 1)
  have hs : Summable fun i : ℕ ↦ (ξ i : ℝ) / (b : ℝ) ^ (i + 1) :=
    summable_b_adic_digits hb ξ hξ
  have hsplit := hs.sum_add_tsum_nat_add (a + 1)
  let intPart : ℕ := ∑ i ∈ Finset.range (a + 1), ξ i * b ^ (a - i)
  let tail : ℝ := ∑' j : ℕ, (ξ (j + (a + 1)) : ℝ) / (b : ℝ) ^ (j + 1)
  have hhead : (∑ i ∈ Finset.range (a + 1), (ξ i : ℝ) / (b : ℝ) ^ (i + 1)) * (b : ℝ) ^ (a + 1) =
      (intPart : ℝ) := by
    rw [Finset.sum_mul]
    simp only [intPart, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : (b : ℝ) ^ (a + 1) = (b : ℝ) ^ (i + 1) * (b : ℝ) ^ (a - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp
  have htail_mul :
      (∑' j : ℕ, (ξ (j + (a + 1)) : ℝ) / (b : ℝ) ^ (j + (a + 1) + 1)) * (b : ℝ) ^ (a + 1) =
        tail := by
    have hs_tail : Summable fun j : ℕ ↦ (ξ (j + (a + 1)) : ℝ) / (b : ℝ) ^ (j + (a + 1) + 1) :=
      (summable_nat_add_iff (a + 1)).2 hs
    rw [← hs_tail.tsum_mul_right ((b : ℝ) ^ (a + 1))]
    refine tsum_congr fun j ↦ ?_
    have hpow : (b : ℝ) ^ (j + (a + 1) + 1) = (b : ℝ) ^ (j + 1) * (b : ℝ) ^ (a + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp
  have heq : x * (b : ℝ) ^ (a + 1) = (intPart : ℝ) + tail := by
    change (∑' i : ℕ, (ξ i : ℝ) / (b : ℝ) ^ (i + 1)) * (b : ℝ) ^ (a + 1) = _
    rw [← hsplit, add_mul, hhead, htail_mul]
  have htail_mem : tail ∈ Set.Ico (0 : ℝ) 1 := by
    obtain ⟨i₀, hi₀N, hi₀⟩ := hnd (a + 1)
    exact tsum_b_adic_mem_Ico hb (fun j ↦ ξ (j + (a + 1))) (fun j ↦ hξ _)
      ⟨i₀ - (a + 1), by simpa [show i₀ - (a + 1) + (a + 1) = i₀ by omega] using hi₀⟩
  have hfl : Nat.floor (x * (b : ℝ) ^ (a + 1)) = intPart := by
    rw [Nat.floor_eq_iff (by linarith [htail_mem.1, show (0 : ℝ) ≤ intPart from Nat.cast_nonneg _])]
    exact ⟨by linarith [htail_mem.1], by linarith [htail_mem.2]⟩
  have hmod : intPart % b = ξ a := by
    have hsplit2 : intPart = (∑ i ∈ Finset.range a, ξ i * b ^ (a - i)) + ξ a := by
      simp only [intPart, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hdvd : b ∣ ∑ i ∈ Finset.range a, ξ i * b ^ (a - i) :=
      Finset.dvd_sum fun i hi ↦
        dvd_mul_of_dvd_right (dvd_pow_self b (by rw [Finset.mem_range] at hi; omega)) _
    obtain ⟨q, hq⟩ := hdvd
    rw [hsplit2, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (hξ a)]
  rw [realDigit_def, hfl, hmod]

private lemma zmod_val_lt_sub_one_of_ne_neg_one {b : ℕ} (hb : 1 < b) {z : ZMod b}
    (hz : z ≠ -1) : z.val < b - 1 := by
  have : NeZero b := ⟨by omega⟩
  have hlt := ZMod.val_lt z
  have hne : z.val ≠ b - 1 := by
    intro heq
    apply hz
    rw [← ZMod.natCast_zmod_val z, heq]
    apply eq_neg_of_add_eq_zero_left
    have hadd : ((b - 1 : ℕ) : ZMod b) + (1 : ZMod b) = (b : ZMod b) := by
      rw [← Nat.cast_one (R := ZMod b), ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    rw [hadd, ZMod.natCast_self]
  omega

/-- Single coordinate of a digital sequence point. -/
noncomputable def digitalSeqCoord (b : ℕ) (C : ℕ → ℕ → ZMod b) (k : ℕ) : ℝ :=
  ∑' i : ℕ, ((digitalSeqDigit b C k i).val : ℝ) / (b : ℝ) ^ (i + 1)

/-- Definitional unfolding of `digitalSeqCoord`. -/
lemma digitalSeqCoord_def (b : ℕ) (C : ℕ → ℕ → ZMod b) (k : ℕ) :
    digitalSeqCoord b C k =
      ∑' i : ℕ, ((digitalSeqDigit b C k i).val : ℝ) / (b : ℝ) ^ (i + 1) := rfl

/-- Zero index produces `0` for `digitalSeqCoord`. -/
@[simp, grind =]
lemma digitalSeqCoord_zero (b : ℕ) (C : ℕ → ℕ → ZMod b) :
    digitalSeqCoord b C 0 = 0 := by
  simp [digitalSeqCoord_def]

/-- Under non-degeneracy, every coordinate of a digital sequence point lies in `[0, 1)`. -/
lemma digitalSeqCoord_mem_Ico {b : ℕ} (hb : 1 < b) (C : ℕ → ℕ → ZMod b) (k : ℕ)
    (hnd : ∀ N, ∃ i ≥ N, digitalSeqDigit b C k i ≠ -1) :
    digitalSeqCoord b C k ∈ Set.Ico (0 : ℝ) 1 := by
  have : NeZero b := ⟨by omega⟩
  obtain ⟨i, _, hi⟩ := hnd 0
  rw [digitalSeqCoord_def]
  exact tsum_b_adic_mem_Ico hb (fun r ↦ (digitalSeqDigit b C k r).val)
    (fun r ↦ ZMod.val_lt _) ⟨i, zmod_val_lt_sub_one_of_ne_neg_one hb hi⟩

/-- Under non-degeneracy, the `a`-th fractional base-`b` digit of `digitalSeqCoord b C k`
equals `(digitalSeqDigit b C k a).val`. -/
theorem realDigit_digitalSeqCoord {b : ℕ} (hb : 1 < b) (C : ℕ → ℕ → ZMod b) (k : ℕ)
    (hnd : ∀ N, ∃ i ≥ N, digitalSeqDigit b C k i ≠ -1) (a : ℕ) :
    realDigit b (digitalSeqCoord b C k) a = (digitalSeqDigit b C k a).val := by
  have : NeZero b := ⟨by omega⟩
  rw [digitalSeqCoord_def]
  exact realDigit_tsum_b_adic hb (fun r ↦ (digitalSeqDigit b C k r).val)
    (fun r ↦ ZMod.val_lt _)
    (fun N ↦ let ⟨i, hiN, hi⟩ := hnd N; ⟨i, hiN, zmod_val_lt_sub_one_of_ne_neg_one hb hi⟩) a

/-- The `k`-th point in `[0, 1)^s` of the digital sequence generated by `C`. -/
noncomputable def digitalSeqPoint (b s : ℕ) (C : Fin s → ℕ → ℕ → ZMod b) (k : ℕ) : Fin s → ℝ :=
  fun j ↦ digitalSeqCoord b (C j) k

/-- Definitional unfolding of `digitalSeqPoint`. -/
lemma digitalSeqPoint_def (b s : ℕ) (C : Fin s → ℕ → ℕ → ZMod b) (k : ℕ) :
    digitalSeqPoint b s C k = fun j ↦ digitalSeqCoord b (C j) k := rfl

/-- Coordinatewise evaluation of `digitalSeqPoint`. -/
@[simp, grind =]
lemma digitalSeqPoint_apply (b s : ℕ) (C : Fin s → ℕ → ℕ → ZMod b) (k : ℕ) (j : Fin s) :
    digitalSeqPoint b s C k j = digitalSeqCoord b (C j) k := rfl

/-- Under non-degeneracy, every digital sequence point lies in `[0, 1)^s`. -/
lemma digitalSeqPoint_mem_halfOpenUnitCube {b s : ℕ} (hb : 1 < b)
    (C : Fin s → ℕ → ℕ → ZMod b) (hnd : IsDigitalSeqNonDegenerate b s C) (k : ℕ) :
    digitalSeqPoint b s C k ∈ halfOpenUnitCube s := by
  rw [halfOpenUnitCube_def, Set.mem_pi]
  intro j _
  exact digitalSeqCoord_mem_Ico hb (C j) k (hnd j k)

/-- Top-left `m × m` submatrix of an infinite matrix `C : ℕ → ℕ → R`. -/
def subMatrix {R : Type*} (C : ℕ → ℕ → R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i r ↦ C i.val r.val

/-- Definitional unfolding of `subMatrix`. -/
lemma subMatrix_def {R : Type*} (C : ℕ → ℕ → R) (m : ℕ) :
    subMatrix C m = Matrix.of fun i r ↦ C i.val r.val := rfl

/-- Entrywise evaluation of `subMatrix`. -/
@[simp, grind =]
lemma subMatrix_apply {R : Type*} (C : ℕ → ℕ → R) (m : ℕ) (i r : Fin m) :
    subMatrix C m i r = C i.val r.val := rfl

/-- A generator family `C` defines a digital `(t, s)`-sequence in base `b` if it is non-degenerate
and `digitalSeqPoint b s C` is a `(t, s)`-sequence. -/
def IsDigitalTSSequence (b t s : ℕ) (C : Fin s → ℕ → ℕ → ZMod b) : Prop :=
  IsDigitalSeqNonDegenerate b s C ∧ IsTSSequence b t s (digitalSeqPoint b s C)

/-- Characterization of `IsDigitalTSSequence`. -/
lemma isDigitalTSSequence_iff (b t s : ℕ) (C : Fin s → ℕ → ℕ → ZMod b) :
    IsDigitalTSSequence b t s C ↔
      IsDigitalSeqNonDegenerate b s C ∧ IsTSSequence b t s (digitalSeqPoint b s C) :=
  Iff.rfl

/-! ### 4. Niederreiter's linear independence parameter -/

/-- A family of `m × m` generating matrices `C` over `R` satisfies `IsLinearIndepRows C d` if for
every tuple `dv : Fin s → ℕ` summing to `d`, we have `dv j ≤ m` for all `j` and the union of the
first `dv j` rows of `C j` is `R`-linearly independent. -/
def IsLinearIndepRows {m s : ℕ} {R : Type*} [Semiring R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) (d : ℕ) : Prop :=
  ∀ dv : Fin s → ℕ, ∑ j, dv j = d → ∃ hdv : ∀ j, dv j ≤ m,
    LinearIndependent R
      (fun p : (j : Fin s) × Fin (dv j) ↦
        fun r : Fin m ↦ C p.1 ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hdv p.1)⟩ r)

/-- Characterization of `IsLinearIndepRows`. -/
lemma isLinearIndepRows_iff {m s : ℕ} {R : Type*} [Semiring R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) (d : ℕ) :
    IsLinearIndepRows C d ↔
      ∀ dv : Fin s → ℕ, ∑ j, dv j = d → ∃ hdv : ∀ j, dv j ≤ m,
        LinearIndependent R
          (fun p : (j : Fin s) × Fin (dv j) ↦
            fun r : Fin m ↦ C p.1 ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hdv p.1)⟩ r) :=
  Iff.rfl

/-- Every generating matrix family satisfies `IsLinearIndepRows C 0`. -/
lemma isLinearIndepRows_zero {m s : ℕ} {R : Type*} [Semiring R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) : IsLinearIndepRows C 0 := by
  intro dv hdv
  rw [Finset.sum_eq_zero_iff] at hdv
  have h0 : ∀ j, dv j ≤ m := fun j ↦ by simp [hdv j (Finset.mem_univ j)]
  refine ⟨h0, ?_⟩
  have : IsEmpty ((j : Fin s) × Fin (dv j)) := ⟨fun p ↦ by
    have hp := hdv p.1 (Finset.mem_univ p.1)
    exact Nat.not_lt_zero _ (by omega : p.2.val < 0)⟩
  exact linearIndependent_empty_type

/-- If `1 ≤ s`, then `IsLinearIndepRows C d` implies `d ≤ m`. -/
lemma IsLinearIndepRows.le_dim {m s : ℕ} {R : Type*} [Semiring R]
    {C : Fin s → Matrix (Fin m) (Fin m) R} {d : ℕ} (hs : 1 ≤ s)
    (h : IsLinearIndepRows C d) : d ≤ m := by
  classical
  let j₀ : Fin s := ⟨0, hs⟩
  let dv : Fin s → ℕ := fun j ↦ if j = j₀ then d else 0
  have hsum : ∑ j : Fin s, dv j = d := by simp [dv]
  obtain ⟨hdv, _⟩ := h dv hsum
  simpa [dv] using hdv j₀

/-- Downward monotonicity of `IsLinearIndepRows` for `1 ≤ s`. -/
theorem IsLinearIndepRows.mono {m s : ℕ} {R : Type*} [Semiring R]
    {C : Fin s → Matrix (Fin m) (Fin m) R} {d₀ d₁ : ℕ} (hs : 1 ≤ s) (hd : d₀ ≤ d₁)
    (h : IsLinearIndepRows C d₁) : IsLinearIndepRows C d₀ := by
  classical
  intro dv₀ hdv₀
  let j₀ : Fin s := ⟨0, hs⟩
  let dv₁ : Fin s → ℕ := Function.update dv₀ j₀ (dv₀ j₀ + (d₁ - d₀))
  have hdv₁_sum : ∑ j : Fin s, dv₁ j = d₁ := by
    rw [sum_update_add, hdv₀]
    omega
  obtain ⟨hdv₁, hli₁⟩ := h dv₁ hdv₁_sum
  have hle : ∀ j, dv₀ j ≤ dv₁ j := fun j ↦ by
    rcases eq_or_ne j j₀ with rfl | hj
    · simp [dv₁]
    · simp [dv₁, Function.update_of_ne hj]
  refine ⟨fun j ↦ le_trans (hle j) (hdv₁ j), ?_⟩
  let f : ((j : Fin s) × Fin (dv₀ j)) → ((j : Fin s) × Fin (dv₁ j)) :=
    fun p ↦ ⟨p.1, ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hle p.1)⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
    have hj : j₁ = j₂ := congrArg Sigma.fst heq
    subst hj
    have hi : i₁.val = i₂.val := by simpa [f] using congrArg (fun p ↦ p.2.val) heq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
  exact hli₁.comp f hf_inj

/-- Niederreiter's linear independence parameter `d(C) ≤ m`: the largest `d ≤ m` satisfying
`IsLinearIndepRows C d`. -/
noncomputable def linearIndepParam {m s : ℕ} {R : Type*} [Semiring R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) : ℕ :=
  sSup {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d}

/-- Definitional unfolding of `linearIndepParam`. -/
lemma linearIndepParam_def {m s : ℕ} {R : Type*} [Semiring R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) :
    linearIndepParam C = sSup {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d} := rfl

/-- The linear independence parameter never exceeds `m`. -/
lemma linearIndepParam_le {m s : ℕ} {R : Type*} [Semiring R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) : linearIndepParam C ≤ m := by
  have hne : {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d}.Nonempty :=
    ⟨0, Nat.zero_le m, isLinearIndepRows_zero C⟩
  have hbdd : BddAbove {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d} := ⟨m, fun _ h ↦ h.1⟩
  exact (Nat.sSup_mem hne hbdd).1

/-- For `1 ≤ s`, `IsLinearIndepRows C d` holds if and only if `d ≤ linearIndepParam C`. -/
theorem isLinearIndepRows_iff_le_linearIndepParam {m s : ℕ} {R : Type*} [Semiring R]
    (hs : 1 ≤ s) (C : Fin s → Matrix (Fin m) (Fin m) R) (d : ℕ) :
    IsLinearIndepRows C d ↔ d ≤ linearIndepParam C := by
  have hne : {k : ℕ | k ≤ m ∧ IsLinearIndepRows C k}.Nonempty :=
    ⟨0, Nat.zero_le m, isLinearIndepRows_zero C⟩
  have hbdd : BddAbove {k : ℕ | k ≤ m ∧ IsLinearIndepRows C k} := ⟨m, fun _ h ↦ h.1⟩
  constructor
  · intro h
    exact le_csSup hbdd ⟨h.le_dim hs, h⟩
  · intro hd
    exact (Nat.sSup_mem hne hbdd).2.mono hs hd

/-- Coordinate projection of a generating matrix tuple `C` onto `u : Finset (Fin s)`. -/
def projMatrices {m s : ℕ} {R : Type*} (C : Fin s → Matrix (Fin m) (Fin m) R)
    (u : Finset (Fin s)) : Fin u.card → Matrix (Fin m) (Fin m) R :=
  fun i ↦ C (u.orderEmbOfFin rfl i)

/-- Definitional unfolding of `projMatrices`. -/
lemma projMatrices_def {m s : ℕ} {R : Type*} (C : Fin s → Matrix (Fin m) (Fin m) R)
    (u : Finset (Fin s)) :
    projMatrices C u = fun i ↦ C (u.orderEmbOfFin rfl i) := rfl

/-- Evaluation of `projMatrices` at coordinate `i`. -/
@[simp, grind =]
lemma projMatrices_apply {m s : ℕ} {R : Type*} (C : Fin s → Matrix (Fin m) (Fin m) R)
    (u : Finset (Fin s)) (i : Fin u.card) :
    projMatrices C u i = C (u.orderEmbOfFin rfl i) := rfl

/-- Projecting a digital net commutes with projecting its generating matrices. -/
lemma digitalNetPoint_projMatrices {b m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) (u : Finset (Fin s)) :
    projPoints (digitalNetPoint b m s C) u = digitalNetPoint b m u.card (projMatrices C u) := by
  ext k i
  simp [projPoints_apply, digitalNetPoint_apply, projMatrices_apply]

/-! ### 5. Niederreiter equivalence and derived sequence submatrix theorem -/

private lemma card_filter_digitVec_eq {b m : ℕ} [NeZero b] (hb : 1 < b)
    (P : (Fin m → ZMod b) → Prop) [DecidablePred P]
    [DecidablePred fun k : Fin (b ^ m) ↦ P (digitVec b m k.val)] :
    (Finset.univ.filter fun k : Fin (b ^ m) ↦ P (digitVec b m k.val)).card =
      (Finset.univ.filter P).card := by
  let e := digitVecEquiv b m hb
  refine Finset.card_bij (fun k _ ↦ e k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [e] using hk
  · intro k₁ _ k₂ _ h; exact e.injective h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨e.symm v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
    have he : digitVec b m (e.symm v).val = v := e.apply_symm_apply v
    rw [he]; exact hv

private lemma card_filter_mulVec_eq {b m : ℕ} [Fact b.Prime] {I : Type*} [Fintype I]
    {M : Matrix I (Fin m) (ZMod b)} (hsurj : M.mulVec.Surjective)
    (hcard : Fintype.card I ≤ m) (y : I → ZMod b) :
    (Finset.univ.filter fun v : Fin m → ZMod b ↦ M.mulVec v = y).card =
      b ^ (m - Fintype.card I) := by
  classical
  let : DecidableEq I := Classical.decEq I
  obtain ⟨v₀, hv₀⟩ := hsurj y
  let L : (Fin m → ZMod b) →ₗ[ZMod b] (I → ZMod b) := M.mulVecLin
  have hbij : (Finset.univ.filter fun v : Fin m → ZMod b ↦ M.mulVec v = y).card =
      (Finset.univ.filter fun w : Fin m → ZMod b ↦ M.mulVec w = 0).card := by
    refine Finset.card_bij (fun v _ ↦ v - v₀) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Matrix.mulVec_sub, hv, hv₀, sub_self]
    · intro v₁ _ v₂ _ h
      exact sub_left_inj.1 h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨w + v₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right w v₀⟩
      rw [Matrix.mulVec_add, hw, hv₀, zero_add]
  have hker_card : (Finset.univ.filter fun w : Fin m → ZMod b ↦ M.mulVec w = 0).card =
      Fintype.card (LinearMap.ker L) := by
    rw [Fintype.card_subtype]
    congr 1; ext w
    simp [L, LinearMap.mem_ker]
  have hrange_top : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hfin_dom : Module.finrank (ZMod b) (Fin m → ZMod b) = m := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hfin_ran : Module.finrank (ZMod b) (LinearMap.range L) = Fintype.card I := by
    rw [hrange_top, finrank_top, Module.finrank_pi]
  have hfin_ker : Module.finrank (ZMod b) (LinearMap.ker L) = m - Fintype.card I := by omega
  rw [hbij, hker_card, Module.card_eq_pow_finrank (K := ZMod b), ZMod.card, hfin_ker]

private lemma linearIndependent_rows_of_mulVec_surjective {b m : ℕ} [Fact b.Prime]
    {I : Type*} [Finite I] {M : Matrix I (Fin m) (ZMod b)} (hsurj : M.mulVec.Surjective) :
    LinearIndependent (ZMod b) M.row := by
  classical
  have := Fintype.ofFinite I
  rw [Fintype.linearIndependent_iff]
  intro c hc p₀
  obtain ⟨v, hv⟩ := hsurj (Pi.single p₀ (1 : ZMod b))
  have hdot : ∑ p : I, c p * (M.mulVec v p) = 0 := by
    calc ∑ p : I, c p * (M.mulVec v p)
        = ∑ p : I, c p * ∑ r : Fin m, M p r * v r := by
          simp [Matrix.mulVec_apply, dotProduct]
      _ = ∑ p : I, ∑ r : Fin m, c p * M p r * v r := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin m, (∑ p : I, c p * M p r) * v r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ r : Fin m, ((∑ p : I, c p • M.row p) r) * v r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [Finset.sum_apply, Matrix.row_apply, smul_eq_mul]
      _ = 0 := by rw [hc]; simp
  rw [hv] at hdot
  simpa [Pi.single_apply] using hdot

private lemma mem_elemInterval_digitalNetPoint_iff {b m s : ℕ} [hp : Fact b.Prime]
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) {a d : Fin s → ℕ}
    (ha : ∀ j, a j < b ^ d j) (hd_le : ∀ j, d j ≤ m) (k : Fin (b ^ m)) :
    digitalNetPoint b m s C k ∈ elemInterval b s a d ↔
      Matrix.mulVec (Matrix.of fun (p : (j : Fin s) × Fin (d j)) (r : Fin m) ↦
        C p.1 ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hd_le p.1)⟩ r) (digitVec b m k.val) =
      fun p : (j : Fin s) × Fin (d j) ↦ (digit b (a p.1) (d p.1 - 1 - p.2.val) : ZMod b) := by
  have : NeZero b := ⟨hp.out.ne_zero⟩
  rw [mem_elemInterval_iff_realDigit hp.out.one_lt ha (digitalNetPoint_mem_halfOpenUnitCube C k)]
  constructor
  · intro h
    ext p
    have hp_lt : p.2.val < m := Nat.lt_of_lt_of_le p.2.isLt (hd_le p.1)
    have hdig := h p.1 p.2
    rw [digitalNetPoint_apply, realDigit_digitalNetCoord hp.out.one_lt,
      dite_eq_left hp_lt] at hdig
    have hz : ((C p.1).mulVec (digitVec b m k.val) ⟨p.2.val, hp_lt⟩).val =
        ((digit b (a p.1) (d p.1 - 1 - p.2.val) : ZMod b)).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt hp.out.pos _ _)]
      exact hdig
    have heq := ZMod.val_injective b hz
    simpa [Matrix.mulVec_apply, dotProduct] using heq
  · intro h j r
    have hr_lt : r.val < m := Nat.lt_of_lt_of_le r.isLt (hd_le j)
    have heq := congr_fun h ⟨j, r⟩
    simp only [Matrix.mulVec_apply, dotProduct] at heq
    rw [digitalNetPoint_apply, realDigit_digitalNetCoord hp.out.one_lt, dite_eq_left hr_lt]
    have hz := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt hp.out.pos _ _)] at hz
    simpa [Matrix.mulVec_apply, dotProduct] using hz

/-- Niederreiter's equivalence: over a prime field `ZMod b` (`[Fact b.Prime]`), with `1 ≤ s` and
`t ≤ m`, the digital net generated by `C` is a `(t, m, s)`-net if and only if
`m - t ≤ linearIndepParam C`. -/
theorem isTMSNet_digitalNetPoint_iff {b t m s : ℕ} [hp : Fact b.Prime] (hs : 1 ≤ s)
    (ht : t ≤ m) (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) :
    IsTMSNet b t m s (digitalNetPoint b m s C) ↔ m - t ≤ linearIndepParam C := by
  classical
  have : NeZero b := ⟨hp.out.ne_zero⟩
  constructor
  · intro hnet
    rw [← isLinearIndepRows_iff_le_linearIndepParam hs]
    intro d hd
    have hd_le : ∀ j, d j ≤ m := fun j ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
        (hd.symm ▸ Nat.sub_le m t)
    refine ⟨hd_le, ?_⟩
    let I := (j : Fin s) × Fin (d j)
    let M : Matrix I (Fin m) (ZMod b) :=
      Matrix.of fun p r ↦ C p.1 ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hd_le p.1)⟩ r
    have hcard : Fintype.card I = m - t := by simp [I, Fintype.card_sigma, hd]
    have ha0 : ∀ j, ((0 : Fin s → ℕ) j) < b ^ d j := fun j ↦ pow_pos hp.out.pos _
    have hcnt := hnet.pointCount_elemInterval ha0 hd
    have heq_f : Finset.univ.filter (fun k : Fin (b ^ m) ↦
        digitalNetPoint b m s C k ∈ elemInterval b s (0 : Fin s → ℕ) d) =
        Finset.univ.filter (fun k : Fin (b ^ m) ↦ M.mulVec (digitVec b m k.val) = 0) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hm := mem_elemInterval_digitalNetPoint_iff C ha0 hd_le k
      have hzero : (fun p : I ↦ (digit b ((0 : Fin s → ℕ) p.1) (d p.1 - 1 - p.2.val) : ZMod b)) =
          0 := by ext p; simp
      rw [hzero] at hm
      exact hm
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, heq_f,
      card_filter_digitVec_eq hp.out.one_lt (fun v ↦ M.mulVec v = 0)] at hcnt
    let L : (Fin m → ZMod b) →ₗ[ZMod b] (I → ZMod b) := M.mulVecLin
    have hker_pow : b ^ Module.finrank (ZMod b) (LinearMap.ker L) = b ^ t := by
      have hk1 : (Finset.univ.filter fun v : Fin m → ZMod b ↦ M.mulVec v = 0).card =
          Fintype.card (LinearMap.ker L) := by
        rw [Fintype.card_subtype]
        congr 1; ext v
        simp [L, LinearMap.mem_ker]
      rw [← hcnt, hk1, Module.card_eq_pow_finrank (K := ZMod b), ZMod.card]
    have hfin_ker : Module.finrank (ZMod b) (LinearMap.ker L) = t :=
      Nat.pow_right_injective hp.out.one_lt hker_pow
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hfin_dom : Module.finrank (ZMod b) (Fin m → ZMod b) = m := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hfin_ran : Module.finrank (ZMod b) (LinearMap.range L) =
        Module.finrank (ZMod b) (I → ZMod b) := by
      rw [Module.finrank_pi, hcard]; omega
    exact linearIndependent_rows_of_mulVec_surjective
      (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq hfin_ran))
  · intro hle
    have hlin : IsLinearIndepRows C (m - t) :=
      (isLinearIndepRows_iff_le_linearIndepParam hs C (m - t)).2 hle
    refine ⟨hs, ht, digitalNetPoint_mem_halfOpenUnitCube C, fun a d ha hd ↦ ?_⟩
    obtain ⟨hd_le, hli⟩ := hlin d hd
    let I := (j : Fin s) × Fin (d j)
    let M : Matrix I (Fin m) (ZMod b) :=
      Matrix.of fun p r ↦ C p.1 ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hd_le p.1)⟩ r
    let y : I → ZMod b := fun p ↦ (digit b (a p.1) (d p.1 - 1 - p.2.val) : ZMod b)
    have hcard : Fintype.card I = m - t := by simp [I, Fintype.card_sigma, hd]
    have heq_f : Finset.univ.filter (fun k : Fin (b ^ m) ↦
        digitalNetPoint b m s C k ∈ elemInterval b s a d) =
        Finset.univ.filter (fun k : Fin (b ^ m) ↦ M.mulVec (digitVec b m k.val) = y) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_elemInterval_digitalNetPoint_iff C ha hd_le k
    have hsurj : M.mulVec.Surjective := hli.mulVec_surjective
    have hcard_le : Fintype.card I ≤ m := by rw [hcard]; omega
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, heq_f,
      card_filter_digitVec_eq hp.out.one_lt (fun v ↦ M.mulVec v = y),
      card_filter_mulVec_eq hsurj hcard_le, hcard, show m - (m - t) = t by omega]

/-- Exact formula `minQualityParam = m - linearIndepParam C` for a digital net over `ZMod b`
(`[Fact b.Prime]`, `1 ≤ s`). -/
theorem minQualityParam_digitalNetPoint {b m s : ℕ} [Fact b.Prime] (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) :
    minQualityParam b m s (digitalNetPoint b m s C) = m - linearIndepParam C := by
  have hle_m : linearIndepParam C ≤ m := linearIndepParam_le C
  have hnet : IsTMSNet b (m - linearIndepParam C) m s (digitalNetPoint b m s C) :=
    (isTMSNet_digitalNetPoint_iff hs (Nat.sub_le m _) C).2 (by omega)
  have h1 : minQualityParam b m s (digitalNetPoint b m s C) ≤ m - linearIndepParam C :=
    minQualityParam_le hnet
  have ht₀ : IsTMSNet b (minQualityParam b m s (digitalNetPoint b m s C)) m s
      (digitalNetPoint b m s C) :=
    isTMSNet_minQualityParam hs (digitalNetPoint_mem_halfOpenUnitCube C)
  have h2 : m - minQualityParam b m s (digitalNetPoint b m s C) ≤ linearIndepParam C :=
    (isTMSNet_digitalNetPoint_iff hs ht₀.le C).1 ht₀
  omega

/-- Strict `(t, m, s)`-net characterization for a digital net over `ZMod b` (`[Fact b.Prime]`,
`1 ≤ s`). -/
theorem isStrictTMSNet_digitalNetPoint_iff {b t m s : ℕ} [hp : Fact b.Prime] (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) :
    IsStrictTMSNet b t m s (digitalNetPoint b m s C) ↔ t ≤ m ∧ linearIndepParam C = m - t := by
  rw [isStrictTMSNet_iff_minQualityParam_eq hp.out.one_lt hs
    (digitalNetPoint_mem_halfOpenUnitCube C), minQualityParam_digitalNetPoint hs C]
  have hle : linearIndepParam C ≤ m := linearIndepParam_le C
  omega

/-- Every `m × m` leading submatrix family (`m ≥ t`) of a digital `(t, s)`-sequence defines a
digital `(t, m, s)`-net. -/
theorem isTMSNet_subMatrix_of_isDigitalTSSequence {b t m s : ℕ} [hp : Fact b.Prime]
    (hm : t ≤ m) {C : Fin s → ℕ → ℕ → ZMod b} (hC : IsDigitalTSSequence b t s C) :
    IsTMSNet b t m s (digitalNetPoint b m s (fun j ↦ subMatrix (C j) m)) := by
  classical
  have : NeZero b := ⟨hp.out.ne_zero⟩
  have hnet_seq : IsTMSNet b t m s (fun r : Fin (b ^ m) ↦ digitalSeqPoint b s C r.val) :=
    hC.2.isTMSNet hm
  refine ⟨hC.2.one_le_dim, hm, digitalNetPoint_mem_halfOpenUnitCube _, fun a d ha hd ↦ ?_⟩
  have hd_le : ∀ j, d j ≤ m := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (hd.symm ▸ Nat.sub_le m t)
  have hmem_iff : ∀ k : Fin (b ^ m),
      digitalNetPoint b m s (fun j ↦ subMatrix (C j) m) k ∈ elemInterval b s a d ↔
        digitalSeqPoint b s C k.val ∈ elemInterval b s a d := by
    intro k
    rw [mem_elemInterval_iff_realDigit hp.out.one_lt ha (digitalNetPoint_mem_halfOpenUnitCube _ k),
      mem_elemInterval_iff_realDigit hp.out.one_lt ha
        (digitalSeqPoint_mem_halfOpenUnitCube hp.out.one_lt C hC.1 k.val)]
    refine forall_congr' fun j ↦ forall_congr' fun r ↦ ?_
    have hr_lt : r.val < m := Nat.lt_of_lt_of_le r.isLt (hd_le j)
    have hdig_eq : ((subMatrix (C j) m).mulVec (digitVec b m k.val) ⟨r.val, hr_lt⟩) =
        digitalSeqDigit b (C j) k.val r.val := by
      rw [Matrix.mulVec_apply, dotProduct,
        digitalSeqDigit_eq_sum_range hp.out.one_lt (C j) k.isLt, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [subMatrix_apply, digitVec_apply]
    rw [digitalNetPoint_apply, realDigit_digitalNetCoord hp.out.one_lt, dite_eq_left hr_lt,
      digitalSeqPoint_apply, realDigit_digitalSeqCoord hp.out.one_lt _ _ (hC.1 j k.val), hdig_eq]
  have hfilter : Finset.univ.filter (fun k : Fin (b ^ m) ↦
      digitalNetPoint b m s (fun j ↦ subMatrix (C j) m) k ∈ elemInterval b s a d) =
      Finset.univ.filter (fun k : Fin (b ^ m) ↦
        digitalSeqPoint b s C k.val ∈ elemInterval b s a d) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem_iff k
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilter,
    ← NumberTheory.Discrepancy.pointCount_eq_card_filter]
  exact hnet_seq.pointCount_elemInterval ha hd

/-- For every `m ≥ t`, the `m × m` leading submatrices of a digital `(t, s)`-sequence over
`ZMod b` (`[Fact b.Prime]`) satisfy `m - t ≤ linearIndepParam`. -/
theorem le_linearIndepParam_subMatrix_of_isDigitalTSSequence {b t m s : ℕ} [Fact b.Prime]
    (hm : t ≤ m) {C : Fin s → ℕ → ℕ → ZMod b} (hC : IsDigitalTSSequence b t s C) :
    m - t ≤ linearIndepParam (fun j ↦ subMatrix (C j) m) :=
  (isTMSNet_digitalNetPoint_iff hC.2.one_le_dim hm _).1
    (isTMSNet_subMatrix_of_isDigitalTSSequence hm hC)

/-! ### 6. Non-vacuity and negative witnesses over `ZMod 2` -/

/-- Canonical 2D digital `(0, 2, 2)`-net generator matrices over `ZMod 2`: the identity matrix
and the `2 × 2` anti-diagonal matrix. -/
def digitalNetZMod2WitnessMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | ⟨0, _⟩ => Matrix.of fun i r ↦ if i = r then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun i r ↦ if i.val + r.val = 1 then 1 else 0

private lemma sum_fin_eq_zero {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 0)
    (f : Fin n → α) : ∑ i : Fin n, f i = 0 := by
  subst hn; simp

private lemma sum_fin_eq_one {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1)
    (f : Fin n → α) : ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by
  subst hn; simp

private lemma sum_fin_eq_two {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2)
    (f : Fin n → α) : ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

/-- Positive witness: `digitalNetZMod2WitnessMatrices` has linear independence parameter `2` and
generates a strict `(0, 2, 2)`-net in base `2`. -/
theorem digitalNet_zmod2_strictWitness :
    IsStrictTMSNet 2 0 2 2 (digitalNetPoint 2 2 2 digitalNetZMod2WitnessMatrices) ∧
      linearIndepParam digitalNetZMod2WitnessMatrices = 2 := by
  have hlin : IsLinearIndepRows digitalNetZMod2WitnessMatrices 2 := by
    intro dv hdv
    rw [Fin.sum_univ_two] at hdv
    have hd_le : ∀ j, dv j ≤ 2 := fun j ↦ by fin_cases j <;> dsimp <;> omega
    refine ⟨hd_le, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    rw [Fintype.sum_sigma, Fin.sum_univ_two] at hc
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Pi.zero_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      at h0 h1
    rcases p with ⟨j, i⟩
    have hdv0 : dv 0 = 0 ∨ dv 0 = 1 ∨ dv 0 = 2 := by omega
    rcases hdv0 with h20 | h20 | h20
    · have h21 : dv 1 = 2 := by omega
      rw [sum_fin_eq_zero h20, sum_fin_eq_two h21, zero_add] at h0 h1
      simp only [digitalNetZMod2WitnessMatrices, Matrix.of_apply] at h0 h1
      fin_cases j
      · have hi_lt := i.isLt; dsimp at hi_lt; omega
      · have hi_lt : i.val < 2 := by have := i.isLt; dsimp at this; omega
        rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
        · have hgoal : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hgoal]; simpa using h1
        · have hgoal : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hgoal]; simpa using h0
    · have h21 : dv 1 = 1 := by omega
      rw [sum_fin_eq_one h20, sum_fin_eq_one h21] at h0 h1
      simp only [digitalNetZMod2WitnessMatrices, Matrix.of_apply] at h0 h1
      rcases (by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl] : j = 0 ∨ j = 1)
        with rfl | rfl
      · have hi_lt : i.val < 1 := by have := i.isLt; omega
        have hgoal : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hgoal]; simpa using h0
      · have hi_lt : i.val < 1 := by have := i.isLt; omega
        have hgoal : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hgoal]; simpa using h1
    · have h21 : dv 1 = 0 := by omega
      rw [sum_fin_eq_two h20, sum_fin_eq_zero h21, add_zero] at h0 h1
      simp only [digitalNetZMod2WitnessMatrices, Matrix.of_apply] at h0 h1
      fin_cases j
      · have hi_lt : i.val < 2 := by have := i.isLt; dsimp at this; omega
        rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
        · have hgoal : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hgoal]; simpa using h0
        · have hgoal : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hgoal]; simpa using h1
      · have hi_lt := i.isLt; dsimp at hi_lt; omega
  have hparam : linearIndepParam digitalNetZMod2WitnessMatrices = 2 :=
    le_antisymm (linearIndepParam_le _)
      ((isLinearIndepRows_iff_le_linearIndepParam (by omega) _ 2).1 hlin)
  refine ⟨(isStrictTMSNet_digitalNetPoint_iff (by omega) _).2 ⟨by omega, by omega⟩, hparam⟩

/-- Negative witness: the zero generating matrices on `m = 2`, `s = 2` over `ZMod 2` have
`linearIndepParam = 0` and fail to form a `(1, 2, 2)`-net in base `2`. -/
theorem digitalNet_zmod2_zero_not_isTMSNet :
    linearIndepParam (0 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 ∧
      ¬ IsTMSNet 2 1 2 2
        (digitalNetPoint 2 2 2 (0 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  have hzero : linearIndepParam (0 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ linearIndepParam (0 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)) := by omega
    have hlin := (isLinearIndepRows_iff_le_linearIndepParam (by omega)
      (0 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)) 1).2 hge1
    let dv : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 0
    obtain ⟨hdv, hli⟩ := hlin dv (by simp [dv])
    have hne0 := hli.ne_zero ⟨0, ⟨0, by simp [dv]⟩⟩
    exact hne0 rfl
  refine ⟨hzero, fun hnet ↦ ?_⟩
  have hle := (isTMSNet_digitalNetPoint_iff (by omega) (by omega : 1 ≤ 2)
    (0 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2))).1 hnet
  omega

end QMC
