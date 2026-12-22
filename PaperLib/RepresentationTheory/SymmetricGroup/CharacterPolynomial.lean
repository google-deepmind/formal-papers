module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Binomial
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RingTheory.Polynomial.Binomial.Basis

/-!
# Cycle-Counting Functions and Macdonald's Character and Dimension Polynomials

This module develops part multiplicities on Young diagrams, permutation cycle-counting functions and
cycle-type Young diagrams on arbitrary finite types, the falling-factorial multivariate binomial
polynomial realization and evaluation functionals on character polynomials (`YoungDiagram →₀ ℚ`),
and Macdonald's universal character polynomial `TauCeti.macdonaldCharPoly` and univariate
irreducible dimension polynomial `TauCeti.macdonaldDimPoly`.

## Main declarations

* `YoungDiagram.partMultiplicity`, `YoungDiagram.ext_partMultiplicity_iff`,
  `YoungDiagram.sum_Icc_mul_partMultiplicity`: part multiplicities of nonzero rows of a Young
  diagram, extensionality by part multiplicities, and weighted part-sum identity.
* `Equiv.Perm.cycleCount`, `Equiv.Perm.cycleDiagram`, `Equiv.Perm.partMultiplicity_cycleDiagram`,
  `Equiv.Perm.sum_Icc_mul_cycleCount`, `Equiv.Perm.cycleCount_conj`, `Equiv.Perm.cycleDiagram_conj`:
  permutation cycle-counting functions (recording fixed points at `i = 1`), cycle-type Young
  diagrams, and conjugation and identity specializations.
* `YoungDiagram.mvBinomPoly`, `YoungDiagram.diagramChoose`, `TauCeti.charPolyRealize`,
  `TauCeti.charPolyEvalDiagram`, `TauCeti.charPolyEvalPerm`, `TauCeti.charPolyWeightedDeg`:
  multivariate binomial polynomials, rational diagram binomial coefficients, polynomial realization,
  diagram and permutation evaluations, and weighted degree on `YoungDiagram →₀ ℚ`.
* `YoungDiagram.diagramsOfCard`, `YoungDiagram.diagramsOfCardLE`,
  `YoungDiagram.verticalStripSubdiagramsOfCard`, `TauCeti.macdonaldTransitionCoeff`,
  `TauCeti.macdonaldCharPoly`, `TauCeti.macdonaldDimPoly`: Macdonald's transition coefficients,
  universal character polynomial, and univariate irreducible dimension polynomial.
* `TauCeti.macdonaldTransitionCoeff_ones_card`, `TauCeti.charPolyWeightedDeg_macdonaldCharPoly`,
  `TauCeti.macdonaldCharPoly_ones_one`, `TauCeti.charPolyEvalPerm_macdonaldCharPoly_one`,
  `TauCeti.degree_macdonaldDimPoly`, `TauCeti.leadingCoeff_macdonaldDimPoly`: Specht-dimension
  top-degree value, exact weighted degree, single-box character polynomial formula, identity
  specialization, and exact degree and positive leading coefficient of `macdonaldDimPoly`.
-/

public section

attribute [local instance] BinomialRing.toHasUniqueDiv

namespace YoungDiagram

/-- Constructive decidable equality on `YoungDiagram` via extensionality of finite cell sets. -/
instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram := fun μ ν ↦
  decidable_of_iff (μ.cells = ν.cells) YoungDiagram.ext_iff.symm

/-- Constructive decidability of `YoungDiagram.IsVerticalStrip` by checking rows below
`max (μ.colLen 0) (ν.colLen 0)`. -/
instance instDecidableIsVerticalStrip (μ ν : YoungDiagram) : Decidable (IsVerticalStrip μ ν) :=
  decidable_of_iff
    (∀ i < max (μ.colLen 0) (ν.colLen 0), ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1)
    (by
      rw [isVerticalStrip_iff]
      refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
      by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
      · exact h i hi
      · rw [not_lt, max_le_iff] at hi
        rw [rowLen_eq_zero_iff.mpr hi.1, rowLen_eq_zero_iff.mpr hi.2]
        omega)

/-! ### Part Multiplicities and Binomial Evaluations on Young Diagrams -/

/-- The part multiplicity `m_i(ρ)` of `i` in a Young diagram `ρ`: the number of nonzero rows of `ρ`
whose length equals `i`. -/
def partMultiplicity (ρ : YoungDiagram) (i : ℕ) : ℕ :=
  ρ.rowLens.count i

/-- Unfolding identity for `YoungDiagram.partMultiplicity`. -/
theorem partMultiplicity_def (ρ : YoungDiagram) (i : ℕ) :
    ρ.partMultiplicity i = ρ.rowLens.count i := (rfl)

/-- Every nonzero row of `ρ` has positive length, so `0` has part multiplicity `0`. -/
@[simp, grind =]
theorem partMultiplicity_zero (ρ : YoungDiagram) : ρ.partMultiplicity 0 = 0 := by
  rw [partMultiplicity_def, List.count_eq_zero]
  exact fun h ↦ (ρ.pos_of_mem_rowLens 0 h).ne' rfl

/-- Any length `i` strictly exceeding the top row length `ρ.rowLen 0` has part multiplicity `0`. -/
theorem partMultiplicity_eq_zero_of_rowLen_lt {ρ : YoungDiagram} {i : ℕ} (hi : ρ.rowLen 0 < i) :
    ρ.partMultiplicity i = 0 := by
  rw [partMultiplicity_def, List.count_eq_zero, rowLens, List.mem_map]
  rintro ⟨j, -, rfl⟩
  exact hi.not_ge (ρ.rowLen_anti 0 j (Nat.zero_le j))

/-- Two Young diagrams are equal if and only if they have the same part multiplicities for all
`i : ℕ`. -/
theorem ext_partMultiplicity_iff {ρ ν : YoungDiagram} :
    ρ = ν ↔ ∀ i, ρ.partMultiplicity i = ν.partMultiplicity i := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    have hmul : (ρ.rowLens : Multiset ℕ) = (ν.rowLens : Multiset ℕ) := by
      ext i
      simpa only [Multiset.coe_count, ← partMultiplicity_def] using h i
    have hlist : ρ.rowLens = ν.rowLens := by
      rw [← sort_coe_rowLens ρ, ← sort_coe_rowLens ν, hmul]
    rw [← ofRowLens_to_rowLens_eq_self (μ := ρ), ← ofRowLens_to_rowLens_eq_self (μ := ν)]
    simp only [hlist]

/-- Grouping the nonzero row lengths of `ρ` by part size `i ∈ {1, …, N}` for `N ≥ ρ.rowLen 0`
recovers the size `ρ.card`. -/
theorem sum_Icc_mul_partMultiplicity {ρ : YoungDiagram} {N : ℕ} (hN : ρ.rowLen 0 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, i * ρ.partMultiplicity i = ρ.card := by
  have hsub : ρ.rowLens.toFinset ⊆ Finset.Icc 1 N := by
    intro i hi
    rw [List.mem_toFinset] at hi
    have hpos : 0 < i := ρ.pos_of_mem_rowLens i hi
    rw [rowLens, List.mem_map] at hi
    obtain ⟨j, -, rfl⟩ := hi
    exact Finset.mem_Icc.mpr ⟨hpos, (ρ.rowLen_anti 0 j (Nat.zero_le j)).trans hN⟩
  calc
    ∑ i ∈ Finset.Icc 1 N, i * ρ.partMultiplicity i
      = ∑ i ∈ Finset.Icc 1 N, ρ.rowLens.count i • i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [partMultiplicity_def, smul_eq_mul, mul_comm]
    _ = ρ.rowLens.sum := (Finset.sum_list_count_of_subset ρ.rowLens (Finset.Icc 1 N) hsub).symm
    _ = ρ.card := sum_rowLens_eq_card ρ

/-- Every part multiplicity of the empty Young diagram `⊥` is `0`. -/
@[simp, grind =]
theorem partMultiplicity_bot (i : ℕ) : (⊥ : YoungDiagram).partMultiplicity i = 0 := by
  rw [partMultiplicity_def, List.count_eq_zero, rowLens, colLen_bot, List.range_zero, List.map_nil]
  exact List.not_mem_nil

/-- The `i`-th part multiplicity of `ofPartition p` equals the multiplicity of `i` in `p.parts`. -/
@[simp, grind =]
theorem partMultiplicity_ofPartition {n : ℕ} (p : n.Partition) (i : ℕ) :
    (ofPartition p).partMultiplicity i = p.parts.count i := by
  rw [partMultiplicity_def, ← Multiset.coe_count, rowLens_ofPartition_eq_sort_parts,
    Multiset.sort_eq]

private theorem partMultiplicity_ofPartition_ones_one (n : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.ones n)).partMultiplicity 1 = n := by
  rw [partMultiplicity_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate_self]

private theorem partMultiplicity_ofPartition_ones_of_ne_one (n : ℕ) {i : ℕ} (hi : i ≠ 1) :
    (ofPartition (TauCeti.Nat.Partition.ones n)).partMultiplicity i = 0 := by
  rw [partMultiplicity_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate,
    ite_eq_right hi.symm]

private theorem eq_ofPartition_ones_iff (ρ : YoungDiagram) :
    ρ = ofPartition (TauCeti.Nat.Partition.ones ρ.card) ↔ ρ.rowLen 0 ≤ 1 := by
  refine ⟨fun h ↦ h ▸ rowLen_ofPartition_ones_le_one ρ.card 0, fun h ↦ ?_⟩
  rw [ext_partMultiplicity_iff]
  intro i
  rcases i with _ | _ | i
  · rw [partMultiplicity_zero, partMultiplicity_zero]
  · have hsum := sum_Icc_mul_partMultiplicity h
    rw [Finset.Icc_self, Finset.sum_singleton, one_mul] at hsum
    rw [hsum, partMultiplicity_ofPartition_ones_one]
  · rw [partMultiplicity_eq_zero_of_rowLen_lt (by omega),
      partMultiplicity_ofPartition_ones_of_ne_one _ (by omega)]

/-- The multivariate falling-factorial binomial polynomial `∏_{i=1}^{ρ_0} (X_i choose m_i(ρ))` in
`MvPolynomial ℕ ℚ` attached to a Young diagram `ρ`. -/
noncomputable def mvBinomPoly (ρ : YoungDiagram) : MvPolynomial ℕ ℚ :=
  ∏ i ∈ Finset.Icc 1 (ρ.rowLen 0), Ring.choose (MvPolynomial.X i) (ρ.partMultiplicity i)

/-- Unfolding identity for `YoungDiagram.mvBinomPoly`. -/
theorem mvBinomPoly_def (ρ : YoungDiagram) :
    ρ.mvBinomPoly =
      ∏ i ∈ Finset.Icc 1 (ρ.rowLen 0), Ring.choose (MvPolynomial.X i) (ρ.partMultiplicity i) :=
  (rfl)

/-- The multivariate binomial polynomial of the empty Young diagram `⊥` equals `1`. -/
@[simp, grind =]
theorem mvBinomPoly_bot : (⊥ : YoungDiagram).mvBinomPoly = 1 := by
  rw [mvBinomPoly_def, rowLen_bot, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty]

private theorem mvBinomPoly_ofPartition_ones_one :
    (ofPartition (TauCeti.Nat.Partition.ones 1)).mvBinomPoly = MvPolynomial.X 1 := by
  have hrow : (ofPartition (TauCeti.Nat.Partition.ones 1)).rowLen 0 = 1 := by
    have hle := rowLen_ofPartition_ones_le_one 1 0
    by_contra hne
    have h0 : (ofPartition (TauCeti.Nat.Partition.ones 1)).rowLen 0 = 0 := by omega
    have hs0 := sum_Icc_mul_partMultiplicity h0.le
    rw [card_ofPartition, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty] at hs0
    omega
  rw [mvBinomPoly_def, hrow, Finset.Icc_self, Finset.prod_singleton,
    partMultiplicity_ofPartition_ones_one, Ring.choose_one_right]

/-- The rational binomial evaluation `∏_{i=1}^{ρ_0} (m_i(ν) choose m_i(ρ))` of a Young diagram `ν`
against a Young diagram `ρ`. -/
def diagramChoose (ν ρ : YoungDiagram) : ℚ :=
  ∏ i ∈ Finset.Icc 1 (ρ.rowLen 0), ((ν.partMultiplicity i).choose (ρ.partMultiplicity i) : ℚ)

/-- Unfolding identity for `YoungDiagram.diagramChoose`. -/
theorem diagramChoose_def (ν ρ : YoungDiagram) :
    ν.diagramChoose ρ =
      ∏ i ∈ Finset.Icc 1 (ρ.rowLen 0),
        ((ν.partMultiplicity i).choose (ρ.partMultiplicity i) : ℚ) :=
  (rfl)

/-- Evaluating the binomial coefficient of a Young diagram `ρ` at itself yields `1`. -/
@[simp, grind =]
theorem diagramChoose_self (ρ : YoungDiagram) : ρ.diagramChoose ρ = 1 := by
  rw [diagramChoose_def]
  exact Finset.prod_eq_one fun i _ ↦ by simp

private theorem aeval_partMultiplicity_mvBinomPoly (ν ρ : YoungDiagram) :
    MvPolynomial.aeval (fun i ↦ (ν.partMultiplicity i : ℚ)) ρ.mvBinomPoly =
      ν.diagramChoose ρ := by
  rw [mvBinomPoly_def, diagramChoose_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Ring.map_choose, MvPolynomial.aeval_X, Ring.choose_natCast]

private theorem rowLen_zero_mem_rowLens {ρ : YoungDiagram} (h : 0 < ρ.rowLen 0) :
    ρ.rowLen 0 ∈ ρ.rowLens := by
  rw [rowLens, List.mem_map]
  exact ⟨0, List.mem_range.mpr (ρ.mem_iff_lt_colLen.mp (ρ.mem_iff_lt_rowLen.mpr h)), rfl⟩

private theorem diagramChoose_ofPartition_ones (n : ℕ) (ρ : YoungDiagram) :
    (ofPartition (TauCeti.Nat.Partition.ones n)).diagramChoose ρ =
      if ρ = ofPartition (TauCeti.Nat.Partition.ones ρ.card) then (n.choose ρ.card : ℚ) else 0 := by
  split_ifs with h
  · have hle : ρ.rowLen 0 ≤ 1 := (eq_ofPartition_ones_iff ρ).mp h
    have hcases : ρ.rowLen 0 = 0 ∨ ρ.rowLen 0 = 1 := by omega
    rcases hcases with h0 | h1
    · have hcard : ρ.card = 0 := by
        have hsum := sum_Icc_mul_partMultiplicity h0.le
        rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty] at hsum
        exact hsum.symm
      rw [diagramChoose_def, h0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty,
        hcard, Nat.choose_zero_right, Nat.cast_one]
    · rw [diagramChoose_def, h1, Finset.Icc_self, Finset.prod_singleton,
        partMultiplicity_ofPartition_ones_one]
      have hsum := sum_Icc_mul_partMultiplicity h1.le
      rw [Finset.Icc_self, Finset.sum_singleton, one_mul] at hsum
      rw [hsum]
  · have hgt : 1 < ρ.rowLen 0 := Nat.lt_of_not_ge (mt (eq_ofPartition_ones_iff ρ).mpr h)
    have hmult : 0 < ρ.partMultiplicity (ρ.rowLen 0) :=
      List.count_pos_iff.mpr (rowLen_zero_mem_rowLens (by omega))
    rw [diagramChoose_def]
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ?_
    rw [partMultiplicity_ofPartition_ones_of_ne_one n (by omega),
      Nat.choose_eq_zero_of_lt hmult, Nat.cast_zero]

/-! ### Finite Sets of Bounded-Size and Vertical-Strip Young Diagrams -/

/-- The finite set of all Young diagrams of size `k`. -/
noncomputable def diagramsOfCard (k : ℕ) : Finset YoungDiagram :=
  (Finset.univ : Finset k.Partition).image ofPartition

/-- Unfolding identity for `YoungDiagram.diagramsOfCard`. -/
theorem diagramsOfCard_def (k : ℕ) :
    diagramsOfCard k = (Finset.univ : Finset k.Partition).image ofPartition := (rfl)

/-- A Young diagram `ρ` belongs to `diagramsOfCard k` if and only if `ρ.card = k`. -/
@[simp, grind =]
theorem mem_diagramsOfCard {k : ℕ} {ρ : YoungDiagram} :
    ρ ∈ diagramsOfCard k ↔ ρ.card = k := by
  rw [diagramsOfCard_def, Finset.mem_image]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact card_ofPartition p
  · intro h
    exact ⟨ρ.toPartition h, Finset.mem_univ _, ofPartition_toPartition h⟩

/-- The finite set of all Young diagrams of size at most `k`. -/
noncomputable def diagramsOfCardLE (k : ℕ) : Finset YoungDiagram :=
  (Finset.range (k + 1)).biUnion diagramsOfCard

/-- Unfolding identity for `YoungDiagram.diagramsOfCardLE`. -/
theorem diagramsOfCardLE_def (k : ℕ) :
    diagramsOfCardLE k = (Finset.range (k + 1)).biUnion diagramsOfCard := (rfl)

/-- A Young diagram `ρ` belongs to `diagramsOfCardLE k` if and only if `ρ.card ≤ k`. -/
@[simp, grind =]
theorem mem_diagramsOfCardLE {k : ℕ} {ρ : YoungDiagram} :
    ρ ∈ diagramsOfCardLE k ↔ ρ.card ≤ k := by
  rw [diagramsOfCardLE_def, Finset.mem_biUnion]
  simp only [Finset.mem_range, mem_diagramsOfCard, Nat.lt_succ_iff]
  exact ⟨fun ⟨m, hm, hcard⟩ ↦ hcard ▸ hm, fun h ↦ ⟨ρ.card, h, rfl⟩⟩

/-- The finite set of subdiagrams `μ ≤ lam` of size `k` such that `lam / μ` is a vertical strip. -/
noncomputable def verticalStripSubdiagramsOfCard (lam : YoungDiagram) (k : ℕ) :
    Finset YoungDiagram :=
  (diagramsOfCard k).filter fun μ ↦ IsVerticalStrip lam μ

/-- Unfolding identity for `YoungDiagram.verticalStripSubdiagramsOfCard`. -/
theorem verticalStripSubdiagramsOfCard_def (lam : YoungDiagram) (k : ℕ) :
    verticalStripSubdiagramsOfCard lam k =
      (diagramsOfCard k).filter fun μ ↦ IsVerticalStrip lam μ :=
  (rfl)

/-- Membership in `verticalStripSubdiagramsOfCard lam k` characterizes vertical-strip subdiagrams
`μ ≤ lam` of cardinality `k`. -/
@[simp, grind =]
theorem mem_verticalStripSubdiagramsOfCard {lam μ : YoungDiagram} {k : ℕ} :
    μ ∈ verticalStripSubdiagramsOfCard lam k ↔ μ ≤ lam ∧ IsVerticalStrip lam μ ∧ μ.card = k := by
  rw [verticalStripSubdiagramsOfCard_def, Finset.mem_filter, mem_diagramsOfCard]
  exact ⟨fun ⟨hc, hv⟩ ↦ ⟨hv.le, hv, hc⟩, fun ⟨_, hv, hc⟩ ↦ ⟨hc, hv⟩⟩

private theorem isVerticalStrip_self (μ : YoungDiagram) : IsVerticalStrip μ μ := by
  rw [isVerticalStrip_iff]
  exact fun i ↦ ⟨le_rfl, Nat.le_succ _⟩

private theorem isVerticalStrip_bot_right_iff {μ : YoungDiagram} :
    IsVerticalStrip μ ⊥ ↔ μ.rowLen 0 ≤ 1 := by
  rw [isVerticalStrip_iff]
  refine ⟨fun h ↦ by simpa only [rowLen_bot, zero_add] using (h 0).2, fun h i ↦ ?_⟩
  rw [rowLen_bot, zero_add]
  exact ⟨Nat.zero_le _, (μ.rowLen_anti 0 i (Nat.zero_le i)).trans h⟩

private theorem verticalStripSubdiagramsOfCard_self (lam : YoungDiagram) :
    verticalStripSubdiagramsOfCard lam lam.card = {lam} := by
  ext μ
  rw [mem_verticalStripSubdiagramsOfCard, Finset.mem_singleton]
  refine ⟨fun h ↦ YoungDiagram.ext (Finset.eq_of_subset_of_card_le h.1 h.2.2.symm.le), ?_⟩
  rintro rfl
  exact ⟨le_rfl, isVerticalStrip_self μ, rfl⟩

private theorem diagramsOfCard_one :
    diagramsOfCard 1 = {ofPartition (TauCeti.Nat.Partition.ones 1)} := by
  ext μ
  rw [mem_diagramsOfCard, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ card_ofPartition _⟩
  have hle : μ.rowLen 0 ≤ 1 := by
    by_contra hgt
    have hle_sum : μ.rowLen 0 ≤ μ.rowLens.sum :=
      List.le_sum_of_mem (rowLen_zero_mem_rowLens (by omega))
    rw [sum_rowLens_eq_card, h] at hle_sum
    omega
  have heq := (eq_ofPartition_ones_iff μ).mpr hle
  rwa [h] at heq

end YoungDiagram

/-! ### Permutation Cycle-Counting Functions and Cycle-Type Diagrams -/

namespace Equiv.Perm

section CycleCounts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `i`-cycle counting function `X_i(σ)` of a permutation `σ` of a finite type `α`:
`0` at `i = 0`, the number of fixed points `|α| - |supp(σ)|` at `i = 1`, and the multiplicity of
`i` in `σ.cycleType` for `i ≥ 2`. -/
def cycleCount (σ : Equiv.Perm α) (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i = 1 then Fintype.card α - σ.supportFinset.card
  else σ.cycleType.count i

/-- Unfolding identity for `Equiv.Perm.cycleCount`. -/
theorem cycleCount_def (σ : Equiv.Perm α) (i : ℕ) :
    σ.cycleCount i =
      if i = 0 then 0
      else if i = 1 then Fintype.card α - σ.supportFinset.card
      else σ.cycleType.count i :=
  (rfl)

/-- Every permutation has `0` cycles of length `0`: `X_0(σ) = 0`. -/
@[simp, grind =]
theorem cycleCount_zero (σ : Equiv.Perm α) : σ.cycleCount 0 = 0 := (rfl)

/-- The `1`-cycle count `X_1(σ)` equals the number of fixed points `|α| - |supp(σ)|`. -/
@[simp, grind =]
theorem cycleCount_one (σ : Equiv.Perm α) :
    σ.cycleCount 1 = Fintype.card α - σ.supportFinset.card := (rfl)

/-- For `i ≥ 2`, `σ.cycleCount i` is the multiplicity of `i` in `σ.cycleType`. -/
theorem cycleCount_of_two_le (σ : Equiv.Perm α) {i : ℕ} (hi : 2 ≤ i) :
    σ.cycleCount i = σ.cycleType.count i := by
  rw [cycleCount_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For every `i : ℕ`, `σ.cycleCount i` agrees with the multiplicity of `i` in
`σ.partition.parts`. -/
theorem cycleCount_eq_count_parts_partition (σ : Equiv.Perm α) (i : ℕ) :
    σ.cycleCount i = σ.partition.parts.count i := by
  rcases i with _ | _ | i
  · rw [cycleCount_zero, Nat.Partition.count_parts_zero]
  · rw [cycleCount_one, count_one_parts_partition]
  · rw [cycleCount_of_two_le σ (by omega), count_parts_partition_of_ne_one σ (by omega)]

/-- The cycle-type Young diagram `δ(σ)` of a permutation `σ`, whose nonzero row lengths are all
cycle lengths of `σ` (including fixed points as parts of size `1`) sorted in weakly decreasing
order. -/
def cycleDiagram (σ : Equiv.Perm α) : YoungDiagram :=
  YoungDiagram.ofPartition σ.partition

/-- Unfolding identity for `Equiv.Perm.cycleDiagram`. -/
theorem cycleDiagram_def (σ : Equiv.Perm α) :
    σ.cycleDiagram = YoungDiagram.ofPartition σ.partition := (rfl)

/-- The cycle-type Young diagram `δ(σ)` has size `Fintype.card α`. -/
@[simp, grind =]
theorem card_cycleDiagram (σ : Equiv.Perm α) :
    σ.cycleDiagram.card = Fintype.card α := by
  rw [cycleDiagram_def, YoungDiagram.card_ofPartition]

/-- The `i`-th part multiplicity of `δ(σ)` equals `σ.cycleCount i`. -/
@[simp, grind =]
theorem partMultiplicity_cycleDiagram (σ : Equiv.Perm α) (i : ℕ) :
    σ.cycleDiagram.partMultiplicity i = σ.cycleCount i := by
  rw [cycleDiagram_def, YoungDiagram.partMultiplicity_ofPartition,
    cycleCount_eq_count_parts_partition]

/-- Weighted cycle-length identity `∑_{i=1}^{|α|} i X_i(σ) = |α|`. -/
theorem sum_Icc_mul_cycleCount (σ : Equiv.Perm α) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card α), i * σ.cycleCount i = Fintype.card α := by
  have hle : σ.cycleDiagram.rowLen 0 ≤ Fintype.card α := by
    rw [← card_cycleDiagram σ, ← σ.cycleDiagram.sum_rowLens_eq_card]
    rcases Nat.eq_zero_or_pos (σ.cycleDiagram.rowLen 0) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · exact List.le_sum_of_mem (YoungDiagram.rowLen_zero_mem_rowLens hpos)
  calc
    ∑ i ∈ Finset.Icc 1 (Fintype.card α), i * σ.cycleCount i
      = ∑ i ∈ Finset.Icc 1 (Fintype.card α), i * σ.cycleDiagram.partMultiplicity i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [partMultiplicity_cycleDiagram]
    _ = σ.cycleDiagram.card := YoungDiagram.sum_Icc_mul_partMultiplicity hle
    _ = Fintype.card α := card_cycleDiagram σ

/-- Conjugating a permutation preserves all cycle counts `X_i(σ)`. -/
@[simp, grind =]
theorem cycleCount_conj (τ σ : Equiv.Perm α) (i : ℕ) :
    (τ * σ * τ⁻¹).cycleCount i = σ.cycleCount i := by
  rw [cycleCount_eq_count_parts_partition, cycleCount_eq_count_parts_partition,
    parts_partition_conj]

/-- Conjugating a permutation preserves its cycle-type Young diagram `δ(σ)`. -/
@[simp, grind =]
theorem cycleDiagram_conj (τ σ : Equiv.Perm α) :
    (τ * σ * τ⁻¹).cycleDiagram = σ.cycleDiagram := by
  rw [YoungDiagram.ext_partMultiplicity_iff]
  intro i
  rw [partMultiplicity_cycleDiagram, partMultiplicity_cycleDiagram, cycleCount_conj]

/-- At the identity permutation `1`, every element of `α` is a fixed point (`X_1(1) = |α|`). -/
@[grind =]
theorem cycleCount_one_perm_one :
    (1 : Equiv.Perm α).cycleCount 1 = Fintype.card α := by
  rw [cycleCount_one, supportFinset_one, Finset.card_empty, Nat.sub_zero]

/-- At the identity permutation `1`, `X_i(1) = 0` for all `i ≥ 2`. -/
theorem cycleCount_one_perm_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    (1 : Equiv.Perm α).cycleCount i = 0 := by
  rw [cycleCount_of_two_le 1 hi, cycleType_one, Multiset.count_zero]

/-- The cycle-type Young diagram of `1 : Equiv.Perm α` is the single-column diagram `(1^{|α|})`. -/
@[simp, grind =]
theorem cycleDiagram_one :
    (1 : Equiv.Perm α).cycleDiagram =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (Fintype.card α)) := by
  rw [cycleDiagram_def]
  congr 1
  ext
  rw [parts_partition_one, TauCeti.Nat.Partition.ones_parts]

end CycleCounts

end Equiv.Perm

/-! ### Character Polynomials and Macdonald's Character and Dimension Polynomials -/

namespace TauCeti

open Polynomial

private theorem ringChoose_X_eq_tauCeti (n : ℕ) :
    Ring.choose (X : ℚ[X]) n =
      (let := TauCeti.moduleNNRat (A := ℚ[X]); Ring.choose (X : ℚ[X]) n) := by
  let inst1 : Module ℚ≥0 ℚ[X] := inferInstance
  let inst2 : Module ℚ≥0 ℚ[X] := TauCeti.moduleNNRat (A := ℚ[X])
  exact congrArg (fun m : Module ℚ≥0 ℚ[X] ↦
    @Ring.choose ℚ[X] _ _ (@instBinomialRingOfModuleNNRat ℚ[X] _ m _) X n)
    (Subsingleton.elim inst1 inst2)

private theorem degree_ringChoose_X_rat (n : ℕ) :
    (Ring.choose (X : ℚ[X]) n).degree = n := by
  rw [ringChoose_X_eq_tauCeti n]
  let := TauCeti.moduleNNRat (A := ℚ[X])
  exact degree_ringChoose_X ℚ n

private theorem leadingCoeff_ringChoose_X_rat (n : ℕ) :
    (Ring.choose (X : ℚ[X]) n).leadingCoeff = (n.factorial : ℚ)⁻¹ := by
  rw [ringChoose_X_eq_tauCeti n]
  let := TauCeti.moduleNNRat (A := ℚ[X])
  simp

/-- The `ℚ`-linear polynomial realization `Φ : (YoungDiagram →₀ ℚ) →ₗ[ℚ] MvPolynomial ℕ ℚ` sending
the basis element `Finsupp.single ρ 1` to the multivariate binomial polynomial `ρ.mvBinomPoly`. -/
noncomputable def charPolyRealize : (YoungDiagram →₀ ℚ) →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  Finsupp.linearCombination ℚ YoungDiagram.mvBinomPoly

/-- Unfolding identity for `TauCeti.charPolyRealize`. -/
theorem charPolyRealize_def :
    charPolyRealize = Finsupp.linearCombination ℚ YoungDiagram.mvBinomPoly := (rfl)

/-- On a basis element `Finsupp.single ρ c`, `charPolyRealize` returns `c • ρ.mvBinomPoly`. -/
@[simp, grind =]
theorem charPolyRealize_single (ρ : YoungDiagram) (c : ℚ) :
    charPolyRealize (Finsupp.single ρ c) = c • ρ.mvBinomPoly := by
  rw [charPolyRealize_def, Finsupp.linearCombination_single]

/-- The `ℚ`-linear diagram evaluation functional `ev_ν : (YoungDiagram →₀ ℚ) →ₗ[ℚ] ℚ` sending
`Finsupp.single ρ 1` to `ν.diagramChoose ρ`. -/
noncomputable def charPolyEvalDiagram (ν : YoungDiagram) : (YoungDiagram →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun ρ ↦ ν.diagramChoose ρ)

/-- Unfolding identity for `TauCeti.charPolyEvalDiagram`. -/
theorem charPolyEvalDiagram_def (ν : YoungDiagram) :
    charPolyEvalDiagram ν = Finsupp.linearCombination ℚ (fun ρ ↦ ν.diagramChoose ρ) := (rfl)

/-- On a basis element `Finsupp.single ρ c`, `charPolyEvalDiagram ν` returns
`c * ν.diagramChoose ρ`. -/
@[simp, grind =]
theorem charPolyEvalDiagram_single (ν ρ : YoungDiagram) (c : ℚ) :
    charPolyEvalDiagram ν (Finsupp.single ρ c) = c * ν.diagramChoose ρ := by
  rw [charPolyEvalDiagram_def, Finsupp.linearCombination_single, smul_eq_mul]

/-- Evaluating a character polynomial `P : YoungDiagram →₀ ℚ` at a permutation `σ : Equiv.Perm α`
via its cycle-type Young diagram `σ.cycleDiagram`. -/
noncomputable def charPolyEvalPerm {α : Type*} [Fintype α] [DecidableEq α]
    (P : YoungDiagram →₀ ℚ) (σ : Equiv.Perm α) : ℚ :=
  charPolyEvalDiagram σ.cycleDiagram P

/-- Unfolding identity for `TauCeti.charPolyEvalPerm`. -/
theorem charPolyEvalPerm_def {α : Type*} [Fintype α] [DecidableEq α]
    (P : YoungDiagram →₀ ℚ) (σ : Equiv.Perm α) :
    charPolyEvalPerm P σ = charPolyEvalDiagram σ.cycleDiagram P := (rfl)

/-- Permutation evaluation of any character polynomial is conjugation-invariant (a class
function). -/
@[simp, grind =]
theorem charPolyEvalPerm_conj {α : Type*} [Fintype α] [DecidableEq α]
    (P : YoungDiagram →₀ ℚ) (τ σ : Equiv.Perm α) :
    charPolyEvalPerm P (τ * σ * τ⁻¹) = charPolyEvalPerm P σ := by
  rw [charPolyEvalPerm_def, charPolyEvalPerm_def, Equiv.Perm.cycleDiagram_conj]

/-- The weighted degree `sup { |ρ| : P_ρ ≠ 0 }` of a character polynomial `P : YoungDiagram →₀ ℚ`
(equal to `0` at `P = 0`). -/
def charPolyWeightedDeg (P : YoungDiagram →₀ ℚ) : ℕ :=
  P.support.sup YoungDiagram.card

/-- Unfolding identity for `TauCeti.charPolyWeightedDeg`. -/
theorem charPolyWeightedDeg_def (P : YoungDiagram →₀ ℚ) :
    charPolyWeightedDeg P = P.support.sup YoungDiagram.card := (rfl)

/-- The weighted degree of the zero character polynomial is `0`. -/
@[simp, grind =]
theorem charPolyWeightedDeg_zero : charPolyWeightedDeg 0 = 0 := by
  rw [charPolyWeightedDeg_def, Finsupp.support_zero, Finset.sup_empty, bot_eq_zero]

/-- The weighted degree of a basis element `Finsupp.single ρ 1` is `ρ.card`. -/
@[simp, grind =]
theorem charPolyWeightedDeg_single (ρ : YoungDiagram) :
    charPolyWeightedDeg (Finsupp.single ρ (1 : ℚ)) = ρ.card := by
  have hsupp : (Finsupp.single ρ (1 : ℚ)).support = {ρ} := by ext x; simp
  rw [charPolyWeightedDeg_def, hsupp, Finset.sup_singleton]

/-- Weighted degree is ultrametric/subadditive under addition. -/
theorem charPolyWeightedDeg_add_le (P Q : YoungDiagram →₀ ℚ) :
    charPolyWeightedDeg (P + Q) ≤ max (charPolyWeightedDeg P) (charPolyWeightedDeg Q) := by
  rw [charPolyWeightedDeg_def, charPolyWeightedDeg_def, charPolyWeightedDeg_def,
    ← Finset.sup_union]
  exact Finset.sup_mono Finsupp.support_add

/-- Scaling by a nonzero rational `c` preserves the weighted degree of a character polynomial. -/
theorem charPolyWeightedDeg_smul {c : ℚ} (hc : c ≠ 0) (P : YoungDiagram →₀ ℚ) :
    charPolyWeightedDeg (c • P) = charPolyWeightedDeg P := by
  rw [charPolyWeightedDeg_def, charPolyWeightedDeg_def, Finsupp.support_smul_eq hc]

/-- Evaluating the polynomial realization `charPolyRealize P` at `X_i ↦ m_i(ν)` recovers
`charPolyEvalDiagram ν P`. -/
theorem aeval_partMultiplicity_charPolyRealize (ν : YoungDiagram) (P : YoungDiagram →₀ ℚ) :
    MvPolynomial.aeval (fun i ↦ (ν.partMultiplicity i : ℚ)) (charPolyRealize P) =
      charPolyEvalDiagram ν P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single ρ c =>
    rw [charPolyRealize_single, charPolyEvalDiagram_single, map_smul,
      YoungDiagram.aeval_partMultiplicity_mvBinomPoly, smul_eq_mul]

/-- Evaluating the polynomial realization `charPolyRealize P` at the cycle counts `X_i ↦ X_i(σ)`
recovers the permutation evaluation `charPolyEvalPerm P σ`. -/
theorem aeval_cycleCount_charPolyRealize {α : Type*} [Fintype α] [DecidableEq α]
    (P : YoungDiagram →₀ ℚ) (σ : Equiv.Perm α) :
    MvPolynomial.aeval (fun i ↦ (σ.cycleCount i : ℚ)) (charPolyRealize P) =
      charPolyEvalPerm P σ := by
  have hfun : (fun i ↦ (σ.cycleCount i : ℚ)) =
      fun i ↦ (σ.cycleDiagram.partMultiplicity i : ℚ) := by
    funext i; rw [Equiv.Perm.partMultiplicity_cycleDiagram]
  rw [hfun, aeval_partMultiplicity_charPolyRealize, charPolyEvalPerm_def]

/-- Evaluating the basis element `Finsupp.single ρ 1` at `1 : Equiv.Perm α` gives
`(|α| choose |ρ|)` when `ρ = (1^{|ρ|})` and `0` otherwise. -/
theorem charPolyEvalPerm_single_one {α : Type*} [Fintype α] [DecidableEq α] (ρ : YoungDiagram) :
    charPolyEvalPerm (Finsupp.single ρ (1 : ℚ)) (1 : Equiv.Perm α) =
      if ρ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones ρ.card) then
        ((Fintype.card α).choose ρ.card : ℚ)
      else 0 := by
  rw [charPolyEvalPerm_def, Equiv.Perm.cycleDiagram_one, charPolyEvalDiagram_single, one_mul,
    YoungDiagram.diagramChoose_ofPartition_ones]

/-- Macdonald's transition coefficient `F^lam_ρ ∈ ℚ`, equal to `0` when `|ρ| > |lam|` and to the
signed sum of Specht character values `(-1)^{|lam| - |ρ|} ∑_μ χ^{λ(μ)}_{λ(ρ)}` over vertical-strip
subdiagrams `μ ⊆ lam` of size `|ρ|` when `|ρ| ≤ |lam|`. -/
noncomputable def macdonaldTransitionCoeff (lam ρ : YoungDiagram) : ℚ :=
  if lam.card < ρ.card then 0
  else
    (-1 : ℚ) ^ (lam.card - ρ.card) *
      ∑ μ ∈ (YoungDiagram.verticalStripSubdiagramsOfCard lam ρ.card).attach,
        (spechtCharValue (shapePartition μ.val)
          (Equiv.cast (congrArg _root_.Nat.Partition
            (YoungDiagram.mem_verticalStripSubdiagramsOfCard.mp μ.property).2.2.symm)
            (shapePartition ρ)) : ℚ)

/-- Unfolding identity for `TauCeti.macdonaldTransitionCoeff`. -/
theorem macdonaldTransitionCoeff_def (lam ρ : YoungDiagram) :
    macdonaldTransitionCoeff lam ρ =
      if lam.card < ρ.card then 0
      else
        (-1 : ℚ) ^ (lam.card - ρ.card) *
          ∑ μ ∈ (YoungDiagram.verticalStripSubdiagramsOfCard lam ρ.card).attach,
            (spechtCharValue (shapePartition μ.val)
              (Equiv.cast (congrArg _root_.Nat.Partition
                (YoungDiagram.mem_verticalStripSubdiagramsOfCard.mp μ.property).2.2.symm)
                (shapePartition ρ)) : ℚ) :=
  (rfl)

/-- Macdonald's transition coefficient `F^lam_ρ` vanishes whenever `lam.card < ρ.card`. -/
theorem macdonaldTransitionCoeff_eq_zero_of_lt {lam ρ : YoungDiagram} (h : lam.card < ρ.card) :
    macdonaldTransitionCoeff lam ρ = 0 := by
  rw [macdonaldTransitionCoeff_def, ite_eq_left h]

/-- Formula for `macdonaldTransitionCoeff lam ρ` when `ρ.card ≤ lam.card`. -/
theorem macdonaldTransitionCoeff_of_le {lam ρ : YoungDiagram} (h : ρ.card ≤ lam.card) :
    macdonaldTransitionCoeff lam ρ =
      (-1 : ℚ) ^ (lam.card - ρ.card) *
        ∑ μ ∈ (YoungDiagram.verticalStripSubdiagramsOfCard lam ρ.card).attach,
          (spechtCharValue (shapePartition μ.val)
            (Equiv.cast (congrArg _root_.Nat.Partition
              (YoungDiagram.mem_verticalStripSubdiagramsOfCard.mp μ.property).2.2.symm)
              (shapePartition ρ)) : ℚ) := by
  rw [macdonaldTransitionCoeff_def, ite_eq_right (Nat.not_lt.mpr h)]

private theorem macdonaldTransitionCoeff_of_card_eq {lam ρ : YoungDiagram}
    (h : ρ.card = lam.card) :
    macdonaldTransitionCoeff lam ρ =
      (spechtCharValue (shapePartition lam)
        (Equiv.cast (congrArg _root_.Nat.Partition h) (shapePartition ρ)) : ℚ) := by
  rw [macdonaldTransitionCoeff_of_le h.le]
  have hsub : lam.card - ρ.card = 0 := by omega
  rw [hsub, pow_zero, one_mul]
  have hmem : lam ∈ YoungDiagram.verticalStripSubdiagramsOfCard lam ρ.card := by
    rw [h, YoungDiagram.verticalStripSubdiagramsOfCard_self]
    exact Finset.mem_singleton_self lam
  have hatt : (YoungDiagram.verticalStripSubdiagramsOfCard lam ρ.card).attach =
      {⟨lam, hmem⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    have hx' : x ∈ YoungDiagram.verticalStripSubdiagramsOfCard lam lam.card := h ▸ hx
    rw [YoungDiagram.verticalStripSubdiagramsOfCard_self] at hx'
    exact Finset.mem_singleton.mp hx'
  rw [hatt, Finset.sum_singleton]

private theorem spechtCharValue_ones_right {n : ℕ} (μ : n.Partition) :
    spechtCharValue μ (TauCeti.Nat.Partition.ones n) =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  have h1 : (partitionEquivConjClasses n).symm (ConjClasses.mk 1) =
      TauCeti.Nat.Partition.ones n := by
    apply _root_.Nat.Partition.ext
    rw [parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition_one,
      Fintype.card_fin, TauCeti.Nat.Partition.ones_parts]
  rw [← h1, ← spechtChar_eq_value, spechtChar_one]

/-- At the single-column diagram `(1^{|lam|})`, Macdonald's transition coefficient equals the
Specht module dimension `dim_ℚ S^{λ(lam)}`. -/
theorem macdonaldTransitionCoeff_ones_card (lam : YoungDiagram) :
    macdonaldTransitionCoeff lam
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card)) =
      (Module.finrank ℚ (spechtModule (R := ℚ) (shapePartition lam)) : ℚ) := by
  have hcard : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card)).card = lam.card :=
    YoungDiagram.card_ofPartition _
  rw [macdonaldTransitionCoeff_of_card_eq hcard]
  have hpart : Equiv.cast (congrArg _root_.Nat.Partition hcard)
      (shapePartition (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card))) =
      TauCeti.Nat.Partition.ones lam.card := by
    apply _root_.Nat.Partition.ext
    rw [parts_equivCast hcard, shapePartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      Multiset.sort_eq]
  rw [hpart, spechtCharValue_ones_right, Int.cast_natCast]

/-- Macdonald's top single-column transition coefficient `F^lam_{(1^{|lam|})}` is strictly
positive. -/
theorem macdonaldTransitionCoeff_ones_card_pos (lam : YoungDiagram) :
    0 < macdonaldTransitionCoeff lam
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card)) := by
  rw [macdonaldTransitionCoeff_ones_card]
  exact Nat.cast_pos.mpr (finrank_spechtModule_pos (shapePartition lam))

/-- Macdonald's universal character polynomial `P_lam = ∑_{|ρ| ≤ |lam|} F^lam_ρ e_ρ` in
`YoungDiagram →₀ ℚ`. -/
noncomputable def macdonaldCharPoly (lam : YoungDiagram) : YoungDiagram →₀ ℚ :=
  Finsupp.onFinset (YoungDiagram.diagramsOfCardLE lam.card)
    (macdonaldTransitionCoeff lam)
    (fun _ hρ ↦ YoungDiagram.mem_diagramsOfCardLE.mpr
      (Nat.le_of_not_lt fun hlt ↦ hρ (macdonaldTransitionCoeff_eq_zero_of_lt hlt)))

/-- Unfolding identity for `TauCeti.macdonaldCharPoly`. -/
theorem macdonaldCharPoly_def (lam : YoungDiagram) :
    macdonaldCharPoly lam =
      Finsupp.onFinset (YoungDiagram.diagramsOfCardLE lam.card)
        (macdonaldTransitionCoeff lam)
        (fun _ hρ ↦ YoungDiagram.mem_diagramsOfCardLE.mpr
          (Nat.le_of_not_lt fun hlt ↦ hρ (macdonaldTransitionCoeff_eq_zero_of_lt hlt))) :=
  (rfl)

/-- The coefficient of `macdonaldCharPoly lam` at `ρ` is `macdonaldTransitionCoeff lam ρ`. -/
@[simp, grind =]
theorem macdonaldCharPoly_apply (lam ρ : YoungDiagram) :
    macdonaldCharPoly lam ρ = macdonaldTransitionCoeff lam ρ := (rfl)

/-- Macdonald's character polynomial `P_lam` has exact weighted degree `lam.card`. -/
theorem charPolyWeightedDeg_macdonaldCharPoly (lam : YoungDiagram) :
    charPolyWeightedDeg (macdonaldCharPoly lam) = lam.card := by
  rw [charPolyWeightedDeg_def]
  apply le_antisymm
  · refine Finset.sup_le fun ρ hρ ↦ ?_
    rw [Finsupp.mem_support_iff, macdonaldCharPoly_apply] at hρ
    exact Nat.le_of_not_lt fun hlt ↦ hρ (macdonaldTransitionCoeff_eq_zero_of_lt hlt)
  · have hmem : YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card) ∈
        (macdonaldCharPoly lam).support := by
      rw [Finsupp.mem_support_iff, macdonaldCharPoly_apply]
      exact (macdonaldTransitionCoeff_ones_card_pos lam).ne'
    calc
      lam.card = (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card)).card :=
        (YoungDiagram.card_ofPartition _).symm
      _ ≤ (macdonaldCharPoly lam).support.sup YoungDiagram.card :=
        Finset.le_sup (f := YoungDiagram.card) hmem

private theorem spechtCharValue_of_eq_zero {m : ℕ} (hm : m = 0) (μ ν : m.Partition) :
    spechtCharValue μ ν = 1 := by
  subst hm
  rw [Subsingleton.elim μ (TauCeti.Nat.Partition.ones 0), spechtCharValue_ones]
  simp

private theorem macdonaldTransitionCoeff_ones_one_bot :
    macdonaldTransitionCoeff (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)) ⊥ = -1 := by
  rw [macdonaldTransitionCoeff_of_le (Nat.zero_le _)]
  have hexp : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).card -
      (⊥ : YoungDiagram).card = 1 := by rw [YoungDiagram.card_ofPartition]; rfl
  rw [hexp, pow_one]
  have hmem : (⊥ : YoungDiagram) ∈
      YoungDiagram.verticalStripSubdiagramsOfCard
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)) (⊥ : YoungDiagram).card := by
    rw [YoungDiagram.mem_verticalStripSubdiagramsOfCard]
    exact ⟨bot_le, YoungDiagram.isVerticalStrip_bot_right_iff.mpr
      (YoungDiagram.rowLen_ofPartition_ones_le_one 1 0), rfl⟩
  have hatt : (YoungDiagram.verticalStripSubdiagramsOfCard
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)) (⊥ : YoungDiagram).card).attach =
      {⟨⊥, hmem⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact YoungDiagram.ext (Finset.card_eq_zero.mp
      (YoungDiagram.mem_verticalStripSubdiagramsOfCard.mp hx).2.2)
  have hval : spechtCharValue (shapePartition (⟨⊥, hmem⟩ :
      {x // x ∈ YoungDiagram.verticalStripSubdiagramsOfCard
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)) (⊥ : YoungDiagram).card}).val)
      (Equiv.cast (congrArg _root_.Nat.Partition
        (YoungDiagram.mem_verticalStripSubdiagramsOfCard.mp hmem).2.2.symm)
        (shapePartition ⊥)) = 1 :=
    spechtCharValue_of_eq_zero rfl _ _
  rw [hatt, Finset.sum_singleton, hval]
  norm_num

/-- For the single-box diagram `□ = (1)`, Macdonald's character polynomial is `e_□ - e_⊥`. -/
theorem macdonaldCharPoly_ones_one :
    macdonaldCharPoly (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)) =
      Finsupp.single (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)) 1 -
        Finsupp.single ⊥ 1 := by
  set box := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)
  have hcbox : box.card = 1 := YoungDiagram.card_ofPartition _
  have hcbot : (⊥ : YoungDiagram).card = 0 := rfl
  have hbox_ne_bot : box ≠ ⊥ := fun h ↦ by have := congrArg YoungDiagram.card h; omega
  ext ρ
  rw [macdonaldCharPoly_apply, FunLike.coe_sub, Pi.sub_apply]
  rcases lt_or_ge 1 ρ.card with hgt | hle
  · have hlt : box.card < ρ.card := by omega
    have hne1 : ρ ≠ box := fun h ↦ by rw [h] at hgt; omega
    have hne0 : ρ ≠ ⊥ := fun h ↦ by rw [h] at hgt; omega
    rw [macdonaldTransitionCoeff_eq_zero_of_lt hlt, Finsupp.single_apply, ite_eq_right hne1,
      Finsupp.single_apply, ite_eq_right hne0, sub_zero]
  · have hcases : ρ.card = 0 ∨ ρ.card = 1 := by omega
    rcases hcases with hc0 | hc1
    · have hρ : ρ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hc0)
      rw [hρ, macdonaldTransitionCoeff_ones_one_bot, Finsupp.single_apply,
        ite_eq_right hbox_ne_bot.symm, Finsupp.single_eq_same, zero_sub]
    · have hmem : ρ ∈ YoungDiagram.diagramsOfCard 1 := YoungDiagram.mem_diagramsOfCard.mpr hc1
      rw [YoungDiagram.diagramsOfCard_one, Finset.mem_singleton] at hmem
      rw [hmem]
      have hcoeff : macdonaldTransitionCoeff box box = 1 := by
        have h1 := macdonaldTransitionCoeff_ones_card box
        have hbox_eq : YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones box.card) = box := by
          rw [hcbox]
        have hdim : Module.finrank ℚ (spechtModule (R := ℚ) (shapePartition box)) = 1 :=
          finrank_spechtSubrepresentation_of_rowLen_le_one <| by
            rw [ofPartition_shapePartition]
            exact YoungDiagram.rowLen_ofPartition_ones_le_one 1 0
        rw [hbox_eq, hdim, Nat.cast_one] at h1
        exact h1
      change macdonaldTransitionCoeff box box =
        (Finsupp.single box 1) box - (Finsupp.single ⊥ 1) box
      rw [hcoeff, Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hbox_ne_bot,
        sub_zero]

/-- For the single-box diagram `□ = (1)`, the polynomial realization of `P_□` is `X_1 - 1`. -/
theorem charPolyRealize_macdonaldCharPoly_ones_one :
    charPolyRealize (macdonaldCharPoly (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1))) =
      MvPolynomial.X 1 - 1 := by
  rw [macdonaldCharPoly_ones_one, map_sub, charPolyRealize_single, charPolyRealize_single,
    one_smul, one_smul, YoungDiagram.mvBinomPoly_ofPartition_ones_one, YoungDiagram.mvBinomPoly_bot]

/-- Evaluating `P_□` at any permutation `σ` yields `X_1(σ) - 1` (the number of fixed points minus
one). -/
theorem charPolyEvalPerm_macdonaldCharPoly_ones_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    charPolyEvalPerm
        (macdonaldCharPoly (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1))) σ =
      (σ.cycleCount 1 : ℚ) - 1 := by
  rw [← aeval_cycleCount_charPolyRealize, charPolyRealize_macdonaldCharPoly_ones_one, map_sub,
    MvPolynomial.aeval_X, map_one]

/-- Macdonald's univariate irreducible dimension polynomial
`g_lam(X) = ∑_{b=0}^{|lam|} F^lam_{(1^b)} (X choose b) ∈ ℚ[X]`. -/
noncomputable def macdonaldDimPoly (lam : YoungDiagram) : Polynomial ℚ :=
  ∑ b ∈ Finset.range (lam.card + 1),
    C (macdonaldTransitionCoeff lam (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b))) *
      Ring.choose X b

/-- Unfolding identity for `TauCeti.macdonaldDimPoly`. -/
theorem macdonaldDimPoly_def (lam : YoungDiagram) :
    macdonaldDimPoly lam =
      ∑ b ∈ Finset.range (lam.card + 1),
        C (macdonaldTransitionCoeff lam
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b))) *
          Ring.choose X b :=
  (rfl)

/-- Evaluating Macdonald's character polynomial `P_lam` at the identity permutation
`1 : Equiv.Perm α` specializes to `macdonaldDimPoly lam` evaluated at `|α|`. -/
theorem charPolyEvalPerm_macdonaldCharPoly_one {α : Type*} [Fintype α] [DecidableEq α]
    (lam : YoungDiagram) :
    charPolyEvalPerm (macdonaldCharPoly lam) (1 : Equiv.Perm α) =
      (macdonaldDimPoly lam).eval (Fintype.card α : ℚ) := by
  have hsupp : (macdonaldCharPoly lam).support ⊆ YoungDiagram.diagramsOfCardLE lam.card := by
    intro ρ hρ
    rw [Finsupp.mem_support_iff, macdonaldCharPoly_apply] at hρ
    exact YoungDiagram.mem_diagramsOfCardLE.mpr
      (Nat.le_of_not_lt fun hlt ↦ hρ (macdonaldTransitionCoeff_eq_zero_of_lt hlt))
  rw [charPolyEvalPerm_def, Equiv.Perm.cycleDiagram_one, charPolyEvalDiagram_def,
    Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset (macdonaldCharPoly lam) hsupp
      (fun ρ a ↦ a •
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (Fintype.card α))).diagramChoose ρ)
      (fun _ _ ↦ zero_smul ℚ _)]
  simp_rw [macdonaldCharPoly_apply, smul_eq_mul, YoungDiagram.diagramChoose_ofPartition_ones]
  have hdisj : (Finset.range (lam.card + 1) : Set ℕ).PairwiseDisjoint
      YoungDiagram.diagramsOfCard := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun ρ ha hb ↦ hab ?_
    rw [← YoungDiagram.mem_diagramsOfCard.mp ha, ← YoungDiagram.mem_diagramsOfCard.mp hb]
  rw [YoungDiagram.diagramsOfCardLE_def, Finset.sum_biUnion hdisj, macdonaldDimPoly_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hmem : YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b) ∈
      YoungDiagram.diagramsOfCard b :=
    YoungDiagram.mem_diagramsOfCard.mpr (YoungDiagram.card_ofPartition _)
  rw [Finset.sum_eq_single (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b))]
  · have hcard : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b)).card = b :=
      YoungDiagram.card_ofPartition _
    have heq : YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b) =
        YoungDiagram.ofPartition
          (TauCeti.Nat.Partition.ones
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b)).card) := by
      rw [hcard]
    rw [ite_eq_left heq, hcard, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      ← Polynomial.coe_evalRingHom, Ring.map_choose, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Ring.choose_natCast]
  · intro ρ hρ hne
    have hcard : ρ.card = b := YoungDiagram.mem_diagramsOfCard.mp hρ
    have hne' : ρ ≠ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones ρ.card) := by
      rwa [hcard]
    rw [ite_eq_right hne', mul_zero]
  · intro hb'
    exact absurd hmem hb'

private theorem macdonaldDimPoly_lower_degree_lt (lam : YoungDiagram) :
    (∑ b ∈ Finset.range lam.card,
        C (macdonaldTransitionCoeff lam
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b))) *
          Ring.choose (X : Polynomial ℚ) b).degree <
      (C (macdonaldTransitionCoeff lam
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card))) *
          Ring.choose (X : Polynomial ℚ) lam.card).degree := by
  have hdeg_top :
      (C (macdonaldTransitionCoeff lam
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones lam.card))) *
          Ring.choose (X : Polynomial ℚ) lam.card).degree = lam.card := by
    rw [degree_C_mul (macdonaldTransitionCoeff_ones_card_pos lam).ne', degree_ringChoose_X_rat]
  rw [hdeg_top]
  refine (degree_sum_le (Finset.range lam.card) _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe lam.card)).mpr fun b hb ↦ ?_
  have hblt : b < lam.card := Finset.mem_range.mp hb
  calc
    (C (macdonaldTransitionCoeff lam
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b))) *
        Ring.choose (X : Polynomial ℚ) b).degree
      ≤ (C (macdonaldTransitionCoeff lam
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b)))).degree +
          (Ring.choose (X : Polynomial ℚ) b).degree := degree_mul_le _ _
    _ ≤ 0 + (b : WithBot ℕ) := by
      gcongr
      · exact degree_C_le
      · rw [degree_ringChoose_X_rat b]
    _ = (b : WithBot ℕ) := zero_add _
    _ < (lam.card : WithBot ℕ) := WithBot.coe_lt_coe.mpr hblt

/-- Macdonald's univariate dimension polynomial `g_lam(X)` has exact degree `lam.card`. -/
theorem degree_macdonaldDimPoly (lam : YoungDiagram) :
    (macdonaldDimPoly lam).degree = lam.card := by
  rw [macdonaldDimPoly_def, Finset.sum_range_succ,
    degree_add_eq_right_of_degree_lt (macdonaldDimPoly_lower_degree_lt lam),
    degree_C_mul (macdonaldTransitionCoeff_ones_card_pos lam).ne', degree_ringChoose_X_rat]

/-- Macdonald's univariate dimension polynomial `g_lam(X)` has natural degree `lam.card`. -/
theorem natDegree_macdonaldDimPoly (lam : YoungDiagram) :
    (macdonaldDimPoly lam).natDegree = lam.card :=
  natDegree_eq_of_degree_eq_some (degree_macdonaldDimPoly lam)

/-- Macdonald's univariate dimension polynomial `g_lam(X)` is nonzero. -/
theorem macdonaldDimPoly_ne_zero (lam : YoungDiagram) :
    macdonaldDimPoly lam ≠ 0 :=
  degree_ne_bot.mp (by rw [degree_macdonaldDimPoly]; exact WithBot.coe_ne_bot)

/-- The leading coefficient of `g_lam(X)` is `(dim_ℚ S^{λ(lam)}) / |lam|!`. -/
theorem leadingCoeff_macdonaldDimPoly (lam : YoungDiagram) :
    (macdonaldDimPoly lam).leadingCoeff =
      (Module.finrank ℚ (spechtModule (R := ℚ) (shapePartition lam)) : ℚ) /
        (lam.card.factorial : ℚ) := by
  rw [macdonaldDimPoly_def, Finset.sum_range_succ,
    leadingCoeff_add_of_degree_lt (macdonaldDimPoly_lower_degree_lt lam),
    leadingCoeff_mul, leadingCoeff_C, leadingCoeff_ringChoose_X_rat,
    macdonaldTransitionCoeff_ones_card, div_eq_mul_inv]

/-- The leading coefficient of `g_lam(X)` is strictly positive. -/
theorem leadingCoeff_macdonaldDimPoly_pos (lam : YoungDiagram) :
    0 < (macdonaldDimPoly lam).leadingCoeff := by
  rw [leadingCoeff_macdonaldDimPoly]
  refine div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos lam.card))
  rw [← macdonaldTransitionCoeff_ones_card]
  exact macdonaldTransitionCoeff_ones_card_pos lam

end TauCeti
