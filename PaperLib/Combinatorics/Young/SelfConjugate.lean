module

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.DoubledPartition
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Self-Conjugate Young Diagrams, Main Diagonal Hooks, and Ford–Mai–Sze Cores

This module develops the theory of self-conjugate Young diagrams and integer partitions, main
diagonal hook lengths, bijective odd-set reconstruction, distinct Durfee-part characterization,
and the Ford–Mai–Sze main-diagonal characterization of self-conjugate $t$-core partitions:

1. **Self-conjugate Young diagrams and partitions**: `YoungDiagram.IsSelfConjugate`
   ($\mu^t = \mu$) and `Nat.Partition.IsSelfConjugate` ($p^{\mathrm{conj}} = p$), decidability,
   Durfee–Frobenius symmetry `YoungDiagram.IsSelfConjugate.frobeniusBot_eq_frobeniusTop`, and
   staircase symmetry `YoungDiagram.isSelfConjugate_staircase`.
2. **Main diagonal hook lengths and the size identity**: `YoungDiagram.mainDiagHook`
   ($h_i = h_\mu(i, i)$) and `YoungDiagram.mainDiagHooks` ($MD(\mu) = \{h_0, \dots, h_{d-1}\}$),
   strict antitonicity `YoungDiagram.strictAntiOn_mainDiagHook`, parity (`Odd h` for
   $h \in MD(\mu)$), the size formula `YoungDiagram.card_eq_sum_mainDiagHooks`
   ($|\mu| = \sum_{h \in MD(\mu)} h$), and odd-finset reconstruction `YoungDiagram.ofMainDiagHooks`
   furnishing `YoungDiagram.selfConjugateEquivOddFinset` and
   `Nat.Partition.selfConjugateEquivOddFinset`.
3. **Distinct first-$s(\mu)$ parts**: `YoungDiagram.HasDistinctDurfeeParts` holds for a
   self-conjugate diagram $\mu$ if and only if every pair $h_2 < h_1$ in $MD(\mu)$ satisfies
   $h_1 - h_2 \ge 4$ (`YoungDiagram.IsSelfConjugate.hasDistinctDurfeeParts_iff_four_le_sub`).
4. **Ford–Mai–Sze theorem**: for any self-conjugate diagram $\mu$ and $t \in \mathbb{N}$, $\mu$ is a
   $t$-core if and only if $h > 2t \implies h - 2t \in MD(\mu)$ and $2t \nmid (h_1 + h_2)$ for all
   $h_1, h_2 \in MD(\mu)$ (`YoungDiagram.IsSelfConjugate.isCore_iff_mainDiagHooks`), together with
   partition counterparts and nontrivial witnesses including $(6, 4, 2, 2, 1, 1)$.

## Main declarations

- `YoungDiagram.IsSelfConjugate`, `Nat.Partition.IsSelfConjugate`: self-conjugate predicates and
  decidability instances.
- `YoungDiagram.mainDiagHook`, `YoungDiagram.mainDiagHooks`: main diagonal hook lengths and finite
  main-diagonal hook set $MD(\mu)$.
- `YoungDiagram.card_eq_sum_mainDiagHooks`, `Nat.Partition.sum_mainDiagHooks_eq`: diagram and
  partition size equals the sum of its main diagonal hook lengths.
- `YoungDiagram.ofMainDiagHooks`, `Nat.Partition.selfConjugateEquivYoungDiagram`,
  `YoungDiagram.selfConjugateEquivOddFinset`, `Nat.Partition.selfConjugateEquivOddFinset`: canonical
  bijections between self-conjugate diagrams/partitions and finite sets of odd positive integers.
- `YoungDiagram.HasDistinctDurfeeParts`,
  `YoungDiagram.IsSelfConjugate.hasDistinctDurfeeParts_iff_four_le_sub`: characterization of
  distinct first $s(\mu)$ parts via spacing $\ge 4$ on main diagonal hooks.
- `YoungDiagram.IsSelfConjugate.isCore_iff_mainDiagHooks`,
  `YoungDiagram.IsSelfConjugate.isPairCore_iff_mainDiagHooks`,
  `Nat.Partition.IsSelfConjugate.isCore_iff_mainDiagHooks`: Ford–Mai–Sze characterization of
  self-conjugate $t$-cores and $(s, t)$-cores.

## References

* Huan Xiong, Lihong Yang, *A Self-Conjugate Partition Analog of $(t,t+1)$-Core Partitions with
  Distinct Parts*, arXiv:2503.00896 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset

namespace YoungDiagram

/-! ### Self-Conjugate Young Diagrams -/

/-- A Young diagram `μ` is **self-conjugate** if it equals its own transpose, `μ.transpose = μ`. -/
def IsSelfConjugate (μ : YoungDiagram) : Prop :=
  μ.transpose = μ

/-- Definitional characterization of `YoungDiagram.IsSelfConjugate`. -/
theorem isSelfConjugate_def (μ : YoungDiagram) :
    μ.IsSelfConjugate ↔ μ.transpose = μ :=
  Iff.rfl

/-- Characterization of `YoungDiagram.IsSelfConjugate`: `μ.IsSelfConjugate ↔ μ.transpose = μ`. -/
@[simp, grind =]
theorem isSelfConjugate_iff {μ : YoungDiagram} :
    μ.IsSelfConjugate ↔ μ.transpose = μ :=
  Iff.rfl

/-- Constructive decidability of `YoungDiagram.IsSelfConjugate`. -/
instance instDecidableIsSelfConjugate (μ : YoungDiagram) : Decidable μ.IsSelfConjugate :=
  decidable_of_iff (μ.transpose.cells = μ.cells)
    (by rw [isSelfConjugate_iff, YoungDiagram.ext_iff])

/-- The empty Young diagram is self-conjugate. -/
theorem isSelfConjugate_bot : (⊥ : YoungDiagram).IsSelfConjugate := by
  ext c; simp

/-- Transposition preserves self-conjugacy. -/
theorem isSelfConjugate_transpose_iff {μ : YoungDiagram} :
    μ.transpose.IsSelfConjugate ↔ μ.IsSelfConjugate := by
  rw [isSelfConjugate_iff, isSelfConjugate_iff, transpose_transpose, eq_comm]

/-- In a self-conjugate Young diagram, swapping coordinates preserves membership. -/
theorem IsSelfConjugate.mem_swap_iff {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) {c : ℕ × ℕ} :
    c.swap ∈ μ ↔ c ∈ μ := by
  rw [← mem_transpose, isSelfConjugate_iff.mp hμ]

/-- In a self-conjugate Young diagram, every column has the same length as the corresponding row. -/
theorem IsSelfConjugate.colLen_eq_rowLen {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) (i : ℕ) :
    μ.colLen i = μ.rowLen i := by
  rw [← rowLen_transpose, isSelfConjugate_iff.mp hμ]

/-- In a self-conjugate Young diagram, Frobenius leg lengths equal Frobenius arm lengths. -/
theorem IsSelfConjugate.frobeniusLeg_eq_frobeniusArm {μ : YoungDiagram} (hμ : μ.IsSelfConjugate)
    (i : ℕ) : μ.frobeniusLeg i = μ.frobeniusArm i := by
  rw [← frobeniusArm_transpose, isSelfConjugate_iff.mp hμ]

/-- In a self-conjugate Young diagram, `frobeniusBot` coincides with `frobeniusTop`. -/
theorem IsSelfConjugate.frobeniusBot_eq_frobeniusTop {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) :
    μ.frobeniusBot = μ.frobeniusTop := by
  rw [← frobeniusTop_transpose, isSelfConjugate_iff.mp hμ]

/-- `ofFrobeniusSets A B hAB` is self-conjugate if and only if `A = B`. -/
theorem isSelfConjugate_ofFrobeniusSets_iff {A B : Finset ℕ} (hAB : A.card = B.card) :
    (ofFrobeniusSets A B hAB).IsSelfConjugate ↔ A = B := by
  rw [isSelfConjugate_iff, ofFrobeniusSets_transpose]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have htop := congrArg frobeniusTop h
  simpa using htop.symm

/-- Every standard staircase diagram `staircase r` is self-conjugate. -/
theorem isSelfConjugate_staircase (r : ℕ) : (staircase r).IsSelfConjugate := by
  rw [isSelfConjugate_iff, YoungDiagram.ext_iff, Finset.ext_iff]
  intro ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_transpose]
  dsimp only [Prod.swap]
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, staircase_def, rowLen_shiftedStaircase,
    rowLen_shiftedStaircase]
  split_ifs <;> omega

end YoungDiagram

namespace Nat.Partition

/-- An integer partition `p : n.Partition` is **self-conjugate** if `p.conjugate = p`. -/
def IsSelfConjugate {n : ℕ} (p : n.Partition) : Prop :=
  p.conjugate = p

/-- Definitional characterization of `Nat.Partition.IsSelfConjugate`. -/
theorem isSelfConjugate_def {n : ℕ} (p : n.Partition) :
    p.IsSelfConjugate ↔ p.conjugate = p :=
  Iff.rfl

/-- Characterization of `Nat.Partition.IsSelfConjugate`. -/
@[simp, grind =]
theorem isSelfConjugate_iff {n : ℕ} {p : n.Partition} :
    p.IsSelfConjugate ↔ p.conjugate = p :=
  Iff.rfl

/-- Constructive decidability of `Nat.Partition.IsSelfConjugate`. -/
instance instDecidableIsSelfConjugate {n : ℕ} (p : n.Partition) : Decidable p.IsSelfConjugate :=
  inferInstanceAs (Decidable (p.conjugate = p))

/-- A partition `p : n.Partition` is self-conjugate iff its Young diagram is self-conjugate. -/
theorem isSelfConjugate_iff_ofPartition {n : ℕ} {p : n.Partition} :
    p.IsSelfConjugate ↔ (YoungDiagram.ofPartition p).IsSelfConjugate := by
  rw [isSelfConjugate_iff, YoungDiagram.isSelfConjugate_iff,
    ← YoungDiagram.ofPartition_conjugate]
  exact ⟨fun h ↦ by rw [h], fun h ↦ YoungDiagram.ofPartition_injective h⟩

/-- Every partition of `0` is self-conjugate. -/
theorem isSelfConjugate_zero (p : Nat.Partition 0) : p.IsSelfConjugate :=
  Subsingleton.elim p.conjugate p

/-- Every partition of `1` is self-conjugate. -/
theorem isSelfConjugate_one (p : Nat.Partition 1) : p.IsSelfConjugate :=
  Subsingleton.elim p.conjugate p

/-- Positive witness on `Nat.Partition 3`: `(2, 1)` is self-conjugate. -/
theorem exists_isSelfConjugate : ∃ p : Nat.Partition 3, p.IsSelfConjugate := by
  refine ⟨TauCeti.Nat.Partition.singletonSecondRow 1, ?_⟩
  rw [isSelfConjugate_iff_ofPartition, YoungDiagram.isSelfConjugate_iff, YoungDiagram.ext_iff,
    Finset.ext_iff]
  intro ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  dsimp only [Prod.swap]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp

/-- Negative witness on `Nat.Partition 3`: `(3)` is not self-conjugate. -/
theorem exists_not_isSelfConjugate : ∃ p : Nat.Partition 3, ¬ p.IsSelfConjugate := by
  refine ⟨Nat.Partition.indiscrete 3, fun h ↦ ?_⟩
  rw [isSelfConjugate_iff_ofPartition,
    YoungDiagram.ofPartition_indiscrete_eq_horizontal, YoungDiagram.isSelfConjugate_iff,
    YoungDiagram.transpose_horizontal, YoungDiagram.ext_iff, Finset.ext_iff] at h
  have hmem : (1, 0) ∈ YoungDiagram.vertical 3 :=
    YoungDiagram.mem_vertical.mpr ⟨by decide, rfl⟩
  have hmem' : (1, 0) ∈ YoungDiagram.horizontal 3 := (h (1, 0)).mp hmem
  simp at hmem'

end Nat.Partition

namespace YoungDiagram

/-- Positive witness on `YoungDiagram`: `staircase 2` is non-empty and self-conjugate. -/
theorem exists_isSelfConjugate : ∃ μ : YoungDiagram, μ ≠ ⊥ ∧ μ.IsSelfConjugate :=
  ⟨staircase 2, fun h ↦ by
    have h0 := congrArg (fun ν : YoungDiagram ↦ ν.colLen 0) h
    simp at h0,
  isSelfConjugate_staircase 2⟩

/-- Negative witness on `YoungDiagram`: `horizontal 2` is not self-conjugate. -/
theorem exists_not_isSelfConjugate : ∃ μ : YoungDiagram, ¬ μ.IsSelfConjugate := by
  refine ⟨horizontal 2, fun h ↦ ?_⟩
  have hmem : (1, 0) ∈ (horizontal 2).transpose := by simp
  rw [isSelfConjugate_iff.mp h] at hmem
  simp at hmem

/-! ### Main Diagonal Hook Lengths and Size Identity -/

/-- The `i`-th **main diagonal hook length** `h_i(μ) = μ.hookLength (i, i)` of a Young diagram
`μ`. -/
def mainDiagHook (μ : YoungDiagram) (i : ℕ) : ℕ :=
  μ.hookLength (i, i)

/-- Definitional formula for `YoungDiagram.mainDiagHook`. -/
theorem mainDiagHook_def (μ : YoungDiagram) (i : ℕ) :
    μ.mainDiagHook i = μ.hookLength (i, i) := rfl

/-- Evaluation formula for `YoungDiagram.mainDiagHook`. -/
@[simp, grind =]
theorem mainDiagHook_apply (μ : YoungDiagram) (i : ℕ) :
    μ.mainDiagHook i = μ.hookLength (i, i) := rfl

/-- The `i`-th main diagonal hook length in terms of Frobenius arm and leg lengths:
`h_i(μ) = a_i(μ) + b_i(μ) + 1`. -/
theorem mainDiagHook_eq_frobeniusArm_add_frobeniusLeg_add_one (μ : YoungDiagram) (i : ℕ) :
    μ.mainDiagHook i = μ.frobeniusArm i + μ.frobeniusLeg i + 1 := by
  rw [mainDiagHook_apply, hookLength_def, frobeniusArm_def, frobeniusLeg_def]

/-- Transposition preserves main diagonal hook lengths. -/
theorem mainDiagHook_transpose (μ : YoungDiagram) (i : ℕ) :
    μ.transpose.mainDiagHook i = μ.mainDiagHook i := by
  simp [mainDiagHook_apply, hookLength_transpose]

/-- Main diagonal hook lengths strictly decrease on `{i | i < μ.durfee}`. -/
theorem strictAntiOn_mainDiagHook (μ : YoungDiagram) :
    StrictAntiOn μ.mainDiagHook (Set.Iio μ.durfee) := by
  intro i hi j hj hij
  rw [mainDiagHook_eq_frobeniusArm_add_frobeniusLeg_add_one,
    mainDiagHook_eq_frobeniusArm_add_frobeniusLeg_add_one]
  have ha := μ.strictAntiOn_frobeniusArm hi hj hij
  have hb := μ.strictAntiOn_frobeniusLeg hi hj hij
  omega

/-- For a self-conjugate Young diagram `μ`, `μ.mainDiagHook i = 2 * μ.frobeniusArm i + 1`. -/
theorem IsSelfConjugate.mainDiagHook_eq_two_mul_frobeniusArm_add_one {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) (i : ℕ) :
    μ.mainDiagHook i = 2 * μ.frobeniusArm i + 1 := by
  rw [mainDiagHook_eq_frobeniusArm_add_frobeniusLeg_add_one, hμ.frobeniusLeg_eq_frobeniusArm]
  omega

/-- For a self-conjugate Young diagram `μ` and `i < μ.durfee`,
`μ.mainDiagHook i + 2 * i + 1 = 2 * μ.rowLen i`. -/
theorem IsSelfConjugate.mainDiagHook_add_two_mul_add_one {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) {i : ℕ} (hi : i < μ.durfee) :
    μ.mainDiagHook i + 2 * i + 1 = 2 * μ.rowLen i := by
  have hdd := mem_iff_lt_rowLen.mp (lt_durfee_iff.mp hi)
  rw [hμ.mainDiagHook_eq_two_mul_frobeniusArm_add_one, frobeniusArm_eq_rowLen_sub]
  omega

/-- Every main diagonal hook length of a self-conjugate Young diagram is odd. -/
theorem IsSelfConjugate.odd_mainDiagHook {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) (i : ℕ) :
    Odd (μ.mainDiagHook i) := by
  rw [hμ.mainDiagHook_eq_two_mul_frobeniusArm_add_one]
  exact ⟨μ.frobeniusArm i, rfl⟩

/-- The finite set `MD(μ)` of **main diagonal hook lengths** of `μ`:
`{μ.mainDiagHook i | 0 ≤ i < μ.durfee}`. -/
def mainDiagHooks (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range μ.durfee).image μ.mainDiagHook

/-- Definitional formula for `YoungDiagram.mainDiagHooks`. -/
theorem mainDiagHooks_def (μ : YoungDiagram) :
    μ.mainDiagHooks = (Finset.range μ.durfee).image μ.mainDiagHook := rfl

/-- Membership characterization for `YoungDiagram.mainDiagHooks`. -/
@[simp, grind =]
theorem mem_mainDiagHooks_iff {μ : YoungDiagram} {h : ℕ} :
    h ∈ μ.mainDiagHooks ↔ ∃ i < μ.durfee, μ.mainDiagHook i = h := by
  simp [mainDiagHooks_def]

/-- The cardinality of `μ.mainDiagHooks` equals `μ.durfee`. -/
@[simp]
theorem card_mainDiagHooks (μ : YoungDiagram) : μ.mainDiagHooks.card = μ.durfee := by
  rw [mainDiagHooks_def, Finset.card_image_of_injOn, Finset.card_range]
  exact fun _ hi _ hj ↦
    μ.strictAntiOn_mainDiagHook.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

/-- The empty Young diagram has no main diagonal hooks. -/
@[simp]
theorem mainDiagHooks_bot : (⊥ : YoungDiagram).mainDiagHooks = ∅ := by
  simp [mainDiagHooks_def]

/-- `μ.mainDiagHooks = ∅` if and only if `μ = ⊥`. -/
@[simp]
theorem mainDiagHooks_eq_empty_iff {μ : YoungDiagram} : μ.mainDiagHooks = ∅ ↔ μ = ⊥ := by
  rw [← Finset.card_eq_zero, card_mainDiagHooks, durfee_eq_zero_iff]

/-- Transposition leaves `mainDiagHooks` invariant. -/
@[simp]
theorem mainDiagHooks_transpose (μ : YoungDiagram) :
    μ.transpose.mainDiagHooks = μ.mainDiagHooks := by
  ext h; simp

/-- Every element of `μ.mainDiagHooks` is strictly positive. -/
theorem pos_of_mem_mainDiagHooks {μ : YoungDiagram} {h : ℕ} (hh : h ∈ μ.mainDiagHooks) :
    0 < h := by
  rcases mem_mainDiagHooks_iff.mp hh with ⟨i, -, rfl⟩
  exact μ.hookLength_pos (i, i)

/-- Every main diagonal hook length in `MD(μ)` of a self-conjugate diagram `μ` is odd. -/
theorem IsSelfConjugate.odd_of_mem_mainDiagHooks {μ : YoungDiagram} (hμ : μ.IsSelfConjugate)
    {h : ℕ} (hh : h ∈ μ.mainDiagHooks) : Odd h := by
  rcases mem_mainDiagHooks_iff.mp hh with ⟨i, -, rfl⟩
  exact hμ.odd_mainDiagHook i

/-- The `i`-th element of `μ.mainDiagHooks` in strictly decreasing order equals
`μ.mainDiagHook i`. -/
theorem betaDescElem_mainDiagHooks {μ : YoungDiagram} {i : ℕ}
    (hi : i < μ.mainDiagHooks.card) :
    betaDescElem μ.mainDiagHooks ⟨i, hi⟩ = μ.mainDiagHook i := by
  have hfun : (fun k : Fin μ.mainDiagHooks.card ↦ μ.mainDiagHook (Fin.rev k)) =
      ⇑(μ.mainDiagHooks.orderEmbOfFin rfl) := Finset.orderEmbOfFin_unique rfl
    (fun k ↦ mem_mainDiagHooks_iff.mpr ⟨Fin.rev k, μ.card_mainDiagHooks ▸ (Fin.rev k).isLt, rfl⟩)
    (fun k₁ k₂ hlt ↦ μ.strictAntiOn_mainDiagHook
      (μ.card_mainDiagHooks ▸ (Fin.rev k₂).isLt)
      (μ.card_mainDiagHooks ▸ (Fin.rev k₁).isLt) (Fin.rev_lt_rev.mpr hlt))
  have hcongr := congrFun hfun (Fin.rev ⟨i, hi⟩)
  rw [betaDescElem_apply, ← hcongr, Fin.rev_rev]

/-- **Main-diagonal size identity**: the size of any Young diagram `μ` equals the sum of its main
diagonal hook lengths, `μ.card = ∑ h ∈ μ.mainDiagHooks, h`. -/
theorem card_eq_sum_mainDiagHooks (μ : YoungDiagram) :
    μ.card = ∑ h ∈ μ.mainDiagHooks, h := by
  have hsum : ∑ h ∈ μ.mainDiagHooks, h = ∑ i ∈ Finset.range μ.durfee, μ.mainDiagHook i :=
    Finset.sum_image fun _ hi _ hj ↦
      μ.strictAntiOn_mainDiagHook.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have hcongr : ∑ i ∈ Finset.range μ.durfee, μ.mainDiagHook i =
      μ.durfee + ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i + μ.frobeniusLeg i) := by
    simp_rw [mainDiagHook_eq_frobeniusArm_add_frobeniusLeg_add_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      add_comm]
  rw [hsum, hcongr, card_eq_durfee_add_sum_frobenius]

end YoungDiagram

namespace Nat.Partition

/-- **Main-diagonal size identity for partitions**: for any integer partition `p : n.Partition`, the
sum of the main diagonal hook lengths of `YoungDiagram.ofPartition p` equals `n`. -/
theorem sum_mainDiagHooks_eq {n : ℕ} (p : n.Partition) :
    ∑ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks, h = n := by
  rw [← YoungDiagram.card_eq_sum_mainDiagHooks, YoungDiagram.card_ofPartition p]

end Nat.Partition

namespace YoungDiagram

/-! ### Bijective Reconstruction from Odd Sets and Distinct First $s(\mu)$ Parts -/

/-- Reconstructs a self-conjugate Young diagram from a finite set `S` of odd positive integers via
its Frobenius symbol `{ (h - 1) / 2 | h ∈ S }`. -/
def ofMainDiagHooks (S : Finset ℕ) : YoungDiagram :=
  ofFrobeniusSets (S.image (· / 2)) (S.image (· / 2)) rfl

/-- Definitional formula for `YoungDiagram.ofMainDiagHooks`. -/
theorem ofMainDiagHooks_def (S : Finset ℕ) :
    ofMainDiagHooks S = ofFrobeniusSets (S.image (· / 2)) (S.image (· / 2)) rfl := rfl

/-- Every diagram constructed by `YoungDiagram.ofMainDiagHooks` is self-conjugate. -/
theorem isSelfConjugate_ofMainDiagHooks (S : Finset ℕ) :
    (ofMainDiagHooks S).IsSelfConjugate :=
  (isSelfConjugate_ofFrobeniusSets_iff rfl).mpr rfl

/-- Reconstructing from `∅` produces the empty Young diagram `⊥`. -/
@[simp]
theorem ofMainDiagHooks_empty : ofMainDiagHooks ∅ = ⊥ := by
  simp [ofMainDiagHooks_def]

private theorem div_two_injOn_odd {S : Finset ℕ} (hS : ∀ h ∈ S, Odd h) :
    Set.InjOn (· / 2) (S : Set ℕ) := by
  intro a ha b hb hab
  obtain ⟨ka, rfl⟩ := hS a ha
  obtain ⟨kb, rfl⟩ := hS b hb
  dsimp only at hab
  omega

/-- For any finite set `S` of odd positive integers, `(ofMainDiagHooks S).durfee = S.card`. -/
theorem durfee_ofMainDiagHooks {S : Finset ℕ} (hS : ∀ h ∈ S, Odd h) :
    (ofMainDiagHooks S).durfee = S.card := by
  rw [ofMainDiagHooks_def, durfee_ofFrobeniusSets,
    Finset.card_image_of_injOn (div_two_injOn_odd hS)]

/-- For any finite set `S` of odd positive integers, `(ofMainDiagHooks S).mainDiagHooks = S`. -/
theorem mainDiagHooks_ofMainDiagHooks {S : Finset ℕ} (hS : ∀ h ∈ S, Odd h) :
    (ofMainDiagHooks S).mainDiagHooks = S := by
  let μ := ofMainDiagHooks S
  have hsc : μ.IsSelfConjugate := isSelfConjugate_ofMainDiagHooks S
  have htop : μ.frobeniusTop = S.image (· / 2) := by
    dsimp only [μ]; rw [ofMainDiagHooks_def, frobeniusTop_ofFrobeniusSets]
  refine Finset.eq_of_subset_of_card_le (fun h hh ↦ ?_) (by rw [card_mainDiagHooks,
    durfee_ofMainDiagHooks hS])
  obtain ⟨i, hi, rfl⟩ := mem_mainDiagHooks_iff.mp hh
  rw [hsc.mainDiagHook_eq_two_mul_frobeniusArm_add_one]
  have ha : μ.frobeniusArm i ∈ S.image (· / 2) := htop ▸ mem_frobeniusTop_iff.mpr ⟨i, hi, rfl⟩
  obtain ⟨x, hxS, hxa⟩ := Finset.mem_image.mp ha
  obtain ⟨k, rfl⟩ := hS x hxS
  have hk : k = μ.frobeniusArm i := by omega
  rwa [← hk]

/-- Reconstructing a self-conjugate Young diagram from its `mainDiagHooks` recovers it. -/
theorem ofMainDiagHooks_mainDiagHooks {μ : YoungDiagram} (hμ : μ.IsSelfConjugate) :
    ofMainDiagHooks μ.mainDiagHooks = μ := by
  have htop : μ.mainDiagHooks.image (· / 2) = μ.frobeniusTop := by
    ext a
    simp only [Finset.mem_image, mem_mainDiagHooks_iff, mem_frobeniusTop_iff]
    constructor
    · rintro ⟨h, ⟨i, hi, rfl⟩, rfl⟩
      rw [hμ.mainDiagHook_eq_two_mul_frobeniusArm_add_one]
      exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨μ.mainDiagHook i, ⟨i, hi, rfl⟩, ?_⟩
      rw [hμ.mainDiagHook_eq_two_mul_frobeniusArm_add_one]; omega
  apply eq_of_frobeniusTop_eq_and_frobeniusBot_eq
  · rw [ofMainDiagHooks_def, frobeniusTop_ofFrobeniusSets, htop]
  · rw [ofMainDiagHooks_def, frobeniusBot_ofFrobeniusSets, htop, hμ.frobeniusBot_eq_frobeniusTop]

/-- Two self-conjugate Young diagrams with equal `mainDiagHooks` are equal. -/
theorem eq_of_mainDiagHooks_eq {μ ν : YoungDiagram} (hμ : μ.IsSelfConjugate)
    (hν : ν.IsSelfConjugate) (heq : μ.mainDiagHooks = ν.mainDiagHooks) : μ = ν := by
  rw [← ofMainDiagHooks_mainDiagHooks hμ, ← ofMainDiagHooks_mainDiagHooks hν, heq]

/-- Size of `ofMainDiagHooks S` for any finite set `S` of odd positive integers. -/
theorem card_ofMainDiagHooks {S : Finset ℕ} (hS : ∀ h ∈ S, Odd h) :
    (ofMainDiagHooks S).card = ∑ h ∈ S, h := by
  rw [card_eq_sum_mainDiagHooks, mainDiagHooks_ofMainDiagHooks hS]

/-- **Self-conjugate odd-set bijection**: self-conjugate Young diagrams correspond bijectively to
finite subsets of odd positive integers. -/
def selfConjugateEquivOddFinset :
    {μ : YoungDiagram // μ.IsSelfConjugate} ≃ {S : Finset ℕ // ∀ h ∈ S, Odd h} where
  toFun μ := ⟨μ.val.mainDiagHooks, fun _ ↦ μ.property.odd_of_mem_mainDiagHooks⟩
  invFun S := ⟨ofMainDiagHooks S.val, isSelfConjugate_ofMainDiagHooks S.val⟩
  left_inv μ := Subtype.ext (ofMainDiagHooks_mainDiagHooks μ.property)
  right_inv S := Subtype.ext (mainDiagHooks_ofMainDiagHooks S.property)

/-- Forward evaluation of `YoungDiagram.selfConjugateEquivOddFinset`. -/
@[simp]
theorem selfConjugateEquivOddFinset_apply (μ : {μ : YoungDiagram // μ.IsSelfConjugate}) :
    (selfConjugateEquivOddFinset μ : Finset ℕ) = μ.val.mainDiagHooks := rfl

/-- Inverse evaluation of `YoungDiagram.selfConjugateEquivOddFinset`. -/
@[simp]
theorem selfConjugateEquivOddFinset_symm_apply (S : {S : Finset ℕ // ∀ h ∈ S, Odd h}) :
    ((selfConjugateEquivOddFinset.symm S : {μ : YoungDiagram // μ.IsSelfConjugate}) :
      YoungDiagram) = ofMainDiagHooks S.val := rfl

end YoungDiagram

namespace Nat.Partition

/-- Canonical graded bijection between self-conjugate integer partitions `(n, p)` and
self-conjugate Young diagrams. -/
def selfConjugateEquivYoungDiagram :
    (Σ n : ℕ, {p : n.Partition // p.IsSelfConjugate}) ≃
      {μ : YoungDiagram // μ.IsSelfConjugate} where
  toFun x := ⟨YoungDiagram.ofPartition x.2.val, isSelfConjugate_iff_ofPartition.mp x.2.property⟩
  invFun μ := ⟨μ.val.card, ⟨TauCeti.shapePartition μ.val, by
    rw [isSelfConjugate_iff_ofPartition, TauCeti.ofPartition_shapePartition]
    exact μ.property⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨p, hp⟩⟩
    have key : ∀ {m : ℕ} (hm : m = n) (q : m.Partition) (hq : q.IsSelfConjugate),
        q.parts = p.parts →
        (⟨m, ⟨q, hq⟩⟩ : Σ k : ℕ, {r : k.Partition // r.IsSelfConjugate}) = ⟨n, ⟨p, hp⟩⟩ := by
      rintro m rfl q hq hparts
      exact congrArg (fun r ↦ (⟨m, r⟩ : Σ k : ℕ, {r : k.Partition // r.IsSelfConjugate}))
        (Subtype.ext (Nat.Partition.ext hparts))
    exact key (YoungDiagram.card_ofPartition p) _ _ (by simp)
  right_inv μ := Subtype.ext (TauCeti.ofPartition_shapePartition μ.val)

/-- Forward evaluation of `Nat.Partition.selfConjugateEquivYoungDiagram`. -/
@[simp]
theorem selfConjugateEquivYoungDiagram_apply
    (x : Σ n : ℕ, {p : n.Partition // p.IsSelfConjugate}) :
    (selfConjugateEquivYoungDiagram x : YoungDiagram) = YoungDiagram.ofPartition x.2.val := rfl

/-- Inverse evaluation size of `Nat.Partition.selfConjugateEquivYoungDiagram`. -/
@[simp]
theorem selfConjugateEquivYoungDiagram_symm_fst
    (μ : {μ : YoungDiagram // μ.IsSelfConjugate}) :
    (selfConjugateEquivYoungDiagram.symm μ).1 = μ.val.card := rfl

/-- **Self-conjugate odd-set bijection for integer partitions**: graded self-conjugate partitions
`(n, p)` correspond bijectively to finite subsets `S` of odd positive integers (with `n = ∑ S`). -/
def selfConjugateEquivOddFinset :
    (Σ n : ℕ, {p : n.Partition // p.IsSelfConjugate}) ≃ {S : Finset ℕ // ∀ h ∈ S, Odd h} :=
  selfConjugateEquivYoungDiagram.trans YoungDiagram.selfConjugateEquivOddFinset

/-- Forward evaluation of `Nat.Partition.selfConjugateEquivOddFinset`. -/
@[simp]
theorem selfConjugateEquivOddFinset_apply
    (x : Σ n : ℕ, {p : n.Partition // p.IsSelfConjugate}) :
    (selfConjugateEquivOddFinset x : Finset ℕ) = (YoungDiagram.ofPartition x.2.val).mainDiagHooks :=
  rfl

/-- Inverse evaluation size of `Nat.Partition.selfConjugateEquivOddFinset`. -/
@[simp]
theorem selfConjugateEquivOddFinset_symm_fst (S : {S : Finset ℕ // ∀ h ∈ S, Odd h}) :
    (selfConjugateEquivOddFinset.symm S).1 = (YoungDiagram.ofMainDiagHooks S.val).card := rfl

end Nat.Partition

namespace YoungDiagram

/-- A Young diagram `μ` has **distinct first `s(μ)` parts** if its row lengths are strictly
decreasing on `{i | i < μ.durfee}`. -/
def HasDistinctDurfeeParts (μ : YoungDiagram) : Prop :=
  StrictAntiOn μ.rowLen (Set.Iio μ.durfee)

/-- Definitional characterization of `YoungDiagram.HasDistinctDurfeeParts`. -/
theorem hasDistinctDurfeeParts_def (μ : YoungDiagram) :
    μ.HasDistinctDurfeeParts ↔ StrictAntiOn μ.rowLen (Set.Iio μ.durfee) := Iff.rfl

/-- Characterization of `YoungDiagram.HasDistinctDurfeeParts`. -/
@[simp, grind =]
theorem hasDistinctDurfeeParts_iff {μ : YoungDiagram} :
    μ.HasDistinctDurfeeParts ↔ StrictAntiOn μ.rowLen (Set.Iio μ.durfee) := Iff.rfl

/-- Constructive decidability of `YoungDiagram.HasDistinctDurfeeParts`. -/
instance instDecidableHasDistinctDurfeeParts (μ : YoungDiagram) :
    Decidable μ.HasDistinctDurfeeParts :=
  decidable_of_iff (∀ i < μ.durfee, ∀ j < μ.durfee, i < j → μ.rowLen j < μ.rowLen i)
    (by simp [HasDistinctDurfeeParts, StrictAntiOn])

/-- `HasDistinctDurfeeParts` is equivalent to `rowLen` being injective on `{i | i < μ.durfee}`. -/
theorem hasDistinctDurfeeParts_iff_injOn {μ : YoungDiagram} :
    μ.HasDistinctDurfeeParts ↔ Set.InjOn μ.rowLen (Set.Iio μ.durfee) := by
  refine ⟨fun h ↦ h.injOn, fun hinj i _ j _ hij ↦ ?_⟩
  exact lt_of_le_of_ne (μ.rowLen_anti i j hij.le) fun hne ↦ hij.ne (hinj ‹_› ‹_› hne.symm)

/-- `HasDistinctDurfeeParts` holds iff consecutive rows `< μ.durfee` strictly decrease. -/
theorem hasDistinctDurfeeParts_iff_succ_lt {μ : YoungDiagram} :
    μ.HasDistinctDurfeeParts ↔ ∀ i : ℕ, i + 1 < μ.durfee → μ.rowLen (i + 1) < μ.rowLen i := by
  refine ⟨fun h i hi ↦ h (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i), fun h i _ j hj hij ↦ ?_⟩
  have h1 : μ.rowLen (i + 1) < μ.rowLen i := h i (lt_of_le_of_lt hij hj)
  exact (μ.rowLen_anti (i + 1) j hij).trans_lt h1

/-- Every strict partition automatically has distinct first `s(μ)` parts. -/
theorem IsStrictPartition.hasDistinctDurfeeParts {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    μ.HasDistinctDurfeeParts := fun i hi _ _ hij ↦ by
  rw [isStrictPartition_iff] at hμ
  exact hμ i _ hij (Nat.lt_of_le_of_lt i.zero_le (mem_iff_lt_rowLen.mp (lt_durfee_iff.mp hi)))

/-- For a self-conjugate diagram `μ` and indices `i < j < μ.durfee`,
`μ.mainDiagHook i - μ.mainDiagHook j = 2 * (μ.rowLen i - μ.rowLen j) + 2 * (j - i)`. -/
theorem IsSelfConjugate.mainDiagHook_sub_mainDiagHook {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) {i j : ℕ} (hi : i < μ.durfee) (hj : j < μ.durfee) (hij : i < j) :
    μ.mainDiagHook i - μ.mainDiagHook j = 2 * (μ.rowLen i - μ.rowLen j) + 2 * (j - i) := by
  have h1 := hμ.mainDiagHook_add_two_mul_add_one hi
  have h2 := hμ.mainDiagHook_add_two_mul_add_one hj
  have hanti := μ.rowLen_anti i j hij.le
  omega

/-- **Distinct Durfee parts via main diagonal hooks**: a self-conjugate Young diagram `μ` has
distinct first `s(μ)` parts iff any two main diagonal hooks `h₂ < h₁` satisfy `4 ≤ h₁ - h₂`. -/
theorem IsSelfConjugate.hasDistinctDurfeeParts_iff_four_le_sub {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) :
    μ.HasDistinctDurfeeParts ↔
      ∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, h₂ < h₁ → 4 ≤ h₁ - h₂ := by
  rw [hasDistinctDurfeeParts_iff]
  constructor
  · intro hanti h₁ hh₁ h₂ hh₂ hlt
    obtain ⟨i, hi, rfl⟩ := mem_mainDiagHooks_iff.mp hh₁
    obtain ⟨j, hj, rfl⟩ := mem_mainDiagHooks_iff.mp hh₂
    have hij : i < j := by
      by_contra! hji
      rcases eq_or_lt_of_le hji with rfl | hjlt
      · exact hlt.ne rfl
      · exact (μ.strictAntiOn_mainDiagHook hj hi hjlt).not_gt hlt
    have hrow : μ.rowLen j < μ.rowLen i := hanti hi hj hij
    rw [hμ.mainDiagHook_sub_mainDiagHook hi hj hij]
    omega
  · intro hgap i hi j hj hij
    have hgap_succ : ∀ k, k + 1 < μ.durfee → μ.rowLen (k + 1) < μ.rowLen k := by
      intro k hk
      have hk1 := mem_mainDiagHooks_iff.mpr ⟨k, Nat.lt_of_succ_lt hk, rfl⟩
      have hk2 := mem_mainDiagHooks_iff.mpr ⟨k + 1, hk, rfl⟩
      have hklt := μ.strictAntiOn_mainDiagHook (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
      have h4k := hgap _ hk1 _ hk2 hklt
      have hsub := hμ.mainDiagHook_sub_mainDiagHook (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
      omega
    exact (μ.rowLen_anti (i + 1) j hij).trans_lt (hgap_succ i (lt_of_le_of_lt hij hj))

/-- Consecutive-hook characterization of `HasDistinctDurfeeParts` for self-conjugate diagrams. -/
theorem IsSelfConjugate.hasDistinctDurfeeParts_iff_succ_diff {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) :
    μ.HasDistinctDurfeeParts ↔
      ∀ i : ℕ, i + 1 < μ.durfee → 4 ≤ μ.mainDiagHook i - μ.mainDiagHook (i + 1) := by
  rw [hasDistinctDurfeeParts_iff_succ_lt]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  have hsub := hμ.mainDiagHook_sub_mainDiagHook (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
  omega

/-! ### Ford–Mai–Sze Characterization of Self-Conjugate $t$-Cores -/

private theorem intBetaNumber_mem_range_iff_one_sub_notMem {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) (z : ℤ) :
    z ∈ Set.range μ.intBetaNumber ↔ 1 - z ∉ Set.range μ.intBetaNumber := by
  constructor
  · rintro ⟨k, rfl⟩ ⟨j, hj⟩
    have hcol : μ.colLen j = μ.rowLen j := hμ.colLen_eq_rowLen j
    have hne := μ.rowLen_add_colLen_ne_add_add_one k j
    simp_rw [intBetaNumber_apply] at hj
    omega
  · intro hnot
    have hex : ∃ k : ℕ, μ.intBetaNumber k ≤ z := ⟨μ.colLen 0 + (-z).toNat, by
      rw [intBetaNumber_eq_neg_of_colLen_le μ (Nat.le_add_right _ _)]; omega⟩
    classical
    let k₀ := Nat.find hex
    have hk₀ : μ.intBetaNumber k₀ ≤ z := Nat.find_spec hex
    rcases eq_or_lt_of_le hk₀ with heq | hlt
    · exact ⟨k₀, heq⟩
    · rw [intBetaNumber_apply] at hlt
      let j₀ := (z + (k₀ : ℤ) - 1).toNat
      have hj₀ : (j₀ : ℤ) = z + (k₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
      have hcol_le : μ.colLen j₀ ≤ k₀ :=
        not_lt.mp (mt mem_iff_lt_colLen.mpr (by rw [mem_iff_lt_rowLen]; omega))
      have hk₀_le : k₀ ≤ μ.colLen j₀ := by
        rcases eq_or_ne k₀ 0 with hk0 | hkpos
        · omega
        · have hprev := Nat.find_min hex (by omega : k₀ - 1 < k₀)
          rw [intBetaNumber_apply] at hprev
          have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : j₀ < μ.rowLen (k₀ - 1)))
          omega
      have heqcol : μ.colLen j₀ = k₀ := le_antisymm hcol_le hk₀_le
      rw [hμ.colLen_eq_rowLen j₀] at heqcol
      exact False.elim (hnot ⟨j₀, by rw [intBetaNumber_apply, heqcol]; omega⟩)

private theorem exists_two_mul_intBetaNumber_sub_one_eq_nat_iff {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) {h : ℕ} (hodd : Odd h) :
    (∃ i : ℕ, 2 * μ.intBetaNumber i - 1 = (h : ℤ)) ↔ h ∈ μ.mainDiagHooks := by
  constructor
  · rintro ⟨i, hi⟩
    have hi_dur : i < μ.durfee := by
      rw [lt_durfee_iff, mem_iff_lt_rowLen]; rw [intBetaNumber_apply] at hi; omega
    refine mem_mainDiagHooks_iff.mpr ⟨i, hi_dur, ?_⟩
    have hmain := hμ.mainDiagHook_add_two_mul_add_one hi_dur
    rw [intBetaNumber_apply] at hi; omega
  · intro hh
    obtain ⟨i, hi, rfl⟩ := mem_mainDiagHooks_iff.mp hh
    refine ⟨i, ?_⟩
    have hmain := hμ.mainDiagHook_add_two_mul_add_one hi
    rw [intBetaNumber_apply]; omega

private theorem exists_two_mul_intBetaNumber_sub_one_eq_neg_nat_iff {μ : YoungDiagram}
    (hμ : μ.IsSelfConjugate) {h : ℕ} (hodd : Odd h) :
    (∃ i : ℕ, 2 * μ.intBetaNumber i - 1 = -(h : ℤ)) ↔ h ∉ μ.mainDiagHooks := by
  have ⟨k, hk⟩ := hodd
  have heq : (∃ i : ℕ, 2 * μ.intBetaNumber i - 1 = -(h : ℤ)) ↔
      -(k : ℤ) ∈ Set.range μ.intBetaNumber := by
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩
  rw [heq, intBetaNumber_mem_range_iff_one_sub_notMem hμ,
    ← exists_two_mul_intBetaNumber_sub_one_eq_nat_iff hμ hodd]
  constructor
  · intro hn ⟨i, hi⟩; exact hn ⟨i, by omega⟩
  · intro hn ⟨i, hi⟩; exact hn ⟨i, by omega⟩

/-- **Ford–Mai–Sze characterization of self-conjugate $t$-cores**: for any self-conjugate Young
diagram `μ` and any `t : ℕ`, `μ` is a $t$-core if and only if
1. for every `h ∈ μ.mainDiagHooks` with `2 * t < h`, `h - 2 * t ∈ μ.mainDiagHooks`, and
2. for all `h₁, h₂ ∈ μ.mainDiagHooks`, `2 * t` does not divide `h₁ + h₂`. -/
theorem IsSelfConjugate.isCore_iff_mainDiagHooks {μ : YoungDiagram} (hμ : μ.IsSelfConjugate)
    (t : ℕ) :
    μ.IsCore t ↔
      (∀ h ∈ μ.mainDiagHooks, 2 * t < h → h - 2 * t ∈ μ.mainDiagHooks) ∧
        (∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, ¬ (2 * t ∣ h₁ + h₂)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [isCore_zero, mul_zero, Nat.sub_zero, zero_dvd_iff, true_iff]
    refine ⟨fun _ hh _ ↦ hh, fun h₁ hh₁ h₂ _ ↦ ?_⟩
    have := pos_of_mem_mainDiagHooks hh₁
    omega
  · rw [isCore_iff_intBetaNumber_sub_mem ht]
    constructor
    · intro hsub
      have hodd_step : ∀ h ∈ μ.mainDiagHooks, 2 * t < h → h - 2 * t ∈ μ.mainDiagHooks := by
        intro h hh hlt
        have hodd := hμ.odd_of_mem_mainDiagHooks hh
        have hodd' : Odd (h - 2 * t) := by
          obtain ⟨k, rfl⟩ := hodd
          exact ⟨k - t, by omega⟩
        obtain ⟨i, hi⟩ := (exists_two_mul_intBetaNumber_sub_one_eq_nat_iff hμ hodd).mpr hh
        obtain ⟨j, hj⟩ := hsub i
        exact (exists_two_mul_intBetaNumber_sub_one_eq_nat_iff hμ hodd').mp ⟨j, by omega⟩
      have hpair : ∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, ¬ (h₁ + h₂ = 2 * t) := by
        intro h₁ hh₁ h₂ hh₂ hsum
        have hodd₁ := hμ.odd_of_mem_mainDiagHooks hh₁
        have hodd₂ := hμ.odd_of_mem_mainDiagHooks hh₂
        obtain ⟨i, hi⟩ := (exists_two_mul_intBetaNumber_sub_one_eq_nat_iff hμ hodd₁).mpr hh₁
        obtain ⟨j, hj⟩ := hsub i
        have hmem_neg : ∃ m : ℕ, 2 * μ.intBetaNumber m - 1 = -(h₂ : ℤ) := ⟨j, by omega⟩
        exact ((exists_two_mul_intBetaNumber_sub_one_eq_neg_nat_iff hμ hodd₂).mp hmem_neg) hh₂
      refine ⟨hodd_step, fun h₁ hh₁ h₂ hh₂ ⟨k, hk⟩ ↦ ?_⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · have := pos_of_mem_mainDiagHooks hh₁; omega
      · suffices ∀ k ≥ 1, ∀ x ∈ μ.mainDiagHooks, ∀ y ∈ μ.mainDiagHooks, x + y = 2 * t * k →
            False from this k (Nat.pos_of_ne_zero hk0) h₁ hh₁ h₂ hh₂ hk
        intro m hm
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro x hx y hy hxy
          have hstep_mul : ∀ hm2 : 2 ≤ m, 2 * t * m = 2 * t * (m - 1) + 2 * t := fun hm2 ↦ by
            have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
            calc 2 * t * m = 2 * t * (m - 1 + 1) := by rw [hm1]
              _ = 2 * t * (m - 1) + 2 * t := Nat.mul_succ (2 * t) (m - 1)
          have hge_four : ∀ hm2 : 2 ≤ m, 4 * t ≤ 2 * t * m := fun hm2 ↦ by
            have := Nat.mul_le_mul_left (2 * t) hm2
            omega
          rcases lt_or_ge x (2 * t) with hxlt | hxge
          · rcases lt_or_ge y (2 * t) with hylt | hyge
            · have hm1 : m = 1 := by
                rcases eq_or_lt_of_le hm with rfl | hmgt
                · rfl
                · have := hge_four hmgt; omega
              subst hm1; rw [mul_one] at hxy; exact hpair x hx y hy hxy
            · have hgt : 2 * t < y := by
                rcases eq_or_lt_of_le hyge with rfl | hygt
                · obtain ⟨a, ha⟩ := hμ.odd_of_mem_mainDiagHooks hy; omega
                · exact hygt
              have hy' := hodd_step y hy hgt
              have hm1 : 2 ≤ m := by
                rcases eq_or_lt_of_le hm with rfl | hmgt
                · rw [mul_one] at hxy; have := pos_of_mem_mainDiagHooks hx; omega
                · exact hmgt
              have hm_eq := hstep_mul hm1
              exact ih (m - 1) (by omega) (by omega) x hx (y - 2 * t) hy' (by omega)
          · have hgt : 2 * t < x := by
              rcases eq_or_lt_of_le hxge with rfl | hxgt
              · obtain ⟨a, ha⟩ := hμ.odd_of_mem_mainDiagHooks hx; omega
              · exact hxgt
            have hx' := hodd_step x hx hgt
            have hm1 : 2 ≤ m := by
              rcases eq_or_lt_of_le hm with rfl | hmgt
              · rw [mul_one] at hxy; have := pos_of_mem_mainDiagHooks hy; omega
              · exact hmgt
            have hm_eq := hstep_mul hm1
            exact ih (m - 1) (by omega) (by omega) (x - 2 * t) hx' y hy (by omega)
    · rintro ⟨hsub, hndvd⟩ i
      have hbi : ∃ k : ℕ, 0 < 2 * k + 1 ∧
          ((2 * μ.intBetaNumber i - 1 = ((2 * k + 1 : ℕ) : ℤ)) ∨
           (2 * μ.intBetaNumber i - 1 = -((2 * k + 1 : ℕ) : ℤ))) := by
        rcases le_or_gt 1 (μ.intBetaNumber i) with hpos | hneg
        · refine ⟨(μ.intBetaNumber i - 1).toNat, Nat.succ_pos _, Or.inl ?_⟩
          have := Int.toNat_of_nonneg (by omega : 0 ≤ μ.intBetaNumber i - 1)
          omega
        · refine ⟨(-μ.intBetaNumber i).toNat, Nat.succ_pos _, Or.inr ?_⟩
          have := Int.toNat_of_nonneg (by omega : 0 ≤ -μ.intBetaNumber i)
          omega
      rcases hbi with ⟨k, _, hpos | hneg⟩
      · have hh : 2 * k + 1 ∈ μ.mainDiagHooks :=
          (exists_two_mul_intBetaNumber_sub_one_eq_nat_iff hμ ⟨k, rfl⟩).mp ⟨i, hpos⟩
        rcases lt_trichotomy (2 * t) (2 * k + 1) with hgt | heq | hlt
        · have hh' := hsub _ hh hgt
          have hodd' : Odd (2 * k + 1 - 2 * t) := ⟨k - t, by omega⟩
          obtain ⟨j, hj⟩ :=
            (exists_two_mul_intBetaNumber_sub_one_eq_nat_iff hμ hodd').mpr hh'
          exact ⟨j, by omega⟩
        · omega
        · have hodd' : Odd (2 * t - (2 * k + 1)) := ⟨t - k - 1, by omega⟩
          have hnot : 2 * t - (2 * k + 1) ∉ μ.mainDiagHooks := fun hmem ↦
            hndvd _ hh _ hmem ⟨1, by omega⟩
          obtain ⟨j, hj⟩ :=
            (exists_two_mul_intBetaNumber_sub_one_eq_neg_nat_iff hμ hodd').mpr hnot
          exact ⟨j, by omega⟩
      · have hnot : 2 * k + 1 ∉ μ.mainDiagHooks :=
          (exists_two_mul_intBetaNumber_sub_one_eq_neg_nat_iff hμ ⟨k, rfl⟩).mp ⟨i, hneg⟩
        have hnot' : 2 * k + 1 + 2 * t ∉ μ.mainDiagHooks := fun hmem ↦
          hnot (by simpa using hsub _ hmem (by omega))
        have hodd' : Odd (2 * k + 1 + 2 * t) := ⟨k + t, by omega⟩
        obtain ⟨j, hj⟩ :=
          (exists_two_mul_intBetaNumber_sub_one_eq_neg_nat_iff hμ hodd').mpr hnot'
        exact ⟨j, by omega⟩

/-- **Ford–Mai–Sze characterization for self-conjugate `(s, t)`-cores**. -/
theorem IsSelfConjugate.isPairCore_iff_mainDiagHooks {μ : YoungDiagram} (hμ : μ.IsSelfConjugate)
    (s t : ℕ) :
    μ.IsPairCore s t ↔
      ((∀ h ∈ μ.mainDiagHooks, 2 * s < h → h - 2 * s ∈ μ.mainDiagHooks) ∧
       (∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, ¬ (2 * s ∣ h₁ + h₂))) ∧
      ((∀ h ∈ μ.mainDiagHooks, 2 * t < h → h - 2 * t ∈ μ.mainDiagHooks) ∧
       (∀ h₁ ∈ μ.mainDiagHooks, ∀ h₂ ∈ μ.mainDiagHooks, ¬ (2 * t ∣ h₁ + h₂))) := by
  rw [isPairCore_iff, hμ.isCore_iff_mainDiagHooks s, hμ.isCore_iff_mainDiagHooks t]

end YoungDiagram

namespace Nat.Partition

/-- **Ford–Mai–Sze characterization of self-conjugate $t$-core partitions**. -/
theorem IsSelfConjugate.isCore_iff_mainDiagHooks {n : ℕ} {p : n.Partition}
    (hp : p.IsSelfConjugate) (t : ℕ) :
    p.IsCore t ↔
      (∀ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
        2 * t < h → h - 2 * t ∈ (YoungDiagram.ofPartition p).mainDiagHooks) ∧
      (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
        ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks, ¬ (2 * t ∣ h₁ + h₂)) := by
  rw [isCore_iff, (isSelfConjugate_iff_ofPartition.mp hp).isCore_iff_mainDiagHooks t]

/-- **Ford–Mai–Sze characterization of self-conjugate `(s, t)`-core partitions**. -/
theorem IsSelfConjugate.isPairCore_iff_mainDiagHooks {n : ℕ} {p : n.Partition}
    (hp : p.IsSelfConjugate) (s t : ℕ) :
    p.IsPairCore s t ↔
      ((∀ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          2 * s < h → h - 2 * s ∈ (YoungDiagram.ofPartition p).mainDiagHooks) ∧
       (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks, ¬ (2 * s ∣ h₁ + h₂))) ∧
      ((∀ h ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          2 * t < h → h - 2 * t ∈ (YoungDiagram.ofPartition p).mainDiagHooks) ∧
       (∀ h₁ ∈ (YoungDiagram.ofPartition p).mainDiagHooks,
          ∀ h₂ ∈ (YoungDiagram.ofPartition p).mainDiagHooks, ¬ (2 * t ∣ h₁ + h₂))) := by
  rw [isPairCore_iff, (isSelfConjugate_iff_ofPartition.mp hp).isPairCore_iff_mainDiagHooks s t]

end Nat.Partition

namespace YoungDiagram

/-- **Benchmark witness**: the partition `(6, 4, 2, 2, 1, 1)` is self-conjugate of size `16`
with `mainDiagHooks = {11, 5}`, has distinct first `2` parts, is a `(6, 7)`-core and `13`-core,
and fails to be a `5`-core (since `5 + 5 = 2 * 5`). -/
theorem exists_isSelfConjugate_six_four_two_two_one_one :
    ∃ μ : YoungDiagram, μ.IsSelfConjugate ∧ μ.card = 16 ∧ μ.mainDiagHooks = {11, 5} ∧
      μ.HasDistinctDurfeeParts ∧ μ.IsPairCore 6 7 ∧ μ.IsCore 13 ∧ ¬ μ.IsCore 5 := by
  have hodd : ∀ h ∈ ({11, 5} : Finset ℕ), Odd h := by decide
  let μ := ofMainDiagHooks {11, 5}
  have hsc : μ.IsSelfConjugate := isSelfConjugate_ofMainDiagHooks {11, 5}
  have hmd : μ.mainDiagHooks = {11, 5} := mainDiagHooks_ofMainDiagHooks hodd
  have hcard : μ.card = 16 := by rw [card_eq_sum_mainDiagHooks, hmd]; decide
  have hdist : μ.HasDistinctDurfeeParts := by
    rw [hsc.hasDistinctDurfeeParts_iff_four_le_sub, hmd]; decide
  have h6 : μ.IsCore 6 := by rw [hsc.isCore_iff_mainDiagHooks, hmd]; decide
  have h7 : μ.IsCore 7 := by rw [hsc.isCore_iff_mainDiagHooks, hmd]; decide
  have h13 : μ.IsCore 13 := by rw [hsc.isCore_iff_mainDiagHooks, hmd]; decide
  have hn5 : ¬ μ.IsCore 5 := by rw [hsc.isCore_iff_mainDiagHooks, hmd]; decide
  exact ⟨μ, hsc, hcard, hmd, hdist, ⟨h6, h7⟩, h13, hn5⟩

end YoungDiagram
