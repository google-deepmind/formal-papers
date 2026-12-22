module

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.NumberTheory.Beatty.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wythoff's Game, Golden-Ratio Beatty Sequences, and P-Position Characterization

This module develops the classical combinatorial game theory of Wythoff's game (W. A. Wythoff,
*Nieuw Arch. Wiskd.* (2) 7 (1907), 199–202) on the two-heap position digraph
`Digraph.wythoff : Digraph (ℕ × ℕ)` under standard Lean axioms:

1. **Queen-move sets and the Wythoff game digraph**:
   - Horizontal, vertical, and equal-step diagonal move sets `Digraph.wythoffHorizMoves`,
     `Digraph.wythoffVertMoves`, and `Digraph.wythoffDiagMoves` on `ℕ × ℕ`, with subtraction
     characterization `Digraph.mem_wythoffDiagMoves_iff_sub`, boundary characterization
     `Digraph.wythoffDiagMoves_eq_empty_iff`, and transitivity `Digraph.wythoffDiagMoves_trans`.
   - The game digraph `Digraph.wythoff`, coordinate-swap automorphism `Digraph.wythoffSwapIso`,
     strictly decreasing heap-sum potential `Digraph.add_lt_add_of_wythoff_adj`, reverse
     well-foundedness `Digraph.wythoff_wellFounded_flip`, out-local finiteness
     `Digraph.wythoff_isOutLocallyFinite`, and unique terminal sink `(0, 0)`
     (`Digraph.isSink_wythoff_iff`).
2. **Lower and upper Wythoff Beatty sequences**:
   - `Digraph.wythoffLower` ($\lfloor n \varphi \rfloor_+$) and `Digraph.wythoffUpper`
     ($\lfloor n (\varphi + 1) \rfloor_+$), bridged to Fraenkel's $a = 1$ pair
     (`Digraph.wythoffLower_eq_fraenkelAlpha`, `Digraph.wythoffUpper_eq_fraenkelBeta`),
     shift identity `Digraph.wythoffUpper_eq_add`, difference
     `Digraph.wythoffUpper_sub_wythoffLower`, strict monotonicity, Rayleigh partition on `ℕ`
     (`Digraph.wythoffLower_pos_disjoint_wythoffUpper_pos`,
     `Digraph.wythoffLower_pos_union_wythoffUpper_pos`,
     `Digraph.range_wythoffLower_union_range_wythoffUpper`,
     `Digraph.range_wythoffLower_inter_range_wythoffUpper`), consecutive step differences
     (`{1, 2}`, `{3, 4}`, `{2, 3}`), and initial values for $n = 0, \dots, 5$.
3. **Wythoff's 1907 P-position theorem**:
   - Cold-position set `Digraph.wythoffPairs`, coordinate-swap invariance
     `Digraph.swap_mem_wythoffPairs_iff`, internal stability
     `Digraph.wythoffPairs_internal_stability`, external domination
     `Digraph.wythoffPairs_external_domination`, and Berge-kernel characterizations of
     `Digraph.IsPPosition` (`Digraph.isPPosition_wythoff_iff`) and Grundy value zero
     (`Digraph.grundy_wythoff_eq_zero_iff`).

## Main declarations

- `Digraph.wythoffHorizMoves`, `Digraph.wythoffVertMoves`, `Digraph.wythoffDiagMoves`
- `Digraph.wythoff`, `Digraph.wythoffSwapIso`, `Digraph.wythoff_wellFounded_flip`,
  `Digraph.wythoff_isOutLocallyFinite`, `Digraph.isSink_wythoff_iff`
- `Digraph.wythoffLower`, `Digraph.wythoffUpper`, `Digraph.wythoffUpper_eq_add`,
  `Digraph.wythoffLower_pos_disjoint_wythoffUpper_pos`,
  `Digraph.wythoffLower_pos_union_wythoffUpper_pos`, `Digraph.wythoffLower_succ_sub`,
  `Digraph.wythoffLower_add_two_sub`, `Digraph.wythoffUpper_succ_sub`
- `Digraph.wythoffPairs`, `Digraph.wythoffPairs_internal_stability`,
  `Digraph.wythoffPairs_external_domination`, `Digraph.isPPosition_wythoff_iff`,
  `Digraph.grundy_wythoff_eq_zero_iff`

## References

* Kahori Komaki, Ryohei Miyadera, Aoi Murakami, *A Variant of Wythoff's Game Defined by
  Hofstadter's G-Sequence*, arXiv:2510.11767 (2025) (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set

namespace Digraph

/-! ### 1. Queen-move sets and the Wythoff game digraph -/

/-- Horizontal moves in Wythoff's game: strictly decreasing the first heap while keeping the
second heap unchanged. -/
def wythoffHorizMoves (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | q.1 < p.1 ∧ q.2 = p.2}

/-- Vertical moves in Wythoff's game: strictly decreasing the second heap while keeping the
first heap unchanged. -/
def wythoffVertMoves (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | q.1 = p.1 ∧ q.2 < p.2}

/-- Diagonal moves in Wythoff's game: removing the same positive number `t ≥ 1` of tokens from
both heaps simultaneously. -/
def wythoffDiagMoves (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | ∃ t : ℕ, 1 ≤ t ∧ q.1 + t = p.1 ∧ q.2 + t = p.2}

/-- Definitional unfolding of `Digraph.wythoffHorizMoves`. -/
lemma wythoffHorizMoves_def (p : ℕ × ℕ) :
    wythoffHorizMoves p = {q | q.1 < p.1 ∧ q.2 = p.2} := by rfl

/-- Definitional unfolding of `Digraph.wythoffVertMoves`. -/
lemma wythoffVertMoves_def (p : ℕ × ℕ) :
    wythoffVertMoves p = {q | q.1 = p.1 ∧ q.2 < p.2} := by rfl

/-- Definitional unfolding of `Digraph.wythoffDiagMoves`. -/
lemma wythoffDiagMoves_def (p : ℕ × ℕ) :
    wythoffDiagMoves p = {q | ∃ t : ℕ, 1 ≤ t ∧ q.1 + t = p.1 ∧ q.2 + t = p.2} := by rfl

/-- Membership characterization for `Digraph.wythoffHorizMoves`. -/
@[simp, grind =]
theorem mem_wythoffHorizMoves_iff {p q : ℕ × ℕ} :
    q ∈ wythoffHorizMoves p ↔ q.1 < p.1 ∧ q.2 = p.2 := .rfl

/-- Membership characterization for `Digraph.wythoffVertMoves`. -/
@[simp, grind =]
theorem mem_wythoffVertMoves_iff {p q : ℕ × ℕ} :
    q ∈ wythoffVertMoves p ↔ q.1 = p.1 ∧ q.2 < p.2 := .rfl

/-- Membership characterization for `Digraph.wythoffDiagMoves`. -/
@[simp, grind =]
theorem mem_wythoffDiagMoves_iff {p q : ℕ × ℕ} :
    q ∈ wythoffDiagMoves p ↔ ∃ t : ℕ, 1 ≤ t ∧ q.1 + t = p.1 ∧ q.2 + t = p.2 := .rfl

/-- Subtraction-form characterization of diagonal moves in Wythoff's game: `q` is a diagonal
move from `p` if and only if `q = (p.1 - t, p.2 - t)` for some `1 ≤ t ≤ min p.1 p.2`. -/
theorem mem_wythoffDiagMoves_iff_sub {p q : ℕ × ℕ} :
    q ∈ wythoffDiagMoves p ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ min p.1 p.2 ∧ q = (p.1 - t, p.2 - t) := by
  rw [mem_wythoffDiagMoves_iff]
  constructor
  · rintro ⟨t, ht1, h1, h2⟩
    exact ⟨t, ht1, le_min (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
  · rintro ⟨t, ht1, htm, rfl⟩
    have ⟨h1, h2⟩ := le_min_iff.mp htm
    exact ⟨t, ht1, by omega, by omega⟩

/-- Position `p` admits no diagonal Wythoff move if and only if at least one coordinate is `0`. -/
theorem wythoffDiagMoves_eq_empty_iff {p : ℕ × ℕ} :
    wythoffDiagMoves p = ∅ ↔ p.1 = 0 ∨ p.2 = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hp
    push Not at hp
    exact h (p.1 - 1, p.2 - 1) (mem_wythoffDiagMoves_iff.mpr ⟨1, le_rfl, by omega, by omega⟩)
  · rintro (h1 | h2) q hq
    · obtain ⟨t, ht, hq1, _⟩ := mem_wythoffDiagMoves_iff.mp hq
      omega
    · obtain ⟨t, ht, _, hq2⟩ := mem_wythoffDiagMoves_iff.mp hq
      omega

/-- Diagonal Wythoff moves compose transitively. -/
theorem wythoffDiagMoves_trans {p q r : ℕ × ℕ} (hpq : q ∈ wythoffDiagMoves p)
    (hqr : r ∈ wythoffDiagMoves q) : r ∈ wythoffDiagMoves p := by
  obtain ⟨t₁, ht₁, h1, h2⟩ := mem_wythoffDiagMoves_iff.mp hpq
  obtain ⟨t₂, ht₂, h3, h4⟩ := mem_wythoffDiagMoves_iff.mp hqr
  exact mem_wythoffDiagMoves_iff.mpr ⟨t₁ + t₂, by omega, by omega, by omega⟩

/-- The game digraph of *Wythoff's game* on two heaps `(a, b) : ℕ × ℕ`, whose legal moves are
horizontal, vertical, or equal-step diagonal reductions toward `(0, 0)`. -/
def wythoff : Digraph (ℕ × ℕ) :=
  ⟨fun p q ↦ q ∈ wythoffHorizMoves p ∨ q ∈ wythoffVertMoves p ∨ q ∈ wythoffDiagMoves p⟩

/-- Definitional unfolding of `Digraph.wythoff`. -/
lemma wythoff_def :
    wythoff =
      ⟨fun p q ↦ q ∈ wythoffHorizMoves p ∨ q ∈ wythoffVertMoves p ∨ q ∈ wythoffDiagMoves p⟩ := by
  rfl

/-- Adjacency characterization for `Digraph.wythoff`. -/
@[simp, grind =]
theorem wythoff_adj_iff {p q : ℕ × ℕ} :
    wythoff.Adj p q ↔
      q ∈ wythoffHorizMoves p ∨ q ∈ wythoffVertMoves p ∨ q ∈ wythoffDiagMoves p := .rfl

/-- The out-neighborhood of `p` in `Digraph.wythoff` decomposes into horizontal, vertical, and
diagonal move sets. -/
theorem outNeighborSet_wythoff (p : ℕ × ℕ) :
    wythoff.outNeighborSet p =
      wythoffHorizMoves p ∪ wythoffVertMoves p ∪ wythoffDiagMoves p := by
  ext q
  simp only [mem_outNeighborSet_iff, wythoff_adj_iff, Set.mem_union, or_assoc]

private lemma wythoff_adj_swap {p q : ℕ × ℕ} (h : wythoff.Adj p q) :
    wythoff.Adj p.swap q.swap := by
  rcases wythoff_adj_iff.mp h with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH
    exact wythoff_adj_iff.mpr (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨h2, h1⟩)))
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV
    exact wythoff_adj_iff.mpr (.inl (mem_wythoffHorizMoves_iff.mpr ⟨h2, h1⟩))
  · obtain ⟨t, ht, h1, h2⟩ := mem_wythoffDiagMoves_iff.mp hD
    exact wythoff_adj_iff.mpr (.inr (.inr (mem_wythoffDiagMoves_iff.mpr ⟨t, ht, h2, h1⟩)))

/-- Coordinate transposition `(a, b) ↦ (b, a)` as a digraph automorphism of `Digraph.wythoff`. -/
def wythoffSwapIso : wythoff.Iso wythoff where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' := ⟨wythoff_adj_swap, wythoff_adj_swap⟩

/-- Evaluation of `Digraph.wythoffSwapIso` on a pair `p`. -/
@[simp]
theorem wythoffSwapIso_apply (p : ℕ × ℕ) : wythoffSwapIso p = p.swap := by rfl

/-- Evaluation of `Digraph.wythoffSwapIso.symm` on a pair `p`. -/
@[simp]
theorem wythoffSwapIso_symm_apply (p : ℕ × ℕ) : wythoffSwapIso.symm p = p.swap := by rfl

/-- Every legal move in `Digraph.wythoff` strictly decreases the total token count `p.1 + p.2`. -/
theorem add_lt_add_of_wythoff_adj {p q : ℕ × ℕ} (h : wythoff.Adj p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases wythoff_adj_iff.mp h with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH
    omega
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV
    omega
  · obtain ⟨t, ht, h1, h2⟩ := mem_wythoffDiagMoves_iff.mp hD
    omega

/-- The reverse move relation of `Digraph.wythoff` is well-founded. -/
theorem wythoff_wellFounded_flip : WellFounded (flip wythoff.Adj) :=
  wellFounded_flip_of_measure (f := fun p ↦ p.1 + p.2) add_lt_add_of_wythoff_adj

/-- `Digraph.wythoff` is out-locally finite: every position has finitely many legal options. -/
theorem wythoff_isOutLocallyFinite : wythoff.IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff]
  intro p
  refine ((Set.finite_le_nat p.1).prod (Set.finite_le_nat p.2)).subset fun q hq ↦ ?_
  change q.1 ≤ p.1 ∧ q.2 ≤ p.2
  rcases wythoff_adj_iff.mp (mem_outNeighborSet_iff.mp hq) with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH
    exact ⟨h1.le, h2.le⟩
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV
    exact ⟨h1.le, h2.le⟩
  · obtain ⟨t, _, h1, h2⟩ := mem_wythoffDiagMoves_iff.mp hD
    exact ⟨by omega, by omega⟩

/-- `(0, 0)` is the unique terminal sink of `Digraph.wythoff`. -/
@[simp]
theorem isSink_wythoff_iff {p : ℕ × ℕ} : wythoff.IsSink p ↔ p = (0, 0) := by
  rw [isSink_iff]
  refine ⟨fun h ↦ Prod.ext ?_ ?_, ?_⟩
  · by_contra h1
    exact h (0, p.2)
      (wythoff_adj_iff.mpr (.inl (mem_wythoffHorizMoves_iff.mpr ⟨Nat.pos_of_ne_zero h1, rfl⟩)))
  · by_contra h2
    exact h (p.1, 0) (wythoff_adj_iff.mpr
      (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨rfl, Nat.pos_of_ne_zero h2⟩))))
  · rintro rfl q hq
    have hlt := add_lt_add_of_wythoff_adj hq
    omega

/-! ### 2. Lower and upper Wythoff Beatty sequences -/

/-- The lower Wythoff Beatty sequence $a_n = \lfloor n \varphi \rfloor_+$, where
$\varphi = (1 + \sqrt{5}) / 2$ is the golden ratio. -/
noncomputable def wythoffLower (n : ℕ) : ℕ :=
  Beatty.natSeq Real.goldenRatio n

/-- The upper Wythoff Beatty sequence $b_n = \lfloor n (\varphi + 1) \rfloor_+$, where
$\varphi = (1 + \sqrt{5}) / 2$ is the golden ratio. -/
noncomputable def wythoffUpper (n : ℕ) : ℕ :=
  Beatty.natSeq (Real.goldenRatio + 1) n

/-- Explicit floor formula for `Digraph.wythoffLower`. -/
theorem wythoffLower_def (n : ℕ) : wythoffLower n = ⌊(n : ℝ) * Real.goldenRatio⌋₊ :=
  Beatty.natSeq_def Real.goldenRatio n

/-- Explicit floor formula for `Digraph.wythoffUpper`. -/
theorem wythoffUpper_def (n : ℕ) : wythoffUpper n = ⌊(n : ℝ) * (Real.goldenRatio + 1)⌋₊ :=
  Beatty.natSeq_def (Real.goldenRatio + 1) n

private lemma fraenkelBeta_one_eq_add : Beatty.fraenkelBeta 1 = Real.goldenRatio + 1 := by
  rw [Beatty.fraenkelBeta_def, Beatty.fraenkelAlpha_one, Nat.cast_one]

/-- `Digraph.wythoffLower` coincides with Fraenkel's lower Beatty sequence at `a = 1`. -/
theorem wythoffLower_eq_fraenkelAlpha (n : ℕ) :
    wythoffLower n = Beatty.natSeq (Beatty.fraenkelAlpha 1) n := by
  rw [Beatty.fraenkelAlpha_one]
  rfl

/-- `Digraph.wythoffUpper` coincides with Fraenkel's upper Beatty sequence at `a = 1`. -/
theorem wythoffUpper_eq_fraenkelBeta (n : ℕ) :
    wythoffUpper n = Beatty.natSeq (Beatty.fraenkelBeta 1) n := by
  rw [fraenkelBeta_one_eq_add]
  rfl

/-- At `n = 0`, `wythoffLower 0 = 0`. -/
@[simp]
theorem wythoffLower_zero : wythoffLower 0 = 0 :=
  Beatty.natSeq_zero Real.goldenRatio

/-- At `n = 0`, `wythoffUpper 0 = 0`. -/
@[simp]
theorem wythoffUpper_zero : wythoffUpper 0 = 0 :=
  Beatty.natSeq_zero (Real.goldenRatio + 1)

/-- Shift identity `b_n = a_n + n` relating the upper and lower Wythoff sequences. -/
theorem wythoffUpper_eq_add (n : ℕ) : wythoffUpper n = wythoffLower n + n := by
  rw [wythoffUpper_eq_fraenkelBeta, wythoffLower_eq_fraenkelAlpha, Beatty.natSeq_fraenkelBeta,
    one_mul]

/-- Coordinate difference `b_n - a_n = n` between the upper and lower Wythoff sequences. -/
@[simp]
theorem wythoffUpper_sub_wythoffLower (n : ℕ) : wythoffUpper n - wythoffLower n = n := by
  rw [wythoffUpper_eq_add, Nat.add_sub_cancel_left]

/-- `Digraph.wythoffLower` is strictly increasing on `ℕ`. -/
theorem wythoffLower_strictMono : StrictMono wythoffLower := by
  have h1 : 1 < Real.goldenRatio := by
    rw [← Beatty.fraenkelAlpha_one]
    exact Beatty.one_lt_fraenkelAlpha 1
  exact Beatty.natSeq_strictMono h1

/-- `Digraph.wythoffUpper` is strictly increasing on `ℕ`. -/
theorem wythoffUpper_strictMono : StrictMono wythoffUpper := by
  have h1 : 1 < Real.goldenRatio + 1 := by
    rw [← fraenkelBeta_one_eq_add]
    exact Beatty.one_lt_fraenkelBeta 1
  exact Beatty.natSeq_strictMono h1

/-- Rayleigh disjointness for Wythoff's sequences: the positive-index images of `wythoffLower`
and `wythoffUpper` are disjoint. -/
theorem wythoffLower_pos_disjoint_wythoffUpper_pos :
    Disjoint (wythoffLower '' Set.Ioi 0) (wythoffUpper '' Set.Ioi 0) := by
  rw [funext wythoffLower_eq_fraenkelAlpha, funext wythoffUpper_eq_fraenkelBeta]
  exact Beatty.disjoint_natSeq_pos (Beatty.holderConjugate_fraenkel 1)
    (Beatty.irrational_fraenkelAlpha le_rfl)

/-- Rayleigh covering for Wythoff's sequences: the positive-index images of `wythoffLower` and
`wythoffUpper` cover `Set.Ioi 0`. -/
theorem wythoffLower_pos_union_wythoffUpper_pos :
    wythoffLower '' Set.Ioi 0 ∪ wythoffUpper '' Set.Ioi 0 = Set.Ioi 0 := by
  rw [funext wythoffLower_eq_fraenkelAlpha, funext wythoffUpper_eq_fraenkelBeta]
  exact Beatty.natSeq_pos_union (Beatty.holderConjugate_fraenkel 1)
    (Beatty.irrational_fraenkelAlpha le_rfl)

/-- Full-range covering: `Set.range wythoffLower ∪ Set.range wythoffUpper = Set.univ`. -/
theorem range_wythoffLower_union_range_wythoffUpper :
    Set.range wythoffLower ∪ Set.range wythoffUpper = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hx
  · exact .inl ⟨0, wythoffLower_zero⟩
  · have hx' : x ∈ wythoffLower '' Set.Ioi 0 ∪ wythoffUpper '' Set.Ioi 0 := by
      rw [wythoffLower_pos_union_wythoffUpper_pos]
      exact hx
    rcases hx' with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
    · exact .inl ⟨m, rfl⟩
    · exact .inr ⟨m, rfl⟩

/-- The full ranges of `wythoffLower` and `wythoffUpper` intersect solely at `{0}`. -/
theorem range_wythoffLower_inter_range_wythoffUpper :
    Set.range wythoffLower ∩ Set.range wythoffUpper = {0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨m, rfl⟩, ⟨k, hk⟩⟩
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · exact wythoffLower_zero
    · have hpos : 0 < wythoffLower m := by
        simpa only [wythoffLower_zero] using wythoffLower_strictMono hm
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
        rw [hk0, wythoffUpper_zero] at hk
        omega
      exfalso
      exact Set.disjoint_left.mp wythoffLower_pos_disjoint_wythoffUpper_pos
        ⟨m, hm, rfl⟩ ⟨k, hk0, hk⟩
  · rintro rfl
    exact ⟨⟨0, wythoffLower_zero⟩, ⟨0, wythoffUpper_zero⟩⟩

private lemma goldenRatio_tenths_bounds :
    (1.6 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < (1.7 : ℝ) := by
  rw [Real.goldenRatio]
  have hlo : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < (2.4 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

private lemma wythoffLower_add_real_bounds (n k : ℕ) :
    (wythoffLower n : ℝ) + (k : ℝ) * Real.goldenRatio - 1 < (wythoffLower (n + k) : ℝ) ∧
      (wythoffLower (n + k) : ℝ) < (wythoffLower n : ℝ) + (k : ℝ) * Real.goldenRatio + 1 := by
  obtain ⟨hφ_lo, _⟩ := goldenRatio_tenths_bounds
  have hφ_nn : 0 ≤ Real.goldenRatio := by linarith
  have ha_le : (wythoffLower n : ℝ) ≤ (n : ℝ) * Real.goldenRatio := by
    rw [wythoffLower_def]
    exact Nat.floor_le (mul_nonneg n.cast_nonneg hφ_nn)
  have ha_lt : (n : ℝ) * Real.goldenRatio < (wythoffLower n : ℝ) + 1 := by
    rw [wythoffLower_def]
    exact Nat.lt_floor_add_one _
  have hb_le : (wythoffLower (n + k) : ℝ) ≤ ((n + k : ℕ) : ℝ) * Real.goldenRatio := by
    rw [wythoffLower_def]
    exact Nat.floor_le (mul_nonneg (n + k).cast_nonneg hφ_nn)
  have hb_lt : ((n + k : ℕ) : ℝ) * Real.goldenRatio < (wythoffLower (n + k) : ℝ) + 1 := by
    rw [wythoffLower_def]
    exact Nat.lt_floor_add_one _
  have hcast : ((n + k : ℕ) : ℝ) * Real.goldenRatio =
      (n : ℝ) * Real.goldenRatio + (k : ℝ) * Real.goldenRatio := by
    push_cast
    ring
  constructor <;> linarith

/-- Consecutive terms of `wythoffLower` differ by `1` or `2`. -/
theorem wythoffLower_succ_sub (n : ℕ) :
    wythoffLower (n + 1) - wythoffLower n = 1 ∨ wythoffLower (n + 1) - wythoffLower n = 2 := by
  obtain ⟨hφ_lo, hφ_hi⟩ := goldenRatio_tenths_bounds
  obtain ⟨hlo, hhi⟩ := wythoffLower_add_real_bounds n 1
  have h1 : wythoffLower n < wythoffLower (n + 1) := by
    exact_mod_cast (by push_cast at hlo ⊢; linarith : (wythoffLower n : ℝ) < wythoffLower (n + 1))
  have h2 : wythoffLower (n + 1) < wythoffLower n + 3 := by
    exact_mod_cast
      (by push_cast at hhi ⊢; linarith : (wythoffLower (n + 1) : ℝ) < (wythoffLower n + 3 : ℕ))
  omega

/-- Two-step increments `wythoffLower (n + 2) - wythoffLower n` equal `3` or `4`. -/
theorem wythoffLower_add_two_sub (n : ℕ) :
    wythoffLower (n + 2) - wythoffLower n = 3 ∨ wythoffLower (n + 2) - wythoffLower n = 4 := by
  obtain ⟨hφ_lo, hφ_hi⟩ := goldenRatio_tenths_bounds
  obtain ⟨hlo, hhi⟩ := wythoffLower_add_real_bounds n 2
  have h1 : wythoffLower n + 2 < wythoffLower (n + 2) := by
    exact_mod_cast
      (by push_cast at hlo ⊢; linarith : ((wythoffLower n + 2 : ℕ) : ℝ) < wythoffLower (n + 2))
  have h2 : wythoffLower (n + 2) < wythoffLower n + 5 := by
    exact_mod_cast
      (by push_cast at hhi ⊢; linarith : (wythoffLower (n + 2) : ℝ) < (wythoffLower n + 5 : ℕ))
  omega

/-- Consecutive terms of `wythoffUpper` differ by `2` or `3`. -/
theorem wythoffUpper_succ_sub (n : ℕ) :
    wythoffUpper (n + 1) - wythoffUpper n = 2 ∨ wythoffUpper (n + 1) - wythoffUpper n = 3 := by
  have h := wythoffLower_succ_sub n
  have hle : wythoffLower n ≤ wythoffLower (n + 1) :=
    (wythoffLower_strictMono (Nat.lt_succ_self n)).le
  rw [wythoffUpper_eq_add, wythoffUpper_eq_add]
  omega

/-- Initial values of `Digraph.wythoffLower` for `n = 0, …, 5`. -/
theorem wythoffLower_values :
    wythoffLower 0 = 0 ∧ wythoffLower 1 = 1 ∧ wythoffLower 2 = 3 ∧ wythoffLower 3 = 4 ∧
      wythoffLower 4 = 6 ∧ wythoffLower 5 = 8 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := Beatty.natSeq_fraenkelAlpha_one_values
  simp only [wythoffLower_eq_fraenkelAlpha]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Initial values of `Digraph.wythoffUpper` for `n = 0, …, 5`. -/
theorem wythoffUpper_values :
    wythoffUpper 0 = 0 ∧ wythoffUpper 1 = 2 ∧ wythoffUpper 2 = 5 ∧ wythoffUpper 3 = 7 ∧
      wythoffUpper 4 = 10 ∧ wythoffUpper 5 = 13 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := wythoffLower_values
  simp only [wythoffUpper_eq_add, h0, h1, h2, h3, h4, h5]
  decide

/-! ### 3. Wythoff's 1907 P-position theorem -/

/-- The symmetric set of *Wythoff cold pairs* `{(a_n, b_n), (b_n, a_n) | n ∈ ℕ}`. -/
def wythoffPairs : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ, p = (wythoffLower n, wythoffUpper n) ∨ p = (wythoffUpper n, wythoffLower n)}

/-- Definitional unfolding of `Digraph.wythoffPairs`. -/
lemma wythoffPairs_def :
    wythoffPairs =
      {p | ∃ n : ℕ, p = (wythoffLower n, wythoffUpper n) ∨
        p = (wythoffUpper n, wythoffLower n)} := by
  rfl

/-- Membership characterization for `Digraph.wythoffPairs`. -/
@[simp]
theorem mem_wythoffPairs_iff {p : ℕ × ℕ} :
    p ∈ wythoffPairs ↔
      ∃ n : ℕ, p = (wythoffLower n, wythoffUpper n) ∨ p = (wythoffUpper n, wythoffLower n) :=
  .rfl

private lemma swap_mem_wythoffPairs {p : ℕ × ℕ} (hp : p ∈ wythoffPairs) :
    p.swap ∈ wythoffPairs := by
  obtain ⟨n, rfl | rfl⟩ := mem_wythoffPairs_iff.mp hp
  · exact mem_wythoffPairs_iff.mpr ⟨n, .inr rfl⟩
  · exact mem_wythoffPairs_iff.mpr ⟨n, .inl rfl⟩

/-- `Digraph.wythoffPairs` is invariant under coordinate transposition. -/
theorem swap_mem_wythoffPairs_iff {p : ℕ × ℕ} :
    p.swap ∈ wythoffPairs ↔ p ∈ wythoffPairs :=
  ⟨swap_mem_wythoffPairs, swap_mem_wythoffPairs⟩

private lemma wythoffPairs_internal_stability_ordered (n : ℕ) {q : ℕ × ℕ}
    (hadj : wythoff.Adj (wythoffLower n, wythoffUpper n) q) : q ∉ wythoffPairs := by
  rintro ⟨m, hqm⟩
  rcases wythoff_adj_iff.mp hadj with hH | hV | hD
  · obtain ⟨h1, h2⟩ := mem_wythoffHorizMoves_iff.mp hH
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
      rw [hn0, wythoffLower_zero] at h1
      omega
    rcases hqm with rfl | rfl
    · have hmn : m = n := wythoffUpper_strictMono.injective h2
      subst hmn
      exact lt_irrefl _ h1
    · have hpos : 0 < wythoffUpper n := by
        simpa only [wythoffUpper_zero] using wythoffUpper_strictMono hn
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, wythoffLower_zero] at h2
        omega
      exact Set.disjoint_left.mp wythoffLower_pos_disjoint_wythoffUpper_pos
        ⟨m, hm, h2⟩ ⟨n, hn, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_wythoffVertMoves_iff.mp hV
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
      rw [hn0, wythoffUpper_zero] at h2
      omega
    rcases hqm with rfl | rfl
    · have hmn : m = n := wythoffLower_strictMono.injective h1
      subst hmn
      exact lt_irrefl _ h2
    · have hpos : 0 < wythoffLower n := by
        simpa only [wythoffLower_zero] using wythoffLower_strictMono hn
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, wythoffUpper_zero] at h1
        omega
      exact Set.disjoint_left.mp wythoffLower_pos_disjoint_wythoffUpper_pos
        ⟨n, hn, rfl⟩ ⟨m, hm, h1⟩
  · obtain ⟨t, ht, h1, h2⟩ := mem_wythoffDiagMoves_iff.mp hD
    have hupper : wythoffUpper n = wythoffLower n + n := wythoffUpper_eq_add n
    rcases hqm with rfl | rfl
    · dsimp only at h1 h2
      have hupper_m : wythoffUpper m = wythoffLower m + m := wythoffUpper_eq_add m
      have hmn : m = n := by omega
      subst hmn
      omega
    · dsimp only at h1 h2
      have hupper_m : wythoffUpper m = wythoffLower m + m := wythoffUpper_eq_add m
      have hn0 : n = 0 := by omega
      subst hn0
      rw [wythoffLower_zero] at h1
      omega

/-- **Internal stability of `Digraph.wythoffPairs`**: no legal move in `Digraph.wythoff` connects
two positions in `wythoffPairs`. -/
theorem wythoffPairs_internal_stability {p q : ℕ × ℕ} (hp : p ∈ wythoffPairs)
    (hadj : wythoff.Adj p q) : q ∉ wythoffPairs := by
  obtain ⟨n, rfl | rfl⟩ := mem_wythoffPairs_iff.mp hp
  · exact wythoffPairs_internal_stability_ordered n hadj
  · intro hq
    exact wythoffPairs_internal_stability_ordered n (wythoff_adj_swap hadj)
      (swap_mem_wythoffPairs hq)

private lemma wythoffPairs_external_domination_of_le {p : ℕ × ℕ} (hle : p.1 ≤ p.2)
    (hp : p ∉ wythoffPairs) : ∃ q : ℕ × ℕ, wythoff.Adj p q ∧ q ∈ wythoffPairs := by
  set d := p.2 - p.1
  rcases lt_trichotomy p.1 (wythoffLower d) with hlt | heq | hgt
  · rcases eq_or_lt_of_le (Nat.zero_le p.1) with hp1 | hp1
    · have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
        rw [hd0, wythoffLower_zero] at hlt
        omega
      refine ⟨(0, 0), wythoff_adj_iff.mpr
        (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨hp1, by omega⟩))), ?_⟩
      exact mem_wythoffPairs_iff.mpr ⟨0, .inl (Prod.ext wythoffLower_zero.symm
        wythoffUpper_zero.symm)⟩
    · have hmem : p.1 ∈ wythoffLower '' Set.Ioi 0 ∪ wythoffUpper '' Set.Ioi 0 := by
        rw [wythoffLower_pos_union_wythoffUpper_pos]
        exact hp1
      rcases hmem with ⟨m, _, hm_eq⟩ | ⟨m, hm, hm_eq⟩
      · have hmd : m < d := wythoffLower_strictMono.lt_iff_lt.mp (hm_eq.symm ▸ hlt)
        have hub : wythoffUpper m < p.2 := by
          have := wythoffUpper_eq_add m
          omega
        exact ⟨(wythoffLower m, wythoffUpper m),
          wythoff_adj_iff.mpr (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨hm_eq, hub⟩))),
          mem_wythoffPairs_iff.mpr ⟨m, .inl rfl⟩⟩
      · have hlb : wythoffLower m < p.2 := by
          have := wythoffUpper_eq_add m
          have hpos : 0 < m := hm
          omega
        exact ⟨(wythoffUpper m, wythoffLower m),
          wythoff_adj_iff.mpr (.inr (.inl (mem_wythoffVertMoves_iff.mpr ⟨hm_eq, hlb⟩))),
          mem_wythoffPairs_iff.mpr ⟨m, .inr rfl⟩⟩
  · exfalso
    apply hp
    refine mem_wythoffPairs_iff.mpr ⟨d, .inl (Prod.ext heq ?_)⟩
    have := wythoffUpper_eq_add d
    omega
  · refine ⟨(wythoffLower d, wythoffUpper d), wythoff_adj_iff.mpr (.inr (.inr ?_)),
      mem_wythoffPairs_iff.mpr ⟨d, .inl rfl⟩⟩
    refine mem_wythoffDiagMoves_iff.mpr ⟨p.1 - wythoffLower d, by omega, by omega, ?_⟩
    have := wythoffUpper_eq_add d
    omega

/-- **External domination of `Digraph.wythoffPairs`**: every position outside `wythoffPairs`
admits a legal Wythoff move into `wythoffPairs`. -/
theorem wythoffPairs_external_domination {p : ℕ × ℕ} (hp : p ∉ wythoffPairs) :
    ∃ q : ℕ × ℕ, wythoff.Adj p q ∧ q ∈ wythoffPairs := by
  rcases le_total p.1 p.2 with hle | hge
  · exact wythoffPairs_external_domination_of_le hle hp
  · have hswap : p.swap ∉ wythoffPairs := fun h ↦ hp (swap_mem_wythoffPairs h)
    obtain ⟨q, hadj, hq⟩ := wythoffPairs_external_domination_of_le hge hswap
    exact ⟨q.swap, wythoff_adj_swap hadj, swap_mem_wythoffPairs hq⟩

/-- **Wythoff's theorem (1907)**: a position `p : ℕ × ℕ` is a P-position of `Digraph.wythoff`
if and only if `p ∈ wythoffPairs`. -/
theorem isPPosition_wythoff_iff {p : ℕ × ℕ} :
    wythoff.IsPPosition wythoff_wellFounded_flip p ↔ p ∈ wythoffPairs :=
  isPPosition_iff_of_kernel wythoff_wellFounded_flip
    (fun _ _ hp hadj ↦ wythoffPairs_internal_stability hp hadj)
    (fun _ hp ↦ wythoffPairs_external_domination hp) p

/-- A position `p : ℕ × ℕ` has Grundy value `0` in `Digraph.wythoff` if and only if
`p ∈ wythoffPairs`. -/
theorem grundy_wythoff_eq_zero_iff {p : ℕ × ℕ} :
    wythoff.grundy wythoff_wellFounded_flip wythoff_isOutLocallyFinite p = 0 ↔
      p ∈ wythoffPairs :=
  grundy_eq_zero_iff_isPPosition.trans isPPosition_wythoff_iff

end Digraph
