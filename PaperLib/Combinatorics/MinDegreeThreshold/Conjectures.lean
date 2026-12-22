module

public import PaperLib.Combinatorics.MinDegreeThreshold.Basic
public import PaperLib.Combinatorics.MinDegreeThreshold.Removal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Minimum-Degree Threshold Formulas, Second-Order Codegree, and Canonical Open Conjectures

This module collects standard Lean axioms structural formulas, second-order non-edge codegree
invariants, and
canonical open conjectures and problems for minimum-degree thresholds of simple graphs:

1. **Structural threshold value formulas**:
   - `SimpleGraph.vcAsymCliqueValue`: the exact interpolation fraction
     `((s - 3)(t - s + 2) + 1) / ((s - 2)(t - s + 2) + 1)` for VC-bounded asymmetric clique
     homomorphism thresholds, together with diagonal evaluation, strict antitonicity in `t`, and
     convergence to `(s - 3) / (s - 2)`.
   - `SimpleGraph.vcCompleteTripartiteValue`: the three-branch value formula for the VC threshold
     of complete tripartite graphs `K_{a, b, c}`.
   - `SimpleGraph.gjsThreeChromaticLinRemovalValue`: the Gishboliner–Jin–Sudakov three-case
     linear-removal value (`1 / 2`, `1 / 3`, or `1 / 4`), together with exhaustiveness and mutual
     exclusivity of the three structural cases and evaluations on `cycleGraph 5` and `K_3`.
2. **Second-order non-edge codegree and defective non-edges**:
   - `SimpleGraph.HasMinNonEdgeCodegreeGt` and `SimpleGraph.minNonEdgeCodegree` (`δ_2^∘(G)`),
     with the maximal `K_3`-free common-neighbor lower bound
     `SimpleGraph.three_mul_minDegree_le_card_add_commonNeighbors`.
   - `SimpleGraph.defectiveNonEdges` (`D_τ(G)`) and `SimpleGraph.nonEdgeCodegreeFamily`
     (`𝒩_2^∘(G)`), with maximal `K_3`-free vanishing above `1 / 3 + τ / 3` and concrete witnesses.
3. **Canonical open conjectures and open problems**:
   - `SimpleGraph.OddCycleHomExactProblem`,
     `SimpleGraph.GhwAsymmetricOddCyclesConjecture`,
     `SimpleGraph.VCHomStrictSeparationProblem`,
     `SimpleGraph.VCVsChromaticProblem`, `SimpleGraph.VCVsHomProblem`,
     `SimpleGraph.BlowupAccumulationEndpointsConjecture`,
     `SimpleGraph.BlowupSpectrumIntervalConjecture`,
     `SimpleGraph.MoreValuesPolyRemovalThreeChromaticProblem`,
     `SimpleGraph.FoxWigdersonFourThresholdsDistinctConjecture`,
     `SimpleGraph.RobustSecondOrderBlowupQuestion`, and
     `SimpleGraph.AllNonTautologicalThresholdsDistinctQuestion`, together with standard Lean axioms
     structural deductions among them.

## Main declarations

- `SimpleGraph.vcAsymCliqueValue`, `SimpleGraph.vcAsymCliqueValue_self`,
  `SimpleGraph.vcAsymCliqueValue_strictAnti`, `SimpleGraph.tendsto_vcAsymCliqueValue`.
- `SimpleGraph.vcCompleteTripartiteValue`, `SimpleGraph.vcCompleteTripartiteValue_middle`.
- `SimpleGraph.gjsThreeChromaticLinRemovalValue`,
  `SimpleGraph.gjs_three_cases_exhaustive_exclusive`,
  `SimpleGraph.gjsThreeChromaticLinRemovalValue_cycleGraph_five`,
  `SimpleGraph.gjsThreeChromaticLinRemovalValue_top_fin_three`.
- `SimpleGraph.HasMinNonEdgeCodegreeGt`, `SimpleGraph.minNonEdgeCodegree`,
  `SimpleGraph.lt_minNonEdgeCodegree_iff`,
  `SimpleGraph.three_mul_minDegree_le_card_add_commonNeighbors`,
  `SimpleGraph.defectiveNonEdges`,
  `SimpleGraph.defectiveNonEdges_eq_empty_of_isMaximalFree_top_fin_three`,
  `SimpleGraph.nonEdgeCodegreeFamily`.
- `SimpleGraph.OddCycleHomExactProblem`, `SimpleGraph.GhwAsymmetricOddCyclesConjecture`,
  `SimpleGraph.VCHomStrictSeparationProblem`, `SimpleGraph.VCVsChromaticProblem`,
  `SimpleGraph.VCVsHomProblem`, `SimpleGraph.BlowupAccumulationEndpointsConjecture`,
  `SimpleGraph.BlowupSpectrumIntervalConjecture`,
  `SimpleGraph.MoreValuesPolyRemovalThreeChromaticProblem`,
  `SimpleGraph.FoxWigdersonFourThresholdsDistinctConjecture`,
  `SimpleGraph.RobustSecondOrderBlowupQuestion`,
  `SimpleGraph.AllNonTautologicalThresholdsDistinctQuestion`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Structural Threshold Value Formulas (under standard Lean axioms) -/

section ValueFormulas

/-- Exact clique interpolation formula `((s - 3)(t - s + 2) + 1) / ((s - 2)(t - s + 2) + 1)`
for the VC-bounded asymmetric homomorphism threshold between cliques `K_s` and `K_t`. -/
noncomputable def vcAsymCliqueValue (s t : ℕ) : ℝ :=
  (((s : ℝ) - 3) * ((t : ℝ) - (s : ℝ) + 2) + 1) /
    (((s : ℝ) - 2) * ((t : ℝ) - (s : ℝ) + 2) + 1)

theorem vcAsymCliqueValue_def (s t : ℕ) :
    vcAsymCliqueValue s t =
      (((s : ℝ) - 3) * ((t : ℝ) - (s : ℝ) + 2) + 1) /
        (((s : ℝ) - 2) * ((t : ℝ) - (s : ℝ) + 2) + 1) :=
  rfl

/-- At `t = s ≥ 3`, `vcAsymCliqueValue s s` recovers `(2s - 5) / (2s - 3)`. -/
theorem vcAsymCliqueValue_self {s : ℕ} (hs : 3 ≤ s) :
    vcAsymCliqueValue s s = (2 * (s : ℝ) - 5) / (2 * (s : ℝ) - 3) := by
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  rw [vcAsymCliqueValue_def]
  have hd : 2 * (s : ℝ) - 3 ≠ 0 := by linarith
  field_simp [hd]
  ring

/-- For every `s ≥ 3`, `t ↦ vcAsymCliqueValue s t` is strictly decreasing on `{t | s ≤ t}`. -/
theorem vcAsymCliqueValue_strictAnti {s t₁ t₂ : ℕ} (hs : 3 ≤ s) (ht₁ : s ≤ t₁) (hlt : t₁ < t₂) :
    vcAsymCliqueValue s t₂ < vcAsymCliqueValue s t₁ := by
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have ht₁R : (s : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr ht₁
  have hltR : (t₁ : ℝ) < (t₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hd1 : (0 : ℝ) < ((s : ℝ) - 2) * ((t₁ : ℝ) - (s : ℝ) + 2) + 1 := by nlinarith
  have hd2 : (0 : ℝ) < ((s : ℝ) - 2) * ((t₂ : ℝ) - (s : ℝ) + 2) + 1 := by nlinarith
  rw [vcAsymCliqueValue_def, vcAsymCliqueValue_def, div_lt_div_iff₀ hd2 hd1]
  nlinarith

/-- For every `s ≥ 3`, `vcAsymCliqueValue s t → (s - 3) / (s - 2)` as `t → ∞`, matching
`δ_χ^VC(K_s)`. -/
theorem tendsto_vcAsymCliqueValue {s : ℕ} (hs : 3 ≤ s) :
    Filter.Tendsto (fun t : ℕ ↦ vcAsymCliqueValue s t) Filter.atTop
      (nhds (((s : ℝ) - 3) / ((s : ℝ) - 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsR : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (mul_pos hε hs2_pos)
  refine ⟨K + s, fun t ht ↦ ?_⟩
  have htR : (K : ℝ) + (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hd_pos : (0 : ℝ) < ((s : ℝ) - 2) * ((t : ℝ) - (s : ℝ) + 2) + 1 := by nlinarith
  have hdiff : vcAsymCliqueValue s t - ((s : ℝ) - 3) / ((s : ℝ) - 2) =
      1 / ((((s : ℝ) - 2) * ((t : ℝ) - (s : ℝ) + 2) + 1) * ((s : ℝ) - 2)) := by
    rw [vcAsymCliqueValue_def, div_sub_div _ _ hd_pos.ne' hs2_pos.ne']
    exact congrArg
      (· / ((((s : ℝ) - 2) * ((t : ℝ) - (s : ℝ) + 2) + 1) * ((s : ℝ) - 2))) (by ring)
  rw [Real.dist_eq, hdiff, abs_of_pos (by positivity)]
  have hden_ge : (K : ℝ) + 1 ≤ ((s : ℝ) - 2) * ((t : ℝ) - (s : ℝ) + 2) + 1 := by nlinarith
  have hdiv_le : 1 / ((((s : ℝ) - 2) * ((t : ℝ) - (s : ℝ) + 2) + 1) * ((s : ℝ) - 2)) ≤
      (1 / ((K : ℝ) + 1)) / ((s : ℝ) - 2) := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hden_ge hs2_pos.le)
  exact hdiv_le.trans_lt ((div_lt_iff₀ hs2_pos).mpr hK)

/-- Piecewise formula for the VC threshold of a complete tripartite graph `K_{a, b, c}` with
`1 ≤ a ≤ b ≤ c`: `1 / 3` when `a = b = 1`, `b / (2b + 1)` when `a = 1`, `2 ≤ b`, and `2b - 2 ≤ c`,
and `1 / 2` otherwise. -/
noncomputable def vcCompleteTripartiteValue (a b c : ℕ) : ℝ :=
  if a = 1 ∧ b = 1 then (1 : ℝ) / 3
  else if a = 1 ∧ 2 ≤ b ∧ 2 * b - 2 ≤ c then (b : ℝ) / (2 * (b : ℝ) + 1)
  else (1 : ℝ) / 2

theorem vcCompleteTripartiteValue_def (a b c : ℕ) :
    vcCompleteTripartiteValue a b c =
      if a = 1 ∧ b = 1 then (1 : ℝ) / 3
      else if a = 1 ∧ 2 ≤ b ∧ 2 * b - 2 ≤ c then (b : ℝ) / (2 * (b : ℝ) + 1)
      else (1 : ℝ) / 2 :=
  rfl

/-- Along the boundary slice `(1, b, 2b - 2)` with `2 ≤ b`, `vcCompleteTripartiteValue` evaluates
to `b / (2b + 1)`. -/
theorem vcCompleteTripartiteValue_middle {b : ℕ} (hb : 2 ≤ b) :
    vcCompleteTripartiteValue 1 b (2 * b - 2) = (b : ℝ) / (2 * (b : ℝ) + 1) := by
  rw [vcCompleteTripartiteValue_def]
  split_ifs with h1 h2
  · omega
  · rfl
  · exact (h2 ⟨rfl, hb, le_rfl⟩).elim

/-- Gishboliner–Jin–Sudakov three-case value for the linear removal threshold of `H`:
`1 / 2` if `H` has no critical edge, `1 / 3` if `H` has a critical edge and contains a triangle,
and `1 / 4` otherwise. -/
noncomputable def gjsThreeChromaticLinRemovalValue {W : Type*} (H : SimpleGraph W) : ℝ :=
  @ite ℝ (¬ ∃ e, H.IsCriticalEdge e) (Classical.propDecidable _) (1 / 2)
    (@ite ℝ ((⊤ : SimpleGraph (Fin 3)) ⊑ H) (Classical.propDecidable _) (1 / 3) (1 / 4))

theorem gjsThreeChromaticLinRemovalValue_def {W : Type*} (H : SimpleGraph W) :
    gjsThreeChromaticLinRemovalValue H =
      @ite ℝ (¬ ∃ e, H.IsCriticalEdge e) (Classical.propDecidable _) (1 / 2)
        (@ite ℝ ((⊤ : SimpleGraph (Fin 3)) ⊑ H) (Classical.propDecidable _) (1 / 3) (1 / 4)) :=
  rfl

/-- Exhaustiveness and pairwise mutual exclusivity of the three Gishboliner–Jin–Sudakov structural
cases for any simple graph `H`. -/
theorem gjs_three_cases_exhaustive_exclusive {W : Type*} (H : SimpleGraph W) :
    ((¬ ∃ e, H.IsCriticalEdge e) ∨
      ((∃ e, H.IsCriticalEdge e) ∧ (⊤ : SimpleGraph (Fin 3)) ⊑ H) ∨
      ((∃ e, H.IsCriticalEdge e) ∧ 5 ≤ H.oddEGirth)) ∧
    ¬ ((¬ ∃ e, H.IsCriticalEdge e) ∧ ((∃ e, H.IsCriticalEdge e) ∧ (⊤ : SimpleGraph (Fin 3)) ⊑ H)) ∧
    ¬ ((¬ ∃ e, H.IsCriticalEdge e) ∧ ((∃ e, H.IsCriticalEdge e) ∧ 5 ≤ H.oddEGirth)) ∧
    ¬ (((∃ e, H.IsCriticalEdge e) ∧ (⊤ : SimpleGraph (Fin 3)) ⊑ H) ∧
        ((∃ e, H.IsCriticalEdge e) ∧ 5 ≤ H.oddEGirth)) := by
  refine ⟨?_, fun ⟨h1, h2, _⟩ ↦ h1 h2, fun ⟨h1, h2, _⟩ ↦ h1 h2,
    fun ⟨⟨_, htri⟩, ⟨_, h5⟩⟩ ↦ (five_le_oddEGirth_iff_cliqueFree_three.mp h5) htri⟩
  by_cases hcrit : ∃ e, H.IsCriticalEdge e
  · by_cases htri : (⊤ : SimpleGraph (Fin 3)) ⊑ H
    · exact Or.inr (Or.inl ⟨hcrit, htri⟩)
    · exact Or.inr (Or.inr ⟨hcrit, five_le_oddEGirth_iff_cliqueFree_three.mpr htri⟩)
  · exact Or.inl hcrit

private lemma chromaticNumber_cycleGraph_five_eq_three : (cycleGraph 5).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩

private lemma isCriticalEdge_cycleGraph_five_zero_one :
    (cycleGraph 5).IsCriticalEdge s((0 : Fin 5), (1 : Fin 5)) := by
  refine isCriticalEdge_iff.mpr ⟨by decide, ?_⟩
  rw [chromaticNumber_cycleGraph_five_eq_three]
  have hcol : ((cycleGraph 5).deleteEdges {s((0 : Fin 5), (1 : Fin 5))}).Colorable 2 := by
    refine ⟨Coloring.mk (fun i : Fin 5 ↦ if i = 2 ∨ i = 4 then 1 else 0) fun {u v} huv ↦ ?_⟩
    rw [deleteEdges_adj] at huv
    revert huv
    fin_cases u <;> fin_cases v <;> decide
  exact lt_of_le_of_lt hcol.chromaticNumber_le (by norm_num)

/-- Exact evaluation `gjsThreeChromaticLinRemovalValue (cycleGraph 5) = 1 / 4`. -/
theorem gjsThreeChromaticLinRemovalValue_cycleGraph_five :
    gjsThreeChromaticLinRemovalValue (cycleGraph 5) = 1 / 4 := by
  have hncrit : ¬ ¬ ∃ e, (cycleGraph 5).IsCriticalEdge e :=
    not_not.mpr ⟨s(0, 1), isCriticalEdge_cycleGraph_five_zero_one⟩
  have hntri : ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ cycleGraph 5) :=
    five_le_oddEGirth_iff_cliqueFree_three.mp (by simp)
  rw [gjsThreeChromaticLinRemovalValue_def,
    @ite_eq_right_iff ℝ _ (Classical.propDecidable _) |>.mpr fun h ↦ (hncrit h).elim,
    @ite_eq_right_iff ℝ _ (Classical.propDecidable _) |>.mpr fun h ↦ (hntri h).elim]

/-- Exact evaluation `gjsThreeChromaticLinRemovalValue (⊤ : SimpleGraph (Fin 3)) = 1 / 3`. -/
theorem gjsThreeChromaticLinRemovalValue_top_fin_three :
    gjsThreeChromaticLinRemovalValue (⊤ : SimpleGraph (Fin 3)) = 1 / 3 := by
  have hncrit : ¬ ¬ ∃ e, (⊤ : SimpleGraph (Fin 3)).IsCriticalEdge e :=
    not_not.mpr exists_isCriticalEdge_top_fin_three
  have htri : (⊤ : SimpleGraph (Fin 3)) ⊑ (⊤ : SimpleGraph (Fin 3)) := IsContained.rfl
  rw [gjsThreeChromaticLinRemovalValue_def,
    @ite_eq_right_iff ℝ _ (Classical.propDecidable _) |>.mpr fun h ↦ (hncrit h).elim,
    @ite_eq_left_iff ℝ _ (Classical.propDecidable _) |>.mpr fun h ↦ (h htri).elim]

end ValueFormulas

/-! ### 2. Second-Order Non-Edge Codegree and Defective Non-Edges -/

section SecondOrderCodegree

/-- Strict lower-bound predicate asserting that every pair of distinct non-adjacent vertices in `G`
has strictly more than `t` common neighbors. -/
def HasMinNonEdgeCodegreeGt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v → t < #(G.neighborFinset u ∩ G.neighborFinset v)

theorem hasMinNonEdgeCodegreeGt_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    HasMinNonEdgeCodegreeGt G t =
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → t < #(G.neighborFinset u ∩ G.neighborFinset v)) :=
  rfl

@[simp, grind =]
theorem hasMinNonEdgeCodegreeGt_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} :
    HasMinNonEdgeCodegreeGt G t ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → t < #(G.neighborFinset u ∩ G.neighborFinset v) :=
  Iff.rfl

/-- Second-order minimum non-edge common degree `δ_2^∘(G)`, equal to the minimum common-neighbor
count over all distinct non-adjacent vertex pairs in `G` and defaulting to `0` when `G = ⊤`. -/
def minNonEdgeCodegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  let pairs := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  if h : pairs.Nonempty then pairs.inf' h fun p ↦ #(G.neighborFinset p.1 ∩ G.neighborFinset p.2)
  else 0

theorem minNonEdgeCodegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    minNonEdgeCodegree G =
      (let pairs := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
       if h : pairs.Nonempty then
         pairs.inf' h fun p ↦ #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) else 0) :=
  rfl

/-- When `G ≠ ⊤`, `t < minNonEdgeCodegree G` if and only if `HasMinNonEdgeCodegreeGt G t`. -/
theorem lt_minNonEdgeCodegree_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊤) {t : ℕ} :
    t < minNonEdgeCodegree G ↔ HasMinNonEdgeCodegreeGt G t := by
  obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ := ne_top_iff_exists_not_adj.mp hne
  let pairs := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  have hne_pairs : pairs.Nonempty :=
    ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀, hnadj₀⟩⟩
  have heq : minNonEdgeCodegree G =
      pairs.inf' hne_pairs fun p ↦ #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) := by
    rw [minNonEdgeCodegree_def]
    simp [pairs, hne_pairs]
  rw [heq, Finset.lt_inf'_iff, hasMinNonEdgeCodegreeGt_iff]
  exact ⟨fun h u v huv hnadj ↦ h (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hnadj⟩),
    fun h ⟨u, v⟩ hp ↦ let ⟨_, huv, hnadj⟩ := Finset.mem_filter.mp hp; h u v huv hnadj⟩

/-- Concrete witness: `minNonEdgeCodegree (cycleGraph 5) = 1`. -/
theorem minNonEdgeCodegree_cycleGraph_five : minNonEdgeCodegree (cycleGraph 5) = 1 := by
  have hne : cycleGraph 5 ≠ ⊤ := by simp [cycleGraph_eq_top_iff]
  have hgt : 0 < minNonEdgeCodegree (cycleGraph 5) := by
    rw [lt_minNonEdgeCodegree_iff hne, hasMinNonEdgeCodegreeGt_iff]
    intro u v huv hnadj
    revert huv hnadj
    fin_cases u <;> fin_cases v <;> decide
  have hng : ¬ 1 < minNonEdgeCodegree (cycleGraph 5) := by
    rw [lt_minNonEdgeCodegree_iff hne, hasMinNonEdgeCodegreeGt_iff]
    intro h
    have h02 := h 0 2 (by decide) (by decide)
    revert h02
    decide
  omega

/-- Concrete witness: `minNonEdgeCodegree (⊥ : SimpleGraph (Fin 2)) = 0`. -/
theorem minNonEdgeCodegree_bot_fin_two : minNonEdgeCodegree (⊥ : SimpleGraph (Fin 2)) = 0 := by
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ :=
    ne_top_iff_exists_not_adj.mpr ⟨0, 1, by decide, by simp⟩
  have hng : ¬ 0 < minNonEdgeCodegree (⊥ : SimpleGraph (Fin 2)) := by
    rw [lt_minNonEdgeCodegree_iff hne, hasMinNonEdgeCodegreeGt_iff]
    intro h
    have h01 := h 0 1 (by decide) (by simp)
    simp at h01
  omega

/-- Lower bound on common neighbors of any non-edge in a finite maximal `K_3`-free graph `G`:
`3 * G.minDegree ≤ Fintype.card V + #(G.neighborFinset u ∩ G.neighborFinset v)`. -/
theorem three_mul_minDegree_le_card_add_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : (⊤ : SimpleGraph (Fin 3)).IsMaximalFree G)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    3 * G.minDegree ≤ Fintype.card V + #(G.neighborFinset u ∩ G.neighborFinset v) := by
  have hpos := (isMaximalFree_iff_forall_completionCount_pos.mp hmax).2 u v hne hnadj
  obtain ⟨w, hw⟩ := (completionCount_top_fin_three_pos_iff G hne hnadj).mp hpos
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).2
  have hcf : G.CliqueFree 3 := cliqueFree_iff_free_top_fin.mpr hmax.1
  have hdisj : Disjoint (G.neighborFinset w) (G.neighborFinset u ∪ G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro x hxw hxuv
    have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hxw
    rcases Finset.mem_union.mp hxuv with hxu | hxv
    · exact hcf {u, w, x} (is3Clique_triple_iff.mpr ⟨huw, (G.mem_neighborFinset u x).mp hxu, hwx⟩)
    · exact hcf {v, w, x} (is3Clique_triple_iff.mpr ⟨hvw, (G.mem_neighborFinset v x).mp hxv, hwx⟩)
  have hunion_le := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ _)
  have hinc := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have hdu : G.minDegree ≤ #(G.neighborFinset u) := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using G.minDegree_le_degree u
  have hdv : G.minDegree ≤ #(G.neighborFinset v) := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using G.minDegree_le_degree v
  have hdw : G.minDegree ≤ #(G.neighborFinset w) := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using G.minDegree_le_degree w
  omega

/-- The finset of `τ`-defective non-edges `D_τ(G)` of a finite simple graph `G`, consisting of
unordered pairs `s(u, v)` of distinct non-adjacent vertices with fewer than `τ * |V|` common
neighbors. -/
noncomputable def defectiveNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) : Finset (Sym2 V) :=
  let _ : DecidablePred fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
      (#(G.neighborFinset p.1 ∩ G.neighborFinset p.2) : ℝ) < τ * (Fintype.card V : ℝ) :=
    Classical.decPred _
  (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
    (#(G.neighborFinset p.1 ∩ G.neighborFinset p.2) : ℝ) <
      τ * (Fintype.card V : ℝ)).image fun p ↦ s(p.1, p.2)

theorem defectiveNonEdges_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    defectiveNonEdges G τ =
      (let _ : DecidablePred fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
           (#(G.neighborFinset p.1 ∩ G.neighborFinset p.2) : ℝ) <
             τ * (Fintype.card V : ℝ) := Classical.decPred _
       (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
         (#(G.neighborFinset p.1 ∩ G.neighborFinset p.2) : ℝ) <
           τ * (Fintype.card V : ℝ)).image fun p ↦ s(p.1, p.2)) :=
  rfl

@[simp, grind =]
theorem mem_defectiveNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {τ : ℝ} {u v : V} :
    s(u, v) ∈ defectiveNonEdges G τ ↔ u ≠ v ∧ ¬ G.Adj u v ∧
      (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) < τ * (Fintype.card V : ℝ) := by
  rw [defectiveNonEdges_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    Sym2.eq_iff]
  exact ⟨fun ⟨a, b, ⟨hab, hnadj, hlt⟩, h⟩ ↦ h.elim
      (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ ⟨hab, hnadj, hlt⟩)
      (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸
        ⟨hab.symm, fun hadj ↦ hnadj hadj.symm, by rwa [Finset.inter_comm]⟩),
    fun ⟨huv, hnadj, hlt⟩ ↦ ⟨u, v, ⟨huv, hnadj, hlt⟩, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- In any finite maximal `K_3`-free graph `G` with `(1 / 3 + τ / 3) * |V| ≤ G.minDegree`,
the `τ`-defective non-edge set `D_τ(G)` is empty. -/
theorem defectiveNonEdges_eq_empty_of_isMaximalFree_top_fin_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {τ : ℝ}
    (hmax : (⊤ : SimpleGraph (Fin 3)).IsMaximalFree G)
    (hdeg : (1 / 3 + τ / 3) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ)) :
    defectiveNonEdges G τ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with | _ u v
  obtain ⟨hne, hnadj, hlt⟩ := mem_defectiveNonEdges.mp he
  have h3R : (3 : ℝ) * (G.minDegree : ℝ) ≤
      (Fintype.card V : ℝ) + (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
    exact_mod_cast three_mul_minDegree_le_card_add_commonNeighbors hmax hne hnadj
  linarith

/-- Positive witness: in `⊥` on `Fin 2`, `s(0, 1)` belongs to `defectiveNonEdges ⊥ 1`. -/
theorem mem_defectiveNonEdges_bot_fin_two :
    s((0 : Fin 2), (1 : Fin 2)) ∈ defectiveNonEdges (⊥ : SimpleGraph (Fin 2)) 1 :=
  mem_defectiveNonEdges.mpr ⟨by decide, by simp, by simp⟩

/-- The second-order non-edge neighborhood family `𝒩_2^∘(G)` of common neighborhoods over all
distinct non-adjacent vertex pairs in `G`. -/
def nonEdgeCodegreeFamily {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).image
    fun p ↦ G.neighborFinset p.1 ∩ G.neighborFinset p.2

theorem nonEdgeCodegreeFamily_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    nonEdgeCodegreeFamily G =
      (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).image
        fun p ↦ G.neighborFinset p.1 ∩ G.neighborFinset p.2 :=
  rfl

@[simp, grind =]
theorem mem_nonEdgeCodegreeFamily {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} :
    S ∈ nonEdgeCodegreeFamily G ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.neighborFinset u ∩ G.neighborFinset v = S := by
  simp only [nonEdgeCodegreeFamily, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists, and_assoc]

/-- Concrete witness: `nonEdgeCodegreeFamily (⊥ : SimpleGraph (Fin 2)) = {∅}`. -/
theorem nonEdgeCodegreeFamily_bot_fin_two :
    nonEdgeCodegreeFamily (⊥ : SimpleGraph (Fin 2)) = {∅} := by
  ext S
  rw [mem_nonEdgeCodegreeFamily, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, _, _, h⟩ ↦ by simpa using h.symm,
    fun h ↦ ⟨0, 1, by decide, by simp, by simp [h]⟩⟩

/-- Concrete witness: `{1}` belongs to `nonEdgeCodegreeFamily (cycleGraph 5)`. -/
theorem singleton_one_mem_nonEdgeCodegreeFamily_cycleGraph_five :
    ({(1 : Fin 5)} : Finset (Fin 5)) ∈ nonEdgeCodegreeFamily (cycleGraph 5) :=
  mem_nonEdgeCodegreeFamily.mpr ⟨0, 2, by decide, by decide, by decide⟩

end SecondOrderCodegree

/-! ### 3. Canonical Open Conjectures and Open Problems -/

section OpenConjectures

/-- Open problem asking whether the Ebsen–Schacht upper bound is sharp for every single odd cycle:
`∀ k ≥ 3, δ_hom(C_{2k - 1}) = 1 / (2k - 1)`. -/
def OddCycleHomExactProblem : Prop :=
  ∀ k : ℕ, 3 ≤ k → (cycleGraph (2 * k - 1)).homThreshold = 1 / (2 * (k : ℝ) - 1)

theorem oddCycleHomExactProblem_def :
    OddCycleHomExactProblem =
      (∀ k : ℕ, 3 ≤ k → (cycleGraph (2 * k - 1)).homThreshold = 1 / (2 * (k : ℝ) - 1)) :=
  rfl

@[simp, grind =]
theorem oddCycleHomExactProblem_iff :
    OddCycleHomExactProblem ↔
      ∀ k : ℕ, 3 ≤ k → (cycleGraph (2 * k - 1)).homThreshold = 1 / (2 * (k : ℝ) - 1) :=
  Iff.rfl

/-- `OddCycleHomExactProblem` implies `0 < δ_hom(C_{2k - 1})` for every `k ≥ 3`. -/
theorem homThreshold_cycleGraph_pos_of_oddCycleHomExact (h : OddCycleHomExactProblem) :
    ∀ k : ℕ, 3 ≤ k → 0 < (cycleGraph (2 * k - 1)).homThreshold := by
  intro k hk
  rw [h k hk]
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact one_div_pos.mpr (by linarith)

private lemma chromaticNumber_odd_cycle_sub {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (2 * k - 1)).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd (2 * k - 1) (by omega) ⟨k - 1, by omega⟩

/-- If `OddCycleHomExactProblem` holds, then `0` is an accumulation point of the `3`-chromatic
homomorphism-threshold spectrum `Δ_hom^(3)`, witnessed by `C_{2(n+3)-1}` with values
`1 / (2n + 5) → 0`. -/
theorem isSpectrumAccumPoint_homThreshold_three_zero_of_oddCycleHomExact
    (h : OddCycleHomExactProblem) :
    IsSpectrumAccumPoint (thresholdSpectrumAt (fun P ↦ P.2.homThreshold) 3) 0 := by
  rw [isSpectrumAccumPoint_iff]
  have hden_pos : ∀ n : ℕ, (0 : ℝ) < 2 * ((n + 3 : ℕ) : ℝ) - 1 := fun n ↦ by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  refine ⟨fun n ↦ 1 / (2 * ((n + 3 : ℕ) : ℝ) - 1), fun n ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · exact mem_thresholdSpectrumAt_iff.mpr
      ⟨⟨2 * (n + 3) - 1, cycleGraph (2 * (n + 3) - 1)⟩,
        chromaticNumber_odd_cycle_sub (by omega), h (n + 3) (by omega)⟩
  · have hstrict : StrictAnti (fun n : ℕ ↦ 1 / (2 * ((n + 3 : ℕ) : ℝ) - 1)) :=
      strictAnti_nat_of_succ_lt fun n ↦
        one_div_lt_one_div_of_lt (hden_pos n) (by push_cast; linarith)
    exact hstrict.injective hij
  · have hphi : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 5) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun a ha ↦ by omega⟩
    have hfun : (fun n : ℕ ↦ 1 / (2 * ((n + 3 : ℕ) : ℝ) - 1)) =
        fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 5 : ℕ) : ℝ) := by
      ext n
      congr 1
      push_cast
      ring
    rw [hfun]
    exact tendsto_one_div_atTop_nhds_zero_nat.comp hphi

/-- Conjecture of Gishboliner–Hurley–Wigderson (2025) that an odd-girth gap of `2` collapses the
asymmetric homomorphism threshold to zero: for every `t ≥ 1`,
`δ_hom(𝒞_{2t + 3}; 𝒞_{2t + 1}) = 0`. -/
def GhwAsymmetricOddCyclesConjecture : Prop :=
  ∀ t : ℕ, 1 ≤ t → asymHomThreshold (oddCycleFamily (2 * t + 3)) (oddCycleFamily (2 * t + 1)) = 0

theorem ghwAsymmetricOddCyclesConjecture_def :
    GhwAsymmetricOddCyclesConjecture =
      (∀ t : ℕ, 1 ≤ t →
        asymHomThreshold (oddCycleFamily (2 * t + 3)) (oddCycleFamily (2 * t + 1)) = 0) :=
  rfl

@[simp, grind =]
theorem ghwAsymmetricOddCyclesConjecture_iff :
    GhwAsymmetricOddCyclesConjecture ↔
      ∀ t : ℕ, 1 ≤ t →
        asymHomThreshold (oddCycleFamily (2 * t + 3)) (oddCycleFamily (2 * t + 1)) = 0 :=
  Iff.rfl

/-- Open problem asking whether there exists a finite graph `H` whose VC-bounded homomorphism
threshold is strictly smaller than its classical homomorphism threshold. -/
def VCHomStrictSeparationProblem : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.vcHomThreshold < H.homThreshold

theorem vcHomStrictSeparationProblem_def :
    VCHomStrictSeparationProblem =
      (∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.vcHomThreshold < H.homThreshold) :=
  rfl

@[simp, grind =]
theorem vcHomStrictSeparationProblem_iff :
    VCHomStrictSeparationProblem ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.vcHomThreshold < H.homThreshold :=
  Iff.rfl

/-- Open problem asking whether `δ_χ(H) ≤ δ_VC(H)` holds for every finite graph `H` with
`χ(H) ≥ 3`. -/
def VCVsChromaticProblem : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber →
    H.chromaticThreshold ≤ H.vcThreshold

theorem vcVsChromaticProblem_def :
    VCVsChromaticProblem =
      (∀ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber →
        H.chromaticThreshold ≤ H.vcThreshold) :=
  rfl

@[simp, grind =]
theorem vcVsChromaticProblem_iff :
    VCVsChromaticProblem ↔
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber →
        H.chromaticThreshold ≤ H.vcThreshold :=
  Iff.rfl

/-- Stronger open problem asking whether `δ_hom(H) ≤ δ_VC(H)` holds for every finite graph `H`
with `χ(H) ≥ 3`. -/
def VCVsHomProblem : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber →
    H.homThreshold ≤ H.vcThreshold

theorem vcVsHomProblem_def :
    VCVsHomProblem =
      (∀ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber →
        H.homThreshold ≤ H.vcThreshold) :=
  rfl

@[simp, grind =]
theorem vcVsHomProblem_iff :
    VCVsHomProblem ↔
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber →
        H.homThreshold ≤ H.vcThreshold :=
  Iff.rfl

/-- `VCVsHomProblem` implies `VCVsChromaticProblem` via `δ_χ(H) ≤ δ_hom(H)`. -/
theorem vcVsChromaticProblem_of_vcVsHomProblem (h : VCVsHomProblem) : VCVsChromaticProblem :=
  fun n H hchi ↦ (chromaticThreshold_le_homThreshold H).trans (h n H hchi)

/-- Conjecture (Huang–Liu–Rong) that for every integer `m ≥ 2`, the value `(m - 1) / m` is an
accumulation point of the non-bipartite blowup-threshold spectrum `Δ_B`. -/
def BlowupAccumulationEndpointsConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    IsSpectrumAccumPoint (thresholdSpectrum (fun P ↦ P.2.blowupThreshold))
      (((m : ℝ) - 1) / (m : ℝ))

theorem blowupAccumulationEndpointsConjecture_def :
    BlowupAccumulationEndpointsConjecture =
      (∀ m : ℕ, 2 ≤ m →
        IsSpectrumAccumPoint (thresholdSpectrum (fun P ↦ P.2.blowupThreshold))
          (((m : ℝ) - 1) / (m : ℝ))) :=
  rfl

@[simp, grind =]
theorem blowupAccumulationEndpointsConjecture_iff :
    BlowupAccumulationEndpointsConjecture ↔
      ∀ m : ℕ, 2 ≤ m →
        IsSpectrumAccumPoint (thresholdSpectrum (fun P ↦ P.2.blowupThreshold))
          (((m : ℝ) - 1) / (m : ℝ)) :=
  Iff.rfl

/-- Conjecture (Huang–Liu–Rong) that there exists a non-degenerate subinterval `I ⊆ (0, 1]`
(witnessed by endpoints `0 < a < b ≤ 1`) such that every rational `q ∈ (a, b)` is the blowup
threshold of some finite simple graph. -/
def BlowupSpectrumIntervalConjecture : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
    ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b →
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.blowupThreshold = (q : ℝ)

theorem blowupSpectrumIntervalConjecture_def :
    BlowupSpectrumIntervalConjecture =
      (∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
        ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b →
          ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.blowupThreshold = (q : ℝ)) :=
  rfl

@[simp, grind =]
theorem blowupSpectrumIntervalConjecture_iff :
    BlowupSpectrumIntervalConjecture ↔
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
        ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b →
          ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.blowupThreshold = (q : ℝ) :=
  Iff.rfl

/-- Conditional consequence of `BlowupSpectrumIntervalConjecture`: there exists a non-degenerate
open interval `Set.Ioo a b` with `0 < a < b ≤ 1` in which every real `x ∈ Set.Ioo a b` is a
sequential accumulation point of the set of all finite-graph blowup thresholds. -/
theorem exists_accumPoint_of_blowupSpectrumIntervalConjecture
    (hconj : BlowupSpectrumIntervalConjecture) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
      ∀ x ∈ Set.Ioo a b,
        IsSpectrumAccumPoint
          {y : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.blowupThreshold = y} x := by
  obtain ⟨a, b, ha0, hab, hb1, hrat⟩ := hconj
  refine ⟨a, b, ha0, hab, hb1, fun x ⟨hax, hxb⟩ ↦ ?_⟩
  rw [isSpectrumAccumPoint_iff_accPt, accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨q, hxq, hqlt⟩ := exists_rat_btwn (lt_min hxb (lt_add_of_pos_right x hε))
  obtain ⟨n, H, hH⟩ := hrat q (hax.trans hxq) (hqlt.trans_le (min_le_left _ _))
  refine ⟨(q : ℝ), ⟨hball ?_, ⟨n, H, hH⟩⟩, hxq.ne'⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)]
  have hqε : (q : ℝ) < x + ε := hqlt.trans_le (min_le_right _ _)
  linarith

/-- Open problem asking whether `H.polyRemovalThreshold` takes values outside
`{1 / (2k - 1) | k ≥ 2}` among finite graphs `H` with `H.chromaticNumber = 3`. -/
def MoreValuesPolyRemovalThreeChromaticProblem : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    H.chromaticNumber = 3 ∧ ∀ k : ℕ, 2 ≤ k → H.polyRemovalThreshold ≠ 1 / (2 * (k : ℝ) - 1)

theorem moreValuesPolyRemovalThreeChromaticProblem_def :
    MoreValuesPolyRemovalThreeChromaticProblem =
      (∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.chromaticNumber = 3 ∧
        ∀ k : ℕ, 2 ≤ k → H.polyRemovalThreshold ≠ 1 / (2 * (k : ℝ) - 1)) :=
  rfl

@[simp, grind =]
theorem moreValuesPolyRemovalThreeChromaticProblem_iff :
    MoreValuesPolyRemovalThreeChromaticProblem ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.chromaticNumber = 3 ∧
        ∀ k : ℕ, 2 ≤ k → H.polyRemovalThreshold ≠ 1 / (2 * (k : ℝ) - 1) :=
  Iff.rfl

/-- Conjecture of Fox and Wigderson (2023) that there exists a finite graph `H` whose chromatic,
homomorphism, linear-removal, and polynomial-removal thresholds are all pairwise distinct. -/
def FoxWigdersonFourThresholdsDistinctConjecture : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    List.Nodup [H.chromaticThreshold, H.homThreshold, H.linRemovalThreshold, H.polyRemovalThreshold]

theorem foxWigdersonFourThresholdsDistinctConjecture_def :
    FoxWigdersonFourThresholdsDistinctConjecture =
      (∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        List.Nodup [H.chromaticThreshold, H.homThreshold,
          H.linRemovalThreshold, H.polyRemovalThreshold]) :=
  rfl

@[simp, grind =]
theorem foxWigdersonFourThresholdsDistinctConjecture_iff :
    FoxWigdersonFourThresholdsDistinctConjecture ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        List.Nodup [H.chromaticThreshold, H.homThreshold,
          H.linRemovalThreshold, H.polyRemovalThreshold] :=
  Iff.rfl

/-- Open question asking whether for every `τ > 0` and `ε > 0` there exist `η > 0` and a finite
triangle-free graph `F` such that every maximal triangle-free graph `G` on `Fin n` with at most
`η * n ^ 2` `τ`-defective non-edges is within edit distance `ε * n ^ 2` of a blow-up of `F`. -/
def RobustSecondOrderBlowupQuestion : Prop :=
  ∀ τ ε : ℝ, 0 < τ → 0 < ε → ∃ (η : ℝ) (m : ℕ) (F : SimpleGraph (Fin m)),
    0 < η ∧ (⊤ : SimpleGraph (Fin 3)).Free F ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (⊤ : SimpleGraph (Fin 3)).IsMaximalFree G →
        (#(defectiveNonEdges G τ) : ℝ) ≤ η * (n : ℝ) ^ 2 →
        ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
          PaperLib.SimpleGraph.IsBlowup G' F ∧
            (#(symmDiff G.edgeFinset G'.edgeFinset) : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem robustSecondOrderBlowupQuestion_def :
    RobustSecondOrderBlowupQuestion =
      (∀ τ ε : ℝ, 0 < τ → 0 < ε → ∃ (η : ℝ) (m : ℕ) (F : SimpleGraph (Fin m)),
        0 < η ∧ (⊤ : SimpleGraph (Fin 3)).Free F ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (⊤ : SimpleGraph (Fin 3)).IsMaximalFree G →
            (#(defectiveNonEdges G τ) : ℝ) ≤ η * (n : ℝ) ^ 2 →
            ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
              PaperLib.SimpleGraph.IsBlowup G' F ∧
                (#(symmDiff G.edgeFinset G'.edgeFinset) : ℝ) ≤ ε * (n : ℝ) ^ 2) :=
  rfl

@[simp, grind =]
theorem robustSecondOrderBlowupQuestion_iff :
    RobustSecondOrderBlowupQuestion ↔
      ∀ τ ε : ℝ, 0 < τ → 0 < ε → ∃ (η : ℝ) (m : ℕ) (F : SimpleGraph (Fin m)),
        0 < η ∧ (⊤ : SimpleGraph (Fin 3)).Free F ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (⊤ : SimpleGraph (Fin 3)).IsMaximalFree G →
            (#(defectiveNonEdges G τ) : ℝ) ≤ η * (n : ℝ) ^ 2 →
            ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
              PaperLib.SimpleGraph.IsBlowup G' F ∧
                (#(symmDiff G.edgeFinset G'.edgeFinset) : ℝ) ≤ ε * (n : ℝ) ^ 2 :=
  Iff.rfl

/-- Open question asking whether there exists a finite graph `H` whose chromatic, homomorphism,
VC, blow-up, polynomial-removal, and linear-removal thresholds are all pairwise distinct. -/
def AllNonTautologicalThresholdsDistinctQuestion : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    List.Nodup [H.chromaticThreshold, H.homThreshold, H.vcThreshold,
      H.blowupThreshold, H.polyRemovalThreshold, H.linRemovalThreshold]

theorem allNonTautologicalThresholdsDistinctQuestion_def :
    AllNonTautologicalThresholdsDistinctQuestion =
      (∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        List.Nodup [H.chromaticThreshold, H.homThreshold, H.vcThreshold,
          H.blowupThreshold, H.polyRemovalThreshold, H.linRemovalThreshold]) :=
  rfl

@[simp, grind =]
theorem allNonTautologicalThresholdsDistinctQuestion_iff :
    AllNonTautologicalThresholdsDistinctQuestion ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        List.Nodup [H.chromaticThreshold, H.homThreshold, H.vcThreshold,
          H.blowupThreshold, H.polyRemovalThreshold, H.linRemovalThreshold] :=
  Iff.rfl

end OpenConjectures

end SimpleGraph
