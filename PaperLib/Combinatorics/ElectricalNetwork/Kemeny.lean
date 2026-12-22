/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.Probability.Kernel.PMF

/-!
# Kemeny's Constant, Vertex Moments, Normalized-Laplacian Trace, and Graph Families

Kemeny's constant for finite irreducible Markov chains and connected simple graphs, Kac's
return-time identity via first-step Poisson equations, the Palacios–Renom effective-resistance
representation and spectral lower bound via the Moore–Penrose pseudoinverse of the normalized
Laplacian, Ciardo's sharpened moment–Kemeny inequality `μ(G, v) - K(G) ≥ 1 / 2`, and exact
formulas for complete graphs `K_n`, path graphs `P_n`, and star graphs `S_n`.

## Main declarations

- **Markov-chain Kemeny constant**: `ProbabilityTheory.Kernel.kemenyConstantAt`,
  `ProbabilityTheory.Kernel.kemenyConstantAt_def`,
  `ProbabilityTheory.Kernel.mul_meanReturnTime_toReal_eq_one`,
  `ProbabilityTheory.Kernel.kemenyConstantAt_eq_of_isIrreducible`.
- **Simple-graph Kemeny constant, moments, and inequalities**: `SimpleGraph.kemenyConstant`,
  `SimpleGraph.kemenyConstant_def`, `SimpleGraph.kemenyConstant_eq_kemenyConstantAt`,
  `SimpleGraph.moment`, `SimpleGraph.moment_def`, `SimpleGraph.moment_eq_sum_degree`,
  `SimpleGraph.kemenyConstant_eq_sum_degree_mul_effectiveResistance`,
  `SimpleGraph.Iso.kemenyConstant_eq`, `SimpleGraph.Iso.moment_eq`,
  `SimpleGraph.one_half_le_moment_sub_kemenyConstant`, `SimpleGraph.kemenyConstant_le_moment`.
- **Normalized-Laplacian trace identity and spectral lower bound**:
  `SimpleGraph.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix`,
  `SimpleGraph.card_sub_one_sq_div_card_le_kemenyConstant`.
- **Canonical graph families and witnesses**: `SimpleGraph.effectiveResistance_top`,
  `SimpleGraph.moment_top`, `SimpleGraph.kemenyConstant_top`,
  `SimpleGraph.effectiveResistance_pathGraph`, `SimpleGraph.moment_pathGraph`,
  `SimpleGraph.kemenyConstant_pathGraph`, `SimpleGraph.effectiveResistance_starGraph`,
  `SimpleGraph.moment_starGraph_center`, `SimpleGraph.moment_starGraph_option_none`,
  `SimpleGraph.moment_starGraph_of_ne`, `SimpleGraph.kemenyConstant_starGraph`,
  `SimpleGraph.kemenyConstant_top_fin_three_witness`,
  `SimpleGraph.kemenyConstant_pathGraph_three_witness`,
  `SimpleGraph.kemenyConstant_starGraph_fin_four_witness`.

## References

* Nolan Faught, Mark Kempton, Adam Knudson, *A 1-Separation Formula for the Graph Kemeny
  Constant and Braess Edges*, arXiv:2108.01061 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Markov-Chain Kemeny Constant and Kac's Identity -/

namespace ProbabilityTheory.Kernel

section MarkovKemeny

variable {V : Type*} [Fintype V] [MeasurableSpace V]

/-- Kemeny's constant of a Markov kernel `κ` with respect to a stationary weight vector `π`
started at state `i`, defined as `∑ j, π j * (κ.meanHittingTime i j).toReal`. -/
noncomputable def kemenyConstantAt (κ : Kernel V V) [IsMarkovKernel κ] (π : V → ℝ) (i : V) :
    ℝ :=
  ∑ j : V, π j * (κ.meanHittingTime i j).toReal

/-- Definitional expansion of `ProbabilityTheory.Kernel.kemenyConstantAt`. -/
theorem kemenyConstantAt_def (κ : Kernel V V) [IsMarkovKernel κ] (π : V → ℝ) (i : V) :
    κ.kemenyConstantAt π i = ∑ j : V, π j * (κ.meanHittingTime i j).toReal := rfl

@[simp, grind =]
theorem kemenyConstantAt_zero (κ : Kernel V V) [IsMarkovKernel κ] (i : V) :
    κ.kemenyConstantAt 0 i = 0 := by
  simp [kemenyConstantAt_def]

/-- `kemenyConstantAt` is nonnegative whenever the weights `π` are nonnegative. -/
theorem kemenyConstantAt_nonneg (κ : Kernel V V) [IsMarkovKernel κ] {π : V → ℝ}
    (hπ : ∀ j : V, 0 ≤ π j) (i : V) : 0 ≤ κ.kemenyConstantAt π i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ j) ENNReal.toReal_nonneg

section Irreducible

variable [MeasurableSingletonClass V]

private lemma toReal_one_add_lintegral_meanHittingTime (κ : Kernel V V) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (i j : V) :
    (1 + ∫⁻ k : V, κ.meanHittingTime k j ∂(κ i)).toReal =
      1 + ∑ k : V, (κ i).real {k} * (κ.meanHittingTime k j).toReal := by
  have hfin : (∑ k : V, κ.meanHittingTime k j * (κ i) {k}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ ↦
      ENNReal.mul_ne_top (κ.meanHittingTime_ne_top_of_isIrreducible k j) (measure_ne_top _ _)
  rw [lintegral_fintype, ENNReal.toReal_add ENNReal.one_ne_top hfin, ENNReal.toReal_one,
    ENNReal.toReal_sum fun k _ ↦
      ENNReal.mul_ne_top (κ.meanHittingTime_ne_top_of_isIrreducible k j) (measure_ne_top _ _)]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [ENNReal.toReal_mul, mul_comm, Measure.real]

private lemma first_step_meanHittingTime_toReal (κ : Kernel V V) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] [DecidableEq V] (i j : V) :
    1 + ∑ k : V, (κ i).real {k} * (κ.meanHittingTime k j).toReal =
      (κ.meanHittingTime i j).toReal + if i = j then (κ.meanReturnTime j).toReal else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, κ.meanHittingTime_self, ENNReal.toReal_zero,
      zero_add, ← toReal_one_add_lintegral_meanHittingTime,
      ← κ.meanReturnTime_eq_one_add_lintegral_meanHittingTime]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, add_zero,
      ← toReal_one_add_lintegral_meanHittingTime, meanHittingTime_def,
      κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton j)
        (Set.mem_singleton_iff.not.mpr hij)]
    simp_rw [meanHittingTime_def]

private lemma sum_measureReal_singleton (μ : Measure V) [IsProbabilityMeasure μ] :
    ∑ y : V, μ.real {y} = 1 := by
  have hfin : ∀ y ∈ (Finset.univ : Finset V), μ {y} ≠ ⊤ := fun y _ ↦ measure_ne_top μ {y}
  simp_rw [Measure.real, ← ENNReal.toReal_sum hfin, sum_measure_singleton, Finset.coe_univ,
    measure_univ, ENNReal.toReal_one]

private lemma eq_of_harmonic_of_isIrreducible (κ : Kernel V V) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {f : V → ℝ}
    (hf : ∀ i : V, ∑ k : V, (κ i).real {k} * f k = f i) (i₁ i₂ : V) : f i₁ = f i₂ := by
  have : Nonempty V := ⟨i₁⟩
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hstep : ∀ {x y : V}, f x = f x₀ → 0 < κ x {y} → f y = f x₀ := fun {x y} hx hpos ↦ by
    have hsum_zero : ∑ z : V, (κ x).real {z} * (f x₀ - f z) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_measureReal_singleton (κ x), one_mul, hf x, hx, sub_self]
    have hterm : (κ x).real {y} * (f x₀ - f y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hx₀ z (Finset.mem_univ z)))).mp
        hsum_zero y (Finset.mem_univ y)
    have hrpos : 0 < (κ x).real {y} := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    linarith [(mul_eq_zero.mp hterm).resolve_left hrpos.ne']
  have hpow : ∀ (n : ℕ) {x y : V}, f x = f x₀ → 0 < (κ ^ n) x {y} → f y = f x₀ := by
    intro n
    induction n with
    | zero =>
      intro x y hx hpos
      have hxy : y = x := by
        by_contra hne
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ (measurableSet_singleton y),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))] at hpos
        exact lt_irrefl 0 hpos
      exact hxy ▸ hx
    | succ n ih =>
      intro x y hx hpos
      rw [add_comm n 1, Kernel.pow_add_apply_eq_tsum κ 1 n, pow_one, tsum_fintype,
        pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff] at hpos
      push Not at hpos
      obtain ⟨w, -, hw⟩ := hpos
      exact ih (hstep hx (pos_iff_ne_zero.mpr (left_ne_zero_of_mul hw)))
        (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw))
  have hall : ∀ z : V, f z = f x₀ := fun z ↦
    let ⟨n, hn⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) x₀ z
    hpow n rfl hn
  exact (hall i₁).trans (hall i₂).symm

/-- **Kac's return-time identity.** For a finite irreducible Markov kernel `κ` and stationary
normalized weights `π` (`∑ j, π j = 1` and `∀ j, ∑ i, π i * (κ i).real {j} = π j`),
`π j * (κ.meanReturnTime j).toReal = 1` for every state `j`. -/
theorem mul_meanReturnTime_toReal_eq_one (κ : Kernel V V) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : V → ℝ}
    (hsum : ∑ j : V, π j = 1) (hinv : ∀ j : V, ∑ i : V, π i * (κ i).real {j} = π j)
    (j : V) :
    π j * (κ.meanReturnTime j).toReal = 1 := by
  classical
  have htot :
      ∑ i : V, π i * (1 + ∑ k : V, (κ i).real {k} * (κ.meanHittingTime k j).toReal) =
      ∑ i : V, π i * ((κ.meanHittingTime i j).toReal +
        if i = j then (κ.meanReturnTime j).toReal else 0) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (π i * ·) (first_step_meanHittingTime_toReal κ i j)
  have hlhs : ∑ i : V, π i * (1 + ∑ k : V, (κ i).real {k} * (κ.meanHittingTime k j).toReal) =
      1 + ∑ k : V, π k * (κ.meanHittingTime k j).toReal := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hmul : ∑ i : V, π i * ((κ i).real {k} * (κ.meanHittingTime k j).toReal) =
        (∑ i : V, π i * (κ i).real {k}) * (κ.meanHittingTime k j).toReal := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, hinv k]
  have hrhs : ∑ i : V, π i * ((κ.meanHittingTime i j).toReal +
        if i = j then (κ.meanReturnTime j).toReal else 0) =
      (∑ i : V, π i * (κ.meanHittingTime i j).toReal) + π j * (κ.meanReturnTime j).toReal := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlhs, hrhs] at htot; linarith

/-- **Invariance of Kemeny's constant under the starting state.** For a finite irreducible Markov
kernel `κ` and stationary normalized weights `π`, `κ.kemenyConstantAt π i` is independent of `i`. -/
theorem kemenyConstantAt_eq_of_isIrreducible (κ : Kernel V V) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : V → ℝ}
    (hsum : ∑ j : V, π j = 1) (hinv : ∀ j : V, ∑ i : V, π i * (κ i).real {j} = π j)
    (i₁ i₂ : V) :
    κ.kemenyConstantAt π i₁ = κ.kemenyConstantAt π i₂ := by
  classical
  refine eq_of_harmonic_of_isIrreducible κ (f := κ.kemenyConstantAt π) (fun i ↦ ?_) i₁ i₂
  have htot : ∑ j : V, π j * (1 + ∑ k : V, (κ i).real {k} * (κ.meanHittingTime k j).toReal) =
      ∑ j : V, π j * ((κ.meanHittingTime i j).toReal +
        if i = j then (κ.meanReturnTime j).toReal else 0) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (π j * ·) (first_step_meanHittingTime_toReal κ i j)
  have hlhs : ∑ j : V, π j * (1 + ∑ k : V, (κ i).real {k} * (κ.meanHittingTime k j).toReal) =
      1 + ∑ k : V, (κ i).real {k} * κ.kemenyConstantAt π k := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [kemenyConstantAt_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∑ j : V, π j * ((κ.meanHittingTime i j).toReal +
        if i = j then (κ.meanReturnTime j).toReal else 0) =
      κ.kemenyConstantAt π i + 1 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← kemenyConstantAt_def, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_meanReturnTime_toReal_eq_one κ hsum hinv i]
  rw [hlhs, hrhs] at htot; linarith

end Irreducible

end MarkovKemeny

end ProbabilityTheory.Kernel

/-! ### 2. Simple-Graph Kemeny Constant, Moments, and Moment–Kemeny Inequalities -/

namespace SimpleGraph

section GraphKemenyAndMoment

variable {V : Type*} [Fintype V]

/-- Kemeny's constant `K(G)` of a finite simple graph `G`, defined using the discrete measurable
space `⊤` on `V` as `G.randomWalkKernel.kemenyConstantAt π (Classical.arbitrary V)` with stationary
distribution `π j = deg(j) / (2 |E|)` when `Nonempty V`, and `0` when `IsEmpty V`. -/
noncomputable def kemenyConstant (G : SimpleGraph V) : ℝ := by
  classical
  exact if h : Nonempty V then
    let _ : Nonempty V := h
    let _ : MeasurableSpace V := ⊤
    let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    G.randomWalkKernel.kemenyConstantAt
      (fun j ↦ ((G.neighborSet j).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ)))
      (Classical.arbitrary V)
  else 0

/-- Definitional expansion of `SimpleGraph.kemenyConstant`. -/
theorem kemenyConstant_def (G : SimpleGraph V) :
    G.kemenyConstant =
      @dite ℝ (Nonempty V) (Classical.propDecidable _)
        (fun h ↦
          let _ : Nonempty V := h
          let _ : MeasurableSpace V := ⊤
          let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
          G.randomWalkKernel.kemenyConstantAt
            (fun j ↦ ((G.neighborSet j).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ)))
            (Classical.arbitrary V))
        (fun _ ↦ 0) := by
  classical
  rfl

/-- The **moment** `μ(G, v) = ∑ i, deg(i) * R_eff(G, 1; i, v)` of a vertex `v` in `G`. -/
noncomputable def moment (G : SimpleGraph V) (v : V) : ℝ :=
  ∑ i : V, ((G.neighborSet i).ncard : ℝ) * G.effectiveResistance 1 i v

/-- Definitional expansion of `SimpleGraph.moment`. -/
theorem moment_def (G : SimpleGraph V) (v : V) :
    G.moment v = ∑ i : V, ((G.neighborSet i).ncard : ℝ) * G.effectiveResistance 1 i v := rfl

/-- Degree-sum form of `SimpleGraph.moment`. -/
theorem moment_eq_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.moment v = ∑ i : V, (G.degree i : ℝ) * G.effectiveResistance 1 i v := by
  simp only [moment_def, ncard_neighborSet]

@[simp, grind =]
theorem moment_bot (v : V) : (⊥ : SimpleGraph V).moment v = 0 := by
  classical simp [moment_eq_sum_degree]

/-- The moment of any vertex is nonnegative. -/
theorem moment_nonneg (G : SimpleGraph V) (v : V) : 0 ≤ G.moment v :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) ((G.resistorNetwork 1).effectiveResistance_nonneg i v)

@[simp, grind =]
theorem kemenyConstant_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.kemenyConstant = 0 := by
  rw [kemenyConstant_def]
  by_cases h : Nonempty V
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    let _ : Nonempty V := h
    let _ : MeasurableSpace V := ⊤
    let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    rw [ProbabilityTheory.Kernel.kemenyConstantAt_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Subsingleton.elim j (Classical.arbitrary V), ProbabilityTheory.Kernel.meanHittingTime_self,
      ENNReal.toReal_zero, mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Kemeny's constant of any finite simple graph is nonnegative. -/
theorem kemenyConstant_nonneg (G : SimpleGraph V) : 0 ≤ G.kemenyConstant := by
  rw [kemenyConstant_def]
  by_cases h : Nonempty V
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    let _ : Nonempty V := h
    let _ : MeasurableSpace V := ⊤
    let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    exact ProbabilityTheory.Kernel.kemenyConstantAt_nonneg _ (fun _ ↦ by positivity) _
  · rw [dite_eq_right_of_eq_false (eq_false h)]

private lemma degree_pos_of_connected {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V]
    [DecidableRel G.Adj] (v : V) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

omit [Fintype V] in
private lemma edgeFinset_card_pos_of_connected [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) [Nontrivial V] : 0 < G.edgeFinset.card := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨v⟩ := hG.nonempty; have hdeg := degree_pos_of_connected hG v
  rw [← card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  exact Finset.card_pos.mpr ⟨s(v, w), G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)⟩

omit [Fintype V] in
private lemma edgeSet_ncard_eq_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]

private lemma stationary_sum_eq_one {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] :
    ∑ j : V, (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)) = 1 := by
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hG)
  have hsum : ∑ j : V, (G.degree j : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    have hc : G.edgeFinset.card = (@SimpleGraph.edgeFinset V G G.fintypeEdgeSet).card := by
      rw [← edgeSet_ncard_eq_card_edgeFinset, ← edgeSet_ncard_eq_card_edgeFinset]
    rw [hc]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum]; exact mul_inv_cancel₀ (by positivity)

private lemma randomWalkKernel_stationary [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V]
    (j : V) :
    ∑ i : V, ((G.degree i : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (G.randomWalkKernel i).real {j} =
      (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  have hterm : ∀ i : V, ((G.degree i : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
      (G.randomWalkKernel i).real {j} =
        (if G.Adj i j then (1 : ℝ) else 0) / (2 * (G.edgeFinset.card : ℝ)) := fun i ↦ by
    have hdeg_pos : (0 : ℝ) < vertexConductance G.unitConductance i := by
      rw [G.vertexConductance_unitConductance, G.ncard_neighborSet]
      exact Nat.cast_pos.mpr (degree_pos_of_connected hG i)
    rw [G.randomWalkKernel_def, conductanceKernel_real_singleton_of_pos hdeg_pos,
      G.vertexConductance_unitConductance, G.ncard_neighborSet]
    have hne : (G.degree i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (degree_pos_of_connected hG i)).ne'
    by_cases hadj : G.Adj i j
    · simp only [G.unitConductance_of_adj hadj, NNReal.coe_one, hadj, ↓reduceIte]; field_simp [hne]
    · simp only [G.unitConductance_of_not_adj hadj, NNReal.coe_zero, hadj, ↓reduceIte]; ring
  simp_rw [hterm, ← Finset.sum_div]; congr 1
  rw [G.degree_eq_sum_if_adj]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [G.adj_comm]

/-- On a connected nontrivial finite simple graph, `G.kemenyConstant` equals
`G.randomWalkKernel.kemenyConstantAt π i` for every starting vertex `i` (with
`π j = (G.neighborSet j).ncard / (2 * G.edgeSet.ncard)`). -/
theorem kemenyConstant_eq_kemenyConstantAt_ncard [m : MeasurableSpace V]
    [hm : MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V]
    (i : V) :
    G.kemenyConstant =
      G.randomWalkKernel.kemenyConstantAt
        (fun j ↦ ((G.neighborSet j).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ))) i := by
  classical
  have htop : m = ⊤ := MeasurableSpace.ext fun s ↦
    ⟨fun _ ↦ trivial, fun _ ↦ @Set.Countable.measurableSet _ m hm s s.to_countable⟩
  revert hm; subst htop; intro hm; let _ : MeasurableSpace V := ⊤
  have hne : Nonempty V := hG.nonempty
  have hirr : Kernel.IsIrreducible Measure.count G.randomWalkKernel :=
    isIrreducible_randomWalkKernel hG
  let π : V → ℝ := fun j ↦ ((G.neighborSet j).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ))
  have hπ_eq : π = fun j ↦ (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
    funext j; simp only [π, ncard_neighborSet, edgeSet_ncard_eq_card_edgeFinset]
  have hsum : ∑ j : V, π j = 1 := hπ_eq ▸ stationary_sum_eq_one hG
  have hinv : ∀ j : V, ∑ x : V, π x * (G.randomWalkKernel x).real {j} = π j :=
    fun j ↦ by simp_rw [hπ_eq]; exact randomWalkKernel_stationary hG j
  rw [kemenyConstant_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact G.randomWalkKernel.kemenyConstantAt_eq_of_isIrreducible hsum hinv (Classical.arbitrary V) i

/-- On a connected nontrivial finite simple graph, `G.kemenyConstant` equals
`G.randomWalkKernel.kemenyConstantAt π i` for every starting vertex `i` with
`π j = deg(j) / (2 * |E|)`. -/
theorem kemenyConstant_eq_kemenyConstantAt [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] (hG : G.Connected)
    [Nontrivial V] (i : V) :
    G.kemenyConstant =
      G.randomWalkKernel.kemenyConstantAt
        (fun j ↦ (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ))) i := by
  rw [kemenyConstant_eq_kemenyConstantAt_ncard hG i]
  simp only [ncard_neighborSet, edgeSet_ncard_eq_card_edgeFinset]

private lemma commuteTime_randomWalkKernel_toReal_all [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) (i j : V) :
    (G.randomWalkKernel.meanHittingTime i j).toReal +
        (G.randomWalkKernel.meanHittingTime j i).toReal =
      2 * (G.edgeSet.ncard : ℝ) * G.effectiveResistance 1 i j := by
  let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel := isIrreducible_randomWalkKernel hG
  by_cases hij : i = j
  · subst hij
    rw [G.randomWalkKernel.meanHittingTime_self, ENNReal.toReal_zero, zero_add,
      effectiveResistance_def, (G.resistorNetwork 1).effectiveResistance_self, mul_zero]
  · rw [← ENNReal.toReal_add (G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible i j)
        (G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible j i),
      ← Kernel.commuteTime_def, commuteTime_randomWalkKernel_toReal hG hij,
      G.effectiveResistance_unitConductance hij (hG.preconnected i j)]

/-- **Palacios–Renom (2011) resistance formula (`ncard` form).** -/
theorem kemenyConstant_eq_sum_ncard_mul_effectiveResistance {G : SimpleGraph V}
    (hG : G.Connected) [Nontrivial V] :
    G.kemenyConstant =
      (1 / (4 * (G.edgeSet.ncard : ℝ))) *
        ∑ i : V, ∑ j : V,
          ((G.neighborSet i).ncard : ℝ) * ((G.neighborSet j).ncard : ℝ) *
            G.effectiveResistance 1 i j := by
  classical
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let m : ℝ := (G.edgeSet.ncard : ℝ)
  have hm_pos : 0 < m := by
    change 0 < (G.edgeSet.ncard : ℝ)
    rw [edgeSet_ncard_eq_card_edgeFinset]
    exact Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hG)
  let π : V → ℝ := fun j ↦ ((G.neighborSet j).ncard : ℝ) / (2 * m)
  have hsum : ∑ i : V, π i = 1 := by
    simp only [π, m, ncard_neighborSet, edgeSet_ncard_eq_card_edgeFinset]
    exact stationary_sum_eq_one hG
  have hdouble : G.kemenyConstant =
      ∑ i : V, ∑ j : V, π i * π j * (G.randomWalkKernel.meanHittingTime i j).toReal := by
    calc G.kemenyConstant = (∑ i : V, π i) * G.kemenyConstant := by rw [hsum, one_mul]
      _ = ∑ i : V, π i * ∑ j : V, π j * (G.randomWalkKernel.meanHittingTime i j).toReal := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by
            rw [kemenyConstant_eq_kemenyConstantAt_ncard hG i, Kernel.kemenyConstantAt_def]
      _ = ∑ i : V, ∑ j : V, π i * π j * (G.randomWalkKernel.meanHittingTime i j).toReal :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : ∑ i : V, ∑ j : V, π i * π j * (G.randomWalkKernel.meanHittingTime i j).toReal =
      ∑ i : V, ∑ j : V, π i * π j * (G.randomWalkKernel.meanHittingTime j i).toReal := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htwo : 2 * G.kemenyConstant =
      (1 / (2 * m)) * ∑ i : V, ∑ j : V,
        ((G.neighborSet i).ncard : ℝ) * ((G.neighborSet j).ncard : ℝ) *
          G.effectiveResistance 1 i j := by
    calc 2 * G.kemenyConstant = G.kemenyConstant + G.kemenyConstant := two_mul _
      _ = ∑ i : V, ∑ j : V, π i * π j * ((G.randomWalkKernel.meanHittingTime i j).toReal +
              (G.randomWalkKernel.meanHittingTime j i).toReal) := by
            nth_rw 1 [hdouble]; rw [hdouble]; nth_rw 2 [hswap]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : V, ∑ j : V, (1 / (2 * m)) * (((G.neighborSet i).ncard : ℝ) *
            ((G.neighborSet j).ncard : ℝ) * G.effectiveResistance 1 i j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [commuteTime_randomWalkKernel_toReal_all hG i j]; simp only [π, m]
            field_simp [hm_pos.ne']
      _ = _ := by simp_rw [← Finset.mul_sum]
  rw [show (1 / (2 * m)) * ∑ i : V, ∑ j : V, ((G.neighborSet i).ncard : ℝ) *
      ((G.neighborSet j).ncard : ℝ) * G.effectiveResistance 1 i j =
      2 * ((1 / (4 * m)) * ∑ i : V, ∑ j : V, ((G.neighborSet i).ncard : ℝ) *
        ((G.neighborSet j).ncard : ℝ) * G.effectiveResistance 1 i j) by ring] at htwo
  linarith [htwo]

/-- **Palacios–Renom (2011, Corollary 1) resistance formula.** For any connected finite simple
graph `G` on a nontrivial vertex type,
`K(G) = (1 / (4 |E|)) * ∑ i, ∑ j, deg(i) * deg(j) * R_eff(G, 1; i, j)`. -/
theorem kemenyConstant_eq_sum_degree_mul_effectiveResistance {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    G.kemenyConstant =
      (1 / (4 * (G.edgeFinset.card : ℝ))) *
        ∑ i : V, ∑ j : V,
          (G.degree i : ℝ) * (G.degree j : ℝ) * G.effectiveResistance 1 i j := by
  rw [kemenyConstant_eq_sum_ncard_mul_effectiveResistance hG]
  simp only [ncard_neighborSet, edgeSet_ncard_eq_card_edgeFinset]

/-- Moment-weighted form of Palacios–Renom's formula:
`K(G) = (1 / (4 |E|)) * ∑ j, deg(j) * μ(G, j)`. -/
theorem kemenyConstant_eq_sum_degree_mul_moment {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    G.kemenyConstant =
      (1 / (4 * (G.edgeFinset.card : ℝ))) * ∑ j : V, (G.degree j : ℝ) * G.moment j := by
  rw [kemenyConstant_eq_sum_degree_mul_effectiveResistance hG]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [moment_eq_sum_degree, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Fintype V] in
private lemma ncard_neighborSet_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : V) : (H.neighborSet (e i)).ncard = (G.neighborSet i).ncard := by
  have heq : (H.neighborSet (e i)) = (e : V → W) '' (G.neighborSet i) := by
    ext y; exact ⟨fun h ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa [mem_neighborSet] using h),
      e.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_rel_iff.mpr hx⟩
  rw [heq, Set.ncard_image_of_injective _ e.injective]

/-- **Isomorphism invariance of vertex moments.** -/
theorem Iso.moment_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.moment (e v) = G.moment v := by
  rw [moment_def, moment_def, Fintype.sum_equiv e.toEquiv _ _ fun i ↦ ?_]
  simp only [RelIso.coe_fn_toEquiv]
  rw [ncard_neighborSet_map_iso e i, effectiveResistance_map_iso e 1 i v]

omit [Fintype V] in
private lemma Iso.connected {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := ⟨e hG.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨w⟩ := hG.preconnected (e.symm x) (e.symm y)
  exact ⟨(w.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

/-- **Isomorphism invariance of Kemeny's constant** on connected graphs. -/
theorem Iso.kemenyConstant_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.kemenyConstant = G.kemenyConstant := by
  by_cases hnt : Nontrivial V
  · classical
    have : Nontrivial W := e.injective.nontrivial
    rw [kemenyConstant_eq_sum_degree_mul_effectiveResistance (Iso.connected e hG),
      kemenyConstant_eq_sum_degree_mul_effectiveResistance hG, e.card_edgeFinset_eq]
    congr 1
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    have hr : H.effectiveResistance 1 i j = G.effectiveResistance 1 (e.symm i) (e.symm j) := by
      simpa using effectiveResistance_map_iso e 1 (e.symm i) (e.symm j)
    change (H.degree i : ℝ) * (H.degree j : ℝ) * H.effectiveResistance 1 i j =
      (G.degree (e.symm i) : ℝ) * (G.degree (e.symm j) : ℝ) *
        G.effectiveResistance 1 (e.symm i) (e.symm j)
    simp [hr]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton W := e.symm.injective.subsingleton
    rw [kemenyConstant_of_subsingleton, kemenyConstant_of_subsingleton]

/-- Exact hitting-time formula for `μ(G, v) - K(G) = ∑ i, π_i * m_{i v}` on a connected
nontrivial graph. -/
theorem moment_sub_kemenyConstant_eq [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] (hG : G.Connected)
    [Nontrivial V] (v : V) :
    G.moment v - G.kemenyConstant =
      ∑ i : V, ((G.degree i : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
          (G.randomWalkKernel.meanHittingTime i v).toReal := by
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hG)
  rw [kemenyConstant_eq_kemenyConstantAt hG v,
    ProbabilityTheory.Kernel.kemenyConstantAt_def, moment_eq_sum_degree]
  have hterm : ∀ i : V, (G.degree i : ℝ) * G.effectiveResistance 1 i v =
      ((G.degree i : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        ((G.randomWalkKernel.meanHittingTime i v).toReal +
          (G.randomWalkKernel.meanHittingTime v i).toReal) := fun i ↦ by
    rw [commuteTime_randomWalkKernel_toReal_all hG i v, edgeSet_ncard_eq_card_edgeFinset]
    field_simp [hm_pos.ne']
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]; ring

/-- **Ciardo's moment–Kemeny inequality (sharpened).** On any connected finite simple graph with
at least two vertices, `1 / 2 ≤ G.moment v - G.kemenyConstant` for every vertex `v`. -/
theorem one_half_le_moment_sub_kemenyConstant {G : SimpleGraph V} (hG : G.Connected)
    [Nontrivial V] (v : V) :
    (1 / 2 : ℝ) ≤ G.moment v - G.kemenyConstant := by
  classical
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel := isIrreducible_randomWalkKernel hG
  let π : V → ℝ := fun i ↦ ((G.neighborSet i).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ))
  have hm_pos : (0 : ℝ) < G.edgeSet.ncard := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    exact Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hG)
  have hterm_ge : ∀ i : V, (if i = v then 0 else π i) ≤
      π i * (G.randomWalkKernel.meanHittingTime i v).toReal := fun i ↦ by
    by_cases hiv : i = v
    · subst hiv; simp [ProbabilityTheory.Kernel.meanHittingTime_self]
    · simp only [hiv, ↓reduceIte]
      exact le_mul_of_one_le_right (by positivity) <| by
        simpa using ENNReal.toReal_mono
          (G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible i v)
          (G.randomWalkKernel.one_le_meanHittingTime_of_ne hiv)
  have hsum_π : ∑ i : V, π i = 1 := by
    simpa [π, ncard_neighborSet, edgeSet_ncard_eq_card_edgeFinset] using stationary_sum_eq_one hG
  have hsum_erase : ∑ i : V, (if i = v then 0 else π i) = 1 - π v := by
    have h := Finset.add_sum_erase Finset.univ (fun i : V ↦ if i = v then (0 : ℝ) else π i)
      (Finset.mem_univ v)
    simp only [↓reduceIte, zero_add] at h
    have her : ∑ i ∈ Finset.univ.erase v, (if i = v then (0 : ℝ) else π i) =
        ∑ i ∈ Finset.univ.erase v, π i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    linarith [h, her, Finset.add_sum_erase Finset.univ π (Finset.mem_univ v), hsum_π]
  have hdeg_le : π v ≤ 1 / 2 := by
    have hdv : ((G.neighborSet v).ncard : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
      rw [ncard_neighborSet, edgeSet_ncard_eq_card_edgeFinset]
      exact Nat.cast_le.mpr (G.degree_le_card_edgeFinset v)
    dsimp only [π]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hsub := moment_sub_kemenyConstant_eq hG v
  simp_rw [← ncard_neighborSet, ← edgeSet_ncard_eq_card_edgeFinset] at hsub
  change G.moment v - G.kemenyConstant =
    ∑ i : V, π i * (G.randomWalkKernel.meanHittingTime i v).toReal at hsub
  rw [hsub]; linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_ge i, hsum_erase,
    hdeg_le]

/-- **Ciardo's moment–Kemeny inequality:** `G.kemenyConstant ≤ G.moment v`. -/
theorem kemenyConstant_le_moment {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V] (v : V) :
    G.kemenyConstant ≤ G.moment v := by
  linarith [one_half_le_moment_sub_kemenyConstant hG v]

end GraphKemenyAndMoment

/-! ### 3. Normalized-Laplacian Trace Identity and Palacios–Renom (2010) Lower Bound -/

section NormalizedLaplacianTrace

open ElectricalNetwork

variable {V : Type*} [Fintype V]

private lemma resistorNetwork_one_laplacianMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  rw [ResistorNetwork.laplacianMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix, adjMatrix]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.diagonal_apply_eq, Matrix.of_apply, G.loopless.irrefl i, sub_zero,
      G.degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : G.Adj i k <;> simp [hadj]
  · simp only [hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, zero_sub]
    by_cases hadj : G.Adj i j <;> simp [hadj]

private lemma sqrtDegMatrix_mul_invSqrtDegMatrix_of_connected [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    G.sqrtDegMatrix * G.invSqrtDegMatrix = 1 ∧ G.invSqrtDegMatrix * G.sqrtDegMatrix = 1 := by
  have hne : ∀ v : V, G.degree v ≠ 0 := fun v ↦ (degree_pos_of_connected hG v).ne'
  constructor
  · rw [G.sqrtDegMatrix_mul_invSqrtDegMatrix]
    ext i j; by_cases hij : i = j <;> simp [hij, hne, Matrix.one_apply]
  · rw [G.invSqrtDegMatrix_mul_sqrtDegMatrix]
    ext i j; by_cases hij : i = j <;> simp [hij, hne, Matrix.one_apply]

private lemma trace_hermitianRangeProj_eq_rank [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) : M.hermitianRangeProj.trace = (M.rank : ℝ) := by
  set P : Matrix V V ℝ := M.hermitianRangeProj
  have hidem : P.mulVecLin * P.mulVecLin = (1 : ℝ) • P.mulVecLin := by
    rw [one_smul]; exact LinearMap.ext fun x ↦ by
      simp only [mul_apply_eq_comp, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, P,
        Matrix.hermitianRangeProj_mul_self]
  have htr := TauCeti.LinearMap.trace_eq_mul_finrank_range hidem
  have hrange : LinearMap.range P.mulVecLin = LinearMap.range M.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨M.hermitianPseudoInverse.mulVec x, by
        simp [P, Matrix.hermitianRangeProj_def, Matrix.mulVec_mulVec]⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨M.mulVec x, ?_⟩
      change M.hermitianRangeProj.mulVec (M.mulVec x) = M.mulVec x
      rw [Matrix.mulVec_mulVec, Matrix.hermitianRangeProj_def,
        Matrix.mul_hermitianPseudoInverse_mul hM]
  rw [← Matrix.trace_mulVecLin_eq P, htr, one_mul, hrange, Matrix.finrank_range_mulVecLin]

private lemma normLapMatrix_hermitianPseudoInverse_eq_of_connected [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    let S := G.normLapMatrix
    let Q := S.hermitianRangeProj
    let Dhalf := G.sqrtDegMatrix
    let Lpinv := (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse
    S.hermitianPseudoInverse = Q * Dhalf * Lpinv * Dhalf * Q := by
  intro S Q Dhalf Lpinv
  set Dinv := G.invSqrtDegMatrix
  set N := G.resistorNetwork 1
  set L := N.laplacianMatrix
  have hN : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have ⟨_, hDinvD⟩ := sqrtDegMatrix_mul_invSqrtDegMatrix_of_connected hG
  have hS_eq : S = Dinv * L * Dinv := by
    rw [show L = G.lapMatrix ℝ from resistorNetwork_one_laplacianMatrix G]
    exact G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul
  have hQ_herm := Matrix.isHermitian_hermitianRangeProj S
  have hQ_idem := Matrix.hermitianRangeProj_mul_self S
  have hSQ := Matrix.mul_hermitianRangeProj_eq G.isHermitian_normLapMatrix
  have hQS := Matrix.hermitianRangeProj_mul_eq G.isHermitian_normLapMatrix
  let dsqrt : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
  have hQ_dsqrt : Q.mulVec dsqrt = 0 := by
    change S.hermitianRangeProj.mulVec dsqrt = 0
    rw [Matrix.hermitianRangeProj_def, (Matrix.commute_hermitianPseudoInverse S).eq,
      ← Matrix.mulVec_mulVec, G.normLapMatrix_mulVec_sqrtDeg_eq_zero, Matrix.mulVec_zero]
  have hJDQ : allOnesMatrix V * Dhalf * Q = 0 := by
    ext i k; simp only [Matrix.mul_apply, allOnesMatrix_apply, one_mul, Matrix.zero_apply]
    have hcol : ∀ j : V, ∑ r : V, Dhalf r j = dsqrt j := fun j ↦ by
      rw [show Dhalf = G.sqrtDegMatrix from rfl, G.sqrtDegMatrix_def]
      simp [dsqrt, Matrix.diagonal_apply]
    calc ∑ j : V, (∑ r : V, Dhalf r j) * Q j k
        = ∑ j : V, Q k j * dsqrt j := Finset.sum_congr rfl fun j _ ↦ by
            have hQjk : Q j k = Q k j := by
              simpa [Q, Matrix.conjTranspose_apply] using (congrFun (congrFun hQ_herm.eq j) k).symm
            rw [hcol j, hQjk, mul_comm]
      _ = (Q.mulVec dsqrt) k := rfl
      _ = 0 := by rw [hQ_dsqrt]; rfl
  set M := Q * Dhalf * Lpinv * Dhalf * Q
  have hLLpinv : L * Lpinv = 1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
    have hres := N.hermitianRangeProj_laplacianMatrix_add_allOnes hN
    rw [Matrix.hermitianRangeProj_def] at hres; exact eq_sub_of_add_eq hres
  have hSM : S * M = Q := by
    calc S * M = (S * Q) * Dhalf * Lpinv * Dhalf * Q := by simp only [M, Matrix.mul_assoc]
      _ = Dinv * L * (Dinv * Dhalf) * Lpinv * Dhalf * Q := by
          rw [show S * Q = S from hSQ, hS_eq]; simp only [Matrix.mul_assoc]
      _ = Dinv * (1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) * Dhalf * Q := by
          rw [hDinvD, Matrix.mul_one, Matrix.mul_assoc Dinv L, hLLpinv]
      _ = (Dinv * Dhalf) * Q - (Fintype.card V : ℝ)⁻¹ • (Dinv * (allOnesMatrix V * Dhalf * Q)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_assoc]
      _ = Q := by rw [hDinvD, Matrix.one_mul, hJDQ, Matrix.mul_zero, smul_zero, sub_zero]
  have hM_herm : M.IsHermitian := by
    have hLpinv_herm : Lpinv.IsHermitian := Matrix.isHermitian_hermitianPseudoInverse _
    rw [Matrix.IsHermitian]; simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hLpinv_herm.eq, G.isHermitian_sqrtDegMatrix.eq, hQ_herm.eq]
  have hMS : M * S = Q := by
    have h := congrArg Matrix.conjTranspose hSM
    rwa [Matrix.conjTranspose_mul, hM_herm.eq, G.isHermitian_normLapMatrix.eq, hQ_herm.eq] at h
  symm; refine Matrix.eq_hermitianPseudoInverse_of_penrose G.isHermitian_normLapMatrix
    (by rw [hSM, hQS]) ?_ (hSM ▸ hQ_herm) (hMS ▸ hQ_herm)
  calc M * S * M = Q * M := by rw [hMS]
    _ = M := by dsimp only [M]; simp only [← Matrix.mul_assoc]; rw [hQ_idem]

private lemma normLapMatrix_rangeProj_add_degProj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    let dsqrt : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
    G.normLapMatrix.hermitianRangeProj +
        (2 * (G.edgeFinset.card : ℝ))⁻¹ • Matrix.vecMulVec dsqrt dsqrt = 1 := by
  intro dsqrt
  set S := G.normLapMatrix; set Q := S.hermitianRangeProj
  set Dhalf := G.sqrtDegMatrix; set Dinv := G.invSqrtDegMatrix; set N := G.resistorNetwork 1
  have hN : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hG)
  have hm2 : (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := (mul_pos two_pos hm_pos).ne'
  have ⟨_, hDinvD⟩ := sqrtDegMatrix_mul_invSqrtDegMatrix_of_connected hG
  have hS_eq : S = Dinv * N.laplacianMatrix * Dinv := by
    rw [resistorNetwork_one_laplacianMatrix G]
    exact G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul
  have hdsqrt_dot : dsqrt ⬝ᵥ dsqrt = 2 * (G.edgeFinset.card : ℝ) := by
    simp only [dotProduct, dsqrt]
    have hsq : ∀ v : V, Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
      fun v ↦ Real.mul_self_sqrt (Nat.cast_nonneg _)
    simp_rw [hsq, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]; push_cast; rfl
  apply Matrix.mulVec_injective; funext x
  rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
  set c : ℝ := (dsqrt ⬝ᵥ x) / (2 * (G.edgeFinset.card : ℝ))
  let y : V → ℝ := fun v ↦ x v - c * dsqrt v
  let z : V → ℝ := fun v ↦ c * dsqrt v
  have hx : x = y + z := funext fun v ↦ by simp [y, z]
  have hy_dot : dsqrt ⬝ᵥ y = 0 := by
    have heq : ∑ v : V, dsqrt v * (x v - c * dsqrt v) =
        (dsqrt ⬝ᵥ x) - c * (dsqrt ⬝ᵥ dsqrt) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, dotProduct]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change ∑ v : V, dsqrt v * (x v - c * dsqrt v) = 0
    rw [heq, hdsqrt_dot]; dsimp only [c]; rw [div_mul_cancel₀ _ hm2, sub_self]
  have hDy_sum : ∑ v : V, (Dhalf.mulVec y) v = 0 := by
    rw [Finset.sum_congr rfl fun v _ ↦ G.sqrtDegMatrix_mulVec_apply y v]; exact hy_dot
  obtain ⟨φ, hφ⟩ := (N.exists_netCurrent_eq_iff (Dhalf.mulVec y)).mpr fun ψ hψ ↦ by
    obtain ⟨a, ha⟩ := (N.netCurrent_eq_zero_iff_const_of_connected hN ψ).mp hψ
    simp_rw [ha, ← Finset.mul_sum, hDy_sum, mul_zero]
  have hSy : S.mulVec (Dhalf.mulVec φ) = y := by
    have hLφ : N.laplacianMatrix.mulVec φ = Dhalf.mulVec y := by
      rw [ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent]; exact funext hφ
    calc S.mulVec (Dhalf.mulVec φ)
        = (Dinv * N.laplacianMatrix * Dinv * Dhalf).mulVec φ := by rw [hS_eq, Matrix.mulVec_mulVec]
      _ = (Dinv * N.laplacianMatrix).mulVec φ := by
          rw [Matrix.mul_assoc (Dinv * N.laplacianMatrix) Dinv Dhalf, hDinvD, Matrix.mul_one]
      _ = y := by rw [← Matrix.mulVec_mulVec, hLφ, Matrix.mulVec_mulVec, hDinvD, Matrix.one_mulVec]
  have hQy : Q.mulVec y = y := by
    calc Q.mulVec y = (S * S.hermitianPseudoInverse).mulVec (S.mulVec (Dhalf.mulVec φ)) := by
          rw [← hSy, show Q = S * S.hermitianPseudoInverse from Matrix.hermitianRangeProj_def S]
      _ = (S * S.hermitianPseudoInverse * S).mulVec (Dhalf.mulVec φ) := Matrix.mulVec_mulVec _ _ _
      _ = y := by rw [Matrix.mul_hermitianPseudoInverse_mul G.isHermitian_normLapMatrix, hSy]
  have hQz : Q.mulVec z = 0 := by
    change S.hermitianRangeProj.mulVec z = 0
    rw [Matrix.hermitianRangeProj_def, (Matrix.commute_hermitianPseudoInverse S).eq,
      ← Matrix.mulVec_mulVec, show z = c • dsqrt from rfl, Matrix.mulVec_smul,
      G.normLapMatrix_mulVec_sqrtDeg_eq_zero, smul_zero, Matrix.mulVec_zero]
  have hPy : (Matrix.vecMulVec dsqrt dsqrt).mulVec y = 0 := by
    funext v; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
    have hmul : ∑ w : V, dsqrt v * dsqrt w * y w = dsqrt v * (dsqrt ⬝ᵥ y) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hmul, hy_dot, mul_zero]
  have hPz : (2 * (G.edgeFinset.card : ℝ))⁻¹ • (Matrix.vecMulVec dsqrt dsqrt).mulVec z = z := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    have hmul : ∑ w : V, dsqrt v * dsqrt w * (c * dsqrt w) = c * dsqrt v * (dsqrt ⬝ᵥ dsqrt) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, hdsqrt_dot]
    calc (2 * (G.edgeFinset.card : ℝ))⁻¹ * (c * dsqrt v * (2 * (G.edgeFinset.card : ℝ)))
        = ((2 * (G.edgeFinset.card : ℝ))⁻¹ * (2 * (G.edgeFinset.card : ℝ))) * (c * dsqrt v) := by
          ring
      _ = c * dsqrt v := by rw [inv_mul_cancel₀ hm2, one_mul]
  rw [hx, Matrix.mulVec_add, hQy, hQz, add_zero, Matrix.mulVec_add, smul_add,
    hPy, smul_zero, zero_add, hPz]

private lemma trace_vecMulVec_mul (u : V → ℝ) (A : Matrix V V ℝ) :
    (Matrix.vecMulVec u u * A).trace = u ⬝ᵥ A.mulVec u := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Normalized-Laplacian trace identity for Kemeny's constant.** On any connected finite simple
graph `G`, `G.kemenyConstant = G.normLapMatrix.hermitianPseudoInverse.trace`. -/
theorem kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.kemenyConstant = G.normLapMatrix.hermitianPseudoInverse.trace := by
  by_cases hnt : Nontrivial V
  · set S := G.normLapMatrix; set Q := S.hermitianRangeProj; set Dhalf := G.sqrtDegMatrix
    set N := G.resistorNetwork 1; set Lpinv := N.laplacianMatrix.hermitianPseudoInverse
    let dsqrt : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
    let P₀ : Matrix V V ℝ := (2 * (G.edgeFinset.card : ℝ))⁻¹ • Matrix.vecMulVec dsqrt dsqrt
    have hN : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
    have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
      Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hG)
    have htr1 : S.hermitianPseudoInverse.trace = (Q * (Dhalf * Lpinv * Dhalf)).trace := by
      rw [normLapMatrix_hermitianPseudoInverse_eq_of_connected hG]
      calc (Q * Dhalf * Lpinv * Dhalf * Q).trace
          = (Q * (Q * (Dhalf * Lpinv * Dhalf))).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (Q * (Dhalf * Lpinv * Dhalf)).trace := by
            rw [← Matrix.mul_assoc Q Q, Matrix.hermitianRangeProj_mul_self S]
    have hDsq : Dhalf * Dhalf = Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ)) := by
      rw [show Dhalf = G.sqrtDegMatrix from rfl, G.sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext v; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hterm1 : (Dhalf * Lpinv * Dhalf).trace = ∑ i : V, (G.degree i : ℝ) * Lpinv i i := by
      rw [Matrix.trace_mul_cycle, hDsq]; simp [Matrix.trace, Matrix.diagonal_mul]
    have hDdsqrt : Dhalf.mulVec dsqrt = fun i : V ↦ (G.degree i : ℝ) := funext fun i ↦ by
      rw [G.sqrtDegMatrix_mulVec_apply]; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hterm2 : (P₀ * (Dhalf * Lpinv * Dhalf)).trace =
        (2 * (G.edgeFinset.card : ℝ))⁻¹ *
          ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * Lpinv i j := by
      dsimp only [P₀]; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec_mul]
      have hdot : dsqrt ⬝ᵥ (Dhalf * Lpinv * Dhalf).mulVec dsqrt =
          (Dhalf.mulVec dsqrt) ⬝ᵥ Lpinv.mulVec (Dhalf.mulVec dsqrt) := by
        have h1 : ∀ u v : V → ℝ, u ⬝ᵥ Dhalf.mulVec v = Dhalf.mulVec u ⬝ᵥ v := fun u v ↦ by
          rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
            show Dhalfᵀ = Dhalf from G.isSymm_sqrtDegMatrix.eq]
        rw [Matrix.mul_assoc Dhalf, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec]
      rw [hdot, hDdsqrt]; congr 1; simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_deg : ∑ j : V, (G.degree j : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsym : ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * Lpinv i i =
        ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * Lpinv j j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiag : ∑ i : V, (G.degree i : ℝ) * Lpinv i i =
        (1 / (4 * (G.edgeFinset.card : ℝ))) *
          ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * (Lpinv i i + Lpinv j j) := by
      have h2 : ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * (Lpinv i i + Lpinv j j) =
          4 * (G.edgeFinset.card : ℝ) * ∑ i : V, (G.degree i : ℝ) * Lpinv i i := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← hsym]
        have h3 : ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * Lpinv i i =
            (2 * (G.edgeFinset.card : ℝ)) * ∑ i : V, (G.degree i : ℝ) * Lpinv i i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hsum_deg, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h3]; ring
      rw [h2]; field_simp [hm_pos.ne']
    have hQ_sub : Q = 1 - P₀ := eq_sub_of_add_eq (normLapMatrix_rangeProj_add_degProj hG)
    have htr_eq : S.hermitianPseudoInverse.trace =
        (1 / (4 * (G.edgeFinset.card : ℝ))) *
          ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * N.mpEffectiveResistance i j := by
      rw [htr1, hQ_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hterm1, hterm2, hdiag]
      have h2l : (2 * (G.edgeFinset.card : ℝ))⁻¹ *
          ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * Lpinv i j =
          (1 / (4 * (G.edgeFinset.card : ℝ))) *
            ∑ i : V, ∑ j : V, (G.degree i : ℝ) * (G.degree j : ℝ) * (2 * Lpinv i j) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        field_simp [hm_pos.ne']; ring
      rw [h2l, ← mul_sub]; congr 1; dsimp only [Lpinv]
      simp_rw [N.mpEffectiveResistance_eq_entry, mul_sub, Finset.sum_sub_distrib]
    rw [htr_eq, kemenyConstant_eq_sum_degree_mul_effectiveResistance hG]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [effectiveResistance_def, N.mpEffectiveResistance_eq_effectiveResistance_of_connected hN]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hbot : G = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; exact fun h ↦ h.ne (Subsingleton.elim x y)
    subst hbot
    rw [kemenyConstant_of_subsingleton, normLapMatrix_bot, Matrix.hermitianPseudoInverse_zero,
      Matrix.trace_zero]

private lemma rank_normLapMatrix_of_connected [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) : G.normLapMatrix.rank = Fintype.card V - 1 := by
  by_cases hnt : Nontrivial V
  · have h1 : G.normLapMatrix.rank ≤ (G.lapMatrix ℝ).rank := by
      rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h2 : (G.lapMatrix ℝ).rank ≤ G.normLapMatrix.rank := by
      rw [← G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hN : (G.resistorNetwork 1).Connected :=
      (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
    rw [le_antisymm h1 h2, ← resistorNetwork_one_laplacianMatrix G,
      ResistorNetwork.rank_laplacianMatrix_of_connected hN]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Nonempty V := hG.nonempty
    have h1 : Fintype.card V = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hnt) Fintype.card_pos
    have hbot : G = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; exact fun h ↦ h.ne (Subsingleton.elim x y)
    subst hbot; simp [h1]

/-- **Palacios–Renom (2010) lower bound.** For any connected finite simple graph `G` on `V`,
`((Fintype.card V : ℝ) - 1) ^ 2 / (Fintype.card V : ℝ) ≤ G.kemenyConstant`. -/
theorem card_sub_one_sq_div_card_le_kemenyConstant {G : SimpleGraph V} (hG : G.Connected) :
    ((Fintype.card V : ℝ) - 1) ^ 2 / (Fintype.card V : ℝ) ≤ G.kemenyConstant := by
  classical
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set S := G.normLapMatrix
  have hS_herm : S.IsHermitian := G.isHermitian_normLapMatrix
  have hS_psd : S.PosSemidef := G.posSemidef_normLapMatrix
  have hS_pinv_psd : S.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse hS_psd
  set A : Matrix V V ℝ := CFC.sqrt S; set B : Matrix V V ℝ := CFC.sqrt S.hermitianPseudoInverse
  have hA_herm : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hB_herm : B.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S.hermitianPseudoInverse)).isHermitian
  have hAA : A * A = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
  have hBB : B * B = S.hermitianPseudoInverse := CFC.sqrt_mul_sqrt_self _ hS_pinv_psd.nonneg
  have hB_eq : B = cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S := by
    rw [show B = CFC.sqrt S.hermitianPseudoInverse from rfl,
      Matrix.cfc_sqrt_eq_cfc_real_sqrt hS_pinv_psd, Matrix.hermitianPseudoInverse_def,
      ← cfc_comp Real.sqrt (fun x : ℝ ↦ x⁻¹) S hS_herm.isSelfAdjoint
        ((S.finite_real_spectrum.image _).continuousOn _) (S.finite_real_spectrum.continuousOn _)]
    rfl
  have hAB : A * B = S.hermitianRangeProj := by
    rw [show A = CFC.sqrt S from rfl, Matrix.cfc_sqrt_eq_cfc_real_sqrt hS_psd, hB_eq,
      ← cfc_mul Real.sqrt (fun x : ℝ ↦ Real.sqrt x⁻¹) S
        (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),
      Matrix.hermitianRangeProj_eq_cfc_indicator hS_herm]
    refine cfc_congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le (spectrum_nonneg_of_nonneg hS_psd.nonneg hx) with rfl | hxpos
    · simp
    · simp [hxpos.ne', Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hxpos).ne']
  have hcs : (⟪A, B⟫_ℝ) ^ 2 ≤ ⟪A, A⟫_ℝ * ⟪B, B⟫_ℝ := by
    simpa only [sq] using real_inner_mul_inner_self_le A B
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    hA_herm.eq, hB_herm.eq, hAA, hBB, hAB] at hcs
  have htr_proj : S.hermitianRangeProj.trace = (Fintype.card V : ℝ) - 1 := by
    rw [trace_hermitianRangeProj_eq_rank hS_herm, rank_normLapMatrix_of_connected hG,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have htr_S : S.trace ≤ Fintype.card V := by
    rw [G.trace_normLapMatrix]
    calc ∑ v : V, (if G.degree v = 0 then (0 : ℝ) else 1)
        ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by split_ifs <;> norm_num
      _ = Fintype.card V := by simp
  have htr_pinv : 0 ≤ S.hermitianPseudoInverse.trace := by
    rw [← hBB]; nth_rw 1 [← hB_herm.eq]
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    exact @real_inner_self_nonneg (Matrix V V ℝ) _ _ B
  have hbound : ((Fintype.card V : ℝ) - 1) ^ 2 ≤ (Fintype.card V : ℝ) * G.kemenyConstant := by
    rw [htr_proj] at hcs; rw [kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hG]
    exact hcs.trans (mul_le_mul_of_nonneg_right htr_S htr_pinv)
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

end NormalizedLaplacianTrace

/-! ### 4. Canonical Graph Families (`K_n`, `P_n`, `S_n`) -/

section CanonicalFamilies

variable {V : Type*} [Fintype V]

/-- Unit effective resistance between distinct vertices of `K_n` equals `2 / n`. -/
theorem effectiveResistance_top {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (⊤ : SimpleGraph (Fin n)).effectiveResistance 1 i j = 2 / (n : ℝ) := by
  have hn2 : 2 ≤ n := Fintype.card_fin n ▸ Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have : Nonempty (Fin n) := ⟨i⟩
  rw [(SimpleGraph.isArcTransitive_top (V := Fin n)).isEdgeTransitive.effectiveResistance_eq
      connected_top one_pos hij,
    Fintype.card_fin, ← Set.fintypeCard_eq_ncard, card_edgeSet,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  rw [Nat.cast_div hdiv (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_sub (by omega),
    Nat.cast_one, Nat.cast_ofNat]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hn0, hn1]

/-- Vertex moment at any vertex `v` of `K_n` equals `2 * (n - 1) ^ 2 / n`. -/
theorem moment_top {n : ℕ} (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).moment v = 2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) := by
  have h1 : 1 ≤ n := v.pos
  rw [moment_eq_sum_degree, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    effectiveResistance_def, ((⊤ : SimpleGraph (Fin n)).resistorNetwork 1).effectiveResistance_self,
    mul_zero, zero_add]
  have hterm : ∀ i ∈ Finset.univ.erase v, ((⊤ : SimpleGraph (Fin n)).degree i : ℝ) *
      (⊤ : SimpleGraph (Fin n)).effectiveResistance 1 i v = ((n : ℝ) - 1) * (2 / (n : ℝ)) :=
    fun i hi ↦ by
      have hdeg : (⊤ : SimpleGraph (Fin n)).degree i = n - 1 := by
        rw [(SimpleGraph.degree_eq_card_sub_one (G := ⊤) i).mpr fun _ h ↦ h, Fintype.card_fin]
      rw [hdeg, effectiveResistance_top (Finset.ne_of_mem_erase hi), Nat.cast_sub h1, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub h1, Nat.cast_one]; ring

/-- Kemeny's constant of the complete graph `K_n` (`1 ≤ n`) equals `(n - 1) ^ 2 / n`. -/
theorem kemenyConstant_top {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).kemenyConstant = ((n : ℝ) - 1) ^ 2 / (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [kemenyConstant_of_subsingleton]; norm_num
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    rw [kemenyConstant_eq_sum_degree_mul_moment connected_top,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    have hterm : ∀ j : Fin n,
        ((⊤ : SimpleGraph (Fin n)).degree j : ℝ) * (⊤ : SimpleGraph (Fin n)).moment j =
        ((n : ℝ) - 1) * (2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ)) := fun j ↦ by
      have hdeg : (⊤ : SimpleGraph (Fin n)).degree j = n - 1 := by
        rw [(SimpleGraph.degree_eq_card_sub_one (G := ⊤) j).mpr fun _ h ↦ h, Fintype.card_fin]
      rw [hdeg, moment_top j, Nat.cast_sub hn, Nat.cast_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_div hdiv (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_sub hn,
      Nat.cast_one, Nat.cast_ofNat]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn0, hn1]; norm_num

private lemma netCurrent_pathGraph {n : ℕ} (φ : Fin n → ℝ) (x : Fin n) :
    ((pathGraph n).resistorNetwork 1).netCurrent φ x =
      (if hx0 : 0 < x.val then φ x - φ ⟨x.val - 1, by omega⟩ else 0) +
        (if hxn : x.val + 1 < n then φ x - φ ⟨x.val + 1, hxn⟩ else 0) := by
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply]
  have hterm : ∀ y : Fin n, ((pathGraph n).resistorNetwork 1).conductance x y * (φ x - φ y) =
      (if y.val + 1 = x.val then φ x - φ y else 0) +
        (if x.val + 1 = y.val then φ x - φ y else 0) := fun y ↦ by
    by_cases h1 : y.val + 1 = x.val
    · have hadj : (pathGraph n).Adj x y := pathGraph_adj.mpr (Or.inr h1)
      have h2 : ¬ x.val + 1 = y.val := by omega
      simp [resistorNetwork_conductance_of_adj one_pos hadj, h1, h2]
    · by_cases h2 : x.val + 1 = y.val
      · simp [resistorNetwork_conductance_of_adj one_pos (pathGraph_adj.mpr (Or.inl h2)), h1, h2]
      · have hnadj : ¬ (pathGraph n).Adj x y := by rw [pathGraph_adj]; tauto
        simp [resistorNetwork_conductance_of_not_adj 1 hnadj, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]; congr 1
  · by_cases hx0 : 0 < x.val
    · rw [dite_eq_left_of_eq_true (eq_true hx0)]
      have hp : ∀ y : Fin n, (if y.val + 1 = x.val then φ x - φ y else 0) =
          if y = ⟨x.val - 1, by omega⟩ then φ x - φ ⟨x.val - 1, by omega⟩ else 0 := fun y ↦ by
        by_cases hy : y = ⟨x.val - 1, by omega⟩
        · subst hy; simp [Nat.sub_add_cancel hx0]
        · simp [hy, show y.val + 1 ≠ x.val from fun h ↦ hy (Fin.ext (by simp; omega))]
      simp [hp]
    · rw [dite_eq_right_of_eq_false (eq_false hx0)]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [show y.val + 1 ≠ x.val by omega]
  · by_cases hxn : x.val + 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true hxn)]
      have hq : ∀ y : Fin n, (if x.val + 1 = y.val then φ x - φ y else 0) =
          if y = ⟨x.val + 1, hxn⟩ then φ x - φ ⟨x.val + 1, hxn⟩ else 0 := fun y ↦ by
        by_cases hy : y = ⟨x.val + 1, hxn⟩
        · subst hy; simp
        · simp [hy, show x.val + 1 ≠ y.val from fun h ↦ hy (Fin.ext (by simp; omega))]
      simp [hq]
    · rw [dite_eq_right_of_eq_false (eq_false hxn)]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [show x.val + 1 ≠ y.val by omega]

private lemma effectiveResistance_pathGraph_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (pathGraph n).effectiveResistance 1 i j = (j : ℝ) - (i : ℝ) := by
  let g : ℕ → ℝ := fun a ↦
    if a ≤ i.val then (j : ℝ) - (i : ℝ) else if a ≤ j.val then (j : ℝ) - (a : ℝ) else 0
  have hstep : ∀ a : ℕ, g a - g (a + 1) = if i.val ≤ a ∧ a < j.val then 1 else 0 := fun a ↦ by
    have hij' : i.val < j.val := hij
    rcases lt_trichotomy a i.val with ha | ha | ha
    · have ha1 : a + 1 ≤ i.val := ha
      simp [g, ha.le, ha1, show ¬ (i.val ≤ a ∧ a < j.val) by omega]
    · subst ha; have h1 : ¬ i.val + 1 ≤ i.val := by omega
      have h2 : i.val + 1 ≤ j.val := hij'
      simp [g, hij', h1, h2]
    · rcases lt_or_ge a j.val with haj | haj
      · have h1 : ¬ a ≤ i.val := by omega
        have h2 : ¬ a + 1 ≤ i.val := by omega
        have ha1 : a + 1 ≤ j.val := haj
        simp only [g, h1, h2, haj.le, ha1, ↓reduceIte, ha.le, haj, and_self,
          Nat.cast_add, Nat.cast_one]; ring
      · have h1 : ¬ a ≤ i.val := by omega
        have h2 : ¬ a + 1 ≤ i.val := by omega
        have h3 : ¬ a + 1 ≤ j.val := by omega
        have hja : g a = 0 := by
          by_cases h5 : a ≤ j.val
          · have : a = j.val := by omega
            subst this; simp [g, h1]
          · simp [g, h1, h5]
        have hja1 : g (a + 1) = 0 := by simp [g, h2, h3]
        simp [hja, hja1, show ¬ (i.val ≤ a ∧ a < j.val) by omega]
  let φ : Fin n → ℝ := fun k ↦ g k.val
  have hφ : ((pathGraph n).resistorNetwork 1).IsUnitPotential i j φ := by
    intro x; rw [netCurrent_pathGraph]
    have hl : (if hx0 : 0 < x.val then φ x - φ ⟨x.val - 1, by omega⟩ else 0) =
        if i.val < x.val ∧ x.val ≤ j.val then -1 else 0 := by
      by_cases hx0 : 0 < x.val
      · rw [dite_eq_left_of_eq_true (eq_true hx0)]
        have hsub : g (x.val - 1) - g x.val = if i.val < x.val ∧ x.val ≤ j.val then 1 else 0 := by
          simpa [Nat.sub_add_cancel hx0, show (i.val ≤ x.val - 1 ∧ x.val - 1 < j.val) ↔
            (i.val < x.val ∧ x.val ≤ j.val) by omega] using hstep (x.val - 1)
        change g x.val - g (x.val - 1) = _
        by_cases hix : i.val < x.val ∧ x.val ≤ j.val
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hix hc] at hsub
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hix hc]; linarith
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hix] at hsub
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hix]; linarith
      · rw [dite_eq_right_of_eq_false (eq_false hx0),
          ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd h1 (by omega)]
    have hr : (if hxn : x.val + 1 < n then φ x - φ ⟨x.val + 1, hxn⟩ else 0) =
        if i.val ≤ x.val ∧ x.val < j.val then 1 else 0 := by
      by_cases hxn : x.val + 1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hxn)]; exact hstep x.val
      · have hjlt : j.val < n := j.isLt
        rw [dite_eq_right_of_eq_false (eq_false hxn),
          ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ absurd h2 (by omega)]
    rw [hl, hr]; have hij' : i.val < j.val := hij
    by_cases hxi : x = i
    · subst hxi; rw [ElectricalNetwork.unitDemand_apply_left hij.ne]; simp [hij']
    · by_cases hxj : x = j
      · subst hxj; rw [ElectricalNetwork.unitDemand_apply_right hij.ne]; simp [hij']
      · rw [ElectricalNetwork.unitDemand_apply_of_ne hxi hxj]
        have h1 : x.val ≠ i.val := Fin.val_ne_of_ne hxi
        have h2 : x.val ≠ j.val := Fin.val_ne_of_ne hxj
        by_cases h : i.val < x.val ∧ x.val ≤ j.val
        · have h' : i.val ≤ x.val ∧ x.val < j.val := by omega
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd h' hc)]; ring
        · have h' : ¬ (i.val ≤ x.val ∧ x.val < j.val) := by omega
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc h')]; ring
  rw [effectiveResistance_def,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  simp [φ, g, hij.not_ge]

/-- Unit effective resistance along the path graph `P_n` equals the shortest-path distance
`|i - j|`. -/
theorem effectiveResistance_pathGraph {n : ℕ} (i j : Fin n) :
    (pathGraph n).effectiveResistance 1 i j = |(i : ℝ) - (j : ℝ)| := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [effectiveResistance_pathGraph_of_lt hij, abs_of_neg (by
      have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith)]; ring
  · rw [effectiveResistance_def, ((pathGraph n).resistorNetwork 1).effectiveResistance_self]; simp
  · rw [effectiveResistance_def, ElectricalNetwork.ResistorNetwork.effectiveResistance_symm,
      ← effectiveResistance_def, effectiveResistance_pathGraph_of_lt hij,
      abs_of_pos (by have : (j : ℝ) < (i : ℝ) := Nat.cast_lt.mpr hij; linarith)]

private lemma degree_pathGraph {n : ℕ} (x : Fin n) :
    ((pathGraph n).degree x : ℝ) =
      (if 0 < x.val then (1 : ℝ) else 0) + (if x.val + 1 < n then 1 else 0) := by
  have h1 := netCurrent_pathGraph (fun y : Fin n ↦ if y = x then (1 : ℝ) else 0) x
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply] at h1
  have hlhs : ∑ y : Fin n, ((pathGraph n).resistorNetwork 1).conductance x y *
        ((if x = x then (1 : ℝ) else 0) - if y = x then 1 else 0) =
      ((pathGraph n).degree x : ℝ) := by
    rw [degree_eq_sum_if_adj]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : (pathGraph n).Adj x y
    · simp [hadj, hadj.ne']
    · simp [hadj]
  have hrhs : (if hx0 : 0 < x.val then (if x = x then (1 : ℝ) else 0) -
        if (⟨x.val - 1, by omega⟩ : Fin n) = x then 1 else 0 else 0) +
      (if hxn : x.val + 1 < n then (if x = x then (1 : ℝ) else 0) -
        if (⟨x.val + 1, hxn⟩ : Fin n) = x then 1 else 0 else 0) =
      (if 0 < x.val then (1 : ℝ) else 0) + (if x.val + 1 < n then 1 else 0) := by
    simp only [↓reduceIte]; congr 1
    · by_cases h0 : 0 < x.val
      · have hne : (⟨x.val - 1, by omega⟩ : Fin n) ≠ x := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [h0, hne]
      · simp [h0]
    · by_cases hn : x.val + 1 < n
      · have hne : (⟨x.val + 1, hn⟩ : Fin n) ≠ x := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [hn, hne]
      · simp [hn]
  linarith [h1, hlhs, hrhs]

private lemma sum_range_cast_real (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_range_sq_cast_real (m : ℕ) :
    6 * ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_fin_ite_lt_zero {n : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin n, if 0 < i.val then f i.val else 0) = ∑ k ∈ Finset.range (n - 1), f (k + 1) := by
  rcases n with _ | m
  · simp
  · rw [Fin.sum_univ_eq_sum_range (fun x ↦ if 0 < x then f x else 0), Nat.add_sub_cancel,
      Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma sum_fin_ite_succ_lt {n : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin n, if i.val + 1 < n then f i.val else 0) = ∑ k ∈ Finset.range (n - 1), f k := by
  rcases n with _ | m
  · simp
  · rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x + 1 < m + 1 then f x else 0),
      Nat.add_sub_cancel, Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Nat.add_lt_add_right (Finset.mem_range.mp hk) 1]

/-- Vertex moment at vertex `j` of the path graph `P_n` equals `(n - 1 - j) ^ 2 + j ^ 2`. -/
theorem moment_pathGraph {n : ℕ} (j : Fin n) :
    (pathGraph n).moment j = ((n : ℝ) - 1 - (j : ℝ)) ^ 2 + (j : ℝ) ^ 2 := by
  rw [moment_eq_sum_degree]
  simp_rw [degree_pathGraph, effectiveResistance_pathGraph, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul]
  rw [sum_fin_ite_lt_zero (fun x ↦ |(x : ℝ) - (j : ℝ)|),
    sum_fin_ite_succ_lt (fun x ↦ |(x : ℝ) - (j : ℝ)|)]
  set r : ℕ := n - 1 - j.val
  have hjr : n - 1 = j.val + r := by have := j.isLt; omega
  rw [hjr, Finset.sum_range_add, Finset.sum_range_add]
  have hleft : (∑ k ∈ Finset.range j.val, |((k + 1 : ℕ) : ℝ) - (j : ℝ)|) +
      ∑ k ∈ Finset.range j.val, |(k : ℝ) - (j : ℝ)| = (j : ℝ) ^ 2 := by
    have h1 : ∀ k ∈ Finset.range j.val, |((k + 1 : ℕ) : ℝ) - (j : ℝ)| = (j : ℝ) - 1 - (k : ℝ) :=
      fun k hk ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hk))),
          Nat.cast_succ]; ring
    have h2 : ∀ k ∈ Finset.range j.val, |(k : ℝ) - (j : ℝ)| = (j : ℝ) - (k : ℝ) := fun k hk ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hk).le))]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_add_distrib]
    simp_rw [show ∀ k : ℕ, ((j : ℝ) - 1 - (k : ℝ)) + ((j : ℝ) - (k : ℝ)) =
        (2 * (j : ℝ) - 1) - 2 * (k : ℝ) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_range_cast_real]; ring
  have hright : (∑ k ∈ Finset.range r, |((j.val + k + 1 : ℕ) : ℝ) - (j : ℝ)|) +
      ∑ k ∈ Finset.range r, |((j.val + k : ℕ) : ℝ) - (j : ℝ)| = (r : ℝ) ^ 2 := by
    have h1 : ∀ k ∈ Finset.range r, |((j.val + k + 1 : ℕ) : ℝ) - (j : ℝ)| = (k : ℝ) + 1 :=
      fun k _ ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))),
          Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
    have h2 : ∀ k ∈ Finset.range r, |((j.val + k : ℕ) : ℝ) - (j : ℝ)| = (k : ℝ) := fun k _ ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))), Nat.cast_add]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_add_distrib]
    simp_rw [show ∀ k : ℕ, ((k : ℝ) + 1) + (k : ℝ) = 2 * (k : ℝ) + 1 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_cast_real]; ring
  have hr_cast : (r : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
    rw [show r = n - 1 - j.val from rfl, Nat.cast_sub (by have := j.isLt; omega),
      Nat.cast_sub j.pos, Nat.cast_one]
  linarith [hleft, hright, show (r : ℝ) ^ 2 = ((n : ℝ) - 1 - (j : ℝ)) ^ 2 by rw [hr_cast]]

private lemma card_edgeFinset_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    ((pathGraph n).edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
  have hsum : (2 : ℝ) * ((pathGraph n).edgeFinset.card : ℝ) =
      ∑ x : Fin n, ((pathGraph n).degree x : ℝ) := by
    exact_mod_cast (pathGraph n).sum_degrees_eq_twice_card_edges.symm
  simp_rw [degree_pathGraph, Finset.sum_add_distrib] at hsum
  rw [sum_fin_ite_lt_zero (fun _ ↦ (1 : ℝ)), sum_fin_ite_succ_lt (fun _ ↦ (1 : ℝ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
    at hsum
  linarith

/-- Kemeny's constant of the path graph `P_n` (`2 ≤ n`) equals `(2 * n ^ 2 - 4 * n + 3) / 6`. -/
theorem kemenyConstant_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).kemenyConstant = (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 3) / 6 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [kemenyConstant_eq_sum_degree_mul_moment hconn, card_edgeFinset_pathGraph (by omega : 1 ≤ n)]
  have hm_eq : ∀ j : Fin n, ((pathGraph n).degree j : ℝ) * (pathGraph n).moment j =
      (if 0 < j.val then ((n : ℝ) - 1 - (j.val : ℝ)) ^ 2 + (j.val : ℝ) ^ 2 else 0) +
        (if j.val + 1 < n then ((n : ℝ) - 1 - (j.val : ℝ)) ^ 2 + (j.val : ℝ) ^ 2 else 0) :=
    fun j ↦ by rw [degree_pathGraph, moment_pathGraph, add_mul]; split_ifs <;> ring
  simp_rw [hm_eq, Finset.sum_add_distrib]
  rw [sum_fin_ite_lt_zero (fun x ↦ ((n : ℝ) - 1 - (x : ℝ)) ^ 2 + (x : ℝ) ^ 2),
    sum_fin_ite_succ_lt (fun x ↦ ((n : ℝ) - 1 - (x : ℝ)) ^ 2 + (x : ℝ) ^ 2),
    ← Finset.sum_add_distrib]
  set f : ℕ → ℝ := fun k ↦ (((n : ℝ) - 1 - ((k + 1 : ℕ) : ℝ)) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) +
    (((n : ℝ) - 1 - (k : ℝ)) ^ 2 + (k : ℝ) ^ 2)
  have hf : ∀ k : ℕ, f k =
      4 * (k : ℝ) ^ 2 + (8 - 4 * (n : ℝ)) * (k : ℝ) + (2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 6) :=
    fun k ↦ by dsimp only [f]; rw [Nat.cast_add, Nat.cast_one]; ring
  have hsum_f : 6 * ∑ k ∈ Finset.range (n - 1), f k =
      4 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 3) := by
    simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hsq := sum_range_sq_cast_real (n - 1); have hlin := sum_range_cast_real (n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hsq hlin ⊢; linear_combination 4 * hsq + (24 - 12 * (n : ℝ)) * hlin
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmain : ∑ k ∈ Finset.range (n - 1), f k =
      4 * ((n : ℝ) - 1) * ((2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 3) / 6) := by linarith
  change (1 / (4 * ((n : ℝ) - 1))) * ∑ k ∈ Finset.range (n - 1), f k = _
  rw [hmain]; field_simp [hn1]

/-- Unit effective resistance on the star graph `starGraph c`: `0` on the diagonal, `1` if one
endpoint is the center `c`, and `2` between distinct leaves. -/
theorem effectiveResistance_starGraph [DecidableEq V] (c s t : V) :
    (starGraph c).effectiveResistance 1 s t =
      if s = t then 0 else if s = c ∨ t = c then 1 else 2 := by
  let φ : V → ℝ := fun x ↦
    (if x = s ∧ x ≠ c then (1 : ℝ) else 0) - (if x = t ∧ x ≠ c then 1 else 0)
  have hφ : ((starGraph c).resistorNetwork 1).IsUnitPotential s t φ := by
    intro x; rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply]
    by_cases hxc : x = c
    · subst hxc; have hφx : φ x = 0 := by simp [φ]
      have hterm : ∀ y : V, ((starGraph x).resistorNetwork 1).conductance x y * (φ x - φ y) =
          -((if y = s ∧ y ≠ x then (1 : ℝ) else 0) - (if y = t ∧ y ≠ x then 1 else 0)) := fun y ↦ by
        by_cases hyx : y = x
        · subst hyx; simp [resistorNetwork_conductance_of_not_adj]
        · rw [resistorNetwork_conductance_of_adj one_pos (starGraph_center_adj (Ne.symm hyx)),
            inv_one, one_mul, hφx, zero_sub]
      simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      have hs_sum : ∀ u : V, ∑ y : V, (if y = u ∧ y ≠ x then (1 : ℝ) else 0) =
          if x = u then 0 else 1 := fun u ↦ by
        by_cases hxu : x = u
        · subst hxu; simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun y _ ↦ by
            have hne : ¬ (y = x ∧ y ≠ x) := by tauto
            simp [hne]
        · simp only [hxu, ↓reduceIte]
          rw [Finset.sum_eq_single u (fun y _ hyu ↦ by simp [hyu])
            (fun h ↦ absurd (Finset.mem_univ u) h)]; simp [Ne.symm hxu]
      rw [hs_sum s, hs_sum t, ElectricalNetwork.unitDemand_def]
      by_cases hxs : x = s <;> by_cases hxt : x = t <;> by_cases hst : s = t <;> simp_all
    · have hφc : φ c = 0 := by simp [φ]
      have hterm : ∀ y : V, ((starGraph c).resistorNetwork 1).conductance x y * (φ x - φ y) =
          if y = c then φ x else 0 := fun y ↦ by
        by_cases hyc : y = c
        · subst hyc; simp [resistorNetwork_conductance_of_adj one_pos
            (starGraph_center_adj' (Ne.symm hxc)), hφc]
        · have hnadj : ¬ (starGraph c).Adj x y := by
            rw [starGraph_adj]; rintro ⟨_, h1 | h2⟩ <;> contradiction
          simp [resistorNetwork_conductance_of_not_adj 1 hnadj, hyc]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hφx : φ x = (if x = s then (1 : ℝ) else 0) - (if x = t then 1 else 0) := by
        simp [φ, hxc]
      rw [hφx, ElectricalNetwork.unitDemand_def]
      by_cases hxs : x = s <;> by_cases hxt : x = t <;> simp [hxs, hxt]
  rw [effectiveResistance_def,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  by_cases hst : s = t
  · subst hst; simp [φ]
  · simp only [hst, ↓reduceIte]
    by_cases hsc : s = c <;> by_cases htc : t = c
    · exact absurd (hsc.trans htc.symm) hst
    · simp [φ, hsc, htc]
    · simp [φ, hsc, htc]
    · simp [φ, hst, Ne.symm hst, hsc, htc]; ring

/-- Vertex moment at the center `c` of `starGraph c` equals `|V| - 1`. -/
theorem moment_starGraph_center (c : V) :
    (starGraph c).moment c = (Fintype.card V : ℝ) - 1 := by
  classical
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  rw [moment_eq_sum_degree, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    effectiveResistance_starGraph]; simp only [↓reduceIte, mul_zero, zero_add]
  have hterm : ∀ i ∈ Finset.univ.erase c,
      ((starGraph c).degree i : ℝ) * (starGraph c).effectiveResistance 1 i c = 1 := fun i hi ↦ by
    have hic := Finset.ne_of_mem_erase hi
    rw [degree_starGraph_of_ne_center hic, effectiveResistance_starGraph]; simp [hic]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub h1, Nat.cast_one]

/-- Vertex moment at the center `none` of `starGraph (none : Option (Fin k))` equals `k`. -/
theorem moment_starGraph_option_none (k : ℕ) :
    (starGraph (none : Option (Fin k))).moment none = (k : ℝ) := by
  rw [moment_starGraph_center, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring

/-- Vertex moment at a leaf `v ≠ c` of `starGraph c` (`2 ≤ |V|`) equals `3 * |V| - 5`. -/
theorem moment_starGraph_of_ne {c v : V} (hvc : v ≠ c) :
    (starGraph c).moment v = 3 * (Fintype.card V : ℝ) - 5 := by
  classical
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, c, hvc⟩
  rw [moment_eq_sum_degree, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    degree_starGraph_center, effectiveResistance_starGraph]
  simp only [hvc.symm, ↓reduceIte, true_or, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩),
    effectiveResistance_starGraph]; simp only [↓reduceIte, mul_zero, zero_add]
  have hterm : ∀ i ∈ (Finset.univ.erase c).erase v,
      ((starGraph c).degree i : ℝ) * (starGraph c).effectiveResistance 1 i v = 2 := fun i hi ↦ by
    have hiv := Finset.ne_of_mem_erase hi
    have hic := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    rw [degree_starGraph_of_ne_center hic, effectiveResistance_starGraph]; simp [hiv, hic, hvc]
  have hcard_er : (((Finset.univ.erase c).erase v : Finset V).card : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Nat.sub_sub,
      Nat.cast_sub h2, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_er,
    Nat.cast_sub (by omega), Nat.cast_one]; ring

/-- Kemeny's constant of the star graph `starGraph c` (`2 ≤ |V|`) equals `|V| - 3 / 2`. -/
theorem kemenyConstant_starGraph (c : V) (hV : 2 ≤ Fintype.card V) :
    (starGraph c).kemenyConstant = (Fintype.card V : ℝ) - 3 / 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  have hedge : ((starGraph c).edgeFinset.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hcast : ((starGraph c).edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by
      exact_mod_cast (isTree_starGraph c).card_edgeFinset
    linarith
  rw [kemenyConstant_eq_sum_degree_mul_moment (connected_starGraph c), hedge,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c), degree_starGraph_center,
    moment_starGraph_center, Nat.cast_sub (by omega), Nat.cast_one]
  have hterm : ∀ j ∈ Finset.univ.erase c,
      ((starGraph c).degree j : ℝ) * (starGraph c).moment j = 3 * (Fintype.card V : ℝ) - 5 :=
    fun j hj ↦ by
      have hjc := Finset.ne_of_mem_erase hj
      rw [degree_starGraph_of_ne_center hjc, moment_starGraph_of_ne hjc, Nat.cast_one, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  field_simp [hn1]; ring

end CanonicalFamilies

/-! ### 5. Concrete Nontrivial Witnesses (`K_3`, `P_3`, `S_4`) -/

section Witnesses

/-- Complete graph `K_3` witness: `K(K_3) = 4 / 3`, `μ(K_3, 0) = 8 / 3`, and
`μ(K_3, 0) - K(K_3) ≥ 1 / 2`. -/
theorem kemenyConstant_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).kemenyConstant = 4 / 3 ∧ (⊤ : SimpleGraph (Fin 3)).moment 0 = 8 / 3 ∧
      (1 / 2 : ℝ) ≤ (⊤ : SimpleGraph (Fin 3)).moment 0 - (⊤ : SimpleGraph (Fin 3)).kemenyConstant :=
  ⟨by rw [kemenyConstant_top (by decide : 1 ≤ 3)]; norm_num,
   by rw [moment_top (0 : Fin 3)]; norm_num,
   by rw [kemenyConstant_top (by decide : 1 ≤ 3), moment_top (0 : Fin 3)]; norm_num⟩

/-- Path graph `P_3` witness: `K(P_3) = 3 / 2`, `μ(P_3, 1) = 2`, and `μ(P_3, 1) - K(P_3) = 1 / 2`
attains equality in Ciardo's sharpened bound, while strictly exceeding Palacios–Renom's bound
`4 / 3 < 3 / 2`. -/
theorem kemenyConstant_pathGraph_three_witness :
    (pathGraph 3).kemenyConstant = 3 / 2 ∧ (pathGraph 3).moment 1 = 2 ∧
      (pathGraph 3).moment 1 - (pathGraph 3).kemenyConstant = 1 / 2 ∧
      ((3 : ℝ) - 1) ^ 2 / 3 < (pathGraph 3).kemenyConstant :=
  ⟨by rw [kemenyConstant_pathGraph (by decide : 2 ≤ 3)]; norm_num,
   by rw [moment_pathGraph (1 : Fin 3)]; norm_num,
   by rw [kemenyConstant_pathGraph (by decide : 2 ≤ 3), moment_pathGraph (1 : Fin 3)]; norm_num,
   by rw [kemenyConstant_pathGraph (by decide : 2 ≤ 3)]; norm_num⟩

/-- Star graph `S_4` witness: `K(S_4) = 5 / 2`, `μ(S_4, 0) = 3`, and `μ(S_4, 0) - K(S_4) = 1 / 2`
attains exact equality in Ciardo's sharpened moment–Kemeny bound. -/
theorem kemenyConstant_starGraph_fin_four_witness :
    (starGraph (0 : Fin 4)).kemenyConstant = 5 / 2 ∧ (starGraph (0 : Fin 4)).moment 0 = 3 ∧
      (starGraph (0 : Fin 4)).moment 0 - (starGraph (0 : Fin 4)).kemenyConstant = 1 / 2 :=
  ⟨by rw [kemenyConstant_starGraph (0 : Fin 4) (by decide : 2 ≤ Fintype.card (Fin 4))]; norm_num,
   by rw [moment_starGraph_center (0 : Fin 4)]; norm_num,
   by rw [kemenyConstant_starGraph (0 : Fin 4) (by decide : 2 ≤ Fintype.card (Fin 4)),
     moment_starGraph_center (0 : Fin 4)]; norm_num⟩

end Witnesses

end SimpleGraph

end
