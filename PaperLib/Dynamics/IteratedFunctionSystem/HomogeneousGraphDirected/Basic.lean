module

public import PaperLib.Computability.Automata.BuchiAutomaton
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Homogeneous Contracting Similarity Systems, Coding Maps, and Limit Set Dimension Upper Bounds

This module builds on the canonical contracting-similarity predicate
`Dynamics.IsContractingSimilarity`, finite-word composition `Dynamics.wordMap`, and
nondeterministic Büchi automaton model `NBA` to develop symbolic coding maps for homogeneous
contracting similarity systems on general complete metric spaces, normed-field radix similarity
bridges (covering both `ℝ` and `ℂ`), and general Hausdorff dimension upper bounds for
Büchi-recognizable `ω`-languages:

1. **Homogeneous coding maps**: `Dynamics.dimH_image_wordMap`, `Dynamics.homCodingMap`,
   `Dynamics.tendsto_wordMap_ofFn`, `Dynamics.homCodingMap_shift`,
   `Dynamics.homCodingMap_shift_one`, and `Dynamics.continuous_homCodingMap`.
2. **Normed-field radix similarity bridges**: `Dynamics.radixSimilarityBranch`,
   `Dynamics.isContractingSimilarity_radixSimilarityBranch`,
   `Dynamics.wordMap_radixSimilarityBranch_ofFn`, and
   `Dynamics.homCodingMap_radixSimilarityBranch_eq_tsum`.
3. **General Hausdorff dimension upper bounds**: `Dynamics.stateOmegaSet`, `Dynamics.stateLimitSet`,
   `Dynamics.isCompact_stateLimitSet`, `Dynamics.dimH_stateLimitSet_le`, and
   `Dynamics.dimH_language_le`, together with shared finite-walk counting lemmas
   `Dynamics.classWalkSet`, `Dynamics.ncard_classWalkSet_eq_pow`.

## Main declarations

- `Dynamics.dimH_image_wordMap`, `Dynamics.homCodingMap`, `Dynamics.tendsto_wordMap_ofFn`,
  `Dynamics.homCodingMap_shift`, `Dynamics.homCodingMap_shift_one`,
  `Dynamics.continuous_homCodingMap`.
- `Dynamics.radixSimilarityBranch`, `Dynamics.isContractingSimilarity_radixSimilarityBranch`,
  `Dynamics.wordMap_radixSimilarityBranch_ofFn`,
  `Dynamics.homCodingMap_radixSimilarityBranch_eq_tsum`.
- `Dynamics.stateOmegaSet`, `Dynamics.stateLimitSet`, `Dynamics.isCompact_stateLimitSet`,
  `Dynamics.classWalkSet`, `Dynamics.ncard_classWalkSet_eq_pow`,
  `Dynamics.dimH_stateLimitSet_le`, `Dynamics.dimH_language_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Homogeneous Contracting Similarity Coding Maps and Radix Bridges -/

section HomogeneousSimilarity

variable {A X : Type*}

private lemma dist_wordMap_eq [MetricSpace X] {Φ : A → X → X} {r : ℝ}
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) (w : Word A) (x y : X) :
    dist (wordMap Φ w x) (wordMap Φ w y) = r ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, (hΦ a).dist_eq, ih,
      List.length_cons, pow_succ', mul_assoc]

/-- Word compositions of a homogeneous contracting similarity system preserve Hausdorff dimension
on any metric space. -/
theorem dimH_image_wordMap [MetricSpace X] {Φ : A → X → X} {r : ℝ}
    (hr₀ : 0 < r) (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) (w : Word A) (S : Set X) :
    dimH (wordMap Φ w '' S) = dimH S := by
  have hrpos : 0 < r ^ w.length := pow_pos hr₀ w.length
  let K₁ : ℝ≥0 := ⟨r ^ w.length, hrpos.le⟩
  let K₂ : ℝ≥0 := ⟨(r ^ w.length)⁻¹, (inv_pos.mpr hrpos).le⟩
  have hLip : LipschitzWith K₁ (wordMap Φ w) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (dist_wordMap_eq hΦ w x y).le
  have hAnti : AntilipschitzWith K₂ (wordMap Φ w) :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      change dist x y ≤ (r ^ w.length)⁻¹ * dist (wordMap Φ w x) (wordMap Φ w y)
      rw [dist_wordMap_eq hΦ w x y, ← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul]
  exact le_antisymm (hLip.dimH_image_le S) (hAnti.le_dimH_image S)

/-- Symbolic coding map sending an infinite word `w : ℕ → A` to the limit of `wordMap Φ`
applied along prefixes of `w` to an arbitrary basepoint. -/
noncomputable def homCodingMap [MetricSpace X] [Nonempty X]
    (Φ : A → X → X) (w : ℕ → A) : X :=
  limUnder Filter.atTop fun n ↦ wordMap Φ (List.ofFn fun i : Fin n ↦ w i) (Classical.arbitrary X)

theorem homCodingMap_def [MetricSpace X] [Nonempty X]
    (Φ : A → X → X) (w : ℕ → A) :
    homCodingMap Φ w =
      limUnder Filter.atTop
        fun n ↦ wordMap Φ (List.ofFn fun i : Fin n ↦ w i) (Classical.arbitrary X) :=
  rfl

private lemma list_ofFn_succ_snoc {n : ℕ} (f : Fin (n + 1) → A) :
    List.ofFn f = List.ofFn (fun i : Fin n ↦ f i.castSucc) ++ [f (Fin.last n)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, ih (fun i ↦ f i.succ)]
    simp [Fin.castSucc_succ, Fin.last]

private lemma list_ofFn_add {m n : ℕ} (w : ℕ → A) :
    (List.ofFn fun i : Fin (m + n) ↦ w i) =
      (List.ofFn fun i : Fin m ↦ w i) ++ (List.ofFn fun i : Fin n ↦ w (m + i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (List.ofFn fun i : Fin (m + (n + 1)) ↦ w i) =
        (List.ofFn fun i : Fin (m + n) ↦ w i) ++ [w (m + n)] := by
      simpa [Fin.val_castSucc, Fin.val_last] using
        list_ofFn_succ_snoc (fun i : Fin (m + n + 1) ↦ w i)
    have h2 : (List.ofFn fun i : Fin (n + 1) ↦ w (m + i)) =
        (List.ofFn fun i : Fin n ↦ w (m + i)) ++ [w (m + n)] := by
      simpa [Fin.val_castSucc, Fin.val_last, add_assoc] using
        list_ofFn_succ_snoc (fun i : Fin (n + 1) ↦ w (m + i))
    rw [h1, ih, h2, List.append_assoc]

private lemma exists_wordMap_step_bound [PseudoMetricSpace X] [Finite A]
    {Φ : A → X → X} (x₀ : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, dist x₀ (Φ a x₀) ≤ C := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA => exact ⟨0, le_rfl, fun a ↦ (hA.false a).elim⟩
  | inr hA =>
    have : Fintype A := Fintype.ofFinite A
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ dist x₀ (Φ a x₀)
    exact ⟨C, dist_nonneg.trans (Finset.le_sup' (fun a : A ↦ dist x₀ (Φ a x₀))
      (Finset.mem_univ (Classical.arbitrary A))),
      fun a ↦ Finset.le_sup' (fun a : A ↦ dist x₀ (Φ a x₀)) (Finset.mem_univ a)⟩

private lemma dist_wordMap_ofFn_succ [MetricSpace X] {Φ : A → X → X} {r : ℝ}
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) (w : ℕ → A) (x₀ : X) (n : ℕ) :
    dist (wordMap Φ (List.ofFn fun i : Fin n ↦ w i) x₀)
        (wordMap Φ (List.ofFn fun i : Fin (n + 1) ↦ w i) x₀) =
      r ^ n * dist x₀ (Φ (w n) x₀) := by
  have hsnoc : (List.ofFn fun i : Fin (n + 1) ↦ w i) =
      (List.ofFn fun i : Fin n ↦ w i) ++ [w n] := by
    simpa [Fin.val_castSucc, Fin.val_last] using
      list_ofFn_succ_snoc (fun i : Fin (n + 1) ↦ w i)
  rw [hsnoc, wordMap_append, Function.comp_apply, wordMap_singleton,
    dist_wordMap_eq hΦ, List.length_ofFn]

private lemma tendsto_wordMap_ofFn_self [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite A] {Φ : A → X → X} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) (x₀ : X) (w : ℕ → A) :
    Tendsto (fun n ↦ wordMap Φ (List.ofFn fun i : Fin n ↦ w i) x₀) atTop
      (𝓝 (homCodingMap Φ w)) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_wordMap_step_bound (Φ := Φ) (Classical.arbitrary X)
  have hcauchy : CauchySeq fun n ↦
      wordMap Φ (List.ofFn fun i : Fin n ↦ w i) (Classical.arbitrary X) := by
    refine cauchySeq_of_le_geometric r C₀ hr₁ fun n ↦ ?_
    rw [dist_wordMap_ofFn_succ hΦ w (Classical.arbitrary X) n, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₀ (w n)) (pow_nonneg hr₀.le n)
  have hlim : Tendsto (fun n ↦
      wordMap Φ (List.ofFn fun i : Fin n ↦ w i) (Classical.arbitrary X)) atTop
      (𝓝 (homCodingMap Φ w)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hdiff : Tendsto (fun n ↦ dist
      (wordMap Φ (List.ofFn fun i : Fin n ↦ w i) (Classical.arbitrary X))
      (wordMap Φ (List.ofFn fun i : Fin n ↦ w i) x₀)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ r ^ n * dist (Classical.arbitrary X) x₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).mul_const
        (dist (Classical.arbitrary X) x₀)
    refine h0.congr fun n ↦ ?_
    rw [dist_wordMap_eq hΦ, List.length_ofFn]
  exact hlim.congr_dist hdiff

/-- For every basepoint `x₀ : X`, `wordMap Φ (List.ofFn (fun i : Fin n ↦ w i)) x₀` converges to
`homCodingMap Φ w`, with an explicit geometric tail bound `≤ C * r ^ n` independent of `w`. -/
theorem tendsto_wordMap_ofFn [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite A]
    {Φ : A → X → X} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) (x₀ : X) :
    (∀ w : ℕ → A,
      Tendsto (fun n ↦ wordMap Φ (List.ofFn fun i : Fin n ↦ w i) x₀) atTop
        (𝓝 (homCodingMap Φ w))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → A) (n : ℕ),
        dist (wordMap Φ (List.ofFn fun i : Fin n ↦ w i) x₀) (homCodingMap Φ w) ≤ C * r ^ n := by
  refine ⟨tendsto_wordMap_ofFn_self hr₀ hr₁ hΦ x₀, ?_⟩
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_wordMap_step_bound (Φ := Φ) x₀
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  refine ⟨C₀ / (1 - r), div_nonneg hC₀_nn h1r.le, fun w n ↦ ?_⟩
  have hstep : ∀ k : ℕ,
      dist (wordMap Φ (List.ofFn fun i : Fin k ↦ w i) x₀)
        (wordMap Φ (List.ofFn fun i : Fin (k + 1) ↦ w i) x₀) ≤ C₀ * r ^ k := fun k ↦ by
    rw [dist_wordMap_ofFn_succ hΦ w x₀ k, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₀ (w k)) (pow_nonneg hr₀.le k)
  have hle := dist_le_of_le_geometric_of_tendsto r C₀ hr₁ hstep
    (tendsto_wordMap_ofFn_self hr₀ hr₁ hΦ x₀ w) n
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hle

/-- Prefix-shift factorization of `Dynamics.homCodingMap`. -/
theorem homCodingMap_shift [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite A]
    {Φ : A → X → X} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) (m : ℕ) (w : ℕ → A) :
    homCodingMap Φ w =
      wordMap Φ (List.ofFn fun i : Fin m ↦ w i) (homCodingMap Φ fun k ↦ w (m + k)) := by
  let x₀ := Classical.arbitrary X
  have hleft : Tendsto
      (fun n ↦ wordMap Φ (List.ofFn fun i : Fin (n + m) ↦ w i) x₀) atTop
      (𝓝 (homCodingMap Φ w)) :=
    ((tendsto_wordMap_ofFn hr₀ hr₁ hΦ x₀).1 w).comp (tendsto_add_atTop_nat m)
  have hright : Tendsto
      (fun n ↦ wordMap Φ (List.ofFn fun i : Fin m ↦ w i)
        (wordMap Φ (List.ofFn fun i : Fin n ↦ w (m + i)) x₀)) atTop
      (𝓝 (wordMap Φ (List.ofFn fun i : Fin m ↦ w i)
        (homCodingMap Φ fun k ↦ w (m + k)))) :=
    ((continuous_wordMap (fun a ↦ (hΦ a).continuous) _).tendsto _).comp
      ((tendsto_wordMap_ofFn hr₀ hr₁ hΦ x₀).1 (fun k ↦ w (m + k)))
  have heq : (fun n ↦ wordMap Φ (List.ofFn fun i : Fin (n + m) ↦ w i) x₀) =
      fun n ↦ wordMap Φ (List.ofFn fun i : Fin m ↦ w i)
        (wordMap Φ (List.ofFn fun i : Fin n ↦ w (m + i)) x₀) := by
    ext n
    rw [add_comm n m, list_ofFn_add, wordMap_append, Function.comp_apply]
  exact tendsto_nhds_unique (heq ▸ hleft) hright

/-- One-step shift identity `homCodingMap Φ w = Φ (w 0) (homCodingMap Φ (fun k ↦ w (k + 1)))`. -/
theorem homCodingMap_shift_one [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite A]
    {Φ : A → X → X} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) (w : ℕ → A) :
    homCodingMap Φ w = Φ (w 0) (homCodingMap Φ fun k ↦ w (k + 1)) := by
  simpa [add_comm] using homCodingMap_shift hr₀ hr₁ hΦ 1 w

/-- Continuity of `Dynamics.homCodingMap` from `(ℕ → A)` (with discrete `A`) to `X`. -/
theorem continuous_homCodingMap [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] {Φ : A → X → X} {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hΦ : ∀ a : A, IsContractingSimilarity r (Φ a)) :
    Continuous (homCodingMap Φ) := by
  let x₀ := Classical.arbitrary X
  obtain ⟨_, C, hC_nn, hC⟩ := tendsto_wordMap_ofFn hr₀ hr₁ hΦ x₀
  refine continuous_iff_continuousAt.mpr fun w ↦ continuousAt_iff'.mpr fun ε hε ↦ ?_
  have h0 : Tendsto (fun n : ℕ ↦ 2 * (C * r ^ n)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul (2 * C)
    simpa [mul_assoc] using hpow
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hε))
  let U : Set (ℕ → A) := ⋂ i : Fin N, (fun u : ℕ → A ↦ u i) ⁻¹' {w i}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {w i}).preimage (continuous_apply i.val)
  have hwU : w ∈ U := by
    simp [U]
  refine Filter.mem_of_superset (hU_open.mem_nhds hwU) fun u huU ↦ ?_
  have hpref : (List.ofFn fun i : Fin N ↦ u i) = List.ofFn fun i : Fin N ↦ w i := by
    congr 1
    ext i
    simpa [U] using mem_iInter.mp huU i
  have hdu := hC u N
  have hdw := hC w N
  rw [hpref] at hdu
  calc dist (homCodingMap Φ u) (homCodingMap Φ w)
      ≤ dist (homCodingMap Φ u) (wordMap Φ (List.ofFn fun i : Fin N ↦ w i) x₀) +
          dist (wordMap Φ (List.ofFn fun i : Fin N ↦ w i) x₀) (homCodingMap Φ w) :=
        dist_triangle _ _ _
    _ ≤ C * r ^ N + C * r ^ N := add_le_add ((dist_comm _ (homCodingMap Φ u)).symm ▸ hdu) hdw
    _ = 2 * (C * r ^ N) := by ring
    _ < ε := hN N le_rfl

/-- Normed-field radix similarity branch `z ↦ (z + val a) / β`. -/
noncomputable def radixSimilarityBranch {𝕜 : Type*} [DivisionRing 𝕜]
    (β : 𝕜) (val : A → 𝕜) (a : A) (z : 𝕜) : 𝕜 :=
  (z + val a) / β

theorem radixSimilarityBranch_def {𝕜 : Type*} [DivisionRing 𝕜]
    (β : 𝕜) (val : A → 𝕜) (a : A) (z : 𝕜) :
    radixSimilarityBranch β val a z = (z + val a) / β :=
  rfl

@[simp, grind =]
theorem radixSimilarityBranch_apply {𝕜 : Type*} [DivisionRing 𝕜]
    (β : 𝕜) (val : A → 𝕜) (a : A) (z : 𝕜) :
    radixSimilarityBranch β val a z = (z + val a) / β :=
  rfl

/-- Over any normed field `𝕜`, if `1 < ‖β‖`, then each branch `radixSimilarityBranch β val a` is a
contracting similarity with ratio `‖β‖⁻¹`. -/
theorem isContractingSimilarity_radixSimilarityBranch {𝕜 : Type*} [NormedField 𝕜]
    {β : 𝕜} (hβ : 1 < ‖β‖) (val : A → 𝕜) (a : A) :
    IsContractingSimilarity ‖β‖⁻¹ (radixSimilarityBranch β val a) := by
  have hβpos : 0 < ‖β‖ := zero_lt_one.trans hβ
  refine ⟨inv_pos.mpr hβpos, inv_lt_one_of_one_lt₀ hβ, fun x y ↦ ?_⟩
  rw [radixSimilarityBranch_apply, radixSimilarityBranch_apply, dist_eq_norm, dist_eq_norm,
    div_sub_div_same, add_sub_add_right_eq_sub, norm_div, div_eq_inv_mul]

/-- Evaluating `wordMap (radixSimilarityBranch β val)` along the length-`n` prefix of `w`
expands as `z / β ^ n + ∑ k ∈ Finset.range n, val (w k) / β ^ (k + 1)`. -/
lemma wordMap_radixSimilarityBranch_ofFn {𝕜 : Type*} [NormedField 𝕜]
    (β : 𝕜) (val : A → 𝕜) (w : ℕ → A) (n : ℕ) (z : 𝕜) :
    wordMap (radixSimilarityBranch β val) (List.ofFn fun i : Fin n ↦ w i) z =
      z / β ^ n + ∑ k ∈ Finset.range n, val (w k) / β ^ (k + 1) := by
  induction n generalizing z w with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, wordMap_cons, Function.comp_apply]
    have htail : (fun i : Fin n ↦ w i.succ) = fun i : Fin n ↦ w (i + 1) := by
      ext i; simp [Fin.val_succ]
    rw [htail, ih (fun k ↦ w (k + 1)) z, radixSimilarityBranch_apply, Finset.sum_range_succ']
    simp only [Fin.val_zero, add_div, Finset.sum_div, div_div]
    have hpow : β ^ n * β = β ^ (n + 1) := by rw [pow_succ]
    have hpow' : ∀ x : ℕ, β ^ (x + 1) * β = β ^ (x + 1 + 1) := fun x ↦ (pow_succ β (x + 1)).symm
    simp_rw [hpow, hpow']
    rw [pow_one]
    ring

/-- The coding map of `radixSimilarityBranch β val` over any complete normed field equals the
infinite radix series `∑' k : ℕ, val (w k) / β ^ (k + 1)`, and the series satisfies `HasSum`. -/
theorem homCodingMap_radixSimilarityBranch_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [Finite A] {β : 𝕜} (hβ : 1 < ‖β‖) (val : A → 𝕜) (w : ℕ → A) :
    HasSum (fun k : ℕ ↦ val (w k) / β ^ (k + 1))
        (homCodingMap (radixSimilarityBranch β val) w) ∧
      homCodingMap (radixSimilarityBranch β val) w =
        ∑' k : ℕ, val (w k) / β ^ (k + 1) := by
  have hβpos : 0 < ‖β‖ := zero_lt_one.trans hβ
  have hr₀ : 0 < ‖β‖⁻¹ := inv_pos.mpr hβpos
  have hr₁ : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hΦ := isContractingSimilarity_radixSimilarityBranch (A := A) hβ val
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, val (w k) / β ^ (k + 1)) atTop
      (𝓝 (homCodingMap (radixSimilarityBranch β val) w)) := by
    have h0 := (tendsto_wordMap_ofFn hr₀ hr₁ hΦ (0 : 𝕜)).1 w
    refine h0.congr fun n ↦ ?_
    rw [wordMap_radixSimilarityBranch_ofFn, zero_div, zero_add]
  obtain ⟨C, _, hC⟩ := exists_wordMap_step_bound (Φ := radixSimilarityBranch β val) (0 : 𝕜)
  have hval_bd : ∀ k : ℕ, ‖val (w k)‖ ≤ C * ‖β‖ := fun k ↦ by
    have hle := hC (w k)
    rw [dist_zero_left, radixSimilarityBranch_apply, zero_add, norm_div] at hle
    exact (div_le_iff₀ hβpos).mp hle
  have hsumm_norm : Summable fun k : ℕ ↦ ‖val (w k) / β ^ (k + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr₀.le hr₁).mul_left C)
    rw [norm_div, norm_pow, pow_succ', inv_pow, ← div_eq_mul_inv, div_eq_mul_inv]
    calc ‖val (w k)‖ * (‖β‖ * ‖β‖ ^ k)⁻¹
        ≤ (C * ‖β‖) * (‖β‖ * ‖β‖ ^ k)⁻¹ := by gcongr; exact hval_bd k
      _ = C * (‖β‖ ^ k)⁻¹ := by
          have hβne : ‖β‖ ≠ 0 := hβpos.ne'
          field_simp [hβne]
  have hs : HasSum (fun k : ℕ ↦ val (w k) / β ^ (k + 1))
      (homCodingMap (radixSimilarityBranch β val) w) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm).mpr hlim
  exact ⟨hs, hs.tsum_eq.symm⟩

end HomogeneousSimilarity

/-! ### 2. Upper Bound on Hausdorff Dimension (General Metric Space) -/

section UpperBound

variable {α σ X : Type*}

/-- The set of infinite words `w : ℕ → α` generated by an infinite run of `B` starting at `q₀`
and staying inside `C : Set σ`. -/
def stateOmegaSet (B : NBA α σ) (C : Set σ) (q₀ : σ) : Set (ℕ → α) :=
  {w | ∃ r : ℕ → σ, r 0 = q₀ ∧ (∀ k, r k ∈ C) ∧ B.IsInfiniteRun w r}

theorem stateOmegaSet_def (B : NBA α σ) (C : Set σ) (q₀ : σ) :
    stateOmegaSet B C q₀ =
      {w | ∃ r : ℕ → σ, r 0 = q₀ ∧ (∀ k, r k ∈ C) ∧ B.IsInfiniteRun w r} :=
  rfl

@[simp, grind =]
theorem mem_stateOmegaSet_iff {B : NBA α σ} {C : Set σ} {q₀ : σ} {w : ℕ → α} :
    w ∈ stateOmegaSet B C q₀ ↔
      ∃ r : ℕ → σ, r 0 = q₀ ∧ (∀ k, r k ∈ C) ∧ B.IsInfiniteRun w r :=
  Iff.rfl

/-- The image of `stateOmegaSet B C q₀` under the coding map `homCodingMap Φ`. -/
noncomputable def stateLimitSet [MetricSpace X] [Nonempty X]
    (Φ : α → X → X) (B : NBA α σ) (C : Set σ) (q₀ : σ) : Set X :=
  homCodingMap Φ '' stateOmegaSet B C q₀

theorem stateLimitSet_def [MetricSpace X] [Nonempty X]
    (Φ : α → X → X) (B : NBA α σ) (C : Set σ) (q₀ : σ) :
    stateLimitSet Φ B C q₀ = homCodingMap Φ '' stateOmegaSet B C q₀ :=
  rfl

@[simp, grind =]
theorem mem_stateLimitSet_iff [MetricSpace X] [Nonempty X]
    {Φ : α → X → X} {B : NBA α σ} {C : Set σ} {q₀ : σ} {x : X} :
    x ∈ stateLimitSet Φ B C q₀ ↔ ∃ w ∈ stateOmegaSet B C q₀, homCodingMap Φ w = x :=
  Iff.rfl

/-- Over finite state and alphabet types, `stateLimitSet Φ B C q₀` is compact. -/
theorem isCompact_stateLimitSet [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite σ] [Finite α] {Φ : α → X → X} {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hΦ : ∀ a : α, IsContractingSimilarity r (Φ a))
    (B : NBA α σ) (C : Set σ) (q₀ : σ) :
    IsCompact (stateLimitSet Φ B C q₀) := by
  classical
  let _ : TopologicalSpace σ := ⊥
  have : DiscreteTopology σ := ⟨rfl⟩
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  have : CompactSpace σ := Finite.compactSpace
  have : CompactSpace α := Finite.compactSpace
  let E : Set (σ × α × σ) := {e | e.2.2 ∈ B.step e.1 e.2.1}
  let S : Set ((ℕ → σ) × (ℕ → α)) :=
    {z | z.1 0 = q₀} ∩ (⋂ k : ℕ, {z | z.1 k ∈ C}) ∩
      (⋂ k : ℕ, {z | z.1 (k + 1) ∈ B.step (z.1 k) (z.2 k)})
  have hS_closed : IsClosed S := by
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact (isClosed_discrete ({q₀} : Set σ)).preimage
        ((continuous_apply 0).comp
          (continuous_fst : Continuous (Prod.fst : (ℕ → σ) × (ℕ → α) → _)))
    · exact isClosed_iInter fun k ↦ (isClosed_discrete C).preimage
        ((continuous_apply k).comp
          (continuous_fst : Continuous (Prod.fst : (ℕ → σ) × (ℕ → α) → _)))
    · refine isClosed_iInter fun k ↦ ?_
      change IsClosed ((fun z : (ℕ → σ) × (ℕ → α) ↦ (z.1 k, z.2 k, z.1 (k + 1))) ⁻¹' E)
      exact (isClosed_discrete E).preimage
        (((continuous_apply k).comp continuous_fst).prodMk
          (((continuous_apply k).comp continuous_snd).prodMk
            ((continuous_apply (k + 1)).comp continuous_fst)))
  have hS_compact : IsCompact S := hS_closed.isCompact
  have himg : stateLimitSet Φ B C q₀ = (homCodingMap Φ ∘ Prod.snd) '' S := by
    ext x
    simp only [stateLimitSet_def, mem_image, Function.comp_apply, Prod.exists, S, mem_inter_iff,
      mem_iInter, mem_ofPred_eq, mem_stateOmegaSet_iff, B.isInfiniteRun_iff]
    constructor
    · rintro ⟨w, ⟨p, hp0, hpC, hrun⟩, rfl⟩
      exact ⟨p, w, ⟨⟨hp0, hpC⟩, hrun⟩, rfl⟩
    · rintro ⟨p, w, ⟨⟨hp0, hpC⟩, hrun⟩, rfl⟩
      exact ⟨w, ⟨p, hp0, hpC, hrun⟩, rfl⟩
  rw [himg]
  exact hS_compact.image ((continuous_homCodingMap hr₀ hr₁ hΦ).comp continuous_snd)

private lemma exists_walk_of_isInfiniteRun_mem {B : NBA α σ} {C : Set σ}
    {q₀ : σ} {w : ℕ → α} {p : ℕ → σ} (hp0 : p 0 = q₀) (hpC : ∀ k, p k ∈ C)
    (hrun : B.IsInfiniteRun w p) (m : ℕ) :
    ∃ walk : (Fin (m + 1) → C) × (Fin m → α),
      walk.1 0 = ⟨q₀, hp0 ▸ hpC 0⟩ ∧
      (∀ k : Fin m, (walk.1 k.succ : σ) ∈ B.step (walk.1 k.castSucc : σ) (walk.2 k)) ∧
      (∀ k : Fin m, w k = walk.2 k) :=
  ⟨(fun i ↦ ⟨p i, hpC i⟩, fun k ↦ w k), by simp [hp0], fun k ↦ by simpa using hrun k,
    fun _ ↦ rfl⟩

/-- Finite walks of length `m` inside `C : Set σ` from `q₀` to `q₁`. -/
def classWalkSet (B : NBA α σ) (C : Set σ) (m : ℕ) (q₀ q₁ : C) :
    Set ((Fin (m + 1) → C) × (Fin m → α)) :=
  {walk | walk.1 0 = q₀ ∧ walk.1 (Fin.last m) = q₁ ∧
    ∀ k : Fin m, (walk.1 k.succ : σ) ∈ B.step (walk.1 k.castSucc : σ) (walk.2 k)}

lemma classWalkSet_def (B : NBA α σ) (C : Set σ) (m : ℕ) (q₀ q₁ : C) :
    classWalkSet B C m q₀ q₁ =
      {walk | walk.1 0 = q₀ ∧ walk.1 (Fin.last m) = q₁ ∧
        ∀ k : Fin m, (walk.1 k.succ : σ) ∈ B.step (walk.1 k.castSucc : σ) (walk.2 k)} :=
  rfl

@[simp, grind =]
lemma mem_classWalkSet_iff {B : NBA α σ} {C : Set σ} {m : ℕ} {q₀ q₁ : C}
    {walk : (Fin (m + 1) → C) × (Fin m → α)} :
    walk ∈ classWalkSet B C m q₀ q₁ ↔
      walk.1 0 = q₀ ∧ walk.1 (Fin.last m) = q₁ ∧
        ∀ k : Fin m, (walk.1 k.succ : σ) ∈ B.step (walk.1 k.castSucc : σ) (walk.2 k) :=
  Iff.rfl

/-- Over finite alphabet and state types, the cardinality of length-`m` walks inside `C` from `q₀`
to `q₁` equals the `(q₀, q₁)` entry of `(B.adjacencyMatrix.submatrix Subtype.val Subtype.val) ^ m`.
-/
lemma ncard_classWalkSet_eq_pow [Finite α] [Finite σ] [DecidableEq σ]
    (B : NBA α σ) (C : Set σ) [Fintype C] (m : ℕ) (q₀ q₁ : C) :
    ((classWalkSet B C m q₀ q₁).ncard : ℝ) =
      ((B.adjacencyMatrix.submatrix (Subtype.val : C → σ) Subtype.val) ^ m) q₀ q₁ := by
  induction m generalizing q₁ with
  | zero =>
    by_cases h : q₀ = q₁
    · subst h
      have hunique : classWalkSet B C 0 q₀ q₀ = {(fun _ ↦ q₀, Fin.elim0)} := by
        ext ⟨p, u⟩
        simp only [classWalkSet, mem_ofPred_eq, mem_singleton_iff, Prod.ext_iff]
        refine ⟨fun ⟨hp0, _, _⟩ ↦ ⟨funext fun i ↦ by rw [Fin.eq_zero i, hp0],
          funext fun k ↦ Fin.elim0 k⟩, ?_⟩
        rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, fun k ↦ Fin.elim0 k⟩
      rw [hunique, Set.ncard_singleton, Nat.cast_one, pow_zero, Matrix.one_apply_eq]
    · have hemp : classWalkSet B C 0 q₀ q₁ = ∅ := by
        ext ⟨p, u⟩
        simp only [classWalkSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hp0 hp1 _
        exact h (hp0.symm.trans (by simpa using hp1))
      rw [hemp, Set.ncard_empty, Nat.cast_zero, pow_zero, Matrix.one_apply_ne h]
  | succ m ih =>
    classical
    let join : ((Fin (m + 1) → C) × (Fin m → α)) × α →
        ((Fin (m + 2) → C) × (Fin (m + 1) → α)) :=
      fun ⟨⟨p, u⟩, a⟩ ↦ (Fin.snoc p q₁, Fin.snoc u a)
    let split : ((Fin (m + 2) → C) × (Fin (m + 1) → α)) →
        ((Fin (m + 1) → C) × (Fin m → α)) × α :=
      fun ⟨p, u⟩ ↦ ((fun i ↦ p i.castSucc, fun k ↦ u k.castSucc), u (Fin.last m))
    have hsplit_join : ∀ x, split (join x) = x := by
      rintro ⟨⟨p, u⟩, a⟩
      ext i
      · simp [split, join, Fin.snoc_castSucc]
      · simp [split, join, Fin.snoc_castSucc]
      · simp [split, join, Fin.snoc_last]
    have hinj : Function.Injective join := fun x y h ↦ by
      simpa [hsplit_join] using congrArg split h
    let fiber : C → Set (((Fin (m + 1) → C) × (Fin m → α)) × α) := fun q ↦
      classWalkSet B C m q₀ q ×ˢ {a : α | q₁.val ∈ B.step q.val a}
    have himg : classWalkSet B C (m + 1) q₀ q₁ = join '' (⋃ q : C, fiber q) := by
      ext ⟨p, u⟩
      constructor
      · intro h
        obtain ⟨hp0, hplast, hpe⟩ := h
        refine ⟨split (p, u), mem_iUnion.mpr ⟨p (Fin.last m).castSucc,
          ⟨⟨by simpa [split] using hp0, rfl, fun k ↦ ?_⟩, ?_⟩⟩, ?_⟩
        · have hk := hpe k.castSucc
          have hsc : (k.castSucc : Fin (m + 1)).succ = k.succ.castSucc :=
            Fin.ext (by simp)
          rw [hsc] at hk
          exact hk
        · have hl := hpe (Fin.last m)
          have hlast1 : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := rfl
          rw [hlast1, hplast] at hl
          exact hl
        · ext i
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [join, Fin.snoc_last]
              exact congrArg Subtype.val hplast.symm
            · simp [join, split, Fin.snoc_castSucc]
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [join, split, Fin.snoc_last]
            · simp [join, split, Fin.snoc_castSucc]
      · rintro ⟨⟨⟨p', u'⟩, a⟩, hmem, hEq⟩
        obtain ⟨q, ⟨hp0, hplast, hpe⟩, hedg⟩ := mem_iUnion.mp hmem
        change p' 0 = q₀ at hp0
        change p' (Fin.last m) = q at hplast
        change q₁.val ∈ B.step q.val a at hedg
        rw [← hEq]
        refine ⟨by simpa [join] using hp0, by simp [join], fun k ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · have h1 : (Fin.snoc p' q₁ : Fin (m + 2) → C) (Fin.last m).castSucc = p' (Fin.last m) :=
            by simp
          have h2 : (Fin.snoc u' a : Fin (m + 1) → α) (Fin.last m) = a := by simp
          have h3 : (Fin.snoc p' q₁ : Fin (m + 2) → C) (Fin.last m).succ = q₁ := by
            rw [show (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) from rfl]
            simp
          change ((Fin.snoc p' q₁ : Fin (m + 2) → C) (Fin.last m).succ : σ) ∈
            B.step ((Fin.snoc p' q₁ : Fin (m + 2) → C) (Fin.last m).castSucc : σ)
              ((Fin.snoc u' a : Fin (m + 1) → α) (Fin.last m))
          rw [h1, h2, h3, hplast]
          exact hedg
        · have hj := hpe j
          have hc1 : (Fin.snoc p' q₁ : Fin (m + 2) → C) j.castSucc.castSucc = p' j.castSucc :=
            by simp
          have hc2 : (Fin.snoc u' a : Fin (m + 1) → α) j.castSucc = u' j := by simp
          have hsc : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
          have hc3 : (Fin.snoc p' q₁ : Fin (m + 2) → C) j.castSucc.succ = p' j.succ := by
            rw [hsc, Fin.snoc_castSucc]
          change ((Fin.snoc p' q₁ : Fin (m + 2) → C) j.castSucc.succ : σ) ∈
            B.step ((Fin.snoc p' q₁ : Fin (m + 2) → C) j.castSucc.castSucc : σ)
              ((Fin.snoc u' a : Fin (m + 1) → α) j.castSucc)
          rw [hc1, hc2, hc3]
          exact hj
    have hdisj : Pairwise fun q a : C ↦ Disjoint (fiber q) (fiber a) := by
      intro q a hne
      rw [Set.disjoint_left]
      rintro ⟨walk, _⟩ ⟨⟨_, h₁, _⟩, _⟩ ⟨⟨_, h₂, _⟩, _⟩
      exact hne (h₁.symm.trans h₂)
    let F : C → Finset (((Fin (m + 1) → C) × (Fin m → α)) × α) :=
      fun q ↦ (Set.toFinite (fiber q)).toFinset
    have hU_eq : (⋃ q : C, fiber q) =
        ((Finset.univ.biUnion F : Finset (((Fin (m + 1) → C) × (Fin m → α)) × α)) :
          Set (((Fin (m + 1) → C) × (Fin m → α)) × α)) := by
      ext x; simp [F]
    rw [himg, Set.ncard_image_of_injective _ hinj, hU_eq, Set.ncard_coe_finset,
      Finset.card_biUnion]
    · rw [Nat.cast_sum, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_prod, Nat.cast_mul, ih q,
        Matrix.submatrix_apply, B.adjacencyMatrix_apply]
    · intro q _ q' _ hne
      change Disjoint (F q) (F q')
      rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hdisj hne

private lemma ncard_walks_mem_class_eq_sum_pow [Finite α] [Finite σ] [DecidableEq σ]
    (B : NBA α σ) (C : Set σ) [Fintype C] (q₀ : C) (m : ℕ) :
    ({walk : (Fin (m + 1) → C) × (Fin m → α) |
        walk.1 0 = q₀ ∧
        ∀ k : Fin m, (walk.1 k.succ : σ) ∈ B.step (walk.1 k.castSucc : σ) (walk.2 k)}.ncard :
        ℝ) =
      ∑ q : C, ((B.adjacencyMatrix.submatrix (Subtype.val : C → σ) Subtype.val) ^ m) q₀ q := by
  classical
  have hW_eq : {walk : (Fin (m + 1) → C) × (Fin m → α) |
      walk.1 0 = q₀ ∧
      ∀ k : Fin m, (walk.1 k.succ : σ) ∈ B.step (walk.1 k.castSucc : σ) (walk.2 k)} =
      ⋃ q : C, classWalkSet B C m q₀ q := by
    ext walk
    simp only [classWalkSet, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨h0, he⟩ ↦ ⟨walk.1 (Fin.last m), h0, rfl, he⟩,
      fun ⟨q, h0, _, he⟩ ↦ ⟨h0, he⟩⟩
  have hdisj :
      Pairwise fun q a : C ↦ Disjoint (classWalkSet B C m q₀ q) (classWalkSet B C m q₀ a) :=
    fun q a hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.1.symm.trans h₂.2.1)
  let F : C → Finset ((Fin (m + 1) → C) × (Fin m → α)) :=
    fun q ↦ (Set.toFinite (classWalkSet B C m q₀ q)).toFinset
  have hU_eq : (⋃ q : C, classWalkSet B C m q₀ q) =
      ((Finset.univ.biUnion F : Finset ((Fin (m + 1) → C) × (Fin m → α))) :
        Set ((Fin (m + 1) → C) × (Fin m → α))) := by
    ext x; simp [F]
  rw [hW_eq, hU_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_classWalkSet_eq_pow]
  · intro q _ q' _ hne
    change Disjoint (F q) (F q')
    rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    exact hdisj hne

private lemma map_ofReal_pow_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma exists_norm_pow_le_of_spectralRadius_toReal_lt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} {θ : ℝ}
    (hθ : (spectralRadius ℂ (B.map Complex.ofReal)).toReal < θ) (hθpos : 0 < θ) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) θ, ∀ (k : ℕ) (i j : ι), |(B ^ k) i j| ≤ C * ρ ^ k := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec : (spectralRadius ℂ (B.map Complex.ofReal)).toReal =
      gelfandRadius (B.map Complex.ofReal) := by
    rw [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  rw [hspec] at hθ
  let ρ : ℝ := (gelfandRadius (B.map Complex.ofReal) + θ) / 2
  have hgnn : 0 ≤ gelfandRadius (B.map Complex.ofReal) := gelfandRadius_nonneg _
  have hρpos : 0 < ρ := by dsimp [ρ]; linarith
  have hρlt : ρ < θ := by dsimp [ρ]; linarith
  have hρgt : gelfandRadius (B.map Complex.ofReal) < ρ := by dsimp [ρ]; linarith
  obtain ⟨C, hCpos, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B.map Complex.ofReal) hρgt
  refine ⟨C, hCpos, ρ, ⟨hρpos, hρlt⟩, fun k i j ↦ ?_⟩
  have hnorm : |(B ^ k) i j| ≤ ‖(B.map Complex.ofReal) ^ k‖ := by
    rw [map_ofReal_pow_submatrix, Matrix.linfty_opNorm_def]
    have hij : |(B ^ k) i j| = (‖((B ^ k).map Complex.ofReal) i j‖₊ : ℝ) := by
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
    have hsum : ‖((B ^ k).map Complex.ofReal) i j‖₊ ≤
        ∑ j' : ι, ‖((B ^ k).map Complex.ofReal) i j'‖₊ :=
      Finset.single_le_sum (f := fun j' : ι ↦ ‖((B ^ k).map Complex.ofReal) i j'‖₊)
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)
    have hsup : (∑ j' : ι, ‖((B ^ k).map Complex.ofReal) i j'‖₊) ≤
        Finset.univ.sup fun i' : ι ↦ ∑ j' : ι, ‖((B ^ k).map Complex.ofReal) i' j'‖₊ :=
      Finset.le_sup (f := fun i' : ι ↦ ∑ j' : ι, ‖((B ^ k).map Complex.ofReal) i' j'‖₊)
        (Finset.mem_univ i)
    exact hij ▸ NNReal.coe_le_coe.mpr (hsum.trans hsup)
  exact hnorm.trans (hpow k)

private lemma spectralRadius_lt_one_imp_pow_eq_zero [Finite α] [Finite σ] [DecidableEq σ]
    (B : NBA α σ) (C : Set σ) [Fintype C]
    (hρ : (spectralRadius ℂ
      ((B.adjacencyMatrix.submatrix (Subtype.val : C → σ) (Subtype.val : C → σ)).map
        Complex.ofReal)).toReal < 1) :
    ∃ m : ℕ, (B.adjacencyMatrix.submatrix (Subtype.val : C → σ) (Subtype.val : C → σ)) ^ m = 0 := by
  obtain ⟨K, _, ρ, hρI, hbound⟩ :=
    exists_norm_pow_le_of_spectralRadius_toReal_lt hρ one_pos
  have htend : Tendsto (fun m : ℕ ↦ K * ρ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρI.1.le hρI.2).const_mul K
  obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨m, ?_⟩
  ext q₁ q₂
  have hcard :
      (((B.adjacencyMatrix.submatrix (Subtype.val : C → σ) (Subtype.val : C → σ)) ^ m) q₁ q₂) =
        ((classWalkSet B C m q₁ q₂).ncard : ℝ) :=
    (ncard_classWalkSet_eq_pow B C m q₁ q₂).symm
  have hlt1 :
      |((B.adjacencyMatrix.submatrix (Subtype.val : C → σ) (Subtype.val : C → σ)) ^ m) q₁ q₂| <
        1 :=
    (hbound m q₁ q₂).trans_lt (hm m le_rfl)
  rw [hcard, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_lt_one] at hlt1
  rw [Matrix.zero_apply, hcard, hlt1, Nat.cast_zero]

/-- **General upper bound on Hausdorff dimension of state-restricted limit sets**:
for a homogeneous contracting similarity system `Φ` with ratio `r ∈ (0, 1)` on a nonempty complete
metric space `X`, and a finite-state finite-alphabet Büchi automaton `B`,
`dimH (stateLimitSet Φ B C q₀)` is at most `ENNReal.ofReal (Real.log (spectralRadius ℂ
((B.adjacencyMatrix.submatrix Subtype.val Subtype.val).map Complex.ofReal)).toReal /
Real.log (1 / r))`. -/
theorem dimH_stateLimitSet_le [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite σ] [Finite α] {Φ : α → X → X} {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hΦ : ∀ a : α, IsContractingSimilarity r (Φ a))
    (B : NBA α σ) (C : Set σ) [Fintype C] (q₀ : σ) :
    dimH (stateLimitSet Φ B C q₀) ≤
      ENNReal.ofReal (Real.log
        (spectralRadius ℂ
          ((B.adjacencyMatrix.submatrix (Subtype.val : C → σ) (Subtype.val : C → σ)).map
            Complex.ofReal)).toReal /
        Real.log (1 / r)) := by
  classical
  borelize X
  by_cases hq₀ : q₀ ∈ C
  swap
  · have hemp : stateLimitSet Φ B C q₀ = ∅ := by
      ext x
      simp only [mem_stateLimitSet_iff, mem_stateOmegaSet_iff, mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro w ⟨p, hp0, hpC, _⟩ _
      exact hq₀ (hp0 ▸ hpC 0)
    rw [hemp, dimH_empty]
    exact bot_le
  let q₀C : C := ⟨q₀, hq₀⟩
  let M := B.adjacencyMatrix.submatrix (Subtype.val : C → σ) (Subtype.val : C → σ)
  have hlogr_pos : 0 < Real.log (1 / r) :=
    Real.log_pos (one_lt_one_div hr₀ hr₁)
  by_cases hρ1 : (spectralRadius ℂ (M.map Complex.ofReal)).toReal < 1
  · obtain ⟨m, hm⟩ := spectralRadius_lt_one_imp_pow_eq_zero B C hρ1
    have hemp : stateLimitSet Φ B C q₀ = ∅ := by
      ext x
      simp only [mem_stateLimitSet_iff, mem_stateOmegaSet_iff, mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro w ⟨p, hp0, hpC, hrun⟩ _
      obtain ⟨walk, hw0, hwe, _⟩ := exists_walk_of_isInfiniteRun_mem hp0 hpC hrun m
      have hmem : walk ∈ classWalkSet B C m q₀C (walk.1 (Fin.last m)) := ⟨hw0, rfl, hwe⟩
      have hpos : 0 < (classWalkSet B C m q₀C (walk.1 (Fin.last m))).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨walk, hmem⟩
      have hcast := ncard_classWalkSet_eq_pow B C m q₀C (walk.1 (Fin.last m))
      have hm_zero : ((M ^ m) q₀C (walk.1 (Fin.last m))) = 0 := by simp [M, hm]
      rw [hm_zero] at hcast
      have : (classWalkSet B C m q₀C (walk.1 (Fin.last m))).ncard = 0 := by exact_mod_cast hcast
      omega
    rw [hemp, dimH_empty]
    exact bot_le
  have hρ_ge : 1 ≤ (spectralRadius ℂ (M.map Complex.ofReal)).toReal := not_lt.mp hρ1
  let s₀ : ℝ := Real.log (spectralRadius ℂ (M.map Complex.ofReal)).toReal / Real.log (1 / r)
  have hs₀_nn : 0 ≤ s₀ := div_nonneg (Real.log_nonneg hρ_ge) hlogr_pos.le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let s : ℝ := s₀ + ε
  have hs_pos : 0 < s := lt_of_le_of_lt hs₀_nn (by linarith)
  let θ : ℝ := (1 / r) ^ s
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (div_pos one_pos hr₀) s
  have hlog_eq : Real.log θ = s * Real.log (1 / r) := Real.log_rpow (div_pos one_pos hr₀) s
  have hs_gt : Real.log (spectralRadius ℂ (M.map Complex.ofReal)).toReal < s * Real.log (1 / r)
    := by
    have : Real.log (spectralRadius ℂ (M.map Complex.ofReal)).toReal = s₀ * Real.log (1 / r) := by
      dsimp [s₀]; field_simp [hlogr_pos.ne']
    linarith [mul_lt_mul_of_pos_right (by linarith : s₀ < s) hlogr_pos]
  have hρ_lt_θ : (spectralRadius ℂ (M.map Complex.ofReal)).toReal < θ := by
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hρ_ge), ← Real.exp_log hθ_pos, Real.exp_lt_exp]
    linarith
  obtain ⟨K_M, hK_M_pos, ρ_M, hρ_MI, hpow_le⟩ :=
    exists_norm_pow_le_of_spectralRadius_toReal_lt hρ_lt_θ hθ_pos
  let x₀ := Classical.arbitrary X
  obtain ⟨_, C_d, hC_d_nn, hC_d⟩ := tendsto_wordMap_ofFn hr₀ hr₁ hΦ x₀
  let r_n : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (2 * (C_d + 1) * r ^ m)
  have hr_n_tend : Tendsto r_n atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ 2 * (C_d + 1) * r ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul (2 * (C_d + 1))
    simpa [r_n, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  let ι : ℕ → Type _ := fun m ↦
    {u : Fin m → α // ∃ p : Fin (m + 1) → C, p 0 = q₀C ∧
      ∀ k : Fin m, (p k.succ : σ) ∈ B.step (p k.castSucc : σ) (u k)}
  have hι_fin : ∀ m, Fintype (ι m) := fun m ↦ Fintype.ofFinite (ι m)
  let t : ∀ m : ℕ, ι m → Set X := fun m u ↦
    Metric.closedBall (wordMap Φ (List.ofFn u.val) x₀) ((C_d + 1) * r ^ m)
  have ht_diam : ∀ m (u : ι m), Metric.ediam (t m u) ≤ r_n m := fun m u ↦ by
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
    have hx' : dist x (wordMap Φ (List.ofFn u.val) x₀) ≤ (C_d + 1) * r ^ m :=
      Metric.mem_closedBall.mp hx
    have hy' : dist (wordMap Φ (List.ofFn u.val) x₀) y ≤ (C_d + 1) * r ^ m :=
      (dist_comm (wordMap Φ (List.ofFn u.val) x₀) y).symm ▸ Metric.mem_closedBall.mp hy
    have hdist : dist x y ≤ (C_d + 1) * r ^ m + (C_d + 1) * r ^ m :=
      (dist_triangle x (wordMap Φ (List.ofFn u.val) x₀) y).trans (add_le_add hx' hy')
    exact hdist.trans_eq (by ring)
  have hcov : ∀ m : ℕ, stateLimitSet Φ B C q₀ ⊆ ⋃ u : ι m, t m u := by
    intro m x hx
    obtain ⟨w, ⟨p, hp0, hpC, hrun⟩, rfl⟩ := hx
    obtain ⟨walk, hw0, hwe, hwu⟩ := exists_walk_of_isInfiniteRun_mem hp0 hpC hrun m
    refine mem_iUnion.mpr ⟨⟨walk.2, walk.1, hw0, hwe⟩, Metric.mem_closedBall.mpr ?_⟩
    have hpref : (List.ofFn fun i : Fin m ↦ w i) = List.ofFn walk.2 := by
      congr 1; exact funext hwu
    have htail := hC_d w m
    rw [hpref, dist_comm] at htail
    have hle : C_d * r ^ m ≤ (C_d + 1) * r ^ m :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr₀.le m)
    exact htail.trans hle
  have hμH_le := Measure.hausdorffMeasure_le_liminf_tsum s (stateLimitSet Φ B C q₀) r_n hr_n_tend t
    (Eventually.of_forall ht_diam) (Eventually.of_forall hcov)
  have hcard_le : ∀ m : ℕ, ((hι_fin m).card : ℝ) ≤
      (Fintype.card C : ℝ) * K_M * ρ_M ^ m := fun m ↦ by
    let W := {walk : (Fin (m + 1) → C) × (Fin m → α) | walk.1 0 = q₀C ∧
      ∀ k : Fin m, (walk.1 k.succ : σ) ∈ B.step (walk.1 k.castSucc : σ) (walk.2 k)}
    have hι_le : (hι_fin m).card ≤ W.ncard := by
      have hinj : Function.Injective (fun u : ι m ↦ (u.property.choose, u.val)) := by
        intro u₁ u₂ h
        exact Subtype.ext (congrArg Prod.snd h)
      have hsub : Set.range (fun u : ι m ↦ (u.property.choose, u.val)) ⊆ W := by
        rintro _ ⟨u, rfl⟩
        exact u.property.choose_spec
      calc (hι_fin m).card = (Set.range fun u : ι m ↦ (u.property.choose, u.val)).ncard := by
            rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
        _ ≤ W.ncard := Set.ncard_le_ncard hsub (Set.toFinite W)
    have hW_eq : (W.ncard : ℝ) = ∑ q : C, (M ^ m) q₀C q :=
      ncard_walks_mem_class_eq_sum_pow B C q₀C m
    have hsum_le : ∑ q : C, (M ^ m) q₀C q ≤ (Fintype.card C : ℝ) * (K_M * ρ_M ^ m) := by
      calc ∑ q : C, (M ^ m) q₀C q
          ≤ ∑ _q : C, K_M * ρ_M ^ m := Finset.sum_le_sum fun q _ ↦
            (le_abs_self _).trans (hpow_le m q₀C q)
        _ = (Fintype.card C : ℝ) * (K_M * ρ_M ^ m) := by simp
    exact ((Nat.cast_le.mpr hι_le).trans_eq hW_eq).trans (hsum_le.trans_eq (by ring))
  have hr_eq : r ^ s = θ⁻¹ := by
    rw [show θ = (1 / r) ^ s from rfl, one_div, Real.inv_rpow hr₀.le, inv_inv]
  have hratio_lt : ρ_M / θ < 1 := (div_lt_one hθ_pos).mpr hρ_MI.2
  have hratio_nn : 0 ≤ ρ_M / θ := div_nonneg hρ_MI.1.le hθ_pos.le
  let B₀ : ℝ := (Fintype.card C : ℝ) * K_M * (2 * (C_d + 1)) ^ s
  have hsum_bound : ∀ m : ℕ,
      (∑' u : ι m, Metric.ediam (t m u) ^ s) ≤ ENNReal.ofReal (B₀ * (ρ_M / θ) ^ m) := fun m ↦ by
    let _ : Fintype (ι m) := hι_fin m
    rw [tsum_fintype]
    have hterm : ∀ u : ι m, Metric.ediam (t m u) ^ s ≤
        ENNReal.ofReal ((2 * (C_d + 1)) ^ s * (θ⁻¹) ^ m) := fun u ↦ by
      have hpos1 : 0 ≤ 2 * (C_d + 1) := by linarith
      calc Metric.ediam (t m u) ^ s
          ≤ (r_n m) ^ s := ENNReal.rpow_le_rpow (ht_diam m u) hs_pos.le
        _ = ENNReal.ofReal ((2 * (C_d + 1) * r ^ m) ^ s) := by
            dsimp [r_n]
            rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hpos1 (pow_nonneg hr₀.le m)) hs_pos.le]
        _ = ENNReal.ofReal ((2 * (C_d + 1)) ^ s * (θ⁻¹) ^ m) := by
            congr 1
            rw [Real.mul_rpow hpos1 (pow_nonneg hr₀.le m),
              ← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, mul_comm (m : ℝ) s,
              Real.rpow_mul hr₀.le, Real.rpow_natCast, hr_eq]
    calc (∑ u : ι m, Metric.ediam (t m u) ^ s)
        ≤ ∑ _u : ι m, ENNReal.ofReal ((2 * (C_d + 1)) ^ s * (θ⁻¹) ^ m) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ = ENNReal.ofReal (((hι_fin m).card : ℝ) * ((2 * (C_d + 1)) ^ s * (θ⁻¹) ^ m)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (B₀ * (ρ_M / θ) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos2 : 0 ≤ (2 * (C_d + 1)) ^ s * (θ⁻¹) ^ m :=
            mul_nonneg (Real.rpow_nonneg (by linarith) s) (pow_nonneg (inv_nonneg.mpr hθ_pos.le) m)
          have hmul := mul_le_mul_of_nonneg_right (hcard_le m) hpos2
          refine hmul.trans_eq ?_
          rw [div_eq_mul_inv, mul_pow]
          dsimp [B₀]
          ring
  have htend_rhs : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (B₀ * (ρ_M / θ) ^ m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ B₀ * (ρ_M / θ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul B₀
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  have hμH_zero : μH[s] (stateLimitSet Φ B C q₀) = 0 :=
    nonpos_iff_eq_zero.mp (hμH_le.trans_eq (nonpos_iff_eq_zero.mp
      ((Filter.liminf_le_liminf (Eventually.of_forall hsum_bound)).trans_eq htend_rhs.liminf_eq)))
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hdim_le : dimH (stateLimitSet Φ B C q₀) ≤ (s_nn : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (d := s_nn) (by
      show μH[(s_nn : ℝ)] (stateLimitSet Φ B C q₀) ≠ ∞
      change μH[s] (stateLimitSet Φ B C q₀) ≠ ∞
      rw [hμH_zero]; exact ENNReal.zero_ne_top)
  have hcoe : (s_nn : ℝ≥0∞) = ENNReal.ofReal s₀ + (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, show (s_nn : ℝ) = s₀ + ε from rfl,
      ENNReal.ofReal_add hs₀_nn ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact hdim_le.trans_eq hcoe

/-- **Global upper bound on Hausdorff dimension of the `ω`-language limit set**:
for a homogeneous contracting similarity system `Φ` with ratio `r ∈ (0, 1)` on a nonempty complete
metric space `X`, and a finite-state finite-alphabet full-accepting Büchi automaton `B`,
`dimH (homCodingMap Φ '' B.language)` is at most the supremum over reachable communicating
classes `C` of `log (spectralRadius ℂ ((B.adjacencyMatrix.submatrix Subtype.val Subtype.val).map
Complex.ofReal)).toReal / log (1 / r)`. -/
theorem dimH_language_le [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype σ] [DecidableEq σ] [Finite α] {Φ : α → X → X} {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hΦ : ∀ a : α, IsContractingSimilarity r (Φ a))
    {B : NBA α σ} (hacc : B.accept = Set.univ) :
    dimH (homCodingMap Φ '' B.language) ≤
      ⨆ (C : {C : Set σ // C.Nonempty ∧
          (∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j) ∧
          (∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k) ∧
          ∃ q₀ ∈ B.start, ∃ c ∈ C, ∃ w : List α, B.HasFiniteRun q₀ c w}),
        let _ : Fintype C.val := Fintype.ofFinite C.val
        ENNReal.ofReal (Real.log
          (spectralRadius ℂ
            ((B.adjacencyMatrix.submatrix (Subtype.val : C.val → σ) (Subtype.val : C.val → σ)).map
              Complex.ofReal)).toReal /
          Real.log (1 / r)) := by
  classical
  have _ : Countable σ := Finite.to_countable
  have _ : Countable α := Finite.to_countable
  let commClass : σ → Set σ := fun q ↦ {j : σ | Matrix.Communicates B.adjacencyMatrix q j}
  let IsComm : Set σ → Prop := fun C ↦ C.Nonempty ∧
    (∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j) ∧
    (∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k)
  let Pieces : Type _ := {p : σ × σ × List α //
    IsComm (commClass p.1) ∧
      ∃ q₀ ∈ B.start, B.HasFiniteRun q₀ p.2.1 p.2.2 ∧ p.2.1 ∈ commClass p.1}
  have _ : Countable Pieces := Subtype.countable
  let pieceSet : Pieces → Set X := fun p ↦
    wordMap Φ p.val.2.2 '' stateLimitSet Φ B (commClass p.val.1) p.val.2.1
  have hcov : homCodingMap Φ '' B.language ⊆ ⋃ p : Pieces, pieceSet p := by
    rintro x ⟨w, hw, rfl⟩
    obtain ⟨run, hrun0, hrun⟩ := (B.mem_language_iff_of_accept_eq_univ hacc w).mp hw
    obtain ⟨N, C, hCne, hCcomm, hCclosed, hpref, htail⟩ :=
      NBA.exists_communicatingClass_tail_of_isInfiniteRun hrun
    have hrunNC : run N ∈ C := htail N le_rfl
    have hCeq : C = commClass (run N) := by
      ext y
      constructor
      · intro hy; exact hCcomm _ hrunNC _ hy
      · intro hy; by_contra hny; exact hCclosed _ hrunNC _ hny hy
    let p : Pieces := ⟨(run N, run N, List.ofFn fun i : Fin N ↦ w i),
      hCeq ▸ ⟨hCne, hCcomm, hCclosed⟩, run 0, hrun0, hpref, hCeq ▸ hrunNC⟩
    refine mem_iUnion.mpr ⟨p, ?_⟩
    rw [homCodingMap_shift hr₀ hr₁ hΦ N w]
    refine ⟨homCodingMap Φ (fun k ↦ w (N + k)), ⟨fun k ↦ w (N + k),
      ⟨fun k ↦ run (N + k), rfl, fun k ↦ hCeq ▸ htail (N + k) (by omega), hrun.shift N⟩, rfl⟩,
      rfl⟩
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun p ↦ ?_
  dsimp [pieceSet]
  rw [dimH_image_wordMap hr₀ hΦ]
  obtain ⟨q₀, hq₀, hpath, hmem⟩ := p.property.2
  let Cval : {C : Set σ // C.Nonempty ∧
      (∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j) ∧
      (∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k) ∧
      ∃ q₀ ∈ B.start, ∃ c ∈ C, ∃ w : List α, B.HasFiniteRun q₀ c w} :=
    ⟨commClass p.val.1, p.property.1.1, p.property.1.2.1, p.property.1.2.2, q₀, hq₀, p.val.2.1,
        hmem, p.val.2.2, hpath⟩
  have hCval : dimH (stateLimitSet Φ B Cval.val p.val.2.1) ≤
      let _ : Fintype Cval.val := Fintype.ofFinite Cval.val
      ENNReal.ofReal (Real.log
        (spectralRadius ℂ
          ((B.adjacencyMatrix.submatrix (Subtype.val : Cval.val → σ) (Subtype.val : Cval.val →
              σ)).map
            Complex.ofReal)).toReal /
        Real.log (1 / r)) :=
    let _ : Fintype Cval.val := Fintype.ofFinite Cval.val
    dimH_stateLimitSet_le hr₀ hr₁ hΦ B Cval.val p.val.2.1
  have hsup : (let _ : Fintype Cval.val := Fintype.ofFinite Cval.val
      ENNReal.ofReal (Real.log
        (spectralRadius ℂ
          ((B.adjacencyMatrix.submatrix (Subtype.val : Cval.val → σ) (Subtype.val : Cval.val →
              σ)).map
            Complex.ofReal)).toReal /
        Real.log (1 / r))) ≤
      ⨆ (C : {C : Set σ // C.Nonempty ∧
          (∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j) ∧
          (∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k) ∧
          ∃ q₀ ∈ B.start, ∃ c ∈ C, ∃ w : List α, B.HasFiniteRun q₀ c w}),
        let _ : Fintype C.val := Fintype.ofFinite C.val
        ENNReal.ofReal (Real.log
          (spectralRadius ℂ
            ((B.adjacencyMatrix.submatrix (Subtype.val : C.val → σ) (Subtype.val : C.val → σ)).map
              Complex.ofReal)).toReal /
          Real.log (1 / r)) :=
    le_iSup (fun C : {C : Set σ // C.Nonempty ∧
        (∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates B.adjacencyMatrix i j) ∧
        (∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates B.adjacencyMatrix i k) ∧
        ∃ q₀ ∈ B.start, ∃ c ∈ C, ∃ w : List α, B.HasFiniteRun q₀ c w} ↦
      let _ : Fintype C.val := Fintype.ofFinite C.val
      ENNReal.ofReal (Real.log
        (spectralRadius ℂ
          ((B.adjacencyMatrix.submatrix (Subtype.val : C.val → σ) (Subtype.val : C.val → σ)).map
            Complex.ofReal)).toReal /
        Real.log (1 / r))) Cval
  exact hCval.trans hsup

end UpperBound

end Dynamics
