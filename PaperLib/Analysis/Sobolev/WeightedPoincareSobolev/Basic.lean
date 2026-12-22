module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Integral.Average

/-!
# Besicovitch Maximal Weak-`(1, 1)`, Open Cubes, and Unified $A_r$ Weights

This module develops the geometric and measure-theoretic prerequisites for weighted
Poincaré--Sobolev inequalities on open cubes in $\mathbb{R}^n$:

1. **Non-doubling Besicovitch weak-`(1, 1)` maximal inequality**:
   Using `Besicovitch.exist_disjoint_covering_families`, `TauCeti.maximalFunction ν` satisfies
   weak-`(1, 1)` with constant `5 ^ finrank ℝ E` for every locally finite measure `ν` on a
   finite-dimensional real normed space `E` without any doubling hypothesis, whereas
   `TauCeti.uncenteredMaximalFunction` fails weak-`(1, 1)` even for finite sums of Dirac masses
   in $\mathbb{R}^2$.
2. **Open cubes `MeasureTheory.openCube`**:
   Open $\ell^\infty$-cubes `Q(c, r)` in `EuclideanSpace ℝ (Fin n)`, their convexity, volume,
   diameter, and Euclidean ball inclusions.
3. **Unified Muckenhoupt $A_r$ weights (`1 ≤ r`)**:
   `MeasureTheory.muckenhouptArConst` and `MeasureTheory.IsMuckenhouptArWeight`, local finiteness
   of `μ.withDensity w`, cube-vs-ball comparison under `WithLp.ofLp`, and weighted-to-unweighted
   $L^1$--$L^p$ Hölder comparison on open cubes.

## Main declarations

* `MeasureTheory.mul_measure_lt_maximalFunction_le_of_besicovitch`,
  `MeasureTheory.mul_measure_inter_lt_maximalFunction_indicator_le`,
  `MeasureTheory.exists_locallyFiniteMeasure_not_weakType_uncenteredMaximalFunction`.
* `MeasureTheory.openCube`, `MeasureTheory.openCube_def`, `MeasureTheory.mem_openCube_iff`,
  `MeasureTheory.mem_openCube_iff_forall`, `MeasureTheory.openCube_eq_empty_of_nonpos`,
  `MeasureTheory.openCube_nonempty_iff`, `MeasureTheory.convex_openCube`,
  `MeasureTheory.volume_openCube`, `MeasureTheory.ball_subset_openCube`,
  `MeasureTheory.openCube_subset_closedBall`, `MeasureTheory.openCube_subset_ball`,
  `MeasureTheory.isBounded_openCube`, `MeasureTheory.diam_openCube_le`,
  `MeasureTheory.dist_lt_of_mem_openCube`, `MeasureTheory.ball_subset_openCube_ofLp`.
* `MeasureTheory.muckenhouptArConst`, `MeasureTheory.IsMuckenhouptArWeight`,
  `MeasureTheory.muckenhouptArConst_comp_ofLp_le`, `MeasureTheory.IsMuckenhouptArWeight.comp_ofLp`,
  `MeasureTheory.setLAverage_openCube_enorm_le`.

## References

* Sylvester Eriksson-Bique, Khanh Nguyen, Pekka Koskela, *On Limits at Infinity of Weighted
  Sobolev Functions*, arXiv:2201.10876 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### Besicovitch Weak-`(1, 1)` Maximal Inequality -/

section BesicovitchMaximal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F]

private lemma mul_measure_setOf_bounded_radius_le (ν : Measure E) [IsLocallyFiniteMeasure ν]
    (f : E → F) (t : ℝ≥0∞) (N : ℕ) :
    t * ν {x : E | ∃ r ∈ Set.Ioc (0 : ℝ) N, t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂ν} ≤
      (5 ^ finrank ℝ E : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ∂ν := by
  classical
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  set S : Set E := {x : E | ∃ r ∈ Set.Ioc (0 : ℝ) N, t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂ν}
  choose r hr_mem hr_lt using fun x : S ↦ x.property
  let q : Besicovitch.BallPackage S E :=
    { c := fun x ↦ x.val, r := r, rpos := fun x ↦ (hr_mem x).1,
      r_bound := N, r_le := fun x ↦ (hr_mem x).2 }
  obtain ⟨s, hs_disj, hs_cov⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ E) (Besicovitch.isEmpty_satelliteConfig_multiplicity E) q
  have hS_sub : S ⊆ ⋃ i : Fin (Besicovitch.multiplicity E),
      ⋃ j ∈ s i, ball (q.c j) (q.r j) := fun _ hx ↦ hs_cov ⟨⟨_, hx⟩, rfl⟩
  have hdisj : ∀ i, (s i).PairwiseDisjoint fun j ↦ ball (q.c j) (q.r j) := fun i ↦
    (hs_disj i).mono fun j ↦ ball_subset_closedBall
  have hcount : ∀ i, (s i).Countable := fun i ↦
    (hdisj i).countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      fun j _ ↦ ⟨q.c j, mem_ball_self (q.rpos j)⟩
  have hball : ∀ j : S, t * ν (ball (q.c j) (q.r j)) ≤
      ∫⁻ y in ball (q.c j) (q.r j), ‖f y‖ₑ ∂ν := fun j ↦ by
    have hlt := hr_lt j
    rw [setLAverage_eq] at hlt
    have hpos : ν (ball (q.c j) (q.r j)) ≠ 0 := fun h0 ↦ by
      rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure, ENNReal.zero_div] at hlt
      exact not_lt_zero hlt
    exact (ENNReal.le_div_iff_mul_le (.inl hpos) (.inl measure_ball_lt_top.ne)).1 hlt.le
  have hfam : ∀ i, t * ν (⋃ j ∈ s i, ball (q.c j) (q.r j)) ≤ ∫⁻ y, ‖f y‖ₑ ∂ν := fun i ↦ by
    rw [measure_biUnion (hcount i) (hdisj i) (fun _ _ ↦ measurableSet_ball),
      ← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum fun j : ↥(s i) ↦ hball j.val).trans ?_
    rw [← lintegral_biUnion (hcount i) (fun _ _ ↦ measurableSet_ball) (hdisj i)]
    exact setLIntegral_le_lintegral _ _
  calc t * ν S
      ≤ t * ν (⋃ i, ⋃ j ∈ s i, ball (q.c j) (q.r j)) := by gcongr
    _ ≤ t * ∑ i : Fin (Besicovitch.multiplicity E),
          ν (⋃ j ∈ s i, ball (q.c j) (q.r j)) := by
        gcongr; exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
    _ = ∑ i : Fin (Besicovitch.multiplicity E),
          t * ν (⋃ j ∈ s i, ball (q.c j) (q.r j)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin (Besicovitch.multiplicity E), ∫⁻ y, ‖f y‖ₑ ∂ν :=
        Finset.sum_le_sum fun i _ ↦ hfam i
    _ ≤ (5 ^ finrank ℝ E : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ∂ν := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr; exact_mod_cast Besicovitch.multiplicity_le (E := E)

/-- **Besicovitch weak-`(1, 1)` maximal inequality without doubling.** -/
theorem mul_measure_lt_maximalFunction_le_of_besicovitch (ν : Measure E) [IsLocallyFiniteMeasure ν]
    (f : E → F) (t : ℝ≥0∞) :
    t * ν {x | t < TauCeti.maximalFunction ν f x} ≤
      (5 ^ finrank ℝ E : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ∂ν := by
  let S : ℕ → Set E := fun N ↦
    {x : E | ∃ r ∈ Set.Ioc (0 : ℝ) N, t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂ν}
  have hS_mono : Monotone S := fun m n hmn x ⟨r, ⟨hr0, hrle⟩, hlt⟩ ↦
    ⟨r, ⟨hr0, hrle.trans (Nat.cast_le.2 hmn)⟩, hlt⟩
  have hS_eq : {x | t < TauCeti.maximalFunction ν f x} = ⋃ N : ℕ, S N := by
    ext x; simp only [mem_ofPred_eq, TauCeti.lt_maximalFunction_iff, mem_iUnion, mem_Ioc, S]
    exact ⟨fun ⟨r, hr0, hlt⟩ ↦ ⟨⌈r⌉₊, r, ⟨hr0, Nat.le_ceil r⟩, hlt⟩,
      fun ⟨_, r, ⟨hr0, _⟩, hlt⟩ ↦ ⟨r, hr0, hlt⟩⟩
  rw [hS_eq, hS_mono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun N ↦ mul_measure_setOf_bounded_radius_le ν f t N

/-- **Localized Besicovitch weak-`(1, 1)` maximal inequality.** -/
theorem mul_measure_inter_lt_maximalFunction_indicator_le {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] (ν : Measure E) [IsLocallyFiniteMeasure ν] {Q : Set E}
    (hQ : MeasurableSet Q) (g : E → G) (t : ℝ≥0∞) :
    t * ν {x ∈ Q | t < TauCeti.maximalFunction ν (Q.indicator g) x} ≤
      (5 ^ finrank ℝ E : ℝ≥0∞) * ∫⁻ y in Q, ‖g y‖ₑ ∂ν := by
  have hint : ∫⁻ y, ‖Q.indicator g y‖ₑ ∂ν = ∫⁻ y in Q, ‖g y‖ₑ ∂ν := by
    rw [← lintegral_indicator hQ]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ Q <;> simp [hy]
  calc t * ν {x ∈ Q | t < TauCeti.maximalFunction ν (Q.indicator g) x}
      ≤ t * ν {x | t < TauCeti.maximalFunction ν (Q.indicator g) x} :=
        mul_le_mul_right (measure_mono fun _ hx ↦ (mem_ofPred_eq ▸ hx).2) t
    _ ≤ (5 ^ finrank ℝ E : ℝ≥0∞) * ∫⁻ y, ‖Q.indicator g y‖ₑ ∂ν :=
        mul_measure_lt_maximalFunction_le_of_besicovitch ν (Q.indicator g) t
    _ = (5 ^ finrank ℝ E : ℝ≥0∞) * ∫⁻ y in Q, ‖g y‖ₑ ∂ν := by rw [hint]

/-- **Failure of weak-`(1, 1)` for `uncenteredMaximalFunction` without doubling.** -/
theorem exists_locallyFiniteMeasure_not_weakType_uncenteredMaximalFunction (C : ℝ≥0) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsLocallyFiniteMeasure ν)
      (Q : Set (EuclideanSpace ℝ (Fin 2))) (_ : MeasurableSet Q)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (_ : Measurable g) (t : ℝ≥0∞) (_ : 0 < t),
      (C : ℝ≥0∞) * ∫⁻ y in Q, g y ∂ν <
        t * ν {x ∈ Q | t < TauCeti.uncenteredMaximalFunction ν (Q.indicator g) x} := by
  classical
  let N : ℕ := ⌈(3 : ℝ) * C⌉₊ + 4
  let u : Fin N → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![1, (k : ℝ)]
  have hu_ne : ∀ k, u k ≠ 0 := fun k hk ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hk; simp [u] at h0
  let x : Fin N → EuclideanSpace ℝ (Fin 2) := fun k ↦ ‖u k‖⁻¹ • u k
  have hx_norm : ∀ k, ‖x k‖ = 1 := fun k ↦ by
    simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu_ne k))]
  have hx_ne0 : ∀ k, x k ≠ 0 := fun k h0 ↦ by have := hx_norm k; simp [h0] at this
  have hx_inj : Function.Injective x := fun j k hjk ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hjk
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hjk
    simp only [x, PiLp.smul_apply, smul_eq_mul, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at h0 h1
    rw [h0] at h1
    exact Fin.ext (Nat.cast_injective
      (mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 (hu_ne k))) h1))
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    Measure.dirac 0 + ∑ k : Fin N, Measure.dirac (x k)
  have hsum_apply : ∀ (s : Finset (Fin N)) (A : Set (EuclideanSpace ℝ (Fin 2))),
      (∑ k ∈ s, Measure.dirac (x k)) A = ∑ k ∈ s, Measure.dirac (x k) A := fun s A ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s hmem ih => simp [Finset.sum_insert hmem, ih]
  have hν_fin : IsFiniteMeasure ν := ⟨by
    simp only [ν, add_apply, hsum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.natCast_lt_top N⟩⟩
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
  have hx_mem_Q : ∀ k, x k ∈ Q := fun k ↦ by simp [Q, dist_zero_right, hx_norm k]
  have h0_mem_Q : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := mem_ball_self (by norm_num)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator 1
  let t : ℝ≥0∞ := (3 : ℝ≥0∞)⁻¹
  have hdist_gt : ∀ j k : Fin N, j ≠ k → (1 / 2 : ℝ) < dist (x j) ((1 / 2 : ℝ) • x k) := by
    intro j k hjk
    have hdiff : 0 < ‖x j - x k‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hx_inj.ne hjk))) 2
    have hinner : ⟪x j, x k⟫_ℝ < 1 := by
      have hsq : ‖x j - x k‖ ^ 2 = 2 - 2 * ⟪x j, x k⟫_ℝ := by
        rw [norm_sub_sq_real, hx_norm j, hx_norm k]; ring
      linarith
    have hsq2 : dist (x j) ((1 / 2 : ℝ) • x k) ^ 2 = 5 / 4 - ⟪x j, x k⟫_ℝ := by
      rw [dist_eq_norm, norm_sub_sq_real, show ‖x j‖ = 1 from hx_norm j,
        norm_smul, Real.norm_of_nonneg (by norm_num), hx_norm k, real_inner_smul_right]; ring
    exact (sq_lt_sq₀ (by norm_num) dist_nonneg).1 (by linarith)
  have hdirac_0 : ν {0} = 1 := by
    simp only [ν, add_apply, hsum_apply]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), indicator_of_mem (mem_singleton 0),
      Pi.one_apply, Finset.sum_eq_zero fun j _ ↦ by
        rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
          indicator_of_notMem (fun h ↦ hx_ne0 j h) _], add_zero]
  have hunc_lt : ∀ k : Fin N, t < TauCeti.uncenteredMaximalFunction ν (Q.indicator g) (x k) := by
    intro k
    let S_k : Finset (Fin N) := Finset.univ.filter (· ≠ k)
    let r : ℝ := if hne : S_k.Nonempty then
      (1 / 2 + S_k.inf' hne (fun j ↦ dist (x j) ((1 / 2 : ℝ) • x k))) / 2 else 3 / 4
    have hr_gt : (1 / 2 : ℝ) < r := by
      dsimp only [r]; split_ifs with hne
      · linarith [(Finset.lt_inf'_iff hne).2 fun j hj ↦ hdist_gt j k (Finset.mem_filter.1 hj).2]
      · norm_num
    have hr_le : ∀ j : Fin N, j ≠ k → r < dist (x j) ((1 / 2 : ℝ) • x k) := fun j hj ↦ by
      have hjS : j ∈ S_k := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
      have hne : S_k.Nonempty := ⟨j, hjS⟩
      rw [show r = (1 / 2 + S_k.inf' hne (fun i ↦ dist (x i) ((1 / 2 : ℝ) • x k))) / 2 from
        dite_eq_left hne]
      linarith [Finset.inf'_le (fun i ↦ dist (x i) ((1 / 2 : ℝ) • x k)) hjS,
        (Finset.lt_inf'_iff hne).2 fun i hi ↦ hdist_gt i k (Finset.mem_filter.1 hi).2]
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ball ((1 / 2 : ℝ) • x k) r
    have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := by
      simp only [B, mem_ball, dist_zero_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hx_norm k, mul_one]; linarith
    have hxkB : x k ∈ B := by
      simp only [B, mem_ball, dist_eq_norm]
      rw [show x k - (1 / 2 : ℝ) • x k = (1 / 2 : ℝ) • x k by module, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hx_norm k, mul_one]; exact hr_gt
    have hνB : ν B = 2 := by
      simp only [ν, add_apply, hsum_apply]
      rw [Measure.dirac_apply' _ measurableSet_ball, indicator_of_mem h0B, Pi.one_apply,
        Finset.sum_eq_single k (fun j _ hj ↦ by
          rw [Measure.dirac_apply' _ measurableSet_ball,
            indicator_of_notMem (fun h ↦ (hr_le j hj).not_gt (mem_ball.1 h))])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim),
        Measure.dirac_apply' _ measurableSet_ball, indicator_of_mem hxkB, Pi.one_apply]
      norm_num
    have hintB : ∫⁻ y in B, ‖Q.indicator g y‖ₑ ∂ν = 1 := by
      have heq : ∫⁻ y in B, ‖Q.indicator g y‖ₑ ∂ν =
          ∫⁻ y in B, ({0} : Set _).indicator 1 y ∂ν :=
        setLIntegral_congr_fun measurableSet_ball fun y _ ↦ by
          by_cases hy0 : y = 0 <;> simp [g, hy0, h0_mem_Q]
      rw [heq, setLIntegral_indicator (measurableSet_singleton 0), inter_comm,
        inter_eq_self_of_subset_right (singleton_subset_iff.2 h0B)]
      simp only [Pi.one_apply, setLIntegral_const, one_mul, hdirac_0]
    refine lt_of_lt_of_le ?_
      (TauCeti.setLAverage_le_uncenteredMaximalFunction ν (Q.indicator g) hxkB)
    rw [setLAverage_eq, hintB, hνB, show t = 3⁻¹ from rfl, div_eq_mul_inv, one_mul,
      ENNReal.inv_lt_inv]
    norm_num
  have hintQ : ∫⁻ y in Q, g y ∂ν = 1 := by
    rw [setLIntegral_indicator (measurableSet_singleton 0), inter_comm,
      inter_eq_self_of_subset_right (singleton_subset_iff.2 h0_mem_Q)]
    simp only [Pi.one_apply, setLIntegral_const, one_mul, hdirac_0]
  have hmeas_ge : (N : ℝ≥0∞) ≤
      ν {y ∈ Q | t < TauCeti.uncenteredMaximalFunction ν (Q.indicator g) y} := by
    let S := {y ∈ Q | t < TauCeti.uncenteredMaximalFunction ν (Q.indicator g) y}
    have hS_meas : MeasurableSet S := measurableSet_ball.inter
      ((TauCeti.measurable_uncenteredMaximalFunction ν _) measurableSet_Ioi)
    calc (N : ℝ≥0∞) = ∑ k : Fin N, S.indicator 1 (x k) := by simp [S, hx_mem_Q, hunc_lt]
      _ = ∑ k : Fin N, Measure.dirac (x k) S :=
          Finset.sum_congr rfl fun k _ ↦ (Measure.dirac_apply' _ hS_meas).symm
      _ ≤ ν S := by simp [ν, add_apply, hsum_apply]
  refine ⟨ν, inferInstance, Q, measurableSet_ball, g,
    measurable_const.indicator (measurableSet_singleton 0), t,
    ENNReal.inv_pos.2 ENNReal.ofNat_ne_top, ?_⟩
  rw [hintQ, mul_one]
  have hlt_real : (C : ℝ) < (1 / 3 : ℝ) * N := by
    have hceil : (3 : ℝ) * C ≤ ⌈(3 : ℝ) * C⌉₊ := Nat.le_ceil _
    have : (3 : ℝ) * C ≤ N - 4 := by dsimp only [N]; push_cast; linarith
    linarith
  have hlt_enn : (C : ℝ≥0∞) < t * (N : ℝ≥0∞) := by
    have h1 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt_real
    simpa [t, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3),
      ENNReal.ofReal_inv_of_pos] using h1
  exact hlt_enn.trans_le (mul_le_mul_right hmeas_ge t)

end BesicovitchMaximal

/-! ### Open Cubes in `EuclideanSpace ℝ (Fin n)` -/

section OpenCube

/-- Open $\ell^\infty$-cube `Q(c, r)` in `EuclideanSpace ℝ (Fin n)` with center `c : Fin n → ℝ`
and half-sidelength `r : ℝ`. -/
def openCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨WithLp.ofLp ⁻¹' Metric.ball c r,
    Metric.isOpen_ball.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))⟩

/-- Definitional unfolding of `MeasureTheory.openCube`. -/
theorem openCube_def {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    (openCube c r : Set (EuclideanSpace ℝ (Fin n))) = WithLp.ofLp ⁻¹' Metric.ball c r := rfl

@[simp, grind =]
theorem mem_openCube_iff {n : ℕ} {c : Fin n → ℝ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openCube c r ↔ WithLp.ofLp x ∈ Metric.ball c r :=
  Iff.rfl

theorem mem_openCube_iff_forall {n : ℕ} {c : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ↔ ∀ i, |x.ofLp i - c i| < r := by
  simp only [SetLike.mem_coe, mem_openCube_iff, Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq]

@[simp]
theorem openCube_eq_empty_of_nonpos {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : r ≤ 0) :
    (openCube c r : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  rw [openCube_def, Metric.ball_eq_empty.2 hr, preimage_empty]

theorem openCube_nonempty_iff {n : ℕ} {c : Fin n → ℝ} {r : ℝ} :
    (openCube c r : Set (EuclideanSpace ℝ (Fin n))).Nonempty ↔ 0 < r :=
  ⟨fun ⟨_, hx⟩ ↦ Metric.pos_of_mem_ball hx,
    fun hr ↦ ⟨WithLp.toLp 2 c,
      by simpa only [SetLike.mem_coe, mem_openCube_iff, WithLp.ofLp_toLp] using mem_ball_self hr⟩⟩

/-- Every `openCube c r` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_openCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    Convex ℝ (openCube c r : Set (EuclideanSpace ℝ (Fin n))) :=
  (convex_ball c r).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

/-- Volume of `openCube c r` for `r > 0`: `volume (openCube c r) = ENNReal.ofReal ((2 * r) ^ n)`. -/
theorem volume_openCube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (openCube c r : Set (EuclideanSpace ℝ (Fin n))) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [openCube_def, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_ball.nullMeasurableSet, Real.volume_pi_ball c hr, Fintype.card_fin]

/-- The open Euclidean ball `ball (WithLp.toLp 2 c) r` is contained in `openCube c r`. -/
theorem ball_subset_openCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    Metric.ball (WithLp.toLp 2 c) r ⊆ (openCube c r : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr] at hx
  rw [mem_openCube_iff_forall hr]
  intro i
  have hi := PiLp.norm_apply_le (x - WithLp.toLp 2 c) i
  rw [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs] at hi
  exact hi.trans_lt (by simpa only [dist_eq_norm] using Metric.mem_ball.1 hx)

/-- Every `openCube c r` (`0 ≤ r`) is contained in `closedBall (WithLp.toLp 2 c) (Real.sqrt n * r)`.
-/
theorem openCube_subset_closedBall {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.closedBall (WithLp.toLp 2 c) (Real.sqrt n * r) := by
  intro x hx
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [openCube_eq_empty_of_nonpos c le_rfl] at hx
  rw [mem_openCube_iff_forall hrpos] at hx
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i : Fin n, ‖x.ofLp i - c i‖ ^ 2
      ≤ ∑ _i : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
    _ = (Real.sqrt n * r) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- In positive dimension `n ≥ 1`, `openCube c r` is contained in
`ball (WithLp.toLp 2 c) (Real.sqrt n * r)`. -/
theorem openCube_subset_ball {n : ℕ} [NeZero n] (c : Fin n → ℝ) (r : ℝ) :
    (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.ball (WithLp.toLp 2 c) (Real.sqrt n * r) := by
  intro x hx
  have hr : 0 < r := openCube_nonempty_iff.1 ⟨x, hx⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [mem_openCube_iff_forall hr] at hx
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' (mul_pos (Real.sqrt_pos.2 hn) hr)).2 ?_
  calc ∑ i : Fin n, ‖x.ofLp i - c i‖ ^ 2
      < ∑ _i : Fin n, r ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (x.ofLp i - c i), hx i]) (hx i)
    _ = (Real.sqrt n * r) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Every `openCube c r` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_openCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    Bornology.IsBounded (openCube c r : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [openCube_eq_empty_of_nonpos c hr]; exact isBounded_empty
  · exact isBounded_closedBall.subset (openCube_subset_closedBall c hr.le)

/-- Diameter bound for `openCube c r` (`0 ≤ r`): `diam (openCube c r) ≤ 2 * Real.sqrt n * r`. -/
theorem diam_openCube_le {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ≤ 2 * Real.sqrt n * r := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hx' := mem_closedBall.1 (openCube_subset_closedBall c hr hx)
  have hy' := mem_closedBall.1 (openCube_subset_closedBall c hr hy)
  calc dist x y ≤ dist x (WithLp.toLp 2 c) + dist (WithLp.toLp 2 c) y := dist_triangle _ _ _
    _ = dist x (WithLp.toLp 2 c) + dist y (WithLp.toLp 2 c) := by rw [dist_comm (WithLp.toLp 2 c) y]
    _ ≤ 2 * Real.sqrt n * r := by linarith

/-- Strict pairwise distance bound inside `openCube c R` for `n ≥ 1`. -/
theorem dist_lt_of_mem_openCube {n : ℕ} [NeZero n] {c : Fin n → ℝ} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (openCube c R : Set _))
    (hy : y ∈ (openCube c R : Set _)) : dist x y < 2 * Real.sqrt n * R := by
  have hR : 0 < R := openCube_nonempty_iff.1 ⟨x, hx⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [mem_openCube_iff_forall hR] at hx hy
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hn)) hR)).2 ?_
  calc ∑ i : Fin n, ‖x.ofLp i - y.ofLp i‖ ^ 2
      < ∑ _i : Fin n, (2 * R) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
          rw [Real.norm_eq_abs]
          have hlt : |x.ofLp i - y.ofLp i| < 2 * R := by
            calc |x.ofLp i - y.ofLp i| = |(x.ofLp i - c i) - (y.ofLp i - c i)| := by ring_nf
              _ ≤ |x.ofLp i - c i| + |y.ofLp i - c i| := abs_sub _ _
              _ < 2 * R := by linarith [hx i, hy i]
          exact sq_lt_sq' (by linarith [abs_nonneg (x.ofLp i - y.ofLp i), hlt]) hlt
    _ = (2 * Real.sqrt n * R) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Every Euclidean ball `ball x s` is contained in `openCube x.ofLp s`. -/
theorem ball_subset_openCube_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Metric.ball x s ⊆ (openCube x.ofLp s : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa only [WithLp.toLp_ofLp] using ball_subset_openCube x.ofLp s

end OpenCube

/-! ### Unified Muckenhoupt $A_r$ Weights and Cube Comparisons -/

section MuckenhouptAr

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Unified Muckenhoupt $A_r(\mu)$ characteristic for `1 ≤ r`: equals `muckenhouptOneConst μ w`
when `r = 1`, `muckenhouptConst μ r w` when `1 < r`, and `∞` for `r < 1`. -/
noncomputable def muckenhouptArConst (μ : Measure X) (r : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  if r = 1 then muckenhouptOneConst μ w
  else if 1 < r then muckenhouptConst μ r w
  else ∞

/-- Definitional unfolding of `MeasureTheory.muckenhouptArConst`. -/
theorem muckenhouptArConst_def (μ : Measure X) (r : ℝ) (w : X → ℝ≥0∞) :
    muckenhouptArConst μ r w =
      if r = 1 then muckenhouptOneConst μ w
      else if 1 < r then muckenhouptConst μ r w
      else ∞ := rfl

@[simp, grind =]
theorem muckenhouptArConst_one (μ : Measure X) (w : X → ℝ≥0∞) :
    muckenhouptArConst μ 1 w = muckenhouptOneConst μ w := by simp [muckenhouptArConst_def]

theorem muckenhouptArConst_of_one_lt {μ : Measure X} {r : ℝ} (hr : 1 < r) (w : X → ℝ≥0∞) :
    muckenhouptArConst μ r w = muckenhouptConst μ r w := by
  simp [muckenhouptArConst_def, hr.ne', hr]

/-- Unified Muckenhoupt $A_r(\mu)$ weight predicate for `1 ≤ r`. -/
def IsMuckenhouptArWeight (μ : Measure X) (r : ℝ) (w : X → ℝ≥0∞) : Prop :=
  1 ≤ r ∧ (r = 1 → IsMuckenhouptOne μ w) ∧ (1 < r → IsMuckenhouptWeight μ r w)

/-- Definitional unfolding of `MeasureTheory.IsMuckenhouptArWeight`. -/
theorem isMuckenhouptArWeight_def (μ : Measure X) (r : ℝ) (w : X → ℝ≥0∞) :
    IsMuckenhouptArWeight μ r w ↔
      1 ≤ r ∧ (r = 1 → IsMuckenhouptOne μ w) ∧ (1 < r → IsMuckenhouptWeight μ r w) := Iff.rfl

@[simp, grind =]
theorem isMuckenhouptArWeight_one (μ : Measure X) (w : X → ℝ≥0∞) :
    IsMuckenhouptArWeight μ 1 w ↔ IsMuckenhouptOne μ w :=
  ⟨fun h ↦ h.2.1 rfl, fun h ↦ ⟨le_rfl, fun _ ↦ h, fun hr ↦ (lt_irrefl 1 hr).elim⟩⟩

theorem isMuckenhouptArWeight_of_one_lt {μ : Measure X} {r : ℝ} (hr : 1 < r) (w : X → ℝ≥0∞) :
    IsMuckenhouptArWeight μ r w ↔ IsMuckenhouptWeight μ r w :=
  ⟨fun h ↦ h.2.2 hr, fun h ↦ ⟨hr.le, fun h1 ↦ (hr.ne' h1).elim, fun _ ↦ h⟩⟩

theorem IsMuckenhouptArWeight.one_le {μ : Measure X} {r : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight μ r w) : 1 ≤ r := hw.1

theorem IsMuckenhouptArWeight.aemeasurable {μ : Measure X} {r : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight μ r w) : AEMeasurable w μ := by
  rcases hw.1.eq_or_lt with rfl | hr1
  · exact (hw.2.1 rfl).1
  · exact (hw.2.2 hr1).1

theorem IsMuckenhouptArWeight.ae_pos_lt_top {μ : Measure X} {r : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight μ r w) : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞ := by
  rcases hw.1.eq_or_lt with rfl | hr1
  · exact (hw.2.1 rfl).2.1
  · exact (hw.2.2 hr1).2.1

theorem IsMuckenhouptArWeight.muckenhouptArConst_lt_top {μ : Measure X} {r : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight μ r w) : muckenhouptArConst μ r w < ∞ := by
  rcases hw.1.eq_or_lt with rfl | hr1
  · rw [muckenhouptArConst_one]
    exact (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.1 (hw.2.1 rfl)).2.2
  · rw [muckenhouptArConst_of_one_lt hr1]
    exact (hw.2.2 hr1).2.2

/-- For `w ∈ A_1(μ)` on an open-positive space, every ball of finite `μ`-measure has finite
`μ.withDensity w` measure. -/
theorem IsMuckenhouptOne.withDensity_ball_lt_top [OpensMeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) {x : X} {s : ℝ}
    (hB_top : μ (ball x s) < ∞) : (μ.withDensity w) (ball x s) < ∞ := by
  rcases le_or_gt s 0 with hs | hs
  · simp [ball_eq_empty.2 hs]
  have hB0 : 0 < μ (ball x s) := isOpen_ball.measure_pos μ ⟨x, mem_ball_self hs⟩
  have hgood : ∀ᵐ y ∂μ, TauCeti.uncenteredMaximalFunction μ w y ≤ muckenhouptOneConst μ w * w y ∧
      0 < w y ∧ w y < ∞ :=
    (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw.2.1).and hw.2.1
  have hne : (ball x s ∩ {y | TauCeti.uncenteredMaximalFunction μ w y ≤
      muckenhouptOneConst μ w * w y ∧ 0 < w y ∧ w y < ∞}).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : ball x s ⊆ {y | ¬ (TauCeti.uncenteredMaximalFunction μ w y ≤
        muckenhouptOneConst μ w * w y ∧ 0 < w y ∧ w y < ∞)} :=
      fun y hy hybad ↦ (eq_empty_iff_forall_notMem.1 hemp y) ⟨hy, hybad⟩
    exact hB0.ne' (measure_mono_null hsub (ae_iff.1 hgood))
  obtain ⟨y, hyB, hyM, _, hy_top⟩ := hne
  have hK := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.1 hw).2.2
  have havg : ⨍⁻ z in ball x s, w z ∂μ ≤ muckenhouptOneConst μ w * w y :=
    (TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hyB).trans hyM
  rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hB_top.ne]
  exact ENNReal.mul_lt_top hB_top (lt_of_le_of_lt havg (ENNReal.mul_lt_top hK hy_top))

/-- Every `A_r` weight (`1 ≤ r`) on a finite-dimensional real normed space induces a locally finite
weighted measure `μ.withDensity w` whenever `μ` is locally finite and open-positive. -/
theorem IsMuckenhouptArWeight.isLocallyFiniteMeasure_withDensity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {r : ℝ} {w : E → ℝ≥0∞} (hw : IsMuckenhouptArWeight μ r w) :
    IsLocallyFiniteMeasure (μ.withDensity w) := by
  refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
  rcases hw.1.eq_or_lt with rfl | hr1
  · exact IsMuckenhouptOne.withDensity_ball_lt_top (hw.2.1 rfl) measure_ball_lt_top
  · exact IsMuckenhouptWeight.withDensity_ball_lt_top (hw.2.2 hr1) hr1 one_pos measure_ball_lt_top

/-- Volume-preserving change of variables between `openCube c s` and `ball c s` on `Fin n → ℝ`. -/
theorem setLIntegral_comp_ofLp_openCube {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞)
    (c : Fin n → ℝ) (s : ℝ) :
    ∫⁻ y in (openCube c s : Set (EuclideanSpace ℝ (Fin n))), f y.ofLp ∂volume =
      ∫⁻ z in ball c s, f z ∂volume := by
  rw [openCube_def]
  exact (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding f (ball c s)

/-- The Euclidean unit ball volume is at most `2 ^ n`. -/
theorem real_volume_ball_unit_le_two_pow (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) ≤ 2 ^ n := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      (openCube (0 : Fin n → ℝ) 1 : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa only [WithLp.ofLp_zero] using ball_subset_openCube_ofLp (0 : EuclideanSpace ℝ (Fin n)) 1
  have hle := measure_mono hsub (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
  rw [volume_openCube (0 : Fin n → ℝ) one_pos, mul_one] at hle
  simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ n)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Cube-vs-ball Muckenhoupt constant comparison. -/
theorem muckenhouptArConst_comp_ofLp_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (w : (Fin n → ℝ) → ℝ≥0∞) :
    muckenhouptArConst (volume : Measure (EuclideanSpace ℝ (Fin n))) r (w ∘ WithLp.ofLp) ≤
      ENNReal.ofReal ((2 ^ n /
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)) ^ r) *
        muckenhouptArConst (volume : Measure (Fin n → ℝ)) r w := by
  let ω : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  let κ : ℝ := 2 ^ n / ω
  have hκ_pos : 0 < κ := by positivity
  have hvol_ratio : ∀ (x : EuclideanSpace ℝ (Fin n)) {s : ℝ}, 0 < s →
      (volume : Measure (Fin n → ℝ)) (ball x.ofLp s) =
        ENNReal.ofReal κ * (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball x s) := by
    intro x s hs
    have hball1 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) = ENNReal.ofReal ω :=
      (ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))
        (r := 1)).ne).symm
    rw [Real.volume_pi_ball x.ofLp hs, Fintype.card_fin, Measure.addHaar_ball_of_pos volume x hs,
      finrank_euclideanSpace_fin, hball1, mul_comm (ENNReal.ofReal (s ^ n)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ_pos.le]
    congr 1; dsimp only [κ]; rw [mul_pow]; field_simp [hω_pos.ne']
  have havg_le : ∀ (f : (Fin n → ℝ) → ℝ≥0∞) (y : EuclideanSpace ℝ (Fin n)) {s : ℝ}, 0 < s →
      ⨍⁻ z in ball y s, f z.ofLp ∂volume ≤
        ENNReal.ofReal κ * ⨍⁻ z in ball y.ofLp s, f z ∂volume := by
    intro f y s hs
    have hset : ∫⁻ z in ball y s, f z.ofLp ∂volume ≤ ∫⁻ z in ball y.ofLp s, f z ∂volume :=
      (lintegral_mono_set (ball_subset_openCube_ofLp y s)).trans_eq
        (setLIntegral_comp_ofLp_openCube f y.ofLp s)
    have hκ0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ_pos).ne'
    rw [setLAverage_eq, setLAverage_eq, hvol_ratio y hs, mul_comm (ENNReal.ofReal κ)]
    calc (∫⁻ z in ball y s, f z.ofLp ∂volume) / volume (ball y s)
        ≤ (∫⁻ z in ball y.ofLp s, f z ∂volume) / volume (ball y s) :=
          ENNReal.div_le_div_right hset _
      _ = ENNReal.ofReal κ * ((∫⁻ z in ball y.ofLp s, f z ∂volume) /
            (volume (ball y s) * ENNReal.ofReal κ)) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr hκ0)]
          calc (volume (ball y s))⁻¹ * ∫⁻ z in ball y.ofLp s, f z ∂volume
              = ((volume (ball y s))⁻¹ * ∫⁻ z in ball y.ofLp s, f z ∂volume) *
                  (ENNReal.ofReal κ * (ENNReal.ofReal κ)⁻¹) := by
                rw [ENNReal.mul_inv_cancel hκ0 ENNReal.ofReal_ne_top, mul_one]
            _ = _ := by ring
      _ = _ := by rw [mul_comm (volume (ball y s)), mul_comm (ENNReal.ofReal κ)]
  rcases hr.eq_or_lt with rfl | hr1
  · rw [muckenhouptArConst_one, muckenhouptArConst_one, Real.rpow_one, muckenhouptOneConst_def,
      muckenhouptOneConst_def]
    have hdiv : sInf {K : ℝ≥0∞ | ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          TauCeti.uncenteredMaximalFunction volume (w ∘ WithLp.ofLp) x ≤ K * (w ∘ WithLp.ofLp) x} /
        ENNReal.ofReal κ ≤
        sInf {K : ℝ≥0∞ | ∀ᵐ z ∂(volume : Measure (Fin n → ℝ)),
          TauCeti.uncenteredMaximalFunction volume w z ≤ K * w z} := by
      refine le_sInf fun K hK ↦ ENNReal.div_le_of_le_mul (sInf_le ?_)
      filter_upwards [(PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae hK]
        with x hx
      refine TauCeti.uncenteredMaximalFunction_le fun y s hxy ↦ ?_
      have hxy' : x.ofLp ∈ ball y.ofLp s := by
        simpa only [← mem_openCube_iff, ← SetLike.mem_coe] using
          ball_subset_openCube_ofLp y s hxy
      calc ⨍⁻ z in ball y s, ‖(w ∘ WithLp.ofLp) z‖ₑ ∂volume
          ≤ ENNReal.ofReal κ * ⨍⁻ z in ball y.ofLp s, w z ∂volume :=
            havg_le w y (pos_of_mem_ball hxy)
        _ ≤ ENNReal.ofReal κ * TauCeti.uncenteredMaximalFunction volume w x.ofLp := by
            gcongr; simpa only [eNorm_eq_self] using
              TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hxy'
        _ ≤ ENNReal.ofReal κ * (K * w x.ofLp) := by gcongr
        _ = K * ENNReal.ofReal κ * (w ∘ WithLp.ofLp) x := by simp only [Function.comp_apply]; ring
    exact (ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 hκ_pos).ne')
      (.inl ENNReal.ofReal_ne_top)).1 hdiv |>.trans_eq (mul_comm _ _)
  · rw [muckenhouptArConst_of_one_lt hr1, muckenhouptArConst_of_one_lt hr1, muckenhouptConst_def]
    have hr1_pos : 0 < r - 1 := sub_pos.2 hr1
    refine iSup₂_le fun x s ↦ iSup_le fun hs ↦ ?_
    have h1 := havg_le w x hs
    have h2 := ENNReal.rpow_le_rpow (havg_le (fun z ↦ w z ^ (-(1 / (r - 1)))) x hs) hr1_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr1_pos.le] at h2
    have hκr : ENNReal.ofReal κ * ENNReal.ofReal κ ^ (r - 1) = ENNReal.ofReal (κ ^ r) := by
      rw [ENNReal.ofReal_rpow_of_pos hκ_pos, ← ENNReal.ofReal_mul hκ_pos.le,
        ← Real.rpow_one_add' hκ_pos.le (by linarith), add_sub_cancel]
    calc (⨍⁻ y in ball x s, (w ∘ WithLp.ofLp) y ∂volume) *
          (⨍⁻ y in ball x s, (w ∘ WithLp.ofLp) y ^ (-(1 / (r - 1))) ∂volume) ^ (r - 1)
        ≤ (ENNReal.ofReal κ * ⨍⁻ z in ball x.ofLp s, w z ∂volume) *
          (ENNReal.ofReal κ ^ (r - 1) *
            (⨍⁻ z in ball x.ofLp s, w z ^ (-(1 / (r - 1))) ∂volume) ^ (r - 1)) :=
          mul_le_mul' h1 h2
      _ = (ENNReal.ofReal κ * ENNReal.ofReal κ ^ (r - 1)) *
            ((⨍⁻ z in ball x.ofLp s, w z ∂volume) *
              (⨍⁻ z in ball x.ofLp s, w z ^ (-(1 / (r - 1))) ∂volume) ^ (r - 1)) := by ring
      _ ≤ ENNReal.ofReal (κ ^ r) * muckenhouptConst volume r w := by
          rw [hκr]
          exact mul_le_mul_right (mul_rpow_setLAverage_le_muckenhouptConst volume r w x.ofLp hs) _

/-- Pulling back an $A_r$ weight `w : (Fin n → ℝ) → ℝ≥0∞` via `WithLp.ofLp` yields an $A_r$ weight
on `EuclideanSpace ℝ (Fin n)`. -/
theorem IsMuckenhouptArWeight.comp_ofLp {n : ℕ} {r : ℝ} {w : (Fin n → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w) :
    IsMuckenhouptArWeight (volume : Measure (EuclideanSpace ℝ (Fin n))) r (w ∘ WithLp.ofLp) := by
  have hr : 1 ≤ r := hw.one_le
  have hmeas : AEMeasurable (w ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hw.aemeasurable.comp_quasiMeasurePreserving
      (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving
  have hpos := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae hw.ae_pos_lt_top
  have hconst :
      muckenhouptArConst (volume : Measure (EuclideanSpace ℝ (Fin n))) r (w ∘ WithLp.ofLp) < ∞ :=
    (muckenhouptArConst_comp_ofLp_le hr w).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.muckenhouptArConst_lt_top)
  refine ⟨hr, fun h1 ↦ ?_, fun hr1 ↦ ?_⟩
  · subst h1
    rw [isMuckenhouptOne_iff_muckenhouptOneConst_lt_top]
    exact ⟨hmeas, hpos, by simpa only [muckenhouptArConst_one] using hconst⟩
  · rw [isMuckenhouptWeight_iff]
    exact ⟨hmeas, hpos, by simpa only [muckenhouptArConst_of_one_lt hr1] using hconst⟩

private lemma lintegral_mul_le_Lp_mul_Lq_of_right_ae_pos_lt_top {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {p q : ℝ} (hpq : p.HolderConjugate q) (f : α → ℝ≥0∞) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hg_pos : ∀ᵐ a ∂ν, 0 < g a ∧ g a < ∞) :
    ∫⁻ a, f a * g a ∂ν ≤ (∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq ν (fun a ↦ f a * g a)
  let f₀ : α → ℝ≥0∞ := fun a ↦ u a * (g a)⁻¹
  have hu_ae : u =ᵐ[ν] f₀ * g := by
    filter_upwards [hg_pos] with a ⟨ha0, hatop⟩
    dsimp [f₀]; rw [mul_assoc, ENNReal.inv_mul_cancel ha0.ne' hatop.ne, mul_one]
  have hf₀_le : ∀ᵐ a ∂ν, f₀ a ^ p ≤ f a ^ p := by
    filter_upwards [hg_pos] with a ⟨ha0, hatop⟩
    refine ENNReal.rpow_le_rpow ?_ hpq.nonneg
    calc u a * (g a)⁻¹ ≤ (f a * g a) * (g a)⁻¹ := mul_le_mul_left (hule a) _
      _ = f a := by rw [mul_assoc, ENNReal.mul_inv_cancel ha0.ne' hatop.ne, mul_one]
  calc ∫⁻ a, f a * g a ∂ν = ∫⁻ a, (f₀ * g) a ∂ν := hueq.trans (lintegral_congr_ae hu_ae)
    _ ≤ (∫⁻ a, f₀ a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hum.aemeasurable.mul hg.inv) hg
    _ ≤ (∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) :=
        mul_le_mul_left
          (ENNReal.rpow_le_rpow (lintegral_mono_ae hf₀_le) (by positivity [hpq.pos])) _

private lemma ae_pos_lt_top_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂μ, 0 < w x ^ (-s) ∧ w x ^ (-s) < ∞ := by
  filter_upwards [hw] with x ⟨hx0, hxtop⟩
  rw [ENNReal.rpow_neg]
  exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg hs hxtop.ne),
    ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hx0 hxtop.ne)⟩

private lemma setLIntegral_rpow_one_div_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (u : α → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ y in S, u y ^ (1 / p) ∂μ ≤ (μ S) ^ (1 - 1 / p) * (∫⁻ y in S, u y ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hp.eq_or_lt with rfl | hp1; · simp
  obtain ⟨v, hvm, hvle, hveq⟩ :=
    exists_measurable_le_lintegral_eq (μ.restrict S) (fun y ↦ u y ^ (1 / p))
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp
  calc ∫⁻ y in S, u y ^ (1 / p) ∂μ = ∫⁻ y in S, v y * 1 ∂μ := by
        simpa only [one_div, mul_one] using hveq
    _ ≤ (∫⁻ y in S, v y ^ p ∂μ) ^ (1 / p) *
          (∫⁻ _ in S, (1 : ℝ≥0∞) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hvm.aemeasurable aemeasurable_const
    _ ≤ (∫⁻ y in S, u y ∂μ) ^ (1 / p) * (μ S) ^ (1 - 1 / p) := by
        simp only [ENNReal.one_rpow, setLIntegral_one, hq]
        gcongr with y
        exact (ENNReal.rpow_le_rpow (hvle y) hp0.le).trans_eq
          (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one])
    _ = _ := mul_comm _ _

/-- Unified weighted-to-unweighted Hölder comparison on any subset `S ⊆ T` and bound set `U ⊇ S`.
-/
theorem setLIntegral_subset_enorm_le_of_muckenhouptAr {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {w : E → ℝ≥0∞} {r p : ℝ} (hp : 1 ≤ p) (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {S T U : Set E}
    (hST : S ⊆ T) (hSU : S ⊆ U) (hSm : MeasurableSet S) (hT0 : 0 < μ T) (hTtop : μ T < ∞)
    (hνT0 : 0 < (μ.withDensity w) T) (hνTtop : (μ.withDensity w) T < ∞) (K : ℝ≥0∞)
    (hKtop : K ≠ ∞)
    (hA1 : r = 1 → ∀ᵐ y ∂μ.restrict T, (μ.withDensity w) T / μ T ≤ K * w y)
    (hAr : 1 < r → ((μ.withDensity w) T / μ T) ^ (1 / p) *
      (⨍⁻ y in T, w y ^ (-(1 / (r - 1))) ∂μ) ^ ((r - 1) / p) ≤ K ^ (1 / p))
    (g : E → ℝ≥0∞) :
    ∫⁻ y in S, g y ^ (1 / p) ∂μ ≤
      K ^ (1 / p) * μ T ^ (r / p) * μ U ^ (1 - r / p) *
        (⨍⁻ y in T, g y ∂(μ.withDensity w)) ^ (1 / p) := by
  let ν := μ.withDensity w
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hr1.eq_or_lt with rfl | hr_gt
  · have havg_T := hA1 rfl
    have hpt : ∀ᵐ y ∂μ.restrict S,
        g y ^ (1 / p) ≤ (K * μ T / ν T) ^ (1 / p) * (w y * g y) ^ (1 / p) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hST havg_T] with y hy
      have h1_le : 1 ≤ (K * μ T / ν T) * w y := by
        rw [ENNReal.div_eq_inv_mul]
        calc 1 = (ν T / μ T) / (ν T / μ T) :=
              (ENNReal.div_self (ENNReal.div_ne_zero.2 ⟨hνT0.ne', hTtop.ne⟩)
                (ENNReal.div_ne_top hνTtop.ne hT0.ne')).symm
          _ ≤ (K * w y) / (ν T / μ T) := ENNReal.div_le_div_right hy _
          _ = (ν T)⁻¹ * (K * μ T) * w y := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
                ENNReal.mul_inv (.inr hνTtop.ne) (.inl (ENNReal.inv_ne_top.2 hT0.ne')),
                inv_inv]; ring
      have hpow_le := ENNReal.rpow_le_rpow h1_le (by positivity : 0 ≤ 1 / p)
      rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hpow_le
      calc g y ^ (1 / p) = g y ^ (1 / p) * 1 := (mul_one _).symm
        _ ≤ g y ^ (1 / p) * ((K * μ T / ν T) ^ (1 / p) * w y ^ (1 / p)) :=
            mul_le_mul_right hpow_le _
        _ = (K * μ T / ν T) ^ (1 / p) * (w y * g y) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
    have hint_S : ∫⁻ y in S, w y * g y ∂μ ≤ ∫⁻ y in T, g y ∂ν := by
      change ∫⁻ y in S, (w * g) y ∂μ ≤ ∫⁻ y in T, g y ∂ν
      rw [← setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hw_meas.restrict _ hSm
        (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.2))]
      exact lintegral_mono_set hST
    have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp0).2 hp)
    calc ∫⁻ y in S, g y ^ (1 / p) ∂μ
        ≤ ∫⁻ y in S, (K * μ T / ν T) ^ (1 / p) * (w y * g y) ^ (1 / p) ∂μ := lintegral_mono_ae hpt
      _ = (K * μ T / ν T) ^ (1 / p) * ∫⁻ y in S, (w y * g y) ^ (1 / p) ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
            (ENNReal.div_ne_top (ENNReal.mul_ne_top hKtop hTtop.ne) hνT0.ne'))
      _ ≤ (K * μ T / ν T) ^ (1 / p) * (μ U ^ (1 - 1 / p) * (∫⁻ y in T, g y ∂ν) ^ (1 / p)) := by
          refine mul_le_mul_right ((setLIntegral_rpow_one_div_le μ S _ hp).trans ?_) _
          exact mul_le_mul (ENNReal.rpow_le_rpow (measure_mono hSU) h1p)
            (ENNReal.rpow_le_rpow hint_S (by positivity)) zero_le zero_le
      _ = K ^ (1 / p) * μ T ^ (1 / p) * μ U ^ (1 - 1 / p) * (⨍⁻ y in T, g y ∂ν) ^ (1 / p) := by
          rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), setLAverage_eq,
            ENNReal.div_rpow_of_nonneg _ _ (by positivity), ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul]; ring
  · have hp1 := hr_gt.trans_le hrp
    have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
    have hr1_pos : 0 < r - 1 := sub_pos.2 hr_gt
    have hpq : p.HolderConjugate (p / (p - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
    let f₁ : E → ℝ≥0∞ := fun y ↦ g y ^ (1 / p) * w y ^ (1 / p)
    let f₂ : E → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
    have hsplit : ∫⁻ y in S, g y ^ (1 / p) ∂μ = ∫⁻ y in S, f₁ y * f₂ y ∂μ :=
      lintegral_congr_ae <| (ae_restrict_of_ae hw_pos).mono fun y ⟨hy0, hytop⟩ ↦ by
        dsimp only [f₁, f₂]; rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne,
          add_neg_cancel, ENNReal.rpow_zero, mul_one]
    have hf₁ : (∫⁻ y in S, f₁ y ^ p ∂μ) ^ (1 / p) ≤ (∫⁻ y in T, g y ∂ν) ^ (1 / p) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      calc ∫⁻ y in S, f₁ y ^ p ∂μ
          = ∫⁻ y in S, w y * g y ∂μ := lintegral_congr fun y ↦ by
            dsimp only [f₁]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
              mul_comm]
        _ = ∫⁻ y in S, g y ∂ν := by
            change ∫⁻ y in S, (w * g) y ∂μ = _
            exact (setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ
              hw_meas.restrict _ hSm (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.2))).symm
        _ ≤ ∫⁻ y in T, g y ∂ν := lintegral_mono_set hST
    have hf₂_bound : (∫⁻ y in S, f₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) ≤
        (∫⁻ y in T, w y ^ (-(1 / (r - 1))) ∂μ) ^ ((r - 1) / p) * μ U ^ (1 - r / p) := by
      rcases hrp.eq_or_lt with rfl | hr_lt_p
      · simp only [div_self hp0.ne', sub_self, ENNReal.rpow_zero, mul_one, one_div_div]
        exact ENNReal.rpow_le_rpow ((lintegral_mono_set hST).trans_eq (lintegral_congr fun y ↦ by
          dsimp only [f₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', hp1_pos.ne']))
          (by positivity)
      · have hpr_pos : 0 < p - r := sub_pos.2 hr_lt_p
        let q₂ : ℝ := (p - 1) / (r - 1); let q₃ : ℝ := (p - 1) / (p - r)
        have hq₂₃ : q₂.HolderConjugate q₃ := by
          rw [Real.holderConjugate_iff_eq_conjExponent ((one_lt_div hr1_pos).2 (by linarith))]
          dsimp only [q₂, q₃]; field_simp [hr1_pos.ne', hpr_pos.ne']; ring
        have hhold2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hq₂₃
          (f := fun y ↦ f₂ y ^ (p / (p - 1))) (g := fun _ ↦ (1 : ℝ≥0∞))
          ((hw_meas.restrict.pow_const (-(1 / p))).pow_const (p / (p - 1))) aemeasurable_const
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_one] at hhold2
        rw [one_div_div]
        refine (ENNReal.rpow_le_rpow hhold2 (div_nonneg hp1_pos.le hp0.le)).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have hf₂_pow : ∀ y, (f₂ y ^ (p / (p - 1))) ^ q₂ = w y ^ (-(1 / (r - 1))) := fun y ↦ by
          dsimp only [f₂, q₂]; rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 1
          field_simp [hp0.ne', hp1_pos.ne', hr1_pos.ne']
        simp_rw [hf₂_pow]
        have h1rp : 0 ≤ 1 - r / p := sub_nonneg.2 ((div_le_one hp0).2 hrp)
        rw [show 1 / q₂ * ((p - 1) / p) = (r - 1) / p by
            dsimp only [q₂]; field_simp [hp0.ne', hp1_pos.ne', hr1_pos.ne'],
          show 1 / q₃ * ((p - 1) / p) = 1 - r / p by
            dsimp only [q₃]; field_simp [hp0.ne', hp1_pos.ne', hpr_pos.ne']]
        exact mul_le_mul
          (ENNReal.rpow_le_rpow (lintegral_mono_set hST) (div_nonneg hr1_pos.le hp0.le))
          (ENNReal.rpow_le_rpow (measure_mono hSU) h1rp) zero_le zero_le
    have hT_rpow : μ T ^ (-(1 / p)) * μ T ^ (-((r - 1) / p)) * μ T ^ (r / p) = 1 := by
      rw [← ENNReal.rpow_add _ _ hT0.ne' hTtop.ne, ← ENNReal.rpow_add _ _ hT0.ne' hTtop.ne,
        show -(1 / p) + -((r - 1) / p) + r / p = 0 by field_simp; ring, ENNReal.rpow_zero]
    have hνT_rpow : ν T ^ (1 / p) * ν T ^ (-(1 / p)) = 1 :=
      ENNReal.rpow_neg _ _ ▸ ENNReal.mul_inv_cancel (ENNReal.rpow_pos hνT0 hνTtop.ne).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hνTtop.ne)
    calc ∫⁻ y in S, g y ^ (1 / p) ∂μ
        = ∫⁻ y in S, f₁ y * f₂ y ∂μ := hsplit
      _ ≤ (∫⁻ y in S, f₁ y ^ p ∂μ) ^ (1 / p) *
            (∫⁻ y in S, f₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) :=
          lintegral_mul_le_Lp_mul_Lq_of_right_ae_pos_lt_top (μ.restrict S) hpq f₁
            (hw_meas.restrict.pow_const (-(1 / p)))
            (ae_restrict_of_ae (ae_pos_lt_top_rpow_neg hw_pos (by positivity)))
      _ ≤ (∫⁻ y in T, g y ∂ν) ^ (1 / p) *
            ((∫⁻ y in T, w y ^ (-(1 / (r - 1))) ∂μ) ^ ((r - 1) / p) * μ U ^ (1 - r / p)) :=
          mul_le_mul' hf₁ hf₂_bound
      _ = ((ν T / μ T) ^ (1 / p) * (⨍⁻ y in T, w y ^ (-(1 / (r - 1))) ∂μ) ^ ((r - 1) / p)) *
            μ T ^ (r / p) * (⨍⁻ y in T, g y ∂ν) ^ (1 / p) * μ U ^ (1 - r / p) := by
          rw [setLAverage_eq, setLAverage_eq,
            ENNReal.div_rpow_of_nonneg _ _ (by positivity),
            ENNReal.div_rpow_of_nonneg _ _ (by positivity),
            ENNReal.div_rpow_of_nonneg _ _ (by positivity),
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
          calc _ = ((∫⁻ y in T, g y ∂ν) ^ (1 / p) *
                  ((∫⁻ y in T, w y ^ (-(1 / (r - 1))) ∂μ) ^ ((r - 1) / p) * μ U ^ (1 - r / p))) *
                  (μ T ^ (-(1 / p)) * μ T ^ (-((r - 1) / p)) * μ T ^ (r / p)) *
                  (ν T ^ (1 / p) * ν T ^ (-(1 / p))) := by
                rw [hT_rpow, hνT_rpow, mul_one, mul_one]
            _ = _ := by ring
      _ ≤ K ^ (1 / p) * μ T ^ (r / p) * μ U ^ (1 - r / p) * (⨍⁻ y in T, g y ∂ν) ^ (1 / p) := by
          rw [mul_right_comm _ (μ U ^ (1 - r / p))]
          gcongr; exact hAr hr_gt

/-- **Weighted-to-unweighted $L^1$--$L^p$ Hölder comparison on open cubes.** For `1 ≤ r ≤ p` and
`w ∈ A_r(ℝ^n)`, the unweighted $L^1$ average of `‖f ·‖ₑ` on `openCube c R` (`R > 0`) is controlled
by `muckenhouptArConst volume r w ^ (1 / p)` times its weighted $L^p$ average over `openCube c R`.
-/
theorem setLAverage_openCube_enorm_le {n : ℕ} {p r : ℝ} (hp : 1 ≤ p) (hr1 : 1 ≤ r)
    (hrp : r ≤ p) (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {w : (Fin n → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w) {G : Type*} [ENorm G]
    (f : EuclideanSpace ℝ (Fin n) → G) :
    let Q := openCube c R
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (w ∘ WithLp.ofLp)
    ⨍⁻ y in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖f y‖ₑ ∂volume ≤
      muckenhouptArConst volume r w ^ (1 / p) *
        (⨍⁻ y in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) := by
  intro Q ν
  let Qs : Set (EuclideanSpace ℝ (Fin n)) := Q
  set w_eucl := w ∘ WithLp.ofLp
  have hwe : IsMuckenhouptArWeight (volume : Measure (EuclideanSpace ℝ (Fin n))) r w_eucl :=
    hw.comp_ofLp
  have hQ0 : 0 < volume Qs := by
    rw [volume_openCube c hR]; exact ENNReal.ofReal_pos.2 (by positivity)
  have hQtop : volume Qs < ∞ := by rw [volume_openCube c hR]; exact ENNReal.ofReal_lt_top
  have hνQ0 : 0 < ν Qs := lt_of_lt_of_le
    (withDensity_ball_pos hwe.aemeasurable (hwe.ae_pos_lt_top.mono fun _ h ↦ h.1)
      (measure_ball_pos volume _ hR)) (measure_mono (ball_subset_openCube c R))
  have hνQtop : ν Qs < ∞ := by
    have : IsLocallyFiniteMeasure ν := hwe.isLocallyFiniteMeasure_withDensity
    exact (isBounded_openCube c R).measure_lt_top
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hνQ_eq : ν Qs = ∫⁻ z in ball c R, w z ∂volume := by
    rw [withDensity_apply _ Q.isOpen.measurableSet]; exact setLIntegral_comp_ofLp_openCube w c R
  have hvolQ_eq : volume Qs = volume (ball c R) := by
    rw [volume_openCube c hR, Real.volume_pi_ball c hR, Fintype.card_fin]
  have hcore := setLIntegral_subset_enorm_le_of_muckenhouptAr hp hr1 hrp hwe.aemeasurable
    hwe.ae_pos_lt_top Subset.rfl Subset.rfl Q.isOpen.measurableSet hQ0 hQtop hνQ0 hνQtop
    (muckenhouptArConst volume r w) hw.muckenhouptArConst_lt_top.ne
    (fun hr_eq ↦ by
      subst hr_eq; rw [muckenhouptArConst_one]
      have hw1 := (isMuckenhouptArWeight_one volume _).1 hw
      have havg_pi : ∀ᵐ z ∂volume.restrict (ball c R),
          ⨍⁻ y in ball c R, w y ∂volume ≤ muckenhouptOneConst volume w * w z := by
        filter_upwards [ae_restrict_of_ae (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
          hw1.2.1), ae_restrict_mem measurableSet_ball] with z hz hzB
        have hle := TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hzB
        simp only [eNorm_eq_self] at hle
        exact hle.trans hz
      rw [ae_restrict_iff' Q.isOpen.measurableSet]
      filter_upwards [(PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_ball).1 havg_pi)] with y hy hyQ
      rw [hνQ_eq, hvolQ_eq, ← setLAverage_eq]; exact hy hyQ)
    (fun hr_gt ↦ by
      rw [muckenhouptArConst_of_one_lt hr_gt, setLAverage_eq, hνQ_eq]
      dsimp only [w_eucl, Qs, Q]
      simp only [Function.comp_apply]
      rw [setLIntegral_comp_ofLp_openCube (fun z ↦ w z ^ (-(1 / (r - 1)))) c R, hvolQ_eq,
        ← setLAverage_eq, ← setLAverage_eq,
        show (r - 1) / p = (r - 1) * (1 / p) by ring, ENNReal.rpow_mul,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      exact ENNReal.rpow_le_rpow (mul_rpow_setLAverage_le_muckenhouptConst volume r w c hR)
        (by positivity))
    (fun y ↦ ‖f y‖ₑ ^ p)
  have hQ_rpow_eq : (volume Qs)⁻¹ * (volume Qs ^ (r / p) * volume Qs ^ (1 - r / p)) = 1 := by
    rw [← ENNReal.rpow_add _ _ hQ0.ne' hQtop.ne, add_sub_cancel, ENNReal.rpow_one,
      ENNReal.inv_mul_cancel hQ0.ne' hQtop.ne]
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  calc (volume Qs)⁻¹ * ∫⁻ y in Qs, ‖f y‖ₑ ∂volume
      = (volume Qs)⁻¹ * ∫⁻ y in Qs, (‖f y‖ₑ ^ p) ^ (1 / p) ∂volume := by
        congr 2; ext y; rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (volume Qs)⁻¹ * (muckenhouptArConst volume r w ^ (1 / p) * volume Qs ^ (r / p) *
          volume Qs ^ (1 - r / p) * (⨍⁻ y in Qs, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p)) :=
        mul_le_mul_right hcore _
    _ = ((volume Qs)⁻¹ * (volume Qs ^ (r / p) * volume Qs ^ (1 - r / p))) *
          (muckenhouptArConst volume r w ^ (1 / p) *
            (⨍⁻ y in Qs, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p)) := by ring
    _ = muckenhouptArConst volume r w ^ (1 / p) *
          (⨍⁻ y in Qs, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) := by rw [hQ_rpow_eq, one_mul]

end MuckenhouptAr

end MeasureTheory
