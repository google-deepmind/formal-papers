module

public import PaperLib.MeasureTheory.Constructions.TjurDecomposition
public import PaperLib.Probability.Distributions.RayleighWalk
public import PaperLib.Probability.Distributions.RayleighWalkSubmersion
public import Mathlib.Geometry.Manifold.Instances.Sphere

import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import PaperLib.Probability.Distributions.RayleighWalkFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Continuous Tjur Conditioning of the Rayleigh Sphere Walk

This module constructs an explicit `O(3)`-equivariant, globally weakly continuous family of
conditional probability measures `ProbabilityTheory.rayleighWalkCondMeasure n y` on `(S²)ⁿ`
furnishing a continuous Tjur measure decomposition of `(uniformSphereMeasure ℝ³)⊗ⁿ` over
`Metric.ball 0 n` with respect to `uniformSphereSumMeasure n` and concentrating on the exact
vector-sum fiber across the entire closed ball `Metric.closedBall 0 n` (`3 ≤ n`).

## Main declarations

* `ProbabilityTheory.rayleighWalkCondMeasure`: explicit `O(3)`-equivariant conditional probability
  measure on `Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` given vector sum `y`,
  extending to the boundary and exterior `‖y‖ ≥ n` (`3 ≤ n`) as the Dirac measure at the collinear
  configuration `fun _ ↦ ⟨‖y‖⁻¹ • y, _⟩`.
* `ProbabilityTheory.integral_rayleighWalkCondMeasure_of_lt_norm`: explicit two-step disintegration
  formula for `∫ x, F x ∂rayleighWalkCondMeasure n y` on `‖y‖ < n` (`3 ≤ n`).
* `ProbabilityTheory.isProbabilityMeasure_rayleighWalkCondMeasure`,
  `ProbabilityTheory.rayleighWalkCondMeasure_orthEquiv`,
  `ProbabilityTheory.rayleighWalkCondMeasure_compl_fiber_eq_zero_of_mem_closedBall`,
  `ProbabilityTheory.continuous_integral_rayleighWalkCondMeasure`: global probability
  normalization, `O(3)`-equivariance, fiber concentration on `Metric.closedBall 0 (n : ℝ)`, and
  global continuity of `y ↦ ∫ x, F x ∂rayleighWalkCondMeasure n y` on `EuclideanSpace ℝ (Fin 3)`
  for every continuous function `F` (`3 ≤ n`).
* `ProbabilityTheory.isTjurDecomposition_rayleighWalkCondMeasure`: continuous Tjur decomposition of
  `(uniformSphereMeasure ℝ³)⊗ⁿ` along the vector-sum map over `Metric.ball 0 (n : ℝ)` with respect
  to `uniformSphereSumMeasure n` (`3 ≤ n`).

## References

* Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara, *Random graph embeddings
  with general edge potentials*, arXiv:2205.09049 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology CompactlySupported

namespace ProbabilityTheory

/-! ### Section 1: Product coordinate splices and explicit conditional measure -/

private lemma map_sphere_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E ≃ₗᵢ[ℝ] E) (u : Metric.sphere (0 : E) 1) : Q u ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, Q.norm_map]
  exact mem_sphere_zero_iff_norm.mp u.property

private lemma inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)

private def finTwoAdd (n : ℕ)
    (a : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (b : Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (i : Fin n) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if hi : (i : ℕ) < 2 then a ⟨i, hi⟩ else b ⟨i - 2, by omega⟩

private lemma continuous_finTwoAdd (n : ℕ) :
    Continuous (fun p : (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
        (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      finTwoAdd n p.1 p.2) := by
  rw [continuous_pi_iff]; intro i; dsimp only [finTwoAdd]; split_ifs with hi
  · exact (continuous_apply (⟨i, hi⟩ : Fin 2)).comp continuous_fst
  · exact (continuous_apply (⟨i - 2, by omega⟩ : Fin (n - 2))).comp continuous_snd

private lemma finTwoAdd_sum {n : ℕ} (hn : 3 ≤ n)
    (a : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (b : Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∑ i : Fin n, (finTwoAdd n a b i : EuclideanSpace ℝ (Fin 3)) =
      ((a 0 : EuclideanSpace ℝ (Fin 3)) + (a 1 : EuclideanSpace ℝ (Fin 3))) +
        ∑ j : Fin (n - 2), (b j : EuclideanSpace ℝ (Fin 3)) := by
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (n - 2) = n))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hl : ∀ k : Fin 2,
      (finTwoAdd n a b (e (Sum.inl k)) : EuclideanSpace ℝ (Fin 3)) =
        (a k : EuclideanSpace ℝ (Fin 3)) := fun k ↦ by
    have hk : ((e (Sum.inl k) : Fin n) : ℕ) = (k : ℕ) := by
      simp [e, finSumFinEquiv_apply_left, Fin.val_cast]
    dsimp only [finTwoAdd]; rw [dite_eq_left (by omega)]
    exact congrArg (fun j : Fin 2 ↦ (a j : EuclideanSpace ℝ (Fin 3))) (Fin.ext hk)
  have hr : ∀ j : Fin (n - 2),
      (finTwoAdd n a b (e (Sum.inr j)) : EuclideanSpace ℝ (Fin 3)) =
        (b j : EuclideanSpace ℝ (Fin 3)) := fun j ↦ by
    have hj : ((e (Sum.inr j) : Fin n) : ℕ) = 2 + (j : ℕ) := by
      simp [e, finSumFinEquiv_apply_right, Fin.val_cast]
    dsimp only [finTwoAdd]; rw [dite_eq_right (by omega)]
    congr 2; ext; simp [hj]
  rw [hl 0, hl 1]; simp_rw [hr]

private lemma measurePreserving_finTwoAdd {n : ℕ} (hn : 3 ≤ n) :
    MeasurePreserving
      (fun p : (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
          (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        finTwoAdd n p.1 p.2)
      ((Measure.pi fun _ : Fin 2 ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (Measure.pi fun _ : Fin (n - 2) ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
      (Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (n - 2) = n))
  have hcomp := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ σ) e).comp
    ((MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin (n - 2) ↦ σ)).symm
      (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ S))
  have hfn : (e.piCongrLeft (fun _ ↦ S) ∘
      (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ S).symm) =
      fun p : (Fin 2 → S) × (Fin (n - 2) → S) ↦ finTwoAdd n p.1 p.2 := by
    funext ⟨a, b⟩ i
    rcases e.surjective i with ⟨k | j, rfl⟩
    · have hk : ((e (Sum.inl k) : Fin n) : ℕ) = (k : ℕ) := by
        simp [e, finSumFinEquiv_apply_left, Fin.val_cast]
      change Equiv.piCongrLeft (fun _ ↦ S) e
        ((Equiv.sumPiEquivProdPi fun _ ↦ S).symm (a, b)) (e (Sum.inl k)) = finTwoAdd n a b _
      rw [Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi_symm_apply]
      dsimp only [Sum.elim, finTwoAdd]; rw [dite_eq_left (by omega)]
      exact congrArg a (Fin.ext hk)
    · have hj : ((e (Sum.inr j) : Fin n) : ℕ) = 2 + (j : ℕ) := by
        simp [e, finSumFinEquiv_apply_right, Fin.val_cast]
      change Equiv.piCongrLeft (fun _ ↦ S) e
        ((Equiv.sumPiEquivProdPi fun _ ↦ S).symm (a, b)) (e (Sum.inr j)) = finTwoAdd n a b _
      rw [Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi_symm_apply]
      dsimp only [Sum.elim, finTwoAdd]; rw [dite_eq_right (by omega)]
      congr 1; ext; simp [hj]
  exact hfn ▸ hcomp

private def tailSplitEquiv (n : ℕ) (hn : 3 ≤ n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        (Fin (n - 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ᵐ
      (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 3) + 1) ↦ S) 0).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n - 2) ↦ S)
      (finCongr (by omega : n - 3 + 1 = n - 2)))

private lemma measurePreserving_tailSplit {n : ℕ} (hn : 3 ≤ n) :
    MeasurePreserving (tailSplitEquiv n hn)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (Measure.pi fun _ : Fin (n - 3) ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
      (Measure.pi fun _ : Fin (n - 2) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (n - 2) ↦ σ)
      (finCongr (by omega : n - 3 + 1 = n - 2))).comp
    (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin ((n - 3) + 1) ↦ σ) 0).symm

private lemma tailSplit_sum {n : ℕ} (hn : 3 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x_rest : Fin (n - 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∑ j : Fin (n - 2), (tailSplitEquiv n hn (v, x_rest) j : EuclideanSpace ℝ (Fin 3)) =
      (v : EuclideanSpace ℝ (Fin 3)) +
        ∑ k : Fin (n - 3), (x_rest k : EuclideanSpace ℝ (Fin 3)) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let eFin : Fin ((n - 3) + 1) ≃ Fin (n - 2) := finCongr (by omega : n - 3 + 1 = n - 2)
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 3) + 1) ↦ S) 0
  have hsum_e : ∑ j : Fin (n - 2), (tailSplitEquiv n hn (v, x_rest) j : EuclideanSpace ℝ (Fin 3)) =
      ∑ i : Fin ((n - 3) + 1), (e2.symm (v, x_rest) i : EuclideanSpace ℝ (Fin 3)) := by
    rw [← Equiv.sum_comp eFin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((Equiv.piCongrLeft (fun _ ↦ S) eFin) (e2.symm (v, x_rest)) (eFin i) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [Equiv.piCongrLeft_apply_apply]
  rw [hsum_e, Fin.sum_univ_succ]
  simp [e2, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Explicit `O(3)`-equivariant conditional probability measure on
`Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` given vector sum `y`:
* for `n < 3`, the unconditional product measure `(uniformSphereMeasure ℝ³)⊗ⁿ`;
* for `3 ≤ n` and `n ≤ ‖y‖`, the Dirac measure at the collinear configuration
  `fun _ ↦ ⟨‖y‖⁻¹ • y, _⟩`;
* for `3 ≤ n` and `‖y‖ < n`, the pushforward of the weighted measure on `S² × (S²)ⁿ⁻²` with
  density `p_n(‖y‖)⁻¹ * ρ_2(y - ∑ j, x j)` along the two-step circle concatenation map. -/
def rayleighWalkCondMeasure (n : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  if hn : n < 3 then
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  else if hy : (n : ℝ) ≤ ‖y‖ then
    Measure.dirac fun _ : Fin n ↦
      ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.not_lt.mp hn
        exact inv_mul_cancel₀ (by linarith)⟩
  else
    (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (Measure.pi fun _ : Fin (n - 2) ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))).withDensity
      fun ux ↦ ENNReal.ofReal
        ((rayleighWalkDensity n ‖y‖)⁻¹ *
          twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))))).map
      fun ux ↦
        finTwoAdd n
          (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1)
          ux.2

/-- Piecewise unfolding formula for `ProbabilityTheory.rayleighWalkCondMeasure`. -/
theorem rayleighWalkCondMeasure_def (n : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    rayleighWalkCondMeasure n y =
      if hn : n < 3 then
        Measure.pi fun _ : Fin n ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      else if hy : (n : ℝ) ≤ ‖y‖ then
        Measure.dirac fun _ : Fin n ↦
          ⟨‖y‖⁻¹ • y, by
            rw [mem_sphere_zero_iff_norm, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
            have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.not_lt.mp hn
            exact inv_mul_cancel₀ (by linarith)⟩
      else
        (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
            (Measure.pi fun _ : Fin (n - 2) ↦
              TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))).withDensity
          fun ux ↦ ENNReal.ofReal
            ((rayleighWalkDensity n ‖y‖)⁻¹ *
              twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))))).map
          fun ux i ↦
            if hi : (i : ℕ) < 2 then
              twoStepCircleMap
                (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1 ⟨i, hi⟩
            else ux.2 ⟨i - 2, by omega⟩ := by
  rfl

/-- For `n < 3`, `rayleighWalkCondMeasure n y` is the unconditional `n`-fold sphere product
measure. -/
@[simp]
theorem rayleighWalkCondMeasure_of_lt_three {n : ℕ} (hn : n < 3)
    (y : EuclideanSpace ℝ (Fin 3)) :
    rayleighWalkCondMeasure n y =
      Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  unfold rayleighWalkCondMeasure
  exact dite_eq_left hn

/-- For `3 ≤ n` and `(n : ℝ) ≤ ‖y‖`, `rayleighWalkCondMeasure n y` is the Dirac measure at the
collinear unit-vector tuple pointing along `y`. -/
theorem rayleighWalkCondMeasure_of_le_norm {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : (n : ℝ) ≤ ‖y‖) :
    rayleighWalkCondMeasure n y =
      Measure.dirac fun _ : Fin n ↦
        ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact inv_mul_cancel₀ (by linarith)⟩ := by
  unfold rayleighWalkCondMeasure
  rw [dite_eq_right (by omega), dite_eq_left hy]

private lemma rayleighWalkCondMeasure_of_lt_norm {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < (n : ℝ)) :
    rayleighWalkCondMeasure n y =
      (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
          (Measure.pi fun _ : Fin (n - 2) ↦
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))).withDensity
        fun ux ↦ ENNReal.ofReal
          ((rayleighWalkDensity n ‖y‖)⁻¹ *
            twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))))).map
        fun ux ↦
          finTwoAdd n
            (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1)
            ux.2 := by
  unfold rayleighWalkCondMeasure
  rw [dite_eq_right (by omega), dite_eq_right (not_le.mpr hy)]

/-! ### Section 2: Uniform integrability, continuity of the numerator, and Fubini identity -/

private lemma setLIntegral_tail_twoStepDensity_lt_le {n : ℕ} (hn : 3 ≤ n)
    (y : EuclideanSpace ℝ (Fin 3)) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ∫⁻ ux in {ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) |
        ‖y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))‖ < δ},
      ENNReal.ofReal
        (twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))))
      ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (Measure.pi fun _ : Fin (n - 2) ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) ≤
      ENNReal.ofReal (δ / (2 * Real.pi)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μ_tail : Measure (Fin (n - 2) → S) := Measure.pi fun _ : Fin (n - 2) ↦ σ
  let g_tail : (Fin (n - 2) → S) → ℝ≥0∞ := fun x ↦
    {x' : Fin (n - 2) → S | ‖y - ∑ j : Fin (n - 2), (x' j : E)‖ < δ}.indicator
      (fun x' ↦ ENNReal.ofReal (twoStepDensity (y - ∑ j : Fin (n - 2), (x' j : E)))) x
  have hg_tail_meas : Measurable g_tail := by
    have hsum_cont : Continuous fun x : Fin (n - 2) → S ↦ y - ∑ j : Fin (n - 2), (x j : E) := by
      fun_prop
    exact (measurable_twoStepDensity.comp hsum_cont.measurable).ennreal_ofReal.indicator
      (isOpen_lt hsum_cont.norm continuous_const).measurableSet
  have hprod_eq :
      ∫⁻ ux in {ux : S × (Fin (n - 2) → S) | ‖y - ∑ j, (ux.2 j : E)‖ < δ},
          ENNReal.ofReal (twoStepDensity (y - ∑ j, (ux.2 j : E))) ∂(σ.prod μ_tail) =
        ∫⁻ x : Fin (n - 2) → S, g_tail x ∂μ_tail := by
    have hset_meas : MeasurableSet {ux : S × (Fin (n - 2) → S) | ‖y - ∑ j, (ux.2 j : E)‖ < δ} :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    rw [← lintegral_indicator hset_meas]
    have hind : (({ux : S × (Fin (n - 2) → S) | ‖y - ∑ j, (ux.2 j : E)‖ < δ}).indicator
        fun ux ↦ ENNReal.ofReal (twoStepDensity (y - ∑ j, (ux.2 j : E)))) =
        (g_tail ∘ Prod.snd) := by
      ext ⟨u, x⟩
      by_cases hx : ‖y - ∑ j, (x j : E)‖ < δ <;> simp [g_tail, hx]
    rw [hind, lintegral_prod _ (hg_tail_meas.comp measurable_snd).aemeasurable]
    simp
  rw [hprod_eq]
  have hsplit := measurePreserving_tailSplit hn
  have hl := lintegral_prod_symm
    (fun a : S × (Fin (n - 3) → S) ↦ g_tail (tailSplitEquiv n hn a))
    (hg_tail_meas.comp hsplit.measurable).aemeasurable
    (μ := σ) (ν := Measure.pi fun _ : Fin (n - 3) ↦ σ)
  rw [show ∫⁻ x, g_tail x ∂μ_tail =
      ∫⁻ a : S × (Fin (n - 3) → S), g_tail (tailSplitEquiv n hn a)
        ∂(σ.prod (Measure.pi fun _ : Fin (n - 3) ↦ σ)) from
      (hsplit.lintegral_comp hg_tail_meas).symm, hl]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (δ / (2 * Real.pi)))
    fun x_rest ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  let w : E := y - ∑ k : Fin (n - 3), (x_rest k : E)
  have hind_eq : (fun v : S ↦ g_tail (tailSplitEquiv n hn (v, x_rest))) =
      {v : S | ‖w - (v : E)‖ < δ}.indicator
        fun v : S ↦ ENNReal.ofReal (twoStepDensity (w - (v : E))) := by
    ext v
    have hsub : y - ∑ j : Fin (n - 2), (tailSplitEquiv n hn (v, x_rest) j : E) = w - (v : E) := by
      rw [tailSplit_sum hn v x_rest]; dsimp only [w]; abel
    by_cases hv : ‖w - (v : E)‖ < δ
    · have hv' : ‖y - ∑ j : Fin (n - 2), (tailSplitEquiv n hn (v, x_rest) j : E)‖ < δ :=
        hsub ▸ hv
      dsimp only [g_tail]
      rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv, hsub]
    · have hv' : ¬ ‖y - ∑ j : Fin (n - 2), (tailSplitEquiv n hn (v, x_rest) j : E)‖ < δ :=
        hsub ▸ hv
      dsimp only [g_tail]
      rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
  have hm_set : MeasurableSet {v : S | ‖w - (v : E)‖ < δ} :=
    (isOpen_lt (Continuous.norm (by fun_prop)) continuous_const).measurableSet
  change (∫⁻ v : S, g_tail (tailSplitEquiv n hn (v, x_rest)) ∂σ) ≤
    ENNReal.ofReal (δ / (2 * Real.pi))
  rw [hind_eq, lintegral_indicator hm_set
    (fun v : S ↦ ENNReal.ofReal (twoStepDensity (w - (v : E))))]
  exact setLIntegral_twoStepDensity_lt_le w hδ0 hδ

private lemma twoStepDensity_tail_integrable {n : ℕ} (hn : 3 ≤ n) (y : EuclideanSpace ℝ (Fin 3)) :
    Integrable
      (fun ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (Measure.pi fun _ : Fin (n - 2) ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μprod : Measure (S × (Fin (n - 2) → S)) := σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)
  let f : S × (Fin (n - 2) → S) → ℝ := fun ux ↦
    twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))
  have hf_meas : Measurable f :=
    measurable_twoStepDensity.comp (Continuous.measurable (by fun_prop))
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  let A : Set (S × (Fin (n - 2) → S)) :=
    {ux | ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < 1 / 2}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt (Continuous.norm (by fun_prop)) continuous_const).measurableSet
  have heq : ∀ ux, ‖f ux‖ₑ = ENNReal.ofReal (f ux) := fun ux ↦
    Real.eNorm_eq_ofReal (twoStepDensity_nonneg _)
  change ∫⁻ ux, ‖f ux‖ₑ ∂μprod < ⊤
  simp_rw [heq]
  rw [← lintegral_add_compl (fun ux ↦ ENNReal.ofReal (f ux)) hA_meas]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact (setLIntegral_tail_twoStepDensity_lt_le hn y (by norm_num) le_rfl).trans_lt
      ENNReal.ofReal_lt_top
  · refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal ((8 * Real.pi * (1 / 2))⁻¹))
        hA_meas.compl fun ux hux ↦ ?_).trans_lt ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [f]
      rw [twoStepDensity_def]
      dsimp only
      split_ifs
      · have hle : (1 / 2 : ℝ) ≤ ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ := by simpa [A] using hux
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hle (by positivity))
      · positivity
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private def condNumerator {n : ℕ}
    (F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) *
      F (finTwoAdd n
        (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1)
        ux.2)
    ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
      (Measure.pi fun _ : Fin (n - 2) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))

private lemma condNumerator_orthEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ}
    (hF_meas : Measurable F) (y : EuclideanSpace ℝ (Fin 3)) :
    condNumerator (fun x ↦ F (fun i ↦ ⟨Q (x i), map_sphere_mem Q (x i)⟩)) y =
      condNumerator F (Q y) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let φ : S × (Fin (n - 2) → S) → S × (Fin (n - 2) → S) :=
    fun ux ↦ (⟨Q ux.1, map_sphere_mem Q ux.1⟩, fun j ↦ ⟨Q (ux.2 j), map_sphere_mem Q (ux.2 j)⟩)
  have hmp1 : MeasurePreserving (fun u : S ↦ (⟨Q u, map_sphere_mem Q u⟩ : S)) σ σ :=
    ⟨Q.continuous.measurable.subtype_map fun x hx ↦ map_sphere_mem Q ⟨x, hx⟩,
      Q.map_uniformSphereMeasure⟩
  have hmp2 : MeasurePreserving (fun (x : Fin (n - 2) → S) j ↦ ⟨Q (x j), map_sphere_mem Q (x j)⟩)
      (Measure.pi fun _ : Fin (n - 2) ↦ σ) (Measure.pi fun _ : Fin (n - 2) ↦ σ) :=
    ⟨by fun_prop, by
      simpa using (map_pi_uniformSphereMeasure_orthEquiv (n - 2) Q)⟩
  have hmp : MeasurePreserving φ (σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ))
      (σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)) :=
    hmp1.prod hmp2
  unfold condNumerator
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable]
  · refine integral_congr_ae (Eventually.of_forall fun ux ↦ ?_)
    have hsum : Q y - ∑ j : Fin (n - 2), (Q (ux.2 j) : E) =
        Q (y - ∑ j : Fin (n - 2), (ux.2 j : E)) := by rw [← map_sum, ← map_sub]
    dsimp only [φ]
    rw [show ∑ j : Fin (n - 2), ((⟨Q (ux.2 j), map_sphere_mem Q (ux.2 j)⟩ : S) : E) =
        ∑ j : Fin (n - 2), Q (ux.2 j) from rfl, hsum]
    simp only [twoStepDensity_def, Q.norm_map]; congr 2; ext i : 1; dsimp only [finTwoAdd]
    split_ifs with hi
    · exact Subtype.ext (congrArg Subtype.val
        (twoStepCircleMap_orthEquiv Q (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1 ⟨i, hi⟩).symm)
    · rfl
  · have harg_meas : Measurable fun ux : S × (Fin (n - 2) → S) ↦ finTwoAdd n
        (twoStepCircleMap (Q y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2 :=
      (continuous_finTwoAdd n).measurable.comp <| (measurable_twoStepCircleMap_uncurry.comp
        ((Continuous.measurable (by fun_prop)).prodMk measurable_fst)).prodMk measurable_snd
    exact ((measurable_twoStepDensity.comp (Continuous.measurable (by fun_prop))).mul
      (hF_meas.comp harg_meas)).aestronglyMeasurable

private lemma integrable_condNumerator_arg {n : ℕ} (hn : 3 ≤ n)
    {F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ}
    (hF_cont : Continuous F) (y : EuclideanSpace ℝ (Fin 3)) :
    Integrable
      (fun ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) *
          F (finTwoAdd n
            (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1)
            ux.2))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
        (Measure.pi fun _ : Fin (n - 2) ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  obtain ⟨C, hC⟩ := (isCompact_univ.image hF_cont).isBounded.exists_norm_le
  have hC' : ∀ x : Fin n → S, ‖F x‖ ≤ C := fun x ↦ hC (F x) ⟨x, mem_univ x, rfl⟩
  have harg_meas : Measurable fun ux : S × (Fin (n - 2) → S) ↦
      finTwoAdd n (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2 :=
    (continuous_finTwoAdd n).measurable.comp <| (measurable_twoStepCircleMap_uncurry.comp
      ((Continuous.measurable (by fun_prop)).prodMk measurable_fst)).prodMk measurable_snd
  have hmeas : Measurable fun ux : S × (Fin (n - 2) → S) ↦
      twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) *
        F (finTwoAdd n (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2) :=
    (measurable_twoStepDensity.comp (Continuous.measurable (by fun_prop))).mul
      (hF_cont.measurable.comp harg_meas)
  let x₀ : Fin n → S := fun _ ↦ ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩
  have hC0 : 0 ≤ C := (norm_nonneg (F x₀)).trans (hC' x₀)
  refine ((twoStepDensity_tail_integrable hn y).const_mul C).mono hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ux ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (twoStepDensity_nonneg _), Real.norm_eq_abs (F _),
    Real.norm_of_nonneg (mul_nonneg hC0 (twoStepDensity_nonneg _)), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC' _) (twoStepDensity_nonneg _)

private lemma measure_sub_sum_sphere_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (w₀ : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : c ≠ 1) :
    (Measure.pi fun _ : Fin (n - 2) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      {x : Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖w₀ - ∑ j : Fin (n - 2), (x j : EuclideanSpace ℝ (Fin 3))‖ = c} = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let A : Set (Fin (n - 2) → S) := {x | ‖w₀ - ∑ j : Fin (n - 2), (x j : E)‖ = c}
  have hA_meas : MeasurableSet A :=
    (isClosed_eq (Continuous.norm (by fun_prop)) continuous_const).measurableSet
  have hsplit := measurePreserving_tailSplit hn
  rw [← hsplit.map_eq, Measure.map_apply hsplit.measurable hA_meas,
    Measure.prod_apply_symm (hsplit.measurable hA_meas),
    lintegral_eq_zero_iff (measurable_measure_prodMk_right (hsplit.measurable hA_meas))]
  refine Eventually.of_forall fun x_rest ↦ ?_
  let z₀ : E := w₀ - ∑ k : Fin (n - 3), (x_rest k : E)
  have hfiber :
      (Prod.mk · x_rest) ⁻¹' (tailSplitEquiv n hn ⁻¹' A) = {v : S | ‖z₀ - (v : E)‖ = c} := by
    ext v
    change ‖w₀ - ∑ j : Fin (n - 2), (tailSplitEquiv n hn (v, x_rest) j : E)‖ = c ↔
      ‖z₀ - (v : E)‖ = c
    rw [tailSplit_sum hn v x_rest, show w₀ - ((v : E) + ∑ k, (x_rest k : E)) = z₀ - (v : E) by
      dsimp only [z₀]; abel]
  change σ ((Prod.mk · x_rest) ⁻¹' (tailSplitEquiv n hn ⁻¹' A)) = 0
  rw [hfiber]
  exact measure_norm_sub_eq_zero_of_ne_one z₀ hc

private lemma continuous_condNumerator {n : ℕ} (hn : 3 ≤ n)
    {F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ} (hF_cont : Continuous F) :
    Continuous (condNumerator F) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μprod : Measure (S × (Fin (n - 2) → S)) := σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)
  obtain ⟨C, hC⟩ := (isCompact_univ.image hF_cont).isBounded.exists_norm_le
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC' : ∀ x : Fin n → S, ‖F x‖ ≤ M :=
    fun x ↦ (hC _ ⟨_, mem_univ _, rfl⟩).trans (le_max_left C 1)
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min (1 / 2) (Real.pi * ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_err : M * (δ / (2 * Real.pi)) ≤ ε / 4 := by
    calc M * (δ / (2 * Real.pi))
        ≤ M * ((Real.pi * ε / (2 * M)) / (2 * Real.pi)) := by gcongr; exact min_le_right _ _
      _ = ε / 4 := by field_simp [hM_pos.ne', Real.pi_ne_zero]; norm_num
  let χ : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * t / δ - 1))
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_bounds : ∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_zero : ∀ {t : ℝ}, t ≤ δ / 2 → χ t = 0 := fun {t} ht ↦ by
    have hle : 2 * t / δ - 1 ≤ 0 := by
      have h1 : 2 * t / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
      linarith
    dsimp only [χ]; rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hχ_one : ∀ {t : ℝ}, δ ≤ t → χ t = 1 := fun {t} ht ↦ by
    have h1 : 1 ≤ t / δ := (one_le_div hδ_pos).mpr ht
    have hge : 1 ≤ 2 * t / δ - 1 := by
      have h2 : 2 ≤ 2 * (t / δ) := by linarith
      rw [← mul_div_assoc] at h2
      linarith
    dsimp only [χ]; rw [min_eq_left hge, max_eq_right zero_le_one]
  let G_full : E → S × (Fin (n - 2) → S) → ℝ := fun y ux ↦
    twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) *
      F (finTwoAdd n (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2)
  let G_cut : E → S × (Fin (n - 2) → S) → ℝ := fun y ux ↦
    χ ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ * G_full y ux
  have hG_cut_meas : ∀ y : E, Measurable (G_cut y) := fun y ↦ by
    have hz : Measurable fun ux : S × (Fin (n - 2) → S) ↦
        y - ∑ j : Fin (n - 2), (ux.2 j : E) := Continuous.measurable (by fun_prop)
    have harg : Measurable fun ux : S × (Fin (n - 2) → S) ↦
        finTwoAdd n (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2 :=
      (continuous_finTwoAdd n).measurable.comp <|
        (measurable_twoStepCircleMap_uncurry.comp (hz.prodMk measurable_fst)).prodMk measurable_snd
    exact (hχ_cont.measurable.comp (measurable_norm.comp hz)).mul
      ((measurable_twoStepDensity.comp hz).mul (hF_cont.measurable.comp harg))
  let Bnd : ℝ := (8 * Real.pi * (δ / 2))⁻¹ * M
  have hG_cut_bound : ∀ y : E, ∀ᵐ ux ∂μprod, ‖G_cut y ux‖ ≤ Bnd := fun y ↦
    Eventually.of_forall fun ux ↦ by
      set z : E := y - ∑ j : Fin (n - 2), (ux.2 j : E)
      dsimp only [G_cut, G_full]
      by_cases hz : ‖z‖ ≤ δ / 2
      · rw [hχ_zero hz, zero_mul, norm_zero]; dsimp only [Bnd]; positivity
      · push Not at hz
        have hχ1 : |χ ‖z‖| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_bounds ‖z‖).1], (hχ_bounds ‖z‖).2⟩
        have hρ_le : |twoStepDensity z| ≤ (8 * Real.pi * (δ / 2))⁻¹ := by
          rw [abs_of_nonneg (twoStepDensity_nonneg z), twoStepDensity_def]
          dsimp only
          split_ifs
          · exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hz.le (by positivity))
          · positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |χ ‖z‖| * (|twoStepDensity z| * |F _|)
            ≤ 1 * ((8 * Real.pi * (δ / 2))⁻¹ * M) :=
              mul_le_mul hχ1 (mul_le_mul hρ_le (hC' _) (abs_nonneg _) (by positivity))
                (by positivity) zero_le_one
          _ = Bnd := one_mul _
  have hG_cut_cont : ∀ᵐ ux ∂μprod, ContinuousAt (fun y : E ↦ G_cut y ux) y₀ := by
    let bad0 : Set (S × (Fin (n - 2) → S)) := {ux | ‖y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)‖ = 0}
    let bad2 : Set (S × (Fin (n - 2) → S)) := {ux | ‖y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)‖ = 2}
    let badU : Set (S × (Fin (n - 2) → S)) :=
      {ux | ¬ 0 < ‖twoStepOrthVec (y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖}
    have hbad_c : ∀ c : ℝ, c ≠ 1 →
        μprod {ux : S × (Fin (n - 2) → S) | ‖y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)‖ = c} = 0 := by
      intro c hc
      have hm : MeasurableSet
          {ux : S × (Fin (n - 2) → S) | ‖y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)‖ = c} :=
        (isClosed_eq (Continuous.norm (by fun_prop)) continuous_const).measurableSet
      rw [Measure.prod_apply hm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)]
      exact Eventually.of_forall fun _ ↦ measure_sub_sum_sphere_eq_zero hn y₀ hc
    have hbad0 : μprod bad0 = 0 := hbad_c 0 (by norm_num)
    have hbad2 : μprod bad2 = 0 := hbad_c 2 (by norm_num)
    have hbadU_diff : μprod (badU \ bad0) = 0 := by
      have h1 : Measurable fun ux : S × (Fin (n - 2) → S) ↦
          ‖twoStepOrthVec (y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖ :=
        measurable_norm.comp <| measurable_twoStepOrthVec_uncurry.comp <|
          (Continuous.measurable (by fun_prop)).prodMk measurable_fst
      have hmU : MeasurableSet badU := (measurableSet_lt measurable_const h1).compl
      have hm0 : MeasurableSet bad0 :=
        (isClosed_eq (Continuous.norm (by fun_prop)) continuous_const).measurableSet
      rw [Measure.prod_apply_symm (hmU.diff hm0),
        lintegral_eq_zero_iff (measurable_measure_prodMk_right (hmU.diff hm0))]
      refine Eventually.of_forall fun ux2 ↦ ?_
      set z₀ : E := y₀ - ∑ j : Fin (n - 2), (ux2 j : E)
      by_cases hz₀ : z₀ = 0
      · have hemp : (fun u : S ↦ (u, ux2)) ⁻¹' (badU \ bad0) = ∅ := by
          ext u; simp [bad0, z₀, hz₀]
        change σ ((fun u : S ↦ (u, ux2)) ⁻¹' (badU \ bad0)) = 0
        rw [hemp, measure_empty]
      · exact measure_mono_null (fun u hu ↦ hu.1) (measure_orthProj_eq_zero hz₀)
    have hgood : ∀ᵐ ux ∂μprod, ux ∉ bad0 ∧ ux ∉ bad2 ∧ ux ∉ badU \ bad0 :=
      (ae_iff.mpr (by simpa using hbad0)).and
        ((ae_iff.mpr (by simpa using hbad2)).and
          (ae_iff.mpr (by convert hbadU_diff using 2; ext ux; simp)))
    refine hgood.mono fun ux ⟨h0, h2, hU⟩ ↦ ?_
    have hz₀_pos : 0 < ‖y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)‖ :=
      norm_pos_iff.mpr (fun h ↦ h0 (by simp [bad0, h]))
    have hz₀_ne2 : ‖y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)‖ ≠ 2 := h2
    have hU_pos : 0 < ‖twoStepOrthVec (y₀ - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖ := by
      by_contra h
      exact hU ⟨h, h0⟩
    have hz_cont : ContinuousAt (fun y : E ↦ y - ∑ j : Fin (n - 2), (ux.2 j : E)) y₀ :=
      continuousAt_id.sub continuousAt_const
    have hχ_at : ContinuousAt (fun y : E ↦ χ ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖) y₀ :=
      (hχ_cont.comp continuous_norm).continuousAt.comp hz_cont
    have hρ_at : ContinuousAt
        (fun y : E ↦ twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) y₀ :=
      (continuousAt_twoStepDensity hz₀_pos hz₀_ne2).comp (f := fun y : E ↦ y - ∑ j, (ux.2 j : E))
        hz_cont
    rcases lt_or_gt_of_ne hz₀_ne2 with hlt2 | hgt2
    · have hmap_at : ContinuousAt
          (fun y : E ↦ twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) y₀ :=
        (continuousAt_twoStepCircleMap ⟨hz₀_pos, hlt2⟩ hU_pos).comp
          (f := fun y : E ↦ y - ∑ j, (ux.2 j : E)) hz_cont
      have hfin_at : ContinuousAt
          (fun y : E ↦ finTwoAdd n
            (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2) y₀ :=
        ((continuous_finTwoAdd n).continuousAt).comp
          (f := fun y : E ↦ (twoStepCircleMap (y - ∑ j, (ux.2 j : E)) ux.1, ux.2))
          (hmap_at.prodMk continuousAt_const)
      exact hχ_at.mul (hρ_at.mul (hF_cont.continuousAt.comp hfin_at))
    · have hopen : {y : E | 2 < ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖} ∈ 𝓝 y₀ :=
        hz_cont.norm.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt2)
      refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.Eventually.mono hopen fun y hy ↦ ?_)
      have hnot : ¬ (0 < ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ ∧
          ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < 2) := fun h ↦ absurd h.2 (not_lt.mpr hy.le)
      have hρ0 : twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) = 0 := by
        rw [twoStepDensity_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      simp [G_cut, G_full, hρ0]
  have hcut_tendsto :
      Tendsto (fun y : E ↦ ∫ ux, G_cut y ux ∂μprod) (𝓝 y₀) (𝓝 (∫ ux, G_cut y₀ ux ∂μprod)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bnd)
      (Eventually.of_forall fun y ↦ (hG_cut_meas y).aestronglyMeasurable)
      (Eventually.of_forall hG_cut_bound) (integrable_const Bnd) hG_cut_cont
  have htail_bound : ∀ y : E, |condNumerator F y - ∫ ux, G_cut y ux ∂μprod| ≤ ε / 4 := fun y ↦ by
    have hint_full := integrable_condNumerator_arg hn hF_cont y
    have hint_cut : Integrable (G_cut y) μprod :=
      Integrable.of_bound (hG_cut_meas y).aestronglyMeasurable Bnd (hG_cut_bound y)
    change |∫ ux, G_full y ux ∂μprod - ∫ ux, G_cut y ux ∂μprod| ≤ ε / 4
    rw [← integral_sub hint_full hint_cut]
    let A : Set (S × (Fin (n - 2) → S)) := {ux | ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < δ}
    have hA_meas : MeasurableSet A :=
      (isOpen_lt (Continuous.norm (by fun_prop)) continuous_const).measurableSet
    have h_diff_le : ∀ ux : S × (Fin (n - 2) → S),
        ‖G_full y ux - G_cut y ux‖ ≤
          A.indicator (fun ux ↦ M * twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) ux := by
      intro ux
      set z : E := y - ∑ j : Fin (n - 2), (ux.2 j : E)
      have hsub_eq : G_full y ux - G_cut y ux = (1 - χ ‖z‖) * G_full y ux := by
        dsimp only [G_cut]; ring
      by_cases hz : ‖z‖ < δ
      · rw [Set.indicator_of_mem hz, hsub_eq, Real.norm_eq_abs, abs_mul, abs_mul]
        have h1_le : |1 - χ ‖z‖| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (hχ_bounds ‖z‖).2)]; linarith [(hχ_bounds ‖z‖).1]
        have hρ_nn : 0 ≤ twoStepDensity z := twoStepDensity_nonneg z
        calc |1 - χ ‖z‖| * (|twoStepDensity z| * |F _|)
            ≤ 1 * (twoStepDensity z * M) := by
              rw [abs_of_nonneg hρ_nn]
              exact mul_le_mul h1_le (mul_le_mul_of_nonneg_left (hC' _) hρ_nn)
                (by positivity) zero_le_one
          _ = M * twoStepDensity z := by ring
      · rw [Set.indicator_of_notMem hz, hsub_eq, hχ_one (not_lt.mp hz), sub_self, zero_mul,
          norm_zero]
    have h_dom_int : Integrable
        (A.indicator fun ux ↦ M * twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) μprod :=
      ((twoStepDensity_tail_integrable hn y).const_mul M).indicator hA_meas
    calc |∫ ux, G_full y ux - G_cut y ux ∂μprod|
        ≤ ∫ ux, ‖G_full y ux - G_cut y ux‖ ∂μprod := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ ux, A.indicator
            (fun ux ↦ M * twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) ux ∂μprod :=
          integral_mono (hint_full.sub hint_cut).norm h_dom_int h_diff_le
      _ = M * ∫ ux in A, twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ∂μprod := by
          rw [integral_indicator hA_meas, integral_const_mul]
      _ ≤ M * (δ / (2 * Real.pi)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
          refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
          rw [ofReal_integral_eq_lintegral_ofReal (twoStepDensity_tail_integrable hn y).integrableOn
            (Eventually.of_forall fun _ ↦ twoStepDensity_nonneg _)]
          exact setLIntegral_tail_twoStepDensity_lt_le hn y hδ_pos hδ_le
      _ ≤ ε / 4 := hδ_err
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcut_tendsto (ε / 4) (by positivity))
  refine ⟨ρ, hρ_pos, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h2 : |∫ ux, G_cut y ux ∂μprod - ∫ ux, G_cut y₀ ux ∂μprod| < ε / 4 := by
    simpa [Real.dist_eq] using hρ hy
  have hsplit : condNumerator F y - condNumerator F y₀ =
      (condNumerator F y - ∫ ux, G_cut y ux ∂μprod) +
        (∫ ux, G_cut y ux ∂μprod - ∫ ux, G_cut y₀ ux ∂μprod) -
        (condNumerator F y₀ - ∫ ux, G_cut y₀ ux ∂μprod) := by ring
  have htri : |condNumerator F y - condNumerator F y₀| ≤
      |condNumerator F y - ∫ ux, G_cut y ux ∂μprod| +
        |∫ ux, G_cut y ux ∂μprod - ∫ ux, G_cut y₀ ux ∂μprod| +
        |condNumerator F y₀ - ∫ ux, G_cut y₀ ux ∂μprod| := by
    rw [hsplit]
    have h4 := abs_sub
      ((condNumerator F y - ∫ ux, G_cut y ux ∂μprod) +
        (∫ ux, G_cut y ux ∂μprod - ∫ ux, G_cut y₀ ux ∂μprod))
      (condNumerator F y₀ - ∫ ux, G_cut y₀ ux ∂μprod)
    exact h4.trans (add_le_add_left (abs_add_le _ _) _)
  linarith [htail_bound y, htail_bound y₀, h2, htri]

private lemma lintegral_twoStepDensity_volume :
    ∫⁻ z : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (twoStepDensity z) ∂volume = 1 := by
  have hwd : (fun z : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (twoStepDensity z)) =
      fun z ↦ ENNReal.ofReal (if 0 < ‖z‖ ∧ ‖z‖ < 2 then (8 * Real.pi * ‖z‖)⁻¹ else 0) := by
    ext z; rw [twoStepDensity_def]
  have hprob : (volume.withDensity fun z ↦ ENNReal.ofReal (twoStepDensity z)) Set.univ = 1 := by
    rw [hwd, ← uniformSphereSumMeasure_two_eq_withDensity, measure_univ]
  rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob

private lemma integral_condNumerator_eq {n : ℕ} (hn : 3 ≤ n)
    {F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ} (hF_cont : Continuous F) :
    ∫ y : EuclideanSpace ℝ (Fin 3), condNumerator F y ∂volume =
      ∫ x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, F x
        ∂Measure.pi fun _ : Fin n ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μ_tail : Measure (Fin (n - 2) → S) := Measure.pi fun _ : Fin (n - 2) ↦ σ
  let μprod : Measure (S × (Fin (n - 2) → S)) := σ.prod μ_tail
  obtain ⟨C, hC⟩ := (isCompact_univ.image hF_cont).isBounded.exists_norm_le
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC' : ∀ x : Fin n → S, ‖F x‖ ≤ M :=
    fun x ↦ (hC _ ⟨_, mem_univ _, rfl⟩).trans (le_max_left C 1)
  let G : E × (S × (Fin (n - 2) → S)) → ℝ := fun p ↦
    twoStepDensity (p.1 - ∑ j : Fin (n - 2), (p.2.2 j : E)) *
      F (finTwoAdd n
        (twoStepCircleMap (p.1 - ∑ j : Fin (n - 2), (p.2.2 j : E)) p.2.1) p.2.2)
  have hG_meas : Measurable G := by
    have hz : Measurable fun p : E × (S × (Fin (n - 2) → S)) ↦
        p.1 - ∑ j : Fin (n - 2), (p.2.2 j : E) := Continuous.measurable (by fun_prop)
    have harg : Measurable fun p : E × (S × (Fin (n - 2) → S)) ↦
        finTwoAdd n (twoStepCircleMap (p.1 - ∑ j : Fin (n - 2), (p.2.2 j : E)) p.2.1) p.2.2 :=
      (continuous_finTwoAdd n).measurable.comp <|
        (measurable_twoStepCircleMap_uncurry.comp
          (hz.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd)
    exact (measurable_twoStepDensity.comp hz).mul (hF_cont.measurable.comp harg)
  have hG_int : Integrable G ((volume : Measure E).prod μprod) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hbound : ∀ p : E × (S × (Fin (n - 2) → S)),
        ‖G p‖ₑ ≤ ENNReal.ofReal M *
          ENNReal.ofReal (twoStepDensity (p.1 - ∑ j : Fin (n - 2), (p.2.2 j : E))) := fun p ↦ by
      rw [← ENNReal.ofReal_mul hM_pos.le, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (twoStepDensity_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc twoStepDensity (p.1 - ∑ j, (p.2.2 j : E)) * |F _|
          ≤ twoStepDensity (p.1 - ∑ j, (p.2.2 j : E)) * M :=
            mul_le_mul_of_nonneg_left (hC' _) (twoStepDensity_nonneg _)
        _ = M * twoStepDensity (p.1 - ∑ j, (p.2.2 j : E)) := mul_comm _ _
    refine (lintegral_mono hbound).trans_lt ?_
    have h_meas_rhs : Measurable fun p : E × (S × (Fin (n - 2) → S)) ↦
        ENNReal.ofReal M *
          ENNReal.ofReal (twoStepDensity (p.1 - ∑ j : Fin (n - 2), (p.2.2 j : E))) :=
      measurable_const.mul
        ((measurable_twoStepDensity.comp (Continuous.measurable (by fun_prop))).ennreal_ofReal)
    rw [lintegral_prod_symm _ h_meas_rhs.aemeasurable]
    have h_inner : ∀ ux : S × (Fin (n - 2) → S),
        ∫⁻ y : E, ENNReal.ofReal M *
            ENNReal.ofReal (twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) ∂volume =
          ENNReal.ofReal M := fun ux ↦ by
      have hm_dens : Measurable fun y : E ↦
          ENNReal.ofReal (twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) :=
        (measurable_twoStepDensity.comp (Continuous.measurable (by fun_prop))).ennreal_ofReal
      rw [lintegral_const_mul _ hm_dens,
        lintegral_sub_right_eq_self (fun z : E ↦ ENNReal.ofReal (twoStepDensity z))
          (∑ j : Fin (n - 2), (ux.2 j : E)),
        lintegral_twoStepDensity_volume, mul_one]
    simp_rw [h_inner, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  let H : S × (Fin (n - 2) → S) → E → ℝ := fun ux z ↦
    twoStepDensity z * F (finTwoAdd n (twoStepCircleMap z ux.1) ux.2)
  have hH_meas : Measurable (fun q : (S × (Fin (n - 2) → S)) × E ↦ H q.1 q.2) := by
    have hz_arg : Measurable fun q : (S × (Fin (n - 2) → S)) × E ↦
        finTwoAdd n (twoStepCircleMap q.2 q.1.1) q.1.2 :=
      (continuous_finTwoAdd n).measurable.comp <|
        (measurable_twoStepCircleMap_uncurry.comp
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)
    exact (measurable_twoStepDensity.comp measurable_snd).mul (hF_cont.measurable.comp hz_arg)
  have hH_bound : ∀ u : S, ∀ x_tail : Fin (n - 2) → S, ∀ z : E,
      ‖H (u, x_tail) z‖ₑ ≤ ENNReal.ofReal M * ENNReal.ofReal (twoStepDensity z) :=
    fun u x_tail z ↦ by
      rw [← ENNReal.ofReal_mul hM_pos.le, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (twoStepDensity_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc twoStepDensity z * |F _|
          ≤ twoStepDensity z * M := mul_le_mul_of_nonneg_left (hC' _) (twoStepDensity_nonneg _)
        _ = M * twoStepDensity z := mul_comm _ _
  have hH_int_prod : Integrable (fun q : (S × (Fin (n - 2) → S)) × E ↦ H q.1 q.2)
      (μprod.prod (volume : Measure E)) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (lintegral_mono fun q : (S × (Fin (n - 2) → S)) × E ↦
      hH_bound q.1.1 q.1.2 q.2).trans_lt ?_
    rw [lintegral_prod_mul (f := fun _ : S × (Fin (n - 2) → S) ↦ ENNReal.ofReal M)
        (g := fun z : E ↦ ENNReal.ofReal (twoStepDensity z))
        measurable_const.aemeasurable measurable_twoStepDensity.ennreal_ofReal.aemeasurable,
      lintegral_const, measure_univ, mul_one, lintegral_twoStepDensity_volume, mul_one]
    exact ENNReal.ofReal_lt_top
  have hH_int_swap : ∀ x_tail : Fin (n - 2) → S,
      Integrable (fun q : S × E ↦ H (q.1, x_tail) q.2) (σ.prod (volume : Measure E)) :=
    fun x_tail ↦ by
      refine ⟨(hH_meas.comp ((measurable_fst.prodMk measurable_const).prodMk
        measurable_snd)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      refine (lintegral_mono fun q : S × E ↦ hH_bound q.1 x_tail q.2).trans_lt ?_
      rw [lintegral_prod_mul (f := fun _ : S ↦ ENNReal.ofReal M)
          (g := fun z : E ↦ ENNReal.ofReal (twoStepDensity z))
          measurable_const.aemeasurable measurable_twoStepDensity.ennreal_ofReal.aemeasurable,
        lintegral_const, measure_univ, mul_one, lintegral_twoStepDensity_volume, mul_one]
      exact ENNReal.ofReal_lt_top
  calc ∫ y : E, condNumerator F y ∂volume
      = ∫ y : E, ∫ ux : S × (Fin (n - 2) → S), G (y, ux) ∂μprod ∂volume := rfl
    _ = ∫ p : E × (S × (Fin (n - 2) → S)), G p ∂((volume : Measure E).prod μprod) :=
        (integral_prod G hG_int).symm
    _ = ∫ ux : S × (Fin (n - 2) → S), ∫ y : E, G (y, ux) ∂volume ∂μprod :=
        integral_prod_symm G hG_int
    _ = ∫ ux : S × (Fin (n - 2) → S), ∫ z : E, H ux z ∂volume ∂μprod := by
        refine integral_congr_ae (Eventually.of_forall fun ux ↦ ?_)
        exact integral_sub_right_eq_self (H ux) (∑ j : Fin (n - 2), (ux.2 j : E))
    _ = ∫ x_tail : Fin (n - 2) → S, ∫ u : S, ∫ z : E, H (u, x_tail) z ∂volume ∂σ ∂μ_tail :=
        integral_prod_symm (fun ux ↦ ∫ z : E, H ux z ∂volume)
          hH_int_prod.integral_prod_left
    _ = ∫ x_tail : Fin (n - 2) → S, ∫ z : E, ∫ u : S, H (u, x_tail) z ∂σ ∂volume ∂μ_tail := by
        refine integral_congr_ae (Eventually.of_forall fun x_tail ↦ ?_)
        exact integral_integral_swap (hH_int_swap x_tail)
    _ = ∫ x_tail : Fin (n - 2) → S, ∫ z : E, twoStepDensity z *
          (∫ u : S, F (finTwoAdd n (twoStepCircleMap z u) x_tail) ∂σ) ∂volume ∂μ_tail := by
        refine integral_congr_ae (Eventually.of_forall fun x_tail ↦
          integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
        exact integral_const_mul _ _
    _ = ∫ x_tail : Fin (n - 2) → S, ∫ ab : Fin 2 → S, F (finTwoAdd n ab x_tail)
          ∂(Measure.pi fun _ : Fin 2 ↦ σ) ∂μ_tail := by
        refine integral_congr_ae (Eventually.of_forall fun x_tail ↦ ?_)
        exact integral_twoStepDensity_twoStepCircleMap
          (hF_cont.comp ((continuous_finTwoAdd n).comp (continuous_id.prodMk continuous_const)))
    _ = ∫ p : (Fin 2 → S) × (Fin (n - 2) → S), F (finTwoAdd n p.1 p.2)
          ∂((Measure.pi fun _ : Fin 2 ↦ σ).prod μ_tail) := by
        symm
        refine integral_prod_symm
          (fun p : (Fin 2 → S) × (Fin (n - 2) → S) ↦ F (finTwoAdd n p.1 p.2))
          (Integrable.of_bound
            ((hF_cont.comp (continuous_finTwoAdd n)).measurable.aestronglyMeasurable) M
            (Eventually.of_forall fun p ↦ hC' _))
    _ = ∫ x : Fin n → S, F x ∂Measure.pi fun _ : Fin n ↦ σ := by
        rw [← (measurePreserving_finTwoAdd hn).map_eq,
          integral_map (continuous_finTwoAdd n).measurable.aemeasurable
            hF_cont.aestronglyMeasurable]

private lemma measurable_finTwoAdd_twoStepCircleMap (n : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    Measurable
      (fun ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        finTwoAdd n
          (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1)
          ux.2) :=
  (continuous_finTwoAdd n).measurable.comp <|
    (measurable_twoStepCircleMap_uncurry.comp
      ((Continuous.measurable (by fun_prop)).prodMk measurable_fst)).prodMk measurable_snd

private lemma measure_twoStep_bad_eq_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin 3)) :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
      (Measure.pi fun _ : Fin (n - 2) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
      {ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) |
        (0 < ‖y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))‖ ∧
            ‖y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))‖ < 2) ∧
          ¬ 0 < ‖twoStepOrthVec
            (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1‖} = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μprod : Measure (S × (Fin (n - 2) → S)) := σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)
  let bad : Set (S × (Fin (n - 2) → S)) := {ux |
    (0 < ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ ∧
        ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < 2) ∧
      ¬ 0 < ‖twoStepOrthVec (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖}
  have hbad_meas : MeasurableSet bad := by
    have hm1 : MeasurableSet {ux : S × (Fin (n - 2) → S) |
        0 < ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ ∧
          ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < 2} :=
      ((isOpen_lt continuous_const (Continuous.norm (by fun_prop))).inter
        (isOpen_lt (Continuous.norm (by fun_prop)) continuous_const)).measurableSet
    have hm2 : MeasurableSet {ux : S × (Fin (n - 2) → S) |
        ¬ 0 < ‖twoStepOrthVec (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖} :=
      (measurableSet_lt measurable_const (measurable_norm.comp
        (measurable_twoStepOrthVec_uncurry.comp
          ((Continuous.measurable (by fun_prop)).prodMk measurable_fst)))).compl
    exact hm1.inter hm2
  change μprod bad = 0
  rw [Measure.prod_apply_symm hbad_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad_meas)]
  refine Eventually.of_forall fun x_tail ↦ ?_
  set w : E := y - ∑ j : Fin (n - 2), (x_tail j : E)
  by_cases hw : 0 < ‖w‖ ∧ ‖w‖ < 2
  · exact measure_mono_null (fun u hu ↦ hu.2) (measure_orthProj_eq_zero (norm_pos_iff.mp hw.1))
  · have hemp : (fun u : S ↦ (u, x_tail)) ⁻¹' bad = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hw h.1
    change σ ((fun u : S ↦ (u, x_tail)) ⁻¹' bad) = 0
    rw [hemp, measure_empty]

private lemma condNumerator_const_one {n : ℕ} (hn : 3 ≤ n) (y : EuclideanSpace ℝ (Fin 3)) :
    condNumerator (n := n) (fun _ ↦ 1) y = rayleighWalkDensity n ‖y‖ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μprod := σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)
  let h₁ : E → ℝ := condNumerator (n := n) (fun _ ↦ 1)
  let h₂ : E → ℝ := fun z ↦ rayleighWalkDensity n ‖z‖
  have hh₁_cont : Continuous h₁ := continuous_condNumerator hn continuous_const
  have hh₂_cont : Continuous h₂ := (continuous_rayleighWalkDensity hn).comp continuous_norm
  have hdiff_int : ∀ g : C_c(E, ℝ), ∫ z : E, g z * (h₁ z - h₂ z) ∂volume = 0 := by
    intro g
    let F : (Fin n → S) → ℝ := fun x ↦ g (∑ i : Fin n, (x i : E))
    have hF_cont : Continuous F := g.continuous.comp (by fun_prop)
    have h_lhs_pt : ∀ z : E, condNumerator F z = g z * h₁ z := fun z ↦ by
      dsimp only [h₁]; unfold condNumerator
      rw [← integral_const_mul (g z)]
      have hgood : ∀ᵐ ux ∂μprod, ¬ ((0 < ‖z - ∑ j : Fin (n - 2), (ux.2 j : E)‖ ∧
            ‖z - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < 2) ∧
          ¬ 0 < ‖twoStepOrthVec (z - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖) :=
        ae_iff.mpr (by simpa only [not_not] using measure_twoStep_bad_eq_zero (n := n) z)
      refine integral_congr_ae (hgood.mono fun ux hux ↦ ?_)
      set w : E := z - ∑ j : Fin (n - 2), (ux.2 j : E)
      by_cases hw : 0 < ‖w‖ ∧ ‖w‖ < 2
      · have horth : 0 < ‖twoStepOrthVec w ux.1‖ := by by_contra h; exact hux ⟨hw, h⟩
        have hsum : ∑ i : Fin n, (finTwoAdd n (twoStepCircleMap w ux.1) ux.2 i : E) = z := by
          rw [finTwoAdd_sum hn, twoStepCircleMap_sum hw horth]; dsimp only [w]; abel
        dsimp only [F]; rw [hsum]; ring
      · have hρ0 : twoStepDensity w = 0 := by
          rw [twoStepDensity_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hw
        dsimp only; rw [show twoStepDensity (z - ∑ j : Fin (n - 2), (ux.2 j : E)) = 0 from hρ0]
        ring
    have h_eq1 := integral_condNumerator_eq hn hF_cont
    simp_rw [h_lhs_pt] at h_eq1
    have h_eq2 : ∫ x : Fin n → S, F x ∂(Measure.pi fun _ : Fin n ↦ σ) =
        ∫ z : E, g z * h₂ z ∂volume := by
      have hmeas_sum : Measurable (fun x : Fin n → S ↦ ∑ i, (x i : E)) := by fun_prop
      have hm := integral_map (μ := Measure.pi fun _ : Fin n ↦ σ)
        hmeas_sum.aemeasurable (f := (g : E → ℝ)) (by fun_prop)
      rw [← uniformSphereSumMeasure_def n, uniformSphereSumMeasure_eq_withDensity hn] at hm
      dsimp only [F]
      rw [← hm, integral_withDensity_eq_integral_toReal_smul
        hh₂_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [h₂]
      rw [ENNReal.toReal_ofReal (rayleighWalkDensity_nonneg hn (norm_nonneg z)), smul_eq_mul,
        mul_comm]
    have h_int1 : Integrable (fun z : E ↦ g z * h₁ z) volume :=
      (g.continuous.mul hh₁_cont).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
    have h_int2 : Integrable (fun z : E ↦ g z * h₂ z) volume :=
      (g.continuous.mul hh₂_cont).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
    rw [show (fun z : E ↦ g z * (h₁ z - h₂ z)) = fun z ↦ g z * h₁ z - g z * h₂ z by ext z; ring,
      integral_sub h_int1 h_int2, h_eq1, h_eq2, sub_self]
  let φ : E → ℝ := fun z ↦ h₁ z - h₂ z
  have hφ_cont : Continuous φ := hh₁_cont.sub hh₂_cont
  by_contra hne
  have hφ_ne : φ y ≠ 0 := sub_ne_zero.mpr hne
  let s : ℝ := if 0 < φ y then 1 else -1
  have hsφ_pos : 0 < s * φ y := by
    by_cases hpos : 0 < φ y
    · simp [s, hpos]
    · simpa [s, hpos] using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hφ_ne)
  have hcont_at : ContinuousAt (fun z : E ↦ s * φ z) y :=
    (continuous_const.mul hφ_cont).continuousAt
  obtain ⟨r2, hr2_pos, hr2⟩ :=
    Metric.continuousAt_iff.mp hcont_at (s * φ y / 2) (half_pos hsφ_pos)
  let r : ℝ := r2 / 2
  have hr_pos : 0 < r := half_pos hr2_pos
  let g_raw : E → ℝ := fun z ↦ max 0 (1 - dist z y / r)
  have hg_supp : Function.support g_raw ⊆ Metric.closedBall y r := fun z hz ↦ by
    by_contra hnot
    exact hz (max_eq_left (sub_nonpos.mpr
      ((one_le_div hr_pos).mpr (not_le.mp (by simpa [Metric.mem_closedBall] using hnot)).le)))
  let g : C_c(E, ℝ) :=
    ⟨⟨g_raw, by fun_prop⟩,
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r) hg_supp⟩
  have h_zero : ∫ z : E, g z * (s * φ z) ∂volume = 0 := by
    rw [show (fun z : E ↦ g z * (s * φ z)) = fun z ↦ s * (g z * φ z) by ext z; ring,
      integral_const_mul, hdiff_int g, mul_zero]
  let c : ℝ := (1 / 2 : ℝ) * (s * φ y / 2)
  have hc_pos : 0 < c := by positivity
  have h_lb : ∀ z : E, (Metric.ball y (r / 2)).indicator (fun _ ↦ c) z ≤ g z * (s * φ z) := by
    intro z
    by_cases hcb : z ∈ Metric.closedBall y r
    · have hdist : dist z y < r2 :=
        (Metric.mem_closedBall.mp hcb).trans_lt (by dsimp only [r]; linarith)
      have hphi_lb : s * φ y / 2 ≤ s * φ z := by
        have ha := (abs_lt.mp (by simpa [Real.dist_eq] using hr2 hdist)).1; linarith
      have hg_nn : 0 ≤ g z := le_max_left _ _
      by_cases hball : z ∈ Metric.ball y (r / 2)
      · rw [Set.indicator_of_mem hball]
        have hdiv : dist z y / r < 1 / 2 :=
          (div_lt_div_iff₀ hr_pos zero_lt_two).mpr (by linarith [Metric.mem_ball.mp hball])
        exact mul_le_mul ((by linarith : (1 / 2 : ℝ) ≤ 1 - dist z y / r).trans (le_max_right _ _))
          hphi_lb (by positivity) hg_nn
      · rw [Set.indicator_of_notMem hball]; exact mul_nonneg hg_nn (by linarith)
    · have hb0 : z ∉ Metric.ball y (r / 2) := fun hb ↦
        hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
      rw [Set.indicator_of_notMem hb0,
        show g z = 0 from Function.notMem_support.mp fun h ↦ hcb (hg_supp h), zero_mul]
  have hint_lhs : Integrable ((Metric.ball y (r / 2)).indicator fun _ ↦ c) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      isOpen_ball.measurableSet
  have hint_rhs : Integrable (fun z : E ↦ g z * (s * φ z)) volume :=
    (g.continuous.mul (continuous_const.mul hφ_cont)).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_right
  have hball_pos : 0 < (volume (Metric.ball y (r / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y (half_pos hr_pos)).ne'
      measure_ball_lt_top.ne
  have h_pos_int : 0 < ∫ z : E, g z * (s * φ z) ∂volume := by
    calc (0 : ℝ) < c * (volume (Metric.ball y (r / 2))).toReal := mul_pos hc_pos hball_pos
      _ = ∫ z : E, (Metric.ball y (r / 2)).indicator (fun _ ↦ c) z ∂volume := by
          rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
            mul_comm, Measure.real]
      _ ≤ ∫ z : E, g z * (s * φ z) ∂volume := integral_mono hint_lhs hint_rhs h_lb
  linarith

/-! ### Section 3: Main regularity, equivariance, and Tjur decomposition theorems -/

/-- Explicit integral formula for `ProbabilityTheory.rayleighWalkCondMeasure` inside the open ball
`Metric.ball 0 (n : ℝ)` (`3 ≤ n`). -/
theorem integral_rayleighWalkCondMeasure_of_lt_norm {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < (n : ℝ))
    {F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ}
    (hF : Continuous F) :
    ∫ x, F x ∂rayleighWalkCondMeasure n y =
      (rayleighWalkDensity n ‖y‖)⁻¹ *
        ∫ ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            (Fin (n - 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) *
            F (fun i ↦ if hi : (i : ℕ) < 2 then
              twoStepCircleMap
                (y - ∑ j : Fin (n - 2), (ux.2 j : EuclideanSpace ℝ (Fin 3))) ux.1 ⟨i, hi⟩
              else ux.2 ⟨i - 2, by omega⟩)
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).prod
            (Measure.pi fun _ : Fin (n - 2) ↦
              TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μprod : Measure (S × (Fin (n - 2) → S)) := σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)
  have hdens_meas : Measurable fun ux : S × (Fin (n - 2) → S) ↦
      (rayleighWalkDensity n ‖y‖)⁻¹ * twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) :=
    measurable_const.mul (measurable_twoStepDensity.comp (Continuous.measurable (by fun_prop)))
  have hp_pos : 0 < rayleighWalkDensity n ‖y‖ :=
    rayleighWalkDensity_pos_of_lt hn (norm_nonneg y) hy
  rw [rayleighWalkCondMeasure_of_lt_norm hn hy,
    integral_map (measurable_finTwoAdd_twoStepCircleMap n y).aemeasurable
      hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hdens_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  calc ∫ ux : S × (Fin (n - 2) → S),
        (ENNReal.ofReal ((rayleighWalkDensity n ‖y‖)⁻¹ *
          twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)))).toReal •
          F (finTwoAdd n (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2)
          ∂μprod
      = ∫ ux : S × (Fin (n - 2) → S), (rayleighWalkDensity n ‖y‖)⁻¹ *
          (twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) *
            F (finTwoAdd n
              (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2)) ∂μprod := by
        refine integral_congr_ae (Eventually.of_forall fun ux ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hp_pos.le) (twoStepDensity_nonneg _)),
          smul_eq_mul, mul_assoc]
    _ = _ := by rw [integral_const_mul]; rfl

private lemma integral_rayleighWalkCondMeasure_eq_condNumerator {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < (n : ℝ))
    {F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ} (hF : Continuous F) :
    ∫ x, F x ∂rayleighWalkCondMeasure n y = (rayleighWalkDensity n ‖y‖)⁻¹ * condNumerator F y :=
  integral_rayleighWalkCondMeasure_of_lt_norm hn hy hF

/-- For every `n : ℕ` and `y ∈ ℝ³`, `rayleighWalkCondMeasure n y` is a probability measure. -/
theorem isProbabilityMeasure_rayleighWalkCondMeasure (n : ℕ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    IsProbabilityMeasure (rayleighWalkCondMeasure n y) := by
  by_cases hn : n < 3
  · rw [rayleighWalkCondMeasure_of_lt_three hn]; infer_instance
  · have hn3 : 3 ≤ n := Nat.not_lt.mp hn
    by_cases hy : (n : ℝ) ≤ ‖y‖
    · rw [rayleighWalkCondMeasure_of_le_norm hn3 hy]; infer_instance
    · have hy_lt : ‖y‖ < (n : ℝ) := not_le.mp hy
      let E := EuclideanSpace ℝ (Fin 3)
      let S := Metric.sphere (0 : E) 1
      let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
      let μprod : Measure (S × (Fin (n - 2) → S)) :=
        σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)
      have hp_pos : 0 < rayleighWalkDensity n ‖y‖ :=
        rayleighWalkDensity_pos_of_lt hn3 (norm_nonneg y) hy_lt
      let f : S × (Fin (n - 2) → S) → ℝ := fun ux ↦
        (rayleighWalkDensity n ‖y‖)⁻¹ * twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))
      have hf_int : Integrable f μprod := (twoStepDensity_tail_integrable hn3 y).const_mul _
      have hf_nn : ∀ᵐ ux ∂μprod, 0 ≤ f ux := Eventually.of_forall fun ux ↦
        mul_nonneg (inv_nonneg.mpr hp_pos.le) (twoStepDensity_nonneg _)
      rw [isProbabilityMeasure_iff, rayleighWalkCondMeasure_of_lt_norm hn3 hy_lt,
        Measure.map_apply (measurable_finTwoAdd_twoStepCircleMap n y) MeasurableSet.univ,
        Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
      have hint : ∫ ux, f ux ∂μprod = 1 := by
        calc ∫ ux, f ux ∂μprod
            = (rayleighWalkDensity n ‖y‖)⁻¹ * condNumerator (n := n) (fun _ ↦ 1) y := by
              dsimp only [f]
              rw [integral_const_mul]
              simp only [condNumerator, mul_one]; rfl
          _ = (rayleighWalkDensity n ‖y‖)⁻¹ * rayleighWalkDensity n ‖y‖ := by
              rw [condNumerator_const_one hn3 y]
          _ = 1 := inv_mul_cancel₀ hp_pos.ne'
      rw [hint, ENNReal.ofReal_one]

/-- `O(3)`-equivariance of `rayleighWalkCondMeasure n y` under coordinatewise orthogonal
transformations. -/
theorem rayleighWalkCondMeasure_orthEquiv (n : ℕ)
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    (rayleighWalkCondMeasure n y).map
      (fun x i ↦ ⟨Q (x i), by
        rw [mem_sphere_zero_iff_norm, Q.norm_map]
        exact mem_sphere_zero_iff_norm.mp (x i).property⟩) =
      rayleighWalkCondMeasure n (Q y) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let act : (Fin n → S) → (Fin n → S) := fun x i ↦ ⟨Q (x i), map_sphere_mem Q (x i)⟩
  have hact_cont : Continuous act :=
    continuous_pi fun i ↦
      (Q.continuous.comp (continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _
  by_cases hn : n < 3
  · rw [rayleighWalkCondMeasure_of_lt_three hn, rayleighWalkCondMeasure_of_lt_three hn]
    exact map_pi_uniformSphereMeasure_orthEquiv n Q
  · have hn3 : 3 ≤ n := Nat.not_lt.mp hn
    by_cases hy : (n : ℝ) ≤ ‖y‖
    · have hyQ : (n : ℝ) ≤ ‖Q y‖ := by simpa [Q.norm_map] using hy
      rw [rayleighWalkCondMeasure_of_le_norm hn3 hy, rayleighWalkCondMeasure_of_le_norm hn3 hyQ,
        Measure.map_dirac]
      congr 1; funext i; apply Subtype.ext; simp [map_smul, Q.norm_map]
    · have hy_lt : ‖y‖ < (n : ℝ) := not_le.mp hy
      have hyQ_lt : ‖Q y‖ < (n : ℝ) := by simpa [Q.norm_map] using hy_lt
      have : IsProbabilityMeasure (rayleighWalkCondMeasure n y) :=
        isProbabilityMeasure_rayleighWalkCondMeasure n y
      have : IsProbabilityMeasure ((rayleighWalkCondMeasure n y).map act) :=
        (Measure.isProbabilityMeasure_map_iff hact_cont.measurable.aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (rayleighWalkCondMeasure n (Q y)) :=
        isProbabilityMeasure_rayleighWalkCondMeasure n (Q y)
      refine ext_of_isInductiveLimitDenseSeq_real
        (isInductiveLimitDenseSeq_inductiveLimitDenseSeq (Fin n → S) ℝ) fun m ↦ ?_
      let F : C_c(Fin n → S, ℝ) := inductiveLimitDenseSeq (Fin n → S) ℝ m
      change ∫ x, F x ∂((rayleighWalkCondMeasure n y).map act) =
        ∫ x, F x ∂rayleighWalkCondMeasure n (Q y)
      rw [integral_map (μ := rayleighWalkCondMeasure n y) (φ := act) (f := (F : (Fin n → S) → ℝ))
          hact_cont.measurable.aemeasurable (by fun_prop),
        integral_rayleighWalkCondMeasure_eq_condNumerator hn3 hy_lt
          (by fun_prop : Continuous fun x ↦ F (act x)),
        integral_rayleighWalkCondMeasure_eq_condNumerator hn3 hyQ_lt
          (by fun_prop : Continuous fun x ↦ F x),
        Q.norm_map, condNumerator_orthEquiv Q (by fun_prop : Measurable fun x ↦ F x) y]

/-- Fiber concentration of `rayleighWalkCondMeasure n y` on `Metric.closedBall 0 (n : ℝ)`
(`3 ≤ n`). -/
theorem rayleighWalkCondMeasure_compl_fiber_eq_zero_of_mem_closedBall {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Metric.closedBall 0 (n : ℝ)) :
    rayleighWalkCondMeasure n y
      ((fun x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) ⁻¹' {y})ᶜ = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let sumMap : (Fin n → S) → E := fun x ↦ ∑ i, (x i : E)
  have hsum_cont : Continuous sumMap := by fun_prop
  have hcompl_meas : MeasurableSet (sumMap ⁻¹' {y})ᶜ :=
    (isClosed_singleton.preimage hsum_cont).isOpen_compl.measurableSet
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hy) with heq | hlt
  · rw [rayleighWalkCondMeasure_of_le_norm hn heq.ge, Measure.dirac_apply' _ hcompl_meas]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hmem : (fun _ : Fin n ↦ (⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere (norm_pos_iff.mp
        (heq.symm ▸ (by positivity : (0 : ℝ) < n)))⟩ : S)) ∈ sumMap ⁻¹' {y} := by
      change ∑ _ : Fin n, (‖y‖⁻¹ • y) = y
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, heq, mul_inv_cancel₀ hn0, one_smul]
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  · let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
    let μprod : Measure (S × (Fin (n - 2) → S)) := σ.prod (Measure.pi fun _ : Fin (n - 2) ↦ σ)
    let ψ : S × (Fin (n - 2) → S) → Fin n → S := fun ux ↦
      finTwoAdd n (twoStepCircleMap (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1) ux.2
    let bad : Set (S × (Fin (n - 2) → S)) := {ux |
      (0 < ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ ∧
          ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < 2) ∧
        ¬ 0 < ‖twoStepOrthVec (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖}
    let A : Set (S × (Fin (n - 2) → S)) := ψ ⁻¹' (sumMap ⁻¹' {y})ᶜ
    have hA_meas : MeasurableSet A :=
      hcompl_meas.preimage (measurable_finTwoAdd_twoStepCircleMap n y)
    rw [rayleighWalkCondMeasure_of_lt_norm hn hlt,
      Measure.map_apply (measurable_finTwoAdd_twoStepCircleMap n y) hcompl_meas]
    change (μprod.withDensity fun ux ↦ ENNReal.ofReal ((rayleighWalkDensity n ‖y‖)⁻¹ *
      twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)))) A = 0
    rw [withDensity_apply _ hA_meas]
    have hbad_rest : μprod.restrict A bad = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_twoStep_bad_eq_zero y).le) bot_le
    have h_not_bad : ∀ᵐ ux ∂μprod.restrict A, ux ∉ bad :=
      ae_iff.mpr (by convert hbad_rest using 2; ext ux; simp)
    have hzero_ae : ∀ᵐ ux ∂μprod.restrict A,
        ENNReal.ofReal ((rayleighWalkDensity n ‖y‖)⁻¹ *
          twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) = 0 := by
      refine ((ae_restrict_mem hA_meas).and h_not_bad).mono ?_
      rintro ux ⟨hmem, hux⟩
      have hnot_hw : ¬ (0 < ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ ∧
          ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ < 2) := by
        intro hw
        have horth : 0 < ‖twoStepOrthVec (y - ∑ j : Fin (n - 2), (ux.2 j : E)) ux.1‖ := by
          by_contra h; exact hux ⟨hw, h⟩
        exact hmem (by change ∑ i : Fin n, (finTwoAdd n _ ux.2 i : E) = y
                       rw [finTwoAdd_sum hn, twoStepCircleMap_sum hw horth]; abel)
      have hρ0 : twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) = 0 := by
        rw [twoStepDensity_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_hw
      simp [hρ0]
    have hf_meas : Measurable fun ux : S × (Fin (n - 2) → S) ↦
        ENNReal.ofReal ((rayleighWalkDensity n ‖y‖)⁻¹ *
          twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E))) :=
      (measurable_const.mul
        (measurable_twoStepDensity.comp (Continuous.measurable (by fun_prop)))).ennreal_ofReal
    exact (lintegral_eq_zero_iff' hf_meas.aemeasurable).mpr hzero_ae

/-- Global weak continuity of `y ↦ ∫ x, F x ∂rayleighWalkCondMeasure n y` on `EuclideanSpace ℝ
(Fin 3)` for every continuous observable `F` (`3 ≤ n`). -/
theorem continuous_integral_rayleighWalkCondMeasure {n : ℕ} (hn : 3 ≤ n)
    {F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ} (hF : Continuous F) :
    Continuous fun y ↦ ∫ x, F x ∂rayleighWalkCondMeasure n y := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  rw [continuous_iff_continuousAt]
  intro y₀
  rcases lt_trichotomy ‖y₀‖ (n : ℝ) with hlt | heq | hgt
  · have hball : Metric.ball (0 : E) (n : ℝ) ∈ 𝓝 y₀ :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)
    have heq_on : (fun y : E ↦ ∫ x, F x ∂rayleighWalkCondMeasure n y) =ᶠ[𝓝 y₀]
        fun y ↦ (rayleighWalkDensity n ‖y‖)⁻¹ * condNumerator F y :=
      Filter.Eventually.mono hball fun y hy ↦
        integral_rayleighWalkCondMeasure_eq_condNumerator hn (mem_ball_zero_iff.mp hy) hF
    have hp_ne : rayleighWalkDensity n ‖y₀‖ ≠ 0 :=
      (rayleighWalkDensity_pos_of_lt hn (norm_nonneg y₀) hlt).ne'
    exact ((((continuous_rayleighWalkDensity hn).comp continuous_norm).continuousAt.inv₀ hp_ne).mul
      (continuous_condNumerator hn hF).continuousAt).congr heq_on.symm
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hy₀_ne : y₀ ≠ 0 := norm_pos_iff.mp (heq ▸ hn0)
    let u₀ : E := (n : ℝ)⁻¹ • y₀
    have hu₀ : u₀ ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le), heq]
      exact inv_mul_cancel₀ hn0.ne'
    let ω₀ : Fin n → S := fun _ ↦ ⟨u₀, hu₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.continuousAt_iff.mp (hF.continuousAt (x := ω₀)) (ε / 2) (half_pos hε)
    have hunit_cont : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) y₀ :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hy₀_ne)).smul continuousAt_id
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hunit_cont η hη_pos
    have hproj_cont : ContinuousAt (fun y : E ↦ 2 * ((n : ℝ) - ⟪y, u₀⟫_ℝ)) y₀ :=
      (continuous_const.mul
        (continuous_const.sub (continuous_id.inner continuous_const))).continuousAt
    have hproj_val : 2 * ((n : ℝ) - ⟪y₀, u₀⟫_ℝ) = 0 := by
      dsimp only [u₀]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, heq]
      field_simp [hn0.ne']; ring
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuousAt_iff.mp hproj_cont (η ^ 2) (sq_pos_of_pos hη_pos)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {y} hy ↦ ?_⟩
    have hδ₁_lt : dist y y₀ < δ₁ := hy.trans_le (min_le_left _ _)
    have hδ₂_lt : dist y y₀ < δ₂ := hy.trans_le (min_le_right _ _)
    have hω₀_int : ∫ x, F x ∂rayleighWalkCondMeasure n y₀ = F ω₀ := by
      rw [rayleighWalkCondMeasure_of_le_norm hn heq.ge, integral_dirac]
      congr 1; funext i; apply Subtype.ext; simp [ω₀, u₀, heq]
    rw [hω₀_int, Real.dist_eq]
    by_cases hny : (n : ℝ) ≤ ‖y‖
    · let xy : Fin n → S := fun _ ↦ ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere (norm_pos_iff.mp
        ((by norm_num : (0 : ℝ) < 3).trans_le ((by exact_mod_cast hn : (3 : ℝ) ≤ n).trans hny)))⟩
      have hint_dir : ∫ x, F x ∂rayleighWalkCondMeasure n y = F xy := by
        rw [rayleighWalkCondMeasure_of_le_norm hn hny, integral_dirac]
      have hdist_pi : dist xy ω₀ < η := by
        rw [dist_pi_lt_iff hη_pos]; intro i; change dist (‖y‖⁻¹ • y) u₀ < η
        simpa [u₀, heq] using hδ₁ hδ₁_lt
      rw [hint_dir]
      exact (by simpa [Real.dist_eq] using hη hdist_pi :
        |F xy - F ω₀| < ε / 2).trans (half_lt_self hε)
    · have hy_lt : ‖y‖ < (n : ℝ) := not_le.mp hny
      have hinner_lt : 2 * ((n : ℝ) - ⟪y, u₀⟫_ℝ) < η ^ 2 := by
        have h2 := hδ₂ hδ₂_lt; rw [hproj_val, Real.dist_eq, sub_zero] at h2; exact (abs_lt.mp h2).2
      have : IsProbabilityMeasure (rayleighWalkCondMeasure n y) :=
        isProbabilityMeasure_rayleighWalkCondMeasure n y
      have hfiber_ae : ∀ᵐ x ∂rayleighWalkCondMeasure n y, ∑ i : Fin n, (x i : E) = y := by
        rw [ae_iff]
        exact rayleighWalkCondMeasure_compl_fiber_eq_zero_of_mem_closedBall hn
          (mem_closedBall_zero_iff.mpr hy_lt.le)
      have hbound_ae : ∀ᵐ x ∂rayleighWalkCondMeasure n y, |F x - F ω₀| ≤ ε / 2 := by
        refine hfiber_ae.mono fun x hx ↦ ?_
        have hsum_sq : ∑ i : Fin n, ‖(x i : E) - u₀‖ ^ 2 = 2 * ((n : ℝ) - ⟪y, u₀⟫_ℝ) := by
          have hterm : ∀ i : Fin n, ‖(x i : E) - u₀‖ ^ 2 = 2 - 2 * ⟪(x i : E), u₀⟫_ℝ := fun i ↦ by
            rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (x i).property,
              mem_sphere_zero_iff_norm.mp hu₀]; ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, hx]; ring
        have hdist_pi : dist x ω₀ < η := by
          rw [dist_pi_lt_iff hη_pos]; intro i; change ‖(x i : E) - u₀‖ < η
          have hsq_le := Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(x j : E) - u₀‖)
            (Finset.mem_univ i)
          have hsq_lt : ‖(x i : E) - u₀‖ ^ 2 < η ^ 2 := hsq_le.trans_lt (hsum_sq.symm ▸ hinner_lt)
          nlinarith [norm_nonneg ((x i : E) - u₀)]
        exact (by simpa [Real.dist_eq] using hη hdist_pi : |F x - F ω₀| < ε / 2).le
      have hF_int : Integrable F (rayleighWalkCondMeasure n y) :=
        hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |∫ x, F x ∂rayleighWalkCondMeasure n y - F ω₀|
          = |∫ x, (F x - F ω₀) ∂rayleighWalkCondMeasure n y| := by
            rw [integral_sub hF_int (integrable_const _), integral_const, smul_eq_mul, Measure.real,
              measure_univ, ENNReal.toReal_one, one_mul]
        _ ≤ ∫ x, |F x - F ω₀| ∂rayleighWalkCondMeasure n y := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Fin n → S, ε / 2 ∂rayleighWalkCondMeasure n y :=
            integral_mono_ae (hF_int.sub (integrable_const _)).norm (integrable_const _) hbound_ae
        _ = ε / 2 := by
            rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
              one_mul]
        _ < ε := half_lt_self hε
  · have hext : {y : E | (n : ℝ) < ‖y‖} ∈ 𝓝 y₀ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hy₀_ne : y₀ ≠ 0 := norm_pos_iff.mp (hn0.trans hgt)
    let x₀ : S := ⟨EuclideanSpace.single 0 1, by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩
    let unitize : E → S := fun y ↦
      if hy : y = 0 then x₀ else ⟨‖y‖⁻¹ • y, inv_norm_smul_mem_sphere hy⟩
    have hunit_cont : ContinuousAt (fun y : E ↦ F (fun _ ↦ unitize y)) y₀ := by
      have hsub : ContinuousAt unitize y₀ := by
        have hne_nhds : {y : E | y ≠ 0} ∈ 𝓝 y₀ := isOpen_ne.mem_nhds hy₀_ne
        have hraw : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) y₀ :=
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hy₀_ne)).smul continuousAt_id
        have hcoe_cont : ContinuousAt (fun y : E ↦ (unitize y : E)) y₀ :=
          hraw.congr (Filter.Eventually.mono hne_nhds fun y hy ↦ by simp [unitize, hy])
        exact ContinuousAt.codRestrict (f := fun y : E ↦ (unitize y : E)) (t := S)
          (fun y ↦ (unitize y).property) hcoe_cont
      exact hF.continuousAt.comp (continuousAt_pi.mpr fun _ ↦ hsub)
    refine hunit_cont.congr (Filter.Eventually.mono hext fun y hy ↦ ?_)
    have hy_ne : y ≠ 0 := norm_pos_iff.mp (hn0.trans hy)
    dsimp only
    rw [rayleighWalkCondMeasure_of_le_norm hn hy.le, integral_dirac]
    congr 1; funext i; simp [unitize, hy_ne]

/-- Continuous Tjur measure decomposition of `(uniformSphereMeasure ℝ³)⊗ⁿ` along the vector-sum
map over `Metric.ball 0 (n : ℝ)` with respect to `uniformSphereSumMeasure n` (`3 ≤ n`). -/
theorem isTjurDecomposition_rayleighWalkCondMeasure {n : ℕ} (hn : 3 ≤ n) :
    IsTjurDecomposition
      (Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      (fun x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ i, (x i : EuclideanSpace ℝ (Fin 3)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (n : ℝ))
      (rayleighWalkCondMeasure n)
      (uniformSphereSumMeasure n) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let μπ : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ σ
  let sumMap : (Fin n → S) → E := fun x ↦ ∑ i, (x i : E)
  rw [isTjurDecomposition_iff]
  refine ⟨fun y _ ↦ isProbabilityMeasure_rayleighWalkCondMeasure n y,
    fun F ↦ (continuous_integral_rayleighWalkCondMeasure hn F.continuous).continuousOn,
    fun y hy ↦ rayleighWalkCondMeasure_compl_fiber_eq_zero_of_mem_closedBall hn
      (Metric.ball_subset_closedBall hy),
    fun F ↦ ?_⟩
  have hdens_meas : Measurable fun z : E ↦ ENNReal.ofReal (rayleighWalkDensity n ‖z‖) :=
    ((continuous_rayleighWalkDensity hn).comp continuous_norm).measurable.ennreal_ofReal
  have hcompl_null : μπ (sumMap ⁻¹' Metric.ball (0 : E) (n : ℝ))ᶜ = 0 := by
    change μπ (sumMap ⁻¹' (Metric.ball (0 : E) (n : ℝ))ᶜ) = 0
    rw [← uniformSphereSumMeasure_apply isOpen_ball.measurableSet.compl,
      uniformSphereSumMeasure_eq_withDensity hn,
      withDensity_apply _ isOpen_ball.measurableSet.compl]
    refine (setLIntegral_eq_zero_iff isOpen_ball.measurableSet.compl hdens_meas).mpr
      (Eventually.of_forall fun z hz ↦ ?_)
    have hz_ge : (n : ℝ) ≤ |‖z‖| := by
      rw [abs_of_nonneg (norm_nonneg z)]; simpa [Metric.mem_ball] using hz
    rw [rayleighWalkDensity_eq_zero_of_natCast_le hn hz_ge, ENNReal.ofReal_zero]
  have hrest_self : μπ.restrict (sumMap ⁻¹' Metric.ball (0 : E) (n : ℝ)) = μπ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl_null)
  change ∫ x, (F : (Fin n → S) → ℝ) x ∂(μπ.restrict (sumMap ⁻¹' Metric.ball (0 : E) (n : ℝ))) =
    ∫ y in Metric.ball (0 : E) (n : ℝ), ∫ x, (F : (Fin n → S) → ℝ) x ∂rayleighWalkCondMeasure n y
      ∂uniformSphereSumMeasure n
  rw [hrest_self]
  change ∫ x : Fin n → S, (F : (Fin n → S) → ℝ) x ∂Measure.pi (fun _ : Fin n ↦ σ) = _
  rw [← integral_condNumerator_eq hn (F := (F : (Fin n → S) → ℝ)) F.continuous,
    uniformSphereSumMeasure_eq_withDensity hn,
    MeasureTheory.restrict_withDensity isOpen_ball.measurableSet,
    integral_withDensity_eq_integral_toReal_smul hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_on_ball : ∫ y in Metric.ball (0 : E) (n : ℝ),
        (ENNReal.ofReal (rayleighWalkDensity n ‖y‖)).toReal •
          (∫ x, (F : (Fin n → S) → ℝ) x ∂rayleighWalkCondMeasure n y) ∂volume =
      ∫ y in Metric.ball (0 : E) (n : ℝ), condNumerator (F : (Fin n → S) → ℝ) y ∂volume := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    have hy_lt : ‖y‖ < (n : ℝ) := mem_ball_zero_iff.mp hy
    have hp_pos : 0 < rayleighWalkDensity n ‖y‖ :=
      rayleighWalkDensity_pos_of_lt hn (norm_nonneg y) hy_lt
    rw [ENNReal.toReal_ofReal hp_pos.le, smul_eq_mul,
      integral_rayleighWalkCondMeasure_eq_condNumerator hn hy_lt
        (by fun_prop : Continuous fun x ↦ F x),
      mul_inv_cancel_left₀ hp_pos.ne']
  have h_off_ball : ∀ y ∉ Metric.ball (0 : E) (n : ℝ),
      condNumerator (F : (Fin n → S) → ℝ) y = 0 := fun y hy ↦ by
    have hy_ge : (n : ℝ) ≤ ‖y‖ := by simpa [Metric.mem_ball] using hy
    unfold condNumerator
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ux ↦ ?_)
    have hsum_le : ‖∑ j : Fin (n - 2), (ux.2 j : E)‖ ≤ ((n - 2 : ℕ) : ℝ) :=
      (norm_sum_le _ _).trans <| by
        simp [fun j : Fin (n - 2) ↦ mem_sphere_zero_iff_norm.mp (ux.2 j).property]
    have hnorm_ge : 2 ≤ ‖y - ∑ j : Fin (n - 2), (ux.2 j : E)‖ := by
      have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      linarith [norm_sub_norm_le y (∑ j : Fin (n - 2), (ux.2 j : E))]
    have hρ0 : twoStepDensity (y - ∑ j : Fin (n - 2), (ux.2 j : E)) = 0 := by
      rw [twoStepDensity_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hnorm_ge)
    simp [hρ0]
  rw [h_on_ball]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_off_ball).symm

end ProbabilityTheory

end
