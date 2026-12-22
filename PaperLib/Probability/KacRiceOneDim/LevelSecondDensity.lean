module

public import PaperLib.Probability.KacRiceOneDim.LevelFirstMoment
public import PaperLib.Probability.KacRiceOneDim.SecondMoment

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# One-Dimensional Arbitrary-Level Kac–Rice 2-Jet Densities and Difference-Quotient Limits

Reusable foundations in Lean with standard axioms for arbitrary-level 2-jet Kac–Rice densities,
their off-diagonal regularity, and uniform 4D finite-difference Gaussian probability limits:
1. **Level-`u` 2-jet Kac–Rice densities**: `upcrossingDensity2` and `levelCrossingDensity2`,
   with `_def` unfolding equations, diagonal vanishing `@[simp, grind =]` `_diag`, nonnegativity
   (`upcrossingDensity2_nonneg`, `levelCrossingDensity2_nonneg`), pointwise domination
   `upcrossingDensity2_le_levelCrossingDensity2`, and zero-level bridge
   `levelCrossingDensity2_zero_eq_kacRiceDensity2`.
2. **Off-diagonal continuity and box measurability**: `continuousOn_offDiag_upcrossingDensity2`,
   `continuousOn_offDiag_levelCrossingDensity2`, `aestronglyMeasurable_upcrossingDensity2_Icc`,
   and `aestronglyMeasurable_levelCrossingDensity2_Icc` via dominated Gaussian-tail bounds for
   the 4D finite-difference kernel.
3. **Uniform 4D dyadic difference-quotient density convergence**:
   `tendsto_dyadic_upcross_diffQuotient_two` and `tendsto_dyadic_levelCross_diffQuotient_two` on
   disjoint compact subintervals `[a₁, b₁]` and `[a₂, b₂]`.

## Main declarations

- `ProbabilityTheory`: `upcrossingDensity2`, `levelCrossingDensity2`, `upcrossingDensity2_def`,
  `levelCrossingDensity2_def`, `upcrossingDensity2_diag`, `levelCrossingDensity2_diag`,
  `upcrossingDensity2_nonneg`, `levelCrossingDensity2_nonneg`,
  `upcrossingDensity2_le_levelCrossingDensity2`, `levelCrossingDensity2_zero_eq_kacRiceDensity2`,
  `continuousOn_offDiag_upcrossingDensity2`, `continuousOn_offDiag_levelCrossingDensity2`,
  `aestronglyMeasurable_upcrossingDensity2_Icc`, `aestronglyMeasurable_levelCrossingDensity2_Icc`,
  `tendsto_dyadic_upcross_diffQuotient_two`, `tendsto_dyadic_levelCross_diffQuotient_two`

## References

* Shivang Rawat, Flaviano Morone, David J. Heeger, Stefano Martiniani, *Exact Variance and Fano
  Factor for Arbitrary Level Crossings in Stationary Gaussian Processes*, arXiv:2605.25278
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Elementwise

namespace ProbabilityTheory

/-! ### Level-`u` 2-Jet Kac–Rice Densities -/

section LevelDensities2

variable (r : ℝ → ℝ → ℝ) (u s t : ℝ)

/-- Canonical 1D second-moment upcrossing Kac–Rice density at level `u` and times `(s, t)`:
vanishes on the diagonal `s = t`, and off the diagonal equals
`∫ y in (0, ∞) ×ˢ (0, ∞), y₁ * y₂ * p_{kacCovQuad r s t}(u, u, y₁, y₂)`. -/
def upcrossingDensity2 : ℝ :=
  if s = t then 0
  else ∫ y in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
    y.1 * y.2 *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
        (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2]))

/-- Canonical 1D second-moment total level-`u` crossing Kac–Rice density at times `(s, t)`:
vanishes on the diagonal `s = t`, and off the diagonal equals
`∫ y : ℝ × ℝ, |y₁ * y₂| * p_{kacCovQuad r s t}(u, u, y₁, y₂)`. -/
def levelCrossingDensity2 : ℝ :=
  if s = t then 0
  else ∫ y : ℝ × ℝ,
    |y.1 * y.2| *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
        (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2]))

/-- Unfolding equation for `upcrossingDensity2`. -/
theorem upcrossingDensity2_def :
    upcrossingDensity2 r u s t =
      if s = t then 0
      else ∫ y in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        y.1 * y.2 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
            (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2])) := rfl

/-- Unfolding equation for `levelCrossingDensity2`. -/
theorem levelCrossingDensity2_def :
    levelCrossingDensity2 r u s t =
      if s = t then 0
      else ∫ y : ℝ × ℝ,
        |y.1 * y.2| *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
            (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2])) := rfl

/-- On the diagonal `s = t`, `upcrossingDensity2 r u s s = 0`. -/
@[simp, grind =]
theorem upcrossingDensity2_diag : upcrossingDensity2 r u s s = 0 := by
  simp [upcrossingDensity2_def]

/-- On the diagonal `s = t`, `levelCrossingDensity2 r u s s = 0`. -/
@[simp, grind =]
theorem levelCrossingDensity2_diag : levelCrossingDensity2 r u s s = 0 := by
  simp [levelCrossingDensity2_def]

/-- Nonnegativity of `upcrossingDensity2`. -/
theorem upcrossingDensity2_nonneg : 0 ≤ upcrossingDensity2 r u s t := by
  rw [upcrossingDensity2_def]; split_ifs
  · exact le_rfl
  · exact setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun y hy ↦
      mul_nonneg (mul_nonneg (le_of_lt hy.1) (le_of_lt hy.2))
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (kacCovQuad r s t) _)

/-- Nonnegativity of `levelCrossingDensity2`. -/
theorem levelCrossingDensity2_nonneg : 0 ≤ levelCrossingDensity2 r u s t := by
  rw [levelCrossingDensity2_def]; split_ifs
  · exact le_rfl
  · exact integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (kacCovQuad r s t) _)

private lemma integrable_abs_mul_pdf_quad_slice
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (hM : M.PosDef) (u₁ u₂ : ℝ) :
    Integrable (fun y : ℝ × ℝ ↦
      |y.1 * y.2| *
        TauCeti.Probability.multivariateGaussianPDFReal 0 M
          (WithLp.toLp 2 (Sum.elim ![u₁, u₂] ![y.1, y.2]))) volume := by
  obtain ⟨c₀, _, hc₀_pos, _, hq_lo⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ M⁻¹) continuous_const (fun _ ↦ hM.inv)
  let C_det : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
    M.det ^ (-(1 : ℝ) / 2)
  have hC_det : 0 < C_det := by have := hM.det_pos; positivity
  let c : ℝ := c₀ / 4
  let K : ℝ := max 1 (2 / c)
  have hK_pos : 0 < K := by positivity
  have h1d : ∀ z : ℝ, |z| ≤ K * Real.exp ((c₀ / 4) * z ^ 2) := fun z ↦ by
    by_cases hz : |z| ≤ 1
    · exact hz.trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right hK_pos.le (Real.one_le_exp (by positivity))))
    · calc |z| ≤ |z| * |z| := le_mul_of_one_le_left (abs_nonneg z) (lt_of_not_ge hz).le
        _ = (2 / c) * ((c / 2) * z ^ 2) := by
            rw [← sq, sq_abs]; field_simp [show c ≠ 0 by positivity]
        _ ≤ (2 / c) * (c * z ^ 2) := by
            have hhalf : (c / 2) * z ^ 2 ≤ c * z ^ 2 := by
              nlinarith [sq_nonneg z, show 0 < c by positivity]
            exact mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ ≤ K * Real.exp (c * z ^ 2) :=
            mul_le_mul (le_max_right _ _) ((le_add_of_nonneg_right zero_le_one).trans
              (Real.add_one_le_exp _)) (by positivity) hK_pos.le
  have hbound : ∀ y : ℝ × ℝ,
      |y.1 * y.2| * TauCeti.Probability.multivariateGaussianPDFReal 0 M
          (WithLp.toLp 2 (Sum.elim ![u₁, u₂] ![y.1, y.2])) ≤
        (C_det * K ^ 2) * (Real.exp (-c * y.1 ^ 2) * Real.exp (-c * y.2 ^ 2)) := fun y ↦ by
    let w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim ![u₁, u₂] ![y.1, y.2])
    have hw_norm : y.1 ^ 2 + y.2 ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
      have hw_r : ‖w (Sum.inr 0)‖ ^ 2 + ‖w (Sum.inr 1)‖ ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
        simp [w, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖w (Sum.inl 0)‖, sq_nonneg ‖w (Sum.inl 1)‖]
    have hq_w : c₀ * (y.1 ^ 2 + y.2 ^ 2) ≤ ⟪w, M⁻¹.toEuclideanLin w⟫ := by
      have h := (hq_lo () w).1
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
        dotProduct_comm]
      rw [Matrix.toQuadraticForm'_apply] at h
      exact (mul_le_mul_of_nonneg_left hw_norm hc₀_pos.le).trans h
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
    have hexp := Real.exp_le_exp.2 (by linarith :
      -⟪w, M⁻¹.toEuclideanLin w⟫ / 2 ≤ -(c₀ / 2) * y.1 ^ 2 + -(c₀ / 2) * y.2 ^ 2)
    calc |y.1 * y.2| * (C_det * Real.exp (-⟪w, M⁻¹.toEuclideanLin w⟫ / 2))
        ≤ (K * Real.exp (c * y.1 ^ 2) * (K * Real.exp (c * y.2 ^ 2))) *
            (C_det * (Real.exp (-(c₀ / 2) * y.1 ^ 2) * Real.exp (-(c₀ / 2) * y.2 ^ 2))) := by
          rw [abs_mul, ← Real.exp_add]
          exact mul_le_mul (mul_le_mul (h1d y.1) (h1d y.2) (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hexp hC_det.le) (by positivity) (by positivity)
      _ = (C_det * K ^ 2) * (Real.exp (-c * y.1 ^ 2) * Real.exp (-c * y.2 ^ 2)) := by
          rw [show (K * Real.exp (c * y.1 ^ 2) * (K * Real.exp (c * y.2 ^ 2))) *
              (C_det * (Real.exp (-(c₀ / 2) * y.1 ^ 2) * Real.exp (-(c₀ / 2) * y.2 ^ 2))) =
              (C_det * K ^ 2) * ((Real.exp (c * y.1 ^ 2) * Real.exp (-(c₀ / 2) * y.1 ^ 2)) *
                (Real.exp (c * y.2 ^ 2) * Real.exp (-(c₀ / 2) * y.2 ^ 2))) by ring,
            ← Real.exp_add, ← Real.exp_add,
            show c * y.1 ^ 2 + -(c₀ / 2) * y.1 ^ 2 = -c * y.1 ^ 2 by dsimp [c]; ring,
            show c * y.2 ^ 2 + -(c₀ / 2) * y.2 ^ 2 = -c * y.2 ^ 2 by dsimp [c]; ring]
  have hvec_cont : Continuous fun y : ℝ × ℝ ↦
      WithLp.toLp 2 (Sum.elim ![u₁, u₂] ![y.1, y.2]) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    rcases α with i | j
    · fin_cases i <;> exact continuous_const
    · fin_cases j <;> [exact continuous_fst; exact continuous_snd]
  have hint_prod : Integrable
      (fun y : ℝ × ℝ ↦ (C_det * K ^ 2) * (Real.exp (-c * y.1 ^ 2) * Real.exp (-c * y.2 ^ 2)))
      volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_exp_neg_mul_sq (show 0 < c by positivity)).mul_prod
      (integrable_exp_neg_mul_sq (show 0 < c by positivity))).const_mul (C_det * K ^ 2)
  refine hint_prod.mono' (((continuous_abs.comp (continuous_fst.mul continuous_snd)).measurable.mul
    ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 M).comp
      hvec_cont.measurable)).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _))]
  exact hbound y

/-- Pointwise bound `upcrossingDensity2 r u s t ≤ levelCrossingDensity2 r u s t` whenever
`kacCovQuad r s t` is positive definite or `s = t`. -/
theorem upcrossingDensity2_le_levelCrossingDensity2 {r : ℝ → ℝ → ℝ} {u s t : ℝ}
    (hpos : (kacCovQuad r s t).PosDef ∨ s = t) :
    upcrossingDensity2 r u s t ≤ levelCrossingDensity2 r u s t := by
  rcases hpos with hM | rfl
  · by_cases hst : s = t
    · subst hst; simp
    rw [upcrossingDensity2_def, levelCrossingDensity2_def, ite_eq_right_iff.2 fun h ↦ absurd h hst,
      ite_eq_right_iff.2 fun h ↦ absurd h hst]
    let f : ℝ × ℝ → ℝ := fun y ↦ |y.1 * y.2| *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
        (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2]))
    have hf_int : Integrable f volume := integrable_abs_mul_pdf_quad_slice hM u u
    calc ∫ y in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), y.1 * y.2 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
            (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2]))
        = ∫ y in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), f y :=
          setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun y hy ↦ by
            dsimp only [f]; rw [abs_of_pos (mul_pos hy.1 hy.2)]
      _ ≤ ∫ y : ℝ × ℝ, f y :=
          setIntegral_le_integral hf_int (Eventually.of_forall fun y ↦ mul_nonneg (abs_nonneg _)
            (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (kacCovQuad r s t) _))
  · simp

/-- Zero-level bridge: `levelCrossingDensity2 r 0 s t = kacRiceDensity2 r s t` whenever `s = t` or
`(kacCovQuad r s t).PosDef`. -/
theorem levelCrossingDensity2_zero_eq_kacRiceDensity2 {r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hpos : s = t ∨ (kacCovQuad r s t).PosDef) :
    levelCrossingDensity2 r 0 s t = kacRiceDensity2 r s t := by
  rcases hpos with rfl | hM
  · simp
  by_cases hst : s = t
  · subst hst; simp
  rw [levelCrossingDensity2_def, ite_eq_right_iff.2 fun h ↦ absurd h hst,
    kacRiceDensity2_eq_integral_multivariateGaussianPDFReal hst hM]
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  rw [← hmp2.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have he2 : WithLp.toLp 2 (Sum.elim ![0, 0] ![y.1, y.2]) =
      WithLp.toLp 2 (Sum.elim (0 : Fin 2 → ℝ) (e2 y)) := by
    ext (i | j) <;> [fin_cases i; fin_cases j] <;> rfl
  have hy01 : |(e2 y) 0| * |(e2 y) 1| = |y.1 * y.2| := by
    rw [← abs_mul]; rfl
  change |y.1 * y.2| *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
        (WithLp.toLp 2 (Sum.elim ![0, 0] ![y.1, y.2])) =
    |(e2 y) 0| * |(e2 y) 1| *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
        (WithLp.toLp 2 (Sum.elim (0 : Fin 2 → ℝ) (e2 y)))
  rw [he2, hy01]

end LevelDensities2

/-! ### Unified 4D Finite-Difference Kernel, Off-Diagonal Continuity, and Box Measurability -/

section OffDiagContinuity

private def quadPosCone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {d | 0 < d 0 ∧ 0 < d 1}

private lemma measurableSet_quadPosCone : MeasurableSet quadPosCone :=
  ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurableSet

private def quadKernelAux (S : Set (EuclideanSpace ℝ (Fin 2))) (u : ℝ)
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (h₁ h₂ : ℝ) : ℝ :=
  ∫ d in S, |d 0| * |d 1| *
    ∫ v in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      TauCeti.Probability.multivariateGaussianPDFReal 0 M
        (WithLp.toLp 2 (Sum.elim ![u - h₁ * d 0 * v.1, u - h₂ * d 1 * v.2] d))

private lemma quadKernelAux_zero_upcross (u : ℝ) {r : ℝ → ℝ → ℝ} {s t : ℝ} (hst : s ≠ t) :
    quadKernelAux quadPosCone u (kacCovQuad r s t) 0 0 = upcrossingDensity2 r u s t := by
  rw [quadKernelAux, upcrossingDensity2_def, ite_eq_right_iff.2 fun h ↦ absurd h hst]
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  have hpre : e2 ⁻¹' quadPosCone = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    ext ⟨x, y⟩; rfl
  rw [← hmp2.setIntegral_preimage_emb e2.measurableEmbedding
    (fun d ↦ |d 0| * |d 1| * ∫ v in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
        (WithLp.toLp 2 (Sum.elim ![u - 0 * d 0 * v.1, u - 0 * d 1 * v.2] d)))
    quadPosCone, hpre]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun d hd ↦ ?_
  have hvec : ∀ v : ℝ × ℝ,
      WithLp.toLp 2 (Sum.elim ![u - 0 * (e2 d) 0 * v.1, u - 0 * (e2 d) 1 * v.2] (e2 d)) =
        WithLp.toLp 2 (Sum.elim ![u, u] ![d.1, d.2]) := fun _ ↦ by
    ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [e2]
  simp_rw [hvec, setIntegral_const, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.toReal_one, one_smul]
  rw [show |(e2 d) 0| * |(e2 d) 1| = d.1 * d.2 from by
    change |d.1| * |d.2| = d.1 * d.2
    rw [abs_of_pos hd.1, abs_of_pos hd.2]]

private lemma quadKernelAux_zero_cross (u : ℝ) {r : ℝ → ℝ → ℝ} {s t : ℝ} (hst : s ≠ t) :
    quadKernelAux Set.univ u (kacCovQuad r s t) 0 0 = levelCrossingDensity2 r u s t := by
  rw [quadKernelAux, setIntegral_univ, levelCrossingDensity2_def,
    ite_eq_right_iff.2 fun h ↦ absurd h hst]
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  rw [← hmp2.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun d ↦ ?_)
  have hvec : ∀ v : ℝ × ℝ,
      WithLp.toLp 2 (Sum.elim ![u - 0 * (e2 d) 0 * v.1, u - 0 * (e2 d) 1 * v.2] (e2 d)) =
        WithLp.toLp 2 (Sum.elim ![u, u] ![d.1, d.2]) := fun _ ↦ by
    ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [e2]
  simp_rw [hvec, setIntegral_const, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.toReal_one, one_smul]
  rw [show |(e2 d) 0| * |(e2 d) 1| = |d.1 * d.2| from by rw [← abs_mul]; rfl]

private lemma quadKernel_pdf_le
    {M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (hd₀ : 0 < M₀.det)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hq_M₀ : ∀ w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), c₀ * ‖w‖ ^ 2 ≤ ⟪w, M₀⁻¹.toEuclideanLin w⟫)
    (hd_lo : M₀.det / 2 < M.det)
    (hnorm_op : ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ < c₀ / 2)
    (x : Fin 2 → ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 (Sum.elim x d)) ≤
      (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
        (M₀.det / 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2) := by
  let w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim x d)
  have hw_norm : ‖d‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiff_le : |⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫| ≤ (c₀ / 2) * ‖w‖ ^ 2 :=
    calc |⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫|
        ≤ ‖w‖ * ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap w‖ := abs_real_inner_le_norm w _
      _ ≤ ‖w‖ * (‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w)
      _ ≤ (c₀ / 2) * ‖w‖ ^ 2 := by
          rw [← mul_assoc, mul_comm ‖w‖ _, mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right hnorm_op.le (sq_nonneg _)
  have hq_M : (c₀ / 2) * ‖d‖ ^ 2 ≤ ⟪w, M⁻¹.toEuclideanLin w⟫ := by
    rw [show ⟪w, M⁻¹.toEuclideanLin w⟫ =
        ⟪w, M₀⁻¹.toEuclideanLin w⟫ + ⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫ by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right]; ring]
    linarith [hq_M₀ w, (abs_le.1 hdiff_le).1,
      mul_le_mul_of_nonneg_left hw_norm (half_pos hc₀_pos).le]
  have hdet_rpow : M.det ^ (-(1 : ℝ) / 2) ≤ (M₀.det / 2) ^ (-(1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by linarith),
      Real.rpow_neg (half_pos hd₀).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hd₀) _)
      (Real.rpow_le_rpow (half_pos hd₀).le hd_lo.le (by norm_num))
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow (by positivity))
    (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)

private lemma integrable_abs_mul_exp_norm_sq_c1 {a : ℝ} (ha : 0 < a) :
    Integrable (fun d : EuclideanSpace ℝ (Fin 2) ↦ |d 0| * |d 1| * Real.exp (-a * ‖d‖ ^ 2))
      volume := by
  let K : ℝ := max 1 (2 / a)
  have hK : 0 < K := by positivity
  have h1d : Integrable (fun x : ℝ ↦ |x| * Real.exp (-a * x ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul K).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ |x| * Real.exp (-a * x ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hx : |x| ≤ K * Real.exp ((a / 2) * x ^ 2) := by
      by_cases h1 : |x| ≤ 1
      · exact h1.trans ((le_max_left _ _).trans
          (le_mul_of_one_le_right hK.le (Real.one_le_exp (by positivity))))
      · calc |x| ≤ |x| * |x| := le_mul_of_one_le_left (abs_nonneg x) (lt_of_not_ge h1).le
          _ = (2 / a) * ((a / 2) * x ^ 2) := by rw [← sq, sq_abs]; field_simp [ha.ne']
          _ ≤ K * Real.exp ((a / 2) * x ^ 2) := mul_le_mul (le_max_right _ _)
              ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
              (by positivity) hK.le
    calc |x| * Real.exp (-a * x ^ 2)
        ≤ (K * Real.exp ((a / 2) * x ^ 2)) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)
      _ = K * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add,
            show (a / 2) * x ^ 2 + -a * x ^ 2 = -(a / 2) * x ^ 2 by ring]
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  rw [← hmp2.integrable_comp_emb e2.measurableEmbedding]
  have hprod : Integrable (fun d : ℝ × ℝ ↦ |d.1| * |d.2| * Real.exp (-a * (d.1 ^ 2 + d.2 ^ 2)))
      volume := by
    rw [Measure.volume_eq_prod]
    exact (h1d.mul_prod h1d).congr (Eventually.of_forall fun d ↦ by
      change |d.1| * Real.exp (-a * d.1 ^ 2) * (|d.2| * Real.exp (-a * d.2 ^ 2)) =
        |d.1| * |d.2| * Real.exp (-a * (d.1 ^ 2 + d.2 ^ 2))
      rw [show -a * (d.1 ^ 2 + d.2 ^ 2) = -a * d.1 ^ 2 + -a * d.2 ^ 2 by ring, Real.exp_add]; ring)
  refine hprod.congr (Eventually.of_forall fun d ↦ ?_)
  have hn : ‖e2 d‖ ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2, Real.norm_eq_abs, sq_abs]
  change _ = |e2 d 0| * |e2 d 1| * Real.exp (-a * ‖e2 d‖ ^ 2)
  rw [hn]; rfl

private lemma continuousAt_quadKernelAux (S : Set (EuclideanSpace ℝ (Fin 2))) (u : ℝ)
    {e₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ} (hpos : e₀.1.PosDef) :
    ContinuousAt (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
      quadKernelAux S u e.1 e.2.1 e.2.2) e₀ := by
  have : FirstCountableTopology (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology ((Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) → ℝ))
  let M₀ := e₀.1
  obtain ⟨c₀, _, hc₀_pos, _, hq_lo⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ M₀⁻¹) continuous_const (fun _ ↦ hpos.inv)
  have hquad_M₀ : ∀ w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
      c₀ * ‖w‖ ^ 2 ≤ ⟪w, M₀⁻¹.toEuclideanLin w⟫ := fun w ↦ by
    have h := (hq_lo () w).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin, dotProduct_comm]
    rwa [Matrix.toQuadraticForm'_apply] at h
  have hcinv : ContinuousAt (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M⁻¹) M₀ :=
    continuousAt_matrix_inv M₀ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hpos.det_pos.ne')
  let toCLM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
    { toFun M := M.toEuclideanLin.toContinuousLinearMap
      map_add' _ _ := by ext x; simp [map_add]
      map_smul' _ _ := by ext x; simp [map_smul] }
  have hclin := toCLM.continuous_of_finiteDimensional.continuousAt.comp hcinv
  have hcdet : ContinuousAt
      (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M.det) M₀ :=
    continuous_id.matrix_det.continuousAt
  let C_det : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
    (M₀.det / 2) ^ (-(1 : ℝ) / 2)
  have hev_M : ∀ᶠ M in 𝓝 M₀, M₀.det / 2 < M.det ∧
      ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ < c₀ / 2 := by
    have h1 := hcdet.eventually (lt_mem_nhds (half_lt_self hpos.det_pos))
    have h2 : Tendsto (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦
        ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖) (𝓝 M₀) (𝓝 0) := by
      have ht := (hclin.sub
        (continuousAt_const (y := (M₀⁻¹).toEuclideanLin.toContinuousLinearMap))).norm.tendsto
      change Tendsto (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦
        ‖M⁻¹.toEuclideanLin.toContinuousLinearMap -
          M₀⁻¹.toEuclideanLin.toContinuousLinearMap‖) (𝓝 M₀)
        (𝓝 ‖M₀⁻¹.toEuclideanLin.toContinuousLinearMap -
          M₀⁻¹.toEuclideanLin.toContinuousLinearMap‖) at ht
      rw [sub_self, norm_zero] at ht
      exact ht.congr fun M ↦ by simp [map_sub]
    exact h1.and (h2.eventually (gt_mem_nhds (half_pos hc₀_pos)))
  have hev := continuous_fst.continuousAt.eventually hev_M
  let J2 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hJ2_vol : (volume J2).toReal = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      mul_one, ENNReal.toReal_one]
  have hJ2_lt : volume J2 < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; simp
  let vecOf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun h₁ h₂ d v ↦ WithLp.toLp 2 (Sum.elim ![u - h₁ * d 0 * v.1, u - h₂ * d 1 * v.2] d)
  have hvec_cont : Continuous fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      vecOf p.1.1 p.1.2 p.2.1 p.2.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    rcases α with i | j
    · fin_cases i
      · exact continuous_const.sub (((continuous_fst.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
            (continuous_fst.comp continuous_snd))).mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      · exact continuous_const.sub (((continuous_snd.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
            (continuous_fst.comp continuous_snd))).mul
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
        (continuous_fst.comp continuous_snd)
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_
    ((integrable_abs_mul_exp_norm_sq_c1 (a := c₀ / 4) (by positivity)).const_mul
      C_det).integrableOn
    (Eventually.of_forall fun d ↦ ?_)
  · exact Eventually.of_forall fun e ↦
      ((((PiLp.continuous_apply 2 _ 0).abs).mul
        ((PiLp.continuous_apply 2 _ 1).abs)).stronglyMeasurable.mul
        (((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 e.1).comp
          (hvec_cont.comp (continuous_const.prodMk
            continuous_id)).measurable).stronglyMeasurable.integral_prod_right')
        ).aestronglyMeasurable.restrict
  · refine hev.mono fun e ⟨hd_lo, hnorm_op⟩ ↦ Eventually.of_forall fun d ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _))]
    have hle := norm_setIntegral_le_of_norm_le_const (C := C_det * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2))
      hJ2_lt
      (f := fun v ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2.1 e.2.2 d v))
      fun v _ ↦ by
        rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _)]
        exact quadKernel_pdf_le hpos.det_pos hc₀_pos hquad_M₀ hd_lo hnorm_op _ d
    rw [Measure.real_def, hJ2_vol, mul_one] at hle
    calc |d 0| * |d 1| * ∫ v in J2,
          TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2.1 e.2.2 d v)
        ≤ |d 0| * |d 1| * (C_det * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hle))
            (by positivity)
      _ = C_det * (|d 0| * |d 1| * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2)) := by ring
  · refine continuousAt_const.mul (MeasureTheory.continuousAt_of_dominated
      (Eventually.of_forall fun e ↦
        ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 e.1).comp
          (hvec_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).measurable).aestronglyMeasurable.restrict)
      (hev.mono fun e ⟨hd_lo, hnorm_op⟩ ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _)]
        exact quadKernel_pdf_le hpos.det_pos hc₀_pos hquad_M₀ hd_lo hnorm_op _ d)
      (integrableOn_const hJ2_lt.ne)
      (Eventually.of_forall fun v ↦ ?_))
    have hw_cont : ContinuousAt
        (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦ vecOf e.2.1 e.2.2 d v) e₀ :=
      (hvec_cont.comp
        (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).continuousAt
    have hq_cont : ContinuousAt
        (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
          ⟪vecOf e.2.1 e.2.2 d v, e.1⁻¹.toEuclideanLin (vecOf e.2.1 e.2.2 d v)⟫) e₀ :=
      hw_cont.inner ((ContinuousAt.comp (g := fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦
        M⁻¹.toEuclideanLin.toContinuousLinearMap) (f := Prod.fst)
          hclin continuous_fst.continuousAt).clm_apply hw_cont)
    rw [show (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2.1 e.2.2 d v)) =
        fun e ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
          e.1.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪vecOf e.2.1 e.2.2 d v, e.1⁻¹.toEuclideanLin (vecOf e.2.1 e.2.2 d v)⟫ / 2)
        by ext e; simp [TauCeti.Probability.multivariateGaussianPDFReal_def]]
    exact (continuousAt_const.mul ((ContinuousAt.comp (g := Matrix.det) (f := Prod.fst) hcdet
      continuous_fst.continuousAt).rpow_const (Or.inl hpos.det_pos.ne'))).mul
      (Real.continuous_exp.continuousAt.comp (hq_cont.neg.div_const 2))

private lemma continuousOn_offDiag_of_quadKernel {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef)
    (S : Set (EuclideanSpace ℝ (Fin 2))) {dens : ℝ → ℝ → ℝ}
    (hzero : ∀ s t, s ≠ t → quadKernelAux S u (kacCovQuad r s t) 0 0 = dens s t) :
    ContinuousOn (Function.uncurry dens) {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2} := by
  have hcQ := (continuousOn_kacCovQuad hU hr_symm hcov_reg).mono
    (fun p (hp : p ∈ {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}) ↦
      ⟨hab_U hp.1.1, hab_U hp.1.2⟩)
  let g₀ : ℝ × ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ :=
    fun y ↦ (kacCovQuad r y.1 y.2, 0, 0)
  have hg₀ : ContinuousOn g₀ {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2} :=
    hcQ.prodMk (continuousOn_const.prodMk continuousOn_const)
  exact ContinuousOn.congr (f := fun x : ℝ × ℝ ↦ quadKernelAux S u (g₀ x).1 (g₀ x).2.1 (g₀ x).2.2)
    (fun x hx ↦ (continuousAt_quadKernelAux S u
      (hpos x.1 hx.1.1 x.2 hx.1.2 hx.2)).comp_continuousWithinAt (hg₀ x hx))
    fun x hx ↦ (hzero x.1 x.2 hx.2).symm

/-- Off-diagonal continuity of `(s, t) ↦ upcrossingDensity2 r u s t` on
`{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}`. -/
theorem continuousOn_offDiag_upcrossingDensity2 {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ContinuousOn (Function.uncurry (upcrossingDensity2 r u))
      {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2} :=
  continuousOn_offDiag_of_quadKernel hU hab_U hr_symm hcov_reg hpos quadPosCone
    fun _ _ hne ↦ quadKernelAux_zero_upcross u hne

/-- Off-diagonal continuity of `(s, t) ↦ levelCrossingDensity2 r u s t` on
`{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}`. -/
theorem continuousOn_offDiag_levelCrossingDensity2 {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ContinuousOn (Function.uncurry (levelCrossingDensity2 r u))
      {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2} :=
  continuousOn_offDiag_of_quadKernel hU hab_U hr_symm hcov_reg hpos Set.univ
    fun _ _ hne ↦ quadKernelAux_zero_cross u hne

private lemma aestronglyMeasurable_Icc_of_offDiag {a b : ℝ} {F : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn F {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}) :
    AEStronglyMeasurable F (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)) := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  let D : Set (ℝ × ℝ) := {x | x.1 = x.2}
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hD_meas : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hD_zero : volume D = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hD_meas]
    simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' D = {x} from fun x ↦ by ext y; simp [D, eq_comm],
      Real.volume_singleton, lintegral_zero]
  have hres_eq : volume.restrict (K \ D) = volume.restrict K :=
    Measure.restrict_congr_set
      (sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right hD_zero))
  rw [← hres_eq]
  exact (hcont.mono fun _ h ↦ h).aestronglyMeasurable (hK_meas.diff hD_meas)

/-- `AEStronglyMeasurable` of `Function.uncurry (upcrossingDensity2 r u)` on `[a, b] ×ˢ [a, b]`. -/
theorem aestronglyMeasurable_upcrossingDensity2_Icc {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    AEStronglyMeasurable (Function.uncurry (upcrossingDensity2 r u))
      (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)) :=
  aestronglyMeasurable_Icc_of_offDiag
    (continuousOn_offDiag_upcrossingDensity2 hU hab_U hr_symm hcov_reg hpos)

/-- `AEStronglyMeasurable` of `Function.uncurry (levelCrossingDensity2 r u)` on
`[a, b] ×ˢ [a, b]`. -/
theorem aestronglyMeasurable_levelCrossingDensity2_Icc {a b u : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    AEStronglyMeasurable (Function.uncurry (levelCrossingDensity2 r u))
      (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)) :=
  aestronglyMeasurable_Icc_of_offDiag
    (continuousOn_offDiag_levelCrossingDensity2 hU hab_U hr_symm hcov_reg hpos)

end OffDiagContinuity

/-! ### Uniform 4D Dyadic Difference-Quotient Density Convergence -/

section QuadDiffQuotients

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

private def quadDiffVecLvl {Ω : Type*} (Y : ℝ → Ω → ℝ) (s t h₁ h₂ : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim ![Y s ω, Y t ω]
    ![h₁⁻¹ * (Y (s + h₁) ω - Y s ω), h₂⁻¹ * (Y (t + h₂) ω - Y t ω)])

private lemma hasGaussianLaw_and_mean_quadDiffVecLvl
    (hY : IsGaussianProcess Y P) (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) (s t h₁ h₂ : ℝ) :
    HasGaussianLaw (quadDiffVecLvl Y s t h₁ h₂) P ∧
      (∀ α, ∫ ω, quadDiffVecLvl Y s t h₁ h₂ ω α ∂P = 0) ∧
      ∫ ω, quadDiffVecLvl Y s t h₁ h₂ ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let I4 : Finset ℝ := {s, t, s + h₁, t + h₂}
  let L4 : (I4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    { toFun f := WithLp.toLp 2 (Sum.elim
        ![f ⟨s, by simp [I4]⟩, f ⟨t, by simp [I4]⟩]
        ![h₁⁻¹ * (f ⟨s + h₁, by simp [I4]⟩ - f ⟨s, by simp [I4]⟩),
          h₂⁻¹ * (f ⟨t + h₂, by simp [I4]⟩ - f ⟨t, by simp [I4]⟩)])
      map_add' _ _ := by
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [PiLp.add_apply] <;> ring
      map_smul' _ _ := by
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [PiLp.smul_apply] <;> ring }
  have hgW : HasGaussianLaw (quadDiffVecLvl Y s t h₁ h₂) P := by
    rw [show quadDiffVecLvl Y s t h₁ h₂ = L4.toContinuousLinearMap ∘ (fun ω ↦ I4.restrict (Y · ω))
      by ext ω (i | j) <;> [fin_cases i; fin_cases j] <;> simp [quadDiffVecLvl, L4]]
    exact (hY.hasGaussianLaw I4).map L4.toContinuousLinearMap
  have hm_coord : ∀ α, ∫ ω, quadDiffVecLvl Y s t h₁ h₂ ω α ∂P = 0 := fun α ↦ by
    rcases α with i | j <;> [fin_cases i; fin_cases j]
    · exact hmean s
    · exact hmean t
    · change ∫ ω, h₁⁻¹ * (Y (s + h₁) ω - Y s ω) ∂P = 0
      rw [integral_const_mul, integral_sub (hY.hasGaussianLaw_eval _).integrable
        (hY.hasGaussianLaw_eval _).integrable, hmean, hmean, sub_self, mul_zero]
    · change ∫ ω, h₂⁻¹ * (Y (t + h₂) ω - Y t ω) ∂P = 0
      rw [integral_const_mul, integral_sub (hY.hasGaussianLaw_eval _).integrable
        (hY.hasGaussianLaw_eval _).integrable, hmean, hmean, sub_self, mul_zero]
  refine ⟨hgW, hm_coord, ?_⟩
  ext α
  exact (ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ) hgW.integrable).symm.trans
    (hm_coord α)

private lemma integrable_multivariateGaussianPDFReal_zero_4d
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (hM : M.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 M) volume := by
  refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 M).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    show (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal 0 M x‖ₑ) =
      TauCeti.Probability.multivariateGaussianPDF 0 M by
      ext x; rw [TauCeti.Probability.multivariateGaussianPDF_def,
        Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M x)],
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0]
  exact measure_lt_top _ _

private lemma integral_upcross_1d_lvl (u : ℝ) {h : ℝ} (hh : 0 < h) (d : ℝ) (g : ℝ → ℝ) :
    (∫ x : ℝ, (if x < u ∧ u < x + h * d then (1 : ℝ) else 0) * g x) =
      if 0 < d then h * |d| * ∫ v in Set.Ioo (0 : ℝ) 1, g (u - h * d * v) else 0 := by
  by_cases hd : 0 < d
  · rw [ite_eq_left_iff.2 fun hn ↦ absurd hd hn]
    let c : ℝ := -(h * d)
    have hc_ne : c ≠ 0 := neg_ne_zero.2 (mul_pos hh hd).ne'
    let f : ℝ → ℝ := fun x ↦ (if x < u ∧ u < x + h * d then (1 : ℝ) else 0) * g x
    have hcomp := Measure.integral_comp_inv_mul_left (fun v ↦ f (u + v)) c⁻¹
    rw [inv_inv, smul_eq_mul, integral_add_left_eq_self f u] at hcomp
    have hmul : (∫ x : ℝ, f x) = |c| * ∫ v : ℝ, f (u + c * v) := by
      rw [hcomp, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hc_ne, abs_one, one_mul]
    rw [hmul, show |c| = h * |d| by rw [abs_neg, abs_mul, abs_of_pos hh],
      ← integral_indicator measurableSet_Ioo]
    congr 1; apply integral_congr_ae; refine Eventually.of_forall fun v ↦ ?_
    have hiff : (u + c * v < u ∧ u < u + c * v + h * d) ↔ v ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [c]; rw [Set.mem_Ioo]; have hhd : 0 < h * d := mul_pos hh hd
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_pos_iff_of_pos_left hhd).1 (by linarith),
        (mul_lt_iff_lt_one_right hhd).1 (by linarith)⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hv]; dsimp only [f, c]
      rw [ite_eq_left_iff.2 fun hn ↦ absurd (hiff.2 hv) hn, one_mul]; congr 1; ring
    · rw [Set.indicator_of_notMem hv]; dsimp only [f]
      rw [ite_eq_right_iff.2 fun hp ↦ absurd (hiff.1 hp) hv, zero_mul]
  · rw [ite_eq_right_iff.2 fun hp ↦ absurd hp hd]
    have h0 : ∀ x : ℝ, (if x < u ∧ u < x + h * d then (1 : ℝ) else 0) = 0 := fun x ↦
      ite_eq_right_iff.2 fun ⟨_, _⟩ ↦ by
        linarith [mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.1 hd)]
    simp_rw [h0, zero_mul, integral_zero]

private lemma integral_levelCross_1d_lvl (u : ℝ) {h : ℝ} (hh : 0 < h) (y : ℝ) (g : ℝ → ℝ) :
    (∫ x : ℝ, (if (x - u) * (x + h * y - u) < 0 then (1 : ℝ) else 0) * g x) =
      h * |y| * ∫ v in Set.Ioo (0 : ℝ) 1, g (u - h * y * v) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : ∀ x : ℝ, (if (x - u) * (x + h * 0 - u) < 0 then (1 : ℝ) else 0) = 0 := fun x ↦
      ite_eq_right_iff.2 fun hlt ↦ by
        rw [mul_zero, add_zero] at hlt; exact False.elim (not_lt.2 (mul_self_nonneg (x - u)) hlt)
    simp_rw [h0, zero_mul, integral_zero]; simp
  · let c : ℝ := -(h * y)
    have hc_ne : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero hh.ne' hy)
    let f : ℝ → ℝ := fun x ↦ (if (x - u) * (x + h * y - u) < 0 then (1 : ℝ) else 0) * g x
    have hcomp := Measure.integral_comp_inv_mul_left (fun v ↦ f (u + v)) c⁻¹
    rw [inv_inv, smul_eq_mul, integral_add_left_eq_self f u] at hcomp
    have hmul : (∫ x : ℝ, f x) = |c| * ∫ v : ℝ, f (u + c * v) := by
      rw [hcomp, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hc_ne, abs_one, one_mul]
    rw [hmul, show |c| = h * |y| by rw [abs_neg, abs_mul, abs_of_pos hh],
      ← integral_indicator measurableSet_Ioo]
    congr 1; apply integral_congr_ae; refine Eventually.of_forall fun v ↦ ?_
    have hiff : (u + c * v - u) * (u + c * v + h * y - u) < 0 ↔ v ∈ Set.Ioo (0 : ℝ) 1 := by
      have halg : (u + c * v - u) * (u + c * v + h * y - u) = c ^ 2 * (v * (v - 1)) := by
        dsimp [c]; ring
      have hsq : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
      rw [halg, Set.mem_Ioo]
      constructor
      · intro hv
        have hv' : v * (v - 1) < 0 := by
          by_contra hge; exact not_le_of_gt hv (mul_nonneg hsq.le (not_lt.1 hge))
        rcases mul_neg_iff.1 hv' with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
        · exact ⟨hv0, by linarith⟩
        · linarith
      · rintro ⟨hv0, hv1⟩
        exact mul_neg_of_pos_of_neg hsq (mul_neg_of_pos_of_neg hv0 (by linarith))
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hv]; dsimp only [f, c]
      rw [ite_eq_left_iff.2 fun hn ↦ absurd (hiff.2 hv) hn, one_mul]; congr 1; ring
    · rw [Set.indicator_of_notMem hv]; dsimp only [f]
      rw [ite_eq_right_iff.2 fun hp ↦ absurd (hiff.1 hp) hv, zero_mul]

private lemma measure_quad_kernelAux_eq (u : ℝ) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {s t h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hM : (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t h₁ h₂))).PosDef)
    (cond : ℝ → ℝ → ℝ → Prop) [∀ h x d, Decidable (cond h x d)]
    (P1 : ℝ → Prop) [DecidablePred P1]
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS_meas : MeasurableSet S)
    (hS_iff : ∀ d : EuclideanSpace ℝ (Fin 2), d ∈ S ↔ P1 (d 0) ∧ P1 (d 1))
    (hA_meas : MeasurableSet {w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) |
      cond h₁ (w (Sum.inl 0)) (w (Sum.inr 0)) ∧ cond h₂ (w (Sum.inl 1)) (w (Sum.inr 1))})
    (ev : Ω → Prop)
    (hev_iff : ∀ ω, ev ω ↔
      (cond h₁ (Y s ω) (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) ∧
        cond h₂ (Y t ω) (h₂⁻¹ * (Y (t + h₂) ω - Y t ω))))
    (h1d : ∀ (h : ℝ), 0 < h → ∀ (d : ℝ) (g : ℝ → ℝ),
      (∫ x : ℝ, (if cond h x d then (1 : ℝ) else 0) * g x) =
        if P1 d then h * |d| * ∫ v in Set.Ioo (0 : ℝ) 1, g (u - h * d * v) else 0) :
    (h₁ * h₂)⁻¹ * (P {ω | ev ω}).toReal =
      quadKernelAux S u (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t h₁ h₂))) h₁ h₂ := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let W := quadDiffVecLvl Y s t h₁ h₂
  let M := TauCeti.covMatrix (P.map W)
  obtain ⟨hW_gauss, _, hW_mean⟩ := hasGaussianLaw_and_mean_quadDiffVecLvl hY hmean s t h₁ h₂
  have hlaw : P.map W = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 M) := by
    have hl := (hasLaw_multivariateGaussian_of_hasGaussianLaw hW_gauss).map_eq
    rwa [hW_mean, TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0] at hl
  let A : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
    {w | cond h₁ (w (Sum.inl 0)) (w (Sum.inr 0)) ∧ cond h₂ (w (Sum.inl 1)) (w (Sum.inr 1))}
  have hpre : W ⁻¹' A = {ω | ev ω} := by
    ext ω; simp [W, quadDiffVecLvl, A, hev_iff ω]
  have hprob_int : (P {ω | ev ω}).toReal =
      ∫ w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
        A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) w := by
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hW_gauss.aemeasurable hA_meas, hlaw,
      withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas,
      show A.indicator (TauCeti.Probability.multivariateGaussianPDF 0 M) = fun w ↦ ENNReal.ofReal
          (A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) w) by
        ext w; by_cases hw : w ∈ A <;> simp [hw, TauCeti.Probability.multivariateGaussianPDF_def],
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_multivariateGaussianPDFReal_zero_4d hM).indicator hA_meas)
        (Eventually.of_forall fun w ↦ Set.indicator_nonneg
          (fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _) w),
      ENNReal.toReal_ofReal (integral_nonneg fun w ↦ Set.indicator_nonneg
        (fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _) w)]
  rw [hprob_int]
  let e4 : (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    ((MeasurableEquiv.prodComm.trans
      (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).prodCongr
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 2 → ℝ))
  have hmp4 : MeasurePreserving e4 volume volume := by
    have hm1 : MeasurePreserving (MeasurableEquiv.prodComm :
        EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
        volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have hm2 : MeasurePreserving
        (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).prodCongr
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact ((volume_preserving_finTwoArrow ℝ).symm _).prod
        ((PiLp.volume_preserving_toLp (Fin 2)).symm _)
    exact ((hm1.trans hm2).trans
      ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm _)).trans
      (PiLp.volume_preserving_toLp (Fin 2 ⊕ Fin 2))
  have he4_apply : ∀ (d : EuclideanSpace ℝ (Fin 2)) (x₀ x₁ : ℝ),
      e4 (d, (x₀, x₁)) = WithLp.toLp 2 (Sum.elim ![x₀, x₁] d) := fun d x₀ x₁ ↦ by
    ext (i | j) <;> [fin_cases i; skip] <;> rfl
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) (e4 p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hmp4.integrable_comp_of_integrable
      ((integrable_multivariateGaussianPDFReal_zero_4d hM).indicator hA_meas)
  rw [← hmp4.integral_comp', Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ),
    integral_prod _ hint_prod]
  let ind1 : ℝ → ℝ → ℝ → ℝ := fun h y x ↦ if cond h x y then 1 else 0
  have hslice : ∀ᵐ d : EuclideanSpace ℝ (Fin 2) ∂volume,
      (∫ x : ℝ × ℝ, A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M)
        (e4 (d, x))) =
        S.indicator (fun d : EuclideanSpace ℝ (Fin 2) ↦
          (h₁ * h₂) * (|d 0| * |d 1| * ∫ v in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            TauCeti.Probability.multivariateGaussianPDFReal 0 M
              (WithLp.toLp 2 (Sum.elim ![u - h₁ * d 0 * v.1, u - h₂ * d 1 * v.2] d)))) d := by
    refine hint_prod.prod_right_ae.mono fun d hint_d ↦ ?_
    let gd : ℝ × ℝ → ℝ := fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 (Sum.elim ![x.1, x.2] d))
    have hgd_cont : Continuous gd := by
      have hv : Continuous fun x : ℝ × ℝ ↦
          WithLp.toLp 2 (Sum.elim ![x.1, x.2] (d : Fin 2 → ℝ)) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
        rcases α with i | j
        · fin_cases i <;> [exact continuous_fst; exact continuous_snd]
        · exact continuous_const
      have hpdf_cont : Continuous (TauCeti.Probability.multivariateGaussianPDFReal 0 M) := by
        rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
        exact continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).inner
            (M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
              (continuous_id.sub continuous_const))).neg.div_const 2))
      exact hpdf_cont.comp hv
    have hpt_ind : ∀ x : ℝ × ℝ,
        A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) (e4 (d, x)) =
          ind1 h₁ (d 0) x.1 * (ind1 h₂ (d 1) x.2 * gd x) := fun ⟨x₀, x₁⟩ ↦ by
      rw [he4_apply]
      by_cases hx : WithLp.toLp 2 (Sum.elim ![x₀, x₁] d) ∈ A
      · have hx' : cond h₁ x₀ (d 0) ∧ cond h₂ x₁ (d 1) := hx
        rw [Set.indicator_of_mem hx]; dsimp only [ind1, gd]
        rw [ite_eq_left_iff.2 fun hn ↦ absurd hx'.1 hn,
          ite_eq_left_iff.2 fun hn ↦ absurd hx'.2 hn, one_mul, one_mul]
      · rw [Set.indicator_of_notMem hx]; dsimp only [ind1]
        by_cases hx1 : cond h₁ x₀ (d 0)
        · have hx2 : ¬ cond h₂ x₁ (d 1) := fun h2 ↦ hx ⟨hx1, h2⟩
          rw [ite_eq_left_iff.2 fun hn ↦ absurd hx1 hn,
            ite_eq_right_iff.2 fun hp ↦ absurd hp hx2, zero_mul, mul_zero]
        · rw [ite_eq_right_iff.2 fun hp ↦ absurd hp hx1, zero_mul]
    have hint_d' : Integrable
        (fun x : ℝ × ℝ ↦ ind1 h₁ (d 0) x.1 * (ind1 h₂ (d 1) x.2 * gd x))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hint_d.congr (Eventually.of_forall hpt_ind)
    simp_rw [hpt_ind, show (∫ x : ℝ × ℝ, ind1 h₁ (d 0) x.1 * (ind1 h₂ (d 1) x.2 * gd x)) =
        ∫ x₀ : ℝ, ∫ x₁ : ℝ, ind1 h₁ (d 0) x₀ * (ind1 h₂ (d 1) x₁ * gd (x₀, x₁)) from by
      rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hint_d']]
    have hinner1 : ∀ x₀ : ℝ,
        (∫ x₁ : ℝ, ind1 h₁ (d 0) x₀ * (ind1 h₂ (d 1) x₁ * gd (x₀, x₁))) =
          ind1 h₁ (d 0) x₀ * (if P1 (d 1) then
            h₂ * |d 1| * ∫ v₂ in Set.Ioo (0 : ℝ) 1, gd (x₀, u - h₂ * d 1 * v₂) else 0) :=
      fun x₀ ↦ by
        rw [integral_const_mul]; congr 1
        exact h1d h₂ hh₂ (d 1) (fun x₁ ↦ gd (x₀, x₁))
    simp_rw [hinner1]
    by_cases hd2 : P1 (d 1)
    · simp only [hd2, ↓reduceIte]
      rw [h1d h₁ hh₁ (d 0)
        (fun x₀ ↦ h₂ * |d 1| * ∫ v₂ in Set.Ioo (0 : ℝ) 1, gd (x₀, u - h₂ * d 1 * v₂))]
      by_cases hd1 : P1 (d 0)
      · have hdS : d ∈ S := (hS_iff d).2 ⟨hd1, hd2⟩
        rw [Set.indicator_of_mem hdS]; simp only [hd1, ↓reduceIte, integral_const_mul]
        have hint_box : Integrable
            (fun v : ℝ × ℝ ↦ gd (u - h₁ * d 0 * v.1, u - h₂ * d 1 * v.2))
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
              (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
          rw [Measure.prod_restrict]
          have hg_sub : Continuous fun v : ℝ × ℝ ↦
              gd (u - h₁ * d 0 * v.1, u - h₂ * d 1 * v.2) :=
            hgd_cont.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk
              (continuous_const.sub (continuous_const.mul continuous_snd)))
          exact (hg_sub.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
        have hprod_J : (∫ v in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            gd (u - h₁ * d 0 * v.1, u - h₂ * d 1 * v.2)) =
            ∫ v₁ in Set.Ioo (0 : ℝ) 1, ∫ v₂ in Set.Ioo (0 : ℝ) 1,
              gd (u - h₁ * d 0 * v₁, u - h₂ * d 1 * v₂) := by
          rw [show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
            (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) by
              rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict],
            integral_prod _ hint_box]
        rw [← hprod_J]; dsimp only [gd]; ring
      · have hdS : d ∉ S := fun h ↦ hd1 ((hS_iff d).1 h).1
        simp [hd1, Set.indicator_of_notMem hdS]
    · have hdS : d ∉ S := fun h ↦ hd2 ((hS_iff d).1 h).2
      simp only [hd2, ↓reduceIte, mul_zero, integral_zero, Set.indicator_of_notMem hdS]
  rw [integral_congr_ae hslice, integral_indicator hS_meas,
    MeasureTheory.integral_const_mul,
    ← mul_assoc, inv_mul_cancel₀ (mul_pos hh₁ hh₂).ne', one_mul]; rfl

private lemma measure_quad_upcross_eq_quadKernelAux (u : ℝ) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {s t h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hM : (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t h₁ h₂))).PosDef) :
    (h₁ * h₂)⁻¹ *
        (P {ω | Y s ω < u ∧ u < Y (s + h₁) ω ∧ Y t ω < u ∧ u < Y (t + h₂) ω}).toReal =
      quadKernelAux quadPosCone u (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t h₁ h₂))) h₁ h₂ :=
  measure_quad_kernelAux_eq u hY hmean hh₁ hh₂ hM
    (fun h x d ↦ x < u ∧ u < x + h * d) (fun d ↦ 0 < d) quadPosCone measurableSet_quadPosCone
    (fun _ ↦ Iff.rfl)
    (by
      have c0 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inl 0) :=
        PiLp.continuous_apply 2 _ (Sum.inl 0)
      have c1 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inl 1) :=
        PiLp.continuous_apply 2 _ (Sum.inl 1)
      have d0 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inr 0) :=
        PiLp.continuous_apply 2 _ (Sum.inr 0)
      have d1 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inr 1) :=
        PiLp.continuous_apply 2 _ (Sum.inr 1)
      exact ((isOpen_lt c0 continuous_const).inter
        (isOpen_lt continuous_const (c0.add (continuous_const.mul d0)))).measurableSet.inter
        ((isOpen_lt c1 continuous_const).inter
          (isOpen_lt continuous_const (c1.add (continuous_const.mul d1)))).measurableSet)
    (fun ω ↦ Y s ω < u ∧ u < Y (s + h₁) ω ∧ Y t ω < u ∧ u < Y (t + h₂) ω)
    (fun ω ↦ by
      simp [mul_inv_cancel_left₀ hh₁.ne', mul_inv_cancel_left₀ hh₂.ne', and_assoc])
    (fun h hh d g ↦ integral_upcross_1d_lvl u hh d g)

private lemma measure_quad_levelCross_eq_quadKernelAux (u : ℝ) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {s t h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hM : (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t h₁ h₂))).PosDef) :
    (h₁ * h₂)⁻¹ *
        (P {ω | (Y s ω - u) * (Y (s + h₁) ω - u) < 0 ∧
          (Y t ω - u) * (Y (t + h₂) ω - u) < 0}).toReal =
      quadKernelAux Set.univ u (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t h₁ h₂))) h₁ h₂ :=
  measure_quad_kernelAux_eq u hY hmean hh₁ hh₂ hM
    (fun h x d ↦ (x - u) * (x + h * d - u) < 0) (fun _ ↦ True) Set.univ MeasurableSet.univ
    (fun _ ↦ by simp)
    (by
      have c0 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inl 0) :=
        PiLp.continuous_apply 2 _ (Sum.inl 0)
      have c1 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inl 1) :=
        PiLp.continuous_apply 2 _ (Sum.inl 1)
      have d0 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inr 0) :=
        PiLp.continuous_apply 2 _ (Sum.inr 0)
      have d1 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inr 1) :=
        PiLp.continuous_apply 2 _ (Sum.inr 1)
      exact (isOpen_lt ((c0.sub continuous_const).mul
          ((c0.add (continuous_const.mul d0)).sub continuous_const))
          continuous_const).measurableSet.inter
        (isOpen_lt ((c1.sub continuous_const).mul
            ((c1.add (continuous_const.mul d1)).sub continuous_const))
            continuous_const).measurableSet)
    (fun ω ↦ (Y s ω - u) * (Y (s + h₁) ω - u) < 0 ∧ (Y t ω - u) * (Y (t + h₂) ω - u) < 0)
    (fun ω ↦ by simp [mul_inv_cancel_left₀ hh₁.ne', mul_inv_cancel_left₀ hh₂.ne'])
    (fun h hh d g ↦ by simpa only [↓reduceIte] using integral_levelCross_1d_lvl u hh d g)

private lemma exists_closed_neighborhood_subset_lvl {a b : ℝ} (hab : a ≤ b) {U : Set ℝ}
    (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U) :
    ∃ δ > 0, Set.Icc (a - δ) (b + δ) ⊆ U := by
  obtain ⟨δ, hδ_pos, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hU hab_U
  refine ⟨δ / 2, half_pos hδ_pos, fun x hx ↦ hsub (Metric.mem_thickening_iff.2 ?_)⟩
  by_cases hxa : x < a
  · exact ⟨a, Set.left_mem_Icc.2 hab,
      by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hx.1]⟩
  · by_cases hxb : b < x
    · exact ⟨b, Set.right_mem_Icc.2 hab,
        by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2]⟩
    · exact ⟨x, ⟨not_lt.1 hxa, not_lt.1 hxb⟩, by simp [hδ_pos]⟩

private lemma exists_uniform_diff_quotients_c2_two {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set ℝ} (hU : IsOpen U) (hU₁ : Set.Icc a₁ b₁ ⊆ U) (hU₂ : Set.Icc a₂ b₂ ⊆ U)
    {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂,
      ∀ t ∈ Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂, ∀ δ₁ δ₂ : ℝ,
      δ₁ ≠ 0 → δ₂ ≠ 0 → |δ₁| < δ → |δ₂| < δ →
        |δ₁⁻¹ * (r (s + δ₁) t - r s t) - r10 r s t| < ε ∧
        |δ₂⁻¹ * (r s (t + δ₂) - r s t) - r01 r s t| < ε ∧
        |(δ₁ * δ₂)⁻¹ * (r (s + δ₁) (t + δ₂) - r (s + δ₁) t - r s (t + δ₂) + r s t) -
          r11 r s t| < ε := by
  obtain ⟨hd10, hd01, hd11, _, _, hcr10, hcr01, hcr11⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  obtain ⟨d₁, hd₁_pos, hJ₁_sub⟩ := exists_closed_neighborhood_subset_lvl h₁ hU hU₁
  obtain ⟨d₂, hd₂_pos, hJ₂_sub⟩ := exists_closed_neighborhood_subset_lvl h₂ hU hU₂
  let d₀ := min d₁ d₂
  let J := Set.Icc (a₁ - d₀) (b₁ + d₀) ∪ Set.Icc (a₂ - d₀) (b₂ + d₀)
  have hJ_sub : J ⊆ U := Set.union_subset
    ((Set.Icc_subset_Icc (by linarith [min_le_left d₁ d₂]) (by linarith [min_le_left d₁ d₂])).trans
      hJ₁_sub)
    ((Set.Icc_subset_Icc (by linarith [min_le_right d₁ d₂])
      (by linarith [min_le_right d₁ d₂])).trans hJ₂_sub)
  have hJJ_comp : IsCompact (J ×ˢ J) := (isCompact_Icc.union isCompact_Icc).prod
    (isCompact_Icc.union isCompact_Icc)
  have hJJ_sub : J ×ˢ J ⊆ U ×ˢ U := Set.prod_mono hJ_sub hJ_sub
  intro ε hε
  obtain ⟨δ_10, hδ_10, hu10⟩ := Metric.uniformContinuousOn_iff.1
    (hJJ_comp.uniformContinuousOn_of_continuous (hcr10.mono hJJ_sub)) ε hε
  obtain ⟨δ_01, hδ_01, hu01⟩ := Metric.uniformContinuousOn_iff.1
    (hJJ_comp.uniformContinuousOn_of_continuous (hcr01.mono hJJ_sub)) ε hε
  obtain ⟨δ_11, hδ_11, hu11⟩ := Metric.uniformContinuousOn_iff.1
    (hJJ_comp.uniformContinuousOn_of_continuous (hcr11.mono hJJ_sub)) ε hε
  let δ := min d₀ (min δ_10 (min δ_01 δ_11))
  refine ⟨δ, by positivity, fun s hs t ht δ₁ δ₂ hδ₁_ne hδ₂_ne hδ₁ hδ₂ ↦ ?_⟩
  have hδ_le0 : δ ≤ d₀ := min_le_left _ _
  have hδ_le10 : δ ≤ δ_10 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le01 : δ ≤ δ_01 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le11 : δ ≤ δ_11 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hstep : ∀ {u c : ℝ}, u ∈ Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂ → |c| < δ →
      u ∈ J ∧ u + c ∈ J ∧ ∀ x ∈ Set.uIcc u (u + c), x ∈ J ∧ |x - u| ≤ |c| := by
    intro u c hu hc
    have hcd : |c| < d₀ := hc.trans_le hδ_le0
    have hseg : ∀ {lo hi : ℝ}, u ∈ Set.Icc lo hi →
        (u ∈ Set.Icc (lo - d₀) (hi + d₀) ∧ u + c ∈ Set.Icc (lo - d₀) (hi + d₀) ∧
          ∀ x ∈ Set.uIcc u (u + c), x ∈ Set.Icc (lo - d₀) (hi + d₀) ∧ |x - u| ≤ |c|) := by
      intro lo hi ⟨hlo, hhi⟩
      have huh : u + c ∈ Set.Icc (lo - d₀) (hi + d₀) :=
        ⟨by linarith [(abs_lt.1 hcd).1], by linarith [(abs_lt.1 hcd).2]⟩
      refine ⟨⟨by linarith [show 0 < d₀ by positivity], by linarith [show 0 < d₀ by positivity]⟩,
        huh, fun x hx ↦ ?_⟩
      rcases Set.mem_uIcc.1 hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact ⟨⟨by linarith [show 0 < d₀ by positivity], by linarith [huh.2]⟩,
          abs_le.2 ⟨by linarith [le_abs_self c], by linarith [le_abs_self c]⟩⟩
      · exact ⟨⟨by linarith [huh.1], by linarith [show 0 < d₀ by positivity]⟩,
          abs_le.2 ⟨by linarith [neg_le_abs c], by linarith [neg_le_abs c]⟩⟩
    rcases hu with hu1 | hu2
    · obtain ⟨a, b, c⟩ := hseg hu1
      exact ⟨Or.inl a, Or.inl b, fun x hx ↦ ⟨Or.inl (c x hx).1, (c x hx).2⟩⟩
    · obtain ⟨a, b, c⟩ := hseg hu2
      exact ⟨Or.inr a, Or.inr b, fun x hx ↦ ⟨Or.inr (c x hx).1, (c x hx).2⟩⟩
  obtain ⟨hsJ, hshJ, hseg_s⟩ := hstep hs hδ₁
  obtain ⟨htJ, hthJ, hseg_t⟩ := hstep ht hδ₂
  have mvt_1d : ∀ (g g' : ℝ → ℝ) (x y : ℝ), x ≠ y →
      (∀ z ∈ Set.uIcc x y, HasDerivAt g (g' z) z) →
      ∃ c ∈ Set.uIcc x y, (y - x)⁻¹ * (g y - g x) = g' c := fun g g' x y hne hdg ↦ by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' hxy
        (fun z hz ↦ (hdg z (by rwa [Set.uIcc_of_le hxy.le])).continuousAt.continuousWithinAt)
        (fun z hz ↦ hdg z (Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_le hxy.le).symm.subset hz))
      exact ⟨c, Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_le hxy.le).symm.subset hc,
        by rw [hceq, div_eq_inv_mul]⟩
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' hyx
        (fun z hz ↦ (hdg z (by rwa [Set.uIcc_of_ge hyx.le])).continuousAt.continuousWithinAt)
        (fun z hz ↦ hdg z (Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_ge hyx.le).symm.subset hz))
      refine ⟨c, Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_ge hyx.le).symm.subset hc, ?_⟩
      rw [hceq]; field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 hne.symm]; ring
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := mvt_1d (fun u ↦ r u t) (fun u ↦ r10 r u t) s (s + δ₁)
    (by intro h; exact hδ₁_ne (by linarith))
    (fun z hz ↦ hd10 z (hJ_sub (hseg_s z hz).1) t (hJ_sub htJ))
  obtain ⟨η₁, hη₁_mem, hη₁_eq⟩ := mvt_1d (fun v ↦ r s v) (fun v ↦ r01 r s v) t (t + δ₂)
    (by intro h; exact hδ₂_ne (by linarith))
    (fun z hz ↦ hd01 s (hJ_sub hsJ) z (hJ_sub (hseg_t z hz).1))
  obtain ⟨η₂, hη₂_mem, hη₂_eq⟩ := mvt_1d (fun v ↦ r (s + δ₁) v - r s v)
    (fun v ↦ r01 r (s + δ₁) v - r01 r s v) t (t + δ₂)
    (by intro h; exact hδ₂_ne (by linarith))
    (fun z hz ↦ (hd01 (s + δ₁) (hJ_sub hshJ) z (hJ_sub (hseg_t z hz).1)).sub
      (hd01 s (hJ_sub hsJ) z (hJ_sub (hseg_t z hz).1)))
  have hη₂J := hseg_t η₂ hη₂_mem
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := mvt_1d (fun u ↦ r01 r u η₂) (fun u ↦ r11 r u η₂) s (s + δ₁)
    (by intro h; exact hδ₁_ne (by linarith))
    (fun z hz ↦ hd11 z (hJ_sub (hseg_s z hz).1) η₂ (hJ_sub hη₂J.1))
  have hξ₁J := hseg_s ξ₁ hξ₁_mem
  have hη₁J := hseg_t η₁ hη₁_mem
  have hξ₂J := hseg_s ξ₂ hξ₂_mem
  simp only [add_sub_cancel_left] at hξ₁_eq hη₁_eq hη₂_eq hξ₂_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hξ₁_eq]
    simpa [Function.uncurry, Real.dist_eq] using
      hu10 (ξ₁, t) ⟨hξ₁J.1, htJ⟩ (s, t) ⟨hsJ, htJ⟩
        (by simp [Prod.dist_eq, Real.dist_eq, hξ₁J.2.trans_lt (hδ₁.trans_le hδ_le10)])
  · rw [hη₁_eq]
    simpa [Function.uncurry, Real.dist_eq] using
      hu01 (s, η₁) ⟨hsJ, hη₁J.1⟩ (s, t) ⟨hsJ, htJ⟩
        (by simp [Prod.dist_eq, Real.dist_eq, hη₁J.2.trans_lt (hδ₂.trans_le hδ_le01)])
  · rw [show (δ₁ * δ₂)⁻¹ * (r (s + δ₁) (t + δ₂) - r (s + δ₁) t - r s (t + δ₂) + r s t) =
        δ₁⁻¹ * (δ₂⁻¹ * ((r (s + δ₁) (t + δ₂) - r s (t + δ₂)) - (r (s + δ₁) t - r s t))) by ring,
      hη₂_eq, hξ₂_eq]
    simpa [Function.uncurry, Real.dist_eq] using
      hu11 (ξ₂, η₂) ⟨hξ₂J.1, hη₂J.1⟩ (s, t) ⟨hsJ, htJ⟩
        (by simp [Prod.dist_eq, Real.dist_eq, hξ₂J.2.trans_lt (hδ₁.trans_le hδ_le11),
          hη₂J.2.trans_lt (hδ₂.trans_le hδ_le11)])

private lemma norm_covMatrix_quadDiffVecLvl_sub_lt_two {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁)
    (h₂ : a₂ ≤ b₂) (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hU₁ : Set.Icc a₁ b₁ ⊆ U) (hU₂ : Set.Icc a₂ b₂ ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, ∀ δ₁ δ₂ : ℝ,
      δ₁ ≠ 0 → δ₂ ≠ 0 → |δ₁| < δ → |δ₂| < δ →
        ‖TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t δ₁ δ₂)) - kacCovQuad r s t‖ < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ u v, r u v = r v u := fun u v ↦ by simp_rw [hr, mul_comm]
  obtain ⟨δ, hδ_pos, hdq⟩ :=
    exists_uniform_diff_quotients_c2_two h₁ h₂ hU hU₁ hU₂ hr_symm hcov_reg ε hε
  refine ⟨δ, hδ_pos, fun s hs t ht δ₁ δ₂ hδ₁_ne hδ₂_ne hδ₁ hδ₂ ↦ ?_⟩
  obtain ⟨hgW, hm_coord, _⟩ := hasGaussianLaw_and_mean_quadDiffVecLvl hY hmean s t δ₁ δ₂
  have hmem_coord : ∀ α, MemLp (fun ω ↦ quadDiffVecLvl Y s t δ₁ δ₂ ω α) 2 P := fun α ↦ by
    simpa using hgW.memLp_two.continuousLinearMap_comp
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ)
  have hcov_entry : ∀ α β : Fin 2 ⊕ Fin 2,
      TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t δ₁ δ₂)) α β =
        ∫ ω, quadDiffVecLvl Y s t δ₁ δ₂ ω α * quadDiffVecLvl Y s t δ₁ δ₂ ω β ∂P := fun α β ↦ by
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hgW.aemeasurable]
    change cov[fun ω ↦ quadDiffVecLvl Y s t δ₁ δ₂ ω α,
      fun ω ↦ quadDiffVecLvl Y s t δ₁ δ₂ ω β; P] = _
    rw [covariance_eq_sub (hmem_coord α) (hmem_coord β), hm_coord α, hm_coord β, mul_zero,
      sub_zero]; rfl
  have hint_mul : ∀ u v, Integrable (fun ω ↦ Y u ω * Y v ω) P := fun u v ↦
    (hY.hasGaussianLaw_eval u).memLp_two.integrable_mul (hY.hasGaussianLaw_eval v).memLp_two
  have hdiff_r : ∀ u v h, ∫ ω, Y u ω * (h⁻¹ * (Y (v + h) ω - Y v ω)) ∂P =
      h⁻¹ * (r u (v + h) - r u v) := fun u v h ↦ by
    rw [show (fun ω ↦ Y u ω * (h⁻¹ * (Y (v + h) ω - Y v ω))) =
        fun ω ↦ h⁻¹ * (Y u ω * Y (v + h) ω - Y u ω * Y v ω) by ext ω; ring,
      integral_const_mul, integral_sub (hint_mul u (v + h)) (hint_mul u v), ← hr, ← hr]
  have hdiff_l : ∀ u v h, ∫ ω, (h⁻¹ * (Y (u + h) ω - Y u ω)) * Y v ω ∂P =
      h⁻¹ * (r v (u + h) - r v u) := fun u v h ↦ by
    rw [show (fun ω ↦ (h⁻¹ * (Y (u + h) ω - Y u ω)) * Y v ω) =
      fun ω ↦ Y v ω * (h⁻¹ * (Y (u + h) ω - Y u ω)) by ext ω; ring, hdiff_r]
  have hdiff_2 : ∀ u v a₁ a₂,
      ∫ ω, (a₁⁻¹ * (Y (u + a₁) ω - Y u ω)) * (a₂⁻¹ * (Y (v + a₂) ω - Y v ω)) ∂P =
        (a₁ * a₂)⁻¹ * (r (u + a₁) (v + a₂) - r (u + a₁) v - r u (v + a₂) + r u v) :=
    fun u v a₁ a₂ ↦ by
      rw [show (fun ω ↦ (a₁⁻¹ * (Y (u + a₁) ω - Y u ω)) * (a₂⁻¹ * (Y (v + a₂) ω - Y v ω))) =
          fun ω ↦ (a₁ * a₂)⁻¹ * ((Y (u + a₁) ω * Y (v + a₂) ω - Y (u + a₁) ω * Y v ω) -
            (Y u ω * Y (v + a₂) ω - Y u ω * Y v ω)) by ext ω; ring,
        integral_const_mul,
        integral_sub (f := fun ω ↦ Y (u + a₁) ω * Y (v + a₂) ω - Y (u + a₁) ω * Y v ω)
          (g := fun ω ↦ Y u ω * Y (v + a₂) ω - Y u ω * Y v ω)
          ((hint_mul (u + a₁) (v + a₂)).sub (hint_mul (u + a₁) v))
          ((hint_mul u (v + a₂)).sub (hint_mul u v)),
        integral_sub (hint_mul (u + a₁) (v + a₂)) (hint_mul (u + a₁) v),
        integral_sub (hint_mul u (v + a₂)) (hint_mul u v), ← hr, ← hr, ← hr, ← hr]; ring
  obtain ⟨_, hd01_ss, hd11_ss⟩ := hdq s (Or.inl hs) s (Or.inl hs) δ₁ δ₁ hδ₁_ne hδ₁_ne hδ₁ hδ₁
  obtain ⟨_, hd01_st, hd11_st⟩ := hdq s (Or.inl hs) t (Or.inr ht) δ₁ δ₂ hδ₁_ne hδ₂_ne hδ₁ hδ₂
  obtain ⟨_, hd01_ts, hd11_ts⟩ := hdq t (Or.inr ht) s (Or.inl hs) δ₂ δ₁ hδ₂_ne hδ₁_ne hδ₂ hδ₁
  obtain ⟨_, hd01_tt, hd11_tt⟩ := hdq t (Or.inr ht) t (Or.inr ht) δ₂ δ₂ hδ₂_ne hδ₂_ne hδ₂ hδ₂
  rw [Matrix.norm_lt_iff hε]; intro α β; rw [Matrix.sub_apply, hcov_entry α β, Real.norm_eq_abs]
  rcases α with i | i <;> rcases β with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [quadDiffVecLvl, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, kacCovQuad_def,
      kacCovBlock11_def, kacCovBlock12_def, kacCovBlock22_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply]
  · change |∫ ω, Y s ω * Y s ω ∂P - r s s| < ε; rw [← hr s s, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y s ω * Y t ω ∂P - r s t| < ε; rw [← hr s t, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y t ω * Y s ω ∂P - r t s| < ε; rw [← hr t s, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y t ω * Y t ω ∂P - r t t| < ε; rw [← hr t t, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y s ω * (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) ∂P - r01 r s s| < ε
    rw [hdiff_r]; exact hd01_ss
  · change |∫ ω, Y s ω * (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) ∂P - r01 r s t| < ε
    rw [hdiff_r]; exact hd01_st
  · change |∫ ω, Y t ω * (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) ∂P - r01 r t s| < ε
    rw [hdiff_r]; exact hd01_ts
  · change |∫ ω, Y t ω * (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) ∂P - r01 r t t| < ε
    rw [hdiff_r]; exact hd01_tt
  · change |∫ ω, (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) * Y s ω ∂P - r01 r s s| < ε
    rw [hdiff_l]; exact hd01_ss
  · change |∫ ω, (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) * Y t ω ∂P - r01 r t s| < ε
    rw [hdiff_l]; exact hd01_ts
  · change |∫ ω, (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) * Y s ω ∂P - r01 r s t| < ε
    rw [hdiff_l]; exact hd01_st
  · change |∫ ω, (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) * Y t ω ∂P - r01 r t t| < ε
    rw [hdiff_l]; exact hd01_tt
  · change |∫ ω, (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) *
      (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) ∂P - r11 r s s| < ε
    rw [hdiff_2]; exact hd11_ss
  · change |∫ ω, (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) *
      (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) ∂P - r11 r s t| < ε
    rw [hdiff_2]; exact hd11_st
  · change |∫ ω, (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) *
      (δ₁⁻¹ * (Y (s + δ₁) ω - Y s ω)) ∂P - r11 r t s| < ε
    rw [hdiff_2]; exact hd11_ts
  · change |∫ ω, (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) *
      (δ₂⁻¹ * (Y (t + δ₂) ω - Y t ω)) ∂P - r11 r t t| < ε
    rw [hdiff_2]; exact hd11_tt

private lemma unif_comp_closed_open_lvl2 {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) {S V : Set E} (hS : IsClosed S) (hV : IsOpen V)
    {Φ : E → ℝ} (hΦ : ContinuousOn Φ (S ∩ V)) {g₀ : X → E} (hg₀ : ContinuousOn g₀ K)
    (hmaps₀ : Set.MapsTo g₀ K (S ∩ V)) {g : ℕ → X → E} (hgS : ∀ n, ∀ x ∈ K, g n x ∈ S)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, dist (g n x) (g₀ x) < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, g n x ∈ V ∧ |Φ (g n x) - Φ (g₀ x)| < ε := by
  have himg := hK.image_of_continuousOn hg₀
  have hsub_V : g₀ '' K ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact (hmaps₀ hx).2
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := himg.exists_cthickening_subset_open hV hsub_V
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 ((himg.cthickening.inter_right
    hS).uniformContinuousOn_of_continuous (hΦ.mono fun _ hy ↦ ⟨hy.2, hr₀_sub hy.1⟩)) ε hε
  obtain ⟨N, hN⟩ := hg (min r₀ δ) (lt_min hr₀_pos hδ_pos)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hd := hN n hn x hx
  have hmem_n : g n x ∈ Metric.cthickening r₀ (g₀ '' K) ∩ S :=
    ⟨Metric.mem_cthickening_of_dist_le (g n x) (g₀ x) r₀ (g₀ '' K) ⟨x, hx, rfl⟩
      (hd.le.trans (min_le_left _ _)), hgS n x hx⟩
  have hmem_0 : g₀ x ∈ Metric.cthickening r₀ (g₀ '' K) ∩ S :=
    ⟨Metric.self_subset_cthickening _ (Set.mem_image_of_mem g₀ hx), (hmaps₀ hx).1⟩
  exact ⟨hr₀_sub hmem_n.1, by
    simpa [Real.dist_eq] using hδ _ hmem_n _ hmem_0 (hd.trans_le (min_le_right _ _))⟩

private lemma tendsto_quad_diffQuotient_two_aux {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hU₁ : Set.Icc a₁ b₁ ⊆ U) (hU₂ : Set.Icc a₂ b₂ ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, (kacCovQuad r s t).PosDef)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (u : ℝ) {dens : ℝ → ℝ → ℝ}
    (hΦ₀ : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
      quadKernelAux S u (kacCovQuad r s t) 0 0 = dens s t)
    {probEv : ℝ → ℝ → ℝ → ℝ → Ω → Prop}
    (hmeas_eq : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → 0 < δ₂ →
      (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t δ₁ δ₂))).PosDef →
      (δ₁ * δ₂)⁻¹ * (P {ω | probEv s t δ₁ δ₂ ω}).toReal =
        quadKernelAux S u (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t δ₁ δ₂))) δ₁ δ₂) :
    ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ j < 2 ^ p, ∀ k < 2 ^ p,
      |(((b₁ - a₁) / (2 ^ p : ℝ)) * ((b₂ - a₂) / (2 ^ p : ℝ)))⁻¹ *
          (P {ω | probEv (Real.dyadicGridPoint a₁ b₁ p j) (Real.dyadicGridPoint a₂ b₂ p k)
            ((b₁ - a₁) / (2 ^ p : ℝ)) ((b₂ - a₂) / (2 ^ p : ℝ)) ω}).toReal -
        dens (Real.dyadicGridPoint a₁ b₁ p j) (Real.dyadicGridPoint a₂ b₂ p k)| < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  let K : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  let E_param := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ
  let S_closed : Set E_param := {e | e.1.IsHermitian}
  let V_open : Set E_param :=
    {e | ∀ x : Fin 2 ⊕ Fin 2 → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ e.1 *ᵥ x)}
  have hS_closed : IsClosed S_closed :=
    isClosed_eq continuous_fst.matrix_conjTranspose continuous_fst
  have hV_open : IsOpen V_open :=
    (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin 2 ⊕ Fin 2) (𝕜 := ℝ)).preimage
      continuous_fst
  let step₁ : ℕ → ℝ := fun p ↦ (b₁ - a₁) / (2 ^ p : ℝ)
  let step₂ : ℕ → ℝ := fun p ↦ (b₂ - a₂) / (2 ^ p : ℝ)
  let g₀ : ℝ × ℝ → E_param := fun x ↦ (kacCovQuad r x.1 x.2, 0, 0)
  let g_seq : ℕ → ℝ × ℝ → E_param := fun p x ↦
    (TauCeti.covMatrix (P.map (quadDiffVecLvl Y x.1 x.2 (step₁ p) (step₂ p))), step₁ p, step₂ p)
  have hg₀_cont : ContinuousOn g₀ K :=
    ((continuousOn_kacCovQuad hU hr_symm hcov_reg).mono
      (Set.prod_mono hU₁ hU₂)).prodMk (continuousOn_const.prodMk continuousOn_const)
  have hg₀_maps : Set.MapsTo g₀ K (S_closed ∩ V_open) := fun x hx ↦
    ⟨(hpos x.1 hx.1 x.2 hx.2).isHermitian,
      fun v hv ↦ (hpos x.1 hx.1 x.2 hx.2).re_dotProduct_pos hv⟩
  have hgS : ∀ p, ∀ x ∈ K, g_seq p x ∈ S_closed := fun p x _ ↦ by
    have : IsGaussian (P.map (quadDiffVecLvl Y x.1 x.2 (step₁ p) (step₂ p))) :=
      (hasGaussianLaw_and_mean_quadDiffVecLvl hY hmean x.1 x.2 (step₁ p) (step₂ p)).1.isGaussian_map
    exact (TauCeti.posSemidef_covMatrix _ IsGaussian.memLp_two_id).isHermitian
  have hg_unif : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ x ∈ K, dist (g_seq p x) (g₀ x) < ε := by
    intro ε hε
    obtain ⟨δ_dq, hδ_dq_pos, hdq⟩ :=
      norm_covMatrix_quadDiffVecLvl_sub_lt_two hab₁.le hab₂.le hY hmean hr hU hU₁ hU₂ hcov_reg hε
    let L_max := max (b₁ - a₁) (b₂ - a₂)
    have hL_pos : 0 < L_max := lt_max_of_lt_left (sub_pos.2 hab₁)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (lt_min hδ_dq_pos hε) hL_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun p hp ⟨s, t⟩ hx ↦ ?_⟩
    have hmax_lt : L_max / (2 ^ p : ℝ) < min δ_dq ε := by
      have hpow : (2 ^ N : ℝ) ≤ (2 ^ p : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
      have hle := div_le_div_of_nonneg_left hL_pos.le (by positivity : (0 : ℝ) < 2 ^ N) hpow
      have hm := (mul_lt_mul_of_pos_left hN hL_pos).trans_eq
        (mul_div_cancel₀ (min δ_dq ε) hL_pos.ne')
      exact hle.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)
    have hh₁_pos : 0 < step₁ p := div_pos (sub_pos.2 hab₁) (by positivity)
    have hh₂_pos : 0 < step₂ p := div_pos (sub_pos.2 hab₂) (by positivity)
    have hh₁_lt : step₁ p < min δ_dq ε :=
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt hmax_lt
    have hh₂_lt : step₂ p < min δ_dq ε :=
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt hmax_lt
    have hm_err := hdq s hx.1 t hx.2 (step₁ p) (step₂ p) hh₁_pos.ne' hh₂_pos.ne'
      (by rw [abs_of_pos hh₁_pos]; exact hh₁_lt.trans_le (min_le_left _ _))
      (by rw [abs_of_pos hh₂_pos]; exact hh₂_lt.trans_le (min_le_left _ _))
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨by simpa [g_seq, g₀, dist_eq_norm] using hm_err,
      by simpa [g_seq, g₀, Real.dist_eq, abs_of_pos hh₁_pos] using
        hh₁_lt.trans_le (min_le_right _ _),
      by simpa [g_seq, g₀, Real.dist_eq, abs_of_pos hh₂_pos] using
        hh₂_lt.trans_le (min_le_right _ _)⟩
  intro ε hε
  obtain ⟨p₁, hp₁⟩ := unif_comp_closed_open_lvl2 (isCompact_Icc.prod isCompact_Icc) hS_closed
    hV_open (fun e₀ ⟨heH, hepos⟩ ↦ (continuousAt_quadKernelAux S u
      (Matrix.PosDef.of_dotProduct_mulVec_pos heH fun v hv ↦ hepos v hv)).continuousWithinAt)
    hg₀_cont hg₀_maps hgS hg_unif ε hε
  refine ⟨p₁, fun p hp j hj_lt k hk_lt ↦ ?_⟩
  let s := Real.dyadicGridPoint a₁ b₁ p j
  let t := Real.dyadicGridPoint a₂ b₂ p k
  have hx_K : (s, t) ∈ K := ⟨Real.dyadicGridPoint_mem_Icc hab₁.le p (by omega),
    Real.dyadicGridPoint_mem_Icc hab₂.le p (by omega)⟩
  obtain ⟨hV_mem, herr⟩ := hp₁ p hp (s, t) hx_K
  have hM_pos : (TauCeti.covMatrix (P.map (quadDiffVecLvl Y s t (step₁ p) (step₂ p)))).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (hgS p (s, t) hx_K) fun v hv ↦ hV_mem v hv
  have hh₁_pos : 0 < step₁ p := div_pos (sub_pos.2 hab₁) (by positivity)
  have hh₂_pos : 0 < step₂ p := div_pos (sub_pos.2 hab₂) (by positivity)
  rw [hmeas_eq s hx_K.1 t hx_K.2 (step₁ p) (step₂ p) hh₁_pos hh₂_pos hM_pos,
    ← hΦ₀ s hx_K.1 t hx_K.2]
  exact herr

/-- Uniform convergence of 2-point dyadic strict-upcrossing difference-quotient probabilities on
disjoint compact intervals `[a₁, b₁]` and `[a₂, b₂]` to `upcrossingDensity2 r u`. -/
theorem tendsto_dyadic_upcross_diffQuotient_two {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)) (u : ℝ) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hU₁ : Set.Icc a₁ b₁ ⊆ U) (hU₂ : Set.Icc a₂ b₂ ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, (kacCovQuad r s t).PosDef) :
    ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ j < 2 ^ p, ∀ k < 2 ^ p,
      |(((b₁ - a₁) / (2 ^ p : ℝ)) * ((b₂ - a₂) / (2 ^ p : ℝ)))⁻¹ *
          (P {ω | Y (Real.dyadicGridPoint a₁ b₁ p j) ω < u ∧
            u < Y (Real.dyadicGridPoint a₁ b₁ p j + (b₁ - a₁) / (2 ^ p : ℝ)) ω ∧
            Y (Real.dyadicGridPoint a₂ b₂ p k) ω < u ∧
            u < Y (Real.dyadicGridPoint a₂ b₂ p k + (b₂ - a₂) / (2 ^ p : ℝ)) ω}).toReal -
        upcrossingDensity2 r u (Real.dyadicGridPoint a₁ b₁ p j)
          (Real.dyadicGridPoint a₂ b₂ p k)| < ε :=
  tendsto_quad_diffQuotient_two_aux hab₁ hab₂ hY hmean hr hU hU₁ hU₂ hcov_reg hpos
    quadPosCone u
    (fun s hs t ht ↦ quadKernelAux_zero_upcross u fun hst ↦ by
      subst hst; exact Set.disjoint_left.1 hdisj hs ht)
    fun _ _ _ _ _ _ h₁ h₂ hM ↦ measure_quad_upcross_eq_quadKernelAux u hY hmean h₁ h₂ hM

/-- Uniform convergence of 2-point dyadic level-crossing difference-quotient probabilities on
disjoint compact intervals `[a₁, b₁]` and `[a₂, b₂]` to `levelCrossingDensity2 r u`. -/
theorem tendsto_dyadic_levelCross_diffQuotient_two {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁)
    (hab₂ : a₂ < b₂) (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)) (u : ℝ)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U)
    (hU₁ : Set.Icc a₁ b₁ ⊆ U) (hU₂ : Set.Icc a₂ b₂ ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, (kacCovQuad r s t).PosDef) :
    ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ j < 2 ^ p, ∀ k < 2 ^ p,
      |(((b₁ - a₁) / (2 ^ p : ℝ)) * ((b₂ - a₂) / (2 ^ p : ℝ)))⁻¹ *
          (P {ω | (Y (Real.dyadicGridPoint a₁ b₁ p j) ω - u) *
              (Y (Real.dyadicGridPoint a₁ b₁ p j + (b₁ - a₁) / (2 ^ p : ℝ)) ω - u) < 0 ∧
            (Y (Real.dyadicGridPoint a₂ b₂ p k) ω - u) *
              (Y (Real.dyadicGridPoint a₂ b₂ p k + (b₂ - a₂) / (2 ^ p : ℝ)) ω - u) < 0}).toReal -
        levelCrossingDensity2 r u (Real.dyadicGridPoint a₁ b₁ p j)
          (Real.dyadicGridPoint a₂ b₂ p k)| < ε :=
  tendsto_quad_diffQuotient_two_aux hab₁ hab₂ hY hmean hr hU hU₁ hU₂ hcov_reg hpos
    Set.univ u
    (fun s hs t ht ↦ quadKernelAux_zero_cross u fun hst ↦ by
      subst hst; exact Set.disjoint_left.1 hdisj hs ht)
    fun _ _ _ _ _ _ h₁ h₂ hM ↦ measure_quad_levelCross_eq_quadKernelAux u hY hmean h₁ h₂ hM

end QuadDiffQuotients

end ProbabilityTheory

end
