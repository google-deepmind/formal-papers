module

public import PaperLib.Analysis.Complex.DiskPoissonIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Interior Dirichlet Energy and Dirichlet's Variational Principle on the Unit Disk

Extended-valued interior Dirichlet integral `E(u) = (2π)⁻¹ ∬_𝔻 ‖∇u(z)‖² dx dy` on the open unit
disk `𝔻 = Metric.ball (0 : ℂ) 1`, exact polar-Fourier Parseval decomposition on `C¹(𝔻)`, and
Dirichlet's variational principle equating the minimum interior Dirichlet energy over
`C(𝔻̄) ∩ C¹(𝔻)` extensions of a continuous boundary function `f` with the boundary `H^{1/2}`
Dirichlet energy `circleDirichletEnergy f`, together with uniqueness of the harmonic minimizer and
Pythagorean Dirichlet orthogonality, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.diskDirichletEnergy`: extended-valued interior Dirichlet integral
  `E(u) = (2π)⁻¹ ∫⁻_{z ∈ 𝔻} ‖fderiv ℝ u z‖² ∂volume` in `ℝ≥0∞`.
* `PaperLib.Complex.dirichletAdmissibleSet`: the variational class
  `M(f) = { u : ℂ → ℝ | ContinuousOn u 𝔻̄ ∧ ContDiffOn ℝ 1 u 𝔻 ∧ ∀ θ, u (e^{iθ}) = f θ }`.
* `PaperLib.Complex.minDiskDirichletEnergy`: the minimal Dirichlet energy
  `⨅ u ∈ M(f), diskDirichletEnergy u` in `ℝ≥0∞`.

## Main results

* `PaperLib.Complex.opNorm_sq_eq_add_sq_of_norm_eq_one`,
  `PaperLib.Complex.norm_fderiv_sq_eq_add_partial_sq`: orthonormal frame and Cartesian gradient
  formulas for `‖fderiv ℝ u z‖²`.
* `PaperLib.Complex.diskDirichletEnergy_eq_polar_fourier`: exact polar-Fourier Parseval identity
  for `diskDirichletEnergy u` on `C¹(𝔻)` functions.
* `PaperLib.Complex.diskDirichletEnergy_diskPoissonIntegral`,
  `PaperLib.Complex.circleDirichletEnergy_le_diskDirichletEnergy`,
  `PaperLib.Complex.minDiskDirichletEnergy_eq`: Dirichlet's variational principle on `𝔻`.
* `PaperLib.Complex.eqOn_diskPoissonIntegral_of_diskDirichletEnergy_eq`: uniqueness of the
  Dirichlet-energy-minimizing extension for finite-energy continuous boundary data.
* `PaperLib.Complex.diskDirichletEnergy_add_of_eq_zero_on_sphere`: exact Pythagorean orthogonality
  `E(P[f] + g) = E(P[f]) + E(g)` for all `g ∈ M(0)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  Chapter 2, ISBN 978-0-8218-4974-3.
* W. T. Ross, "The classical Dirichlet space", in *Recent Advances in Operator-Related Function
  Theory*, Contemp. Math. **393**, AMS, 2006, 171–197, doi:10.1090/conm/393/07379.
* J. Douglas, "Solution of the problem of Plateau", *Trans. Amer. Math. Soc.* **33** (1931),
  263–321, doi:10.2307/1989472.
* Holger Boche, Volker Pohl, H. Vincent Poor, *Arithmetic Complexity of Solutions of the
  Dirichlet Problem*, arXiv:2601.06954 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory InnerProductSpace Metric
open _root_.AddCircle hiding realCosCoeff realSinCoeff realFourierPartialSum
  realCosCoeff_add realSinCoeff_add realCosCoeff_smul realSinCoeff_smul
  realCosCoeff_congr_ae realSinCoeff_congr_ae realCosCoeff_zero_fun
  realSinCoeff_zero realFourierPartialSum_apply continuous_realFourierPartialSum
open scoped ENNReal NNReal Real

namespace PaperLib

namespace Complex

open PaperLib.AddCircle

local instance instFactTwoPiPosDirichlet : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

private lemma homeomorphCircle'_coe_exp (τ : ℝ) :
    ((_root_.AddCircle.homeomorphCircle' (τ : AddCircle (2 * Real.pi)) : Circle) : ℂ) =
      _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) := by rfl

/-! ### Part 1: Interior Dirichlet Energy and Polar-Fourier Decomposition -/

/-- Extended-valued interior Dirichlet energy on the open unit disk `𝔻 = Metric.ball (0 : ℂ) 1`:
`E(u) = (2π)⁻¹ ∫⁻_{z ∈ 𝔻} ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume`. -/
def diskDirichletEnergy (u : ℂ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ *
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume

/-- Integral representation of the interior Dirichlet energy `diskDirichletEnergy`. -/
theorem diskDirichletEnergy_eq_lintegral (u : ℂ → ℝ) :
    diskDirichletEnergy u = ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume := by rfl

/-- The interior Dirichlet energy of a constant function is `0`. -/
@[simp] theorem diskDirichletEnergy_const (c : ℝ) : diskDirichletEnergy (fun _ ↦ c) = 0 := by
  simp [diskDirichletEnergy]

/-- The interior Dirichlet energy of the zero function is `0`. -/
@[simp] theorem diskDirichletEnergy_zero : diskDirichletEnergy 0 = 0 :=
  diskDirichletEnergy_const 0

/-- Congruence of `diskDirichletEnergy` for functions equal on the open unit disk `𝔻`. -/
theorem diskDirichletEnergy_congr_ball {u v : ℂ → ℝ}
    (h : Set.EqOn u v (Metric.ball (0 : ℂ) 1)) :
    diskDirichletEnergy u = diskDirichletEnergy v := by
  unfold diskDirichletEnergy; congr 1
  refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
  have hev : u =ᶠ[nhds z] v := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ h hw
  rw [hev.fderiv_eq]

/-- Quadratic homogeneity of `diskDirichletEnergy` under scalar multiplication on `C¹(𝔻)`. -/
theorem diskDirichletEnergy_const_mul (c : ℝ) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1)) :
    diskDirichletEnergy (fun z ↦ c * u z) = ENNReal.ofReal (c ^ 2) * diskDirichletEnergy u := by
  unfold diskDirichletEnergy
  have hmeas : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2)).aemeasurable
      isOpen_ball.measurableSet
  have hcongr : (∫⁻ z in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal (‖fderiv ℝ (fun w ↦ c * u w) z‖ ^ 2)) =
      ∫⁻ z in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) :=
    setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
      have hd : DifferentiableAt ℝ u z :=
        (hu.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      rw [(hd.hasFDerivAt.const_mul c).fderiv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ENNReal.ofReal_mul (sq_nonneg c)]
  rw [hcongr, lintegral_const_mul'' _ hmeas]; ac_rfl

/-- Orthonormal frame identity for real continuous linear functionals on `ℂ`: for any `e : ℂ` with
`‖e‖ = 1`, `‖L‖ ^ 2 = (L e) ^ 2 + (L (I * e)) ^ 2`. In particular, for `e = 1`,
`‖fderiv ℝ u z‖ ^ 2 = (∂_x u(z)) ^ 2 + (∂_y u(z)) ^ 2 = ‖grad u(z)‖²_{ℝ²}`. -/
theorem opNorm_sq_eq_add_sq_of_norm_eq_one (L : ℂ →L[ℝ] ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    ‖L‖ ^ 2 = L e ^ 2 + L (_root_.Complex.I * e) ^ 2 := by
  have hee : e * star e = 1 := by
    rw [_root_.Complex.star_def, _root_.Complex.mul_conj, _root_.Complex.normSq_eq_norm_sq, he,
      one_pow, _root_.Complex.ofReal_one]
  have hdecomp : ∀ w : ℂ,
      let a := (w * star e).re
      let b := (w * star e).im
      w = a • e + b • (_root_.Complex.I * e) ∧ ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := fun w ↦ by
    set q := w * star e
    have hmul : q * e = w := by
      have hse : star e * e = 1 := by rw [mul_comm, hee]
      calc q * e = w * (star e * e) := mul_assoc w (star e) e
        _ = w := by rw [hse, mul_one]
    refine ⟨?_, ?_⟩
    · calc w = q * e := hmul.symm
        _ = ((q.re : ℂ) + (q.im : ℂ) * _root_.Complex.I) * e := by rw [_root_.Complex.re_add_im]
        _ = q.re • e + q.im • (_root_.Complex.I * e) := by
            simp only [_root_.Complex.real_smul]; ring
    · have hnq : ‖q‖ = ‖w‖ := by
        calc ‖q‖ = ‖w‖ * ‖star e‖ := norm_mul w (star e)
          _ = ‖w‖ := by rw [norm_star, he, mul_one]
      rw [← hnq, _root_.Complex.sq_norm, _root_.Complex.normSq_apply]; ring
  apply le_antisymm
  · have hbound : ‖L‖ ≤ Real.sqrt (L e ^ 2 + L (_root_.Complex.I * e) ^ 2) := by
      refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun w ↦ ?_
      obtain ⟨hw, hnw⟩ := hdecomp w
      set a := (w * star e).re
      set b := (w * star e).im
      have hLw : L w = a * L e + b * L (_root_.Complex.I * e) := by
        conv_lhs => rw [hw]
        simp only [map_add, map_smul, smul_eq_mul]
      rw [Real.norm_eq_abs, hLw]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), hnw]
      nlinarith [sq_nonneg (a * L (_root_.Complex.I * e) - b * L e)]
    exact (pow_le_pow_left₀ (norm_nonneg L) hbound 2).trans_eq (Real.sq_sqrt (by positivity))
  · set S := L e ^ 2 + L (_root_.Complex.I * e) ^ 2
    by_cases hS : S = 0
    · rw [hS]; exact sq_nonneg _
    · have hSpos : 0 < S := lt_of_le_of_ne (by positivity) (Ne.symm hS)
      let w : ℂ := (L e) • e + (L (_root_.Complex.I * e)) • (_root_.Complex.I * e)
      have hwe : w * star e =
          ((L e : ℝ) : ℂ) + ((L (_root_.Complex.I * e) : ℝ) : ℂ) * _root_.Complex.I := by
        calc w * star e
            = ((L e : ℝ) : ℂ) * (e * star e) +
                ((L (_root_.Complex.I * e) : ℝ) : ℂ) * _root_.Complex.I * (e * star e) := by
              dsimp only [w]; simp only [_root_.Complex.real_smul]; ring
          _ = ((L e : ℝ) : ℂ) + ((L (_root_.Complex.I * e) : ℝ) : ℂ) * _root_.Complex.I := by
              rw [hee, mul_one, mul_one]
      have hnw : ‖w‖ = Real.sqrt S := by
        have hsq : ‖w‖ ^ 2 = S := by
          obtain ⟨_, h2⟩ := hdecomp w
          rw [h2, hwe]; simp [S]
        rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
      have hLw : L w = S := by
        dsimp only [w, S]
        simp only [map_add, map_smul, smul_eq_mul, sq]
      have hle := L.le_opNorm w
      rw [Real.norm_eq_abs, hLw, abs_of_pos hSpos, hnw] at hle
      have hsq := pow_le_pow_left₀ hSpos.le hle 2
      rw [mul_pow, Real.sq_sqrt hSpos.le] at hsq
      nlinarith [hSpos]

/-- Cartesian partial-derivative formula `‖fderiv ℝ u z‖² = (∂_x u(z))² + (∂_y u(z))²`. -/
theorem norm_fderiv_sq_eq_add_partial_sq (u : ℂ → ℝ) (z : ℂ) :
    ‖fderiv ℝ u z‖ ^ 2 = (fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z _root_.Complex.I) ^ 2 := by
  simpa using opNorm_sq_eq_add_sq_of_norm_eq_one (fderiv ℝ u z) (e := 1) norm_one


private lemma radialCoeff_zero (u : ℂ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    radialCosCoeff u n 0 = 0 ∧ radialSinCoeff u n 0 = 0 := by
  rw [radialCosCoeff_zero_right, radialSinCoeff_zero_right]
  have hne : n ≠ 0 := by omega
  simp [hne]

private lemma continuousOn_radialCoeff {u : ℂ → ℝ}
    (hcont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1)) (n : ℕ) :
    ContinuousOn (radialCosCoeff u n) (Set.Icc 0 1) ∧
      ContinuousOn (radialSinCoeff u n) (Set.Icc 0 1) := by
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hcont
  have hhelper : ∀ (w : AddCircle (2 * Real.pi) → ℝ), Continuous w → (∀ θ, |w θ| ≤ 1) →
      ContinuousOn (fun r : ℝ ↦ 2 * ∫ θ : AddCircle (2 * Real.pi),
        u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) * w θ
          ∂haarAddCircle) (Set.Icc 0 1) := by
    intro w hw hwb
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun s hs hrs ↦ ?_⟩
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : AddCircle (2 * Real.pi),
        (t : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ) ∈
          Metric.closedBall (0 : ℂ) 1 := fun t ht θ ↦ by
      simp [abs_of_nonneg ht.1, Circle.norm_coe, ht.2]
    have hint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Integrable (fun θ : AddCircle (2 * Real.pi) ↦
          u ((t : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) * w θ)
          haarAddCircle := fun t ht ↦ by
      refine (Continuous.mul ?_ hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      exact hcont.comp_continuous (by fun_prop) (hmem t ht)
    rw [Real.dist_eq, ← mul_sub, ← integral_sub (hint s hs) (hint r hr), abs_mul,
      abs_of_pos two_pos]
    have hpt : ∀ θ : AddCircle (2 * Real.pi),
        |u ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) * w θ -
          u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) * w θ| ≤
          ε / 3 := fun θ ↦ by
      rw [← sub_mul, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hwb θ)).trans ?_
      have hdist : dist ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))
          ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) < δ := by
        rw [dist_eq_norm, ← sub_mul, norm_mul, Circle.norm_coe, mul_one,
          ← _root_.Complex.ofReal_sub, _root_.Complex.norm_real, Real.norm_eq_abs]
        simpa [Real.dist_eq] using hrs
      exact (hd _ (hmem s hs θ) _ (hmem r hr θ) hdist).le
    have hint_le : |∫ θ,
      (u ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) * w θ -
        u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) * w θ)
        ∂haarAddCircle| ≤ ε / 3 :=
      (abs_integral_le_integral_abs).trans
        ((integral_mono ((hint s hs).sub (hint r hr)).abs (integrable_const (ε / 3)) hpt).trans_eq
          (by simp))
    linarith
  refine ⟨?_, ?_⟩
  · exact (hhelper (realCosMode n) (continuous_realCosMode n) (abs_realCosMode_le_one n)).congr
      fun r _ ↦ by rw [radialCosCoeff_eq_realCosCoeff, realCosCoeff_eq_integral]
  · exact (hhelper (realSinMode n) (continuous_realSinMode n) (abs_realSinMode_le_one n)).congr
      fun r _ ↦ by rw [radialSinCoeff_eq_realSinCoeff, realSinCoeff_eq_integral]

private def radialDerivFun (u : ℂ → ℝ) (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  fderiv ℝ u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))
    ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)

private def tangDerivFun (u : ℂ → ℝ) (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  fderiv ℝ u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))
    (_root_.Complex.I * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))

private lemma hasDerivAt_radialCoeff {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1)) (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (radialCosCoeff u n) (realCosCoeff (radialDerivFun u r) n) r ∧
      HasDerivAt (radialSinCoeff u n) (realSinCoeff (radialDerivFun u r) n) r := by
  have hcf : ContinuousOn (fun z : ℂ ↦ fderiv ℝ u z) (Metric.ball (0 : ℂ) 1) :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  set δ := min r (1 - r) / 2
  have hδ : 0 < δ := half_pos (lt_min hr.1 (sub_pos.mpr hr.2))
  have hsub : ∀ s ∈ Metric.closedBall r δ, ∀ τ : ℝ,
      (s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
    intro s hs τ
    have hs' := abs_le.mp (by simpa [Real.dist_eq] using mem_closedBall.mp hs)
    have hs0 : 0 < s := by
      have : δ ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      linarith [hs'.1]
    have hs1 : s < 1 := by
      have : δ ≤ (1 - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith [hs'.2]
    simp [abs_of_pos hs0, _root_.Complex.norm_exp_ofReal_mul_I, hs1]
  -- Bound `‖fderiv ℝ u z‖` on the compact disk `closedBall 0 (r + δ) ⊂ ball 0 1`.
  have hrδ_lt : r + δ < 1 := by
    have : δ ≤ (1 - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith
  have hK_sub : Metric.closedBall (0 : ℂ) (r + δ) ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hrδ_lt
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) (r + δ), ‖fderiv ℝ u z‖ ≤ M := by
    obtain ⟨z0, _, hz0⟩ := (isCompact_closedBall (0 : ℂ) (r + δ)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by linarith [hr.1])⟩ (hcf.mono hK_sub).norm
    exact ⟨‖fderiv ℝ u z0‖, fun z hz ↦ hz0 hz⟩
  have hhelper : ∀ (g : ℝ → ℝ), Continuous g → (∀ τ, |g τ| ≤ 1) →
      HasDerivAt (fun s : ℝ ↦ Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
          u ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * g τ)
        (Real.pi⁻¹ * ∫ τ in -Real.pi..Real.pi,
          fderiv ℝ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
            (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * g τ) r := by
    intro g hg hgb
    let F : ℝ → ℝ → ℝ := fun s τ ↦
      u ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * g τ
    let F' : ℝ → ℝ → ℝ := fun s τ ↦
      fderiv ℝ u ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
        (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * g τ
    have hF_meas : ∀ᶠ s in nhds r, AEStronglyMeasurable (F s)
        (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
      filter_upwards [closedBall_mem_nhds r hδ] with s hs
      refine (Continuous.mul ?_ hg).aestronglyMeasurable
      exact hu.continuousOn.comp_continuous (by fun_prop) (hsub s hs)
    have hF_int : IntervalIntegrable (F r) volume (-Real.pi) Real.pi := by
      refine (Continuous.mul ?_ hg).intervalIntegrable _ _
      exact hu.continuousOn.comp_continuous (by fun_prop) (hsub r (mem_closedBall_self hδ.le))
    have hF'_meas : AEStronglyMeasurable (F' r)
        (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
      refine (Continuous.mul ?_ hg).aestronglyMeasurable
      have hc1 : Continuous fun τ : ℝ ↦
          fderiv ℝ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) :=
        hcf.comp_continuous (by fun_prop) (hsub r (mem_closedBall_self hδ.le))
      exact (hc1.clm_apply (by fun_prop))
    have hF'_bound : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (-Real.pi) Real.pi →
        ∀ s ∈ Metric.ball r δ, ‖F' s τ‖ ≤ M := ae_of_all _ fun τ _ s hs ↦ by
      have hs' := abs_lt.mp (by simpa [Real.dist_eq] using mem_ball.mp hs)
      have hs0 : 0 < s := by
        have : δ ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
        linarith [hs'.1]
      have hzK : (s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈
          Metric.closedBall (0 : ℂ) (r + δ) := by
        simp only [mem_closedBall_zero_iff, norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hs0, _root_.Complex.norm_exp_ofReal_mul_I, mul_one]; linarith [hs'.2]
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hgb τ)).trans ?_
      calc |fderiv ℝ u ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
              (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))|
          ≤ ‖fderiv ℝ u ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ *
              ‖_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)‖ := by
            simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
              (fderiv ℝ u ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))
              (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
        _ ≤ M := by rw [_root_.Complex.norm_exp_ofReal_mul_I, mul_one]; exact hM _ hzK
    have hF_deriv : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (-Real.pi) Real.pi →
        ∀ s ∈ Metric.ball r δ, HasDerivAt (fun t ↦ F t τ) (F' s τ) s :=
      ae_of_all _ fun τ _ s hs ↦ by
        have hzB := hsub s (ball_subset_closedBall hs) τ
        have hdiff : DifferentiableAt ℝ u
            ((s : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) :=
          (hu.differentiableOn one_ne_zero _ hzB).differentiableAt (isOpen_ball.mem_nhds hzB)
        have hlin : HasDerivAt
            (fun t : ℝ ↦ (t : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
            (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) s := by
          simpa using (_root_.Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
            (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))
        exact ((hdiff.hasFDerivAt.comp_hasDerivAt s hlin).mul_const (g τ))
    have hint_d := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds r hδ) hF_meas hF_int hF'_meas hF'_bound
      intervalIntegrable_const hF_deriv).2
    exact hint_d.const_mul Real.pi⁻¹
  refine ⟨?_, ?_⟩
  · simpa only [← radialCosCoeff_eq_intervalIntegral, realCosCoeff_eq_intervalIntegral,
    radialDerivFun,
      homeomorphCircle'_coe_exp] using
      hhelper (fun τ ↦ Real.cos ((n : ℝ) * τ)) (by fun_prop) (fun τ ↦ Real.abs_cos_le_one _)
  · simpa only [← radialSinCoeff_eq_intervalIntegral, realSinCoeff_eq_intervalIntegral,
    radialDerivFun,
      homeomorphCircle'_coe_exp] using
      hhelper (fun τ ↦ Real.sin ((n : ℝ) * τ)) (by fun_prop) (fun τ ↦ Real.abs_sin_le_one _)

private lemma continuousOn_deriv_radialCoeff {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    ContinuousOn (fun r ↦ realCosCoeff (radialDerivFun u r) n) (Set.Ioo 0 1) ∧
      ContinuousOn (fun r ↦ realSinCoeff (radialDerivFun u r) n) (Set.Ioo 0 1) := by
  have hcf : ContinuousOn (fun z : ℂ ↦ fderiv ℝ u z) (Metric.ball (0 : ℂ) 1) :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hhelper : ∀ (w : AddCircle (2 * Real.pi) → ℝ), Continuous w → (∀ θ, |w θ| ≤ 1) →
      ContinuousOn (fun r : ℝ ↦ 2 * ∫ θ : AddCircle (2 * Real.pi),
        radialDerivFun u r θ * w θ ∂haarAddCircle) (Set.Ioo 0 1) := by
    intro w hw hwb r hr
    set R := (r + 1) / 2
    have hR1 : R < 1 := by dsimp [R]; linarith [hr.2]
    have hrR : r < R := by dsimp [R]; linarith [hr.2]
    have hK_uc := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
      (hcf.mono (closedBall_subset_ball hR1))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hK_uc (ε / 3) (by positivity)
    set δ' := min δ (min r (R - r))
    have hδ' : 0 < δ' := lt_min hδ (lt_min hr.1 (sub_pos.mpr hrR))
    refine ⟨δ', hδ', fun s hs hrs ↦ ?_⟩
    have hsK : ∀ t, dist t r < δ' → ∀ θ : AddCircle (2 * Real.pi),
        (t : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ) ∈
          Metric.closedBall (0 : ℂ) R := fun t ht θ ↦ by
      have ht' := abs_lt.mp (by simpa [Real.dist_eq] using ht)
      have h1 : δ' ≤ r := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ' ≤ R - r := (min_le_right _ _).trans (min_le_right _ _)
      simp only [mem_closedBall_zero_iff, norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs,
        Circle.norm_coe, mul_one]
      rw [abs_of_nonneg (by linarith)]; linarith
    have hint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Integrable (fun θ ↦ radialDerivFun u t θ * w θ) haarAddCircle := fun t ht ↦ by
      refine (Continuous.mul ?_ hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hc1 : Continuous fun θ : AddCircle (2 * Real.pi) ↦
          fderiv ℝ u ((t : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) :=
        hcf.comp_continuous (by fun_prop) fun θ ↦ by
          simp [abs_of_pos ht.1, Circle.norm_coe, ht.2]
      exact hc1.clm_apply (by fun_prop)
    rw [Real.dist_eq, ← mul_sub, ← integral_sub (hint s hs) (hint r hr), abs_mul,
      abs_of_pos two_pos]
    have hint_le : |∫ θ, (radialDerivFun u s θ * w θ - radialDerivFun u r θ * w θ)
        ∂haarAddCircle| ≤ ε / 3 := by
      refine abs_integral_le_integral_abs.trans
        ((integral_mono ((hint s hs).sub (hint r hr)).abs (integrable_const (ε / 3))
          fun θ ↦ ?_).trans_eq (by simp))
      rw [Pi.sub_apply, ← sub_mul, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hwb θ)).trans ?_
      dsimp [radialDerivFun]
      rw [← sub_apply]
      calc |((fderiv ℝ u ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) -
              fderiv ℝ u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))))
              ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)|
          ≤ ‖fderiv ℝ u ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) -
              fderiv ℝ u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))‖ *
              1 := by
            simpa [Circle.norm_coe] using ContinuousLinearMap.le_opNorm
              (fderiv ℝ u ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) -
                fderiv ℝ u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)))
              ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)
        _ ≤ ε / 3 := by
            rw [mul_one, ← dist_eq_norm]
            refine (hd _ (hsK s hrs θ) _ (hsK r (by simpa using hδ') θ) ?_).le
            rw [dist_eq_norm, ← sub_mul, norm_mul, Circle.norm_coe, mul_one,
              ← _root_.Complex.ofReal_sub, _root_.Complex.norm_real, Real.norm_eq_abs]
            exact (by simpa [Real.dist_eq] using hrs : |s - r| < δ').trans_le (min_le_left _ _)
    linarith
  refine ⟨?_, ?_⟩
  · simp_rw [realCosCoeff_eq_integral]
    exact hhelper (realCosMode n) (continuous_realCosMode n) (abs_realCosMode_le_one n)
  · simp_rw [realSinCoeff_eq_integral]
    exact hhelper (realSinMode n) (continuous_realSinMode n) (abs_realSinMode_le_one n)

private lemma tangDerivFun_coeffs {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    realCosCoeff (tangDerivFun u r) 0 = 0 ∧
      ∀ n : ℕ,
        realSinCoeff (tangDerivFun u r) n = -((n : ℝ) / r) * radialCosCoeff u n r ∧
        realCosCoeff (tangDerivFun u r) n = ((n : ℝ) / r) * radialSinCoeff u n r := by
  have hcf : ContinuousOn (fun z : ℂ ↦ fderiv ℝ u z) (Metric.ball (0 : ℂ) 1) :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hmem : ∀ τ : ℝ,
      (r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
        fun τ ↦ by
    simp [abs_of_pos hr.1, _root_.Complex.norm_exp_ofReal_mul_I, hr.2]
  have hu_deriv : ∀ τ : ℝ,
      HasDerivAt (fun t : ℝ ↦ u ((r : ℂ) * _root_.Complex.exp ((t : ℂ) * _root_.Complex.I)))
        (r * tangDerivFun u r (τ : AddCircle (2 * Real.pi))) τ := fun τ ↦ by
    have hdiff : DifferentiableAt ℝ u
        ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) :=
      (hu.differentiableOn one_ne_zero _ (hmem τ)).differentiableAt (isOpen_ball.mem_nhds (hmem τ))
    have hexp : HasDerivAt
        (fun t : ℝ ↦ (r : ℂ) * _root_.Complex.exp ((t : ℂ) * _root_.Complex.I))
        ((r : ℝ) • (_root_.Complex.I * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) τ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * _root_.Complex.I) _root_.Complex.I τ := by
        simpa using (_root_.Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const _root_.Complex.I
      have h2 := (h1.cexp).const_mul (r : ℂ)
      exact h2.congr_deriv (by simp only [_root_.Complex.real_smul]; ring)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt τ hexp
    exact hcomp.congr_deriv (by
      dsimp only [tangDerivFun]; rw [map_smul, smul_eq_mul, homeomorphCircle'_coe_exp])
  have htang_cont : Continuous fun τ : ℝ ↦ tangDerivFun u r (τ : AddCircle (2 * Real.pi)) := by
    dsimp [tangDerivFun]
    simp_rw [homeomorphCircle'_coe_exp]
    exact (hcf.comp_continuous (by fun_prop) hmem).clm_apply (by fun_prop)
  have hu_cont : Continuous fun τ : ℝ ↦
      u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) :=
    hu.continuousOn.comp_continuous (by fun_prop) hmem
  have hexp_per : _root_.Complex.exp (((-Real.pi : ℝ) : ℂ) * _root_.Complex.I) =
      _root_.Complex.exp ((Real.pi : ℂ) * _root_.Complex.I) := by
    have h := congrArg (fun c : Circle ↦ (c : ℂ)) (Circle.periodic_exp (-Real.pi))
    simp only [Circle.coe_exp, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    exact h.symm
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h0 : realCosCoeff (tangDerivFun u r) 0 = 0 := by
    rw [realCosCoeff_eq_intervalIntegral]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
      (fun τ _ ↦ hu_deriv τ) ((htang_cont.const_mul r).intervalIntegrable (-Real.pi) Real.pi)
    rw [hexp_per, sub_self, intervalIntegral.integral_const_mul] at hftc
    rw [eq_zero_of_ne_zero_of_mul_left_eq_zero hr_ne hftc, mul_zero]
  refine ⟨h0, fun n ↦ ⟨?_, ?_⟩⟩
  · -- `∫ (u(r e^{iτ}) sin(nτ))' = 0`
    have hd : ∀ τ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ u ((r : ℂ) * _root_.Complex.exp ((t : ℂ) * _root_.Complex.I)) *
            Real.sin ((n : ℝ) * t))
          (r * (tangDerivFun u r (τ : AddCircle (2 * Real.pi)) * Real.sin ((n : ℝ) * τ)) +
            (n : ℝ) * (u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
              Real.cos ((n : ℝ) * τ))) τ := fun τ _ ↦ by
      have hs : HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t))
          ((n : ℝ) * Real.cos ((n : ℝ) * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (n : ℝ)).sin
      exact (HasDerivAt.mul (hu_deriv τ) hs).congr_deriv (by ring)
    have hi1 : IntervalIntegrable
        (fun τ ↦ tangDerivFun u r (τ : AddCircle (2 * Real.pi)) * Real.sin ((n : ℝ) * τ))
        volume (-Real.pi) Real.pi :=
      (htang_cont.mul (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun τ ↦ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
          Real.cos ((n : ℝ) * τ))
        volume (-Real.pi) Real.pi :=
      (hu_cont.mul (by fun_prop)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hi1.const_mul r).add (hi2.const_mul (n : ℝ)))
    have hsin_per : Real.sin ((n : ℝ) * (-Real.pi)) = Real.sin ((n : ℝ) * Real.pi) := by
      simp [Real.sin_nat_mul_pi, mul_neg]
    rw [hexp_per, hsin_per, sub_self, intervalIntegral.integral_add (hi1.const_mul r)
      (hi2.const_mul (n : ℝ)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    rw [realSinCoeff_eq_intervalIntegral, radialCosCoeff_eq_intervalIntegral]
    set I1 := ∫ τ in -Real.pi..Real.pi,
      tangDerivFun u r (τ : AddCircle (2 * Real.pi)) * Real.sin ((n : ℝ) * τ)
    set I2 := ∫ τ in -Real.pi..Real.pi,
      u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * Real.cos ((n : ℝ) * τ)
    have hI1 : I1 = -((n : ℝ) / r) * I2 := by field_simp; linarith
    rw [hI1]; ring
  · -- `∫ (u(r e^{iτ}) cos(nτ))' = 0`
    have hd : ∀ τ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ u ((r : ℂ) * _root_.Complex.exp ((t : ℂ) * _root_.Complex.I)) *
            Real.cos ((n : ℝ) * t))
          (r * (tangDerivFun u r (τ : AddCircle (2 * Real.pi)) * Real.cos ((n : ℝ) * τ)) -
            (n : ℝ) * (u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
              Real.sin ((n : ℝ) * τ))) τ := fun τ _ ↦ by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos ((n : ℝ) * t))
          (-((n : ℝ) * Real.sin ((n : ℝ) * τ))) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (n : ℝ)).cos
      exact (HasDerivAt.mul (hu_deriv τ) hc).congr_deriv (by ring)
    have hi1 : IntervalIntegrable
        (fun τ ↦ tangDerivFun u r (τ : AddCircle (2 * Real.pi)) * Real.cos ((n : ℝ) * τ))
        volume (-Real.pi) Real.pi :=
      (htang_cont.mul (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun τ ↦ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
          Real.sin ((n : ℝ) * τ))
        volume (-Real.pi) Real.pi :=
      (hu_cont.mul (by fun_prop)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hi1.const_mul r).sub (hi2.const_mul (n : ℝ)))
    have hcos_per : Real.cos ((n : ℝ) * (-Real.pi)) = Real.cos ((n : ℝ) * Real.pi) := by
      rw [mul_neg, Real.cos_neg]
    rw [hexp_per, hcos_per, sub_self, intervalIntegral.integral_sub (hi1.const_mul r)
      (hi2.const_mul (n : ℝ)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    rw [realCosCoeff_eq_intervalIntegral, radialSinCoeff_eq_intervalIntegral]
    set I1 := ∫ τ in -Real.pi..Real.pi,
      tangDerivFun u r (τ : AddCircle (2 * Real.pi)) * Real.cos ((n : ℝ) * τ)
    set I2 := ∫ τ in -Real.pi..Real.pi,
      u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) * Real.sin ((n : ℝ) * τ)
    have hI1 : I1 = ((n : ℝ) / r) * I2 := by field_simp; linarith
    rw [hI1]; ring

/-- Exact polar-Fourier Parseval decomposition of the interior Dirichlet energy on `𝔻` for any
`u ∈ C¹(𝔻)`. -/
theorem diskDirichletEnergy_eq_polar_fourier {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1)) :
    diskDirichletEnergy u =
      ENNReal.ofReal (1 / 4) *
        (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r * deriv (radialCosCoeff u 0) r ^ 2) ∂volume) +
      ENNReal.ofReal (1 / 2) * ∑' n : ℕ,
        ((∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r ^ 2 +
              ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)) ∂volume) +
          (∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r ^ 2 +
              ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2)) ∂volume)) := by
  have hcf : ContinuousOn (fun z : ℂ ↦ fderiv ℝ u z) (Metric.ball (0 : ℂ) 1) :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  -- Step 1: Polar coordinate change of variables on `ball 0 1`.
  let g : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) 1).indicator
    fun z ↦ ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)
  have hpolar := _root_.Complex.lintegral_comp_polarCoord_symm g
  rw [lintegral_indicator isOpen_ball.measurableSet] at hpolar
  have hsymm_eq : ∀ p : ℝ × ℝ,
      _root_.Complex.polarCoord.symm p =
        (p.1 : ℂ) * _root_.Complex.exp ((p.2 : ℂ) * _root_.Complex.I) := fun p ↦ by
    rw [_root_.Complex.polarCoord_symm_apply, _root_.Complex.exp_mul_I]
    simp
  have hprod_eq : (∫⁻ p in _root_.Complex.polarCoord.target,
        ENNReal.ofReal p.1 • g (_root_.Complex.polarCoord.symm p)) =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 *
          ENNReal.ofReal (‖fderiv ℝ u (_root_.Complex.polarCoord.symm p)‖ ^ 2) := by
    rw [_root_.Complex.polarCoord_target, ← lintegral_indicator
        (isOpen_Ioi.prod isOpen_Ioo).measurableSet,
      ← lintegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    refine lintegral_congr fun p ↦ ?_
    by_cases hθ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hr0 : 0 < p.1
      · have hpt : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
        rw [Set.indicator_of_mem hpt]; dsimp [g]
        have hmb : _root_.Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 ↔ p.1 < 1 := by
          rw [mem_ball_zero_iff, _root_.Complex.norm_polarCoord_symm, abs_of_pos hr0]
        by_cases hr1 : p.1 < 1
        · have hp2 : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hr1⟩, hθ⟩
          rw [Set.indicator_of_mem (hmb.mpr hr1), Set.indicator_of_mem hp2]
        · have hp2 : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr1 h.1.2
          rw [Set.indicator_of_notMem (mt hmb.mp hr1), Set.indicator_of_notMem hp2, mul_zero]
      · have h1 : p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr0 h.1
        have h2 : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr0 h.1.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      have h2 : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hvol_prod : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  have hmeas_integrand : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
        ENNReal.ofReal (‖fderiv ℝ u (_root_.Complex.polarCoord.symm p)‖ ^ 2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (-Real.pi) Real.pi)]
    have hc_symm : Continuous (fun p : ℝ × ℝ ↦ _root_.Complex.polarCoord.symm p) := by
      simp_rw [hsymm_eq]; fun_prop
    have hc_fd : ContinuousOn (fun p : ℝ × ℝ ↦ ‖fderiv ℝ u (_root_.Complex.polarCoord.symm p)‖ ^ 2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      ((hcf.comp hc_symm.continuousOn fun p hp ↦ by
        rw [mem_ball_zero_iff, _root_.Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2).norm).pow 2
    have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1)
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
      (ENNReal.continuous_ofReal.comp continuous_fst).aemeasurable
    have hm2 : AEMeasurable
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖fderiv ℝ u (_root_.Complex.polarCoord.symm p)‖ ^ 2))
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn hc_fd).aemeasurable
        (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    exact hm1.mul hm2
  have htonelli : (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        (∫⁻ τ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖fderiv ℝ u
            ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ^ 2) ∂volume)
        ∂volume := by
    refine hpolar.symm.trans (hprod_eq.trans ?_)
    rw [hvol_prod, ← Measure.prod_restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (-Real.pi) Real.pi),
      MeasureTheory.lintegral_prod _ hmeas_integrand]
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr ↦ ?_
    have hc_symm_r : Continuous fun τ : ℝ ↦ _root_.Complex.polarCoord.symm (r, τ) := by
      simp_rw [hsymm_eq]; fun_prop
    rw [← lintegral_const_mul'' _ (by
      refine ContinuousOn.aemeasurable ?_ isOpen_Ioo.measurableSet
      have hc : Continuous fun τ : ℝ ↦
          ENNReal.ofReal (‖fderiv ℝ u (_root_.Complex.polarCoord.symm (r, τ))‖ ^ 2) :=
        ENNReal.continuous_ofReal.comp <| ((hcf.comp_continuous hc_symm_r fun τ ↦ by
          rw [mem_ball_zero_iff, _root_.Complex.norm_polarCoord_symm, abs_of_pos hr.1]
          exact hr.2).norm).pow 2
      exact hc.continuousOn.congr fun τ _ ↦ by dsimp only; rw [hsymm_eq])]
    exact setLIntegral_congr_fun isOpen_Ioo.measurableSet fun τ _ ↦ by rw [hsymm_eq]
  -- Step 2: Evaluate the angular slice via Parseval for every `r ∈ (0, 1)`.
  have hslice : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal r *
        (∫⁻ τ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖fderiv ℝ u
            ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ^ 2) ∂volume)) =
      ENNReal.ofReal (1 / 4) * ENNReal.ofReal (r * deriv (radialCosCoeff u 0) r ^ 2) +
      ENNReal.ofReal (1 / 2) * ∑' n : ℕ,
        (ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r ^ 2 +
            ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)) +
          ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r ^ 2 +
            ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2))) := by
    intro r hr
    have hur_cont : Continuous (radialDerivFun u r) := by
      unfold radialDerivFun
      exact (hcf.comp_continuous (by fun_prop) fun θ ↦ by
        simp [abs_of_pos hr.1, Circle.norm_coe, hr.2]).clm_apply (by fun_prop)
    have hut_cont : Continuous (tangDerivFun u r) := by
      unfold tangDerivFun
      exact (hcf.comp_continuous (by fun_prop) fun θ ↦ by
        simp [abs_of_pos hr.1, Circle.norm_coe, hr.2]).clm_apply (by fun_prop)
    have hur_l2 : MemLp (radialDerivFun u r) 2 (haarAddCircle (T := 2 * Real.pi)) :=
      hur_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hut_l2 : MemLp (tangDerivFun u r) 2 (haarAddCircle (T := 2 * Real.pi)) :=
      hut_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hang_eq : (2 * Real.pi)⁻¹ *
        (∫ τ in -Real.pi..Real.pi,
          ‖fderiv ℝ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ^ 2) =
        (∫ θ, radialDerivFun u r θ ^ 2 ∂haarAddCircle) +
          (∫ θ, tangDerivFun u r θ ^ 2 ∂haarAddCircle) := by
      rw [← integral_add (hur_l2.integrable_sq) (hut_l2.integrable_sq),
        AddCircle.integral_haarAddCircle,
        ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
        show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simpa [radialDerivFun, tangDerivFun, homeomorphCircle'_coe_exp] using
        opNorm_sq_eq_add_sq_of_norm_eq_one
          (fderiv ℝ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))
          (_root_.Complex.norm_exp_ofReal_mul_I τ)
    have hcont_norm : Continuous fun τ : ℝ ↦
        ‖fderiv ℝ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ^ 2 :=
      ((hcf.comp_continuous (by fun_prop) fun τ ↦ by
        simp [abs_of_pos hr.1, _root_.Complex.norm_exp_ofReal_mul_I, hr.2]).norm).pow 2
    have hlint_eq : (∫⁻ τ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖fderiv ℝ u
          ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ^ 2) ∂volume) =
        ENNReal.ofReal (∫ τ in -Real.pi..Real.pi,
          ‖fderiv ℝ u ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ^ 2) := by
      rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal
          (hcont_norm.intervalIntegrable (-Real.pi) Real.pi).1
          (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [hlint_eq, ← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_mul (by positivity),
      show (2 * Real.pi)⁻¹ * (r * ∫ τ in -Real.pi..Real.pi, _) =
        r * ((2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi, _) by ring,
      hang_eq, integral_sq_eq_realCosCoeff_zero_add_tsum hur_l2,
      integral_sq_eq_realCosCoeff_zero_add_tsum hut_l2]
    obtain ⟨ht0, htn⟩ := tangDerivFun_coeffs hu hr
    have hdc : ∀ n, deriv (radialCosCoeff u n) r = realCosCoeff (radialDerivFun u r) n :=
      fun n ↦ (hasDerivAt_radialCoeff hu n hr).1.deriv
    have hds : ∀ n, deriv (radialSinCoeff u n) r = realSinCoeff (radialDerivFun u r) n :=
      fun n ↦ (hasDerivAt_radialCoeff hu n hr).2.deriv
    have hsum1 := summable_realFourierCoeff_sq hur_l2
    have hsum2 := summable_realFourierCoeff_sq hut_l2
    rw [ht0, zero_pow two_ne_zero, zero_div, zero_add, ← hdc 0,
      show r * (deriv (radialCosCoeff u 0) r ^ 2 / 4 +
          (1 / 2 : ℝ) * ∑' n, (realCosCoeff (radialDerivFun u r) (n + 1) ^ 2 +
            realSinCoeff (radialDerivFun u r) (n + 1) ^ 2) +
          (1 / 2 : ℝ) * ∑' n, (realCosCoeff (tangDerivFun u r) (n + 1) ^ 2 +
            realSinCoeff (tangDerivFun u r) (n + 1) ^ 2)) =
        (1 / 4) * (r * deriv (radialCosCoeff u 0) r ^ 2) +
        (1 / 2) * (r * ((∑' n, (realCosCoeff (radialDerivFun u r) (n + 1) ^ 2 +
            realSinCoeff (radialDerivFun u r) (n + 1) ^ 2)) +
          (∑' n, (realCosCoeff (tangDerivFun u r) (n + 1) ^ 2 +
            realSinCoeff (tangDerivFun u r) (n + 1) ^ 2)))) by ring,
      ← hsum1.tsum_add hsum2, ← tsum_mul_left]
    have hterm_nn : ∀ n : ℕ, 0 ≤ r *
        ((realCosCoeff (radialDerivFun u r) (n + 1) ^ 2 +
            realSinCoeff (radialDerivFun u r) (n + 1) ^ 2) +
          (realCosCoeff (tangDerivFun u r) (n + 1) ^ 2 +
            realSinCoeff (tangDerivFun u r) (n + 1) ^ 2)) := fun _ ↦
      mul_nonneg hr.1.le (by positivity)
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg hr.1.le (sq_nonneg _)))
        (mul_nonneg (by norm_num) (tsum_nonneg hterm_nn)),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_tsum_of_nonneg hterm_nn ((hsum1.add hsum2).mul_left r)]
    congr 2
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hr.1.le (by positivity))
      (mul_nonneg hr.1.le (by positivity))]
    congr 1
    rw [hdc (n + 1), hds (n + 1), (htn (n + 1)).1, (htn (n + 1)).2]
    push_cast; ring
  -- Step 3: Integrate over `r ∈ (0, 1)` and interchange `∫⁻` with `∑'` via `lintegral_tsum`.
  have hmeas_c0 : AEMeasurable
      (fun r : ℝ ↦ ENNReal.ofReal (r * deriv (radialCosCoeff u 0) r ^ 2))
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ContinuousOn.aemeasurable ?_ isOpen_Ioo.measurableSet
    have hc : ContinuousOn (fun r ↦ r * realCosCoeff (radialDerivFun u r) 0 ^ 2) (Set.Ioo 0 1) :=
      continuousOn_id.mul (((continuousOn_deriv_radialCoeff hu 0).1).pow 2)
    exact ENNReal.continuous_ofReal.comp_continuousOn <| hc.congr fun r hr ↦ by
      rw [(hasDerivAt_radialCoeff hu 0 hr).1.deriv]
  have hmeas_cn : ∀ n : ℕ, AEMeasurable
      (fun r : ℝ ↦ ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r ^ 2 +
        ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)))
      (volume.restrict (Set.Ioo 0 1)) := fun n ↦ by
    refine ContinuousOn.aemeasurable ?_ isOpen_Ioo.measurableSet
    have hrc : ContinuousOn (radialCosCoeff u (n + 1)) (Set.Ioo 0 1) := fun r hr ↦ by
      exact (hasDerivAt_radialCoeff hu (n + 1) hr).1.continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun r ↦ r * (realCosCoeff (radialDerivFun u r) (n + 1) ^ 2 +
        ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)) (Set.Ioo 0 1) :=
      continuousOn_id.mul ((((continuousOn_deriv_radialCoeff hu (n + 1)).1).pow 2).add
        (((continuousOn_const.div continuousOn_id fun _ hr ↦
          Set.mem_Ioo.mp hr |>.1.ne').pow 2).mul (hrc.pow 2)))
    exact ENNReal.continuous_ofReal.comp_continuousOn <| hc.congr fun r hr ↦ by
      rw [(hasDerivAt_radialCoeff hu (n + 1) hr).1.deriv]
  have hmeas_sn : ∀ n : ℕ, AEMeasurable
      (fun r : ℝ ↦ ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r ^ 2 +
        ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2)))
      (volume.restrict (Set.Ioo 0 1)) := fun n ↦ by
    refine ContinuousOn.aemeasurable ?_ isOpen_Ioo.measurableSet
    have hrs : ContinuousOn (radialSinCoeff u (n + 1)) (Set.Ioo 0 1) := fun r hr ↦
      (hasDerivAt_radialCoeff hu (n + 1) hr).2.continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun r ↦ r * (realSinCoeff (radialDerivFun u r) (n + 1) ^ 2 +
        ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2)) (Set.Ioo 0 1) :=
      continuousOn_id.mul ((((continuousOn_deriv_radialCoeff hu (n + 1)).2).pow 2).add
        (((continuousOn_const.div continuousOn_id fun _ hr ↦
          Set.mem_Ioo.mp hr |>.1.ne').pow 2).mul (hrs.pow 2)))
    exact ENNReal.continuous_ofReal.comp_continuousOn <| hc.congr fun r hr ↦ by
      rw [(hasDerivAt_radialCoeff hu (n + 1) hr).2.deriv]
  have hmeas_term : ∀ n : ℕ, AEMeasurable
      (fun r : ℝ ↦
        ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r ^ 2 +
          ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)) +
        ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r ^ 2 +
          ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2)))
      (volume.restrict (Set.Ioo 0 1)) := fun n ↦ (hmeas_cn n).add (hmeas_sn n)
  have hmeas_tsum : AEMeasurable
      (fun r : ℝ ↦ ∑' n : ℕ,
        (ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r ^ 2 +
            ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)) +
          ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r ^ 2 +
            ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2))))
      (volume.restrict (Set.Ioo 0 1)) :=
    aemeasurable_of_tendsto_metrizable_ae Filter.atTop
      (fun N ↦ Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦ hmeas_term n)
      (ae_of_all _ fun _ ↦ ENNReal.tendsto_nat_tsum _)
  have hmeas_lhs : AEMeasurable
      (fun r : ℝ ↦ ENNReal.ofReal r *
        ∫⁻ τ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖fderiv ℝ u
            ((r : ℂ) * _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ^ 2))
      (volume.restrict (Set.Ioo 0 1)) := by
    refine (((hmeas_c0.const_mul (ENNReal.ofReal (1 / 4))).add
      (hmeas_tsum.const_mul (ENNReal.ofReal (1 / 2)))).const_mul
      (ENNReal.ofReal (2 * Real.pi))).congr ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with r hr
    have h := congrArg (ENNReal.ofReal (2 * Real.pi) * ·) (hslice r hr)
    rw [← mul_assoc, ← ENNReal.ofReal_mul Real.two_pi_pos.le,
      mul_inv_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul] at h
    exact h.symm
  rw [diskDirichletEnergy, htonelli,
    ← lintegral_const_mul'' (ENNReal.ofReal (2 * Real.pi)⁻¹) hmeas_lhs,
    setLIntegral_congr_fun isOpen_Ioo.measurableSet hslice,
    lintegral_add_left' (hmeas_c0.const_mul _), lintegral_const_mul'' _ hmeas_c0,
    lintegral_const_mul'' _ hmeas_tsum, lintegral_tsum hmeas_term]
  congr 2; refine tsum_congr fun n ↦ lintegral_add_left' (hmeas_cn n) _

/-! ### Part 2: Dirichlet's Variational Principle, Uniqueness, and Orthogonality -/

/-- Completing the square on `(0, 1)` for a single radial Fourier mode with `A(0) = 0`. -/
private lemma lintegral_radial_mode_eq {A A' : ℝ → ℝ}
    (hA : ContinuousOn A (Set.Icc 0 1)) (hA0 : A 0 = 0)
    (hA' : ContinuousOn A' (Set.Ioo 0 1))
    (hd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' r) r) (n : ℕ) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (A' r ^ 2 + ((n : ℝ) / r) ^ 2 * A r ^ 2))) =
      ENNReal.ofReal ((n : ℝ) * A 1 ^ 2) +
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r * (A' r - ((n : ℝ) / r) * A r) ^ 2) := by
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3)⁻¹
  let b : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 3)⁻¹
  let f₁ : ℝ → ℝ := fun r ↦ r * (A' r ^ 2 + ((n : ℝ) / r) ^ 2 * A r ^ 2)
  let f₂ : ℝ → ℝ := fun r ↦ r * (A' r - ((n : ℝ) / r) * A r) ^ 2
  have ha_pos : ∀ k, 0 < a k := fun k ↦ inv_pos.mpr (by positivity)
  have ha_le : ∀ k, a k ≤ 1 / 3 := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [a]; rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hab : ∀ k, a k < b k := fun k ↦ by change a k < 1 - a k; linarith [ha_le k]
  have hb_lt : ∀ k, b k < 1 := fun k ↦ by change 1 - a k < 1; linarith [ha_pos k]
  have hsub : ∀ k, Set.Icc (a k) (b k) ⊆ Set.Ioo 0 1 := fun k r hr ↦
    ⟨(ha_pos k).trans_le hr.1, hr.2.trans_lt (hb_lt k)⟩
  have hA_ioo : ContinuousOn A (Set.Ioo 0 1) := hA.mono Set.Ioo_subset_Icc_self
  have hnr : ContinuousOn (fun r : ℝ ↦ (n : ℝ) / r) (Set.Ioo 0 1) :=
    continuousOn_const.div continuousOn_id fun r hr ↦ hr.1.ne'
  have hf₁_cont : ContinuousOn f₁ (Set.Ioo 0 1) :=
    continuousOn_id.mul ((hA'.pow 2).add ((hnr.pow 2).mul (hA_ioo.pow 2)))
  have hf₂_cont : ContinuousOn f₂ (Set.Ioo 0 1) :=
    continuousOn_id.mul ((hA'.sub (hnr.mul hA_ioo)).pow 2)
  have hstep : ∀ k : ℕ,
      ENNReal.ofReal ((n : ℝ) * A (a k) ^ 2) +
        (∫⁻ r in Set.Ioc (a k) (b k), ENNReal.ofReal (f₁ r)) =
      ENNReal.ofReal ((n : ℝ) * A (b k) ^ 2) +
        (∫⁻ r in Set.Ioc (a k) (b k), ENNReal.ofReal (f₂ r)) := fun k ↦ by
    have hi₁ : IntervalIntegrable f₁ volume (a k) (b k) :=
      (hf₁_cont.mono (by rw [Set.uIcc_of_le (hab k).le]; exact hsub k)).intervalIntegrable
    have hi₂ : IntervalIntegrable f₂ volume (a k) (b k) :=
      (hf₂_cont.mono (by rw [Set.uIcc_of_le (hab k).le]; exact hsub k)).intervalIntegrable
    have hi₃ : IntervalIntegrable (fun r ↦ 2 * (n : ℝ) * A r * A' r) volume (a k) (b k) :=
      (((continuousOn_const.mul hA_ioo).mul hA').mono
        (by rw [Set.uIcc_of_le (hab k).le]; exact hsub k)).intervalIntegrable
    have hftc : (∫ r in a k..b k, 2 * (n : ℝ) * A r * A' r) =
        (n : ℝ) * A (b k) ^ 2 - (n : ℝ) * A (a k) ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ (n : ℝ) * A r ^ 2) (fun r hr ↦ ?_) hi₃
      rw [Set.uIcc_of_le (hab k).le] at hr
      exact (((hd r (hsub k hr)).pow 2).const_mul (n : ℝ)).congr_deriv (by ring)
    have hsum : (∫ r in a k..b k, f₁ r) =
        (∫ r in a k..b k, f₂ r) + ((n : ℝ) * A (b k) ^ 2 - (n : ℝ) * A (a k) ^ 2) := by
      rw [← hftc, ← intervalIntegral.integral_add hi₂ hi₃]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le (hab k).le] at hr
      have hr0 : r ≠ 0 := (hsub k hr).1.ne'
      dsimp [f₁, f₂]; field_simp; ring
    have hnn₁ : 0 ≤ ∫ r in a k..b k, f₁ r :=
      intervalIntegral.integral_nonneg (hab k).le fun r hr ↦
        mul_nonneg (hsub k hr).1.le (by positivity)
    have hnn₂ : 0 ≤ ∫ r in a k..b k, f₂ r :=
      intervalIntegral.integral_nonneg (hab k).le fun r hr ↦
        mul_nonneg (hsub k hr).1.le (sq_nonneg _)
    have hlint : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume (a k) (b k) →
        (∀ r ∈ Set.Ioc (a k) (b k), 0 ≤ g r) →
        ENNReal.ofReal (∫ r in a k..b k, g r) =
          ∫⁻ r in Set.Ioc (a k) (b k), ENNReal.ofReal (g r) := fun {g} hi hnn ↦ by
      have hi' : Integrable g (volume.restrict (Set.Ioc (a k) (b k))) := hi.1
      rw [intervalIntegral.integral_of_le (hab k).le,
        ofReal_integral_eq_lintegral_ofReal hi'
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hnn))]
    rw [← hlint hi₁ fun r hr ↦
        mul_nonneg (hsub k (Set.Ioc_subset_Icc_self hr)).1.le (by positivity),
      ← hlint hi₂ fun r hr ↦ mul_nonneg (hsub k (Set.Ioc_subset_Icc_self hr)).1.le (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) hnn₁, ← ENNReal.ofReal_add (by positivity) hnn₂]
    congr 1; linarith only [hsum]
  have hexhaust : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Ioo 0 1) →
      Filter.Tendsto (fun k : ℕ ↦ ∫⁻ r in Set.Ioc (a k) (b k), ENNReal.ofReal (g r))
        Filter.atTop (nhds (∫⁻ r in Set.Ioo 0 1, ENNReal.ofReal (g r))) := fun {g} hg ↦ by
    let G : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (Set.Ioc (a k) (b k)).indicator (fun r ↦ ENNReal.ofReal (g r))
    have hmono_set : Monotone fun k : ℕ ↦ Set.Ioc (a k) (b k) := fun j k hjk r hr ↦ by
      have hle : a k ≤ a j :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 3)
      exact ⟨hle.trans_lt hr.1, hr.2.trans (sub_le_sub_left hle 1)⟩
    have hmono : Monotone G := fun j k hjk r ↦
      Set.indicator_le_indicator_of_subset (hmono_set hjk) (fun _ ↦ zero_le) r
    have hmeas : ∀ k, AEMeasurable (G k) volume := fun k ↦ by
      have hc : AEMeasurable (fun r ↦ ENNReal.ofReal (g r))
          (volume.restrict (Set.Ioc (a k) (b k))) :=
        (ENNReal.continuous_ofReal.comp_continuousOn
          (hg.mono (Set.Ioc_subset_Icc_self.trans (hsub k)))).aemeasurable measurableSet_Ioc
      exact (aemeasurable_indicator_iff measurableSet_Ioc).mpr hc
    have hsup : (fun r ↦ ⨆ k, G k r) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (g r)) := by
      ext r
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · obtain ⟨k, hk⟩ := exists_nat_gt (max r⁻¹ (1 - r)⁻¹)
        have hmem : r ∈ Set.Ioc (a k) (b k) := by
          have h1 : r⁻¹ < (k : ℝ) + 3 :=
            (le_max_left _ _).trans_lt (hk.trans (lt_add_of_pos_right _ (by norm_num)))
          have h2 : (1 - r)⁻¹ < (k : ℝ) + 3 :=
            (le_max_right _ _).trans_lt (hk.trans (lt_add_of_pos_right _ (by norm_num)))
          have ha' : a k < r := by
            dsimp [a]; rw [inv_lt_comm₀ (by positivity) hr.1]; exact h1
          have hb' : a k < 1 - r := by
            dsimp [a]; rw [inv_lt_comm₀ (by positivity) (sub_pos.mpr hr.2)]; exact h2
          exact ⟨ha', le_sub_comm.mp hb'.le⟩
        rw [Set.indicator_of_mem hr]
        refine le_antisymm (iSup_le fun j ↦ Set.indicator_le_self _ _ r) ?_
        exact le_iSup_of_le k (by dsimp only [G]; rw [Set.indicator_of_mem hmem])
      · rw [Set.indicator_of_notMem hr]
        have h0k : ∀ k, G k r = 0 := fun k ↦
          Set.indicator_of_notMem (fun h ↦ hr (hsub k (Set.Ioc_subset_Icc_self h))) _
        simp [h0k]
    have hlim : Filter.Tendsto (fun k ↦ ∫⁻ r, G k r) Filter.atTop
        (nhds (⨆ k, ∫⁻ r, G k r)) :=
      tendsto_atTop_iSup fun j k hjk ↦ lintegral_mono (hmono hjk)
    rw [← lintegral_iSup' hmeas (ae_of_all _ fun r j k hjk ↦ hmono hjk r), hsup,
      lintegral_indicator isOpen_Ioo.measurableSet] at hlim
    simpa only [G, lintegral_indicator measurableSet_Ioc] using hlim
  have ha_tend : Filter.Tendsto a Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have hb_tend : Filter.Tendsto b Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_tend
  have hAa : Filter.Tendsto (fun k ↦ ENNReal.ofReal ((n : ℝ) * A (a k) ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (A ∘ a) Filter.atTop (nhds (A 0)) :=
      (hA 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tend <|
          Filter.Eventually.of_forall fun k ↦ ⟨(ha_pos k).le, (hab k).le.trans (hb_lt k).le⟩
    rw [hA0] at h1
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((h1.pow 2).const_mul (n : ℝ))
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero] using hc
  have hAb : Filter.Tendsto (fun k ↦ ENNReal.ofReal ((n : ℝ) * A (b k) ^ 2))
      Filter.atTop (nhds (ENNReal.ofReal ((n : ℝ) * A 1 ^ 2))) := by
    have h1 : Filter.Tendsto (A ∘ b) Filter.atTop (nhds (A 1)) :=
      (hA 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb_tend <|
          Filter.Eventually.of_forall fun k ↦ ⟨((ha_pos k).trans (hab k)).le, (hb_lt k).le⟩
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h1.pow 2).const_mul (n : ℝ))
  have hlhs := hAa.add (hexhaust hf₁_cont)
  have hrhs := (hAb.add (hexhaust hf₂_cont)).congr fun k ↦ (hstep k).symm
  simpa only [zero_add] using tendsto_nhds_unique hlhs hrhs


/-- The variational class `M(f)` of functions continuous on `𝔻̄`, `C¹` on `𝔻`, and equal to `f`
on the boundary circle `∂𝔻`. -/
@[expose] def dirichletAdmissibleSet (f : AddCircle (2 * Real.pi) → ℝ) : Set (ℂ → ℝ) :=
  {u | ContinuousOn u (Metric.closedBall (0 : ℂ) 1) ∧
    ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1) ∧
    ∀ θ : ℝ, u (_root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)) =
      f (θ : AddCircle (2 * Real.pi))}

/-- The minimal interior Dirichlet energy
`⨅ u ∈ dirichletAdmissibleSet f, diskDirichletEnergy u`. -/
@[expose] def minDiskDirichletEnergy (f : AddCircle (2 * Real.pi) → ℝ) : ℝ≥0∞ :=
  ⨅ u ∈ dirichletAdmissibleSet f, diskDirichletEnergy u

/-- For continuous `f`, `diskPoissonIntegral f` belongs to `dirichletAdmissibleSet f`. -/
theorem diskPoissonIntegral_mem_dirichletAdmissibleSet {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) : diskPoissonIntegral f ∈ dirichletAdmissibleSet f :=
  ⟨continuousOn_diskPoissonIntegral hf, contDiffOn_diskPoissonIntegral hf 1,
    diskPoissonIntegral_exp f⟩

/-- Radial defect functional measuring deviation from the harmonic ODE `Aₙ'(r) = (n/r) Aₙ(r)`. -/
private def radialDirichletDefect (u : ℂ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) *
    (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r * deriv (radialCosCoeff u 0) r ^ 2) ∂volume) +
  ENNReal.ofReal (1 / 2) * ∑' n : ℕ,
    ((∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialCosCoeff u (n + 1) r) ^ 2) ∂volume) +
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialSinCoeff u (n + 1) r) ^ 2) ∂volume))

private lemma diskDirichletEnergy_eq_circleDirichletEnergy_add_defect
    {f : AddCircle (2 * Real.pi) → ℝ} {u : ℂ → ℝ} (hu : u ∈ dirichletAdmissibleSet f) :
    diskDirichletEnergy u = circleDirichletEnergy f + radialDirichletDefect u := by
  obtain ⟨hcont, hdiff, hbdry⟩ := hu
  have hc1 : ∀ n, radialCosCoeff u n 1 = realCosCoeff f n :=
    fun n ↦ (radialFourierCoeff_one_of_eq hbdry n).1
  have hs1 : ∀ n, radialSinCoeff u n 1 = realSinCoeff f n :=
    fun n ↦ (radialFourierCoeff_one_of_eq hbdry n).2
  rw [diskDirichletEnergy_eq_polar_fourier hdiff]
  have hmode : ∀ n : ℕ,
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r ^ 2 +
            ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2))) +
        (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r ^ 2 +
            ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2))) =
      ENNReal.ofReal ((n + 1 : ℝ) *
          (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2)) +
        ((∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r -
              ((n + 1 : ℝ) / r) * radialCosCoeff u (n + 1) r) ^ 2)) +
          (∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r -
              ((n + 1 : ℝ) / r) * radialSinCoeff u (n + 1) r) ^ 2))) := fun n ↦ by
    have hc_eq := lintegral_radial_mode_eq (continuousOn_radialCoeff hcont (n + 1)).1
      (radialCoeff_zero u (n + 1) (Nat.succ_pos n)).1
      (continuousOn_deriv_radialCoeff hdiff (n + 1)).1
      (fun r hr ↦ (hasDerivAt_radialCoeff hdiff (n + 1) hr).1) (n + 1)
    have hs_eq := lintegral_radial_mode_eq (continuousOn_radialCoeff hcont (n + 1)).2
      (radialCoeff_zero u (n + 1) (Nat.succ_pos n)).2
      (continuousOn_deriv_radialCoeff hdiff (n + 1)).2
      (fun r hr ↦ (hasDerivAt_radialCoeff hdiff (n + 1) hr).2) (n + 1)
    have hcongr_c1 := (setLIntegral_congr_fun isOpen_Ioo.measurableSet
      (f := fun r ↦ ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r ^ 2 +
        ((n + 1 : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)))
      (g := fun r ↦ ENNReal.ofReal (r * (realCosCoeff (radialDerivFun u r) (n + 1) ^ 2 +
        (((n + 1 : ℕ) : ℝ) / r) ^ 2 * radialCosCoeff u (n + 1) r ^ 2)))
      fun r hr ↦ by
        dsimp only
        rw [(hasDerivAt_radialCoeff hdiff (n + 1) hr).1.deriv, Nat.cast_succ]).trans hc_eq
    have hcongr_s1 := (setLIntegral_congr_fun isOpen_Ioo.measurableSet
      (f := fun r ↦ ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r ^ 2 +
        ((n + 1 : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2)))
      (g := fun r ↦ ENNReal.ofReal (r * (realSinCoeff (radialDerivFun u r) (n + 1) ^ 2 +
        (((n + 1 : ℕ) : ℝ) / r) ^ 2 * radialSinCoeff u (n + 1) r ^ 2)))
      fun r hr ↦ by
        dsimp only
        rw [(hasDerivAt_radialCoeff hdiff (n + 1) hr).2.deriv, Nat.cast_succ]).trans hs_eq
    have hcongr_c2 : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (realCosCoeff (radialDerivFun u r) (n + 1) -
          (((n + 1 : ℕ) : ℝ) / r) * radialCosCoeff u (n + 1) r) ^ 2)) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialCosCoeff u (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialCosCoeff u (n + 1) r) ^ 2) :=
      setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr ↦ by
        rw [(hasDerivAt_radialCoeff hdiff (n + 1) hr).1.deriv, Nat.cast_succ]
    have hcongr_s2 : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (realSinCoeff (radialDerivFun u r) (n + 1) -
          (((n + 1 : ℕ) : ℝ) / r) * radialSinCoeff u (n + 1) r) ^ 2)) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialSinCoeff u (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialSinCoeff u (n + 1) r) ^ 2) :=
      setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr ↦ by
        rw [(hasDerivAt_radialCoeff hdiff (n + 1) hr).2.deriv, Nat.cast_succ]
    rw [hcongr_c1, hcongr_s1, hcongr_c2, hcongr_s2, Nat.cast_succ, hc1, hs1]
    have hadd_e : ENNReal.ofReal (((n : ℝ) + 1) * realCosCoeff f (n + 1) ^ 2) +
        ENNReal.ofReal (((n : ℝ) + 1) * realSinCoeff f (n + 1) ^ 2) =
      ENNReal.ofReal (((n : ℝ) + 1) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2)) :=
      by rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← hadd_e]; ac_rfl
  simp_rw [hmode]
  rw [tsum_add, mul_add, ← circleDirichletEnergy_eq_tsum, radialDirichletDefect]
  ac_rfl

private lemma deriv_radialCoeff_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f (haarAddCircle (T := 2 * Real.pi))) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    deriv (radialCosCoeff (diskPoissonIntegral f) 0) r = 0 ∧
      ∀ n : ℕ,
        deriv (radialCosCoeff (diskPoissonIntegral f) (n + 1)) r =
          ((n + 1 : ℝ) / r) * radialCosCoeff (diskPoissonIntegral f) (n + 1) r ∧
        deriv (radialSinCoeff (diskPoissonIntegral f) (n + 1)) r =
          ((n + 1 : ℝ) / r) * radialSinCoeff (diskPoissonIntegral f) (n + 1) r := by
  have hev0 : radialCosCoeff (diskPoissonIntegral f) 0 =ᶠ[nhds r] fun _ ↦ realCosCoeff f 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      (radialFourierCoeff_diskPoissonIntegral hf (Set.Ioo_subset_Icc_self hs)).1
  refine ⟨by rw [hev0.deriv_eq, deriv_const], fun n ↦ ?_⟩
  have hevc : radialCosCoeff (diskPoissonIntegral f) (n + 1) =ᶠ[nhds r]
      fun s ↦ s ^ (n + 1) * realCosCoeff f (n + 1) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      ((radialFourierCoeff_diskPoissonIntegral hf (Set.Ioo_subset_Icc_self hs)).2 n).1
  have hevs : radialSinCoeff (diskPoissonIntegral f) (n + 1) =ᶠ[nhds r]
      fun s ↦ s ^ (n + 1) * realSinCoeff f (n + 1) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      ((radialFourierCoeff_diskPoissonIntegral hf (Set.Ioo_subset_Icc_self hs)).2 n).2
  have hpow : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) * c)
      (((n + 1 : ℝ) / r) * (r ^ (n + 1) * c)) r := fun c ↦ by
    refine (((hasDerivAt_pow (n + 1) r).mul_const c)).congr_deriv ?_
    have hr0 : r ≠ 0 := hr.1.ne'
    push_cast; rw [pow_succ]; field_simp
  have hrc := ((radialFourierCoeff_diskPoissonIntegral hf (Set.Ioo_subset_Icc_self hr)).2 n).1
  have hrs := ((radialFourierCoeff_diskPoissonIntegral hf (Set.Ioo_subset_Icc_self hr)).2 n).2
  exact ⟨by rw [hevc.deriv_eq, (hpow _).deriv, hrc], by rw [hevs.deriv_eq, (hpow _).deriv, hrs]⟩

/-- The interior Dirichlet energy of the Poisson integral `diskPoissonIntegral f` equals the
boundary `H^{1/2}` Dirichlet energy `circleDirichletEnergy f` (including the `⊤` case). -/
theorem diskDirichletEnergy_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) :
    diskDirichletEnergy (diskPoissonIntegral f) = circleDirichletEnergy f := by
  have hfi : Integrable f haarAddCircle :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [diskDirichletEnergy_eq_circleDirichletEnergy_add_defect
    (diskPoissonIntegral_mem_dirichletAdmissibleSet hf)]
  suffices radialDirichletDefect (diskPoissonIntegral f) = 0 by rw [this, add_zero]
  unfold radialDirichletDefect
  have h0 : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r * deriv (radialCosCoeff (diskPoissonIntegral f) 0) r ^ 2)) = 0 :=
    (setLIntegral_congr_fun isOpen_Ioo.measurableSet (g := fun _ ↦ 0) fun r hr ↦ by
      simp [(deriv_radialCoeff_diskPoissonIntegral hfi hr).1]).trans lintegral_zero
  have hn : ∀ n : ℕ,
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialCosCoeff (diskPoissonIntegral f) (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialCosCoeff (diskPoissonIntegral f) (n + 1) r) ^ 2)) +
      (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialSinCoeff (diskPoissonIntegral f) (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialSinCoeff (diskPoissonIntegral f) (n + 1) r) ^ 2)) = 0 := by
    intro n
    have h1 : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialCosCoeff (diskPoissonIntegral f) (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialCosCoeff (diskPoissonIntegral f) (n + 1) r) ^ 2)) = 0 :=
      (setLIntegral_congr_fun isOpen_Ioo.measurableSet (g := fun _ ↦ 0) fun r hr ↦ by
        simp [((deriv_radialCoeff_diskPoissonIntegral hfi hr).2 n).1]).trans lintegral_zero
    have h2 : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (deriv (radialSinCoeff (diskPoissonIntegral f) (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialSinCoeff (diskPoissonIntegral f) (n + 1) r) ^ 2)) = 0 :=
      (setLIntegral_congr_fun isOpen_Ioo.measurableSet (g := fun _ ↦ 0) fun r hr ↦ by
        simp [((deriv_radialCoeff_diskPoissonIntegral hfi hr).2 n).2]).trans lintegral_zero
    rw [h1, h2, add_zero]
  simp [h0, hn]

/-- Lower bound half of Dirichlet's principle: every `u ∈ dirichletAdmissibleSet f` has interior
Dirichlet energy at least `circleDirichletEnergy f`. -/
theorem circleDirichletEnergy_le_diskDirichletEnergy {f : AddCircle (2 * Real.pi) → ℝ}
    {u : ℂ → ℝ} (hu : u ∈ dirichletAdmissibleSet f) :
    circleDirichletEnergy f ≤ diskDirichletEnergy u := by
  rw [diskDirichletEnergy_eq_circleDirichletEnergy_add_defect hu]
  exact le_self_add

/-- Dirichlet's variational principle on the unit disk: for any continuous boundary datum `f`,
the minimum interior Dirichlet energy over `dirichletAdmissibleSet f` is achieved by the Poisson
integral `diskPoissonIntegral f` and equals the boundary Dirichlet energy `circleDirichletEnergy f`.
-/
theorem minDiskDirichletEnergy_eq {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    minDiskDirichletEnergy f = diskDirichletEnergy (diskPoissonIntegral f) ∧
      minDiskDirichletEnergy f = circleDirichletEnergy f := by
  have hmin : minDiskDirichletEnergy f = circleDirichletEnergy f := by
    refine le_antisymm ?_ (le_iInf₂ fun u hu ↦ circleDirichletEnergy_le_diskDirichletEnergy hu)
    exact (iInf₂_le (diskPoissonIntegral f)
      (diskPoissonIntegral_mem_dirichletAdmissibleSet hf)).trans_eq
        (diskDirichletEnergy_diskPoissonIntegral hf)
  exact ⟨hmin.trans (diskDirichletEnergy_diskPoissonIntegral hf).symm, hmin⟩

/-- Uniqueness of the Dirichlet-energy minimizer: if `f` is continuous with
`circleDirichletEnergy f < ⊤` and `u ∈ dirichletAdmissibleSet f` satisfies
`diskDirichletEnergy u = circleDirichletEnergy f`, then `u = diskPoissonIntegral f` on `𝔻̄`. -/
theorem eqOn_diskPoissonIntegral_of_diskDirichletEnergy_eq {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) (hE : circleDirichletEnergy f < ⊤)
    {u : ℂ → ℝ} (hu : u ∈ dirichletAdmissibleSet f)
    (huE : diskDirichletEnergy u = circleDirichletEnergy f) :
    Set.EqOn u (diskPoissonIntegral f) (Metric.closedBall (0 : ℂ) 1) := by
  have hdef0 : radialDirichletDefect u = 0 := by
    have h := diskDirichletEnergy_eq_circleDirichletEnergy_add_defect hu
    rw [huE] at h
    exact (ENNReal.add_right_inj hE.ne).mp (by simpa using h.symm)
  obtain ⟨hcont, hdiff, hbdry⟩ := hu
  have hzero_of_lint : ∀ {q : ℝ → ℝ}, ContinuousOn q (Set.Ioo 0 1) →
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q r) →
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (q r)) = 0 →
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, q r = 0 := fun {q} hq hnn hl r hr ↦ by
    by_contra hne
    have hpos : 0 < q r := lt_of_le_of_ne (hnn r hr) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hq r hr) (q r / 2) (half_pos hpos)
    set δ' := min δ (min r (1 - r))
    have hδ' : 0 < δ' := lt_min hδ (lt_min hr.1 (sub_pos.mpr hr.2))
    have hsub : Metric.ball r δ' ⊆ Set.Ioo 0 1 := fun s hs ↦ by
      have hs' := abs_lt.mp (by simpa [Real.dist_eq] using mem_ball.mp hs)
      have h1 : δ' ≤ r := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ' ≤ 1 - r := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hge : ENNReal.ofReal (q r / 2) * volume (Metric.ball r δ') ≤
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (q s) := by
      refine (setLIntegral_const (Metric.ball r δ') (ENNReal.ofReal (q r / 2))).symm.trans_le ?_
      refine (setLIntegral_mono' isOpen_ball.measurableSet fun s hs ↦ ?_).trans
        (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
      have hd : dist s r < δ := (mem_ball.mp hs).trans_le (min_le_left _ _)
      have hqs := abs_lt.mp (by simpa [Real.dist_eq] using hball (hsub hs) hd)
      exact ENNReal.ofReal_le_ofReal (by linarith [hqs.1])
    rw [hl, nonpos_iff_eq_zero, mul_eq_zero] at hge
    rcases hge with h1 | h2
    · exact (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne' h1
    · exact (Metric.measure_ball_pos volume r hδ').ne' h2
  rw [radialDirichletDefect, add_eq_zero, mul_eq_zero, mul_eq_zero, tsum_eq_zero_iff] at hdef0
  have hl0 := hdef0.1.resolve_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hln := hdef0.2.resolve_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc1 : ∀ m, radialCosCoeff u m 1 = realCosCoeff f m :=
    fun m ↦ (radialFourierCoeff_one_of_eq hbdry m).1
  have hs1 : ∀ m, radialSinCoeff u m 1 = realSinCoeff f m :=
    fun m ↦ (radialFourierCoeff_one_of_eq hbdry m).2
  have hc0_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, radialCosCoeff u 0 r = realCosCoeff f 0 := by
    have hd0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv (radialCosCoeff u 0) s = 0 := fun s hs ↦ by
      have hq_cont : ContinuousOn (fun t ↦ t * deriv (radialCosCoeff u 0) t ^ 2) (Set.Ioo 0 1) :=
        (continuousOn_id.mul ((continuousOn_deriv_radialCoeff hdiff 0).1.pow 2)).congr fun t ht ↦
          by rw [(hasDerivAt_radialCoeff hdiff 0 ht).1.deriv]; rfl
      have hz := hzero_of_lint hq_cont (fun t ht ↦ mul_nonneg ht.1.le (sq_nonneg _)) hl0 s hs
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hs.1.ne')
    intro r hr
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · exact hc1 0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (radialCosCoeff u 0)
        (deriv (radialCosCoeff u 0)) hr1
        ((continuousOn_radialCoeff hcont 0).1.mono (Set.Icc_subset_Icc hr.1 le_rfl))
        (fun s hs ↦ by
          have hd := (hasDerivAt_radialCoeff hdiff 0 ⟨hr.1.trans_lt hs.1, hs.2⟩).1
          exact hd.deriv.symm ▸ hd)
      rw [hd0 c ⟨hr.1.trans_lt hc.1, hc.2⟩, eq_comm, div_eq_zero_iff] at hslope
      have heq : radialCosCoeff u 0 r = radialCosCoeff u 0 1 := by
        linarith [hslope.resolve_right (sub_ne_zero.mpr hr1.ne')]
      rwa [hc1 0] at heq
  have hmode_eq : ∀ (A A' : ℝ → ℝ) (n : ℕ),
      ContinuousOn A (Set.Icc 0 1) → A 0 = 0 → ContinuousOn A' (Set.Ioo 0 1) →
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' s) s) →
      (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (s * (deriv A s - ((n + 1 : ℝ) / s) * A s) ^ 2)) = 0 →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, A r = r ^ (n + 1) * A 1 := by
    intro A A' n hAc hA0 hA'c hAd hl r hr
    have hode : ∀ s ∈ Set.Ioo (0 : ℝ) 1, A' s = ((n + 1 : ℝ) / s) * A s := fun s hs ↦ by
      have hnr : ContinuousOn (fun t : ℝ ↦ (n + 1 : ℝ) / t) (Set.Ioo 0 1) :=
        continuousOn_const.div continuousOn_id fun t ht ↦ ht.1.ne'
      have hq : ContinuousOn (fun t ↦ t * (deriv A t - ((n + 1 : ℝ) / t) * A t) ^ 2)
          (Set.Ioo 0 1) :=
        (continuousOn_id.mul ((hA'c.sub (hnr.mul (hAc.mono Set.Ioo_subset_Icc_self))).pow 2)).congr
          fun t ht ↦ by rw [(hAd t ht).deriv]; rfl
      have hz := hzero_of_lint hq (fun t ht ↦ mul_nonneg ht.1.le (sq_nonneg _)) hl s hs
      have hsub0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hs.1.ne')
      rw [(hAd s hs).deriv] at hsub0; linarith
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp [hA0]
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · simp
      · let Q : ℝ → ℝ := fun s ↦ A s / s ^ (n + 1)
        have hQc : ContinuousOn Q (Set.Icc r 1) :=
          (hAc.mono (Set.Icc_subset_Icc hr0.le le_rfl)).div (continuousOn_pow (n + 1))
            fun s hs ↦ pow_ne_zero _ (hr0.trans_le hs.1).ne'
        have hQd : ∀ s ∈ Set.Ioo r 1, HasDerivAt Q 0 s := fun s hs ↦ by
          have hs0 : 0 < s := hr0.trans hs.1
          have hs_ne : s ≠ 0 := hs0.ne'
          refine ((hAd s ⟨hs0, hs.2⟩).div (hasDerivAt_pow (n + 1) s)
            (pow_ne_zero _ hs_ne)).congr_deriv ?_
          rw [hode s ⟨hs0, hs.2⟩]; push_cast; field_simp; ring
        obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Q (fun _ ↦ 0) hr1 hQc hQd
        rw [eq_comm, div_eq_zero_iff] at hslope
        have hQeq : Q r = Q 1 := by linarith [hslope.resolve_right (sub_ne_zero.mpr hr1.ne')]
        dsimp [Q] at hQeq
        rw [one_pow, div_one, div_eq_iff (pow_ne_zero _ hr0.ne')] at hQeq
        linarith
  have hfi : Integrable f haarAddCircle :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hslice_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ : AddCircle (2 * Real.pi),
      u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) =
        diskPoissonIntegral f
          ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ)) := by
    intro r hr θ
    let d : AddCircle (2 * Real.pi) → ℝ := fun φ ↦
      u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ)) -
        diskPoissonIntegral f ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ))
    have hmem : ∀ φ : AddCircle (2 * Real.pi),
        (r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ) ∈
          Metric.closedBall (0 : ℂ) 1 := fun φ ↦ by
      simp [abs_of_nonneg hr.1, Circle.norm_coe, hr.2]
    have hu_c : Continuous fun φ : AddCircle (2 * Real.pi) ↦
        u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ)) :=
      hcont.comp_continuous (by fun_prop) hmem
    have hF_c : Continuous fun φ : AddCircle (2 * Real.pi) ↦
        diskPoissonIntegral f ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ)) :=
      (continuousOn_diskPoissonIntegral hf).comp_continuous (by fun_prop) hmem
    have hu_i : Integrable (fun φ ↦
        u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ))) haarAddCircle :=
      hu_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_i : Integrable (fun φ ↦
        diskPoissonIntegral f ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ)))
        haarAddCircle :=
      hF_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨hFc0, hFcn⟩ := radialFourierCoeff_diskPoissonIntegral hfi hr
    have hd0 : d = 0 := by
      refine eq_zero_of_continuous_of_forall_realFourierCoeff_eq_zero (hu_c.sub hF_c)
        (fun m ↦ ?_) (fun m ↦ ?_)
      · change realCosCoeff ((fun φ ↦ u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ :
          Circle) : ℂ))) - fun φ ↦ diskPoissonIntegral f
            ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ))) m = 0
        rw [realCosCoeff_sub hu_i hF_i, ← radialCosCoeff_eq_realCosCoeff,
          ← radialCosCoeff_eq_realCosCoeff]
        rcases m with _ | n
        · rw [hc0_eq r hr, hFc0, sub_self]
        · have hlc := (add_eq_zero.mp (hln n)).1
          have huc := hmode_eq _ _ n (continuousOn_radialCoeff hcont (n + 1)).1
            (radialCoeff_zero u (n + 1) (Nat.succ_pos n)).1
            (continuousOn_deriv_radialCoeff hdiff (n + 1)).1
            (fun s hs ↦ (hasDerivAt_radialCoeff hdiff (n + 1) hs).1) hlc r hr
          rw [hc1 (n + 1)] at huc
          rw [huc, (hFcn n).1, sub_self]
      · rcases m with _ | n
        · simp
        · change realSinCoeff ((fun φ ↦ u ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ :
            Circle) : ℂ))) - fun φ ↦ diskPoissonIntegral f
              ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' φ : Circle) : ℂ))) (n + 1) = 0
          rw [realSinCoeff_sub hu_i hF_i, ← radialSinCoeff_eq_realSinCoeff,
            ← radialSinCoeff_eq_realSinCoeff]
          have hls := (add_eq_zero.mp (hln n)).2
          have hus := hmode_eq _ _ n (continuousOn_radialCoeff hcont (n + 1)).2
            (radialCoeff_zero u (n + 1) (Nat.succ_pos n)).2
            (continuousOn_deriv_radialCoeff hdiff (n + 1)).2
            (fun s hs ↦ (hasDerivAt_radialCoeff hdiff (n + 1) hs).2) hls r hr
          rw [hs1 (n + 1)] at hus
          rw [hus, (hFcn n).2, sub_self]
    exact sub_eq_zero.mp (congrFun hd0 θ)
  intro z hz
  have hz_eq := (_root_.Complex.norm_mul_exp_arg_mul_I z).symm
  have hr : ‖z‖ ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg z, by simpa [mem_closedBall_zero_iff] using hz⟩
  simpa [homeomorphCircle'_coe_exp, ← hz_eq] using
    hslice_eq ‖z‖ hr (_root_.Complex.arg z : AddCircle (2 * Real.pi))

/-- Pythagorean Dirichlet orthogonality: for any continuous boundary datum `f` and any
`g ∈ dirichletAdmissibleSet 0` (vanishing on `∂𝔻`),
`diskDirichletEnergy (P[f] + g) = diskDirichletEnergy (P[f]) + diskDirichletEnergy g`. -/
theorem diskDirichletEnergy_add_of_eq_zero_on_sphere {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) {g : ℂ → ℝ} (hg : g ∈ dirichletAdmissibleSet 0) :
    diskDirichletEnergy (fun z ↦ diskPoissonIntegral f z + g z) =
      diskDirichletEnergy (diskPoissonIntegral f) + diskDirichletEnergy g := by
  set F := diskPoissonIntegral f
  have hFg : (fun z ↦ F z + g z) ∈ dirichletAdmissibleSet f :=
    ⟨(continuousOn_diskPoissonIntegral hf).add hg.1,
      (contDiffOn_diskPoissonIntegral hf 1).add hg.2.1,
      fun θ ↦ by simp [F, diskPoissonIntegral_exp, hg.2.2 θ]⟩
  have hfi : Integrable f haarAddCircle :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrad_add : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      radialCosCoeff (fun z ↦ F z + g z) n s = radialCosCoeff F n s + radialCosCoeff g n s ∧
      radialSinCoeff (fun z ↦ F z + g z) n s = radialSinCoeff F n s + radialSinCoeff g n s := by
    intro s hs n
    have hmem : ∀ θ : AddCircle (2 * Real.pi),
        (s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ) ∈
          Metric.closedBall (0 : ℂ) 1 := fun θ ↦ by
      simp [abs_of_pos hs.1, Circle.norm_coe, hs.2.le]
    have hFi : Integrable (fun θ ↦
        F ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) haarAddCircle :=
      ((continuousOn_diskPoissonIntegral hf).comp_continuous (by fun_prop)
        hmem).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgi : Integrable (fun θ ↦
        g ((s : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) haarAddCircle :=
      (hg.1.comp_continuous (by fun_prop)
        hmem).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [radialCosCoeff_eq_realCosCoeff, radialSinCoeff_eq_realSinCoeff]
    exact ⟨realCosCoeff_add hFi hgi n, realSinCoeff_add hFi hgi n⟩
  have hdef_eq : radialDirichletDefect (fun z ↦ F z + g z) = radialDirichletDefect g := by
    unfold radialDirichletDefect
    have h0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        deriv (radialCosCoeff (fun z ↦ F z + g z) 0) r = deriv (radialCosCoeff g 0) r := by
      intro r hr
      have hev : radialCosCoeff (fun z ↦ F z + g z) 0 =ᶠ[nhds r]
          fun s ↦ realCosCoeff f 0 + radialCosCoeff g 0 s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ by
          rw [(hrad_add s hs 0).1,
            (radialFourierCoeff_diskPoissonIntegral hfi (Set.Ioo_subset_Icc_self hs)).1]
      rw [hev.deriv_eq, deriv_const_add]
    have hnc : ∀ n, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        deriv (radialCosCoeff (fun z ↦ F z + g z) (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialCosCoeff (fun z ↦ F z + g z) (n + 1) r =
        deriv (radialCosCoeff g (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialCosCoeff g (n + 1) r := fun n r hr ↦ by
      have hev : radialCosCoeff (fun z ↦ F z + g z) (n + 1) =ᶠ[nhds r]
          fun s ↦ radialCosCoeff F (n + 1) s + radialCosCoeff g (n + 1) s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ (hrad_add s hs (n + 1)).1
      have hdF := (hasDerivAt_radialCoeff (contDiffOn_diskPoissonIntegral hf 1) (n + 1) hr).1
      have hdg := (hasDerivAt_radialCoeff hg.2.1 (n + 1) hr).1
      have hda : deriv (fun s ↦ radialCosCoeff F (n + 1) s + radialCosCoeff g (n + 1) s) r =
          deriv (radialCosCoeff F (n + 1)) r + deriv (radialCosCoeff g (n + 1)) r :=
        (HasDerivAt.add hdF hdg).deriv.trans (by rw [← hdF.deriv, ← hdg.deriv])
      rw [hev.deriv_eq, hda,
        ((deriv_radialCoeff_diskPoissonIntegral hfi hr).2 n).1, (hrad_add r hr (n + 1)).1]
      ring
    have hns : ∀ n, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        deriv (radialSinCoeff (fun z ↦ F z + g z) (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialSinCoeff (fun z ↦ F z + g z) (n + 1) r =
        deriv (radialSinCoeff g (n + 1)) r -
          ((n + 1 : ℝ) / r) * radialSinCoeff g (n + 1) r := fun n r hr ↦ by
      have hev : radialSinCoeff (fun z ↦ F z + g z) (n + 1) =ᶠ[nhds r]
          fun s ↦ radialSinCoeff F (n + 1) s + radialSinCoeff g (n + 1) s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ (hrad_add s hs (n + 1)).2
      have hdF := (hasDerivAt_radialCoeff (contDiffOn_diskPoissonIntegral hf 1) (n + 1) hr).2
      have hdg := (hasDerivAt_radialCoeff hg.2.1 (n + 1) hr).2
      have hda : deriv (fun s ↦ radialSinCoeff F (n + 1) s + radialSinCoeff g (n + 1) s) r =
          deriv (radialSinCoeff F (n + 1)) r + deriv (radialSinCoeff g (n + 1)) r :=
        (HasDerivAt.add hdF hdg).deriv.trans (by rw [← hdF.deriv, ← hdg.deriv])
      rw [hev.deriv_eq, hda,
        ((deriv_radialCoeff_diskPoissonIntegral hfi hr).2 n).2, (hrad_add r hr (n + 1)).2]
      ring
    congr 1
    · congr 1; exact setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr ↦ by rw [h0 r hr]
    · congr 1; refine tsum_congr fun n ↦ ?_; congr 1
      · exact setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr ↦ by rw [hnc n r hr]
      · exact setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr ↦ by rw [hns n r hr]
  rw [diskDirichletEnergy_eq_circleDirichletEnergy_add_defect hFg, hdef_eq,
    diskDirichletEnergy_diskPoissonIntegral hf,
    diskDirichletEnergy_eq_circleDirichletEnergy_add_defect hg,
    circleDirichletEnergy_zero, zero_add]

end

end Complex

end PaperLib
