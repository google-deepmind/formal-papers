module

public import PaperLib.Geometry.Hyperbolic.ConformalDensity
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Poincaré Ball Compactification, Extended Poisson Kernel, and Critical Exponent

This module develops the Poincaré ball compactification of `HypSpace m`, the continuous extension
of the hyperbolic Poisson kernel and `LorentzGroup m`-action to the closed unit ball
`closedBall 0 1 ⊂ ℝ^{m+1}`, uniform discreteness of subsets of `HypSpace m`, the ball-packing
upper bound `D ≤ m` on the Poincaré critical exponent, and the visual-boundary limit set of a
subset of `HypSpace m`.

## Main declarations

* `PaperLib.HyperbolicConformal.poincareBallEmbed`,
  `PaperLib.HyperbolicConformal.sphereToClosedBall`,
  `PaperLib.HyperbolicConformal.lorentzClosedBall`: canonical embeddings of `HypSpace m` and
  `HypSphere m` into `closedBall (0 : ℝ^{m+1}) 1` and continuous extension of the
  `LorentzGroup m`-action.
* `PaperLib.HyperbolicConformal.extPoissonKernel`,
  `PaperLib.HyperbolicConformal.extPoissonKernel_hypOrigin_mem_Icc`:
  continuous extension of `poissonKernel z z'` to `closedBall (0 : ℝ^{m+1}) 1`, agreeing with
  `poissonKernel` on `HypSphere m` and with `cosh(hypDist z w) / cosh(hypDist z' w)` on
  `poincareBallEmbed w`.
* `PaperLib.HyperbolicConformal.tendsto_exp_sub_dist_sub_extPoissonKernel`: uniform convergence of
  `exp(hypDist z w - hypDist z' w)` to `extPoissonKernel z z' (poincareBallEmbed w)` as
  `hypDist (hypOrigin m) w → ∞`.
* `PaperLib.HyperbolicConformal.IsUniformlyDiscrete`,
  `PaperLib.HyperbolicConformal.criticalExponent`: uniform separation predicate and Poincaré
  critical exponent on subsets of `HypSpace m`, with
  `finite_inter_closedBall_of_isUniformlyDiscrete`, `card_shell_le_exp_mul`,
  `summable_exp_neg_mul_hypDist_of_gt_dim`, `criticalExponent_mem_Icc`,
  `summable_of_criticalExponent_lt`, `not_summable_of_lt_criticalExponent`, and
  `isCompact_closedHypBall`.
* `PaperLib.HyperbolicConformal.limitSet`: visual-boundary limit set of any subset `V ⊆ HypSpace m`
  on `HypSphere m`, with `isClosed_limitSet`, `limitSet_mono`, `limitSet_eq_empty_of_finite`,
  `limitSet_empty`, `limitSet_singleton`, `limitSet_univ`, and measure-support pullback helpers.

## References

* S. J. Patterson, *The limit set of a Fuchsian group*, Acta Math. 136 (1976), 241–273,
  DOI `10.1007/BF02392046`.
* D. Sullivan, *The density at infinity of a discrete group of hyperbolic motions*, Publ. Math.
  IHÉS 50 (1979), 171–202, DOI `10.1007/BF02684773`.
* P. J. Nicholls, *The Ergodic Theory of Discrete Groups*, Cambridge University Press, 1989,
  DOI `10.1017/CBO9780511600678`.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, 2006,
  DOI `10.1007/978-0-387-47322-2`.
* M. Culler and P. B. Shalen, *Paradoxical decompositions, 2-generator Kleinian groups, and volumes
  of hyperbolic 3-manifolds*, J. Amer. Math. Soc. 5 (1992), 231–288,
  DOI `10.1090/S0894-0347-1992-1135928-4`.
* G. He, *Short curves on hyperbolic surfaces* (2017), `arXiv:1706.09069`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real InnerProductSpace

namespace PaperLib.HyperbolicConformal

open TauCeti TauCeti.Mostow TauCeti.Mostow.LorentzGroup

private abbrev ClosedUnitBall (m : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-! ### Part 1: Poincaré Ball Compactification and Continuous Extended Poisson Kernel -/

section PoincareBall

variable {m : ℕ}

/-- Embed `HypSpace m` into `closedBall (0 : ℝ^{m+1}) 1` via `x ↦ (1 + hypTime x)⁻¹ • x`. -/
def poincareBallEmbed (x : HypSpace m) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨(1 + hypTime x.ofWithMetric)⁻¹ • x.ofWithMetric, by
    have hden : 0 < 1 + hypTime x.ofWithMetric := by linarith [hypTime_pos x.ofWithMetric]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
      ← div_eq_inv_mul, div_le_one hden]
    linarith [norm_lt_hypTime x.ofWithMetric]⟩

theorem poincareBallEmbed_def (x : HypSpace m) :
    (poincareBallEmbed x : EuclideanSpace ℝ (Fin (m + 1))) =
      (1 + hypTime x.ofWithMetric)⁻¹ • x.ofWithMetric := by rfl

theorem norm_poincareBallEmbed_lt_one (x : HypSpace m) :
    ‖(poincareBallEmbed x : EuclideanSpace ℝ (Fin (m + 1)))‖ < 1 := by
  have hden : 0 < 1 + hypTime x.ofWithMetric := by linarith [hypTime_pos x.ofWithMetric]
  rw [poincareBallEmbed_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
    ← div_eq_inv_mul, div_lt_one hden]
  linarith [norm_lt_hypTime x.ofWithMetric]

/-- Embed the visual boundary sphere `HypSphere m` into `closedBall (0 : ℝ^{m+1}) 1`. -/
def sphereToClosedBall (θ : HypSphere m) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨θ.val, by rw [mem_closedBall_zero_iff, hypSphere_norm]⟩

theorem sphereToClosedBall_def (θ : HypSphere m) :
    (sphereToClosedBall θ : EuclideanSpace ℝ (Fin (m + 1))) = θ.val := by rfl

@[simp]
theorem norm_sphereToClosedBall (θ : HypSphere m) :
    ‖(sphereToClosedBall θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
  hypSphere_norm θ

theorem continuous_sphereToClosedBall : Continuous (sphereToClosedBall (m := m)) :=
  continuous_subtypeVal.subtype_mk _

theorem sphereToClosedBall_injective : Function.Injective (sphereToClosedBall (m := m)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ClosedUnitBall m → _) h)

theorem range_sphereToClosedBall :
    Set.range (sphereToClosedBall (m := m)) =
      {v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1} := by
  ext ⟨v, _⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.ext_iff, sphereToClosedBall_def]
  exact ⟨fun ⟨θ, h⟩ ↦ h ▸ hypSphere_norm θ,
    fun h ↦ ⟨⟨v, mem_sphere_zero_iff_norm.mpr h⟩, rfl⟩⟩

private theorem norm_stereoVec_le_one (v : ClosedUnitBall m) :
    ‖(2 / (1 + ‖v.val‖ ^ 2)) • v.val‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (1 - ‖v.val‖), mem_closedBall_zero_iff.mp v.property]

private theorem extPoisson_denom_pos (z : HypSpace m) (v : ClosedUnitBall m) :
    0 < hypTime z.ofWithMetric - ⟪z.ofWithMetric, (2 / (1 + ‖v.val‖ ^ 2)) • v.val⟫_ℝ := by
  linarith [real_inner_le_norm z.ofWithMetric ((2 / (1 + ‖v.val‖ ^ 2)) • v.val),
    mul_le_of_le_one_right (norm_nonneg z.ofWithMetric) (norm_stereoVec_le_one v),
    norm_lt_hypTime z.ofWithMetric]

/-- Continuous extension of `poissonKernel z z'` to `closedBall (0 : ℝ^{m+1}) 1`. -/
def extPoissonKernel (z z' : HypSpace m)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : ℝ :=
  (hypTime z.ofWithMetric - ⟪z.ofWithMetric, (2 / (1 + ‖v.val‖ ^ 2)) • v.val⟫_ℝ) /
    (hypTime z'.ofWithMetric - ⟪z'.ofWithMetric, (2 / (1 + ‖v.val‖ ^ 2)) • v.val⟫_ℝ)

theorem extPoissonKernel_def (z z' : HypSpace m)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    extPoissonKernel z z' v =
      (hypTime z.ofWithMetric -
          ⟪z.ofWithMetric,
            (2 / (1 + ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) •
              (v : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) /
        (hypTime z'.ofWithMetric -
          ⟪z'.ofWithMetric,
            (2 / (1 + ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) •
              (v : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) := by rfl

theorem extPoissonKernel_pos (z z' : HypSpace m)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    0 < extPoissonKernel z z' v :=
  div_pos (extPoisson_denom_pos z v) (extPoisson_denom_pos z' v)

theorem continuous_extPoissonKernel (z z' : HypSpace m) :
    Continuous (extPoissonKernel z z') := by
  have hmap : Continuous (fun v : ClosedUnitBall m ↦ (2 / (1 + ‖v.val‖ ^ 2)) • v.val) :=
    (continuous_const.div (continuous_const.add (continuous_subtypeVal.norm.pow 2))
      fun v ↦ (by positivity : (0 : ℝ) < 1 + ‖v.val‖ ^ 2).ne').smul continuous_subtypeVal
  exact (continuous_const.sub (continuous_const.inner hmap)).div
    (continuous_const.sub (continuous_const.inner hmap)) fun v ↦ (extPoisson_denom_pos z' v).ne'

@[simp]
theorem extPoissonKernel_sphere (z z' : HypSpace m) (θ : HypSphere m) :
    extPoissonKernel z z' (sphereToClosedBall θ) = poissonKernel z z' θ := by
  rw [extPoissonKernel_def, sphereToClosedBall_def, hypSphere_norm]
  norm_num; rw [poissonKernel_def, Real.exp_sub, exp_busemann, exp_busemann]

/-- Pointwise exponential bounds on `extPoissonKernel (hypOrigin m) z` over the closed unit ball. -/
theorem extPoissonKernel_hypOrigin_mem_Icc (z : HypSpace m)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Real.exp (-hypDist (hypOrigin m) z) ≤ extPoissonKernel (hypOrigin m) z v ∧
      extPoissonKernel (hypOrigin m) z v ≤ Real.exp (hypDist (hypOrigin m) z) := by
  set t := hypDist (hypOrigin m) z; set w := (2 / (1 + ‖v.val‖ ^ 2)) • v.val
  have hcs := abs_le.mp ((abs_real_inner_le_norm z.ofWithMetric w).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_stereoVec_le_one v)))
  have hlo : Real.exp (-t) ≤ hypTime z.ofWithMetric - ⟪z.ofWithMetric, w⟫_ℝ := by
    have : Real.cosh t - Real.sinh t = Real.exp (-t) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [hypTime_eq_cosh_hypDist z, norm_eq_sinh_hypDist z, hcs.2]
  have hhi : hypTime z.ofWithMetric - ⟪z.ofWithMetric, w⟫_ℝ ≤ Real.exp t := by
    have : Real.cosh t + Real.sinh t = Real.exp t := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [hypTime_eq_cosh_hypDist z, norm_eq_sinh_hypDist z, hcs.1]
  rw [extPoissonKernel_def, ofWithMetric_hypOrigin, hypTime_zero, inner_zero_left, sub_zero,
    one_div]
  exact ⟨Real.exp_neg t ▸ inv_anti₀ (lt_of_lt_of_le (Real.exp_pos (-t)) hlo) hhi,
    by rw [← inv_inv (Real.exp t), ← Real.exp_neg]; exact inv_anti₀ (Real.exp_pos (-t)) hlo⟩

@[simp]
theorem extPoissonKernel_poincareBallEmbed (z z' w : HypSpace m) :
    extPoissonKernel z z' (poincareBallEmbed w) =
      Real.cosh (hypDist z w) / Real.cosh (hypDist z' w) := by
  have ht : 0 < hypTime w.ofWithMetric := hypTime_pos w.ofWithMetric
  have hden : 0 < 1 + hypTime w.ofWithMetric := by linarith
  have hsq : hypTime w.ofWithMetric ^ 2 = 1 + ‖w.ofWithMetric‖ ^ 2 := hypTime_sq w.ofWithMetric
  have hnorm : ‖(poincareBallEmbed w).val‖ ^ 2 =
      ‖w.ofWithMetric‖ ^ 2 / (1 + hypTime w.ofWithMetric) ^ 2 := by
    rw [poincareBallEmbed_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
      ← div_eq_inv_mul, div_pow]
  have hvec : (2 / (1 + ‖(poincareBallEmbed w).val‖ ^ 2)) • (poincareBallEmbed w).val =
      (hypTime w.ofWithMetric)⁻¹ • w.ofWithMetric := by
    rw [hnorm, poincareBallEmbed_def, smul_smul]; congr 1
    have hpos : 0 < 1 + ‖w.ofWithMetric‖ ^ 2 / (1 + hypTime w.ofWithMetric) ^ 2 := by positivity
    field_simp [ht.ne', hden.ne', hpos.ne']; nlinarith
  rw [extPoissonKernel_def, hvec, inner_smul_right, inner_smul_right, cosh_hypDist_eq,
    cosh_hypDist_eq]
  field_simp [ht.ne']

/-- Uniform convergence of `exp(hypDist z w - hypDist z' w)` to
`extPoissonKernel z z' (poincareBallEmbed w)` as `hypDist (hypOrigin m) w → ∞`. -/
theorem tendsto_exp_sub_dist_sub_extPoissonKernel (z z' : HypSpace m) :
    ∀ ε > 0, ∃ R : ℝ, ∀ w : HypSpace m, R ≤ hypDist (hypOrigin m) w →
      |Real.exp (hypDist z w - hypDist z' w) -
        extPoissonKernel z z' (poincareBallEmbed w)| < ε := by
  intro ε hε
  set d₀ : ℝ := max (hypDist (hypOrigin m) z) (hypDist (hypOrigin m) z')
  set M : ℝ := Real.exp (hypDist z z'); have hM : 0 < M := Real.exp_pos _
  set S : ℝ := max 1 (Real.log (4 * M / ε) / 2)
  refine ⟨d₀ + S, fun w hw ↦ ?_⟩
  have hdw : S ≤ hypDist z w := by
    linarith [hypDist_triangle (hypOrigin m) z w,
      le_max_left (hypDist (hypOrigin m) z) (hypDist (hypOrigin m) z')]
  have hdw' : S ≤ hypDist z' w := by
    linarith [hypDist_triangle (hypOrigin m) z' w,
      le_max_right (hypDist (hypOrigin m) z) (hypDist (hypOrigin m) z')]
  rw [extPoissonKernel_poincareBallEmbed]
  set a : ℝ := hypDist z w; set b : ℝ := hypDist z' w
  have hratio : Real.exp (a - b) ≤ M :=
    Real.exp_le_exp.mpr (by linarith [hypDist_triangle z z' w])
  have hcosh_eq : ∀ u : ℝ,
      Real.cosh u = Real.exp u * (1 + Real.exp (-2 * u)) / 2 := fun u ↦ by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    congr 2; rw [show u + -2 * u = -u by ring]
  have h1b : 1 ≤ 1 + Real.exp (-2 * b) := by linarith [Real.exp_pos (-2 * b)]
  have hdiff : Real.exp (a - b) - Real.cosh a / Real.cosh b =
      Real.exp (a - b) * ((Real.exp (-2 * b) - Real.exp (-2 * a)) / (1 + Real.exp (-2 * b))) := by
    rw [hcosh_eq a, hcosh_eq b, Real.exp_sub]
    field_simp [(Real.exp_pos b).ne',
      (show (0 : ℝ) < 1 + Real.exp (-2 * b) by linarith).ne']; ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
    abs_of_pos (show 0 < 1 + Real.exp (-2 * b) by linarith)]
  have hdiv : |Real.exp (-2 * b) - Real.exp (-2 * a)| / (1 + Real.exp (-2 * b)) ≤
      2 * Real.exp (-2 * S) := by
    have h1 : Real.exp (-2 * b) ≤ Real.exp (-2 * S) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2 * a) ≤ Real.exp (-2 * S) := Real.exp_le_exp.mpr (by linarith)
    refine (div_le_self (abs_nonneg _) h1b).trans (abs_le.mpr ⟨?_, ?_⟩) <;>
      linarith [Real.exp_pos (-2 * b), Real.exp_pos (-2 * a)]
  have hexp_bound : Real.exp (-2 * S) ≤ ε / (4 * M) := by
    rw [show -2 * S = -(2 * S) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h4 : 4 * M / ε ≤ Real.exp (2 * S) := (Real.exp_log (by positivity)).symm.trans_le
      (Real.exp_le_exp.mpr (by linarith [le_max_right (1 : ℝ) (Real.log (4 * M / ε) / 2)]))
    linarith [(div_le_iff₀ hε).mp h4]
  calc Real.exp (a - b) * (|Real.exp (-2 * b) - Real.exp (-2 * a)| / (1 + Real.exp (-2 * b)))
      ≤ M * (2 * Real.exp (-2 * S)) := mul_le_mul hratio hdiv (by positivity) hM.le
    _ ≤ M * (2 * (ε / (4 * M))) := by gcongr
    _ = ε / 2 := by field_simp [hM.ne']; ring
    _ < ε := half_lt_self hε

private theorem lorentzClosedBall_denom_pos (g : LorentzGroup m) (v : ClosedUnitBall m) :
    0 < (1 - ‖v.val‖ ^ 2) + (g (1 + ‖v.val‖ ^ 2, (2 : ℝ) • v.val)).1 := by
  have hp1 : 0 < (g (1 + ‖v.val‖ ^ 2, (2 : ℝ) • v.val)).1 :=
    g.time_pos_of_norm_le (by positivity) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (1 - ‖v.val‖)])
  nlinarith [mem_closedBall_zero_iff.mp v.property, norm_nonneg v.val]

/-- Continuous extension of the `LorentzGroup m` action to `closedBall (0 : ℝ^{m+1}) 1`,
intertwining `poincareBallEmbed` on `HypSpace m` and `sphereToClosedBall` on `HypSphere m`. -/
def lorentzClosedBall (g : LorentzGroup m)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  let b : ℝ := 1 - ‖v.val‖ ^ 2
  let p := g (1 + ‖v.val‖ ^ 2, (2 : ℝ) • v.val)
  ⟨(b + p.1)⁻¹ • p.2, by
    have hden : 0 < b + p.1 := lorentzClosedBall_denom_pos g v
    have hq : p.1 ^ 2 - ‖p.2‖ ^ 2 = b ^ 2 := by
      have h := g.map_minkowskiNormSq (1 + ‖v.val‖ ^ 2, (2 : ℝ) • v.val)
      simp only [minkowskiNormSq_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      calc p.1 ^ 2 - ‖p.2‖ ^ 2 = (1 + ‖v.val‖ ^ 2) ^ 2 - (2 * ‖v.val‖) ^ 2 := h
        _ = b ^ 2 := by dsimp only [b]; ring
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
      ← div_eq_inv_mul, div_le_one hden]
    have hb : 0 ≤ b := by
      dsimp only [b]; nlinarith [mem_closedBall_zero_iff.mp v.property, norm_nonneg v.val]
    nlinarith [norm_nonneg p.2]⟩

theorem lorentzClosedBall_def (g : LorentzGroup m)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (lorentzClosedBall g v : EuclideanSpace ℝ (Fin (m + 1))) =
      ((1 - ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) +
        (g (1 + ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2,
          (2 : ℝ) • (v : EuclideanSpace ℝ (Fin (m + 1))))).1)⁻¹ •
        (g (1 + ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2,
          (2 : ℝ) • (v : EuclideanSpace ℝ (Fin (m + 1))))).2 := by rfl

theorem continuous_lorentzClosedBall (g : LorentzGroup m) : Continuous (lorentzClosedBall g) := by
  have ha : Continuous (fun v : ClosedUnitBall m ↦ 1 + ‖v.val‖ ^ 2) :=
    continuous_const.add (continuous_subtypeVal.norm.pow 2)
  have hb : Continuous (fun v : ClosedUnitBall m ↦ 1 - ‖v.val‖ ^ 2) :=
    continuous_const.sub (continuous_subtypeVal.norm.pow 2)
  have h2v : Continuous (fun v : ClosedUnitBall m ↦ (2 : ℝ) • v.val) :=
    (continuous_const : Continuous fun _ ↦ (2 : ℝ)).smul continuous_subtypeVal
  have hg : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ g q) := by
    simpa only [LorentzGroup.coe_toContinuousLinearEquiv] using g.toContinuousLinearEquiv.continuous
  have hp := hg.comp (ha.prodMk h2v)
  exact (((hb.add (continuous_fst.comp hp)).inv₀
    fun v ↦ (lorentzClosedBall_denom_pos g v).ne').smul (continuous_snd.comp hp)).subtype_mk _

@[simp]
theorem lorentzClosedBall_poincareBallEmbed (g : LorentzGroup m) (x : HypSpace m) :
    lorentzClosedBall g (poincareBallEmbed x) = poincareBallEmbed (g • x) := by
  apply Subtype.ext; rw [lorentzClosedBall_def]
  have hden : 0 < 1 + hypTime x.ofWithMetric := by linarith [hypTime_pos x.ofWithMetric]
  have hsq : hypTime x.ofWithMetric ^ 2 = 1 + ‖x.ofWithMetric‖ ^ 2 := hypTime_sq x.ofWithMetric
  have hnorm_sq : ‖(poincareBallEmbed x).val‖ ^ 2 =
      ‖x.ofWithMetric‖ ^ 2 / (1 + hypTime x.ofWithMetric) ^ 2 := by
    rw [poincareBallEmbed_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
      ← div_eq_inv_mul, div_pow]
  have ha : 1 + ‖(poincareBallEmbed x).val‖ ^ 2 =
      (2 / (1 + hypTime x.ofWithMetric)) * hypTime x.ofWithMetric := by
    rw [hnorm_sq]; field_simp [hden.ne']; nlinarith
  have hb : 1 - ‖(poincareBallEmbed x).val‖ ^ 2 = 2 / (1 + hypTime x.ofWithMetric) := by
    rw [hnorm_sq]; field_simp [hden.ne']; nlinarith
  have hpair : (1 + ‖(poincareBallEmbed x).val‖ ^ 2, (2 : ℝ) • (poincareBallEmbed x).val) =
      (2 / (1 + hypTime x.ofWithMetric)) • hypLift x.ofWithMetric := by
    rw [ha, poincareBallEmbed_def, smul_smul, ← div_eq_mul_inv]
    ext <;> simp [hypLift_fst, hypLift_snd]
  rw [hpair, map_smul, ← hypLift_smul g x, Prod.smul_fst, Prod.smul_snd, hypLift_fst, hypLift_snd,
    hb, smul_eq_mul, smul_smul, poincareBallEmbed_def]
  have hc : 0 < 2 / (1 + hypTime x.ofWithMetric) := by positivity
  have hgt : 0 < 1 + hypTime (g • x).ofWithMetric := by linarith [hypTime_pos (g • x).ofWithMetric]
  congr 1; field_simp [hc.ne', hgt.ne']

@[simp]
theorem lorentzClosedBall_sphereToClosedBall (g : LorentzGroup m) (θ : HypSphere m) :
    lorentzClosedBall g (sphereToClosedBall θ) = sphereToClosedBall (g • θ) := by
  apply Subtype.ext
  rw [lorentzClosedBall_def, sphereToClosedBall_def, sphereToClosedBall_def, hypSphere_norm]
  norm_num
  have hpair : ((2 : ℝ), (2 : ℝ) • θ.val) = (2 : ℝ) • ((1 : ℝ), θ.val) := by ext <;> simp
  rw [hpair, map_smul, lorentz_apply_null g θ, smul_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_one, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero (lorentzFactor_pos g θ).ne'), one_smul]

end PoincareBall

/-! ### Part 2: Uniform Discreteness, Ball-Packing Upper Bound, and Critical Exponent `D ≤ m` -/

section UniformlyDiscrete

variable {m : ℕ}

/-- A subset `W ⊆ HypSpace m` is uniformly discrete if distinct points are separated by a uniform
positive hyperbolic distance. -/
def IsUniformlyDiscrete (W : Set (HypSpace m)) : Prop :=
  ∃ δ > 0, ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → δ ≤ hypDist w₁ w₂

theorem isUniformlyDiscrete_def (W : Set (HypSpace m)) :
    IsUniformlyDiscrete W ↔ ∃ δ > 0, ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → δ ≤ hypDist w₁ w₂ :=
  Iff.rfl

theorem IsUniformlyDiscrete.subset {W₁ W₂ : Set (HypSpace m)} (hW : IsUniformlyDiscrete W₂)
    (hsub : W₁ ⊆ W₂) : IsUniformlyDiscrete W₁ :=
  let ⟨δ, hδ, hsep⟩ := hW; ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ h ↦ hsep w₁ (hsub hw₁) w₂ (hsub hw₂) h⟩

private theorem one_add_sq_div_two_le_cosh {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have hsinh : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := fun u hu ↦ by
    have hmono : MonotoneOn (fun s : ℝ ↦ Real.sinh s - s) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun _ _ ↦ (Real.differentiableAt_sinh.sub differentiableAt_id).differentiableWithinAt)
        (fun s _ ↦ by
          have hd : HasDerivAt (fun v : ℝ ↦ Real.sinh v - v) (Real.cosh s - 1) s :=
            (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
          rw [hd.deriv]; linarith [Real.one_le_cosh s])
    have h0 : Real.sinh 0 - 0 ≤ Real.sinh u - u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    rw [Real.sinh_zero, sub_zero] at h0; linarith
  have hmono : MonotoneOn (fun s : ℝ ↦ Real.cosh s - (1 + s ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_cosh.sub
        (continuous_const.add ((continuous_id.pow 2).div_const 2))).continuousOn
      (fun _ _ ↦ (Real.differentiableAt_cosh.sub ((differentiableAt_const _).add
        ((differentiableAt_id.pow 2).div_const 2))).differentiableWithinAt)
      (fun s hs ↦ by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          simpa [mul_div_cancel_left₀ _ two_ne_zero] using ((hasDerivAt_id s).pow 2).div_const 2
        have hd : HasDerivAt (fun v : ℝ ↦ Real.cosh v - (1 + v ^ 2 / 2)) (Real.sinh s - s) s :=
          (Real.hasDerivAt_cosh s).sub (hsq.const_add 1)
        rw [hd.deriv]; linarith [hsinh s (le_of_lt (by simpa [interior_Ici] using hs))])
  have h0 : Real.cosh 0 - (1 + 0 ^ 2 / 2) ≤ Real.cosh t - (1 + t ^ 2 / 2) :=
    hmono (Set.mem_Ici.mpr le_rfl) ht ht
  norm_num at h0; linarith

private theorem hypDist_le_norm_sub (x y : HypSpace m) :
    hypDist x y ≤ ‖x.ofWithMetric - y.ofWithMetric‖ := by
  have hcosh : Real.cosh (hypDist x y) ≤ 1 + ‖x.ofWithMetric - y.ofWithMetric‖ ^ 2 / 2 := by
    rw [cosh_hypDist_eq]
    linarith [hypTime_sq x.ofWithMetric, hypTime_sq y.ofWithMetric,
      norm_sub_sq_real x.ofWithMetric y.ofWithMetric,
      sq_nonneg (hypTime x.ofWithMetric - hypTime y.ofWithMetric)]
  nlinarith [one_add_sq_div_two_le_cosh (hypDist_nonneg x y), hypDist_nonneg x y,
    norm_nonneg (x.ofWithMetric - y.ofWithMetric)]

/-- Every bounded subset of a uniformly discrete set `W ⊆ HypSpace m` is finite. -/
theorem finite_inter_closedBall_of_isUniformlyDiscrete {W : Set (HypSpace m)}
    (hW : IsUniformlyDiscrete W) (z : HypSpace m) (R : ℝ) :
    (W ∩ {w : HypSpace m | hypDist z w ≤ R}).Finite := by
  obtain ⟨δ, hδ, hsep⟩ := hW
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    Metric.closedBall 0 (Real.sinh (max (R + hypDist (hypOrigin m) z) 0))
  let S := WithMetric.ofWithMetric '' (W ∩ {w : HypSpace m | hypDist z w ≤ R})
  have hSsub : S ⊆ K := by
    rintro _ ⟨w, ⟨_, hdw⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_eq_sinh_hypDist]
    exact Real.sinh_le_sinh.mpr ((show hypDist (hypOrigin m) w ≤ R + hypDist (hypOrigin m) z by
      linarith [hypDist_triangle (hypOrigin m) z w, Set.mem_ofPred_eq.mp hdw]).trans
        (le_max_left _ _))
  refine (?_ : S.Finite).of_finite_image WithMetric.ofWithMetric_injective.injOn
  by_contra hinf
  obtain ⟨x, _, hxacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall 0 _) hSsub
  obtain ⟨y₁, ⟨hy₁b, hy₁S⟩, hy₁ne⟩ :=
    (accPt_iff_nhds.mp hxacc) (Metric.ball x (δ / 2)) (Metric.ball_mem_nhds x (half_pos hδ))
  obtain ⟨y₂, ⟨hy₂b, hy₂S⟩, _⟩ := (accPt_iff_nhds.mp hxacc) _
    (Metric.ball_mem_nhds x (lt_min (half_pos hδ) (dist_pos.mpr hy₁ne)))
  have hne : y₁ ≠ y₂ := fun heq ↦ by
    rw [← heq] at hy₂b; exact (lt_min_iff.mp (Metric.mem_ball.mp hy₂b)).2.false
  obtain ⟨w₁, ⟨hw₁W, _⟩, rfl⟩ := hy₁S; obtain ⟨w₂, ⟨hw₂W, _⟩, rfl⟩ := hy₂S
  have hsep12 := hsep w₁ hw₁W w₂ hw₂W fun heq ↦ hne (congrArg WithMetric.ofWithMetric heq)
  have h1' : dist w₁.ofWithMetric x < δ / 2 := Metric.mem_ball.mp hy₁b
  have h2' : dist w₂.ofWithMetric x < δ / 2 := (Metric.mem_ball.mp hy₂b).trans_le (min_le_left _ _)
  linarith [hypDist_le_norm_sub w₁ w₂, dist_eq_norm w₁.ofWithMetric w₂.ofWithMetric,
    dist_triangle_right w₁.ofWithMetric w₂.ofWithMetric x]

private theorem volume_radialSlab_ge (m : ℕ) (θ : HypSphere m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal ((1 / 4 : ℝ) * (ε / (2 * Real.sqrt (m + 1 : ℝ))) ^ m) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
        {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ ‖‖y‖⁻¹ • y - θ.val‖ < ε} := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero (hypSphere_norm θ)
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  set Sθ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ ‖‖y‖⁻¹ • y - θ.val‖ < ε}
  set Se : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ ‖‖y‖⁻¹ • y - e₀‖ < ε}
  have hpre : U ⁻¹' Sθ = Se := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sθ, Se, U.norm_map]
    rw [show ‖‖y‖⁻¹ • U y - θ.val‖ =
        ‖‖y‖⁻¹ • y - e₀‖ by rw [← hU, ← map_smul, ← map_sub, U.norm_map]]
  rw [show volume Sθ = volume Se by rw [← hpre,
    (LinearIsometryEquiv.measurePreserving U).measure_preimage_emb
      U.toHomeomorph.measurableEmbedding]]
  set δ : ℝ := ε / (4 * Real.sqrt (m + 1 : ℝ))
  let I : Fin (m + 1) → Set ℝ :=
    fun i ↦ if i = 0 then Set.Icc (1 / 2 : ℝ) (3 / 4 : ℝ) else Set.Icc (-δ) δ
  let B : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)) ⁻¹' Set.univ.pi I
  have hBsub : B ⊆ Se := fun y hy ↦ by
    simp only [B, Set.mem_preimage, Set.mem_univ_pi, I] at hy
    have hy0 : 1 / 2 ≤ y 0 ∧ y 0 ≤ 3 / 4 := by simpa using hy 0
    have htail_sq : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (y i) ^ 2 ≤ (m : ℝ) * δ ^ 2 := by
      calc ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (y i) ^ 2
          ≤ ∑ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), δ ^ 2 := Finset.sum_le_sum fun i hi ↦ by
            have h := hy i; simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, Set.mem_Icc] at h
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr h) 2
        _ = (m : ℝ) * δ ^ 2 := by simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hnorm_sq : ‖y‖ ^ 2 =
        (y 0) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      simp [Real.norm_eq_abs, sq_abs]
    have hmδ : (m : ℝ) * δ ^ 2 ≤ ε ^ 2 / 16 := by
      have hsq : δ ^ 2 = ε ^ 2 / (16 * (m + 1 : ℝ)) := by
        dsimp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hle : (m : ℝ) / (16 * (m + 1 : ℝ)) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [hsq, ← mul_div_assoc, mul_comm (m : ℝ), mul_div_assoc]; nlinarith [sq_nonneg ε]
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (y i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_lo : 1 / 2 ≤ ‖y‖ := by nlinarith [norm_nonneg y, hy0.1]
    have hnorm_pos : 0 < ‖y‖ := by linarith
    refine ⟨hnorm_lo, by nlinarith [norm_nonneg y, hy0.1, hy0.2, hmδ, hε1], ?_⟩
    have h0 : ‖y - ‖y‖ • e₀‖ ^ 2 =
        (y 0 - ‖y‖) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      congr 1; · simp [e₀, Real.norm_eq_abs, sq_abs]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          simp [e₀, EuclideanSpace.single, (Finset.mem_erase.mp hi).1, Real.norm_eq_abs, sq_abs]
    have hy0_le : y 0 ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs, abs_of_pos (show 0 < y 0 by linarith)] using
        PiLp.norm_apply_le y (0 : Fin (m + 1))
    have hdiff_sq : ‖y - ‖y‖ • e₀‖ ^ 2 ≤ 2 * ((m : ℝ) * δ ^ 2) := by
      rw [h0]; nlinarith [hnorm_sq, htail_sq, hy0.1]
    have hsc : ‖‖y‖⁻¹ • y - e₀‖ = ‖y‖⁻¹ * ‖y - ‖y‖ • e₀‖ := by
      rw [show ‖y‖⁻¹ • y - e₀ = ‖y‖⁻¹ • (y - ‖y‖ • e₀) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hnorm_pos.ne', one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)]
    have hinv : ‖y‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hnorm_pos (by norm_num)]; linarith
    have hnd : ‖y - ‖y‖ • e₀‖ < ε / 2 := by
      nlinarith [norm_nonneg (y - ‖y‖ • e₀), hdiff_sq, hmδ, hε]
    rw [hsc]; nlinarith [norm_nonneg (y - ‖y‖ • e₀)]
  calc ENNReal.ofReal ((1 / 4 : ℝ) * (ε / (2 * Real.sqrt (m + 1 : ℝ))) ^ m)
      = volume B := by
        have hvolB : volume B = (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
            (Set.univ.pi I) :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
            (Fin (m + 1))).measure_preimage
            (MeasurableSet.univ_pi fun i ↦ by
              dsimp only [I]; split_ifs <;> exact measurableSet_Icc).nullMeasurableSet
        rw [hvolB, Measure.pi_pi, Fin.prod_univ_succ]
        simp only [I, ↓reduceIte, Fin.succ_ne_zero, Real.volume_Icc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rw [show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by ring,
          show δ - -δ = ε / (2 * Real.sqrt (m + 1 : ℝ)) by dsimp only [δ]; ring,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ volume Se := measure_mono hBsub

/-- **Ball-packing upper bound**: for `1 ≤ m` and a uniformly discrete `W ⊆ HypSpace m`,
`(W ∩ {w | hypDist (hypOrigin m) w ≤ R}).ncard ≤ C * exp (m * R)`. -/
theorem card_shell_le_exp_mul (hm : 1 ≤ m) {W : Set (HypSpace m)} (hW : IsUniformlyDiscrete W) :
    ∃ C > 0, ∀ R : ℝ, 0 ≤ R →
      ((W ∩ {w : HypSpace m | hypDist (hypOrigin m) w ≤ R}).ncard : ℝ) ≤
        C * Real.exp ((m : ℝ) * R) := by
  obtain ⟨δ, hδ, hsep⟩ := hW
  set η : ℝ := min (δ / 2) 1
  have hη : 0 < η := lt_min (half_pos hδ) zero_lt_one
  have hηδ : η ≤ δ / 2 := min_le_left _ _; have hη1 : η ≤ 1 := min_le_right _ _
  set s₀ : ℝ := min 1 (Real.sinh (δ / 4))
  have hsinh_pos : 0 < Real.sinh (δ / 4) := Real.sinh_pos_iff.mpr (by linarith)
  have hs₀ : 0 < s₀ := lt_min zero_lt_one hsinh_pos
  set V : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal
  set K₀ : ℝ := V / ((1 / 4 : ℝ) * (s₀ / (4 * Real.sqrt (m + 1 : ℝ))) ^ m)
  have _hK₀_nn : 0 ≤ K₀ := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hshell : ∀ a : ℝ, 0 ≤ a →
      ((W ∩ {w : HypSpace m | a ≤ hypDist (hypOrigin m) w ∧
        hypDist (hypOrigin m) w ≤ a + η}).ncard : ℝ) ≤
        (1 + K₀ * Real.exp (m : ℝ)) * Real.exp ((m : ℝ) * a) := by
    intro a ha
    set A : Set (HypSpace m) :=
      W ∩ {w | a ≤ hypDist (hypOrigin m) w ∧ hypDist (hypOrigin m) w ≤ a + η}
    have hAfin : A.Finite :=
      (finite_inter_closedBall_of_isUniformlyDiscrete ⟨δ, hδ, hsep⟩ (hypOrigin m) (a + η)).subset
        fun _ hw ↦ ⟨hw.1, hw.2.2⟩
    set A' : Set (HypSpace m) := A \ {hypOrigin m}
    have hA'fin : A'.Finite := hAfin.sdiff
    have hcard_le : (A.ncard : ℝ) ≤ 1 + (A'.ncard : ℝ) := by
      have h1 : A.ncard ≤ (A' ∪ {hypOrigin m}).ncard := Set.ncard_le_ncard
        (fun w hw ↦ by by_cases h0 : w = hypOrigin m <;> [exact Or.inr h0; exact Or.inl ⟨hw, h0⟩])
        (hA'fin.union (Set.finite_singleton _))
      have h2 := Set.ncard_union_le A' ({hypOrigin m} : Set (HypSpace m))
      simp only [Set.ncard_singleton] at h2; exact_mod_cast (show A.ncard ≤ 1 + A'.ncard by omega)
    let dir : ∀ w : HypSpace m, w ≠ hypOrigin m → HypSphere m := fun w hw ↦
      ⟨‖w.ofWithMetric‖⁻¹ • w.ofWithMetric, by
        have hr : 0 < ‖w.ofWithMetric‖ := norm_pos_iff.mpr fun h0 ↦
          hw (WithMetric.ofWithMetric_injective (by rwa [ofWithMetric_hypOrigin]))
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']⟩
    have hw_eq : ∀ w (hw : w ≠ hypOrigin m),
        w.ofWithMetric = Real.sinh (hypDist (hypOrigin m) w) • (dir w hw).val := fun w hw ↦ by
      have hsn : Real.sinh (hypDist (hypOrigin m) w) ≠ 0 := by
        rw [← norm_eq_sinh_hypDist]
        exact norm_ne_zero_iff.mpr fun h0 ↦
          hw (WithMetric.ofWithMetric_injective (by rwa [ofWithMetric_hypOrigin]))
      simp [dir, norm_eq_sinh_hypDist, smul_smul, mul_inv_cancel₀ hsn]
    set ε : ℝ := s₀ / (2 * Real.exp (a + 1))
    have hεpos : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [min_le_left (1 : ℝ) (Real.sinh (δ / 4)),
        Real.one_le_exp (show 0 ≤ a + 1 by linarith)])
    have hsep_dir : ∀ w₁ (hw₁ : w₁ ∈ A'), ∀ w₂ (hw₂ : w₂ ∈ A'), w₁ ≠ w₂ →
        2 * ε ≤ ‖(dir w₁ hw₁.2).val - (dir w₂ hw₂.2).val‖ := by
      intro w₁ hw₁ w₂ hw₂ hne
      set r₁ := hypDist (hypOrigin m) w₁; set r₂ := hypDist (hypOrigin m) w₂
      set u₁ := (dir w₁ hw₁.2).val; set u₂ := (dir w₂ hw₂.2).val
      have hcosh_eq : Real.cosh (hypDist w₁ w₂) =
          Real.cosh (r₁ - r₂) + Real.sinh r₁ * Real.sinh r₂ * (‖u₁ - u₂‖ ^ 2 / 2) := by
        rw [cosh_hypDist_eq, hypTime_eq_cosh_hypDist, hypTime_eq_cosh_hypDist,
          hw_eq w₁ hw₁.2, hw_eq w₂ hw₂.2, inner_smul_left, inner_smul_right, Real.cosh_sub,
          norm_sub_sq_real, hypSphere_norm, hypSphere_norm]
        simp only [conj_trivial, one_pow]; ring
      have hcosh_diff : Real.cosh (r₁ - r₂) ≤ Real.cosh (δ / 2) := Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (show 0 ≤ δ / 2 by linarith), abs_le]
        constructor <;> linarith [hw₁.1.2.1, hw₁.1.2.2, hw₂.1.2.1, hw₂.1.2.2])
      have hcosh_lo : Real.cosh δ ≤ Real.cosh (hypDist w₁ w₂) := Real.cosh_le_cosh.mpr
        (by rw [abs_of_nonneg hδ.le, abs_of_nonneg (hypDist_nonneg _ _)]
            exact hsep w₁ hw₁.1.1 w₂ hw₂.1.1 hne)
      have hgap : 2 * Real.sinh (δ / 4) ^ 2 ≤ Real.cosh δ - Real.cosh (δ / 2) := by
        have h1 : Real.cosh δ = 1 + 2 * Real.sinh (δ / 2) ^ 2 := by
          have := Real.cosh_two_mul (δ / 2); rw [show 2 * (δ / 2) = δ by ring] at this
          linarith [Real.cosh_sq_sub_sinh_sq (δ / 2)]
        have h2 : Real.cosh (δ / 2) = 1 + 2 * Real.sinh (δ / 4) ^ 2 := by
          have := Real.cosh_two_mul (δ / 4); rw [show 2 * (δ / 4) = δ / 2 by ring] at this
          linarith [Real.cosh_sq_sub_sinh_sq (δ / 4)]
        have h3 : 2 * Real.sinh (δ / 4) ≤ Real.sinh (δ / 2) := by
          have := Real.sinh_two_mul (δ / 4); rw [show 2 * (δ / 4) = δ / 2 by ring] at this
          nlinarith [Real.one_le_cosh (δ / 4), hsinh_pos]
        rw [h1, h2]; nlinarith [hsinh_pos]
      have hprod_le : Real.sinh r₁ * Real.sinh r₂ ≤ Real.exp (2 * (a + 1)) / 4 := by
        have hs : ∀ r, r ≤ a + η → Real.sinh r ≤ Real.exp (a + 1) / 2 := fun r hr ↦ by
          rw [Real.sinh_eq]
          linarith [Real.exp_le_exp.mpr (show r ≤ a + 1 by linarith), Real.exp_pos (-r)]
        have hexp2 : Real.exp (a + 1) * Real.exp (a + 1) = Real.exp (2 * (a + 1)) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [hs r₁ hw₁.1.2.2, hs r₂ hw₂.1.2.2,
          Real.sinh_nonneg_iff.mpr (hypDist_nonneg (hypOrigin m) w₁),
          Real.sinh_nonneg_iff.mpr (hypDist_nonneg (hypOrigin m) w₂)]
      have hmul_ge : 2 * Real.sinh (δ / 4) ^ 2 ≤
          (Real.exp (2 * (a + 1)) / 4) * (‖u₁ - u₂‖ ^ 2 / 2) :=
        (by linarith : 2 * Real.sinh (δ / 4) ^ 2 ≤
          Real.sinh r₁ * Real.sinh r₂ * (‖u₁ - u₂‖ ^ 2 / 2)).trans
          (mul_le_mul_of_nonneg_right hprod_le (by positivity))
      have hsq_ge : (Real.sinh (δ / 4) / Real.exp (a + 1)) ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by
        rw [div_pow, ← Real.exp_natCast_mul, div_le_iff₀ (Real.exp_pos _),
          show ((2 : ℕ) : ℝ) * (a + 1) = 2 * (a + 1) by norm_num]
        nlinarith [sq_nonneg (Real.sinh (δ / 4))]
      have hexp_pos : 0 < Real.exp (a + 1) := Real.exp_pos _
      calc 2 * ε = s₀ / Real.exp (a + 1) := by dsimp only [ε]; field_simp [hexp_pos.ne']
        _ ≤ Real.sinh (δ / 4) / Real.exp (a + 1) :=
            div_le_div_of_nonneg_right (min_le_right _ _) hexp_pos.le
        _ ≤ ‖u₁ - u₂‖ := by nlinarith [norm_nonneg (u₁ - u₂), div_nonneg hsinh_pos.le hexp_pos.le]
    let slab : A' → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun w ↦
      {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ ‖‖y‖⁻¹ • y - (dir w.val w.property.2).val‖ < ε}
    have hdisj : Pairwise fun w₁ w₂ : A' ↦ Disjoint (slab w₁) (slab w₂) := by
      intro w₁ w₂ hne; rw [Set.disjoint_left]; intro y hy₁ hy₂
      have hsep12 := hsep_dir w₁.val w₁.property w₂.val w₂.property fun h ↦ hne (Subtype.ext h)
      set d₁ := (dir w₁.val w₁.property.2).val; set d₂ := (dir w₂.val w₂.property.2).val
      have htri : ‖d₁ - d₂‖ ≤ ‖‖y‖⁻¹ • y - d₁‖ + ‖‖y‖⁻¹ • y - d₂‖ := by
        rw [show d₁ - d₂ = (‖y‖⁻¹ • y - d₂) - (‖y‖⁻¹ • y - d₁) by abel]
        linarith [norm_sub_le (‖y‖⁻¹ • y - d₂) (‖y‖⁻¹ • y - d₁)]
      linarith [hy₁.2.2, hy₂.2.2]
    have hmeas : ∀ w : A', MeasurableSet (slab w) := fun w ↦
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        ((measurableSet_le continuous_norm.measurable measurable_const).inter
          (measurableSet_lt (((continuous_norm.measurable.inv.smul measurable_id).sub
            measurable_const).norm) measurable_const))
    have : Fintype A' := hA'fin.fintype
    have hsum_ge : (Fintype.card A' : ℝ≥0∞) *
        ENNReal.ofReal ((1 / 4 : ℝ) * (ε / (2 * Real.sqrt (m + 1 : ℝ))) ^ m) ≤
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      calc _ = ∑ _w : A', ENNReal.ofReal ((1 / 4 : ℝ) * (ε / (2 * Real.sqrt (m + 1 : ℝ))) ^ m) := by
            simp
        _ ≤ ∑ w : A', volume (slab w) :=
            Finset.sum_le_sum fun w _ ↦ volume_radialSlab_ge m (dir w.val w.property.2) hεpos hε1
        _ = volume (⋃ w ∈ (Finset.univ : Finset A'), slab w) :=
            (measure_biUnion_finset (fun _ _ _ _ h ↦ hdisj h) (fun w _ ↦ hmeas w)).symm
        _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
            measure_mono fun y hy ↦ by
              obtain ⟨_, _, h⟩ := Set.mem_iUnion₂.mp hy; exact mem_closedBall_zero_iff.mpr h.2.1
    have htoReal := ENNReal.toReal_mono measure_closedBall_lt_top.ne hsum_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
      at htoReal
    have hA'card : A'.ncard = Fintype.card A' := by
      rw [Set.ncard_eq_toFinset_card A' hA'fin, ← Set.toFinset_card]; congr 1; ext x; simp
    have hden_eq : (1 / 4 : ℝ) * (ε / (2 * Real.sqrt (m + 1 : ℝ))) ^ m =
        ((1 / 4 : ℝ) * (s₀ / (4 * Real.sqrt (m + 1 : ℝ))) ^ m) / Real.exp ((m : ℝ) * (a + 1)) := by
      dsimp only [ε]
      rw [div_div, mul_comm (2 * Real.exp (a + 1)), ← mul_assoc,
        show 2 * Real.sqrt (m + 1 : ℝ) * 2 = 4 * Real.sqrt (m + 1 : ℝ) by ring,
        ← div_div, div_pow, Real.exp_natCast_mul, mul_div_assoc]
    have hA'le : (A'.ncard : ℝ) ≤ K₀ * Real.exp ((m : ℝ) * (a + 1)) := by
      rw [hA'card]
      have h1 := (le_div_iff₀ (by positivity)).mpr htoReal
      rwa [hden_eq, div_div_eq_mul_div, mul_div_right_comm] at h1
    have hexp_split : Real.exp ((m : ℝ) * (a + 1)) =
        Real.exp (m : ℝ) * Real.exp ((m : ℝ) * a) := by rw [← Real.exp_add]; congr 1; ring
    calc (A.ncard : ℝ) ≤ 1 + K₀ * (Real.exp (m : ℝ) * Real.exp ((m : ℝ) * a)) := by
          rw [← hexp_split]; linarith
      _ ≤ (1 + K₀ * Real.exp (m : ℝ)) * Real.exp ((m : ℝ) * a) := by
          nlinarith [Real.one_le_exp (show 0 ≤ (m : ℝ) * a by positivity)]
  set K₁ : ℝ := 1 + K₀ * Real.exp (m : ℝ); have hK₁ : 0 < K₁ := by positivity
  set r : ℝ := Real.exp (-((m : ℝ) * η))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    nlinarith)
  refine ⟨K₁ / (1 - r), div_pos hK₁ (by linarith), fun R hR ↦ ?_⟩
  set N : ℕ := Nat.floor (R / η)
  have hcover : W ∩ {w : HypSpace m | hypDist (hypOrigin m) w ≤ R} ⊆
      ⋃ k ∈ Finset.range (N + 1), W ∩ {w : HypSpace m | (k : ℝ) * η ≤ hypDist (hypOrigin m) w ∧
        hypDist (hypOrigin m) w ≤ (k : ℝ) * η + η} := fun w ⟨hwW, hdw⟩ ↦ by
    set k : ℕ := Nat.floor (hypDist (hypOrigin m) w / η)
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hdw hη.le))), hwW,
      (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (hypDist_nonneg _ _) hη.le)), ?_⟩
    linarith [(div_le_iff₀ hη).mp (Nat.lt_floor_add_one (hypDist (hypOrigin m) w / η)).le]
  have hfin_k : ∀ k ∈ Finset.range (N + 1),
      (W ∩ {w : HypSpace m | (k : ℝ) * η ≤ hypDist (hypOrigin m) w ∧
        hypDist (hypOrigin m) w ≤ (k : ℝ) * η + η}).Finite := fun k _ ↦
    (finite_inter_closedBall_of_isUniformlyDiscrete ⟨δ, hδ, hsep⟩ (hypOrigin m)
      ((k : ℝ) * η + η)).subset fun _ hw ↦ ⟨hw.1, hw.2.2⟩
  have hcard_union : ((W ∩ {w : HypSpace m | hypDist (hypOrigin m) w ≤ R}).ncard : ℝ) ≤
      ∑ k ∈ Finset.range (N + 1),
        ((W ∩ {w : HypSpace m | (k : ℝ) * η ≤ hypDist (hypOrigin m) w ∧
          hypDist (hypOrigin m) w ≤ (k : ℝ) * η + η}).ncard : ℝ) := by
    classical
    have hfin_R := finite_inter_closedBall_of_isUniformlyDiscrete ⟨δ, hδ, hsep⟩ (hypOrigin m) R
    exact_mod_cast (by
      rw [Set.ncard_eq_toFinset_card _ hfin_R]
      calc hfin_R.toFinset.card
          ≤ ((Finset.range (N + 1)).biUnion fun k ↦
              if hk : k ∈ Finset.range (N + 1) then (hfin_k k hk).toFinset else ∅).card :=
            Finset.card_le_card fun w hw ↦ by
              obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.mp (hcover (hfin_R.mem_toFinset.mp hw))
              exact Finset.mem_biUnion.mpr ⟨k, hk, by simpa [hk] using hwk⟩
        _ ≤ ∑ k ∈ Finset.range (N + 1),
              (if hk : k ∈ Finset.range (N + 1) then (hfin_k k hk).toFinset else ∅).card :=
            Finset.card_biUnion_le
        _ = _ := Finset.sum_congr rfl fun k hk ↦ by
            simp [hk, Set.ncard_eq_toFinset_card _ (hfin_k k hk)])
  have hNη : (N : ℝ) * η ≤ R := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hR hη.le))
  have hgeom : ∑ j ∈ Finset.range (N + 1), r ^ j ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne, show (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) by
      field_simp [(show 1 - r ≠ 0 by linarith), (show r - 1 ≠ 0 by linarith)]; ring, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos (Real.exp_pos (-((m : ℝ) * η))) (N + 1)])
      (by linarith)
  calc _ ≤ K₁ * ∑ k ∈ Finset.range (N + 1), Real.exp ((m : ℝ) * ((k : ℝ) * η)) :=
        hcard_union.trans (by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ hshell ((k : ℝ) * η) (by positivity))
    _ ≤ K₁ * ∑ k ∈ Finset.range (N + 1), Real.exp ((m : ℝ) * R) * r ^ (N - k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ by
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show r ^ (N - k) = Real.exp (-((N - k : ℕ) : ℝ) * ((m : ℝ) * η)) by
            dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by rw [Nat.cast_sub hkN]; nlinarith)) hK₁.le
    _ = K₁ * Real.exp ((m : ℝ) * R) * ∑ j ∈ Finset.range (N + 1), r ^ j := by
        rw [← Finset.mul_sum, mul_assoc]
        congr 1; simpa using Finset.sum_range_reflect (fun j ↦ r ^ j) (N + 1)
    _ ≤ K₁ * Real.exp ((m : ℝ) * R) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = K₁ / (1 - r) * Real.exp ((m : ℝ) * R) := by ring

/-- For any uniformly discrete `W ⊆ HypSpace m` (`1 ≤ m`) and `s > m`, the Poincaré series
`∑' w : W, exp (-s * hypDist z w)` converges. -/
theorem summable_exp_neg_mul_hypDist_of_gt_dim (hm : 1 ≤ m) {W : Set (HypSpace m)}
    (hW : IsUniformlyDiscrete W) (z : HypSpace m) {s : ℝ} (hs : (m : ℝ) < s) :
    Summable fun w : W ↦ Real.exp (-s * hypDist z w) := by
  classical
  obtain ⟨C, hC, hcard⟩ := card_shell_le_exp_mul hm hW
  have hcomp : Summable fun w : W ↦ Real.exp (-s * hypDist (hypOrigin m) w) := by
    set q : ℝ := Real.exp (-(s - m))
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le)
      (c := C * Real.exp (m : ℝ) / (1 - q)) fun F ↦ ?_
    set f : W → ℕ := fun w ↦ Nat.floor (hypDist (hypOrigin m) w); set N : ℕ := F.sup f
    rw [← Finset.sum_fiberwise_of_maps_to fun w hw ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := f) hw))]
    calc ∑ k ∈ Finset.range (N + 1),
            ∑ w ∈ F.filter (fun w : W ↦ f w = k), Real.exp (-s * hypDist (hypOrigin m) w)
        ≤ ∑ k ∈ Finset.range (N + 1), C * Real.exp (m : ℝ) * Real.exp (-(s - m) * (k : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ by
            set Fk := F.filter (fun w : W ↦ f w = k)
            have hcard_Fk : (Fk.card : ℝ) ≤ C * Real.exp ((m : ℝ) * ((k : ℝ) + 1)) := by
              have hfin := finite_inter_closedBall_of_isUniformlyDiscrete hW (hypOrigin m)
                ((k : ℝ) + 1)
              have hnc : Fk.card ≤ (W ∩ {w | hypDist (hypOrigin m) w ≤ (k : ℝ) + 1}).ncard := by
                rw [← Set.ncard_coe_finset Fk,
                  ← Set.ncard_image_of_injective (Fk : Set W) Subtype.val_injective]
                refine Set.ncard_le_ncard ?_ hfin
                rintro _ ⟨w, hw, rfl⟩
                exact ⟨w.property, by
                  rw [← (Finset.mem_filter.mp hw).2]
                  exact (Nat.lt_floor_add_one (hypDist (hypOrigin m) w.val)).le⟩
              exact (by exact_mod_cast hnc : (Fk.card : ℝ) ≤ _).trans
                (hcard ((k : ℝ) + 1) (by positivity))
            calc ∑ w ∈ Fk, Real.exp (-s * hypDist (hypOrigin m) w)
                ≤ ∑ _w ∈ Fk, Real.exp (-s * (k : ℝ)) :=
                  Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr (by
                    have hw' : f w = k := (Finset.mem_filter.mp hw).2
                    have hdk : (k : ℝ) ≤ hypDist (hypOrigin m) w := by
                      rw [← hw']; exact Nat.floor_le (hypDist_nonneg _ _)
                    nlinarith)
              _ = (Fk.card : ℝ) * Real.exp (-s * (k : ℝ)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ C * Real.exp ((m : ℝ) * ((k : ℝ) + 1)) * Real.exp (-s * (k : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard_Fk (Real.exp_pos _).le
              _ = C * Real.exp (m : ℝ) * Real.exp (-(s - m) * (k : ℝ)) := by
                  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = C * Real.exp (m : ℝ) * ∑ k ∈ Finset.range (N + 1), q ^ k := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [q]; rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ C * Real.exp (m : ℝ) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left (by
            rw [geom_sum_eq hq_lt.ne, show (q ^ (N + 1) - 1) / (q - 1) = (1 - q ^ (N + 1)) / (1 - q)
              by field_simp [(show 1 - q ≠ 0 by linarith), (show q - 1 ≠ 0 by linarith)]; ring,
              inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_pos hq_pos (N + 1)]) (by linarith))
            (by positivity)
      _ = C * Real.exp (m : ℝ) / (1 - q) := by ring
  refine (hcomp.mul_left (Real.exp (s * hypDist (hypOrigin m) z))).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun w ↦ ?_
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hypDist_triangle (hypOrigin m) z w])

/-- Critical exponent `D` of a subset `W ⊆ HypSpace m`. -/
def criticalExponent (W : Set (HypSpace m)) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable fun w : W ↦ Real.exp (-s * hypDist (hypOrigin m) w)}

theorem criticalExponent_def (W : Set (HypSpace m)) :
    criticalExponent W =
      sInf {s : ℝ | 0 ≤ s ∧ Summable fun w : W ↦ Real.exp (-s * hypDist (hypOrigin m) w)} := by
  rfl

theorem criticalExponent_mem_Icc (hm : 1 ≤ m) {W : Set (HypSpace m)}
    (hW : IsUniformlyDiscrete W) :
    0 ≤ criticalExponent W ∧ criticalExponent W ≤ (m : ℝ) := by
  rw [criticalExponent_def]
  have hbdd : BddBelow
      {s : ℝ | 0 ≤ s ∧ Summable fun w : W ↦ Real.exp (-s * hypDist (hypOrigin m) w)} :=
    ⟨0, fun _ hs ↦ hs.1⟩
  refine ⟨Real.sInf_nonneg fun _ hs ↦ hs.1, le_of_forall_pos_le_add fun ε hε ↦ csInf_le hbdd
    ⟨by positivity, summable_exp_neg_mul_hypDist_of_gt_dim hm hW (hypOrigin m) (by linarith)⟩⟩

theorem summable_of_criticalExponent_lt (hm : 1 ≤ m) {W : Set (HypSpace m)}
    (hW : IsUniformlyDiscrete W) {s : ℝ} (hs : criticalExponent W < s) :
    Summable fun w : W ↦ Real.exp (-s * hypDist (hypOrigin m) w) := by
  rw [criticalExponent_def] at hs
  have hne : ({t : ℝ | 0 ≤ t ∧
      Summable fun w : W ↦ Real.exp (-t * hypDist (hypOrigin m) w)}).Nonempty :=
    ⟨(m : ℝ) + 1, by positivity,
      summable_exp_neg_mul_hypDist_of_gt_dim hm hW (hypOrigin m) (by linarith)⟩
  obtain ⟨t, htS, hts⟩ := exists_lt_of_csInf_lt hne hs
  exact htS.2.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun w ↦
    Real.exp_le_exp.mpr (by nlinarith [hypDist_nonneg (hypOrigin m) w])

theorem not_summable_of_lt_criticalExponent {W : Set (HypSpace m)} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < criticalExponent W) :
    ¬ Summable fun w : W ↦ Real.exp (-s * hypDist (hypOrigin m) w) := fun hsum ↦ by
  rw [criticalExponent_def] at hs
  have hbdd : BddBelow
      {t : ℝ | 0 ≤ t ∧ Summable fun w : W ↦ Real.exp (-t * hypDist (hypOrigin m) w)} :=
    ⟨0, fun _ ht ↦ ht.1⟩
  linarith [csInf_le hbdd ⟨hs0, hsum⟩]

/-- Closed hyperbolic balls in `HypSpace m` are compact. -/
theorem isCompact_closedHypBall (z₀ : HypSpace m) (R : ℝ) :
    IsCompact {z : HypSpace m | hypDist z₀ z ≤ R} := by
  have hof : Continuous (fun z : HypSpace m ↦ z.ofWithMetric) := by
    simpa only [WithMetric.coe_homeomorph] using (WithMetric.homeomorph (hypMetric m)).continuous
  have hcont : Continuous (fun z : HypSpace m ↦ hypDist z₀ z) := by
    have heq : (fun z : HypSpace m ↦ hypDist z₀ z) = fun z ↦
        Real.arcosh (hypTime z₀.ofWithMetric * hypTime z.ofWithMetric -
          ⟪z₀.ofWithMetric, z.ofWithMetric⟫_ℝ) :=
      funext fun z ↦ by rw [← Real.arcosh_cosh (hypDist_nonneg z₀ z), cosh_hypDist_eq]
    rw [heq]
    have hht := contDiff_hypTime.continuous.comp hof
    exact Real.continuousOn_arcosh.comp_continuous
      ((continuous_const.mul hht).sub (continuous_const.inner hof))
      fun z ↦ by rw [← cosh_hypDist_eq]; exact Real.one_le_cosh _
  have hclosed : IsClosed {z : HypSpace m | hypDist z₀ z ≤ R} :=
    isClosed_le hcont continuous_const
  refine (WithMetric.homeomorph (hypMetric m)).isCompact_image.mp <|
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      (Real.sinh (max (R + hypDist (hypOrigin m) z₀) 0))).of_isClosed_subset
      ((WithMetric.homeomorph (hypMetric m)).isClosed_image.mpr hclosed) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [WithMetric.coe_homeomorph, mem_closedBall_zero_iff, norm_eq_sinh_hypDist]
  exact Real.sinh_le_sinh.mpr
    ((show hypDist (hypOrigin m) z ≤ R + hypDist (hypOrigin m) z₀ by
      linarith [hypDist_triangle (hypOrigin m) z₀ z, Set.mem_ofPred_eq.mp hz]).trans
      (le_max_left _ _))

end UniformlyDiscrete

/-! ### Part 3: Visual-Boundary Limit Set -/

section LimitSet

variable {m : ℕ}

/-- The limit set of a subset `V ⊆ HypSpace m` on the visual boundary sphere `HypSphere m`:
the boundary points lying in the closure of `poincareBallEmbed '' V` inside the closed unit
ball `closedBall 0 1 ⊂ ℝ^{m+1}`. -/
def limitSet (V : Set (HypSpace m)) : Set (HypSphere m) :=
  {θ : HypSphere m | sphereToClosedBall θ ∈ closure (poincareBallEmbed '' V)}

theorem limitSet_def (V : Set (HypSpace m)) :
    limitSet V = {θ : HypSphere m | sphereToClosedBall θ ∈ closure (poincareBallEmbed '' V)} := by
  rfl

@[simp]
theorem mem_limitSet_iff {V : Set (HypSpace m)} {θ : HypSphere m} :
    θ ∈ limitSet V ↔ sphereToClosedBall θ ∈ closure (poincareBallEmbed '' V) :=
  Iff.rfl

theorem isClosed_limitSet (V : Set (HypSpace m)) : IsClosed (limitSet V) :=
  isClosed_closure.preimage continuous_sphereToClosedBall

theorem limitSet_mono {V₁ V₂ : Set (HypSpace m)} (h : V₁ ⊆ V₂) :
    limitSet V₁ ⊆ limitSet V₂ := fun _ hθ ↦
  closure_mono (Set.image_mono h) hθ

theorem limitSet_eq_empty_of_finite {V : Set (HypSpace m)} (hV : V.Finite) :
    limitSet V = ∅ := by
  ext θ
  simp only [mem_limitSet_iff, Set.mem_empty_iff_false, iff_false]
  rw [(hV.image poincareBallEmbed).isClosed.closure_eq]
  rintro ⟨x, _, hx⟩
  have hlt := norm_poincareBallEmbed_lt_one x
  rw [hx, norm_sphereToClosedBall] at hlt
  exact lt_irrefl 1 hlt

@[simp]
theorem limitSet_empty : limitSet (∅ : Set (HypSpace m)) = ∅ :=
  limitSet_eq_empty_of_finite Set.finite_empty

@[simp]
theorem limitSet_singleton (x : HypSpace m) : limitSet ({x} : Set (HypSpace m)) = ∅ :=
  limitSet_eq_empty_of_finite (Set.finite_singleton x)

/-- Every visual boundary point lies in the limit set of the whole hyperbolic space `HypSpace m`. -/
@[simp]
theorem limitSet_univ : limitSet (Set.univ : Set (HypSpace m)) = Set.univ := by
  ext θ
  simp only [mem_limitSet_iff, Set.mem_univ, iff_true]
  refine mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
    poincareBallEmbed (WithMetric.toWithMetric (hypMetric m)
      (((n : ℝ) + 1) • (θ : EuclideanSpace ℝ (Fin (m + 1))))),
    fun n ↦ ⟨_, Set.mem_univ _, rfl⟩, ?_⟩
  rw [tendsto_subtype_rng]
  have hnorm : ∀ n : ℕ, ‖((n : ℝ) + 1) • (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = (n : ℝ) + 1 :=
    fun n ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        hypSphere_norm, mul_one]
  have hval : ∀ n : ℕ,
      (poincareBallEmbed (WithMetric.toWithMetric (hypMetric m)
        (((n : ℝ) + 1) • (θ : EuclideanSpace ℝ (Fin (m + 1))))) :
          EuclideanSpace ℝ (Fin (m + 1))) =
        (((n : ℝ) + 1) / (1 + Real.sqrt (1 + ((n : ℝ) + 1) ^ 2))) •
          (θ : EuclideanSpace ℝ (Fin (m + 1))) := fun n ↦ by
    rw [poincareBallEmbed_def, WithMetric.ofWithMetric_toWithMetric, smul_smul, hypTime_def,
      hnorm n, div_eq_inv_mul, mul_comm]
  simp_rw [hval, sphereToClosedBall_def]
  have hcoeff : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (1 + Real.sqrt (1 + ((n : ℝ) + 1) ^ 2)))
      atTop (𝓝 1) := by
    have hdiv : ∀ n : ℕ,
        ((n : ℝ) + 1) / (1 + Real.sqrt (1 + ((n : ℝ) + 1) ^ 2)) =
          1 / (1 / ((n : ℝ) + 1) + Real.sqrt (1 / ((n : ℝ) + 1) ^ 2 + 1)) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsq : Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) / ((n : ℝ) + 1) =
          Real.sqrt (1 / ((n : ℝ) + 1) ^ 2 + 1) := by
        calc Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) / ((n : ℝ) + 1)
            = Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) / Real.sqrt (((n : ℝ) + 1) ^ 2) := by
                rw [Real.sqrt_sq hpos.le]
          _ = Real.sqrt ((1 + ((n : ℝ) + 1) ^ 2) / ((n : ℝ) + 1) ^ 2) :=
                (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (1 / ((n : ℝ) + 1) ^ 2 + 1) := by
                rw [add_div, div_self (pow_ne_zero 2 hpos.ne')]
      rw [← hsq, ← add_div, one_div_div]
    simp_rw [hdiv]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      simpa [div_mul_div_comm, sq] using h1.mul h1
    have hden : Tendsto (fun n : ℕ ↦
        (1 : ℝ) / ((n : ℝ) + 1) + Real.sqrt (1 / ((n : ℝ) + 1) ^ 2 + 1)) atTop (𝓝 1) := by
      simpa using h1.add
        ((Real.continuous_sqrt.tendsto (0 + 1)).comp (h2.add tendsto_const_nhds))
    simpa [one_div] using hden.inv₀ one_ne_zero
  simpa using hcoeff.smul (tendsto_const_nhds (x := (θ : EuclideanSpace ℝ (Fin (m + 1)))))

/-- If a Borel measure `μ` on `HypSphere m` vanishes outside `limitSet V`, then its topological
support is contained in `limitSet V`. -/
theorem support_subset_limitSet_of_compl_eq_zero {V : Set (HypSpace m)}
    {μ : Measure (HypSphere m)} (hμ : μ (limitSet V)ᶜ = 0) :
    μ.support ⊆ limitSet V :=
  Measure.support_subset_of_isClosed (isClosed_limitSet V) hμ

/-- If a finite measure `ν` on `closedBall 0 1` vanishes outside `closure (poincareBallEmbed '' V)`
and `M.measure (hypOrigin m) = ν.comap sphereToClosedBall`, then `M.measure z` vanishes outside
`limitSet V` (hence has support inside `limitSet V`) for every `z : HypSpace m`. -/
theorem conformalDensity_measure_compl_limitSet_eq_zero_of_ball {D : ℝ}
    (M : ConformalDensity m D) {V : Set (HypSpace m)}
    {ν : Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (horig : M.measure (hypOrigin m) = ν.comap sphereToClosedBall)
    (hν : ν (closure (poincareBallEmbed '' V))ᶜ = 0) (z : HypSpace m) :
    M.measure z (limitSet V)ᶜ = 0 := by
  have hme : MeasurableEmbedding (sphereToClosedBall (m := m)) :=
    (continuous_sphereToClosedBall.isClosedEmbedding
      sphereToClosedBall_injective).measurableEmbedding
  have h0 : M.measure (hypOrigin m) (limitSet V)ᶜ = 0 := by
    rw [horig, hme.comap_apply]
    refine measure_mono_null ?_ hν
    rintro _ ⟨θ, hθ, rfl⟩
    exact hθ
  rw [M.conformal_law (hypOrigin m) z,
    withDensity_apply _ (isClosed_limitSet V).isOpen_compl.measurableSet]
  exact setLIntegral_measure_zero _ _ h0

/-- If a `D`-conformal density `M` vanishes outside `limitSet V` at every basepoint, then any
nonnegative scalar multiple `M.smul c` also vanishes outside `limitSet V` and has support contained
in `limitSet V`. -/
theorem conformalDensity_smul_compl_limitSet_eq_zero {D : ℝ} {M : ConformalDensity m D}
    {V : Set (HypSpace m)} (hM : ∀ z : HypSpace m, M.measure z (limitSet V)ᶜ = 0)
    (c : ℝ≥0) (z : HypSpace m) :
    (M.smul c).measure z (limitSet V)ᶜ = 0 := by
  rw [ConformalDensity.smul_measure, smul_apply, smul_eq_mul, hM z, mul_zero]

end LimitSet

end PaperLib.HyperbolicConformal

end
