module

public import PaperLib.Geometry.Finsler.LagrangeHamilton.Lagrange

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Horizontal Lie Brackets, Frobenius Integrability, and Variational Prolongation

General horizontal Lie bracket commutator identities, Frobenius integrability of nonlinear
connections, free-endpoint first-variation stationarity of least-squares Lagrangians under `C¹`
vector-field regularity, local and interval prolongation of first-order integral curves, and the
homogeneous Bianchi--Maxwell cyclic identity on `EuclideanSpace ℝ (Fin n)`.

## Main results

- **Global minimization & `C¹` free-endpoint variational stationarity**:
  `continuousOn_leastSquaresLagrangian_along_curve`,
  `intervalIntegrable_leastSquaresLagrangian_of_contDiffOn`,
  `lagrangianAction_leastSquaresLagrangian_eq_zero_of_deriv_eq`,
  `lagrangianAction_leastSquaresLagrangian_le`,
  `eulerLagrange_leastSquaresLagrangian_eq_zero_on_Icc`,
  `hasDerivWithinAt_velPartial_leastSquaresLagrangian_on_Icc`,
  `hasDerivAt_lagrangianAction_leastSquaresLagrangian_variation`,
  `stationary_leastSquaresLagrangian_of_integralCurve`.
- **Local & interval prolongation of integral curves**:
  `semispray_ode_leastSquaresLagrangian_of_eventually_hasDerivAt`,
  `eulerLagrange_leastSquaresLagrangian_of_eventually_hasDerivAt`,
  `semispray_ode_leastSquaresLagrangian_of_mem_interior`,
  `semispray_ode_leastSquaresLagrangian_of_isOpen`,
  `semispray_ode_leastSquaresLagrangian_of_convex`.
- **Horizontal Lie bracket & Frobenius integrability**: `horizDeriv_comm`,
  `horizDeriv_comm_of_differentiableAt_pi`, `horizDeriv_comm_eq_zero_iff`,
  `forall_horizDeriv_comm_eq_zero_iff`.
- **Homogeneous Bianchi--Maxwell identity & strict upper-triangular Yang--Mills energy**:
  `bianchi_maxwell_lagrangianNonlinearConn_leastSquaresLagrangian`,
  `yangMillsEnergy_eq_sum_lt_of_skew`, `yangMillsEnergy_leastSquaresLagrangian_eq_sum_lt`.

## References

- R. Miron and M. Anastasiei, *The Geometry of Lagrange Spaces: Theory and Applications*,
  Springer Netherlands, 1994, DOI `10.1007/978-94-011-0788-4`, ISBN `9789401043380`.
- Z. Shen, *Differential Geometry of Spray and Finsler Spaces*, Springer Netherlands, 2001,
  DOI `10.1007/978-94-015-9727-2`, ISBN `9789048156733`.
- M. Crampin, *On the differential geometry of the Euler-Lagrange equations, and the inverse
  problem of Lagrangian dynamics*, J. Phys. A: Math. Gen. 14(10) (1981), 2567–2575,
  DOI `10.1088/0305-4470/14/10/012`.
- M. Crampin, *Tangent bundle geometry Lagrangian dynamics*, J. Phys. A: Math. Gen. 16(16)
  (1983), 3755–3772, DOI `10.1088/0305-4470/16/16/014`.
- C. Udrişte, *Geometric Dynamics*, Springer Netherlands, 2000,
  DOI `10.1007/978-94-011-4187-1`, ISBN `9789401058223`.
* Ana-Maria Boldeanu, Mircea Neagu, *Lagrange-Hamilton geometry applied to a Lotka-Volterra
  dynamical system*, arXiv:2510.09843 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Matrix
open scoped ContDiff Interval Topology

namespace PaperLib.LagrangeHamilton

private abbrev coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i

private theorem single_coord {n : ℕ} (k i : Fin n) :
    (EuclideanSpace.single k (1 : ℝ)) i = if i = k then 1 else 0 := by
  simp [EuclideanSpace.single]

/-! ### 1. Global Minimization and Free-Endpoint Variational Stationarity -/

section VariationalStationarity

variable {n : ℕ}

/-- Along a curve `q` that is `C¹` at every point of `[a, b]` and a continuous vector field `X`,
the integrand `t ↦ leastSquaresLagrangian X (q t, deriv q t)` is continuous on `[a, b]`. -/
theorem continuousOn_leastSquaresLagrangian_along_curve
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hX : Continuous X) (hq : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 q t) :
    ContinuousOn (fun t ↦ leastSquaresLagrangian X (q t, deriv q t)) (Set.Icc a b) := by
  intro t ht
  have hqt : ContinuousAt q t := (hq t ht).continuousAt
  have hdqt : ContinuousAt (deriv q) t :=
    ((hq t ht).derivWithin (m := 0) (by norm_num)).continuousAt
  have hnorm : ContinuousAt (fun s ↦ ‖deriv q s - X (q s)‖ ^ 2) t :=
    ((hdqt.sub (hX.continuousAt.comp hqt)).norm).pow 2
  simpa only [leastSquaresLagrangian_apply] using hnorm.continuousWithinAt

/-- For `a ≤ b`, a continuous vector field `X`, and any `C¹` curve `q` on `[a, b]`
(`ContDiffOn ℝ 1 q (Set.Icc a b)`), the least-squares Lagrangian integrand is interval-integrable
on `a..b`. -/
theorem intervalIntegrable_leastSquaresLagrangian_of_contDiffOn
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hX : Continuous X) (hq : ContDiffOn ℝ 1 q (Set.Icc a b)) :
    IntervalIntegrable (fun t ↦ leastSquaresLagrangian X (q t, deriv q t)) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    let h : ℝ → ℝ := fun t ↦ leastSquaresLagrangian X (q t, derivWithin q (Set.Icc a b) t)
    have hh_cont : ContinuousOn h (Set.Icc a b) := by
      have hdq : ContinuousOn (derivWithin q (Set.Icc a b)) (Set.Icc a b) :=
        hq.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
      have hXq : ContinuousOn (fun t ↦ X (q t)) (Set.Icc a b) :=
        hX.comp_continuousOn hq.continuousOn
      have hsq : ContinuousOn (fun t ↦ ‖derivWithin q (Set.Icc a b) t - X (q t)‖ ^ 2)
          (Set.Icc a b) := (continuous_pow 2).comp_continuousOn ((hdq.sub hXq).norm)
      simpa only [h, leastSquaresLagrangian_apply] using hsq
    have hh_int : IntegrableOn h (Set.Ioo a b) volume := by
      have hioc : IntegrableOn h (Set.Ioc a b) volume := (hh_cont.intervalIntegrable_of_Icc hab).1
      rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hioc
    exact hh_int.congr_fun (fun t ht ↦ by
      simp only [h, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]) measurableSet_Ioo

/-- Any curve `q` satisfying `deriv q t = X (q t)` across `[a, b]` (`a ≤ b`) has zero
least-squares action. -/
theorem lagrangianAction_leastSquaresLagrangian_eq_zero_of_deriv_eq
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hsol : ∀ t ∈ Set.Icc a b, deriv q t = X (q t)) :
    TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X) q a b = 0 := by
  rw [TauCeti.lagrangianAction_def, intervalIntegral.integral_of_le hab]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  exact (leastSquaresLagrangian_eq_zero_iff X (q t) (deriv q t)).mpr
    (hsol t (Set.Ioc_subset_Icc_self ht))

/-- **Unconstrained Global Minimization.** Whenever `a ≤ b` and `q` solves `deriv q t = X (q t)` on
`[a, b]`, `q` minimizes `TauCeti.lagrangianAction` of `leastSquaresLagrangian X` among all curves
`qTilde : ℝ → EuclideanSpace ℝ (Fin n)` without endpoint constraints. -/
theorem lagrangianAction_leastSquaresLagrangian_le
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)}
    (qTilde : ℝ → EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a ≤ b)
    (hsol : ∀ t ∈ Set.Icc a b, deriv q t = X (q t)) :
    TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X) q a b ≤
      TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X) qTilde a b := by
  rw [lagrangianAction_leastSquaresLagrangian_eq_zero_of_deriv_eq hab hsol]
  exact lagrangianAction_leastSquaresLagrangian_nonneg X qTilde hab

/-- Under `C¹` regularity of `X`, every curve `q` that is `C²` at each point of `[a, b]` (`a < b`)
and solves `deriv q t = X (q t)` on `[a, b]` satisfies the coordinate Euler--Lagrange equations on
all of `[a, b]`, including the endpoints. -/
theorem eulerLagrange_leastSquaresLagrangian_eq_zero_on_Icc
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hX : ContDiff ℝ 1 X) (hq : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 q t)
    (hsol : ∀ t ∈ Set.Icc a b, deriv q t = X (q t)) :
    ∀ t ∈ Set.Icc a b, ∀ k : Fin n,
      posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
        deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0 := by
  intro t ht k
  have hXt : DifferentiableAt ℝ X (q t) := hX.differentiable one_ne_zero (q t)
  have hpos : posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 := by
    rw [posPartial_leastSquaresLagrangian hXt (deriv q t) k, hsol t ht]
    simp
  let g : ℝ → ℝ := fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k
  have hg_within : HasDerivWithinAt g 0 (Set.Icc a b) t := by
    refine (hasDerivWithinAt_const t (Set.Icc a b) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
    · simp only [g, velPartial_leastSquaresLagrangian, hsol s hs, sub_self, mul_zero]
    · simp only [g, velPartial_leastSquaresLagrangian, hsol t ht, sub_self, mul_zero]
  have hg_diff : DifferentiableAt ℝ g t := by
    have hfun : g = fun s ↦ 2 * (coordCLM k (deriv q s) - coordCLM k (X (q s))) := by
      ext s; exact velPartial_leastSquaresLagrangian X (q s) (deriv q s) k
    rw [hfun]
    have hdq : DifferentiableAt ℝ (deriv q) t :=
      ((hq t ht).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    have hq1 : DifferentiableAt ℝ q t := (hq t ht).differentiableAt two_ne_zero
    exact (((coordCLM k).differentiableAt.comp t hdq).sub
      ((coordCLM k).differentiableAt.comp t (hXt.comp t hq1))).const_mul 2
  have hg_deriv : deriv g t = 0 :=
    (hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
      (hg_within.derivWithin (uniqueDiffOn_Icc hab t ht))
  rw [hpos, hg_deriv, sub_self]

/-- Intrinsic `HasDerivWithinAt` and `derivWithin` Euler--Lagrange stationarity on `[a, b]` for
any curve solving `derivWithin q (Set.Icc a b) t = X (q t)` under `ContDiff ℝ 1 X`. -/
theorem hasDerivWithinAt_velPartial_leastSquaresLagrangian_on_Icc
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hX : ContDiff ℝ 1 X)
    (hsol : ∀ t ∈ Set.Icc a b, derivWithin q (Set.Icc a b) t = X (q t)) :
    ∀ t ∈ Set.Icc a b, ∀ k : Fin n,
      HasDerivWithinAt
        (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (derivWithin q (Set.Icc a b) s) k)
        (posPartial (leastSquaresLagrangian X) (q t) (derivWithin q (Set.Icc a b) t) k)
        (Set.Icc a b) t ∧
      posPartial (leastSquaresLagrangian X) (q t) (derivWithin q (Set.Icc a b) t) k -
        derivWithin
          (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (derivWithin q (Set.Icc a b) s) k)
          (Set.Icc a b) t = 0 := by
  intro t ht k
  have hXt : DifferentiableAt ℝ X (q t) := hX.differentiable one_ne_zero (q t)
  have hpos : posPartial (leastSquaresLagrangian X) (q t)
      (derivWithin q (Set.Icc a b) t) k = 0 := by
    rw [posPartial_leastSquaresLagrangian hXt _ k, hsol t ht]
    simp
  have hhdw : HasDerivWithinAt
      (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (derivWithin q (Set.Icc a b) s) k)
      0 (Set.Icc a b) t := by
    refine (hasDerivWithinAt_const t (Set.Icc a b) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
    · simp only [velPartial_leastSquaresLagrangian, hsol s hs, sub_self, mul_zero]
    · simp only [velPartial_leastSquaresLagrangian, hsol t ht, sub_self, mul_zero]
  exact ⟨hpos ▸ hhdw, by rw [hpos, hhdw.derivWithin (uniqueDiffOn_Icc hab t ht), sub_self]⟩

private theorem hasDerivAt_zero_of_nonneg_of_le_sq {φ : ℝ → ℝ} {C : ℝ}
    (h0 : φ 0 = 0) (hnonneg : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ φ ε)
    (hle : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, φ ε ≤ C * ε ^ 2) :
    HasDerivAt φ 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, h0, sub_zero, smul_eq_mul, mul_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : C ≤ C' := le_max_left C 1
  let δ : ℝ := min 1 (c / C')
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc hC'_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hε1 : |ε| ≤ 1 := (hε.trans_le (min_le_left _ _)).le
  have hmem : ε ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hε1
  have hφ_le : φ ε ≤ C' * |ε| ^ 2 := by
    calc φ ε ≤ C * ε ^ 2 := hle ε hmem
      _ ≤ C' * ε ^ 2 := mul_le_mul_of_nonneg_right hC_le (sq_nonneg ε)
      _ = C' * |ε| ^ 2 := by rw [sq_abs]
  have hε_div : |ε| ≤ c / C' := (hε.trans_le (min_le_right _ _)).le
  have hmul : C' * |ε| ≤ c := (le_div_iff₀' hC'_pos).mp hε_div
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnonneg ε hmem)]
  calc φ ε ≤ (C' * |ε|) * |ε| := by simpa only [sq, mul_assoc] using hφ_le
    _ ≤ c * |ε| := mul_le_mul_of_nonneg_right hmul (abs_nonneg ε)

/-- **Free-Endpoint First Variation Stationarity under `C¹` Vector Fields.** Let `a ≤ b`, let `X`
be `C¹` (`ContDiff ℝ 1 X`), and let `q` be `C¹` on `[a, b]` solving `deriv q t = X (q t)` on
`[a, b]`. Then for every free-endpoint `C¹` variation `η` (`ContDiffOn ℝ 1 η (Set.Icc a b)`),
`HasDerivAt (fun ε ↦ lagrangianAction (fun _ ↦ leastSquaresLagrangian X) (q + ε • η) a b) 0 0`. -/
theorem hasDerivAt_lagrangianAction_leastSquaresLagrangian_variation
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q η : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hX : ContDiff ℝ 1 X) (hq : ContDiffOn ℝ 1 q (Set.Icc a b))
    (hsol : ∀ t ∈ Set.Icc a b, deriv q t = X (q t))
    (hη : ContDiffOn ℝ 1 η (Set.Icc a b)) :
    HasDerivAt
      (fun ε : ℝ ↦ TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X)
        (fun t ↦ q t + ε • η t) a b) 0 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hzero : (fun ε : ℝ ↦ TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X)
        (fun t ↦ q t + ε • η t) a a) = fun _ ↦ 0 :=
      funext fun _ ↦ TauCeti.lagrangianAction_same _ _ _
    rw [hzero]
    exact hasDerivAt_const 0 0
  · let P : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b
    let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦ q p.2 + p.1 • η p.2
    have hmaps_snd : Set.MapsTo Prod.snd P (Set.Icc a b) := fun _ hp ↦ hp.2
    have hΦ_cont : ContinuousOn Φ P :=
      (hq.continuousOn.comp continuousOn_snd hmaps_snd).add
        (continuousOn_fst.smul (hη.continuousOn.comp continuousOn_snd hmaps_snd))
    have hK_compact : IsCompact (Φ '' P) :=
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hΦ_cont
    have hX_loc : LocallyLipschitzOn (Φ '' P) X := fun z _ ↦ by
      obtain ⟨K, s, hs, hL⟩ := hX.locallyLipschitz z
      exact ⟨K, s, nhdsWithin_le_nhds hs, hL⟩
    obtain ⟨L, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_compact hX_loc
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hη.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuousOn
    let B : ℝ := max M₁ 0 + (L : ℝ) * max M₂ 0
    refine hasDerivAt_zero_of_nonneg_of_le_sq (C := (b - a) * B ^ 2) ?_
      (fun ε _ ↦ lagrangianAction_leastSquaresLagrangian_nonneg X _ hab) fun ε hε ↦ ?_
    · simp only [zero_smul, add_zero]
      exact lagrangianAction_leastSquaresLagrangian_eq_zero_of_deriv_eq hab hsol
    · have hqε : ContDiffOn ℝ 1 (fun t ↦ q t + ε • η t) (Set.Icc a b) := hq.add (hη.const_smul ε)
      have hint_ioo : IntegrableOn
          (fun t ↦ leastSquaresLagrangian X (q t + ε • η t, deriv (fun s ↦ q s + ε • η s) t))
          (Set.Ioo a b) volume := by
        have hioc : IntegrableOn
            (fun t ↦ leastSquaresLagrangian X (q t + ε • η t, deriv (fun s ↦ q s + ε • η s) t))
            (Set.Ioc a b) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
            (intervalIntegrable_leastSquaresLagrangian_of_contDiffOn hab hX.continuous hqε)
        rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hioc
      have hpt : ∀ t ∈ Set.Ioo a b,
          leastSquaresLagrangian X (q t + ε • η t, deriv (fun s ↦ q s + ε • η s) t) ≤
            B ^ 2 * ε ^ 2 := by
        intro t ht
        have ht_icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
        have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hqt_d : DifferentiableAt ℝ q t :=
          (hq.contDiffAt hnhds).differentiableAt one_ne_zero
        have hηt_d : DifferentiableAt ℝ η t :=
          (hη.contDiffAt hnhds).differentiableAt one_ne_zero
        have hd_sum : deriv (fun s ↦ q s + ε • η s) t =
            X (q t) + ε • derivWithin η (Set.Icc a b) t := by
          change deriv (q + ε • η) t = _
          rw [(hqt_d.hasDerivAt.add (hηt_d.hasDerivAt.const_smul ε)).deriv, hsol t ht_icc,
            derivWithin_of_mem_nhds hnhds]
        have hmem0 : Φ (0, t) ∈ Φ '' P := ⟨(0, t), ⟨by norm_num, ht_icc⟩, rfl⟩
        have hmemε : Φ (ε, t) ∈ Φ '' P := ⟨(ε, t), ⟨hε, ht_icc⟩, rfl⟩
        have hX_diff : ‖X (q t) - X (q t + ε • η t)‖ ≤ (L : ℝ) * (|ε| * max M₂ 0) := by
          have hd := hLip.dist_le_mul (Φ (0, t)) hmem0 (Φ (ε, t)) hmemε
          rw [dist_eq_norm, dist_eq_norm] at hd
          have hsub : Φ (0, t) - Φ (ε, t) = -(ε • η t) := by
            simp only [Φ, zero_smul, add_zero, sub_add_cancel_left]
          have hnorm_Φ : ‖Φ (0, t) - Φ (ε, t)‖ ≤ |ε| * max M₂ 0 := by
            rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((hM₂ t ht_icc).trans (le_max_left _ _)) (abs_nonneg ε)
          have hΦ0 : Φ (0, t) = q t := by simp [Φ]
          have hΦε : Φ (ε, t) = q t + ε • η t := by rfl
          rw [hΦ0, hΦε] at hd hnorm_Φ
          exact hd.trans (mul_le_mul_of_nonneg_left hnorm_Φ (NNReal.coe_nonneg L))
        have hdη_le : ‖ε • derivWithin η (Set.Icc a b) t‖ ≤ |ε| * max M₁ 0 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hM₁ t ht_icc).trans (le_max_left _ _)) (abs_nonneg ε)
        have hvec_le : ‖deriv (fun s ↦ q s + ε • η s) t - X (q t + ε • η t)‖ ≤ B * |ε| := by
          rw [hd_sum, show X (q t) + ε • derivWithin η (Set.Icc a b) t - X (q t + ε • η t) =
            ε • derivWithin η (Set.Icc a b) t + (X (q t) - X (q t + ε • η t)) by abel]
          calc ‖ε • derivWithin η (Set.Icc a b) t + (X (q t) - X (q t + ε • η t))‖
              ≤ ‖ε • derivWithin η (Set.Icc a b) t‖ + ‖X (q t) - X (q t + ε • η t)‖ :=
                norm_add_le _ _
            _ ≤ |ε| * max M₁ 0 + (L : ℝ) * (|ε| * max M₂ 0) := add_le_add hdη_le hX_diff
            _ = B * |ε| := by dsimp only [B]; ring
        rw [leastSquaresLagrangian_apply]
        calc ‖deriv (fun s ↦ q s + ε • η s) t - X (q t + ε • η t)‖ ^ 2
            ≤ (B * |ε|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvec_le 2
          _ = B ^ 2 * ε ^ 2 := by rw [mul_pow, sq_abs]
      rw [TauCeti.lagrangianAction_def, intervalIntegral.integral_of_le hab,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ B ^ 2 * ε ^ 2) (Set.Ioo a b) volume := by
        have hioc : IntegrableOn (fun _ : ℝ ↦ B ^ 2 * ε ^ 2) (Set.Ioc a b) volume :=
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ B ^ 2 * ε ^ 2)
            (Set.Icc a b)).intervalIntegrable_of_Icc hab).1
        rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hioc
      have hint_le := MeasureTheory.setIntegral_mono_on hint_ioo hconst_int measurableSet_Ioo hpt
      simpa only [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul,
        mul_assoc] using hint_le

/-- **Complete `C¹` Variational Stationarity Theorem.** Suppose `a < b`, `X` is `C¹` on `ℝⁿ`, and
`q` is `C²` at every point of `[a, b]` solving `deriv q t = X (q t)` on `[a, b]`. Then `q`
satisfies the coordinate Euler--Lagrange equations on `[a, b]` and is stationary along every
free-endpoint `C¹` variation `η` on `[a, b]`. -/
theorem stationary_leastSquaresLagrangian_of_integralCurve
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hX : ContDiff ℝ 1 X) (hq : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 q t)
    (hsol : ∀ t ∈ Set.Icc a b, deriv q t = X (q t)) :
    (∀ t ∈ Set.Icc a b, ∀ k : Fin n,
        posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
          deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0) ∧
      ∀ η : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 η (Set.Icc a b) →
        HasDerivAt
          (fun ε : ℝ ↦ TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X)
            (fun t ↦ q t + ε • η t) a b) 0 0 :=
  ⟨eulerLagrange_leastSquaresLagrangian_eq_zero_on_Icc hab hX hq hsol,
    fun _ hη ↦ hasDerivAt_lagrangianAction_leastSquaresLagrangian_variation hab.le hX
      (fun t ht ↦ ((hq t ht).of_le one_le_two).contDiffWithinAt) hsol hη⟩

end VariationalStationarity

/-! ### 2. Local and Interval Prolongation of Integral Curves -/

section LocalProlongation

variable {n : ℕ}

/-- **Local Prolongation of Integral Curves.** Any curve `q` solving `HasDerivAt q (X (q s)) s`
for `s` in a neighborhood of `t`, where `X` is differentiable at `q t`, satisfies the
least-squares semispray ODE at `t`. -/
theorem semispray_ode_leastSquaresLagrangian_of_eventually_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hode : ∀ᶠ s in 𝓝 t, HasDerivAt q (X (q s)) s)
    (hX : DifferentiableAt ℝ X (q t)) (k : Fin n) :
    deriv (deriv q) t k +
      2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 := by
  have ht : HasDerivAt q (X (q t)) t := hode.self_of_nhds
  have hev : deriv q =ᶠ[𝓝 t] fun s ↦ X (q s) := by
    filter_upwards [hode] with s hs using hs.deriv
  have hddq : HasDerivAt (deriv q) (fderiv ℝ X (q t) (X (q t))) t :=
    (hX.hasFDerivAt.comp_hasDerivAt t ht).congr_of_eventuallyEq hev
  have hcoord : deriv (deriv q) t k =
      ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) k j * X (q t) j := by
    rw [hddq.deriv, ← FinslerGeometry.mulVec_jacobianMatrix_eq_fderiv X (q t) (X (q t)) k,
      Matrix.mulVec, dotProduct]
  rw [hcoord, ht.deriv, lagrangianSemispray_leastSquaresLagrangian hX (X (q t)) k]
  have hcancel :
      ∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X (q t) k j -
            FinslerGeometry.jacobianMatrix X (q t) j k) * X (q t) j +
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) j k * X (q t) j =
      ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) k j * X (q t) j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcancel]; ring

/-- **Local Euler--Lagrange Stationarity of Integral Curves.** Any curve `q` solving
`HasDerivAt q (X (q s)) s` in a neighborhood of `t`, where `X` is differentiable at `q t`,
satisfies the coordinate Euler--Lagrange equation at `t`. -/
theorem eulerLagrange_leastSquaresLagrangian_of_eventually_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hode : ∀ᶠ s in 𝓝 t, HasDerivAt q (X (q s)) s)
    (hX : DifferentiableAt ℝ X (q t)) (k : Fin n) :
    posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
      deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0 := by
  have ht : deriv q t = X (q t) := hode.self_of_nhds.deriv
  have hpos : posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 := by
    rw [posPartial_leastSquaresLagrangian hX (deriv q t) k, ht]; simp
  have hvel : (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) =ᶠ[𝓝 t]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hode] with s hs
    rw [velPartial_leastSquaresLagrangian, hs.deriv, sub_self, mul_zero]
  rw [hpos, hvel.deriv_eq, deriv_const, sub_self]

/-- At any interior point `t ∈ interior I` of a domain `I ⊆ ℝ` where `q` solves
`HasDerivWithinAt q (X (q s)) I s` for all `s ∈ I`, both the least-squares semispray ODE and the
Euler--Lagrange equations hold at `t`. -/
theorem semispray_ode_leastSquaresLagrangian_of_mem_interior
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {t : ℝ}
    (hode : ∀ s ∈ I, HasDerivWithinAt q (X (q s)) I s)
    (ht : t ∈ interior I) (hX : DifferentiableAt ℝ X (q t)) (k : Fin n) :
    deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 ∧
      posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
        deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0 := by
  have hev : ∀ᶠ s in 𝓝 t, HasDerivAt q (X (q s)) s := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact (hode s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  exact ⟨semispray_ode_leastSquaresLagrangian_of_eventually_hasDerivAt hev hX k,
    eulerLagrange_leastSquaresLagrangian_of_eventually_hasDerivAt hev hX k⟩

/-- On an open interval or open subset `I ⊆ ℝ`, every solution of `HasDerivWithinAt q (X (q s)) I s`
satisfies both the least-squares semispray ODE and the Euler--Lagrange equations at every point
`t ∈ I` where `X` is differentiable at `q t`. -/
theorem semispray_ode_leastSquaresLagrangian_of_isOpen
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (hode : ∀ s ∈ I, HasDerivWithinAt q (X (q s)) I s)
    (ht : t ∈ I) (hX : DifferentiableAt ℝ X (q t)) (k : Fin n) :
    deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 ∧
      posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
        deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0 :=
  semispray_ode_leastSquaresLagrangian_of_mem_interior hode (by rwa [hI.interior_eq]) hX k

/-- **Interval Prolongation Including Boundary Points.** On any nontrivial convex interval `I ⊆ ℝ`
(`Convex ℝ I`, `Set.Nontrivial I`), every curve `q` solving `deriv q s = X (q s)` on `I` that is
`C²` at `t ∈ I` (with `X` differentiable at `q t`) satisfies both the semispray ODE and the
Euler--Lagrange equations at `t`. -/
theorem semispray_ode_leastSquaresLagrangian_of_convex
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {t : ℝ}
    (hconv : Convex ℝ I) (hnt : I.Nontrivial) (ht : t ∈ I)
    (hX : DifferentiableAt ℝ X (q t)) (hq : ContDiffAt ℝ 2 q t)
    (hsol : ∀ s ∈ I, deriv q s = X (q s)) (k : Fin n) :
    (deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0) ∧
      posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
        deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0 := by
  obtain ⟨r, hr, hrt⟩ := hnt.exists_ne t
  have huniq : UniqueDiffWithinAt ℝ I t := by
    rcases lt_or_gt_of_ne hrt with hlt | hgt
    · exact (uniqueDiffOn_Icc hlt t ⟨hlt.le, le_rfl⟩).mono (hconv.ordConnected.out hr ht)
    · exact (uniqueDiffOn_Icc hgt t ⟨le_rfl, hgt.le⟩).mono (hconv.ordConnected.out ht hr)
  have hEL : ∀ j : Fin n, posPartial (leastSquaresLagrangian X) (q t) (deriv q t) j -
      deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) j) t = 0 := by
    intro j
    have hpos : posPartial (leastSquaresLagrangian X) (q t) (deriv q t) j = 0 := by
      rw [posPartial_leastSquaresLagrangian hX (deriv q t) j, hsol t ht]; simp
    let g : ℝ → ℝ := fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) j
    have hg_within : HasDerivWithinAt g 0 I t := by
      refine (hasDerivWithinAt_const t I (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
      · simp only [g, velPartial_leastSquaresLagrangian, hsol s hs, sub_self, mul_zero]
      · simp only [g, velPartial_leastSquaresLagrangian, hsol t ht, sub_self, mul_zero]
    have hg_diff : DifferentiableAt ℝ g t := by
      have hfun : g = fun s ↦ 2 * (coordCLM j (deriv q s) - coordCLM j (X (q s))) :=
        funext fun s ↦ velPartial_leastSquaresLagrangian X (q s) (deriv q s) j
      rw [hfun]
      have hdq := ((hq.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
      have hq1 := hq.differentiableAt two_ne_zero
      exact (((coordCLM j).differentiableAt.comp t hdq).sub
        ((coordCLM j).differentiableAt.comp t (hX.comp t hq1))).const_mul 2
    have hg_deriv : deriv g t = 0 :=
      (hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin huniq).symm.trans
        (hg_within.derivWithin huniq)
    rw [hpos, hg_deriv, sub_self]
  exact ⟨(eulerLagrange_coord_iff_semispray_leastSquaresLagrangian hX hq).mp hEL k, hEL k⟩

end LocalProlongation

/-! ### 3. Horizontal Lie Bracket and Frobenius Integrability -/

section HorizontalBracket

variable {n : ℕ}

private noncomputable def horizLiftVec
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.single j (1 : ℝ), 0) -
    ∑ r : Fin n, N x y r j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single r (1 : ℝ))

private theorem posPartial_eq_fderiv_inl
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) (k : Fin n) :
    posPartial g x y k = fderiv ℝ g (x, y) (EuclideanSpace.single k 1, 0) := by
  have hinl := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x)
  have hc := (hg.hasFDerivAt.comp x hinl).fderiv
  rw [posPartial_apply, FinslerGeometry.partialDeriv_apply]
  change fderiv ℝ (g ∘ fun z ↦ (id z, y)) x (EuclideanSpace.single k 1) = _
  rw [hc]; rfl

private theorem velPartial_eq_fderiv_inr
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) (r : Fin n) :
    velPartial g x y r = fderiv ℝ g (x, y) (0, EuclideanSpace.single r 1) := by
  have hinr := (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have hc := (hg.hasFDerivAt.comp y hinr).fderiv
  rw [velPartial_apply, FinslerGeometry.partialDeriv_apply]
  change fderiv ℝ (g ∘ Prod.mk x) y (EuclideanSpace.single r 1) = _
  rw [hc]; rfl

private theorem horizDeriv_eq_fderiv_horizLiftVec
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (x, y)) (j : Fin n) :
    horizDeriv N g x y j = fderiv ℝ g (x, y) (horizLiftVec N x y j) := by
  rw [horizDeriv_apply, horizLiftVec, map_sub, map_sum, posPartial_eq_fderiv_inl hg j]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, velPartial_eq_fderiv_inr hg r]

private theorem horizDeriv_congr_of_eventuallyEq
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hev : g₁ =ᶠ[𝓝 (x, y)] g₂) (j : Fin n) :
    horizDeriv N g₁ x y j = horizDeriv N g₂ x y j := by
  have hev_pos : (fun z ↦ g₁ (z, y)) =ᶠ[𝓝 x] fun z ↦ g₂ (z, y) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hev
  have hev_vel : (fun v ↦ g₁ (x, v)) =ᶠ[𝓝 y] fun v ↦ g₂ (x, v) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hev
  rw [horizDeriv_apply, horizDeriv_apply, posPartial_apply, posPartial_apply,
    FinslerGeometry.partialDeriv_apply, FinslerGeometry.partialDeriv_apply, hev_pos.fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [velPartial_apply, velPartial_apply, FinslerGeometry.partialDeriv_apply,
    FinslerGeometry.partialDeriv_apply, hev_vel.fderiv_eq]

/-- **Horizontal Lie Bracket Commutator Identity.** Let `N` be entrywise differentiable at `(x, y)`
and let `f : ℝⁿ × ℝⁿ → ℝ` be `C²` at `(x, y)`. For all `j, k : Fin n`,
`(δ / δx^j)(δf / δx^k)(x, y) - (δ / δx^k)(δf / δx^j)(x, y) = ∑_i R^i_{jk}(x, y) (∂f / ∂y^i)`. -/
theorem horizDeriv_comm
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hN : ∀ i m : Fin n, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ N p.1 p.2 i m) (x, y))
    (hf : ContDiffAt ℝ 2 f (x, y)) (j k : Fin n) :
    horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 k) x y j -
        horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 j) x y k =
      ∑ i : Fin n, lagrangianDTorsion N x y i j k * velPartial f x y i := by
  have hf_diff : DifferentiableAt ℝ f (x, y) := hf.differentiableAt two_ne_zero
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let B := fderiv ℝ (fderiv ℝ f) (x, y)
  have hexpand : ∀ a b : Fin n,
      horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 b) x y a =
        B (horizLiftVec N x y a) (horizLiftVec N x y b) -
          ∑ i : Fin n, horizDeriv N (fun p ↦ N p.1 p.2 i b) x y a * velPartial f x y i := by
    intro a b
    let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
      fderiv ℝ f p (EuclideanSpace.single b 1, 0) -
        ∑ i : Fin n, N p.1 p.2 i b * fderiv ℝ f p (0, EuclideanSpace.single i 1)
    have hev : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        horizDeriv N f p.1 p.2 b) =ᶠ[𝓝 (x, y)] g := by
      filter_upwards [hf.eventually (by simp)] with p hp
      have hpd : DifferentiableAt ℝ f (p.1, p.2) := hp.differentiableAt two_ne_zero
      rw [horizDeriv_apply, posPartial_eq_fderiv_inl hpd b]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [velPartial_eq_fderiv_inr hpd i]
    have hdf_w : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        HasFDerivAt (fun p ↦ fderiv ℝ f p w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp B) (x, y) := fun w ↦
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x, y) hf2.hasFDerivAt
    have hsum_fderiv : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin n, N p.1 p.2 i b * fderiv ℝ f p (0, EuclideanSpace.single i 1))
        (∑ i : Fin n, (N x y i b • ((ContinuousLinearMap.apply ℝ ℝ
              (0, EuclideanSpace.single i 1)).comp B) +
            fderiv ℝ f (x, y) (0, EuclideanSpace.single i 1) •
              fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                N p.1 p.2 i b) (x, y))) (x, y) :=
      HasFDerivAt.fun_sum fun i _ ↦ (hN i b).hasFDerivAt.fun_mul (hdf_w _)
    have hg_fderiv := (hdf_w (EuclideanSpace.single b 1, 0)).fun_sub hsum_fderiv
    rw [horizDeriv_congr_of_eventuallyEq N hev a,
      horizDeriv_eq_fderiv_horizLiftVec N hg_fderiv.differentiableAt a, hg_fderiv.fderiv]
    simp only [sub_apply, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    have hB_lin : B (horizLiftVec N x y a) (horizLiftVec N x y b) =
        B (horizLiftVec N x y a) (EuclideanSpace.single b 1, 0) -
          ∑ i : Fin n, N x y i b *
            B (horizLiftVec N x y a) (0, EuclideanSpace.single i 1) := by
      simp only [horizLiftVec, map_sub, map_sum, map_smul, smul_eq_mul]
    have hN_lin : ∀ i : Fin n,
        fderiv ℝ f (x, y) (0, EuclideanSpace.single i 1) *
          fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            N p.1 p.2 i b) (x, y) (horizLiftVec N x y a) =
        horizDeriv N (fun p ↦ N p.1 p.2 i b) x y a * velPartial f x y i := fun i ↦ by
      rw [← velPartial_eq_fderiv_inr hf_diff i,
        ← horizDeriv_eq_fderiv_horizLiftVec N (hN i b) a, mul_comm]
    rw [Finset.sum_add_distrib, hB_lin]
    simp only [hN_lin]
    ring
  have hsymm : B (horizLiftVec N x y j) (horizLiftVec N x y k) =
      B (horizLiftVec N x y k) (horizLiftVec N x y j) :=
    (hf.isSymmSndFDerivAt (by simp)).eq _ _
  rw [hexpand j k, hexpand k j, hsymm]
  have hsub : -∑ i : Fin n, horizDeriv N (fun p ↦ N p.1 p.2 i k) x y j * velPartial f x y i -
      (-∑ i : Fin n, horizDeriv N (fun p ↦ N p.1 p.2 i j) x y k * velPartial f x y i) =
      ∑ i : Fin n, lagrangianDTorsion N x y i j k * velPartial f x y i := by
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lagrangianDTorsion_apply, sub_mul]
  linarith [hsub]

/-- Variant of `horizDeriv_comm` taking joint differentiability of `p ↦ fun i m ↦ N p.1 p.2 i m`
in the Pi norm on `Fin n → Fin n → ℝ`. -/
theorem horizDeriv_comm_of_differentiableAt_pi
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hN : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fun i m : Fin n ↦ N p.1 p.2 i m) (x, y))
    (hf : ContDiffAt ℝ 2 f (x, y)) (j k : Fin n) :
    horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 k) x y j -
        horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 j) x y k =
      ∑ i : Fin n, lagrangianDTorsion N x y i j k * velPartial f x y i :=
  horizDeriv_comm (fun i m ↦ (differentiableAt_pi.mp (differentiableAt_pi.mp hN i)) m) hf j k

private theorem horizDeriv_coord_snd
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n) (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    horizDeriv N (fun p ↦ p.2 m) x y k = -N x y m k := by
  have hpos : posPartial (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2 m)
      x y k = 0 := by
    simp [posPartial_apply, FinslerGeometry.partialDeriv_apply]
  have hvel : ∀ r : Fin n,
      velPartial (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2 m) x y r =
        if r = m then 1 else 0 := fun r ↦ by
    rw [velPartial_apply, FinslerGeometry.partialDeriv_apply]
    have hd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ coordCLM m v) (coordCLM m) y :=
      (coordCLM m).hasFDerivAt
    change (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) ↦ coordCLM m v) y)
      (EuclideanSpace.single r 1) = _
    rw [hd.fderiv]
    simp [EuclideanSpace.single, eq_comm]
  rw [horizDeriv_apply, hpos, zero_sub]
  simp only [hvel, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem horizDeriv_neg
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    horizDeriv N (fun p ↦ -g p) x y k = -horizDeriv N g x y k := by
  have hpos : posPartial (fun p ↦ -g p) x y k = -posPartial g x y k := by
    rw [posPartial_apply, posPartial_apply, FinslerGeometry.partialDeriv_apply,
      FinslerGeometry.partialDeriv_apply]
    change fderiv ℝ (-fun z ↦ g (z, y)) x (EuclideanSpace.single k 1) = _
    rw [fderiv_neg, neg_apply]
  have hvel : ∀ r : Fin n, velPartial (fun p ↦ -g p) x y r = -velPartial g x y r := fun r ↦ by
    rw [velPartial_apply, velPartial_apply, FinslerGeometry.partialDeriv_apply,
      FinslerGeometry.partialDeriv_apply]
    change fderiv ℝ (-fun v ↦ g (x, v)) y (EuclideanSpace.single r 1) = _
    rw [fderiv_neg, neg_apply]
  rw [horizDeriv_apply, horizDeriv_apply, hpos]
  simp only [hvel, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Pointwise Frobenius Integrability Characterization.** If `N` is entrywise differentiable at
`(x, y)`, the horizontal commutator `[δ / δx^j, δ / δx^k]` annihilates every function `f` that is
`C²` at `(x, y)` if and only if `lagrangianDTorsion N x y i j k = 0` for all `i : Fin n`. -/
theorem horizDeriv_comm_eq_zero_iff
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hN : ∀ i m : Fin n, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ N p.1 p.2 i m) (x, y))
    (j k : Fin n) :
    (∀ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffAt ℝ 2 f (x, y) →
        horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 k) x y j -
          horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 j) x y k = 0) ↔
      ∀ i : Fin n, lagrangianDTorsion N x y i j k = 0 := by
  constructor
  · intro hcomm i
    let fm : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ coordCLM i p.2
    have hfm : ContDiffAt ℝ 2 fm (x, y) :=
      ((coordCLM i).contDiff.comp contDiff_snd).contDiffAt
    have h0 := hcomm fm hfm
    have hk : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        horizDeriv N fm p.1 p.2 k) = fun p ↦ -N p.1 p.2 i k :=
      funext fun p ↦ horizDeriv_coord_snd N i p.1 p.2 k
    have hj : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        horizDeriv N fm p.1 p.2 j) = fun p ↦ -N p.1 p.2 i j :=
      funext fun p ↦ horizDeriv_coord_snd N i p.1 p.2 j
    rw [hk, hj, horizDeriv_neg, horizDeriv_neg] at h0
    rw [lagrangianDTorsion_apply]
    linarith [h0]
  · intro htor f hf
    rw [horizDeriv_comm hN hf j k]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [htor i, zero_mul]

/-- **Global Frobenius Integrability Theorem.** For an entrywise `C¹` nonlinear connection `N`,
all adapted horizontal Lie brackets `[δ / δx^j, δ / δx^k]` vanish on `C²(ℝⁿ × ℝⁿ)` if and only if
the Cartan `d`-torsion tensor `lagrangianDTorsion N` vanishes identically on `ℝⁿ × ℝⁿ`. -/
theorem forall_horizDeriv_comm_eq_zero_iff
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ i m : Fin n, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ N p.1 p.2 i m)) :
    (∀ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 2 f → ∀ (x y : EuclideanSpace ℝ (Fin n)) (j k : Fin n),
        horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 k) x y j -
          horizDeriv N (fun p ↦ horizDeriv N f p.1 p.2 j) x y k = 0) ↔
      ∀ (x y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n),
        lagrangianDTorsion N x y i j k = 0 := by
  constructor
  · intro hcomm x y i j k
    have h0 := hcomm (fun p ↦ coordCLM i p.2)
      ((coordCLM i).contDiff.comp contDiff_snd) x y j k
    have hk : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        horizDeriv N (fun q ↦ coordCLM i q.2) p.1 p.2 k) = fun p ↦ -N p.1 p.2 i k :=
      funext fun p ↦ horizDeriv_coord_snd N i p.1 p.2 k
    have hj : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        horizDeriv N (fun q ↦ coordCLM i q.2) p.1 p.2 j) = fun p ↦ -N p.1 p.2 i j :=
      funext fun p ↦ horizDeriv_coord_snd N i p.1 p.2 j
    rw [hk, hj, horizDeriv_neg, horizDeriv_neg] at h0
    rw [lagrangianDTorsion_apply]
    linarith [h0]
  · intro htor f hf x y j k
    exact (horizDeriv_comm_eq_zero_iff
      (fun i m ↦ (hN i m).differentiable one_ne_zero (x, y)) j k).mpr
      (fun i ↦ htor x y i j k) f hf.contDiffAt

end HorizontalBracket

/-! ### 4. Homogeneous Bianchi--Maxwell Identity and Strict Upper-Triangular Yang--Mills Energy -/

section BianchiMaxwellAndYangMills

variable {n : ℕ}

/-- **Homogeneous Bianchi--Maxwell Cyclic Identity.** When `X` is `C²` at `x`, the spatial partial
derivatives of `N_X` obey `∂_k (N_X)^i_j + ∂_i (N_X)^j_k + ∂_j (N_X)^k_i = 0` for all `i, j, k`. -/
theorem bianchi_maxwell_lagrangianNonlinearConn_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    FinslerGeometry.partialDeriv
        (fun z ↦ lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z y i j)
        x k +
      FinslerGeometry.partialDeriv
        (fun z ↦ lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z y j k)
        x i +
      FinslerGeometry.partialDeriv
        (fun z ↦ lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z y k i)
        x j = 0 := by
  rw [partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX y i j k,
    partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX y j k i,
    partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX y k i j,
    FinslerGeometry.partialDeriv2_comm hX i k j,
    FinslerGeometry.partialDeriv2_comm hX j i k,
    FinslerGeometry.partialDeriv2_comm hX k j i]
  ring

/-- For any skew-symmetric connection matrix `N x y` (`(N x y)ᵀ = -N x y`), the Yang--Mills energy
equals the sum of squares over strictly upper-triangular index pairs `i < j`. -/
theorem yangMillsEnergy_eq_sum_lt_of_skew
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hskew : (N x y)ᵀ = -N x y) :
    yangMillsEnergy N x y =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (N x y p.1 p.2) ^ 2 := by
  have hentry : ∀ i j : Fin n, N x y j i = -N x y i j := fun i j ↦ by
    have h := congrFun (congrFun hskew i) j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ i : Fin n, N x y i i = 0 := fun i ↦ by linarith [hentry i i]
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hprod : ∑ i : Fin n, ∑ j : Fin n, (N x y i j) ^ 2 =
      ∑ p : Fin n × Fin n, (N x y p.1 p.2) ^ 2 :=
    (Fintype.sum_prod_type fun p : Fin n × Fin n ↦ (N x y p.1 p.2) ^ 2).symm
  have hsplit : ∑ p : Fin n × Fin n, (N x y p.1 p.2) ^ 2 =
      ∑ p ∈ S_lt, (N x y p.1 p.2) ^ 2 + ∑ p ∈ S_gt, (N x y p.1 p.2) ^ 2 := by
    have hnot : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬p.1 < p.2),
        (N x y p.1 p.2) ^ 2 = ∑ p ∈ S_gt, (N x y p.1 p.2) ^ 2 := by
      refine (Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnotgt ↦ ?_)).symm
      · simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.not_gt
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt] at hp hnotgt
        have heq : p.1 = p.2 := le_antisymm (not_lt.mp hnotgt) (not_lt.mp hp)
        rw [heq, hdiag, sq, mul_zero]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have hbij : ∑ p ∈ S_gt, (N x y p.1 p.2) ^ 2 = ∑ p ∈ S_lt, (N x y p.1 p.2) ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun p _ q _ h ↦ ?_)
      (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩) (fun p _ ↦ ?_)
    · simpa [S_gt, S_lt] using hp
    · exact Prod.swap_injective h
    · simpa [S_gt, S_lt] using hp
    · simp only [Prod.fst_swap, Prod.snd_swap, hentry p.2 p.1, neg_sq]
  rw [yangMillsEnergy_eq_sum_sq, hprod, hsplit, hbij]
  ring

/-- Strict upper-triangular Jacobian-curl sum formula for the Yang--Mills energy of
`leastSquaresLagrangian X` in arbitrary dimension `n`. -/
theorem yangMillsEnergy_leastSquaresLagrangian_eq_sum_lt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    yangMillsEnergy
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y =
      (1 / 4 : ℝ) * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (FinslerGeometry.jacobianMatrix X x p.1 p.2 -
          FinslerGeometry.jacobianMatrix X x p.2 p.1) ^ 2 := by
  rw [yangMillsEnergy_eq_sum_lt_of_skew
      (transpose_lagrangianNonlinearConn_leastSquaresLagrangian hX y),
    lagrangianNonlinearConn_leastSquaresLagrangian hX y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

end BianchiMaxwellAndYangMills

end PaperLib.LagrangeHamilton
