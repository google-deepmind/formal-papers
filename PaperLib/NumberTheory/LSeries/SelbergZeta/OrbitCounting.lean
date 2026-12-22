module

public import PaperLib.NumberTheory.SelbergZeta.Defs
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact

/-!
# Hyperbolic Orbit Counting, Centralizers, and Prime Geodesic Summability

This module establishes uniform hyperbolic ball volume bounds, uniform orbit counting for
cocompact torsion-free Fuchsian groups `Γ ≤ PSL(2, ℝ)`, the classification of non-identity
conjugacy classes in `Γ` via primitive closed geodesics and positive multiplicities, and absolute
convergence of the prime geodesic Dirichlet series `∑_P N(P)^{-σ}` for every real `σ > 1`, all
under standard Lean axioms.

## Main results

Inside `namespace PaperLib.NumberTheory.SelbergZeta`:

- `volume_closedBall_le`: `volume (Metric.closedBall z R) ≤ ENNReal.ofReal (6 * Real.exp R)` for
  every `z : ℍ` and `R ≥ 0`.
- `isFundamentalDomain_dirichletDomain_I`, `isCompact_dirichletDomain_I`: the Dirichlet domain
  centered at `I` is a compact measurable fundamental domain for `Γ`.
- `exists_orbit_counting_bound`: uniform exponential bound `#{γ ∈ Γ : d(z, γ • w) ≤ R} ≤ C e^R`.
- `exists_tsum_exp_neg_mul_dist_le`: for every `σ > 1`, the orbital sum
  `∑' γ : Γ, Real.exp (-σ * dist z (γ • w))` is uniformly summable and bounded over `z, w ∈ ℍ`.
- `exists_pos_conj_dilation_of_ne_one`: every non-identity `γ ∈ Γ` is conjugate in `PSL(2, ℝ)` to
  `dilation (translationLength γ)` with `translationLength γ > 0`.
- `exists_unique_primitive_centralizer`: every non-identity `γ ∈ Γ` is a unique positive power
  `γ₀ ^ m` (`m ≥ 1`) of a primitive element `γ₀ ∈ Γ`, and `Subgroup.centralizer {γ} = zpowers γ₀`.
- `conjClassEquivPrimitiveGeodesicNat`: canonical bijection
  `{c : ConjClasses Γ // c ≠ 1} ≃ PrimitiveGeodesic Γ × ℕ`.
- `summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree`:
  `∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ)`.

## References

- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 2, §4.
- P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser (2010), Chapter 9,
  DOI `10.1007/978-0-8176-4992-0`.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, Graduate Studies in Mathematics **53**,
  AMS (2002), Chapter 2, DOI `10.1090/gsm/053`.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric MulAction Set TauCeti TauCeti.Fuchsian TauCeti.UpperHalfPlane
  UpperHalfPlane
open scoped ENNReal MatrixGroups NNReal Pointwise Real

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Hyperbolic Ball Volume Upper Bound -/

private theorem exists_psl_smul_I_eq (z : ℍ) : ∃ g : PSL(2, ℝ), g • UpperHalfPlane.I = z := by
  refine ⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom z.re *
    ((Matrix.SpecialLinearGroup.dilation (Real.log z.im) : SL(2, ℝ)) : PSL(2, ℝ)), ?_⟩
  apply UpperHalfPlane.coe_injective
  rw [mul_smul, UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.upperRightHom_smul,
    UpperHalfPlane.coe_vadd, TauCeti.UpperHalfPlane.coe_dilation_smul,
    Real.exp_log z.im_pos, UpperHalfPlane.coe_I]
  apply Complex.ext <;> simp

/-- Hyperbolic volume of closed balls in `ℍ` is invariant under the center point. -/
theorem volume_closedBall_eq_volume_closedBall_I (z : ℍ) (R : ℝ) :
    (volume : Measure ℍ) (Metric.closedBall z R) =
      (volume : Measure ℍ) (Metric.closedBall UpperHalfPlane.I R) := by
  obtain ⟨g, rfl⟩ := exists_psl_smul_I_eq z
  have hpre : (fun w : ℍ ↦ g • w) ⁻¹' Metric.closedBall (g • UpperHalfPlane.I) R =
      Metric.closedBall UpperHalfPlane.I R := by
    ext w
    simp [Metric.mem_closedBall]
  have hmp : MeasurePreserving (fun w : ℍ ↦ g • w) volume volume :=
    measurePreserving_smul g volume
  rw [← hpre, hmp.measure_preimage (measurableSet_closedBall.nullMeasurableSet)]

/-- Hyperbolic volume of open balls in `ℍ` is invariant under the center point. -/
theorem volume_ball_eq_volume_ball_I (z : ℍ) (R : ℝ) :
    (volume : Measure ℍ) (Metric.ball z R) =
      (volume : Measure ℍ) (Metric.ball UpperHalfPlane.I R) := by
  obtain ⟨g, rfl⟩ := exists_psl_smul_I_eq z
  have hpre : (fun w : ℍ ↦ g • w) ⁻¹' Metric.ball (g • UpperHalfPlane.I) R =
      Metric.ball UpperHalfPlane.I R := by
    ext w
    simp [Metric.mem_ball]
  have hmp : MeasurePreserving (fun w : ℍ ↦ g • w) volume volume :=
    measurePreserving_smul g volume
  rw [← hpre, hmp.measure_preimage (measurableSet_ball.nullMeasurableSet)]

/-- Elementary exponential upper bound on the hyperbolic area of a closed ball in `ℍ`:
`volume (Metric.closedBall z R) ≤ ENNReal.ofReal (6 * Real.exp R)` for every `z : ℍ` and `R ≥ 0`. -/
theorem volume_closedBall_le (z : ℍ) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure ℍ) (Metric.closedBall z R) ≤ ENNReal.ofReal (6 * Real.exp R) := by
  rw [volume_closedBall_eq_volume_closedBall_I]
  set E : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | Real.exp (-R) ≤ p.2 ∧ p.2 ≤ Real.exp R ∧
      |p.1| ≤ Real.sqrt (2 * p.2 * Real.exp R)}
  have hsub : (UpperHalfPlane.coe '' Metric.closedBall UpperHalfPlane.I R) ⊆
      Complex.measurableEquivRealProd ⁻¹' E := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall] at hw
    have hcosh : Real.cosh (dist w UpperHalfPlane.I) ≤ Real.cosh R :=
      Real.cosh_le_cosh.2 (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hR]; exact hw)
    rw [UpperHalfPlane.cosh_dist'] at hcosh
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, mul_one] at hcosh
    have hcosh_le : Real.cosh R ≤ Real.exp R := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (-R) ≤ Real.exp R := Real.exp_le_exp.2 (by linarith)
      linarith
    have hwim : 0 < w.im := w.im_pos
    have hbound : w.re ^ 2 + w.im ^ 2 + 1 ≤ 2 * w.im * Real.cosh R := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * w.im)] at hcosh
      linarith
    have hbound_exp : w.re ^ 2 + w.im ^ 2 + 1 ≤ 2 * w.im * Real.exp R := by
      nlinarith [hwim, hcosh_le]
    have hquad : (w.im - Real.exp (-R)) * (Real.exp R - w.im) ≥ 0 := by
      have hexp_mul : Real.exp (-R) * Real.exp R = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2cosh : 2 * Real.cosh R = Real.exp R + Real.exp (-R) := by
        rw [Real.cosh_eq]; ring
      nlinarith [sq_nonneg w.re, hexp_mul, h2cosh]
    have hy_lo : Real.exp (-R) ≤ w.im := by
      by_contra hlt
      push Not at hlt
      have h1 : w.im < Real.exp R := hlt.trans_le (Real.exp_le_exp.2 (by linarith))
      nlinarith
    have hy_hi : w.im ≤ Real.exp R := by
      by_contra hgt
      push Not at hgt
      have h1 : Real.exp (-R) < w.im := (Real.exp_le_exp.2 (by linarith)).trans_lt hgt
      nlinarith
    have hx_le : |w.re| ≤ Real.sqrt (2 * w.im * Real.exp R) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.im])
    exact ⟨hy_lo, hy_hi, hx_le⟩
  have hE_meas : MeasurableSet E := by
    change MeasurableSet ({p : ℝ × ℝ | Real.exp (-R) ≤ p.2} ∩
      ({p : ℝ × ℝ | p.2 ≤ Real.exp R} ∩
        {p : ℝ × ℝ | |p.1| ≤ Real.sqrt (2 * p.2 * Real.exp R)}))
    refine (measurableSet_le (measurable_const : Measurable fun _ : ℝ × ℝ ↦ Real.exp (-R))
      measurable_snd).inter
      ((measurableSet_le measurable_snd
        (measurable_const : Measurable fun _ : ℝ × ℝ ↦ Real.exp R)).inter ?_)
    exact measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ ↦ |p.1|)
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.sqrt (2 * p.2 * Real.exp R))
  rw [UpperHalfPlane.volume_eq_lintegral]
  calc ∫⁻ w in UpperHalfPlane.coe '' Metric.closedBall UpperHalfPlane.I R,
          (((1 / ‖w.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)
      ≤ ∫⁻ w in Complex.measurableEquivRealProd ⁻¹' E,
          (((1 / ‖w.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := lintegral_mono_set hsub
    _ = ∫⁻ p in E, (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding
          (fun p : ℝ × ℝ ↦ (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) E
    _ = ∫⁻ p : ℝ × ℝ, E.indicator (fun q : ℝ × ℝ ↦ (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) p := by
        rw [lintegral_indicator hE_meas]
    _ = ∫⁻ y : ℝ, ∫⁻ x : ℝ,
          E.indicator (fun q : ℝ × ℝ ↦ (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) (x, y) := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm]
        exact (Measurable.indicator (by fun_prop) hE_meas).aemeasurable
    _ = ∫⁻ y in Icc (Real.exp (-R)) (Real.exp R),
          ENNReal.ofReal (2 * Real.sqrt (2 * Real.exp R) * y ^ (-(3 / 2 : ℝ))) := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Icc (Real.exp (-R)) (Real.exp R)
        · rw [Set.indicator_of_mem hy]
          have hy_pos : 0 < y := (Real.exp_pos (-R)).trans_le hy.1
          set B : ℝ := Real.sqrt (2 * y * Real.exp R)
          have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
          have hind : (fun x : ℝ ↦
              E.indicator (fun q : ℝ × ℝ ↦ (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) (x, y)) =
              (Icc (-B) B).indicator (fun _ ↦ (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
            funext x
            by_cases hx : |x| ≤ B
            · have hxE : (x, y) ∈ E := ⟨hy.1, hy.2, hx⟩
              have hxI : x ∈ Icc (-B) B := abs_le.1 hx
              rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxI]
            · have hxE : (x, y) ∉ E := fun h ↦ hx h.2.2
              have hxI : x ∉ Icc (-B) B := fun h ↦ hx (abs_le.2 h)
              rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxI]
          rw [hind, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
          have hsub_eq : B - (-B) = 2 * B := by ring
          rw [hsub_eq]
          have hcoe : ((((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal (y ^ (-2 : ℝ)) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            congr 1
            rw [Real.rpow_neg hy_pos.le, Real.rpow_two]
            push_cast
            rw [Real.norm_eq_abs, abs_of_pos hy_pos, one_div, inv_pow]
          rw [hcoe, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
          congr 1
          have hB_eq : B = Real.sqrt (2 * Real.exp R) * y ^ (1 / 2 : ℝ) := by
            dsimp only [B]
            rw [show 2 * y * Real.exp R = (2 * Real.exp R) * y by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow y]
          rw [hB_eq, show y ^ (-2 : ℝ) * (2 * (Real.sqrt (2 * Real.exp R) * y ^ (1 / 2 : ℝ))) =
              2 * Real.sqrt (2 * Real.exp R) * (y ^ (-2 : ℝ) * y ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_add hy_pos]
          norm_num
        · rw [Set.indicator_of_notMem hy]
          have hzero : ∀ x : ℝ,
              E.indicator (fun q : ℝ × ℝ ↦ (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) (x, y) = 0 := by
            intro x
            refine Set.indicator_of_notMem (fun h : (x, y) ∈ E ↦ hy ⟨h.1, h.2.1⟩) _
          simp only [hzero, lintegral_zero]
    _ = ENNReal.ofReal (∫ y in Icc (Real.exp (-R)) (Real.exp R),
          2 * Real.sqrt (2 * Real.exp R) * y ^ (-(3 / 2 : ℝ))) := by
        have hcont : ContinuousOn (fun y : ℝ ↦
            2 * Real.sqrt (2 * Real.exp R) * y ^ (-(3 / 2 : ℝ)))
            (Icc (Real.exp (-R)) (Real.exp R)) := by
          refine ContinuousOn.mul continuousOn_const ?_
          intro y hy
          exact (Real.continuousAt_rpow_const y (-(3 / 2 : ℝ))
            (Or.inl ((Real.exp_pos (-R)).trans_le hy.1).ne')).continuousWithinAt
        rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)]
        exact (ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
          have hy_pos : 0 < y := (Real.exp_pos (-R)).trans_le hy.1
          positivity
    _ ≤ ENNReal.ofReal (6 * Real.exp R) := by
        apply ENNReal.ofReal_le_ofReal
        have hle_exp : Real.exp (-R) ≤ Real.exp R := Real.exp_le_exp.2 (by linarith)
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle_exp, intervalIntegral.integral_const_mul]
        have hderiv : ∀ y ∈ Set.uIcc (Real.exp (-R)) (Real.exp R),
            HasDerivAt (fun t : ℝ ↦ -2 * t ^ (-(1 / 2 : ℝ))) (y ^ (-(3 / 2 : ℝ))) y := by
          intro y hy
          rw [Set.uIcc_of_le hle_exp] at hy
          have hy_pos : 0 < y := (Real.exp_pos (-R)).trans_le hy.1
          have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (x := y) (Or.inl hy_pos.ne'))
          convert h1.const_mul (-2 : ℝ) using 1
          ring_nf
        have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(3 / 2 : ℝ))) volume
            (Real.exp (-R)) (Real.exp R) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hle_exp]
          intro y hy
          exact (Real.continuousAt_rpow_const y (-(3 / 2 : ℝ))
            (Or.inl ((Real.exp_pos (-R)).trans_le hy.1).ne')).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have hr1 : (Real.exp (-R)) ^ (-(1 / 2 : ℝ)) = Real.exp (R / 2) := by
          rw [← Real.exp_mul]; congr 1; ring
        have hr2 : (Real.exp R) ^ (-(1 / 2 : ℝ)) = Real.exp (-R / 2) := by
          rw [← Real.exp_mul]; congr 1; ring
        have hsq_exp : Real.sqrt (2 * Real.exp R) = Real.sqrt 2 * Real.exp (R / 2) := by
          rw [Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow (Real.exp R), ← Real.exp_mul]
          congr 2; ring
        rw [hr1, hr2, hsq_exp]
        have hpos_e : 0 < Real.exp (-R / 2) := Real.exp_pos _
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_iff]
          norm_num
        have hexp_mul : Real.exp (R / 2) * Real.exp (R / 2) = Real.exp R := by
          rw [← Real.exp_add]; congr 1; ring
        have hstep : 2 * (Real.sqrt 2 * Real.exp (R / 2)) *
            (-2 * Real.exp (-R / 2) - -2 * Real.exp (R / 2)) ≤
            4 * Real.sqrt 2 * Real.exp R := by
          have h1 : -2 * Real.exp (-R / 2) - -2 * Real.exp (R / 2) ≤ 2 * Real.exp (R / 2) := by
            linarith
          have h2 : 0 ≤ 2 * (Real.sqrt 2 * Real.exp (R / 2)) := by positivity
          calc 2 * (Real.sqrt 2 * Real.exp (R / 2)) *
                  (-2 * Real.exp (-R / 2) - -2 * Real.exp (R / 2))
              ≤ 2 * (Real.sqrt 2 * Real.exp (R / 2)) * (2 * Real.exp (R / 2)) :=
                mul_le_mul_of_nonneg_left h1 h2
            _ = 4 * Real.sqrt 2 * (Real.exp (R / 2) * Real.exp (R / 2)) := by ring
            _ = 4 * Real.sqrt 2 * Real.exp R := by rw [hexp_mul]
        nlinarith [Real.exp_pos R]

/-! ### 2. Compact Dirichlet Fundamental Domain and Uniform Orbit Counting -/

/-- The Dirichlet domain centered at `I` is a measurable fundamental domain for any cocompact
torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`. -/
theorem isFundamentalDomain_dirichletDomain_I (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    IsFundamentalDomain Γ (dirichletDomain Γ UpperHalfPlane.I) := by
  refine Subgroup.isFundamentalDomain_dirichletDomain Γ ?_
  rw [mem_freeLocus, Subgroup.eq_bot_iff_forall]
  intro γ hγ
  exact IsCancelSMul.eq_one_of_smul (hγ : γ • UpperHalfPlane.I = UpperHalfPlane.I)

/-- The Dirichlet domain centered at `I` of a cocompact torsion-free Fuchsian group is compact. -/
theorem isCompact_dirichletDomain_I (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    IsCompact (dirichletDomain Γ UpperHalfPlane.I) :=
  isCompact_dirichletDomain_of_compactSpace UpperHalfPlane.I

/-- **Uniform exponential orbit counting bound.** For every cocompact torsion-free Fuchsian group
`Γ ≤ PSL(2, ℝ)`, there is a constant `C > 0` such that for all `z, w ∈ ℍ` and `R ≥ 0`, the orbit
ball `{γ ∈ Γ | d(z, γ • w) ≤ R}` is finite of cardinality at most `C e^R`. -/
theorem exists_orbit_counting_bound (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    ∃ C > 0, ∀ (z w : ℍ) (R : ℝ), 0 ≤ R →
      ({γ : Γ | dist z (γ • w) ≤ R}).Finite ∧
      (({γ : Γ | dist z (γ • w) ≤ R}).ncard : ℝ) ≤ C * Real.exp R := by
  obtain ⟨δ, hδ, hsyst⟩ := IsCocompactTorsionFree.exists_pos_systole Γ
  have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball UpperHalfPlane.I (δ / 2)) :=
    isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 (half_pos hδ))
  have hvol_lt : volume (Metric.ball UpperHalfPlane.I (δ / 2)) < ⊤ :=
    (isCompact_closedBall UpperHalfPlane.I (δ / 2)).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  set v₀ : ℝ := (volume (Metric.ball UpperHalfPlane.I (δ / 2))).toReal
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  refine ⟨6 * Real.exp (δ / 2) / v₀, by positivity, fun z w R hR ↦ ?_⟩
  set S : Set Γ := {γ : Γ | dist z (γ • w) ≤ R}
  have hS_fin : S.Finite := by
    have hcomp := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
      (isCompact_singleton (x := w)) (isCompact_closedBall z R)
    refine hcomp.subset fun γ hγ ↦ ?_
    refine ⟨γ • w, ⟨w, rfl, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hγ
  refine ⟨hS_fin, ?_⟩
  have hdisj : S.PairwiseDisjoint fun γ : Γ ↦ Metric.ball (γ • w) (δ / 2) := by
    intro γ₁ _ γ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    rw [Metric.mem_ball] at hp₁ hp₂
    have hsep : δ ≤ dist (γ₁ • w) (γ₂ • w) := by
      have hne' : γ₁⁻¹ * γ₂ ≠ 1 := fun h ↦ hne (inv_mul_eq_one.1 h)
      have h1 := hsyst (γ₁⁻¹ * γ₂) hne' w
      rw [mul_smul, ← dist_smul γ₁, smul_inv_smul] at h1
      exact h1
    linarith [dist_triangle_left (γ₁ • w) (γ₂ • w) p]
  have hsub : (⋃ γ ∈ S, Metric.ball (γ • w) (δ / 2)) ⊆ Metric.closedBall z (R + δ / 2) := by
    intro p hp
    simp only [mem_iUnion, Metric.mem_ball] at hp
    obtain ⟨γ, hγ, hpγ⟩ := hp
    rw [Metric.mem_closedBall]
    have htri := dist_triangle p (γ • w) z
    rw [dist_comm (γ • w) z] at htri
    linarith [show dist z (γ • w) ≤ R from hγ]
  have hsum_le : (S.ncard : ℝ≥0∞) * volume (Metric.ball UpperHalfPlane.I (δ / 2)) ≤
      ENNReal.ofReal (6 * Real.exp (R + δ / 2)) := by
    calc (S.ncard : ℝ≥0∞) * volume (Metric.ball UpperHalfPlane.I (δ / 2))
        = ∑ γ ∈ hS_fin.toFinset, volume (Metric.ball (γ • w) (δ / 2)) := by
          simp_rw [volume_ball_eq_volume_ball_I, Finset.sum_const, nsmul_eq_mul,
            Set.ncard_eq_toFinset_card S hS_fin]
      _ = volume (⋃ γ ∈ hS_fin.toFinset, Metric.ball (γ • w) (δ / 2)) := by
          rw [measure_biUnion_finset (by simpa using hdisj) (fun _ _ ↦ measurableSet_ball)]
      _ ≤ volume (Metric.closedBall z (R + δ / 2)) := by
          refine measure_mono fun p hp ↦ hsub ?_
          simpa using hp
      _ ≤ ENNReal.ofReal (6 * Real.exp (R + δ / 2)) :=
          volume_closedBall_le z (by linarith)
  have hreal : (S.ncard : ℝ) * v₀ ≤ 6 * Real.exp (R + δ / 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  rw [Real.exp_add] at hreal
  rw [div_mul_eq_mul_div, le_div_iff₀ hv₀_pos]
  linarith

/-- **Uniform exponential orbital summability.** For every cocompact torsion-free Fuchsian group
`Γ ≤ PSL(2, ℝ)` and every real `σ > 1`, the orbital sum `∑' γ : Γ, Real.exp (-σ * dist z (γ • w))`
is summable and uniformly bounded over all `z, w ∈ ℍ`. -/
theorem exists_tsum_exp_neg_mul_dist_le (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ M > 0, ∀ z w : ℍ,
      Summable (fun γ : Γ ↦ Real.exp (-σ * dist z (γ • w))) ∧
      (∑' γ : Γ, Real.exp (-σ * dist z (γ • w))) ≤ M := by
  obtain ⟨C, hC, hcount⟩ := exists_orbit_counting_bound Γ
  have hr_lt : Real.exp (1 - σ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set M : ℝ := C * Real.exp 1 * (1 - Real.exp (1 - σ))⁻¹
  have hM_pos : 0 < M := by
    have hden : 0 < 1 - Real.exp (1 - σ) := sub_pos.2 hr_lt
    positivity
  refine ⟨M, hM_pos, fun z w ↦ ?_⟩
  have hfin_bound : ∀ t : Finset Γ,
      ∑ γ ∈ t, Real.exp (-σ * dist z (γ • w)) ≤ M := by
    intro t
    by_cases ht : t.Nonempty
    · set N : ℕ := t.sup (fun γ ↦ ⌊dist z (γ • w)⌋₊) + 1
      have hpart : ∀ γ ∈ t, ⌊dist z (γ • w)⌋₊ ∈ Finset.range N := fun γ hγ ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun γ ↦ ⌊dist z (γ • w)⌋₊) hγ))
      calc ∑ γ ∈ t, Real.exp (-σ * dist z (γ • w))
          = ∑ k ∈ Finset.range N,
              ∑ γ ∈ t with ⌊dist z (γ • w)⌋₊ = k, Real.exp (-σ * dist z (γ • w)) := by
            rw [Finset.sum_fiberwise_of_maps_to hpart]
        _ ≤ ∑ k ∈ Finset.range N, (C * Real.exp 1) * (Real.exp (1 - σ)) ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            set tk := t.filter fun γ ↦ ⌊dist z (γ • w)⌋₊ = k
            have hle_term : ∀ γ ∈ tk, Real.exp (-σ * dist z (γ • w)) ≤ Real.exp (-σ * (k : ℝ)) := by
              intro γ hγ
              have hk : ⌊dist z (γ • w)⌋₊ = k := (Finset.mem_filter.1 hγ).2
              have hge : (k : ℝ) ≤ dist z (γ • w) := hk ▸ Nat.floor_le dist_nonneg
              exact Real.exp_le_exp.2 (by nlinarith)
            have hsub_tk : (tk : Set Γ) ⊆ {γ : Γ | dist z (γ • w) ≤ (k : ℝ) + 1} := by
              intro γ hγ
              have hk : ⌊dist z (γ • w)⌋₊ = k := (Finset.mem_filter.1 hγ).2
              have hlt : dist z (γ • w) < (k : ℝ) + 1 := by
                have := Nat.lt_floor_add_one (dist z (γ • w))
                rwa [hk] at this
              exact hlt.le
            have hcard_le : (tk.card : ℝ) ≤ C * Real.exp ((k : ℝ) + 1) := by
              obtain ⟨hfin, hnc⟩ := hcount z w ((k : ℝ) + 1) (by positivity)
              have hle_n : tk.card ≤ ({γ : Γ | dist z (γ • w) ≤ (k : ℝ) + 1}).ncard := by
                rw [← Set.ncard_coe_finset]
                exact Set.ncard_le_ncard hsub_tk hfin
              exact (Nat.cast_le.2 hle_n).trans hnc
            calc ∑ γ ∈ tk, Real.exp (-σ * dist z (γ • w))
                ≤ ∑ _γ ∈ tk, Real.exp (-σ * (k : ℝ)) := Finset.sum_le_sum hle_term
              _ = (tk.card : ℝ) * Real.exp (-σ * (k : ℝ)) := by simp
              _ ≤ (C * Real.exp ((k : ℝ) + 1)) * Real.exp (-σ * (k : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
              _ = (C * Real.exp 1) * (Real.exp (1 - σ)) ^ k := by
                  rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
                  congr 2; ring
        _ ≤ ∑' k : ℕ, (C * Real.exp 1) * (Real.exp (1 - σ)) ^ k := by
            have hs : Summable fun k : ℕ ↦ (C * Real.exp 1) * (Real.exp (1 - σ)) ^ k :=
              (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _
            exact hs.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
        _ = M := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt]
    · rw [Finset.not_nonempty_iff_eq_empty.1 ht, Finset.sum_empty]
      exact hM_pos.le
  have hsum : Summable fun γ : Γ ↦ Real.exp (-σ * dist z (γ • w)) :=
    summable_of_sum_le (fun _ ↦ Real.exp_nonneg _) hfin_bound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_bound⟩

/-! ### 3. Hyperbolic Normal Form, Centralizers, and Conjugacy Class Bijection -/

/-- Every non-identity element of a cocompact torsion-free Fuchsian group `Γ` is conjugate in
`PSL(2, ℝ)` to `dilation (translationLength γ)` with strictly positive translation length. -/
theorem exists_pos_conj_dilation_of_ne_one {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    {γ : Γ} (hγ : γ ≠ 1) :
    ∃ σ : PSL(2, ℝ),
      (γ : PSL(2, ℝ)) =
        σ * ((Matrix.SpecialLinearGroup.dilation (translationLength (γ : PSL(2, ℝ))) :
          SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
  have htr := IsCocompactTorsionFree.two_lt_abs_trace_of_ne_one hγ hA
  obtain ⟨σ, s, hs, hAs⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
  have hgs : (γ : PSL(2, ℝ)) =
      σ * ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := hA.symm.trans hAs
  have hlen : translationLength (γ : PSL(2, ℝ)) = |s| := by
    rw [hgs, translationLength_conj_dilation]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨σ * TauCeti.pslS, ?_⟩
    rw [hlen, abs_of_neg hneg, mul_inv_rev, TauCeti.pslS_inv, hgs]
    have hconj : TauCeti.pslS *
        ((Matrix.SpecialLinearGroup.dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
        TauCeti.pslS =
        ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
      simpa using TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS (-s)
    calc σ * ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹
        = σ * (TauCeti.pslS *
            ((Matrix.SpecialLinearGroup.dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
            TauCeti.pslS) * σ⁻¹ := by rw [hconj]
      _ = σ * TauCeti.pslS *
            ((Matrix.SpecialLinearGroup.dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
            (TauCeti.pslS * σ⁻¹) := by group
  · refine ⟨σ, ?_⟩
    rwa [hlen, abs_of_pos hpos]

/-- The centralizer of a nontrivial dilation `dilation ℓ` (`ℓ ≠ 0`) in `PSL(2, ℝ)` consists solely
of dilations. -/
theorem exists_eq_dilation_of_commute_dilation {ℓ : ℝ} (hℓ : ℓ ≠ 0) {h : PSL(2, ℝ)}
    (hcomm : h * ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) =
      ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * h) :
    ∃ t : ℝ, h = ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
  have hconj : h * ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ =
      ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [hcomm, mul_inv_cancel_right]
  rcases TauCeti.UpperHalfPlane.exists_eq_dilation_or_antidiag_of_conj_dilation hℓ (Or.inl hconj)
    with ⟨t, ht⟩ | ⟨X, hX, h00, h11⟩
  · exact ⟨t, ht⟩
  · exfalso
    have hdet : -(X 0 1 * X 1 0) = 1 := by
      have hd := X.det_coe
      rw [Matrix.det_fin_two, h00, h11, zero_mul, zero_sub] at hd
      exact hd
    have hanti : X * Matrix.SpecialLinearGroup.dilation ℓ * X⁻¹ =
        Matrix.SpecialLinearGroup.dilation (-ℓ) := by
      have hmul : X 0 1 * X 1 0 = -1 := by linarith
      have h1 : ∀ a : ℝ, -(X 0 1 * a * X 1 0) = a := fun a ↦ by linear_combination -a * hmul
      have h2 : ∀ a : ℝ, -(X 1 0 * a * X 0 1) = a := fun a ↦ by linear_combination -a * hmul
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_dilation, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h00, h11, neg_div, h1, h2]
    have hpsl : ((Matrix.SpecialLinearGroup.dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← hanti, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hX, hconj]
    have h2 : ((Matrix.SpecialLinearGroup.dilation (2 * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
      have hmul : ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
        calc ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))
            = ((Matrix.SpecialLinearGroup.dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by rw [hpsl]
          _ = 1 := by
              rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add, neg_add_cancel,
                Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
      have hadd : (Matrix.SpecialLinearGroup.dilation (2 * ℓ) : SL(2, ℝ)) =
          Matrix.SpecialLinearGroup.dilation ℓ * Matrix.SpecialLinearGroup.dilation ℓ := by
        rw [← Matrix.SpecialLinearGroup.dilation_add]; congr 1; ring
      rw [hadd, QuotientGroup.mk_mul, hmul]
    have hd := congrArg (fun g : PSL(2, ℝ) ↦ dist (g • UpperHalfPlane.I) UpperHalfPlane.I) h2
    simp only [UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.dist_dilation_smul_I,
      one_smul, dist_self, abs_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hd
    exact hℓ hd

private theorem dilation_psl_injective :
    Function.Injective fun t : ℝ ↦
      ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
  intro t₁ t₂ h
  have h' : ((Matrix.SpecialLinearGroup.dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ)) =
      ((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)) := h
  have h0 : ((Matrix.SpecialLinearGroup.dilation (t₁ - t₂) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
    have hsub : Matrix.SpecialLinearGroup.dilation (t₁ - t₂) =
        Matrix.SpecialLinearGroup.dilation t₁ * (Matrix.SpecialLinearGroup.dilation t₂)⁻¹ := by
      rw [Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
        sub_eq_add_neg]
    rw [hsub, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h', mul_inv_cancel]
  have hd := congrArg (fun g : PSL(2, ℝ) ↦ dist (g • UpperHalfPlane.I) UpperHalfPlane.I) h0
  simp only [UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.dist_dilation_smul_I,
    one_smul, dist_self, abs_eq_zero, sub_eq_zero] at hd
  exact hd

/-- **Structure of centralizers and primitive roots in cocompact torsion-free Fuchsian groups.**
Every non-identity element `γ ∈ Γ` has a unique primitive root `γ₀ ∈ Γ` and unique positive
exponent `m ≥ 1` with `γ = γ₀ ^ m`; moreover `Subgroup.centralizer {γ} = Subgroup.zpowers γ₀`. -/
theorem exists_unique_primitive_centralizer {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    {γ : Γ} (hγ : γ ≠ 1) :
    ∃ (γ₀ : Γ) (m : ℕ), IsPrimitiveElement Γ γ₀ ∧ 1 ≤ m ∧ γ = γ₀ ^ m ∧
      Subgroup.centralizer ({γ} : Set Γ) = Subgroup.zpowers γ₀ ∧
      ∀ (η : Γ) (k : ℕ), IsPrimitiveElement Γ η → 1 ≤ k → γ = η ^ k → η = γ₀ ∧ k = m := by
  obtain ⟨σ, hσ⟩ := exists_pos_conj_dilation_of_ne_one hγ
  set ℓ : ℝ := translationLength (γ : PSL(2, ℝ))
  have hℓ_pos : 0 < ℓ := translationLength_pos_of_ne_one hγ
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_le_translationLength Γ
  have hcent_dil : ∀ η ∈ Subgroup.centralizer ({γ} : Set Γ),
      ∃! t : ℝ, (η : PSL(2, ℝ)) =
        σ * ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
    intro η hη
    have hcomm : (η : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) * (η : PSL(2, ℝ)) := by
      have h1 := hη γ (mem_singleton γ)
      simpa only [Subgroup.coe_mul] using congrArg Subtype.val h1.symm
    have hcomm' : (σ⁻¹ * (η : PSL(2, ℝ)) * σ) *
        ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) *
        (σ⁻¹ * (η : PSL(2, ℝ)) * σ) := by
      calc (σ⁻¹ * (η : PSL(2, ℝ)) * σ) *
              ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))
          = σ⁻¹ * ((η : PSL(2, ℝ)) *
              (σ * ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)) * σ := by
            group
        _ = σ⁻¹ * ((γ : PSL(2, ℝ)) * (η : PSL(2, ℝ))) * σ := by rw [← hσ, hcomm]
        _ = ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) *
              (σ⁻¹ * (η : PSL(2, ℝ)) * σ) := by rw [hσ]; group
    obtain ⟨t, ht⟩ := exists_eq_dilation_of_commute_dilation hℓ_pos.ne' hcomm'
    refine ⟨t, ?_, fun t' ht' ↦ ?_⟩
    · dsimp only
      rw [← ht]
      group
    · have hEq : ((Matrix.SpecialLinearGroup.dilation t' : SL(2, ℝ)) : PSL(2, ℝ)) =
          ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
        calc ((Matrix.SpecialLinearGroup.dilation t' : SL(2, ℝ)) : PSL(2, ℝ))
            = σ⁻¹ * (η : PSL(2, ℝ)) * σ := by rw [ht']; group
          _ = ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := ht
      exact dilation_psl_injective hEq
  -- The set of positive dilation parameters in the centralizer is bounded below by `δ` and attains
  -- its minimum `ℓ₀` (because its intersection with `(0, ℓ]` is finite).
  set T : Set ℝ := {t : ℝ | 0 < t ∧ t ≤ ℓ ∧
    ∃ η ∈ Subgroup.centralizer ({γ} : Set Γ),
      (η : PSL(2, ℝ)) =
        σ * ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹}
  have hℓ_mem : ℓ ∈ T := ⟨hℓ_pos, le_rfl, γ, Subgroup.mem_centralizer_iff.2 fun _ h ↦ by
    rw [mem_singleton_iff.1 h], hσ⟩
  have hT_fin : T.Finite := by
    obtain ⟨_, _, hfin_ball⟩ := exists_orbit_counting_bound Γ
    have hfin := (hfin_ball (σ • UpperHalfPlane.I) (σ • UpperHalfPlane.I) ℓ hℓ_pos.le).1
    let f : Γ → ℝ := fun η ↦ dist (σ • UpperHalfPlane.I) (η • (σ • UpperHalfPlane.I))
    refine (hfin.image f).subset fun t ht ↦ ?_
    obtain ⟨ht0, htle, η, _, hη⟩ := ht
    refine ⟨η, ?_, ?_⟩
    · change dist (σ • UpperHalfPlane.I) (η • (σ • UpperHalfPlane.I)) ≤ ℓ
      rw [Subgroup.smul_def, hη, dist_comm,
        Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I, abs_of_pos ht0]
      exact htle
    · change dist (σ • UpperHalfPlane.I) (η • (σ • UpperHalfPlane.I)) = t
      rw [Subgroup.smul_def, hη, dist_comm,
        Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I, abs_of_pos ht0]
  obtain ⟨ℓ₀, hℓ₀T_fin, hℓ₀_min_fin⟩ := Finset.exists_min_image hT_fin.toFinset id
    (hT_fin.toFinset_nonempty.2 ⟨ℓ, hℓ_mem⟩)
  have hℓ₀T : ℓ₀ ∈ T := hT_fin.mem_toFinset.1 hℓ₀T_fin
  have hℓ₀_min : ∀ r ∈ T, ℓ₀ ≤ r := fun r hr ↦ hℓ₀_min_fin r (hT_fin.mem_toFinset.2 hr)
  obtain ⟨hℓ₀_pos, hℓ₀_le, γ₀, hγ₀_cent, hγ₀_eq⟩ := hℓ₀T
  have hpow_eq : ∀ k : ℤ, ((γ₀ ^ k : Γ) : PSL(2, ℝ)) =
      σ * ((Matrix.SpecialLinearGroup.dilation ((k : ℝ) * ℓ₀) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
    intro k
    rw [Subgroup.coe_zpow, hγ₀_eq, conj_zpow, ← QuotientGroup.mk_zpow,
      Matrix.SpecialLinearGroup.dilation_zpow]
  have hcent_eq : Subgroup.centralizer ({γ} : Set Γ) = Subgroup.zpowers γ₀ := by
    ext η
    constructor
    · intro hη
      obtain ⟨t, ht, -⟩ := hcent_dil η hη
      set k : ℤ := ⌊t / ℓ₀⌋
      set r : ℝ := t - (k : ℝ) * ℓ₀
      have hr0 : 0 ≤ r := by
        dsimp only [r, k]
        have := Int.floor_le (t / ℓ₀)
        rw [le_div_iff₀ hℓ₀_pos] at this
        linarith
      have hr_lt : r < ℓ₀ := by
        dsimp only [r, k]
        have := Int.lt_floor_add_one (t / ℓ₀)
        rw [div_lt_iff₀ hℓ₀_pos] at this
        linarith
      have hr_zero : r = 0 := by
        by_contra hrne
        have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrne)
        have hrem_cent : η * (γ₀ ^ k)⁻¹ ∈ Subgroup.centralizer ({γ} : Set Γ) :=
          Subgroup.mul_mem _ hη (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hγ₀_cent k))
        have hrem_eq : ((η * (γ₀ ^ k)⁻¹ : Γ) : PSL(2, ℝ)) =
            σ * ((Matrix.SpecialLinearGroup.dilation r : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, ht, hpow_eq k]
          have hinv : (σ * ((Matrix.SpecialLinearGroup.dilation ((k : ℝ) * ℓ₀) : SL(2, ℝ)) :
              PSL(2, ℝ)) * σ⁻¹)⁻¹ =
              σ * ((Matrix.SpecialLinearGroup.dilation (-((k : ℝ) * ℓ₀)) : SL(2, ℝ)) :
              PSL(2, ℝ)) * σ⁻¹ := by
            rw [← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_inv]
            group
          rw [hinv]
          calc σ * ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ *
                (σ * ((Matrix.SpecialLinearGroup.dilation (-((k : ℝ) * ℓ₀)) : SL(2, ℝ)) :
                  PSL(2, ℝ)) * σ⁻¹)
              = σ * (((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ)) *
                  ((Matrix.SpecialLinearGroup.dilation (-((k : ℝ) * ℓ₀)) : SL(2, ℝ)) :
                    PSL(2, ℝ))) * σ⁻¹ := by group
            _ = σ * ((Matrix.SpecialLinearGroup.dilation r : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
                rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
                rfl
        have hrT : r ∈ T := ⟨hr_pos, hr_lt.le.trans hℓ₀_le, η * (γ₀ ^ k)⁻¹, hrem_cent, hrem_eq⟩
        linarith [hℓ₀_min r hrT]
      have ht_eq : t = (k : ℝ) * ℓ₀ := sub_eq_zero.1 hr_zero
      have hη_eq : η = γ₀ ^ k := Subtype.ext <| by
        rw [ht, ht_eq, ← hpow_eq k]
      rw [hη_eq]
      exact Subgroup.mem_zpowers_iff.2 ⟨k, rfl⟩
    · intro hη
      rw [Subgroup.mem_zpowers_iff] at hη
      obtain ⟨k, rfl⟩ := hη
      exact Subgroup.zpow_mem _ hγ₀_cent k
  -- Write `γ = γ₀ ^ m` with `m ≥ 1`.
  have hγ_mem : γ ∈ Subgroup.zpowers γ₀ := by
    rw [← hcent_eq, Subgroup.mem_centralizer_iff]
    intro x hx
    rw [mem_singleton_iff.1 hx]
  obtain ⟨m_int, hm_int⟩ := Subgroup.mem_zpowers_iff.1 hγ_mem
  have hm_eq : (m_int : ℝ) * ℓ₀ = ℓ := by
    have h1 : ((γ₀ ^ m_int : Γ) : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) := congrArg Subtype.val hm_int
    rw [hpow_eq m_int, hσ] at h1
    have h2 : ((Matrix.SpecialLinearGroup.dilation ((m_int : ℝ) * ℓ₀) : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      calc _ = σ⁻¹ * (σ * ((Matrix.SpecialLinearGroup.dilation ((m_int : ℝ) * ℓ₀) : SL(2, ℝ)) :
                  PSL(2, ℝ)) * σ⁻¹) * σ := by group
        _ = σ⁻¹ * (σ * ((Matrix.SpecialLinearGroup.dilation ℓ : SL(2, ℝ)) :
                  PSL(2, ℝ)) * σ⁻¹) * σ := by rw [h1]
        _ = _ := by group
    exact dilation_psl_injective h2
  have hm_pos : 0 < m_int := by
    have : (0 : ℝ) < (m_int : ℝ) := by nlinarith
    exact_mod_cast this
  set m : ℕ := m_int.toNat
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℤ) = m_int := Int.toNat_of_nonneg (by omega)
  have hγ_pow : γ = γ₀ ^ m := by
    rw [← hm_int, ← hm_cast, zpow_natCast]
  have hγ₀_ne : γ₀ ≠ 1 := by
    rintro rfl
    rw [one_pow] at hγ_pow
    exact hγ hγ_pow
  have hγ₀_prim : IsPrimitiveElement Γ γ₀ := by
    refine ⟨hγ₀_ne, fun ζ k hk hζ ↦ ?_⟩
    have hζ_cent : ζ ∈ Subgroup.centralizer ({γ} : Set Γ) := by
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      rw [mem_singleton_iff.1 hx, hγ_pow, ← hζ, ← pow_mul, ← pow_succ', ← pow_succ]
    rw [hcent_eq, Subgroup.mem_zpowers_iff] at hζ_cent
    obtain ⟨r, rfl⟩ := hζ_cent
    have hpow_r : γ₀ ^ (r * (k : ℤ)) = γ₀ ^ (1 : ℤ) := by
      rw [zpow_mul, zpow_natCast, hζ, zpow_one]
    have hval := congrArg Subtype.val hpow_r
    rw [hpow_eq, hpow_eq] at hval
    have hdil : ((Matrix.SpecialLinearGroup.dilation (((r * (k : ℤ) : ℤ) : ℝ) * ℓ₀) : SL(2, ℝ)) :
        PSL(2, ℝ)) =
        ((Matrix.SpecialLinearGroup.dilation (((1 : ℤ) : ℝ) * ℓ₀) : SL(2, ℝ)) : PSL(2, ℝ)) :=
      mul_left_cancel (mul_right_cancel hval)
    have heq_t := dilation_psl_injective hdil
    have heq_int : r * (k : ℤ) = 1 := by
      have : ((r * (k : ℤ) : ℤ) : ℝ) = (1 : ℝ) :=
        mul_right_cancel₀ hℓ₀_pos.ne' (by simpa using heq_t)
      exact_mod_cast this
    have hk_dvd : (k : ℤ) ∣ 1 := ⟨r, by linarith⟩
    have hk1 : k = 1 := Nat.dvd_one.1 (by simpa using Int.natAbs_dvd_natAbs.2 hk_dvd)
    omega
  refine ⟨γ₀, m, hγ₀_prim, hm1, hγ_pow, hcent_eq, fun η k hη_prim hk1 hη_pow ↦ ?_⟩
  have hη_cent : η ∈ Subgroup.centralizer ({γ} : Set Γ) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    rw [mem_singleton_iff.1 hx, hη_pow, ← pow_succ', ← pow_succ]
  rw [hcent_eq, Subgroup.mem_zpowers_iff] at hη_cent
  obtain ⟨r, rfl⟩ := hη_cent
  have hr_eq : (r * (k : ℤ) : ℤ) = (m : ℤ) := by
    have h1 : γ₀ ^ (r * (k : ℤ)) = γ₀ ^ (m : ℤ) := by
      rw [zpow_mul, zpow_natCast, ← hη_pow, hγ_pow, zpow_natCast]
    have hval := congrArg Subtype.val h1
    rw [hpow_eq, hpow_eq] at hval
    have hdil : ((Matrix.SpecialLinearGroup.dilation (((r * (k : ℤ) : ℤ) : ℝ) * ℓ₀) : SL(2, ℝ)) :
        PSL(2, ℝ)) =
        ((Matrix.SpecialLinearGroup.dilation (((m : ℤ) : ℝ) * ℓ₀) : SL(2, ℝ)) : PSL(2, ℝ)) :=
      mul_left_cancel (mul_right_cancel hval)
    have heq_t := dilation_psl_injective hdil
    have : ((r * (k : ℤ) : ℤ) : ℝ) = ((m : ℤ) : ℝ) := mul_right_cancel₀ hℓ₀_pos.ne' heq_t
    exact_mod_cast this
  have hr_pos : 0 < r := by nlinarith
  have hr1 : r = 1 := by
    by_contra hne
    have hr2 : 2 ≤ r.toNat := by omega
    have hrc : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
    exact hη_prim.2 γ₀ r.toNat hr2 (by rw [← zpow_natCast, hrc])
  subst hr1
  have hkm : k = m := by omega
  exact ⟨by simp, hkm⟩

private noncomputable def conjClassToPair {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (c : {c : ConjClasses Γ // c ≠ 1}) : PrimitiveGeodesic Γ × ℕ :=
  let γ : Γ := Classical.choose (ConjClasses.exists_rep c.val)
  have hγ_mk : ConjClasses.mk γ = c.val := Classical.choose_spec (ConjClasses.exists_rep c.val)
  have hγ_ne : γ ≠ 1 := fun h ↦ c.property (by rw [← hγ_mk, h]; rfl)
  let h := exists_unique_primitive_centralizer hγ_ne
  let m : ℕ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  (PrimitiveGeodesic.mkOfElement hspec.1, m - 1)

private noncomputable def conjClassOfPair {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (pk : PrimitiveGeodesic Γ × ℕ) : {c : ConjClasses Γ // c ≠ 1} :=
  let γ₀ : Γ := Classical.choose pk.1.exists_rep
  have hspec := Classical.choose_spec pk.1.exists_rep
  have hprim : IsPrimitiveElement Γ γ₀ := Classical.choose hspec
  have hne : γ₀ ^ (pk.2 + 1) ≠ 1 := by
    intro h1
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ₀ : PSL(2, ℝ))
    have htr := IsCocompactTorsionFree.two_lt_abs_trace_of_ne_one hprim.1 hA
    have hlen := translationLength_pow_of_two_lt_abs_trace hA htr (pk.2 + 1)
    rw [← Subgroup.coe_pow, h1, Subgroup.coe_one, translationLength_one] at hlen
    have hpos := translationLength_pos_of_ne_one hprim.1
    have hkp : (0 : ℝ) < ((pk.2 + 1 : ℕ) : ℝ) := by positivity
    linarith [mul_pos hkp hpos]
  ⟨ConjClasses.mk (γ₀ ^ (pk.2 + 1)), fun h ↦ hne <| by
    have hconj : IsConj (γ₀ ^ (pk.2 + 1)) (1 : Γ) :=
      ConjClasses.mk_eq_mk_iff_isConj.1 h
    exact isConj_one_left.1 hconj⟩

private theorem conjClassOfPair_val {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    {γ₀ : Γ} (hγ₀ : IsPrimitiveElement Γ γ₀) (k : ℕ) :
    (conjClassOfPair (PrimitiveGeodesic.mkOfElement hγ₀, k) : ConjClasses Γ) =
      ConjClasses.mk (γ₀ ^ (k + 1)) := by
  unfold conjClassOfPair
  dsimp only
  set P := PrimitiveGeodesic.mkOfElement hγ₀
  set η := Classical.choose P.exists_rep
  have hη_spec := Classical.choose_spec P.exists_rep
  have hη_eq : P = PrimitiveGeodesic.mkOfElement (Classical.choose hη_spec) :=
    Classical.choose_spec hη_spec
  have hconj : IsConj η γ₀ :=
    ConjClasses.mk_eq_mk_iff_isConj.1 (congrArg Subtype.val hη_eq).symm
  exact ConjClasses.mk_eq_mk_iff_isConj.2 (hconj.pow (k + 1))

private theorem conjClassOfPair_toPair {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (c : {c : ConjClasses Γ // c ≠ 1}) : conjClassOfPair (conjClassToPair c) = c := by
  apply Subtype.ext
  unfold conjClassToPair
  dsimp only
  set γ := Classical.choose (ConjClasses.exists_rep c.val)
  have hγ_mk : ConjClasses.mk γ = c.val := Classical.choose_spec (ConjClasses.exists_rep c.val)
  have hγ_ne : γ ≠ 1 := fun h ↦ c.property (by rw [← hγ_mk, h]; rfl)
  set h := exists_unique_primitive_centralizer hγ_ne
  set γ₀ := Classical.choose h
  set m := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  rw [conjClassOfPair_val hspec.1 (m - 1), Nat.sub_add_cancel hspec.2.1, ← hspec.2.2.1, hγ_mk]

private theorem conjClassToPair_ofPair {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (pk : PrimitiveGeodesic Γ × ℕ) : conjClassToPair (conjClassOfPair pk) = pk := by
  rcases pk with ⟨P, k⟩
  obtain ⟨γ₀, hprim, rfl⟩ := P.exists_rep
  have hc_val : (conjClassOfPair (PrimitiveGeodesic.mkOfElement hprim, k) : ConjClasses Γ) =
      ConjClasses.mk (γ₀ ^ (k + 1)) := conjClassOfPair_val hprim k
  set c := conjClassOfPair (PrimitiveGeodesic.mkOfElement hprim, k)
  unfold conjClassToPair
  dsimp only
  set γ := Classical.choose (ConjClasses.exists_rep c.val)
  have hγ_mk : ConjClasses.mk γ = c.val := Classical.choose_spec (ConjClasses.exists_rep c.val)
  have hγ_ne : γ ≠ 1 := fun h ↦ c.property (by rw [← hγ_mk, h]; rfl)
  set h := exists_unique_primitive_centralizer hγ_ne
  set γ₁ := Classical.choose h
  set m := Classical.choose (Classical.choose_spec h)
  have hspec1 := Classical.choose_spec (Classical.choose_spec h)
  have hmk_eq : ConjClasses.mk γ = ConjClasses.mk (γ₀ ^ (k + 1)) := hγ_mk.trans hc_val
  obtain ⟨u, hu⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hmk_eq.symm)
  have hγ_eq : γ = (u * γ₀ * u⁻¹) ^ (k + 1) := by
    rw [conj_pow, hu]
  have hprim_u : IsPrimitiveElement Γ (u * γ₀ * u⁻¹) :=
    (isPrimitiveElement_conj u γ₀).2 hprim
  obtain ⟨h1, h2⟩ := hspec1.2.2.2.2 (u * γ₀ * u⁻¹) (k + 1) hprim_u (Nat.succ_pos k) hγ_eq
  have h1' : u * γ₀ * u⁻¹ = γ₁ := h1
  apply Prod.ext
  · apply Subtype.ext
    change ConjClasses.mk γ₁ = ConjClasses.mk γ₀
    rw [← h1']
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨u⁻¹, by group⟩)
  · omega

/-- **Canonical bijection between non-identity conjugacy classes and `(PrimitiveGeodesic Γ) × ℕ`.**
The pair `(P, k)` corresponds to the conjugacy class of `γ₀ ^ (k + 1)` where `γ₀` represents `P`. -/
noncomputable def conjClassEquivPrimitiveGeodesicNat (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    {c : ConjClasses Γ // c ≠ 1} ≃ PrimitiveGeodesic Γ × ℕ where
  toFun := conjClassToPair
  invFun := conjClassOfPair
  left_inv := conjClassOfPair_toPair
  right_inv := conjClassToPair_ofPair

/-- Representative identity for `conjClassEquivPrimitiveGeodesicNat`: the inverse map sends
`(PrimitiveGeodesic.mkOfElement hγ₀, k)` to the conjugacy class of `γ₀ ^ (k + 1)`. -/
theorem conjClassEquivPrimitiveGeodesicNat_symm_mkOfElement {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {γ₀ : Γ} (hγ₀ : IsPrimitiveElement Γ γ₀) (k : ℕ) :
    ((conjClassEquivPrimitiveGeodesicNat Γ).symm
      (PrimitiveGeodesic.mkOfElement hγ₀, k) : ConjClasses Γ) =
      ConjClasses.mk (γ₀ ^ (k + 1)) :=
  conjClassOfPair_val hγ₀ k

/-! ### 4. Prime Geodesic Dirichlet Series Convergence -/

/-- **Prime geodesic convergence for cocompact torsion-free Fuchsian groups.** For every real
`σ > 1`, the sum `∑_P N(P)^{-σ}` over primitive closed geodesics converges. -/
theorem summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree
    (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] {σ : ℝ} (hσ : 1 < σ) :
    Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ) := by
  have hcomp := isCompact_dirichletDomain_I Γ
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall UpperHalfPlane.I
  have hcov : ∀ z : ℍ, ∃ h : Γ, dist (h • z) UpperHalfPlane.I ≤ R₀ := by
    intro z
    have hmem : z ∈ ⋃ g : Γ, g • dirichletDomain Γ UpperHalfPlane.I := by
      rw [iUnion_smul_dirichletDomain]
      exact mem_univ z
    rw [mem_iUnion] at hmem
    obtain ⟨g, x, hx, hgx⟩ := hmem
    refine ⟨g⁻¹, ?_⟩
    rw [← hgx, inv_smul_smul]
    exact Metric.mem_closedBall.1 (hR₀ hx)
  -- Map each primitive geodesic `P` injectively to a representative `η ∈ Γ` whose axis passes
  -- within distance `R₀` of `I`.
  let rep : PrimitiveGeodesic Γ → Γ := fun P ↦
    let γ : Γ := Classical.choose P.exists_rep
    have hγ_spec := Classical.choose_spec P.exists_rep
    have hγ_prim : IsPrimitiveElement Γ γ := Classical.choose hγ_spec
    let σ_g : PSL(2, ℝ) := Classical.choose (exists_pos_conj_dilation_of_ne_one hγ_prim.1)
    let h : Γ := Classical.choose (hcov (σ_g • UpperHalfPlane.I))
    h * γ * h⁻¹
  have hrep_inj : Function.Injective rep := by
    intro P₁ P₂ heq
    have hmem : ∀ P : PrimitiveGeodesic Γ, ConjClasses.mk (rep P) = P.val := by
      intro P
      dsimp only [rep]
      set γ := Classical.choose P.exists_rep
      have hγ_spec := Classical.choose_spec P.exists_rep
      have hγ_prim : IsPrimitiveElement Γ γ := Classical.choose hγ_spec
      have hP_eq : P = PrimitiveGeodesic.mkOfElement hγ_prim := Classical.choose_spec hγ_spec
      set σ_g := Classical.choose (exists_pos_conj_dilation_of_ne_one hγ_prim.1)
      set h := Classical.choose (hcov (σ_g • UpperHalfPlane.I))
      have h1 : ConjClasses.mk (h * γ * h⁻¹) = ConjClasses.mk γ :=
        ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨h⁻¹, by group⟩)
      rw [h1, hP_eq]
      rfl
    exact Subtype.ext ((hmem P₁).symm.trans (congrArg ConjClasses.mk heq |>.trans (hmem P₂)))
  have hdist_le : ∀ P : PrimitiveGeodesic Γ,
      dist UpperHalfPlane.I (rep P • UpperHalfPlane.I) ≤ P.length + 2 * R₀ := by
    intro P
    dsimp only [rep]
    set γ := Classical.choose P.exists_rep
    have hγ_spec := Classical.choose_spec P.exists_rep
    have hγ_prim : IsPrimitiveElement Γ γ := Classical.choose hγ_spec
    have hP_eq : P = PrimitiveGeodesic.mkOfElement hγ_prim := Classical.choose_spec hγ_spec
    set σ_g := Classical.choose (exists_pos_conj_dilation_of_ne_one hγ_prim.1)
    have hσ_eq := Classical.choose_spec (exists_pos_conj_dilation_of_ne_one hγ_prim.1)
    set h := Classical.choose (hcov (σ_g • UpperHalfPlane.I))
    have hh_dist : dist (h • (σ_g • UpperHalfPlane.I)) UpperHalfPlane.I ≤ R₀ :=
      Classical.choose_spec (hcov (σ_g • UpperHalfPlane.I))
    set p : ℍ := h • (σ_g • UpperHalfPlane.I)
    have hmove : dist p ((h * γ * h⁻¹) • p) = P.length := by
      dsimp only [p]
      rw [mul_smul, mul_smul, inv_smul_smul, dist_smul, Subgroup.smul_def, hσ_eq, dist_comm,
        Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I,
        abs_of_pos (translationLength_pos_of_ne_one hγ_prim.1), hP_eq,
        PrimitiveGeodesic.length_mkOfElement]
    have h1 : dist UpperHalfPlane.I p ≤ R₀ := by rwa [dist_comm]
    have h2 : dist ((h * γ * h⁻¹) • p) ((h * γ * h⁻¹) • UpperHalfPlane.I) ≤ R₀ := by
      rw [dist_smul]
      exact hh_dist
    have htri1 := dist_triangle UpperHalfPlane.I p ((h * γ * h⁻¹) • UpperHalfPlane.I)
    have htri2 := dist_triangle p ((h * γ * h⁻¹) • p) ((h * γ * h⁻¹) • UpperHalfPlane.I)
    linarith
  obtain ⟨_, _, horb⟩ := exists_tsum_exp_neg_mul_dist_le Γ hσ
  have hsum_Γ : Summable fun γ : Γ ↦ Real.exp (-σ * dist UpperHalfPlane.I (γ • UpperHalfPlane.I)) :=
    (horb UpperHalfPlane.I UpperHalfPlane.I).1
  have hsum_rep : Summable fun P : PrimitiveGeodesic Γ ↦
      Real.exp (2 * σ * R₀) *
        Real.exp (-σ * dist UpperHalfPlane.I (rep P • UpperHalfPlane.I)) :=
    (hsum_Γ.comp_injective hrep_inj).mul_left _
  refine hsum_rep.of_nonneg_of_le (fun P ↦ Real.rpow_nonneg P.norm_pos.le _) fun P ↦ ?_
  rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [hdist_le P])

end PaperLib.NumberTheory.SelbergZeta
