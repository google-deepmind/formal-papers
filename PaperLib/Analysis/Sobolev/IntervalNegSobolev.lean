module

public import PaperLib.Analysis.Sobolev.IntervalFlatNorm
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Negative Sobolev Norm, Compact Embedding, and Measure Convergence

Develops the negative Sobolev norm `negSobolevNormIoo` (dual to `W^{1,q'}_0(a, b)` for `1 < q ≤ ∞`)
on signed Radon measures over `(a, b) ⊂ ℝ` (`a < b`), elementary `L^r` and `BV`-derivative bounds,
the compact embedding `L²(a, b) ↪ W^{-1,q}(a, b)` for `1 < q < ∞`, the convergence relations
linking `W^{-1,q}`, flat-norm, and weak-* convergence in `M(a, b)` together with definiteness,
total-variation lower semicontinuity, and weak-* sequential compactness, and shifted Dirac
witnesses on `(0, 1)`.

## Main declarations

- **Negative Sobolev norm & compact embedding**: `MeasureTheory.intervalRepBoundConst`,
  `MeasureTheory.intervalRepBoundConst_nonneg`, `MeasureTheory.signedMeasureToW1p0Dual`,
  `MeasureTheory.negSobolevNormIoo`, `MeasureTheory.negSobolevNormIoo_bddAbove`,
  `MeasureTheory.negSobolevNormIoo_eq_opNorm`, `MeasureTheory.negSobolevNormIoo_nonneg`,
  `MeasureTheory.negSobolevNormIoo_zero`, `MeasureTheory.negSobolevNormIoo_neg`,
  `MeasureTheory.negSobolevNormIoo_smul`, `MeasureTheory.negSobolevNormIoo_add_le`,
  `MeasureTheory.negSobolevNormIoo_sub_le`,
  `MeasureTheory.negSobolevNormIoo_le_const_mul_radonNorm`,
  `MeasureTheory.negSobolevNormIoo_bvDeriv_le_eLpNorm`,
  `MeasureTheory.negSobolevNormIoo_withDensityᵥ_le_eLpNorm`,
  `MeasureTheory.tendsto_negSobolevNormIoo_of_tendsto_weak_L2`,
  `MeasureTheory.tendsto_negSobolevNormIoo_of_tendsto_toWeakSpace_L2`.
- **Weak-* & measure convergence**: `MeasureTheory.TendstoWeakStarIoo`,
  `MeasureTheory.flatNormIoo_le_const_mul_negSobolevNormIoo`,
  `MeasureTheory.negSobolevNormIoo_eq_zero_iff`,
  `MeasureTheory.tendsto_flatNormIoo_of_tendsto_negSobolevNormIoo`,
  `MeasureTheory.tendsto_flatNormIoo_of_tendstoWeakStarIoo`,
  `MeasureTheory.tendstoWeakStarIoo_of_tendsto_flatNormIoo`,
  `MeasureTheory.radonNorm_le_liminf_of_tendstoWeakStarIoo`,
  `MeasureTheory.exists_subseq_tendstoWeakStarIoo_of_radonNorm_le`.
- **Witnesses**: `MeasureTheory.shiftedPoint_mem_Ioo`, `MeasureTheory.midPoint_mem_Ioo`,
  `MeasureTheory.shiftedDiracIoo`, `MeasureTheory.midDiracIoo`,
  `MeasureTheory.radonNorm_shiftedDiracIoo`, `MeasureTheory.radonNorm_midDiracIoo`,
  `MeasureTheory.flatNormIoo_shiftedDiracIoo_sub_mid_le`,
  `MeasureTheory.tendsto_flatNormIoo_shiftedDiracIoo`,
  `MeasureTheory.tendstoWeakStarIoo_shiftedDiracIoo`,
  `MeasureTheory.radonNorm_shiftedDiracIoo_sub_mid`.

## References

* Veronika Auer-Volkmann, Lisa Beck, Bernd Schmidt, *Eigendamage: an Eigendeformation model for
  the variational approximation of cohesive fracture -- a one-dimensional case study*,
  arXiv:2106.06470 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal InnerProductSpace NNReal
open scoped Topology ZeroAtInfty

namespace MeasureTheory

attribute [local instance] W1p0.instNormedAddCommGroup

/-! ### 1. Negative Sobolev norm `W^{-1,q}(a, b)` and compact embedding `L² ↪ W^{-1,q}` -/

section NegSobolev
variable {a b : ℝ}

/-- Explicit constant controlling `W^{1,q'}(a, b) ↪ C([a, b])`. -/
def intervalRepBoundConst (a b : ℝ) (q' : ℝ≥0∞) : ℝ :=
  ((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / q'.toReal)).toReal

/-- Nonnegativity of `intervalRepBoundConst a b q'` for `a < b`. -/
theorem intervalRepBoundConst_nonneg (hab : a < b) (q' : ℝ≥0∞) :
    0 ≤ intervalRepBoundConst a b q' :=
  mul_nonneg (by linarith [inv_pos.mpr (sub_pos.mpr hab)]) ENNReal.toReal_nonneg

private lemma integrable_intervalRepresentativeL (hab : a < b) {q' : ℝ≥0∞} [Fact (1 ≤ q')]
    (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q') {ρ : Measure (Set.Ioo a b)} [IsFiniteMeasure ρ] :
    Integrable
      (fun x : Set.Ioo a b ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x.val)) ρ :=
  integrable_of_continuousOn_bounded
    ((W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
    (M := ‖W1p.intervalRepresentativeL hab u‖) fun x _ ↦ by
      simpa [Real.norm_eq_abs] using
        (W1p.intervalRepresentativeL hab u).norm_coe_le_norm (projIcc a b hab.le x)

private lemma abs_signedIntegralIoo_intervalRepresentativeL_le (hab : a < b) {q' : ℝ≥0∞}
    [Fact (1 ≤ q')] (μ : SignedMeasure (Set.Ioo a b))
    (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q') :
    |signedIntegralIoo μ (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x))| ≤
      μ.radonNorm * intervalRepBoundConst a b q' * ‖u‖ :=
  (abs_signedIntegralIoo_le_radonNorm_mul μ fun x _ ↦ by
      simpa [Real.norm_eq_abs] using
        (W1p.intervalRepresentativeL hab u).norm_coe_le_norm (projIcc a b hab.le x)).trans <|
    (mul_le_mul_of_nonneg_left (W1p.norm_intervalRepresentativeL_le hab u)
      μ.radonNorm_nonneg).trans_eq (mul_assoc _ _ _).symm

/-- Continuous linear functional on `W^{1,q'}_0(a, b)` induced by a signed Radon measure `μ`. -/
def signedMeasureToW1p0Dual (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) : StrongDual ℝ (W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q') :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        signedIntegralIoo μ (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x))
      map_add' := fun φ ψ ↦ by
        have hadd : (fun x ↦ W1p.intervalRepresentativeL hab (φ + ψ).val (projIcc a b hab.le x)) =
            (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x)) +
              (fun x ↦ W1p.intervalRepresentativeL hab ψ.val (projIcc a b hab.le x)) := by
          ext x; change W1p.intervalRepresentativeL hab (φ.val + ψ.val) (projIcc a b hab.le x) = _
          rw [map_add, add_apply, Pi.add_apply]
        rw [hadd, signedIntegralIoo_add μ (integrable_intervalRepresentativeL hab φ.val)
          (integrable_intervalRepresentativeL hab ψ.val)]
      map_smul' := fun c φ ↦ by
        have hsmul : (fun x ↦ W1p.intervalRepresentativeL hab (c • φ).val (projIcc a b hab.le x)) =
            c • (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x)) := by
          ext x; change W1p.intervalRepresentativeL hab (c • φ.val) (projIcc a b hab.le x) = _
          rw [map_smul, smul_apply, Pi.smul_apply]
        rw [hsmul, signedIntegralIoo_smul, RingHom.id_apply, smul_eq_mul] }
    (μ.radonNorm * intervalRepBoundConst a b q') fun φ ↦ by
      rw [Real.norm_eq_abs]; exact abs_signedIntegralIoo_intervalRepresentativeL_le hab μ φ.val

@[simp↓] theorem signedMeasureToW1p0Dual_apply (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) (φ : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q') :
    signedMeasureToW1p0Dual hab q' μ φ =
      signedIntegralIoo μ (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x)) :=
  rfl

/-- The **negative Sobolev norm** `‖μ‖_{W^{-1,q}(a, b)}` of `μ`, dual to `W^{1,q'}_0(a, b)`. -/
def negSobolevNormIoo (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) : ℝ :=
  sSup {r : ℝ | ∃ φ : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q',
    ‖(φ : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q')‖ ≤ 1 ∧
    r = |signedIntegralIoo μ (fun x ↦ W1p.intervalRepresentativeL hab φ.val
        (projIcc a b hab.le x))|}

/-- Unfolding identity for `MeasureTheory.negSobolevNormIoo`. -/
theorem negSobolevNormIoo_def (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) : negSobolevNormIoo hab q' μ =
    sSup {r : ℝ | ∃ φ : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q',
      ‖(φ : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q')‖ ≤ 1 ∧ r = |signedIntegralIoo μ
        (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x))|} := rfl

private lemma negSobolevNormIoo_nonempty (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) : {r : ℝ | ∃ φ : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q',
      ‖(φ : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q')‖ ≤ 1 ∧ r = |signedIntegralIoo μ
        (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x))|}.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- Boundedness above of the defining set of `negSobolevNormIoo`. -/
theorem negSobolevNormIoo_bddAbove (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) :
    BddAbove {r : ℝ | ∃ φ : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q',
      ‖(φ : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q')‖ ≤ 1 ∧ r = |signedIntegralIoo μ
        (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x))|} := by
  refine ⟨‖signedMeasureToW1p0Dual hab q' μ‖, ?_⟩; rintro _ ⟨φ, hφ, rfl⟩
  exact ((Real.norm_eq_abs _).symm.trans_le ((signedMeasureToW1p0Dual hab q' μ).le_opNorm φ)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hφ)

/-- `negSobolevNormIoo hab q' μ` equals `‖signedMeasureToW1p0Dual hab q' μ‖`. -/
theorem negSobolevNormIoo_eq_opNorm (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) :
    negSobolevNormIoo hab q' μ = ‖signedMeasureToW1p0Dual hab q' μ‖ := by
  refine le_antisymm (csSup_le (negSobolevNormIoo_nonempty hab q' μ) ?_) ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ((Real.norm_eq_abs _).symm.trans_le
      ((signedMeasureToW1p0Dual hab q' μ).le_opNorm φ)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hφ)
  · refine ContinuousLinearMap.opNorm_le_bound _
      (le_csSup (negSobolevNormIoo_bddAbove hab q' μ) ⟨0, by simp, by simp⟩) fun φ ↦ ?_
    by_cases hφ0 : ‖φ‖ = 0
    · simp [norm_eq_zero.mp hφ0]
    · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
      let ψ : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q' := ‖φ‖⁻¹ • φ
      have hψ1 : ‖(ψ : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q')‖ ≤ 1 := by
        change ‖ψ‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hφ0]
      have hle : |signedMeasureToW1p0Dual hab q' μ ψ| ≤ negSobolevNormIoo hab q' μ :=
        le_csSup (negSobolevNormIoo_bddAbove hab q' μ) ⟨ψ, hψ1, rfl⟩
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_le_iff₀ hpos] at hle
      simpa [Real.norm_eq_abs, mul_comm] using hle

/-- Nonnegativity of `negSobolevNormIoo`. -/
theorem negSobolevNormIoo_nonneg (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) : 0 ≤ negSobolevNormIoo hab q' μ := by
  rw [negSobolevNormIoo_eq_opNorm]; exact norm_nonneg _

/-- Total-variation bound on `negSobolevNormIoo hab q' μ`. -/
theorem negSobolevNormIoo_le_const_mul_radonNorm (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) :
    negSobolevNormIoo hab q' μ ≤ intervalRepBoundConst a b q' * μ.radonNorm := by
  rw [negSobolevNormIoo_eq_opNorm, mul_comm]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg μ.radonNorm_nonneg (intervalRepBoundConst_nonneg hab q')) _

private lemma signedMeasureToW1p0Dual_zero (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')] :
    signedMeasureToW1p0Dual hab q' 0 = 0 := by
  ext φ; rw [signedMeasureToW1p0Dual_apply, zero_apply, signedIntegralIoo_zero_measure]

private lemma signedMeasureToW1p0Dual_neg (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) :
    signedMeasureToW1p0Dual hab q' (-μ) = -signedMeasureToW1p0Dual hab q' μ := by
  ext φ; rw [signedMeasureToW1p0Dual_apply, neg_apply, signedMeasureToW1p0Dual_apply,
    signedIntegralIoo_measure_neg]

private lemma signedMeasureToW1p0Dual_smul (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (c : ℝ) (μ : SignedMeasure (Set.Ioo a b)) :
    signedMeasureToW1p0Dual hab q' (c • μ) = c • signedMeasureToW1p0Dual hab q' μ := by
  ext φ; simp only [signedMeasureToW1p0Dual_apply, smul_apply, smul_eq_mul]
  exact signedIntegralIoo_measure_smul c (integrable_intervalRepresentativeL hab φ.val)

private lemma signedMeasureToW1p0Dual_add (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ ν : SignedMeasure (Set.Ioo a b)) :
    signedMeasureToW1p0Dual hab q' (μ + ν) =
      signedMeasureToW1p0Dual hab q' μ + signedMeasureToW1p0Dual hab q' ν := by
  ext φ; simp only [signedMeasureToW1p0Dual_apply, add_apply]
  exact signedIntegralIoo_measure_add (integrable_intervalRepresentativeL hab φ.val)
    (integrable_intervalRepresentativeL hab φ.val)

@[simp] theorem negSobolevNormIoo_zero (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')] :
    negSobolevNormIoo hab q' 0 = 0 := by
  rw [negSobolevNormIoo_eq_opNorm, signedMeasureToW1p0Dual_zero, norm_zero]

@[simp] theorem negSobolevNormIoo_neg (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ : SignedMeasure (Set.Ioo a b)) :
    negSobolevNormIoo hab q' (-μ) = negSobolevNormIoo hab q' μ := by
  rw [negSobolevNormIoo_eq_opNorm, signedMeasureToW1p0Dual_neg, norm_neg,
    ← negSobolevNormIoo_eq_opNorm]

@[simp] theorem negSobolevNormIoo_smul (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (c : ℝ) (μ : SignedMeasure (Set.Ioo a b)) :
    negSobolevNormIoo hab q' (c • μ) = |c| * negSobolevNormIoo hab q' μ := by
  rw [negSobolevNormIoo_eq_opNorm, signedMeasureToW1p0Dual_smul, norm_smul, Real.norm_eq_abs,
    ← negSobolevNormIoo_eq_opNorm]

/-- Triangle inequality for `negSobolevNormIoo`. -/
theorem negSobolevNormIoo_add_le (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ ν : SignedMeasure (Set.Ioo a b)) :
    negSobolevNormIoo hab q' (μ + ν) ≤ negSobolevNormIoo hab q' μ + negSobolevNormIoo hab q' ν := by
  simpa [negSobolevNormIoo_eq_opNorm, signedMeasureToW1p0Dual_add] using
    norm_add_le (signedMeasureToW1p0Dual hab q' μ) (signedMeasureToW1p0Dual hab q' ν)

/-- Subtractive triangle inequality for `negSobolevNormIoo`. -/
theorem negSobolevNormIoo_sub_le (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    (μ ν : SignedMeasure (Set.Ioo a b)) :
    negSobolevNormIoo hab q' (μ - ν) ≤ negSobolevNormIoo hab q' μ + negSobolevNormIoo hab q' ν := by
  rw [sub_eq_add_neg]; simpa using negSobolevNormIoo_add_le hab q' μ (-ν)

/-- Scalar Hölder bound `|∫ f * g ∂ν| ≤ (eLpNorm f p ν).toReal * (eLpNorm g q ν).toReal`. -/
private lemma abs_integral_mul_le_eLpNorm {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {f g : α → ℝ} (hf : MemLp f p ν) (hg : MemLp g q ν) :
    |∫ x, f x * g x ∂ν| ≤ (eLpNorm f p ν).toReal * (eLpNorm g q ν).toReal := by
  have hmul : ∫⁻ x, ‖f x * g x‖ₑ ∂ν ≤ eLpNorm f p ν * eLpNorm g q ν := by
    have h1 := eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    change eLpNorm (fun x ↦ f x * g x) 1 ν = ∫⁻ x, ‖f x * g x‖ₑ ∂ν at h1
    rw [← h1]
    have h := MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := 1)
      (ContinuousLinearMap.mul ℝ ℝ) hf.aestronglyMeasurable hg.aestronglyMeasurable
    have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by simp
    exact h.trans ((by gcongr : _ ≤ 1 * eLpNorm f p ν * eLpNorm g q ν).trans_eq (by rw [one_mul]))
  have hne : eLpNorm f p ν * eLpNorm g q ν ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  calc |∫ x, f x * g x ∂ν|
      = (‖∫ x, f x * g x ∂ν‖ₑ).toReal := by
          rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ ≤ (∫⁻ x, ‖f x * g x‖ₑ ∂ν).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top hne hmul) (eNorm_integral_le_lintegral_eNorm _)
    _ ≤ (eLpNorm f p ν * eLpNorm g q ν).toReal := ENNReal.toReal_mono hne hmul
    _ = (eLpNorm f p ν).toReal * (eLpNorm g q ν).toReal := ENNReal.toReal_mul

/-- Trivial `W^{-1,q}` estimate for `Dv`: if `v ∈ BV(a, b) ∩ L^q(a, b)`, then
`‖Dv‖_{W^{-1,q}(a, b)} ≤ ‖v‖_{L^q(a, b)}`. -/
theorem negSobolevNormIoo_bvDeriv_le_eLpNorm (hab : a < b) {q q' : ℝ≥0∞}
    [Fact (1 ≤ q')] [q.HolderConjugate q'] {v : ℝ → ℝ}
    (hv_bv : MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v)
    (hv_lq : MemLp v q (volume.restrict (Set.Ioo a b))) :
    negSobolevNormIoo hab q'
        ((variationMeasure volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v).withDensityᵥ
          (polarDensity volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v)) ≤
      (eLpNorm v q (volume.restrict (Set.Ioo a b))).toReal := by
  let Ω : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let μ : SignedMeasure (Set.Ioo a b) :=
    (variationMeasure volume Ω v).withDensityᵥ (polarDensity volume Ω v)
  have : q'.HolderConjugate q := ENNReal.HolderConjugate.symm
  have hv_lq' : MemLp v q (volume.restrict Ω) := hv_lq
  have hholder (u : W1p volume Ω q') :
      |∫ x in Ω, W1p.gradient u x * v x| ≤ (eLpNorm v q (volume.restrict Ω)).toReal * ‖u‖ := by
    calc |∫ x in Ω, W1p.gradient u x * v x|
        ≤ ‖W1p.gradient u‖ * (eLpNorm v q (volume.restrict Ω)).toReal := by
          rw [Lp.norm_def]; exact abs_integral_mul_le_eLpNorm (Lp.memLp (W1p.gradient u)) hv_lq'
      _ ≤ ‖u‖ * (eLpNorm v q (volume.restrict Ω)).toReal :=
          mul_le_mul_of_nonneg_right (W1p.norm_gradient_le u) ENNReal.toReal_nonneg
      _ = (eLpNorm v q (volume.restrict Ω)).toReal * ‖u‖ := mul_comm _ _
  let L₁ : W1p volume Ω q' →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦
          signedIntegralIoo μ (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x))
        map_add' := fun u₁ u₂ ↦ by
          have hadd : (fun x ↦ W1p.intervalRepresentativeL hab (u₁ + u₂) (projIcc a b hab.le x)) =
              (fun x ↦ W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le x)) +
                (fun x ↦ W1p.intervalRepresentativeL hab u₂ (projIcc a b hab.le x)) := by
            ext x; simp [map_add]
          rw [hadd, signedIntegralIoo_add μ (integrable_intervalRepresentativeL hab u₁)
            (integrable_intervalRepresentativeL hab u₂)]
        map_smul' := fun c u ↦ by
          have hsmul : (fun x ↦ W1p.intervalRepresentativeL hab (c • u) (projIcc a b hab.le x)) =
              c • (fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) := by
            ext x; simp [map_smul]
          rw [hsmul, signedIntegralIoo_smul, RingHom.id_apply, smul_eq_mul] }
      (μ.radonNorm * intervalRepBoundConst a b q') fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_signedIntegralIoo_intervalRepresentativeL_le hab μ u
  let L₂ : W1p volume Ω q' →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ -∫ x in Ω, W1p.gradient u x * v x
        map_add' := fun u₁ u₂ ↦ by
          have h1 : Integrable (fun x ↦ W1p.gradient u₁ x * v x) (volume.restrict Ω) :=
            (Lp.memLp (W1p.gradient u₁)).integrable_mul hv_lq'
          have h2 : Integrable (fun x ↦ W1p.gradient u₂ x * v x) (volume.restrict Ω) :=
            (Lp.memLp (W1p.gradient u₂)).integrable_mul hv_lq'
          have hae : (fun x ↦ W1p.gradient (u₁ + u₂) x * v x) =ᵐ[volume.restrict Ω]
              fun x ↦ W1p.gradient u₁ x * v x + W1p.gradient u₂ x * v x := by
            rw [map_add]
            filter_upwards [Lp.coeFn_add (W1p.gradient u₁) (W1p.gradient u₂)] with x hx
            rw [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add h1 h2]; ring
        map_smul' := fun c u ↦ by
          have hae : (fun x ↦ W1p.gradient (c • u) x * v x) =ᵐ[volume.restrict Ω]
              fun x ↦ c * (W1p.gradient u x * v x) := by
            rw [map_smul]
            filter_upwards [Lp.coeFn_smul c (W1p.gradient u)] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
      (eLpNorm v q (volume.restrict Ω)).toReal fun u ↦ by
        change ‖-∫ x in Ω, W1p.gradient u x * v x‖ ≤ _
        rw [Real.norm_eq_abs, abs_neg]; exact hholder u
  have heq_on : (w1p0Submodule volume Ω q' : Set (W1p volume Ω q')) ⊆ {u | L₁ u = L₂ u} := by
    refine w1p0Submodule_subset_of_isClosed (isClosed_eq L₁.continuous L₂.continuous) fun ψ ↦ ?_
    change signedIntegralIoo μ
        (fun x ↦ W1p.intervalRepresentativeL hab (W1p.ofTestFunctionₗ volume Ω q' ψ)
          (projIcc a b hab.le x)) =
      -∫ x in Ω, W1p.gradient (W1p.ofTestFunctionₗ volume Ω q' ψ) x * v x
    have hrep_ψ : W1p.intervalRepresentativeL hab (W1p.ofTestFunctionₗ volume Ω q' ψ) =
        ⟨fun t : Set.Icc a b ↦ ψ t.val, ψ.continuous.comp continuous_subtypeVal⟩ := by
      rw [W1p.intervalRepresentativeL_eq_iff]
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := q') ψ,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]; rfl
    have hL₁ : signedIntegralIoo μ
        (fun x ↦ W1p.intervalRepresentativeL hab (W1p.ofTestFunctionₗ volume Ω q' ψ)
          (projIcc a b hab.le x)) = signedIntegralIoo μ ψ :=
      signedIntegralIoo_congr μ fun x hx ↦ by
        rw [hrep_ψ, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]; rfl
    have hL₂ : ∫ x in Ω, W1p.gradient (W1p.ofTestFunctionₗ volume Ω q' ψ) x * v x =
        ∫ x in Set.Ioo a b, deriv ψ x * v x := by
      refine integral_congr_ae ?_; rw [W1p.gradient_ofTestFunctionₗ]
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) q' ψ] with x hx
      rw [hx, gradient_eq_deriv, starRingEnd_apply, star_trivial]
    rw [hL₁, hL₂]; exact signedIntegralIoo_bvDeriv_testFunction hv_bv ψ
  rw [negSobolevNormIoo_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun φ ↦ ?_
  have hEq : signedMeasureToW1p0Dual hab q' μ φ = L₂ φ.val := heq_on φ.property
  rw [hEq]; change ‖-∫ x in Ω, W1p.gradient φ.val x * v x‖ ≤ _
  rw [Real.norm_eq_abs, abs_neg]; exact hholder φ.val

/-- Trivial `W^{-1,q}` estimate for an `L^r(a, b)` density `w` (`1 ≤ r ≤ ∞`). -/
theorem negSobolevNormIoo_withDensityᵥ_le_eLpNorm (hab : a < b) (q' r : ℝ≥0∞)
    [Fact (1 ≤ q')] [Fact (1 ≤ r)] {w : ℝ → ℝ} (hw : MemLp w r (volume.restrict (Set.Ioo a b))) :
    negSobolevNormIoo hab q'
        ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ w x.val)) ≤
      intervalRepBoundConst a b q' *
        (ENNReal.ofReal (b - a) ^ (1 - 1 / r.toReal)).toReal *
        (eLpNorm w r (volume.restrict (Set.Ioo a b))).toReal := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hw_sub : Integrable (fun x : Set.Ioo a b ↦ w x.val)
      (volume.comap (Subtype.val : Set.Ioo a b → ℝ)) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp (hw.integrable Fact.out)
  have h1 : negSobolevNormIoo hab q'
      ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ w x.val)) ≤
      intervalRepBoundConst a b q' * ∫ x in Set.Ioo a b, |w x| :=
    (negSobolevNormIoo_le_const_mul_radonNorm hab q' _).trans_eq <| by
      rw [← measureIota_def, radonNorm_measureIota_eq_integral_abs hw_sub,
        integral_subtype_comap measurableSet_Ioo (fun x ↦ |w x|)]
  have h2 : ∫ x in Set.Ioo a b, |w x| ≤
      (ENNReal.ofReal (b - a) ^ (1 - 1 / r.toReal)).toReal *
        (eLpNorm w r (volume.restrict (Set.Ioo a b))).toReal := by
    let wLp : Lp ℝ r (volume.restrict (Set.Ioo a b)) := hw.toLp w
    have hnorm := Lp.integral_norm_le_mul_norm wLp
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo] at hnorm
    have hInt : ∫ x in Set.Ioo a b, |w x| = ∫ x in Set.Ioo a b, ‖wLp x‖ :=
      integral_congr_ae (hw.coeFn_toLp.symm.mono fun x hx ↦ by
        change |w x| = ‖wLp x‖; rw [hx, Real.norm_eq_abs])
    rw [hInt]; exact hnorm.trans_eq (by rw [Lp.norm_def, eLpNorm_congr_ae hw.coeFn_toLp])
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (intervalRepBoundConst_nonneg hab q'))).trans_eq
    (mul_assoc _ _ _).symm

/-- Morrey/Hölder equicontinuity estimate on `W^{1,q'}(a, b)` for `1 < q'`. -/
private lemma abs_intervalRepresentativeL_sub_le (hab : a < b) {q q' : ℝ≥0∞}
    [Fact (1 ≤ q')] [q.HolderConjugate q'] (hq_top : q ≠ ∞)
    (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q') (s t : Set.Icc a b) :
    |W1p.intervalRepresentativeL hab u t - W1p.intervalRepresentativeL hab u s| ≤
      |t.val - s.val| ^ (1 / q.toReal) * ‖u‖ := by
  let Ω : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  have : q'.HolderConjugate q := ENNReal.HolderConjugate.symm
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) := ‹_›
  have hsub : Set.uIoc s.val t.val ⊆ Set.Ioc a b := fun r hr ↦
    ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hr.1, le_trans hr.2
        (max_le s.property.2 t.property.2)⟩
  have hq_ne_zero : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q q'
  rw [← W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u s t]
  have hle_uIoc : |∫ r in s.val..t.val, W1p.gradient u r| ≤
      ∫ r in Set.uIoc s.val t.val, ‖W1p.gradient u r‖ := by
    rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hg_mem : MemLp (W1p.gradient u) q' (volume.restrict Ω) := Lp.memLp (W1p.gradient u)
  have hind_mem : MemLp ((Set.uIoc s.val t.val).indicator (fun _ : ℝ ↦ (1 : ℝ))) q
      (volume.restrict Ω) :=
    MemLp.of_bound (measurable_const.indicator measurableSet_uIoc).aestronglyMeasurable 1
      (ae_of_all _ fun r ↦ by by_cases hr : r ∈ Set.uIoc s.val t.val <;> simp [hr])
  have hind_eq : ∫ r in Set.uIoc s.val t.val, ‖W1p.gradient u r‖ =
      ∫ r in Ω, (Set.uIoc s.val t.val).indicator (fun _ ↦ (1 : ℝ)) r * ‖W1p.gradient u r‖ := by
    have hfun : (fun r ↦ (Set.uIoc s.val t.val).indicator (fun _ ↦
        (1 : ℝ)) r * ‖W1p.gradient u r‖) =
        (Set.uIoc s.val t.val).indicator (fun r ↦ ‖W1p.gradient u r‖) := by
      ext r; by_cases hr : r ∈ Set.uIoc s.val t.val <;> simp [hr]
    change _ = ∫ r in Set.Ioo a b, _
    rw [hfun, restrict_Ioo_eq_restrict_Ioc, integral_indicator measurableSet_uIoc,
      Measure.restrict_restrict measurableSet_uIoc, Set.inter_eq_left.mpr hsub]
  have hind_norm : (eLpNorm ((Set.uIoc s.val t.val).indicator (fun _ : ℝ ↦ (1 : ℝ))) q
      (volume.restrict Ω)).toReal = |t.val - s.val| ^ (1 / q.toReal) := by
    rw [eLpNorm_indicator_const measurableSet_uIoc.nullMeasurableSet hq_ne_zero hq_top]
    simp only [eNorm_one, one_mul]
    change ((volume.restrict (Set.Ioo a b)) (Set.uIoc s.val t.val) ^ (1 / q.toReal)).toReal = _
    rw [restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply measurableSet_uIoc,
      Set.inter_eq_left.mpr hsub, Real.volume_uIoc,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hreal : ∫ r in Set.uIoc s.val t.val, ‖W1p.gradient u r‖ ≤
      |t.val - s.val| ^ (1 / q.toReal) * ‖W1p.gradient u‖ := by
    rw [hind_eq]
    calc ∫ r in Ω, (Set.uIoc s.val t.val).indicator (fun _ ↦ (1 : ℝ)) r * ‖W1p.gradient u r‖
        ≤ (eLpNorm ((Set.uIoc s.val t.val).indicator (fun _ : ℝ ↦ (1 : ℝ))) q
            (volume.restrict Ω)).toReal *
            (eLpNorm (fun r ↦ ‖W1p.gradient u r‖) q' (volume.restrict Ω)).toReal :=
          (le_abs_self _).trans (abs_integral_mul_le_eLpNorm hind_mem hg_mem.norm)
      _ = |t.val - s.val| ^ (1 / q.toReal) * ‖W1p.gradient u‖ := by
          rw [hind_norm, eLpNorm_norm _ hg_mem.aestronglyMeasurable, ← Lp.norm_def]
  exact hle_uIoc.trans (hreal.trans
    (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (Real.rpow_nonneg (abs_nonneg _) _)))

/-- **Compact embedding `L²(a, b) ↪ W^{-1,q}(a, b)` for `1 < q < ∞`**: if `w n ⇀ w₀` weakly in
`L²(a, b)`, then `‖(w n - w₀) · volume‖_{W^{-1,q}(a, b)} → 0`. -/
theorem tendsto_negSobolevNormIoo_of_tendsto_weak_L2 (hab : a < b) {q q' : ℝ≥0∞}
    [Fact (1 ≤ q')] [q.HolderConjugate q'] (hq_top : q ≠ ∞)
    {w : ℕ → Lp ℝ 2 (volume.restrict (Set.Ioo a b))} {w₀ : Lp ℝ 2 (volume.restrict (Set.Ioo a b))}
    (hweak : ∀ g : Lp ℝ 2 (volume.restrict (Set.Ioo a b)),
      Tendsto (fun n ↦ ⟪w n, g⟫_ℝ) atTop (𝓝 ⟪w₀, g⟫_ℝ)) :
    Tendsto (fun n ↦ negSobolevNormIoo hab q'
        ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ (w n - w₀) x.val)))
      atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q q') hq_top
  have hpt_bdd : ∀ g : Lp ℝ 2 (volume.restrict (Set.Ioo a b)),
      ∃ C, ∀ n, ‖innerSL ℝ (w n - w₀) g‖ ≤ C := fun g ↦ by
    have h0 : Tendsto (fun n ↦ innerSL ℝ (w n - w₀) g) atTop (𝓝 0) := by
      simpa only [sub_self, innerSL_apply_apply, inner_sub_left] using (hweak g).sub_const ⟪w₀, g⟫_ℝ
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ h0).subset_closedBall 0
    refine ⟨max C 0, fun n ↦ ?_⟩
    have hn := hC ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hn
    exact hn.trans (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := fun n ↦ innerSL ℝ (w n - w₀)) hpt_bdd
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hwn_le (n : ℕ) : ‖w n - w₀‖ ≤ M :=
    (innerSL_apply_norm ℝ (x := w n - w₀) ▸ hM₀ n).trans (le_max_left _ _)
  let toBCF : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q' → (Set.Icc a b →ᵇ ℝ) := fun φ ↦
    BoundedContinuousFunction.mkOfCompact (W1p.intervalRepresentativeL hab φ.val)
  let A : Set (Set.Icc a b →ᵇ ℝ) := {f | ∃ φ : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q',
    ‖(φ : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ q')‖ ≤ 1 ∧ f = toBCF φ}
  set B := intervalRepBoundConst a b q'
  have hA_in : ∀ (f : Set.Icc a b →ᵇ ℝ) (x : Set.Icc a b), f ∈ A → f x ∈ Set.Icc (-B) B := by
    rintro f x ⟨φ, hφ, rfl⟩; rw [Set.mem_Icc, ← abs_le]
    have h1 : |toBCF φ x| ≤ ‖W1p.intervalRepresentativeL hab φ.val‖ := by
      simpa [toBCF, Real.norm_eq_abs] using
          (W1p.intervalRepresentativeL hab φ.val).norm_coe_le_norm x
    exact h1.trans ((W1p.norm_intervalRepresentativeL_le hab φ.val).trans
      (mul_le_of_le_one_right (intervalRepBoundConst_nonneg hab q') hφ))
  have hA_equi : Equicontinuous ((↑) : A → Set.Icc a b → ℝ) := fun s ↦ by
    rw [Metric.equicontinuousAt_iff_right]; intro ε hε
    have hexp : 0 < 1 / q.toReal := div_pos zero_lt_one hq_pos
    have hrad : 0 < (ε / 2) ^ q.toReal := Real.rpow_pos_of_pos (half_pos hε) q.toReal
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s hrad) ?_
    intro t ht i; rcases i with ⟨f, φ, hφ, rfl⟩; rw [dist_comm, Real.dist_eq]
    have hpow : |t.val - s.val| ^ (1 / q.toReal) ≤ ε / 2 := by
      have hts : |t.val - s.val| < (ε / 2) ^ q.toReal := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht
      exact (Real.rpow_le_rpow (abs_nonneg _) hts.le hexp.le).trans_eq <| by
        rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    exact (abs_intervalRepresentativeL_sub_le hab hq_top φ.val s t).trans_lt
      ((mul_le_mul hpow hφ (norm_nonneg _) (half_pos hε).le).trans_lt (by linarith))
  have hA_tb : TotallyBounded A :=
    (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc A hA_in hA_equi)
      |>.totallyBounded.subset subset_closure
  rw [Metric.tendsto_atTop]; intro ε hε
  set C_len := Real.sqrt (b - a)
  set δ := ε / (4 * (M + 1) * (C_len + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨S, _, hSfin, hScover⟩ := Metric.finite_approx_of_totallyBounded hA_tb δ hδ
  have hS_lim : ∀ f ∈ S, Tendsto (fun n ↦
      ∫ x in Set.Ioo a b, f (projIcc a b hab.le x) * (w n - w₀) x) atTop (𝓝 0) := fun f _ ↦ by
    have hf_mem : MemLp (fun x ↦ f (projIcc a b hab.le x)) 2 (volume.restrict (Set.Ioo a b)) :=
      MemLp.of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
    let g : Lp ℝ 2 (volume.restrict (Set.Ioo a b)) := hf_mem.toLp _
    have hinner (n : ℕ) :
        ∫ x in Set.Ioo a b, f (projIcc a b hab.le x) * (w n - w₀) x = ⟪w n - w₀, g⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp] with x hx
      change f (projIcc a b hab.le x) * (w n - w₀) x = g x * (w n - w₀) x; rw [hx]
    simp_rw [hinner]; simpa only [sub_self, inner_sub_left] using (hweak g).sub_const ⟪w₀, g⟫_ℝ
  have hEv : ∀ᶠ n in atTop, ∀ f ∈ S,
      |∫ x in Set.Ioo a b, f (projIcc a b hab.le x) * (w n - w₀) x| < ε / 2 := by
    refine hSfin.eventually_all.mpr fun f hf ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hS_lim f hf) (ε / 2) (half_pos hε)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (negSobolevNormIoo_nonneg hab q' _)]
  have hle_half : negSobolevNormIoo hab q'
      ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ (w n - w₀) x.val)) ≤
      3 * ε / 4 := by
    refine csSup_le (negSobolevNormIoo_nonempty hab q' _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hmemA : toBCF φ ∈ A := ⟨φ, ⟨hφ, rfl⟩⟩
    obtain ⟨f, hfS, hdist⟩ := Set.mem_iUnion₂.mp (hScover hmemA)
    rw [Metric.mem_ball] at hdist
    have hw_int : IntegrableOn (fun x ↦ (w n - w₀) x) (Set.Ioo a b) volume :=
      (Lp.memLp (w n - w₀)).integrable one_le_two
    have hphi_eq : signedIntegralIoo
        ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ (w n - w₀) x.val))
        (fun x ↦ W1p.intervalRepresentativeL hab φ.val (projIcc a b hab.le x)) =
        ∫ x in Set.Ioo a b, toBCF φ (projIcc a b hab.le x) * (w n - w₀) x :=
      signedIntegralIoo_withDensityᵥ_volume hw_int
        ((W1p.intervalRepresentativeL hab φ.val).continuous.comp
          (continuous_projIcc.comp continuous_subtypeVal)).aestronglyMeasurable
        (M := ‖W1p.intervalRepresentativeL hab φ.val‖) fun x _ ↦ by
          simpa [Real.norm_eq_abs] using
            (W1p.intervalRepresentativeL hab φ.val).norm_coe_le_norm (projIcc a b hab.le x)
    rw [hphi_eq]
    have hint_g : Integrable (fun x ↦ toBCF φ (projIcc a b hab.le x) * (w n - w₀) x)
        (volume.restrict (Set.Ioo a b)) :=
      hw_int.bdd_mul ((toBCF φ).continuous.comp continuous_projIcc).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ (toBCF φ).norm_coe_le_norm _)
    have hint_f : Integrable (fun x ↦ f (projIcc a b hab.le x) * (w n - w₀) x)
        (volume.restrict (Set.Ioo a b)) :=
      hw_int.bdd_mul (f.continuous.comp continuous_projIcc).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
    have hdiff_le : |(∫ x in Set.Ioo a b, toBCF φ (projIcc a b hab.le x) * (w n - w₀) x) -
        (∫ x in Set.Ioo a b, f (projIcc a b hab.le x) * (w n - w₀) x)| ≤ ε / 4 := by
      let d : ℝ → ℝ := fun x ↦ toBCF φ (projIcc a b hab.le x) - f (projIcc a b hab.le x)
      rw [← integral_sub hint_g hint_f, show (fun x ↦
          toBCF φ (projIcc a b hab.le x) * (w n - w₀) x - f (projIcc a b hab.le x) * (w n - w₀) x) =
          fun x ↦ d x * (w n - w₀) x by ext x; dsimp [d]; ring]
      have hL1_le : ∫ x in Set.Ioo a b, ‖(w n - w₀) x‖ ≤ C_len * M := by
        have h := Lp.integral_norm_le_mul_norm (w n - w₀)
        simp only [Measure.restrict_apply_univ, Real.volume_Ioo] at h
        have hpow : (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = C_len := by
          norm_num [C_len]
          rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
            Real.sqrt_eq_rpow]
        rw [hpow] at h; exact h.trans (mul_le_mul_of_nonneg_left (hwn_le n) (Real.sqrt_nonneg _))
      have hsub_int2 : Integrable (fun x ↦ d x * (w n - w₀) x) (volume.restrict (Set.Ioo a b)) :=
        (hint_g.sub hint_f).congr (ae_of_all _ fun x ↦ by simp [d, Pi.sub_apply]; ring)
      have hnorm_le : |∫ x in Set.Ioo a b, d x * (w n - w₀) x| ≤
          δ * ∫ x in Set.Ioo a b, ‖(w n - w₀) x‖ := by
        calc |∫ x in Set.Ioo a b, d x * (w n - w₀) x|
            ≤ ∫ x in Set.Ioo a b, ‖d x * (w n - w₀) x‖ :=
              (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
          _ ≤ ∫ x in Set.Ioo a b, δ * ‖(w n - w₀) x‖ :=
              setIntegral_mono_on hsub_int2.norm (hw_int.norm.const_mul δ) measurableSet_Ioo
                fun x _ ↦ by
                  rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right
                    ((BoundedContinuousFunction.dist_coe_le_dist (projIcc a b hab.le x)).trans
                      hdist.le) (norm_nonneg _)
          _ = δ * ∫ x in Set.Ioo a b, ‖(w n - w₀) x‖ := integral_const_mul _ _
      have hC_ne : C_len + 1 ≠ 0 := (by positivity : 0 < C_len + 1).ne'
      have hM_ne : M + 1 ≠ 0 := (by positivity : 0 < M + 1).ne'
      calc |∫ x in Set.Ioo a b, d x * (w n - w₀) x|
          ≤ δ * (C_len * M) := hnorm_le.trans (mul_le_mul_of_nonneg_left hL1_le hδ.le)
        _ ≤ δ * ((C_len + 1) * (M + 1)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (le_add_of_nonneg_right zero_le_one) hM_nn (by positivity)) hδ.le
        _ = ε / 4 := by dsimp [δ]; field_simp
    have hS_bd := (hN n hn f hfS).le
    have hsplit : ∫ x in Set.Ioo a b, toBCF φ (projIcc a b hab.le x) * (w n - w₀) x =
        (∫ x in Set.Ioo a b, f (projIcc a b hab.le x) * (w n - w₀) x) +
        ((∫ x in Set.Ioo a b, toBCF φ (projIcc a b hab.le x) * (w n - w₀) x) -
          (∫ x in Set.Ioo a b, f (projIcc a b hab.le x) * (w n - w₀) x)) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
  linarith

/-- **Compact embedding `L²(a, b) ↪ W^{-1,q}(a, b)` in `WeakSpace` form**. -/
theorem tendsto_negSobolevNormIoo_of_tendsto_toWeakSpace_L2 (hab : a < b) {q q' : ℝ≥0∞}
    [Fact (1 ≤ q')] [q.HolderConjugate q'] (hq_top : q ≠ ∞)
    {w : ℕ → Lp ℝ 2 (volume.restrict (Set.Ioo a b))} {w₀ : Lp ℝ 2 (volume.restrict (Set.Ioo a b))}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (w n)) atTop (𝓝 (toWeakSpace ℝ _ w₀))) :
    Tendsto (fun n ↦ negSobolevNormIoo hab q'
        ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ (w n - w₀) x.val)))
      atTop (𝓝 0) := by
  refine tendsto_negSobolevNormIoo_of_tendsto_weak_L2 hab hq_top fun g ↦ ?_
  have hcont := (LinearMap.IsWeak.continuous_eval
    (WeakBilin.pairing (topDualPairing ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo a b)))).flip)
    (innerSL ℝ g)).tendsto (toWeakSpace ℝ _ w₀)
  have hcomp : Tendsto (fun n ↦ ⟪g, w n⟫_ℝ) atTop (𝓝 ⟪g, w₀⟫_ℝ) := hcont.comp hweak
  simpa only [real_inner_comm g] using hcomp

end NegSobolev

/-! ### 2. Weak-* convergence, equivalence with flat norm, LSC, and compactness -/

section WeakStarAndConvergence
variable {a b : ℝ}

/-- Weak-* convergence `μ n ⇀* ν` on `(a, b)`, tested against all `φ ∈ C₀((a, b), ℝ)`. -/
def TendstoWeakStarIoo (a b : ℝ) (μ : ℕ → SignedMeasure (Set.Ioo a b))
    (ν : SignedMeasure (Set.Ioo a b)) : Prop :=
  ∀ φ : C₀(Set.Ioo a b, ℝ), Tendsto (fun n ↦ (μ n).toC0DualCLM φ) atTop (𝓝 (ν.toC0DualCLM φ))

theorem tendstoWeakStarIoo_iff (a b : ℝ) (μ : ℕ → SignedMeasure (Set.Ioo a b))
    (ν : SignedMeasure (Set.Ioo a b)) : TendstoWeakStarIoo a b μ ν ↔ ∀ φ : C₀(Set.Ioo a b, ℝ),
      Tendsto (fun n ↦ signedIntegralIoo (μ n) (extendZeroIoo a b φ)) atTop
        (𝓝 (signedIntegralIoo ν (extendZeroIoo a b φ))) := by
  simp only [TendstoWeakStarIoo, toC0DualCLM_eq_signedIntegralIoo_extendZeroIoo]

/-- Quantitative bound `flatNormIoo a b μ ≤ 2 * (b - a)^{1 / q'} * negSobolevNormIoo hab q' μ`. -/
theorem flatNormIoo_le_const_mul_negSobolevNormIoo (hab : a < b) {q' : ℝ≥0∞}
    [Fact (1 ≤ q')] (hq'_top : q' ≠ ∞) (μ : SignedMeasure (Set.Ioo a b)) :
    flatNormIoo a b μ ≤
      2 * (ENNReal.ofReal (b - a) ^ (1 / q'.toReal)).toReal * negSobolevNormIoo hab q' μ := by
  let Ω : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) := ‹_›
  refine flatNormIoo_le_iff.mpr fun φ hφ ↦ ?_
  have hloc : LocallyLipschitzOn Ω φ := hφ.1.locallyLipschitz.locallyLipschitzOn
  have hwf : HasWeakFDerivOn volume Ω φ (fderiv ℝ φ) := hloc.hasWeakFDerivOn_fderiv
  have hφ_mem : MemLp φ q' (volume.restrict Ω) :=
    MemLp.of_bound hφ.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hφ.2.1 x)
  have hdφ_mem : MemLp (deriv φ) q' (volume.restrict Ω) :=
    MemLp.of_bound (aestronglyMeasurable_deriv φ _) 1 (ae_of_all _ fun x ↦ by
      simpa using (norm_deriv_le_of_lipschitz hφ.1 : ‖deriv φ x‖ ≤ (1 : ℝ≥0)))
  have hwf_lp : HasWeakFDerivOn volume Ω (hφ_mem.toLp φ)
      (fun x ↦ innerSL ℝ (hdφ_mem.toLp (deriv φ) x)) := by
    refine (hwf.congr_ae hφ_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hdφ_mem.coeFn_toLp,
      ae_restrict_of_ae (hloc.ae_differentiableAt_of_mem (μ := volume) isOpen_Ioo),
      ae_restrict_mem measurableSet_Ioo] with x hx hdiff hxΩ
    ext; simp [hx, innerSL_apply_apply, ((hdiff hxΩ).hasDerivAt.hasFDerivAt).fderiv]
  let u : W1p volume Ω q' := W1p.mk (hφ_mem.toLp φ) (hdφ_mem.toLp (deriv φ)) hwf_lp
  have hu0 : u ∈ w1p0Submodule volume Ω q' := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure hq'_top (Metric.isBounded_Ioo a b)
      (g := φ) hφ.continuous.continuousOn (fun t ht ↦ ?_)
      (by rw [W1p.value_mk]; exact hφ_mem.coeFn_toLp)
    have ht_fr : t ∈ frontier (Set.Ioo a b) := ht
    rw [frontier_Ioo hab, Set.mem_insert_iff, Set.mem_singleton_iff] at ht_fr
    rcases ht_fr with hta | htb
    · rw [hta]; exact hφ.2.2 a (fun h ↦ lt_irrefl a h.1)
    · rw [htb]; exact hφ.2.2 b (fun h ↦ lt_irrefl b h.2)
  have hrep : W1p.intervalRepresentativeL hab u =
      ⟨fun t : Set.Icc a b ↦ φ t.val, hφ.continuous.comp continuous_subtypeVal⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, W1p.value_mk]
    filter_upwards [hφ_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]; rfl
  have hval_eq : signedIntegralIoo μ φ = signedMeasureToW1p0Dual hab q' μ ⟨u, hu0⟩ := by
    rw [signedMeasureToW1p0Dual_apply]; refine signedIntegralIoo_congr μ fun x hx ↦ ?_
    rw [hrep, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]; rfl
  have hq'_pos : 0 < q'.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hq'_top
  have hnorm_bd (f : ℝ → ℝ) (hf : MemLp f q' (volume.restrict Ω)) (h1 : ∀ x, ‖f x‖ ≤ 1) :
      ‖hf.toLp f‖ ≤ (ENNReal.ofReal (b - a) ^ (1 / q'.toReal)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
    have h0 := eLpNorm_le_of_ae_bound (μ := volume.restrict (Set.Ioo a b)) (p := q')
      hf.aestronglyMeasurable (ae_of_all _ h1)
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_one, mul_one,
      one_div] at h0 ⊢
    exact ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) h0
  have hu_norm : ‖u‖ ≤ 2 * (ENNReal.ofReal (b - a) ^ (1 / q'.toReal)).toReal :=
    (W1p.norm_le_norm_value_add_norm_gradient u).trans <| by
      rw [W1p.value_mk, W1p.gradient_mk]
      exact (add_le_add (hnorm_bd φ hφ_mem fun x ↦ by simpa [Real.norm_eq_abs] using hφ.2.1 x)
        (hnorm_bd (deriv φ) hdφ_mem fun x ↦ by
          simpa using (norm_deriv_le_of_lipschitz hφ.1 : ‖deriv φ x‖ ≤ (1 : ℝ≥0)))).trans_eq
        (by ring)
  rw [hval_eq, ← Real.norm_eq_abs]
  calc ‖signedMeasureToW1p0Dual hab q' μ ⟨u, hu0⟩‖
      ≤ negSobolevNormIoo hab q' μ * ‖u‖ := by
        rw [negSobolevNormIoo_eq_opNorm]
        exact (signedMeasureToW1p0Dual hab q' μ).le_opNorm ⟨u, hu0⟩
    _ ≤ negSobolevNormIoo hab q' μ * (2 * (ENNReal.ofReal (b - a) ^ (1 / q'.toReal)).toReal) :=
        mul_le_mul_of_nonneg_left hu_norm (negSobolevNormIoo_nonneg hab q' μ)
    _ = 2 * (ENNReal.ofReal (b - a) ^ (1 / q'.toReal)).toReal * negSobolevNormIoo hab q' μ :=
        mul_comm _ _

/-- Definiteness of `negSobolevNormIoo` for `1 ≤ q' < ∞`:
`negSobolevNormIoo hab q' μ = 0 ↔ μ = 0`. -/
theorem negSobolevNormIoo_eq_zero_iff (hab : a < b) {q' : ℝ≥0∞} [Fact (1 ≤ q')]
    (hq'_top : q' ≠ ∞) {μ : SignedMeasure (Set.Ioo a b)} :
    negSobolevNormIoo hab q' μ = 0 ↔ μ = 0 := by
  refine ⟨fun h0 ↦ flatNormIoo_eq_zero_iff.mp (le_antisymm ?_ (flatNormIoo_nonneg μ)),
    fun h ↦ by simp [h]⟩
  simpa [h0] using flatNormIoo_le_const_mul_negSobolevNormIoo hab hq'_top μ

/-- Convergence in `W^{-1,q}(a, b)` (`1 < q ≤ ∞`, i.e., `1 ≤ q' < ∞`) implies convergence in the
flat norm. -/
theorem tendsto_flatNormIoo_of_tendsto_negSobolevNormIoo (hab : a < b) {q' : ℝ≥0∞}
    [Fact (1 ≤ q')] (hq'_top : q' ≠ ∞)
    {μ : ℕ → SignedMeasure (Set.Ioo a b)} {ν : SignedMeasure (Set.Ioo a b)}
    (h : Tendsto (fun n ↦ negSobolevNormIoo hab q' (μ n - ν)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ flatNormIoo a b (μ n - ν)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ flatNormIoo_nonneg _)
    (fun n ↦ flatNormIoo_le_const_mul_negSobolevNormIoo hab hq'_top (μ n - ν))
    (by simpa using h.const_mul (2 * (ENNReal.ofReal (b - a) ^ (1 / q'.toReal)).toReal))

private lemma exists_radonNorm_le_of_tendstoWeakStarIoo
    {μ : ℕ → SignedMeasure (Set.Ioo a b)} {ν : SignedMeasure (Set.Ioo a b)}
    (h : TendstoWeakStarIoo a b μ ν) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, (μ n).radonNorm ≤ M := by
  have : LocallyCompactSpace (Set.Ioo a b) := isOpen_Ioo.locallyCompactSpace
  have : IsCompletelyMetrizableSpace (Set.Ioo a b) := isOpen_Ioo.isCompletelyMetrizableSpace
  have hpt : ∀ φ : C₀(Set.Ioo a b, ℝ), ∃ C, ∀ n, ‖(μ n).toC0DualCLM φ‖ ≤ C := fun φ ↦ by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (h φ)).subset_closedBall 0
    refine ⟨max C 0, fun n ↦ ?_⟩
    have hn := hC ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hn
    exact hn.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n ↦ (μ n).toC0DualCLM) hpt
  refine ⟨max M 0, le_max_right _ _, fun n ↦ ?_⟩
  rw [← SignedMeasure.norm_toC0DualCLM (μ n)]; exact (hM n).trans (le_max_left _ _)

/-- Weak-* convergence in `M(a, b)` implies flat-norm convergence. -/
theorem tendsto_flatNormIoo_of_tendstoWeakStarIoo (hab : a < b)
    {μ : ℕ → SignedMeasure (Set.Ioo a b)} {ν : SignedMeasure (Set.Ioo a b)}
    (h : TendstoWeakStarIoo a b μ ν) :
    Tendsto (fun n ↦ flatNormIoo a b (μ n - ν)) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_radonNorm_le_of_tendstoWeakStarIoo h
  have hden : 0 < M + ν.radonNorm + 1 := by linarith [ν.radonNorm_nonneg]
  have hdiff_radon (n : ℕ) : (μ n - ν).radonNorm ≤ M + ν.radonNorm :=
    ((μ n).radonNorm_sub_le ν).trans (by linarith [hM n])
  let F : Set (Set.Icc a b →ᵇ ℝ) :=
    {f | ∃ φ : ℝ → ℝ, IsFlatTestFunIoo a b φ ∧ ∀ x : Set.Icc a b, f x = φ x.val}
  have hF_in : ∀ (f : Set.Icc a b →ᵇ ℝ) (x : Set.Icc a b), f ∈ F → f x ∈ Set.Icc (-1) 1 := by
    rintro f x ⟨φ, hφ, hf⟩; rw [Set.mem_Icc, ← abs_le, hf x]; exact hφ.2.1 x.val
  have hF_equi : Equicontinuous ((↑) : F → Set.Icc a b → ℝ) := fun s ↦ by
    rw [Metric.equicontinuousAt_iff_right]; intro ε hε
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s hε) fun t ht i ↦ ?_
    rcases i with ⟨f, φ, hφ, hf⟩; rw [hf t, hf s, dist_comm]
    have hd := hφ.1.dist_le_mul t.val s.val; rw [NNReal.coe_one, one_mul] at hd
    exact hd.trans_lt (by simpa [Metric.mem_ball, Subtype.dist_eq] using ht)
  have hF_tb : TotallyBounded F :=
    (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1) 1) isCompact_Icc F hF_in hF_equi)
      |>.totallyBounded.subset subset_closure
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ := ε / (2 * (M + ν.radonNorm + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨S, hSF, hSfin, hScover⟩ := Metric.finite_approx_of_totallyBounded hF_tb δ hδ
  have hS_lim : ∀ f ∈ S, Tendsto (fun n ↦
      signedIntegralIoo (μ n - ν) (fun x ↦ f (projIcc a b hab.le x))) atTop (𝓝 0) := by
    intro f hfS; obtain ⟨φ, hφ, hf⟩ := hSF hfS
    have hfa : f.toContinuousMap ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
      change f ⟨a, left_mem_Icc.2 hab.le⟩ = 0; rw [hf]
      exact hφ.2.2 a (fun hlt ↦ lt_irrefl a hlt.1)
    have hfb : f.toContinuousMap ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
      change f ⟨b, right_mem_Icc.2 hab.le⟩ = 0; rw [hf]
      exact hφ.2.2 b (fun hlt ↦ lt_irrefl b hlt.2)
    let fc0 : C₀(Set.Ioo a b, ℝ) := c0OfContinuousMapIcc hab f.toContinuousMap hfa hfb
    have hcongr (n : ℕ) : signedIntegralIoo (μ n - ν) (fun x ↦ f (projIcc a b hab.le x)) =
        (μ n).toC0DualCLM fc0 - ν.toC0DualCLM fc0 := by
      rw [← sub_apply, ← map_sub, toC0DualCLM_eq_signedIntegralIoo_extendZeroIoo]
      refine signedIntegralIoo_congr (μ n - ν) fun x hx ↦ ?_
      rw [extendZeroIoo_apply_of_mem fc0 hx, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]; rfl
    simp_rw [hcongr]; simpa only [sub_self] using (h fc0).sub_const (ν.toC0DualCLM fc0)
  have hEv : ∀ᶠ n in atTop, ∀ f ∈ S,
      |signedIntegralIoo (μ n - ν) (fun x ↦ f (projIcc a b hab.le x))| < ε / 2 := by
    refine hSfin.eventually_all.mpr fun f hf ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hS_lim f hf) (ε / 2) (half_pos hε)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (flatNormIoo_nonneg _)]
  have hle : flatNormIoo a b (μ n - ν) ≤ ε / 2 + (M + ν.radonNorm) * δ := by
    refine flatNormIoo_le_iff.mpr fun ψ hψ ↦ ?_
    let g : Set.Icc a b →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Set.Icc a b ↦ ψ x.val, hψ.continuous.comp continuous_subtypeVal⟩
    have hgF : g ∈ F := ⟨ψ, hψ, fun _ ↦ rfl⟩
    obtain ⟨f, hfS, hdist⟩ := Set.mem_iUnion₂.mp (hScover hgF)
    rw [Metric.mem_ball] at hdist
    have hψ_int : Integrable (fun x : Set.Ioo a b ↦ ψ x.val) (μ n - ν).totalVariation :=
      integrable_of_continuousOn_bounded hψ.continuous.continuousOn fun x _ ↦ hψ.2.1 x
    have hf_int : Integrable (fun x : Set.Ioo a b ↦ (fun y ↦ f (projIcc a b hab.le y)) x.val)
        (μ n - ν).totalVariation :=
      integrable_of_continuousOn_bounded (f.continuous.comp continuous_projIcc).continuousOn
        (M := ‖f‖) fun x _ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
    have hdiff : |signedIntegralIoo (μ n - ν) ψ -
        signedIntegralIoo (μ n - ν) (fun x ↦ f (projIcc a b hab.le x))| ≤
        (M + ν.radonNorm) * δ := by
      rw [← signedIntegralIoo_sub (μ n - ν) hψ_int hf_int]
      exact (abs_signedIntegralIoo_le_radonNorm_mul (μ n - ν) fun x hx ↦ by
        have hx' : x ∈ Set.Icc a b := Ioo_subset_Icc_self hx
        simpa [Pi.sub_apply, projIcc_of_mem hab.le hx', g, Real.dist_eq] using
          (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx'⟩ : Set.Icc a b) (f := g)
            (g := f)).trans hdist.le).trans (mul_le_mul_of_nonneg_right (hdiff_radon n) hδ.le)
    have hsplit : signedIntegralIoo (μ n - ν) ψ =
        signedIntegralIoo (μ n - ν) (fun x ↦ f (projIcc a b hab.le x)) +
          (signedIntegralIoo (μ n - ν) ψ -
            signedIntegralIoo (μ n - ν) (fun x ↦ f (projIcc a b hab.le x))) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add (hN n hn f hfS).le hdiff)
  have hlt : (M + ν.radonNorm) * δ < ε / 2 :=
    (mul_lt_mul_of_pos_right (lt_add_one _) hδ).trans_eq <| by
      have : M + ν.radonNorm + 1 ≠ 0 := hden.ne'; dsimp [δ]; field_simp
  linarith

/-- Flat-norm convergence together with a uniform total-variation bound implies weak-* convergence
in `M(a, b)`. -/
theorem tendstoWeakStarIoo_of_tendsto_flatNormIoo
    {μ : ℕ → SignedMeasure (Set.Ioo a b)} {ν : SignedMeasure (Set.Ioo a b)}
    (hflat : Tendsto (fun n ↦ flatNormIoo a b (μ n - ν)) atTop (𝓝 0))
    (hbdd : ∃ M : ℝ, ∀ n, (μ n).radonNorm ≤ M) : TendstoWeakStarIoo a b μ ν := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  set M := max M₀ 0
  have hden : 0 < M + ν.radonNorm + 1 := by linarith [le_max_right M₀ 0, ν.radonNorm_nonneg]
  have hdiff_radon (n : ℕ) : (μ n - ν).radonNorm ≤ M + ν.radonNorm :=
    ((μ n).radonNorm_sub_le ν).trans (by linarith [hM₀ n, le_max_left M₀ 0])
  intro f; rw [Metric.tendsto_atTop]; intro ε hε
  set δ := ε / (2 * (M + ν.radonNorm + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨c, φ, hc, hφ, happrox⟩ := exists_flatTestFunIoo_approx_c0 f hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using hflat.const_mul c : Tendsto (fun n ↦ c * flatNormIoo a b (μ n - ν)) atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← sub_apply, ← map_sub, toC0DualCLM_eq_signedIntegralIoo_extendZeroIoo]
  have hφ_int : Integrable (fun x : Set.Ioo a b ↦ (c • φ) x.val) (μ n - ν).totalVariation :=
    integrable_of_continuousOn_bounded (hφ.continuous.const_smul c).continuousOn (M := c)
      fun x _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        exact mul_le_of_le_one_right hc.le (hφ.2.1 x)
  have h1 : |signedIntegralIoo (μ n - ν) (extendZeroIoo a b f - c • φ)| ≤ (M + ν.radonNorm) * δ :=
    (abs_signedIntegralIoo_le_radonNorm_mul (μ n - ν) fun x hx ↦ by
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, extendZeroIoo_apply_of_mem f hx] using
        happrox ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_right (hdiff_radon n) hδ.le)
  have h2 : |c * signedIntegralIoo (μ n - ν) φ| < ε / 2 := by
    rw [abs_mul, abs_of_pos hc]
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hc.le (flatNormIoo_nonneg _))] at hlt
    exact (mul_le_mul_of_nonneg_left (abs_signedIntegralIoo_le_flatNormIoo (μ n - ν) hφ) hc.le)
      |>.trans_lt hlt
  have hlt1 : (M + ν.radonNorm) * δ < ε / 2 :=
    (mul_lt_mul_of_pos_right (lt_add_one _) hδ).trans_eq <| by
      have : M + ν.radonNorm + 1 ≠ 0 := hden.ne'; dsimp [δ]; field_simp
  rw [show signedIntegralIoo (μ n - ν) (extendZeroIoo a b f) =
      signedIntegralIoo (μ n - ν) (extendZeroIoo a b f - c • φ) +
        c * signedIntegralIoo (μ n - ν) φ by
      rw [signedIntegralIoo_sub (μ n - ν) (integrable_extendZeroIoo f) hφ_int,
        signedIntegralIoo_smul]; ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Lower semicontinuity of total variation under weak-* convergence**. -/
theorem radonNorm_le_liminf_of_tendstoWeakStarIoo
    {μ : ℕ → SignedMeasure (Set.Ioo a b)} {ν : SignedMeasure (Set.Ioo a b)}
    (h : TendstoWeakStarIoo a b μ ν) : ν.radonNorm ≤ liminf (fun n ↦ (μ n).radonNorm) atTop := by
  have : LocallyCompactSpace (Set.Ioo a b) := isOpen_Ioo.locallyCompactSpace
  have : IsCompletelyMetrizableSpace (Set.Ioo a b) := isOpen_Ioo.isCompletelyMetrizableSpace
  obtain ⟨M, _, hM⟩ := exists_radonNorm_le_of_tendstoWeakStarIoo h
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (μ n).radonNorm) :=
    ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall hM)⟩
  have hliminf_nn : 0 ≤ liminf (fun n ↦ (μ n).radonNorm) atTop :=
    le_liminf_of_le hbdd_above.isCoboundedUnder_ge
      (Filter.Eventually.of_forall fun n ↦ (μ n).radonNorm_nonneg)
  rw [← SignedMeasure.norm_toC0DualCLM ν]
  refine ContinuousLinearMap.opNorm_le_bound _ hliminf_nn fun φ ↦ ?_
  by_cases hφ0 : ‖φ‖ = 0
  · simp [norm_eq_zero.mp hφ0]
  have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
  have hle_div : ‖ν.toC0DualCLM φ‖ / ‖φ‖ ≤ liminf (fun n ↦ (μ n).radonNorm) atTop := by
    rw [← ((h φ).norm.div_const ‖φ‖).liminf_eq]
    refine liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦
        div_nonneg (norm_nonneg _) hpos.le)⟩ hbdd_above.isCoboundedUnder_ge
    rw [div_le_iff₀ hpos]
    exact ((μ n).toC0DualCLM.le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right (SignedMeasure.norm_toC0DualCLM_le (μ n)) (norm_nonneg φ))
  rwa [div_le_iff₀ hpos] at hle_div

private def ccToC0 {α : Type*} [TopologicalSpace α] (g : C_c(α, ℝ)) : C₀(α, ℝ) :=
  ⟨g.toContinuousMap, g.hasCompactSupport.is_zero_at_infty⟩

/-- **Weak-* sequential compactness in `M(a, b)`**. -/
theorem exists_subseq_tendstoWeakStarIoo_of_radonNorm_le
    {μ : ℕ → SignedMeasure (Set.Ioo a b)} {M : ℝ} (hM : ∀ n, (μ n).radonNorm ≤ M) :
    ∃ (ν : SignedMeasure (Set.Ioo a b)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ν.radonNorm ≤ M ∧ TendstoWeakStarIoo a b (μ ∘ φ) ν := by
  have : LocallyCompactSpace (Set.Ioo a b) := isOpen_Ioo.locallyCompactSpace
  have hM_nn : 0 ≤ M := ((μ 0).radonNorm_nonneg).trans (hM 0)
  have hpart_le (n : ℕ) : (μ n).toJordanDecomposition.posPart Set.univ ≤ ENNReal.ofReal M ∧
      (μ n).toJordanDecomposition.negPart Set.univ ≤ ENNReal.ofReal M := by
    have hsum : (μ n).toJordanDecomposition.posPart.real Set.univ +
        (μ n).toJordanDecomposition.negPart.real Set.univ ≤ M := by
      rw [← measureReal_add_apply, ← SignedMeasure.totalVariation, ← SignedMeasure.radonNorm_def]
      exact hM n
    have hp : (μ n).toJordanDecomposition.posPart.real Set.univ ≤ M :=
      (le_add_of_nonneg_right measureReal_nonneg).trans hsum
    have hn : (μ n).toJordanDecomposition.negPart.real Set.univ ≤ M :=
      (le_add_of_nonneg_left measureReal_nonneg).trans hsum
    exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hp,
      by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hn⟩
  obtain ⟨ν₁, φ₁, _, hν₁_fin, hν₁_mass, hφ₁_mono, hφ₁_lim⟩ :=
    exists_subseq_vague_tendsto (fun n ↦ (μ n).toJordanDecomposition.posPart)
      ENNReal.ofReal_ne_top (fun n ↦ (hpart_le n).1)
  obtain ⟨ν₂, φ₂, _, hν₂_fin, hν₂_mass, hφ₂_mono, hφ₂_lim⟩ :=
    exists_subseq_vague_tendsto (fun n ↦ (μ (φ₁ n)).toJordanDecomposition.negPart)
      ENNReal.ofReal_ne_top (fun n ↦ (hpart_le (φ₁ n)).2)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  let ν : SignedMeasure (Set.Ioo a b) := ν₁.toSignedMeasure - ν₂.toSignedMeasure
  have htoSigned (ρ : Measure (Set.Ioo a b)) [IsFiniteMeasure ρ] :
      (∀ f : C₀(Set.Ioo a b, ℝ), ρ.toSignedMeasure.toC0DualCLM f = ∫ x, f x ∂ρ) ∧
        ρ.toSignedMeasure.radonNorm = ρ.real Set.univ := by
    have hjd : ρ.toSignedMeasure.toJordanDecomposition =
        ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
    exact ⟨fun f ↦ by simp [SignedMeasure.toC0DualCLM_apply, hjd],
      by simp [SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, hjd]⟩
  have hν_cc (g : C_c(Set.Ioo a b, ℝ)) :
      Tendsto (fun n ↦ (μ (φ n)).toC0DualCLM (ccToC0 g)) atTop (𝓝 (ν.toC0DualCLM (ccToC0 g))) := by
    have hsub := ((hφ₁_lim g).comp hφ₂_mono.tendsto_atTop).sub (hφ₂_lim g)
    have hlim_eq : ν.toC0DualCLM (ccToC0 g) = (∫ x, g x ∂ν₁) - ∫ x, g x ∂ν₂ := by
      change (ν₁.toSignedMeasure - ν₂.toSignedMeasure).toC0DualCLM (ccToC0 g) = _
      rw [map_sub, sub_apply, (htoSigned ν₁).1, (htoSigned ν₂).1]; rfl
    rw [hlim_eq]; exact hsub
  have hν_radon_pre : ν.radonNorm ≤ 2 * M := by
    have h1 : ν₁.toSignedMeasure.radonNorm ≤ M := by
      rw [(htoSigned ν₁).2, measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hν₁_mass).trans_eq
        (ENNReal.toReal_ofReal hM_nn)
    have h2 : ν₂.toSignedMeasure.radonNorm ≤ M := by
      rw [(htoSigned ν₂).2, measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hν₂_mass).trans_eq
        (ENNReal.toReal_ofReal hM_nn)
    exact (ν₁.toSignedMeasure.radonNorm_sub_le ν₂.toSignedMeasure).trans (by linarith)
  have hws : TendstoWeakStarIoo a b (μ ∘ φ) ν := by
    intro f; rw [Metric.tendsto_atTop]; intro ε hε
    set δ := ε / (3 * (3 * M + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨g, hg⟩ := exists_cc_approx_c0 f hδ
    have hfg : ‖f - ccToC0 g‖ ≤ δ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hδ.le]
      intro x; change |f x - g x| ≤ δ; exact hg x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hν_cc g) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : |(μ (φ n)).toC0DualCLM (f - ccToC0 g)| ≤ M * δ := by
      rw [← Real.norm_eq_abs]
      exact ((μ (φ n)).toC0DualCLM.le_opNorm _).trans
        (mul_le_mul ((SignedMeasure.norm_toC0DualCLM_le _).trans (hM (φ n))) hfg
          (norm_nonneg _) hM_nn)
    have h2 : |ν.toC0DualCLM (f - ccToC0 g)| ≤ 2 * M * δ := by
      rw [← Real.norm_eq_abs]
      exact (ν.toC0DualCLM.le_opNorm _).trans
        (mul_le_mul ((SignedMeasure.norm_toC0DualCLM_le _).trans hν_radon_pre) hfg
          (norm_nonneg _) (by linarith))
    have h3 : |(μ (φ n)).toC0DualCLM (ccToC0 g) - ν.toC0DualCLM (ccToC0 g)| < ε / 3 := by
      have hdist := hN n hn; rwa [Real.dist_eq] at hdist
    have hMδ : 3 * M * δ < ε / 3 :=
      (mul_lt_mul_of_pos_right (lt_add_one _) hδ).trans_eq (by dsimp [δ]; field_simp)
    rw [Real.dist_eq]; change |(μ (φ n)).toC0DualCLM f - ν.toC0DualCLM f| < ε
    rw [show (μ (φ n)).toC0DualCLM f - ν.toC0DualCLM f =
        (μ (φ n)).toC0DualCLM (f - ccToC0 g) +
        (((μ (φ n)).toC0DualCLM (ccToC0 g) - ν.toC0DualCLM (ccToC0 g)) -
          ν.toC0DualCLM (f - ccToC0 g)) by
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]; ring]
    exact (abs_add_le _ _).trans_lt ((add_le_add_right (abs_sub _ _) _).trans_lt (by linarith))
  refine ⟨ν, φ, hφ_mono, (radonNorm_le_liminf_of_tendstoWeakStarIoo hws).trans ?_, hws⟩
  exact liminf_le_of_le ⟨0, Filter.eventually_map.mpr
    (Filter.Eventually.of_forall fun _ ↦ (μ _).radonNorm_nonneg)⟩ fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists; exact hn.trans (hM (φ n))

end WeakStarAndConvergence

/-! ### 3. Non-vacuity witnesses on `(0, 1)` -/

section Witnesses

/-- Every shifted point `1/2 + 1/(n + 3)` lies strictly inside `(0, 1)`. -/
theorem shiftedPoint_mem_Ioo (n : ℕ) : (1 : ℝ) / 2 + 1 / ((n : ℝ) + 3) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hinv : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The midpoint `1/2` lies strictly inside `(0, 1)`. -/
theorem midPoint_mem_Ioo : (1 : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by norm_num

/-- Shifted Dirac mass `δ_{1/2 + 1/(n+3)}` on `(0, 1)`. -/
def shiftedDiracIoo (n : ℕ) : SignedMeasure (Set.Ioo (0 : ℝ) 1) :=
  (Measure.dirac (⟨(1 : ℝ) / 2 + 1 / ((n : ℝ) + 3), shiftedPoint_mem_Ioo n⟩ :
    Set.Ioo (0 : ℝ) 1)).toSignedMeasure

/-- Midpoint Dirac mass `δ_{1/2}` on `(0, 1)`. -/
def midDiracIoo : SignedMeasure (Set.Ioo (0 : ℝ) 1) :=
  (Measure.dirac (⟨(1 : ℝ) / 2, midPoint_mem_Ioo⟩ : Set.Ioo (0 : ℝ) 1)).toSignedMeasure

private lemma dirac_radonNorm {α : Type*} [MeasurableSpace α] (x : α) :
    (Measure.dirac x).toSignedMeasure.radonNorm = 1 := by
  have hjd : (Measure.dirac x).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac x, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, hjd, measureReal_def]

/-- Each shifted Dirac mass `shiftedDiracIoo n` has unit total-variation norm. -/
theorem radonNorm_shiftedDiracIoo (n : ℕ) : (shiftedDiracIoo n).radonNorm = 1 := dirac_radonNorm _

/-- The midpoint Dirac mass `midDiracIoo` has unit total-variation norm. -/
theorem radonNorm_midDiracIoo : midDiracIoo.radonNorm = 1 := dirac_radonNorm _

/-- Quantitative flat-norm bound `flatNormIoo 0 1 (δ_{1/2 + 1/(n+3)} - δ_{1/2}) ≤ 1 / (n + 3)`. -/
theorem flatNormIoo_shiftedDiracIoo_sub_mid_le (n : ℕ) :
    flatNormIoo 0 1 (shiftedDiracIoo n - midDiracIoo) ≤ 1 / ((n : ℝ) + 3) := by
  refine flatNormIoo_le_iff.mpr fun φ hφ ↦ ?_
  rw [signedIntegralIoo_measure_sub
    (integrable_of_continuousOn_bounded hφ.continuous.continuousOn fun x _ ↦ hφ.2.1 x)
    (integrable_of_continuousOn_bounded hφ.continuous.continuousOn fun x _ ↦ hφ.2.1 x),
    shiftedDiracIoo, midDiracIoo, signedIntegralIoo_dirac, signedIntegralIoo_dirac]
  have hd := hφ.1.dist_le_mul ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 3)) ((1 : ℝ) / 2)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) :=
    div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, add_sub_cancel_left,
    abs_of_pos hpos] at hd
  exact hd

/-- `δ_{1/2 + 1/(n+3)} → δ_{1/2}` in the flat norm on `(0, 1)`. -/
theorem tendsto_flatNormIoo_shiftedDiracIoo :
    Tendsto (fun n ↦ flatNormIoo 0 1 (shiftedDiracIoo n - midDiracIoo)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
    refine h.congr fun n ↦ ?_; push_cast; ring_nf
  exact squeeze_zero (fun _ ↦ flatNormIoo_nonneg _) flatNormIoo_shiftedDiracIoo_sub_mid_le hlim

/-- `δ_{1/2 + 1/(n+3)} ⇀* δ_{1/2}` weakly-* in `M(0, 1)`. -/
theorem tendstoWeakStarIoo_shiftedDiracIoo :
    TendstoWeakStarIoo 0 1 shiftedDiracIoo midDiracIoo :=
  tendstoWeakStarIoo_of_tendsto_flatNormIoo tendsto_flatNormIoo_shiftedDiracIoo
    ⟨1, fun n ↦ (radonNorm_shiftedDiracIoo n).le⟩

/-- Separation from total-variation convergence: `(δ_{1/2 + 1/(n+3)} - δ_{1/2}).radonNorm = 2`. -/
theorem radonNorm_shiftedDiracIoo_sub_mid (n : ℕ) :
    (shiftedDiracIoo n - midDiracIoo).radonNorm = 2 := by
  let x : Set.Ioo (0 : ℝ) 1 := ⟨(1 : ℝ) / 2 + 1 / ((n : ℝ) + 3), shiftedPoint_mem_Ioo n⟩
  let y : Set.Ioo (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, midPoint_mem_Ioo⟩
  have hxy : x ≠ y := fun h ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) :=
      div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [congrArg Subtype.val h]
  have hms : Measure.dirac x ⟂ₘ Measure.dirac y :=
    ⟨{y}, measurableSet_singleton y,
      by simp [Measure.dirac_apply' _ (measurableSet_singleton y), hxy],
      by simp [Measure.dirac_apply' _ (measurableSet_singleton y).compl]⟩
  have hjd : (shiftedDiracIoo n - midDiracIoo).toJordanDecomposition =
      ⟨Measure.dirac x, Measure.dirac y, hms⟩ := SignedMeasure.toJordanDecomposition_eq rfl
  rw [SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, hjd, measureReal_add_apply,
    measureReal_def, measureReal_def]
  simp; norm_num

end Witnesses

end MeasureTheory
