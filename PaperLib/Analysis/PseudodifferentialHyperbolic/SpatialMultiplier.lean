module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform Smooth Spatial Multipliers on `H^r(ℝ^d, ℂ)` for All Real `r ≥ 0`

This module constructs bounded scalar spatial multiplication operators `M_a : H^r(ℝ^d, ℂ) →L[ℂ]
H^r(ℝ^d, ℂ)` (`TauCeti.spatialMulCLM`) for arbitrary real `r ≥ 0` and smooth functions
`a : ℝ^d → ℂ` of temperate growth whose derivatives through order `⌊r⌋₊ + 1` are uniformly bounded
by `M`, proving the sharp uniform operator-norm bound `‖M_a‖ ≤ (2 + d) ^ (⌊r⌋₊ + 1) * M`.

Integer orders follow by induction from the exact Bessel-potential recurrence
`‖u‖_{H^{r+1}}² = ‖u‖_{H^r}² + (2π)⁻² ∑_j ‖∂_{e_j} u‖_{H^r}²` and the Leibniz rule; arbitrary
fractional orders `r = k + θ` (`θ ∈ [0, 1]`) follow by Hadamard's three-lines theorem applied to
the entire `L²`-valued analytic family `z ↦ Λ^{±(k + z)}`.

## Main declarations

* `TauCeti.scalarMulL2`: bounded multiplication `L²(ℝ^d, ℂ) →L[ℂ] L²(ℝ^d, ℂ)` by a bounded
  continuous scalar function `a : ℝ^d → ℂ`.
* `TauCeti.spatialMulCLM`: bounded multiplication `H^r(ℝ^d, ℂ) →L[ℂ] H^r(ℝ^d, ℂ)` (`r ≥ 0`).
* `TauCeti.norm_spatialMulCLM_le`, `TauCeti.toDistr_spatialMulCLM`,
  `TauCeti.inclusion_spatialMulCLM`, `TauCeti.toLp_inclusion_spatialMulCLM`,
  `TauCeti.spatialMulCLM_add`, `TauCeti.spatialMulCLM_sub`, `TauCeti.spatialMulCLM_comp`.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution Set
open BesselPotentialSpace (inclusion besselLineDerivCLM toLpₗᵢ)
open EuclideanSpace (single)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  LineDeriv ContDiff Topology BoundedContinuousFunction

namespace TauCeti

/-! ### Section 1: Scalar `L²` multipliers -/

section ScalarMulL2

variable {d : ℕ}

/-- Package a bounded continuous scalar function `a : ℝ^d → ℂ` as a bounded continuous map into
`ℂ →L[ℂ] ℂ`. -/
private def scalarMulBCF (a : CoordinateSpace d → ℂ) (ha : Continuous a)
    (hbd : ∃ C, ∀ x, ‖a x‖ ≤ C) : CoordinateSpace d →ᵇ (ℂ →L[ℂ] ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ a x • ContinuousLinearMap.id ℂ ℂ)
    (ha.smul continuous_const)
    (max hbd.choose 0)
    fun x ↦ by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := ℂ))).trans
        ((hbd.choose_spec x).trans (le_max_left _ _))

/-- Pointwise multiplication by a bounded continuous scalar function `a : ℝ^d → ℂ` on
`L²(ℝ^d, ℂ)`. -/
def scalarMulL2 (a : CoordinateSpace d → ℂ) (ha : Continuous a)
    (hbd : ∃ C, ∀ x, ‖a x‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  (scalarMulBCF a ha hbd).mulLp volume 2 ENNReal.ofNat_ne_top

/-- Almost-everywhere pointwise action of `scalarMulL2`. -/
theorem coeFn_scalarMulL2 (a : CoordinateSpace d → ℂ) (ha : Continuous a)
    (hbd : ∃ C, ∀ x, ‖a x‖ ≤ C) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    (scalarMulL2 a ha hbd f : CoordinateSpace d → ℂ) =ᵐ[volume] fun x ↦ a x * f x := by
  filter_upwards [(scalarMulBCF a ha hbd).coeFn_mulLp ENNReal.ofNat_ne_top f] with x hx
  simpa [scalarMulBCF, scalarMulL2] using hx

/-- Sharp operator-norm bound for `scalarMulL2`. -/
theorem norm_scalarMulL2_le {a : CoordinateSpace d → ℂ} (ha : Continuous a)
    (hbd : ∃ C, ∀ x, ‖a x‖ ≤ C) {M : ℝ} (hM : 0 ≤ M) (hMa : ∀ x, ‖a x‖ ≤ M) :
    ‖scalarMulL2 a ha hbd‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_scalarMulL2 a ha hbd f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hMa x) (norm_nonneg _)

/-- `scalarMulL2` is characterized by its almost-everywhere pointwise action. -/
theorem scalarMulL2_eq_iff {a : CoordinateSpace d → ℂ} (ha : Continuous a)
    (hbd : ∃ C, ∀ x, ‖a x‖ ≤ C) {f g : Lp ℂ 2 (volume : Measure (CoordinateSpace d))} :
    scalarMulL2 a ha hbd f = g ↔ (fun x ↦ a x * f x) =ᵐ[volume] g :=
  ⟨fun h ↦ h ▸ (coeFn_scalarMulL2 a ha hbd f).symm,
    fun h ↦ Lp.ext ((coeFn_scalarMulL2 a ha hbd f).trans h)⟩

/-- `scalarMulL2` on a Schwartz function agrees with `SchwartzMap.smulLeftCLM`. -/
theorem scalarMulL2_toLp_schwartz {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    (hbd : ∃ C, ∀ x, ‖a x‖ ≤ C) (u : 𝓢(CoordinateSpace d, ℂ)) :
    scalarMulL2 a ha.1.continuous hbd (u.toLp 2) = (SchwartzMap.smulLeftCLM ℂ a u).toLp 2 := by
  rw [scalarMulL2_eq_iff]
  filter_upwards [u.coeFn_toLp (p := 2) (by norm_num) volume,
    (SchwartzMap.smulLeftCLM ℂ a u).coeFn_toLp (p := 2) (by norm_num) volume] with x hu hau
  rw [hu, hau, SchwartzMap.smulLeftCLM_apply_apply ha, smul_eq_mul]

/-- The Hilbert-space adjoint of `scalarMulL2 a` is `scalarMulL2 (star ∘ a)`. -/
theorem adjoint_scalarMulL2 {a : CoordinateSpace d → ℂ} (ha : Continuous a)
    (hbd : ∃ C, ∀ x, ‖a x‖ ≤ C) :
    ContinuousLinearMap.adjoint (scalarMulL2 a ha hbd) =
      scalarMulL2 (fun x ↦ star (a x)) ha.star
        (hbd.imp fun C hC x ↦ by simpa only [norm_star] using hC x) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarMulL2 (fun x ↦ star (a x)) ha.star
      (hbd.imp fun C hC x ↦ by simpa only [norm_star] using hC x) f,
    coeFn_scalarMulL2 a ha hbd g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_mul', star_star]
  ring

/-- `scalarMulL2` for the zero function vanishes. -/
@[simp]
theorem scalarMulL2_zero :
    scalarMulL2 (d := d) (fun _ ↦ (0 : ℂ)) continuous_const ⟨0, fun _ ↦ by simp⟩ = 0 := by
  ext1 f
  rw [scalarMulL2_eq_iff, zero_apply]
  filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
  rw [hx, zero_mul, Pi.zero_apply]

/-- `scalarMulL2` for the constant function `1` is the identity operator. -/
@[simp]
theorem scalarMulL2_one :
    scalarMulL2 (d := d) (fun _ ↦ (1 : ℂ)) continuous_const ⟨1, fun _ ↦ by simp⟩ =
      ContinuousLinearMap.id ℂ _ := by
  ext1 f
  rw [scalarMulL2_eq_iff, ContinuousLinearMap.id_apply]
  exact Eventually.of_forall fun x ↦ one_mul _

/-- `scalarMulL2` is additive in the multiplier function. -/
theorem scalarMulL2_add {a b : CoordinateSpace d → ℂ} (ha : Continuous a)
    (hb : Continuous b) (hba : ∃ C, ∀ x, ‖a x‖ ≤ C) (hbb : ∃ C, ∀ x, ‖b x‖ ≤ C) :
    scalarMulL2 (fun x ↦ a x + b x) (ha.add hb)
        ⟨hba.choose + hbb.choose, fun x ↦ (norm_add_le _ _).trans
          (add_le_add (hba.choose_spec x) (hbb.choose_spec x))⟩ =
      scalarMulL2 a ha hba + scalarMulL2 b hb hbb := by
  ext1 f
  rw [scalarMulL2_eq_iff, add_apply]
  filter_upwards [Lp.coeFn_add (scalarMulL2 a ha hba f) (scalarMulL2 b hb hbb f),
    coeFn_scalarMulL2 a ha hba f, coeFn_scalarMulL2 b hb hbb f] with x hadd hfa hfb
  rw [hadd, Pi.add_apply, hfa, hfb, add_mul]

/-- `scalarMulL2` is subtractive in the multiplier function. -/
theorem scalarMulL2_sub {a b : CoordinateSpace d → ℂ} (ha : Continuous a)
    (hb : Continuous b) (hba : ∃ C, ∀ x, ‖a x‖ ≤ C) (hbb : ∃ C, ∀ x, ‖b x‖ ≤ C) :
    scalarMulL2 (fun x ↦ a x - b x) (ha.sub hb)
        ⟨hba.choose + hbb.choose, fun x ↦ (norm_sub_le _ _).trans
          (add_le_add (hba.choose_spec x) (hbb.choose_spec x))⟩ =
      scalarMulL2 a ha hba - scalarMulL2 b hb hbb := by
  ext1 f
  rw [scalarMulL2_eq_iff, sub_apply]
  filter_upwards [Lp.coeFn_sub (scalarMulL2 a ha hba f) (scalarMulL2 b hb hbb f),
    coeFn_scalarMulL2 a ha hba f, coeFn_scalarMulL2 b hb hbb f] with x hsub hfa hfb
  rw [hsub, Pi.sub_apply, hfa, hfb, sub_mul]

/-- `scalarMulL2` composes by pointwise multiplication. -/
theorem scalarMulL2_comp {a b : CoordinateSpace d → ℂ} (ha : Continuous a)
    (hb : Continuous b) (hba : ∃ C, ∀ x, ‖a x‖ ≤ C) (hbb : ∃ C, ∀ x, ‖b x‖ ≤ C) :
    (scalarMulL2 a ha hba).comp (scalarMulL2 b hb hbb) =
      scalarMulL2 (fun x ↦ a x * b x) (ha.mul hb)
        ⟨max hba.choose 0 * max hbb.choose 0, fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hba.choose_spec x).trans (le_max_left _ _))
            ((hbb.choose_spec x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)⟩ := by
  ext1 f
  symm
  rw [scalarMulL2_eq_iff, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_scalarMulL2 a ha hba (scalarMulL2 b hb hbb f),
    coeFn_scalarMulL2 b hb hbb f] with x hfa hfb
  rw [hfa, hfb, mul_assoc]

end ScalarMulL2

/-! ### Section 2: Exact `H^{r+1}` recurrence and integer-order bounds -/

section IntegerMultiplier

variable {d : ℕ}

/-- Uniform integer-order smooth spatial multiplier estimate on Schwartz functions:
`‖a • u‖_{H^k} ≤ (2 + d) ^ k * M * ‖u‖_{H^k}` whenever `‖D^j a‖_∞ ≤ M` for all `j ≤ k`. -/
private lemma norm_toBesselPotentialSpaceCLM_smulLeft_nat_le :
    ∀ (k : ℕ) {a : CoordinateSpace d → ℂ} (_ha : a.HasTemperateGrowth) {M : ℝ} (_hM : 0 ≤ M)
      (_hbd : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) (u : 𝓢(CoordinateSpace d, ℂ)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (SchwartzMap.smulLeftCLM ℂ a u)‖ ≤
        (2 + (d : ℝ)) ^ k * M * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖
  | 0, a, ha, M, hM, hbd, u => by
    rw [Nat.cast_zero, pow_zero, one_mul, ← BesselPotentialSpace.norm_toLp_eq,
      ← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(SchwartzMap.smulLeftCLM ℂ a u).coeFn_toLp (p := 2) (by norm_num) volume,
      u.coeFn_toLp (p := 2) (by norm_num) volume] with x hau hu
    rw [hau, hu, SchwartzMap.smulLeftCLM_apply_apply ha, norm_smul]
    exact mul_le_mul_of_nonneg_right (by simpa using hbd 0 le_rfl x) (norm_nonneg _)
  | k + 1, a, ha, M, hM, hbd, u => by
    have hCk : 0 ≤ (2 + (d : ℝ)) ^ k * M := by positivity
    have hCsucc : 0 ≤ (2 + (d : ℝ)) ^ (k + 1) * M := by positivity
    have hrec (v : 𝓢(CoordinateSpace d, ℂ)) :
        ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 v‖ ^ 2 =
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 v‖ ^ 2 +
            ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (∂_{single j (1 : ℝ)} v)‖ ^ 2 := by
      simpa only [EuclideanSpace.basisFun_apply, inv_pow] using
        SchwartzMap.norm_toBesselPotentialSpaceCLM_add_one_sq (EuclideanSpace.basisFun (Fin d) ℝ)
          (k : ℝ) v
    rw [Nat.cast_succ]
    refine le_of_sq_le_sq ?_ (mul_nonneg hCsucc (norm_nonneg _))
    rw [hrec]
    have h0 : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (SchwartzMap.smulLeftCLM ℂ a u)‖ ^ 2 ≤
        ((2 + (d : ℝ)) ^ k * M) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_toBesselPotentialSpaceCLM_smulLeft_nat_le k ha hM
          (fun j hj ↦ hbd j (Nat.le_succ_of_le hj)) u) 2
    have hderiv : ∀ j : Fin d,
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ a u))‖ ^ 2 ≤
          2 * ((2 + (d : ℝ)) ^ k * M) ^ 2 *
            (‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
                (∂_{single j (1 : ℝ)} u)‖ ^ 2) := fun j ↦ by
      rw [SchwartzMap.lineDerivOp_smulLeftCLM u ha, map_add]
      have hda_bd : ∀ i ≤ k, ∀ x,
          ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x‖ ≤ M := fun i hi x ↦ by
        refine (ha.1.norm_iteratedFDeriv_fderiv_apply_le (by simp) (single j (1 : ℝ)) x).trans ?_
        have hns : ‖single j (1 : ℝ)‖ = 1 :=
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 j
        rw [hns, mul_one]
        exact hbd (i + 1) (Nat.succ_le_succ hi) x
      have h1 := norm_toBesselPotentialSpaceCLM_smulLeft_nat_le k
        (ha.fderiv_apply (single j (1 : ℝ))) hM hda_bd u
      have h2 := norm_toBesselPotentialSpaceCLM_smulLeft_nat_le k ha hM
        (fun i hi ↦ hbd i (Nat.le_succ_of_le hi)) (∂_{single j (1 : ℝ)} u)
      set A := ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) u)‖
      set B := ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} u))‖
      have htr : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) u) +
          SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} u))‖ ^ 2 ≤
          2 * A ^ 2 + 2 * B ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
          (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) u))
          (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} u)))) 2
        nlinarith [sq_nonneg (A - B)]
      have hA2 : A ^ 2 ≤ ((2 + (d : ℝ)) ^ k * M) ^ 2 *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hB2 : B ^ 2 ≤ ((2 + (d : ℝ)) ^ k * M) ^ 2 *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (∂_{single j (1 : ℝ)} u)‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
    have hinv_le : ((2 * π) ^ 2)⁻¹ ≤ 1 := by
      have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hsum : ∑ j : Fin d,
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ a u))‖ ^ 2 ≤
        2 * ((2 + (d : ℝ)) ^ k * M) ^ 2 *
          ((d : ℝ) * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 +
            ∑ j : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (∂_{single j (1 : ℝ)} u)‖ ^ 2) := by
      refine (Finset.sum_le_sum fun j _ ↦ hderiv j).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    set S₀ := ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2
    set S₁ := ∑ j : Fin d, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
      (∂_{single j (1 : ℝ)} u)‖ ^ 2
    have hS₀ : 0 ≤ S₀ := sq_nonneg _
    have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcomb : ((2 + (d : ℝ)) ^ k * M) ^ 2 * S₀ +
        ((2 * π) ^ 2)⁻¹ * (2 * ((2 + (d : ℝ)) ^ k * M) ^ 2 * ((d : ℝ) * S₀ + S₁)) ≤
        ((2 + (d : ℝ)) ^ (k + 1) * M) ^ 2 * (S₀ + ((2 * π) ^ 2)⁻¹ * S₁) := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hfactor : ((2 + (d : ℝ)) ^ (k + 1) * M) ^ 2 =
          ((2 + (d : ℝ)) ^ k * M) ^ 2 * (2 + (d : ℝ)) ^ 2 := by ring
      rw [hfactor]
      have h1 : 1 + 2 * (d : ℝ) * ((2 * π) ^ 2)⁻¹ ≤ (2 + (d : ℝ)) ^ 2 := by
        have : 2 * (d : ℝ) * ((2 * π) ^ 2)⁻¹ ≤ 2 * (d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
        nlinarith
      have h2 : (2 : ℝ) ≤ (2 + (d : ℝ)) ^ 2 := by nlinarith
      have hC2 : 0 ≤ ((2 + (d : ℝ)) ^ k * M) ^ 2 := sq_nonneg _
      have hinv0 : 0 ≤ ((2 * π) ^ 2)⁻¹ := by positivity
      nlinarith [mul_nonneg hC2 hS₀, mul_nonneg hC2 (mul_nonneg hinv0 hS₁)]
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (SchwartzMap.smulLeftCLM ℂ a u)‖ ^ 2 +
          ((2 * π) ^ 2)⁻¹ * ∑ j : Fin d,
            ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
              (∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ a u))‖ ^ 2
        ≤ ((2 + (d : ℝ)) ^ k * M) ^ 2 * S₀ +
            ((2 * π) ^ 2)⁻¹ * (2 * ((2 + (d : ℝ)) ^ k * M) ^ 2 * ((d : ℝ) * S₀ + S₁)) :=
          add_le_add h0 (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ ((2 + (d : ℝ)) ^ (k + 1) * M) ^ 2 * (S₀ + ((2 * π) ^ 2)⁻¹ * S₁) := hcomb
      _ = ((2 + (d : ℝ)) ^ (k + 1) * M *
            ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u‖) ^ 2 := by
          conv_rhs => rw [mul_pow, hrec]

/-- Integer-order bounded spatial multiplier `H^k(ℝ^d, ℂ) →L[ℂ] H^k(ℝ^d, ℂ)`. -/
private def spatialMulNatCLM (k : ℕ) {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) :
    H^{(k : ℝ)}(CoordinateSpace d, ℂ) →L[ℂ] H^{(k : ℝ)}(CoordinateSpace d, ℂ) :=
  (exists_sobolevExtension_norm_le_of_schwartz_bound (s := (k : ℝ))
    (C := (2 + (d : ℝ)) ^ k * M) (by positivity)
    ((SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2).toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ a).toLinearMap)
    fun u ↦ norm_toBesselPotentialSpaceCLM_smulLeft_nat_le k ha hM hbd u).choose

private lemma spatialMulNatCLM_schwartz (k : ℕ) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) (u : 𝓢(CoordinateSpace d, ℂ)) :
    spatialMulNatCLM k ha hM hbd (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (SchwartzMap.smulLeftCLM ℂ a u) :=
  (exists_sobolevExtension_norm_le_of_schwartz_bound (s := (k : ℝ))
    (C := (2 + (d : ℝ)) ^ k * M) (by positivity)
    ((SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2).toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ a).toLinearMap)
    fun u ↦ norm_toBesselPotentialSpaceCLM_smulLeft_nat_le k ha hM hbd u).choose_spec.1 u

private lemma norm_spatialMulNatCLM_le (k : ℕ) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) :
    ‖spatialMulNatCLM k ha hM hbd‖ ≤ (2 + (d : ℝ)) ^ k * M :=
  (exists_sobolevExtension_norm_le_of_schwartz_bound (s := (k : ℝ))
    (C := (2 + (d : ℝ)) ^ k * M) (by positivity)
    ((SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2).toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ a).toLinearMap)
    fun u ↦ norm_toBesselPotentialSpaceCLM_smulLeft_nat_le k ha hM hbd u).choose_spec.2

private lemma toLp_inclusion_spatialMulNatCLM (k : ℕ) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) (u : H^{(k : ℝ)}(CoordinateSpace d, ℂ)) :
    (inclusion (Nat.cast_nonneg k) (spatialMulNatCLM k ha hM hbd u)).toLp =
      scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le k) x⟩
        ((inclusion (Nat.cast_nonneg k) u).toLp) := by
  let L₁ : H^{(k : ℝ)}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (toLpₗᵢ (CoordinateSpace d) ℂ 0 2).toLinearIsometry.toContinuousLinearMap ∘L
      inclusion (Nat.cast_nonneg k) ∘L spatialMulNatCLM k ha hM hbd
  let L₂ : H^{(k : ℝ)}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le k) x⟩ ∘L
      (toLpₗᵢ (CoordinateSpace d) ℂ 0 2).toLinearIsometry.toContinuousLinearMap ∘L
      inclusion (Nat.cast_nonneg k)
  have hEq : L₁ = L₂ :=
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply,
        spatialMulNatCLM_schwartz, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      exact (scalarMulL2_toLp_schwartz ha _ φ).symm
  simpa [L₁, L₂] using congrArg (fun T ↦ T u) hEq

end IntegerMultiplier

/-! ### Section 3: Hadamard three-lines interpolation and `spatialMulCLM` for all `r ≥ 0` -/

section HadamardInterpolation

variable {d : ℕ}

/-- Pointwise complex conjugation on `L²(ℝ^d, ℂ)`. -/
private def conjLp (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  Complex.conjCLE.toContinuousLinearMap.compLp f

private lemma coeFn_conjLp (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    (conjLp f : CoordinateSpace d → ℂ) =ᵐ[volume] fun x ↦ star (f x) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f] with x hx
  exact hx

private lemma norm_conjLp (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ‖conjLp f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_conjLp f] with x hx
    simp [hx]
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_conjLp f] with x hx
    simp [hx]

/-- Continuous `ℂ`-bilinear `L²` pairing `B(f, g) = ∫ x, f x * g x`. -/
private def l2BilinCLM :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun f :=
        { toFun g := ⟪conjLp f, g⟫_ℂ
          map_add' g₁ g₂ := inner_add_right _ _ _
          map_smul' c g := by simp [inner_smul_right] }
      map_add' f₁ f₂ := by
        ext g
        have hadd : conjLp (f₁ + f₂) = conjLp f₁ + conjLp f₂ := by
          refine Lp.ext ?_
          filter_upwards [coeFn_conjLp (f₁ + f₂), Lp.coeFn_add f₁ f₂,
            Lp.coeFn_add (conjLp f₁) (conjLp f₂), coeFn_conjLp f₁, coeFn_conjLp f₂] with
            x hc h12 hadd hc1 hc2
          rw [hc, h12, hadd, Pi.add_apply, Pi.add_apply, hc1, hc2, star_add]
        simp [hadd, inner_add_left]
      map_smul' c f := by
        ext g
        have hsmul : conjLp (c • f) = star c • conjLp f := by
          refine Lp.ext ?_
          filter_upwards [coeFn_conjLp (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_smul (star c) (conjLp f), coeFn_conjLp f] with x hc hcf hsf hcf'
          rw [hc, hcf, hsf, Pi.smul_apply, Pi.smul_apply, hcf', smul_eq_mul, smul_eq_mul,
            star_mul', mul_comm]
        simp [hsmul, inner_smul_left] }
    1 fun f g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (norm_inner_le_norm (conjLp f) g).trans_eq (by rw [norm_conjLp])

private lemma l2BilinCLM_apply (f g : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    l2BilinCLM f g = ∫ x : CoordinateSpace d, f x * g x := by
  change ⟪conjLp f, g⟫_ℂ = ∫ x : CoordinateSpace d, f x * g x
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLp f] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

private lemma norm_l2BilinCLM_apply_le (f g : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ‖l2BilinCLM f g‖ ≤ ‖f‖ * ‖g‖ := by
  change ‖⟪conjLp f, g⟫_ℂ‖ ≤ ‖f‖ * ‖g‖
  exact (norm_inner_le_norm (conjLp f) g).trans_eq (by rw [norm_conjLp])

/-- Fourier reflection identity for `conjLp`: `𝓕 (conjLp f) ξ = star (𝓕 f (-ξ))` a.e. -/
private lemma fourier_conjLp_ae_eq (f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((𝓕 (conjLp f) : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ)
      =ᵐ[volume] fun ξ ↦ star ((𝓕 f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) (-ξ)) := by
  let negMeas : MeasurePreserving (fun ξ : CoordinateSpace d ↦ -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  let negLp : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℝ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun ξ : CoordinateSpace d ↦ -ξ)
      negMeas).toContinuousLinearMap.restrictScalars ℝ
  let conjCLM : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℝ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
  let Fclm : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) →L[ℝ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).toLinearIsometry
      |>.toContinuousLinearMap.restrictScalars ℝ
  let T₁ := Fclm.comp conjCLM
  let T₂ := conjCLM.comp (negLp.comp Fclm)
  have hT : T₁ = T₂ := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    have hdense := SchwartzMap.denseRange_toLpCLM (E := CoordinateSpace d) (F := ℂ)
      (μ := (volume : Measure (CoordinateSpace d))) (p := 2) ENNReal.ofNat_ne_top
    refine congrFun (hdense.equalizer T₁.continuous T₂.continuous (funext fun φ ↦ ?_)) g
    have hconjφ : conjCLM (φ.toLp 2) =
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2 := by
      refine Lp.ext ?_
      filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (φ.toLp 2),
        φ.coeFn_toLp (p := 2) (by norm_num) volume,
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap).coeFn_toLp (p := 2) (by norm_num)
          volume] with x h1 h2 h3
      rw [h3]
      change ((Complex.conjCLE.toContinuousLinearMap.compLp (φ.toLp 2) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) x =
          Complex.conjCLE (φ x)
      rw [h1, h2]
      rfl
    have hT1 : T₁ (φ.toLp 2) =
        (𝓕 (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)).toLp 2 := by
      change 𝓕 (conjCLM (φ.toLp 2)) = _
      rw [hconjφ, SchwartzMap.toLp_fourier_eq]
    have hT2 : T₂ (φ.toLp 2) =
        (𝓕 (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)).toLp 2 := by
      refine Lp.ext ?_
      have hneg : (negLp ((𝓕 φ).toLp 2) : CoordinateSpace d → ℂ) =ᵐ[volume] fun ξ ↦ 𝓕 φ (-ξ) := by
        filter_upwards [Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2) negMeas,
          negMeas.quasiMeasurePreserving.ae ((𝓕 φ).coeFn_toLp (p := 2) (by norm_num) volume)] with
          ξ h1 h2
        simpa [negLp, Function.comp_apply] using h1.trans h2
      filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (negLp (𝓕 (φ.toLp 2))),
        hneg, (𝓕 (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)).coeFn_toLp (p := 2)
          (by norm_num) volume] with ξ h1 h2 h3
      have hfour_eq : 𝓕 (φ.toLp 2) = (𝓕 φ).toLp 2 := SchwartzMap.toLp_fourier_eq φ
      rw [h3]
      have hT2_xi : (T₂ (φ.toLp 2) : CoordinateSpace d → ℂ) ξ =
          Complex.conjCLE ((negLp (𝓕 (φ.toLp 2)) : CoordinateSpace d → ℂ) ξ) := h1
      rw [hT2_xi, hfour_eq, h2, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
        Real.fourier_eq', Real.fourier_eq']
      change star (∫ x : CoordinateSpace d,
          Complex.exp (((-2 * π * ⟪x, -ξ⟫ : ℝ) : ℂ) * Complex.I) • φ x) =
        ∫ x : CoordinateSpace d,
          Complex.exp (((-2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) •
            (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap) x
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, smul_eq_mul, map_mul, ← Complex.exp_conj]
      congr 2
      simp [inner_neg_right, map_ofNat]
    simpa [SchwartzMap.toLpCLM_apply] using hT1.trans hT2.symm
  have hfg : T₁ f = T₂ f := congrArg (fun T ↦ T f) hT
  have h1 : T₁ f = 𝓕 (conjLp f) := rfl
  rw [← h1, hfg]
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (negLp (𝓕 f)),
    Lp.coeFn_compMeasurePreserving (𝓕 f) negMeas] with ξ hc hn
  have hstep : (T₂ f : CoordinateSpace d → ℂ) ξ =
      Complex.conjCLE ((negLp (𝓕 f) : CoordinateSpace d → ℂ) ξ) := hc
  rw [hstep, show (negLp (𝓕 f) : CoordinateSpace d → ℂ) ξ =
      ((𝓕 f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) (-ξ) from hn]
  rfl

/-- Plancherel identity for `l2BilinCLM`:
`l2BilinCLM f g = ∫ ξ, 𝓕 f (-ξ) * 𝓕 g ξ`. -/
private lemma l2BilinCLM_eq_integral_fourier (f g : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    l2BilinCLM f g = ∫ ξ : CoordinateSpace d,
      ((𝓕 f : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) (-ξ) *
        ((𝓕 g : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) ξ := by
  change ⟪conjLp f, g⟫_ℂ = _
  rw [← Lp.inner_fourier_eq (conjLp f) g, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_conjLp_ae_eq f] with ξ hξ
  rw [hξ, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

/-- Elementary quadratic remainder bound `‖exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * exp ‖w‖` for `w : ℂ`. -/
private lemma norm_cexp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have h1 : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * w))
        (w * Complex.exp ((t : ℂ) * w)) t := fun t _ ↦ by
      have hmul : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_comm] using hmul.cexp
    have hcont : Continuous (fun τ : ℝ ↦ w * Complex.exp ((τ : ℂ) * w)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    simp
  have h2 : Complex.exp w - 1 - w =
      ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := by
    have hsub : Complex.exp w - 1 - w =
        (∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w)) - ∫ _ in (0 : ℝ)..1, w := by
      rw [h1]; simp
    rw [hsub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun τ : ℝ ↦ w * Complex.exp ((τ : ℂ) * w)).intervalIntegrable 0 1)
      intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h2]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := fun t ht ↦ by
    have hinner : Complex.exp ((t : ℂ) * w) - 1 =
        ∫ s in (0 : ℝ)..t, w * Complex.exp ((s : ℂ) * w) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun σ : ℝ ↦ Complex.exp ((σ : ℂ) * w))
          (w * Complex.exp ((s : ℂ) * w)) s := fun s _ ↦ by
        have hmul : HasDerivAt (fun σ : ℝ ↦ (σ : ℂ) * w) w s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
        simpa [mul_comm] using hmul.cexp
      have hc : Continuous fun σ : ℝ ↦ w * Complex.exp ((σ : ℂ) * w) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)]
      simp
    have hbd_sub : ‖Complex.exp ((t : ℂ) * w) - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
      rw [hinner]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖ * Real.exp ‖w‖)
        fun s hs ↦ ?_).trans ?_
      · rw [uIoc_of_le ht.1] at hs
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
        calc ((s : ℂ) * w).re ≤ ‖(s : ℂ) * w‖ := Complex.re_le_norm _
          _ = |s| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = s * ‖w‖ := by rw [abs_of_pos hs.1]
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hs.2.trans ht.2) (norm_nonneg w)
          _ = ‖w‖ := one_mul _
      · rw [sub_zero, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_right (by positivity) ht.2
    calc ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖
        = ‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖ := norm_mul _ _
      _ ≤ ‖w‖ * (‖w‖ * Real.exp ‖w‖) := mul_le_mul_of_nonneg_left hbd_sub (norm_nonneg w)
      _ = ‖w‖ ^ 2 * Real.exp ‖w‖ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖ ^ 2 * Real.exp ‖w‖)
    fun t ht ↦ ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  exact hpt t ⟨ht.1.le, ht.2⟩

/-- Pointwise bound `0 ≤ log (1 + ‖ξ‖²) ≤ 1 + ‖ξ‖²`. -/
private lemma log_one_add_norm_sq_le (ξ : CoordinateSpace d) :
    0 ≤ Real.log (1 + ‖ξ‖ ^ 2) ∧ Real.log (1 + ‖ξ‖ ^ 2) ≤ 1 + ‖ξ‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨Real.log_nonneg h1, (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩

private lemma continuous_log_one_add_norm_sq :
    Continuous (fun ξ : CoordinateSpace d ↦ Real.log (1 + ‖ξ‖ ^ 2)) :=
  (by fun_prop : Continuous fun ξ : CoordinateSpace d ↦ 1 + ‖ξ‖ ^ 2).log fun ξ ↦
    (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'

private lemma continuous_complexBesselWeight (s : ℂ) :
    Continuous (fun ξ : CoordinateSpace d ↦
      Complex.exp ((s / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ))) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_log_one_add_norm_sq))

/-- `MemLp` of `ξ ↦ exp((s/2) log(1 + ‖ξ‖²)) * 𝓕 ψ ξ` in `L²` for every Schwartz `ψ` and `s : ℂ`. -/
private lemma memLp_complexBesselWeight_mul_fourier (ψ : 𝓢(CoordinateSpace d, ℂ)) (s : ℂ) :
    MemLp (fun ξ : CoordinateSpace d ↦
      Complex.exp ((s / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) * 𝓕 ψ ξ) 2 volume := by
  have hm := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s.re ψ 2 (by norm_num)
  refine hm.of_le ((continuous_complexBesselWeight s).mul (𝓕 ψ).continuous).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [norm_mul, Complex.norm_exp, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le]
  have hre : ((s / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)).re =
      (s.re / 2) * Real.log (1 + ‖ξ‖ ^ 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  rw [hre, mul_comm (s.re / 2), ← Real.rpow_def_of_pos hpos]

/-- Fourier-side analytic family `Ψ(s) := (ξ ↦ exp((s/2) log(1 + ‖ξ‖²)) 𝓕 ψ ξ) ∈ L²`. -/
private def complexBesselFourierLp (ψ : 𝓢(CoordinateSpace d, ℂ)) (s : ℂ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  (memLp_complexBesselWeight_mul_fourier ψ s).toLp _

/-- Physical-space analytic family `Λ^s ψ := 𝓕⁻ (complexBesselFourierLp ψ s) ∈ L²`. -/
private def complexBesselLp (ψ : 𝓢(CoordinateSpace d, ℂ)) (s : ℂ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).symm (complexBesselFourierLp ψ s)

private lemma fourier_complexBesselLp (ψ : 𝓢(CoordinateSpace d, ℂ)) (s : ℂ) :
    𝓕 (complexBesselLp ψ s) = complexBesselFourierLp ψ s :=
  (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).apply_symm_apply _

private lemma norm_complexBesselLp_eq (ψ : 𝓢(CoordinateSpace d, ℂ)) (s : ℂ) :
    ‖complexBesselLp ψ s‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM s.re 2 ψ‖ := by
  rw [complexBesselLp, LinearIsometryEquiv.norm_map, complexBesselFourierLp,
    SchwartzMap.norm_toBesselPotentialSpaceCLM, Lp.norm_toLp]
  congr 1
  refine eLpNorm_congr_norm_ae
    ((continuous_complexBesselWeight s).mul (𝓕 ψ).continuous).aestronglyMeasurable
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s.re ψ 2
      (by norm_num)).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [norm_mul, Complex.norm_exp, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le]
  have hre : ((s / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)).re =
      (s.re / 2) * Real.log (1 + ‖ξ‖ ^ 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  rw [hre, mul_comm (s.re / 2), ← Real.rpow_def_of_pos hpos]

private lemma hasTemperateGrowth_besselWeight (r : ℝ) :
    (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace d) (r / 2))

/-- For real `r`, `complexBesselLp ψ (r : ℂ)` is `(toBesselPotentialSpaceCLM r 2 ψ).toLp`. -/
private lemma complexBesselLp_ofReal (ψ : 𝓢(CoordinateSpace d, ℂ)) (r : ℝ) :
    complexBesselLp ψ (r : ℂ) = (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ).toLp := by
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
  change 𝓕 (complexBesselLp ψ (r : ℂ)) = 𝓕 (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ).toLp
  rw [fourier_complexBesselLp, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_fourier_eq, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [(memLp_complexBesselWeight_mul_fourier ψ (r : ℂ)).coeFn_toLp,
    (SchwartzMap.smulLeftCLM ℂ (fun x : CoordinateSpace d ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (𝓕 ψ)).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2
  dsimp only [complexBesselFourierLp]
  rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_besselWeight r), smul_eq_mul]
  congr 1
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [show ((r : ℂ) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ) =
      (((r / 2) * Real.log (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, mul_comm (r / 2), ← Real.rpow_def_of_pos hpos]

/-- `s ↦ complexBesselLp ψ s` is entire as a map `ℂ → L²(ℝ^d, ℂ)`. -/
private lemma differentiable_complexBesselLp (ψ : 𝓢(CoordinateSpace d, ℂ)) :
    Differentiable ℂ (complexBesselLp ψ) := by
  suffices hF : Differentiable ℂ (complexBesselFourierLp ψ) by
    exact (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).symm
      |>.toContinuousLinearEquiv.differentiable.comp hF
  intro s₀
  have hmd : MemLp (fun ξ : CoordinateSpace d ↦
      ((Real.log (1 + ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) *
        Complex.exp ((s₀ / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) * 𝓕 ψ ξ) 2 volume := by
    have hm := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (s₀.re + 2) ψ 2 (by norm_num)
    have hcont : Continuous (fun ξ : CoordinateSpace d ↦
        ((Real.log (1 + ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp ((s₀ / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) * 𝓕 ψ ξ) :=
      ((Complex.continuous_ofReal.comp (continuous_log_one_add_norm_sq.div_const 2)).mul
        (continuous_complexBesselWeight s₀)).mul (𝓕 ψ).continuous
    refine hm.of_le hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hlog := log_one_add_norm_sq_le ξ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hlog.1]),
      Complex.norm_exp, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le]
    have hre : ((s₀ / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)).re =
        (s₀.re / 2) * Real.log (1 + ‖ξ‖ ^ 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    rw [hre, mul_comm (s₀.re / 2), ← Real.rpow_def_of_pos hpos]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ ((s₀.re + 2) / 2) =
        (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (s₀.re / 2) := by
      rw [show (s₀.re + 2) / 2 = 1 + s₀.re / 2 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [hpow]
    gcongr
    linarith [hlog.2]
  let D : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := hmd.toLp _
  refine HasDerivAt.differentiableAt (f' := D) ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM (s₀.re + 6) 2 ψ‖
  have hrem : ∀ h : ℂ, ‖h‖ ≤ 1 →
      ‖complexBesselFourierLp ψ (s₀ + h) - complexBesselFourierLp ψ s₀ - h • D‖ ≤
        C * ‖h‖ ^ 2 := fun h hh ↦ by
    let g₆ : CoordinateSpace d → ℂ :=
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s₀.re + 6) / 2) : ℝ) : ℂ) • 𝓕 ψ ξ
    have hdom : MemLp ((‖h‖ ^ 2 : ℝ) • g₆) 2 volume :=
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (s₀.re + 6) ψ 2
        (by norm_num)).const_smul (‖h‖ ^ 2)
    have hnorm_dom : ‖hdom.toLp _‖ = C * ‖h‖ ^ 2 := by
      rw [Lp.norm_toLp, eLpNorm_const_smul, ENNReal.toReal_mul,
        Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
        ← SchwartzMap.norm_toBesselPotentialSpaceCLM, mul_comm]
    rw [← hnorm_dom]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (complexBesselFourierLp ψ (s₀ + h) - complexBesselFourierLp ψ s₀)
        (h • D),
      Lp.coeFn_sub (complexBesselFourierLp ψ (s₀ + h)) (complexBesselFourierLp ψ s₀),
      Lp.coeFn_smul h D,
      (memLp_complexBesselWeight_mul_fourier ψ (s₀ + h)).coeFn_toLp,
      (memLp_complexBesselWeight_mul_fourier ψ s₀).coeFn_toLp,
      hmd.coeFn_toLp, hdom.coeFn_toLp] with ξ hsub1 hsub2 hsmul h1 h0 hd hdom_ae
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsmul, Pi.smul_apply]
    dsimp only [complexBesselFourierLp, D]
    rw [h1, h0, hd, hdom_ae]
    dsimp only [Pi.smul_apply, g₆]
    set L : ℝ := Real.log (1 + ‖ξ‖ ^ 2)
    have hlog := log_one_add_norm_sq_le ξ
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hfact : Complex.exp (((s₀ + h) / 2) * (L : ℂ)) * 𝓕 ψ ξ -
          Complex.exp ((s₀ / 2) * (L : ℂ)) * 𝓕 ψ ξ -
          h • (((L / 2 : ℝ) : ℂ) * Complex.exp ((s₀ / 2) * (L : ℂ)) * 𝓕 ψ ξ) =
        (Complex.exp ((h / 2) * (L : ℂ)) - 1 - (h / 2) * (L : ℂ)) *
          (Complex.exp ((s₀ / 2) * (L : ℂ)) * 𝓕 ψ ξ) := by
      rw [show ((s₀ + h) / 2) * (L : ℂ) = (s₀ / 2) * (L : ℂ) + (h / 2) * (L : ℂ) by ring,
        Complex.exp_add]
      simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [hfact, norm_mul, norm_mul, Complex.norm_exp, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le]
    have hre : ((s₀ / 2) * (L : ℂ)).re = (s₀.re / 2) * L := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    rw [hre, mul_comm (s₀.re / 2), ← Real.rpow_def_of_pos hpos]
    have hcexp := norm_cexp_sub_one_sub_le ((h / 2) * (L : ℂ))
    have hwnorm : ‖(h / 2) * (L : ℂ)‖ ≤ L := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hlog.1]
      nlinarith [norm_nonneg h, hlog.1]
    have hwnorm2 : ‖(h / 2) * (L : ℂ)‖ ^ 2 ≤ ‖h‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hlog.1, mul_pow, div_pow]
      have hL2 : L ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := pow_le_pow_left₀ hlog.1 hlog.2 2
      have : ‖h‖ ^ 2 / 2 ^ 2 ≤ ‖h‖ ^ 2 := by linarith [sq_nonneg ‖h‖]
      nlinarith [sq_nonneg ‖h‖]
    have hexpL : Real.exp ‖(h / 2) * (L : ℂ)‖ ≤ 1 + ‖ξ‖ ^ 2 := by
      calc Real.exp ‖(h / 2) * (L : ℂ)‖ ≤ Real.exp L := Real.exp_le_exp.mpr hwnorm
        _ = 1 + ‖ξ‖ ^ 2 := Real.exp_log hpos
    have hpow6 : (1 + ‖ξ‖ ^ 2) ^ ((s₀.re + 6) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (s₀.re / 2) := by
      rw [show (s₀.re + 6) / 2 = 3 + s₀.re / 2 by ring, Real.rpow_add hpos,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hpow6]
    have h1_le : ‖Complex.exp ((h / 2) * (L : ℂ)) - 1 - (h / 2) * (L : ℂ)‖ ≤
        ‖h‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2)) := by
      calc ‖Complex.exp ((h / 2) * (L : ℂ)) - 1 - (h / 2) * (L : ℂ)‖
          ≤ ‖(h / 2) * (L : ℂ)‖ ^ 2 * Real.exp ‖(h / 2) * (L : ℂ)‖ := hcexp
        _ ≤ (‖h‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2) * (1 + ‖ξ‖ ^ 2) :=
            mul_le_mul hwnorm2 hexpL (Real.exp_pos _).le (by positivity)
        _ = ‖h‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2)) := by ring
    calc ‖Complex.exp ((h / 2) * (L : ℂ)) - 1 - (h / 2) * (L : ℂ)‖ *
          ((1 + ‖ξ‖ ^ 2) ^ (s₀.re / 2) * ‖𝓕 ψ ξ‖)
        ≤ (‖h‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2))) *
            ((1 + ‖ξ‖ ^ 2) ^ (s₀.re / 2) * ‖𝓕 ψ ξ‖) :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
      _ = ‖h‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (s₀.re / 2) *
            ‖𝓕 ψ ξ‖) := by ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
      (lt_min one_pos (div_pos hc (by positivity : 0 < C + 1)))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhc : ‖h‖ < c / (C + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  refine (hrem h hh1).trans ?_
  have hC0 : 0 ≤ C := norm_nonneg _
  have hCh : C * ‖h‖ ≤ c := by
    have hlt : (C + 1) * ‖h‖ < c := (lt_div_iff₀' (by positivity)).mp hhc
    nlinarith [norm_nonneg h]
  calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

/-- Helper: Fourier transform of the `L²` inclusion of `v ∈ H^r` (`0 ≤ r`). -/
private lemma fourier_inclusion_toLp_ae_eq {r : ℝ} (hr : 0 ≤ r)
    (v : H^{r}(CoordinateSpace d, ℂ)) :
    ((𝓕 (inclusion hr v).toLp : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
        CoordinateSpace d → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) *
        ((𝓕 v.toLp : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) ξ := by
  let w : CoordinateSpace d → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ)
  let fv : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := 𝓕 v.toLp
  have hw : w.HasTemperateGrowth := hasTemperateGrowth_besselWeight (-r)
  have hm : MemLp (fun ξ : CoordinateSpace d ↦ w ξ * fv ξ) 2 volume :=
    (Lp.memLp fv).of_le
      (hw.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fv))
      (.of_forall fun ξ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) zero_le_two)))
  have hLp : 𝓕 (inclusion hr v).toLp = hm.toLp _ := Lp.toTemperedDistribution_injective <| by
    dsimp only
    have hinc_bess : ((inclusion hr v).toLp : 𝓢'(CoordinateSpace d, ℂ)) = v.toDistr := by
      rw [← (inclusion hr v).bessel_toDistr_eq_toLp, TemperedDistribution.besselPotential_zero,
        ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
    rw [← Lp.fourier_toTemperedDistribution_eq, hinc_bess,
      ← BesselPotentialSpace.besselPotential_neg_toLp_eq (f := v),
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun ξ hξ ↦ by simp [hξ, fv])
  rw [hLp]
  exact hm.coeFn_toLp

/-- Helper: `inclusion (ofLp m (Λ^{-it} w)) = Λ^{-(m + it)} w` in `L²`. -/
private lemma toLp_inclusion_ofLp_complexBessel (m : ℕ) (w : 𝓢(CoordinateSpace d, ℂ)) (t : ℝ) :
    (inclusion (Nat.cast_nonneg m)
        (BesselPotentialSpace.ofLp (m : ℝ) (complexBesselLp w (-((t : ℂ) * Complex.I))))).toLp =
      complexBesselLp w (-((m : ℂ) + (t : ℂ) * Complex.I)) := by
  let u_t : H^{(m : ℝ)}(CoordinateSpace d, ℂ) :=
    BesselPotentialSpace.ofLp (m : ℝ) (complexBesselLp w (-((t : ℂ) * Complex.I)))
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
  change 𝓕 (inclusion (Nat.cast_nonneg m) u_t).toLp =
    𝓕 (complexBesselLp w (-((m : ℂ) + (t : ℂ) * Complex.I)))
  rw [fourier_complexBesselLp]
  refine Lp.ext ?_
  have hgF : 𝓕 u_t.toLp = complexBesselFourierLp w (-((t : ℂ) * Complex.I)) := by
    rw [BesselPotentialSpace.toLp_ofLp, fourier_complexBesselLp]
  filter_upwards [fourier_inclusion_toLp_ae_eq (Nat.cast_nonneg m) u_t,
    (memLp_complexBesselWeight_mul_fourier w (-((t : ℂ) * Complex.I))).coeFn_toLp,
    (memLp_complexBesselWeight_mul_fourier w (-((m : ℂ) + (t : ℂ) * Complex.I))).coeFn_toLp]
    with ξ hinc h1 h2
  rw [hinc, hgF]
  dsimp only [complexBesselFourierLp]
  rw [h1, h2]
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hexp : (((1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp ((-((t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) =
      Complex.exp ((-((m : ℂ) + (t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) := by
    rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← mul_assoc, hexp]

/-- Helper: cancellation of `⟨ξ⟩^{m/2}` against `⟨ξ⟩^{-m/2}` in the boundary pairing. -/
private lemma l2BilinCLM_complexBessel_inclusion (m : ℕ) (ψ : 𝓢(CoordinateSpace d, ℂ)) (t : ℝ)
    (v : H^{(m : ℝ)}(CoordinateSpace d, ℂ)) :
    l2BilinCLM (complexBesselLp ψ ((m : ℂ) + (t : ℂ) * Complex.I))
        ((inclusion (Nat.cast_nonneg m) v).toLp) =
      l2BilinCLM (complexBesselLp ψ ((t : ℂ) * Complex.I)) v.toLp := by
  rw [l2BilinCLM_eq_integral_fourier, l2BilinCLM_eq_integral_fourier,
    fourier_complexBesselLp, fourier_complexBesselLp]
  have hneg : MeasurePreserving (fun ξ : CoordinateSpace d ↦ -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  let fv : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := 𝓕 v.toLp
  refine integral_congr_ae ?_
  filter_upwards [fourier_inclusion_toLp_ae_eq (Nat.cast_nonneg m) v,
    hneg.quasiMeasurePreserving.ae
      (memLp_complexBesselWeight_mul_fourier ψ ((m : ℂ) + (t : ℂ) * Complex.I)).coeFn_toLp,
    hneg.quasiMeasurePreserving.ae
      (memLp_complexBesselWeight_mul_fourier ψ ((t : ℂ) * Complex.I)).coeFn_toLp]
    with ξ hvf hψ1 hψ2
  dsimp only [complexBesselFourierLp]
  rw [hvf, hψ1, hψ2, norm_neg]
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hcancel :
      Complex.exp ((((m : ℂ) + (t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
        (((1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) =
      Complex.exp ((((t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) := by
    rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  change Complex.exp ((((m : ℂ) + (t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
      𝓕 ψ (-ξ) * ((((1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * fv ξ) =
    Complex.exp ((((t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
      𝓕 ψ (-ξ) * fv ξ
  calc Complex.exp ((((m : ℂ) + (t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
        𝓕 ψ (-ξ) * ((((1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * fv ξ)
      = (Complex.exp ((((m : ℂ) + (t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
          (((1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) : ℝ) : ℂ)) * (𝓕 ψ (-ξ) * fv ξ) := by ring
    _ = Complex.exp ((((t : ℂ) * Complex.I) / 2) * (Real.log (1 + ‖ξ‖ ^ 2) : ℂ)) *
          𝓕 ψ (-ξ) * fv ξ := by rw [hcancel]; ring

/-- Boundary bound for Hadamard interpolation on `Re z = m` (`m : ℕ`):
`|B(Λ^{m + it} ψ, a • Λ^{-(m + it)} w)| ≤ (2 + d)^m M ‖ψ‖_{L²} ‖w‖_{L²}`. -/
private lemma norm_hadamard_boundary_le (m : ℕ) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (ψ w : 𝓢(CoordinateSpace d, ℂ)) (t : ℝ) :
    ‖l2BilinCLM (complexBesselLp ψ ((m : ℂ) + (t : ℂ) * Complex.I))
        (scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le m) x⟩
          (complexBesselLp w (-((m : ℂ) + (t : ℂ) * Complex.I))))‖ ≤
      (2 + (d : ℝ)) ^ m * M * ‖ψ.toLp 2‖ * ‖w.toLp 2‖ := by
  obtain ⟨u_t, hu_t⟩ : ∃ u_t : H^{(m : ℝ)}(CoordinateSpace d, ℂ),
      u_t = BesselPotentialSpace.ofLp (m : ℝ) (complexBesselLp w (-((t : ℂ) * Complex.I))) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : H^{(m : ℝ)}(CoordinateSpace d, ℂ),
      v = spatialMulNatCLM m ha hM hbd u_t := ⟨_, rfl⟩
  have h1 : (inclusion (Nat.cast_nonneg m) u_t).toLp =
      complexBesselLp w (-((m : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [hu_t]
    exact toLp_inclusion_ofLp_complexBessel m w t
  have h2 : (inclusion (Nat.cast_nonneg m) v).toLp =
      scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le m) x⟩
        ((inclusion (Nat.cast_nonneg m) u_t).toLp) := by
    rw [hv]
    exact toLp_inclusion_spatialMulNatCLM m ha hM hbd u_t
  have h3 := l2BilinCLM_complexBessel_inclusion m ψ t v
  have hbilin : l2BilinCLM (complexBesselLp ψ ((m : ℂ) + (t : ℂ) * Complex.I))
      (scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le m) x⟩
        (complexBesselLp w (-((m : ℂ) + (t : ℂ) * Complex.I)))) =
      l2BilinCLM (complexBesselLp ψ ((t : ℂ) * Complex.I)) v.toLp := by
    rw [← h1, ← h2, h3]
  rw [hbilin]
  have hre_pos : ((t : ℂ) * Complex.I).re = 0 := by simp
  have hre_neg : (-((t : ℂ) * Complex.I)).re = 0 := by simp
  have hh_norm : ‖complexBesselLp ψ ((t : ℂ) * Complex.I)‖ = ‖ψ.toLp 2‖ := by
    rw [norm_complexBesselLp_eq, hre_pos, ← BesselPotentialSpace.norm_toLp_eq,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  have hg_norm : ‖u_t‖ = ‖w.toLp 2‖ := by
    rw [hu_t, ← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_ofLp,
      norm_complexBesselLp_eq, hre_neg, ← BesselPotentialSpace.norm_toLp_eq,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  have hv_norm : ‖v.toLp‖ ≤ (2 + (d : ℝ)) ^ m * M * ‖w.toLp 2‖ := by
    rw [BesselPotentialSpace.norm_toLp_eq, hv, ← hg_norm]
    exact (spatialMulNatCLM m ha hM hbd).le_of_opNorm_le (norm_spatialMulNatCLM_le m ha hM hbd) u_t
  have hstep1 := norm_l2BilinCLM_apply_le (complexBesselLp ψ ((t : ℂ) * Complex.I)) v.toLp
  rw [hh_norm] at hstep1
  have hstep2 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg (ψ.toLp 2))
  exact (hstep1.trans hstep2).trans_eq (by ring)

/-- Hadamard three-lines bilinear interpolation bound at real order `r ≥ 0`. -/
private lemma norm_hadamard_bilin_le {r : ℝ} (hr : 0 ≤ r)
    {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (ψ w : 𝓢(CoordinateSpace d, ℂ)) :
    ‖l2BilinCLM (complexBesselLp ψ (r : ℂ))
        (scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le _) x⟩
          (complexBesselLp w (-(r : ℂ))))‖ ≤
      (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * M * ‖ψ.toLp 2‖ * ‖w.toLp 2‖ := by
  set k : ℕ := ⌊r⌋₊
  set θ : ℝ := r - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hr)
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one r]
  have hkr : (k : ℝ) + θ = r := by ring
  let MaL2 := scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le _) x⟩
  have hMa_norm : ‖MaL2‖ ≤ M := norm_scalarMulL2_le ha.1.continuous _ hM
    fun x ↦ by simpa using hbd 0 (Nat.zero_le _) x
  let F : ℂ → ℂ := fun z ↦
    l2BilinCLM (complexBesselLp ψ ((k : ℂ) + z))
      (MaL2 (complexBesselLp w (-((k : ℂ) + z))))
  have hF_diff : Differentiable ℂ F := fun z ↦ by
    have h1 : DifferentiableAt ℂ (fun ζ ↦ complexBesselLp ψ ((k : ℂ) + ζ)) z :=
      (differentiable_complexBesselLp ψ _).comp z
        ((differentiableAt_const _).add differentiableAt_id)
    have h2 : DifferentiableAt ℂ (fun ζ ↦ MaL2 (complexBesselLp w (-((k : ℂ) + ζ)))) z :=
      MaL2.differentiableAt.comp z ((differentiable_complexBesselLp w _).comp z
        ((differentiableAt_const _).add differentiableAt_id).neg)
    exact (l2BilinCLM.differentiableAt.comp z h1).clm_apply h2
  have hF_bdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let Cψ : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 ψ‖
    let Cw : ℝ := ‖w.toLp 2‖
    refine ⟨Cψ * (M * Cw), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, F]
    have h1 : ‖complexBesselLp ψ ((k : ℂ) + z)‖ ≤ Cψ := by
      rw [norm_complexBesselLp_eq]
      have hinc := BesselPotentialSpace.norm_inclusion_apply_le
        (show ((k : ℂ) + z).re ≤ (k : ℝ) + 1 by simp; linarith [hz.2])
        (SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 ψ)
      simpa [Cψ, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] using hinc
    have h2 : ‖complexBesselLp w (-((k : ℂ) + z))‖ ≤ Cw := by
      rw [norm_complexBesselLp_eq]
      have hinc := BesselPotentialSpace.norm_inclusion_apply_le
        (show (-((k : ℂ) + z)).re ≤ 0 by simp; linarith [hz.1, Nat.cast_nonneg (α := ℝ) k])
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w)
      simpa [Cw, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        ← BesselPotentialSpace.norm_toLp_eq] using hinc
    have h3 : ‖MaL2 (complexBesselLp w (-((k : ℂ) + z)))‖ ≤ M * Cw :=
      (MaL2.le_of_opNorm_le hMa_norm _).trans (mul_le_mul_of_nonneg_left h2 hM)
    exact (norm_l2BilinCLM_apply_le _ _).trans
      (mul_le_mul h1 h3 (norm_nonneg _) (norm_nonneg _))
  set B₀ : ℝ := (2 + (d : ℝ)) ^ (k + 1) * M * ‖ψ.toLp 2‖ * ‖w.toLp 2‖
  have hB₀ : 0 ≤ B₀ := by positivity
  have ha0 : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ B₀ := fun z hz ↦ by
    have hz_eq : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢; simp [hz]
    rw [show F z = l2BilinCLM (complexBesselLp ψ ((k : ℂ) + (z.im : ℂ) * Complex.I))
        (MaL2 (complexBesselLp w (-((k : ℂ) + (z.im : ℂ) * Complex.I)))) by rw [← hz_eq]]
    refine (norm_hadamard_boundary_le k ha hM (fun j hj ↦ hbd j (Nat.le_succ_of_le hj))
        ψ w z.im).trans ?_
    have hpow : (2 + (d : ℝ)) ^ k ≤ (2 + (d : ℝ)) ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    dsimp only [B₀]
    gcongr
  have hb1 : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ B₀ := fun z hz ↦ by
    have hz_eq : (k : ℂ) + z = (((k + 1 : ℕ) : ℂ) + (z.im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢; simp [hz]
    rw [show F z = l2BilinCLM (complexBesselLp ψ (((k + 1 : ℕ) : ℂ) + (z.im : ℂ) * Complex.I))
        (MaL2 (complexBesselLp w (-(((k + 1 : ℕ) : ℂ) + (z.im : ℂ) * Complex.I)))) by
      rw [← hz_eq]]
    exact norm_hadamard_boundary_le (k + 1) ha hM hbd ψ w z.im
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
    (z := (θ : ℂ)) (a := B₀) (b := B₀) ⟨by simpa using hθ0, by simpa using hθ1⟩
    hF_diff.diffContOnCl hF_bdd ha0 hb1
  have hFθ : F (θ : ℂ) =
      l2BilinCLM (complexBesselLp ψ (r : ℂ)) (MaL2 (complexBesselLp w (-(r : ℂ)))) := by
    simp only [F, ← Complex.ofReal_natCast, ← Complex.ofReal_add, hkr]
  rw [hFθ, Complex.ofReal_re] at hhad
  refine hhad.trans ?_
  rcases eq_or_lt_of_le hB₀ with h0 | hpos
  · rw [← h0]
    rcases eq_or_lt_of_le hθ0 with hθz | hθp
    · rw [← hθz]; norm_num
    · rw [Real.zero_rpow hθp.ne', mul_zero]
  · rw [← Real.rpow_add hpos, show 1 - θ + θ = 1 by ring, Real.rpow_one]

/-- Uniform smooth spatial multiplier estimate on Schwartz functions for ALL real `r ≥ 0`:
`‖a • u‖_{H^r} ≤ (2 + d) ^ (⌊r⌋₊ + 1) * M * ‖u‖_{H^r}` whenever `‖D^j a‖_∞ ≤ M` for all
`j ≤ ⌊r⌋₊ + 1`. -/
theorem norm_toBesselPotentialSpaceCLM_smulLeft_le {r : ℝ} (hr : 0 ≤ r)
    {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.smulLeftCLM ℂ a u)‖ ≤
      (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * M * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ := by
  let MaL2 := scalarMulL2 a ha.1.continuous ⟨M, fun x ↦ by simpa using hbd 0 (Nat.zero_le _) x⟩
  let w : 𝓢(CoordinateSpace d, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) u
  let vS : 𝓢(CoordinateSpace d, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (SchwartzMap.smulLeftCLM ℂ a u)
  let ψ : 𝓢(CoordinateSpace d, ℂ) := vS.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hwr : complexBesselLp w (-(r : ℂ)) = u.toLp 2 := by
    rw [show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; rfl, complexBesselLp_ofReal,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM]
    congr 1
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_besselWeight (-r)) (hasTemperateGrowth_besselWeight r)]
    have hmul1 : (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ)) *
        (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext ξ
      simp only [Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2),
        show -r / 2 + r / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    rw [hmul1]
    simp
  have hpair_eq : l2BilinCLM (complexBesselLp ψ (r : ℂ)) (MaL2 (complexBesselLp w (-(r : ℂ)))) =
      ((‖vS.toLp 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [hwr, complexBesselLp_ofReal, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
      scalarMulL2_toLp_schwartz ha _ u, l2BilinCLM_apply]
    have htrans := SchwartzMap.integral_bilin_fourierMultiplierCLM_eq
      (g := fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (hasTemperateGrowth_besselWeight r)
      ψ (SchwartzMap.smulLeftCLM ℂ a u) (ContinuousLinearMap.mul ℂ ℂ)
    have hmul : ∫ x : CoordinateSpace d,
        ((SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) ψ).toLp 2 : _ → ℂ) x *
          ((SchwartzMap.smulLeftCLM ℂ a u).toLp 2 : _ → ℂ) x =
        ∫ x : CoordinateSpace d, ψ x * vS x := by
      calc ∫ x, _ = ∫ x, (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) ψ) x *
              (SchwartzMap.smulLeftCLM ℂ a u) x :=
            integral_congr_ae (by
              filter_upwards [(SchwartzMap.fourierMultiplierCLM ℂ
                  (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) ψ).coeFn_toLp
                  (p := 2) (by norm_num) volume,
                (SchwartzMap.smulLeftCLM ℂ a u).coeFn_toLp (p := 2) (by norm_num) volume] with
                x h1 h2
              rw [h1, h2])
        _ = ∫ x, ψ x * vS x := by
            have heven : (fun ξ : CoordinateSpace d ↦ (((1 + ‖-ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) =
                (fun ξ : CoordinateSpace d ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) := by
              ext ξ; rw [norm_neg]
            rw [heven] at htrans
            exact htrans
    rw [hmul]
    have hsq : ∫ x : CoordinateSpace d, ψ x * vS x =
        ((∫ x : CoordinateSpace d, ‖vS x‖ ^ 2 : ℝ) : ℂ) :=
      (integral_congr_ae (.of_forall fun x ↦ by
        simp only [ψ, SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
          Complex.conjCLE_apply]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rfl)).trans
        (integral_ofReal (𝕜 := ℂ))
    rw [hsq, ← MemLp.norm_toLp_sq (vS.memLp 2 (by norm_num) volume),
      ← SchwartzMap.toLp_of_ne_zero vS (by norm_num)]
  have hnorm_vS : ‖vS.toLp 2‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.smulLeftCLM ℂ a u)‖ := by
    rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  have hnorm_ψ : ‖ψ.toLp 2‖ = ‖vS.toLp 2‖ := by
    have h : ψ.toLp 2 = conjLp (vS.toLp 2) := by
      refine Lp.ext ?_
      filter_upwards [ψ.coeFn_toLp (p := 2) (by norm_num) volume, coeFn_conjLp (vS.toLp 2),
        vS.coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2 h3
      rw [h1, h2, h3]
      rfl
    rw [h, norm_conjLp]
  have hnorm_w : ‖w.toLp 2‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ := by
    rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  have hkey := norm_hadamard_bilin_le hr ha hM hbd ψ w
  rw [hpair_eq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hnorm_ψ, hnorm_w,
    hnorm_vS] at hkey
  rcases eq_or_lt_of_le (norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM r 2
      (SchwartzMap.smulLeftCLM ℂ a u))) with hX0 | hXpos
  · rw [← hX0]; positivity
  · nlinarith

/-- **Smooth bounded-derivative spatial multiplier on `H^r(ℝ^d, ℂ)`** (`r ≥ 0`): multiplication by
a function `a` of temperate growth with bounded derivatives through order `⌊r⌋₊ + 1`. -/
def spatialMulCLM {r : ℝ} (hr : 0 ≤ r) {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    (hbd : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] H^{r}(CoordinateSpace d, ℂ) :=
  (exists_sobolevExtension_norm_le_of_schwartz_bound (s := r)
    (C := (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * hbd.choose) (mul_nonneg (by positivity) hbd.choose_spec.1)
    ((SchwartzMap.toBesselPotentialSpaceCLM r 2).toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ a).toLinearMap)
    fun u ↦ norm_toBesselPotentialSpaceCLM_smulLeft_le hr ha hbd.choose_spec.1
      hbd.choose_spec.2 u).choose

/-- On Schwartz functions, `spatialMulCLM` acts by pointwise multiplication
`SchwartzMap.smulLeftCLM`. -/
@[simp]
theorem spatialMulCLM_toBesselPotentialSpaceCLM {r : ℝ} (hr : 0 ≤ r) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth)
    (hbd : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    spatialMulCLM hr ha hbd (SchwartzMap.toBesselPotentialSpaceCLM r 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.smulLeftCLM ℂ a u) :=
  (exists_sobolevExtension_norm_le_of_schwartz_bound (s := r)
    (C := (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * hbd.choose) (mul_nonneg (by positivity) hbd.choose_spec.1)
    ((SchwartzMap.toBesselPotentialSpaceCLM r 2).toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ a).toLinearMap)
    fun u ↦ norm_toBesselPotentialSpaceCLM_smulLeft_le hr ha hbd.choose_spec.1
      hbd.choose_spec.2 u).choose_spec.1 u

/-- Sharp uniform operator-norm bound `‖spatialMulCLM‖ ≤ (2 + d) ^ (⌊r⌋₊ + 1) * M` for any
uniform bound `M` on `‖D^j a‖_∞` (`j ≤ ⌊r⌋₊ + 1`). -/
theorem norm_spatialMulCLM_le {r : ℝ} (hr : 0 ≤ r) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth)
    (hbd : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    {M : ℝ} (hM : 0 ≤ M) (hMa : ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) :
    ‖spatialMulCLM hr ha hbd‖ ≤ (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * M := by
  obtain ⟨L, hL_eq, hL_norm⟩ := exists_sobolevExtension_norm_le_of_schwartz_bound (s := r)
    (C := (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * M) (by positivity)
    ((SchwartzMap.toBesselPotentialSpaceCLM r 2).toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ a).toLinearMap)
    fun u ↦ norm_toBesselPotentialSpaceCLM_smulLeft_le hr ha hM hMa u
  have hEq : spatialMulCLM hr ha hbd = L :=
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ by
      rw [spatialMulCLM_toBesselPotentialSpaceCLM, hL_eq]; rfl
  rwa [hEq]

/-- On tempered distributions, `spatialMulCLM` acts as `TemperedDistribution.smulLeftCLM ℂ a`. -/
@[simp]
theorem toDistr_spatialMulCLM {r : ℝ} (hr : 0 ≤ r) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth)
    (hbd : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (u : H^{r}(CoordinateSpace d, ℂ)) :
    (spatialMulCLM hr ha hbd u).toDistr = TemperedDistribution.smulLeftCLM ℂ a u.toDistr := by
  let L₁ : H^{r}(CoordinateSpace d, ℂ) →L[ℂ] 𝓢'(CoordinateSpace d, ℂ) :=
    (BesselPotentialSpace.toDistrCLM (CoordinateSpace d) ℂ r 2).comp (spatialMulCLM hr ha hbd)
  let L₂ : H^{r}(CoordinateSpace d, ℂ) →L[ℂ] 𝓢'(CoordinateSpace d, ℂ) :=
    (TemperedDistribution.smulLeftCLM ℂ a).comp
      (BesselPotentialSpace.toDistrCLM (CoordinateSpace d) ℂ r 2)
  have hEq : L₁ = L₂ :=
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun ψ ↦ by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistrCLM_apply,
        spatialMulCLM_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
      exact (TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq ψ).symm
  simpa [L₁, L₂, BesselPotentialSpace.toDistrCLM_apply] using congrArg (fun T ↦ T u) hEq

/-- `spatialMulCLM` commutes with Sobolev inclusions `H^{r₂} ↪ H^{r₁}` (`0 ≤ r₁ ≤ r₂`). -/
theorem inclusion_spatialMulCLM {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    (hbd₂ : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r₂⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (u : H^{r₂}(CoordinateSpace d, ℂ)) :
    inclusion h (spatialMulCLM (hr₁.trans h) ha hbd₂ u) =
      spatialMulCLM hr₁ ha
        ⟨hbd₂.choose, hbd₂.choose_spec.1,
          fun j hj ↦ hbd₂.choose_spec.2 j (hj.trans (Nat.add_le_add_right (Nat.floor_mono h) 1))⟩
        (inclusion h u) := by
  apply BesselPotentialSpace.ext
  simp

/-- Compatibility of `spatialMulCLM` with `L²` pointwise multiplication `scalarMulL2`. -/
theorem toLp_inclusion_spatialMulCLM {r : ℝ} (hr : 0 ≤ r) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth)
    (hbd : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (u : H^{r}(CoordinateSpace d, ℂ)) :
    (inclusion hr (spatialMulCLM hr ha hbd u)).toLp =
      scalarMulL2 a ha.1.continuous
        ⟨hbd.choose, fun x ↦ by simpa using hbd.choose_spec.2 0 (Nat.zero_le _) x⟩
        ((inclusion hr u).toLp) := by
  let L₁ : H^{r}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (toLpₗᵢ (CoordinateSpace d) ℂ 0 2).toLinearIsometry.toContinuousLinearMap ∘L
      inclusion hr ∘L spatialMulCLM hr ha hbd
  let L₂ : H^{r}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    scalarMulL2 a ha.1.continuous
        ⟨hbd.choose, fun x ↦ by simpa using hbd.choose_spec.2 0 (Nat.zero_le _) x⟩ ∘L
      (toLpₗᵢ (CoordinateSpace d) ℂ 0 2).toLinearIsometry.toContinuousLinearMap ∘L
      inclusion hr
  have hEq : L₁ = L₂ :=
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply,
        spatialMulCLM_toBesselPotentialSpaceCLM,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      exact (scalarMulL2_toLp_schwartz ha _ φ).symm
  simpa [L₁, L₂] using congrArg (fun T ↦ T u) hEq

/-- `spatialMulCLM` is additive in the multiplier function. -/
theorem spatialMulCLM_add {r : ℝ} (hr : 0 ≤ r) {a b : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (hba : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (hbb : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ M)
    (hbab : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun x ↦ a x + b x) x‖ ≤ M) :
    spatialMulCLM hr (ha.add hb) hbab = spatialMulCLM hr ha hba + spatialMulCLM hr hb hbb := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [add_apply, spatialMulCLM_toBesselPotentialSpaceCLM, spatialMulCLM_toBesselPotentialSpaceCLM,
    spatialMulCLM_toBesselPotentialSpaceCLM, ← map_add]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply hb,
    SchwartzMap.smulLeftCLM_apply_apply (ha.add hb), add_mul]

/-- `spatialMulCLM` is subtractive in the multiplier function. -/
theorem spatialMulCLM_sub {r : ℝ} (hr : 0 ≤ r) {a b : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (hba : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (hbb : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ M)
    (hbab : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun x ↦ a x - b x) x‖ ≤ M) :
    spatialMulCLM hr (ha.sub hb) hbab = spatialMulCLM hr ha hba - spatialMulCLM hr hb hbb := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [sub_apply, spatialMulCLM_toBesselPotentialSpaceCLM, spatialMulCLM_toBesselPotentialSpaceCLM,
    spatialMulCLM_toBesselPotentialSpaceCLM, ← map_sub]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply hb,
    SchwartzMap.smulLeftCLM_apply_apply (ha.sub hb), sub_mul]

/-- `spatialMulCLM` composes by pointwise multiplication of symbols. -/
theorem spatialMulCLM_comp {r : ℝ} (hr : 0 ≤ r) {a b : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (hba : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (hbb : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ M)
    (hbab : ∃ M, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun x ↦ a x * b x) x‖ ≤ M) :
    (spatialMulCLM hr ha hba).comp (spatialMulCLM hr hb hbb) =
      spatialMulCLM hr (ha.mul hb) hbab := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, spatialMulCLM_toBesselPotentialSpaceCLM,
    spatialMulCLM_toBesselPotentialSpaceCLM, spatialMulCLM_toBesselPotentialSpaceCLM]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply hb,
    SchwartzMap.smulLeftCLM_apply_apply (ha.mul hb), mul_assoc]

/-- `spatialMulCLM` for `0` is `0`. -/
@[simp]
theorem spatialMulCLM_zero {r : ℝ} (hr : 0 ≤ r) :
    spatialMulCLM (d := d) hr (Function.HasTemperateGrowth.const (0 : ℂ))
        ⟨0, le_rfl, fun j _ x ↦ by
          cases j with
          | zero => simp
          | succ j => simp⟩ = 0 := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [zero_apply, spatialMulCLM_toBesselPotentialSpaceCLM,
    ← map_zero (SchwartzMap.toBesselPotentialSpaceCLM r 2)]
  congr 1
  ext x
  simp

/-- `spatialMulCLM` for `1` is the identity. -/
@[simp]
theorem spatialMulCLM_one {r : ℝ} (hr : 0 ≤ r) :
    spatialMulCLM (d := d) hr (Function.HasTemperateGrowth.const (1 : ℂ))
        ⟨1, zero_le_one, fun j _ x ↦ by
          cases j with
          | zero => simp
          | succ j => simp [iteratedFDeriv_const_of_ne]⟩ = ContinuousLinearMap.id ℂ _ := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [ContinuousLinearMap.id_apply, spatialMulCLM_toBesselPotentialSpaceCLM]
  congr 1
  ext x
  simp

end HadamardInterpolation

end TauCeti

end

end
