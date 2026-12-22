module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicCurveImpulse
public import PaperLib.Analysis.VortexFilament.PeriodicFlow
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Periodic Sobolev Bilinear Operations, Unit-Sphere Curves, and 1D Interpolation

Pointwise $\mathbb{C}$-bilinear dot product `dotPeriodic` and scalar multiplication `smulPeriodic`
on `TauCeti.CircleSobolev`, real-periodic scalar Sobolev functions `IsRealPeriodicScalar`,
unit-sphere periodic curves `IsUnitSpherePeriodicCurve`, the $H^1 \times H^0 \to H^0$ cross product
`crossH1H0`, 1D periodic Gagliardo--Nirenberg and midpoint Sobolev interpolation inequalities, and
the Volterra integral Gr\"onwall inequality.

## Main declarations

- **Pointwise bilinear algebra and real scalars**:
  `VortexFilament.dotC3`, `VortexFilament.IsRealPeriodicScalar`,
  `VortexFilament.realRepScalar`, `VortexFilament.dotPeriodic`, `VortexFilament.smulPeriodic`,
  `VortexFilament.derivative_dotPeriodic`, `VortexFilament.derivative_smulPeriodic`.
- **Unit-sphere periodic curves and $H^1 \times H^0 \to H^0$ cross product**:
  `VortexFilament.IsUnitSpherePeriodicCurve`,
  `VortexFilament.isUnitSpherePeriodicCurve_derivative_iff_isArclengthPeriodicCurve`,
  `VortexFilament.dotPeriodic_self_eq_one_iff`, `VortexFilament.crossH1H0`.
- **1D periodic Gagliardo--Nirenberg, Sobolev interpolation, and Volterra Gr\"onwall**:
  `VortexFilament.norm_toContinuousMap_sq_le_of_coeff_zero`,
  `VortexFilament.l2Norm_deriv_sq_le`, `VortexFilament.norm_inclusion_midpoint_sq_le`,
  `VortexFilament.norm_inclusion_h2_pow_four_le`, `VortexFilament.volterra_le_exp`.
-/

public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

open scoped DiscreteConvolution ENNReal

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Pointwise $\mathbb{C}$-Bilinear Dot Product, Scalar Multiplication, and Real Scalars -/

section BilinearAlgebra

private lemma norm_dotC3_raw_le (a b : E₃) : ‖∑ i : Fin 3, a i * b i‖ ≤ 1 * ‖a‖ * ‖b‖ := by
  have h1 : ‖∑ i : Fin 3, a i * b i‖ ≤ ∑ i : Fin 3, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul])
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
    (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖)
  rw [← EuclideanSpace.norm_eq a, ← EuclideanSpace.norm_eq b] at h2
  linarith

/-- Symmetric $\mathbb{C}$-bilinear dot product $(a, b) \mapsto \sum_{i=0}^2 a_i b_i$ on
$\mathbb{C}^3$, agreeing with the real Euclidean inner product on $\mathbb{R}^3$. -/
noncomputable def dotC3 : E₃ →L[ℂ] E₃ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun a b ↦ ∑ i : Fin 3, a i * b i)
      (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
      (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [mul_left_comm, Finset.mul_sum]))
    1 norm_dotC3_raw_le

@[simp] theorem dotC3_apply (a b : E₃) : dotC3 a b = ∑ i : Fin 3, a i * b i := by rfl

theorem norm_dotC3_le (a b : E₃) : ‖dotC3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  simpa using norm_dotC3_raw_le a b

theorem dotC3_comm (a b : E₃) : dotC3 a b = dotC3 b a := by
  simp only [dotC3_apply, mul_comm]

theorem dotC3_ofRealE3 (u v : R₃) :
    dotC3 (ofRealE3 u) (ofRealE3 v) = (inner ℝ u v : ℂ) := by
  simp [dotC3_apply, PiLp.inner_apply, mul_comm]

theorem conj_dotC3 (a b : E₃) :
    starRingEnd ℂ (dotC3 a b) = dotC3 (conjVec3 a) (conjVec3 b) := by
  simp [dotC3_apply]

/-- Real-valuedness predicate for scalar periodic Sobolev functions
$a \in H^s(\mathbb{T}_L, \mathbb{C})$: $a_{-n} = \overline{a_n}$ for all $n \in \mathbb{Z}$. -/
def IsRealPeriodicScalar {s : ℝ} (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n)

theorem isRealPeriodicScalar_def {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealPeriodicScalar a ↔ ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n) := Iff.rfl

@[simp] theorem isRealPeriodicScalar_iff {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealPeriodicScalar a ↔ ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n) := Iff.rfl

theorem isRealPeriodicScalar_zero {s : ℝ} : IsRealPeriodicScalar (0 : CircleSobolev s ℂ) := by
  intro n; simp

theorem isRealPeriodicScalar_one {s : ℝ} :
    IsRealPeriodicScalar (1 : CircleSobolev s ℂ) := by
  intro n
  rw [CircleSobolev.one_def, coeff_single, Pi.single_apply, Pi.single_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hneg : (-n : ℤ) ≠ 0 := neg_ne_zero.mpr hn
    simp [hn, hneg]

theorem isRealPeriodicScalar_single_zero_ofReal {s : ℝ} (r : ℝ) :
    IsRealPeriodicScalar (CircleSobolev.single (s := s) 0 (r : ℂ)) := by
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hneg : (-n : ℤ) ≠ 0 := neg_ne_zero.mpr hn
    simp [hn, hneg]

theorem IsRealPeriodicScalar.add {s : ℝ} {a b : CircleSobolev s ℂ}
    (ha : IsRealPeriodicScalar a) (hb : IsRealPeriodicScalar b) :
    IsRealPeriodicScalar (a + b) := fun n ↦ by
  simp [ha n, hb n]

theorem IsRealPeriodicScalar.neg {s : ℝ} {a : CircleSobolev s ℂ}
    (ha : IsRealPeriodicScalar a) : IsRealPeriodicScalar (-a) := fun n ↦ by
  simp [ha n]

theorem IsRealPeriodicScalar.sub {s : ℝ} {a b : CircleSobolev s ℂ}
    (ha : IsRealPeriodicScalar a) (hb : IsRealPeriodicScalar b) :
    IsRealPeriodicScalar (a - b) := fun n ↦ by
  simp [ha n, hb n]

theorem IsRealPeriodicScalar.real_smul {s : ℝ} (r : ℝ) {a : CircleSobolev s ℂ}
    (ha : IsRealPeriodicScalar a) : IsRealPeriodicScalar ((r : ℂ) • a) := fun n ↦ by
  simp [ha n]

theorem IsRealPeriodicScalar.inclusion {s t : ℝ} (h : t ≤ s) {a : CircleSobolev s ℂ}
    (ha : IsRealPeriodicScalar a) : IsRealPeriodicScalar (CircleSobolev.inclusion h a) :=
  fun n ↦ by simp [ha n]

theorem IsRealPeriodicScalar.derivative (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + 1 ≤ t)
    {a : CircleSobolev t ℂ} (ha : IsRealPeriodicScalar a) :
    IsRealPeriodicScalar (CircleSobolev.derivative L h a) := fun n ↦ by
  simp only [coeff_derivative, smul_eq_mul, map_mul, map_div₀, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg, ha n]
  ring

theorem IsRealPeriodicScalar.derivIter (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ}
    (h : s + j ≤ t) {a : CircleSobolev t ℂ} (ha : IsRealPeriodicScalar a) :
    IsRealPeriodicScalar (derivIter L j h a) := fun n ↦ by
  simp only [coeff_derivIter, smul_eq_mul, map_pow, map_div₀, map_mul, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg, ha n]
  congr 1; ring

/-- For $s > 1/2$, a scalar Sobolev function $a \in H^s(\mathbb{T}_L, \mathbb{C})$ is real-periodic
iff its continuous representative is real-valued everywhere on $\mathbb{T}_L$. -/
theorem isRealPeriodicScalar_iff_forall_im_eq_zero (L : ℝ) [Fact (0 < L)] {s : ℝ}
    (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) :
    IsRealPeriodicScalar a ↔ ∀ θ : AddCircle L, (toContinuousMap L hs a θ).im = 0 := by
  refine ⟨fun ha θ ↦ ?_, fun him n ↦ ?_⟩
  · have hsum : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • a.coeff n)
      (toContinuousMap L hs a θ) := by
      simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
        ContinuousMap.const_apply] using
        (hasSum_toContinuousMap L hs a).mapL (ContinuousMap.evalCLM ℂ θ)
    have hconj := hsum.mapL Complex.conjCLE.toContinuousLinearMap
    have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hsum
    have hterm (n : ℤ) :
        starRingEnd ℂ (AddCircle.fourier n θ • a.coeff n) =
            AddCircle.fourier (-n) θ • a.coeff (-n) := by
      rw [smul_eq_mul, map_mul, ha n, ← AddCircle.fourier_neg, smul_eq_mul]
    simp only [Function.comp_def, Equiv.neg_apply] at hneg
    simp_rw [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hterm] at hconj
    exact Complex.conj_eq_iff_im.mp (hconj.unique hneg)
  · have hfix : (fun θ : AddCircle L ↦ star (toContinuousMap L hs a θ)) =
        toContinuousMap L hs a := funext fun θ ↦ Complex.conj_eq_iff_im.mpr (him θ)
    have hstar := TauCeti.fourierCoeff_star (toContinuousMap L hs a) (-n)
    rw [hfix, neg_neg, fourierCoeff_toContinuousMap, fourierCoeff_toContinuousMap] at hstar
    exact hstar

/-- Real continuous representative $\theta \mapsto \mathrm{Re}(a(\theta)) \in \mathbb{R}$ for scalar
Sobolev functions. -/
noncomputable def realRepScalar (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) : C(AddCircle L, ℝ) :=
  ⟨fun θ ↦ (toContinuousMap L hs a θ).re,
    Complex.continuous_re.comp (toContinuousMap L hs a).continuous⟩

@[simp] theorem realRepScalar_apply (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (θ : AddCircle L) :
    realRepScalar L hs a θ = (toContinuousMap L hs a θ).re := by rfl

theorem toContinuousMap_eq_ofReal_realRepScalar (L : ℝ) [Fact (0 < L)] {s : ℝ}
    (hs : 1 / 2 < s) {a : CircleSobolev s ℂ} (ha : IsRealPeriodicScalar a) (θ : AddCircle L) :
    toContinuousMap L hs a θ = (realRepScalar L hs a θ : ℂ) :=
  Complex.ext rfl ((isRealPeriodicScalar_iff_forall_im_eq_zero L hs a).mp ha θ)

/-- Pointwise $\mathbb{C}$-bilinear dot product on $H^s(\mathbb{T}_L, \mathbb{C}^3)$ for
$s > 1/2$. -/
noncomputable def dotPeriodic {s : ℝ} (hs : 1 / 2 < s) :
    CircleSobolev s E₃ →L[ℂ] CircleSobolev s E₃ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.convolution hs dotC3

theorem dotPeriodic_def {s : ℝ} (hs : 1 / 2 < s) :
    dotPeriodic hs = CircleSobolev.convolution hs dotC3 := by rfl

@[simp] theorem toContinuousMap_dotPeriodic (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u v : CircleSobolev s E₃) (θ : AddCircle L) :
    toContinuousMap L hs (dotPeriodic hs u v) θ =
      dotC3 (toContinuousMap L hs u θ) (toContinuousMap L hs v θ) :=
  toContinuousMap_convolution_apply L hs dotC3 u v θ

theorem dotPeriodic_comm {s : ℝ} (hs : 1 / 2 < s) (u v : CircleSobolev s E₃) :
    dotPeriodic hs u v = dotPeriodic hs v u := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine toContinuousMap_injective 1 hs (ContinuousMap.ext fun θ ↦ ?_)
  rw [toContinuousMap_dotPeriodic, toContinuousMap_dotPeriodic, dotC3_comm]

theorem dotPeriodic_inclusion {s t : ℝ} (ht : 1 / 2 < t) (h : t ≤ s)
    (u v : CircleSobolev s E₃) :
    dotPeriodic ht (CircleSobolev.inclusion h u) (CircleSobolev.inclusion h v) =
      CircleSobolev.inclusion h (dotPeriodic (ht.trans_le h) u v) :=
  convolution_inclusion ht h dotC3 u v

theorem dotPeriodic_isRealPeriodicScalar {s : ℝ} (hs : 1 / 2 < s) {u v : CircleSobolev s E₃}
    (hu : IsRealPeriodic u) (hv : IsRealPeriodic v) :
    IsRealPeriodicScalar (dotPeriodic hs u v) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rw [isRealPeriodicScalar_iff_forall_im_eq_zero 1 hs]
  intro θ
  rw [toContinuousMap_dotPeriodic, toContinuousMap_eq_ofRealE3_realRep 1 hs hu,
    toContinuousMap_eq_ofRealE3_realRep 1 hs hv, dotC3_ofRealE3, Complex.ofReal_im]

private lemma isBoundedBilinearMap_dotC3_real :
    IsBoundedBilinearMap ℝ (fun p : E₃ × E₃ ↦ dotC3 p.1 p.2) where
  add_left x₁ x₂ y := by
    change dotC3 (x₁ + x₂) y = dotC3 x₁ y + dotC3 x₂ y
    rw [map_add, add_apply]
  smul_left r x y := by
    change dotC3 ((r : ℂ) • x) y = (r : ℂ) * dotC3 x y
    rw [map_smul, smul_apply, smul_eq_mul]
  add_right x y₁ y₂ := map_add (dotC3 x) y₁ y₂
  smul_right r x y := by
    change dotC3 x ((r : ℂ) • y) = (r : ℂ) * dotC3 x y
    rw [map_smul, smul_eq_mul]
  bound := ⟨1, zero_lt_one, fun x y ↦ by simpa using norm_dotC3_le x y⟩

/-- Leibniz rule for `dotPeriodic`: $(u \cdot v)' = u' \cdot v + u \cdot v'$. -/
theorem derivative_dotPeriodic (L : ℝ) [Fact (0 < L)] {s t : ℝ} (hs : 1 / 2 < s) (h : s + 1 ≤ t)
    (u v : CircleSobolev t E₃) :
    CircleSobolev.derivative L h (dotPeriodic (hs.trans_le (by linarith)) u v) =
      dotPeriodic hs (CircleSobolev.derivative L h u) (CircleSobolev.inclusion (by linarith) v) +
        dotPeriodic hs (CircleSobolev.inclusion (by linarith) u)
          (CircleSobolev.derivative L h v) := by
  refine toContinuousMap_injective L hs (ContinuousMap.ext fun θ ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have ht : 1 / 2 < t := hs.trans_le (by linarith)
  have hder := hasDerivAt_toContinuousMap L hs h (dotPeriodic ht u v) x
  have hprod := (isBoundedBilinearMap_dotC3_real.hasFDerivAt
    (toContinuousMap L ht u (x : AddCircle L),
      toContinuousMap L ht v (x : AddCircle L))).comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_toContinuousMap L hs h u x)
      (hasDerivAt_toContinuousMap L hs h v x))
  have heq : (fun y : ℝ ↦ toContinuousMap L ht (dotPeriodic ht u v) (y : AddCircle L)) =
      fun y : ℝ ↦ dotC3 (toContinuousMap L ht u (y : AddCircle L))
        (toContinuousMap L ht v (y : AddCircle L)) :=
    funext fun y ↦ toContinuousMap_dotPeriodic L ht u v (y : AddCircle L)
  rw [heq] at hder
  have huniq := hder.unique hprod
  simp only [IsBoundedBilinearMap.deriv_apply] at huniq
  rw [add_comm] at huniq
  simpa [toContinuousMap_inclusion] using huniq

/-- Pointwise scalar multiplication $H^s(\mathbb{T}_L, \mathbb{C}) \times
H^s(\mathbb{T}_L, \mathbb{C}^3) \to H^s(\mathbb{T}_L, \mathbb{C}^3)$ for $s > 1/2$. -/
noncomputable def smulPeriodic {s : ℝ} (hs : 1 / 2 < s) :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev s E₃ →L[ℂ] CircleSobolev s E₃ :=
  CircleSobolev.convolution hs (ContinuousLinearMap.lsmul ℂ ℂ)

theorem smulPeriodic_def {s : ℝ} (hs : 1 / 2 < s) :
    smulPeriodic hs = CircleSobolev.convolution hs (ContinuousLinearMap.lsmul ℂ ℂ) := by rfl

@[simp] theorem toContinuousMap_smulPeriodic (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (u : CircleSobolev s E₃) (θ : AddCircle L) :
    toContinuousMap L hs (smulPeriodic hs a u) θ =
      toContinuousMap L hs a θ • toContinuousMap L hs u θ :=
  toContinuousMap_convolution_apply L hs (ContinuousLinearMap.lsmul ℂ ℂ) a u θ

theorem smulPeriodic_inclusion {s t : ℝ} (ht : 1 / 2 < t) (h : t ≤ s)
    (a : CircleSobolev s ℂ) (u : CircleSobolev s E₃) :
    smulPeriodic ht (CircleSobolev.inclusion h a) (CircleSobolev.inclusion h u) =
      CircleSobolev.inclusion h (smulPeriodic (ht.trans_le h) a u) :=
  convolution_inclusion ht h (ContinuousLinearMap.lsmul ℂ ℂ) a u

theorem smulPeriodic_single_zero_one {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s E₃) :
    smulPeriodic hs (CircleSobolev.single 0 (1 : ℂ)) u = u := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine toContinuousMap_injective 1 hs (ContinuousMap.ext fun θ ↦ ?_)
  simp [toContinuousMap_single]

theorem smulPeriodic_isRealPeriodic {s : ℝ} (hs : 1 / 2 < s) {a : CircleSobolev s ℂ}
    {u : CircleSobolev s E₃} (ha : IsRealPeriodicScalar a) (hu : IsRealPeriodic u) :
    IsRealPeriodic (smulPeriodic hs a u) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rw [isRealPeriodic_iff_forall_im_eq_zero 1 hs]
  intro θ i
  rw [toContinuousMap_smulPeriodic, toContinuousMap_eq_ofReal_realRepScalar 1 hs ha,
    toContinuousMap_eq_ofRealE3_realRep 1 hs hu]
  simp

/-- Leibniz rule for `smulPeriodic`: $(a \cdot u)' = a' \cdot u + a \cdot u'$. -/
theorem derivative_smulPeriodic (L : ℝ) [Fact (0 < L)] {s t : ℝ} (hs : 1 / 2 < s) (h : s + 1 ≤ t)
    (a : CircleSobolev t ℂ) (u : CircleSobolev t E₃) :
    CircleSobolev.derivative L h (smulPeriodic (hs.trans_le (by linarith)) a u) =
      smulPeriodic hs (CircleSobolev.derivative L h a) (CircleSobolev.inclusion (by linarith) u) +
        smulPeriodic hs (CircleSobolev.inclusion (by linarith) a)
          (CircleSobolev.derivative L h u) := by
  refine toContinuousMap_injective L hs (ContinuousMap.ext fun θ ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have ht : 1 / 2 < t := hs.trans_le (by linarith)
  have hder := hasDerivAt_toContinuousMap L hs h (smulPeriodic ht a u) x
  have hprod := (hasDerivAt_toContinuousMap L hs h a x).smul (hasDerivAt_toContinuousMap L hs h u x)
  have heq : (fun y : ℝ ↦ toContinuousMap L ht (smulPeriodic ht a u) (y : AddCircle L)) =
      (fun y : ℝ ↦ toContinuousMap L ht a (y : AddCircle L)) •
        fun y : ℝ ↦ toContinuousMap L ht u (y : AddCircle L) :=
    funext fun y ↦ toContinuousMap_smulPeriodic L ht a u (y : AddCircle L)
  rw [heq] at hder
  have huniq := hder.unique hprod
  rw [add_comm] at huniq
  simpa [toContinuousMap_inclusion] using huniq

end BilinearAlgebra

/-! ### 2. Unit-Sphere Periodic Curves and $H^1 \times H^0 \to H^0$ Cross Product -/

section UnitSphereAndCrossH1H0

/-- Unit-sphere constraint $\|u(\theta)\| = 1$ for all $\theta \in \mathbb{T}_L$ on
$H^s(\mathbb{T}_L, \mathbb{C}^3)$ ($s > 1/2$). -/
def IsUnitSpherePeriodicCurve (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s E₃) : Prop :=
  ∀ θ : AddCircle L, ‖toContinuousMap L hs u θ‖ = 1

theorem isUnitSpherePeriodicCurve_def (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s E₃) :
    IsUnitSpherePeriodicCurve L hs u ↔ ∀ θ : AddCircle L, ‖toContinuousMap L hs u θ‖ = 1 :=
  Iff.rfl

@[simp] theorem isUnitSpherePeriodicCurve_iff (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s E₃) :
    IsUnitSpherePeriodicCurve L hs u ↔ ∀ θ : AddCircle L, ‖toContinuousMap L hs u θ‖ = 1 :=
  Iff.rfl

theorem isUnitSpherePeriodicCurve_inclusion (L : ℝ) [Fact (0 < L)] {s t : ℝ} (ht : 1 / 2 < t)
    (h : t ≤ s) {u : CircleSobolev s E₃} :
    IsUnitSpherePeriodicCurve L ht (CircleSobolev.inclusion h u) ↔
      IsUnitSpherePeriodicCurve L (ht.trans_le h) u := by
  simp [isUnitSpherePeriodicCurve_iff, toContinuousMap_inclusion]

theorem isUnitSpherePeriodicCurve_derivative_iff_isArclengthPeriodicCurve (L : ℝ) [Fact (0 < L)]
    {s : ℝ} (hs : 3 / 2 < s) (x : CircleSobolev s E₃) :
    IsUnitSpherePeriodicCurve L (by linarith : 1 / 2 < s - 1)
        (CircleSobolev.derivative L (by linarith : (s - 1) + 1 ≤ s) x) ↔
      IsArclengthPeriodicCurve L hs x := Iff.rfl

theorem isUnitSpherePeriodicCurve_iff_dotPeriodic_eq_one (L : ℝ) [Fact (0 < L)] {s : ℝ}
    (hs : 1 / 2 < s) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) :
    IsUnitSpherePeriodicCurve L hs u ↔
      dotPeriodic hs u u = CircleSobolev.single 0 (1 : ℂ) := by
  constructor
  · intro hunit
    refine toContinuousMap_injective L hs (ContinuousMap.ext fun θ ↦ ?_)
    rw [toContinuousMap_dotPeriodic, toContinuousMap_eq_ofRealE3_realRep L hs hu,
      dotC3_ofRealE3, real_inner_self_eq_norm_sq, toContinuousMap_single]
    have hnorm : ‖realRep L hs u θ‖ = 1 := by
      have h := hunit θ
      rwa [toContinuousMap_eq_ofRealE3_realRep L hs hu, norm_ofRealE3] at h
    rw [hnorm]; simp
  · intro hdot θ
    have hev := congrArg (fun f : C(AddCircle L, ℂ) ↦ f θ)
      (congrArg (toContinuousMap L hs) hdot)
    rw [toContinuousMap_dotPeriodic, toContinuousMap_eq_ofRealE3_realRep L hs hu,
      dotC3_ofRealE3, real_inner_self_eq_norm_sq, toContinuousMap_single] at hev
    change ((‖realRep L hs u θ‖ ^ 2 : ℝ) : ℂ) = AddCircle.fourier (T := L) 0 θ * (1 : ℂ) at hev
    rw [AddCircle.fourier_zero, mul_one] at hev
    have hsq : ‖realRep L hs u θ‖ ^ 2 = 1 := Complex.ofReal_injective hev
    rw [toContinuousMap_eq_ofRealE3_realRep L hs hu, norm_ofRealE3,
      ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

private lemma summable_crossC3_h1_h0 (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) (n : ℤ) :
    Summable fun m : ℤ ↦ crossC3 (a.coeff (n - m)) (b.coeff m) := by
  have ha : Summable fun m : ℤ ↦ ‖a.coeff (n - m)‖ :=
    (summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) a).comp_injective
      (fun x y (h : n - x = n - y) ↦ by omega)
  refine Summable.of_norm_bounded (ha.mul_right ‖b‖) fun m ↦ ?_
  have hbm : ‖b.coeff m‖ ≤ ‖b‖ := by
    simpa [weight_zero_left] using norm_coeff_le b m
  exact (norm_crossC3_le _ _).trans (mul_le_mul_of_nonneg_left hbm (norm_nonneg _))

/-- Constant $\bigl(\sum_{k \in \mathbb{Z}} (1 + |k|)^{-2}\bigr)^{1/2}$ bounding
`crossH1H0 : H^1 × H^0 → H^0`. -/
noncomputable def crossH1H0Const : ℝ :=
  √(∑' k : ℤ, weight (-(2 * (1 : ℝ))) k)

theorem crossH1H0Const_nonneg : 0 ≤ crossH1H0Const := Real.sqrt_nonneg _

private lemma memℓp_crossC3_h1_h0 (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    Memℓp (fun n : ℤ ↦ weight 0 n • ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)) 2 ∧
      ∑' n : ℤ, ‖∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)‖ ^ 2 ≤
        (crossH1H0Const * ‖a‖ * ‖b‖) ^ 2 := by
  let c : ℤ → E₃ := fun n ↦ ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
  let α : ℤ → ℝ≥0∞ := fun k ↦ ‖a.coeff k‖ₑ
  let β : ℤ → ℝ≥0∞ := fun k ↦ ‖b.coeff k‖ₑ
  have hpt (n : ℤ) : ‖c n‖ₑ ≤ (α ⋆ᵣ₊ β) n := by
    rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub]
    refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ ?_)
    have hle := ENNReal.ofReal_le_ofReal (norm_crossC3_le (a.coeff (n - m)) (b.coeff m))
    rwa [ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm] at hle
  have ha_sum : Summable fun k : ℤ ↦ ‖a.coeff k‖ :=
    summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) a
  have ha_tsum : ∑' k : ℤ, α k = ENNReal.ofReal (∑' k : ℤ, ‖a.coeff k‖) := by
    simp only [α, ← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha_sum).symm
  have ha_bd : ∑' k : ℤ, ‖a.coeff k‖ ≤ crossH1H0Const * ‖a‖ :=
    tsum_norm_coeff_le (by norm_num : (1 / 2 : ℝ) < 1) a
  have hb_sum : HasSum (fun m : ℤ ↦ ‖b.coeff m‖ ^ 2) (‖b‖ ^ 2) := by
    simpa only [mul_zero, weight_zero_left, one_mul] using hasSum_norm_sq b
  have hb_tsum : ∑' m : ℤ, β m ^ 2 = ENNReal.ofReal (‖b‖ ^ 2) := by
    have hsq (m : ℤ) : β m ^ 2 = ENNReal.ofReal (‖b.coeff m‖ ^ 2) := by
      simp [β, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hsq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hb_sum.summable, hb_sum.tsum_eq]
  have henn : ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) ≤
      ENNReal.ofReal ((crossH1H0Const * ‖a‖ * ‖b‖) ^ 2) := by
    have hc_eq (n : ℤ) : ENNReal.ofReal (‖c n‖ ^ 2) = ‖c n‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hc_eq]
    calc ∑' n : ℤ, ‖c n‖ₑ ^ 2
        ≤ ∑' n : ℤ, (α ⋆ᵣ₊ β) n ^ 2 :=
          _root_.tsum_le_tsum fun n ↦ pow_le_pow_left (hpt n) 2
      _ ≤ (∑' k : ℤ, α k) ^ 2 * ∑' m : ℤ, β m ^ 2 :=
          DiscreteConvolution.tsum_addRingConvolution_sq_le' α β
      _ ≤ ENNReal.ofReal (crossH1H0Const * ‖a‖) ^ 2 * ENNReal.ofReal (‖b‖ ^ 2) := by
          rw [ha_tsum, hb_tsum]; gcongr
      _ = ENNReal.ofReal ((crossH1H0Const * ‖a‖ * ‖b‖) ^ 2) := by
          rw [← ENNReal.ofReal_pow (mul_nonneg crossH1H0Const_nonneg (norm_nonneg a)),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
  have hsum_sq : Summable fun n : ℤ ↦ ‖c n‖ ^ 2 :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn)).congr fun n ↦
      ENNReal.toReal_ofReal (sq_nonneg _)
  have hmem : Memℓp (fun n : ℤ ↦ weight 0 n • c n) 2 := by
    rw [memℓp_weight_smul_iff]
    simpa only [weight_zero_left, one_mul] using hsum_sq
  refine ⟨hmem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq]
  exact henn

private noncomputable def crossH1H0Aux (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    CircleSobolev 0 E₃ where
  coeff n := ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
  memℓp_weight_smul_coeff := (memℓp_crossC3_h1_h0 a b).1

private lemma norm_crossH1H0Aux_le (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    ‖crossH1H0Aux a b‖ ≤ crossH1H0Const * ‖a‖ * ‖b‖ := by
  have hsum : HasSum (fun n : ℤ ↦ ‖(crossH1H0Aux a b).coeff n‖ ^ 2)
      (‖crossH1H0Aux a b‖ ^ 2) := by
    simpa only [mul_zero, weight_zero_left, one_mul] using hasSum_norm_sq (crossH1H0Aux a b)
  have hsq : ‖crossH1H0Aux a b‖ ^ 2 ≤ (crossH1H0Const * ‖a‖ * ‖b‖) ^ 2 := by
    rw [← hsum.tsum_eq]; exact (memℓp_crossC3_h1_h0 a b).2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg crossH1H0Const_nonneg (norm_nonneg a)) (norm_nonneg b))
    two_ne_zero).1 hsq

/-- Continuous bilinear cross product $H^1(\mathbb{T}_L, \mathbb{C}^3) \times
H^0(\mathbb{T}_L, \mathbb{C}^3) \to H^0(\mathbb{T}_L, \mathbb{C}^3)$ via discrete
$\ell^1 \star \ell^2 \to \ell^2$ Young convolution. -/
noncomputable def crossH1H0 :
    CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ crossH1H0Aux
      (fun a₁ a₂ b ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (a₁.coeff (n - m) + a₂.coeff (n - m)) (b.coeff m)) =
          (∑' m : ℤ, crossC3 (a₁.coeff (n - m)) (b.coeff m)) +
            ∑' m : ℤ, crossC3 (a₂.coeff (n - m)) (b.coeff m)
        simp only [map_add, add_apply]
        exact (summable_crossC3_h1_h0 a₁ b n).tsum_add (summable_crossC3_h1_h0 a₂ b n)))
      (fun c a b ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (c • a.coeff (n - m)) (b.coeff m)) =
          c • ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
        simp only [map_smul, smul_apply]
        exact (summable_crossC3_h1_h0 a b n).tsum_const_smul c))
      (fun a b₁ b₂ ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (a.coeff (n - m)) (b₁.coeff m + b₂.coeff m)) =
          (∑' m : ℤ, crossC3 (a.coeff (n - m)) (b₁.coeff m)) +
            ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b₂.coeff m)
        simp only [map_add]
        exact (summable_crossC3_h1_h0 a b₁ n).tsum_add (summable_crossC3_h1_h0 a b₂ n)))
      (fun c a b ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (a.coeff (n - m)) (c • b.coeff m)) =
          c • ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
        simp only [map_smul]
        exact (summable_crossC3_h1_h0 a b n).tsum_const_smul c)))
    crossH1H0Const norm_crossH1H0Aux_le

@[simp] theorem coeff_crossH1H0 (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) (n : ℤ) :
    (crossH1H0 a b).coeff n = ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m) := by rfl

theorem norm_crossH1H0_le (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    ‖crossH1H0 a b‖ ≤ crossH1H0Const * ‖a‖ * ‖b‖ :=
  norm_crossH1H0Aux_le a b

theorem crossH1H0_single_single (k m : ℤ) (x y : E₃) :
    crossH1H0 (CircleSobolev.single k x) (CircleSobolev.single m y) =
      CircleSobolev.single (k + m) (crossC3 x y) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  change (∑' j : ℤ, crossC3 ((CircleSobolev.single (s := 1) k x).coeff (n - j))
      ((CircleSobolev.single (s := 0) m y).coeff j)) =
    (CircleSobolev.single (s := 0) (k + m) (crossC3 x y)).coeff n
  rw [tsum_eq_single m]
  · simp only [coeff_single, Pi.single_apply, ite_true]
    rcases eq_or_ne n (k + m) with rfl | hne
    · simp
    · have hk : n - m ≠ k := fun h ↦ hne (by omega)
      simp [hk, hne]
  · intro j hj; simp [hj]

theorem crossH1H0_inclusion_right (a b : CircleSobolev 1 E₃) :
    crossH1H0 a (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) a b) := by
  let lhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (crossH1H0 a).comp (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1))
  let rhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp
      (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) a)
  refine DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₁) (g := rhs₁)
    fun m y ↦ ?_) b
  let lhs₂ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    crossH1H0.flip (CircleSobolev.single m y)
  let rhs₂ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp
      ((crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)).flip (CircleSobolev.single m y))
  have h₂ := DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₂) (g := rhs₂)
    fun k x ↦ ?_) a
  · simpa [lhs₁, rhs₁, lhs₂, rhs₂] using h₂
  · change crossH1H0 (CircleSobolev.single k x) (CircleSobolev.single m y) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) (CircleSobolev.single k x)
          (CircleSobolev.single m y))
    rw [crossH1H0_single_single, crossPeriodic_def, convolution_single_single, inclusion_single]

theorem derivative_crossPeriodic_h2_h1 (L : ℝ) [Fact (0 < L)]
    (u : CircleSobolev 2 E₃) (v : CircleSobolev 1 E₃) :
    CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) v) =
      crossH1H0 (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) +
        crossH1H0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)
          (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) v) := by
  let lhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
      (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u))
  let rhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (crossH1H0 (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u)).comp
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)) +
      (crossH1H0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)).comp
        (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1))
  refine DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₁) (g := rhs₁)
    fun m y ↦ ?_) v
  let lhs₂ : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
      (((crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)).flip (CircleSobolev.single m y)).comp
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)))
  let rhs₂ : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (crossH1H0.flip (CircleSobolev.single m y)).comp
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)) +
      (crossH1H0.flip (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.single m y))).comp (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2))
  have h₂ := DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₂) (g := rhs₂)
    fun k x ↦ ?_) u
  · simpa [lhs₁, rhs₁, lhs₂, rhs₂, inclusion_single] using h₂
  · change CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (CircleSobolev.single k x))
          (CircleSobolev.single m y)) =
      crossH1H0 (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (CircleSobolev.single k x))
          (CircleSobolev.single m y) +
        crossH1H0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (CircleSobolev.single k x))
          (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (CircleSobolev.single m y))
    rw [inclusion_single, derivative_single, derivative_single,
      crossPeriodic_def, convolution_single_single, derivative_single, crossH1H0_single_single,
      crossH1H0_single_single, ← map_add]
    congr 1
    rw [map_smul, smul_apply, map_smul, ← add_smul]
    congr 1; push_cast; ring

end UnitSphereAndCrossH1H0

/-! ### 3. 1D Periodic Gagliardo--Nirenberg, Sobolev Interpolation, and Volterra Gr\"onwall -/

section InterpolationAndGronwall

theorem intervalIntegral_norm_toContinuousMap_sq_gen (L : ℝ) [hL : Fact (0 < L)]
    {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s E₃) :
    (∫ ξ in (0 : ℝ)..L, ‖toContinuousMap L hs u (ξ : AddCircle L)‖ ^ 2) =
      l2Norm L (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) ^ 2 := by
  have hint_eq := l2Inner_eq_intervalIntegral L hs u u
  have hre := congrArg Complex.re hint_eq
  have hl2 : (l2Inner L (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u)
      (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u)).re =
      l2Norm L (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) ^ 2 := by
    rw [l2Inner_def, Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
      l2Norm_sq hL.out.le]
  have hcont : Continuous fun ξ : ℝ ↦
      inner ℂ (toContinuousMap L hs u (ξ : AddCircle L))
        (toContinuousMap L hs u (ξ : AddCircle L)) := by
    have hu : Continuous fun ξ : ℝ ↦ toContinuousMap L hs u (ξ : AddCircle L) :=
      (toContinuousMap L hs u).continuous.comp QuotientAddGroup.continuous_mk
    exact hu.inner hu
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
  simp only [Complex.reCLM_apply] at hcomm
  rw [hl2] at hre
  rw [hre, ← hcomm]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- **1D periodic Gagliardo--Nirenberg inequality** for mean-zero real-periodic curves in
$H^1(\mathbb{T}_L, \mathbb{R}^3)$: $\|u\|_{L^\infty}^2 \le 2 \|u\|_{L^2} \|u_s\|_{L^2}$. -/
theorem norm_toContinuousMap_sq_le_of_coeff_zero (L : ℝ) [hL : Fact (0 < L)]
    {u : CircleSobolev 2 E₃} (hu_real : IsRealPeriodic u) (hmean : u.coeff 0 = 0)
    (θ : AddCircle L) :
    ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u θ‖ ^ 2 ≤
      2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) *
        l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u) := by
  have hL0 : 0 < L := hL.out
  let f : ℝ → R₃ := fun s ↦ realRep L (by norm_num : (1 / 2 : ℝ) < 2) u (s : AddCircle L)
  let f' : ℝ → R₃ := fun s ↦
    realRep L (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u) (s : AddCircle L)
  have hu'_real : IsRealPeriodic (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u) :=
    hu_real.derivative L _
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s := by
    have hd := hasDerivAt_toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) u s
    exact (reE3.hasFDerivAt.comp_hasDerivAt s hd)
  have hf_per (s : ℝ) : f (s + L) = f s := by
    simp [f, QuotientAddGroup.mk_add_of_mem]
  have hf_cont : Continuous f :=
    (realRep L (by norm_num : (1 / 2 : ℝ) < 2) u).continuous.comp QuotientAddGroup.continuous_mk
  have hf'_cont : Continuous f' :=
    (realRep L (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u)).continuous.comp
      QuotientAddGroup.continuous_mk
  have hf_int_zero : ∫ s in (0 : ℝ)..L, f s = 0 := by
    have hf0 := fourierCoeff_toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u 0
    rw [hmean, AddCircle.fourierCoeff_eq_intervalIntegral _ 0 0, zero_add] at hf0
    have hintC : ∫ s in (0 : ℝ)..L, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u
        (s : AddCircle L) = 0 := by
      simp only [neg_zero, AddCircle.fourier_zero, one_smul] at hf0
      exact (smul_eq_zero.mp hf0).resolve_left (one_div_ne_zero hL0.ne')
    have hre := congrArg reE3 hintC
    have hcomm := reE3.intervalIntegral_comp_comm
      (((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u).continuous.comp
        QuotientAddGroup.continuous_mk).intervalIntegrable (μ := MeasureTheory.volume) 0 L)
    rw [map_zero] at hre
    exact hcomm.trans hre
  -- For each coordinate i : Fin 3, f_i has mean 0 on [0, L], hence vanishes at some s₀ ∈ [0, L]
  have hcomp_zero (i : Fin 3) : ∃ s₀ ∈ Set.Icc (0 : ℝ) L, f s₀ i = 0 := by
    let g : ℝ → ℝ := fun s ↦ f s i
    have hg_cont : Continuous g := (PiLp.continuous_apply 2 _ i).comp hf_cont
    have hg_int : ∫ s in (0 : ℝ)..L, g s = 0 := by
      have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hf_int_zero
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
      rw [map_zero] at hproj
      exact hcomm.trans hproj
    by_contra hne
    push Not at hne
    have hconn : IsPreconnected (g '' Set.Icc 0 L) :=
      (isPreconnected_Icc).image g hg_cont.continuousOn
    rcases lt_or_gt_of_ne (hne 0 ⟨le_rfl, hL0.le⟩) with hneg | hpos
    · have hall : ∀ s ∈ Set.Icc (0 : ℝ) L, g s < 0 := by
        intro s hs
        by_contra hge
        push Not at hge
        have h0mem : (0 : ℝ) ∈ Set.Icc (g 0) (g s) := ⟨hneg.le, hge⟩
        have hsub := hconn.Icc_subset ⟨0, ⟨le_rfl, hL0.le⟩, rfl⟩ ⟨s, hs, rfl⟩ h0mem
        obtain ⟨s₀, hs₀, hgs₀⟩ := hsub
        exact hne s₀ hs₀ hgs₀
      have hneg_int : ∫ s in (0 : ℝ)..L, g s < 0 := by
        have hlt : 0 < ∫ s in (0 : ℝ)..L, -g s :=
          intervalIntegral.integral_pos hL0 (hg_cont.neg.continuousOn)
            (fun s hs ↦ neg_nonneg.mpr (hall s (Set.Ioc_subset_Icc_self hs)).le)
            ⟨0, ⟨le_rfl, hL0.le⟩, neg_pos.mpr hneg⟩
        rw [intervalIntegral.integral_neg] at hlt
        linarith
      linarith
    · have hall : ∀ s ∈ Set.Icc (0 : ℝ) L, 0 < g s := by
        intro s hs
        by_contra hle
        push Not at hle
        have h0mem : (0 : ℝ) ∈ Set.Icc (g s) (g 0) := ⟨hle, hpos.le⟩
        have hsub := hconn.Icc_subset ⟨s, hs, rfl⟩ ⟨0, ⟨le_rfl, hL0.le⟩, rfl⟩ h0mem
        obtain ⟨s₀, hs₀, hgs₀⟩ := hsub
        exact hne s₀ hs₀ hgs₀
      have hpos_int : 0 < ∫ s in (0 : ℝ)..L, g s :=
        intervalIntegral.integral_pos hL0 hg_cont.continuousOn
          (fun s hs ↦ (hall s (Set.Ioc_subset_Icc_self hs)).le)
          ⟨0, ⟨le_rfl, hL0.le⟩, hpos⟩
      linarith
  -- Choose representative s ∈ [0, L] for θ
  obtain ⟨s_raw, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let k : ℤ := ⌊s_raw / L⌋
  let s : ℝ := s_raw - k * L
  have hs_mem : s ∈ Set.Icc (0 : ℝ) L := by
    have h1 : (k : ℝ) ≤ s_raw / L := Int.floor_le (s_raw / L)
    have h2 : s_raw / L < (k : ℝ) + 1 := Int.lt_floor_add_one (s_raw / L)
    constructor
    · have := (le_div_iff₀ hL0).mp h1; linarith
    · have := (div_lt_iff₀ hL0).mp h2; linarith
  have hs_coe : (s : AddCircle L) = (s_raw : AddCircle L) := by
    have hmem : s - s_raw ∈ AddSubgroup.zmultiples L := by
      refine ⟨-k, ?_⟩
      simp [s, zsmul_eq_mul]
    exact (QuotientAddGroup.eq).mpr (by simpa [sub_eq_add_neg, add_comm] using
      (AddSubgroup.neg_mem _ hmem))
  -- For each coordinate i, f(s)_i^2 ≤ 2 ∫_0^L |f_i| |f'_i|
  have hcomp_bd (i : Fin 3) :
      (f s i) ^ 2 ≤ 2 * ∫ τ in (0 : ℝ)..L, |f τ i| * |f' τ i| := by
    obtain ⟨s₀, hs₀, hzero⟩ := hcomp_zero i
    have hd (τ : ℝ) : HasDerivAt (fun t ↦ (f t i) ^ 2) (2 * f τ i * f' τ i) τ := by
      have h1 : HasDerivAt (fun t ↦ f t i) (f' τ i) τ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ (hf_deriv τ))
      have hmul := h1.fun_mul h1
      have hfun : (fun t ↦ f t i * f t i) = fun t ↦ (f t i) ^ 2 := funext fun t ↦ (sq _).symm
      rw [hfun] at hmul
      exact hmul.congr_deriv (by ring)
    have hcont_d : Continuous fun τ : ℝ ↦ 2 * f τ i * f' τ i :=
      ((continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp hf_cont)).mul
        ((PiLp.continuous_apply 2 _ i).comp hf'_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s₀) (b := s)
      (fun τ _ ↦ hd τ) (hcont_d.intervalIntegrable s₀ s)
    rw [hzero, zero_pow two_ne_zero, sub_zero] at hftc
    rw [← hftc]
    have hsub_int : |∫ τ in s₀..s, 2 * f τ i * f' τ i| ≤
        ∫ τ in (0 : ℝ)..L, |2 * f τ i * f' τ i| := by
      have habs_cont : Continuous fun τ : ℝ ↦ |2 * f τ i * f' τ i| := hcont_d.abs
      rcases le_total s₀ s with hle | hle
      · calc |∫ τ in s₀..s, 2 * f τ i * f' τ i|
            ≤ ∫ τ in s₀..s, |2 * f τ i * f' τ i| :=
              intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ τ in (0 : ℝ)..s, |2 * f τ i * f' τ i| := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (habs_cont.intervalIntegrable 0 s₀) (habs_cont.intervalIntegrable s₀ s)]
              exact le_add_of_nonneg_left
                (intervalIntegral.integral_nonneg hs₀.1 fun _ _ ↦ abs_nonneg _)
          _ ≤ ∫ τ in (0 : ℝ)..L, |2 * f τ i * f' τ i| := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (habs_cont.intervalIntegrable 0 s) (habs_cont.intervalIntegrable s L)]
              exact le_add_of_nonneg_right
                (intervalIntegral.integral_nonneg hs_mem.2 fun _ _ ↦ abs_nonneg _)
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ τ in s..s₀, 2 * f τ i * f' τ i|
            ≤ ∫ τ in s..s₀, |2 * f τ i * f' τ i| :=
              intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ τ in (0 : ℝ)..s₀, |2 * f τ i * f' τ i| := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (habs_cont.intervalIntegrable 0 s) (habs_cont.intervalIntegrable s s₀)]
              exact le_add_of_nonneg_left
                (intervalIntegral.integral_nonneg hs_mem.1 fun _ _ ↦ abs_nonneg _)
          _ ≤ ∫ τ in (0 : ℝ)..L, |2 * f τ i * f' τ i| := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (habs_cont.intervalIntegrable 0 s₀) (habs_cont.intervalIntegrable s₀ L)]
              exact le_add_of_nonneg_right
                (intervalIntegral.integral_nonneg hs₀.2 fun _ _ ↦ abs_nonneg _)
    calc ∫ τ in s₀..s, 2 * f τ i * f' τ i
        ≤ |∫ τ in s₀..s, 2 * f τ i * f' τ i| := le_abs_self _
      _ ≤ ∫ τ in (0 : ℝ)..L, |2 * f τ i * f' τ i| := hsub_int
      _ = 2 * ∫ τ in (0 : ℝ)..L, |f τ i| * |f' τ i| := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  -- Sum over i : Fin 3 and apply Cauchy--Schwarz
  have hnorm_eq : ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u (s_raw : AddCircle L)‖ ^ 2 =
      ∑ i : Fin 3, (f s i) ^ 2 := by
    rw [← hs_coe, toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hu_real, norm_ofRealE3,
      EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_eq]
  have hci (i : Fin 3) : Continuous fun τ : ℝ ↦ |f τ i| * |f' τ i| :=
    (((PiLp.continuous_apply 2 _ i).comp hf_cont).abs).mul
      (((PiLp.continuous_apply 2 _ i).comp hf'_cont).abs)
  have hsum_le : (∑ i : Fin 3, (f s i) ^ 2) ≤
      2 * ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ := by
    calc (∑ i : Fin 3, (f s i) ^ 2)
        ≤ ∑ i : Fin 3, (2 * ∫ τ in (0 : ℝ)..L, |f τ i| * |f' τ i|) :=
          Finset.sum_le_sum fun i _ ↦ hcomp_bd i
      _ = 2 * ∑ i : Fin 3, ∫ τ in (0 : ℝ)..L, |f τ i| * |f' τ i| := by
          rw [Finset.mul_sum]
      _ = 2 * ∫ τ in (0 : ℝ)..L, ∑ i : Fin 3, |f τ i| * |f' τ i| := by
          congr 1
          simp only [Fin.sum_univ_three]
          have h01 := intervalIntegral.integral_add
            ((hci 0).intervalIntegrable (μ := MeasureTheory.volume) 0 L)
            ((hci 1).intervalIntegrable (μ := MeasureTheory.volume) 0 L)
          have h012 := intervalIntegral.integral_add
            (f := fun τ ↦ |f τ 0| * |f' τ 0| + |f τ 1| * |f' τ 1|)
            (((hci 0).add (hci 1)).intervalIntegrable (μ := MeasureTheory.volume) 0 L)
            ((hci 2).intervalIntegrable (μ := MeasureTheory.volume) 0 L)
          exact (h012.trans (congrArg (· + _) h01)).symm
      _ ≤ 2 * ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ := by
          gcongr
          refine intervalIntegral.integral_mono hL0.le ?_ ?_ fun τ ↦ ?_
          · have hc : Continuous fun τ : ℝ ↦ ∑ i : Fin 3, |f τ i| * |f' τ i| := by
              simp only [Fin.sum_univ_three]
              exact ((hci 0).add (hci 1)).add (hci 2)
            exact hc.intervalIntegrable 0 L
          · exact (hf_cont.norm.mul hf'_cont.norm).intervalIntegrable 0 L
          · have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
              (fun i ↦ |f τ i|) (fun i ↦ |f' τ i|)
            simpa only [← Real.norm_eq_abs, ← EuclideanSpace.norm_eq] using hcs
  -- Apply Cauchy--Schwarz to ∫ ‖f‖ * ‖f'‖ ≤ (∫ ‖f‖^2)^{1/2} (∫ ‖f'‖^2)^{1/2}
  have hf_l2 : ∫ τ in (0 : ℝ)..L, ‖f τ‖ ^ 2 =
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) ^ 2 := by
    rw [← intervalIntegral_norm_toContinuousMap_sq_gen L (by norm_num : (1 / 2 : ℝ) < 2) u]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hu_real, norm_ofRealE3]
  have hf'_l2 : ∫ τ in (0 : ℝ)..L, ‖f' τ‖ ^ 2 =
      l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u) ^ 2 := by
    have hinc : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u) =
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rw [← hinc, ← intervalIntegral_norm_toContinuousMap_sq_gen L (by norm_num : (1 / 2 : ℝ) < 1)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hu'_real, norm_ofRealE3]
  set A := l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)
  set B := l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u)
  have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hcs_int : ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ ≤ A * B := by
    by_cases hA : A = 0
    · have h0 : ∫ τ in (0 : ℝ)..L, ‖f τ‖ ^ 2 = 0 := by rw [hf_l2, hA, zero_pow two_ne_zero]
      have hzero : ∀ τ ∈ Set.Icc (0 : ℝ) L, ‖f τ‖ = 0 := by
        intro τ hτ
        by_contra hne
        have hpos : 0 < ‖f τ‖ ^ 2 := sq_pos_of_ne_zero hne
        have hint_pos : 0 < ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 :=
          intervalIntegral.integral_pos hL0
            (by fun_prop : Continuous fun x ↦ ‖f x‖ ^ 2).continuousOn
            (fun x _ ↦ sq_nonneg _) ⟨τ, hτ, hpos⟩
        linarith
      have : ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ = 0 := by
        refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hL0.le] at hτ
        simp [hzero τ hτ]
      rw [this, hA, zero_mul]
    · by_cases hB : B = 0
      · have h0 : ∫ τ in (0 : ℝ)..L, ‖f' τ‖ ^ 2 = 0 := by rw [hf'_l2, hB, zero_pow two_ne_zero]
        have hzero : ∀ τ ∈ Set.Icc (0 : ℝ) L, ‖f' τ‖ = 0 := by
          intro τ hτ
          by_contra hne
          have hpos : 0 < ‖f' τ‖ ^ 2 := sq_pos_of_ne_zero hne
          have hint_pos : 0 < ∫ x in (0 : ℝ)..L, ‖f' x‖ ^ 2 :=
            intervalIntegral.integral_pos hL0
              (by fun_prop : Continuous fun x ↦ ‖f' x‖ ^ 2).continuousOn
              (fun x _ ↦ sq_nonneg _) ⟨τ, hτ, hpos⟩
          linarith
        have : ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ = 0 := by
          refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [Set.uIcc_of_le hL0.le] at hτ
          simp [hzero τ hτ]
        rw [this, hB, mul_zero]
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
        have hpt (τ : ℝ) : ‖f τ‖ * ‖f' τ‖ ≤ (B / (2 * A)) * ‖f τ‖ ^ 2 +
            (A / (2 * B)) * ‖f' τ‖ ^ 2 := by
          have h2AB : 0 < 2 * A * B := by positivity
          have hdiff : 0 ≤ (B * ‖f τ‖ - A * ‖f' τ‖) ^ 2 := sq_nonneg _
          have hmul : 2 * A * B * (‖f τ‖ * ‖f' τ‖) ≤
              2 * A * B * ((B / (2 * A)) * ‖f τ‖ ^ 2 + (A / (2 * B)) * ‖f' τ‖ ^ 2) := by
            have hr : 2 * A * B * ((B / (2 * A)) * ‖f τ‖ ^ 2 + (A / (2 * B)) * ‖f' τ‖ ^ 2) =
                B ^ 2 * ‖f τ‖ ^ 2 + A ^ 2 * ‖f' τ‖ ^ 2 := by
              field_simp [hA, hB]
            rw [hr]; nlinarith
          exact le_of_mul_le_mul_left hmul h2AB
        have hci1 : Continuous fun τ : ℝ ↦ B / (2 * A) * ‖f τ‖ ^ 2 := by fun_prop
        have hci2 : Continuous fun τ : ℝ ↦ A / (2 * B) * ‖f' τ‖ ^ 2 := by fun_prop
        have hmono := intervalIntegral.integral_mono hL0.le
          ((by fun_prop : Continuous fun τ : ℝ ↦ ‖f τ‖ * ‖f' τ‖).intervalIntegrable
            (μ := MeasureTheory.volume) 0 L)
          ((hci1.add hci2).intervalIntegrable (μ := MeasureTheory.volume) 0 L)
          hpt
        have hadd := intervalIntegral.integral_add
          (hci1.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
          (hci2.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
        dsimp only [Pi.add_apply] at hmono
        rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hf_l2, hf'_l2] at hmono
        have hrhs : B / (2 * A) * A ^ 2 + A / (2 * B) * B ^ 2 = A * B := by
          field_simp [hA, hB]; ring
        linarith
  calc (∑ i : Fin 3, (f s i) ^ 2) ≤ 2 * ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ := hsum_le
    _ ≤ 2 * (A * B) := mul_le_mul_of_nonneg_left hcs_int (by norm_num)
    _ = 2 * A * B := by ring

/-- **1D periodic $L^2$ derivative interpolation**:
$\|u_s\|_{L^2}^2 \le \|u\|_{L^2} \|u_{ss}\|_{L^2}$ for $u \in H^2(\mathbb{T}_L, \mathbb{C}^3)$. -/
theorem l2Norm_deriv_sq_le (L : ℝ) [hL : Fact (0 < L)] (u : CircleSobolev 2 E₃) :
    l2Norm L (derivIter L 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u) ^ 2 ≤
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) *
        l2Norm L (derivIter L 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u) := by
  have hL0 : 0 ≤ L := hL.out.le
  let u1 : CircleSobolev 1 E₃ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u
  let du1 : CircleSobolev 1 E₃ := CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u
  have hdu0 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) u1 =
      derivIter L 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u :=
    CircleSobolev.ext (funext fun n ↦ by simp [u1])
  have hinc_du : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) du1 =
      derivIter L 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u :=
    CircleSobolev.ext (funext fun n ↦ by simp [du1])
  have hinc_u : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u1 =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u :=
    inclusion_inclusion _ _ u
  have hd2 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) du1 =
      derivIter L 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u :=
    CircleSobolev.ext (funext fun n ↦ by simp [du1, sq, mul_smul])
  have hibp := l2Inner_derivative_right L u1 du1
  rw [hinc_u, hd2, hdu0, hinc_du] at hibp
  have hsq : l2Norm L (derivIter L 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u) ^ 2 =
      ‖l2Inner L (derivIter L 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u)
        (derivIter L 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u)‖ := by
    rw [l2Inner_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), l2Norm_sq hL0]
  rw [hsq, ← norm_neg, ← hibp, l2Inner_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hL0]
  calc L * ‖inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)
          (derivIter L 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u)‖
      ≤ L * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u‖ *
          ‖derivIter L 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hL0
    _ = (Real.sqrt L * Real.sqrt L) *
          (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u‖ *
            ‖derivIter L 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u‖) := by
        rw [Real.mul_self_sqrt hL0]
    _ = l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) *
          l2Norm L (derivIter L 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u) := by
        rw [l2Norm_def, l2Norm_def]; ring

/-- **Midpoint Sobolev interpolation**: for $a \le b \le c$ with $2 b = a + c$ and
$u \in H^c(\mathbb{T}_L, E)$, $\|u\|_{H^b}^2 \le \|u\|_{H^a} \|u\|_{H^c}$. -/
theorem norm_inclusion_midpoint_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hmid : 2 * b = a + c) (u : CircleSobolev c E) :
    ‖CircleSobolev.inclusion hbc u‖ ^ 2 ≤
      ‖CircleSobolev.inclusion (hab.trans hbc) u‖ * ‖u‖ := by
  have hac : a ≤ c := hab.trans hbc
  have hm := hasSum_norm_sq (CircleSobolev.inclusion hbc u)
  have ha := hasSum_norm_sq (CircleSobolev.inclusion hac u)
  have hc := hasSum_norm_sq u
  simp only [coeff_inclusion] at hm ha
  set A := ‖CircleSobolev.inclusion hac u‖
  set C := ‖u‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  by_cases hA : A = 0
  · have hu0 : u = 0 := inclusion_injective hac (by simpa using norm_eq_zero.mp hA)
    simp only [hu0, map_zero, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg hA0 hC0
  · by_cases hC : C = 0
    · have hu0 : u = 0 := norm_eq_zero.mp hC
      simp only [hu0, map_zero, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hA0 hC0
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC)
      have hpt (n : ℤ) :
          weight (2 * b) n * ‖u.coeff n‖ ^ 2 ≤
            (C / (2 * A)) * (weight (2 * a) n * ‖u.coeff n‖ ^ 2) +
              (A / (2 * C)) * (weight (2 * c) n * ‖u.coeff n‖ ^ 2) := by
        have hw : weight (2 * b) n = weight a n * weight c n := by
          rw [hmid, weight_add]
        have hwa : weight (2 * a) n = weight a n ^ 2 := by
          rw [two_mul, weight_add, sq]
        have hwc : weight (2 * c) n = weight c n ^ 2 := by
          rw [two_mul, weight_add, sq]
        rw [hw, hwa, hwc]
        have h2AC : 0 < 2 * A * C := by positivity
        have hdiff : 0 ≤ (C * weight a n - A * weight c n) ^ 2 := sq_nonneg _
        have hbase : weight a n * weight c n ≤
            (C / (2 * A)) * weight a n ^ 2 + (A / (2 * C)) * weight c n ^ 2 := by
          have hmul : 2 * A * C * (weight a n * weight c n) ≤
              2 * A * C * ((C / (2 * A)) * weight a n ^ 2 + (A / (2 * C)) * weight c n ^ 2) := by
            have hr : 2 * A * C * ((C / (2 * A)) * weight a n ^ 2 +
                (A / (2 * C)) * weight c n ^ 2) =
                C ^ 2 * weight a n ^ 2 + A ^ 2 * weight c n ^ 2 := by
              field_simp [hA, hC]
            rw [hr]; nlinarith
          exact le_of_mul_le_mul_left hmul h2AC
        nlinarith [sq_nonneg ‖u.coeff n‖]
      have hsum_rhs := (ha.mul_left (C / (2 * A))).add (hc.mul_left (A / (2 * C)))
      have hle := hasSum_le hpt hm hsum_rhs
      have hrhs : C / (2 * A) * A ^ 2 + A / (2 * C) * C ^ 2 = A * C := by
        field_simp [hA, hC]; ring
      linarith

/-- **$H^{-1}/H^3 \to H^2$ Sobolev interpolation**: for $u \in H^3(\mathbb{T}_L, E)$,
$\|u\|_{H^2}^4 \le \|u\|_{H^{-1}} \|u\|_{H^3}^3$. -/
theorem norm_inclusion_h2_pow_four_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : CircleSobolev 3 E) :
    ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) u‖ ^ 4 ≤
      ‖CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 3) u‖ * ‖u‖ ^ 3 := by
  have h1 : ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) u‖ ^ 2 ≤
      ‖CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 3) u‖ * ‖u‖ :=
    norm_inclusion_midpoint_sq_le (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num) u
  have h2 : ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) u‖ ^ 2 ≤
      ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) u‖ * ‖u‖ :=
    norm_inclusion_midpoint_sq_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
      (by norm_num) u
  calc ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) u‖ ^ 4
      = (‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) u‖ ^ 2) ^ 2 := by ring
    _ ≤ (‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) u‖ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = ‖CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) u‖ ^ 2 * ‖u‖ ^ 2 := by ring
    _ ≤ (‖CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 3) u‖ * ‖u‖) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ‖CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 3) u‖ * ‖u‖ ^ 3 := by ring

/-- **Volterra integral Gr\"onwall inequality**: if $u$ is continuous on $[0, T]$ and satisfies
$u(t) \le A + M \int_0^t u(\tau)\,d\tau$ ($M \ge 0$), then $u(t) \le A e^{M t}$ on $[0, T]$. -/
theorem volterra_le_exp {T M A : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hineq : ∀ t ∈ Set.Icc 0 T, u t ≤ A + M * ∫ τ in (0 : ℝ)..t, u τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t ≤ A * Real.exp (M * t) := by
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hu.integrableOn_Icc hM
    ((MeasureTheory.ae_restrict_mem measurableSet_Icc).mono hineq) ht (hineq t ht)

end InterpolationAndGronwall

end VortexFilament

end
