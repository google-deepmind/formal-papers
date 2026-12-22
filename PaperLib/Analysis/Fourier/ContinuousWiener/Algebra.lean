module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Continuous $L^1(V)$ Convolution Banach $\star$-Algebras and the Wiener Algebra $W_0(V)$

This module constructs the commutative non-unital Banach $\star$-algebra
`MeasureTheory.L1ConvStarAlgebra V` of complex-valued integrable functions on a finite-dimensional
real inner-product space `V` under Bochner convolution and the isometric involution
$f^*(v) = \overline{f(-v)}$, defines the Fourier transform as an injective contractive
$\star$-algebra homomorphism `Real.fourierTransformC₀ : L1ConvStarAlgebra V →⋆ₙₐ[ℂ] C₀(V, ℂ)` onto
the continuous Wiener subalgebra `Real.wienerSubalgebra V`, and establishes non-unitality,
unboundedness of the inverse, and non-closedness (hence non-completeness and properness) of
`Real.wienerSubalgebra V` whenever `V` is nontrivial via complex Gaussian witnesses.

## Main declarations

* `MeasureTheory.L1ConvStarAlgebra`, `MeasureTheory.L1ConvStarAlgebra.linearIsometryEquiv`,
  `MeasureTheory.L1ConvStarAlgebra.ofIntegrable`, `MeasureTheory.L1ConvStarAlgebra.norm_mul_le`:
  the commutative non-unital complex Banach $\star$-algebra of $L^1(V, \mathbb{C})$ under
  convolution.
* `Real.fourierTransformC₀`, `Real.fourierTransformC₀_apply`, `Real.norm_fourierTransformC₀_le`,
  `Real.fourierTransformC₀_injective`: the continuous Fourier $\star$-homomorphism
  `L1ConvStarAlgebra V →⋆ₙₐ[ℂ] C₀(V, ℂ)` and its injectivity via tempered distributions.
* `Real.wienerSubalgebra`, `Real.fourierTransformC₀Equiv`: the Wiener $\star$-subalgebra
  $W_0(V) \subseteq C_0(V, \mathbb{C})$ and its algebraic $\star$-isomorphism with
  `L1ConvStarAlgebra V`.
* `MeasureTheory.L1ConvStarAlgebra.no_left_identity`,
  `Real.wienerSubalgebra_no_left_identity`, `Real.exists_ne_one_of_zeroAtInfty`,
  `Real.not_exists_norm_le_fourierTransformC₀`, `Real.not_isClosed_wienerSubalgebra`,
  `Real.not_isComplete_wienerSubalgebra`, `Real.not_surjective_fourierTransformC₀`:
  non-unitality, lack of inverse norm control, and non-closedness of $W_0(V)$ inside
  `C₀(V, ℂ)` for `[Nontrivial V]`.

## References

* E. Liflyand, A. Mirotin, *Algebras of Hausdorff Operators on the Real Line*, arXiv:2306.14000
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace SchwartzMap ZeroAtInfty

namespace MeasureTheory

/-- The commutative non-unital complex Banach $\star$-algebra of $L^1(V, \mathbb{C})$ under
convolution and the involution $f^*(v) = \overline{f(-v)}$, wrapping `Lp ℂ 1 (volume : Measure V)`
via `toConv` and `ofConv`. -/
@[ext]
structure L1ConvStarAlgebra (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] where
  /-- Regard an element of `Lp ℂ 1 volume` as an element of the convolution algebra. -/
  toConv ::
  /-- The underlying `L¹` element of a member of the convolution algebra. -/
  ofConv : Lp ℂ 1 (volume : Measure V)

section ConvAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace L1ConvStarAlgebra

section Basics

@[simp] theorem ofConv_toConv (f : Lp ℂ 1 (volume : Measure V)) :
    (toConv f : L1ConvStarAlgebra V).ofConv = f := (rfl)

@[simp] theorem toConv_ofConv (a : L1ConvStarAlgebra V) : toConv a.ofConv = a := (rfl)

/-- `ofConv` is injective on `L1ConvStarAlgebra V`. -/
theorem ofConv_injective :
    Function.Injective (ofConv : L1ConvStarAlgebra V → Lp ℂ 1 (volume : Measure V)) :=
  fun _ _ ↦ L1ConvStarAlgebra.ext

variable (V) in
/-- Equivalence between `L1ConvStarAlgebra V` and `Lp ℂ 1 (volume : Measure V)`. -/
def equiv : L1ConvStarAlgebra V ≃ Lp ℂ 1 (volume : Measure V) :=
  ⟨ofConv, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem equiv_apply (a : L1ConvStarAlgebra V) : equiv V a = a.ofConv := (rfl)

@[simp] theorem equiv_symm_apply (f : Lp ℂ 1 (volume : Measure V)) :
    (equiv V).symm f = toConv f := (rfl)

/-- Additive commutative group structure on `L1ConvStarAlgebra V`. -/
instance instAddCommGroup : AddCommGroup (L1ConvStarAlgebra V) := (equiv V).addCommGroup

variable (V) in
/-- Additive equivalence between `L1ConvStarAlgebra V` and `Lp ℂ 1 (volume : Measure V)`. -/
def addEquiv : L1ConvStarAlgebra V ≃+ Lp ℂ 1 (volume : Measure V) :=
  { equiv V with map_add' _ _ := rfl }

@[simp] theorem addEquiv_apply (a : L1ConvStarAlgebra V) : addEquiv V a = a.ofConv := (rfl)

@[simp] theorem addEquiv_symm_apply (f : Lp ℂ 1 (volume : Measure V)) :
    (addEquiv V).symm f = toConv f := (rfl)

/-- Complex module structure on `L1ConvStarAlgebra V`. -/
instance instModule : Module ℂ (L1ConvStarAlgebra V) := (addEquiv V).module ℂ

@[simp] theorem ofConv_zero : (0 : L1ConvStarAlgebra V).ofConv = 0 := (rfl)

@[simp] theorem ofConv_add (a b : L1ConvStarAlgebra V) :
    (a + b).ofConv = a.ofConv + b.ofConv := (rfl)

@[simp] theorem ofConv_neg (a : L1ConvStarAlgebra V) : (-a).ofConv = -a.ofConv := (rfl)

@[simp] theorem ofConv_sub (a b : L1ConvStarAlgebra V) :
    (a - b).ofConv = a.ofConv - b.ofConv := (rfl)

@[simp] theorem ofConv_smul (c : ℂ) (a : L1ConvStarAlgebra V) :
    (c • a).ofConv = c • a.ofConv := (rfl)

variable (V) in
/-- Complex linear equivalence between `L1ConvStarAlgebra V` and `Lp ℂ 1 (volume : Measure V)`. -/
def linearEquiv : L1ConvStarAlgebra V ≃ₗ[ℂ] Lp ℂ 1 (volume : Measure V) :=
  { addEquiv V with map_smul' _ _ := rfl }

@[simp] theorem linearEquiv_apply (a : L1ConvStarAlgebra V) : linearEquiv V a = a.ofConv := (rfl)

@[simp] theorem linearEquiv_symm_apply (f : Lp ℂ 1 (volume : Measure V)) :
    (linearEquiv V).symm f = toConv f := (rfl)

/-- Normed additive commutative group structure on `L1ConvStarAlgebra V` induced by `ofConv`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (L1ConvStarAlgebra V) :=
  NormedAddCommGroup.induced _ _ (linearEquiv V : L1ConvStarAlgebra V ≃ₗ[ℂ] _)
    (linearEquiv V).injective

/-- Normed complex vector space structure on `L1ConvStarAlgebra V` induced by `ofConv`. -/
instance instNormedSpace : NormedSpace ℂ (L1ConvStarAlgebra V) :=
  NormedSpace.induced ℂ _ _ (linearEquiv V : L1ConvStarAlgebra V ≃ₗ[ℂ] _)

/-- Definitional equation `‖a‖ = ‖a.ofConv‖` for the $L^1$ norm on `L1ConvStarAlgebra V`. -/
theorem norm_def (a : L1ConvStarAlgebra V) : ‖a‖ = ‖a.ofConv‖ := (rfl)

@[simp] theorem norm_ofConv (a : L1ConvStarAlgebra V) : ‖a.ofConv‖ = ‖a‖ := (rfl)

@[simp] theorem norm_toConv (f : Lp ℂ 1 (volume : Measure V)) :
    ‖(toConv f : L1ConvStarAlgebra V)‖ = ‖f‖ := (rfl)

variable (V) in
/-- Complex linear isometric equivalence between `L1ConvStarAlgebra V` and
`Lp ℂ 1 (volume : Measure V)`. -/
def linearIsometryEquiv : L1ConvStarAlgebra V ≃ₗᵢ[ℂ] Lp ℂ 1 (volume : Measure V) :=
  { linearEquiv V with norm_map' := norm_ofConv }

@[simp] theorem linearIsometryEquiv_apply (a : L1ConvStarAlgebra V) :
    linearIsometryEquiv V a = a.ofConv := (rfl)

@[simp] theorem linearIsometryEquiv_symm_apply (f : Lp ℂ 1 (volume : Measure V)) :
    (linearIsometryEquiv V).symm f = toConv f := (rfl)

/-- Completeness of `L1ConvStarAlgebra V` inherited isometrically from
`Lp ℂ 1 (volume : Measure V)`. -/
instance instCompleteSpace : CompleteSpace (L1ConvStarAlgebra V) :=
  (linearIsometryEquiv V).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- The underlying representative of `a : L1ConvStarAlgebra V` is integrable on `V`. -/
theorem integrable_ofConv (a : L1ConvStarAlgebra V) :
    Integrable (a.ofConv : V → ℂ) :=
  L1.integrable_coeFn a.ofConv

/-- Norm formula `‖a‖ = ∫ v, ‖a.ofConv v‖ ∂volume`. -/
theorem norm_eq_integral (a : L1ConvStarAlgebra V) :
    ‖a‖ = ∫ v : V, ‖a.ofConv v‖ ∂volume :=
  L1.norm_eq_integral_norm a.ofConv

/-- Construct an element of `L1ConvStarAlgebra V` from an integrable function `f : V → ℂ`. -/
def ofIntegrable (f : V → ℂ) (hf : Integrable f) : L1ConvStarAlgebra V :=
  toConv ((memLp_one_iff_integrable.2 hf).toLp f)

/-- Definitional unfolding lemma for `ofIntegrable`. -/
theorem ofIntegrable_def (f : V → ℂ) (hf : Integrable f) :
    ofIntegrable f hf = toConv ((memLp_one_iff_integrable.2 hf).toLp f) := (rfl)

/-- The underlying `L¹` representative of `ofIntegrable f hf` equals `f` almost everywhere. -/
theorem coeFn_ofIntegrable (f : V → ℂ) (hf : Integrable f) :
    ((ofIntegrable f hf).ofConv : V → ℂ) =ᵐ[volume] f :=
  (memLp_one_iff_integrable.2 hf).coeFn_toLp

/-- The norm of `ofIntegrable f hf` equals `∫ v, ‖f v‖ ∂volume`. -/
theorem norm_ofIntegrable (f : V → ℂ) (hf : Integrable f) :
    ‖ofIntegrable f hf‖ = ∫ v : V, ‖f v‖ ∂volume := by
  rw [norm_eq_integral]
  exact integral_congr_ae ((coeFn_ofIntegrable f hf).mono fun _ h ↦ congrArg norm h)

/-- Two integrable functions that agree almost everywhere define the same element of
`L1ConvStarAlgebra V`. -/
theorem ofIntegrable_congr_ae {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfg : f =ᵐ[volume] g) : ofIntegrable f hf = ofIntegrable g hg := by
  ext1
  exact Lp.ext ((coeFn_ofIntegrable f hf).trans (hfg.trans (coeFn_ofIntegrable g hg).symm))

private theorem mul_flip_eq :
    (ContinuousLinearMap.mul ℂ ℂ).flip = ContinuousLinearMap.mul ℂ ℂ :=
  ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ by
    simp

/-- Convolution multiplication on `L1ConvStarAlgebra V`. -/
instance instMul : Mul (L1ConvStarAlgebra V) where
  mul a b :=
    ofIntegrable (a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv)
      (Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
        a.integrable_ofConv b.integrable_ofConv)

/-- The convolution product `(a * b).ofConv` agrees almost everywhere with the Bochner
convolution `(a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv)`. -/
theorem coeFn_mul (a b : L1ConvStarAlgebra V) :
    ((a * b).ofConv : V → ℂ) =ᵐ[volume] (a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv) :=
  coeFn_ofIntegrable _ _

/-- Young's convolution inequality: `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : L1ConvStarAlgebra V) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq_integral]
  have hab : Integrable (a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv) :=
    a.integrable_ofConv.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) b.integrable_ofConv
  have hnorm_ab : Integrable
      (fun x : V ↦ ‖(a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv) x‖) := hab.norm
  have hconv_norm :
      Integrable ((fun v : V ↦ ‖a.ofConv v‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (fun v : V ↦ ‖b.ofConv v‖)) :=
    a.integrable_ofConv.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
      b.integrable_ofConv.norm
  have hpt : ∀ x : V,
      ‖(a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv) x‖ ≤
        ((fun v : V ↦ ‖a.ofConv v‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
          (fun v : V ↦ ‖b.ofConv v‖)) x := by
    intro x
    change ‖∫ t : V, a.ofConv t * b.ofConv (x - t)‖ ≤ ∫ t : V, ‖a.ofConv t‖ * ‖b.ofConv (x - t)‖
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun t ↦ norm_mul _ _)
  calc
    ∫ v : V, ‖(a * b).ofConv v‖ ∂volume
        = ∫ v : V, ‖(a.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] b.ofConv) v‖ ∂volume :=
      integral_congr_ae ((coeFn_mul a b).mono fun _ h ↦ congrArg norm h)
    _ ≤ ∫ v : V, ((fun t : V ↦ ‖a.ofConv t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (fun t : V ↦ ‖b.ofConv t‖)) v ∂volume :=
      integral_mono hnorm_ab hconv_norm hpt
    _ = (∫ v : V, ‖a.ofConv v‖ ∂volume) * ∫ v : V, ‖b.ofConv v‖ ∂volume :=
      integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
        a.integrable_ofConv.norm b.integrable_ofConv.norm
    _ = ‖a‖ * ‖b‖ := by rw [← norm_eq_integral a, ← norm_eq_integral b]

private theorem mul_comm_aux (a b : L1ConvStarAlgebra V) : a * b = b * a := by
  ext1
  refine Lp.ext ((coeFn_mul a b).trans ?_)
  refine EventuallyEq.trans (EventuallyEq.of_eq ?_) (coeFn_mul b a).symm
  exact (convolution_symm (ContinuousLinearMap.mul ℂ ℂ) mul_flip_eq).symm

private theorem mul_assoc_aux (a b c : L1ConvStarAlgebra V) : a * b * c = a * (b * c) := by
  have ha := a.integrable_ofConv
  have hb := b.integrable_ofConv
  have hc := c.integrable_ofConv
  let B := ContinuousLinearMap.mul ℂ ℂ
  have h1 : ((a * b).ofConv ⋆[B] c.ofConv) = ((a.ofConv ⋆[B] b.ofConv) ⋆[B] c.ofConv) :=
    convolution_congr B (coeFn_mul a b) EventuallyEq.rfl
  have h2 : (a.ofConv ⋆[B] (b * c).ofConv) = (a.ofConv ⋆[B] (b.ofConv ⋆[B] c.ofConv)) :=
    convolution_congr B EventuallyEq.rfl (coeFn_mul b c)
  have hfg : ∀ᵐ y ∂volume, ConvolutionExistsAt a.ofConv b.ofConv y B volume :=
    ha.ae_convolution_exists B hb
  have hgk : ∀ᵐ x ∂volume,
      ConvolutionExistsAt (fun v ↦ ‖b.ofConv v‖) (fun v ↦ ‖c.ofConv v‖) x
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hb.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hc.norm
  have hfgk : ∀ᵐ x₀ ∂volume,
      ConvolutionExistsAt (fun v ↦ ‖a.ofConv v‖)
        ((fun v ↦ ‖b.ofConv v‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun v ↦ ‖c.ofConv v‖) x₀
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
    ha.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
      (hb.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hc.norm)
  have hassoc : ((a.ofConv ⋆[B] b.ofConv) ⋆[B] c.ofConv) =ᵐ[volume]
      (a.ofConv ⋆[B] (b.ofConv ⋆[B] c.ofConv)) := by
    filter_upwards [hfgk] with x₀ hx₀
    exact convolution_assoc B B B B (fun x y z ↦ mul_assoc x y z) ha.aestronglyMeasurable
      hb.aestronglyMeasurable hc.aestronglyMeasurable hfg hgk hx₀
  ext1
  refine Lp.ext ?_
  filter_upwards [coeFn_mul (a * b) c, coeFn_mul a (b * c), hassoc] with x hx1 hx2 hx3
  rw [hx1, h1, hx3, ← h2, ← hx2]

private theorem left_distrib_aux (a b c : L1ConvStarAlgebra V) : a * (b + c) = a * b + a * c := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hadd : (a.ofConv ⋆[B] (b + c).ofConv) =
      (a.ofConv ⋆[B] (fun x ↦ b.ofConv x + c.ofConv x)) :=
    convolution_congr B EventuallyEq.rfl (Lp.coeFn_add b.ofConv c.ofConv)
  have hab := a.integrable_ofConv.ae_convolution_exists B b.integrable_ofConv
  have hac := a.integrable_ofConv.ae_convolution_exists B c.integrable_ofConv
  ext1
  refine Lp.ext ?_
  filter_upwards [coeFn_mul a (b + c), Lp.coeFn_add (a * b).ofConv (a * c).ofConv,
    coeFn_mul a b, coeFn_mul a c, hab, hac] with x hx0 hsum hx1 hx2 h1 h2
  rw [hx0, hadd, ofConv_add, hsum, Pi.add_apply, hx1, hx2]
  exact h1.distrib_add h2

private theorem right_distrib_aux (a b c : L1ConvStarAlgebra V) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_aux, left_distrib_aux, mul_comm_aux c a, mul_comm_aux c b]

private theorem zero_mul_aux (a : L1ConvStarAlgebra V) : 0 * a = 0 := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  ext1
  refine Lp.ext ((coeFn_mul 0 a).trans ?_)
  have hz : ((0 : L1ConvStarAlgebra V).ofConv ⋆[B] a.ofConv) = (0 ⋆[B] a.ofConv) := by
    rw [ofConv_zero]
    exact convolution_congr B (Lp.coeFn_zero ℂ 1 (volume : Measure V)) EventuallyEq.rfl
  rw [hz, zero_convolution, ofConv_zero]
  exact (Lp.coeFn_zero ℂ 1 (volume : Measure V)).symm

private theorem mul_zero_aux (a : L1ConvStarAlgebra V) : a * 0 = 0 := by
  rw [mul_comm_aux, zero_mul_aux]

/-- Commutative non-unital complex Banach ring structure on `L1ConvStarAlgebra V`. -/
instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (L1ConvStarAlgebra V) where
  __ := instNormedAddCommGroup
  __ := instMul
  left_distrib a b c := by exact left_distrib_aux a b c
  right_distrib a b c := by exact right_distrib_aux a b c
  zero_mul a := by exact zero_mul_aux a
  mul_zero a := by exact mul_zero_aux a
  mul_assoc a b c := by exact mul_assoc_aux a b c
  mul_comm a b := by exact mul_comm_aux a b
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

/-- Left scalar associativity `(c • a) • b = c • (a • b)` in `L1ConvStarAlgebra V`. -/
instance instIsScalarTower : IsScalarTower ℂ (L1ConvStarAlgebra V) (L1ConvStarAlgebra V) where
  smul_assoc c a b := by
    let B := ContinuousLinearMap.mul ℂ ℂ
    have hsmul : ((c • a).ofConv ⋆[B] b.ofConv) = ((c • (a.ofConv : V → ℂ)) ⋆[B] b.ofConv) :=
      convolution_congr B (Lp.coeFn_smul c a.ofConv) EventuallyEq.rfl
    change (c • a) * b = c • (a * b)
    ext1
    refine Lp.ext ?_
    filter_upwards [coeFn_mul (c • a) b, Lp.coeFn_smul c (a * b).ofConv, coeFn_mul a b]
      with x h1 h2 h3
    rw [h1, hsmul, smul_convolution, Pi.smul_apply, ofConv_smul, h2, Pi.smul_apply, h3]

/-- Right scalar commutativity `c • (a • b) = a • (c • b)` in `L1ConvStarAlgebra V`. -/
instance instSMulCommClass : SMulCommClass ℂ (L1ConvStarAlgebra V) (L1ConvStarAlgebra V) where
  smul_comm c a b := by
    change c • (a * b) = a * (c • b)
    rw [mul_comm a b, ← smul_mul_assoc c b a, mul_comm (c • b) a]

private theorem integrable_star_ofConv (a : L1ConvStarAlgebra V) :
    Integrable (fun v ↦ star (a.ofConv (-v))) := by
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (Integrable.comp_neg a.integrable_ofConv)

/-- Involution on `L1ConvStarAlgebra V`, given by `(star a)(v) = conj (a(-v))`. -/
instance instStar : Star (L1ConvStarAlgebra V) where
  star a := ofIntegrable (fun v ↦ star (a.ofConv (-v))) (by exact integrable_star_ofConv a)

/-- The underlying `L¹` representative of `star a` agrees almost everywhere with
`v ↦ star (a.ofConv (-v))`. -/
theorem coeFn_star (a : L1ConvStarAlgebra V) :
    ((star a).ofConv : V → ℂ) =ᵐ[volume] fun v ↦ star (a.ofConv (-v)) :=
  coeFn_ofIntegrable _ _

private theorem star_involutive_aux (a : L1ConvStarAlgebra V) : star (star a) = a := by
  have hneg : ∀ᵐ v ∂(volume : Measure V), (star a).ofConv (-v) = star (a.ofConv (- (-v))) :=
    (coeFn_star a).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.tendsto_ae
  ext1
  refine Lp.ext ?_
  filter_upwards [coeFn_star (star a), hneg] with v h1 h2
  simp only [h1, h2, neg_neg, star_star]

private theorem star_add_aux (a b : L1ConvStarAlgebra V) : star (a + b) = star a + star b := by
  have hadd : ∀ᵐ v ∂(volume : Measure V), (a + b).ofConv (-v) = a.ofConv (-v) + b.ofConv (-v) :=
    (Lp.coeFn_add a.ofConv b.ofConv).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.tendsto_ae
  ext1
  refine Lp.ext ?_
  filter_upwards [coeFn_star (a + b), Lp.coeFn_add (star a).ofConv (star b).ofConv,
    coeFn_star a, coeFn_star b, hadd] with v h1 h2 h3 h4 h5
  rw [h1, h5, ofConv_add, h2, Pi.add_apply, h3, h4, star_add]

private theorem star_mul_aux (a b : L1ConvStarAlgebra V) : star (a * b) = star b * star a := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hmul : ∀ᵐ v ∂(volume : Measure V),
      (a * b).ofConv (-v) = (a.ofConv ⋆[B] b.ofConv) (-v) :=
    (coeFn_mul a b).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.tendsto_ae
  have hconv : ((star b).ofConv ⋆[B] (star a).ofConv) =
      ((fun u ↦ star (b.ofConv (-u))) ⋆[B] fun u ↦ star (a.ofConv (-u))) :=
    convolution_congr B (coeFn_star b) (coeFn_star a)
  ext1
  refine Lp.ext ?_
  filter_upwards [coeFn_star (a * b), coeFn_mul (star b) (star a), hmul] with v h1 h2 h3
  rw [h1, h3, h2, hconv]
  change starRingEnd ℂ (∫ t : V, a.ofConv t * b.ofConv (-v - t)) =
    ∫ u : V, star (b.ofConv (-u)) * star (a.ofConv (-(v - u)))
  rw [← integral_conj, ← integral_sub_right_eq_self (μ := volume)
    (fun t : V ↦ starRingEnd ℂ (a.ofConv t * b.ofConv (-v - t))) v]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have heq1 : u - v = -(v - u) := by abel
  have heq2 : -v - (u - v) = -u := by abel
  simp only [map_mul, RCLike.star_def]
  rw [heq2, heq1, mul_comm]

/-- `L1ConvStarAlgebra V` is a $\star$-ring under $f^*(v) = \overline{f(-v)}$. -/
instance instStarRing : StarRing (L1ConvStarAlgebra V) where
  star_involutive a := by exact star_involutive_aux a
  star_add a b := by exact star_add_aux a b
  star_mul a b := by exact star_mul_aux a b

private theorem star_smul_aux (c : ℂ) (a : L1ConvStarAlgebra V) :
    star (c • a) = star c • star a := by
  have hsmul : ∀ᵐ v ∂(volume : Measure V), (c • a).ofConv (-v) = c * a.ofConv (-v) :=
    (Lp.coeFn_smul c a.ofConv).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.tendsto_ae
  ext1
  refine Lp.ext ?_
  filter_upwards [coeFn_star (c • a), Lp.coeFn_smul (star c) (star a).ofConv,
    coeFn_star a, hsmul] with v h1 h2 h3 h4
  rw [h1, h4, ofConv_smul, h2, Pi.smul_apply, smul_eq_mul, h3, star_mul']

/-- Complex $\star$-module structure on `L1ConvStarAlgebra V`. -/
instance instStarModule : StarModule ℂ (L1ConvStarAlgebra V) where
  star_smul c a := by exact star_smul_aux c a

private theorem norm_star_le_aux (a : L1ConvStarAlgebra V) : ‖star a‖ ≤ ‖a‖ := by
  rw [norm_eq_integral, norm_eq_integral]
  refine le_of_eq ((integral_congr_ae ((coeFn_star a).mono fun v hv ↦ ?_)).trans
    (integral_neg_eq_self (μ := volume) (fun v ↦ ‖a.ofConv v‖)))
  rw [hv, norm_star]

/-- Isometric involution on `L1ConvStarAlgebra V` (`‖star a‖ ≤ ‖a‖`). -/
instance instNormedStarGroup : NormedStarGroup (L1ConvStarAlgebra V) where
  norm_star_le a := by exact norm_star_le_aux a

end Basics

end L1ConvStarAlgebra

end ConvAlgebra

end MeasureTheory

namespace Real

open MeasureTheory

section Cocompact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]

private theorem cocompact_neBot_of_nontrivial : (cocompact V).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have huniv : (∅ : Set V) ∈ cocompact V := hbot ▸ Filter.mem_bot
  rw [Filter.mem_cocompact] at huniv
  obtain ⟨K, hK, hKsub⟩ := huniv
  have hKeq : K = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_contra hx
    exact hKsub hx
  have hcompact : IsCompact (Set.univ : Set V) := hKeq ▸ hK
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall (0 : V)
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖v₀‖)
  have hmem : ((n : ℝ) • v₀) ∈ closedBall (0 : V) R := hR trivial
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_natCast] at hmem
  have hv0pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
  have hgt : R < (n : ℝ) * ‖v₀‖ := (div_lt_iff₀ hv0pos).1 hn
  linarith

/-- No function in `C₀(V, ℂ)` equals `1` everywhere when `[Nontrivial V]`. -/
theorem exists_ne_one_of_zeroAtInfty (f : C₀(V, ℂ)) : ∃ ξ : V, f ξ ≠ 1 := by
  by_contra hall
  push Not at hall
  have htend0 : Tendsto f (cocompact V) (𝓝 0) := zero_at_infty f
  have htend1 : Tendsto f (cocompact V) (𝓝 1) :=
    tendsto_const_nhds.congr (fun ξ ↦ (hall ξ).symm)
  have := cocompact_neBot_of_nontrivial (V := V)
  exact one_ne_zero (tendsto_nhds_unique htend1 htend0)

end Cocompact

section ContinuousWiener

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform as a contractive non-unital $\star$-algebra homomorphism from
`L1ConvStarAlgebra V` into `C₀(V, ℂ)`. -/
def fourierTransformC₀ : L1ConvStarAlgebra V →⋆ₙₐ[ℂ] C₀(V, ℂ) where
  toFun a :=
    { toFun := 𝓕 (a.ofConv : V → ℂ)
      continuous_toFun := a.integrable_ofConv.continuous_fourier
      zero_at_infty' := by
        rw [show (𝓕 (a.ofConv : V → ℂ)) = fun w ↦ ∫ v : V, 𝐞 (-⟪v, w⟫) • a.ofConv v from
          funext fun w ↦ Real.fourier_eq _ w]
        exact tendsto_integral_exp_inner_smul_cocompact (a.ofConv : V → ℂ) }
  map_zero' := by
    ext ξ
    simp only [ZeroAtInftyContinuousMap.coe_mk, FunLike.coe_zero, Pi.zero_apply]
    exact (Real.fourier_congr_ae (Lp.coeFn_zero ℂ 1 (volume : Measure V)) ξ).trans (by
      simp [Real.fourier_eq])
  map_add' a b := by
    ext ξ
    simp only [ZeroAtInftyContinuousMap.coe_mk, FunLike.coe_add, Pi.add_apply]
    have h1 := Real.fourier_congr_ae (Lp.coeFn_add a.ofConv b.ofConv) ξ
    have h2 := a.integrable_ofConv.fourier_add b.integrable_ofConv
    rw [L1ConvStarAlgebra.ofConv_add, h1, h2, Pi.add_apply]
  map_smul' c a := by
    ext ξ
    simp only [ZeroAtInftyContinuousMap.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h1 := Real.fourier_congr_ae (Lp.coeFn_smul c a.ofConv) ξ
    rw [L1ConvStarAlgebra.ofConv_smul, h1, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
      MonoidHom.id_apply]
  map_mul' a b := by
    ext ξ
    simp only [ZeroAtInftyContinuousMap.coe_mk, FunLike.coe_mul, Pi.mul_apply]
    have h1 := Real.fourier_congr_ae (L1ConvStarAlgebra.coeFn_mul a b) ξ
    exact h1.trans (Real.fourier_mul_convolution_eq a.integrable_ofConv b.integrable_ofConv ξ)
  map_star' a := by
    ext ξ
    simp only [ZeroAtInftyContinuousMap.coe_mk, ZeroAtInftyContinuousMap.coe_star, Pi.star_apply]
    have h1 := Real.fourier_congr_ae (L1ConvStarAlgebra.coeFn_star a) ξ
    change 𝓕 ((star a).ofConv : V → ℂ) ξ = starRingEnd ℂ (𝓕 (a.ofConv : V → ℂ) ξ)
    rw [h1, Real.fourier_eq, Real.fourier_eq]
    rw [← integral_neg_eq_self (μ := volume)
      (fun v : V ↦ 𝐞 (-⟪v, ξ⟫) • star (a.ofConv (-v))), ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, RCLike.star_def, inner_neg_left, neg_neg,
      ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, inv_inv]

/-- Definitional equation for `Real.fourierTransformC₀`. -/
theorem fourierTransformC₀_def (a : L1ConvStarAlgebra V) :
    (fourierTransformC₀ a : V → ℂ) = 𝓕 (a.ofConv : V → ℂ) := (rfl)

/-- Pointwise evaluation of `Real.fourierTransformC₀ a` is the Fourier integral `𝓕 (a.ofConv)`. -/
@[simp]
theorem fourierTransformC₀_apply (a : L1ConvStarAlgebra V) (ξ : V) :
    fourierTransformC₀ a ξ = 𝓕 (a.ofConv : V → ℂ) ξ := (rfl)

/-- Evaluation of `Real.fourierTransformC₀` on an integrable representative `ofIntegrable f hf`
equals `𝓕 f ξ`. -/
theorem fourierTransformC₀_ofIntegrable_apply (f : V → ℂ) (hf : Integrable f) (ξ : V) :
    fourierTransformC₀ (L1ConvStarAlgebra.ofIntegrable f hf) ξ = 𝓕 f ξ := by
  rw [fourierTransformC₀_apply]
  exact Real.fourier_congr_ae (L1ConvStarAlgebra.coeFn_ofIntegrable f hf) ξ

/-- Contractive sup-norm bound `‖fourierTransformC₀ a‖ ≤ ‖a‖`. -/
theorem norm_fourierTransformC₀_le (a : L1ConvStarAlgebra V) : ‖fourierTransformC₀ a‖ ≤ ‖a‖ :=
  (ZeroAtInftyContinuousMap.norm_le (norm_nonneg a)).2 fun ξ ↦
    (Real.norm_fourier_le_integral_norm _ ξ).trans_eq (L1ConvStarAlgebra.norm_eq_integral a).symm

/-- Continuity of `Real.fourierTransformC₀ : L1ConvStarAlgebra V →⋆ₙₐ[ℂ] C₀(V, ℂ)`. -/
@[continuity]
theorem continuous_fourierTransformC₀ : Continuous (fourierTransformC₀ (V := V)) :=
  AddMonoidHomClass.continuous_of_bound fourierTransformC₀ 1 fun a ↦ by
    simpa only [one_mul] using norm_fourierTransformC₀_le a

/-- Uniqueness theorem for `Real.fourierTransformC₀`: the $L^1$ Fourier transform is injective. -/
theorem fourierTransformC₀_injective : Function.Injective (fourierTransformC₀ (V := V)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hFT : ∀ ξ : V, 𝓕 (a.ofConv : V → ℂ) ξ = 0 := fun ξ ↦
    DFunLike.congr_fun ha ξ
  have hdist : (𝓕 (a.ofConv : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) = 0 := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply a.ofConv a.integrable_ofConv .rfl φ]
    simp [hFT]
  have ha0 : (a.ofConv : 𝓢'(V, ℂ)) = 0 := by
    rw [← FourierTransform.fourierInv_fourier_eq (E := 𝓢'(V, ℂ)) (F := 𝓢'(V, ℂ))
      (a.ofConv : 𝓢'(V, ℂ)), hdist]
    ext φ
    simp
  have hae : (a.ofConv : V → ℂ) =ᵐ[volume] 0 :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq a.ofConv locallyIntegrable_zero fun φ ↦ by
      simp [ha0]
  exact L1ConvStarAlgebra.ofConv_injective (by
    rw [L1ConvStarAlgebra.ofConv_zero]
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 1 (volume : Measure V)).symm))

variable (V) in
/-- The continuous Wiener $\star$-subalgebra $W_0(V) \subseteq C_0(V, \mathbb{C})$, defined as the
range of `Real.fourierTransformC₀`. -/
def wienerSubalgebra : NonUnitalStarSubalgebra ℂ C₀(V, ℂ) :=
  (fourierTransformC₀ (V := V)).range

/-- Membership in `Real.wienerSubalgebra V` means being the Fourier transform of some
`L1ConvStarAlgebra V` element. -/
@[simp]
theorem mem_wienerSubalgebra_iff (f : C₀(V, ℂ)) :
    f ∈ wienerSubalgebra V ↔ ∃ a : L1ConvStarAlgebra V, fourierTransformC₀ a = f :=
  Iff.rfl

/-- An integrable function `f : V → ℂ` has its Fourier transform in `Real.wienerSubalgebra V`. -/
theorem fourierTransformC₀_mem_wienerSubalgebra (a : L1ConvStarAlgebra V) :
    fourierTransformC₀ a ∈ wienerSubalgebra V :=
  ⟨a, rfl⟩

variable (V) in
/-- The non-unital $\star$-algebra isomorphism `L1ConvStarAlgebra V ≃⋆ₐ[ℂ] wienerSubalgebra V`. -/
def fourierTransformC₀Equiv : L1ConvStarAlgebra V ≃⋆ₐ[ℂ] wienerSubalgebra V :=
  StarAlgEquiv.ofInjective' (fourierTransformC₀ (V := V)) fourierTransformC₀_injective

@[simp]
theorem fourierTransformC₀Equiv_apply (a : L1ConvStarAlgebra V) :
    ((fourierTransformC₀Equiv V a : wienerSubalgebra V) : C₀(V, ℂ)) = fourierTransformC₀ a :=
  (rfl)

@[simp]
theorem fourierTransformC₀_symm_apply (f : wienerSubalgebra V) :
    fourierTransformC₀ ((fourierTransformC₀Equiv V).symm f) = (f : C₀(V, ℂ)) :=
  congrArg Subtype.val ((fourierTransformC₀Equiv V).apply_symm_apply f)

/-- For any nontrivial finite-dimensional real inner-product space `V`, `L1ConvStarAlgebra V` has no
left (hence no two-sided) identity element. -/
theorem _root_.MeasureTheory.L1ConvStarAlgebra.no_left_identity [Nontrivial V]
    (e : L1ConvStarAlgebra V) : ∃ a : L1ConvStarAlgebra V, e * a ≠ a := by
  let gFun : V → ℂ := fun v ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)
  have hgInt : Integrable gFun :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 : ℂ)) (by simp) 0 (0 : V) |>.congr
      (ae_of_all _ fun v ↦ by simp [gFun])
  let g : L1ConvStarAlgebra V := L1ConvStarAlgebra.ofIntegrable gFun hgInt
  by_contra hmul
  push Not at hmul
  have hft : ∀ ξ : V, fourierTransformC₀ e ξ = 1 := by
    intro ξ
    have hprod := congrArg (fun x : L1ConvStarAlgebra V ↦ fourierTransformC₀ x ξ) (hmul g)
    rw [map_mul, _root_.mul_apply] at hprod
    have hne : fourierTransformC₀ g ξ ≠ 0 := by
      rw [fourierTransformC₀_ofIntegrable_apply]
      rw [show gFun = fun v : V ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2) from rfl,
        fourier_gaussian_innerProductSpace (b := (1 : ℂ)) (by simp) ξ]
      exact mul_ne_zero
        (Complex.cpow_ne_zero_iff.2
          (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) one_ne_zero)))
        (Complex.exp_ne_zero _)
    exact mul_right_cancel₀ hne (hprod.trans (one_mul _).symm)
  have htend0 : Tendsto (fourierTransformC₀ e) (cocompact V) (𝓝 0) := zero_at_infty _
  have htend1 : Tendsto (fourierTransformC₀ e) (cocompact V) (𝓝 1) :=
    tendsto_const_nhds.congr (fun ξ ↦ (hft ξ).symm)
  have := cocompact_neBot_of_nontrivial (V := V)
  exact one_ne_zero (tendsto_nhds_unique htend1 htend0)

/-- For `[Nontrivial V]`, `Real.wienerSubalgebra V` has no left (hence no two-sided) identity. -/
theorem wienerSubalgebra_no_left_identity [Nontrivial V] (u : wienerSubalgebra V) :
    ∃ f : wienerSubalgebra V, u * f ≠ f := by
  obtain ⟨a, ha⟩ := L1ConvStarAlgebra.no_left_identity ((fourierTransformC₀Equiv V).symm u)
  refine ⟨fourierTransformC₀Equiv V a, fun hmul ↦ ha ?_⟩
  apply (fourierTransformC₀Equiv V).injective
  rw [map_mul]
  change fourierTransformC₀Equiv V ((fourierTransformC₀Equiv V).symm u) *
    fourierTransformC₀Equiv V a = fourierTransformC₀Equiv V a
  rw [(fourierTransformC₀Equiv V).apply_symm_apply]
  exact hmul

/-- For `[Nontrivial V]`, the Fourier transform on `L1ConvStarAlgebra V` does not satisfy any
reverse norm inequality `∀ a, ‖a‖ ≤ C * ‖fourierTransformC₀ a‖` (explicit complex Gaussian
sequence). -/
theorem not_exists_norm_le_fourierTransformC₀ [Nontrivial V] :
    ¬ ∃ C : ℝ, ∀ a : L1ConvStarAlgebra V, ‖a‖ ≤ C * ‖fourierTransformC₀ a‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|C| * Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2))
  let rₙ : ℝ := ((n : ℝ) + 1) ^ 2
  have hrₙ_pos : 0 < rₙ := by positivity
  let cₙ : ℂ := ((rₙ⁻¹ : ℝ) : ℂ) + Complex.I
  have hcₙ_re : 0 < cₙ.re := by simp [cₙ, hrₙ_pos]
  let gFun : V → ℂ := fun v ↦ Complex.exp (-cₙ * ‖v‖ ^ 2)
  have hgInt : Integrable gFun :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hcₙ_re 0 (0 : V)).congr
      (ae_of_all _ fun v ↦ by simp [gFun])
  let aₙ : L1ConvStarAlgebra V := L1ConvStarAlgebra.ofIntegrable gFun hgInt
  have hnorm_a : ((n : ℝ) + 1) ≤ ‖aₙ‖ := by
    rw [L1ConvStarAlgebra.norm_ofIntegrable]
    have hnorm_pt : ∀ v : V, ‖gFun v‖ = Real.exp (-cₙ.re * ‖v‖ ^ 2) := fun v ↦ by
      simp only [gFun, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp_rw [hnorm_pt, GaussianFourier.integral_rexp_neg_mul_sq_norm hcₙ_re]
    have hcₙ_re_eq : Real.pi / cₙ.re = Real.pi * rₙ := by
      simp [cₙ, div_inv_eq_mul]
    rw [hcₙ_re_eq]
    have hd : (1 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Module.finrank_pos
    have hge1 : 1 ≤ Real.pi * rₙ := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have h2 : (1 : ℝ) ≤ rₙ := by nlinarith
      have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have hpow1 : (rₙ : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) + 1 := by
      simp only [rₙ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hpow2 : (rₙ : ℝ) ^ ((1 : ℝ) / 2) ≤ (Real.pi * rₙ) ^ ((1 : ℝ) / 2) := by
      gcongr
      exact le_mul_of_one_le_left hrₙ_pos.le (by linarith [Real.two_le_pi])
    have hpow3 :
        (Real.pi * rₙ) ^ ((1 : ℝ) / 2) ≤
          (Real.pi * rₙ) ^ ((Module.finrank ℝ V : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    exact hpow1.symm.trans_le (hpow2.trans hpow3)
  have hnorm_ft : ‖fourierTransformC₀ aₙ‖ ≤ Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) := by
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun w ↦ ?_
    rw [fourierTransformC₀_ofIntegrable_apply]
    change ‖𝓕 gFun w‖ ≤ _
    rw [show 𝓕 gFun w =
        (Real.pi / cₙ) ^ ((Module.finrank ℝ V : ℂ) / 2) *
          Complex.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / cₙ) from
      fourier_gaussian_innerProductSpace hcₙ_re w]
    rw [norm_mul]
    have hcₙ_norm_ge : 1 ≤ ‖cₙ‖ := by
      have him : |cₙ.im| = 1 := by simp [cₙ]
      exact him.symm.trans_le (Complex.abs_im_le_norm cₙ)
    have hpow_le :
        ‖((Real.pi : ℂ) / cₙ) ^ ((Module.finrank ℝ V : ℂ) / 2)‖ ≤
          Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) := by
      have hexp : ((Module.finrank ℝ V : ℂ) / 2) = (((Module.finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hexp, Complex.norm_cpow_real, norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact Real.rpow_le_rpow (by positivity) (div_le_self Real.pi_pos.le hcₙ_norm_ge)
        (by positivity)
    have hexp_le : ‖Complex.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / cₙ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre_num : (-Real.pi ^ 2 * (‖w‖ : ℂ) ^ 2 / cₙ).re =
          -(Real.pi ^ 2 * ‖w‖ ^ 2) * cₙ⁻¹.re := by
        rw [div_eq_mul_inv]
        have heq : (-Real.pi ^ 2 * (‖w‖ : ℂ) ^ 2) = ((-(Real.pi ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq, Complex.re_ofReal_mul]
      rw [hre_num]
      have hre_inv : 0 < cₙ⁻¹.re := by
        rw [Complex.inv_re]
        exact div_pos hcₙ_re (Complex.normSq_pos.2 (Complex.ne_zero_of_re_pos hcₙ_re))
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hre_inv.le
    calc
      ‖(Real.pi / cₙ) ^ ((Module.finrank ℝ V : ℂ) / 2)‖ *
          ‖Complex.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / cₙ)‖
          ≤ ‖(Real.pi / cₙ) ^ ((Module.finrank ℝ V : ℂ) / 2)‖ * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ ≤ Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) := by rwa [mul_one]
  have h1 := hC aₙ
  have h2 : C * ‖fourierTransformC₀ aₙ‖ ≤ |C| * Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) := by
    calc
      C * ‖fourierTransformC₀ aₙ‖ ≤ |C| * ‖fourierTransformC₀ aₙ‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hnorm_ft (abs_nonneg C)
  linarith

/-- For `[Nontrivial V]`, `Real.wienerSubalgebra V` is not closed in `C₀(V, ℂ)`. -/
theorem not_isClosed_wienerSubalgebra [Nontrivial V] :
    ¬ IsClosed (wienerSubalgebra V : Set C₀(V, ℂ)) := by
  intro hclosed
  have hcomplete : CompleteSpace (wienerSubalgebra V) := hclosed.completeSpace_coe
  let Φ : L1ConvStarAlgebra V →L[ℂ] wienerSubalgebra V :=
    LinearMap.mkContinuous
      { toFun a := ⟨fourierTransformC₀ a, fourierTransformC₀_mem_wienerSubalgebra a⟩
        map_add' a b := Subtype.ext (map_add fourierTransformC₀ a b)
        map_smul' c a := Subtype.ext (map_smul fourierTransformC₀ c a) }
      1 fun a ↦ by
        change ‖fourierTransformC₀ a‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using norm_fourierTransformC₀_le a
  have hsurj : Function.Surjective Φ := by
    rintro ⟨f, a, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨C, _, hbound⟩ := Φ.exists_preimage_norm_le hsurj
  apply not_exists_norm_le_fourierTransformC₀ (V := V)
  refine ⟨C, fun a ↦ ?_⟩
  obtain ⟨x, hx, hxnorm⟩ := hbound (Φ a)
  have hxa : x = a := fourierTransformC₀_injective (congrArg Subtype.val hx)
  simpa [Φ, hxa] using hxnorm

/-- For `[Nontrivial V]`, `Real.wienerSubalgebra V` is not complete in the uniform norm of
`C₀(V, ℂ)`. -/
theorem not_isComplete_wienerSubalgebra [Nontrivial V] :
    ¬ IsComplete (wienerSubalgebra V : Set C₀(V, ℂ)) := fun hcomp ↦
  not_isClosed_wienerSubalgebra (V := V) hcomp.isClosed

/-- For `[Nontrivial V]`, `Real.fourierTransformC₀` is not surjective onto `C₀(V, ℂ)`, i.e.
$W_0(V) \subsetneq C_0(V, \mathbb{C})$. -/
theorem not_surjective_fourierTransformC₀ [Nontrivial V] :
    ¬ Function.Surjective (fourierTransformC₀ (V := V)) := by
  intro hsurj
  have huniv : (wienerSubalgebra V : Set C₀(V, ℂ)) = Set.univ := by
    ext f
    simp [mem_wienerSubalgebra_iff, hsurj f]
  exact not_isClosed_wienerSubalgebra (V := V) (huniv ▸ isClosed_univ)

end ContinuousWiener

end Real
