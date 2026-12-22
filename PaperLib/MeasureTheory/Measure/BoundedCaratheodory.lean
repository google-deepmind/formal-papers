module

public import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Measure.SetwiseCompactness
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Kernel.Defs

import Mathlib.Probability.Kernel.Basic

/-!
# Bounded Carathéodory Functions and the Weak-Strong Topology

This module defines bounded real-valued Carathéodory integrands on product spaces $X \times A$,
proves joint measurability, Bochner integrability, and monotone Castaing distance-truncation
approximation for closed-valued set-valued maps, and equips finite nonnegative measures on
$X \times A$ with Balder's weak-strong ($ws$-) topology induced by integration against bounded
Carathéodory functions, establishing continuity of total mass, addition, nonnegative scalar
multiplication, continuity of the first marginal into the setwise ($s$-) topology, and
Hausdorffness when $A$ is Polish.

## Main declarations

- **Bounded Carathéodory functions**: `MeasureTheory.BoundedCaratheodory`,
  `MeasureTheory.BoundedCaratheodory.measurable_uncurry`,
  `MeasureTheory.BoundedCaratheodory.integrable_of_isFiniteMeasure`,
  `MeasureTheory.BoundedCaratheodory.ofFstMeasurable`,
  `MeasureTheory.BoundedCaratheodory.ofBoundedContinuous`,
  `MeasureTheory.BoundedCaratheodory.ofContinuousMap`,
  `MeasureTheory.BoundedCaratheodory.ofKernelApply`,
  `MeasureTheory.BoundedCaratheodory.distInfSeq`,
  `MeasureTheory.BoundedCaratheodory.distCastaingTrunc`,
  `MeasureTheory.BoundedCaratheodory.monotone_distCastaingTrunc`,
  `MeasureTheory.BoundedCaratheodory.tendsto_distCastaingTrunc_indicator_compl_graph`.
- **Weak-strong ($ws$-) topology**: `MeasureTheory.WeakStrongMeasure`,
  `MeasureTheory.toWeakStrongMeasure`, `MeasureTheory.weakStrongMeasureEquiv`,
  `MeasureTheory.WeakStrongMeasure.evalBoundedCaratheodory`,
  `MeasureTheory.WeakStrongMeasure.instTopologicalSpace`,
  `MeasureTheory.WeakStrongMeasure.tendsto_iff_forall_boundedCaratheodory_integral_tendsto`,
  `MeasureTheory.WeakStrongMeasure.continuous_integral`,
  `MeasureTheory.WeakStrongMeasure.continuous_mass`,
  `MeasureTheory.WeakStrongMeasure.instContinuousAdd`,
  `MeasureTheory.WeakStrongMeasure.instContinuousSMul`,
  `MeasureTheory.FiniteMeasure.fst`, `MeasureTheory.WeakStrongMeasure.fst`,
  `MeasureTheory.WeakStrongMeasure.continuous_fst`,
  `MeasureTheory.WeakStrongMeasure.isEmbedding_evalBoundedCaratheodory`,
  `MeasureTheory.WeakStrongMeasure.instT2Space`.

## References

* François Dufour, Tomás Prieto-Rumeau, *Absorbing Markov Decision Processes*, arXiv:2309.07059
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Topology Function BoundedContinuousFunction

namespace MeasureTheory

/-! ### 1. Bounded Carathéodory functions and Castaing distance-truncation approximation -/

section BoundedCaratheodorySection

/-- A bounded real-valued Carathéodory function on `X × A`: measurable in `x ∈ X` for each fixed
`a ∈ A`, continuous in `a ∈ A` for each fixed `x ∈ X`, and uniformly bounded on `X × A`. -/
@[ext]
structure BoundedCaratheodory (X A : Type*) [MeasurableSpace X] [TopologicalSpace A] where
  /-- The underlying two-variable real function. -/
  toFun : X → A → ℝ
  /-- Measurability in the first coordinate for each fixed second coordinate. -/
  measurable_left : ∀ a : A, Measurable (fun x : X ↦ toFun x a)
  /-- Continuity in the second coordinate for each fixed first coordinate. -/
  continuous_right : ∀ x : X, Continuous (toFun x)
  /-- Uniform bound on `|toFun x a|`. -/
  bdd : ∃ C : ℝ, ∀ x : X, ∀ a : A, |toFun x a| ≤ C

namespace BoundedCaratheodory

section BasicOps

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A]

instance instFunLike : FunLike (BoundedCaratheodory X A) X (A → ℝ) where
  coe f := f.toFun; coe_injective _ _ h := BoundedCaratheodory.ext h

/-- Definitional function coercion on `BoundedCaratheodory`. -/
lemma coeFn_def (f : BoundedCaratheodory X A) : ⇑f = f.toFun := rfl

@[simp, grind =] lemma toFun_eq_coe (f : BoundedCaratheodory X A) (x : X) (a : A) :
    f.toFun x a = f x a := rfl

/-- Constant bounded Carathéodory function `(x, a) ↦ c`. -/
def const (c : ℝ) : BoundedCaratheodory X A where
  toFun _ _ := c; measurable_left _ := measurable_const
  continuous_right _ := continuous_const; bdd := ⟨|c|, fun _ _ ↦ le_rfl⟩

/-- Definitional formula for `BoundedCaratheodory.const`. -/
lemma const_def (c : ℝ) : (const c : BoundedCaratheodory X A).toFun = fun _ _ ↦ c := rfl

@[simp, grind =] lemma const_apply (c : ℝ) (x : X) (a : A) :
    (const c : BoundedCaratheodory X A) x a = c := rfl

instance instZero : Zero (BoundedCaratheodory X A) := ⟨const 0⟩

instance instInhabited : Inhabited (BoundedCaratheodory X A) := ⟨0⟩

@[simp, grind =] lemma zero_apply (x : X) (a : A) : (0 : BoundedCaratheodory X A) x a = 0 := rfl

instance instAdd : Add (BoundedCaratheodory X A) where
  add f g :=
    { toFun := fun x a ↦ f x a + g x a
      measurable_left := fun a ↦ (f.measurable_left a).add (g.measurable_left a)
      continuous_right := fun x ↦ (f.continuous_right x).add (g.continuous_right x)
      bdd := let ⟨C₁, h₁⟩ := f.bdd; let ⟨C₂, h₂⟩ := g.bdd
        ⟨C₁ + C₂, fun x a ↦ (abs_add_le _ _).trans (add_le_add (h₁ x a) (h₂ x a))⟩ }

@[simp, grind =] lemma add_apply (f g : BoundedCaratheodory X A) (x : X) (a : A) :
    (f + g) x a = f x a + g x a := rfl

instance instNeg : Neg (BoundedCaratheodory X A) where
  neg f :=
    { toFun := fun x a ↦ -f x a, measurable_left := fun a ↦ (f.measurable_left a).neg
      continuous_right := fun x ↦ (f.continuous_right x).neg
      bdd := let ⟨C, h⟩ := f.bdd; ⟨C, fun x a ↦ (abs_neg (f x a)).symm ▸ h x a⟩ }

@[simp, grind =] lemma neg_apply (f : BoundedCaratheodory X A) (x : X) (a : A) :
    (-f) x a = -f x a := rfl

instance instSub : Sub (BoundedCaratheodory X A) where
  sub f g :=
    { toFun := fun x a ↦ f x a - g x a
      measurable_left := fun a ↦ (f.measurable_left a).sub (g.measurable_left a)
      continuous_right := fun x ↦ (f.continuous_right x).sub (g.continuous_right x)
      bdd := let ⟨C₁, h₁⟩ := f.bdd; let ⟨C₂, h₂⟩ := g.bdd
        ⟨C₁ + C₂, fun x a ↦ (sub_eq_add_neg (f x a) (g x a)) ▸
          (abs_add_le _ _).trans ((abs_neg (g x a)) ▸ add_le_add (h₁ x a) (h₂ x a))⟩ }

@[simp, grind =] lemma sub_apply (f g : BoundedCaratheodory X A) (x : X) (a : A) :
    (f - g) x a = f x a - g x a := rfl

instance instSMulReal : SMul ℝ (BoundedCaratheodory X A) where
  smul c f :=
    { toFun := fun x a ↦ c * f x a, measurable_left := fun a ↦ (f.measurable_left a).const_mul c
      continuous_right := fun x ↦ continuous_const.mul (f.continuous_right x)
      bdd := let ⟨C, h⟩ := f.bdd; ⟨|c| * max C 0, fun x a ↦ (abs_mul c (f x a)).trans_le
        (mul_le_mul_of_nonneg_left ((h x a).trans (le_max_left C 0)) (abs_nonneg c))⟩ }

@[simp, grind =] lemma smul_apply (c : ℝ) (f : BoundedCaratheodory X A) (x : X) (a : A) :
    (c • f) x a = c * f x a := rfl

instance instMul : Mul (BoundedCaratheodory X A) where
  mul f g :=
    { toFun := fun x a ↦ f x a * g x a
      measurable_left := fun a ↦ (f.measurable_left a).mul (g.measurable_left a)
      continuous_right := fun x ↦ (f.continuous_right x).mul (g.continuous_right x)
      bdd := let ⟨C₁, h₁⟩ := f.bdd; let ⟨C₂, h₂⟩ := g.bdd
        ⟨max C₁ 0 * max C₂ 0, fun x a ↦ (abs_mul (f x a) (g x a)).trans_le
          (mul_le_mul ((h₁ x a).trans (le_max_left C₁ 0))
            ((h₂ x a).trans (le_max_left C₂ 0)) (abs_nonneg _) (le_max_right C₁ 0))⟩ }

@[simp, grind =] lemma mul_apply (f g : BoundedCaratheodory X A) (x : X) (a : A) :
    (f * g) x a = f x a * g x a := rfl

/-- Joint Borel measurability of `Function.uncurry f : X × A → ℝ` when `A` is a second-countable
pseudometrizable Borel space. -/
theorem measurable_uncurry [TopologicalSpace.PseudoMetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (f : BoundedCaratheodory X A) :
    Measurable (Function.uncurry f) := by
  rcases isEmpty_or_nonempty A with _ | _
  · exact measurable_of_empty _
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq A
    exact measurable_of_continuous_right_of_measurable_denseSeq hd f.continuous_right
      (fun i ↦ f.measurable_left (d i))

/-- Bochner integrability of `Function.uncurry f` against any finite measure on `X × A` when `A`
is a second-countable pseudometrizable Borel space. -/
theorem integrable_of_isFiniteMeasure [TopologicalSpace.PseudoMetrizableSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] (f : BoundedCaratheodory X A)
    (μ : Measure (X × A)) [IsFiniteMeasure μ] : Integrable (Function.uncurry f) μ :=
  let ⟨C, hC⟩ := f.bdd
  Integrable.of_bound f.measurable_uncurry.aestronglyMeasurable C
    (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC p.1 p.2)

/-- Lift a bounded measurable function `g : X → ℝ` to a bounded Carathéodory function
`(x, a) ↦ g x`. -/
def ofFstMeasurable (g : X → ℝ) (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x : X, |g x| ≤ C) :
    BoundedCaratheodory X A where
  toFun x _ := g x; measurable_left _ := hg
  continuous_right _ := continuous_const; bdd := let ⟨C, hC⟩ := hb; ⟨C, fun x _ ↦ hC x⟩

lemma ofFstMeasurable_def (g : X → ℝ) (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x : X, |g x| ≤ C) :
    (ofFstMeasurable g hg hb : BoundedCaratheodory X A).toFun = fun x _ ↦ g x := rfl

@[simp, grind =] lemma ofFstMeasurable_apply (g : X → ℝ) (hg : Measurable g)
    (hb : ∃ C : ℝ, ∀ x : X, |g x| ≤ C) (x : X) (a : A) :
    (ofFstMeasurable g hg hb : BoundedCaratheodory X A) x a = g x := rfl

/-- Lift a bounded continuous function `g : A →ᵇ ℝ` to a bounded Carathéodory function
`(x, a) ↦ g a`. -/
def ofBoundedContinuous (g : A →ᵇ ℝ) : BoundedCaratheodory X A where
  toFun _ a := g a; measurable_left _ := measurable_const; continuous_right _ := g.continuous
  bdd := ⟨‖g‖, fun _ a ↦ by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm a⟩

lemma ofBoundedContinuous_def (g : A →ᵇ ℝ) :
    (ofBoundedContinuous g : BoundedCaratheodory X A).toFun = fun _ a ↦ g a := rfl

@[simp, grind =] lemma ofBoundedContinuous_apply (g : A →ᵇ ℝ) (x : X) (a : A) :
    (ofBoundedContinuous g : BoundedCaratheodory X A) x a = g a := rfl

/-- Lift a continuous function `g : C(A, ℝ)` on a compact space `A` to a bounded Carathéodory
function `(x, a) ↦ g a`. -/
def ofContinuousMap [CompactSpace A] (g : C(A, ℝ)) : BoundedCaratheodory X A where
  toFun _ a := g a; measurable_left _ := measurable_const; continuous_right _ := g.continuous
  bdd := ⟨‖g‖, fun _ a ↦ by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm a⟩

lemma ofContinuousMap_def [CompactSpace A] (g : C(A, ℝ)) :
    (ofContinuousMap g : BoundedCaratheodory X A).toFun = fun _ a ↦ g a := rfl

@[simp, grind =] lemma ofContinuousMap_apply [CompactSpace A] (g : C(A, ℝ)) (x : X) (a : A) :
    (ofContinuousMap g : BoundedCaratheodory X A) x a = g a := rfl

/-- Lift a finite transition kernel evaluation `(x, a) ↦ (κ (x, a) B).toReal` that is continuous in
`a` for each `x` to a bounded Carathéodory function. -/
def ofKernelApply {Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (κ : ProbabilityTheory.Kernel (X × A) Y) [ProbabilityTheory.IsFiniteKernel κ]
    {B : Set Y} (hB : MeasurableSet B)
    (hcont : ∀ x : X, Continuous (fun a : A ↦ (κ (x, a) B).toReal)) :
    BoundedCaratheodory X A where
  toFun x a := (κ (x, a) B).toReal
  measurable_left _ :=
    ((κ.measurable_coe hB).comp (measurable_id.prodMk measurable_const)).ennreal_toReal
  continuous_right := hcont
  bdd := ⟨κ.bound.toReal, fun x a ↦ (abs_of_nonneg ENNReal.toReal_nonneg).trans_le
    (ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound (x, a) B))⟩

lemma ofKernelApply_def {Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (κ : ProbabilityTheory.Kernel (X × A) Y) [ProbabilityTheory.IsFiniteKernel κ]
    {B : Set Y} (hB : MeasurableSet B)
    (hcont : ∀ x : X, Continuous (fun a : A ↦ (κ (x, a) B).toReal)) :
    (ofKernelApply κ hB hcont).toFun = fun x a ↦ (κ (x, a) B).toReal := rfl

@[simp, grind =] lemma ofKernelApply_apply {Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (κ : ProbabilityTheory.Kernel (X × A) Y) [ProbabilityTheory.IsFiniteKernel κ]
    {B : Set Y} (hB : MeasurableSet B)
    (hcont : ∀ x : X, Continuous (fun a : A ↦ (κ (x, a) B).toReal)) (x : X) (a : A) :
    ofKernelApply κ hB hcont x a = (κ (x, a) B).toReal := rfl

end BasicOps

section DistInfSeqSection

variable {X A : Type*} [PseudoMetricSpace A]

/-- Infimal distance `⨅ k : ℕ, dist a (ξ k x)` from `a ∈ A` to a countable family of maps
`ξ : ℕ → X → A`. -/
def distInfSeq (ξ : ℕ → X → A) (x : X) (a : A) : ℝ := ⨅ k : ℕ, dist a (ξ k x)

lemma distInfSeq_def (ξ : ℕ → X → A) (x : X) (a : A) :
    distInfSeq ξ x a = ⨅ k : ℕ, dist a (ξ k x) := rfl

lemma distInfSeq_nonneg (ξ : ℕ → X → A) (x : X) (a : A) : 0 ≤ distInfSeq ξ x a :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

lemma distInfSeq_le (ξ : ℕ → X → A) (x : X) (a : A) (k : ℕ) :
    distInfSeq ξ x a ≤ dist a (ξ k x) :=
  ciInf_le (f := fun k : ℕ ↦ dist a (ξ k x)) ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ k

lemma lipschitzWith_distInfSeq (ξ : ℕ → X → A) (x : X) : LipschitzWith 1 (distInfSeq ξ x) := by
  refine LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hside (b₁ b₂ : A) : distInfSeq ξ x b₁ - distInfSeq ξ x b₂ ≤ dist b₁ b₂ := by
    have hle : distInfSeq ξ x b₁ - dist b₁ b₂ ≤ distInfSeq ξ x b₂ :=
      le_ciInf (α := ℝ) (ι := ℕ) fun k ↦
        sub_le_iff_le_add'.mpr ((distInfSeq_le ξ x b₁ k).trans (dist_triangle b₁ b₂ (ξ k x)))
    linarith
  exact ⟨hside a₁ a₂, dist_comm a₂ a₁ ▸ hside a₂ a₁⟩

end DistInfSeqSection

section CastaingDistanceTruncation

variable {X A : Type*} [MeasurableSpace X] [PseudoMetricSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]

lemma measurable_distInfSeq {ξ : ℕ → X → A} (hξ : ∀ k : ℕ, Measurable (ξ k)) (a : A) :
    Measurable (fun x : X ↦ distInfSeq ξ x a) := by
  refine measurable_of_Iio fun r ↦ ?_
  have hpre : (fun x : X ↦ distInfSeq ξ x a) ⁻¹' Set.Iio r =
      ⋃ k : ℕ, (fun x : X ↦ dist a (ξ k x)) ⁻¹' Set.Iio r := by
    ext x; simp only [mem_preimage, mem_Iio, distInfSeq_def, mem_iUnion]
    exact ciInf_lt_iff (ι := ℕ) ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
  rw [hpre]; exact MeasurableSet.iUnion fun k ↦ (measurable_const.dist (hξ k)) measurableSet_Iio

/-- Bounded Carathéodory distance truncation `(x, a) ↦ min 1 ((n + 1) * ⨅ k, dist a (ξ k x))`
associated with a sequence of measurable maps `ξ : ℕ → X → A`. -/
def distCastaingTrunc (ξ : ℕ → X → A) (hξ : ∀ k : ℕ, Measurable (ξ k)) (n : ℕ) :
    BoundedCaratheodory X A where
  toFun x a := min 1 (((n : ℝ) + 1) * distInfSeq ξ x a)
  measurable_left a := measurable_const.min (measurable_const.mul (measurable_distInfSeq hξ a))
  continuous_right x :=
    continuous_const.min (continuous_const.mul (lipschitzWith_distInfSeq ξ x).continuous)
  bdd := ⟨1, fun x a ↦ (abs_of_nonneg (le_min zero_le_one
    (mul_nonneg (by positivity) (distInfSeq_nonneg ξ x a)))).trans_le (min_le_left _ _)⟩

lemma distCastaingTrunc_def (ξ : ℕ → X → A) (hξ : ∀ k : ℕ, Measurable (ξ k)) (n : ℕ) :
    (distCastaingTrunc ξ hξ n).toFun = fun x a ↦ min 1 (((n : ℝ) + 1) * distInfSeq ξ x a) := rfl

@[simp, grind =] lemma distCastaingTrunc_apply (ξ : ℕ → X → A) (hξ : ∀ k : ℕ, Measurable (ξ k))
    (n : ℕ) (x : X) (a : A) :
    distCastaingTrunc ξ hξ n x a = min 1 (((n : ℝ) + 1) * distInfSeq ξ x a) := rfl

/-- The Castaing distance truncations increase monotonically with `n`. -/
theorem monotone_distCastaingTrunc (ξ : ℕ → X → A) (hξ : ∀ k : ℕ, Measurable (ξ k))
    (x : X) (a : A) : Monotone (fun n : ℕ ↦ distCastaingTrunc ξ hξ n x a) := fun m n hmn ↦
  min_le_min le_rfl (mul_le_mul_of_nonneg_right
    (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith) (distInfSeq_nonneg ξ x a))

/-- When `ξ` is a Castaing representation of a closed-valued set-valued map `Φ : X → Set A`, the
bounded Carathéodory truncations `distCastaingTrunc ξ hξ n` converge pointwise monotonically to the
indicator of `(SetValuedMap.graph Φ)ᶜ`. -/
theorem tendsto_distCastaingTrunc_indicator_compl_graph {Φ : X → Set A}
    (hΦ_closed : ∀ x : X, IsClosed (Φ x)) {ξ : ℕ → X → A} (hξ : ∀ k : ℕ, Measurable (ξ k))
    (hΦ_castaing : ∀ x : X, Φ x = closure (Set.range (fun k : ℕ ↦ ξ k x)))
    (x : X) (a : A) :
    Tendsto (fun n : ℕ ↦ distCastaingTrunc ξ hξ n x a) atTop
      (𝓝 ((SetValuedMap.graph Φ)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (x, a))) := by
  by_cases ha : a ∈ Φ x
  · rw [Set.indicator_of_notMem (by simp [ha])]
    have hinf_zero : distInfSeq ξ x a = 0 := le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨k, hk⟩ := (Metric.mem_closure_range_iff.mp (hΦ_castaing x ▸ ha)) ε hε
        have hle : distInfSeq ξ x a ≤ ε := (distInfSeq_le ξ x a k).trans hk.le
        linarith)
      (distInfSeq_nonneg ξ x a)
    simp [hinf_zero]
  · rw [Set.indicator_of_mem (by simp [ha])]
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (hΦ_closed x).isOpen_compl a ha
    have hr_le : r ≤ distInfSeq ξ x a := le_ciInf fun k ↦ by
      by_contra! hlt
      exact hr_ball (by simpa [Metric.mem_ball, dist_comm] using hlt)
        (hΦ_castaing x ▸ subset_closure (mem_range_self k))
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / r)) fun n hn ↦ ?_
    simp only [distCastaingTrunc_apply, min_eq_left_iff]
    have hm : 1 ≤ (n : ℝ) * r :=
      (div_le_iff₀ hr_pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
    exact (by nlinarith : 1 ≤ ((n : ℝ) + 1) * r).trans
      (mul_le_mul_of_nonneg_left hr_le (by positivity))

end CastaingDistanceTruncation
end BoundedCaratheodory
end BoundedCaratheodorySection

/-! ### 2. `WeakStrongMeasure` and the weak-strong ($ws$-) topology -/

section WeakStrongMeasureSection

/-- First marginal of a `FiniteMeasure (X × A)` as a `FiniteMeasure X`. -/
def FiniteMeasure.fst {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : FiniteMeasure (X × A)) : FiniteMeasure X := μ.map Prod.fst

lemma FiniteMeasure.fst_def {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : FiniteMeasure (X × A)) : μ.fst = μ.map Prod.fst := rfl

@[simp] lemma FiniteMeasure.coe_fst {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : FiniteMeasure (X × A)) : (μ.fst : Measure X) = (μ : Measure (X × A)).fst := rfl

@[simp] lemma FiniteMeasure.fst_apply {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : FiniteMeasure (X × A)) {s : Set X} (hs : MeasurableSet s) :
    μ.fst s = μ (s ×ˢ Set.univ) := by
  rw [FiniteMeasure.fst_def, FiniteMeasure.map_apply _ measurable_fst hs, ← Set.prod_univ]

/-- Finite nonnegative measures on `X × A` equipped with Balder's weak-strong ($ws$-) topology. -/
@[ext]
structure WeakStrongMeasure (X A : Type*) [MeasurableSpace X] [TopologicalSpace A]
    [MeasurableSpace A] where
  /-- The underlying `FiniteMeasure (X × A)`. -/
  toFiniteMeasure : FiniteMeasure (X × A)

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]

/-- Embed a `FiniteMeasure (X × A)` into `WeakStrongMeasure X A`. -/
def toWeakStrongMeasure (μ : FiniteMeasure (X × A)) : WeakStrongMeasure X A := ⟨μ⟩

lemma toWeakStrongMeasure_def (μ : FiniteMeasure (X × A)) : toWeakStrongMeasure μ = ⟨μ⟩ := rfl

@[simp, grind =] lemma toFiniteMeasure_toWeakStrongMeasure (μ : FiniteMeasure (X × A)) :
    (toWeakStrongMeasure μ).toFiniteMeasure = μ := rfl

@[simp, grind =] lemma toWeakStrongMeasure_toFiniteMeasure (μ : WeakStrongMeasure X A) :
    toWeakStrongMeasure μ.toFiniteMeasure = μ := rfl

lemma toWeakStrongMeasure_injective :
    Function.Injective (toWeakStrongMeasure (X := X) (A := A)) :=
  fun _ _ h ↦ congrArg WeakStrongMeasure.toFiniteMeasure h

/-- Canonical bijection between `FiniteMeasure (X × A)` and `WeakStrongMeasure X A`. -/
def weakStrongMeasureEquiv : FiniteMeasure (X × A) ≃ WeakStrongMeasure X A where
  toFun := toWeakStrongMeasure; invFun := WeakStrongMeasure.toFiniteMeasure
  left_inv _ := rfl; right_inv _ := rfl

lemma weakStrongMeasureEquiv_def :
    (weakStrongMeasureEquiv : FiniteMeasure (X × A) ≃ WeakStrongMeasure X A) =
      ⟨toWeakStrongMeasure, WeakStrongMeasure.toFiniteMeasure, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma weakStrongMeasureEquiv_apply (μ : FiniteMeasure (X × A)) :
    weakStrongMeasureEquiv μ = toWeakStrongMeasure μ := rfl

@[simp, grind =] lemma weakStrongMeasureEquiv_symm_apply (μ : WeakStrongMeasure X A) :
    weakStrongMeasureEquiv.symm μ = μ.toFiniteMeasure := rfl

namespace WeakStrongMeasure

/-- Coercion from `WeakStrongMeasure X A` to `Measure (X × A)`. -/
@[coe]
def toMeasure (μ : WeakStrongMeasure X A) : Measure (X × A) := (μ.toFiniteMeasure : Measure (X × A))

instance instCoe : Coe (WeakStrongMeasure X A) (Measure (X × A)) := ⟨toMeasure⟩

instance isFiniteMeasure (μ : WeakStrongMeasure X A) : IsFiniteMeasure (μ : Measure (X × A)) :=
  μ.toFiniteMeasure.isFiniteMeasure

lemma toMeasure_def (μ : WeakStrongMeasure X A) :
    (μ : Measure (X × A)) = (μ.toFiniteMeasure : Measure (X × A)) := rfl

@[simp] lemma toMeasure_toWeakStrongMeasure (μ : FiniteMeasure (X × A)) :
    ((toWeakStrongMeasure μ : WeakStrongMeasure X A) : Measure (X × A)) =
      (μ : Measure (X × A)) := rfl

lemma toMeasure_injective : Function.Injective ((↑) : WeakStrongMeasure X A → Measure (X × A)) :=
  fun _ _ h ↦ WeakStrongMeasure.ext (FiniteMeasure.toMeasure_injective h)

@[macro_inline]
instance instFunLike : FunLike (WeakStrongMeasure X A) (Set (X × A)) ℝ≥0 where
  coe μ s := μ.toFiniteMeasure s
  coe_injective _ _ h := WeakStrongMeasure.ext (DFunLike.coe_injective h)

lemma coeFn_def (μ : WeakStrongMeasure X A) : ⇑μ = ⇑μ.toFiniteMeasure := rfl

@[simp, grind =] lemma toWeakStrongMeasure_apply (μ : FiniteMeasure (X × A)) (s : Set (X × A)) :
    (toWeakStrongMeasure μ) s = μ s := rfl

@[simp, grind =] lemma toFiniteMeasure_apply (μ : WeakStrongMeasure X A) (s : Set (X × A)) :
    μ.toFiniteMeasure s = μ s := rfl

@[simp] lemma measureReal_eq_coe_coeFn (μ : WeakStrongMeasure X A) (s : Set (X × A)) :
    (μ : Measure (X × A)).real s = μ s := rfl

@[simp] lemma ennreal_coeFn_eq_coeFn_toMeasure (μ : WeakStrongMeasure X A) (s : Set (X × A)) :
    (μ s : ℝ≥0∞) = (μ : Measure (X × A)) s := μ.toFiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure s

@[mono, gcongr] lemma apply_mono (μ : WeakStrongMeasure X A) {s₁ s₂ : Set (X × A)} (h : s₁ ⊆ s₂) :
    μ s₁ ≤ μ s₂ := μ.toFiniteMeasure.apply_mono h

/-- The total mass `μ Set.univ` of a `WeakStrongMeasure X A`. -/
def mass (μ : WeakStrongMeasure X A) : ℝ≥0 := μ Set.univ

lemma mass_def (μ : WeakStrongMeasure X A) : μ.mass = μ Set.univ := rfl

@[simp] lemma apply_le_mass (μ : WeakStrongMeasure X A) (s : Set (X × A)) : μ s ≤ μ.mass :=
  μ.apply_mono (subset_univ s)

@[simp] lemma mass_toWeakStrongMeasure (μ : FiniteMeasure (X × A)) :
    (toWeakStrongMeasure μ).mass = μ.mass := rfl

@[simp] lemma mass_toFiniteMeasure (μ : WeakStrongMeasure X A) :
    μ.toFiniteMeasure.mass = μ.mass := rfl

@[simp] lemma ennreal_mass (μ : WeakStrongMeasure X A) :
    (μ.mass : ℝ≥0∞) = (μ : Measure (X × A)) Set.univ :=
  μ.ennreal_coeFn_eq_coeFn_toMeasure Set.univ

instance instZero : Zero (WeakStrongMeasure X A) := ⟨⟨0⟩⟩

instance instInhabited : Inhabited (WeakStrongMeasure X A) := ⟨0⟩

instance : IsZeroApply (WeakStrongMeasure X A) where

@[simp] lemma zero_mass : (0 : WeakStrongMeasure X A).mass = 0 := rfl

instance instAdd : Add (WeakStrongMeasure X A) :=
  ⟨fun μ ν ↦ ⟨μ.toFiniteMeasure + ν.toFiniteMeasure⟩⟩

instance instSMul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] : SMul R (WeakStrongMeasure X A) :=
  ⟨fun c μ ↦ ⟨c • μ.toFiniteMeasure⟩⟩

instance : IsAddApply (WeakStrongMeasure X A) where
  add_apply μ ν s := add_apply μ.toFiniteMeasure ν.toFiniteMeasure s

instance {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0] :
    IsSMulApply R (WeakStrongMeasure X A) where
  smul_apply μ c s := smul_apply μ.toFiniteMeasure c s

instance instAddCommMonoid : AddCommMonoid (WeakStrongMeasure X A) :=
  fast_instance% FunLike.addCommMonoid

instance instModule : Module ℝ≥0 (WeakStrongMeasure X A) := FunLike.module

@[simp] lemma toMeasure_zero : ((0 : WeakStrongMeasure X A) : Measure (X × A)) = 0 := rfl

@[simp] lemma toMeasure_add (μ ν : WeakStrongMeasure X A) :
    ((μ + ν : WeakStrongMeasure X A) : Measure (X × A)) =
      (μ : Measure (X × A)) + (ν : Measure (X × A)) := rfl

@[simp] lemma toMeasure_smul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0 ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (c : R) (μ : WeakStrongMeasure X A) :
    ((c • μ : WeakStrongMeasure X A) : Measure (X × A)) = c • (μ : Measure (X × A)) := rfl

/-- Evaluation of a `WeakStrongMeasure` against a `BoundedCaratheodory` integrand. -/
def evalBoundedCaratheodory (μ : WeakStrongMeasure X A) (f : BoundedCaratheodory X A) : ℝ :=
  ∫ p, f p.1 p.2 ∂(μ : Measure (X × A))

lemma evalBoundedCaratheodory_def (μ : WeakStrongMeasure X A) :
    μ.evalBoundedCaratheodory =
      fun f : BoundedCaratheodory X A ↦ ∫ p, f p.1 p.2 ∂(μ : Measure (X × A)) := rfl

@[simp] lemma evalBoundedCaratheodory_apply (μ : WeakStrongMeasure X A)
    (f : BoundedCaratheodory X A) :
    μ.evalBoundedCaratheodory f = ∫ p, f p.1 p.2 ∂(μ : Measure (X × A)) := rfl

/-- Balder's weak-strong ($ws$-) topology on `WeakStrongMeasure X A`, induced by integration
against bounded Carathéodory functions. -/
instance instTopologicalSpace : TopologicalSpace (WeakStrongMeasure X A) :=
  TopologicalSpace.induced WeakStrongMeasure.evalBoundedCaratheodory inferInstance

lemma isInducing_evalBoundedCaratheodory :
    IsInducing (WeakStrongMeasure.evalBoundedCaratheodory (X := X) (A := A)) := ⟨rfl⟩

/-- Characterization of weak-strong convergence in terms of integrals against all bounded
Carathéodory functions. -/
theorem tendsto_iff_forall_boundedCaratheodory_integral_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → WeakStrongMeasure X A} {μ : WeakStrongMeasure X A} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : BoundedCaratheodory X A,
        Tendsto (fun i ↦ ∫ p, f p.1 p.2 ∂(μs i : Measure (X × A))) F
          (𝓝 (∫ p, f p.1 p.2 ∂(μ : Measure (X × A)))) := by
  rw [isInducing_evalBoundedCaratheodory.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

/-- Integration against any fixed `BoundedCaratheodory` function is $ws$-continuous. -/
@[fun_prop]
theorem continuous_integral (f : BoundedCaratheodory X A) :
    Continuous fun μ : WeakStrongMeasure X A ↦ ∫ p, f p.1 p.2 ∂(μ : Measure (X × A)) :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_iff_forall_boundedCaratheodory_integral_tendsto.1 continuous_id.continuousAt f

/-- Total mass (`ℝ` form) is continuous in the $ws$-topology. -/
@[fun_prop]
theorem continuous_mass_real : Continuous fun μ : WeakStrongMeasure X A ↦ (μ.mass : ℝ) := by
  have heq (μ : WeakStrongMeasure X A) :
      ∫ p, (BoundedCaratheodory.const 1 : BoundedCaratheodory X A) p.1 p.2 ∂(μ : Measure (X × A)) =
        (μ.mass : ℝ) := by simp [mass_def]
  simpa only [heq] using continuous_integral (BoundedCaratheodory.const (X := X) (A := A) 1)

/-- Total mass (`ℝ≥0` form) is continuous in the $ws$-topology. -/
@[fun_prop]
theorem continuous_mass : Continuous fun μ : WeakStrongMeasure X A ↦ μ.mass :=
  (@continuous_iff_continuousAt (WeakStrongMeasure X A) ℝ≥0 _ _ _).2 fun μ ↦
    (NNReal.tendsto_coe (m := fun ν : WeakStrongMeasure X A ↦ ν.mass)).1
      ((continuous_mass_real (X := X) (A := A)).continuousAt (x := μ))

instance instContinuousAdd [TopologicalSpace.PseudoMetrizableSpace A] [SecondCountableTopology A]
    [BorelSpace A] : ContinuousAdd (WeakStrongMeasure X A) where
  continuous_add := continuous_iff_continuousAt.2 fun p ↦ by
    rw [ContinuousAt, tendsto_iff_forall_boundedCaratheodory_integral_tendsto]; intro f
    have hadd (μ ν : WeakStrongMeasure X A) :
        ∫ x, f x.1 x.2 ∂((μ + ν : WeakStrongMeasure X A) : Measure (X × A)) =
          (∫ x, f x.1 x.2 ∂(μ : Measure (X × A))) +
            (∫ x, f x.1 x.2 ∂(ν : Measure (X × A))) :=
      integral_add_measure (f.integrable_of_isFiniteMeasure _) (f.integrable_of_isFiniteMeasure _)
    simpa only [hadd, Function.comp_def] using
      (((continuous_integral f).comp continuous_fst).continuousAt.tendsto).add
        (((continuous_integral f).comp continuous_snd).continuousAt.tendsto)

instance instContinuousSMul : ContinuousSMul ℝ≥0 (WeakStrongMeasure X A) where
  continuous_smul := continuous_iff_continuousAt.2 fun p ↦ by
    rw [ContinuousAt, tendsto_iff_forall_boundedCaratheodory_integral_tendsto]; intro f
    have hsmul (c : ℝ≥0) (μ : WeakStrongMeasure X A) :
        ∫ x, f x.1 x.2 ∂((c • μ : WeakStrongMeasure X A) : Measure (X × A)) =
          (c : ℝ) * ∫ x, f x.1 x.2 ∂(μ : Measure (X × A)) := by
      rw [toMeasure_smul, integral_smul_nnreal_measure]; rfl
    simpa only [hsmul, Function.comp_def] using
      ((NNReal.continuous_coe.comp continuous_fst).continuousAt.tendsto).mul
        (((continuous_integral f).comp continuous_snd).continuousAt.tendsto)

/-- First marginal projection from `WeakStrongMeasure X A` to `SetwiseMeasure X`. -/
def fst (μ : WeakStrongMeasure X A) : SetwiseMeasure X := toSetwiseMeasure μ.toFiniteMeasure.fst

lemma fst_def (μ : WeakStrongMeasure X A) : μ.fst = toSetwiseMeasure μ.toFiniteMeasure.fst := rfl

@[simp] lemma fst_toWeakStrongMeasure (μ : FiniteMeasure (X × A)) :
    (toWeakStrongMeasure μ).fst = toSetwiseMeasure μ.fst := rfl

/-- The first marginal map `WeakStrongMeasure.fst : WeakStrongMeasure X A → SetwiseMeasure X` is
continuous from the $ws$-topology to the setwise ($s$-) topology. -/
@[fun_prop]
theorem continuous_fst : Continuous (WeakStrongMeasure.fst (X := X) (A := A)) :=
  continuous_iff_continuousAt.2 fun μ₀ ↦
    SetwiseMeasure.tendsto_iff_forall_measurableSet_tendsto_real.2 fun s hs ↦ by
      let f : BoundedCaratheodory X A :=
        BoundedCaratheodory.ofFstMeasurable (s.indicator (fun _ ↦ (1 : ℝ)))
          (measurable_const.indicator hs) ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩
      have heq (μ : WeakStrongMeasure X A) :
          ∫ p, f p.1 p.2 ∂(μ : Measure (X × A)) = (μ.fst s : ℝ) := by
        have h_ind : (fun p : X × A ↦ f p.1 p.2) =
            (s ×ˢ Set.univ).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ⟨x, a⟩; by_cases hx : x ∈ s <;> simp [f, hx]
        rw [h_ind, integral_indicator (hs.prod MeasurableSet.univ), setIntegral_const, smul_eq_mul,
          mul_one, measureReal_eq_coe_coeFn]
        change ((μ.toFiniteMeasure (s ×ˢ Set.univ) : ℝ≥0) : ℝ) =
          ((μ.toFiniteMeasure.fst s : ℝ≥0) : ℝ)
        rw [FiniteMeasure.fst_apply _ hs]
      simpa only [heq] using (continuous_integral f).tendsto μ₀

/-- `WeakStrongMeasure.evalBoundedCaratheodory` is a topological embedding when `A` is a Polish
Borel space. -/
lemma isEmbedding_evalBoundedCaratheodory [PolishSpace A] [BorelSpace A] :
    IsEmbedding (WeakStrongMeasure.evalBoundedCaratheodory (X := X) (A := A)) where
  eq_induced := rfl
  injective μ₁ μ₂ h := by
    apply toMeasure_injective
    have huniv : (μ₁ : Measure (X × A)) Set.univ = (μ₂ : Measure (X × A)) Set.univ := by
      have h1 := congrFun h (BoundedCaratheodory.const 1)
      simp only [evalBoundedCaratheodory_apply, BoundedCaratheodory.const_apply, integral_const,
        Measure.real, smul_eq_mul, mul_one] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
    refine ext_of_generate_finite
      (Set.image2 (fun s t ↦ s ×ˢ t) {s : Set X | MeasurableSet s} {t : Set A | MeasurableSet t})
      generateFrom_prod.symm isPiSystem_prod (fun s hs ↦ ?_) huniv
    rcases hs with ⟨B, hB, C, hC, rfl⟩
    have hν_eq : ((μ₁ : Measure (X × A)).restrict (B ×ˢ Set.univ)).snd =
        ((μ₂ : Measure (X × A)).restrict (B ×ˢ Set.univ)).snd := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
      let χ : BoundedCaratheodory X A :=
        BoundedCaratheodory.ofFstMeasurable (B.indicator (fun _ ↦ (1 : ℝ)))
          (measurable_const.indicator hB) ⟨1, fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]⟩
      let fg : BoundedCaratheodory X A := χ * BoundedCaratheodory.ofBoundedContinuous g
      have h_int_eq (μ : WeakStrongMeasure X A) :
          ∫ a, g a ∂(((μ : Measure (X × A)).restrict (B ×ˢ Set.univ)).snd) =
            ∫ p, fg p.1 p.2 ∂(μ : Measure (X × A)) := by
        rw [Measure.snd, integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable,
          ← integral_indicator (hB.prod MeasurableSet.univ)]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p.1 ∈ B <;> simp [fg, χ, hp]
      rw [h_int_eq μ₁, h_int_eq μ₂]; exact congrFun h fg
    have hC_eq := congrFun (congrArg DFunLike.coe hν_eq) C
    have hpre : Prod.snd ⁻¹' C ∩ (B ×ˢ Set.univ) = B ×ˢ C := by
      ext ⟨x, a⟩; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]; tauto
    simpa only [Measure.snd_apply hC, Measure.restrict_apply (measurable_snd hC),
      hpre] using hC_eq

/-- Balder's weak-strong ($ws$-) topology on `WeakStrongMeasure X A` is Hausdorff whenever `A` is a
Polish Borel space. -/
instance instT2Space [PolishSpace A] [BorelSpace A] : T2Space (WeakStrongMeasure X A) :=
  isEmbedding_evalBoundedCaratheodory.t2Space

end WeakStrongMeasure
end WeakStrongMeasureSection

end MeasureTheory
