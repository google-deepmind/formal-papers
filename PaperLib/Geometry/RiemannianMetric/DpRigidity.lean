module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.MyersSteenrod
public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import PaperLib.Geometry.RiemannianMetric.RelativeSpectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Bounded
import PaperLib.Geometry.Diffeomorphism.CubeReflection.BoxSwap
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# The `d_p` Distance: Scaling, Universal Euclidean Constant, and Continuity

For a `C^k` Riemannian metric `g` on a `C^1` finite-dimensional manifold `M` and exponent
`p > dim M`, this module defines the Lee–Naber–Neumayer `p`-distance `g.dpDist p x y`, establishes
its basic metric and scaling properties, defines the universal Euclidean `p`-distance constant
`euclideanDpConst n p` together with its Morrey upper bound, positivity, scaling/rotation
invariance, and compactly supported smooth near-extremizers, and proves global finiteness,
strict positivity on distinct points, and joint continuity of `g.dpDist p` on compact connected
boundaryless manifolds.

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.dpDist`: the `C^1` variational `p`-distance `d_{p,g}(x, y)`.
* `Bundle.ContMDiffRiemannianMetric.dpDist_def`, `dpDist_nonneg`, `dpDist_self`, `dpDist_comm`,
  `dpDist_triangle`, `abs_sub_le_dpDist`, `dpDist_rescale_const_sq`: basic API and exact scaling
  under constant metric rescaling.
* `Bundle.ContMDiffRiemannianMetric.euclideanDpConst`: the universal Euclidean `p`-distance
  constant `c_{n,p}` on `EuclideanSpace ℝ (Fin n)`.
* `Bundle.ContMDiffRiemannianMetric.euclideanDpConst_def`, `euclideanDpConst_pos`,
  `euclideanDpConst_bddAbove`, `abs_sub_le_euclideanDpConst_mul`,
  `exists_contDiff_hasCompactSupport_abs_sub_gt`: positivity, Morrey upper bound, exact Euclidean
  scaling/rotation invariance, and compactly supported smooth near-extremizers.
* `Bundle.ContMDiffRiemannianMetric.dpDist_bddAbove`, `dpDist_pos_of_ne`,
  `dpDist_eq_zero_iff`, `continuous_dpDist`: global finiteness, definiteness, and continuity of
  `dpDist` on compact connected boundaryless manifolds.

## Formalization notes

None.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Pointwise Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

/-! ### 1. Definition, basic API, and constant-rescaling law for `dpDist` -/

section DpDistBasic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [LindelofSpace M]

omit [MeasurableSpace M] in
/-- The Lee–Naber–Neumayer `p`-distance `d_{p,g}(x, y)`, defined as the supremum of `|f x - f y|`
over `C^1` functions `f : M → ℝ` whose `p`-Dirichlet energy `∫ |df|_g^p dV_g` is integrable and
at most `1` (with respect to the canonical Borel volume measure of `g`). -/
def dpDist (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (x y : M) : ℝ :=
  let _ : MeasurableSpace M := borel M
  sSup {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
    Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
    (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f y|}

/-- Unfolding identity for `dpDist`. -/
theorem dpDist_def [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (x y : M) :
    g.dpDist p x y = sSup {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
      (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f y|} := by
  cases BorelSpace.measurable_eq (α := M)
  rw [dpDist]

private lemma zero_mem_dpDist_set
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 0 < p) (x y : M) :
    (0 : ℝ) ∈ {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
      (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f y|} := by
  have hz : ∀ z : M, (g.cotangentNorm z (mvfderiv I (fun _ : M ↦ (0 : ℝ)) z)) ^ p = 0 := by
    intro z
    have h0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) z = 0 := by
      ext v
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_const]; rfl
    rw [h0, g.cotangentNorm_zero, Real.zero_rpow hp.ne']
  refine ⟨fun _ ↦ 0, contMDiff_const, ?_, ?_, by simp⟩
  · simp_rw [hz]; exact integrable_zero M ℝ g.volume
  · simp_rw [hz, integral_zero]; exact zero_le_one

/-- Nonnegativity of `dpDist`. -/
theorem dpDist_nonneg [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (x y : M) : 0 ≤ g.dpDist p x y := by
  rw [dpDist_def]
  exact Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Self-distance vanishes: `g.dpDist p x x = 0`. -/
@[simp]
theorem dpDist_self [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (x : M) : g.dpDist p x x = 0 := by
  rw [dpDist_def]
  have hsub : {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
      (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f x|} ⊆ {0} := by
    rintro r ⟨f, _, _, _, rfl⟩
    simp
  refine le_antisymm ?_ (Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _)
  by_cases hne : {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
      (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧
      r = |f x - f x|}.Nonempty
  · exact csSup_le hne fun r hr ↦ le_of_eq (hsub hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Symmetry of `dpDist`. -/
theorem dpDist_comm [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (x y : M) : g.dpDist p x y = g.dpDist p y x := by
  rw [dpDist_def, dpDist_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, abs_sub_comm]

/-- Admissible `C^1` functions are bounded by `dpDist` whenever the defining set is
bounded above. -/
theorem abs_sub_le_dpDist [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} {x y : M}
    (hbdd : BddAbove {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
      (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f y|})
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hInt : Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume)
    (hE : (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1) :
    |f x - f y| ≤ g.dpDist p x y := by
  rw [dpDist_def]
  exact le_csSup hbdd ⟨f, hf, hInt, hE, rfl⟩

/-- Triangle inequality for `dpDist`, assuming boundedness above of the two right-hand sets. -/
theorem dpDist_triangle [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 0 < p) (x y z : M)
    (hbdd₁ : BddAbove {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun w ↦ (g.cotangentNorm w (mvfderiv I f w)) ^ p) g.volume ∧
      (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f y|})
    (hbdd₂ : BddAbove {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun w ↦ (g.cotangentNorm w (mvfderiv I f w)) ^ p) g.volume ∧
      (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) ≤ 1 ∧ r = |f y - f z|}) :
    g.dpDist p x z ≤ g.dpDist p x y + g.dpDist p y z := by
  rw [dpDist_def]
  refine csSup_le ⟨0, zero_mem_dpDist_set g hp x z⟩ ?_
  rintro r ⟨f, hf, hInt, hE, rfl⟩
  calc |f x - f z| ≤ |f x - f y| + |f y - f z| := abs_sub_le (f x) (f y) (f z)
    _ ≤ g.dpDist p x y + g.dpDist p y z :=
        add_le_add (g.abs_sub_le_dpDist hbdd₁ hf hInt hE) (g.abs_sub_le_dpDist hbdd₂ hf hInt hE)

omit [MeasurableSpace M] [LindelofSpace M] in
private lemma cotangentNorm_rescale_inv
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (z : M) (ξ : TangentSpace I z →L[ℝ] ℝ) :
    (g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)).cotangentNorm z ξ =
      c⁻¹ * g.cotangentNorm z ξ := by
  rw [g.cotangentNorm_rescale_const (sq_pos_of_pos hc) z ξ,
    ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, Nat.cast_ofNat,
    show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- **Exact scaling law for `dpDist`**: rescaling `g` by `c²` (`c > 0`) multiplies `dpDist p`
by `c ^ ((p - dim M) / p)`. -/
theorem dpDist_rescale_const_sq [BorelSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (x y : M) :
    (g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)).dpDist p x y =
      c ^ ((p - (Module.finrank ℝ E : ℝ)) / p) * g.dpDist p x y := by
  set g' := g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)
  set n := Module.finrank ℝ E
  set α : ℝ := c ^ ((p - (n : ℝ)) / p)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hc _
  dsimp only [g']
  have hint_rescale : ∀ f : M → ℝ,
      Integrable (fun z ↦ (g'.cotangentNorm z (mvfderiv I f z)) ^ p) g'.volume ↔
        Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume := fun f ↦ by
    dsimp only [g']
    simp_rw [cotangentNorm_rescale_inv g hc, Real.mul_rpow (inv_nonneg.mpr hc.le)
      (g.cotangentNorm_nonneg _ _)]
    rw [g.volume_rescale_const_sq hc,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hc n)).ne' ENNReal.ofReal_ne_top,
      integrable_const_mul_iff (IsUnit.mk0 _ (Real.rpow_pos_of_pos (inv_pos.mpr hc) p).ne')]
  have henergy : ∀ f : M → ℝ,
      (∫ z, (g'.cotangentNorm z (mvfderiv I f z)) ^ p ∂g'.volume) =
        c ^ ((n : ℝ) - p) * (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) := fun f ↦ by
    dsimp only [g']
    simp_rw [cotangentNorm_rescale_inv g hc, Real.mul_rpow (inv_nonneg.mpr hc.le)
      (g.cotangentNorm_nonneg _ _)]
    rw [g.volume_rescale_const_sq hc, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg hc.le n), smul_eq_mul, integral_const_mul, ← mul_assoc]
    congr 1; rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_natCast c n,
      ← Real.rpow_add hc, sub_eq_add_neg]
  have hα_pow : α ^ p * c ^ ((n : ℝ) - p) = 1 := by
    dsimp only [α]
    rw [← Real.rpow_mul hc.le, div_mul_cancel₀ _ hp.ne', ← Real.rpow_add hc]
    ring_nf; exact Real.rpow_zero c
  have hsmul_int : ∀ (a : ℝ) (ha : 0 < a) {f : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 f →
      (Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I (fun w ↦ a * f w) z)) ^ p) g.volume ↔
        Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume) :=
    fun a ha f hf ↦ by
      have hmv : ∀ z, mvfderiv I (fun w ↦ a * f w) z = a • mvfderiv I f z := fun z ↦
        ((hf.mdifferentiable one_ne_zero z).hasMFDerivAt.const_smul a).mfderiv
      simp_rw [hmv, g.cotangentNorm_smul, abs_of_pos ha,
        Real.mul_rpow ha.le (g.cotangentNorm_nonneg _ _)]
      exact integrable_const_mul_iff (IsUnit.mk0 _ (Real.rpow_pos_of_pos ha p).ne') _
  have hsmulE : ∀ (a : ℝ) (ha : 0 < a) {f : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 f →
      (∫ z, (g.cotangentNorm z (mvfderiv I (fun w ↦ a * f w) z)) ^ p ∂g.volume) =
        a ^ p * ∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume :=
    fun a ha f hf ↦ by
      have hmv : ∀ z, mvfderiv I (fun w ↦ a * f w) z = a • mvfderiv I f z := fun z ↦
        ((hf.mdifferentiable one_ne_zero z).hasMFDerivAt.const_smul a).mfderiv
      simp_rw [hmv, g.cotangentNorm_smul, abs_of_pos ha,
        Real.mul_rpow ha.le (g.cotangentNorm_nonneg _ _), integral_const_mul]
  have hset :
      {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
        Integrable (fun z ↦ (g'.cotangentNorm z (mvfderiv I f z)) ^ p) g'.volume ∧
        (∫ z, (g'.cotangentNorm z (mvfderiv I f z)) ^ p ∂g'.volume) ≤ 1 ∧ r = |f x - f y|} =
      α • {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
        Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
        (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f y|} := by
    ext r; simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]; constructor
    · rintro ⟨f, hf, hInt, hE, rfl⟩
      refine ⟨|α⁻¹ * f x - α⁻¹ * f y|,
        ⟨fun z ↦ α⁻¹ * f z, contMDiff_const.mul hf,
          (hsmul_int α⁻¹ (inv_pos.mpr hα_pos) hf).mpr ((hint_rescale f).mp hInt), ?_, rfl⟩,
        ?_⟩
      · rw [hsmulE α⁻¹ (inv_pos.mpr hα_pos) hf, Real.inv_rpow hα_pos.le,
          inv_eq_of_mul_eq_one_right hα_pow]; rwa [henergy f] at hE
      · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα_pos), ← mul_assoc,
          mul_inv_cancel₀ hα_pos.ne', one_mul]
    · rintro ⟨t, ⟨f, hf, hInt, hE, rfl⟩, rfl⟩
      refine ⟨fun z ↦ α * f z, contMDiff_const.mul hf,
        (hint_rescale _).mpr ((hsmul_int α hα_pos hf).mpr hInt), ?_, ?_⟩
      · rw [henergy, hsmulE α hα_pos hf, ← mul_assoc, mul_comm (c ^ ((n : ℝ) - p)), hα_pow,
          one_mul]
        exact hE
      · rw [← mul_sub, abs_mul, abs_of_pos hα_pos]
  rw [dpDist_def, dpDist_def, hset, Real.sSup_smul_of_nonneg hα_pos.le, smul_eq_mul]

end DpDistBasic

/-! ### 2. Universal Euclidean `p`-distance constant `euclideanDpConst` -/

section EuclideanDpConst

/-- The universal Euclidean `p`-distance constant `c_{n,p}` on `EuclideanSpace ℝ (Fin n)`, defined
as the supremum of `|f u - f 0|` over unit vectors `‖u‖ = 1` and compactly supported `C^1`
functions `f : EuclideanSpace ℝ (Fin n) → ℝ` with `‖Df‖^p` integrable and `∫ ‖Df‖^p ≤ 1`. By
`O(n)` rotation invariance it is independent of the choice of unit vector `u`. -/
def euclideanDpConst (n : ℕ) (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (u : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    ‖u‖ = 1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ p)
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
      (∫ z, ‖fderiv ℝ f z‖ ^ p ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ 1 ∧
      r = |f u - f 0|}

/-- Unfolding identity for `euclideanDpConst`. -/
theorem euclideanDpConst_def (n : ℕ) (p : ℝ) :
    euclideanDpConst n p =
      sSup {r : ℝ | ∃ (u : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
        ‖u‖ = 1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
          Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ p)
            (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
          (∫ z, ‖fderiv ℝ f z‖ ^ p
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ 1 ∧
          r = |f u - f 0|} := by
  rw [euclideanDpConst]

private lemma integrable_norm_fderiv_rpow {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f) :
    Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ p)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((hf.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp.le)
    |>.integrable_of_hasCompactSupport
      ((hcpt.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ ‖L‖ ^ p)
        (by simp [Real.zero_rpow hp.ne']))

private lemma eLpNorm_fderiv_le_one_of_integral_le_one {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f)
    (hE : (∫ z, ‖fderiv ℝ f z‖ ^ p
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ 1) :
    eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hint := integrable_norm_fderiv_rpow hp0 hf hcpt
  rw [MeasureTheory.eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    MeasureTheory.eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
  · have heq : (∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ p
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        ENNReal.ofReal (∫ z, ‖fderiv ℝ f z‖ ^ p
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      refine lintegral_congr fun z ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [heq]; exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr hE) (by positivity)).trans_eq
      (ENNReal.one_rpow _)
  · exact (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable

/-- Morrey upper bound: for `0 < n < p`, the defining set of `euclideanDpConst n p` is bounded
above. -/
theorem euclideanDpConst_bddAbove {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p) :
    BddAbove {r : ℝ | ∃ (u : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      ‖u‖ = 1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
        Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ p)
          (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
        (∫ z, ‖fderiv ℝ f z‖ ^ p ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤
          1 ∧ r = |f u - f 0|} := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  have hp1 : 1 ≤ p := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  set pNN : ℝ≥0 := p.toNNReal
  have hpNN_coe : (pNN : ℝ) = p := Real.coe_toNNReal p (zero_le_one.trans hp1)
  have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0) < pNN := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast (by rwa [hpNN_coe] : (n : ℝ) < (pNN : ℝ))
  let C : ℝ := 2 ^ (n + 1) / (n * μ.real (ball 0 1)) *
    (n * μ.real (ball 0 1) * (p - 1) / (p - n)) ^ (1 - 1 / p) * 2 ^ (1 - n / p)
  have hC0 : 0 ≤ C := by
    have hω : 0 < μ.real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hpn : 0 < p - n := sub_pos.mpr hp
    have hp1' : 0 ≤ p - 1 := sub_nonneg.mpr hp1
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) * μ.real (ball 0 1) * (p - 1) / (p - n)) _))
      (by positivity)
  refine ⟨C, ?_⟩
  rintro r ⟨u, f, hu, hf, hcpt, _, hE, rfl⟩
  have hM := TauCeti.enorm_sub_le_of_contDiff_of_finrank_lt (μ := μ) hf u 0 hlt
  have hE1 : eLpNorm (fderiv ℝ f) (pNN : ℝ≥0∞) μ ≤ 1 :=
    eLpNorm_fderiv_le_one_of_integral_le_one hp1 hf hcpt hE
  rw [finrank_euclideanSpace_fin, hpNN_coe, show ‖u - 0‖ = 1 by simpa using hu, mul_one] at hM
  refine (ENNReal.ofReal_le_ofReal_iff hC0).mp ?_
  calc ENNReal.ofReal |f u - f 0| = ‖f u - f 0‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
    _ ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ f) (pNN : ℝ≥0∞) μ := hM
    _ ≤ ENNReal.ofReal C * 1 := mul_le_mul_right hE1 _
    _ = ENNReal.ofReal C := mul_one _

/-- Strict positivity of `euclideanDpConst n p` for `0 < n < p`, witnessed by a smooth radial bump
function supported in `ball 0 (1 / 2)`. -/
theorem euclideanDpConst_pos {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p) :
    0 < euclideanDpConst n p := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    χ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hχu : χ u = 0 := χ.zero_of_le_dist (by rw [dist_zero_right, hu]; norm_num)
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  set E_χ : ℝ := ∫ z, ‖fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) z‖ ^ p ∂μ
  have hE_nonneg : 0 ≤ E_χ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hE_pos : 0 < E_χ := by
    by_contra hle
    have hE0 : E_χ = 0 := le_antisymm (not_lt.mp hle) hE_nonneg
    have hae : (fun z ↦ ‖fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) z‖ ^ p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (integrable_norm_fderiv_rpow hp0 hχ1 χ.hasCompactSupport)).mp hE0
    have hEq := (Continuous.ae_eq_iff_eq μ
      ((hχ1.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
      continuous_zero).mp hae
    have hzero : ∀ z, fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) z = 0 := fun z ↦ by
      have hz := congrFun hEq z
      simpa [Real.rpow_eq_zero (norm_nonneg _) hp0.ne'] using hz
    have hconst := is_const_of_fderiv_eq_zero (hχ1.differentiable one_ne_zero) hzero u 0
    rw [hχu, hχ0] at hconst; norm_num at hconst
  let c : ℝ := E_χ ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hE_pos _
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ c * χ z
  have hf1 : ContDiff ℝ 1 f := contDiff_const.mul hχ1
  have hfcpt : HasCompactSupport f := χ.hasCompactSupport.mul_left
  have hfE : (∫ z, ‖fderiv ℝ f z‖ ^ p ∂μ) ≤ 1 := by
    have hfd : ∀ z, fderiv ℝ f z = c • fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) z := fun z ↦
      fderiv_const_smul (hχ1.differentiable one_ne_zero z) c
    simp_rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      Real.mul_rpow hc_pos.le (norm_nonneg _), integral_const_mul]
    rw [show c ^ p * E_χ = 1 by dsimp [c]; rw [← Real.rpow_mul hE_pos.le, neg_mul,
      one_div_mul_cancel hp0.ne', Real.rpow_neg_one, inv_mul_cancel₀ hE_pos.ne']]
  exact hc_pos.trans_le (le_csSup (euclideanDpConst_bddAbove hn hp) ⟨u, f, hu,
    hf1, hfcpt, integrable_norm_fderiv_rpow hp0 hf1 hfcpt, hfE,
    by simp [f, hχu, hχ0, abs_of_pos hc_pos]⟩)

/-- Scaling and orthogonal invariance helper for `f ↦ a * f (T (s • (z - b)))`. -/
private lemma affine_iso_rescale_energy {n : ℕ} {p : ℝ} (_hp : 0 < p) {m : ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ m f) (hm1 : 1 ≤ m) (hcpt : HasCompactSupport f)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ a * f (T (s • (z - b)))
    ContDiff ℝ m g ∧ HasCompactSupport g ∧
      (∫ z, ‖fderiv ℝ g z‖ ^ p ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        (a * s) ^ p * s⁻¹ ^ n *
          ∫ w, ‖fderiv ℝ f w‖ ^ p ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ T (s • (z - b))
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ a * f (Φ z)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hm1)
  have hΦ : ContDiff ℝ m Φ :=
    T.toContinuousLinearEquiv.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul s)
  let HΦ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ((Homeomorph.subRight b).trans (Homeomorph.smulOfNeZero s hs.ne')).trans T.toHomeomorph
  have hgm : ContDiff ℝ m g := contDiff_const.mul (hf.comp hΦ)
  have hgcpt : HasCompactSupport g := (hcpt.comp_homeomorph HΦ).mul_left
  have hfd : ∀ z, ‖fderiv ℝ (fun z ↦ a * f (T (s • (z - b)))) z‖ =
      a * s * ‖fderiv ℝ f (Φ z)‖ := fun z ↦ by
    have h1 : HasFDerivAt Φ (s • T.toContinuousLinearMap) z := by
      refine (T.toContinuousLinearMap.hasFDerivAt.comp z
        (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const b).const_smul s)).congr_fderiv ?_
      ext v; simp
    have h2 : HasFDerivAt g ((a * s) • ((fderiv ℝ f (Φ z)).comp T.toContinuousLinearMap)) z := by
      refine (((hf1.differentiable one_ne_zero (Φ z)).hasFDerivAt.comp z h1).const_smul a)
        |>.congr_fderiv ?_
      ext v; simp [mul_smul]
    rw [show (fun z ↦ a * f (T (s • (z - b)))) = g from rfl, h2.fderiv, norm_smul,
      Real.norm_eq_abs, abs_of_pos (mul_pos ha hs)]
    congr 1
    exact (fderiv ℝ f (Φ z)).opNorm_comp_linearIsometryEquiv T
  refine ⟨hgm, hgcpt, ?_⟩
  simp_rw [hfd, Real.mul_rpow (mul_nonneg ha.le hs.le) (norm_nonneg _), integral_const_mul]
  have htr : (∫ z, ‖fderiv ℝ f (T (s • (z - b)))‖ ^ p ∂μ) =
      s⁻¹ ^ n * ∫ w, ‖fderiv ℝ f w‖ ^ p ∂μ := by
    rw [integral_sub_right_eq_self (μ := μ) (fun z ↦ ‖fderiv ℝ f (T (s • z))‖ ^ p) b,
      Measure.integral_comp_smul_of_nonneg μ (fun z ↦ ‖fderiv ℝ f (T z)‖ ^ p) s]
    · simp only [finrank_euclideanSpace_fin, inv_pow, smul_eq_mul]
      congr 1
      have hme : MeasurableEmbedding (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
        T.toHomeomorph.measurableEmbedding
      exact T.measurePreserving.integral_comp hme (fun w ↦ ‖fderiv ℝ f w‖ ^ p)
    · exact hs.le
  rw [htr, ← mul_assoc]

/-- Exact Euclidean scaling and rotation upper bound: for `0 < n < p` and any compactly supported
`C^1` function `f : EuclideanSpace ℝ (Fin n) → ℝ` with `∫ ‖Df‖^p ≤ 1`,
`|f x - f y| ≤ euclideanDpConst n p * ‖x - y‖ ^ ((p - n) / p)`. -/
theorem abs_sub_le_euclideanDpConst_mul {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f)
    (hE : (∫ z, ‖fderiv ℝ f z‖ ^ p
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |f x - f y| ≤ euclideanDpConst n p * ‖x - y‖ ^ ((p - (n : ℝ)) / p) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, abs_zero, norm_zero]
    exact mul_nonneg (euclideanDpConst_pos hn hp).le (Real.rpow_nonneg le_rfl _)
  set r : ℝ := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set u : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  set α : ℝ := r ^ ((p - (n : ℝ)) / p)
  have hα : 0 < α := Real.rpow_pos_of_pos hr _
  obtain ⟨hg1, hgcpt, hgE⟩ := affine_iso_rescale_energy hp0 hf le_rfl hcpt
    (LinearIsometryEquiv.refl ℝ _) (-r⁻¹ • y) (inv_pos.mpr hα) hr
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ α⁻¹ * f (r • (z - -r⁻¹ • y))
  have hge : ∀ z, g z = α⁻¹ * f (y + r • z) := fun z ↦ by
    dsimp only [g]; rw [neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, add_comm]
  have hgu : y + r • u = x := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hgE' : (∫ z, ‖fderiv ℝ g z‖ ^ p
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ 1 := by
    have hfac : (α⁻¹ * r) ^ p * r⁻¹ ^ n = 1 := by
      have hαp : α ^ p = r ^ (p - (n : ℝ)) := by
        dsimp only [α]; rw [← Real.rpow_mul hr.le, div_mul_cancel₀ _ hp0.ne']
      calc (α⁻¹ * r) ^ p * r⁻¹ ^ n = (α ^ p)⁻¹ * r ^ p * (r ^ n)⁻¹ := by
            rw [Real.mul_rpow (inv_nonneg.mpr hα.le) hr.le, Real.inv_rpow hα.le, inv_pow]
        _ = (r ^ (p - (n : ℝ)))⁻¹ * r ^ p * (r ^ (n : ℝ))⁻¹ := by
            rw [hαp, Real.rpow_natCast]
        _ = r ^ (-(p - (n : ℝ))) * r ^ p * r ^ (-(n : ℝ)) := by
            rw [← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le]
        _ = 1 := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr,
              show -(p - (n : ℝ)) + p + -(n : ℝ) = 0 by ring, Real.rpow_zero]
    change (∫ z, ‖fderiv ℝ (fun z ↦ α⁻¹ * f
      (LinearIsometryEquiv.refl ℝ _ (r • (z - -r⁻¹ • y)))) z‖ ^ p
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ 1
    rw [hgE, hfac, one_mul]; exact hE
  have hle : |g u - g 0| ≤ euclideanDpConst n p :=
    le_csSup (euclideanDpConst_bddAbove hn hp)
      ⟨u, g, hu, hg1, hgcpt, integrable_norm_fderiv_rpow hp0 hg1 hgcpt, hgE', rfl⟩
  rw [hge u, hge 0, hgu, smul_zero, add_zero, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hα)] at hle
  calc |f x - f y| = (α⁻¹ * |f x - f y|) * α := by field_simp [hα.ne']
    _ ≤ euclideanDpConst n p * α := mul_le_mul_of_nonneg_right hle hα.le

/-- **Smooth near-extremizers for `euclideanDpConst`**: for `0 < n < p`, every `ε > 0`, and any
distinct `x ≠ y` in `EuclideanSpace ℝ (Fin n)`, there exists a compactly supported `C^∞` function
`f` with `∫ ‖Df‖^p ≤ 1` and `|f x - f y| > (euclideanDpConst n p - ε) * ‖x - y‖ ^ ((p - n) / p)`.
-/
theorem exists_contDiff_hasCompactSupport_abs_sub_gt {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p)
    {ε : ℝ} (hε : 0 < ε) {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∫ z, ‖fderiv ℝ f z‖ ^ p ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) ≤ 1 ∧
      (euclideanDpConst n p - ε) * ‖x - y‖ ^ ((p - (n : ℝ)) / p) < |f x - f y| := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hp1 : 1 ≤ p := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  set S := {r : ℝ | ∃ (u : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    ‖u‖ = 1 ∧ ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ p) μ ∧
      (∫ z, ‖fderiv ℝ f z‖ ^ p ∂μ) ≤ 1 ∧ r = |f u - f 0|}
  have hSne : S.Nonempty := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun _ ↦ 0, by simp, contDiff_const,
    HasCompactSupport.zero, by simp [Real.zero_rpow hp0.ne'], by simp [Real.zero_rpow hp0.ne'],
    by simp⟩
  obtain ⟨r₀, ⟨u₀, f₀, hu₀, hf₀, hcpt₀, _, hE₀, rfl⟩, hr₀⟩ := exists_lt_of_lt_csSup hSne
    (by rw [← euclideanDpConst_def]; exact sub_lt_self (euclideanDpConst n p) (half_pos hε))
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨1 / (2 * ((j : ℝ) + 1)), 1 / ((j : ℝ) + 1), by positivity, by
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      linarith [div_lt_div_of_pos_left one_pos this (by linarith : (j : ℝ) + 1 < 2 * ((j : ℝ) +
        1))]⟩
  have hφ_tend : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_u₀ := ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ)
    hφ_tend hf₀.continuous u₀
  have htend_0 := ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ)
    hφ_tend hf₀.continuous 0
  have htend_diff : Tendsto (fun j ↦
      |MeasureTheory.convolution ((φ j).normed μ) f₀ (ContinuousLinearMap.lsmul ℝ ℝ) μ u₀ -
        MeasureTheory.convolution ((φ j).normed μ) f₀ (ContinuousLinearMap.lsmul ℝ ℝ) μ 0|)
      atTop (𝓝 |f₀ u₀ - f₀ 0|) :=
    (htend_u₀.sub htend_0).abs
  have hgap : euclideanDpConst n p - ε < |f₀ u₀ - f₀ 0| := by linarith
  obtain ⟨j, hj⟩ := (htend_diff.eventually (lt_mem_nhds hgap)).exists
  set f₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    MeasureTheory.convolution ((φ j).normed μ) f₀ (ContinuousLinearMap.lsmul ℝ ℝ) μ
  have hf₁_smooth : ContDiff ℝ ∞ f₁ :=
    (φ j).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ j).contDiff_normed hf₀.continuous.locallyIntegrable
  have hf₁_cpt : HasCompactSupport f₁ :=
    (φ j).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcpt₀
  have hf₁_fd : fderiv ℝ f₁ =
      MeasureTheory.convolution ((φ j).normed μ) (fderiv ℝ f₀)
        (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
    ext z v
    rw [hcpt₀.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ j).continuous_normed.locallyIntegrable hf₀ z v]
    dsimp only [MeasureTheory.convolution]
    have hint_ev : ∀ t, Integrable (fun y ↦
        ((φ j).normed μ y) • (fderiv ℝ f₀ (t - y))) μ := fun t ↦
      ((φ j).continuous_normed.smul ((hf₀.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((φ j).hasCompactSupport_normed.smul_right)
    simp_rw [ContinuousLinearMap.lsmul_apply]
    rw [ContinuousLinearMap.integral_apply (hint_ev z) v]
    simp_rw [smul_apply]
  have hf₁_E : (∫ z, ‖fderiv ℝ f₁ z‖ ^ p ∂μ) ≤ 1 := by
    have hpNN_ne : (ENNReal.ofReal p : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
    have hpNN_pos : (ENNReal.ofReal p : ℝ≥0∞) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hmem_fd₀ : MemLp (fderiv ℝ f₀) (ENNReal.ofReal p) μ :=
      (memLp_iff_eLpNorm_of_ne_zero hpNN_pos).mpr
        ((eLpNorm_fderiv_le_one_of_integral_le_one hp1 hf₀ hcpt₀ hE₀).trans_lt ENNReal.one_lt_top)
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
    have heLp_le := TauCeti.eLpNorm_normed_convolution_le (mu := μ) hpNN_ne (φ j) hmem_fd₀
    rw [← hf₁_fd] at heLp_le
    have hInt₁ : Integrable (fun z ↦ ‖fderiv ℝ f₁ z‖ ^ p) μ :=
      integrable_norm_fderiv_rpow hp0 (hf₁_smooth.of_le (by simp)) hf₁_cpt
    have heq₁ : ENNReal.ofReal (∫ z, ‖fderiv ℝ f₁ z‖ ^ p ∂μ) =
        (eLpNorm (fderiv ℝ f₁) (ENNReal.ofReal p) μ) ^ p := by
      rw [eLpNorm_eq_eLpNorm' hpNN_pos hpNN_ne, eLpNorm'_eq_lintegral_eNorm,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hInt₁
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      · exact lintegral_congr fun z ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      · exact ((hf₁_smooth.of_le (by simp)).continuous_fderiv one_ne_zero).aestronglyMeasurable
    have hE₀_le : (eLpNorm (fderiv ℝ f₀) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact (ENNReal.rpow_le_rpow (eLpNorm_fderiv_le_one_of_integral_le_one hp1 hf₀ hcpt₀ hE₀)
        hp0.le).trans_eq (ENNReal.one_rpow _)
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      (heq₁.symm ▸ (ENNReal.rpow_le_rpow heLp_le hp0.le).trans hE₀_le)
  set r : ℝ := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set u : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (u - u₀))ᗮ
  have hTu : T u = u₀ := Submodule.reflection_sub (hu.trans hu₀.symm)
  set α : ℝ := r ^ ((p - (n : ℝ)) / p)
  have hα : 0 < α := Real.rpow_pos_of_pos hr _
  obtain ⟨hf_inf, hfcpt, hfEeq⟩ :=
    affine_iso_rescale_energy hp0 hf₁_smooth (by simp) hf₁_cpt T y hα (inv_pos.mpr hr)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ α * f₁ (T (r⁻¹ • (z - y)))
  have hfac : (α * r⁻¹) ^ p * (r⁻¹)⁻¹ ^ n = 1 := by
    rw [Real.mul_rpow hα.le (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le, inv_inv]
    dsimp only [α]
    rw [← Real.rpow_mul hr.le, div_mul_cancel₀ _ hp0.ne', ← Real.rpow_neg hr.le,
      ← Real.rpow_natCast r n, ← Real.rpow_add hr, ← Real.rpow_add hr,
      show (p - (n : ℝ)) + -p + (n : ℝ) = 0 by ring, Real.rpow_zero]
  refine ⟨f, hf_inf, hfcpt, ?_, ?_⟩
  · change (∫ z, ‖fderiv ℝ (fun z ↦ α * f₁ (T (r⁻¹ • (z - y)))) z‖ ^ p ∂μ) ≤ 1
    rw [hfEeq, hfac, one_mul]; exact hf₁_E
  · have hxT : T (r⁻¹ • (x - y)) = u₀ := hTu
    have hyT : T (r⁻¹ • (y - y)) = 0 := by simp
    have hval : |f x - f y| = |f₁ u₀ - f₁ 0| * α := by
      dsimp only [f]; rw [hxT, hyT, ← mul_sub, abs_mul, abs_of_pos hα, mul_comm]
    rw [hval]; exact mul_lt_mul_of_pos_right hj hα

end EuclideanDpConst

/-! ### 3. Finiteness, local Hölder regularity, positivity, and continuity of `dpDist` -/

section DpDistTopology

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]

/-- Local chart-ball Hölder control around `z : M`. -/
private lemma exists_nhds_dpDist_holder [CompactSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p) (z : M) :
    ∃ U : Set M, IsOpen U ∧ z ∈ U ∧ ∃ K ≥ (0 : ℝ), ∃ r > (0 : ℝ),
      ball (extChartAt I z z) r ⊆ (extChartAt I z).target ∧
      U ⊆ (extChartAt I z).source ∩ extChartAt I z ⁻¹' ball (extChartAt I z z) r ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f →
        (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) ≤ 1 →
        ∀ a ∈ U, ∀ b ∈ U,
          |f a - f b| ≤ K * ‖extChartAt I z a - extChartAt I z b‖ ^
            ((p - (Module.finrank ℝ E : ℝ)) / p)) := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  set φ := extChartAt I z; set n := Module.finrank ℝ E
  set μE : Measure E := (Module.finBasis ℝ E).addHaar
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hp1 : 1 ≤ p := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  set pNN : ℝ≥0 := p.toNNReal
  have hpNN_coe : (pNN : ℝ) = p := Real.coe_toNNReal p hp0.le
  have hlt_pNN : (n : ℝ≥0) < pNN := by exact_mod_cast (by rwa [hpNN_coe] : (n : ℝ) < (pNN : ℝ))
  obtain ⟨C₁, hC₁, hfd_ev⟩ :=
    TauCeti.Manifold.eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) z
  set m : ℝ := chartVolumeDensity (I := I) z z / 2
  have hm_pos : 0 < m := half_pos (TauCeti.chartVolumeDensity_pos z
    (FiberBundle.mem_baseSet_trivializationAt' z))
  have hdens_ev : ∀ᶠ y in 𝓝 z, m ≤ chartVolumeDensity (I := I) z y :=
    ((TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) z).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) z).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' z))).eventually
      (le_mem_nhds (half_lt_self (TauCeti.chartVolumeDensity_pos z
        (FiberBundle.mem_baseSet_trivializationAt' z))))
  let goodSet : Set M := {y : M | y ∈ φ.source ∧
    (∀ f : M → ℝ, ‖fderiv ℝ (f ∘ φ.symm) (φ y)‖ ≤ C₁ * ‖TauCeti.Manifold.mgradient I f y‖) ∧
    m ≤ chartVolumeDensity (I := I) z y}
  have hgood : goodSet ∈ 𝓝 z :=
    Filter.inter_mem (by rw [extChartAt_source]; exact chart_source_mem_nhds H z)
      (Filter.inter_mem hfd_ev hdens_ev)
  have htgt : φ.target ∈ 𝓝 (φ z) :=
    mem_interior_iff_mem_nhds.mp ((I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint)
  have hpre : φ.symm ⁻¹' goodSet ∈ 𝓝 (φ z) := by
    have hcont : ContinuousAt φ.symm (φ z) := by
      simpa [φ, extChartAt_to_inv, (extChartAt I z).left_inv (mem_extChartAt_source z)] using
        continuousAt_extChartAt_symm (I := I) z
    have hlim : φ.symm (φ z) = z := φ.left_inv (mem_extChartAt_source z)
    rw [ContinuousAt, hlim] at hcont
    exact hcont hgood
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem htgt hpre)
  let K_M : ℝ := 2 ^ (n + 1) / (n * μE.real (ball 0 1)) *
    (n * μE.real (ball 0 1) * (p - 1) / (p - n)) ^ (1 - 1 / p) * 2 ^ (1 - n / p)
  have hK_M : 0 ≤ K_M := by
    have hω : 0 < μE.real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos μE 0 one_pos).ne' measure_ball_lt_top.ne
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hpn : 0 < p - n := sub_pos.mpr hp; have hp1' : 0 ≤ p - 1 := sub_nonneg.mpr hp1
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) * μE.real (ball 0 1) * (p - 1) / (p - n)) _))
      (by positivity)
  let K : ℝ := K_M * C₁ * m ^ (-(1 / p))
  have hK_le : 0 ≤ K := mul_nonneg (mul_nonneg hK_M hC₁.le) (Real.rpow_nonneg hm_pos.le _)
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ z) (r / 4), isOpen_extChartAt_preimage' z isOpen_ball,
    ⟨mem_extChartAt_source z, mem_ball_self (by positivity)⟩, K, hK_le, r, hr,
    fun y hy ↦ (hr_sub hy).1,
    Set.inter_subset_inter_right _ (Set.preimage_mono (ball_subset_ball (by linarith))), ?_⟩
  intro f hf hE a ha b hb
  rcases eq_or_ne (φ a) (φ b) with hab_eq | hab_ne
  · have hab : a = b := φ.injOn ha.1 hb.1 hab_eq; subst hab
    simp only [sub_self, abs_zero, norm_zero]; exact mul_nonneg hK_le (Real.rpow_nonneg le_rfl _)
  set δ : ℝ := ‖φ a - φ b‖; have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne)
  set mid : E := midpoint ℝ (φ a) (φ b)
  have hsub_r : ball mid δ ⊆ ball (φ z) r := fun w hw ↦ by
    rw [mem_ball] at hw ⊢
    have hmid : dist mid (φ z) < r / 4 := by
      have ha' : ‖φ a - φ z‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using ha.2
      have hb' : ‖φ b - φ z‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hb.2
      rw [dist_eq_norm, show mid - φ z = (1 / 2 : ℝ) • ((φ a - φ z) + (φ b - φ z)) by
        simp only [mid, midpoint_eq_smul_add, invOf_eq_inv]; module, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
      calc (1 / 2 : ℝ) * ‖(φ a - φ z) + (φ b - φ z)‖
          ≤ (1 / 2 : ℝ) * (‖φ a - φ z‖ + ‖φ b - φ z‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ < r / 4 := by linarith
    have hδr : δ < r / 2 := by
      have ha' : dist (φ a) (φ z) < r / 4 := by simpa [mem_ball] using ha.2
      have hb' : dist (φ b) (φ z) < r / 4 := by simpa [mem_ball] using hb.2
      calc δ = dist (φ a) (φ b) := (dist_eq_norm _ _).symm
        _ ≤ dist (φ a) (φ z) + dist (φ z) (φ b) := dist_triangle _ _ _
        _ < r / 2 := by rw [dist_comm (φ z)]; linarith
    linarith [dist_triangle w mid (φ z)]
  have hsub_tgt : ball mid δ ⊆ φ.target := fun w hw ↦ (hr_sub (hsub_r hw)).1
  have hf_cont : ContDiffOn ℝ 1 (f ∘ φ.symm) (ball mid δ) :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm z)).contDiffOn.mono hsub_tgt
  have ha_mid : φ a ∈ ball mid δ := by
    rw [mem_ball, dist_left_midpoint, dist_eq_norm]; norm_num; linarith
  have hb_mid : φ b ∈ ball mid δ := by
    rw [mem_ball, dist_right_midpoint, dist_eq_norm]; norm_num; linarith
  have hM := TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := μE) hf_cont ha_mid hb_mid hlt_pNN
  simp only [Function.comp_apply, φ.left_inv ha.1, φ.left_inv hb.1, hpNN_coe] at hM
  rw [Real.mul_rpow (by positivity) hδ.le] at hM
  have hint_g : Integrable (fun w ↦ (g.cotangentNorm w (mvfderiv I f w)) ^ p) g.volume :=
    ((g.continuous_cotangentNorm_mvfderiv hf).rpow_const fun _ ↦ Or.inr hp0.le)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heLp : eLpNorm (fderiv ℝ (f ∘ φ.symm)) (pNN : ℝ≥0∞) (μE.restrict (ball mid δ)) ≤
      ENNReal.ofReal (C₁ * m ^ (-(1 / p))) := by
    have hpNN_ne0 : (pNN : ℝ≥0∞) ≠ 0 := by
      rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, hpNN_coe]; exact hp0.ne'
    rw [MeasureTheory.eLpNorm_eq_eLpNorm' hpNN_ne0 ENNReal.coe_ne_top,
      MeasureTheory.eLpNorm'_eq_lintegral_eNorm, ENNReal.coe_toReal, hpNN_coe]
    · change (∫⁻ y in ball mid δ, ‖fderiv ℝ (f ∘ φ.symm) y‖ₑ ^ p ∂μE) ^ (1 / p) ≤ _
      have hlint : ∫⁻ y in ball mid δ, ‖fderiv ℝ (f ∘ φ.symm) y‖ₑ ^ p ∂μE ≤
          ENNReal.ofReal (C₁ ^ p * m⁻¹) := by
        calc ∫⁻ y in ball mid δ, ‖fderiv ℝ (f ∘ φ.symm) y‖ₑ ^ p ∂μE
            ≤ ∫⁻ y in ball mid δ, ENNReal.ofReal (C₁ ^ p) *
                ENNReal.ofReal ((g.cotangentNorm (φ.symm y) (mvfderiv I f (φ.symm y))) ^ p)
                ∂μE := by
              refine setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦ ?_
              have hy_good : φ.symm y ∈ goodSet := (hr_sub (hsub_r hy)).2
              have hfd := hy_good.2.1 f
              rw [φ.right_inv (hr_sub (hsub_r hy)).1,
                TauCeti.Manifold.norm_mgradient_eq_norm_mvfderiv, ← g.cotangentNorm_def] at hfd
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC₁.le p), ← Real.mul_rpow hC₁.le
                (g.cotangentNorm_nonneg _ _), ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hfd hp0.le)
          _ = ENNReal.ofReal (C₁ ^ p) * ∫⁻ y in ball mid δ,
                ENNReal.ofReal ((g.cotangentNorm (φ.symm y) (mvfderiv I f (φ.symm y))) ^ p)
                ∂μE := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal (C₁ ^ p) * (ENNReal.ofReal m⁻¹ *
                ∫⁻ w, ENNReal.ofReal ((g.cotangentNorm w (mvfderiv I f w)) ^ p) ∂g.volume) := by
              gcongr; rw [g.volume_eq_riemannianVolume]
              dsimp only [μE]
              exact TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral z isOpen_ball
                hsub_tgt hm_pos
                (fun y hy ↦ ((hr_sub (hsub_r hy)).2 : φ.symm y ∈ goodSet).2.2)
                (fun w ↦ ENNReal.ofReal ((g.cotangentNorm w (mvfderiv I f w)) ^ p))
          _ = ENNReal.ofReal (C₁ ^ p * m⁻¹) *
                ENNReal.ofReal (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun w ↦
                Real.rpow_nonneg (g.cotangentNorm_nonneg _ _) p), ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₁.le p)]
          _ ≤ ENNReal.ofReal (C₁ ^ p * m⁻¹) * 1 := mul_le_mul_right (ENNReal.ofReal_le_one.mpr hE) _
          _ = ENNReal.ofReal (C₁ ^ p * m⁻¹) := mul_one _
      calc (∫⁻ y in ball mid δ, ‖fderiv ℝ (f ∘ φ.symm) y‖ₑ ^ p ∂μE) ^ (1 / p)
          ≤ (ENNReal.ofReal (C₁ ^ p * m⁻¹)) ^ (1 / p) := ENNReal.rpow_le_rpow hlint (by positivity)
        _ = ENNReal.ofReal (C₁ * m ^ (-(1 / p))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hC₁.le p)
              (inv_nonneg.mpr hm_pos.le)) (by positivity)]
            congr 1; rw [Real.mul_rpow (Real.rpow_nonneg hC₁.le p) (inv_nonneg.mpr hm_pos.le),
              one_div, Real.rpow_rpow_inv hC₁.le hp0.ne', Real.inv_rpow hm_pos.le,
              ← Real.rpow_neg hm_pos.le]
    · exact (hf_cont.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).aestronglyMeasurable
        isOpen_ball.measurableSet
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_le (Real.rpow_nonneg hδ.le _))).mp ?_
  calc ENNReal.ofReal |f a - f b| = ‖f a - f b‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
    _ ≤ ENNReal.ofReal (K_M * δ ^ (1 - (n : ℝ) / p)) *
          eLpNorm (fderiv ℝ (f ∘ φ.symm)) (pNN : ℝ≥0∞) (μE.restrict (ball mid δ)) :=
        hM.trans (le_of_eq (by congr 2; dsimp only [K_M]; ring))
    _ ≤ ENNReal.ofReal (K_M * δ ^ (1 - (n : ℝ) / p)) * ENNReal.ofReal (C₁ * m ^ (-(1 / p))) :=
        mul_le_mul_right heLp _
    _ = ENNReal.ofReal (K * δ ^ ((p - (n : ℝ)) / p)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hK_M (Real.rpow_nonneg hδ.le _))]
        congr 1; rw [show 1 - (n : ℝ) / p = (p - (n : ℝ)) / p by field_simp [hp0.ne']]
        dsimp only [K]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- Chart coordinate displacement bound near `z` via Riemannian path length. -/
private lemma norm_extChartAt_sub_le_of_mem_ball [T3Space M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (z : M) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    ∀ {r : ℝ}, 1 < r → ∀ᶠ p : M × M in 𝓝 (z, z),
      p.1 ∈ (chartAt H z).source ∧ p.2 ∈ (chartAt H z).source ∧
        ‖extChartAt I z p.1 - extChartAt I z p.2‖ ≤
          r * ‖Trivialization.continuousLinearMapAt ℝ
            (trivializationAt E (fun x : M ↦ TangentSpace I x) z) z‖ *
            (g.edist p.1 p.2).toReal := by
  intro _ _ _ r hr
  let _ : IsRiemannianManifold I M := inferInstance
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) z
  set ℓz : TangentSpace I z →L[ℝ] E := T.continuousLinearMapAt ℝ z
  have htriv := eventually_norm_symmL_trivializationAt_self_comp_lt E
    (fun x : M ↦ TangentSpace I x) z hr
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (chart_source_mem_nhds H z) htriv)
  have hprod : ∀ᶠ p : M × M in 𝓝 (z, z),
      p.1 ∈ Metric.ball z (ρ / 4) ∧ p.2 ∈ Metric.ball z (ρ / 4) := by
    rw [nhds_prod_eq]
    have hb : Metric.ball z (ρ / 4) ∈ 𝓝 z := Metric.ball_mem_nhds z (by positivity)
    exact Filter.Eventually.prod_mk hb hb
  refine hprod.mono fun p ⟨ha, hb⟩ ↦ ⟨(hρ_sub (Metric.ball_subset_ball (by linarith) ha)).1,
    (hρ_sub (Metric.ball_subset_ball (by linarith) hb)).1, ?_⟩
  set a := p.1; set b := p.2
  have hdist_ab : dist a b < ρ / 2 := by
    have ha' : dist a z < ρ / 4 := Metric.mem_ball.mp ha
    have hb' : dist b z < ρ / 4 := Metric.mem_ball.mp hb
    calc dist a b ≤ dist a z + dist z b := dist_triangle a z b
      _ < ρ / 2 := by rw [dist_comm z b]; linarith
  set εd : ℝ := min (ρ / 2 - dist a b) (dist a b + 1)
  have hεd : 0 < εd := lt_min (sub_pos.mpr hdist_ab) (by positivity)
  have hr0 : 0 ≤ r := by linarith
  have hle_eps : ∀ ε > (0 : ℝ),
      ‖extChartAt I z a - extChartAt I z b‖ ≤ r * ‖ℓz‖ * (dist a b + ε) := fun ε hε ↦ by
    set δ' : ℝ := min ε εd; have hδ' : 0 < δ' := lt_min hε hεd
    obtain ⟨γ, hγ0, hγ1, hγc, hγlen⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I
        (lt_add_of_le_of_pos (le_refl (dist a b)) hδ')
    have hγmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (chartAt H z).source ∧
        ‖T.symmL ℝ z ∘SL T.continuousLinearMapAt ℝ (γ s)‖ ≤ r := fun s hs ↦ by
      have hed : EDist.edist (γ 0) (γ s) ≤ pathELength I γ 0 1 :=
        (TauCeti.IsRiemannianManifold.edist_le_pathELength
          (hγc.mono (Icc_subset_Icc_right hs.2)) hs.1).trans
            (Manifold.pathELength_mono (le_refl 0) hs.2)
      have hreal : (EDist.edist (γ 0) (γ s)).toReal < ρ / 2 := by
        have := ENNReal.toReal_lt_of_lt_ofReal (hed.trans_lt hγlen)
        linarith [min_le_right ε εd, min_le_left (ρ / 2 - dist a b) (dist a b + 1)]
      have has' : dist (γ 0) (γ s) = (EDist.edist (γ 0) (γ s)).toReal := by
        rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := M) (I := I),
          IsRiemannianManifold.out (I := I)]
      have hzs : dist (γ s) z < ρ := calc
        dist (γ s) z ≤ dist a (γ s) + dist a z := by
          rw [dist_comm a (γ s)]; exact dist_triangle _ _ _
        _ = dist (γ 0) (γ s) + dist a z := by rw [hγ0]
        _ < ρ / 2 + ρ / 4 := add_lt_add (has'.symm ▸ hreal) (Metric.mem_ball.mp ha)
        _ < ρ := by linarith
      exact ⟨(hρ_sub (Metric.mem_ball.mpr hzs)).1, (hρ_sub (Metric.mem_ball.mpr hzs)).2.le⟩
    have hℓ := ContinuousLinearMap.enorm_apply_extChartAt_sub_le_mul_pathELength
      ℓz (zero_le_one' ℝ) hγc hγmem
    have hℓ_eq : ∀ v : E, ℓz v = v := fun v ↦
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self z v
    have hed : ‖extChartAt I z b - extChartAt I z a‖ₑ ≤
        ENNReal.ofReal (r * ‖ℓz‖ * (dist a b + δ')) := by
      have h1 : ‖extChartAt I z b - extChartAt I z a‖ₑ ≤
          ENNReal.ofReal r * ‖ℓz‖ₑ * pathELength I γ 0 1 := by simpa [hγ0, hγ1, hℓ_eq] using hℓ
      calc ‖extChartAt I z b - extChartAt I z a‖ₑ
          ≤ ENNReal.ofReal r * ‖ℓz‖ₑ * pathELength I γ 0 1 := h1
        _ ≤ (ENNReal.ofReal r * ENNReal.ofReal ‖ℓz‖) * ENNReal.ofReal (dist a b + δ') := by
            rw [← ofReal_norm]; exact mul_le_mul' (le_refl _) hγlen.le
        _ = ENNReal.ofReal (r * ‖ℓz‖ * (dist a b + δ')) := by
            rw [← ENNReal.ofReal_mul hr0,
              ← ENNReal.ofReal_mul (mul_nonneg hr0 (ContinuousLinearMap.opNorm_nonneg ℓz))]
    have hR : ‖extChartAt I z a - extChartAt I z b‖ ≤ r * ‖ℓz‖ * (dist a b + δ') := by
      rw [norm_sub_rev,
        ← ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (mul_nonneg hr0 (ContinuousLinearMap.opNorm_nonneg ℓz)) (by positivity)),
        ofReal_norm]
      exact hed
    exact hR.trans (by gcongr; exact min_le_left ε εd)
  have hlim : ‖extChartAt I z a - extChartAt I z b‖ ≤ r * ‖ℓz‖ * dist a b := by
    by_cases hℓ0 : ‖ℓz‖ = 0
    · simpa [hℓ0] using hle_eps 1 one_pos
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcpos : 0 < r * ‖ℓz‖ :=
      mul_pos (by linarith) (lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg ℓz) (Ne.symm hℓ0))
    calc ‖extChartAt I z a - extChartAt I z b‖ ≤ r * ‖ℓz‖ * (dist a b + ε / (r * ‖ℓz‖)) :=
          hle_eps _ (div_pos hε hcpos)
      _ = r * ‖ℓz‖ * dist a b + ε := by field_simp [hcpos.ne']
  rwa [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := M) (I := I),
    ← g.edist_def] at hlim

/-- Uniform local Hölder estimate for `dpDist` with respect to Riemannian distance `g.edist` on a
compact boundaryless manifold: there exist `δ₀ > 0` and `C ≥ 0` such that whenever
`(g.edist x y).toReal < δ₀`, `g.dpDist p x y ≤ C * (g.edist x y).toReal ^ ((p - n) / p)`. -/
private lemma exists_dpDist_le_mul_rpow_of_edist_lt [CompactSpace M] [T3Space M]
    [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p) :
    ∃ δ₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ x y : M, (g.edist x y).toReal < δ₀ →
        ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f →
          (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) ≤ 1 →
          |f x - f y| ≤ C * (g.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p)) ∧
      (∀ x y : M, (g.edist x y).toReal < δ₀ →
        g.dpDist p x y ≤ C * (g.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p)) := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := inferInstance
  set n := Module.finrank ℝ E
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  rcases isEmpty_or_nonempty M with hM_empty | hM_ne
  · refine ⟨1, one_pos, 0, le_rfl, fun x ↦ (hM_empty.false x).elim,
      fun x ↦ (hM_empty.false x).elim⟩
  obtain ⟨x_arb⟩ := hM_ne
  have hloc : ∀ z : M, ∃ η > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f →
        (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) ≤ 1 →
        ∀ a ∈ Metric.ball z η, ∀ b ∈ Metric.ball z η,
          |f a - f b| ≤ K * (g.edist a b).toReal ^ ((p - (n : ℝ)) / p) := fun z ↦ by
    obtain ⟨U, hUo, hzU, K, hK, _, _, _, _, hmor⟩ := exists_nhds_dpDist_holder g hn hp z
    have hnd := norm_extChartAt_sub_le_of_mem_ball g z (by norm_num : (1 : ℝ) < 2)
    rw [nhds_prod_eq] at hnd
    obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hnd
    have hV : s ∩ t ∩ U ∈ 𝓝 z := Filter.inter_mem (Filter.inter_mem hs ht) (hUo.mem_nhds hzU)
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hV
    set Cℓ : ℝ := 2 * ‖Trivialization.continuousLinearMapAt ℝ
      (trivializationAt E (fun x : M ↦ TangentSpace I x) z) z‖
    have hCℓ : 0 ≤ Cℓ := mul_nonneg (by norm_num) (ContinuousLinearMap.opNorm_nonneg _)
    refine ⟨η, hη, K * Cℓ ^ ((p - (n : ℝ)) / p),
      mul_nonneg hK (Real.rpow_nonneg hCℓ _), fun f hf hE a ha b hb ↦ ?_⟩
    have ha' := hη_sub ha; have hb' := hη_sub hb
    calc |f a - f b| ≤ K * ‖extChartAt I z a - extChartAt I z b‖ ^ ((p - (n : ℝ)) / p) :=
          hmor f hf hE a ha'.2 b hb'.2
      _ ≤ K * (Cℓ * (g.edist a b).toReal) ^ ((p - (n : ℝ)) / p) := by
          gcongr; exact (hst (Set.mk_mem_prod ha'.1.1 hb'.1.2)).2.2
      _ = K * Cℓ ^ ((p - (n : ℝ)) / p) * (g.edist a b).toReal ^ ((p - (n : ℝ)) / p) := by
          rw [Real.mul_rpow hCℓ ENNReal.toReal_nonneg, mul_assoc]
  choose η hη K hK hbd using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ Metric.ball z (η z))
    (fun z ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hη x)⟩)
  obtain ⟨δ₀, hδ₀, hleb⟩ := CompactSpace.lebesgue_number_lemma
    (fun z : {z : M // z ∈ t} ↦ Metric.ball z.val (η z.val)) (fun _ ↦ Metric.isOpen_ball) (by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Subtype.exists]
      simpa using ht (Set.mem_univ x))
  have htne : t.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hx := ht (Set.mem_univ x_arb); simp [hemp] at hx
  set C : ℝ := t.sup' htne K
  have hC : 0 ≤ C := let ⟨z, hz⟩ := htne; (hK z).trans (Finset.le_sup' K hz)
  have hpoint : ∀ x y : M, (g.edist x y).toReal < δ₀ →
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f →
        (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) ≤ 1 →
        |f x - f y| ≤ C * (g.edist x y).toReal ^ ((p - (n : ℝ)) / p) := fun x y hxy f hf hE ↦ by
    have hdiam : Metric.diam ({x, y} : Set M) ≤ δ₀ := Metric.diam_le_of_forall_dist_le hδ₀.le
      fun a ha b hb ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp [hδ₀.le]
        · rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := M) (I := I),
            ← g.edist_def]; exact hxy.le
        · rw [dist_comm, TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist
            (M := M) (I := I), ← g.edist_def]; exact hxy.le
        · simp [hδ₀.le]
    obtain ⟨⟨z, hz⟩, hzsub⟩ := hleb {x, y} (Set.insert_nonempty x {y}) hdiam
    exact (hbd z f hf hE x (hzsub (by simp)) y (hzsub (by simp))).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' K hz) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  refine ⟨δ₀, hδ₀, C, hC, hpoint, fun x y hxy ↦ ?_⟩
  rw [dpDist_def]; refine csSup_le ⟨0, zero_mem_dpDist_set g hp0 x y⟩ ?_
  rintro r ⟨f, hf, _, hE, rfl⟩; exact hpoint x y hxy f hf hE

/-- Global boundedness of `dpDist` on a compact, connected, boundaryless manifold (`0 < dim M < p`).
-/
theorem dpDist_bddAbove [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p) (x y : M) :
    BddAbove {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
      Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume ∧
      (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 ∧ r = |f x - f y|} := by
  classical
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := inferInstance
  obtain ⟨δ₀, hδ₀, C, hC, hpt, _⟩ := exists_dpDist_le_mul_rpow_of_edist_lt g hn hp
  set n := Module.finrank ℝ E
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  set B : ℝ := C * δ₀ ^ ((p - (n : ℝ)) / p)
  have hstep : ∀ a b : M, dist a b < δ₀ → ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f →
      (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 → |f a - f b| ≤ B := by
    intro a b hab f hf hE
    have hga : (g.edist a b).toReal < δ₀ := by
      rwa [g.edist_def, ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist]
    exact (hpt a b hga f hf hE).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hga.le
        (div_nonneg (sub_nonneg.mpr hp.le) hp0.le)) hC)
  let S : Set M := {z : M | ∃ Mz : ℝ, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f →
    (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) ≤ 1 → |f x - f z| ≤ Mz}
  have hopenS : IsOpen S := Metric.isOpen_iff.mpr fun z ⟨Mz, hMz⟩ ↦ ⟨δ₀, hδ₀, fun w hw ↦
    ⟨Mz + B, fun f hf hE ↦ (abs_sub_le (f x) (f z) (f w)).trans
      (add_le_add (hMz f hf hE) (hstep z w (Metric.mem_ball'.mp hw) f hf hE))⟩⟩
  have hclosedS : IsClosed S := isOpen_compl_iff.mp <| Metric.isOpen_iff.mpr fun z hz ↦
    ⟨δ₀, hδ₀, fun w hw ⟨Mw, hMw⟩ ↦ hz ⟨Mw + B, fun f hf hE ↦ (abs_sub_le (f x) (f w) (f z)).trans
      (add_le_add (hMw f hf hE)
        (hstep w z (by rw [dist_comm]; exact Metric.mem_ball'.mp hw) f hf hE))⟩⟩
  obtain ⟨My, hMy⟩ := (IsClopen.eq_univ ⟨hclosedS, hopenS⟩ ⟨x, 0, fun _ _ _ ↦ by simp⟩) ▸
    Set.mem_univ y
  exact ⟨My, by rintro r ⟨f, hf, _, hE, rfl⟩; exact hMy f hf hE⟩

/-- Strict positivity of `dpDist` on distinct points of a compact, connected, boundaryless
manifold (`0 < dim M < p`). -/
theorem dpDist_pos_of_ne [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    {x y : M} (hxy : x ≠ y) :
    0 < g.dpDist p x y := by
  classical
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  obtain ⟨ρ, hρtgt, hρsub⟩ :=
    TauCeti.exists_contDiffBump_extChartAt_subset (I := I)
      BoundarylessManifold.isInteriorPoint (isOpen_compl_singleton.mem_nhds hxy)
  obtain ⟨u, hu, _, hutsupp, hu_eq⟩ := TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    (n := (1 : ℕ∞ω)) ((ρ.contDiff (n := 1)).of_le le_rfl) ρ.hasCompactSupport
    (ρ.tsupport_eq.symm ▸ hρtgt)
  have hux : u x = 1 := by
    have h1 := hu_eq (extChartAt I x x) (mem_extChartAt_target x)
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at h1
    rw [h1, ρ.one_of_mem_closedBall (Metric.mem_closedBall_self ρ.rIn_pos.le)]
  have huy : u y = 0 := by
    by_contra hy0; exact (hρsub (ρ.tsupport_eq ▸ hutsupp (subset_tsupport u hy0))) rfl
  set E_u : ℝ := ∫ z, (g.cotangentNorm z (mvfderiv I u z)) ^ p ∂g.volume
  have hE_nonneg : 0 ≤ E_u :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (g.cotangentNorm_nonneg _ _) p
  set c : ℝ := if hE0 : E_u = 0 then 1 else E_u ^ (-(1 / p))
  have hc_pos : 0 < c := by
    by_cases hE0 : E_u = 0
    · simp [c, hE0]
    · simp only [c, hE0, ↓reduceDIte]
      exact Real.rpow_pos_of_pos (lt_of_le_of_ne hE_nonneg (Ne.symm hE0)) _
  let f : M → ℝ := fun z ↦ c * u z
  have hf_cd : ContMDiff I 𝓘(ℝ) 1 f := contMDiff_const.mul hu
  have hf_int : Integrable (fun z ↦ (g.cotangentNorm z (mvfderiv I f z)) ^ p) g.volume :=
    ((g.continuous_cotangentNorm_mvfderiv hf_cd).rpow_const fun _ ↦ Or.inr hp0.le)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfE : (∫ z, (g.cotangentNorm z (mvfderiv I f z)) ^ p ∂g.volume) ≤ 1 := by
    have hmv : ∀ z, mvfderiv I f z = c • mvfderiv I u z := fun z ↦
      ((hu z).mdifferentiableAt one_ne_zero).hasMFDerivAt.const_smul c |>.mfderiv
    simp_rw [hmv, g.cotangentNorm_smul, abs_of_pos hc_pos,
      Real.mul_rpow hc_pos.le (g.cotangentNorm_nonneg _ _), integral_const_mul]
    by_cases hE0 : E_u = 0
    · dsimp only [E_u] at hE0; simp [hE0]
    · have hEp : 0 < E_u := lt_of_le_of_ne hE_nonneg (Ne.symm hE0)
      rw [show c = E_u ^ (-(1 / p)) by simp [c, hE0],
        show (E_u ^ (-(1 / p))) ^ p * E_u = 1 by
          rw [← Real.rpow_mul hEp.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one,
            inv_mul_cancel₀ hEp.ne']]
  have hval : |f x - f y| = c := by
    dsimp only [f]; rw [hux, huy, mul_one, mul_zero, sub_zero, abs_of_pos hc_pos]
  exact hc_pos.trans_le
    ((g.abs_sub_le_dpDist (g.dpDist_bddAbove hn hp x y) hf_cd hf_int hfE).trans_eq' hval)

/-- On a compact, connected, boundaryless `T₃` manifold with `0 < dim M < p`, `g.dpDist p x y = 0`
if and only if `x = y`. -/
@[simp]
theorem dpDist_eq_zero_iff [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p) {x y : M} :
    g.dpDist p x y = 0 ↔ x = y :=
  ⟨fun h ↦ by by_contra hne; exact (g.dpDist_pos_of_ne hn hp hne).ne' h,
    fun h ↦ h ▸ g.dpDist_self p x⟩

/-- Continuity of `(x, y) ↦ g.dpDist p x y` on `M × M` for compact, connected, boundaryless
manifolds (`0 < dim M < p`). -/
theorem continuous_dpDist [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p) :
    Continuous fun q : M × M ↦ g.dpDist p q.1 q.2 := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  obtain ⟨δ₀, hδ₀, C, hC, _, hdp⟩ := exists_dpDist_le_mul_rpow_of_edist_lt g hn hp
  set n := Module.finrank ℝ E; have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hpn : 0 < (p - (n : ℝ)) / p := div_pos (sub_pos.mpr hp) hp0
  have hcont_d : Continuous fun q : M × M ↦ (g.edist q.1 q.2).toReal := continuousOn_univ.mp <|
    g.continuousOn_toReal_edist.mono fun q _ ↦ by
      rw [Set.mem_ofPred_eq, g.edist_def]
      exact (TauCeti.Manifold.riemannianEDist_ne_top I q.1 q.2).lt_top
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set η : ℝ := min δ₀ ((ε / (2 * (C + 1))) ^ (p / (p - (n : ℝ))))
  have hη : 0 < η := lt_min hδ₀ (Real.rpow_pos_of_pos (by positivity) _)
  have h1 : ∀ᶠ x in 𝓝 x₀, (g.edist x₀ x).toReal < η :=
    ((hcont_d.comp (Continuous.prodMk_right x₀)).tendsto x₀).eventually
      (by simpa [g.edist_self] using gt_mem_nhds hη)
  have h2 : ∀ᶠ y in 𝓝 y₀, (g.edist y₀ y).toReal < η :=
    ((hcont_d.comp (Continuous.prodMk_right y₀)).tendsto y₀).eventually
      (by simpa [g.edist_self] using gt_mem_nhds hη)
  refine (by rw [nhds_prod_eq]; exact h1.prod_mk h2 : ∀ᶠ q : M × M in 𝓝 (x₀, y₀),
    (g.edist x₀ q.1).toReal < η ∧ (g.edist y₀ q.2).toReal < η).mono fun q ⟨hq₁, hq₂⟩ ↦ ?_
  have hbd_step : ∀ {a b : M}, (g.edist a b).toReal < η → g.dpDist p a b < ε / 2 :=
    fun {a b} hab ↦ by
    have hrpow : η ^ ((p - (n : ℝ)) / p) ≤ ε / (2 * (C + 1)) := by
      calc η ^ ((p - (n : ℝ)) / p)
          ≤ ((ε / (2 * (C + 1))) ^ (p / (p - (n : ℝ)))) ^ ((p - (n : ℝ)) / p) := by
            gcongr; exact min_le_right _ _
        _ = ε / (2 * (C + 1)) := by
            rw [← Real.rpow_mul (by positivity),
              show p / (p - (n : ℝ)) * ((p - (n : ℝ)) / p) = 1 by
                field_simp [hp0.ne', (sub_pos.mpr hp).ne'], Real.rpow_one]
    calc g.dpDist p a b ≤ C * (g.edist a b).toReal ^ ((p - (n : ℝ)) / p) :=
          hdp a b (hab.trans_le (min_le_left _ _))
      _ < (C + 1) * η ^ ((p - (n : ℝ)) / p) := by
          have := Real.rpow_lt_rpow ENNReal.toReal_nonneg hab hpn
          nlinarith [Real.rpow_pos_of_pos hη ((p - (n : ℝ)) / p)]
      _ ≤ (C + 1) * (ε / (2 * (C + 1))) := by gcongr
      _ = ε / 2 := by
          have hC1 : C + 1 ≠ 0 := by linarith
          calc (C + 1) * (ε / (2 * (C + 1))) = (C + 1) * (ε / 2 / (C + 1)) := by
                rw [div_div, mul_comm (2 : ℝ)]
            _ = ε / 2 := mul_div_cancel₀ (ε / 2) hC1
  have hbd₁ := hbd_step hq₁; have hbd₂ := hbd_step hq₂; rw [Real.dist_eq, abs_lt]
  have htri₁ : g.dpDist p q.1 q.2 ≤ g.dpDist p x₀ q.1 + g.dpDist p x₀ y₀ + g.dpDist p y₀ q.2 := by
    have t1 := g.dpDist_triangle hp0 q.1 x₀ q.2 (g.dpDist_bddAbove hn hp q.1 x₀)
      (g.dpDist_bddAbove hn hp x₀ q.2)
    have t2 := g.dpDist_triangle hp0 x₀ y₀ q.2 (g.dpDist_bddAbove hn hp x₀ y₀)
      (g.dpDist_bddAbove hn hp y₀ q.2)
    rw [g.dpDist_comm p q.1 x₀] at t1; linarith
  have htri₂ : g.dpDist p x₀ y₀ ≤ g.dpDist p x₀ q.1 + g.dpDist p q.1 q.2 + g.dpDist p y₀ q.2 := by
    have t1 := g.dpDist_triangle hp0 x₀ q.1 y₀ (g.dpDist_bddAbove hn hp x₀ q.1)
      (g.dpDist_bddAbove hn hp q.1 y₀)
    have t2 := g.dpDist_triangle hp0 q.1 q.2 y₀ (g.dpDist_bddAbove hn hp q.1 q.2)
      (g.dpDist_bddAbove hn hp q.2 y₀)
    rw [g.dpDist_comm p q.2 y₀] at t2; linarith
  constructor <;> linarith

end DpDistTopology

end Bundle.ContMDiffRiemannianMetric

end

