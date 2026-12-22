module

public import PaperLib.Dynamics.RigidBody.InertiaTensor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Continuous Rigid-Body Inertia, Steiner Parallel-Axis Theorem, and Solid Ball Moments

Domain-agnostic continuous rigid-body mass, center-of-mass, and inertia-tensor theory on
$\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), bridged with particle-system `Dynamics.inertiaTensor`:

1. **Continuous moments on measurable sets**: `Dynamics.setMass`, `Dynamics.setFirstMoment`,
   `Dynamics.setCOM`, `Dynamics.pointInertiaMatrix`, `Dynamics.setInertiaTensorAbout`, and
   `Dynamics.setInertiaTensor`, including symmetry, positive semidefiniteness, translation
   invariance, the continuous Steiner parallel-axis theorem, finite null-disjoint partition
   additivity, and the discrete composite Steiner parallel-axis theorem.
2. **Exact solid ball moments**: `Dynamics.ballMass`, exact mass, center of mass, central
   inertia tensor $\frac{2}{5} M r^2 I_3$, and off-center inertia tensor on open and closed balls,
   reusing `TauCeti.Probability.uniformBallMeasure`, `TauCeti.covMatrix`, and Mathlib's
   3-dimensional ball volume.
3. **Nontrivial witnesses**: `Dynamics.witness_unitBall_inertia` and
   `Dynamics.witness_offCenterBall_steiner`.

## Main declarations

- **Continuous moments & Steiner**: `Dynamics.setMass`, `Dynamics.setMass_def`,
  `Dynamics.setMass_empty`, `Dynamics.setMass_nonneg`, `Dynamics.setMass_iUnion`,
  `Dynamics.setFirstMoment`, `Dynamics.setFirstMoment_def`, `Dynamics.setFirstMoment_empty`,
  `Dynamics.setFirstMoment_apply`, `Dynamics.setFirstMoment_iUnion`, `Dynamics.setCOM`,
  `Dynamics.setCOM_def`, `Dynamics.setMass_smul_setCOM`,
  `Dynamics.setCOM_eq_inv_mass_smul_firstMoment`, `Dynamics.pointInertiaMatrix`,
  `Dynamics.pointInertiaMatrix_def`, `Dynamics.pointInertiaMatrix_apply`,
  `Dynamics.pointInertiaMatrix_eq_inertiaTensor`, `Dynamics.pointInertiaMatrix_zero_mass`,
  `Dynamics.pointInertiaMatrix_zero_pos`, `Dynamics.pointInertiaMatrix_transpose`,
  `Dynamics.pointInertiaMatrix_posSemidef`, `Dynamics.setInertiaTensorAbout`,
  `Dynamics.setInertiaTensorAbout_def`, `Dynamics.setInertiaTensorAbout_apply`,
  `Dynamics.setInertiaTensor`, `Dynamics.setInertiaTensor_def`, `Dynamics.setInertiaTensor_apply`,
  `Dynamics.setInertiaTensorAbout_empty`, `Dynamics.setInertiaTensor_empty`,
  `Dynamics.setInertiaTensorAbout_transpose`, `Dynamics.isSymm_setInertiaTensorAbout`,
  `Dynamics.isHermitian_setInertiaTensorAbout`, `Dynamics.setInertiaTensor_transpose`,
  `Dynamics.isHermitian_setInertiaTensor`, `Dynamics.dotProduct_setInertiaTensorAbout_mulVec`,
  `Dynamics.setInertiaTensorAbout_posSemidef`,
  `Dynamics.setInertiaTensorAbout_posSemidef_of_isBounded`, `Dynamics.setInertiaTensor_image_sub`,
  `Dynamics.setInertiaTensorAbout_steiner`, `Dynamics.setInertiaTensor_steiner`,
  `Dynamics.setInertiaTensorAbout_iUnion`, `Dynamics.setInertiaTensor_iUnion`,
  `Dynamics.composite_steiner_identity`, `Dynamics.composite_steiner`.
- **Solid ball moments**: `Dynamics.ballMass`, `Dynamics.ballMass_def`, `Dynamics.setMass_ball`,
  `Dynamics.setMass_closedBall`, `Dynamics.setCOM_ball`, `Dynamics.setCOM_closedBall`,
  `Dynamics.setInertiaTensorAbout_ball_center`,
  `Dynamics.setInertiaTensorAbout_closedBall_center`, `Dynamics.setInertiaTensor_ball`,
  `Dynamics.setInertiaTensor_closedBall`.
- **Witnesses**: `Dynamics.witness_unitBall_inertia`, `Dynamics.witness_offCenterBall_steiner`.

## References

* Igor Ostanin, Vasileios Angelidakis, Timo Plath, Sahar Pourandi, Anthony Thornton, et al.,
  *Rigid Clumps in the MercuryDPM Particle Dynamics Code*, arXiv:2310.05027 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Dynamics

open MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace

/-! ### Continuous rigid-body moments and Steiner parallel-axis theorem -/

section ContinuousMoments

/-- Mass of a region `S` in $\mathbb{R}^3$ with uniform density `ρ`:
`setMass ρ S = ρ * volume.real S`. -/
def setMass (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ρ * MeasureTheory.volume.real S

/-- Definitional expansion of `Dynamics.setMass`. -/
theorem setMass_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    setMass ρ S = ρ * MeasureTheory.volume.real S :=
  rfl

/-- The mass of the empty set is zero. -/
@[simp]
theorem setMass_empty (ρ : ℝ) : setMass ρ ∅ = 0 := by
  simp [setMass_def]

/-- Nonnegative density produces nonnegative set mass. -/
theorem setMass_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ setMass ρ S :=
  mul_nonneg hρ measureReal_nonneg

/-- Finite additivity of `Dynamics.setMass` over pairwise null-disjoint measurable sets of finite
volume. -/
theorem setMass_iUnion {ι : Type*} [Fintype ι] (ρ : ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin 3))) (hmeas : ∀ i, MeasurableSet (S i))
    (hfin : ∀ i, MeasureTheory.volume (S i) ≠ ⊤)
    (hdisj : ∀ i j, i ≠ j → MeasureTheory.volume (S i ∩ S j) = 0) :
    setMass ρ (⋃ i, S i) = ∑ i : ι, setMass ρ (S i) := by
  have hpair : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun (AEDisjoint MeasureTheory.volume) S) :=
    fun i _ j _ hij ↦ hdisj i j hij
  have hvol : MeasureTheory.volume.real (⋃ i, S i) =
      ∑ i : ι, MeasureTheory.volume.real (S i) := by
    rw [← Set.biUnion_univ]
    simpa [Finset.coe_univ] using
      measureReal_biUnion_finset₀ hpair (fun i _ ↦ (hmeas i).nullMeasurableSet)
        (fun i _ ↦ hfin i)
  simp only [setMass_def, hvol, Finset.mul_sum]

/-- First moment vector $\rho \int_S x\,dx$ of a region `S` in $\mathbb{R}^3$. -/
def setFirstMoment (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) :=
  ρ • ∫ x in S, x

/-- Definitional expansion of `Dynamics.setFirstMoment`. -/
theorem setFirstMoment_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    setFirstMoment ρ S = ρ • ∫ x in S, x :=
  rfl

/-- The first moment of the empty set is zero. -/
@[simp]
theorem setFirstMoment_empty (ρ : ℝ) : setFirstMoment ρ ∅ = 0 := by
  simp [setFirstMoment_def]

/-- Coordinate `a` of `Dynamics.setFirstMoment ρ S` when `id` is integrable on `S`. -/
theorem setFirstMoment_apply {ρ : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hInt : IntegrableOn id S) (a : Fin 3) :
    setFirstMoment ρ S a = ρ * ∫ x in S, x a := by
  have hproj := (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).integral_comp_comm hInt
  rw [setFirstMoment_def, PiLp.smul_apply, smul_eq_mul]
  simpa using congrArg (ρ * ·) hproj.symm

/-- Finite additivity of `Dynamics.setFirstMoment` over pairwise null-disjoint measurable sets. -/
theorem setFirstMoment_iUnion {ι : Type*} [Fintype ι] (ρ : ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin 3))) (hmeas : ∀ i, MeasurableSet (S i))
    (hdisj : ∀ i j, i ≠ j → MeasureTheory.volume (S i ∩ S j) = 0)
    (hInt : ∀ i, IntegrableOn id (S i)) :
    setFirstMoment ρ (⋃ i, S i) = ∑ i : ι, setFirstMoment ρ (S i) := by
  have hpair : Pairwise (Function.onFun (AEDisjoint MeasureTheory.volume) S) :=
    fun i j hij ↦ hdisj i j hij
  have hIntU : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x) (⋃ i, S i) :=
    MeasureTheory.integrableOn_finite_iUnion.mpr hInt
  rw [setFirstMoment_def, integral_iUnion_ae (fun i ↦ (hmeas i).nullMeasurableSet) hpair hIntU,
    tsum_fintype, Finset.smul_sum]
  rfl

/-- Center of mass `(volume.real S)⁻¹ • ∫ x in S, x` of a region `S` in $\mathbb{R}^3$. -/
def setCOM (S : Set (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) :=
  (MeasureTheory.volume.real S)⁻¹ • ∫ x in S, x

/-- Definitional expansion of `Dynamics.setCOM`. -/
theorem setCOM_def (S : Set (EuclideanSpace ℝ (Fin 3))) :
    setCOM S = (MeasureTheory.volume.real S)⁻¹ • ∫ x in S, x :=
  rfl

/-- Scaling the center of mass by the set mass recovers the first moment when
`volume.real S ≠ 0`. -/
theorem setMass_smul_setCOM (ρ : ℝ) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : MeasureTheory.volume.real S ≠ 0) :
    setMass ρ S • setCOM S = setFirstMoment ρ S := by
  rw [setMass_def, setCOM_def, setFirstMoment_def, smul_smul, mul_assoc, mul_inv_cancel₀ hV,
    mul_one]

/-- The center of mass equals `(setMass ρ S)⁻¹ • setFirstMoment ρ S` when `ρ ≠ 0` and
`volume.real S ≠ 0`. -/
theorem setCOM_eq_inv_mass_smul_firstMoment {ρ : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hρ : ρ ≠ 0) (hV : MeasureTheory.volume.real S ≠ 0) :
    setCOM S = (setMass ρ S)⁻¹ • setFirstMoment ρ S := by
  have hm : setMass ρ S ≠ 0 := mul_ne_zero hρ hV
  rw [← setMass_smul_setCOM ρ hV, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- Point-mass inertia matrix $m \bigl((q \cdot q) I_3 - q q^\mathsf{T}\bigr)$. -/
def pointInertiaMatrix (m : ℝ) (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  m • ((q ⬝ᵥ q) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec q q)

/-- Definitional expansion of `Dynamics.pointInertiaMatrix`. -/
theorem pointInertiaMatrix_def (m : ℝ) (q : Fin 3 → ℝ) :
    pointInertiaMatrix m q =
      m • ((q ⬝ᵥ q) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec q q) :=
  rfl

/-- Entry `(a, b)` of `Dynamics.pointInertiaMatrix m q`. -/
@[simp, grind =]
theorem pointInertiaMatrix_apply (m : ℝ) (q : Fin 3 → ℝ) (a b : Fin 3) :
    pointInertiaMatrix m q a b = m * ((if a = b then q ⬝ᵥ q else 0) - q a * q b) := by
  simp only [pointInertiaMatrix_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `Dynamics.pointInertiaMatrix m q` coincides with the one-particle `Dynamics.inertiaTensor`. -/
theorem pointInertiaMatrix_eq_inertiaTensor (m : ℝ) (q : Fin 3 → ℝ) :
    pointInertiaMatrix m q = inertiaTensor (fun _ : Fin 1 ↦ m) ![q] := by
  ext a b
  simp

/-- A point inertia matrix with zero mass vanishes. -/
@[simp]
theorem pointInertiaMatrix_zero_mass (q : Fin 3 → ℝ) : pointInertiaMatrix 0 q = 0 := by
  ext a b
  simp

/-- A point inertia matrix at the origin vanishes. -/
@[simp]
theorem pointInertiaMatrix_zero_pos (m : ℝ) : pointInertiaMatrix m 0 = 0 := by
  ext a b
  simp

/-- `Dynamics.pointInertiaMatrix` is symmetric. -/
@[simp]
theorem pointInertiaMatrix_transpose (m : ℝ) (q : Fin 3 → ℝ) :
    (pointInertiaMatrix m q)ᵀ = pointInertiaMatrix m q := by
  rw [pointInertiaMatrix_eq_inertiaTensor, inertiaTensor_transpose]

/-- For nonnegative mass `m`, `Dynamics.pointInertiaMatrix m q` is positive semidefinite. -/
theorem pointInertiaMatrix_posSemidef {m : ℝ} (hm : 0 ≤ m) (q : Fin 3 → ℝ) :
    (pointInertiaMatrix m q).PosSemidef := by
  rw [pointInertiaMatrix_eq_inertiaTensor]
  exact inertiaTensor_posSemidef (fun _ ↦ hm) ![q]

/-- Continuous inertia tensor of region `S` with density `ρ` about basepoint `c`:
$$I(\rho, S, c)_{ab} = \rho \int_S \bigl(\delta_{ab} \|x - c\|^2 -
  (x_a - c_a)(x_b - c_b)\bigr)\,dx.$$ -/
def setInertiaTensorAbout (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    ρ * ∫ x in S, (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b)

/-- Definitional expansion of `Dynamics.setInertiaTensorAbout`. -/
theorem setInertiaTensorAbout_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) :
    setInertiaTensorAbout ρ S c = Matrix.of fun a b ↦
      ρ * ∫ x in S, (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b) :=
  rfl

/-- Entry `(a, b)` of `Dynamics.setInertiaTensorAbout ρ S c`. -/
@[simp, grind =]
theorem setInertiaTensorAbout_apply (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    setInertiaTensorAbout ρ S c a b =
      ρ * ∫ x in S, (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b) :=
  rfl

/-- Continuous inertia tensor of region `S` with density `ρ` about the origin. -/
def setInertiaTensor (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  setInertiaTensorAbout ρ S 0

/-- Definitional expansion of `Dynamics.setInertiaTensor`. -/
theorem setInertiaTensor_def (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    setInertiaTensor ρ S = setInertiaTensorAbout ρ S 0 :=
  rfl

/-- Entry `(a, b)` of `Dynamics.setInertiaTensor ρ S`. -/
@[simp, grind =]
theorem setInertiaTensor_apply (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) (a b : Fin 3) :
    setInertiaTensor ρ S a b =
      ρ * ∫ x in S, (if a = b then ‖x‖ ^ 2 else 0) - x a * x b := by
  simp [setInertiaTensor_def]

/-- The inertia tensor of the empty set vanishes. -/
@[simp]
theorem setInertiaTensorAbout_empty (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    setInertiaTensorAbout ρ ∅ c = 0 := by
  ext a b
  simp

/-- The origin inertia tensor of the empty set vanishes. -/
@[simp]
theorem setInertiaTensor_empty (ρ : ℝ) : setInertiaTensor ρ ∅ = 0 := by
  simp [setInertiaTensor_def]

/-- `Dynamics.setInertiaTensorAbout` is symmetric. -/
@[simp]
theorem setInertiaTensorAbout_transpose (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (setInertiaTensorAbout ρ S c)ᵀ = setInertiaTensorAbout ρ S c := by
  ext a b
  simp only [Matrix.transpose_apply, setInertiaTensorAbout_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hab : a = b
  · subst hab; ring
  · simp [hab, Ne.symm hab, mul_comm]

/-- `Dynamics.setInertiaTensorAbout ρ S c` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_setInertiaTensorAbout (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (setInertiaTensorAbout ρ S c).IsSymm :=
  setInertiaTensorAbout_transpose ρ S c

/-- `Dynamics.setInertiaTensorAbout ρ S c` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_setInertiaTensorAbout (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (setInertiaTensorAbout ρ S c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_setInertiaTensorAbout ρ S c)

/-- `Dynamics.setInertiaTensor ρ S` is symmetric. -/
@[simp]
theorem setInertiaTensor_transpose (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (setInertiaTensor ρ S)ᵀ = setInertiaTensor ρ S :=
  setInertiaTensorAbout_transpose ρ S 0

/-- `Dynamics.setInertiaTensor ρ S` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_setInertiaTensor (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (setInertiaTensor ρ S).IsHermitian :=
  isHermitian_setInertiaTensorAbout ρ S 0

private lemma integrableOn_coord_mul_of_norm_sq {S : Set (EuclideanSpace ℝ (Fin 3))}
    {c : EuclideanSpace ℝ (Fin 3)} (hInt : IntegrableOn (fun x ↦ ‖x - c‖ ^ 2) S)
    (a b : Fin 3) :
    IntegrableOn (fun x ↦ (x a - c a) * (x b - c b)) S := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x a - c a) * (x b - c b))
      (MeasureTheory.volume.restrict S) :=
    (((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.sub
      continuous_const).mul
      ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.sub
        continuous_const)).aestronglyMeasurable
  refine hInt.mono' hmeas (.of_forall fun x ↦ ?_)
  have ha : |x a - c a| ≤ ‖x - c‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) a
  have hb : |x b - c b| ≤ ‖x - c‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) b
  calc
    ‖(x a - c a) * (x b - c b)‖ = |x a - c a| * |x b - c b| := by
      rw [Real.norm_eq_abs, abs_mul]
    _ ≤ ‖x - c‖ * ‖x - c‖ := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    _ = ‖x - c‖ ^ 2 := (sq _).symm

private lemma integrableOn_inertia_entry {S : Set (EuclideanSpace ℝ (Fin 3))}
    {c : EuclideanSpace ℝ (Fin 3)} (hInt : IntegrableOn (fun x ↦ ‖x - c‖ ^ 2) S)
    (a b : Fin 3) :
    IntegrableOn (fun x ↦ (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b)) S := by
  have hdiag : IntegrableOn (fun x ↦ if a = b then ‖x - c‖ ^ 2 else 0) S := by
    by_cases hab : a = b
    · simpa [hab] using hInt
    · simp [hab]
  exact hdiag.sub (integrableOn_coord_mul_of_norm_sq hInt a b)

private lemma integrableOn_norm_sub_sq_of_norm_sq {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : MeasureTheory.volume S ≠ ⊤) (hInt : IntegrableOn (fun x ↦ ‖x‖ ^ 2) S)
    (c : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun x ↦ ‖x - c‖ ^ 2) S := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict S) := ⟨by simpa using hfin.lt_top⟩
  have hbound : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * ‖x‖ ^ 2 + 2 * ‖c‖ ^ 2) S :=
    (hInt.const_mul 2).add (integrableOn_const hfin)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - c‖ ^ 2)
      (MeasureTheory.volume.restrict S) :=
    ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
  refine hbound.mono' hmeas (.of_forall fun x ↦ ?_)
  have hsq : ‖x - c‖ ^ 2 ≤ (‖x‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x c) 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖x‖ - ‖c‖)]

private lemma integrableOn_id_of_norm_sq {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : MeasureTheory.volume S ≠ ⊤) (hInt : IntegrableOn (fun x ↦ ‖x‖ ^ 2) S) :
    IntegrableOn id S := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict S) := ⟨by simpa using hfin.lt_top⟩
  have hbound : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖x‖ ^ 2) S :=
    (integrableOn_const hfin).add hInt
  refine hbound.mono' aestronglyMeasurable_id (.of_forall fun x ↦ ?_)
  dsimp only [id_eq]
  nlinarith [sq_nonneg (‖x‖ - 1)]

private lemma integrableOn_norm_sq_of_isBounded {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : Bornology.IsBounded S) :
    IntegrableOn (fun x ↦ ‖x‖ ^ 2) S := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  exact ((continuous_norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set hR

/-- Quadratic form of `Dynamics.setInertiaTensorAbout`:
$\Omega \cdot I(\rho, S, c)\Omega = \rho \int_S \|\Omega \times (x - c)\|^2\,dx$. -/
theorem dotProduct_setInertiaTensorAbout_mulVec {ρ : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {c : EuclideanSpace ℝ (Fin 3)} (hInt : IntegrableOn (fun x ↦ ‖x - c‖ ^ 2) S)
    (Ω : Fin 3 → ℝ) :
    Ω ⬝ᵥ (setInertiaTensorAbout ρ S c *ᵥ Ω) =
      ρ * ∫ x in S, (Ω ⨯₃ (x - c).ofLp) ⬝ᵥ (Ω ⨯₃ (x - c).ofLp) := by
  have hint_ab : ∀ a b : Fin 3,
      IntegrableOn (fun x ↦ Ω a * (((if a = b then ‖x - c‖ ^ 2 else 0) -
        (x a - c a) * (x b - c b)) * Ω b)) S :=
    fun a b ↦ ((integrableOn_inertia_entry hInt a b).mul_const _).const_mul _
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∑ a : Fin 3, ∑ b : Fin 3, Ω a * (((if a = b then ‖x - c‖ ^ 2 else 0) -
        (x a - c a) * (x b - c b)) * Ω b)) =
        (Ω ⨯₃ (x - c).ofLp) ⬝ᵥ (Ω ⨯₃ (x - c).ofLp) := by
    intro x
    have h1 := dotProduct_inertiaTensor_mulVec (fun _ : Fin 1 ↦ (1 : ℝ)) ![((x - c).ofLp)] Ω
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
      one_mul, Finset.sum_singleton, ← pointInertiaMatrix_eq_inertiaTensor] at h1
    rw [← h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, pointInertiaMatrix_apply, one_mul,
      PiLp.sub_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hnorm : (∑ i : Fin 3, (x i - c i) * (x i - c i)) = ‖x - c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [sq]
    rw [hnorm]
  have hinner : ∀ a : Fin 3,
      (∑ b : Fin 3, ∫ x in S, Ω a * (((if a = b then ‖x - c‖ ^ 2 else 0) -
        (x a - c a) * (x b - c b)) * Ω b)) =
      ∫ x in S, ∑ b : Fin 3, Ω a * (((if a = b then ‖x - c‖ ^ 2 else 0) -
        (x a - c a) * (x b - c b)) * Ω b) :=
    fun a ↦ (integral_finsetSum _ fun b _ ↦ hint_ab a b).symm
  calc
    Ω ⬝ᵥ (setInertiaTensorAbout ρ S c *ᵥ Ω)
      = ∑ a : Fin 3, ∑ b : Fin 3, Ω a * (setInertiaTensorAbout ρ S c a b * Ω b) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ρ * ∑ a : Fin 3, ∑ b : Fin 3,
          ∫ x in S, Ω a * (((if a = b then ‖x - c‖ ^ 2 else 0) -
            (x a - c a) * (x b - c b)) * Ω b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [setInertiaTensorAbout_apply]
          calc
            Ω a * ((ρ * ∫ x in S, (if a = b then ‖x - c‖ ^ 2 else 0) -
                (x a - c a) * (x b - c b)) * Ω b)
              = ρ * (Ω a * ((∫ x in S, (if a = b then ‖x - c‖ ^ 2 else 0) -
                  (x a - c a) * (x b - c b)) * Ω b)) := by ring
            _ = ρ * ∫ x in S, Ω a * (((if a = b then ‖x - c‖ ^ 2 else 0) -
                  (x a - c a) * (x b - c b)) * Ω b) := by
                rw [← integral_mul_const, ← integral_const_mul]
    _ = ρ * ∫ x in S, ∑ a : Fin 3, ∑ b : Fin 3, Ω a * (((if a = b then ‖x - c‖ ^ 2 else 0) -
          (x a - c a) * (x b - c b)) * Ω b) := by
          congr 1
          simp_rw [hinner]
          exact (integral_finsetSum _ fun a _ ↦
            integrable_finsetSum _ fun b _ ↦ hint_ab a b).symm
    _ = ρ * ∫ x in S, (Ω ⨯₃ (x - c).ofLp) ⬝ᵥ (Ω ⨯₃ (x - c).ofLp) := by
          congr 1
          exact integral_congr_ae (.of_forall hpt)

/-- For nonnegative density `ρ` and square-integrable `x ↦ ‖x - c‖ ^ 2` on `S`,
`Dynamics.setInertiaTensorAbout ρ S c` is positive semidefinite. -/
theorem setInertiaTensorAbout_posSemidef {ρ : ℝ} (hρ : 0 ≤ ρ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 3)}
    (hInt : IntegrableOn (fun x ↦ ‖x - c‖ ^ 2) S) :
    (setInertiaTensorAbout ρ S c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_setInertiaTensorAbout ρ S c)
    fun Ω ↦ ?_
  simp only [star_trivial, dotProduct_setInertiaTensorAbout_mulVec hInt Ω]
  exact mul_nonneg hρ (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- For nonnegative density `ρ` and bounded `S`, `Dynamics.setInertiaTensorAbout ρ S c` is
positive semidefinite. -/
theorem setInertiaTensorAbout_posSemidef_of_isBounded {ρ : ℝ} (hρ : 0 ≤ ρ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin 3)) :
    (setInertiaTensorAbout ρ S c).PosSemidef :=
  setInertiaTensorAbout_posSemidef hρ
    (integrableOn_norm_sub_sq_of_norm_sq hS.measure_lt_top.ne (integrableOn_norm_sq_of_isBounded hS)
      c)

/-- Translation identity: the inertia tensor of `S` shifted by `-c` about the origin equals the
inertia tensor of `S` about `c`. -/
theorem setInertiaTensor_image_sub (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) :
    setInertiaTensor ρ ((fun x ↦ x - c) '' S) = setInertiaTensorAbout ρ S c := by
  have himg : (fun x ↦ x - c) '' S = (fun x ↦ x + (-c)) '' S := by
    ext y
    simp [sub_eq_add_neg]
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + (-c)) :=
    (Homeomorph.addRight (-c)).measurableEmbedding
  ext a b
  rw [setInertiaTensor_apply, setInertiaTensorAbout_apply, himg,
    (measurePreserving_add_right MeasureTheory.volume (-c)).setIntegral_image_emb hemb _ S]
  simp [← sub_eq_add_neg]

/-- **Continuous Steiner parallel-axis theorem**: for finite-volume `S` with
`volume.real S ≠ 0` and square-integrable `x ↦ ‖x‖ ^ 2` on `S`, the inertia tensor about `c`
decomposes into the centroidal inertia tensor plus the point-mass shift
`pointInertiaMatrix (setMass ρ S) (setCOM S - c).ofLp`. -/
theorem setInertiaTensorAbout_steiner (ρ : ℝ) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : MeasureTheory.volume S ≠ ⊤) (hInt : IntegrableOn (fun x ↦ ‖x‖ ^ 2) S)
    (hV : MeasureTheory.volume.real S ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) :
    setInertiaTensorAbout ρ S c =
      setInertiaTensorAbout ρ S (setCOM S) +
        pointInertiaMatrix (setMass ρ S) (setCOM S - c).ofLp := by
  set m₀ := setCOM S
  set u := m₀ - c
  have hInt_id : IntegrableOn (fun x ↦ x) S := integrableOn_id_of_norm_sq hfin hInt
  have hInt_m₀ : IntegrableOn (fun x ↦ ‖x - m₀‖ ^ 2) S :=
    integrableOn_norm_sub_sq_of_norm_sq hfin hInt m₀
  have hInt_sub : IntegrableOn (fun x ↦ x - m₀) S := hInt_id.sub (integrableOn_const hfin)
  have hzero_vec : ∫ x in S, (x - m₀) = 0 := by
    rw [integral_sub hInt_id (integrableOn_const hfin), setIntegral_const]
    dsimp only [m₀]
    rw [setCOM_def, smul_smul, mul_inv_cancel₀ hV, one_smul, sub_self]
  have hzero_coord : ∀ k : Fin 3, ∫ x in S, (x k - m₀ k) = 0 := fun k ↦ by
    have h := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).integral_comp_comm
      hInt_sub
    simpa [hzero_vec] using h
  have hzero_inner : ∫ x in S, ⟪x - m₀, u⟫ = 0 := by
    rw [← integral_congr_ae (.of_forall fun x ↦ real_inner_comm (x - m₀) u)]
    have hclm := (innerSL ℝ u).integral_comp_comm hInt_sub
    simpa [innerSL_apply_apply, hzero_vec] using hclm
  have hInt_coord : ∀ k : Fin 3, IntegrableOn (fun x ↦ x k - m₀ k) S := fun k ↦
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).integrable_comp hInt_sub
  have hInt_inner : IntegrableOn (fun x ↦ ⟪x - m₀, u⟫) S :=
    ((innerSL ℝ u).integrable_comp hInt_sub).congr
      (.of_forall fun _ ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])
  ext a b
  rw [Matrix.add_apply, setInertiaTensorAbout_apply, setInertiaTensorAbout_apply,
    pointInertiaMatrix_apply]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      ((if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b)) =
        ((if a = b then ‖x - m₀‖ ^ 2 else 0) - (x a - m₀ a) * (x b - m₀ b)) +
          ((if a = b then 2 * ⟪x - m₀, u⟫ else 0) - (x a - m₀ a) * u b - u a * (x b - m₀ b)) +
          ((if a = b then u.ofLp ⬝ᵥ u.ofLp else 0) - u a * u b) := by
    intro x
    have hxc : x - c = (x - m₀) + u := by simp [u]
    have hnorm : ‖x - c‖ ^ 2 = ‖x - m₀‖ ^ 2 + 2 * ⟪x - m₀, u⟫ + ‖u‖ ^ 2 := by
      rw [hxc, norm_add_sq_real]
    have hu_norm : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    have hxa : x a - c a = (x a - m₀ a) + u a := by simp [u]
    have hxb : x b - c b = (x b - m₀ b) + u b := by simp [u]
    rw [hnorm, hu_norm, hxa, hxb]
    split_ifs <;> ring
  have hint₁ : IntegrableOn
      (fun x ↦ (if a = b then ‖x - m₀‖ ^ 2 else 0) - (x a - m₀ a) * (x b - m₀ b)) S :=
    integrableOn_inertia_entry hInt_m₀ a b
  have hint₁_diag : IntegrableOn (fun x ↦ if a = b then 2 * ⟪x - m₀, u⟫ else 0) S := by
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact hInt_inner.const_mul 2
    · simp [hab]
  have hint₂ : IntegrableOn
      (fun x ↦ (if a = b then 2 * ⟪x - m₀, u⟫ else 0) - (x a - m₀ a) * u b - u a * (x b - m₀ b))
      S :=
    (hint₁_diag.sub ((hInt_coord a).mul_const _)).sub ((hInt_coord b).const_mul _)
  have hint₃ : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (if a = b then u.ofLp ⬝ᵥ u.ofLp else 0) - u a * u b)
      S :=
    integrableOn_const hfin
  have hcross : ∫ x in S,
      ((if a = b then 2 * ⟪x - m₀, u⟫ else 0) - (x a - m₀ a) * u b - u a * (x b - m₀ b)) = 0 := by
    rw [integral_sub
        (f := fun x ↦ (if a = b then 2 * ⟪x - m₀, u⟫ else 0) - (x a - m₀ a) * u b)
        (g := fun x ↦ u a * (x b - m₀ b))
        (hint₁_diag.sub ((hInt_coord a).mul_const _)) ((hInt_coord b).const_mul _),
      integral_sub (f := fun x ↦ if a = b then 2 * ⟪x - m₀, u⟫ else 0)
        (g := fun x ↦ (x a - m₀ a) * u b) hint₁_diag ((hInt_coord a).mul_const _),
      integral_const_mul, hzero_coord b, mul_zero,
      integral_mul_const, hzero_coord a, zero_mul, sub_zero, sub_zero]
    by_cases hab : a = b
    · simp [hab, integral_const_mul, hzero_inner]
    · simp [hab]
  rw [integral_congr_ae (.of_forall hpt),
    integral_add
      (f := fun x ↦ ((if a = b then ‖x - m₀‖ ^ 2 else 0) - (x a - m₀ a) * (x b - m₀ b)) +
        ((if a = b then 2 * ⟪x - m₀, u⟫ else 0) - (x a - m₀ a) * u b - u a * (x b - m₀ b)))
      (g := fun _ ↦ (if a = b then u.ofLp ⬝ᵥ u.ofLp else 0) - u a * u b)
      (hint₁.add hint₂) hint₃,
    integral_add
      (f := fun x ↦ (if a = b then ‖x - m₀‖ ^ 2 else 0) - (x a - m₀ a) * (x b - m₀ b))
      (g := fun x ↦ (if a = b then 2 * ⟪x - m₀, u⟫ else 0) - (x a - m₀ a) * u b -
        u a * (x b - m₀ b))
      hint₁ hint₂,
    hcross, add_zero, setIntegral_const, smul_eq_mul, setMass_def]
  dsimp only [u, m₀]
  ring

/-- Origin corollary of the continuous Steiner parallel-axis theorem. -/
theorem setInertiaTensor_steiner (ρ : ℝ) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : MeasureTheory.volume S ≠ ⊤) (hInt : IntegrableOn (fun x ↦ ‖x‖ ^ 2) S)
    (hV : MeasureTheory.volume.real S ≠ 0) :
    setInertiaTensor ρ S =
      setInertiaTensorAbout ρ S (setCOM S) + pointInertiaMatrix (setMass ρ S) (setCOM S).ofLp := by
  simpa [setInertiaTensor_def] using setInertiaTensorAbout_steiner ρ hfin hInt hV 0

/-- Finite additivity of `Dynamics.setInertiaTensorAbout` over pairwise null-disjoint measurable
sets. -/
theorem setInertiaTensorAbout_iUnion {ι : Type*} [Fintype ι] (ρ : ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin 3))) (c : EuclideanSpace ℝ (Fin 3))
    (hmeas : ∀ i, MeasurableSet (S i))
    (hdisj : ∀ i j, i ≠ j → MeasureTheory.volume (S i ∩ S j) = 0)
    (hInt : ∀ i, IntegrableOn (fun x ↦ ‖x - c‖ ^ 2) (S i)) :
    setInertiaTensorAbout ρ (⋃ i, S i) c = ∑ i : ι, setInertiaTensorAbout ρ (S i) c := by
  have hpair : Pairwise (Function.onFun (AEDisjoint MeasureTheory.volume) S) :=
    fun i j hij ↦ hdisj i j hij
  ext a b
  have hInt_ab : ∀ i, IntegrableOn
      (fun x ↦ (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b)) (S i) :=
    fun i ↦ integrableOn_inertia_entry (hInt i) a b
  have hIntU : IntegrableOn
      (fun x ↦ (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b)) (⋃ i, S i) :=
    MeasureTheory.integrableOn_finite_iUnion.mpr hInt_ab
  simp only [Matrix.sum_apply, setInertiaTensorAbout_apply]
  rw [integral_iUnion_ae (fun i ↦ (hmeas i).nullMeasurableSet) hpair hIntU, tsum_fintype,
    Finset.mul_sum]

/-- Finite additivity of `Dynamics.setInertiaTensor` over pairwise null-disjoint measurable
sets. -/
theorem setInertiaTensor_iUnion {ι : Type*} [Fintype ι] (ρ : ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin 3))) (hmeas : ∀ i, MeasurableSet (S i))
    (hdisj : ∀ i j, i ≠ j → MeasureTheory.volume (S i ∩ S j) = 0)
    (hInt : ∀ i, IntegrableOn (fun x ↦ ‖x‖ ^ 2) (S i)) :
    setInertiaTensor ρ (⋃ i, S i) = ∑ i : ι, setInertiaTensor ρ (S i) := by
  simpa [setInertiaTensor_def] using setInertiaTensorAbout_iUnion ρ S 0 hmeas hdisj (by simpa)

/-- **Discrete composite Steiner parallel-axis identity**: if `c_tot` balances the first moments
`∑ i, m i • (c i - c_tot) = 0`, then shifting local inertia tensors `I_local i` from centers `c i`
to any basepoint `q` decomposes into the composite tensor about `c_tot` plus the point-mass shift
for total mass `∑ i, m i`. -/
theorem composite_steiner_identity {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (c : ι → Fin 3 → ℝ) (I_local : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (c_tot q : Fin 3 → ℝ) (hbal : ∑ i : ι, m i • (c i - c_tot) = 0) :
    ∑ i : ι, (I_local i + pointInertiaMatrix (m i) (c i - q)) =
      (∑ i : ι, (I_local i + pointInertiaMatrix (m i) (c i - c_tot))) +
        pointInertiaMatrix (∑ i : ι, m i) (c_tot - q) := by
  have hbal_k : ∀ k : Fin 3, ∑ i : ι, m i * (c i k - c_tot k) = 0 := fun k ↦ by
    simpa [Finset.sum_apply] using congrFun hbal k
  set w := c_tot - q
  have hdot_sum : ∑ i : ι, m i * ((c i - c_tot) ⬝ᵥ w) = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, mul_add, Finset.sum_add_distrib, ← mul_assoc,
      ← Finset.sum_mul, Pi.sub_apply]
    rw [hbal_k 0, hbal_k 1, hbal_k 2]
    ring
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, pointInertiaMatrix_apply, Finset.sum_add_distrib,
    Pi.sub_apply]
  have hcross : ∑ i : ι, m i * ((if a = b then 2 * ((c i - c_tot) ⬝ᵥ w) else 0) -
      (c i a - c_tot a) * w b - w a * (c i b - c_tot b)) = 0 := by
    have h1 : ∑ i : ι, m i * (if a = b then 2 * ((c i - c_tot) ⬝ᵥ w) else 0) = 0 := by
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        calc
          ∑ i : ι, m i * (2 * ((c i - c_tot) ⬝ᵥ w))
            = 2 * ∑ i : ι, m i * ((c i - c_tot) ⬝ᵥ w) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 0 := by rw [hdot_sum, mul_zero]
      · simp [hab]
    have h2 : ∑ i : ι, m i * ((c i a - c_tot a) * w b) = 0 := by
      simp only [← mul_assoc, ← Finset.sum_mul, hbal_k a, zero_mul]
    have h3 : ∑ i : ι, m i * (w a * (c i b - c_tot b)) = 0 := by
      calc
        ∑ i : ι, m i * (w a * (c i b - c_tot b))
          = w a * ∑ i : ι, m i * (c i b - c_tot b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hbal_k b, mul_zero]
    calc
      ∑ i : ι, m i * ((if a = b then 2 * ((c i - c_tot) ⬝ᵥ w) else 0) -
          (c i a - c_tot a) * w b - w a * (c i b - c_tot b))
        = (∑ i : ι, m i * (if a = b then 2 * ((c i - c_tot) ⬝ᵥ w) else 0)) -
            (∑ i : ι, m i * ((c i a - c_tot a) * w b)) -
            (∑ i : ι, m i * (w a * (c i b - c_tot b))) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [h1, h2, h3, sub_zero, sub_zero]
  have hsplit : ∑ i : ι, m i * ((if a = b then (c i - q) ⬝ᵥ (c i - q) else 0) -
        (c i a - q a) * (c i b - q b)) =
      ∑ i : ι, m i * ((if a = b then (c i - c_tot) ⬝ᵥ (c i - c_tot) else 0) -
        (c i a - c_tot a) * (c i b - c_tot b)) +
      (∑ i : ι, m i) * ((if a = b then w ⬝ᵥ w else 0) - w a * w b) := by
    calc
      ∑ i : ι, m i * ((if a = b then (c i - q) ⬝ᵥ (c i - q) else 0) -
          (c i a - q a) * (c i b - q b))
        = ∑ i : ι, (m i * ((if a = b then (c i - c_tot) ⬝ᵥ (c i - c_tot) else 0) -
              (c i a - c_tot a) * (c i b - c_tot b)) +
            m i * ((if a = b then 2 * ((c i - c_tot) ⬝ᵥ w) else 0) -
              (c i a - c_tot a) * w b - w a * (c i b - c_tot b)) +
            m i * ((if a = b then w ⬝ᵥ w else 0) - w a * w b)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcq : c i - q = (c i - c_tot) + w := by simp [w]
            have hdot : (c i - q) ⬝ᵥ (c i - q) =
                (c i - c_tot) ⬝ᵥ (c i - c_tot) + 2 * ((c i - c_tot) ⬝ᵥ w) + w ⬝ᵥ w := by
              rw [hcq, add_dotProduct, dotProduct_add, dotProduct_add,
                dotProduct_comm w (c i - c_tot)]
              ring
            have hca : c i a - q a = (c i a - c_tot a) + w a := by simp [w]
            have hcb : c i b - q b = (c i b - c_tot b) + w b := by simp [w]
            rw [hdot, hca, hcb]
            split_ifs <;> ring
      _ = ∑ i : ι, m i * ((if a = b then (c i - c_tot) ⬝ᵥ (c i - c_tot) else 0) -
            (c i a - c_tot a) * (c i b - c_tot b)) +
          (∑ i : ι, m i) * ((if a = b then w ⬝ᵥ w else 0) - w a * w b) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross, add_zero, ← Finset.sum_mul]
  rw [add_assoc (∑ x, I_local x a b)]
  refine congrArg ((∑ x, I_local x a b) + ·) ?_
  simpa [w, Pi.sub_apply] using hsplit

/-- **Discrete composite Steiner parallel-axis theorem**: for finite bodies `(m i, c i, I_local i)`
with nonzero total mass `∑ i, m i ≠ 0` and composite center of mass
`c_tot = (∑ i, m i)⁻¹ • ∑ i, m i • c i`, shifting from `(c i)` to `q` equals the sum about
`c_tot` plus the point inertia of total mass `∑ i, m i` at `c_tot - q`. -/
theorem composite_steiner {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (c : ι → Fin 3 → ℝ) (I_local : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (q : Fin 3 → ℝ) (hM : ∑ i : ι, m i ≠ 0) :
    let c_tot := (∑ i : ι, m i)⁻¹ • ∑ i : ι, m i • c i
    ∑ i : ι, (I_local i + pointInertiaMatrix (m i) (c i - q)) =
      (∑ i : ι, (I_local i + pointInertiaMatrix (m i) (c i - c_tot))) +
        pointInertiaMatrix (∑ i : ι, m i) (c_tot - q) := by
  intro c_tot
  refine composite_steiner_identity m c I_local c_tot q ?_
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]

end ContinuousMoments

/-! ### Exact solid ball moments -/

section BallMoments

/-- Exact mass $\rho \cdot \frac{4}{3} \pi r^3$ of a solid ball of radius `r ≥ 0` and density
`ρ`. -/
def ballMass (ρ r : ℝ) : ℝ :=
  ρ * ((4 / 3 : ℝ) * Real.pi * r ^ 3)

/-- Definitional expansion of `Dynamics.ballMass`. -/
theorem ballMass_def (ρ r : ℝ) :
    ballMass ρ r = ρ * ((4 / 3 : ℝ) * Real.pi * r ^ 3) :=
  rfl

private lemma ball_ae_eq_closedBall (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (Metric.ball c r : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[MeasureTheory.volume]
      Metric.closedBall c r := by
  have hdiff : MeasureTheory.volume (Metric.closedBall c r \ Metric.ball c r) = 0 := by
    rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne]
    simp
  have hle₁ : (Metric.ball c r : Set (EuclideanSpace ℝ (Fin 3))) ≤ᵐ[MeasureTheory.volume]
      Metric.closedBall c r := ae_of_all _ fun _ hx ↦ ball_subset_closedBall hx
  have hle₂ : (Metric.closedBall c r : Set (EuclideanSpace ℝ (Fin 3))) ≤ᵐ[MeasureTheory.volume]
      Metric.ball c r := by
    rw [MeasureTheory.ae_subset]
    exact hdiff
  exact hle₁.antisymm hle₂

/-- Exact set mass of an open ball of radius `r ≥ 0` in $\mathbb{R}^3$. -/
theorem setMass_ball (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    setMass ρ (Metric.ball c r) = ballMass ρ r := by
  rw [setMass_def, ballMass_def, measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Exact set mass of a closed ball of radius `r ≥ 0` in $\mathbb{R}^3$. -/
theorem setMass_closedBall (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    setMass ρ (Metric.closedBall c r) = ballMass ρ r := by
  rw [setMass_def, ballMass_def, measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The center of mass of an open ball of positive radius `r > 0` is its center `c`. -/
theorem setCOM_ball (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    setCOM (Metric.ball c r) = c := by
  have hmean := TauCeti.Probability.integral_id_uniformBallMeasure c hr.le
  rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero hr.ne', ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def] at hmean
  simpa [setCOM_def] using hmean

/-- The center of mass of a closed ball of positive radius `r > 0` is its center `c`. -/
theorem setCOM_closedBall (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    setCOM (Metric.closedBall c r) = c := by
  have hvol : MeasureTheory.volume.real (Metric.closedBall c r) =
      MeasureTheory.volume.real (Metric.ball c r) := by
    simp [measureReal_def]
  have hint : ∫ x in Metric.closedBall c r, x = ∫ x in Metric.ball c r, x :=
    setIntegral_congr_set (ball_ae_eq_closedBall c r).symm
  rw [setCOM_def, hvol, hint]
  exact setCOM_ball c hr

/-- Exact central inertia tensor of an open ball of radius `r ≥ 0` in $\mathbb{R}^3$:
$$I(\rho, B(c, r), c) = \frac{2}{5} M r^2 I_3.$$ -/
theorem setInertiaTensorAbout_ball_center (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 ≤ r) :
    setInertiaTensorAbout ρ (Metric.ball c r) c =
      ((2 / 5 : ℝ) * ballMass ρ r * r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [ballMass_def]
  set μ := TauCeti.Probability.uniformBallMeasure c r
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hr.le
  have hμ : MemLp id 2 μ := TauCeti.Probability.memLp_id_uniformBallMeasure c r 2
  have hmean : ∫ x, x ∂μ = c := TauCeti.Probability.integral_id_uniformBallMeasure c hr.le
  have hmean_a : ∀ a : Fin 3, ∫ x, x a ∂μ = c a := fun a ↦ by
    have h := (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).integral_comp_comm
      (hμ.integrable one_le_two)
    simpa [hmean] using h
  have hcovB := TauCeti.Probability.covarianceBilin_uniformBallMeasure c hr.le
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  have hcovM : TauCeti.covMatrix μ = (r ^ 2 / 5) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b
    have h1 := TauCeti.covarianceBilin_eq_covMatrix μ hμ
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    rw [hcovB] at h1
    simp only [hdim, smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
      EuclideanSpace.inner_single_left, PiLp.ofLp_single] at h1
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left] at h1
    have hmat : ((TauCeti.covMatrix μ) *ᵥ (Pi.single b (1 : ℝ))) a =
        TauCeti.covMatrix μ a b := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hsl : (EuclideanSpace.single b (1 : ℝ)) a = if a = b then 1 else 0 := by
      simp [PiLp.single_apply]
    simp only [map_one, one_mul, hmat, hsl] at h1
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linarith [h1]
  have hprod : ∀ a b : Fin 3,
      ∫ x, (x a - c a) * (x b - c b) ∂μ = if a = b then r ^ 2 / 5 else 0 := by
    intro a b
    have hcab := congrFun (congrFun hcovM a) b
    rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance, hmean_a a, hmean_a b] at hcab
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hcab
  have hnsq : ∫ x, ‖x - c‖ ^ 2 ∂μ = 3 * r ^ 2 / 5 := by
    have h := TauCeti.Probability.integral_norm_sub_sq_uniformBallMeasure c hr.le
    rw [hdim] at h
    linarith
  have hμ_eq : μ = (MeasureTheory.volume (Metric.ball c r))⁻¹ •
      MeasureTheory.volume.restrict (Metric.ball c r) := by
    dsimp only [μ]
    rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero (c := c) hr.ne', ProbabilityTheory.cond]
  have hVpos : 0 < MeasureTheory.volume.real (Metric.ball c r) := by
    rw [← mul_one (MeasureTheory.volume.real (Metric.ball c r)), mul_comm, ← setMass_def,
      setMass_ball 1 c hr.le, ballMass_def]
    positivity
  have hint_nsq : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - c‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hμ.sub (memLp_const c)).aestronglyMeasurable).1
      (hμ.sub (memLp_const c))
  have hint_prod : ∀ a b : Fin 3,
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x a - c a) * (x b - c b)) μ :=
    fun a b ↦ ((hμ.continuousLinearMap_comp
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).sub
      (memLp_const (c a))).integrable_mul
      ((hμ.continuousLinearMap_comp
        (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).sub (memLp_const (c b)))
  ext a b
  rw [setInertiaTensorAbout_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have heval : (MeasureTheory.volume.real (Metric.ball c r))⁻¹ *
        ∫ x in Metric.ball c r,
          (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b) =
      if a = b then (2 / 5 : ℝ) * r ^ 2 else 0 := by
    rw [measureReal_def, ← ENNReal.toReal_inv, ← smul_eq_mul, ← integral_smul_measure, ← hμ_eq]
    have hdiag : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        if a = b then ‖x - c‖ ^ 2 else 0) μ := by
      by_cases hab : a = b
      · simpa [hab] using hint_nsq
      · simp [hab]
    rw [integral_sub hdiag (hint_prod a b), hprod a b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, hnsq]
      ring
    · simp [hab]
  have hset_int : ∫ x in Metric.ball c r,
      (if a = b then ‖x - c‖ ^ 2 else 0) - (x a - c a) * (x b - c b) =
      MeasureTheory.volume.real (Metric.ball c r) *
        (if a = b then (2 / 5 : ℝ) * r ^ 2 else 0) := by
    rw [← heval, ← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
  rw [hset_int, ← mul_assoc, ← setMass_def, setMass_ball ρ c hr.le]
  split_ifs <;> ring

/-- Exact central inertia tensor of a closed ball of radius `r ≥ 0` in $\mathbb{R}^3$:
$$I(\rho, \overline{B}(c, r), c) = \frac{2}{5} M r^2 I_3.$$ -/
theorem setInertiaTensorAbout_closedBall_center (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 ≤ r) :
    setInertiaTensorAbout ρ (Metric.closedBall c r) c =
      ((2 / 5 : ℝ) * ballMass ρ r * r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have heq : setInertiaTensorAbout ρ (Metric.closedBall c r) c =
      setInertiaTensorAbout ρ (Metric.ball c r) c := by
    ext a b
    simp only [setInertiaTensorAbout_apply]
    rw [setIntegral_congr_set (ball_ae_eq_closedBall c r).symm]
  rw [heq, setInertiaTensorAbout_ball_center ρ c hr]

/-- Exact origin inertia tensor of an open ball of radius `r ≥ 0` in $\mathbb{R}^3$. -/
theorem setInertiaTensor_ball (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    setInertiaTensor ρ (Metric.ball c r) =
      ((2 / 5 : ℝ) * ballMass ρ r * r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        pointInertiaMatrix (ballMass ρ r) c.ofLp := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [ballMass_def]
  have hfin : MeasureTheory.volume (Metric.ball c r) ≠ ⊤ := measure_ball_lt_top.ne
  have hInt : IntegrableOn (fun x ↦ ‖x‖ ^ 2) (Metric.ball c r) :=
    integrableOn_norm_sq_of_isBounded Metric.isBounded_ball
  have hV : MeasureTheory.volume.real (Metric.ball c r) ≠ 0 := by
    have h : 0 < setMass 1 (Metric.ball c r) := by
      rw [setMass_ball 1 c hr.le, ballMass_def]
      positivity
    simpa [setMass_def] using h.ne'
  rw [setInertiaTensor_steiner ρ hfin hInt hV, setCOM_ball c hr,
    setInertiaTensorAbout_ball_center ρ c hr.le, setMass_ball ρ c hr.le]

/-- Exact origin inertia tensor of a closed ball of radius `r ≥ 0` in $\mathbb{R}^3$. -/
theorem setInertiaTensor_closedBall (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 ≤ r) :
    setInertiaTensor ρ (Metric.closedBall c r) =
      ((2 / 5 : ℝ) * ballMass ρ r * r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        pointInertiaMatrix (ballMass ρ r) c.ofLp := by
  have heq : setInertiaTensor ρ (Metric.closedBall c r) =
      setInertiaTensor ρ (Metric.ball c r) := by
    ext a b
    simp only [setInertiaTensor_apply]
    rw [setIntegral_congr_set (ball_ae_eq_closedBall c r).symm]
  rw [heq, setInertiaTensor_ball ρ c hr]

end BallMoments

/-! ### Positive and negative nontrivial witnesses -/

section Witnesses

/-- Positive witness: unit-density unit ball centered at the origin has mass `4/3 * π`, center of
mass `0`, and isotropic inertia tensor `(8/15 * π) • 1` with positive diagonal entries and zero
off-diagonal entries. -/
theorem witness_unitBall_inertia :
    setMass 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = (4 / 3 : ℝ) * Real.pi ∧
      setCOM (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 ∧
      setInertiaTensor 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        ((8 / 15 : ℝ) * Real.pi) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      0 < setInertiaTensor 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 ∧
      setInertiaTensor 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 1 = 0 := by
  have hm : setMass 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = (4 / 3 : ℝ) * Real.pi := by
    rw [setMass_ball 1 0 zero_le_one, ballMass_def]; ring
  have hI : setInertiaTensor 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ((8 / 15 : ℝ) * Real.pi) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [setInertiaTensor_ball 1 0 zero_le_one, ballMass_def]
    simp only [WithLp.ofLp_zero, pointInertiaMatrix_zero_pos, add_zero]
    congr 1; ring
  refine ⟨hm, setCOM_ball 0 zero_lt_one, hI, ?_, ?_⟩
  · rw [hI]; simp [Real.pi_pos]
  · rw [hI]; simp

/-- Negative/separation witness: shifting a unit ball off-center to `(2, 0, 0)` breaks isotropy
and yields a strictly larger transverse inertia moment `I_{11} = (88/15)π` than longitudinal moment
`I_{00} = (8/15)π`, so `setInertiaTensor` strictly differs from the centroidal inertia tensor. -/
theorem witness_offCenterBall_steiner :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    setCOM (Metric.ball c 1) = c ∧
      setInertiaTensor 1 (Metric.ball c 1) =
        Matrix.diagonal ![(8 / 15 : ℝ) * Real.pi, (88 / 15 : ℝ) * Real.pi,
          (88 / 15 : ℝ) * Real.pi] ∧
      setInertiaTensor 1 (Metric.ball c 1) ≠ setInertiaTensorAbout 1 (Metric.ball c 1) c := by
  intro c
  refine ⟨setCOM_ball c zero_lt_one, ?_, ?_⟩
  · rw [setInertiaTensor_ball 1 c zero_le_one, ballMass_def]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [c, dotProduct, Fin.sum_univ_three] <;> ring
  · intro heq
    have h11 := congrFun (congrFun heq 1) 1
    rw [setInertiaTensor_ball 1 c zero_le_one, setInertiaTensorAbout_ball_center 1 c zero_le_one,
      ballMass_def] at h11
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      pointInertiaMatrix_apply, ↓reduceIte, dotProduct, Fin.sum_univ_three, c] at h11
    norm_num at h11

end Witnesses

end Dynamics

end
