module

public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# The Canonical Flat Riemannian Metric on the Unit Torus

This module constructs the canonical flat Riemannian metric of total volume `1` on the
`n`-dimensional unit torus `UnitAddTorus (Fin n) = Fin n → AddCircle (1 : ℝ)` modelled on
`ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)`, and develops its differential-operator, volume, and
embedded-ball API.

## Main declarations

* `UnitAddTorus.ofEuclidean`: the covering map `ℝⁿ → 𝕋ⁿ` from `EuclideanSpace ℝ (Fin n)`.
* `UnitAddTorus.isLocalDiffeomorph_ofEuclidean`, `UnitAddTorus.hasMFDerivAt_ofEuclidean`,
  `UnitAddTorus.mfderiv_ofEuclidean_apply`: local diffeomorphism and differential of `ofEuclidean`.
* `UnitAddTorus.flatMetric`, `UnitAddTorus.flatMetric_inner`: the canonical flat Riemannian metric
  on `UnitAddTorus (Fin n)` obtained by descending the standard Euclidean metric.
* `UnitAddTorus.isLocalRiemannianIsometry_ofEuclidean`: `ofEuclidean n` is a local Riemannian
  isometry.
* `UnitAddTorus.scalarCurvature_flatMetric`: the flat torus has scalar curvature `0`.
* `UnitAddTorus.flatRiemannianBundle`, `UnitAddTorus.flatIsContMDiffRiemannianBundle`,
  `UnitAddTorus.flatIsContinuousRiemannianBundle`, `UnitAddTorus.inner_flatTorus`,
  `UnitAddTorus.inner_flatTorus_eq_euclidean`, `UnitAddTorus.norm_sq_flatTorus`,
  `UnitAddTorus.flatMetric_eq_ofIsContMDiffRiemannianBundle`: scoped instances (`open scoped
  FlatTorus`) and tangent inner-product / bundle-recovery APIs.
* `UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean`, `UnitAddTorus.mgradient_ofEuclidean`,
  `UnitAddTorus.norm_mgradient_ofEuclidean`, `UnitAddTorus.leviCivitaConnection_ofEuclidean`,
  `UnitAddTorus.divergence_ofEuclidean`, `UnitAddTorus.hessian_ofEuclidean`,
  `UnitAddTorus.hessian_ofEuclidean_eq_fderiv`, `UnitAddTorus.laplaceBeltrami_ofEuclidean`:
  lifting regularity and differential operators along `ofEuclidean`.
* `UnitAddTorus.riemannianVolume_flatMetric_eq_volume`,
  `UnitAddTorus.riemannianVolume_flatMetric_univ`, `UnitAddTorus.riemannianTotalVolume_flatMetric`:
  Riemannian volume coincides with Haar `volume` of total mass `1`.
* `UnitAddTorus.integral_divergence_flatMetric_eq_zero`,
  `UnitAddTorus.integral_laplaceBeltrami_flatMetric_eq_zero`,
  `UnitAddTorus.integral_mul_divergence_flatMetric`,
  `UnitAddTorus.integral_mul_laplaceBeltrami_flatMetric`,
  `UnitAddTorus.integral_mul_laplaceBeltrami_flatMetric_right_eq_left`: divergence theorem and
  Green's identities against Haar `volume`.
* `UnitAddTorus.torusBall`, `UnitAddTorus.injOn_add_ofEuclidean_closedBall`,
  `UnitAddTorus.setIntegral_torusBall`, `UnitAddTorus.volume_torusBall`,
  `UnitAddTorus.exists_contMDiff_torus_of_tsupport_subset_ball`,
  `UnitAddTorus.exists_contMDiff_cutoff_torusBall`: embedded Euclidean balls of radius `< 1 / 2`
  and smooth cutoffs on `UnitAddTorus (Fin n)`.

## References

* Yi-Jen Lee, *From Seiberg-Witten to Gromov: MCE and Singular Symplectic Forms*,
  arXiv:2106.14411 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Function MeasureTheory Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold Real Topology

namespace UnitAddTorus

/-! ### Covering map from Euclidean space -/

section Covering

variable {n : ℕ}

/-- The canonical covering map from `n`-dimensional Euclidean space `ℝⁿ` to the unit torus
`UnitAddTorus (Fin n) = Fin n → ℝ / ℤ`, acting coordinatewise by the quotient map `ℝ → ℝ / ℤ`. -/
def ofEuclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i ↦ (x.ofLp i : UnitAddCircle)

/-- Definition unfolding lemma for `UnitAddTorus.ofEuclidean`. -/
theorem ofEuclidean_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean n x = fun i ↦ (x.ofLp i : UnitAddCircle) :=
  (rfl)

@[simp]
theorem ofEuclidean_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ofEuclidean n x i = (x.ofLp i : UnitAddCircle) :=
  (rfl)

@[simp]
theorem ofEuclidean_zero : ofEuclidean n 0 = 0 := by ext i; simp [ofEuclidean]

@[simp]
theorem ofEuclidean_add (x y : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean n (x + y) = ofEuclidean n x + ofEuclidean n y := by
  ext i; simp [ofEuclidean, QuotientAddGroup.mk_add]

@[simp]
theorem ofEuclidean_sub (x y : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean n (x - y) = ofEuclidean n x - ofEuclidean n y := by
  ext i; simp [ofEuclidean, QuotientAddGroup.mk_sub]

@[simp]
theorem ofEuclidean_neg (x : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean n (-x) = -ofEuclidean n x := by
  ext i; simp [ofEuclidean, QuotientAddGroup.mk_neg]

/-- The covering map `ofEuclidean n : ℝⁿ → 𝕋ⁿ` is surjective. -/
theorem surjective_ofEuclidean (n : ℕ) : Surjective (ofEuclidean n) := fun z ↦
  ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (QuotientAddGroup.mk_surjective (z i)).choose,
    funext fun i ↦ (QuotientAddGroup.mk_surjective (z i)).choose_spec⟩

/-- The covering map `ofEuclidean n` is continuous. -/
theorem continuous_ofEuclidean (n : ℕ) : Continuous (ofEuclidean n) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)

/-- The covering map `ofEuclidean n` is `C^k` for every smoothness exponent `k : ℕ∞ω`. -/
theorem contMDiff_ofEuclidean (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k
      (ofEuclidean n) :=
  contMDiff_pi_iff.2 fun i ↦ (AddCircle.contMDiff_coe 1 k).comp
    (((ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contMDiff)

/-- At every point `x ∈ ℝⁿ`, the covering map `ofEuclidean n` has manifold derivative equal to the
canonical linear equivalence `EuclideanSpace.equiv (Fin n) ℝ : ℝⁿ ≃L[ℝ] (Fin n → ℝ)`. -/
@[simp]
theorem hasMFDerivAt_ofEuclidean (x : EuclideanSpace ℝ (Fin n)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofEuclidean n) x (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap :=
  ((AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ (1 : ℝ)) ((EuclideanSpace.equiv (Fin n) ℝ) x)).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp _)

/-- The manifold derivative of `ofEuclidean n` at `x` applied to `v` is the coordinate tuple
`v.ofLp`. -/
@[simp]
theorem mfderiv_ofEuclidean_apply (x v : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofEuclidean n) x v = v.ofLp := by
  rw [(hasMFDerivAt_ofEuclidean x).mfderiv]; rfl

/-- The covering map `ofEuclidean n : ℝⁿ → 𝕋ⁿ` is a `C^k` local diffeomorphism for every
smoothness exponent `k : ℕ∞ω`. -/
theorem isLocalDiffeomorph_ofEuclidean (k : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k (ofEuclidean n) := by
  have hge1 : ∀ {m : ℕ∞ω}, (1 : ℕ∞ω) ≤ m →
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) m (ofEuclidean n) := fun hm ↦
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_ofEuclidean _) hm fun y ↦
      ⟨EuclideanSpace.equiv (Fin n) ℝ, (hasMFDerivAt_ofEuclidean y).mfderiv.symm⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · intro x
    obtain ⟨t, ht_nhds, hinj_t⟩ := (hge1 (m := 1) le_rfl x).exists_mem_nhds_injOn
    obtain ⟨U, hUt, hUo, hxU⟩ := mem_nhds_iff.1 ht_nhds
    let Φ₁ := ((hge1 (m := 1) le_rfl).isLocalDiffeomorphOn U).partialDiffeomorphOfInjOn
      hUo (hinj_t.mono hUt)
    exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ₁.ofLE (by simp))
      (by simpa [Φ₁] using hxU) (fun y _ ↦ by simp [Φ₁])
  · refine hge1 ?_
    cases k with
    | top => simp
    | coe m =>
      cases m with
      | top => simp
      | coe a => exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hk0)

/-- A map `u : UnitAddTorus (Fin n) → F` into a real normed space `F` is `C^k` as a manifold map if
and only if its lift `u ∘ ofEuclidean n : ℝⁿ → F` is `C^k` on Euclidean space. -/
theorem contMDiff_iff_contDiff_comp_ofEuclidean {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞ω} {u : UnitAddTorus (Fin n) → F} :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ, F) k u ↔
      ContDiff ℝ k (u ∘ ofEuclidean n) := by
  rw [← contMDiff_iff_contDiff,
    (isLocalDiffeomorph_ofEuclidean k).contMDiff_comp_iff (surjective_ofEuclidean n) le_rfl]

end Covering

/-! ### Canonical flat Riemannian metric on `UnitAddTorus (Fin n)` -/

section FlatMetric

variable {n : ℕ}

private theorem euclidMetric_compat (x x' : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
    (v' w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x') :
    ofEuclidean n x = ofEuclidean n x' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x' v' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x' w' →
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).inner x v w =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).inner
        x' v' w' := by
  intro _ hv hw
  have hv' : (v : EuclideanSpace ℝ (Fin n)) = (v' : EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofEuclidean_apply x v).symm.trans (hv.trans (mfderiv_ofEuclidean_apply x' v'))
  have hw' : (w : EuclideanSpace ℝ (Fin n)) = (w' : EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofEuclidean_apply x w).symm.trans (hw.trans (mfderiv_ofEuclidean_apply x' w'))
  simp only [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) =
    inner ℝ (v' : EuclideanSpace ℝ (Fin n)) (w' : EuclideanSpace ℝ (Fin n))
  exact congrArg₂ (inner ℝ) hv' hw'

/-- The canonical flat Riemannian metric on the `n`-dimensional unit torus `UnitAddTorus (Fin n)`,
obtained by descending the standard Euclidean metric on `ℝⁿ` along the universal covering map
`UnitAddTorus.ofEuclidean n`. -/
def flatMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞ (Fin n → ℝ)
      (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).descend
    (isLocalDiffeomorph_ofEuclidean (∞ + 1)) (surjective_ofEuclidean n) euclidMetric_compat

/-- In the canonical flat metric on `UnitAddTorus (Fin n)`, the inner product of two tangent
vectors `v, w : Fin n → ℝ` is the standard Euclidean dot product `∑ i, v i * w i`. -/
@[simp]
theorem flatMetric_inner (x : UnitAddTorus (Fin n)) (v w : Fin n → ℝ) :
    (flatMetric n).inner x v w = ∑ i, v i * w i := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean n x
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm v
  let wE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm w
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) y vE = v := by
    rw [mfderiv_ofEuclidean_apply]; rfl
  have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) y wE = w := by
    rw [mfderiv_ofEuclidean_apply]; rfl
  have hdesc := Bundle.ContMDiffRiemannianMetric.descend_inner_mfderiv
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top)
    (isLocalDiffeomorph_ofEuclidean (∞ + 1)) (surjective_ofEuclidean n) euclidMetric_compat
    y vE wE
  rw [hv, hw, Bundle.ContMDiffRiemannianMetric.ofLE_inner] at hdesc
  rw [flatMetric, hdesc]
  change inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm w) = ∑ i, v i * w i
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Equipped with the canonical flat metric `flatMetric n` on `UnitAddTorus (Fin n)`, the covering
map `ofEuclidean n : ℝⁿ → 𝕋ⁿ` is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_ofEuclidean :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
      ⟨(flatMetric n).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) := by
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
    ⟨(flatMetric n).toRiemannianMetric⟩
  refine
    { contMDiff := contMDiff_ofEuclidean ∞
      isInvertible_mfderiv := (isLocalDiffeomorph_ofEuclidean ∞).isInvertible_mfderiv (by simp)
      inner_mfderiv := fun x v w ↦ ?_ }
  change (flatMetric n).inner (ofEuclidean n x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (ofEuclidean n) x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (ofEuclidean n) x w) =
    inner ℝ v w
  rw [flatMetric, Bundle.ContMDiffRiemannianMetric.descend_inner_mfderiv,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- The canonical flat Riemannian metric on `UnitAddTorus (Fin n)` has identically zero scalar
curvature. -/
@[simp]
theorem scalarCurvature_flatMetric (x : UnitAddTorus (Fin n)) :
    (flatMetric n).scalarCurvature x = 0 := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean n x
  rw [flatMetric, Bundle.ContMDiffRiemannianMetric.scalarCurvature_descend,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top)
      (by rw [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl),
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space]

/-- Scoped `RiemannianBundle` instance equipping `UnitAddTorus (Fin n)` with `flatMetric n`.
Activate via `open scoped FlatTorus`. -/
@[instance_reducible]
def flatRiemannianBundle (n : ℕ) :
    RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
  ⟨(flatMetric n).toRiemannianMetric⟩

scoped[FlatTorus] attribute [instance] UnitAddTorus.flatRiemannianBundle

/-- Scoped smooth (`∞`) `IsContMDiffRiemannianBundle` instance for `flatMetric n` (which
automatically supplies `C^k` instances for all `k ≤ ∞` via `LEInfty`). -/
theorem flatIsContMDiffRiemannianBundle (n : ℕ) :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
      flatRiemannianBundle n
    IsContMDiffRiemannianBundle (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞ (Fin n → ℝ)
      (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
    flatRiemannianBundle n
  Bundle.instIsContMDiffRiemannianBundle (flatMetric n)

/-- Scoped `IsContinuousRiemannianBundle` instance for `flatMetric n`. -/
theorem flatIsContinuousRiemannianBundle (n : ℕ) :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
      flatRiemannianBundle n
    IsContinuousRiemannianBundle (Fin n → ℝ)
      (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) := by
  let _ := flatRiemannianBundle n
  let _ := flatIsContMDiffRiemannianBundle n
  exact IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (n := ∞)

scoped[FlatTorus] attribute [instance]
  UnitAddTorus.flatIsContMDiffRiemannianBundle
  UnitAddTorus.flatIsContinuousRiemannianBundle

section ScopedInner

open scoped FlatTorus

/-- Under `open scoped FlatTorus`, the Riemannian inner product on `TangentSpace` at `x` equals the
coordinate dot product `∑ i, v i * w i`. -/
theorem inner_flatTorus (x : UnitAddTorus (Fin n))
    (v w : TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :
    inner ℝ v w = ∑ i, (v : Fin n → ℝ) i * (w : Fin n → ℝ) i :=
  flatMetric_inner x v w

/-- Under `open scoped FlatTorus`, the Riemannian inner product on `TangentSpace` at `x` equals the
Euclidean inner product after pulling back coordinates via `EuclideanSpace.equiv (Fin n) ℝ`. -/
theorem inner_flatTorus_eq_euclidean (x : UnitAddTorus (Fin n))
    (v w : TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :
    inner ℝ v w =
      inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm w) := by
  rw [inner_flatTorus, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, mul_comm]
  rfl

/-- Under `open scoped FlatTorus`, the squared Riemannian norm of a tangent vector `v` at `x` is
`∑ i, (v i) ^ 2`. -/
theorem norm_sq_flatTorus (x : UnitAddTorus (Fin n))
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :
    ‖v‖ ^ 2 = ∑ i, (v : Fin n → ℝ) i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_flatTorus]
  simp [sq]

/-- Under `open scoped FlatTorus`, `flatMetric n` agrees with the `ContMDiffRiemannianMetric`
recovered from the scoped `IsContMDiffRiemannianBundle` instance. -/
theorem flatMetric_eq_ofIsContMDiffRiemannianBundle (n : ℕ) :
    flatMetric n = Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle := by
  ext x v w
  rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

end ScopedInner

end FlatMetric

/-! ### Lifting differential operators along `ofEuclidean` -/

section Operators

open scoped FlatTorus

variable {n : ℕ}

/-- The Riemannian gradient of `u : UnitAddTorus (Fin n) → ℝ` at `ofEuclidean n x` equals the
Euclidean gradient of `u ∘ ofEuclidean n` at `x` under `EuclideanSpace.equiv (Fin n) ℝ`. -/
theorem mgradient_ofEuclidean {u : UnitAddTorus (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) u (ofEuclidean n x)) :
    mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u (ofEuclidean n x) =
      (EuclideanSpace.equiv (Fin n) ℝ) (∇ (u ∘ ofEuclidean n) x) := by
  rw [← (isLocalRiemannianIsometry_ofEuclidean (n := n)).mfderiv_mgradient_comp hu,
    mgradient_eq_gradient, mfderiv_ofEuclidean_apply]
  rfl

/-- The Riemannian gradient norm of `u : UnitAddTorus (Fin n) → ℝ` at `ofEuclidean n x` equals the
Euclidean gradient norm `‖∇ (u ∘ ofEuclidean n) x‖`. -/
theorem norm_mgradient_ofEuclidean {u : UnitAddTorus (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) u (ofEuclidean n x)) :
    ‖mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u (ofEuclidean n x)‖ =
      ‖∇ (u ∘ ofEuclidean n) x‖ := by
  have hiso := isLocalRiemannianIsometry_ofEuclidean (n := n)
  have hsq : ‖mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u (ofEuclidean n x)‖ ^ 2 =
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (u ∘ ofEuclidean n) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← hiso.mfderiv_mgradient_comp hu, hiso.inner_mfderiv]
  have hnorm : ‖mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u (ofEuclidean n x)‖ =
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (u ∘ ofEuclidean n) x‖ := by
    nlinarith [norm_nonneg (mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u
        (ofEuclidean n x)),
      norm_nonneg (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (u ∘ ofEuclidean n) x)]
  rw [hnorm, norm_mgradient_eq_norm_gradient_of_eq rfl]

/-- The Laplace–Beltrami operator of a `C²` function `u : UnitAddTorus (Fin n) → ℝ` at
`ofEuclidean n x` equals the Euclidean Laplacian `Δ (u ∘ ofEuclidean n) x`. -/
theorem laplaceBeltrami_ofEuclidean {u : UnitAddTorus (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContMDiffAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 u (ofEuclidean n x)) :
    laplaceBeltrami (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u (ofEuclidean n x) =
      Δ (u ∘ ofEuclidean n) x := by
  have hcomp : ContDiffAt ℝ 2 (u ∘ ofEuclidean n) x :=
    contMDiffAt_iff_contDiffAt.1 (hu.comp x (contMDiff_ofEuclidean 2).contMDiffAt)
  have hgrad : DifferentiableAt ℝ (∇ (u ∘ ofEuclidean n)) x :=
    (hcomp.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [← (isLocalRiemannianIsometry_ofEuclidean (n := n)).laplaceBeltrami_comp hu,
    laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad]

/-- The Riemannian Hessian of a `C²` function `u : UnitAddTorus (Fin n) → ℝ` at `ofEuclidean n x`
equals the second Fréchet derivative `fderiv ℝ (fderiv ℝ (u ∘ ofEuclidean n)) x`. -/
theorem hessian_ofEuclidean_eq_fderiv {u : UnitAddTorus (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContMDiffAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 u (ofEuclidean n x))
    (v w : Fin n → ℝ) :
    hessian (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u (ofEuclidean n x) v w =
      fderiv ℝ (fderiv ℝ (u ∘ ofEuclidean n)) x
        ((EuclideanSpace.equiv (Fin n) ℝ).symm v) ((EuclideanSpace.equiv (Fin n) ℝ).symm w) := by
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm v
  let wE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm w
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x vE = v := by
    rw [mfderiv_ofEuclidean_apply]; rfl
  have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x wE = w := by
    rw [mfderiv_ofEuclidean_apply]; rfl
  have hcomp : ContDiffAt ℝ 2 (u ∘ ofEuclidean n) x :=
    contMDiffAt_iff_contDiffAt.1 (hu.comp x (contMDiff_ofEuclidean 2).contMDiffAt)
  have hgrad : DifferentiableAt ℝ (∇ (u ∘ ofEuclidean n)) x :=
    (hcomp.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hhess := (isLocalRiemannianIsometry_ofEuclidean (n := n)).hessian_comp hu vE wE
  rw [hv, hw] at hhess
  rw [← hhess, hessian_eq_iteratedFDeriv_model_space hgrad vE wE, iteratedFDeriv_two_apply]
  rfl

/-- The Riemannian Hessian of a `C²` function `u : UnitAddTorus (Fin n) → ℝ` at `ofEuclidean n x`
equals the Euclidean Hessian `⟪D(∇(u ∘ ofEuclidean n))(x)(v), w⟫`. -/
theorem hessian_ofEuclidean {u : UnitAddTorus (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContMDiffAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 u (ofEuclidean n x))
    (v w : Fin n → ℝ) :
    hessian (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u (ofEuclidean n x) v w =
      inner ℝ
        (fderiv ℝ (∇ (u ∘ ofEuclidean n)) x ((EuclideanSpace.equiv (Fin n) ℝ).symm v))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm w) := by
  rw [hessian_ofEuclidean_eq_fderiv hu, ← InnerProductSpace.toDual_apply_apply]
  have hdual : fderiv ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ∘
      ∇ (u ∘ ofEuclidean n)) x
        ((EuclideanSpace.equiv (Fin n) ℝ).symm v) ((EuclideanSpace.equiv (Fin n) ℝ).symm w) =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (fderiv ℝ (∇ (u ∘ ofEuclidean n)) x ((EuclideanSpace.equiv (Fin n) ℝ).symm v)))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm w) := by
    rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).comp_fderiv]; rfl
  rw [← hdual, toDual_comp_gradient]

private theorem mpullback_ofEuclidean_apply
    (X : (z : UnitAddTorus (Fin n)) →
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) z)
    (y : EuclideanSpace ℝ (Fin n)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofEuclidean n) X y = (EuclideanSpace.equiv (Fin n) ℝ).symm (X (ofEuclidean n y)) := by
  refine ((isLocalRiemannianIsometry_ofEuclidean (n := n)).mpullback_apply_eq_iff X _).2 ?_
  rw [mfderiv_ofEuclidean_apply]; rfl

/-- The Levi-Civita covariant derivative of a differentiable vector field `X` on
`UnitAddTorus (Fin n)` at `ofEuclidean n x` in direction `v` is the Euclidean Fréchet derivative
`fderiv ℝ (fun y ↦ (X (ofEuclidean n y) : Fin n → ℝ)) x ((EuclideanSpace.equiv (Fin n) ℝ).symm v)`.
-/
theorem leviCivitaConnection_ofEuclidean
    {X : (z : UnitAddTorus (Fin n)) →
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) z}
    {x : EuclideanSpace ℝ (Fin n)}
    (hX : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n)))) (ofEuclidean n x))
    (v : Fin n → ℝ) :
    CovariantDerivative.leviCivitaConnection (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n)) X (ofEuclidean n x) v =
      fderiv ℝ (fun y ↦ (X (ofEuclidean n y) : Fin n → ℝ)) x
        ((EuclideanSpace.equiv (Fin n) ℝ).symm v) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x := e.symm v
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x vE = v := by
    rw [mfderiv_ofEuclidean_apply]; rfl
  have hiso := isLocalRiemannianIsometry_ofEuclidean (n := n)
  have hnat := hiso.mfderiv_leviCivitaConnection_mpullback hX vE
  rw [hv] at hnat
  have hpull_diff : DifferentiableAt ℝ (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) X) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1 (hiso.mdifferentiableAt_mpullback hX)
  have hconn := leviCivitaConnection_eq_fderiv_model_space hpull_diff (e.symm v)
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ (X (ofEuclidean n y) : Fin n → ℝ)) =
      e.toContinuousLinearMap ∘ mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) X := funext fun y ↦ by
    change X (ofEuclidean n y) = e (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) X y)
    rw [mpullback_ofEuclidean_apply]
    exact (e.apply_symm_apply _).symm
  have hcomp := e.toContinuousLinearMap.hasFDerivAt.comp x hpull_diff.hasFDerivAt
  rw [← hnat]
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofEuclidean n) x (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))
        (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
          (ofEuclidean n) X) x vE) =
      e (tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x
        (leviCivitaConnection (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
          (EuclideanSpace ℝ (Fin n))
          (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
            (ofEuclidean n) X) x
          ((tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x).symm
            (e.symm v)))) := mfderiv_ofEuclidean_apply x _
  rw [hmf, hconn, hfun, hcomp.fderiv]; rfl

/-- The Riemannian divergence of a differentiable vector field `X` on `UnitAddTorus (Fin n)` at
`ofEuclidean n x` is the Euclidean coordinate divergence
`∑ i, fderiv ℝ (fun y ↦ X (ofEuclidean n y) i) x (EuclideanSpace.single i 1)`. -/
theorem divergence_ofEuclidean
    {X : (z : UnitAddTorus (Fin n)) →
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) z}
    {x : EuclideanSpace ℝ (Fin n)}
    (hX : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)).tangent
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n)))) (ofEuclidean n x)) :
    divergence (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) X (ofEuclidean n x) =
      ∑ i, fderiv ℝ (fun y ↦ X (ofEuclidean n y) i) x (EuclideanSpace.single i 1) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hiso := isLocalRiemannianIsometry_ofEuclidean (n := n)
  have hpull_diff : DifferentiableAt ℝ (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) X) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1 (hiso.mdifferentiableAt_mpullback hX)
  rw [← hiso.divergence_mpullback hX, divergence_eq_trace_fderiv_model_space hpull_diff]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp e.toContinuousLinearMap
  have hproj : (fun y ↦ X (ofEuclidean n y) i) =
      L ∘ mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (ofEuclidean n) X := funext fun y ↦ by
    change X (ofEuclidean n y) i = e (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) X y) i
    rw [mpullback_ofEuclidean_apply]
    exact congrFun (e.apply_symm_apply _).symm i
  have hbi : b i = EuclideanSpace.single i 1 := by
    ext j; simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hcomp := L.hasFDerivAt.comp x hpull_diff.hasFDerivAt
  rw [hproj, hcomp.fderiv, ← hbi]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, L,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply]
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [b, EuclideanSpace.basisFun_apply, dotProduct, e]

end Operators

/-! ### Riemannian volume equals Haar `volume` and Green's identities -/

section Volume

open scoped FlatTorus

variable {n : ℕ}

/-- The coordinatewise quotient `(Fin n → ℝ) → UnitAddTorus (Fin n)` pushes Lebesgue measure on any
half-open unit cube `∏ i, (a i, a i + 1]` forward to Haar `volume`. -/
private lemma measurePreserving_proj_unitCube (a : Fin n → ℝ) :
    MeasurePreserving (fun t : Fin n → ℝ ↦ fun i ↦ (t i : UnitAddCircle))
      ((volume : Measure (Fin n → ℝ)).restrict {t | ∀ i, t i ∈ Ioc (a i) (a i + 1)})
      (volume : Measure (UnitAddTorus (Fin n))) := by
  have hQpi : {t : Fin n → ℝ | ∀ i, t i ∈ Ioc (a i) (a i + 1)} =
      Set.univ.pi fun i ↦ Ioc (a i) (a i + 1) := by ext t; simp
  have hrest : (volume : Measure (Fin n → ℝ)).restrict {t | ∀ i, t i ∈ Ioc (a i) (a i + 1)} =
      Measure.pi fun i : Fin n ↦ (volume : Measure ℝ).restrict (Ioc (a i) (a i + 1)) := by
    rw [hQpi, ← Measure.restrict_pi_pi]; rfl
  rw [hrest]
  exact measurePreserving_pi _ _ fun i ↦ UnitAddCircle.measurePreserving_mk (a i)

private lemma riemannianJacobian_ofEuclidean_eq_one (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.riemannianJacobian (I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (ofEuclidean n) x = 1 := by
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hgram : Matrix.gram ℝ (fun i : Fin n ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (ofEuclidean n) x ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)) = 1 := by
    ext i j
    have hinner := (isLocalRiemannianIsometry_ofEuclidean (n := n)).inner_mfderiv x
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j)
    rw [Matrix.gram_apply, Matrix.one_apply, hinner]
    change inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i)
        ((EuclideanSpace.basisFun (Fin n) ℝ) j) = if i = j then 1 else 0
    exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
  rw [hgram, Matrix.det_one, Real.sqrt_one]

/-- On every open unit cube image in `UnitAddTorus (Fin n)`, the Riemannian volume of
`flatMetric n` coincides with Haar `volume`. -/
private lemma riemannianVolume_flatMetric_restrict_torusCube (a : Fin n → ℝ) :
    (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n))).restrict
        (ofEuclidean n ''
          {v : EuclideanSpace ℝ (Fin n) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}) =
      (volume : Measure (UnitAddTorus (Fin n))).restrict
        (ofEuclidean n ''
          {v : EuclideanSpace ℝ (Fin n) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {v | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}
  have hU_open : IsOpen U := by
    have : U = ⋂ i : Fin n,
        (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) ⁻¹' Ioo (a i) (a i + 1) := by
      ext v; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)
  have hinj : InjOn (ofEuclidean n) U := by
    intro v hv w hw hvw
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    ext i
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self (hv i))
      (Ioo_subset_Ico_self (hw i))).1 (congrFun hvw i)
  let Φ := ((isLocalDiffeomorph_ofEuclidean 1).isLocalDiffeomorphOn U).partialDiffeomorphOfInjOn
    hU_open hinj
  have hriem := Φ.map_withDensity_riemannianJacobian one_ne_zero
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hwd : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.addHaar.restrict Φ.source).withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian
        (I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U := by
    rw [OrthonormalBasis.addHaar_eq_volume, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
    have hcongr : ∫⁻ x in s ∩ U, ENNReal.ofReal (TauCeti.riemannianJacobian
          (I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x) ∂volume =
        ∫⁻ _ in s ∩ U, (1 : ENNReal) ∂volume :=
      setLIntegral_congr_fun (hs.inter hU_open.measurableSet) fun x _ ↦ by
        have hcoe : (⇑Φ : EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n)) = ofEuclidean n :=
          IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
        rw [hcoe, riemannianJacobian_ofEuclidean_eq_one, ENNReal.ofReal_one]
    rw [hcongr, setLIntegral_one, Measure.restrict_apply hs]
  have hmap_eq : Measure.map Φ ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U) =
      Measure.map (ofEuclidean n) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U) :=
    Measure.map_congr (ae_restrict_of_forall_mem hU_open.measurableSet fun _ _ ↦ by simp [Φ])
  rw [hwd, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, hmap_eq] at hriem
  change (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (UnitAddTorus (Fin n))).restrict (ofEuclidean n '' U) =
    (volume : Measure (UnitAddTorus (Fin n))).restrict (ofEuclidean n '' U)
  rw [← hriem]
  let V : Set (Fin n → ℝ) := {t | ∀ i, t i ∈ Ioo (a i) (a i + 1)}
  let Q : Set (Fin n → ℝ) := {t | ∀ i, t i ∈ Ioc (a i) (a i + 1)}
  have hV_open : IsOpen V := by
    rw [show V = Set.univ.pi fun i ↦ Ioo (a i) (a i + 1) by ext t; simp [V]]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hVQ : V ⊆ Q := fun t ht i ↦ Ioo_subset_Ioc_self (ht i)
  have hmp_eucl : MeasurePreserving (EuclideanSpace.equiv (Fin n) ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (volume : Measure (Fin n → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  let proj : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun t i ↦ (t i : UnitAddCircle)
  have hproj_meas : Measurable proj :=
    Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have hmp_proj := measurePreserving_proj_unitCube a
  have hmap_eucl : Measure.map (EuclideanSpace.equiv (Fin n) ℝ)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U) =
      (volume : Measure (Fin n → ℝ)).restrict V := by
    rw [show U = (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' V from rfl,
      ← Measure.restrict_map hmp_eucl.measurable hV_open.measurableSet, hmp_eucl.map_eq]
  have himg_eq : ofEuclidean n '' U = proj '' V := by
    rw [show ofEuclidean n = proj ∘ (EuclideanSpace.equiv (Fin n) ℝ) from rfl, image_comp,
      show U = (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' V from rfl,
      image_preimage_eq _ (EuclideanSpace.equiv (Fin n) ℝ).surjective]
  have himg_meas : MeasurableSet (proj '' V) :=
    himg_eq ▸ ((isLocalDiffeomorph_ofEuclidean 1).isOpenMap U hU_open).measurableSet
  have hpre : proj ⁻¹' (proj '' V) ∩ Q = V := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun ht ↦ ⟨⟨t, ht, rfl⟩, hVQ ht⟩⟩
    rintro ⟨⟨s, hs, hst⟩, htQ⟩
    have hst' : s = t := funext fun i ↦
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hVQ hs i) (htQ i)).1 (congrFun hst i)
    rwa [← hst']
  rw [himg_eq, show ofEuclidean n = proj ∘ (EuclideanSpace.equiv (Fin n) ℝ) from rfl,
    ← Measure.map_map hproj_meas hmp_eucl.measurable, hmap_eucl, ← hmp_proj.map_eq,
    Measure.restrict_map hproj_meas himg_meas,
    Measure.restrict_restrict (himg_meas.preimage hproj_meas), hpre]

/-- **Riemannian volume of the flat torus equals Haar volume.** On `UnitAddTorus (Fin n)` equipped
with `flatMetric n`, the Riemannian volume measure coincides with the normalized Haar measure
`volume`. -/
theorem riemannianVolume_flatMetric_eq_volume :
    TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n)) = (volume : Measure (UnitAddTorus (Fin n))) := by
  let U (a : Fin n → ℝ) : Set (UnitAddTorus (Fin n)) :=
    ofEuclidean n '' {v : EuclideanSpace ℝ (Fin n) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)}
  have hopen (a : Fin n → ℝ) : IsOpen (U a) := by
    refine (isLocalDiffeomorph_ofEuclidean 1).isOpenMap _ ?_
    rw [show {v : EuclideanSpace ℝ (Fin n) | ∀ i, v.ofLp i ∈ Ioo (a i) (a i + 1)} =
        ⋂ i : Fin n, (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) ⁻¹' Ioo (a i) (a i + 1) by
      ext v; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)
  have hcov : ∀ z : UnitAddTorus (Fin n), ∃ a : Fin n → ℝ, z ∈ U a := fun z ↦ by
    obtain ⟨v, rfl⟩ := surjective_ofEuclidean n z
    exact ⟨fun i ↦ v.ofLp i - 1 / 2, v, fun i ↦ ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun z : UnitAddTorus (Fin n) ↦ U (hcov z).choose)
    fun z ↦ (hopen _).mem_nhds (hcov z).choose_spec
  exact Measure.ext_of_biUnion_eq_univ ht hcover fun z _ ↦
    riemannianVolume_flatMetric_restrict_torusCube (hcov z).choose

/-- The flat torus `UnitAddTorus (Fin n)` has Riemannian volume `1`. -/
@[simp]
theorem riemannianVolume_flatMetric_univ :
    TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n)) Set.univ = 1 := by
  rw [riemannianVolume_flatMetric_eq_volume,
    show (Set.univ : Set (UnitAddTorus (Fin n))) = Set.univ.pi fun _ : Fin n ↦ Set.univ by
      ext x; simp,
    MeasureTheory.volume_pi_pi]
  simp

/-- The total Riemannian volume of the flat torus `UnitAddTorus (Fin n)` is `1`. -/
@[simp]
theorem riemannianTotalVolume_flatMetric :
    TauCeti.riemannianTotalVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n)) = 1 := by
  rw [TauCeti.riemannianTotalVolume_def, Measure.real, riemannianVolume_flatMetric_univ,
    ENNReal.toReal_one]

/-- **Divergence theorem on the flat torus** against Haar `volume`. -/
theorem integral_divergence_flatMetric_eq_zero
    {X : (x : UnitAddTorus (Fin n)) →
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x}
    (hX : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)).tangent 1
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n))))) :
    ∫ x : UnitAddTorus (Fin n),
      divergence (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) X x = 0 := by
  rw [← riemannianVolume_flatMetric_eq_volume]
  exact TauCeti.Manifold.integral_divergence_eq_zero hX (HasCompactSupport.of_compactSpace _)

/-- The Laplace–Beltrami operator of a `C²` function on the flat torus has Haar integral `0`. -/
theorem integral_laplaceBeltrami_flatMetric_eq_zero {f : UnitAddTorus (Fin n) → ℝ}
    (hf : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 f) :
    ∫ x : UnitAddTorus (Fin n),
      laplaceBeltrami (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) f x = 0 := by
  rw [← riemannianVolume_flatMetric_eq_volume]
  exact TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hf (HasCompactSupport.of_compactSpace _)

/-- Integration by parts for the divergence on the flat torus against Haar `volume`. -/
theorem integral_mul_divergence_flatMetric {f : UnitAddTorus (Fin n) → ℝ}
    {X : (x : UnitAddTorus (Fin n)) →
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x}
    (hf : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 1 f)
    (hX : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)).tangent 1
      (fun z ↦ (⟨z, X z⟩ : TangentBundle (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (UnitAddTorus (Fin n))))) :
    ∫ x : UnitAddTorus (Fin n),
        f x * divergence (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) X x =
      -∫ x : UnitAddTorus (Fin n),
        mvfderiv (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) f x (X x) := by
  rw [← riemannianVolume_flatMetric_eq_volume]
  exact TauCeti.Manifold.integral_mul_divergence hf (HasCompactSupport.of_compactSpace _) hX

/-- **Green's first identity on the flat torus** against Haar `volume`. -/
theorem integral_mul_laplaceBeltrami_flatMetric {f g : UnitAddTorus (Fin n) → ℝ}
    (hf : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 1 f)
    (hg : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 g) :
    ∫ x : UnitAddTorus (Fin n),
        f x * laplaceBeltrami (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) g x =
      -∫ x : UnitAddTorus (Fin n),
        inner ℝ (mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) f x)
          (mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) g x) := by
  rw [← riemannianVolume_flatMetric_eq_volume]
  exact TauCeti.Manifold.integral_mul_laplaceBeltrami hf (HasCompactSupport.of_compactSpace _) hg

/-- **Green's second identity on the flat torus** against Haar `volume`. -/
theorem integral_mul_laplaceBeltrami_flatMetric_right_eq_left {f g : UnitAddTorus (Fin n) → ℝ}
    (hf : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 f)
    (hg : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 g) :
    ∫ x : UnitAddTorus (Fin n),
        f x * laplaceBeltrami (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) g x =
      ∫ x : UnitAddTorus (Fin n),
        laplaceBeltrami (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) f x * g x := by
  rw [← riemannianVolume_flatMetric_eq_volume]
  exact TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hf
    (HasCompactSupport.of_compactSpace _) hg

end Volume

/-! ### Embedded Euclidean balls and smooth torus cutoffs -/

section TorusBall

variable {n : ℕ}

/-- The embedded Euclidean open ball of center `x₀` and radius `r` in `UnitAddTorus (Fin n)`,
defined as the image of `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r` under
`v ↦ x₀ + ofEuclidean n v`. -/
def torusBall (x₀ : UnitAddTorus (Fin n)) (r : ℝ) : Set (UnitAddTorus (Fin n)) :=
  (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) '' Metric.ball 0 r

/-- Definition unfolding lemma for `UnitAddTorus.torusBall`. -/
theorem torusBall_def (x₀ : UnitAddTorus (Fin n)) (r : ℝ) :
    torusBall x₀ r =
      (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) '' Metric.ball 0 r :=
  (rfl)

/-- Membership characterization for `UnitAddTorus.torusBall`. -/
@[simp]
theorem mem_torusBall_iff {x₀ z : UnitAddTorus (Fin n)} {r : ℝ} :
    z ∈ torusBall x₀ r ↔ ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ < r ∧ x₀ + ofEuclidean n v = z := by
  simp [torusBall, Metric.mem_ball, dist_zero_right]

/-- For `r < 1 / 2`, the map `v ↦ x₀ + ofEuclidean n v` is injective on the closed Euclidean ball
`Metric.closedBall 0 r`. -/
theorem injOn_add_ofEuclidean_closedBall (x₀ : UnitAddTorus (Fin n)) {r : ℝ} (hr : r < 1 / 2) :
    InjOn (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) (Metric.closedBall 0 r) := by
  intro v hv w hw hvw
  have hsub : ofEuclidean n (v - w) = 0 := by
    rw [ofEuclidean_sub, sub_eq_zero]; exact add_left_cancel hvw
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  ext i
  have hi : ((v - w).ofLp i : AddCircle (1 : ℝ)) = 0 := congrFun hsub i
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hi)
  have hnorm_le : ‖v - w‖ ≤ 2 * r := calc
    ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
    _ ≤ r + r := add_le_add (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    _ = 2 * r := by ring
  have h1 : |(v - w).ofLp i| ≤ ‖v - w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - w) i
  have hk_abs : |(k : ℝ)| < 1 := by
    simpa [← hk, zsmul_eq_mul] using (by linarith : |(v - w).ofLp i| < 1)
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk_abs)
  have hdiff0 : v.ofLp i - w.ofLp i = 0 := by
    simpa using (show (v - w).ofLp i = 0 by rw [← hk, hk0, zero_zsmul])
  change v.ofLp i = w.ofLp i; linarith

/-- For `r < 1 / 2`, the map `v ↦ x₀ + ofEuclidean n v` is injective on `Metric.ball 0 r`. -/
theorem injOn_add_ofEuclidean_ball (x₀ : UnitAddTorus (Fin n)) {r : ℝ} (hr : r < 1 / 2) :
    InjOn (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) (Metric.ball 0 r) :=
  (injOn_add_ofEuclidean_closedBall x₀ hr).mono Metric.ball_subset_closedBall

/-- Every `torusBall x₀ r` is open in `UnitAddTorus (Fin n)`. -/
theorem isOpen_torusBall (x₀ : UnitAddTorus (Fin n)) (r : ℝ) : IsOpen (torusBall x₀ r) :=
  ((Homeomorph.addLeft x₀).isOpenMap.comp (isLocalDiffeomorph_ofEuclidean 1).isOpenMap) _
    Metric.isOpen_ball

/-- Every `torusBall x₀ r` is Borel measurable. -/
theorem measurableSet_torusBall (x₀ : UnitAddTorus (Fin n)) (r : ℝ) :
    MeasurableSet (torusBall x₀ r) :=
  (isOpen_torusBall x₀ r).measurableSet

/-- The center `x₀` belongs to `torusBall x₀ r` whenever `0 < r`. -/
theorem mem_torusBall_self (x₀ : UnitAddTorus (Fin n)) {r : ℝ} (hr : 0 < r) :
    x₀ ∈ torusBall x₀ r :=
  ⟨0, Metric.mem_ball_self hr, by simp⟩

/-- `torusBall x₀ r` is monotone in the radius `r`. -/
theorem torusBall_mono (x₀ : UnitAddTorus (Fin n)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    torusBall x₀ r₁ ⊆ torusBall x₀ r₂ :=
  Set.image_mono (Metric.ball_subset_ball h)

/-- The complement of `torusBall x₀ r` is compact in `UnitAddTorus (Fin n)`. -/
theorem isCompact_compl_torusBall (x₀ : UnitAddTorus (Fin n)) (r : ℝ) :
    IsCompact (torusBall x₀ r)ᶜ :=
  (isOpen_torusBall x₀ r).isClosed_compl.isCompact

/-- On `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r` with `r < 1 / 2`, the embedding
`v ↦ x₀ + ofEuclidean n v` pushes Lebesgue measure restricted to `Metric.ball 0 r` forward to Haar
`volume` restricted to `torusBall x₀ r`. -/
private theorem map_volume_add_ofEuclidean_ball (x₀ : UnitAddTorus (Fin n)) {r : ℝ}
    (hr : r < 1 / 2) :
    Measure.map (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball 0 r)) =
      (volume : Measure (UnitAddTorus (Fin n))).restrict (torusBall x₀ r) := by
  obtain ⟨y₀, rfl⟩ := surjective_ofEuclidean n x₀
  let a : Fin n → ℝ := fun i ↦ y₀.ofLp i - 1 / 2
  let Q : Set (Fin n → ℝ) := {t | ∀ i, t i ∈ Ioc (a i) (a i + 1)}
  let proj : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun t i ↦ (t i : UnitAddCircle)
  let T : EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ) (y₀ + v)
  have hfun : (fun v : EuclideanSpace ℝ (Fin n) ↦ ofEuclidean n y₀ + ofEuclidean n v) =
      proj ∘ T := funext fun v ↦ by rw [← ofEuclidean_add]; rfl
  have hT_mp : MeasurePreserving T (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (volume : Measure (Fin n → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).comp
      (measurePreserving_add_left volume y₀)
  have hT_emb : MeasurableEmbedding T :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.measurableEmbedding.comp
      (Homeomorph.addLeft y₀).measurableEmbedding
  have hproj_meas : Measurable proj :=
    Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have hmp_proj := measurePreserving_proj_unitCube a
  have hTball_sub : T '' Metric.ball 0 r ⊆ Q := by
    rintro _ ⟨v, hv, rfl⟩ i
    have h1 : |v.ofLp i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have h2 : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hbounds := abs_lt.1 (by linarith : |v.ofLp i| < 1 / 2)
    change y₀.ofLp i + v.ofLp i ∈ Ioc (a i) (a i + 1)
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hmap_T : Measure.map T
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball 0 r)) =
      (volume : Measure (Fin n → ℝ)).restrict (T '' Metric.ball 0 r) := by
    rw [← hT_mp.map_eq, Measure.restrict_map hT_mp.measurable
      (hT_emb.measurableSet_image.2 measurableSet_ball), hT_emb.injective.preimage_image]
  have himg_eq : torusBall (ofEuclidean n y₀) r = proj '' (T '' Metric.ball 0 r) := by
    rw [torusBall, hfun, image_comp]
  have hpre : proj ⁻¹' (proj '' (T '' Metric.ball 0 r)) ∩ Q = T '' Metric.ball 0 r := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun ht ↦ ⟨⟨t, ht, rfl⟩, hTball_sub ht⟩⟩
    rintro ⟨⟨s, hs, hst⟩, htQ⟩
    have hst' : s = t := funext fun i ↦
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hTball_sub hs i) (htQ i)).1 (congrFun hst i)
    rwa [← hst']
  rw [hfun, ← Measure.map_map hproj_meas hT_mp.measurable, hmap_T, himg_eq, ← hmp_proj.map_eq,
    Measure.restrict_map hproj_meas (himg_eq ▸ measurableSet_torusBall _ r),
    Measure.restrict_restrict ((himg_eq ▸ measurableSet_torusBall _ r).preimage hproj_meas), hpre]

/-- For `r < 1 / 2` and any function `f : UnitAddTorus (Fin n) → F` into a real normed space `F`,
the Bochner integral over `torusBall x₀ r` equals the Euclidean integral over `Metric.ball 0 r`. -/
theorem setIntegral_torusBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : UnitAddTorus (Fin n)) {r : ℝ} (hr : r < 1 / 2) (f : UnitAddTorus (Fin n) → F) :
    ∫ z in torusBall x₀ r, f z =
      ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f (x₀ + ofEuclidean n v) := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) :=
    continuous_const.add (continuous_ofEuclidean n)
  have hinj := injOn_add_ofEuclidean_ball x₀ hr
  have hopen : IsOpenMap (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) :=
    (Homeomorph.addLeft x₀).isOpenMap.comp (isLocalDiffeomorph_ofEuclidean 1).isOpenMap
  let e : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≃ₜ torusBall x₀ r :=
    { toFun := fun v ↦ ⟨x₀ + ofEuclidean n v.val, ⟨v.val, v.property, rfl⟩⟩
      invFun := fun z ↦ ⟨z.property.choose, z.property.choose_spec.1⟩
      left_inv := fun v ↦ Subtype.ext <|
        hinj (⟨v.val, v.property, rfl⟩ : x₀ +
            ofEuclidean n v.val ∈ torusBall x₀ r).choose_spec.1 v.property
          (⟨v.val, v.property, rfl⟩ : x₀ + ofEuclidean n v.val ∈ torusBall x₀ r).choose_spec.2
      right_inv := fun z ↦ Subtype.ext z.property.choose_spec.2
      continuous_toFun := (hcont.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        obtain ⟨W, hWopen, rfl⟩ := isOpen_induced_iff.1 hU
        have himg : IsOpen ((fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) ''
            (W ∩ Metric.ball 0 r)) := hopen _ (hWopen.inter Metric.isOpen_ball)
        rw [isOpen_induced_iff]
        refine ⟨_, himg, ?_⟩
        ext ⟨z, hz⟩
        simp only [mem_preimage, mem_image, mem_inter_iff]
        refine ⟨?_, fun h ↦ ⟨hz.choose, ⟨h, hz.choose_spec.1⟩, hz.choose_spec.2⟩⟩
        rintro ⟨v, ⟨hvW, hvB⟩, hvz⟩
        rwa [hinj hz.choose_spec.1 hvB (hz.choose_spec.2.trans hvz.symm)] }
  have hmp : MeasurePreserving e
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val)
      ((volume : Measure (UnitAddTorus (Fin n))).comap Subtype.val) := by
    refine ⟨e.continuous.measurable, ?_⟩
    refine (MeasurableEmbedding.subtypeVal (measurableSet_torusBall x₀ r)).map_injective ?_
    rw [Measure.map_map measurable_subtypeVal e.continuous.measurable,
      map_comap_subtypeVal (measurableSet_torusBall x₀ r),
      show (Subtype.val ∘ ⇑e) =
        (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) ∘ Subtype.val from rfl,
      ← Measure.map_map hcont.measurable measurable_subtypeVal,
      map_comap_subtypeVal measurableSet_ball, map_volume_add_ofEuclidean_ball x₀ hr]
  rw [← integral_subtype_comap (measurableSet_torusBall x₀ r),
    ← integral_subtype_comap measurableSet_ball, ← hmp.integral_comp e.measurableEmbedding]
  rfl

/-- For `r < 1 / 2`, the Haar volume of `torusBall x₀ r` equals the Euclidean volume of
`Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r`. -/
theorem volume_torusBall (x₀ : UnitAddTorus (Fin n)) {r : ℝ} (hr : r < 1 / 2) :
    volume (torusBall x₀ r) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
  have h1 := congrArg (fun μ : Measure (UnitAddTorus (Fin n)) ↦ μ Set.univ)
    (map_volume_add_ofEuclidean_ball x₀ hr)
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) :=
    (continuous_const.add (continuous_ofEuclidean n)).measurable
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h1
  exact h1.symm

/-- **Smooth extension from an embedded ball.** If `g : EuclideanSpace ℝ (Fin n) → ℝ` is smooth
with `tsupport g ⊆ Metric.ball 0 r` for `r < 1 / 2`, there exists a smooth function
`G : UnitAddTorus (Fin n) → ℝ` agreeing with `g` on `torusBall x₀ r` and vanishing outside. -/
theorem exists_contMDiff_torus_of_tsupport_subset_ball (x₀ : UnitAddTorus (Fin n)) {r : ℝ}
    (hr : r < 1 / 2) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball 0 r) :
    ∃ G : UnitAddTorus (Fin n) → ℝ,
      ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ G ∧
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, G (x₀ + ofEuclidean n v) = g v) ∧
      (∀ z ∉ torusBall x₀ r, G z = 0) := by
  classical
  let φ : EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n) := fun v ↦ x₀ + ofEuclidean n v
  have hφ_loc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞ φ := fun v ↦ by
    let hdiff : UnitAddTorus (Fin n) ≃ₘ^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ),
        ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)⟯ UnitAddTorus (Fin n) :=
      { toEquiv := Equiv.addLeft x₀
        contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦ contMDiff_const.add (contMDiff_apply (i := i))
        contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦
          contMDiff_const.add (contMDiff_apply (i := i)) }
    exact (isLocalDiffeomorph_ofEuclidean ∞ v).comp _ _ (hdiff.isLocalDiffeomorph (ofEuclidean n v))
  let Φ := (hφ_loc.isLocalDiffeomorphOn (Metric.ball 0 r)).partialDiffeomorphOfInjOn
    Metric.isOpen_ball (injOn_add_ofEuclidean_ball x₀ hr)
  let G : UnitAddTorus (Fin n) → ℝ := fun z ↦ if z ∈ torusBall x₀ r then g (Φ.symm z) else 0
  have hG_ball : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, G (φ v) = g v := fun v hv ↦ by
    have hmem : φ v ∈ torusBall x₀ r := ⟨v, hv, rfl⟩
    simp only [G, hmem, ↓reduceIte]
    have hleft : Φ.symm (φ v) = v := by
      rw [show φ v = Φ v by simp [Φ]]
      exact Φ.toPartialEquiv.left_inv (by simpa [Φ] using hv)
    rw [hleft]
  have hG_out : ∀ z ∉ torusBall x₀ r, G z = 0 := fun z hz ↦ by
    dsimp only [G]; exact ite_eq_right_iff.2 fun h ↦ (hz h).elim
  refine ⟨G, fun z ↦ ?_, hG_ball, hG_out⟩
  by_cases hz : z ∈ torusBall x₀ r
  · have hnhds : G =ᶠ[𝓝 z] g ∘ Φ.symm :=
      Filter.eventually_of_mem ((isOpen_torusBall x₀ r).mem_nhds hz) fun y hy ↦ by
        simp only [G, hy, ↓reduceIte, Function.comp_apply]
    have hinv := Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds (by simpa [Φ, torusBall, φ] using hz))
    exact (hg.contMDiff.contMDiffAt.comp z hinv).congr_of_eventuallyEq hnhds
  · have hK_closed : IsClosed (φ '' tsupport g) :=
      (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).of_isClosed_subset
        (isClosed_tsupport g) (hsupp.trans Metric.ball_subset_closedBall)).image
        (continuous_const.add (continuous_ofEuclidean n))).isClosed
    have hz_not_mem : z ∉ φ '' tsupport g := fun ⟨v, hv, hzv⟩ ↦ hz ⟨v, hsupp hv, hzv⟩
    have hnhds : G =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hz_not_mem] with y hy
      by_cases hyB : y ∈ torusBall x₀ r
      · obtain ⟨v, hvB, rfl⟩ := hyB
        rw [hG_ball v hvB]
        exact image_eq_zero_of_notMem_tsupport fun hvK ↦ hy ⟨v, hvK, rfl⟩
      · exact hG_out y hyB
    exact contMDiffAt_const.congr_of_eventuallyEq hnhds

/-- **Smooth cutoff function on an embedded torus ball.** For `0 < r₁ < r₂ < 1 / 2`, there exists
a smooth function `χ : UnitAddTorus (Fin n) → ℝ` taking values in `[0, 1]`, identically `1` on
`torusBall x₀ r₁`, and identically `0` outside `torusBall x₀ r₂`. -/
theorem exists_contMDiff_cutoff_torusBall (x₀ : UnitAddTorus (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1 / 2) :
    ∃ χ : UnitAddTorus (Fin n) → ℝ,
      ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ χ ∧
      (∀ z, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ torusBall x₀ r₁, χ z = 1) ∧
      (∀ z ∉ torusBall x₀ r₂, χ z = 0) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := r₁, rOut := (r₁ + r₂) / 2, rIn_pos := hr₁, rIn_lt_rOut := by linarith }
  have hsupp : tsupport (b : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Metric.ball 0 r₂ := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change (r₁ + r₂) / 2 < r₂; linarith)
  obtain ⟨χ, hχ_smooth, hχ_ball, hχ_out⟩ :=
    exists_contMDiff_torus_of_tsupport_subset_ball x₀ hr₂ b.contDiff hsupp
  refine ⟨χ, hχ_smooth, fun z ↦ ?_, fun z ⟨v, hv, hzv⟩ ↦ ?_, hχ_out⟩
  · by_cases hz : z ∈ torusBall x₀ r₂
    · obtain ⟨v, hv, rfl⟩ := hz; rw [hχ_ball v hv]; exact ⟨b.nonneg, b.le_one⟩
    · rw [hχ_out z hz]; exact ⟨le_rfl, zero_le_one⟩
  · rw [← hzv, hχ_ball v (Metric.ball_subset_ball hr₁₂.le hv)]
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)

end TorusBall

/-! ### Non-vacuity witnesses -/

section Witnesses

open scoped FlatTorus

/-- Non-vacuity witness on `UnitAddTorus (Fin (n + 1))` for every `n : ℕ` (in particular
`UnitAddTorus (Fin 1)` and `UnitAddTorus (Fin 2)`): the flat metric has scalar curvature `0`, total
Riemannian volume `1`, the constant function `1` has zero Laplacian, and the smooth Fourier mode
`z ↦ (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) z).re` has nonzero Laplacian `-(2π)²` at `0`. -/
theorem exists_flatTorus_witness_succ (n : ℕ) :
    (flatMetric (n + 1)).scalarCurvature 0 = 0 ∧
    TauCeti.riemannianTotalVolume (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ 𝓘(ℝ))
      (UnitAddTorus (Fin (n + 1))) = 1 ∧
    laplaceBeltrami (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ 𝓘(ℝ))
      (fun _ : UnitAddTorus (Fin (n + 1)) ↦ (1 : ℝ)) 0 = 0 ∧
    ∃ u : UnitAddTorus (Fin (n + 1)) → ℝ,
      ContMDiff (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u ∧
      laplaceBeltrami (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ 𝓘(ℝ)) u 0 ≠ 0 := by
  classical
  refine ⟨scalarCurvature_flatMetric 0, riemannianTotalVolume_flatMetric,
    laplaceBeltrami_const _ 1 0, ?_⟩
  let k₀ : Fin (n + 1) → ℤ := Pi.single (0 : Fin (n + 1)) (1 : ℤ)
  let u : UnitAddTorus (Fin (n + 1)) → ℝ := fun z ↦ (UnitAddTorus.mFourier k₀ z).re
  have hu_comp : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      u (ofEuclidean (n + 1) x) = Real.cos (2 * π * x.ofLp 0) := fun x ↦ by
    have hprod : ∏ i : Fin (n + 1), AddCircle.fourier (k₀ i) (ofEuclidean (n + 1) x i) =
        AddCircle.fourier (1 : ℤ) (ofEuclidean (n + 1) x 0) := by
      rw [Finset.prod_eq_single (0 : Fin (n + 1))]
      · simp [k₀]
      · intro i _ hi; simp [k₀, Pi.single_eq_of_ne hi]
      · simp
    simp only [u, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [hprod]
    simp only [ofEuclidean_apply, AddCircle.fourier_coe_apply, Int.cast_one]
    rw [show (2 * ↑π * Complex.I * 1 * ↑(x.ofLp 0) / ↑(1 : ℝ) : ℂ) =
        ↑(2 * π * x.ofLp 0) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1))).comp
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap
  have hfun : u ∘ ofEuclidean (n + 1) =
      fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.cos (2 * π * L x) := funext hu_comp
  have hu_smooth : ContMDiff (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u := by
    rw [contMDiff_iff_contDiff_comp_ofEuclidean, hfun]
    exact Real.contDiff_cos.comp (contDiff_const.mul L.contDiff)
  refine ⟨u, hu_smooth, ?_⟩
  rw [show (0 : UnitAddTorus (Fin (n + 1))) = ofEuclidean (n + 1) 0 from ofEuclidean_zero.symm,
    laplaceBeltrami_ofEuclidean ((hu_smooth.of_le (by simp)).contMDiffAt), hfun,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  have h1 : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      HasFDerivAt (fun x ↦ Real.cos (2 * π * L x)) ((-Real.sin (2 * π * L y) * (2 * π)) • L) y :=
    fun y ↦ by
      have hcos := (Real.hasDerivAt_cos (2 * π * L y)).comp_hasFDerivAt y
        (L.hasFDerivAt.const_mul (2 * π))
      rwa [smul_smul] at hcos
  have hf1 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.cos (2 * π * L x)) =
      fun y ↦ (-Real.sin (2 * π * L y) * (2 * π)) • L := funext fun y ↦ (h1 y).fderiv
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (-Real.sin (2 * π * L y) * (2 * π)) • L)
      ((((-Real.cos (2 * π * L 0) * (2 * π)) * (2 * π)) • L).smulRight L) 0 := by
    have hs := ((Real.hasDerivAt_sin (2 * π * L 0)).neg.mul_const (2 * π)).comp_hasFDerivAt 0
      (L.hasFDerivAt.const_mul (2 * π))
    rw [smul_smul] at hs
    exact hs.smul_const L
  have hterm : ∀ i : Fin (n + 1),
      iteratedFDeriv ℝ 2 (fun x ↦ Real.cos (2 * π * L x)) 0
        ![(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i,
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i] =
        if i = 0 then -((2 * π) * (2 * π)) else 0 := fun i ↦ by
    rw [iteratedFDeriv_two_apply, hf1, h2.fderiv]
    have hvec0 : ![(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i,
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i] 0 =
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i := rfl
    have hvec1 : ![(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i,
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i] 1 =
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i := rfl
    rw [hvec0, hvec1, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply]
    have hLb : L ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i) = if i = 0 then 1 else 0 := by
      simp [L, EuclideanSpace.basisFun_apply, eq_comm]
    rw [map_zero, hLb]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact neg_ne_zero.2 (by positivity)

/-- Concrete non-vacuity witness on `UnitAddTorus (Fin 1)`. -/
theorem exists_flatTorus_witness :
    (flatMetric 1).scalarCurvature 0 = 0 ∧
    TauCeti.riemannianTotalVolume (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      (UnitAddTorus (Fin 1)) = 1 ∧
    laplaceBeltrami (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) 0 = 0 ∧
    ∃ u : UnitAddTorus (Fin 1) → ℝ,
      ContMDiff (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u ∧
      laplaceBeltrami (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) u 0 ≠ 0 :=
  exists_flatTorus_witness_succ 0

end Witnesses

end UnitAddTorus
