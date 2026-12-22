module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Disjointed
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Flat Lattice Tori and the Hexagonal Torus

For `n : ℕ` and any continuous linear equivalence
`B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`, this module constructs the flat
Riemannian `n`-torus `UnitAddTorus.LatticeTorus B = ℝⁿ / B(ℤⁿ)` by descending the standard
Euclidean metric along the lattice covering map `UnitAddTorus.ofLattice B` and packaging the
resulting `ContMDiffRiemannianMetric` via `TauCeti.WithMetric`. It establishes the smooth local
Riemannian isometry property of the universal covering homomorphism `mkLatticeTorus B`, vanishing
scalar curvature and Euler characteristic, the exact lattice-coset quotient distance formula and
its attainment, isometric ball embeddings below half the lattice systole, local measure
preservation and fundamental-domain integration formulas, total Riemannian volume `|det B|`, and
the concrete two-dimensional aspect-ratio and regular hexagonal flat tori (`HexagonalTorus`).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `UnitAddTorus.ofLattice`: covering map `ℝⁿ → UnitAddTorus (Fin n)` given by
  `x ↦ ofEuclidean n (B.symm x)` with kernel `B(ℤⁿ)`.
* `UnitAddTorus.isLocalDiffeomorph_ofLattice`: `ofLattice B` is a `C^k` local diffeomorphism for
  every `k : ℕ∞ω`.
* `UnitAddTorus.latticeMetric`: flat `ContMDiffRiemannianMetric` on `UnitAddTorus (Fin n)`
  descended from Euclidean `ℝⁿ` along `ofLattice B`.
* `UnitAddTorus.LatticeTorus`: the smooth compact connected Riemannian manifold
  `TauCeti.WithMetric (latticeMetric B)` equipped with its induced `MetricSpace`,
  `IsRiemannianManifold`, and `TauCeti.FiniteCWType` instances.
* `UnitAddTorus.mkLatticeTorus`: additive universal covering homomorphism
  `EuclideanSpace ℝ (Fin n) →+ LatticeTorus B`, proved to be a surjective smooth local Riemannian
  isometry (`isLocalRiemannianIsometry_mkLatticeTorus`).
* `UnitAddTorus.scalarCurvature_latticeTorus`, `UnitAddTorus.eulerChar_latticeTorus`: vanishing
  scalar curvature and Euler characteristic (`[NeZero n]`) of `LatticeTorus B`.
* `UnitAddTorus.dist_mkLatticeTorus`, `UnitAddTorus.exists_dist_mkLatticeTorus_eq`: exact
  quotient distance formula `dist (mkLatticeTorus B x) (mkLatticeTorus B y) = ⨅ z : Fin n → ℤ,
  ‖x - y - B ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (z i : ℝ)))‖` and attainment.
* `UnitAddTorus.latticeSystole`, `UnitAddTorus.injOn_mkLatticeTorus_closedBall`,
  `UnitAddTorus.injOn_mkLatticeTorus_ball`, `UnitAddTorus.image_mkLatticeTorus_ball`,
  `UnitAddTorus.dist_mkLatticeTorus_eq_norm_of_mem_closedBall`: systole and isometric Euclidean
  ball embeddings into `LatticeTorus B`.
* `UnitAddTorus.map_volume_restrict_mkLatticeTorus_of_injOn`,
  `UnitAddTorus.integral_latticeTorus_eq_setIntegral_image_unitCube`,
  `UnitAddTorus.integral_latticeTorus_eq_abs_det_mul_setIntegral_unitCube`,
  `UnitAddTorus.riemannianTotalVolume_latticeTorus`: pushforward of Lebesgue measure on injective
  measurable domains, fundamental-domain integration over `B '' unitCube n`, and total volume
  `|LinearMap.det B.toLinearMap|`.
* `UnitAddTorus.hexAspectCLE`, `UnitAddTorus.hexBasisCLE`, `UnitAddTorus.HexagonalTorus`,
  `UnitAddTorus.riemannianTotalVolume_hexagonalTorus`, `UnitAddTorus.eulerChar_hexagonalTorus`,
  `UnitAddTorus.latticeSystole_hexBasisCLE`: concrete 2D hexagonal flat tori.

## References

* Jack Edward Tisdell, Rustum Choksi, Xin Yang Lu, *On the Number of Defects in Optimal
  Quantizers on Closed Surfaces: The Hexagonal Torus*, arXiv:2503.22680 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Function MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold NNReal PiLp Real Topology

namespace UnitAddTorus

/-! ### Lattice covering map onto `UnitAddTorus (Fin n)` -/

section LatticeCovering

variable {n : ℕ} (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The covering map `ℝⁿ → UnitAddTorus (Fin n)` associated with a lattice basis
`B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`, defined by
`x ↦ ofEuclidean n (B.symm x)` so that its kernel is `B(ℤⁿ)`. -/
def ofLattice (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  ofEuclidean n (B.symm x)

/-- Unapplied definition lemma for `UnitAddTorus.ofLattice`. -/
theorem ofLattice_def : ofLattice B = fun x ↦ ofEuclidean n (B.symm x) := (rfl)

/-- Pointwise evaluation of `UnitAddTorus.ofLattice`. -/
theorem ofLattice_eq_ofEuclidean (x : EuclideanSpace ℝ (Fin n)) :
    ofLattice B x = ofEuclidean n (B.symm x) := (rfl)

@[simp] theorem ofLattice_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ofLattice B x i = ((B.symm x).ofLp i : UnitAddCircle) := by
  rw [ofLattice, ofEuclidean_apply]

@[simp] theorem ofLattice_zero : ofLattice B 0 = 0 := by simp [ofLattice]

@[simp] theorem ofLattice_add (x y : EuclideanSpace ℝ (Fin n)) :
    ofLattice B (x + y) = ofLattice B x + ofLattice B y := by simp [ofLattice]

@[simp] theorem ofLattice_sub (x y : EuclideanSpace ℝ (Fin n)) :
    ofLattice B (x - y) = ofLattice B x - ofLattice B y := by simp [ofLattice]

@[simp] theorem ofLattice_neg (x : EuclideanSpace ℝ (Fin n)) :
    ofLattice B (-x) = -ofLattice B x := by simp [ofLattice]

@[simp] theorem ofLattice_apply_self (u : EuclideanSpace ℝ (Fin n)) :
    ofLattice B (B u) = ofEuclidean n u := by simp [ofLattice]

/-- A vector `x ∈ ℝⁿ` lies in the kernel of `ofLattice B` if and only if `x` belongs to the
period lattice `{B ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (z i : ℝ))) | z : Fin n → ℤ}`.
-/
theorem ofLattice_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) :
    ofLattice B x = 0 ↔
      ∃ z : Fin n → ℤ, x = B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ)) := by
  constructor
  · intro hx
    have hcoord : ∀ i : Fin n, ∃ k : ℤ, (B.symm x).ofLp i = (k : ℝ) := fun i ↦ by
      have hi : ((B.symm x).ofLp i : AddCircle (1 : ℝ)) = 0 := by simpa using congrFun hx i
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hi)
      exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
    choose z hz using hcoord
    exact ⟨z, B.symm.injective <| by
      rw [B.symm_apply_apply]
      exact (EuclideanSpace.equiv (Fin n) ℝ).injective (funext hz)⟩
  · rintro ⟨z, rfl⟩
    ext i
    rw [ofLattice_apply_self, ofEuclidean_apply]
    change ((z i : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨z i, by simp [zsmul_eq_mul]⟩

/-- Two vectors in `ℝⁿ` have the same image under `ofLattice B` if and only if their difference
lies in the period lattice `B(ℤⁿ)`. -/
theorem ofLattice_eq_iff (x y : EuclideanSpace ℝ (Fin n)) :
    ofLattice B x = ofLattice B y ↔
      ∃ z : Fin n → ℤ, x - y = B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ)) := by
  rw [← sub_eq_zero, ← ofLattice_sub, ofLattice_eq_zero_iff]

/-- The lattice covering map `ofLattice B` is surjective. -/
theorem surjective_ofLattice : Surjective (ofLattice B) :=
  (surjective_ofEuclidean n).comp B.symm.surjective

/-- The lattice covering map `ofLattice B` is continuous. -/
theorem continuous_ofLattice : Continuous (ofLattice B) :=
  (continuous_ofEuclidean n).comp B.symm.continuous

/-- The lattice covering map `ofLattice B` is `C^k` for every smoothness exponent `k : ℕ∞ω`. -/
theorem contMDiff_ofLattice (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k
      (ofLattice B) :=
  (contMDiff_ofEuclidean k).comp B.symm.toContinuousLinearMap.contMDiff

/-- At every `x ∈ ℝⁿ`, `ofLattice B` has manifold derivative
`(EuclideanSpace.equiv (Fin n) ℝ) ∘L B.symm`. -/
@[simp]
theorem hasMFDerivAt_ofLattice (x : EuclideanSpace ℝ (Fin n)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofLattice B) x
      ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
        B.symm.toContinuousLinearMap) :=
  (hasMFDerivAt_ofEuclidean (B.symm x)).comp x B.symm.toContinuousLinearMap.hasMFDerivAt

/-- The manifold derivative of `ofLattice B` at `x` sends `v` to `(B.symm v).ofLp`. -/
@[simp]
theorem mfderiv_ofLattice_apply (x v : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofLattice B) x v = (B.symm v).ofLp := by
  rw [(hasMFDerivAt_ofLattice B x).mfderiv]; rfl

/-- The lattice covering map `ofLattice B` is a `C^k` local diffeomorphism for all `k : ℕ∞ω`. -/
theorem isLocalDiffeomorph_ofLattice (k : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k (ofLattice B) := fun x ↦ by
  let ΦB : EuclideanSpace ℝ (Fin n) ≃ₘ^k⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := B.symm.toEquiv
      contMDiff_toFun := B.symm.toContinuousLinearMap.contMDiff
      contMDiff_invFun := B.toContinuousLinearMap.contMDiff }
  exact (ΦB.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorph_ofEuclidean k (B.symm x))

end LatticeCovering

/-! ### Descended lattice Riemannian metric, `LatticeTorus`, and `mkLatticeTorus` -/

section LatticeMetric

variable {n : ℕ} (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))

private theorem latticeMetric_compat (x x' : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
    (v' w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x') :
    ofLattice B x = ofLattice B x' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofLattice B) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofLattice B) x' v' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofLattice B) x w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofLattice B) x' w' →
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).inner x v w =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).inner
        x' v' w' := by
  intro _ hv hw
  have hv' : (v : EuclideanSpace ℝ (Fin n)) = (v' : EuclideanSpace ℝ (Fin n)) :=
    B.symm.injective <| (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofLattice_apply B x v).symm.trans (hv.trans (mfderiv_ofLattice_apply B x' v'))
  have hw' : (w : EuclideanSpace ℝ (Fin n)) = (w' : EuclideanSpace ℝ (Fin n)) :=
    B.symm.injective <| (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofLattice_apply B x w).symm.trans (hw.trans (mfderiv_ofLattice_apply B x' w'))
  simp only [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) =
    inner ℝ (v' : EuclideanSpace ℝ (Fin n)) (w' : EuclideanSpace ℝ (Fin n))
  exact congrArg₂ (inner ℝ) hv' hw'

/-- The flat smooth Riemannian metric on `UnitAddTorus (Fin n)` obtained by descending the
standard Euclidean metric on `ℝⁿ` along the lattice covering map `ofLattice B`. -/
def latticeMetric (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞ (Fin n → ℝ)
      (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).descend
    (isLocalDiffeomorph_ofLattice B (∞ + 1)) (surjective_ofLattice B) (latticeMetric_compat B)

/-- In `latticeMetric B`, the inner product of tangent vectors `v, w : Fin n → ℝ` equals the
Euclidean inner product of `B v` and `B w`. -/
@[simp]
theorem latticeMetric_inner (x : UnitAddTorus (Fin n)) (v w : Fin n → ℝ) :
    (latticeMetric B).inner x v w =
      inner ℝ (B ((EuclideanSpace.equiv (Fin n) ℝ).symm v))
        (B ((EuclideanSpace.equiv (Fin n) ℝ).symm w)) := by
  obtain ⟨y, rfl⟩ := surjective_ofLattice B x
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y :=
    B ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
  let wE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y :=
    B ((EuclideanSpace.equiv (Fin n) ℝ).symm w)
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofLattice B) y vE = v := by
    rw [mfderiv_ofLattice_apply, B.symm_apply_apply]; rfl
  have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofLattice B) y wE = w := by
    rw [mfderiv_ofLattice_apply, B.symm_apply_apply]; rfl
  have hdesc := Bundle.ContMDiffRiemannianMetric.descend_inner_mfderiv
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top)
    (isLocalDiffeomorph_ofLattice B (∞ + 1)) (surjective_ofLattice B) (latticeMetric_compat B)
    y vE wE
  rw [hv, hw, Bundle.ContMDiffRiemannianMetric.ofLE_inner] at hdesc
  rw [latticeMetric, hdesc]; rfl

/-- The flat lattice metric `latticeMetric B` on `UnitAddTorus (Fin n)` has scalar curvature `0`.
-/
@[simp]
theorem scalarCurvature_latticeMetric (x : UnitAddTorus (Fin n)) :
    (latticeMetric B).scalarCurvature x = 0 := by
  obtain ⟨y, rfl⟩ := surjective_ofLattice B x
  rw [latticeMetric, Bundle.ContMDiffRiemannianMetric.scalarCurvature_descend,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top)
      (by rw [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl),
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space]

/-- The flat Riemannian `n`-torus `ℝⁿ / B(ℤⁿ)`, realized as `TauCeti.WithMetric (latticeMetric B)`
so that it carries a canonical smooth Riemannian bundle, Borel `σ`-algebra, and Riemannian metric
distance. -/
abbrev LatticeTorus (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) : Type :=
  TauCeti.WithMetric (latticeMetric B)

/-- Additive commutative group structure on `LatticeTorus B` transported from
`UnitAddTorus (Fin n)`. -/
instance instAddCommGroupLatticeTorus : AddCommGroup (LatticeTorus B) :=
  let _zero : Zero (LatticeTorus B) := ⟨TauCeti.WithMetric.toWithMetric (latticeMetric B) 0⟩
  let _add : Add (LatticeTorus B) :=
    ⟨fun p q ↦ TauCeti.WithMetric.toWithMetric (latticeMetric B) (p.ofWithMetric + q.ofWithMetric)⟩
  let _neg : Neg (LatticeTorus B) :=
    ⟨fun p ↦ TauCeti.WithMetric.toWithMetric (latticeMetric B) (-p.ofWithMetric)⟩
  let _sub : Sub (LatticeTorus B) :=
    ⟨fun p q ↦ TauCeti.WithMetric.toWithMetric (latticeMetric B) (p.ofWithMetric - q.ofWithMetric)⟩
  let _nsmul : SMul ℕ (LatticeTorus B) :=
    ⟨fun m p ↦ TauCeti.WithMetric.toWithMetric (latticeMetric B) (m • p.ofWithMetric)⟩
  let _zsmul : SMul ℤ (LatticeTorus B) :=
    ⟨fun m p ↦ TauCeti.WithMetric.toWithMetric (latticeMetric B) (m • p.ofWithMetric)⟩
  TauCeti.WithMetric.ofWithMetric_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem ofWithMetric_latticeTorus_zero : (0 : LatticeTorus B).ofWithMetric = 0 := (rfl)

@[simp] theorem ofWithMetric_latticeTorus_add (p q : LatticeTorus B) :
    (p + q).ofWithMetric = p.ofWithMetric + q.ofWithMetric := (rfl)

@[simp] theorem ofWithMetric_latticeTorus_neg (p : LatticeTorus B) :
    (-p).ofWithMetric = -p.ofWithMetric := (rfl)

@[simp] theorem ofWithMetric_latticeTorus_sub (p q : LatticeTorus B) :
    (p - q).ofWithMetric = p.ofWithMetric - q.ofWithMetric := (rfl)

/-- Topological additive group structure on `LatticeTorus B`. -/
instance instIsTopologicalAddGroupLatticeTorus : IsTopologicalAddGroup (LatticeTorus B) where
  continuous_add := continuous_induced_rng.2 <|
    (TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_fst).add
      (TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_snd)
  continuous_neg := continuous_induced_rng.2
    (continuous_neg.comp TauCeti.WithMetric.continuous_ofWithMetric)

/-- `LatticeTorus B` is Hausdorff. -/
instance instT2SpaceLatticeTorus : T2Space (LatticeTorus B) :=
  (TauCeti.WithMetric.homeomorph (latticeMetric B)).symm.t2Space

/-- `LatticeTorus B` is second-countable. -/
instance instSecondCountableTopologyLatticeTorus : SecondCountableTopology (LatticeTorus B) :=
  (TauCeti.WithMetric.homeomorph (latticeMetric B)).secondCountableTopology

/-- `LatticeTorus B` is connected. -/
instance instConnectedSpaceLatticeTorus : ConnectedSpace (LatticeTorus B) :=
  (TauCeti.WithMetric.homeomorph (latticeMetric B)).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph (latticeMetric B)).symm.continuous

/-- `MetricSpace` structure on `LatticeTorus B` induced by its flat Riemannian metric. -/
@[reducible] instance instMetricSpaceLatticeTorus : MetricSpace (LatticeTorus B) :=
  TauCeti.MetricSpace.ofRiemannianMetric
    (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (LatticeTorus B)

/-- `LatticeTorus B` satisfies the `IsRiemannianManifold` distance compatibility predicate. -/
instance instIsRiemannianManifoldLatticeTorus :
    IsRiemannianManifold (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (LatticeTorus B) :=
  ⟨fun _ _ ↦ rfl⟩

/-- `LatticeTorus B` has finite CW type via its homeomorphism with `UnitAddTorus (Fin n)`. -/
instance instFiniteCWTypeLatticeTorus : TauCeti.FiniteCWType (LatticeTorus B) :=
  (TauCeti.WithMetric.homeomorph (latticeMetric B)).finiteCWType

/-- The canonical additive covering homomorphism `ℝⁿ →+ LatticeTorus B` sending `x` to
`TauCeti.WithMetric.toWithMetric (latticeMetric B) (ofLattice B x)`. -/
def mkLatticeTorus (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →+ LatticeTorus B where
  toFun x := TauCeti.WithMetric.toWithMetric (latticeMetric B) (ofLattice B x)
  map_zero' := TauCeti.WithMetric.ofWithMetric_injective (by simp)
  map_add' x y := TauCeti.WithMetric.ofWithMetric_injective (by simp)

/-- Unapplied definition lemma for `UnitAddTorus.mkLatticeTorus`. -/
theorem mkLatticeTorus_def : ⇑(mkLatticeTorus B) =
    fun x ↦ TauCeti.WithMetric.toWithMetric (latticeMetric B) (ofLattice B x) := (rfl)

/-- Pointwise evaluation of `UnitAddTorus.mkLatticeTorus`. -/
theorem mkLatticeTorus_apply (x : EuclideanSpace ℝ (Fin n)) :
    mkLatticeTorus B x = TauCeti.WithMetric.toWithMetric (latticeMetric B) (ofLattice B x) := (rfl)

@[simp] theorem ofWithMetric_mkLatticeTorus (x : EuclideanSpace ℝ (Fin n)) :
    (mkLatticeTorus B x).ofWithMetric = ofLattice B x := (rfl)

/-- Every lattice vector `B z` (`z ∈ ℤⁿ`) lies in the kernel of `mkLatticeTorus B`. -/
theorem mkLatticeTorus_latticeVec (z : Fin n → ℤ) :
    mkLatticeTorus B (B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))) = 0 :=
  TauCeti.WithMetric.ofWithMetric_injective <| by
    rw [ofWithMetric_mkLatticeTorus, ofWithMetric_latticeTorus_zero]
    exact (ofLattice_eq_zero_iff B _).2 ⟨z, rfl⟩

/-- Kernel characterization for `mkLatticeTorus B`. -/
theorem mkLatticeTorus_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) :
    mkLatticeTorus B x = 0 ↔
      ∃ z : Fin n → ℤ, x = B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ)) := by
  rw [← TauCeti.WithMetric.ofWithMetric_inj, ofWithMetric_mkLatticeTorus,
    ofWithMetric_latticeTorus_zero, ofLattice_eq_zero_iff]

/-- Equality characterization for `mkLatticeTorus B` modulo `B(ℤⁿ)`. -/
theorem mkLatticeTorus_eq_iff (x y : EuclideanSpace ℝ (Fin n)) :
    mkLatticeTorus B x = mkLatticeTorus B y ↔
      ∃ z : Fin n → ℤ, x - y = B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ)) := by
  rw [← sub_eq_zero, ← map_sub, mkLatticeTorus_eq_zero_iff]

/-- The covering homomorphism `mkLatticeTorus B` is surjective. -/
theorem surjective_mkLatticeTorus : Surjective (mkLatticeTorus B) := fun p ↦ by
  obtain ⟨x, hx⟩ := surjective_ofLattice B p.ofWithMetric
  exact ⟨x, TauCeti.WithMetric.ofWithMetric_injective hx⟩

/-- The covering homomorphism `mkLatticeTorus B` is continuous. -/
theorem continuous_mkLatticeTorus : Continuous (mkLatticeTorus B) :=
  TauCeti.WithMetric.continuous_toWithMetric.comp (continuous_ofLattice B)

/-- The covering homomorphism `mkLatticeTorus B` is `C^k` for all `k : ℕ∞ω`. -/
theorem contMDiff_mkLatticeTorus (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k
      (mkLatticeTorus B) :=
  TauCeti.WithMetric.contMDiff_toWithMetric.comp (contMDiff_ofLattice B k)

/-- Manifold derivative of `mkLatticeTorus B` at `x ∈ ℝⁿ`. -/
theorem hasMFDerivAt_mkLatticeTorus (x : EuclideanSpace ℝ (Fin n)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (mkLatticeTorus B) x
      ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
        B.symm.toContinuousLinearMap) :=
  ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (ofLattice B x)).comp x
    (hasMFDerivAt_ofLattice B x)).congr_mfderiv (ContinuousLinearMap.id_comp _)

/-- Applying `mfderiv` of `mkLatticeTorus B` to `v ∈ ℝⁿ` yields `(B.symm v).ofLp`. -/
@[simp]
theorem mfderiv_mkLatticeTorus_apply (x v : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (mkLatticeTorus B) x v = (B.symm v).ofLp := by
  rw [(hasMFDerivAt_mkLatticeTorus B x).mfderiv]; rfl

/-- `mkLatticeTorus B` is a `C^k` local diffeomorphism for every `k : ℕ∞ω`. -/
theorem isLocalDiffeomorph_mkLatticeTorus (k : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k (mkLatticeTorus B) := fun x ↦ by
  have hd :=
    (TauCeti.WithMetric.diffeomorph (latticeMetric B) k).symm.isLocalDiffeomorph (ofLattice B x)
  rw [TauCeti.WithMetric.coe_diffeomorph_symm] at hd
  exact (isLocalDiffeomorph_ofLattice B k x).comp _ _ hd

/-- **Universal covering isometry.** The map `mkLatticeTorus B : ℝⁿ → LatticeTorus B` is a smooth
local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_mkLatticeTorus :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (mkLatticeTorus B) where
  contMDiff := contMDiff_mkLatticeTorus B ∞
  isInvertible_mfderiv := (isLocalDiffeomorph_mkLatticeTorus B ∞).isInvertible_mfderiv (by simp)
  inner_mfderiv x v w := by
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have hv := mfderiv_mkLatticeTorus_apply B x v
    have hw := mfderiv_mkLatticeTorus_apply B x w
    change (latticeMetric B).inner (mkLatticeTorus B x).ofWithMetric
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (mkLatticeTorus B) x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (mkLatticeTorus B) x w) = inner ℝ v w
    rw [hv, hw, ofWithMetric_mkLatticeTorus, latticeMetric_inner]
    exact congrArg₂ (inner ℝ)
      (B.apply_symm_apply (v : EuclideanSpace ℝ (Fin n)))
      (B.apply_symm_apply (w : EuclideanSpace ℝ (Fin n)))

/-- `LatticeTorus B` has identically zero Levi-Civita scalar curvature. -/
@[simp]
theorem scalarCurvature_latticeTorus (p : LatticeTorus B) :
    (leviCivitaConnection (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (LatticeTorus B)).scalarCurvature p = 0 := by
  obtain ⟨x, rfl⟩ := surjective_mkLatticeTorus B p
  rw [(isLocalRiemannianIsometry_mkLatticeTorus B).scalarCurvature_map,
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space]

/-- For every `n ≥ 1`, `LatticeTorus B` has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_latticeTorus [NeZero n] :
    TauCeti.eulerChar (LatticeTorus B) = 0 := by
  rw [(TauCeti.WithMetric.homeomorph (latticeMetric B)).eulerChar_eq]
  exact TauCeti.eulerChar_torus (fun _ : Fin n ↦ (1 : ℝ))

end LatticeMetric

/-! ### Exact quotient distance formula and attainment -/

section Distance

variable {n : ℕ} (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))

private abbrev latticeVec (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))

private lemma latticeVec_zero : latticeVec B 0 = 0 := by
  simp only [latticeVec]
  convert map_zero B
  ext i; simp

/-- Every lattice coset representative yields an upper bound on the Riemannian distance in
`LatticeTorus B`. -/
theorem dist_mkLatticeTorus_le (x y : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    dist (mkLatticeTorus B x) (mkLatticeTorus B y) ≤
      ‖x - y - B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖ := by
  let b := y + latticeVec B z
  have hb : mkLatticeTorus B b = mkLatticeTorus B y := by
    dsimp only [b]
    rw [map_add, mkLatticeTorus_latticeVec, add_zero]
  have hedist : edist (mkLatticeTorus B x) (mkLatticeTorus B b) ≤ ENNReal.ofReal ‖b - x‖ := by
    refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (fun w _ ↦ (contMDiff_mkLatticeTorus B 1).contMDiffAt) fun w _ ↦ ?_
    have hiso := (isLocalRiemannianIsometry_mkLatticeTorus B).inner_mfderiv w (b - x) (b - x)
    have hsq : ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (mkLatticeTorus B) w (b - x)‖ ^ 2 =
        ‖b - x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact hiso
    exact le_of_eq <| (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  rw [← hb, dist_edist]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  have hnorm : ‖b - x‖ = ‖x - y - latticeVec B z‖ := by
    rw [← norm_neg]; exact congrArg norm (by simp [b]; abel)
  rwa [hnorm] at hle

/-- Lifting a `C¹` curve on `[0, 1]` from `LatticeTorus B` to Euclidean space `ℝⁿ` starting at a
chosen preimage `x`, preserving `C¹` regularity and arc length. -/
private theorem exists_lift_curve_mkLatticeTorus {γ : ℝ → LatticeTorus B}
    {x : EuclideanSpace ℝ (Fin n)} (hγ0 : γ 0 = mkLatticeTorus B x)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 1 γ (Icc 0 1)) :
    ∃ Γ : ℝ → EuclideanSpace ℝ (Fin n),
      Γ 0 = x ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mkLatticeTorus B (Γ t) = γ t) ∧
      CMDiff[Icc 0 1] 1 Γ ∧
      Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Γ 0 1 =
        Manifold.pathELength (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) γ 0 1 := by
  have hγ_cont : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
  let γI : C(unitInterval, UnitAddTorus (Fin n)) :=
    ⟨fun t ↦ (γ t).ofWithMetric,
      TauCeti.WithMetric.continuous_ofWithMetric.comp
        (hγ_cont.comp_continuous continuous_subtypeVal fun t ↦ t.property)⟩
  have hγ0_i : ∀ i : Fin n,
      ((ContinuousMap.eval i).comp γI) 0 = ((B.symm x).ofLp i : AddCircle (1 : ℝ)) := fun i ↦ by
    change (γ (0 : ℝ)).ofWithMetric i = ((B.symm x).ofLp i : AddCircle (1 : ℝ))
    rw [hγ0, ofWithMetric_mkLatticeTorus, ofLattice_apply]
  let Γcoord : Fin n → C(unitInterval, ℝ) := fun i ↦
    (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
      ((ContinuousMap.eval i).comp γI) ((B.symm x).ofLp i) (hγ0_i i)
  let Γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ Γcoord i (projIcc 0 1 zero_le_one t))
  have hΓ_cont : Continuous Γ :=
    B.continuous.comp <| (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ (Γcoord i).continuous.comp continuous_projIcc
  have hΓ0 : Γ 0 = x := by
    have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by ext; simp
    have hvec : ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
        Γcoord i (projIcc 0 1 zero_le_one 0)) = B.symm x := by
      apply (EuclideanSpace.equiv (Fin n) ℝ).injective
      ext i
      change Γcoord i (projIcc 0 1 zero_le_one 0) = (B.symm x).ofLp i
      rw [h0]
      exact (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero _ _ _
    dsimp only [Γ]
    rw [hvec, B.apply_symm_apply]
  have hΓ_lifts : ∀ t ∈ Icc (0 : ℝ) 1, mkLatticeTorus B (Γ t) = γ t := fun t ht ↦ by
    apply TauCeti.WithMetric.ofWithMetric_injective
    rw [ofWithMetric_mkLatticeTorus]
    ext i
    rw [ofLattice_apply]
    dsimp only [Γ]
    rw [B.symm_apply_apply]
    change (Γcoord i (projIcc 0 1 zero_le_one t) : AddCircle (1 : ℝ)) = (γ t).ofWithMetric i
    have hl := congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
      ((ContinuousMap.eval i).comp γI) ((B.symm x).ofLp i) (hγ0_i i)) ⟨t, ht⟩
    simpa [Γcoord, γI, projIcc_of_mem zero_le_one ht] using hl
  have hΓ_cmdiff : CMDiff[Icc 0 1] 1 Γ := fun t ht ↦ by
    obtain ⟨W, hW_nhds, hinjW⟩ :=
      (isLocalDiffeomorph_mkLatticeTorus B 1 (Γ t)).exists_mem_nhds_injOn
    obtain ⟨U, hUW, hU_open, hΓtU⟩ := mem_nhds_iff.1 hW_nhds
    let Φ :=
      ((isLocalDiffeomorph_mkLatticeTorus B 1).isLocalDiffeomorphOn U).partialDiffeomorphOfInjOn
        hU_open (hinjW.mono hUW)
    have hev : Γ =ᶠ[𝓝[Icc 0 1] t] Φ.symm ∘ γ := by
      filter_upwards [hΓ_cont.continuousWithinAt.preimage_mem_nhdsWithin (hU_open.mem_nhds hΓtU),
        self_mem_nhdsWithin] with s hsU hsI
      have h1 : Φ (Γ s) = γ s := by
        rw [IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
        exact hΓ_lifts s hsI
      rw [Function.comp_apply, ← h1]
      exact (Φ.toPartialEquiv.left_inv (by simpa [Φ] using hsU)).symm
    have hΦt : γ t ∈ Φ.target := by
      rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, ← hΓ_lifts t ht]
      exact ⟨Γ t, hΓtU, rfl⟩
    have hsymm : ContMDiffAt (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 Φ.symm (γ t) :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hΦt)
    have hEq_t : (Φ.symm ∘ γ) t = Γ t := by
      rw [Function.comp_apply, ← hΓ_lifts t ht]
      have : mkLatticeTorus B (Γ t) = Φ (Γ t) := by simp [Φ]
      rw [this]
      exact Φ.toPartialEquiv.left_inv (by simpa [Φ] using hΓtU)
    exact (hsymm.comp_contMDiffWithinAt t (hγ t ht)).congr_of_eventuallyEq hev hEq_t.symm
  have hcast_norm : ∀ {p q : LatticeTorus B} (hpq : p = q)
      (u : TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) p),
      ‖tangentSpaceCast (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) p q u‖ = ‖u‖ := by
    rintro p q rfl u
    rfl
  have hlen : Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Γ 0 1 =
      Manifold.pathELength (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) γ 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hIcc_nhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    have hΓ_diff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Γ t :=
      ((hΓ_cmdiff t (Ioo_subset_Icc_self ht)).contMDiffAt hIcc_nhds).mdifferentiableAt one_ne_zero
    have heq_nhds : γ =ᶠ[𝓝 t] mkLatticeTorus B ∘ Γ :=
      Filter.eventually_of_mem hIcc_nhds fun s hs ↦ (hΓ_lifts s hs).symm
    have hcomp_has :=
      ((contMDiff_mkLatticeTorus B 1).contMDiffAt.mdifferentiableAt
        one_ne_zero).hasMFDerivAt.comp t hΓ_diff.hasMFDerivAt
    have hγ_has := hcomp_has.congr_of_eventuallyEq heq_nhds
    let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Γ t) :=
      mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Γ t 1
    have hiso := (isLocalRiemannianIsometry_mkLatticeTorus B).inner_mfderiv (Γ t) v v
    have hnorm_v : ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (mkLatticeTorus B) (Γ t) v‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact hiso
    have hnorm : ‖mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) γ t 1‖ = ‖v‖ := by
      rw [hγ_has.mfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hcast_norm (p := (mkLatticeTorus B ∘ Γ) t)
          (hΓ_lifts t (Ioo_subset_Icc_self ht)), hnorm_v]
    rw [← ofReal_norm, ← ofReal_norm, hnorm]
  exact ⟨Γ, hΓ0, hΓ_lifts, hΓ_cmdiff, hlen⟩

/-- **Attainment of the lattice coset minimum.** For any vector `w ∈ ℝⁿ`, there exists an integer
tuple `z₀ : Fin n → ℤ` minimizing `‖w - B z‖` over all `z : Fin n → ℤ`. -/
private theorem exists_min_norm_sub_latticeVec (w : EuclideanSpace ℝ (Fin n)) :
    ∃ z₀ : Fin n → ℤ, ∀ z : Fin n → ℤ, ‖w - latticeVec B z₀‖ ≤ ‖w - latticeVec B z‖ := by
  let R : ℝ := ‖B.symm.toContinuousLinearMap‖ * (2 * ‖w‖)
  let N : ℤ := ⌈R⌉ + 1
  let box : Set (Fin n → ℤ) := Set.univ.pi fun _ ↦ Icc (-N) N
  have hbox_fin : box.Finite := Set.Finite.pi fun _ ↦ finite_Icc (-N) N
  have hR_nonneg : 0 ≤ R := by positivity
  have h0_mem : (0 : Fin n → ℤ) ∈ box := fun _ _ ↦ by
    have hN : (0 : ℤ) ≤ N := by
      have : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg hR_nonneg
      omega
    simp only [Pi.zero_apply]
    exact ⟨by omega, hN⟩
  obtain ⟨z₀, _, hz₀_min⟩ :=
    hbox_fin.toFinset.exists_min_image (fun z ↦ ‖w - latticeVec B z‖)
      ⟨0, hbox_fin.mem_toFinset.2 h0_mem⟩
  refine ⟨z₀, fun z ↦ ?_⟩
  by_cases hz : z ∈ box
  · exact hz₀_min z (hbox_fin.mem_toFinset.2 hz)
  · have hz₀_le_w : ‖w - latticeVec B z₀‖ ≤ ‖w‖ := by
      have h0 := hz₀_min 0 (hbox_fin.mem_toFinset.2 h0_mem)
      rwa [latticeVec_zero B, sub_zero] at h0
    suffices hlt : ‖w‖ < ‖w - latticeVec B z‖ from le_trans hz₀_le_w hlt.le
    by_contra! hle
    apply hz
    intro i _
    have hBnorm : ‖latticeVec B z‖ ≤ 2 * ‖w‖ := by
      have h1 : ‖latticeVec B z‖ ≤ ‖w - latticeVec B z‖ + ‖w‖ := by
        simpa [sub_eq_add_neg, add_comm] using norm_sub_le w (w - latticeVec B z)
      linarith
    have hznorm : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)‖ ≤ R := calc
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)‖
        = ‖B.symm.toContinuousLinearMap (latticeVec B z)‖ := by simp [latticeVec]
      _ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖latticeVec B z‖ :=
          B.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ R := mul_le_mul_of_nonneg_left hBnorm (norm_nonneg _)
    have h1 : |(z i : ℝ)| ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)) i
    have hceil : |(z i : ℝ)| ≤ (N : ℝ) :=
      (h1.trans hznorm).trans ((Int.le_ceil R).trans (by exact_mod_cast Int.le_add_one le_rfl))
    exact abs_le.1 (by exact_mod_cast hceil)

/-- **Exact quotient distance formula on `LatticeTorus B`.** The Riemannian distance between
`mkLatticeTorus B x` and `mkLatticeTorus B y` equals the infimum of Euclidean distances from
`x - y` to the period lattice `B(ℤⁿ)`. -/
theorem dist_mkLatticeTorus (x y : EuclideanSpace ℝ (Fin n)) :
    dist (mkLatticeTorus B x) (mkLatticeTorus B y) =
      ⨅ z : Fin n → ℤ,
        ‖x - y - B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖ := by
  obtain ⟨z₀, hz₀⟩ := exists_min_norm_sub_latticeVec B (x - y)
  have hinf_eq : (⨅ z : Fin n → ℤ, ‖x - y - latticeVec B z‖) = ‖x - y - latticeVec B z₀‖ :=
    le_antisymm (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ z₀) (le_ciInf hz₀)
  change dist (mkLatticeTorus B x) (mkLatticeTorus B y) = ⨅ z : Fin n → ℤ, ‖x - y - latticeVec B z‖
  rw [hinf_eq]
  refine le_antisymm (dist_mkLatticeTorus_le B x y z₀) ?_
  have hedist : ENNReal.ofReal ‖x - y - latticeVec B z₀‖ ≤
      Manifold.riemannianEDist (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (mkLatticeTorus B x) (mkLatticeTorus B y) := by
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    obtain ⟨Γ, hΓ0, hΓ_lifts, hΓ_cmdiff, hlen⟩ :=
      exists_lift_curve_mkLatticeTorus B h0 hγ
    have hΓ1_eq : mkLatticeTorus B (Γ 1) = mkLatticeTorus B y :=
      (hΓ_lifts 1 ⟨zero_le_one, le_rfl⟩).trans h1
    obtain ⟨z, hz⟩ := (mkLatticeTorus_eq_iff B (Γ 1) y).1 hΓ1_eq
    have hnorm_eq : ‖Γ 0 - Γ 1‖ = ‖x - y - latticeVec B z‖ := by
      rw [hΓ0]
      exact congrArg norm (by
        have h1 : Γ 1 = latticeVec B z + y := sub_eq_iff_eq_add.1 hz
        rw [h1]; abel)
    calc ENNReal.ofReal ‖x - y - latticeVec B z₀‖
      _ ≤ ENNReal.ofReal ‖x - y - latticeVec B z‖ := ENNReal.ofReal_le_ofReal (hz₀ z)
      _ = ENNReal.ofReal ‖Γ 0 - Γ 1‖ := by rw [hnorm_eq]
      _ = edist (Γ 0) (Γ 1) := by rw [edist_dist, dist_eq_norm]
      _ ≤ Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Γ 0 1 :=
          TauCeti.IsRiemannianManifold.edist_le_pathELength hΓ_cmdiff zero_le_one
      _ = Manifold.pathELength (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) γ 0 1 := hlen
  rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist
    (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))]
  have hle := ENNReal.toReal_mono
    (TauCeti.Manifold.riemannianEDist_ne_top
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) _ _) hedist
  rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hle

/-- **Attainment of the quotient distance on `LatticeTorus B`.** For any `x, y ∈ ℝⁿ`, there exists
`z : Fin n → ℤ` realizing `dist (mkLatticeTorus B x) (mkLatticeTorus B y)`. -/
theorem exists_dist_mkLatticeTorus_eq (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ z : Fin n → ℤ,
      dist (mkLatticeTorus B x) (mkLatticeTorus B y) =
        ‖x - y - B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖ := by
  obtain ⟨z₀, hz₀⟩ := exists_min_norm_sub_latticeVec B (x - y)
  refine ⟨z₀, ?_⟩
  rw [dist_mkLatticeTorus]
  exact le_antisymm (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ z₀) (le_ciInf hz₀)

end Distance

/-! ### Lattice systole, embedded Euclidean balls, and Riemannian volume -/

section BallsAndVolume

variable {n : ℕ}

/-- The Euclidean systole of the period lattice `B(ℤⁿ)`: the infimum of `‖B z‖` over nonzero
integer vectors `z ∈ ℤⁿ \ {0}`. -/
def latticeSystole (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ z : {z : Fin n → ℤ // z ≠ 0},
    ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z.val i : ℝ))‖

variable (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))

/-- Unapplied definition lemma for `UnitAddTorus.latticeSystole`. -/
theorem latticeSystole_def :
    latticeSystole B =
      ⨅ z : {z : Fin n → ℤ // z ≠ 0},
        ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z.val i : ℝ))‖ :=
  (rfl)

/-- Every nonzero integer vector has lattice norm at least `latticeSystole B`. -/
theorem latticeSystole_le {z : Fin n → ℤ} (hz : z ≠ 0) :
    latticeSystole B ≤ ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖ := by
  rw [latticeSystole]
  exact ciInf_le (f := fun w : {z : Fin n → ℤ // z ≠ 0} ↦
    ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (w.val i : ℝ))‖)
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz⟩

/-- In positive dimension, the lattice systole is attained by a nonzero integer vector. -/
theorem exists_latticeSystole_eq [NeZero n] :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧
      latticeSystole B = ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖ := by
  classical
  let e₀ : Fin n → ℤ := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have : Nonempty {z : Fin n → ℤ // z ≠ 0} := ⟨⟨e₀, he₀⟩⟩
  let v (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
    B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))
  let R : ℝ := ‖B.symm.toContinuousLinearMap‖ * ‖v e₀‖
  let N : ℤ := ⌈R⌉ + 1
  let S : Set (Fin n → ℤ) := (Set.univ.pi fun _ ↦ Icc (-N) N) \ {0}
  have hS_fin : S.Finite := (Set.Finite.pi fun _ ↦ finite_Icc (-N) N).subset sdiff_subset
  have he₀_box : ∀ z : Fin n → ℤ, ‖v z‖ ≤ ‖v e₀‖ → ∀ i, z i ∈ Icc (-N) N := fun z hz i ↦ by
    have hznorm : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)‖ ≤ R := calc
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)‖
        = ‖B.symm.toContinuousLinearMap (v z)‖ := by simp [v]
      _ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖v z‖ := B.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ R := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have h1 : |(z i : ℝ)| ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)) i
    have hceil : |(z i : ℝ)| ≤ (N : ℝ) :=
      (h1.trans hznorm).trans ((Int.le_ceil R).trans (by exact_mod_cast Int.le_add_one le_rfl))
    exact abs_le.1 (by exact_mod_cast hceil)
  have he₀_mem : e₀ ∈ S := ⟨fun i _ ↦ he₀_box e₀ le_rfl i, he₀⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    hS_fin.toFinset.exists_min_image (fun z ↦ ‖v z‖) ⟨e₀, hS_fin.mem_toFinset.2 he₀_mem⟩
  have hz₀S : z₀ ∈ S := hS_fin.mem_toFinset.1 hz₀_mem
  have hz₀_all : ∀ z : {z : Fin n → ℤ // z ≠ 0}, ‖v z₀‖ ≤ ‖v z.val‖ := fun ⟨z, hz⟩ ↦ by
    by_cases hle : ‖v z‖ ≤ ‖v e₀‖
    · exact hz₀_min z (hS_fin.mem_toFinset.2 ⟨fun i _ ↦ he₀_box z hle i, hz⟩)
    · exact (hz₀_min e₀ (hS_fin.mem_toFinset.2 he₀_mem)).trans (le_of_not_ge hle)
  refine ⟨z₀, hz₀S.2, ?_⟩
  rw [latticeSystole]
  exact le_antisymm
    (ciInf_le (f := fun w : {z : Fin n → ℤ // z ≠ 0} ↦ v w.val |> norm)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨z₀, hz₀S.2⟩)
    (le_ciInf hz₀_all)

/-- In positive dimension, `latticeSystole B` is strictly positive. -/
theorem latticeSystole_pos [NeZero n] : 0 < latticeSystole B := by
  obtain ⟨z, hz, heq⟩ := exists_latticeSystole_eq B
  rw [heq, norm_pos_iff]
  intro h0
  apply hz
  ext i
  have h1 : ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (z j : ℝ)) = 0 :=
    B.injective (h0.trans (map_zero B).symm)
  have h2 : ((z i : ℝ)) = 0 := congrFun (congrArg (EuclideanSpace.equiv (Fin n) ℝ) h1) i
  exact_mod_cast h2

/-- `mkLatticeTorus B` maps every Euclidean open ball `Metric.ball x r` onto the Riemannian open
ball `Metric.ball (mkLatticeTorus B x) r`. -/
theorem image_mkLatticeTorus_ball (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    mkLatticeTorus B '' Metric.ball x r = Metric.ball (mkLatticeTorus B x) r := by
  ext p
  simp only [mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hle : dist (mkLatticeTorus B u) (mkLatticeTorus B x) ≤ ‖u - x - latticeVec B 0‖ :=
      dist_mkLatticeTorus_le B u x 0
    rw [latticeVec_zero B, sub_zero, ← dist_eq_norm] at hle
    exact hle.trans_lt hu
  · intro hp
    obtain ⟨y, rfl⟩ := surjective_mkLatticeTorus B p
    obtain ⟨z, hz⟩ := exists_dist_mkLatticeTorus_eq B y x
    refine ⟨y - latticeVec B z, ?_, ?_⟩
    · rw [dist_eq_norm, sub_right_comm, ← hz]; exact hp
    · rw [map_sub, mkLatticeTorus_latticeVec, sub_zero]

/-- `mkLatticeTorus B` maps every Euclidean closed ball `Metric.closedBall x r` onto the
Riemannian closed ball `Metric.closedBall (mkLatticeTorus B x) r`. -/
theorem image_mkLatticeTorus_closedBall (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    mkLatticeTorus B '' Metric.closedBall x r = Metric.closedBall (mkLatticeTorus B x) r := by
  ext p
  simp only [mem_image, Metric.mem_closedBall]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hle : dist (mkLatticeTorus B u) (mkLatticeTorus B x) ≤ ‖u - x - latticeVec B 0‖ :=
      dist_mkLatticeTorus_le B u x 0
    rw [latticeVec_zero B, sub_zero, ← dist_eq_norm] at hle
    exact hle.trans hu
  · intro hp
    obtain ⟨y, rfl⟩ := surjective_mkLatticeTorus B p
    obtain ⟨z, hz⟩ := exists_dist_mkLatticeTorus_eq B y x
    refine ⟨y - latticeVec B z, ?_, ?_⟩
    · rw [dist_eq_norm, sub_right_comm, ← hz]; exact hp
    · rw [map_sub, mkLatticeTorus_latticeVec, sub_zero]

/-- If `2 * r < ‖B z‖` for all nonzero `z ∈ ℤⁿ`, then `mkLatticeTorus B` is injective on
`Metric.closedBall x r`. -/
theorem injOn_mkLatticeTorus_closedBall (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : ∀ z : Fin n → ℤ, z ≠ 0 →
      2 * r < ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖) :
    InjOn (mkLatticeTorus B) (Metric.closedBall x r) := by
  intro u hu v hv huv
  obtain ⟨z, hz⟩ := (mkLatticeTorus_eq_iff B u v).1 huv
  by_cases hz0 : z = 0
  · subst hz0; exact sub_eq_zero.1 (hz.trans (latticeVec_zero B))
  · exfalso
    have hle : ‖u - v‖ ≤ 2 * r := calc
      ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
      _ ≤ dist u x + dist x v := dist_triangle u x v
      _ = dist u x + dist v x := by rw [dist_comm x v]
      _ ≤ r + r := add_le_add hu hv
      _ = 2 * r := by ring
    linarith [hr z hz0, show ‖u - v‖ = ‖latticeVec B z‖ from congrArg norm hz]

/-- If `2 * r ≤ ‖B z‖` for all nonzero `z ∈ ℤⁿ`, then `mkLatticeTorus B` is injective on
`Metric.ball x r`. -/
theorem injOn_mkLatticeTorus_ball (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : ∀ z : Fin n → ℤ, z ≠ 0 →
      2 * r ≤ ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖) :
    InjOn (mkLatticeTorus B) (Metric.ball x r) := by
  intro u hu v hv huv
  obtain ⟨z, hz⟩ := (mkLatticeTorus_eq_iff B u v).1 huv
  by_cases hz0 : z = 0
  · subst hz0; exact sub_eq_zero.1 (hz.trans (latticeVec_zero B))
  · exfalso
    have hlt : ‖u - v‖ < 2 * r := calc
      ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
      _ ≤ dist u x + dist x v := dist_triangle u x v
      _ = dist u x + dist v x := by rw [dist_comm x v]
      _ < r + r := add_lt_add hu hv
      _ = 2 * r := by ring
    linarith [hr z hz0, show ‖u - v‖ = ‖latticeVec B z‖ from congrArg norm hz]

/-- If `0 < r` and `2 * r ≤ ‖B z‖` for all nonzero `z ∈ ℤⁿ`, then `mkLatticeTorus B` is injective
on `Metric.closedBall x (r / 2)`. -/
theorem injOn_mkLatticeTorus_closedBall_half (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ z : Fin n → ℤ, z ≠ 0 →
      2 * r ≤ ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖) :
    InjOn (mkLatticeTorus B) (Metric.closedBall x (r / 2)) :=
  injOn_mkLatticeTorus_closedBall B x (r := r / 2) fun z hz ↦ by linarith [hr z hz]

/-- **Isometric embedding on balls of radius `r / 2`.** If `2 * r ≤ ‖B z‖` for all nonzero
`z ∈ ℤⁿ`, then `mkLatticeTorus B` preserves exact pairwise Euclidean distances on
`Metric.closedBall x (r / 2)`. -/
theorem dist_mkLatticeTorus_eq_norm_of_mem_closedBall (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : ∀ z : Fin n → ℤ, z ≠ 0 →
      2 * r ≤ ‖B ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i : ℝ))‖)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.closedBall x (r / 2))
    (hv : v ∈ Metric.closedBall x (r / 2)) :
    dist (mkLatticeTorus B u) (mkLatticeTorus B v) = ‖u - v‖ := by
  have huv_le : ‖u - v‖ ≤ r := calc
    ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
    _ ≤ dist u x + dist x v := dist_triangle u x v
    _ = dist u x + dist v x := by rw [dist_comm x v]
    _ ≤ r / 2 + r / 2 := add_le_add hu hv
    _ = r := by ring
  rw [dist_mkLatticeTorus]
  change (⨅ z : Fin n → ℤ, ‖u - v - latticeVec B z‖) = ‖u - v‖
  refine le_antisymm ?_ (le_ciInf fun z ↦ ?_)
  · have hle := ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      (f := fun z : Fin n → ℤ ↦ ‖u - v - latticeVec B z‖) 0
    rwa [latticeVec_zero B, sub_zero] at hle
  · by_cases hz : z = 0
    · subst hz; rw [latticeVec_zero B, sub_zero]
    · have hrz : 2 * r ≤ ‖latticeVec B z‖ := hr z hz
      have htri := norm_sub_le (u - v) (u - v - latticeVec B z)
      rw [sub_sub_cancel] at htri
      linarith

/-- Systole specialization of `dist_mkLatticeTorus_eq_norm_of_mem_closedBall`. -/
theorem dist_mkLatticeTorus_eq_norm_of_le_latticeSystole
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 2 * r ≤ latticeSystole B)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.closedBall x (r / 2))
    (hv : v ∈ Metric.closedBall x (r / 2)) :
    dist (mkLatticeTorus B u) (mkLatticeTorus B v) = ‖u - v‖ :=
  dist_mkLatticeTorus_eq_norm_of_mem_closedBall B x
    (fun _ hz ↦ hr.trans (latticeSystole_le B hz)) hu hv

private lemma riemannianJacobian_mkLatticeTorus_eq_one (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.riemannianJacobian (I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (mkLatticeTorus B) x = 1 := by
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hgram : Matrix.gram ℝ (fun i : Fin n ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (mkLatticeTorus B) x ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)) = 1 := by
    ext i j
    have hinner := (isLocalRiemannianIsometry_mkLatticeTorus B).inner_mfderiv x
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j)
    rw [Matrix.gram_apply, Matrix.one_apply, hinner]
    change inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i)
        ((EuclideanSpace.basisFun (Fin n) ℝ) j) = if i = j then 1 else 0
    exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
  rw [hgram, Matrix.det_one, Real.sqrt_one]

private lemma map_volume_mkLatticeTorus_subset_open {U t : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hinjU : InjOn (mkLatticeTorus B) U) (htU : t ⊆ U)
    (ht_meas : MeasurableSet t) :
    MeasurableSet (mkLatticeTorus B '' t) ∧
      Measure.map (mkLatticeTorus B) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict t) =
        (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
          (LatticeTorus B)).restrict (mkLatticeTorus B '' t) := by
  let Φ :=
    ((isLocalDiffeomorph_mkLatticeTorus B 1).isLocalDiffeomorphOn U).partialDiffeomorphOfInjOn
      hU_open hinjU
  have hcoe : (⇑Φ : EuclideanSpace ℝ (Fin n) → LatticeTorus B) = mkLatticeTorus B :=
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
  have hsrc : Φ.source = U := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have htgt : Φ.target = mkLatticeTorus B '' U :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  have himg_eq : mkLatticeTorus B '' t =
      Subtype.val '' ((fun p : Φ.target ↦ Φ.symm p.val) ⁻¹' t) := by
    ext p
    simp only [mem_image, Subtype.exists, mem_preimage]
    constructor
    · rintro ⟨x, hxt, rfl⟩
      refine ⟨mkLatticeTorus B x, htgt ▸ ⟨x, htU hxt, rfl⟩, ?_, rfl⟩
      have hx : Φ x = mkLatticeTorus B x := congrFun hcoe x
      have hleft : Φ.symm (Φ x) = x := Φ.toPartialEquiv.left_inv (hsrc ▸ htU hxt)
      rwa [← hx, hleft]
    · rintro ⟨p, hp_tgt, hsymm, rfl⟩
      refine ⟨Φ.symm p, hsymm, ?_⟩
      rw [← hcoe]
      exact Φ.toPartialEquiv.right_inv hp_tgt
  have hsymm_cont : Continuous fun p : Φ.target ↦ Φ.symm p.val :=
    Φ.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtypeVal fun p ↦ p.property
  have himg_meas : MeasurableSet (mkLatticeTorus B '' t) := by
    rw [himg_eq]
    exact (MeasurableEmbedding.subtypeVal Φ.open_target.measurableSet).measurableSet_image.2
      (ht_meas.preimage hsymm_cont.measurable)
  refine ⟨himg_meas, ?_⟩
  have hriem := Φ.map_withDensity_riemannianJacobian one_ne_zero
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hwd : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.addHaar.restrict Φ.source).withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian
        (I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U := by
    rw [OrthonormalBasis.addHaar_eq_volume, hsrc]
    refine Measure.ext fun A hA ↦ ?_
    rw [withDensity_apply _ hA, Measure.restrict_restrict hA]
    have hcongr : ∫⁻ x in A ∩ U, ENNReal.ofReal (TauCeti.riemannianJacobian
          (I := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x) ∂volume =
        ∫⁻ _ in A ∩ U, (1 : ENNReal) ∂volume :=
      setLIntegral_congr_fun (hA.inter hU_open.measurableSet) fun x _ ↦ by
        rw [hcoe, riemannianJacobian_mkLatticeTorus_eq_one B, ENNReal.ofReal_one]
    rw [hcongr, setLIntegral_one, Measure.restrict_apply hA]
  rw [hwd, htgt, hcoe] at hriem
  have hrest := congrArg
    (fun μ : Measure (LatticeTorus B) ↦ μ.restrict (mkLatticeTorus B '' t)) hriem
  rw [Measure.restrict_map (continuous_mkLatticeTorus B).measurable himg_meas,
    Measure.restrict_restrict (himg_meas.preimage (continuous_mkLatticeTorus B).measurable),
    Measure.restrict_restrict himg_meas,
    inter_eq_self_of_subset_left (Set.image_mono htU)] at hrest
  have hpre : mkLatticeTorus B ⁻¹' (mkLatticeTorus B '' t) ∩ U = t := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun hx ↦ ⟨⟨x, hx, rfl⟩, htU hx⟩⟩
    rintro ⟨⟨y, hyt, hyx⟩, hxU⟩
    rwa [← hinjU (htU hyt) hxU hyx]
  rwa [hpre] at hrest

private theorem map_volume_mkLatticeTorus_aux {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) (hinj : InjOn (mkLatticeTorus B) s) :
    MeasurableSet (mkLatticeTorus B '' s) ∧
      Measure.map (mkLatticeTorus B) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict s) =
        (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
          (LatticeTorus B)).restrict (mkLatticeTorus B '' s) := by
  have hloc : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧ InjOn (mkLatticeTorus B) U :=
    fun x ↦ by
      obtain ⟨W, hW, hinjW⟩ := (isLocalDiffeomorph_mkLatticeTorus B 1 x).exists_mem_nhds_injOn
      obtain ⟨U, hUW, hUo, hxU⟩ := mem_nhds_iff.1 hW
      exact ⟨U, hUo, hxU, hinjW.mono hUW⟩
  choose U hUo hxU hinjU using hloc
  obtain ⟨c, hc_count, hcover⟩ :=
    LindelofSpace.elim_nhds_subcover U fun x ↦ (hUo x).mem_nhds (hxU x)
  by_cases hne : c.Nonempty
  · obtain ⟨g, hg_range⟩ := hc_count.exists_eq_range hne
    let V : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ U (g k)
    have hV_univ : (⋃ k, V k) = Set.univ := by
      have h1 : (⋃ x ∈ c, U x) = ⋃ k, V k := by rw [hg_range, biUnion_range]
      rwa [← h1]
    let t : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ s ∩ disjointed V k
    have ht_meas : ∀ k, MeasurableSet (t k) := fun k ↦
      hs.inter (MeasurableSet.disjointed (fun m ↦ (hUo (g m)).measurableSet) k)
    have ht_sub_V : ∀ k, t k ⊆ V k := fun k ↦ inter_subset_right.trans (disjointed_subset V k)
    have ht_sub_s : ∀ k, t k ⊆ s := fun _ ↦ inter_subset_left
    have ht_disj : Pairwise (Disjoint on t) := fun i j hij ↦
      (disjoint_disjointed V hij).mono inter_subset_right inter_subset_right
    have ht_iUnion : (⋃ k, t k) = s := by
      rw [← inter_iUnion, iUnion_disjointed, hV_univ, inter_univ]
    have hloc_k : ∀ k, MeasurableSet (mkLatticeTorus B '' t k) ∧
        Measure.map (mkLatticeTorus B)
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (t k)) =
          (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
            (LatticeTorus B)).restrict (mkLatticeTorus B '' t k) :=
      fun k ↦ map_volume_mkLatticeTorus_subset_open B (hUo (g k)) (hinjU (g k))
        (ht_sub_V k) (ht_meas k)
    have himg_iUnion : mkLatticeTorus B '' s = ⋃ k, mkLatticeTorus B '' t k := by
      rw [← image_iUnion, ht_iUnion]
    have himg_meas : MeasurableSet (mkLatticeTorus B '' s) := by
      rw [himg_iUnion]; exact MeasurableSet.iUnion fun k ↦ (hloc_k k).1
    have himg_disj : Pairwise (Disjoint on fun k ↦ mkLatticeTorus B '' t k) := fun i j hij ↦
      Disjoint.image (ht_disj hij) hinj (ht_sub_s i) (ht_sub_s j)
    refine ⟨himg_meas, Measure.ext fun A hA ↦ ?_⟩
    have hf_meas : Measurable (mkLatticeTorus B) := (continuous_mkLatticeTorus B).measurable
    rw [Measure.map_apply hf_meas hA, himg_iUnion, ← ht_iUnion,
      Measure.restrict_iUnion ht_disj ht_meas, Measure.sum_apply _ (hA.preimage hf_meas),
      Measure.restrict_iUnion himg_disj (fun k ↦ (hloc_k k).1), Measure.sum_apply _ hA]
    refine tsum_congr fun k ↦ ?_
    rw [← Measure.map_apply hf_meas hA, (hloc_k k).2]
  · exfalso
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ⋃ x ∈ c, U x := hcover ▸ mem_univ 0
    obtain ⟨x, hxc, _⟩ := mem_iUnion₂.1 h0
    exact hne ⟨x, hxc⟩

/-- For any Borel measurable set `s ⊆ ℝⁿ` on which `mkLatticeTorus B` is injective, its image
`mkLatticeTorus B '' s` is Borel measurable in `LatticeTorus B`. -/
theorem measurableSet_image_mkLatticeTorus_of_injOn {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) (hinj : InjOn (mkLatticeTorus B) s) :
    MeasurableSet (mkLatticeTorus B '' s) :=
  (map_volume_mkLatticeTorus_aux B hs hinj).1

/-- **Local measure preservation.** On any Borel measurable set `s ⊆ ℝⁿ` where `mkLatticeTorus B`
is injective, `mkLatticeTorus B` pushes `volume.restrict s` forward to the Riemannian volume of
`LatticeTorus B` restricted to `mkLatticeTorus B '' s`. -/
theorem map_volume_restrict_mkLatticeTorus_of_injOn {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) (hinj : InjOn (mkLatticeTorus B) s) :
    Measure.map (mkLatticeTorus B) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict s) =
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (LatticeTorus B)).restrict (mkLatticeTorus B '' s) :=
  (map_volume_mkLatticeTorus_aux B hs hinj).2

/-- On any Borel measurable set `s ⊆ ℝⁿ` where `mkLatticeTorus B` is injective, the Riemannian
volume of `mkLatticeTorus B '' s` equals the Euclidean Lebesgue volume of `s`. -/
theorem riemannianVolume_image_mkLatticeTorus_of_injOn {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) (hinj : InjOn (mkLatticeTorus B) s) :
    TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (LatticeTorus B)
        (mkLatticeTorus B '' s) =
      volume s := by
  have h := congrArg (fun μ : Measure (LatticeTorus B) ↦ μ Set.univ)
    (map_volume_restrict_mkLatticeTorus_of_injOn B hs hinj)
  rw [Measure.map_apply (continuous_mkLatticeTorus B).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
  exact h.symm

private lemma measurableEmbedding_restrict_mkLatticeTorus_of_injOn
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (hinj : InjOn (mkLatticeTorus B) s) :
    MeasurableEmbedding fun x : s ↦ mkLatticeTorus B x.val where
  injective x y h := Subtype.ext (hinj x.property y.property h)
  measurable := (continuous_mkLatticeTorus B).measurable.comp measurable_subtypeVal
  measurableSet_image' A hA := by
    have heq : (fun x : s ↦ mkLatticeTorus B x.val) '' A =
        mkLatticeTorus B '' (Subtype.val '' A) := by ext p; simp
    rw [heq]
    exact measurableSet_image_mkLatticeTorus_of_injOn B
      ((MeasurableEmbedding.subtypeVal hs).measurableSet_image.2 hA)
      (hinj.mono (Subtype.coe_image_subset s A))

/-- Bochner integral change of variables along `mkLatticeTorus B` on any injective measurable
domain `s ⊆ ℝⁿ`. -/
theorem setIntegral_image_mkLatticeTorus_of_injOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (hinj : InjOn (mkLatticeTorus B) s) (f : LatticeTorus B → F) :
    ∫ p in mkLatticeTorus B '' s, f p
        ∂TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (LatticeTorus B) =
      ∫ x in s, f (mkLatticeTorus B x) := by
  let e : s → LatticeTorus B := fun x ↦ mkLatticeTorus B x.val
  have hemb := measurableEmbedding_restrict_mkLatticeTorus_of_injOn B hs hinj
  have hmap : Measure.map e ((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) =
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (LatticeTorus B)).restrict (mkLatticeTorus B '' s) := by
    rw [show e = mkLatticeTorus B ∘ Subtype.val from rfl,
      ← Measure.map_map (continuous_mkLatticeTorus B).measurable measurable_subtypeVal,
      map_comap_subtypeVal hs, map_volume_restrict_mkLatticeTorus_of_injOn B hs hinj]
  rw [← hmap, hemb.integral_map, ← integral_subtype_comap hs]

/-- The half-open Euclidean unit cube `[0, 1)ⁿ ⊆ EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ i, u.ofLp i ∈ Ico (0 : ℝ) 1}

/-- Unapplied definition lemma for `UnitAddTorus.unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = {u : EuclideanSpace ℝ (Fin n) | ∀ i, u.ofLp i ∈ Ico (0 : ℝ) 1} :=
  (rfl)

@[simp]
theorem mem_unitCube_iff {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ unitCube n ↔ ∀ i, u.ofLp i ∈ Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- `unitCube n` is Borel measurable in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) := by
  have heq : unitCube n =
      (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Ico (0 : ℝ) 1) := by
    ext u; simp [unitCube]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable

/-- `unitCube n` has Euclidean Lebesgue measure `1`. -/
@[simp]
theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  have hmp : MeasurePreserving (EuclideanSpace.equiv (Fin n) ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (volume : Measure (Fin n → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have heq : unitCube n =
      (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Ico (0 : ℝ) 1) := by
    ext u; simp [unitCube]
  rw [heq,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp

/-- `mkLatticeTorus B` maps the fundamental parallelotope `B '' unitCube n` bijectively onto
`LatticeTorus B`. -/
theorem bijOn_mkLatticeTorus_image_unitCube :
    BijOn (mkLatticeTorus B) (B '' unitCube n) (Set.univ : Set (LatticeTorus B)) := by
  refine ⟨fun _ _ ↦ mem_univ _, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    congr 1
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    ext i
    have hi : (u.ofLp i : AddCircle (1 : ℝ)) = (v.ofLp i : AddCircle (1 : ℝ)) := by
      have h := congrFun (congrArg TauCeti.WithMetric.ofWithMetric huv) i
      simpa only [ofWithMetric_mkLatticeTorus, ofLattice_apply_self, ofEuclidean_apply] using h
    have hui : u.ofLp i ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hu i
    have hvi : v.ofLp i ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hv i
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hui hvi).1 hi
  · intro p _
    obtain ⟨x, rfl⟩ := surjective_mkLatticeTorus B p
    let u : EuclideanSpace ℝ (Fin n) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ Int.fract ((B.symm x).ofLp i)
    have hu : u ∈ unitCube n := fun i ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    refine ⟨B u, ⟨u, hu, rfl⟩, ?_⟩
    apply TauCeti.WithMetric.ofWithMetric_injective
    rw [ofWithMetric_mkLatticeTorus, ofWithMetric_mkLatticeTorus, ofLattice_apply_self]
    ext i
    rw [ofEuclidean_apply, ofLattice_apply]
    have hsub : -(Int.fract ((B.symm x).ofLp i)) + (B.symm x).ofLp i ∈
        AddSubgroup.zmultiples (1 : ℝ) :=
      AddSubgroup.mem_zmultiples_iff.2 ⟨⌊(B.symm x).ofLp i⌋, by rw [Int.fract, zsmul_eq_mul]; ring⟩
    exact QuotientAddGroup.eq.2 hsub

/-- In positive dimension, `LatticeTorus B` is infinite. -/
instance instInfiniteLatticeTorus [NeZero n] : Infinite (LatticeTorus B) := by
  let u (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun _ ↦ 1 / ((k : ℝ) + 2)
  have hu : ∀ k, B (u k) ∈ B '' unitCube n := fun k ↦
    ⟨u k, fun _ ↦ ⟨by change 0 ≤ (1 : ℝ) / ((k : ℝ) + 2); positivity,
      by change (1 : ℝ) / ((k : ℝ) + 2) < 1; rw [div_lt_one (by positivity)]; linarith⟩, rfl⟩
  refine Infinite.of_injective (fun k : ℕ ↦ mkLatticeTorus B (B (u k))) fun j k hjk ↦ ?_
  have h0 : (1 : ℝ) / ((j : ℝ) + 2) = 1 / ((k : ℝ) + 2) := congrFun
    (congrArg (EuclideanSpace.equiv (Fin n) ℝ)
      (B.injective ((bijOn_mkLatticeTorus_image_unitCube B).injOn (hu j) (hu k) hjk))) 0
  simp only [one_div] at h0
  exact_mod_cast add_right_cancel (inv_inj.1 h0)

/-- **Fundamental-domain integral over `B '' unitCube n`.** Integrating `f` over `LatticeTorus B`
against its Riemannian volume equals the Euclidean integral over `B '' unitCube n`. -/
theorem integral_latticeTorus_eq_setIntegral_image_unitCube {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : LatticeTorus B → F) :
    ∫ p, f p ∂TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (LatticeTorus B) =
      ∫ x in B '' unitCube n, f (mkLatticeTorus B x) := by
  have hb := bijOn_mkLatticeTorus_image_unitCube B
  have hs_meas : MeasurableSet (B '' unitCube n) :=
    B.toHomeomorph.measurableEmbedding.measurableSet_image.2 (measurableSet_unitCube n)
  rw [← Measure.restrict_univ (μ := TauCeti.riemannianVolume _ (LatticeTorus B)),
    ← hb.image_eq, setIntegral_image_mkLatticeTorus_of_injOn B hs_meas hb.injOn]

/-- **Fundamental-domain integral over `unitCube n`.** Pulling back along `B` expresses the
integral over `LatticeTorus B` as `|det B|` times the integral over `unitCube n`. -/
theorem integral_latticeTorus_eq_abs_det_mul_setIntegral_unitCube {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : LatticeTorus B → F) :
    ∫ p, f p ∂TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (LatticeTorus B) =
      |LinearMap.det B.toLinearMap| •
        ∫ u in unitCube n,
          f (TauCeti.WithMetric.toWithMetric (latticeMetric B) (ofEuclidean n u)) := by
  rw [integral_latticeTorus_eq_setIntegral_image_unitCube]
  have hpre : ∀ s : Set (EuclideanSpace ℝ (Fin n)), B.symm ⁻¹' s = B '' s := fun s ↦ by
    ext x
    exact ⟨fun hx ↦ ⟨B.symm x, hx, B.apply_symm_apply x⟩,
      by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  have hmapB : Measure.map B.symm (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |LinearMap.det B.toLinearMap| • volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply B.symm.continuous.measurable hs, hpre s,
      Measure.addHaar_image_continuousLinearEquiv, smul_apply, smul_eq_mul]
  have hrestB : Measure.map B.symm
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (B '' unitCube n)) =
      ENNReal.ofReal |LinearMap.det B.toLinearMap| •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (unitCube n) := by
    rw [← hpre (unitCube n),
      ← Measure.restrict_map B.symm.continuous.measurable (measurableSet_unitCube n),
      hmapB, Measure.restrict_smul]
  have hemb : MeasurableEmbedding (B.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    B.symm.toHomeomorph.measurableEmbedding
  let g : EuclideanSpace ℝ (Fin n) → F := fun u ↦
    f (TauCeti.WithMetric.toWithMetric (latticeMetric B) (ofEuclidean n u))
  have hcomp : (fun x : EuclideanSpace ℝ (Fin n) ↦ f (mkLatticeTorus B x)) =
      fun x ↦ g (B.symm x) := rfl
  rw [hcomp, ← hemb.integral_map, hrestB, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Real-valued specialization of `integral_latticeTorus_eq_abs_det_mul_setIntegral_unitCube`. -/
theorem integral_real_latticeTorus_eq_abs_det_mul_setIntegral_unitCube (f : LatticeTorus B → ℝ) :
    ∫ p, f p ∂TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (LatticeTorus B) =
      |LinearMap.det B.toLinearMap| *
        ∫ u in unitCube n,
          f (TauCeti.WithMetric.toWithMetric (latticeMetric B) (ofEuclidean n u)) := by
  rw [integral_latticeTorus_eq_abs_det_mul_setIntegral_unitCube, smul_eq_mul]

/-- The Riemannian volume of `LatticeTorus B` is `ENNReal.ofReal |LinearMap.det B.toLinearMap|`. -/
@[simp]
theorem riemannianVolume_latticeTorus_univ :
    TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (LatticeTorus B) Set.univ =
      ENNReal.ofReal |LinearMap.det B.toLinearMap| := by
  have hb := bijOn_mkLatticeTorus_image_unitCube B
  have hs_meas : MeasurableSet (B '' unitCube n) :=
    B.toHomeomorph.measurableEmbedding.measurableSet_image.2 (measurableSet_unitCube n)
  rw [← hb.image_eq, riemannianVolume_image_mkLatticeTorus_of_injOn B hs_meas hb.injOn,
    Measure.addHaar_image_continuousLinearEquiv, volume_unitCube, mul_one]

/-- **Total Riemannian volume of `LatticeTorus B`.** The total volume of `LatticeTorus B` equals
`|LinearMap.det B.toLinearMap|`. -/
@[simp]
theorem riemannianTotalVolume_latticeTorus :
    TauCeti.riemannianTotalVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
        (LatticeTorus B) =
      |LinearMap.det B.toLinearMap| := by
  rw [TauCeti.riemannianTotalVolume_def, Measure.real, riemannianVolume_latticeTorus_univ,
    ENNReal.toReal_ofReal (abs_nonneg _)]

end BallsAndVolume

/-! ### Concrete two-dimensional hexagonal flat tori -/

section HexagonalTorus

/-- The aspect-ratio hexagonal lattice basis `ℝ² ≃L[ℝ] ℝ²` (`0 < γ`), mapping the standard basis
vectors `e₀ ↦ !₂[1, 0]` and `e₁ ↦ !₂[γ / 2, γ * √3 / 2]`. -/
def hexAspectCLE (γ : ℝ) (hγ : 0 < γ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦
        WithLp.toLp 2 ![u.ofLp 0 + (γ / 2) * u.ofLp 1, (γ * Real.sqrt 3 / 2) * u.ofLp 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by
        ext i; fin_cases i <;> simp <;> ring
      invFun := fun v ↦
        WithLp.toLp 2 ![v.ofLp 0 - (1 / Real.sqrt 3) * v.ofLp 1,
          (2 / (γ * Real.sqrt 3)) * v.ofLp 1]
      left_inv := fun u ↦ by
        have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        have hγ0 : γ ≠ 0 := hγ.ne'
        ext i; fin_cases i
        · simp; field_simp; ring
        · simp; field_simp
      right_inv := fun v ↦ by
        have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        have hγ0 : γ ≠ 0 := hγ.ne'
        ext i; fin_cases i
        · simp; field_simp; ring
        · simp; field_simp }

@[simp]
theorem hexAspectCLE_apply_zero (γ : ℝ) (hγ : 0 < γ) (u : EuclideanSpace ℝ (Fin 2)) :
    (hexAspectCLE γ hγ u).ofLp 0 = u.ofLp 0 + (γ / 2) * u.ofLp 1 :=
  (rfl)

@[simp]
theorem hexAspectCLE_apply_one (γ : ℝ) (hγ : 0 < γ) (u : EuclideanSpace ℝ (Fin 2)) :
    (hexAspectCLE γ hγ u).ofLp 1 = (γ * Real.sqrt 3 / 2) * u.ofLp 1 :=
  (rfl)

/-- `hexAspectCLE γ hγ` sends the first standard basis vector `e₀` to `!₂[1, 0]`. -/
@[simp]
theorem hexAspectCLE_single_zero (γ : ℝ) (hγ : 0 < γ) :
    hexAspectCLE γ hγ (EuclideanSpace.single 0 1) = !₂[1, 0] := by
  ext i; fin_cases i <;> simp [hexAspectCLE]

/-- `hexAspectCLE γ hγ` sends the second standard basis vector `e₁` to
`!₂[γ / 2, γ * √3 / 2]`. -/
@[simp]
theorem hexAspectCLE_single_one (γ : ℝ) (hγ : 0 < γ) :
    hexAspectCLE γ hγ (EuclideanSpace.single 1 1) = !₂[γ / 2, γ * Real.sqrt 3 / 2] := by
  ext i; fin_cases i <;> simp [hexAspectCLE]

/-- The determinant of `hexAspectCLE γ hγ` is `γ * √3 / 2`. -/
@[simp]
theorem det_hexAspectCLE (γ : ℝ) (hγ : 0 < γ) :
    LinearMap.det (hexAspectCLE γ hγ).toLinearMap = γ * Real.sqrt 3 / 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by
    ext i; simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by
    ext i; simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hrepr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.repr v i = v.ofLp i :=
    fun v i ↦ by simp [b]
  simp [LinearMap.toMatrix_apply, hb0, hb1, hrepr]

/-- The regular unit-spacing hexagonal lattice basis `hexAspectCLE 1`. -/
def hexBasisCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := hexAspectCLE 1 one_pos

/-- Unapplied definition lemma for `UnitAddTorus.hexBasisCLE`. -/
theorem hexBasisCLE_def : hexBasisCLE = hexAspectCLE 1 one_pos := (rfl)

/-- The determinant of `hexBasisCLE` is `√3 / 2`. -/
@[simp] theorem det_hexBasisCLE : LinearMap.det hexBasisCLE.toLinearMap = Real.sqrt 3 / 2 := by
  simp [hexBasisCLE]

/-- The two-dimensional regular hexagonal flat torus `ℝ² / hexBasisCLE(ℤ²)`. -/
abbrev HexagonalTorus : Type := LatticeTorus hexBasisCLE

/-- The total Riemannian volume of `HexagonalTorus` is `√3 / 2`. -/
theorem riemannianTotalVolume_hexagonalTorus :
    TauCeti.riemannianTotalVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) HexagonalTorus =
      Real.sqrt 3 / 2 := by
  rw [riemannianTotalVolume_latticeTorus, det_hexBasisCLE, abs_of_pos (by positivity)]

/-- The Euler characteristic of `HexagonalTorus` is `0`. -/
theorem eulerChar_hexagonalTorus : TauCeti.eulerChar HexagonalTorus = 0 :=
  eulerChar_latticeTorus hexBasisCLE

/-- The lattice systole of `hexBasisCLE` equals `1`. -/
@[simp] theorem latticeSystole_hexBasisCLE : latticeSystole hexBasisCLE = 1 := by
  have : Nonempty {z : Fin 2 → ℤ // z ≠ 0} :=
    ⟨⟨![1, 0], by intro h; simpa using congrFun h 0⟩⟩
  refine le_antisymm ?_ ?_
  · have hle := latticeSystole_le hexBasisCLE
      (z := ![1, 0]) (by intro h; simpa using congrFun h 0)
    have hvec : ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i : Fin 2 ↦ ((![1, 0] i : ℤ) : ℝ)) =
        EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp
    rw [hvec, hexBasisCLE, hexAspectCLE_single_zero] at hle
    have hnorm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    rwa [hnorm] at hle
  · refine le_ciInf fun ⟨z, hz⟩ ↦ ?_
    have hsq : 1 ≤
        ‖hexBasisCLE ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ (z i : ℝ))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hexBasisCLE,
        hexAspectCLE_apply_zero, hexAspectCLE_apply_one]
      have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ (z i : ℝ)).ofLp 0 = (z 0 : ℝ) := rfl
      have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ (z i : ℝ)).ofLp 1 = (z 1 : ℝ) := rfl
      rw [h0, h1]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hexpand : ((z 0 : ℝ) + 1 / 2 * (z 1 : ℝ)) ^ 2 +
          (1 * Real.sqrt 3 / 2 * (z 1 : ℝ)) ^ 2 =
          (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 := by
        calc ((z 0 : ℝ) + 1 / 2 * (z 1 : ℝ)) ^ 2 + (1 * Real.sqrt 3 / 2 * (z 1 : ℝ)) ^ 2
          _ = (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) +
                (1 + Real.sqrt 3 ^ 2) / 4 * (z 1 : ℝ) ^ 2 := by ring
          _ = (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 := by rw [h3]; ring
      rw [hexpand]
      have hquad : (1 : ℤ) ≤ z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by
        by_cases hz1 : z 1 = 0
        · have hz0 : z 0 ≠ 0 := fun h0' ↦ hz (funext fun i ↦ by fin_cases i <;> assumption)
          have hge : 1 ≤ z 0 ^ 2 := by nlinarith [Int.one_le_abs hz0, sq_abs (z 0)]
          nlinarith
        · have hge : 1 ≤ |z 1| := Int.one_le_abs hz1
          nlinarith [sq_nonneg (2 * z 0 + z 1), sq_abs (z 1)]
      exact_mod_cast hquad
    nlinarith [norm_nonneg (hexBasisCLE ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦ (z i : ℝ)))]

end HexagonalTorus

end UnitAddTorus
