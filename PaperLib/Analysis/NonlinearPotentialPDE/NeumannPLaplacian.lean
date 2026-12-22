module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Riemannian Neumann `p`-Laplacian, Weak Sobolev Gradients, and Variational Eigenfunctions

This module develops foundations under standard Lean axioms for the quasilinear `p`-Laplace
Neumann eigenvalue
problem on finite-dimensional Riemannian manifolds (with or without boundary), built directly on
the canonical `TauCeti` Riemannian manifold, volume density, boundary orientation, gradient,
Hessian, and Laplace–Beltrami infrastructure together with `TauCeti.PDE.pLaplaceVec`:

1. **Scalar signed power nonlinearity** `Phi_p(s) = |s| ^ (p - 2) * s` (`signedPower`) and real
   scaling of `TauCeti.PDE.pLaplaceVec`.
2. **Canonical unit outward normal** (`IsUnitOutwardNormal`, `existsUnique_isUnitOutwardNormal`,
   `unitOutwardNormal`) at every boundary point of a `C^1` Riemannian manifold with boundary
   modeled on `𝓡∂ (n + 1)`.
3. **Weak manifold Sobolev `W^{1,p}(M)` gradients and weak Neumann `p`-Laplace eigenfunctions**
   (`HasWeakMGradientLp`, `IsWeakNeumannPLaplaceEigenpair`, `IsWeakNeumannPLaplaceEigenfunction`,
   `pRayleighQuotientOf`, `pRayleighQuotient`, `neumannZeroMeanCone`,
   `firstNeumannPLaplaceEigenvalue`) over an arbitrary `ModelWithCorners ℝ E H`.
4. **Pointwise classical `p`-Laplacian and linearized operators** (`pLaplaceBeltrami`,
   `linearizedPLaplaceII`, `linearizedPLaplace`), their `p = 2` reduction to `laplaceBeltrami`,
   and the local-maximum principle `linearizedPLaplaceII_nonpos_of_isLocalMax`.
5. **Variational eigenfunction calculus** on compact connected Riemannian manifolds: energy
   identity, scalar homogeneity, zero signed-power average, Rayleigh quotient identification,
   strict positivity of eigenvalues of nonconstant `C^1` eigenfunctions, sign change, normalized
   rescaling to `min = -1 < 0 < max ≤ 1`, and nonlinear `C^1` composition test identities.

## Main declarations

* `TauCeti.Manifold.signedPower`, `TauCeti.Manifold.pLaplaceVec_smul_real`
* `TauCeti.Manifold.IsUnitOutwardNormal`, `TauCeti.Manifold.existsUnique_isUnitOutwardNormal`,
  `TauCeti.Manifold.unitOutwardNormal`
* `TauCeti.Manifold.HasWeakMGradientLp`, `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenpair`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenfunction`,
  `TauCeti.Manifold.pRayleighQuotientOf`, `TauCeti.Manifold.pRayleighQuotient`,
  `TauCeti.Manifold.neumannZeroMeanCone`, `TauCeti.Manifold.firstNeumannPLaplaceEigenvalue`
* `TauCeti.Manifold.pLaplaceBeltrami`, `TauCeti.Manifold.linearizedPLaplaceII`,
  `TauCeti.Manifold.linearizedPLaplace`,
  `TauCeti.Manifold.linearizedPLaplaceII_nonpos_of_isLocalMax`
* `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenpair.energy_eq`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenfunction.smul`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenfunction.integral_signedPower_eq_zero`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenpair.pRayleighQuotientOf_eq`,
  `TauCeti.Manifold.pRayleighQuotient_eq_of_contMDiff`,
  `TauCeti.Manifold.eigenvalue_pos_of_nonconstant_contMDiff`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenfunction.mem_neumannZeroMeanCone`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenfunction.exists_neg`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenfunction.exists_pos`,
  `TauCeti.Manifold.IsWeakNeumannPLaplaceEigenfunction.exists_rescaled`,
  `TauCeti.Manifold.integral_comp_eq_of_contMDiff_eigenfunction`
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

/-! ### Scalar signed power nonlinearity -/

section SignedPower

/-- The scalar signed power nonlinearity `Φ_p(s) = |s| ^ (p - 2) * s`. -/
def signedPower (p s : ℝ) : ℝ := |s| ^ (p - 2) * s

/-- Definitional unfolding of `signedPower p s` as `|s| ^ (p - 2) * s`. -/
theorem signedPower_def (p s : ℝ) : signedPower p s = |s| ^ (p - 2) * s := by
  rw [signedPower]

/-- `signedPower p` vanishes at `0` for every real exponent `p`. -/
@[simp, grind =]
theorem signedPower_zero (p : ℝ) : signedPower p 0 = 0 := by
  simp [signedPower]

/-- `signedPower p` is an odd function for every real exponent `p`. -/
@[simp, grind =]
theorem signedPower_neg (p s : ℝ) : signedPower p (-s) = -signedPower p s := by
  simp [signedPower]

/-- At exponent `p = 2`, `signedPower 2` is the identity function on `ℝ`. -/
@[simp]
theorem signedPower_two (s : ℝ) : signedPower 2 s = s := by
  simp [signedPower]

/-- On nonnegative inputs `s ≥ 0` with `1 < p`, `signedPower p s = s ^ (p - 1)`. -/
theorem signedPower_of_nonneg {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    signedPower p s = s ^ (p - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · rw [signedPower, abs_of_pos hpos, ← Real.rpow_add_one hpos.ne' (p - 2)]
    congr 1; ring

/-- On negative inputs `s < 0`, `signedPower p s = -((-s) ^ (p - 1))`. -/
theorem signedPower_of_neg (p : ℝ) {s : ℝ} (hs : s < 0) :
    signedPower p s = -((-s) ^ (p - 1)) := by
  have hpos : 0 < -s := neg_pos.mpr hs
  rw [signedPower, abs_of_neg hs]
  have hmul : (-s) ^ (p - 2) * s = -((-s) ^ (p - 2) * (-s)) := by ring
  rw [hmul, ← Real.rpow_add_one hpos.ne' (p - 2)]
  congr 2; ring

/-- Multiplicativity of `signedPower p` for all real exponents and factors. -/
@[simp]
theorem signedPower_mul (p a b : ℝ) :
    signedPower p (a * b) = signedPower p a * signedPower p b := by
  simp only [signedPower, abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]
  ring

/-- Product with the argument recovers the `p`-th power of the absolute value for `1 < p`. -/
theorem signedPower_mul_self {p : ℝ} (hp : 1 < p) (s : ℝ) :
    signedPower p s * s = |s| ^ p := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hpos : 0 < |s| := abs_pos.mpr hs
    calc
      signedPower p s * s = |s| ^ (p - 2) * (s * s) := by simp [signedPower, mul_assoc]
      _ = |s| ^ (p - 2) * |s| ^ (2 : ℕ) := by rw [sq_abs, sq]
      _ = |s| ^ (p - 2) * |s| ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = |s| ^ (p - 2 + 2) := (Real.rpow_add hpos (p - 2) 2).symm
      _ = |s| ^ p := by ring_nf

/-- Absolute value of `signedPower p s` equals `|s| ^ (p - 1)` for `1 < p`. -/
theorem abs_signedPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |signedPower p s| = |s| ^ (p - 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · have hpos : 0 < |s| := abs_pos.mpr hs
    rw [signedPower, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_add_one hpos.ne' (p - 2)]
    congr 1; ring

/-- For every real exponent `p`, `signedPower p s` is nonnegative if and only if `s` is
nonnegative. -/
@[simp, grind =]
theorem signedPower_nonneg_iff (p s : ℝ) : 0 ≤ signedPower p s ↔ 0 ≤ s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : signedPower p s < 0 :=
      mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr hs.ne) _) hs
    exact ⟨fun h ↦ (hneg.not_ge h).elim, fun h ↦ (hs.not_ge h).elim⟩
  · simp
  · exact ⟨fun _ ↦ hs.le, fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg s) _) hs.le⟩

/-- For every real exponent `p`, `signedPower p s = 0` if and only if `s = 0`. -/
@[simp, grind =]
theorem signedPower_eq_zero_iff (p s : ℝ) : signedPower p s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hs
  have hpos : 0 < |s| ^ (p - 2) := Real.rpow_pos_of_pos (abs_pos.mpr hs) _
  exact mul_ne_zero hpos.ne' hs h

/-- Continuity of `signedPower p` for `1 < p`. -/
theorem continuous_signedPower {p : ℝ} (hp : 1 < p) : Continuous (signedPower p) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · rw [ContinuousAt, signedPower_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
    simpa only [Real.norm_eq_abs, abs_signedPower hp, abs_zero,
      Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using hcont.tendsto
  · exact (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr hs))).mul continuousAt_id

/-- Real scalar homogeneity of `TauCeti.PDE.pLaplaceVec` for `1 < p`. -/
theorem pLaplaceVec_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (c : ℝ) (ξ : E) :
    TauCeti.PDE.pLaplaceVec p (c • ξ) = signedPower p c • TauCeti.PDE.pLaplaceVec p ξ := by
  rcases le_or_gt 0 c with hc | hc
  · rw [TauCeti.PDE.pLaplaceVec_smul_of_nonneg hp hc, signedPower_of_nonneg hp hc]
  · have hcξ : c • ξ = -((-c) • ξ) := by simp
    rw [hcξ, TauCeti.PDE.pLaplaceVec_neg,
      TauCeti.PDE.pLaplaceVec_smul_of_nonneg hp (neg_nonneg.mpr hc.le),
      signedPower_of_neg p hc, neg_smul]

end SignedPower

/-! ### Canonical unit outward normal on Riemannian manifolds with boundary -/

section UnitOutwardNormal

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Predicate asserting that `ν ∈ T_x M` is the unit outward-pointing Riemannian normal to the
boundary `∂M` at `x ∈ ∂M`: unit length, outward pointing in half-space charts, and orthogonal to
the image of `T_x (∂M)` under the differential of the boundary inclusion. -/
def IsUnitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (ν : TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  ‖ν‖ = 1 ∧ TauCeti.IsOutwardPointing x ν ∧
    ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⟨x, hx⟩ : (𝓡∂ (n + 1)).boundary M),
      inner ℝ ν (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) ⟨x, hx⟩ v) = 0

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- Characterization of `IsUnitOutwardNormal hx ν` by unit length, outward-pointing condition,
and orthogonality to all boundary tangent vectors. -/
@[grind =]
theorem isUnitOutwardNormal_iff {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (ν : TangentSpace (𝓡∂ (n + 1)) x) :
    IsUnitOutwardNormal hx ν ↔
      ‖ν‖ = 1 ∧ TauCeti.IsOutwardPointing x ν ∧
        ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⟨x, hx⟩ : (𝓡∂ (n + 1)).boundary M),
          inner ℝ ν (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) ⟨x, hx⟩ v) = 0 :=
  Iff.rfl

/-- At every boundary point of a `C^1` Riemannian manifold with boundary modeled on
`𝓡∂ (n + 1)`, there exists a unique unit outward normal tangent vector. -/
theorem existsUnique_isUnitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    ∃! ν : TangentSpace (𝓡∂ (n + 1)) x, IsUnitOutwardNormal hx ν := by
  let toE : TangentSpace (𝓡∂ (n + 1)) x →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡∂ (n + 1)) x x)).toLinearMap.comp
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (extChartAt (𝓡∂ (n + 1)) x) x).toLinearMap
  let φ : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ :=
    ((EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap.comp toE).toContinuousLinearMap
  have htoE_id : ∀ w : TangentSpace (𝓡∂ (n + 1)) x,
      toE w = (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) w := fun w ↦ by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡∂ (n + 1)) x x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (extChartAt (𝓡∂ (n + 1)) x) x w) = _
    rw [mfderiv_extChartAt_self]
    rfl
  have hφ_apply : ∀ w : TangentSpace (𝓡∂ (n + 1)) x, φ w = (toE w) 0 := fun _ ↦ rfl
  have hout_iff : ∀ w : TangentSpace (𝓡∂ (n + 1)) x,
      TauCeti.IsOutwardPointing x w ↔ φ w < 0 := fun w ↦ by
    rw [TauCeti.isOutwardPointing_iff, and_iff_right hx]
    rfl
  let bx : (𝓡∂ (n + 1)).boundary M := ⟨x, hx⟩
  have hmf : ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx,
      toE (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx v) =
        TauCeti.euclideanHalfSpaceBoundaryParam n
          ((fun z : EuclideanSpace ℝ (Fin n) ↦ z) v) := fun v ↦ by
    rw [htoE_id]
    exact DFunLike.congr_fun (TauCeti.mfderiv_subtypeVal_boundary (M := M) bx) v
  let u : TangentSpace (𝓡∂ (n + 1)) x := (InnerProductSpace.toDual ℝ _).symm (-φ)
  have hu_inner : ∀ w : TangentSpace (𝓡∂ (n + 1)) x, inner ℝ u w = -φ w := fun w ↦ by
    simp [u]
  have hu_ne : u ≠ 0 := by
    intro hu0
    let e0 : TangentSpace (𝓡∂ (n + 1)) x :=
      EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    have h0 := hu_inner e0
    rw [hu0, inner_zero_left, hφ_apply, htoE_id] at h0
    have he0 : ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) e0) 0 = 1 := by simp [e0]
    linarith
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_out : TauCeti.IsOutwardPointing x u := by
    rw [hout_iff]
    have hsq : -φ u = ‖u‖ ^ 2 := by rw [← hu_inner u, real_inner_self_eq_norm_sq]
    nlinarith [sq_pos_of_pos hu_norm_pos]
  let ν : TangentSpace (𝓡∂ (n + 1)) x := ‖u‖⁻¹ • u
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_norm_pos),
      inv_mul_cancel₀ hu_norm_pos.ne']
  have hν_out : TauCeti.IsOutwardPointing x ν := hu_out.smul_pos (inv_pos.mpr hu_norm_pos)
  have hν_orth : ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx,
      inner ℝ ν (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx v) = 0 := fun v ↦ by
    rw [real_inner_smul_left, hu_inner, hφ_apply, hmf v,
      TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero, neg_zero, mul_zero]
  refine ⟨ν, ⟨hν_norm, hν_out, hν_orth⟩, fun ν' ⟨hν'_norm, hν'_out, hν'_orth⟩ ↦ ?_⟩
  have hφν_neg : φ ν < 0 := (hout_iff ν).mp hν_out
  have hφν'_neg : φ ν' < 0 := (hout_iff ν').mp hν'_out
  let c : ℝ := φ ν' / φ ν
  have hc_pos : 0 < c := div_pos_of_neg_of_neg hφν'_neg hφν_neg
  let w : TangentSpace (𝓡∂ (n + 1)) x := ν' - c • ν
  have hw0 : (toE w) 0 = 0 := by
    change φ (ν' - c • ν) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφν_neg.ne, sub_self]
  let vE : EuclideanSpace ℝ (Fin n) := TauCeti.euclideanHalfSpaceBoundaryProj n (toE w)
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) bx := vE
  have hw_eq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) bx v = w := by
    have h1 := hmf v
    rw [htoE_id] at h1
    have h2 : TauCeti.euclideanHalfSpaceBoundaryParam n vE = toE w := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [hw0]
      · simp [vE]
    rw [htoE_id] at h2
    exact h1.trans h2
  have hww : inner ℝ w w = 0 := by
    calc
      inner ℝ w w = inner ℝ ν' w - c * inner ℝ ν w := by
        rw [show w = ν' - c • ν from rfl, inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [← hw_eq, hν'_orth v, hν_orth v, mul_zero, sub_zero]
  have hw_zero : w = 0 := inner_self_eq_zero.mp hww
  have hν'_eq : ν' = c • ν := sub_eq_zero.mp hw_zero
  have hc_one : c = 1 := by
    have hnorm := hν'_norm
    rw [hν'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hν_norm, mul_one] at hnorm
    exact hnorm
  rw [hν'_eq, hc_one, one_smul]

/-- The canonical unit outward normal tangent vector at a boundary point `x ∈ ∂M` of a `C^1`
Riemannian manifold with boundary modeled on `𝓡∂ (n + 1)`. -/
def unitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    TangentSpace (𝓡∂ (n + 1)) x :=
  (existsUnique_isUnitOutwardNormal hx).exists.choose

/-- `unitOutwardNormal hx` satisfies `IsUnitOutwardNormal hx`. -/
theorem isUnitOutwardNormal_unitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    IsUnitOutwardNormal hx (unitOutwardNormal hx) :=
  (existsUnique_isUnitOutwardNormal hx).exists.choose_spec

/-- Any tangent vector satisfying `IsUnitOutwardNormal hx` equals `unitOutwardNormal hx`. -/
theorem eq_unitOutwardNormal_of_isUnitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    {ν : TangentSpace (𝓡∂ (n + 1)) x} (hν : IsUnitOutwardNormal hx ν) :
    ν = unitOutwardNormal hx :=
  (existsUnique_isUnitOutwardNormal hx).unique hν (isUnitOutwardNormal_unitOutwardNormal hx)

/-- The canonical unit outward normal `unitOutwardNormal hx` has Riemannian norm `1`. -/
@[simp]
theorem norm_unitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    ‖unitOutwardNormal hx‖ = 1 :=
  (isUnitOutwardNormal_unitOutwardNormal hx).1

/-- The canonical unit outward normal `unitOutwardNormal hx` is outward pointing at `x`. -/
@[simp]
theorem isOutwardPointing_unitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    TauCeti.IsOutwardPointing x (unitOutwardNormal hx) :=
  (isUnitOutwardNormal_unitOutwardNormal hx).2.1

/-- The canonical unit outward normal `unitOutwardNormal hx` is orthogonal to the pushforward of
every tangent vector to the boundary `∂M` at `x`. -/
@[simp]
theorem inner_unitOutwardNormal_boundaryTangent {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⟨x, hx⟩ : (𝓡∂ (n + 1)).boundary M)) :
    inner ℝ (unitOutwardNormal hx)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) ⟨x, hx⟩ v) = 0 :=
  (isUnitOutwardNormal_unitOutwardNormal hx).2.2 v

end UnitOutwardNormal

/-! ### Canonical manifold `W^{1,p}` weak gradients and Neumann `p`-Laplace eigenfunctions -/

section WeakSobolevDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- `HasWeakMGradientLp I p u g` asserts that `u ∈ L^p(M, dV)`, `‖g‖ ∈ L^p(M, dV)`, and `(u, g)`
lies in the `L^p × L^p` closure of the graph of the classical Riemannian gradient `mgradient I`
on `C^1(M)` functions. This applies uniformly to closed manifolds and manifolds with boundary. -/
def HasWeakMGradientLp (p : ℝ) (u : M → ℝ) (g : (x : M) → TangentSpace I x) : Prop :=
  MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) ∧
    MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) ∧
    ∃ uSeq : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) 1 (uSeq k)) ∧
      (∀ k, Integrable (fun x ↦ |uSeq k x - u x| ^ p) (TauCeti.riemannianVolume I M)) ∧
      (∀ k, Integrable (fun x ↦ ‖mgradient I (uSeq k) x - g x‖ ^ p)
        (TauCeti.riemannianVolume I M)) ∧
      Tendsto (fun k ↦ ∫ x, |uSeq k x - u x| ^ p ∂(TauCeti.riemannianVolume I M))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, ‖mgradient I (uSeq k) x - g x‖ ^ p ∂(TauCeti.riemannianVolume I M))
        atTop (𝓝 0)

/-- Definitional characterization of `HasWeakMGradientLp I p u g` by `L^p` membership of `u` and
`‖g‖` together with `C^1` graph approximation in `L^p`. -/
@[grind =]
theorem hasWeakMGradientLp_iff (p : ℝ) (u : M → ℝ) (g : (x : M) → TangentSpace I x) :
    HasWeakMGradientLp I p u g ↔
      MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) ∧
        MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) ∧
        ∃ uSeq : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) 1 (uSeq k)) ∧
          (∀ k, Integrable (fun x ↦ |uSeq k x - u x| ^ p) (TauCeti.riemannianVolume I M)) ∧
          (∀ k, Integrable (fun x ↦ ‖mgradient I (uSeq k) x - g x‖ ^ p)
            (TauCeti.riemannianVolume I M)) ∧
          Tendsto (fun k ↦ ∫ x, |uSeq k x - u x| ^ p ∂(TauCeti.riemannianVolume I M))
            atTop (𝓝 0) ∧
          Tendsto (fun k ↦ ∫ x, ‖mgradient I (uSeq k) x - g x‖ ^ p
            ∂(TauCeti.riemannianVolume I M)) atTop (𝓝 0) :=
  Iff.rfl

end WeakSobolevDefs

section WeakSobolevAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Scalar homogeneity of `HasWeakMGradientLp` for any real exponent `p`. -/
theorem HasWeakMGradientLp.smul {p : ℝ} {u : M → ℝ} {g : (x : M) → TangentSpace I x}
    (h : HasWeakMGradientLp I p u g) (c : ℝ) :
    HasWeakMGradientLp I p (c • u) (c • g) := by
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ := h
  have hscal_u : ∀ k, (fun x ↦ |(c • uSeq k) x - (c • u) x| ^ p) =
      fun x ↦ |c| ^ p * |uSeq k x - u x| ^ p := fun k ↦ by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _)
  have hscal_g : ∀ k, (fun x ↦ ‖mgradient I (c • uSeq k) x - (c • g) x‖ ^ p) =
      fun x ↦ |c| ^ p * ‖mgradient I (uSeq k) x - g x‖ ^ p := fun k ↦ by
    ext x
    rw [mgradient_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact Real.mul_rpow (abs_nonneg c) (norm_nonneg _)
  refine ⟨hu_lp.const_smul c, ?_, fun k ↦ c • uSeq k, fun k ↦ ?_,
    fun k ↦ (hscal_u k).symm ▸ (hint_u k).const_mul (|c| ^ p),
    fun k ↦ (hscal_g k).symm ▸ (hint_g k).const_mul (|c| ^ p), ?_, ?_⟩
  · have hnorm : (fun x ↦ ‖(c • g) x‖) = fun x ↦ |c| * ‖g x‖ := by
      ext x; simp [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    rw [hnorm]; exact hg_lp.const_mul |c|
  · exact (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).mul (huSeq k)
  · have hfun : (fun k ↦ ∫ x, |(c • uSeq k) x - (c • u) x| ^ p
        ∂(TauCeti.riemannianVolume I M)) =
        fun k ↦ |c| ^ p * ∫ x, |uSeq k x - u x| ^ p ∂(TauCeti.riemannianVolume I M) := by
      ext k; rw [hscal_u k, integral_const_mul]
    rw [hfun]; simpa only [mul_zero] using hconv_u.const_mul (|c| ^ p)
  · have hfun : (fun k ↦ ∫ x, ‖mgradient I (c • uSeq k) x - (c • g) x‖ ^ p
        ∂(TauCeti.riemannianVolume I M)) =
        fun k ↦ |c| ^ p * ∫ x, ‖mgradient I (uSeq k) x - g x‖ ^ p
          ∂(TauCeti.riemannianVolume I M) := by
      ext k; rw [hscal_g k, integral_const_mul]
    rw [hfun]; simpa only [mul_zero] using hconv_g.const_mul (|c| ^ p)

/-- If `HasWeakMGradientLp I p u g` with `p > 0`, then `|u| ^ p` is integrable. -/
theorem HasWeakMGradientLp.integrable_abs_rpow {p : ℝ} (hp : 0 < p) {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    Integrable (fun x ↦ |u x| ^ p) (TauCeti.riemannianVolume I M) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    h.1.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

/-- If `HasWeakMGradientLp I p u g` with `p > 0`, then `‖g‖ ^ p` is integrable. -/
theorem HasWeakMGradientLp.integrable_norm_rpow {p : ℝ} (hp : 0 < p) {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    Integrable (fun x ↦ ‖g x‖ ^ p) (TauCeti.riemannianVolume I M) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    h.2.1.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

end WeakSobolevAPI

section WeakSobolevCompactAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every `C^1` function on a compact Riemannian manifold has weak `W^{1,p}` gradient equal to its
classical Riemannian gradient `mgradient I u` for every `p > 0`. -/
theorem hasWeakMGradientLp_of_contMDiff {p : ℝ} (hp : 0 < p) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) :
    HasWeakMGradientLp I p u (mgradient I u) := by
  refine ⟨hu.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u),
    (continuous_norm_mgradient hu).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun _ ↦ u, fun _ ↦ hu, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
  · simp [Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']
  · simp [Real.zero_rpow hp.ne']

/-- Every constant function on a compact Riemannian manifold has zero weak `W^{1,p}` gradient for
every `p > 0`. -/
theorem hasWeakMGradientLp_const {p : ℝ} (hp : 0 < p) (c : ℝ) :
    HasWeakMGradientLp I p (fun _ : M ↦ c) 0 := by
  simpa only [mgradient_const] using
    hasWeakMGradientLp_of_contMDiff (I := I) (M := M) hp (contMDiff_const (c := c))

/-- On a compact Riemannian manifold, if `HasWeakMGradientLp I p u g` with `1 < p`, then
`signedPower p ∘ u` is integrable. -/
theorem HasWeakMGradientLp.integrable_signedPower {p : ℝ} (hp : 1 < p) {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    Integrable (fun x ↦ signedPower p (u x)) (TauCeti.riemannianVolume I M) := by
  have hdom : Integrable (fun x ↦ (1 : ℝ) + |u x| ^ p) (TauCeti.riemannianVolume I M) :=
    (integrable_const (1 : ℝ)).add (h.integrable_abs_rpow (zero_lt_one.trans hp))
  refine hdom.mono' ((continuous_signedPower hp).comp_aestronglyMeasurable h.1.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_signedPower hp]
  rcases le_total |u x| 1 with hle | hge
  · calc
      |u x| ^ (p - 1) ≤ (1 : ℝ) ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) hle (sub_pos.mpr hp).le
      _ = 1 := Real.one_rpow _
      _ ≤ 1 + |u x| ^ p := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p)
  · exact (Real.rpow_le_rpow_of_exponent_le hge (by linarith)).trans
      (le_add_of_nonneg_left zero_le_one)

end WeakSobolevCompactAPI

section WeakNeumannEigenvalueDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Weak Neumann `p`-Laplace eigenpair predicate for `(u, g)` solving
`∫ ⟪pLaplaceVec p (g x), gφ x⟫ = lam * ∫ signedPower p (u x) * φ x` against every `W^{1,p}`
test pair `(φ, gφ)`. -/
def IsWeakNeumannPLaplaceEigenpair (p lam : ℝ) (u : M → ℝ)
    (g : (x : M) → TangentSpace I x) : Prop :=
  HasWeakMGradientLp I p u g ∧
    ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace I x), HasWeakMGradientLp I p φ gφ →
      Integrable (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x))
        (TauCeti.riemannianVolume I M) ∧
      Integrable (fun x ↦ signedPower p (u x) * φ x) (TauCeti.riemannianVolume I M) ∧
      (∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x)
          ∂(TauCeti.riemannianVolume I M)) =
        lam * ∫ x, signedPower p (u x) * φ x ∂(TauCeti.riemannianVolume I M)

/-- Definitional characterization of `IsWeakNeumannPLaplaceEigenpair I p lam u g` by weak
`W^{1,p}` gradient membership and the variational identity against all `W^{1,p}` test pairs. -/
@[grind =]
theorem isWeakNeumannPLaplaceEigenpair_iff (p lam : ℝ) (u : M → ℝ)
    (g : (x : M) → TangentSpace I x) :
    IsWeakNeumannPLaplaceEigenpair I p lam u g ↔
      HasWeakMGradientLp I p u g ∧
        ∀ (φ : M → ℝ) (gφ : (x : M) → TangentSpace I x), HasWeakMGradientLp I p φ gφ →
          Integrable (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x))
            (TauCeti.riemannianVolume I M) ∧
          Integrable (fun x ↦ signedPower p (u x) * φ x) (TauCeti.riemannianVolume I M) ∧
          (∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x)
              ∂(TauCeti.riemannianVolume I M)) =
            lam * ∫ x, signedPower p (u x) * φ x ∂(TauCeti.riemannianVolume I M) :=
  Iff.rfl

/-- Weak Neumann `p`-Laplace eigenfunction predicate asserting the existence of a weak `W^{1,p}`
gradient `g` forming a weak Neumann eigenpair `(u, g)` with eigenvalue `lam`. -/
def IsWeakNeumannPLaplaceEigenfunction (p lam : ℝ) (u : M → ℝ) : Prop :=
  ∃ g : (x : M) → TangentSpace I x, IsWeakNeumannPLaplaceEigenpair I p lam u g

/-- Definitional characterization of `IsWeakNeumannPLaplaceEigenfunction I p lam u` as the
existence of a weak `W^{1,p}` gradient `g` forming a weak Neumann eigenpair `(u, g)`. -/
@[grind =]
theorem isWeakNeumannPLaplaceEigenfunction_iff (p lam : ℝ) (u : M → ℝ) :
    IsWeakNeumannPLaplaceEigenfunction I p lam u ↔
      ∃ g : (x : M) → TangentSpace I x, IsWeakNeumannPLaplaceEigenpair I p lam u g :=
  Iff.rfl

/-- Homogeneous `p`-Rayleigh quotient `(∫ ‖g‖ ^ p dV) / (∫ |u| ^ p dV)` of a pair `(u, g)`. -/
def pRayleighQuotientOf (p : ℝ) (u : M → ℝ) (g : (x : M) → TangentSpace I x) : ℝ :=
  (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) /
    (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M))

/-- Definitional unfolding of `pRayleighQuotientOf I p u g` as
`(∫ ‖g‖ ^ p dV) / (∫ |u| ^ p dV)`. -/
theorem pRayleighQuotientOf_def (p : ℝ) (u : M → ℝ) (g : (x : M) → TangentSpace I x) :
    pRayleighQuotientOf I p u g =
      (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) /
        (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) := by
  rw [pRayleighQuotientOf]

/-- Classical `p`-Rayleigh quotient `(∫ ‖mgradient I u‖ ^ p dV) / (∫ |u| ^ p dV)` of `u`. -/
def pRayleighQuotient (p : ℝ) (u : M → ℝ) : ℝ :=
  pRayleighQuotientOf I p u (mgradient I u)

/-- Definitional unfolding of `pRayleighQuotient I p u` as
`(∫ ‖mgradient I u‖ ^ p dV) / (∫ |u| ^ p dV)`. -/
theorem pRayleighQuotient_def (p : ℝ) (u : M → ℝ) :
    pRayleighQuotient I p u =
      (∫ x, ‖mgradient I u x‖ ^ p ∂(TauCeti.riemannianVolume I M)) /
        (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) := by
  rw [pRayleighQuotient, pRayleighQuotientOf]

/-- Admissible zero-signed-power-average cone
`C_p(M) = {u ∈ W^{1,p}(M) : 0 < ∫ |u| ^ p dV, Φ_p(u) ∈ L^1(dV), ∫ Φ_p(u) dV = 0}`. -/
def neumannZeroMeanCone (p : ℝ) : Set (M → ℝ) :=
  {u | (∃ g : (x : M) → TangentSpace I x, HasWeakMGradientLp I p u g) ∧
    0 < (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) ∧
    Integrable (fun x ↦ signedPower p (u x)) (TauCeti.riemannianVolume I M) ∧
    (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume I M)) = 0}

/-- Definitional unfolding of the admissible zero-signed-power-average cone
`neumannZeroMeanCone I p`. -/
theorem neumannZeroMeanCone_def (p : ℝ) :
    neumannZeroMeanCone (M := M) I p =
      {u | (∃ g : (x : M) → TangentSpace I x, HasWeakMGradientLp I p u g) ∧
        0 < (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) ∧
        Integrable (fun x ↦ signedPower p (u x)) (TauCeti.riemannianVolume I M) ∧
        (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume I M)) = 0} := by
  rw [neumannZeroMeanCone]

/-- Membership characterization for `u ∈ neumannZeroMeanCone I p`: existence of a weak `W^{1,p}`
gradient, positive `L^p` norm, integrability of `signedPower p ∘ u`, and vanishing integral of
`signedPower p ∘ u`. -/
@[grind =]
theorem mem_neumannZeroMeanCone_iff (p : ℝ) (u : M → ℝ) :
    u ∈ neumannZeroMeanCone (M := M) I p ↔
      (∃ g : (x : M) → TangentSpace I x, HasWeakMGradientLp I p u g) ∧
        0 < (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) ∧
        Integrable (fun x ↦ signedPower p (u x)) (TauCeti.riemannianVolume I M) ∧
        (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume I M)) = 0 :=
  Iff.rfl

/-- Variational first positive Neumann `p`-Laplace eigenvalue `λ_{1,p}(M)`, defined as the infimum
of `pRayleighQuotientOf I p u g` over weak `W^{1,p}` pairs `(u, g)` with `u ∈ C_p(M)`. -/
def firstNeumannPLaplaceEigenvalue (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ neumannZeroMeanCone (M := M) I p,
    ∃ g : (x : M) → TangentSpace I x,
      HasWeakMGradientLp I p u g ∧ r = pRayleighQuotientOf I p u g}

/-- Definitional unfolding of `firstNeumannPLaplaceEigenvalue I p` as the infimum of
`pRayleighQuotientOf I p u g` over weak `W^{1,p}` pairs `(u, g)` with
`u ∈ neumannZeroMeanCone I p`. -/
theorem firstNeumannPLaplaceEigenvalue_def (p : ℝ) :
    firstNeumannPLaplaceEigenvalue (M := M) I p =
      sInf {r : ℝ | ∃ u ∈ neumannZeroMeanCone (M := M) I p,
        ∃ g : (x : M) → TangentSpace I x,
          HasWeakMGradientLp I p u g ∧ r = pRayleighQuotientOf I p u g} := by
  rw [firstNeumannPLaplaceEigenvalue]

end WeakNeumannEigenvalueDefs

/-! ### Pointwise classical `p`-Laplacian and linearized operators -/

section PointwisePLaplaceOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Classical pointwise `p`-Laplace–Beltrami operator
`Δ_p u(x) = ‖∇u(x)‖ ^ (p - 2) * (Δ u(x) + (p - 2) * Hess u(x)(∇u(x), ∇u(x)) / ‖∇u(x)‖ ^ 2)`. -/
def pLaplaceBeltrami (p : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  ‖mgradient I u x‖ ^ (p - 2) *
    (laplaceBeltrami I u x +
      (p - 2) * (hessian I u x (mgradient I u x) (mgradient I u x) / ‖mgradient I u x‖ ^ 2))

/-- Definitional unfolding of the pointwise classical `p`-Laplace–Beltrami operator
`pLaplaceBeltrami I p u x`. -/
theorem pLaplaceBeltrami_def (p : ℝ) (u : M → ℝ) (x : M) :
    pLaplaceBeltrami I p u x =
      ‖mgradient I u x‖ ^ (p - 2) *
        (laplaceBeltrami I u x +
          (p - 2) *
            (hessian I u x (mgradient I u x) (mgradient I u x) / ‖mgradient I u x‖ ^ 2)) := by
  rw [pLaplaceBeltrami]

/-- Second-order principal part `P_u^{II}(η)(x)` of the linearized `p`-Laplace operator at `u`. -/
def linearizedPLaplaceII (p : ℝ) (u η : M → ℝ) (x : M) : ℝ :=
  ‖mgradient I u x‖ ^ (p - 2) * laplaceBeltrami I η x +
    (p - 2) * ‖mgradient I u x‖ ^ (p - 4) * hessian I η x (mgradient I u x) (mgradient I u x)

/-- Definitional unfolding of the principal linearized `p`-Laplace operator
`linearizedPLaplaceII I p u η x`. -/
theorem linearizedPLaplaceII_def (p : ℝ) (u η : M → ℝ) (x : M) :
    linearizedPLaplaceII I p u η x =
      ‖mgradient I u x‖ ^ (p - 2) * laplaceBeltrami I η x +
        (p - 2) * ‖mgradient I u x‖ ^ (p - 4) *
          hessian I η x (mgradient I u x) (mgradient I u x) := by
  rw [linearizedPLaplaceII]

/-- Full linearized `p`-Laplace operator `P_u(η)(x)` at `u`. -/
def linearizedPLaplace (p : ℝ) (u η : M → ℝ) (x : M) : ℝ :=
  let g := mgradient I u x
  let dη := mgradient I η x
  linearizedPLaplaceII I p u η x +
    (p - 2) * pLaplaceBeltrami I p u x * (inner ℝ g dη / ‖g‖ ^ 2) +
    2 * (p - 2) * ‖g‖ ^ (p - 4) *
      hessian I u x g (dη - (inner ℝ g dη / ‖g‖ ^ 2) • g)

/-- Definitional unfolding of the full linearized `p`-Laplace operator
`linearizedPLaplace I p u η x`. -/
theorem linearizedPLaplace_def (p : ℝ) (u η : M → ℝ) (x : M) :
    linearizedPLaplace I p u η x =
      linearizedPLaplaceII I p u η x +
        (p - 2) * pLaplaceBeltrami I p u x *
          (inner ℝ (mgradient I u x) (mgradient I η x) / ‖mgradient I u x‖ ^ 2) +
        2 * (p - 2) * ‖mgradient I u x‖ ^ (p - 4) *
          hessian I u x (mgradient I u x)
            (mgradient I η x -
              (inner ℝ (mgradient I u x) (mgradient I η x) / ‖mgradient I u x‖ ^ 2) •
                mgradient I u x) := by
  rw [linearizedPLaplace]

/-- At exponent `p = 2`, the pointwise `p`-Laplace–Beltrami operator reduces to
`laplaceBeltrami I u x`. -/
@[simp]
theorem pLaplaceBeltrami_two (u : M → ℝ) (x : M) :
    pLaplaceBeltrami I 2 u x = laplaceBeltrami I u x := by
  simp [pLaplaceBeltrami]

/-- At exponent `p = 2`, the principal linearized `p`-Laplace operator reduces to
`laplaceBeltrami I η x`. -/
@[simp]
theorem linearizedPLaplaceII_two (u η : M → ℝ) (x : M) :
    linearizedPLaplaceII I 2 u η x = laplaceBeltrami I η x := by
  simp [linearizedPLaplaceII]

/-- At exponent `p = 2`, the full linearized `p`-Laplace operator reduces to
`laplaceBeltrami I η x`. -/
@[simp]
theorem linearizedPLaplace_two (u η : M → ℝ) (x : M) :
    linearizedPLaplace I 2 u η x = laplaceBeltrami I η x := by
  simp [linearizedPLaplace]

/-- The classical `p`-Laplacian agrees identically with the principal linearized operator applied
to `u` itself: `Δ_p u(x) = P_u^{II}(u)(x)`. -/
theorem pLaplaceBeltrami_eq_linearizedPLaplaceII_self (p : ℝ) (u : M → ℝ) (x : M) :
    pLaplaceBeltrami I p u x = linearizedPLaplaceII I p u u x := by
  simp only [pLaplaceBeltrami, linearizedPLaplaceII]
  rcases eq_or_ne (mgradient I u x) 0 with hg | hg
  · simp [hg]
  · have hpos : 0 < ‖mgradient I u x‖ := norm_pos_iff.mpr hg
    have hrpow : ‖mgradient I u x‖ ^ (p - 2) / ‖mgradient I u x‖ ^ 2 =
        ‖mgradient I u x‖ ^ (p - 4) := by
      rw [← Real.rpow_natCast ‖mgradient I u x‖ 2, ← Real.rpow_sub hpos]
      congr 1; ring
    have hmul : ‖mgradient I u x‖ ^ (p - 2) *
          ((p - 2) * (hessian I u x (mgradient I u x) (mgradient I u x) / ‖mgradient I u x‖ ^ 2)) =
        (p - 2) * (‖mgradient I u x‖ ^ (p - 2) / ‖mgradient I u x‖ ^ 2) *
          hessian I u x (mgradient I u x) (mgradient I u x) := by ring
    rw [mul_add, hmul, hrpow]

private lemma hessian_sum_left {f : M → ℝ} {x : M} {ι : Type*} (s : Finset ι)
    (v : ι → TangentSpace I x) (w : TangentSpace I x) :
    hessian I f x (∑ i ∈ s, v i) w = ∑ i ∈ s, hessian I f x (v i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma hessian_sum_right {f : M → ℝ} {x : M} {ι : Type*} (s : Finset ι)
    (v : TangentSpace I x) (w : ι → TangentSpace I x) :
    hessian I f x v (∑ i ∈ s, w i) = ∑ i ∈ s, hessian I f x v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma hessian_sub_left {f : M → ℝ} {x : M} (v₁ v₂ w : TangentSpace I x) :
    hessian I f x (v₁ - v₂) w = hessian I f x v₁ w - hessian I f x v₂ w := by
  rw [sub_eq_add_neg, hessian_add_left, ← neg_one_smul ℝ v₂, hessian_smul_left]; ring

private lemma hessian_sub_right {f : M → ℝ} {x : M} (v w₁ w₂ : TangentSpace I x) :
    hessian I f x v (w₁ - w₂) = hessian I f x v w₁ - hessian I f x v w₂ := by
  rw [sub_eq_add_neg, hessian_add_right, ← neg_one_smul ℝ w₂, hessian_smul_right]; ring

private lemma laplaceBeltrami_sub_hessian_eq_sum (η : M → ℝ) (x : M)
    (ν : TangentSpace I x) (hν : ‖ν‖ = 1) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    laplaceBeltrami I η x - hessian I η x ν ν =
      ∑ i, hessian I η x (b i - inner ℝ (b i) ν • ν) (b i - inner ℝ (b i) ν • ν) := by
  intro b
  have hν_sum : ∑ i, inner ℝ (b i) ν • b i = ν := b.sum_repr' ν
  have hν_sq : ∑ i, inner ℝ (b i) ν ^ 2 = 1 := by
    calc
      ∑ i, inner ℝ (b i) ν ^ 2 = ∑ i, inner ℝ ν (inner ℝ (b i) ν • b i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_right, real_inner_comm ν (b i), sq]
      _ = inner ℝ ν (∑ i, inner ℝ (b i) ν • b i) := (inner_sum _ _ _).symm
      _ = inner ℝ ν ν := by rw [hν_sum]
      _ = ‖ν‖ ^ 2 := real_inner_self_eq_norm_sq ν
      _ = 1 := by rw [hν, one_pow]
  rw [laplaceBeltrami_eq_sum_hessian I η x b]
  have hexp : ∀ i,
      hessian I η x (b i - inner ℝ (b i) ν • ν) (b i - inner ℝ (b i) ν • ν) =
        hessian I η x (b i) (b i) - inner ℝ (b i) ν * hessian I η x (b i) ν -
          inner ℝ (b i) ν * hessian I η x ν (b i) +
          inner ℝ (b i) ν ^ 2 * hessian I η x ν ν := fun i ↦ by
    simp only [hessian_sub_left, hessian_sub_right, hessian_smul_left, hessian_smul_right]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hs1 : ∑ i, inner ℝ (b i) ν * hessian I η x (b i) ν = hessian I η x ν ν := by
    calc
      ∑ i, inner ℝ (b i) ν * hessian I η x (b i) ν
          = ∑ i, hessian I η x (inner ℝ (b i) ν • b i) ν := by simp [hessian_smul_left]
      _ = hessian I η x (∑ i, inner ℝ (b i) ν • b i) ν :=
        (hessian_sum_left I Finset.univ _ ν).symm
      _ = hessian I η x ν ν := by rw [hν_sum]
  have hs2 : ∑ i, inner ℝ (b i) ν * hessian I η x ν (b i) = hessian I η x ν ν := by
    calc
      ∑ i, inner ℝ (b i) ν * hessian I η x ν (b i)
          = ∑ i, hessian I η x ν (inner ℝ (b i) ν • b i) := by simp [hessian_smul_right]
      _ = hessian I η x ν (∑ i, inner ℝ (b i) ν • b i) :=
        (hessian_sum_right I Finset.univ ν _).symm
      _ = hessian I η x ν ν := by rw [hν_sum]
  rw [hs1, hs2, hν_sq]; ring

/-- **Local maximum principle for the principal linearized `p`-Laplace operator.** On a
boundaryless `C^2` Riemannian manifold with `C^1` metric, at any local maximum `x` of a `C^2`
function `η` and for every `p > 1` and `u : M → ℝ`, one has `P_u^{II}(η)(x) ≤ 0`. -/
theorem linearizedPLaplaceII_nonpos_of_isLocalMax [I.Boundaryless] {p : ℝ} (hp : 1 < p)
    (u : M → ℝ) {η : M → ℝ} {x : M} (hη : ContMDiffAt I 𝓘(ℝ) 2 η x) (hmax : IsLocalMax η x) :
    linearizedPLaplaceII I p u η x ≤ 0 := by
  rw [linearizedPLaplaceII_def]
  set g := mgradient I u x
  rcases eq_or_ne g 0 with hg0 | hg0
  · simp only [hg0, norm_zero, hessian_zero_left, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg le_rfl _)
      (laplaceBeltrami_nonpos_of_isLocalMax hη BoundarylessManifold.isInteriorPoint hmax)
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    set ν : TangentSpace I x := ‖g‖⁻¹ • g
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have htr := laplaceBeltrami_sub_hessian_eq_sum I η x ν hν_norm
    have hg_eq : g = ‖g‖ • ν := by simp [ν, smul_smul, mul_inv_cancel₀ hgn.ne']
    have hHgg : hessian I η x g g = ‖g‖ ^ 2 * hessian I η x ν ν := by
      conv_lhs => rw [hg_eq]
      rw [hessian_smul_left, hessian_smul_right]; ring
    have hrpow : ‖g‖ ^ (p - 4) * ‖g‖ ^ 2 = ‖g‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_add hgn]; congr 1; ring
    have hcomb : ‖g‖ ^ (p - 2) * laplaceBeltrami I η x +
          (p - 2) * ‖g‖ ^ (p - 4) * hessian I η x g g =
        ‖g‖ ^ (p - 2) * ((p - 1) * hessian I η x ν ν +
          ∑ i, hessian I η x (b i - inner ℝ (b i) ν • ν) (b i - inner ℝ (b i) ν • ν)) := by
      rw [hHgg, ← htr]; linear_combination (p - 2) * hessian I η x ν ν * hrpow
    rw [hcomb]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hgn.le _)
      (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (hessian_self_nonpos_of_isLocalMax hη BoundarylessManifold.isInteriorPoint hmax ν))
        (Finset.sum_nonpos fun i _ ↦
          hessian_self_nonpos_of_isLocalMax hη BoundarylessManifold.isInteriorPoint hmax _))

end PointwisePLaplaceOperators

/-! ### Variational Neumann `p`-Laplace eigenfunction calculus -/

section VariationalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `p`-Rayleigh quotient of any pair `(u, g)` is nonnegative. -/
theorem pRayleighQuotientOf_nonneg (p : ℝ) (u : M → ℝ) (g : (x : M) → TangentSpace I x) :
    0 ≤ pRayleighQuotientOf I p u g :=
  div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- The classical `p`-Rayleigh quotient of any function `u` is nonnegative. -/
theorem pRayleighQuotient_nonneg (p : ℝ) (u : M → ℝ) :
    0 ≤ pRayleighQuotient I p u :=
  pRayleighQuotientOf_nonneg I p u (mgradient I u)

/-- The variational first Neumann `p`-Laplace eigenvalue is nonnegative. -/
theorem firstNeumannPLaplaceEigenvalue_nonneg (p : ℝ) :
    0 ≤ firstNeumannPLaplaceEigenvalue (M := M) I p :=
  Real.sInf_nonneg fun _ ⟨u, _, g, _, hr⟩ ↦ hr ▸ pRayleighQuotientOf_nonneg I p u g

end VariationalCalculus

section VariationalEigenpairAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The variational first Neumann `p`-Laplace eigenvalue is bounded above by the `p`-Rayleigh
quotient of every weak `W^{1,p}` pair `(u, g)` with `u ∈ neumannZeroMeanCone I p`. -/
theorem firstNeumannPLaplaceEigenvalue_le_pRayleighQuotientOf {p : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (hu : u ∈ neumannZeroMeanCone (M := M) I p)
    (hg : HasWeakMGradientLp I p u g) :
    firstNeumannPLaplaceEigenvalue (M := M) I p ≤ pRayleighQuotientOf I p u g := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, g, hg, rfl⟩
  rintro _ ⟨v, -, gv, -, rfl⟩
  exact pRayleighQuotientOf_nonneg I p v gv

/-- Energy identity `∫ ‖g‖ ^ p dV = lam * ∫ |u| ^ p dV` for every weak Neumann `p`-Laplace
eigenpair `(u, g)` with `1 < p`. -/
theorem IsWeakNeumannPLaplaceEigenpair.energy_eq {p lam : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : IsWeakNeumannPLaplaceEigenpair I p lam u g)
    (hp : 1 < p) :
    (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) =
      lam * ∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M) := by
  obtain ⟨_, _, heq⟩ := h.2 u g h.1
  have hlhs : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (g x)) = fun x ↦ ‖g x‖ ^ p :=
    funext fun x ↦ TauCeti.PDE.inner_pLaplaceVec_self hp (g x)
  have hrhs : (fun x ↦ signedPower p (u x) * u x) = fun x ↦ |u x| ^ p :=
    funext fun x ↦ signedPower_mul_self hp (u x)
  rwa [hlhs, hrhs] at heq

/-- Scalar multiples of a weak Neumann `p`-Laplace eigenpair remain eigenpairs for `1 < p`. -/
theorem IsWeakNeumannPLaplaceEigenpair.smul {p lam : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : IsWeakNeumannPLaplaceEigenpair I p lam u g)
    (hp : 1 < p) (c : ℝ) :
    IsWeakNeumannPLaplaceEigenpair I p lam (c • u) (c • g) := by
  refine ⟨h.1.smul c, fun φ gφ hφ ↦ ?_⟩
  obtain ⟨hint₁, hint₂, heq⟩ := h.2 φ gφ hφ
  have hlhs : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p ((c • g) x)) (gφ x)) =
      fun x ↦ signedPower p c * inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x) := by
    ext x
    rw [Pi.smul_apply, pLaplaceVec_smul_real hp c (g x), real_inner_smul_left]
  have hrhs : (fun x ↦ signedPower p ((c • u) x) * φ x) =
      fun x ↦ signedPower p c * (signedPower p (u x) * φ x) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, signedPower_mul, mul_assoc]
  rw [hlhs, hrhs]
  refine ⟨hint₁.const_mul _, hint₂.const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, heq]; ring

/-- Scalar multiples of a weak Neumann `p`-Laplace eigenfunction remain eigenfunctions for
`1 < p`. -/
theorem IsWeakNeumannPLaplaceEigenfunction.smul {p lam : ℝ} {u : M → ℝ}
    (h : IsWeakNeumannPLaplaceEigenfunction I p lam u) (hp : 1 < p) (c : ℝ) :
    IsWeakNeumannPLaplaceEigenfunction I p lam (c • u) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨c • g, hg.smul hp c⟩

/-- The `p`-Rayleigh quotient of any weak Neumann `p`-Laplace eigenpair `(u, g)` with
`0 < ∫ |u| ^ p dV` equals its eigenvalue `lam`. -/
theorem IsWeakNeumannPLaplaceEigenpair.pRayleighQuotientOf_eq {p lam : ℝ} {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : IsWeakNeumannPLaplaceEigenpair I p lam u g)
    (hp : 1 < p) (hpos : 0 < ∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) :
    pRayleighQuotientOf I p u g = lam := by
  rw [pRayleighQuotientOf_def, h.energy_eq hp, mul_div_cancel_right₀ _ hpos.ne']

end VariationalEigenpairAlgebra

section CompactVariationalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integral_rpow_pos_of_continuous_nonneg {p : ℝ} (hp : 0 < p) {f : M → ℝ}
    (hcont : Continuous f) (hnonneg : ∀ x, 0 ≤ f x) {x₀ : M} (hx₀ : 0 < f x₀) :
    0 < ∫ x, f x ^ p ∂(TauCeti.riemannianVolume I M) := by
  have hpow_cont : Continuous fun x ↦ f x ^ p := hcont.rpow_const fun _ ↦ Or.inr hp.le
  have hint : Integrable (fun x ↦ f x ^ p) (TauCeti.riemannianVolume I M) :=
    hpow_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  by_contra! hle
  have h0 := le_antisymm hle (integral_nonneg fun x ↦ Real.rpow_nonneg (hnonneg x) p)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hnonneg x) p) hint).mp h0
  have hmeas_pos := (isOpen_lt continuous_const hcont).measure_pos
    (TauCeti.riemannianVolume I M) ⟨x₀, hx₀⟩
  refine hmeas_pos.ne' (measure_mono_null ?_ (MeasureTheory.ae_iff.mp hae))
  intro y hy hpow
  exact (Real.rpow_pos_of_pos hy p).ne' hpow

/-- On a compact Riemannian manifold, the variational first Neumann `p`-Laplace eigenvalue is
bounded above by the classical `p`-Rayleigh quotient of every `C^1` function in
`neumannZeroMeanCone I p` for `p > 0`. -/
theorem firstNeumannPLaplaceEigenvalue_le_pRayleighQuotient {p : ℝ} (hp : 0 < p) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hcone : u ∈ neumannZeroMeanCone (M := M) I p) :
    firstNeumannPLaplaceEigenvalue (M := M) I p ≤ pRayleighQuotient I p u :=
  firstNeumannPLaplaceEigenvalue_le_pRayleighQuotientOf hcone
    (hasWeakMGradientLp_of_contMDiff hp hu)

/-- On a compact Riemannian manifold, every weak Neumann `p`-Laplace eigenfunction with nonzero
eigenvalue `lam ≠ 0` and `1 < p` has zero signed-power average `∫ Φ_p(u) dV = 0`. -/
theorem IsWeakNeumannPLaplaceEigenfunction.integral_signedPower_eq_zero {p lam : ℝ} {u : M → ℝ}
    (h : IsWeakNeumannPLaplaceEigenfunction I p lam u) (hp : 1 < p) (hlam : lam ≠ 0) :
    (∫ x, signedPower p (u x) ∂(TauCeti.riemannianVolume I M)) = 0 := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨_, _, heq⟩ := hg.2 (fun _ ↦ 1) 0 (hasWeakMGradientLp_const (zero_lt_one.trans hp) 1)
  simp only [Pi.zero_apply, inner_zero_right, integral_zero, mul_one] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left hlam

/-- On a compact Riemannian manifold, every `C^1` weak Neumann `p`-Laplace eigenpair
`(u, mgradient I u)` with `1 < p` that is not identically zero satisfies
`pRayleighQuotient I p u = lam`. -/
theorem pRayleighQuotient_eq_of_contMDiff {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (heig : IsWeakNeumannPLaplaceEigenpair I p lam u (mgradient I u))
    (hne : ∃ x : M, u x ≠ 0) :
    pRayleighQuotient I p u = lam := by
  obtain ⟨x₁, hx₁⟩ := hne
  have hpos : 0 < ∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M) :=
    integral_rpow_pos_of_continuous_nonneg (zero_lt_one.trans hp) hu.continuous.abs
      (fun _ ↦ abs_nonneg _) (abs_pos.mpr hx₁)
  exact heig.pRayleighQuotientOf_eq hp hpos

/-- On a compact connected Riemannian manifold, every nonconstant `C^1` weak Neumann `p`-Laplace
eigenpair `(u, mgradient I u)` with `1 < p` has strictly positive eigenvalue `0 < lam`. -/
theorem eigenvalue_pos_of_nonconstant_contMDiff [PreconnectedSpace M] {p lam : ℝ} (hp : 1 < p)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (heig : IsWeakNeumannPLaplaceEigenpair I p lam u (mgradient I u))
    (hnc : ∃ x y : M, u x ≠ u y) :
    0 < lam := by
  obtain ⟨x, y, hxy⟩ := hnc
  have hex_grad : ∃ x₀ : M, mgradient I u x₀ ≠ 0 := by
    by_contra! hall
    have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) u z = 0 := fun z ↦
      mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp (hall z))
    exact hxy ((hu.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero hmf x y)
  obtain ⟨x₀, hx₀⟩ := hex_grad
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : M, u x₁ ≠ 0 :=
    if hx : u x = 0 then ⟨y, fun hy ↦ hxy (hx.trans hy.symm)⟩ else ⟨x, hx⟩
  have hg_pos : 0 < ∫ z, ‖mgradient I u z‖ ^ p ∂(TauCeti.riemannianVolume I M) :=
    integral_rpow_pos_of_continuous_nonneg (zero_lt_one.trans hp) (continuous_norm_mgradient hu)
      (fun _ ↦ norm_nonneg _) (norm_pos_iff.mpr hx₀)
  have hu_pos : 0 < ∫ z, |u z| ^ p ∂(TauCeti.riemannianVolume I M) :=
    integral_rpow_pos_of_continuous_nonneg (zero_lt_one.trans hp) hu.continuous.abs
      (fun _ ↦ abs_nonneg _) (abs_pos.mpr hx₁)
  have henergy := heig.energy_eq hp
  by_contra! hle
  linarith [mul_nonpos_of_nonpos_of_nonneg hle hu_pos.le]

/-- On a compact Riemannian manifold, every weak Neumann `p`-Laplace eigenfunction with `1 < p`,
`lam ≠ 0`, and `0 < ∫ |u| ^ p dV` belongs to `neumannZeroMeanCone I p`. -/
theorem IsWeakNeumannPLaplaceEigenfunction.mem_neumannZeroMeanCone {p lam : ℝ} {u : M → ℝ}
    (h : IsWeakNeumannPLaplaceEigenfunction I p lam u) (hp : 1 < p) (hlam : lam ≠ 0)
    (hpos : 0 < ∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) :
    u ∈ neumannZeroMeanCone (M := M) I p := by
  have h0 := h.integral_signedPower_eq_zero hp hlam
  obtain ⟨g, hg⟩ := h
  exact ⟨⟨g, hg.1⟩, hpos, hg.1.integrable_signedPower hp, h0⟩

/-- On a compact Riemannian manifold, every continuous weak Neumann `p`-Laplace eigenfunction with
`1 < p` and `lam ≠ 0` that is not identically zero attains a strictly negative value. -/
theorem IsWeakNeumannPLaplaceEigenfunction.exists_neg {p lam : ℝ} {u : M → ℝ}
    (h : IsWeakNeumannPLaplaceEigenfunction I p lam u) (hp : 1 < p) (hlam : lam ≠ 0)
    (hcont : Continuous u) (hne : ∃ x : M, u x ≠ 0) :
    ∃ x : M, u x < 0 := by
  by_contra! hnonneg
  have h0 := h.integral_signedPower_eq_zero hp hlam
  obtain ⟨g, hg⟩ := h
  obtain ⟨x₀, hx₀⟩ := hne
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ (signedPower_nonneg_iff p (u x)).mpr (hnonneg x))
    (hg.1.integrable_signedPower hp)).mp h0
  have hmeas_pos := (isOpen_ne.preimage hcont).measure_pos
    (TauCeti.riemannianVolume I M) ⟨x₀, hx₀⟩
  refine hmeas_pos.ne' (measure_mono_null ?_ (MeasureTheory.ae_iff.mp hae))
  intro y hy hsp
  exact hy ((signedPower_eq_zero_iff p (u y)).mp hsp)

/-- On a compact Riemannian manifold, every continuous weak Neumann `p`-Laplace eigenfunction with
`1 < p` and `lam ≠ 0` that is not identically zero attains a strictly positive value. -/
theorem IsWeakNeumannPLaplaceEigenfunction.exists_pos {p lam : ℝ} {u : M → ℝ}
    (h : IsWeakNeumannPLaplaceEigenfunction I p lam u) (hp : 1 < p) (hlam : lam ≠ 0)
    (hcont : Continuous u) (hne : ∃ x : M, u x ≠ 0) :
    ∃ x : M, 0 < u x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hx⟩ := (h.smul hp (-1)).exists_neg hp hlam (hcont.const_smul (-1))
    ⟨x₀, by simp [hx₀]⟩
  exact ⟨x, by simpa only [Pi.smul_apply, neg_smul, one_smul, neg_lt_zero] using hx⟩

/-- On a compact Riemannian manifold, every continuous weak Neumann `p`-Laplace eigenfunction with
`1 < p` and `lam ≠ 0` that is not identically zero admits a nonzero scalar multiple `c • u`
normalized so that `min_M (c • u) = -1 < 0 < max_M (c • u) ≤ 1` and `|(c • u) x| ≤ 1` everywhere. -/
theorem IsWeakNeumannPLaplaceEigenfunction.exists_rescaled {p lam : ℝ} {u : M → ℝ}
    (h : IsWeakNeumannPLaplaceEigenfunction I p lam u) (hp : 1 < p) (hlam : lam ≠ 0)
    (hcont : Continuous u) (hne : ∃ x : M, u x ≠ 0) :
    ∃ (c : ℝ) (x_min x_max : M), c ≠ 0 ∧
      IsWeakNeumannPLaplaceEigenfunction I p lam (c • u) ∧
      IsMinOn (c • u) univ x_min ∧ (c • u) x_min = -1 ∧
      IsMaxOn (c • u) univ x_max ∧ 0 < (c • u) x_max ∧ (c • u) x_max ≤ 1 ∧
      ∀ x : M, |(c • u) x| ≤ 1 := by
  obtain ⟨x_neg, hx_neg⟩ := h.exists_neg hp hlam hcont hne
  obtain ⟨x_pos, hx_pos⟩ := h.exists_pos hp hlam hcont hne
  obtain ⟨x_min, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨x_neg, mem_univ _⟩ hcont.continuousOn
  obtain ⟨x_max, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x_pos, mem_univ _⟩ hcont.continuousOn
  have hmin_neg : u x_min < 0 := lt_of_le_of_lt (hmin (mem_univ x_neg)) hx_neg
  have hmax_pos : 0 < u x_max := lt_of_lt_of_le hx_pos (hmax (mem_univ x_pos))
  have habs : ∀ {v : M → ℝ} {y₁ y₂ : M}, IsMinOn v univ y₁ → v y₁ = -1 →
      IsMaxOn v univ y₂ → v y₂ ≤ 1 → ∀ x, |v x| ≤ 1 := fun h₁ heq₁ h₂ hle₂ x ↦
    abs_le.mpr ⟨heq₁ ▸ h₁ (mem_univ x), (h₂ (mem_univ x)).trans hle₂⟩
  rcases le_or_gt (u x_max) (-u x_min) with hdom | hdom
  · set c := (-u x_min)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr hmin_neg)
    have hmin_c : IsMinOn (c • u) univ x_min := fun _ hx ↦
      mul_le_mul_of_nonneg_left (hmin hx) hc_pos.le
    have hmax_c : IsMaxOn (c • u) univ x_max := fun _ hx ↦
      mul_le_mul_of_nonneg_left (hmax hx) hc_pos.le
    have heq_min : (c • u) x_min = -1 := by
      simp only [Pi.smul_apply, smul_eq_mul, c]
      have hne0 := hmin_neg.ne
      field_simp
    have hle_max : (c • u) x_max ≤ 1 :=
      (inv_mul_le_iff₀ (neg_pos.mpr hmin_neg)).mpr (by linarith)
    exact ⟨c, x_min, x_max, hc_pos.ne', h.smul hp c, hmin_c, heq_min, hmax_c,
      mul_pos hc_pos hmax_pos, hle_max, habs hmin_c heq_min hmax_c hle_max⟩
  · set c := -(u x_max)⁻¹
    have hc_neg : c < 0 := neg_lt_zero.mpr (inv_pos.mpr hmax_pos)
    have hmin_c : IsMinOn (c • u) univ x_max := fun _ hx ↦
      mul_le_mul_of_nonpos_left (hmax hx) hc_neg.le
    have hmax_c : IsMaxOn (c • u) univ x_min := fun _ hx ↦
      mul_le_mul_of_nonpos_left (hmin hx) hc_neg.le
    have heq_min : (c • u) x_max = -1 := by
      simp only [Pi.smul_apply, smul_eq_mul, c]
      have hne0 := hmax_pos.ne'
      field_simp
    have hle_max : (c • u) x_min ≤ 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, c]
      have hmul_eq : -(u x_max)⁻¹ * u x_min = (u x_max)⁻¹ * (-u x_min) := by ring
      rw [hmul_eq]
      exact (inv_mul_le_iff₀ hmax_pos).mpr (by linarith)
    exact ⟨c, x_max, x_min, hc_neg.ne, h.smul hp c, hmin_c, heq_min, hmax_c,
      mul_pos_of_neg_of_neg hc_neg hmin_neg, hle_max, habs hmin_c heq_min hmax_c hle_max⟩

/-- **Nonlinear composition test identity** on a compact Riemannian manifold: for any `C^1` weak
Neumann `p`-Laplace eigenpair `(u, mgradient I u)` with `1 < p` and any `C^1` scalar function
`Ψ : ℝ → ℝ`, one has
`∫ deriv Ψ (u x) * ‖mgradient I u x‖ ^ p dV = lam * ∫ signedPower p (u x) * Ψ (u x) dV`. -/
theorem integral_comp_eq_of_contMDiff_eigenfunction {p lam : ℝ} (hp : 1 < p) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (heig : IsWeakNeumannPLaplaceEigenpair I p lam u (mgradient I u))
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) :
    (∫ x, deriv Ψ (u x) * ‖mgradient I u x‖ ^ p ∂(TauCeti.riemannianVolume I M)) =
      lam * ∫ x, signedPower p (u x) * Ψ (u x) ∂(TauCeti.riemannianVolume I M) := by
  have hcomp : ContMDiff I 𝓘(ℝ) 1 (Ψ ∘ u) := hΨ.contMDiff.comp hu
  obtain ⟨_, _, heq⟩ := heig.2 (Ψ ∘ u) (mgradient I (Ψ ∘ u))
    (hasWeakMGradientLp_of_contMDiff (zero_lt_one.trans hp) hcomp)
  have hlhs : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I u x))
        (mgradient I (Ψ ∘ u) x)) =
      fun x ↦ deriv Ψ (u x) * ‖mgradient I u x‖ ^ p := by
    ext x
    rw [mgradient_comp_deriv (hΨ.differentiable one_ne_zero (u x))
      (hu.mdifferentiableAt one_ne_zero), real_inner_smul_right,
      TauCeti.PDE.inner_pLaplaceVec_self hp]
  simpa only [hlhs, Function.comp_apply] using heq

end CompactVariationalCalculus

end TauCeti.Manifold

end
