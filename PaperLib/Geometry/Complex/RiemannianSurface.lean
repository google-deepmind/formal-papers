module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.Orientation.Rotation
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Surface

import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Oriented Riemannian Surfaces, Compatible Metrics, and Conformal Holomorphicity

On a two-dimensional smooth manifold `M`, an orientation and a smooth Riemannian metric determine
a canonical smooth almost complex structure by fiberwise `+π/2` rotation in each tangent plane.
Conversely, every smooth almost complex structure `J` on a two-dimensional manifold has vanishing
Nijenhuis tensor (`TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_zero_of_finrank_eq_two`) and
induces a canonical manifold orientation in which every pair `(v, J v)` (`v ≠ 0`) is positively
oriented.

This module establishes the two classical pillars of two-dimensional complex–conformal geometry
directly on `TauCeti`'s canonical manifold orientation, Riemannian metric, and smooth almost
complex structure APIs:

1. **Canonical integrable almost complex structure on oriented Riemannian surfaces**: every
   oriented smooth Riemannian surface `(M, g, o)` carries a unique smooth almost complex structure
   `J = o.almostComplexStructure` that is fiberwise orthogonal for `g`, positively oriented
   (`J (b 0) = b 1` on positively oriented orthonormal tangent bases), and formally integrable
   (`J.nijenhuis = 0`).
2. **Conformal equivalence and holomorphic–conformal equivalence**: any two smooth Riemannian
   metrics compatible with a fixed smooth almost complex structure `J` on a two-manifold are
   smoothly conformally equivalent; and a smooth diffeomorphism `f` between two-manifolds equipped
   with compatible metrics `(J, g)` and `(J', g')` is pseudoholomorphic if and only if `f` is a
   conformal diffeomorphism preserving the canonical orientations induced by `J` and `J'`.

## Main declarations

* `TauCeti.AlmostComplexStructure.basisOfNeZero`,
  `TauCeti.AlmostComplexStructure.basisOfNeZero_orientation`:
  adapted basis `(v, J v)` of a two-dimensional real vector space with an almost complex structure
  and agreement with `TauCeti.AlmostComplexStructure.orientation`.
* `TauCeti.Manifold.Orientation.rightAngleRotationSection`,
  `TauCeti.Manifold.Orientation.almostComplexStructure`: canonical `+π/2`-rotation smooth almost
  complex structure of an oriented smooth Riemannian surface.
* `TauCeti.oriented_riemannian_surface_almost_complex_and_integrable`: existence, orthogonality,
  orientation compatibility, Nijenhuis integrability, and uniqueness of the canonical almost
  complex structure on an oriented Riemannian surface.
* `TauCeti.SmoothAlmostComplexStructure.IsCompatibleMetric`,
  `Bundle.ContMDiffRiemannianMetric.ConformallyEquivalent`, `TauCeti.IsConformalDiffeomorph`:
  compatibility of a Riemannian metric with an almost complex structure, smooth conformal
  equivalence of metrics, and conformal diffeomorphisms.
* `TauCeti.compatible_metrics_conformallyEquivalent`: any two `J`-compatible smooth Riemannian
  metrics on a two-manifold are smoothly conformally equivalent.
* `TauCeti.isPseudoholomorphic_iff_isConformal_and_isOrientationPreserving`,
  `TauCeti.compatible_metrics_conformal_and_pseudoholomorphic_iff`:
  conformal equivalence of compatible metrics together with the characterization of
  pseudoholomorphic diffeomorphisms as orientation-preserving conformal diffeomorphisms.
* `TauCeti.isPseudoholomorphic_refl_complex`, `TauCeti.isConformalDiffeomorph_conj_complex`,
  `TauCeti.not_isOrientationPreservingAt_conj_complex`,
  `TauCeti.not_isPseudoholomorphic_conj_complex`: positive and negative witnesses on `ℂ` (the
  identity is pseudoholomorphic, while complex conjugation is conformal yet orientation-reversing
  and not pseudoholomorphic).

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer Universitext, 2005, Chapter 2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Chapter 2 and Appendix C.6.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Wiley, 1969,
  Chapter IX.
-/

public section

open Bundle Filter Module Set
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace TauCeti

/-! ### Linear algebra of almost complex structures in real dimension two -/

namespace AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For a nonzero vector `v` in a two-dimensional real vector space with an almost complex
structure `J`, the pair `![v, J v]` is linearly independent. -/
theorem linearIndependent_pair_of_ne_zero (J : AlmostComplexStructure V) {v : V} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, J v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hJv : J v = (-(c 0 / c 1)) • v := by
      have hsub : c 1 • J v = (-c 0) • v := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hc
      calc J v = (c 1)⁻¹ • (c 1 • J v) := by rw [inv_smul_smul₀ h1]
        _ = (c 1)⁻¹ • ((-c 0) • v) := by rw [hsub]
        _ = (-(c 0 / c 1)) • v := by rw [smul_smul]; congr 1; ring
    have hsq := congrArg J hJv
    rw [J.apply_apply, map_smul, hJv, smul_smul] at hsq
    have hzero : (1 + (-(c 0 / c 1)) * (-(c 0 / c 1))) • v = 0 := by
      rw [add_smul, one_smul, ← hsq, add_neg_cancel]
    have hpos : 0 < 1 + (-(c 0 / c 1)) * (-(c 0 / c 1)) := by nlinarith [sq_nonneg (c 0 / c 1)]
    exact hv ((smul_eq_zero.mp hzero).resolve_left hpos.ne')
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hv
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- Basis `![v, J v]` of a two-dimensional real vector space with an almost complex structure `J`,
generated by any nonzero vector `v`. -/
def basisOfNeZero (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V = 2)
    {v : V} (hv : v ≠ 0) : Module.Basis (Fin 2) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank (J.linearIndependent_pair_of_ne_zero hv)
    (by simp [hV])

@[simp]
theorem basisOfNeZero_zero (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V = 2)
    {v : V} (hv : v ≠ 0) : J.basisOfNeZero hV hv 0 = v := by
  simp [basisOfNeZero]

@[simp]
theorem basisOfNeZero_one (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V = 2)
    {v : V} (hv : v ≠ 0) : J.basisOfNeZero hV hv 1 = J v := by
  simp [basisOfNeZero]

/-- All bases of the form `(v, J v)` (`v ≠ 0`) determine the same orientation on a two-dimensional
real vector space. -/
theorem basisOfNeZero_orientation_eq (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V = 2)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    (J.basisOfNeZero hV hv).orientation = (J.basisOfNeZero hV hw).orientation := by
  let bv := J.basisOfNeZero hV hv
  let bw := J.basisOfNeZero hV hw
  let a : ℝ := bv.repr w 0
  let b : ℝ := bv.repr w 1
  have hw_exp : w = a • v + b • J v := by
    have hsum := (bv.sum_repr w).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [bv, a, b] using hsum
  have hJw_exp : J w = (-b) • v + a • J v := by
    calc J w = J (a • v + b • J v) := by rw [hw_exp]
      _ = a • J v + b • J (J v) := by rw [map_add, map_smul, map_smul]
      _ = (-b) • v + a • J v := by rw [J.apply_apply, smul_neg, ← neg_smul, add_comm]
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2, zero_smul, zero_smul, add_zero] at hw_exp
      exact hw hw_exp
    rcases hne with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb]
  have hdet : bv.det bw = a ^ 2 + b ^ 2 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    have hv0 : bv.repr v 0 = 1 := by
      rw [show v = bv 0 from (J.basisOfNeZero_zero hV hv).symm, bv.repr_self]; simp
    have hv1 : bv.repr v 1 = 0 := by
      rw [show v = bv 0 from (J.basisOfNeZero_zero hV hv).symm, bv.repr_self]; simp
    have hJv0 : bv.repr (J v) 0 = 0 := by
      rw [show J v = bv 1 from (J.basisOfNeZero_one hV hv).symm, bv.repr_self]; simp
    have hJv1 : bv.repr (J v) 1 = 1 := by
      rw [show J v = bv 1 from (J.basisOfNeZero_one hV hv).symm, bv.repr_self]; simp
    have h00 : bv.toMatrix bw 0 0 = a := by
      simp [Module.Basis.toMatrix_apply, bw, a]
    have h10 : bv.toMatrix bw 1 0 = b := by
      simp [Module.Basis.toMatrix_apply, bw, b]
    have h01 : bv.toMatrix bw 0 1 = -b := by
      simp [Module.Basis.toMatrix_apply, bw, hJw_exp, map_add, map_smul, hv0, hJv0]
    have h11 : bv.toMatrix bw 1 1 = a := by
      simp [Module.Basis.toMatrix_apply, bw, hJw_exp, map_add, map_smul, hv1, hJv1]
    rw [h00, h10, h01, h11]
    ring
  rw [Module.Basis.orientation_eq_iff_det_pos]
  linarith

/-- Every basis `(v, J v)` with `v ≠ 0` realizes the canonical orientation of `J`. -/
theorem basisOfNeZero_orientation [FiniteDimensional ℝ V]
    (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V = 2)
    {v : V} (hv : v ≠ 0) :
    (J.basisOfNeZero hV hv).orientation = J.orientation hV := by
  symm
  refine J.orientation_eq_basis_orientation (n := 1) (b := J.basisOfNeZero hV hv) ?_ hV
  intro i
  fin_cases i
  simp

/-- Pointwise linear-algebraic heart of metric compatibility in dimension two: if two symmetric
positive-definite bilinear forms `g₁, g₂` on a two-dimensional space are both `J`-orthogonal,
then `g₂ = λ • g₁` for a unique positive scalar `λ`. -/
theorem exists_pos_smul_eq_of_isCompatible (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 2)
    (g₁ g₂ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym₁ : ∀ u w, g₁ u w = g₁ w u) (hsym₂ : ∀ u w, g₂ u w = g₂ w u)
    (hpos₁ : ∀ u, u ≠ 0 → 0 < g₁ u u) (hpos₂ : ∀ u, u ≠ 0 → 0 < g₂ u u)
    (hcomp₁ : ∀ u w, g₁ (J u) (J w) = g₁ u w) (hcomp₂ : ∀ u w, g₂ (J u) (J w) = g₂ u w) :
    ∃ c : ℝ, 0 < c ∧ ∀ u w, g₂ u w = c * g₁ u w := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have horth₁ : g₁ v (J v) = 0 := by
    have h1 : g₁ (J v) (J (J v)) = g₁ v (J v) := hcomp₁ v (J v)
    rw [J.apply_apply, map_neg, hsym₁ (J v) v] at h1
    linarith
  have horth₂ : g₂ v (J v) = 0 := by
    have h2 : g₂ (J v) (J (J v)) = g₂ v (J v) := hcomp₂ v (J v)
    rw [J.apply_apply, map_neg, hsym₂ (J v) v] at h2
    linarith
  have h1pos : 0 < g₁ v v := hpos₁ v hv
  have h2pos : 0 < g₂ v v := hpos₂ v hv
  let c : ℝ := g₂ v v / g₁ v v
  refine ⟨c, div_pos h2pos h1pos, fun u w ↦ ?_⟩
  let b := J.basisOfNeZero hV hv
  have hu : u = b.repr u 0 • v + b.repr u 1 • J v := by
    have h := (b.sum_repr u).symm
    rw [Fin.sum_univ_two] at h
    simpa [b] using h
  have hw : w = b.repr w 0 • v + b.repr w 1 • J v := by
    have h := (b.sum_repr w).symm
    rw [Fin.sum_univ_two] at h
    simpa [b] using h
  have hc : g₂ v v = c * g₁ v v := by dsimp [c]; field_simp [h1pos.ne']
  rw [hu, hw]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hcomp₁ v v, hcomp₂ v v, horth₁, horth₂, hsym₁ (J v) v, hsym₂ (J v) v]
  rw [hc]
  ring

/-- Pointwise linear-algebraic heart of "conformal + orientation-preserving ⇒ complex-linear":
a conformal linear equivalence between two-dimensional almost complex spaces with compatible
inner products preserves orientation if and only if it is `J`-linear. -/
theorem map_apply_eq_of_conformal_of_orientation
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (J : AlmostComplexStructure V) (J' : AlmostComplexStructure W)
    (hV : Module.finrank ℝ V = 2) (hW : Module.finrank ℝ W = 2)
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (g' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hsym : ∀ u w, g u w = g w u) (hsym' : ∀ u w, g' u w = g' w u)
    (hpos' : ∀ u, u ≠ 0 → 0 < g' u u)
    (hcomp : ∀ u w, g (J u) (J w) = g u w) (hcomp' : ∀ u w, g' (J' u) (J' w) = g' u w)
    (e : V ≃ₗ[ℝ] W) (c : ℝ)
    (hconf : ∀ u w, g' (e u) (e w) = c * g u w)
    (horient : _root_.Orientation.map (Fin 2) e (J.orientation hV) = J'.orientation hW) :
    ∀ v, e (J v) = J' (e v) := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hev : e v ≠ 0 := fun h0 ↦ hv (e.map_eq_zero_iff.mp h0)
  have horth : g v (J v) = 0 := by
    have h1 := hcomp v (J v)
    rw [J.apply_apply, map_neg, hsym (J v) v] at h1
    linarith
  have horth' : g' (e v) (J' (e v)) = 0 := by
    have h1 := hcomp' (e v) (J' (e v))
    rw [J'.apply_apply, map_neg, hsym' (J' (e v)) (e v)] at h1
    linarith
  let b' := J'.basisOfNeZero hW hev
  let a : ℝ := b'.repr (e (J v)) 0
  let d : ℝ := b'.repr (e (J v)) 1
  have heJv : e (J v) = a • e v + d • J' (e v) := by
    have h := (b'.sum_repr (e (J v))).symm
    rw [Fin.sum_univ_two] at h
    simpa [b', a, d] using h
  have hg'pos : 0 < g' (e v) (e v) := hpos' (e v) hev
  have ha0 : a = 0 := by
    have h1 : g' (e v) (e (J v)) = 0 := by rw [hconf, horth, mul_zero]
    rw [heJv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, horth', mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hg'pos.ne'
  have hd_sq : d ^ 2 = 1 := by
    have h1 : g' (e (J v)) (e (J v)) = g' (e v) (e v) := by
      rw [hconf, hcomp, ← hconf]
    rw [heJv, ha0, zero_smul, zero_add] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hcomp' (e v) (e v)] at h1
    have h2 : (d ^ 2 - 1) * g' (e v) (e v) = 0 := by nlinarith
    have h3 : d ^ 2 - 1 = 0 := (mul_eq_zero.mp h2).resolve_right hg'pos.ne'
    linarith
  have hd_pos : 0 < d := by
    let b := J.basisOfNeZero hV hv
    have hor1 : (b.map e).orientation = b'.orientation := by
      rw [Module.Basis.orientation_map, J.basisOfNeZero_orientation hV hv, horient,
        J'.basisOfNeZero_orientation hW hev]
    have hev0 : b'.repr (e v) 0 = 1 := by
      rw [show e v = b' 0 from (J'.basisOfNeZero_zero hW hev).symm, b'.repr_self]; simp
    have hev1 : b'.repr (e v) 1 = 0 := by
      rw [show e v = b' 0 from (J'.basisOfNeZero_zero hW hev).symm, b'.repr_self]; simp
    have hJev0 : b'.repr (J' (e v)) 0 = 0 := by
      rw [show J' (e v) = b' 1 from (J'.basisOfNeZero_one hW hev).symm, b'.repr_self]; simp
    have hJev1 : b'.repr (J' (e v)) 1 = 1 := by
      rw [show J' (e v) = b' 1 from (J'.basisOfNeZero_one hW hev).symm, b'.repr_self]; simp
    have hdet : b'.det (b.map e) = d := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      have h00 : b'.toMatrix (b.map e) 0 0 = 1 := by
        simp [Module.Basis.toMatrix_apply, b, hev0]
      have h10 : b'.toMatrix (b.map e) 1 0 = 0 := by
        simp [Module.Basis.toMatrix_apply, b, hev1]
      have h01 : b'.toMatrix (b.map e) 0 1 = 0 := by
        simp [Module.Basis.toMatrix_apply, b, heJv, ha0, hJev0]
      have h11 : b'.toMatrix (b.map e) 1 1 = d := by
        simp [Module.Basis.toMatrix_apply, b, heJv, ha0, hJev1]
      rw [h00, h10, h01, h11]
      ring
    have hpos_det : 0 < b'.det (b.map e) :=
      (Module.Basis.orientation_eq_iff_det_pos b' (b.map e)).mp hor1.symm
    linarith
  have hd1 : d = 1 := by nlinarith
  rw [heJv, ha0, hd1, zero_smul, zero_add, one_smul]

end AlmostComplexStructure

/-! ### Canonical integrable almost complex structure of an oriented Riemannian surface -/

namespace Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Fiberwise `+π/2` rotation on an oriented smooth Riemannian surface, bundled as a smooth section
of the tangent endomorphism bundle `End(TM)`. -/
@[expose] def rightAngleRotationSection (o : Manifold.Orientation I M (Fin 2)) :
    ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun x :=
    let := o.fact_finrank_tangentSpace x
    (o.orientationAt x).rightAngleRotation.toContinuousLinearMap
  contMDiff_toFun := by
    intro x
    set e := trivializationAt E (TangentSpace I) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hs := Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (e := e) (e' := e)
      (Module.finBasis ℝ E) (f := id) contMDiffOn_id (fun _ hy ↦ ⟨hy, hy⟩) (u := e.baseSet)
      (A := fun y ↦
        let := o.fact_finrank_tangentSpace y
        (o.orientationAt y).rightAngleRotation.toContinuousLinearMap)
      (fun j y hy ↦ by
        have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
        have hX := (e.contMDiffOn_localFrame_baseSet (I := I) ∞
          (Module.finBasis ℝ E) j).contMDiffAt (e.open_baseSet.mem_nhds hy)
        exact (o.contMDiffAt_rightAngleRotation hX).contMDiffWithinAt)
    exact hs.contMDiffAt (e.open_baseSet.mem_nhds hx)

/-- Evaluating `rightAngleRotationSection` at a point `x` gives fiberwise
`Orientation.rightAngleRotation`. -/
@[simp]
theorem rightAngleRotationSection_apply (o : Manifold.Orientation I M (Fin 2)) (x : M) :
    o.rightAngleRotationSection x =
      let := o.fact_finrank_tangentSpace x
      (o.orientationAt x).rightAngleRotation.toContinuousLinearMap := rfl

/-- The canonical smooth almost complex structure of an oriented smooth Riemannian surface,
defined fiberwise by rotation through `+π/2`. -/
@[expose] def almostComplexStructure (o : Manifold.Orientation I M (Fin 2)) :
    SmoothAlmostComplexStructure I M where
  toEndomorphism := o.rightAngleRotationSection
  square_neg x := by
    ext v
    let := o.fact_finrank_tangentSpace x
    dsimp [rightAngleRotationSection]
    exact (o.orientationAt x).rightAngleRotation_rightAngleRotation v

/-- Evaluating the canonical almost complex structure on a tangent vector gives Mathlib's
`Orientation.rightAngleRotation`. -/
@[simp]
theorem almostComplexStructure_apply (o : Manifold.Orientation I M (Fin 2)) (x : M)
    (v : TangentSpace I x) :
    o.almostComplexStructure x v =
      (let := o.fact_finrank_tangentSpace x
       (o.orientationAt x).rightAngleRotation v) := by
  rfl

/-- The canonical almost complex structure is fiberwise orthogonal for the Riemannian metric. -/
theorem almostComplexStructure_inner (o : Manifold.Orientation I M (Fin 2)) (x : M)
    (v w : TangentSpace I x) :
    inner ℝ (o.almostComplexStructure x v) (o.almostComplexStructure x w) = inner ℝ v w := by
  let := o.fact_finrank_tangentSpace x
  exact (o.orientationAt x).rightAngleRotation.inner_map_map v w

/-- The canonical almost complex structure preserves tangent norms. -/
theorem almostComplexStructure_norm (o : Manifold.Orientation I M (Fin 2)) (x : M)
    (v : TangentSpace I x) :
    ‖o.almostComplexStructure x v‖ = ‖v‖ := by
  let := o.fact_finrank_tangentSpace x
  exact (o.orientationAt x).rightAngleRotation.norm_map v

/-- Every tangent vector is orthogonal to its image under `o.almostComplexStructure`. -/
theorem almostComplexStructure_inner_self (o : Manifold.Orientation I M (Fin 2)) (x : M)
    (v : TangentSpace I x) :
    inner ℝ (o.almostComplexStructure x v) v = 0 := by
  let := o.fact_finrank_tangentSpace x
  exact (o.orientationAt x).inner_rightAngleRotation_self v

/-- On any positively oriented orthonormal tangent basis `(e₀, e₁)`, `o.almostComplexStructure`
sends `e₀` to `e₁`. -/
theorem almostComplexStructure_basis_zero (o : Manifold.Orientation I M (Fin 2)) (x : M)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hb : b.toBasis.orientation = o.orientationAt x) :
    o.almostComplexStructure x (b 0) = b 1 := by
  let := o.fact_finrank_tangentSpace x
  exact (o.orientationAt x).rightAngleRotation_basis_zero hb

/-- The orientation induced by `o.almostComplexStructure` recovers the original orientation `o`. -/
theorem almostComplexStructure_orientation_eq (o : Manifold.Orientation I M (Fin 2)) :
    o.almostComplexStructure.orientation (by simpa using o.card_eq.symm) = o := by
  have hE : Module.finrank ℝ E = 2 := by simpa using o.card_eq.symm
  apply Manifold.Orientation.ext
  intro x
  rw [SmoothAlmostComplexStructure.orientationAt_orientation]
  have hTx : Module.finrank ℝ (TangentSpace I x) = 2 :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hE
  let := o.fact_finrank_tangentSpace x
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (o.orientationAt x).finOrthonormalBasis (by omega) hTx
  have hb : b.toBasis.orientation = o.orientationAt x :=
    (o.orientationAt x).finOrthonormalBasis_orientation (by omega) hTx
  have hb0 : b 0 ≠ 0 := b.toBasis.ne_zero 0
  rw [← (o.almostComplexStructure.almostComplexStructureAt x).basisOfNeZero_orientation hTx hb0]
  rw [← hb]
  congr 1
  ext i
  fin_cases i
  · change ((o.almostComplexStructure.almostComplexStructureAt x).basisOfNeZero hTx hb0) 0 = b 0
    rw [AlmostComplexStructure.basisOfNeZero_zero]
  · change ((o.almostComplexStructure.almostComplexStructureAt x).basisOfNeZero hTx hb0) 1 = b 1
    rw [AlmostComplexStructure.basisOfNeZero_one,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact o.almostComplexStructure_basis_zero x b hb

/-- The Nijenhuis tensor of `o.almostComplexStructure` vanishes identically. -/
theorem almostComplexStructure_nijenhuis_eq_zero (o : Manifold.Orientation I M (Fin 2)) :
    o.almostComplexStructure.nijenhuis = 0 :=
  o.almostComplexStructure.nijenhuis_eq_zero_of_finrank_eq_two (by simpa using o.card_eq.symm)

end Manifold.Orientation

/-- **Canonical integrable almost complex structure on an oriented Riemannian surface.**
Every oriented smooth Riemannian surface `(M, g, o)` carries a unique smooth almost complex
structure `J : SmoothAlmostComplexStructure I M` that is fiberwise orthogonal for `g`, induces
the given orientation `o` (`J.orientation = o`), and has vanishing Nijenhuis tensor
(`J.nijenhuis = 0`). -/
theorem oriented_riemannian_surface_almost_complex_and_integrable
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (o : Manifold.Orientation I M (Fin 2)) :
    ∃! J : SmoothAlmostComplexStructure I M,
      (∀ x (v w : TangentSpace I x), inner ℝ (J x v) (J x w) = inner ℝ v w) ∧
      J.orientation (by simpa using o.card_eq.symm) = o ∧
      J.nijenhuis = 0 := by
  have hE : Module.finrank ℝ E = 2 := by simpa using o.card_eq.symm
  refine ⟨o.almostComplexStructure,
    ⟨o.almostComplexStructure_inner, o.almostComplexStructure_orientation_eq,
      o.almostComplexStructure_nijenhuis_eq_zero⟩, ?_⟩
  rintro J ⟨hJ_orth, hJ_or, -⟩
  apply SmoothAlmostComplexStructure.toEndomorphism_injective
  ext x v
  have hTx : Module.finrank ℝ (TangentSpace I x) = 2 :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hE
  have horAt : (J.almostComplexStructureAt x).orientation hTx =
      (o.almostComplexStructure.almostComplexStructureAt x).orientation hTx := by
    rw [← SmoothAlmostComplexStructure.orientationAt_orientation J hE x,
      ← SmoothAlmostComplexStructure.orientationAt_orientation o.almostComplexStructure hE x,
      hJ_or, o.almostComplexStructure_orientation_eq]
  have hlin := AlmostComplexStructure.map_apply_eq_of_conformal_of_orientation
    (J.almostComplexStructureAt x) (o.almostComplexStructure.almostComplexStructureAt x)
    hTx hTx
    (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))
    (fun u w ↦ real_inner_comm w u) (fun u w ↦ real_inner_comm w u)
    (fun u hu ↦ real_inner_self_pos.mpr hu)
    (fun u w ↦ by simp [innerₗ_apply_apply, hJ_orth x u w])
    (fun u w ↦ by simp [innerₗ_apply_apply])
    (LinearEquiv.refl ℝ (TangentSpace I x)) 1
    (fun u w ↦ by simp) (by simpa using horAt)
  simpa [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hlin v

/-! ### Metric compatibility, conformal equivalence, and conformal–holomorphic equivalence -/

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth Riemannian metric `g` on `M` is **compatible** with a smooth almost complex structure
`J` if `J_x` is an isometry of `g_x` on every tangent space. -/
@[expose] def IsCompatibleMetric (J : SmoothAlmostComplexStructure I M)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : Prop :=
  ∀ x (v w : TangentSpace I x), g.inner x (J x v) (J x w) = g.inner x v w

/-- Definitional unfolding of `IsCompatibleMetric`. -/
theorem isCompatibleMetric_def (J : SmoothAlmostComplexStructure I M)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    J.IsCompatibleMetric g =
      ∀ x (v w : TangentSpace I x), g.inner x (J x v) (J x w) = g.inner x v w := rfl

/-- Pointwise characterization of `IsCompatibleMetric`. -/
theorem isCompatibleMetric_iff (J : SmoothAlmostComplexStructure I M)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    J.IsCompatibleMetric g ↔
      ∀ x (v w : TangentSpace I x), g.inner x (J x v) (J x w) = g.inner x v w := Iff.rfl

end SmoothAlmostComplexStructure

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two smooth Riemannian metrics `g₁, g₂` on `M` are **conformally equivalent** if `g₂ = λ • g₁`
for a smooth strictly positive function `λ : M → ℝ`. -/
@[expose] def ConformallyEquivalent
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : Prop :=
  ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
    ∀ x (v w : TangentSpace I x), g₂.inner x v w = c x * g₁.inner x v w

/-- Definitional unfolding of `ConformallyEquivalent`. -/
theorem conformallyEquivalent_def
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    g₁.ConformallyEquivalent g₂ =
      ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
        ∀ x (v w : TangentSpace I x), g₂.inner x v w = c x * g₁.inner x v w := rfl

/-- Characterization of `ConformallyEquivalent`. -/
theorem conformallyEquivalent_iff
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    g₁.ConformallyEquivalent g₂ ↔
      ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
        ∀ x (v w : TangentSpace I x), g₂.inner x v w = c x * g₁.inner x v w := Iff.rfl

/-- Conformal equivalence of smooth Riemannian metrics is reflexive. -/
theorem ConformallyEquivalent.refl
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    g.ConformallyEquivalent g :=
  ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ zero_lt_one, fun _ _ _ ↦ by ring⟩

/-- Conformal equivalence of smooth Riemannian metrics is symmetric. -/
theorem ConformallyEquivalent.symm
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (h : g₁.ConformallyEquivalent g₂) : g₂.ConformallyEquivalent g₁ := by
  obtain ⟨c, hc, hpos, heq⟩ := h
  refine ⟨fun x ↦ (c x)⁻¹, hc.inv₀ fun x ↦ (hpos x).ne', fun x ↦ inv_pos.mpr (hpos x),
    fun x v w ↦ ?_⟩
  rw [heq x v w, inv_mul_cancel_left₀ (hpos x).ne']

/-- Conformal equivalence of smooth Riemannian metrics is transitive. -/
theorem ConformallyEquivalent.trans
    {g₁ g₂ g₃ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (h₁₂ : g₁.ConformallyEquivalent g₂) (h₂₃ : g₂.ConformallyEquivalent g₃) :
    g₁.ConformallyEquivalent g₃ := by
  obtain ⟨c₁, hc₁, hp₁, he₁⟩ := h₁₂
  obtain ⟨c₂, hc₂, hp₂, he₂⟩ := h₂₃
  refine ⟨fun x ↦ c₂ x * c₁ x, hc₂.mul hc₁, fun x ↦ mul_pos (hp₂ x) (hp₁ x), fun x v w ↦ ?_⟩
  rw [he₂ x v w, he₁ x v w, mul_assoc]

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

/-- Forget continuity of a real continuous bilinear form `V →L[ℝ] V →L[ℝ] ℝ`. -/
private def clmBilinToLinearMap {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w ↦ B u w)
    (fun u₁ u₂ w ↦ by simp) (fun c u w ↦ by simp)
    (fun u w₁ w₂ ↦ by simp) (fun c u w ↦ by simp)

section ConformalDiffeomorph

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A smooth diffeomorphism `f : Diffeomorph I I' M M' ∞` is **conformal** with respect to smooth
Riemannian metrics `g` on `M` and `g'` on `M'` if `f^* g' = λ • g` for a smooth strictly positive
conformal factor `λ : M → ℝ`. -/
@[expose] def IsConformalDiffeomorph
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _))
    (f : Diffeomorph I I' M M' ∞) : Prop :=
  ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
    ∀ x (v w : TangentSpace I x),
      g'.inner (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) = c x * g.inner x v w

/-- Definitional unfolding of `IsConformalDiffeomorph`. -/
theorem isConformalDiffeomorph_def
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _))
    (f : Diffeomorph I I' M M' ∞) :
    IsConformalDiffeomorph g g' f =
      ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
        ∀ x (v w : TangentSpace I x),
          g'.inner (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) = c x * g.inner x v w := rfl

/-- Characterization of `IsConformalDiffeomorph`. -/
theorem isConformalDiffeomorph_iff
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _))
    (f : Diffeomorph I I' M M' ∞) :
    IsConformalDiffeomorph g g' f ↔
      ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
        ∀ x (v w : TangentSpace I x),
          g'.inner (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) = c x * g.inner x v w := Iff.rfl

/-- Evaluating a smooth Riemannian metric on two smooth local tangent sections produces a smooth
real-valued function. -/
private theorem contMDiffAt_metric_eval
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {s₁ s₂ : Π x : M, TangentSpace I x} {x : M}
    (hs₁ : ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (s₁ y)) x)
    (hs₂ : ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (s₂ y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g.inner y (s₁ y) (s₂ y)) x := by
  have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (g.inner y (s₁ y))) x :=
    (g.contMDiff x).clm_bundle_apply hs₁
  have h2 : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ y (g.inner y (s₁ y) (s₂ y))) x :=
    h1.clm_bundle_apply hs₂
  exact (contMDiffAt_totalSpace_iff.mp h2).2

/-- **Conformal equivalence of compatible Riemannian metrics on a surface.**
Any two smooth Riemannian metrics compatible with a fixed smooth almost complex structure `J` on
a two-dimensional manifold are smoothly conformally equivalent. -/
theorem compatible_metrics_conformallyEquivalent [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) (J : SmoothAlmostComplexStructure I M)
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hg₁ : J.IsCompatibleMetric g₁) (hg₂ : J.IsCompatibleMetric g₂) :
    g₁.ConformallyEquivalent g₂ := by
  have hpt : ∀ x : M, ∃ c : ℝ, 0 < c ∧
      ∀ v w : TangentSpace I x, g₂.inner x v w = c * g₁.inner x v w := fun x ↦
    AlmostComplexStructure.exists_pos_smul_eq_of_isCompatible
      (J.almostComplexStructureAt x) hE
      (clmBilinToLinearMap (g₁.inner x)) (clmBilinToLinearMap (g₂.inner x))
      (g₁.symm x) (g₂.symm x) (g₁.pos x) (g₂.pos x)
      (fun u w ↦ by
        simpa [clmBilinToLinearMap, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          using hg₁ x u w)
      (fun u w ↦ by
        simpa [clmBilinToLinearMap, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          using hg₂ x u w)
  choose c hc_pos hc_eq using hpt
  refine ⟨c, ?_, hc_pos, hc_eq⟩
  intro x
  set e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hpos_dim : 0 < Module.finrank ℝ E := by omega
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hpos_dim⟩
  let s : Π y : M, TangentSpace I y := e.localFrame (Module.finBasis ℝ E) i₀
  have hs : ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (s y)) x :=
    (e.contMDiffOn_localFrame_baseSet (I := I) ∞ (Module.finBasis ℝ E) i₀).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
  have hnum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g₂.inner y (s y) (s y)) x :=
    contMDiffAt_metric_eval g₂ hs hs
  have hden : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g₁.inner y (s y) (s y)) x :=
    contMDiffAt_metric_eval g₁ hs hs
  have hs_ne : ∀ y ∈ e.baseSet, s y ≠ 0 := fun y hy h0 ↦ by
    have h1 := congrArg (e.continuousLinearMapAt ℝ y) h0
    rw [Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E) hy i₀, map_zero] at h1
    exact (Module.finBasis ℝ E).ne_zero i₀ h1
  have hden_ne : g₁.inner x (s x) (s x) ≠ 0 := (g₁.pos x (s x) (hs_ne x hx)).ne'
  refine (hnum.div₀ hden hden_ne).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  have hpos_y : 0 < g₁.inner y (s y) (s y) := g₁.pos y (s y) (hs_ne y hy)
  change c y = g₂.inner y (s y) (s y) / g₁.inner y (s y) (s y)
  rw [hc_eq y (s y) (s y), mul_div_cancel_right₀ _ hpos_y.ne']

/-- The derivative of a smooth diffeomorphism `f : Diffeomorph I I' M M' ∞` at `x` as a continuous
linear equivalence of tangent spaces. -/
private def diffeomorphMFDerivCLE (f : Diffeomorph I I' M M' ∞) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I' (f x) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mfderiv I I' f x)
    (mfderiv I' I f.symm (f x))
    (ContinuousLinearMap.ext fun w ↦ by
      have hright : ∀ (y : M') (x' : M) (_ : x' = f.symm y) (u : TangentSpace I' y),
          mfderiv I I' f x' (mfderiv I' I f.symm y u) = u := by
        rintro y _ rfl u
        have hf : MDifferentiableAt I I' f (f.symm y) :=
          f.contMDiff.mdifferentiable (by simp) (f.symm y)
        have hfs : MDifferentiableAt I' I f.symm y :=
          f.symm.contMDiff.mdifferentiable (by simp) y
        have h := mfderiv_comp y hf hfs
        have hid : f ∘ f.symm = id := funext f.apply_symm_apply
        rw [hid, mfderiv_id] at h
        exact congrArg (fun L : TangentSpace I' y →L[ℝ] TangentSpace I' y ↦ L u) h.symm
      exact hright (f x) x (f.symm_apply_apply x).symm w)
    (ContinuousLinearMap.ext fun v ↦ by
      have hf : MDifferentiableAt I I' f x := f.contMDiff.mdifferentiable (by simp) x
      have hfs : MDifferentiableAt I' I f.symm (f x) :=
        f.symm.contMDiff.mdifferentiable (by simp) (f x)
      have h := mfderiv_comp x hfs hf
      have hid : f.symm ∘ f = id := funext f.symm_apply_apply
      rw [hid, mfderiv_id] at h
      exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) h.symm)

/-- **Holomorphic = conformal + orientation-preserving on surfaces.**
Let `(M, J, g)` and `(M', J', g')` be smooth two-dimensional manifolds with compatible Riemannian
metrics. A smooth diffeomorphism `f : Diffeomorph I I' M M' ∞` is pseudoholomorphic if and only if
it is conformal and preserves the canonical orientations induced by `J` and `J'`. -/
theorem isPseudoholomorphic_iff_isConformal_and_isOrientationPreserving
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    (J : SmoothAlmostComplexStructure I M) (J' : SmoothAlmostComplexStructure I' M')
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _)}
    (hg : J.IsCompatibleMetric g) (hg' : J'.IsCompatibleMetric g')
    (f : Diffeomorph I I' M M' ∞) :
    IsPseudoholomorphic J J' f ↔
      IsConformalDiffeomorph g g' f ∧
      ∀ x, Manifold.Orientation.IsOrientationPreservingAt
        (J.orientation hE) (J'.orientation hE') f x := by
  constructor
  · intro hf
    have hcomm : ∀ x (v : TangentSpace I x),
        mfderiv I I' f x (J x v) = J' (f x) (mfderiv I I' f x v) := fun x v ↦
      (isPseudoholomorphic_iff.mp hf x).mfderiv_apply_commute v
    refine ⟨?_, fun x ↦ ?_⟩
    · have hpt : ∀ x : M, ∃ c : ℝ, 0 < c ∧ ∀ v w : TangentSpace I x,
          g'.inner (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) = c * g.inner x v w := by
        intro x
        let df := diffeomorphMFDerivCLE f x
        let pb : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
          LinearMap.mk₂ ℝ (fun u w ↦ g'.inner (f x) (df u) (df w))
            (fun u₁ u₂ w ↦ by simp) (fun c u w ↦ by simp)
            (fun u w₁ w₂ ↦ by simp) (fun c u w ↦ by simp)
        refine AlmostComplexStructure.exists_pos_smul_eq_of_isCompatible
          (J.almostComplexStructureAt x) hE (clmBilinToLinearMap (g.inner x)) pb
          (g.symm x) (fun u w ↦ g'.symm (f x) (df u) (df w))
          (g.pos x) (fun u hu ↦ g'.pos (f x) (df u) fun h0 ↦ hu (df.map_eq_zero_iff.mp h0))
          (fun u w ↦ by
            simpa [clmBilinToLinearMap, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
              using hg x u w)
          (fun u w ↦ ?_)
        change g'.inner (f x) (mfderiv I I' f x ((J.almostComplexStructureAt x) u))
            (mfderiv I I' f x ((J.almostComplexStructureAt x) w)) =
          g'.inner (f x) (mfderiv I I' f x u) (mfderiv I I' f x w)
        rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
          hcomm x u, hcomm x w, hg' (f x)]
      choose c hc_pos hc_eq using hpt
      refine ⟨c, ?_, hc_pos, hc_eq⟩
      intro x
      set e := trivializationAt E (TangentSpace I) x
      have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
      have hpos_dim : 0 < Module.finrank ℝ E := by omega
      let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hpos_dim⟩
      let s : Π y : M, TangentSpace I y := e.localFrame (Module.finBasis ℝ E) i₀
      have hs : ContMDiffAt I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (s y)) x :=
        (e.contMDiffOn_localFrame_baseSet (I := I) ∞ (Module.finBasis ℝ E) i₀).contMDiffAt
          (e.open_baseSet.mem_nhds hx)
      have hden : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g.inner y (s y) (s y)) x :=
        contMDiffAt_metric_eval g hs hs
      have hpush : ContMDiffAt I I'.tangent ∞
          (fun y ↦ TotalSpace.mk' E' (f y) (mfderiv I I' f y (s y))) x :=
        (f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x hs
      have hnum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y ↦ g'.inner (f y) (mfderiv I I' f y (s y)) (mfderiv I I' f y (s y))) x := by
        have hcomp_g' := (g'.contMDiff (f x)).comp x (f.contMDiff.contMDiffAt (x := x))
        dsimp only [Function.comp_def] at hcomp_g'
        have h1 : ContMDiffAt I (I'.prod 𝓘(ℝ, E' →L[ℝ] ℝ)) ∞
            (fun y ↦ TotalSpace.mk' (E' →L[ℝ] ℝ) (E := fun b ↦ TangentSpace I' b →L[ℝ] ℝ)
              (f y) (g'.inner (f y) (mfderiv I I' f y (s y)))) x :=
          ContMDiffAt.clm_bundle_apply (F₂ := E' →L[ℝ] ℝ)
            (E₂ := fun b ↦ TangentSpace I' b →L[ℝ] ℝ) hcomp_g' hpush
        have h2 : ContMDiffAt I (I'.prod 𝓘(ℝ, ℝ)) ∞
            (fun y ↦ TotalSpace.mk' ℝ (E := fun _ : M' ↦ ℝ)
              (f y) (g'.inner (f y) (mfderiv I I' f y (s y)) (mfderiv I I' f y (s y)))) x :=
          ContMDiffAt.clm_bundle_apply (F₂ := ℝ) (E₂ := fun _ : M' ↦ ℝ) h1 hpush
        exact (contMDiffAt_totalSpace_iff.mp h2).2
      have hs_ne : ∀ y ∈ e.baseSet, s y ≠ 0 := fun y hy h0 ↦ by
        have h1 := congrArg (e.continuousLinearMapAt ℝ y) h0
        rw [Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E) hy i₀, map_zero] at h1
        exact (Module.finBasis ℝ E).ne_zero i₀ h1
      have hden_ne : g.inner x (s x) (s x) ≠ 0 := (g.pos x (s x) (hs_ne x hx)).ne'
      refine (hnum.div₀ hden hden_ne).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      have hpos_y : 0 < g.inner y (s y) (s y) := g.pos y (s y) (hs_ne y hy)
      change c y = g'.inner (f y) (mfderiv I I' f y (s y)) (mfderiv I I' f y (s y)) /
        g.inner y (s y) (s y)
      rw [hc_eq y (s y) (s y), mul_div_cancel_right₀ _ hpos_y.ne']
    · exact J.isOrientationPreservingAt_orientation hE hE' (hcomm x)
        (diffeomorphMFDerivCLE f x).injective
  · rintro ⟨⟨c, -, -, hconf⟩, horient⟩
    rw [isPseudoholomorphic_iff]
    intro x
    have hf : MDifferentiableAt I I' f x := f.contMDiff.mdifferentiable (by simp) x
    refine isPseudoholomorphicAt_of_hasMFDerivAt hf.hasMFDerivAt ?_
    let df := diffeomorphMFDerivCLE f x
    have hTx : Module.finrank ℝ (TangentSpace I x) = 2 :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hE
    have hTfx : Module.finrank ℝ (TangentSpace I' (f x)) = 2 :=
      (tangentSpaceCastModel I' (f x)).toLinearEquiv.finrank_eq.trans hE'
    have horx : _root_.Orientation.map (Fin 2) df.toLinearEquiv
        ((J.almostComplexStructureAt x).orientation hTx) =
        (J'.almostComplexStructureAt (f x)).orientation hTfx := by
      have h := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
        (J.orientation hE) (J'.orientation hE') f x df rfl).mp (horient x)
      simpa using h
    have hlin := AlmostComplexStructure.map_apply_eq_of_conformal_of_orientation
      (J.almostComplexStructureAt x) (J'.almostComplexStructureAt (f x))
      hTx hTfx
      (clmBilinToLinearMap (g.inner x)) (clmBilinToLinearMap (g'.inner (f x)))
      (g.symm x) (g'.symm (f x)) (g'.pos (f x))
      (fun u w ↦ by
        simpa [clmBilinToLinearMap, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          using hg x u w)
      (fun u w ↦ by
        simpa [clmBilinToLinearMap, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          using hg' (f x) u w)
      df.toLinearEquiv (c x) (hconf x) horx
    intro v
    have hv := hlin v
    change mfderiv I I' f x ((J.almostComplexStructureAt x) v) =
      (J'.almostComplexStructureAt (f x)) (mfderiv I I' f x v) at hv
    simpa [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hv

/-- **Compatible metrics on surfaces are conformally equivalent, and holomorphicity equals
orientation-preserving conformality.** Combined surface theorem packaging
`compatible_metrics_conformallyEquivalent` and
`isPseudoholomorphic_iff_isConformal_and_isOrientationPreserving`. -/
theorem compatible_metrics_conformal_and_pseudoholomorphic_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    (J : SmoothAlmostComplexStructure I M) (J' : SmoothAlmostComplexStructure I' M')
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _)}
    (hg₁ : J.IsCompatibleMetric g₁) (hg₂ : J.IsCompatibleMetric g₂)
    (hg' : J'.IsCompatibleMetric g')
    (f : Diffeomorph I I' M M' ∞) :
    g₁.ConformallyEquivalent g₂ ∧
      (IsPseudoholomorphic J J' f ↔
        IsConformalDiffeomorph g₁ g' f ∧
        ∀ x, Manifold.Orientation.IsOrientationPreservingAt
          (J.orientation hE) (J'.orientation hE') f x) :=
  ⟨compatible_metrics_conformallyEquivalent hE J hg₁ hg₂,
    isPseudoholomorphic_iff_isConformal_and_isOrientationPreserving
      hE hE' J J' hg₁ hg' f⟩

end ConformalDiffeomorph

/-! ### Positive and negative witnesses on `ℂ` -/

section ComplexPlaneWitnesses

/-- The standard constant smooth almost complex structure `v ↦ I * v` on `ℂ`. -/
@[expose] def complexPlaneStandardJ : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) ℂ :=
  SmoothAlmostComplexStructure.const
    (ContinuousLinearMap.mul ℝ ℂ Complex.I)
    (fun v ↦ by simp [← mul_assoc])

/-- The standard Euclidean Riemannian metric on `ℂ`. -/
@[expose] def complexPlaneEuclideanMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) where
  inner := (riemannianMetricVectorSpace ℂ).inner
  symm := (riemannianMetricVectorSpace ℂ).symm
  pos := (riemannianMetricVectorSpace ℂ).pos
  isVonNBounded := (riemannianMetricVectorSpace ℂ).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace ℂ).contMDiff.of_le (by simp)

/-- Evaluation of `complexPlaneStandardJ` as multiplication by `Complex.I`. -/
@[simp]
theorem complexPlaneStandardJ_apply (x : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    complexPlaneStandardJ x v =
      (NormedSpace.fromTangentSpace x).symm (Complex.I * NormedSpace.fromTangentSpace x v) :=
  SmoothAlmostComplexStructure.const_apply (ContinuousLinearMap.mul ℝ ℂ Complex.I)
    (fun w ↦ by simp [← mul_assoc]) x v

/-- Fiberwise inner product of `complexPlaneEuclideanMetric`. -/
@[simp]
theorem complexPlaneEuclideanMetric_inner (x : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    complexPlaneEuclideanMetric.inner x v w =
      inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := rfl

/-- The standard Euclidean metric on `ℂ` is compatible with multiplication by `I`. -/
theorem isCompatibleMetric_complexPlane :
    complexPlaneStandardJ.IsCompatibleMetric complexPlaneEuclideanMetric := by
  intro x v w
  rw [complexPlaneStandardJ_apply, complexPlaneStandardJ_apply]
  change inner ℝ (Complex.I * NormedSpace.fromTangentSpace x v)
      (Complex.I * NormedSpace.fromTangentSpace x w) =
    inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w)
  simp [Complex.inner]

/-- Positive witness: the identity diffeomorphism on `ℂ` is pseudoholomorphic (and hence conformal
and orientation-preserving). -/
theorem isPseudoholomorphic_refl_complex :
    IsPseudoholomorphic complexPlaneStandardJ complexPlaneStandardJ
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) := by
  rw [isPseudoholomorphic_iff]
  intro x
  exact isPseudoholomorphicAt_of_hasMFDerivAt (hasMFDerivAt_id x) fun _ ↦ rfl

/-- Complex conjugation on `ℂ` as a smooth diffeomorphism. -/
@[expose] def complexConjDiffeomorph : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
  Complex.conjCLE.toDiffeomorph

/-- Forward evaluation of `complexConjDiffeomorph`. -/
@[simp]
theorem complexConjDiffeomorph_apply (x : ℂ) :
    complexConjDiffeomorph x = (starRingEnd ℂ) x := rfl

/-- Inverse evaluation of `complexConjDiffeomorph`. -/
@[simp]
theorem complexConjDiffeomorph_symm_apply (x : ℂ) :
    complexConjDiffeomorph.symm x = (starRingEnd ℂ) x := rfl

/-- Manifold derivative of `complexConjDiffeomorph` at every point `x : ℂ`. -/
theorem mfderiv_complexConjDiffeomorph (x : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexConjDiffeomorph x v =
      (NormedSpace.fromTangentSpace (complexConjDiffeomorph x)).symm
        (Complex.conjCLE (NormedSpace.fromTangentSpace x v)) := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑Complex.conjCLE) x =
      (NormedSpace.fromTangentSpace (Complex.conjCLE x)).symm.toContinuousLinearMap.comp
        (Complex.conjCLE.toContinuousLinearMap.comp
          (NormedSpace.fromTangentSpace x).toContinuousLinearMap) := by
    rw [mfderiv_eq_fderiv, Complex.conjCLE.hasFDerivAt.fderiv]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑Complex.conjCLE) x v = _
  rw [h]
  rfl

/-- Negative witness (conformal part): complex conjugation on `ℂ` is a conformal diffeomorphism
(in fact an isometry with conformal factor `1`). -/
theorem isConformalDiffeomorph_conj_complex :
    IsConformalDiffeomorph complexPlaneEuclideanMetric complexPlaneEuclideanMetric
      complexConjDiffeomorph := by
  refine ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ zero_lt_one, fun x v w ↦ ?_⟩
  rw [mfderiv_complexConjDiffeomorph, mfderiv_complexConjDiffeomorph]
  change inner ℝ (Complex.conjCLE (NormedSpace.fromTangentSpace x v))
      (Complex.conjCLE (NormedSpace.fromTangentSpace x w)) =
    1 * inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w)
  simp [Complex.inner, mul_comm]

/-- Negative witness (orientation reversal): complex conjugation on `ℂ` does not preserve the
canonical orientation induced by `complexPlaneStandardJ` at any point `x : ℂ`. -/
theorem not_isOrientationPreservingAt_conj_complex (x : ℂ) :
    ¬ Manifold.Orientation.IsOrientationPreservingAt
      (complexPlaneStandardJ.orientation Complex.finrank_real_complex)
      (complexPlaneStandardJ.orientation Complex.finrank_real_complex)
      complexConjDiffeomorph x := by
  intro horient
  let df := diffeomorphMFDerivCLE complexConjDiffeomorph x
  have hE : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hTx : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) x) = 2 :=
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).toLinearEquiv.finrank_eq.trans hE
  have hTfx : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) (complexConjDiffeomorph x)) = 2 :=
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) (complexConjDiffeomorph x)).toLinearEquiv.finrank_eq.trans hE
  have horx : _root_.Orientation.map (Fin 2) df.toLinearEquiv
      ((complexPlaneStandardJ.almostComplexStructureAt x).orientation hTx) =
      (complexPlaneStandardJ.almostComplexStructureAt (complexConjDiffeomorph x)).orientation
        hTfx := by
    have h := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
      (complexPlaneStandardJ.orientation hE) (complexPlaneStandardJ.orientation hE)
      complexConjDiffeomorph x df rfl).mp horient
    simpa using h
  have hconf : ∀ u w : TangentSpace 𝓘(ℝ, ℂ) x,
      clmBilinToLinearMap (complexPlaneEuclideanMetric.inner (complexConjDiffeomorph x))
          (df.toLinearEquiv u) (df.toLinearEquiv w) =
        (1 : ℝ) * clmBilinToLinearMap (complexPlaneEuclideanMetric.inner x) u w := by
    intro u w
    change complexPlaneEuclideanMetric.inner (complexConjDiffeomorph x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexConjDiffeomorph x u)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexConjDiffeomorph x w) =
      1 * complexPlaneEuclideanMetric.inner x u w
    rw [mfderiv_complexConjDiffeomorph, mfderiv_complexConjDiffeomorph]
    change inner ℝ (Complex.conjCLE (NormedSpace.fromTangentSpace x u))
        (Complex.conjCLE (NormedSpace.fromTangentSpace x w)) =
      1 * inner ℝ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x w)
    simp [Complex.inner, mul_comm]
  have hlin := AlmostComplexStructure.map_apply_eq_of_conformal_of_orientation
    (complexPlaneStandardJ.almostComplexStructureAt x)
    (complexPlaneStandardJ.almostComplexStructureAt (complexConjDiffeomorph x))
    hTx hTfx
    (clmBilinToLinearMap (complexPlaneEuclideanMetric.inner x))
    (clmBilinToLinearMap (complexPlaneEuclideanMetric.inner (complexConjDiffeomorph x)))
    (complexPlaneEuclideanMetric.symm x)
    (complexPlaneEuclideanMetric.symm (complexConjDiffeomorph x))
    (complexPlaneEuclideanMetric.pos (complexConjDiffeomorph x))
    (fun u w ↦ by
      simp only [clmBilinToLinearMap, LinearMap.mk₂_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact isCompatibleMetric_complexPlane x u w)
    (fun u w ↦ by
      simp only [clmBilinToLinearMap, LinearMap.mk₂_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact isCompatibleMetric_complexPlane (complexConjDiffeomorph x) u w)
    df.toLinearEquiv 1 hconf horx ((NormedSpace.fromTangentSpace x).symm (1 : ℂ))
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexConjDiffeomorph x
      ((complexPlaneStandardJ.almostComplexStructureAt x)
        ((NormedSpace.fromTangentSpace x).symm (1 : ℂ))) =
    (complexPlaneStandardJ.almostComplexStructureAt (complexConjDiffeomorph x))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) complexConjDiffeomorph x
        ((NormedSpace.fromTangentSpace x).symm (1 : ℂ))) at hlin
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    mfderiv_complexConjDiffeomorph, complexPlaneStandardJ_apply] at hlin
  have hval := congrArg (fun z : TangentSpace 𝓘(ℝ, ℂ) (complexConjDiffeomorph x) ↦
    (NormedSpace.fromTangentSpace (complexConjDiffeomorph x) z).im) hlin
  change ((starRingEnd ℂ) (Complex.I * 1)).im = (Complex.I * (starRingEnd ℂ) 1).im at hval
  simp only [mul_one, Complex.conj_I, Complex.neg_im, Complex.I_im, map_one] at hval
  norm_num at hval

/-- Negative witness (non-holomorphicity): complex conjugation on `ℂ` is conformal, yet is NOT
pseudoholomorphic (because it reverses orientation). -/
theorem not_isPseudoholomorphic_conj_complex :
    ¬ IsPseudoholomorphic complexPlaneStandardJ complexPlaneStandardJ complexConjDiffeomorph := by
  intro h
  have hor := ((isPseudoholomorphic_iff_isConformal_and_isOrientationPreserving
    Complex.finrank_real_complex Complex.finrank_real_complex
    complexPlaneStandardJ complexPlaneStandardJ
    isCompatibleMetric_complexPlane isCompatibleMetric_complexPlane
    complexConjDiffeomorph).mp h).2 0
  exact not_isOrientationPreservingAt_conj_complex 0 hor

end ComplexPlaneWitnesses

end TauCeti
