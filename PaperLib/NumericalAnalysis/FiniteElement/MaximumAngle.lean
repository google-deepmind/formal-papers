module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import PaperLib.Analysis.Sobolev.CubeMorrey
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Maximum-Angle Condition and Anisotropic Planar Lagrange $P_1$ Interpolation

This module develops the Babuška–Aziz and Jamet maximum-angle condition and anisotropic
$H^1$–$H^2$ Lagrange $P_1$ nodal interpolation error estimates on planar triangles under
standard Lean axioms:

1. **Planar triangle interior angles and maximum angle**: `triangleInteriorAngle`,
   `maxTriangleAngle`, $0 < \alpha_i(K) < \pi$, $\sum_{i=0}^2 \alpha_i(K) = \pi$,
   $\pi / 3 \le \alpha_{\max}(K) < \pi$, and uniform lower bounds on $\sin \alpha_{\max}(K)$.
2. **Two-dimensional $H^2$ continuous representative up to vertices**: Morrey $C^0$ bound,
   continuous embedding `h2TriangleRepCLM`, canonical representative `h2TriangleRep`, uniqueness,
   global $C^\infty$ density in $H^2$, and nodal Lagrange $P_1$ interpolant `h2LagrangeP1Interp`.
3. **Babuška–Aziz maximum-angle $H^1$–$H^2$ interpolation error theorem**: anisotropic reference
   edge-average Poincaré bound, directional affine transport from a maximal-angle vertex,
   unit-frame reconstruction, and density passage governed solely by `maxAngleInterpConst α₀`.
4. **Needle-triangle uniformity and obtuse cap-triangle blow-up**: uniform $\alpha_{\max} = \pi/2$
   bound on degenerating right needle triangles `thinTriangle2D`, contrasted with
   $O(\varepsilon^{-1/2})$ gradient error blow-up on obtuse cap triangles `capTriangle2D`.

## References

* Antoine Quiriny, Václav Kučera, Jonathan Lambrechts, Nicolas Moës, Jean-François Remacle, *The
  Tempered Finite Element Method*, arXiv:2411.17564 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal NNReal
  RealInnerProductSpace Topology

/-! ### 1. Planar Triangle Interior Angles and Maximum Angle -/

section TriangleAngles

private lemma convex_closedInterior_simplex {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Convex ℝ T.closedInterior :=
  closedInterior_eq_closedPolyhedron T ▸ TauCeti.convex_closedPolyhedron _ _

/-- Interior angle of a planar triangle `K` at vertex `i : Fin 3`. -/
@[expose] def triangleInteriorAngle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : ℝ :=
  EuclideanGeometry.angle (K.points (i + 1)) (K.points i) (K.points (i + 2))

theorem triangleInteriorAngle_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triangleInteriorAngle K i =
      EuclideanGeometry.angle (K.points (i + 1)) (K.points i) (K.points (i + 2)) := rfl

private lemma not_smul_sub_vertex_triangle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) (r : ℝ) :
    K.points (i + 2) - K.points i ≠ r • (K.points (i + 1) - K.points i) := fun heq ↦ by
  have hin := congrArg (fun v ↦ ⟪affineGrad (barycentricCoord K (i + 2)), v⟫) heq
  have hij1 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have hij0 : i + 2 ≠ i := by fin_cases i <;> decide
  simp only [real_inner_smul_right, inner_affineGrad_sub, barycentricCoord_apply_vertex,
    ↓reduceIte, hij1, hij0] at hin; linarith

/-- Every interior angle of a nondegenerate planar triangle is strictly positive. -/
theorem triangleInteriorAngle_pos (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    0 < triangleInteriorAngle K i := by
  refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h0 ↦ ?_
  rw [triangleInteriorAngle_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at h0
  obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0.symm
  exact not_smul_sub_vertex_triangle K i r hr

/-- Every interior angle of a nondegenerate planar triangle is strictly less than `π`. -/
theorem triangleInteriorAngle_lt_pi (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : triangleInteriorAngle K i < Real.pi := by
  refine lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) fun hpi ↦ ?_
  rw [triangleInteriorAngle_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hpi
  obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
  exact not_smul_sub_vertex_triangle K i r hr

/-- The sine of every interior angle of a nondegenerate planar triangle is strictly positive. -/
theorem sin_triangleInteriorAngle_pos (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : 0 < Real.sin (triangleInteriorAngle K i) :=
  Real.sin_pos_of_pos_of_lt_pi (triangleInteriorAngle_pos K i) (triangleInteriorAngle_lt_pi K i)

/-- The three interior angles of a planar triangle sum to `π`. -/
theorem sum_triangleInteriorAngle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin 3, triangleInteriorAngle K i = Real.pi := by
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (K.points 2)
    (K.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  rw [Fin.sum_univ_three]; simp only [triangleInteriorAngle_def, zero_add, Fin.reduceAdd]
  linarith

/-- Maximum interior angle `max_{i ∈ Fin 3} α_i(K)` of a planar triangle `K`. -/
@[expose] def maxTriangleAngle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (triangleInteriorAngle K)

theorem maxTriangleAngle_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    maxTriangleAngle K = Finset.univ.sup' Finset.univ_nonempty (triangleInteriorAngle K) := rfl

/-- Each interior angle is bounded above by `maxTriangleAngle K`. -/
theorem triangleInteriorAngle_le_maxTriangleAngle
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triangleInteriorAngle K i ≤ maxTriangleAngle K :=
  Finset.le_sup' (triangleInteriorAngle K) (Finset.mem_univ i)

/-- Some vertex of `K` attains `maxTriangleAngle K`. -/
theorem exists_triangleInteriorAngle_eq_maxTriangleAngle
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ i : Fin 3, triangleInteriorAngle K i = maxTriangleAngle K :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (triangleInteriorAngle K)
  ⟨i, hi.symm⟩

/-- Every planar triangle has maximum interior angle at least `π / 3`. -/
theorem pi_div_three_le_maxTriangleAngle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Real.pi / 3 ≤ maxTriangleAngle K := by
  have hsum := sum_triangleInteriorAngle K; rw [Fin.sum_univ_three] at hsum
  linarith [triangleInteriorAngle_le_maxTriangleAngle K 0,
    triangleInteriorAngle_le_maxTriangleAngle K 1, triangleInteriorAngle_le_maxTriangleAngle K 2]

/-- The maximum interior angle of a planar triangle is strictly positive. -/
theorem maxTriangleAngle_pos (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < maxTriangleAngle K :=
  lt_of_lt_of_le (by positivity [Real.pi_pos]) (pi_div_three_le_maxTriangleAngle K)

/-- The maximum interior angle of a planar triangle is strictly less than `π`. -/
theorem maxTriangleAngle_lt_pi (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    maxTriangleAngle K < Real.pi :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ triangleInteriorAngle_lt_pi K i

/-- The sine of `maxTriangleAngle K` is strictly positive. -/
theorem sin_maxTriangleAngle_pos (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < Real.sin (maxTriangleAngle K) :=
  Real.sin_pos_of_pos_of_lt_pi (maxTriangleAngle_pos K) (maxTriangleAngle_lt_pi K)

/-- Any upper bound `α₀ < π` on `maxTriangleAngle K` has strictly positive sine. -/
theorem sin_pos_of_maxTriangleAngle_le {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {α₀ : ℝ} (hK : maxTriangleAngle K ≤ α₀) (hα₀ : α₀ < Real.pi) : 0 < Real.sin α₀ :=
  Real.sin_pos_of_pos_of_lt_pi ((maxTriangleAngle_pos K).trans_le hK) hα₀

/-- Uniform sine lower bound: if `maxTriangleAngle K ≤ α₀ < π`, then
`min (√3 / 2) (sin α₀) ≤ sin (maxTriangleAngle K)`. -/
theorem min_le_sin_maxTriangleAngle_of_le {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {α₀ : ℝ} (hK : maxTriangleAngle K ≤ α₀) (hα₀ : α₀ < Real.pi) :
    min (Real.sqrt 3 / 2) (Real.sin α₀) ≤ Real.sin (maxTriangleAngle K) := by
  have hlo := pi_div_three_le_maxTriangleAngle K
  rcases le_total (maxTriangleAngle K) (Real.pi / 2) with hle | hge
  · exact (min_le_left _ _).trans (Real.sin_pi_div_three ▸
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hlo)
  · rw [← Real.sin_pi_sub (maxTriangleAngle K)]
    exact (min_le_right _ _).trans (Real.sin_pi_sub α₀ ▸
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))

end TriangleAngles

/-! ### 2. Two-Dimensional $H^2$ Continuous Representative up to Vertices -/

section H2TriangleRepresentative

/-- Uniform Morrey $C^0$ bound on `K.closedInterior` for functions in `C^2(K.closedInterior)`. -/
theorem exists_c0_sq_le_contDiffOn_triangle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ C > 0, ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ 2 ψ K.closedInterior →
      ∀ x ∈ K.closedInterior, (ψ x) ^ 2 ≤
        C * ∑ m ∈ Finset.range 3, ∫ y in K.closedInterior, ‖iteratedFDeriv ℝ m ψ y‖ ^ 2 := by
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < (2 : ℕ) * (2 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨C, hC_pos, hC⟩ :=
    TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex
      (F := ℝ) (μ := volume) (isCompact_closedInterior K) (convex_closedInterior_simplex K)
      (nonempty_interior_closedInterior K) (p := 2) (l := 2) (by norm_num) hdim
  exact ⟨C, hC_pos, fun ψ hψ x hx ↦ by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hC ψ hψ x hx⟩

private def euclid2ToProdLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (x.ofLp 0, x.ofLp 1)
  invFun p := WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, PiLp.inner_apply]
    simp [Fin.sum_univ_two]; rfl

private lemma triangle_split_domain_setup (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let U_K : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨interior K.closedInterior, isOpen_interior⟩
    ∃ (Ω' : Opens (WithLp 2 (ℝ × ℝ))) (L : ℝ≥0),
      (Ω' : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L ∧
      IsBounded (Ω' : Set (WithLp 2 (ℝ × ℝ))) ∧
      (U_K : Set (EuclideanSpace ℝ (Fin 2))) = euclid2ToProdLIE ⁻¹' (Ω' : Set _) ∧
      (Ω' : Set (WithLp 2 (ℝ × ℝ))) = euclid2ToProdLIE '' (U_K : Set _) := by
  intro U_K
  let Ω' : Opens (WithLp 2 (ℝ × ℝ)) :=
    ⟨euclid2ToProdLIE '' (U_K : Set _), euclid2ToProdLIE.toHomeomorph.isOpenMap _ U_K.isOpen⟩
  obtain ⟨L, hLip⟩ := Convex.exists_isLipschitzDomainWith_image_of_isBounded
    (convex_closedInterior_simplex K).interior isOpen_interior
    (isBounded_interior_closedInterior K) euclid2ToProdLIE.toAffineIsometryEquiv
  exact ⟨Ω', L, hLip,
    euclid2ToProdLIE.lipschitzWith.isBounded_image (isBounded_interior_closedInterior K),
    (preimage_image_eq _ euclid2ToProdLIE.injective).symm, rfl⟩

private lemma exists_h2TriangleRepCLM (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ T : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2 →L[ℝ]
        (K.closedInterior →ᵇ ℝ),
      ∀ u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2,
        ∀ᵐ x ∂volume, ∀ hx : x ∈ interior K.closedInterior,
          T u ⟨x, interior_subset hx⟩ = TauCeti.Wkp.value 2 u x := by
  let U_K : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨interior K.closedInterior, isOpen_interior⟩
  obtain ⟨Ω', _, hLip, hb', hUΩ', hΩ'im⟩ := triangle_split_domain_setup K
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hrank : finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [← euclid2ToProdLIE.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hkp : (finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) < 2 * 2 := by rw [hrank]; norm_num
  have hpos : (0 : ℝ≥0) < 1 - (finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) / (2 * 2) := by
    rw [hrank]; norm_num
  obtain ⟨H, _, hH_ae⟩ := TauCeti.Wkp.exists_isCompactOperator_holder_of_isLipschitzDomain
    (mu := volume) (Ω := Ω') (E := ℝ) (p := (2 : ℝ≥0)) hkp hLip.isLipschitzDomain hb'
    (β := 0) hpos
  have he_cl : ∀ x : K.closedInterior,
      euclid2ToProdLIE x.val ∈ closure (Ω' : Set (WithLp 2 (ℝ × ℝ))) := fun x ↦ by
    have him := euclid2ToProdLIE.toHomeomorph.image_closure (interior K.closedInterior)
    rw [closure_interior_closedInterior K] at him
    have hcl : euclid2ToProdLIE '' K.closedInterior = closure (Ω' : Set _) := hΩ'im ▸ him
    exact hcl ▸ mem_image_of_mem euclid2ToProdLIE x.property
  let eCl : C(K.closedInterior, closure (Ω' : Set (WithLp 2 (ℝ × ℝ)))) :=
    ⟨fun x ↦ ⟨euclid2ToProdLIE x.val, he_cl x⟩,
      (euclid2ToProdLIE.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let pull : (closure (Ω' : Set (WithLp 2 (ℝ × ℝ))) →ᵇ ℝ) →L[ℝ] (K.closedInterior →ᵇ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.compContinuous eCl
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
      1 fun f ↦ by rw [one_mul]; exact BoundedContinuousFunction.norm_compContinuous_le f eCl
  let Φ : TauCeti.Wkp volume Ω' 2 2 ≃ₗᵢ[ℝ] TauCeti.Wkp volume U_K 2 2 :=
    TauCeti.PDE.wkpCompLIE euclid2ToProdLIE hUΩ' 2
  let Φinv : TauCeti.Wkp volume U_K 2 2 →L[ℝ] TauCeti.Wkp volume Ω' 2 2 :=
    Φ.symm.toLinearIsometry.toContinuousLinearMap
  let toBCF : TauCeti.HolderSpace 0 (closure (Ω' : Set (WithLp 2 (ℝ × ℝ)))) ℝ →L[ℝ]
      (closure (Ω' : Set (WithLp 2 (ℝ × ℝ))) →ᵇ ℝ) :=
    TauCeti.HolderSpace.toBoundedContinuousFunctionCLM
  let T := (pull.comp toBCF).comp (H.comp Φinv)
  refine ⟨T, fun u ↦ ?_⟩
  have h1 := euclid2ToProdLIE.measurePreserving.quasiMeasurePreserving.ae (hH_ae (Φ.symm u))
  have h2 : ∀ᵐ x ∂volume, ∀ _hx : x ∈ interior K.closedInterior,
      TauCeti.Wkp.value 2 (Φ.symm u) (euclid2ToProdLIE x) = TauCeti.Wkp.value 2 u x := by
    filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).mp
      (TauCeti.PDE.value_wkpCompLIE_ae euclid2ToProdLIE hUΩ' 2 (Φ.symm u))] with x hx hxU
    have heq := hx hxU
    rw [show Φ (Φ.symm u) = u from Φ.apply_symm_apply u] at heq; exact heq.symm
  filter_upwards [h1, h2] with x hx1 hx2 hxU
  have hexΩ' : euclid2ToProdLIE x ∈ Ω' := by
    change euclid2ToProdLIE x ∈ (Ω' : Set _); rw [hΩ'im]; exact mem_image_of_mem _ hxU
  have hTapp : T u ⟨x, interior_subset hxU⟩ =
      H (Φ.symm u) ⟨euclid2ToProdLIE x, subset_closure hexΩ'⟩ := by
    simp only [T, Φinv, toBCF, pull, ContinuousLinearMap.comp_apply,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      BoundedContinuousFunction.compContinuous_apply, eCl, ContinuousMap.coe_mk,
      TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply]; rfl
  exact hTapp.trans ((hx1 hexΩ').trans (hx2 hxU))

/-- Continuous linear Morrey embedding `H^2(interior K.closedInterior) → C(K.closedInterior)`. -/
def h2TriangleRepCLM (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2 →L[ℝ]
      (K.closedInterior →ᵇ ℝ) :=
  (exists_h2TriangleRepCLM K).choose

/-- Canonical continuous representative on `K.closedInterior` (extended by `0` outside
`K.closedInterior`) of `u ∈ H^2(interior K.closedInterior)`. -/
@[expose] def h2TriangleRep (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Function.extend Subtype.val (fun z : K.closedInterior ↦ h2TriangleRepCLM K u z) 0 x

theorem h2TriangleRep_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    (x : EuclideanSpace ℝ (Fin 2)) : h2TriangleRep K u x =
      Function.extend Subtype.val (fun z : K.closedInterior ↦ h2TriangleRepCLM K u z) 0 x := rfl

private lemma h2TriangleRep_of_mem (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K.closedInterior) :
    h2TriangleRep K u x = h2TriangleRepCLM K u ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply (fun z : K.closedInterior ↦ h2TriangleRepCLM K u z) 0 ⟨x, hx⟩

/-- Outside `K.closedInterior`, `h2TriangleRep K u` vanishes. -/
theorem h2TriangleRep_eq_zero_of_notMem (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ K.closedInterior) : h2TriangleRep K u x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hx (hz ▸ z.property)

/-- `h2TriangleRep K u` is continuous on the entire closed triangle `K.closedInterior`. -/
theorem continuousOn_h2TriangleRep (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    ContinuousOn (h2TriangleRep K u) K.closedInterior := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : K.closedInterior.domRestrict (h2TriangleRep K u) =
      fun x : K.closedInterior ↦ h2TriangleRepCLM K u x :=
    funext fun x ↦ h2TriangleRep_of_mem K u x.property
  exact heq ▸ (h2TriangleRepCLM K u).continuous

/-- `h2TriangleRep K u` agrees almost everywhere on `interior K.closedInterior` with
`TauCeti.Wkp.value 2 u`. -/
theorem h2TriangleRep_ae_eq (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    h2TriangleRep K u =ᵐ[volume.restrict (interior K.closedInterior)] TauCeti.Wkp.value 2 u := by
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae ((exists_h2TriangleRepCLM K).choose_spec u)] with x hxU hx
  rw [h2TriangleRep_of_mem K u (interior_subset hxU)]; exact hx hxU

/-- Uniqueness of the continuous representative on `K.closedInterior`. -/
theorem h2TriangleRep_eq_of_continuousOn (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f K.closedInterior)
    (hae : f =ᵐ[volume.restrict (interior K.closedInterior)] TauCeti.Wkp.value 2 u) :
    Set.EqOn (h2TriangleRep K u) f K.closedInterior := by
  have hae_vol := (ae_restrict_iff' isOpen_interior.measurableSet).mp
    ((h2TriangleRep_ae_eq K u).trans hae.symm)
  have heq_open : Set.EqOn (h2TriangleRep K u) f (interior K.closedInterior) := fun x hx ↦ by
    by_contra hne
    have hU_nhds : interior K.closedInterior ∈ 𝓝 x := isOpen_interior.mem_nhds hx
    have hc1 := (continuousOn_h2TriangleRep K u).continuousAt
      (Filter.mem_of_superset hU_nhds interior_subset)
    have hc2 := hf.continuousAt (Filter.mem_of_superset hU_nhds interior_subset)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and hU_nhds
      ((hc1.sub hc2).tendsto.eventually_ne (sub_ne_zero.mpr hne)))
    refine (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩).ne'
      (measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae_vol))
    simp only [mem_ofPred_eq, not_imp]; exact ⟨(hball hy).1, sub_ne_zero.mp (hball hy).2⟩
  intro x hx
  have hx_cl : x ∈ closure (interior K.closedInterior) :=
    (closure_interior_closedInterior K).symm ▸ hx
  have : (𝓝[interior K.closedInterior] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact tendsto_nhds_unique
    (((continuousOn_h2TriangleRep K u) x hx).mono_left (nhdsWithin_mono x interior_subset))
    (((hf x hx).mono_left (nhdsWithin_mono x interior_subset)).congr'
      (eventually_nhdsWithin_of_forall fun _ hy ↦ (heq_open hy).symm))

@[simp] theorem h2TriangleRep_zero (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    h2TriangleRep K 0 = 0 := by
  ext x; by_cases hx : x ∈ K.closedInterior <;>
    simp [hx, h2TriangleRep_of_mem, h2TriangleRep_eq_zero_of_notMem]

theorem h2TriangleRep_add (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u v : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    h2TriangleRep K (u + v) = h2TriangleRep K u + h2TriangleRep K v := by
  ext x; by_cases hx : x ∈ K.closedInterior <;>
    simp [hx, h2TriangleRep_of_mem, h2TriangleRep_eq_zero_of_notMem]

theorem h2TriangleRep_sub (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u v : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    h2TriangleRep K (u - v) = h2TriangleRep K u - h2TriangleRep K v := by
  ext x; by_cases hx : x ∈ K.closedInterior <;>
    simp [hx, h2TriangleRep_of_mem, h2TriangleRep_eq_zero_of_notMem]

theorem h2TriangleRep_smul (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    h2TriangleRep K (c • u) = c • h2TriangleRep K u := by
  ext x; by_cases hx : x ∈ K.closedInterior <;>
    simp [hx, h2TriangleRep_of_mem, h2TriangleRep_eq_zero_of_notMem]

/-- Convergence in `H^2` implies pointwise convergence of `h2TriangleRep` at every point. -/
theorem tendsto_h2TriangleRep_apply (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u_seq : ℕ → TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2}
    {u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2}
    (hlim : Tendsto u_seq atTop (𝓝 u)) (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n ↦ h2TriangleRep K (u_seq n) x) atTop (𝓝 (h2TriangleRep K u x)) := by
  by_cases hx : x ∈ K.closedInterior
  · simp_rw [h2TriangleRep_of_mem K _ hx]
    exact (((BoundedContinuousFunction.evalCLM ℝ ⟨x, hx⟩).continuous.comp
      (h2TriangleRepCLM K).continuous).tendsto u).comp hlim
  · simp_rw [h2TriangleRep_eq_zero_of_notMem K _ hx]; exact tendsto_const_nhds

/-- Global `C^∞` functions on `ℝ^2` are dense in `H^2` on `K`. -/
theorem exists_contDiff_approx_wkp_triangle (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    ∃ (v : ℕ → TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
      (g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧
        (∀ n, Set.EqOn (h2TriangleRep K (v n)) (g n) K.closedInterior) ∧
        (∀ n, (TauCeti.Wkp.value 2 (v n) : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (interior K.closedInterior)] g n) ∧
        Tendsto v atTop (𝓝 u) := by
  let U_K : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨interior K.closedInterior, isOpen_interior⟩
  obtain ⟨Ω', L, hLip, hb', hUΩ', _⟩ := triangle_split_domain_setup K
  let Φ : TauCeti.Wkp volume Ω' 2 2 ≃ₗᵢ[ℝ] TauCeti.Wkp volume U_K 2 2 :=
    TauCeti.PDE.wkpCompLIE euclid2ToProdLIE hUΩ' 2
  have hdense := TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (p := 2) (by simp) hLip hb' 2
  choose φ hφ using fun n : ℕ ↦ hdense.exists_mem_open Metric.isOpen_ball
    ⟨Φ.symm u, Metric.mem_ball_self (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩
  have hlim' : Tendsto (fun n ↦ TauCeti.Wkp.restrictL (le_top : Ω' ≤ ⊤) 2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (φ n))) atTop (𝓝 (Φ.symm u)) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hφ n).trans (lt_of_le_of_lt (by gcongr) hN)⟩
  let v : ℕ → TauCeti.Wkp volume U_K 2 2 := fun n ↦
    Φ (TauCeti.Wkp.restrictL (le_top : Ω' ≤ ⊤) 2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (φ n)))
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦ φ n (euclid2ToProdLIE x)
  have hg_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n) :=
    fun n ↦ (φ n).contDiff.comp euclid2ToProdLIE.contDiff
  have hv_ae : ∀ n, (TauCeti.Wkp.value 2 (v n) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (interior K.closedInterior)] g n := fun n ↦ by
    let w_n := TauCeti.Wkp.restrictL (le_top : Ω' ≤ ⊤) 2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (φ n))
    have h2 : (TauCeti.Wkp.value 2 w_n : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
        (φ n : WithLp 2 (ℝ × ℝ) → ℝ) := by
      filter_upwards [TauCeti.Wkp.value_restrictL_ae (le_top : Ω' ≤ ⊤) 2
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (φ n)),
        ae_restrict_of_ae_restrict_of_subset (le_top : Ω' ≤ ⊤)
          (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens _)) 2 (φ n))]
        with y hy1 hy2
      rw [hy1, TauCeti.Wkp.value_ofTestFunctionₗ]; exact hy2
    have hmp := TauCeti.PDE.measurePreserving_restrict_of_lie euclid2ToProdLIE hUΩ'
    filter_upwards [TauCeti.PDE.value_wkpCompLIE_ae euclid2ToProdLIE hUΩ' 2 w_n,
      hmp.quasiMeasurePreserving.ae_eq_comp h2] with x hx1 hx2
    exact hx1.trans hx2
  exact ⟨v, g, hg_smooth, fun n ↦ h2TriangleRep_eq_of_continuousOn K (v n)
    (hg_smooth n).continuous.continuousOn (hv_ae n).symm, hv_ae, by
      simpa only [v, Function.comp_def, Φ.apply_symm_apply] using
        (Φ.continuous.tendsto (Φ.symm u)).comp hlim'⟩

/-- Nodal Lagrange $P_1$ interpolant `Π_K u(x) = ∑_{i=0}^2 (h2TriangleRep K u)(v_i) λ_i(x)`. -/
@[expose] def h2LagrangeP1Interp (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 3, h2TriangleRep K u (K.points i) * barycentricCoord K i x

theorem h2LagrangeP1Interp_def (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    h2LagrangeP1Interp K u =
      fun x ↦ ∑ i : Fin 3, h2TriangleRep K u (K.points i) * barycentricCoord K i x := rfl

@[simp, grind =]
theorem h2LagrangeP1Interp_apply (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    (x : EuclideanSpace ℝ (Fin 2)) : h2LagrangeP1Interp K u x =
      ∑ i : Fin 3, h2TriangleRep K u (K.points i) * barycentricCoord K i x := rfl

/-- `h2LagrangeP1Interp K u` interpolates `h2TriangleRep K u` at all three vertices of `K`. -/
theorem h2LagrangeP1Interp_vertex (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) (j : Fin 3) :
    h2LagrangeP1Interp K u (K.points j) = h2TriangleRep K u (K.points j) := by
  simp

private lemma hasGradientAt_affineMap {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ p y) (affineGrad p) x := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (affineGrad p)
  have heq : (fun y ↦ p y) = fun y ↦ L y + p 0 := by
    funext y; have hsub := inner_affineGrad_sub p 0 y; rw [sub_zero] at hsub
    change p y = ⟪affineGrad p, y⟫ + p 0; linarith
  have hd : HasFDerivAt (fun y ↦ L y + p 0) (L + 0) x :=
    (L.hasFDerivAt (x := x)).add (hasFDerivAt_const (p 0) x)
  rw [heq, hasGradientAt_iff_hasFDerivAt]; rwa [add_zero] at hd

/-- Euclidean gradient of the nodal Lagrange $P_1$ interpolant `h2LagrangeP1Interp K u`. -/
theorem gradient_h2LagrangeP1Interp (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    (x : EuclideanSpace ℝ (Fin 2)) : gradient (h2LagrangeP1Interp K u) x =
      ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i) := by
  let P : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    ∑ i : Fin 3, h2TriangleRep K u (K.points i) • barycentricCoord K i
  have heq : h2LagrangeP1Interp K u = fun y ↦ P y := by
    funext y; simp [P, Fin.sum_univ_three, h2LagrangeP1Interp_apply]
  rw [heq, (hasGradientAt_affineMap P x).gradient]; simp [P, affineGrad_sum, affineGrad_smul]

end H2TriangleRepresentative

/-! ### 3. Babuška–Aziz Maximum-Angle $H^1$–$H^2$ Interpolation Error Theorem -/

section BabuskaAzizInterpolation

/-- Explicit Babuška–Aziz $H^1$–$H^2$ interpolation constant governed by `α₀ < π`. -/
@[expose] def maxAngleInterpConst (α₀ : ℝ) : ℝ :=
  102 * Real.sqrt 2 / min (Real.sqrt 3 / 2) (Real.sin (max α₀ (Real.pi / 3)))

theorem maxAngleInterpConst_def (α₀ : ℝ) : maxAngleInterpConst α₀ =
    102 * Real.sqrt 2 / min (Real.sqrt 3 / 2) (Real.sin (max α₀ (Real.pi / 3))) := rfl

/-- `maxAngleInterpConst α₀` is strictly positive whenever `α₀ < π`. -/
theorem maxAngleInterpConst_pos {α₀ : ℝ} (hα₀ : α₀ < Real.pi) : 0 < maxAngleInterpConst α₀ := by
  rw [maxAngleInterpConst_def]
  have hmax : 0 < max α₀ (Real.pi / 3) :=
    lt_of_lt_of_le (by positivity [Real.pi_pos]) (le_max_right α₀ (Real.pi / 3))
  have hmin : 0 < min (Real.sqrt 3 / 2) (Real.sin (max α₀ (Real.pi / 3))) :=
    lt_min (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi hmax (max_lt hα₀ (by linarith [Real.pi_pos])))
  positivity

private lemma volume_real_unitBall_fin_two_le :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 4 := by
  let Q : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (euclid2ToProdLIE x).ofLp
  have hmp : MeasurePreserving f volume volume :=
    (WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).comp euclid2ToProdLIE.measurePreserving
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ f ⁻¹' Q := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    exact ⟨abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hx.le),
      abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans hx.le)⟩
  have hpre : volume (f ⁻¹' Q) = 4 := by
    rw [hmp.measure_preimage
      (MeasurableSet.prod measurableSet_Icc measurableSet_Icc).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hpre ▸ measure_mono hsub)

private lemma volume_real_refTriangle2D :
    volume.real refTriangle2D.closedInterior = 1 / 2 ∧
      volume.real (interior refTriangle2D.closedInterior) = 1 / 2 := by
  have h1 := setIntegral_closedInterior_thinTriangle2D_const_one zero_lt_one
  rw [thinTriangle2D_one_eq_refTriangle2D] at h1
  simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact ⟨h1, by rw [measureReal_def,
    measure_congr (ae_eq_volume_interior_closedInterior refTriangle2D), ← measureReal_def, h1]⟩

private lemma intervalIntegral_sq_le_refTriangle2D_bottom
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ t in (0 : ℝ)..1, (v (WithLp.toLp 2 ![t, 0])) ^ 2 ≤
      3 * (∫ x in refTriangle2D.closedInterior, (v x) ^ 2) +
        2 * ∫ x in refTriangle2D.closedInterior, ‖fderiv ℝ v x‖ ^ 2 := by
  let ι_seg : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hiso : Isometry ι_seg := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq]
    simp only [ι_seg, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]; exact Real.sqrt_sq_eq_abs (s - t)
  have hrange : range ι_seg = {x | x.ofLp 1 = 0} := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; rfl
    · intro hx; rw [mem_ofPred_eq] at hx
      refine ⟨x.ofLp 0, ?_⟩; ext i; fin_cases i <;> simp [ι_seg, hx]
  have hme : MeasurableEmbedding ι_seg := hiso.isEmbedding.measurableEmbedding
    (hrange ▸ (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const).measurableSet)
  have hface_eq : simplexFace refTriangle2D 2 = ι_seg '' Icc (0 : ℝ) 1 := by
    ext x; constructor
    · rintro ⟨hx_cl, hx_z⟩
      have hxb := (mem_closedInterior_iff_barycentricCoord_nonneg refTriangle2D x).mp hx_cl
      have hx0 := hxb 0; rw [(barycentricCoord_refTriangle2D x).1] at hx0
      have hx1 := hxb 1; rw [(barycentricCoord_refTriangle2D x).2.1] at hx1
      rw [mem_ofPred_eq, (barycentricCoord_refTriangle2D x).2.2] at hx_z
      refine ⟨x.ofLp 0, ⟨hx1, by linarith⟩, ?_⟩; ext c; fin_cases c <;> simp [ι_seg, hx_z]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg _ _).mpr fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [barycentricCoord_refTriangle2D, ι_seg, ht0, ht1]
      · rw [mem_ofPred_eq, (barycentricCoord_refTriangle2D _).2.2]; simp [ι_seg]
  have hmap : (volume.restrict (Icc (0 : ℝ) 1)).map ι_seg =
      μHE[1].restrict (simplexFace refTriangle2D 2) := by
    have h1 : (volume : Measure ℝ) = μHE[1] := by
      rw [← Module.finrank_self ℝ, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    have hrm := hme.restrict_map (μHE[1]) (ι_seg '' Icc (0 : ℝ) 1)
    rw [preimage_image_eq _ hiso.injective] at hrm
    rw [h1, hface_eq, ← hrm, hiso.map_euclideanHausdorffMeasure,
      Measure.restrict_restrict (isCompact_Icc.image hiso.continuous).isClosed.measurableSet,
      inter_eq_self_of_subset_left (image_subset_range ι_seg (Icc 0 1))]
  have hint_eq : ∫ t in (0 : ℝ)..1, (v (ι_seg t)) ^ 2 =
      ∫ x in simplexFace refTriangle2D 2, (v x) ^ 2 ∂μHE[2 - 1] := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    change ∫ t in Icc (0 : ℝ) 1, (fun x ↦ (v x) ^ 2) (ι_seg t) =
      ∫ x in simplexFace refTriangle2D 2, (v x) ^ 2 ∂μHE[1]
    rw [← hmap, hme.integral_map]
  have halt : simplexAltitude refTriangle2D 2 = 1 := by
    simpa [thinTriangle2D_one_eq_refTriangle2D] using
      simplexAltitude_thinTriangle2D_two zero_lt_one
  have hrad := simplexAltitude_mul_setIntegral_simplexFace_sq refTriangle2D 2 hv
  rw [halt, one_mul, ← hint_eq] at hrad; rw [hrad]
  have hcfv : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
  have hi1 : IntegrableOn (fun x ↦ (v x) ^ 2) refTriangle2D.closedInterior volume :=
    (hv.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior _)
  have hi2 : IntegrableOn (fun x ↦ ‖fderiv ℝ v x‖ ^ 2) refTriangle2D.closedInterior volume :=
    (hcfv.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior _)
  have hi_lhs : IntegrableOn
      (fun x ↦ (2 : ℝ) * (v x) ^ 2 + 2 * v x * fderiv ℝ v x (x - refTriangle2D.points 2))
      refTriangle2D.closedInterior volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedInterior _)
  have hi_rhs : IntegrableOn (fun x ↦ (3 : ℝ) * (v x) ^ 2 + (2 : ℝ) * ‖fderiv ℝ v x‖ ^ 2)
      refTriangle2D.closedInterior volume :=
    (((hv.continuous.pow 2).const_mul (3 : ℝ)).add
      ((hcfv.norm.pow 2).const_mul (2 : ℝ))).continuousOn.integrableOn_compact
      (isCompact_closedInterior _)
  have hbound := setIntegral_mono_on hi_lhs hi_rhs (isClosed_closedInterior _).measurableSet
    fun x hx ↦ by
      have hdist : ‖x - refTriangle2D.points 2‖ ≤ Real.sqrt 2 := by
        rw [← dist_eq_norm, ← diam_closedInterior_refTriangle2D]
        exact dist_le_diam_of_mem (isBounded_closedInterior _) hx
          (refTriangle2D.point_mem_closedInterior 2)
      have hcs : |fderiv ℝ v x (x - refTriangle2D.points 2)| ≤ ‖fderiv ℝ v x‖ * Real.sqrt 2 :=
        ((fderiv ℝ v x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
      have hle := le_abs_self (2 * v x * fderiv ℝ v x (x - refTriangle2D.points 2))
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
      have hprod := hle.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      nlinarith [sq_nonneg (|v x| - ‖fderiv ℝ v x‖ * Real.sqrt 2), sq_abs (v x),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hi1' : IntegrableOn (fun x ↦ (3 : ℝ) * (v x) ^ 2)
      refTriangle2D.closedInterior volume := hi1.const_mul (3 : ℝ)
  have hi2' : IntegrableOn (fun x ↦ (2 : ℝ) * ‖fderiv ℝ v x‖ ^ 2)
      refTriangle2D.closedInterior volume := hi2.const_mul (2 : ℝ)
  rwa [integral_add hi1' hi2', integral_const_mul, integral_const_mul] at hbound

private lemma setIntegral_sub_bottomEdgeAvg_sq_le_refTriangle2D
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiff ℝ 1 w) :
    ∫ x in refTriangle2D.closedInterior,
      (w x - ∫ t in (0 : ℝ)..1, w (WithLp.toLp 2 ![t, 0])) ^ 2 ≤
      51 ^ 2 * ∫ x in refTriangle2D.closedInterior, ‖fderiv ℝ w x‖ ^ 2 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := interior refTriangle2D.closedInterior
  have hvol := volume_real_refTriangle2D
  have hΩ0 : volume Ω ≠ 0 := fun h0 ↦ by
    have hzr : volume.real Ω = 0 := by simp [measureReal_def, h0]
    linarith [hvol.2]
  set m : ℝ := ⨍ y in Ω, w y ∂volume
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x - m
  have hv : ContDiff ℝ 1 v := hw.sub contDiff_const
  have hfv : ∀ x, fderiv ℝ v x = fderiv ℝ w x := fun x ↦ by
    have hd := ((hw.differentiable one_ne_zero x).hasFDerivAt).sub (hasFDerivAt_const m x)
    rw [sub_zero] at hd; exact hd.fderiv
  have hpw := TauCeti.setIntegral_norm_sub_setAverage_sq_le_of_convex (μ := volume)
    (convex_closedInterior_simplex refTriangle2D).interior
    (isBounded_interior_closedInterior refTriangle2D) hw Subset.rfl hΩ0
  let vB := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hconst_le : (vB * diam Ω ^ (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) /
      volume.real Ω) ^ 2 ≤ 512 := by
    have hdiam : diam Ω ≤ Real.sqrt 2 := (diam_mono interior_subset
      (isBounded_closedInterior refTriangle2D)).trans_eq diam_closedInterior_refTriangle2D
    rw [finrank_euclideanSpace_fin, hvol.2]
    have hd3 : diam Ω ^ 3 ≤ 2 * Real.sqrt 2 := (pow_le_pow_left₀ diam_nonneg hdiam 3).trans_eq
      (by rw [show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring,
        Real.sq_sqrt (by norm_num)])
    have hmul : vB * diam Ω ^ 3 ≤ 8 * Real.sqrt 2 :=
      (mul_le_mul volume_real_unitBall_fin_two_le hd3 (pow_nonneg diam_nonneg 3)
        (by norm_num)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (by positivity) (show vB * diam Ω ^ 3 / (1 / 2 : ℝ) ≤
        16 * Real.sqrt 2 by linarith) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hv_int : ∫ x in refTriangle2D.closedInterior, (v x) ^ 2 ≤
      512 * ∫ x in refTriangle2D.closedInterior, ‖fderiv ℝ w x‖ ^ 2 := by
    have hae := ae_eq_volume_interior_closedInterior refTriangle2D
    rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
    simpa only [v, m, Real.norm_eq_abs, sq_abs] using hpw.trans (mul_le_mul_of_nonneg_right
      hconst_le (setIntegral_nonneg isOpen_interior.measurableSet fun _ _ ↦ sq_nonneg _))
  have htrace := intervalIntegral_sq_le_refTriangle2D_bottom hv; simp_rw [hfv] at htrace
  set b : ℝ := ∫ t in (0 : ℝ)..1, w (WithLp.toLp 2 ![t, 0])
  have hcont_w : Continuous fun t : ℝ ↦ w (WithLp.toLp 2 ![t, 0]) := hw.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))
  let fv : ℝ → ℝ := fun t ↦ v (WithLp.toLp 2 ![t, 0])
  have hcont_v : Continuous fv := hcont_w.sub continuous_const
  have hbm_eq : b - m = ∫ t in (0 : ℝ)..1, fv t := by
    have hiw : IntervalIntegrable (fun t ↦ w (WithLp.toLp 2 ![t, 0])) volume 0 1 :=
      hcont_w.intervalIntegrable 0 1
    simpa only [fv, v, intervalIntegral.integral_const, sub_zero, one_smul] using
      (intervalIntegral.integral_sub hiw (intervalIntegrable_const (μ := volume) (c := m))).symm
  have hcs_seg : (b - m) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (fv t) ^ 2 := by
    rw [hbm_eq]; set c_seg : ℝ := ∫ s in (0 : ℝ)..1, fv s
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (fv t - c_seg) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hexp : (fun t : ℝ ↦ (fv t - c_seg) ^ 2) =
        fun t ↦ (fv t) ^ 2 - (2 * c_seg * fv t - c_seg ^ 2) := by ext; ring
    have hi_sq : IntervalIntegrable (fun t ↦ (fv t) ^ 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi_lin : IntervalIntegrable (fun t ↦ 2 * c_seg * fv t) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi_c0 : IntervalIntegrable (fun _ ↦ c_seg ^ 2) volume 0 1 := intervalIntegrable_const
    rw [hexp, intervalIntegral.integral_sub hi_sq (hi_lin.sub hi_c0),
      intervalIntegral.integral_sub hi_lin hi_c0, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, one_smul] at hnonneg
    nlinarith
  have hi_wb : IntegrableOn (fun x ↦ (w x - b) ^ 2) refTriangle2D.closedInterior volume :=
    ((hw.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedInterior _)
  have hi_v : IntegrableOn (fun x ↦ (v x) ^ 2) refTriangle2D.closedInterior volume :=
    (hv.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior _)
  have hi_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 2 * (b - m) ^ 2)
      refTriangle2D.closedInterior volume :=
    integrableOn_const (hs := (isCompact_closedInterior refTriangle2D).measure_lt_top.ne)
  have hi_rhs2 : IntegrableOn (fun x ↦ (2 : ℝ) * (v x) ^ 2 + 2 * (b - m) ^ 2)
      refTriangle2D.closedInterior volume :=
    (((hv.continuous.pow 2).const_mul (2 : ℝ)).add continuous_const).continuousOn
      |>.integrableOn_compact (isCompact_closedInterior _)
  have hcomb := setIntegral_mono_on hi_wb hi_rhs2 (isClosed_closedInterior _).measurableSet
    fun x _ ↦ by
      rw [show w x - b = v x - (b - m) by dsimp only [v]; ring]
      nlinarith [sq_nonneg (v x + (b - m))]
  have hi_v2 : IntegrableOn (fun x ↦ (2 : ℝ) * (v x) ^ 2)
      refTriangle2D.closedInterior volume := hi_v.const_mul (2 : ℝ)
  rw [integral_add hi_v2 hi_c, integral_const_mul, setIntegral_const, smul_eq_mul, hvol.1]
    at hcomb
  dsimp only [fv] at hcomb hcs_seg
  linarith [setIntegral_nonneg (μ := volume) (isClosed_closedInterior refTriangle2D).measurableSet
    fun x _ ↦ sq_nonneg ‖fderiv ℝ w x‖]

private def swapCoords2DLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
  invFun x := WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, add_comm]

private lemma setIntegral_sub_leftEdgeAvg_sq_le_refTriangle2D
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiff ℝ 1 w) :
    ∫ x in refTriangle2D.closedInterior,
      (w x - ∫ t in (0 : ℝ)..1, w (WithLp.toLp 2 ![0, t])) ^ 2 ≤
      51 ^ 2 * ∫ x in refTriangle2D.closedInterior, ‖fderiv ℝ w x‖ ^ 2 := by
  let S := swapCoords2DLIE
  have hmap_mem : ∀ x ∈ refTriangle2D.closedInterior, S x ∈ refTriangle2D.closedInterior := by
    intro x hx; rw [mem_closedInterior_iff_barycentricCoord_nonneg] at hx ⊢
    intro i; have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    rw [(barycentricCoord_refTriangle2D x).1] at h0
    rw [(barycentricCoord_refTriangle2D x).2.1] at h1
    rw [(barycentricCoord_refTriangle2D x).2.2] at h2
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · rw [(barycentricCoord_refTriangle2D (S x)).1]; dsimp [S, swapCoords2DLIE]; linarith
    · rw [(barycentricCoord_refTriangle2D (S x)).2.1]; exact h2
    · rw [(barycentricCoord_refTriangle2D (S x)).2.2]; exact h1
  have hpre : S ⁻¹' refTriangle2D.closedInterior = refTriangle2D.closedInterior := by
    ext x; exact ⟨fun h ↦ S.symm_apply_apply x ▸ hmap_mem (S x) h, fun h ↦ hmap_mem x h⟩
  have hmp : MeasurePreserving S (volume.restrict refTriangle2D.closedInterior)
      (volume.restrict refTriangle2D.closedInterior) := by
    have h := S.measurePreserving.restrict_preimage
      (isClosed_closedInterior refTriangle2D).measurableSet
    rwa [hpre] at h
  have hbot := setIntegral_sub_bottomEdgeAvg_sq_le_refTriangle2D (hw.comp S.contDiff)
  have hseg : (fun t : ℝ ↦ (w ∘ S) (WithLp.toLp 2 ![t, 0])) =
      fun t : ℝ ↦ w (WithLp.toLp 2 ![0, t]) := by
    ext t; exact congrArg w (by ext i; fin_cases i <;> rfl)
  rw [hseg] at hbot
  have hlhs := hmp.integral_comp S.toHomeomorph.measurableEmbedding
    (fun y ↦ (w y - ∫ t in (0 : ℝ)..1, w (WithLp.toLp 2 ![0, t])) ^ 2)
  have hnorm_fd : ∀ x, ‖fderiv ℝ (w ∘ S) x‖ = ‖fderiv ℝ w (S x)‖ := fun x ↦ by
    rw [((hw.differentiable one_ne_zero (S x)).hasFDerivAt.comp x S.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (fderiv ℝ w (S x)) S
  simp_rw [hnorm_fd] at hbot
  have hrhs := hmp.integral_comp S.toHomeomorph.measurableEmbedding (fun y ↦ ‖fderiv ℝ w y‖ ^ 2)
  rwa [Function.comp_def, hlhs, hrhs] at hbot

private lemma sin_sq_mul_norm_sq_le_two_mul_inner_sq {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hcos : ⟪e₁, e₂⟫ = Real.cos α)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (Real.sin α) ^ 2 * ‖z‖ ^ 2 ≤ 2 * (⟪z, e₁⟫ ^ 2 + ⟪z, e₂⟫ ^ 2) := by
  let e₁_perp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-e₁.ofLp 1, e₁.ofLp 0]
  have hnorm_e1 : (e₁.ofLp 0) ^ 2 + (e₁.ofLp 1) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he₁; rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  have hnorm_e2 : (e₂.ofLp 0) ^ 2 + (e₂.ofLp 1) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he₂; rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  set a : ℝ := ⟪z, e₁⟫; set b : ℝ := ⟪z, e₁_perp⟫
  set c : ℝ := ⟪e₁, e₂⟫; set s : ℝ := ⟪e₂, e₁_perp⟫
  have hz_sq : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [a, b, e₁_perp, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2) * hnorm_e1.symm
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s, e₁_perp, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((e₂.ofLp 0) ^ 2 + (e₂.ofLp 1) ^ 2) * hnorm_e1 + hnorm_e2
  have hze2 : ⟪z, e₂⟫ = a * c + b * s := by
    simp only [a, b, c, s, e₁_perp, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (e₂.ofLp 0 * z.ofLp 0 + e₂.ofLp 1 * z.ofLp 1) * hnorm_e1.symm
  have hs_sq : s ^ 2 = (Real.sin α) ^ 2 := by
    rw [show c = Real.cos α from hcos] at hcs_sq; linarith [Real.sin_sq_add_cos_sq α]
  rw [← hs_sq, hz_sq, hze2]
  have hid : 2 * (a ^ 2 + (a * c + b * s) ^ 2) - s ^ 2 * (a ^ 2 + b ^ 2) =
      (2 * c * a + s * b) ^ 2 + (s * a) ^ 2 + 2 * a ^ 2 * (1 - (c ^ 2 + s ^ 2)) := by ring
  rw [hcs_sq, sub_self, mul_zero, add_zero] at hid
  linarith [sq_nonneg (2 * c * a + s * b), sq_nonneg (s * a)]

private lemma norm_dual_fin_two_sq (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L (EuclideanSpace.single 0 1)) ^ 2 + (L (EuclideanSpace.single 1 1)) ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm L
  have hvL : ‖v‖ = ‖L‖ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.norm_map L
  have hv_app : ∀ j : Fin 2, L (EuclideanSpace.single j 1) = v.ofLp j := fun j ↦ by
    have h : L (EuclideanSpace.single j 1) = ⟪v, EuclideanSpace.single j 1⟫ :=
      InnerProductSpace.toDual_symm_apply.symm
    rw [h, PiLp.inner_apply]; fin_cases j <;> simp
  rw [← hvL, EuclideanSpace.norm_sq_eq, hv_app 0, hv_app 1]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma simplexChart_linear_single (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (simplexChart T).linear (EuclideanSpace.single 0 1) = T.points 1 - T.points 0 ∧
    (simplexChart T).linear (EuclideanSpace.single 1 1) = T.points 2 - T.points 0 ∧
    simplexChart T 0 = T.points 0 ∧
    simplexChart T (EuclideanSpace.single 0 1) = T.points 1 ∧
    simplexChart T (EuclideanSpace.single 1 1) = T.points 2 := by
  have hF : ∀ i : Fin 3, simplexChart T (refTriangle2D.points i) = T.points i := fun i ↦ by
    simpa [refSimplex_two_eq_refTriangle2D] using simplexChart_apply_vertex T i
  have hp0 : refTriangle2D.points 0 = 0 := by
    ext j; fin_cases j <;> simp [refTriangle2D_points_zero]
  have hp1 : refTriangle2D.points 1 = EuclideanSpace.single 0 1 := by
    ext j; fin_cases j <;> simp [refTriangle2D_points_one]
  have hp2 : refTriangle2D.points 2 = EuclideanSpace.single 1 1 := by
    ext j; fin_cases j <;> simp [refTriangle2D_points_two]
  have h1 : (simplexChart T).linear (refTriangle2D.points 1 -ᵥ refTriangle2D.points 0) =
      simplexChart T (refTriangle2D.points 1) -ᵥ simplexChart T (refTriangle2D.points 0) :=
    (simplexChart T).toAffineMap.linear_apply_vsub _ _
  have h2 : (simplexChart T).linear (refTriangle2D.points 2 -ᵥ refTriangle2D.points 0) =
      simplexChart T (refTriangle2D.points 2) -ᵥ simplexChart T (refTriangle2D.points 0) :=
    (simplexChart T).toAffineMap.linear_apply_vsub _ _
  rw [hF 1, hF 0, hp1, hp0, vsub_eq_sub, sub_zero, vsub_eq_sub] at h1
  rw [hF 2, hF 0, hp2, hp0, vsub_eq_sub, sub_zero, vsub_eq_sub] at h2
  exact ⟨h1, h2, hp0 ▸ hF 0, hp1 ▸ hF 1, hp2 ▸ hF 2⟩

private lemma single_edge_error_sq_le_of_contDiff
    (K' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (g_pi u_hat : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) (hj : j ≠ 0)
    (hAu : (simplexChart K').linear u_hat = K'.points j - K'.points 0)
    (hu0 : simplexChart K' u_hat = K'.points j)
    (hg : ⟪g_pi, K'.points j - K'.points 0⟫ = ψ (K'.points j) - ψ (K'.points 0))
    (href : ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 w →
      ∫ x in refTriangle2D.closedInterior, (w x - ∫ t in (0 : ℝ)..1, w (t • u_hat)) ^ 2 ≤
        51 ^ 2 * ∫ x in refTriangle2D.closedInterior, ‖fderiv ℝ w x‖ ^ 2) :
    let l := ‖K'.points j - K'.points 0‖
    ∫ x in K'.closedInterior, ⟪gradient ψ x - g_pi, l⁻¹ • (K'.points j - K'.points 0)⟫ ^ 2 ≤
      2 * 51 ^ 2 * (diam K'.closedInterior) ^ 2 *
        ∫ x in K'.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2 := by
  intro l
  let d_vec := K'.points j - K'.points 0; let e_vec := l⁻¹ • d_vec
  have hl_pos : 0 < l := norm_sub_pos_iff.mpr (K'.independent.injective.ne hj)
  have he_norm : ‖e_vec‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl_pos.le), inv_mul_cancel₀ hl_pos.ne']
  have hd_eq : d_vec = l • e_vec := (smul_inv_smul₀ hl_pos.ne' _).symm
  have hedge_le : ∀ m : Fin 3, ‖K'.points m - K'.points 0‖ ≤ diam K'.closedInterior := fun m ↦
    (dist_eq_norm (K'.points m) (K'.points 0)).symm.trans_le (dist_le_diam_of_mem
      (isBounded_closedInterior K') (K'.point_mem_closedInterior m)
      (K'.point_mem_closedInterior 0))
  let F := simplexChart K'
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    F.linear.toContinuousLinearMap
  obtain ⟨hAe1, hAe2, hF0, _, _⟩ := simplexChart_linear_single K'
  have hF_eq : (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun y ↦ A y + F 0 := by
    funext y; have hv := F.toAffineMap.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at hv; exact hv
  have hF_diff : ∀ x, HasFDerivAt F A x := fun x ↦ by
    have hd : HasFDerivAt (fun y ↦ A y + F 0) (A + 0) x :=
      (A.hasFDerivAt (x := x)).add (hasFDerivAt_const (F 0) x)
    rw [hF_eq]; rwa [add_zero] at hd
  have hF_smooth : ContDiff ℝ 2 F := by rw [hF_eq]; exact A.contDiff.add contDiff_const
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ (ψ ∘ F) (t • u_hat) u_hat = ⟪g_pi, d_vec⟫ := by
    have hψF : ContDiff ℝ 2 (ψ ∘ F) := hψ.comp hF_smooth
    have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • u_hat) u_hat t := fun t ↦ by
      have hd := (hasDerivAt_id t).smul_const u_hat; rwa [one_smul] at hd
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (ψ ∘ F) (s • u_hat))
        (fderiv ℝ (ψ ∘ F) (t • u_hat) u_hat) t := fun t _ ↦ by
      have hc := ((hψF.differentiable (by decide) (t • u_hat)).hasFDerivAt).comp_hasDerivAt t
        (hlin t)
      exact hc
    have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (ψ ∘ F) (t • u_hat) u_hat) volume 0 1 :=
      (((ContinuousLinearMap.apply ℝ ℝ u_hat).continuous.comp
        ((hψF.continuous_fderiv (by decide)).comp
          (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, one_smul, zero_smul,
      Function.comp_apply, Function.comp_apply]
    dsimp only [F, d_vec]; rw [hu0, hF0, hg]
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ fderiv ℝ (ψ ∘ F) x u_hat
  have hw_eq : w = fun x ↦ fderiv ℝ ψ (F x) d_vec := by
    ext x; have hd := (hψ.differentiable (by decide) (F x)).hasFDerivAt.comp x (hF_diff x)
    dsimp only [w, A, F, d_vec] at hd ⊢; rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ ψ (simplexChart K' x)) hAu
  let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d_vec
  have hψ_fd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hw_c1 : ContDiff ℝ 1 w := by
    rw [hw_eq]; exact ev.contDiff.comp (hψ_fd.comp (hF_smooth.of_le one_le_two))
  have hpoinc := href w hw_c1; rw [hftc] at hpoinc
  have hw_sub : ∀ x, (w x - ⟪g_pi, d_vec⟫) ^ 2 =
      l ^ 2 * ⟪gradient ψ (F x) - g_pi, e_vec⟫ ^ 2 := fun x ↦ by
    rw [hw_eq]; dsimp only [e_vec]
    have h := ((hψ.differentiable (by decide) (F x)).hasFDerivAt).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at h
    have hgrad : fderiv ℝ ψ (F x) d_vec = ⟪gradient ψ (F x), d_vec⟫ := by rw [h.fderiv]; rfl
    rw [hgrad, inner_sub_left, real_inner_smul_right, real_inner_smul_right]
    field_simp [hl_pos.ne']
  have hfw_le : ∀ x, ‖fderiv ℝ w x‖ ^ 2 ≤
      2 * l ^ 2 * (diam K'.closedInterior) ^ 2 * ‖iteratedFDeriv ℝ 2 ψ (F x)‖ ^ 2 := fun x ↦ by
    have hf2 := (hψ_fd.differentiable one_ne_zero (F x)).hasFDerivAt
    have hhd : HasFDerivAt w ((ev.comp (fderiv ℝ (fderiv ℝ ψ) (F x))).comp A) x := by
      rw [hw_eq]; exact (ev.hasFDerivAt.comp (F x) hf2).comp x (hF_diff x)
    rw [hhd.fderiv, norm_dual_fin_two_sq]
    have hAs0 : A (EuclideanSpace.single 0 1) = K'.points 1 - K'.points 0 := hAe1
    have hAs1 : A (EuclideanSpace.single 1 1) = K'.points 2 - K'.points 0 := hAe2
    simp only [ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.apply_apply, hAs0, hAs1]
    have hH_norm : ‖fderiv ℝ (fderiv ℝ ψ) (F x)‖ = ‖iteratedFDeriv ℝ 2 ψ (F x)‖ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
        LinearIsometryEquiv.norm_map]
    have hd_norm : ‖d_vec‖ = l := by
      rw [hd_eq, norm_smul, he_norm, mul_one, Real.norm_of_nonneg hl_pos.le]
    have hbd : ∀ (u_edge : EuclideanSpace ℝ (Fin 2)), ‖u_edge‖ ≤ diam K'.closedInterior →
        (fderiv ℝ (fderiv ℝ ψ) (F x) u_edge d_vec) ^ 2 ≤
          ‖iteratedFDeriv ℝ 2 ψ (F x)‖ ^ 2 * (diam K'.closedInterior) ^ 2 * l ^ 2 :=
      fun u_edge hu_edge ↦ by
        have ht : |fderiv ℝ (fderiv ℝ ψ) (F x) u_edge d_vec| ≤
            ‖iteratedFDeriv ℝ 2 ψ (F x)‖ * diam K'.closedInterior * l := by
          calc |fderiv ℝ (fderiv ℝ ψ) (F x) u_edge d_vec|
              ≤ ‖fderiv ℝ (fderiv ℝ ψ) (F x) u_edge‖ * ‖d_vec‖ :=
                  (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
            _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) (F x)‖ * ‖u_edge‖) * ‖d_vec‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ 2 ψ (F x)‖ * ‖u_edge‖ * l := by rw [hH_norm, hd_norm]
            _ ≤ ‖iteratedFDeriv ℝ 2 ψ (F x)‖ * diam K'.closedInterior * l := by gcongr
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by ring)
    linarith [hbd (K'.points 1 - K'.points 0) (hedge_le 1),
      hbd (K'.points 2 - K'.points 0) (hedge_le 2)]
  simp_rw [hw_sub] at hpoinc; rw [integral_const_mul] at hpoinc
  have hi_fw : IntegrableOn (fun x ↦ ‖fderiv ℝ w x‖ ^ 2) refTriangle2D.closedInterior volume :=
    (((hw_c1.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn).integrableOn_compact
      (isCompact_closedInterior _)
  have hi_it : IntegrableOn
      (fun x ↦ 2 * l ^ 2 * (diam K'.closedInterior) ^ 2 * ‖iteratedFDeriv ℝ 2 ψ (F x)‖ ^ 2)
      refTriangle2D.closedInterior volume :=
    ((((hψ.continuous_iteratedFDeriv (by norm_num)).comp hF_smooth.continuous).norm.pow 2)
      |>.const_mul _).continuousOn.integrableOn_compact (isCompact_closedInterior _)
  have hint_fw := (setIntegral_mono_on hi_fw hi_it
    (isClosed_closedInterior refTriangle2D).measurableSet fun x _ ↦ hfw_le x).trans_eq
    (integral_const_mul _ _)
  let J := |LinearMap.det (simplexChart K').linear.toLinearMap|
  have hcov_lhs := setIntegral_closedInterior_eq_det_simplexChart_mul K'
    (fun x ↦ ⟪gradient ψ x - g_pi, e_vec⟫ ^ 2)
  have hcov_rhs := setIntegral_closedInterior_eq_det_simplexChart_mul K'
    (fun x ↦ ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2)
  rw [refSimplex_two_eq_refTriangle2D] at hcov_lhs hcov_rhs
  have hJ_ineq := mul_le_mul_of_nonneg_left
    (hpoinc.trans (mul_le_mul_of_nonneg_left hint_fw (by norm_num)))
    (abs_det_simplexChart_pos K').le
  have hlhs_J : l ^ 2 * ∫ x in K'.closedInterior, ⟪gradient ψ x - g_pi, e_vec⟫ ^ 2 =
      J * (l ^ 2 * ∫ x in refTriangle2D.closedInterior,
        ⟪gradient ψ (F x) - g_pi, e_vec⟫ ^ 2) := by rw [hcov_lhs]; ring
  have hrhs_J : l ^ 2 * (2 * 51 ^ 2 * (diam K'.closedInterior) ^ 2 *
      ∫ x in K'.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2) =
      J * (51 ^ 2 * (2 * l ^ 2 * (diam K'.closedInterior) ^ 2 *
        ∫ x in refTriangle2D.closedInterior, ‖iteratedFDeriv ℝ 2 ψ (F x)‖ ^ 2)) := by
    rw [hcov_rhs]; ring
  rw [← hlhs_J, ← hrhs_J] at hJ_ineq
  exact le_of_mul_le_mul_left hJ_ineq (pow_pos hl_pos 2)

/-- Smooth Babuška–Aziz $H^1$–$H^2$ Lagrange $P_1$ interpolation error estimate on a planar
triangle `K` with `maxTriangleAngle K ≤ α₀ < π`. -/
theorem setIntegral_norm_gradient_sub_lagrangeP1_sq_le_of_contDiff
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {α₀ : ℝ}
    (hK : maxTriangleAngle K ≤ α₀) (hα₀ : α₀ < Real.pi)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∫ x in K.closedInterior,
      ‖gradient ψ x - ∑ i : Fin 3, ψ (K.points i) • affineGrad (barycentricCoord K i)‖ ^ 2 ≤
      (maxAngleInterpConst α₀ * diam K.closedInterior) ^ 2 *
        ∫ x in K.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := exists_triangleInteriorAngle_eq_maxTriangleAngle K
  let K' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := K.reindex (Equiv.addLeft i₀).symm
  have hcl_eq : K'.closedInterior = K.closedInterior := by
    simp [K', Affine.Simplex.closedInterior_reindex]
  let g_pi : EuclideanSpace ℝ (Fin 2) :=
    ∑ i : Fin 3, ψ (K.points i) • affineGrad (barycentricCoord K i)
  have hg_diff : ∀ j m : Fin 3,
      ⟪g_pi, K.points j - K.points m⟫ = ψ (K.points j) - ψ (K.points m) := fun j m ↦ by
    simp only [g_pi, sum_inner, real_inner_smul_left, inner_affineGrad_sub,
      barycentricCoord_apply_vertex]; simp [Finset.sum_sub_distrib, mul_sub]
  have hp0 : K'.points 0 = K.points i₀ := by simp [K']
  have hp1 : K'.points 1 = K.points (i₀ + 1) := by simp [K']
  have hp2 : K'.points 2 = K.points (i₀ + 2) := by simp [K']
  obtain ⟨hAe1, hAe2, _, hFs1, hFs2⟩ := simplexChart_linear_single K'
  have hd1 := single_edge_error_sq_le_of_contDiff K' hψ g_pi (EuclideanSpace.single 0 1) 1
    (by decide) hAe1 hFs1 (by rw [hp1, hp0]; exact hg_diff (i₀ + 1) i₀) fun w hw ↦ by
      have hseg : ∀ t : ℝ, t • EuclideanSpace.single (0 : Fin 2) 1 = WithLp.toLp 2 ![t, 0] :=
        fun t ↦ by ext j; fin_cases j <;> simp
      simp_rw [hseg]; exact setIntegral_sub_bottomEdgeAvg_sq_le_refTriangle2D hw
  have hd2 := single_edge_error_sq_le_of_contDiff K' hψ g_pi (EuclideanSpace.single 1 1) 2
    (by decide) hAe2 hFs2 (by rw [hp2, hp0]; exact hg_diff (i₀ + 2) i₀) fun w hw ↦ by
      have hseg : ∀ t : ℝ, t • EuclideanSpace.single (1 : Fin 2) 1 = WithLp.toLp 2 ![0, t] :=
        fun t ↦ by ext j; fin_cases j <;> simp
      simp_rw [hseg]; exact setIntegral_sub_leftEdgeAvg_sq_le_refTriangle2D hw
  dsimp only at hd1 hd2; rw [hcl_eq] at hd1 hd2
  let l₁ := ‖K'.points 1 - K'.points 0‖; let l₂ := ‖K'.points 2 - K'.points 0‖
  let e₁ := l₁⁻¹ • (K'.points 1 - K'.points 0); let e₂ := l₂⁻¹ • (K'.points 2 - K'.points 0)
  have hl₁_pos : 0 < l₁ := norm_sub_pos_iff.mpr (K'.independent.injective.ne (by decide))
  have hl₂_pos : 0 < l₂ := norm_sub_pos_iff.mpr (K'.independent.injective.ne (by decide))
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl₁_pos.le), inv_mul_cancel₀ hl₁_pos.ne']
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl₂_pos.le), inv_mul_cancel₀ hl₂_pos.ne']
  have hcos : ⟪e₁, e₂⟫ = Real.cos (maxTriangleAngle K) := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one he₁_norm he₂_norm,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hl₁_pos),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hl₂_pos),
      hp1, hp2, hp0, ← hi₀, triangleInteriorAngle_def, EuclideanGeometry.angle]; rfl
  have hsin_pos : 0 < Real.sin (maxTriangleAngle K) := sin_maxTriangleAngle_pos K
  have hc_grad : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
      (hψ.continuous_fderiv (by decide))
  have hi_err : IntegrableOn (fun x ↦ ‖gradient ψ x - g_pi‖ ^ 2) K.closedInterior volume :=
    (((hc_grad.sub continuous_const).norm.pow 2).continuousOn).integrableOn_compact
      (isCompact_closedInterior K)
  have hi_e1 : IntegrableOn (fun x ↦ ⟪gradient ψ x - g_pi, e₁⟫ ^ 2) K.closedInterior volume :=
    ((((hc_grad.sub continuous_const).inner continuous_const).pow 2).continuousOn)
      |>.integrableOn_compact (isCompact_closedInterior K)
  have hi_e2 : IntegrableOn (fun x ↦ ⟪gradient ψ x - g_pi, e₂⟫ ^ 2) K.closedInterior volume :=
    ((((hc_grad.sub continuous_const).inner continuous_const).pow 2).continuousOn)
      |>.integrableOn_compact (isCompact_closedInterior K)
  have hframe_int : (Real.sin (maxTriangleAngle K)) ^ 2 *
      ∫ x in K.closedInterior, ‖gradient ψ x - g_pi‖ ^ 2 ≤
      2 * ((∫ x in K.closedInterior, ⟪gradient ψ x - g_pi, e₁⟫ ^ 2) +
        ∫ x in K.closedInterior, ⟪gradient ψ x - g_pi, e₂⟫ ^ 2) := by
    rw [← integral_const_mul, ← integral_add hi_e1 hi_e2, ← integral_const_mul]
    exact setIntegral_mono_on (hi_err.const_mul _) ((hi_e1.add hi_e2).const_mul 2)
      (isClosed_closedInterior K).measurableSet fun x _ ↦
        sin_sq_mul_norm_sq_le_two_mul_inner_sq he₁_norm he₂_norm hcos (gradient ψ x - g_pi)
  have hraw : ∫ x in K.closedInterior, ‖gradient ψ x - g_pi‖ ^ 2 ≤
      (102 * Real.sqrt 2 / Real.sin (maxTriangleAngle K)) ^ 2 * (diam K.closedInterior) ^ 2 *
        ∫ x in K.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2 := by
    have h2 : (102 * Real.sqrt 2 / Real.sin (maxTriangleAngle K)) ^ 2 *
        (Real.sin (maxTriangleAngle K)) ^ 2 = 8 * 51 ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsin_pos.ne'), mul_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    have hmul : (Real.sin (maxTriangleAngle K)) ^ 2 *
        ∫ x in K.closedInterior, ‖gradient ψ x - g_pi‖ ^ 2 ≤
        (Real.sin (maxTriangleAngle K)) ^ 2 *
          ((102 * Real.sqrt 2 / Real.sin (maxTriangleAngle K)) ^ 2 * (diam K.closedInterior) ^ 2 *
            ∫ x in K.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2) :=
      (by linarith [hframe_int, hd1, hd2] : _ ≤ 8 * 51 ^ 2 * (diam K.closedInterior) ^ 2 *
          ∫ x in K.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2).trans_eq (by rw [← h2]; ring)
    exact le_of_mul_le_mul_left hmul (pow_pos hsin_pos 2)
  have hconst_le :
      102 * Real.sqrt 2 / Real.sin (maxTriangleAngle K) ≤ maxAngleInterpConst α₀ := by
    rw [maxAngleInterpConst_def, max_eq_left ((pi_div_three_le_maxTriangleAngle K).trans hK)]
    exact div_le_div_of_nonneg_left (by positivity)
      (lt_min (by positivity) (sin_pos_of_maxTriangleAngle_le hK hα₀))
      (min_le_sin_maxTriangleAngle_of_le hK hα₀)
  have hit_nonneg : 0 ≤ ∫ x in K.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2 :=
    setIntegral_nonneg (isClosed_closedInterior K).measurableSet fun _ _ ↦ sq_nonneg _
  refine hraw.trans ?_; rw [mul_pow]; gcongr

private lemma h2_smooth_norms_eq (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hu_ae : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (interior K.closedInterior)] ψ)
    (c : EuclideanSpace ℝ (Fin 2)) :
    (∫ x in K.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x - c‖ ^ 2 =
      ∫ x in K.closedInterior, ‖gradient ψ x - c‖ ^ 2) ∧
    (‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 =
      ∫ x in K.closedInterior, ‖iteratedFDeriv ℝ 2 ψ x‖ ^ 2) := by
  let U_K : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨interior K.closedInterior, isOpen_interior⟩
  let μ := volume.restrict (U_K : Set (EuclideanSpace ℝ (Fin 2)))
  have hval1 : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] ψ := by
    rw [← TauCeti.Wkp.value_succ 1 u]; exact hu_ae
  have hgrad_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] gradient ψ := by
    rw [TauCeti.Wkp.gradient_firstOrder_one]
    simpa only [TauCeti.iteratedGradientChain_zero] using
      TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u)
        (hψ.of_le one_le_two).contDiffOn hval1
  have hnorm_it :=
    TauCeti.Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1 u hψ.contDiffOn hu_ae
  have hmem_it :=
    TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 u hψ.contDiffOn hu_ae 2 le_rfl
  refine ⟨?_, ?_⟩
  · rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior K),
      ← setIntegral_congr_set (ae_eq_volume_interior_closedInterior K)]
    exact integral_congr_ae (hgrad_ae.mono fun _ hx ↦ congrArg (fun z ↦ ‖z - c‖ ^ 2) hx)
  · rw [hnorm_it, ← setIntegral_congr_set (ae_eq_volume_interior_closedInterior K),
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem_it.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, inv_eq_one_div, ← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Babuška–Aziz maximum-angle $H^1$–$H^2$ Lagrange $P_1$ interpolation theorem**:
for every planar triangle `K` with `maxTriangleAngle K ≤ α₀ < π` and every Sobolev function
`u ∈ H^2(interior K.closedInterior)`, the squared $L^2$ gradient interpolation error is bounded
by `(maxAngleInterpConst α₀ * diam K.closedInterior * ‖Wkp.iteratedGradient 1 u‖) ^ 2`. -/
theorem setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {α₀ : ℝ}
    (hK : maxTriangleAngle K ≤ α₀) (hα₀ : α₀ < Real.pi)
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    ∫ x in K.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i)‖ ^ 2 ≤
      (maxAngleInterpConst α₀ * diam K.closedInterior *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖) ^ 2 := by
  let U_K : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨interior K.closedInterior, isOpen_interior⟩
  let μ := volume.restrict (U_K : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBounded_interior_closedInterior K).measure_lt_top⟩
  have hl2_eq : ∀ (G : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) (c : EuclideanSpace ℝ (Fin 2)),
      ∫ x in K.closedInterior, ‖G x - c‖ ^ 2 = ‖G - Lp.const 2 μ c‖ ^ 2 := fun G c ↦ by
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior K)]
    have hcoe : ((G - Lp.const 2 μ c : Lp _ 2 μ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] fun x ↦ G x - c := by
      filter_upwards [Lp.coeFn_sub G (Lp.const 2 μ c), Lp.coeFn_const (p := 2) (μ := μ) (c := c)]
        with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2, Function.const_apply]
    exact (integral_congr_ae (hcoe.mono fun _ hx ↦ congrArg (fun z ↦ ‖z‖ ^ 2) hx)).symm.trans
      (Lp.integral_norm_sq_eq_norm_sq (G - Lp.const 2 μ c))
  obtain ⟨v, g, hg_smooth, hg_rep, hv_ae, hv_lim⟩ := exists_contDiff_approx_wkp_triangle K u
  let c_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    ∑ i : Fin 3, g n (K.points i) • affineGrad (barycentricCoord K i)
  let c_lim : EuclideanSpace ℝ (Fin 2) :=
    ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i)
  have hc_lim : Tendsto c_seq atTop (𝓝 c_lim) := by
    have hterm : ∀ i : Fin 3,
        Tendsto (fun n ↦ g n (K.points i) • affineGrad (barycentricCoord K i))
          atTop (𝓝 (h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i))) :=
      fun i ↦ by
        simp_rw [fun n ↦ (hg_rep n (K.point_mem_closedInterior i)).symm]
        exact (tendsto_h2TriangleRep_apply K hv_lim (K.points i)).smul_const _
    simpa only [c_seq, c_lim, Fin.sum_univ_three] using ((hterm 0).add (hterm 1)).add (hterm 2)
  have hstep : ∀ n : ℕ,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (v n)) - Lp.const 2 μ (c_seq n)‖ ^ 2 ≤
        (maxAngleInterpConst α₀ * diam K.closedInterior *
          ‖TauCeti.Wkp.iteratedGradient 1 (v n)‖) ^ 2 := fun n ↦ by
    have hg2 : ContDiff ℝ 2 (g n) := (hg_smooth n).of_le (by simp)
    obtain ⟨hlhs_eq, hrhs_eq⟩ := h2_smooth_norms_eq K (v n) hg2 (hv_ae n) (c_seq n)
    rw [← hl2_eq _ (c_seq n), hlhs_eq, mul_pow, hrhs_eq]
    exact setIntegral_norm_gradient_sub_lagrangeP1_sq_le_of_contDiff hK hα₀ hg2
  have hG_lim : Tendsto (fun n ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (v n)))
      atTop (𝓝 (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))) := by
    simp_rw [← TauCeti.Wkp.firstOrderL_apply]
    exact ((TauCeti.W1p.gradient.comp (TauCeti.Wkp.firstOrderL 1)).continuous.tendsto u).comp
      hv_lim
  have hcLp_lim : Tendsto (fun n ↦ Lp.const 2 μ (c_seq n)) atTop (𝓝 (Lp.const 2 μ c_lim)) :=
    ((Lp.constL (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) 2 μ).continuous.tendsto c_lim).comp
      hc_lim
  have hit_lim : Tendsto (fun n ↦ ‖TauCeti.Wkp.iteratedGradient 1 (v n)‖)
      atTop (𝓝 ‖TauCeti.Wkp.iteratedGradient 1 u‖) := by
    simp_rw [← TauCeti.Wkp.iteratedGradientL_apply]
    exact (((TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := U_K) (p := 2) 1)
      |>.continuous.tendsto u).comp hv_lim).norm
  rw [hl2_eq (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) c_lim]
  exact le_of_tendsto_of_tendsto (((hG_lim.sub hcLp_lim).norm).pow 2)
    ((hit_lim.const_mul (maxAngleInterpConst α₀ * diam K.closedInterior)).pow 2)
    (Filter.Eventually.of_forall hstep)

/-- Square-root $L^2$ seminorm form of `setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le`. -/
theorem sqrt_setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {α₀ : ℝ}
    (hK : maxTriangleAngle K ≤ α₀) (hα₀ : α₀ < Real.pi)
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    Real.sqrt (∫ x in K.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i)‖ ^ 2) ≤
      maxAngleInterpConst α₀ * diam K.closedInterior *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hsq := Real.sqrt_le_sqrt (setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le hK hα₀ u)
  have hnn : 0 ≤ maxAngleInterpConst α₀ * diam K.closedInterior *
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ :=
    mul_nonneg (mul_nonneg (maxAngleInterpConst_pos hα₀).le diam_nonneg) (norm_nonneg _)
  rwa [Real.sqrt_sq hnn] at hsq

/-- `lpNorm` formulation of the Babuška–Aziz $H^1$–$H^2$ Lagrange $P_1$ interpolation error
estimate on `interior K.closedInterior`. -/
theorem lpNorm_gradient_sub_h2LagrangeP1_le
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {α₀ : ℝ}
    (hK : maxTriangleAngle K ≤ α₀) (hα₀ : α₀ < Real.pi)
    (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2) :
    lpNorm (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i))
      2 (volume.restrict (interior K.closedInterior)) ≤
      maxAngleInterpConst α₀ * diam K.closedInterior *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  let c := ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i)
  have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
      c) (volume.restrict (interior K.closedInterior)) :=
    (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, inv_eq_one_div, ← Real.sqrt_eq_rpow]
  rw [setIntegral_congr_set (ae_eq_volume_interior_closedInterior K)]
  exact sqrt_setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le hK hα₀ u

end BabuskaAzizInterpolation

/-! ### 4. Needle-Triangle Uniformity and Obtuse Cap-Triangle Blow-Up -/

section NonVacuityAndSharpness

/-- For every `ε > 0`, vertex `0` of `thinTriangle2D hε` has interior angle `π / 2`. -/
theorem triangleInteriorAngle_thinTriangle2D_zero {ε : ℝ} (hε : 0 < ε) :
    triangleInteriorAngle (thinTriangle2D hε) 0 = Real.pi / 2 := by
  rw [triangleInteriorAngle_def, zero_add, zero_add, EuclideanGeometry.angle, vsub_eq_sub,
    vsub_eq_sub, thinTriangle2D_points_zero, thinTriangle2D_points_one, thinTriangle2D_points_two,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- For every `ε > 0`, `thinTriangle2D hε` has constant maximum interior angle `π / 2 < π`. -/
theorem maxTriangleAngle_thinTriangle2D {ε : ℝ} (hε : 0 < ε) :
    maxTriangleAngle (thinTriangle2D hε) = Real.pi / 2 := by
  have h0 := triangleInteriorAngle_thinTriangle2D_zero hε
  have hsum := sum_triangleInteriorAngle (thinTriangle2D hε); rw [Fin.sum_univ_three] at hsum
  have hp1 := triangleInteriorAngle_pos (thinTriangle2D hε) 1
  have hp2 := triangleInteriorAngle_pos (thinTriangle2D hε) 2
  refine le_antisymm ?_ (h0 ▸ triangleInteriorAngle_le_maxTriangleAngle (thinTriangle2D hε) 0)
  rw [maxTriangleAngle_def, Finset.sup'_le_iff]; intro i _
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;> linarith

/-- Uniform Babuška–Aziz $H^1$–$H^2$ bound across `thinTriangle2D hε` (`ε > 0`). -/
theorem setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le_thinTriangle2D {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.Wkp volume ⟨interior (thinTriangle2D hε).closedInterior, isOpen_interior⟩ 2 2) :
    ∫ x in (thinTriangle2D hε).closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        ∑ i : Fin 3, h2TriangleRep (thinTriangle2D hε) u ((thinTriangle2D hε).points i) •
          affineGrad (barycentricCoord (thinTriangle2D hε) i)‖ ^ 2 ≤
      (maxAngleInterpConst (Real.pi / 2) * diam (thinTriangle2D hε).closedInterior *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖) ^ 2 :=
  setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le
    (maxTriangleAngle_thinTriangle2D hε).le (by linarith [Real.pi_pos]) u

/-- No single Ciarlet shape-regularity parameter governs `thinTriangle2D hε` across `ε > 0`. -/
theorem not_exists_uniform_isShapeRegularSimplex_thinTriangle2D :
    ¬ ∃ σ : ℝ, ∀ (ε : ℝ) (hε : 0 < ε), IsShapeRegularSimplex (thinTriangle2D hε) σ := by
  rintro ⟨σ, hσ⟩; let ε : ℝ := 1 / (max σ 1 + 1); have hε : 0 < ε := by positivity
  have hdiam : 1 ≤ diam (thinTriangle2D hε).closedInterior := by
    rw [diam_closedInterior_thinTriangle2D hε]
    exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))
  have hinr : simplexInradius (thinTriangle2D hε) ≤ ε :=
    (simplexInradius_le_simplexAltitude _ 2).trans_eq (simplexAltitude_thinTriangle2D_two hε)
  have hσ_nn : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex (hσ ε hε)]
  have hle := hdiam.trans ((isShapeRegularSimplex_iff.mp (hσ ε hε)).trans
    (mul_le_mul_of_nonneg_left hinr hσ_nn))
  have hlt : σ * ε < 1 := by
    dsimp only [ε]; rw [mul_one_div, div_lt_one (by positivity)]; linarith [le_max_left σ 1]
  linarith

/-- Vertex triple `(-1, 0), (1, 0), (0, ε)` of the obtuse isosceles cap triangle of height `ε`. -/
@[expose] def capTriangle2DPoints (ε : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), ε]]

/-- Nondegenerate obtuse isosceles cap triangle with vertices `(-1, 0), (1, 0), (0, ε)`. -/
@[expose] def capTriangle2D {ε : ℝ} (hε : 0 < ε) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := capTriangle2DPoints ε
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (capTriangle2DPoints ε) 0,
      Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub,
      capTriangle2DPoints, i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero, mul_zero, zero_add]
      at h0 h1
    have hg2 : g i2 = 0 := (mul_eq_zero.mp h1).resolve_right hε.ne'
    have hg1 : g i1 = 0 := by rw [hg2] at h0; linarith
    rcases i with ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · exact hg1
    · exact hg2

@[simp, grind =] theorem capTriangle2D_points_zero {ε : ℝ} (hε : 0 < ε) :
    (capTriangle2D hε).points 0 = WithLp.toLp 2 ![(-1 : ℝ), 0] := rfl

@[simp, grind =] theorem capTriangle2D_points_one {ε : ℝ} (hε : 0 < ε) :
    (capTriangle2D hε).points 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl

@[simp, grind =] theorem capTriangle2D_points_two {ε : ℝ} (hε : 0 < ε) :
    (capTriangle2D hε).points 2 = WithLp.toLp 2 ![(0 : ℝ), ε] := rfl

/-- For `0 < ε ≤ 1`, `(capTriangle2D hε).closedInterior` has diameter `2`. -/
theorem diam_closedInterior_capTriangle2D {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    diam (capTriangle2D hε).closedInterior = 2 := by
  refine le_antisymm ?_ ?_
  · have hsub : (capTriangle2D hε).closedInterior ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rintro _ ⟨w, hw1, hw01, rfl⟩
      rw [mem_closedBall_zero_iff, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hw1)
      rw [norm_smul, Real.norm_of_nonneg (hw01 i).1]; refine mul_le_of_le_one_right (hw01 i).1 ?_
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [capTriangle2D, capTriangle2DPoints, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs, abs_of_pos hε, hε1]
    exact (diam_mono hsub isBounded_closedBall).trans ((diam_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 2))) (by norm_num)).trans_eq (by norm_num))
  · have hd : dist ((capTriangle2D hε).points 0) ((capTriangle2D hε).points 1) = 2 := by
      rw [dist_eq_norm, capTriangle2D_points_zero, capTriangle2D_points_one,
        ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; norm_num
    exact hd ▸ dist_le_diam_of_mem (isBounded_closedInterior (capTriangle2D hε))
      ((capTriangle2D hε).point_mem_closedInterior 0)
      ((capTriangle2D hε).point_mem_closedInterior 1)

private lemma volume_closedInterior_capTriangle2D {ε : ℝ} (hε : 0 < ε) :
    ∫ _x in (capTriangle2D hε).closedInterior, (1 : ℝ) = ε := by
  have hcov := setIntegral_closedInterior_eq_det_simplexChart_mul (capTriangle2D hε) (fun _ ↦ 1)
  have href : ∫ _u in refTriangle2D.closedInterior, (1 : ℝ) = 1 / 2 := by
    simpa [setIntegral_const, smul_eq_mul] using volume_real_refTriangle2D.1
  rw [refSimplex_two_eq_refTriangle2D] at hcov; rw [hcov, href]
  let L := (simplexChart (capTriangle2D hε)).linear.toLinearMap
  obtain ⟨h1, h2, _, _, _⟩ := simplexChart_linear_single (capTriangle2D hε)
  have hL0 : L (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(2 : ℝ), 0] := by
    change (simplexChart (capTriangle2D hε)).linear _ = _; rw [h1]
    ext j; fin_cases j <;> simp [capTriangle2D, capTriangle2DPoints]; norm_num
  have hL1 : L (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(1 : ℝ), ε] := by
    change (simplexChart (capTriangle2D hε)).linear _ = _; rw [h2]
    ext j; fin_cases j <;> simp [capTriangle2D, capTriangle2DPoints]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb_eq : ∀ j : Fin 2, b j = EuclideanSpace.single j 1 :=
    fun j ↦ by simp [b, EuclideanSpace.basisFun_apply]
  have hdet : LinearMap.det L = 2 * ε := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hb_eq, hL0, hL1, b, EuclideanSpace.basisFun_repr]
  change |LinearMap.det L| * (1 / 2) = ε; rw [hdet, abs_of_pos (by positivity)]; ring

/-- As `ε → 0⁺`, `maxTriangleAngle (capTriangle2D hε)` converges to `π`. -/
theorem tendsto_maxTriangleAngle_capTriangle2D :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then maxTriangleAngle (capTriangle2D hε) else 0)
      (𝓝[>] 0) (𝓝 Real.pi) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (-1 + ε ^ 2) / (1 + ε ^ 2)) 0 := by
    fun_prop (disch := norm_num)
  have hcos_lim : Tendsto (fun ε : ℝ ↦ (-1 + ε ^ 2) / (1 + ε ^ 2)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have harc_lim : Tendsto (fun ε : ℝ ↦ Real.arccos ((-1 + ε ^ 2) / (1 + ε ^ 2)))
      (𝓝[>] 0) (𝓝 Real.pi) := by
    simpa only [Function.comp_def, Real.arccos_neg_one] using
      (Real.continuous_arccos.tendsto (-1)).comp hcos_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' harc_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); simp only [hε, ↓reduceDIte]
    refine le_trans ?_ (triangleInteriorAngle_le_maxTriangleAngle (capTriangle2D hε) 2)
    have hidx : ((2 : Fin 3) + 1) = 0 ∧ ((2 : Fin 3) + 2) = 1 := ⟨rfl, rfl⟩
    rw [triangleInteriorAngle_def, hidx.1, hidx.2, EuclideanGeometry.angle,
      InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub]; apply le_of_eq; congr 1
    have hnorm : ∀ j ∈ ({0, 1} : Set (Fin 3)),
        ‖(capTriangle2D hε).points j - (capTriangle2D hε).points 2‖ = Real.sqrt (1 + ε ^ 2) := by
      rintro j (rfl | rfl) <;> rw [EuclideanSpace.norm_eq] <;>
        simp [capTriangle2D, capTriangle2DPoints, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hinner : ⟪(capTriangle2D hε).points 0 - (capTriangle2D hε).points 2,
        (capTriangle2D hε).points 1 - (capTriangle2D hε).points 2⟫ = -1 + ε ^ 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, capTriangle2D, capTriangle2DPoints]; ring
    rw [hinner, hnorm 0 (by simp), hnorm 1 (by simp), Real.mul_self_sqrt (by positivity)]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε, ↓reduceDIte]; exact (maxTriangleAngle_lt_pi (capTriangle2D hε)).le

/-- **Sharpness of the Babuška–Aziz maximum-angle condition (`α₀ < π` cannot be dropped)**:
no constant `C` independent of the maximum interior angle can bound the $H^1$–$H^2$ Lagrange
$P_1$ interpolation error across all planar triangles. -/
theorem not_exists_angle_free_h1_h2_interp_bound :
    ¬ ∃ C : ℝ, ∀ (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (u : TauCeti.Wkp volume ⟨interior K.closedInterior, isOpen_interior⟩ 2 2),
        ∫ x in K.closedInterior,
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
            ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i)‖ ^ 2 ≤
          (C * diam K.closedInterior * ‖TauCeti.Wkp.iteratedGradient 1 u‖) ^ 2 := by
  rintro ⟨C, hC⟩
  let ε : ℝ := min (1 / 2) (1 / (8 * (|C| + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let K := capTriangle2D hε
  let U_K : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨interior K.closedInterior, isOpen_interior⟩
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (p0 x) ^ 2
  have hψ_smooth : ContDiff ℝ 2 ψ := contDiff_const.mul (p0.contDiff.pow 2)
  obtain ⟨u, hu_ae⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := U_K)
      (p := 2) 2 isOpen_univ hψ_smooth.contDiffOn (isCompact_closedInterior K)
      interior_subset (subset_univ _)
  have hrep_eq : Set.EqOn (h2TriangleRep K u) ψ K.closedInterior :=
    h2TriangleRep_eq_of_continuousOn K u hψ_smooth.continuous.continuousOn hu_ae.symm
  have hfd1 : ∀ x, fderiv ℝ ψ x = (x.ofLp 0) • p0 := fun x ↦ by
    have hd := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
    rw [show ψ = fun y ↦ (1 / 2 : ℝ) * (p0 y) ^ 2 from rfl, hd.fderiv]; ext v; simp [p0]; ring
  have hgrad_ψ : ∀ x, gradient ψ x = WithLp.toLp 2 ![x.ofLp 0, 0] := fun x ↦ by
    have hg := ((hψ_smooth.differentiable (by decide) x).hasFDerivAt).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient ψ x) =
        (x.ofLp 0) • p0 := hg.fderiv.symm.trans (hfd1 x)
    ext j; have hj := DFunLike.congr_fun hdual (EuclideanSpace.single j 1)
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply] at hj
    fin_cases j <;> simp [p0] at hj ⊢ <;> linarith
  have hhess_le : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ 1 := fun x ↦ by
    rw [← LinearIsometryEquiv.norm_map
        (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ),
      TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
      show fderiv ℝ ψ = fun y ↦ p0.smulRight p0 y by ext y v; simp [hfd1 y, p0],
      (p0.smulRight p0).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ContinuousLinearMap.smulRight_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
    simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0)
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0) (abs_nonneg _) (norm_nonneg _)
  let g_pi : EuclideanSpace ℝ (Fin 2) :=
    ∑ i : Fin 3, h2TriangleRep K u (K.points i) • affineGrad (barycentricCoord K i)
  have hg_pi_snd : g_pi.ofLp 1 = -(2 * ε)⁻¹ := by
    have hg_edge : ∀ j : Fin 3, ⟪g_pi, K.points j - K.points 0⟫ =
        ψ (K.points j) - ψ (K.points 0) := fun j ↦ by
      simp only [g_pi, sum_inner, real_inner_smul_left, inner_affineGrad_sub,
        barycentricCoord_apply_vertex]
      simp only [Fin.sum_univ_three, hrep_eq (K.point_mem_closedInterior 0),
        hrep_eq (K.point_mem_closedInterior 1), hrep_eq (K.point_mem_closedInterior 2)]
      fin_cases j <;> simp <;> ring
    have he1' : 2 * g_pi.ofLp 0 = 0 := by
      have h := hg_edge 1; simp [ψ, p0, K, PiLp.inner_apply, Fin.sum_univ_two] at h; linarith
    have he2' : g_pi.ofLp 0 + ε * g_pi.ofLp 1 = -(1 / 2) := by
      have h := hg_edge 2; simp [ψ, p0, K, PiLp.inner_apply, Fin.sum_univ_two] at h; linarith
    have hg0 : g_pi.ofLp 0 = 0 := by linarith
    rw [hg0, zero_add] at he2'; field_simp [hε.ne'] at he2' ⊢; linarith
  obtain ⟨hlhs_eq, hrhs_eq⟩ := h2_smooth_norms_eq K u hψ_smooth hu_ae g_pi
  have hlhs_ge : 1 / (4 * ε) ≤ ∫ x in K.closedInterior, ‖gradient ψ x - g_pi‖ ^ 2 := by
    have hcg : Continuous (gradient ψ) := by
      rw [funext hgrad_ψ]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    have hpt : ∀ x, (1 / (4 * ε ^ 2) : ℝ) ≤ ‖gradient ψ x - g_pi‖ ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, hgrad_ψ x]
      simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, hg_pi_snd, zero_sub, neg_neg]
      have hsq : (2 * ε)⁻¹ ^ 2 = 1 / (4 * ε ^ 2) := by field_simp [hε.ne']; ring
      linarith [sq_nonneg (x.ofLp 0 - g_pi.ofLp 0)]
    have hi_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / (4 * ε ^ 2) : ℝ))
        K.closedInterior volume :=
      integrableOn_const (hs := (isCompact_closedInterior K).measure_lt_top.ne)
    have hi_g : IntegrableOn (fun x ↦ ‖gradient ψ x - g_pi‖ ^ 2) K.closedInterior volume :=
      (((hcg.sub continuous_const).norm.pow 2).continuousOn).integrableOn_compact
        (isCompact_closedInterior K)
    have hmono := setIntegral_mono_on hi_c hi_g (isClosed_closedInterior K).measurableSet
      fun x _ ↦ hpt x
    have hconst_int : ∫ _x in K.closedInterior, (1 / (4 * ε ^ 2) : ℝ) = 1 / (4 * ε) := by
      rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / (4 * ε ^ 2) : ℝ)) =
          fun _ ↦ (1 / (4 * ε ^ 2)) * (1 : ℝ) by ext; ring,
        integral_const_mul, volume_closedInterior_capTriangle2D hε]; field_simp [hε.ne']
    rwa [hconst_int] at hmono
  have hrhs_le : (C * diam K.closedInterior * ‖TauCeti.Wkp.iteratedGradient 1 u‖) ^ 2 ≤
      4 * (|C| + 1) ^ 2 * ε := by
    have hit_sq : ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 ≤ ε := by
      rw [hrhs_eq, ← volume_closedInterior_capTriangle2D hε]
      exact setIntegral_mono_on
        ((((hψ_smooth.continuous_iteratedFDeriv (by norm_num)).norm.pow 2).continuousOn)
          |>.integrableOn_compact (isCompact_closedInterior K))
        (integrableOn_const (hs := (isCompact_closedInterior K).measure_lt_top.ne))
        (isClosed_closedInterior K).measurableSet fun x _ ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hhess_le x) 2).trans_eq (one_pow 2)
    have hC_sq : C ^ 2 ≤ (|C| + 1) ^ 2 :=
      sq_abs C ▸ pow_le_pow_left₀ (abs_nonneg C) (by linarith) 2
    rw [diam_closedInterior_capTriangle2D hε hε1, show (C * 2 *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖) ^ 2 = C ^ 2 * 4 *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 by ring]
    nlinarith [sq_nonneg ‖TauCeti.Wkp.iteratedGradient 1 u‖]
  have hmain := hC K u; rw [hlhs_eq] at hmain
  have hineq : 1 / (4 * ε) ≤ 4 * (|C| + 1) ^ 2 * ε := hlhs_ge.trans (hmain.trans hrhs_le)
  have hmul : 1 ≤ 16 * (|C| + 1) ^ 2 * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ 4 * ε)
    have h2 : 4 * ε * (1 / (4 * ε)) = 1 := by field_simp [hε.ne']
    linarith
  have hne : |C| + 1 ≠ 0 := by positivity
  have hε_sq : ε ^ 2 ≤ 1 / (64 * (|C| + 1) ^ 2) :=
    (pow_le_pow_left₀ hε.le (min_le_right _ _) 2).trans_eq (by field_simp [hne]; ring)
  have hlt : 16 * (|C| + 1) ^ 2 * ε ^ 2 ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hε_sq (by positivity)).trans_eq (by field_simp [hne]; ring)
  linarith

end NonVacuityAndSharpness

end FiniteElement

end
