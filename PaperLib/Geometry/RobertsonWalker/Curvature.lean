module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.RobertsonWalker.EinsteinTensor
public import PaperLib.Geometry.RobertsonWalker.Spacetime

import Mathlib.LinearAlgebra.Basis.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Derivation
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Generalized Robertson–Walker Curvature: Unit Time Field, Riemann Blocks, and Ricci Tensor

O'Neill's warped-product curvature calculus on generalized Robertson–Walker (GRW) spacetimes
$U \times_f F$ with metric $\bar{g} = -\pi_U^*(dt^2) + f(t)^2 \pi_F^*(g_F)$: unit timelike field
properties, all four $(1, 3)$ Riemann curvature blocks, and the full Ricci tensor formula,
reusing the vertical Levi-Civita connection and scalar curvature formulas from
`PaperLib.Geometry.RobertsonWalker.EinsteinTensor`.

## References

- B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 7 (Propositions 35 and 42,
  Corollary 43).
* Soumendu Roy, Santu Dey, Arindam Bhattacharyya, *Geometrical structure in a perfect fluid
  spacetime with conformal Ricci-Yamabe soliton*, arXiv:2105.11142 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace RobertsonWalker

/-! ### 1. Basis Helpers and Unit Time Gradient Identity -/

section SmoothLeviCivita

private lemma isManifold_minSmoothness_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I (minSmoothness ℝ 2) M := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)

private def openRealUnitBasis (U : Opens ℝ) (t : U) :
    Module.Basis Unit ℝ (TangentSpace 𝓘(ℝ, ℝ) t) :=
  (Module.Basis.singleton Unit ℝ).map (((NormedSpace.fromTangentSpace t.val).symm.trans
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).symm).toLinearEquiv)

private lemma openRealUnitBasis_apply (U : Opens ℝ) (t : U) :
    openRealUnitBasis U t () = openRealUnitField U t :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).injective <|
    (NormedSpace.fromTangentSpace t.val).injective <| by
      rw [fromTangentSpace_openRealUnitField]
      simp only [openRealUnitBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply]

private lemma openRealUnitBasis_repr (U : Opens ℝ) (t : U) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    (openRealUnitBasis U t).repr v () =
      NormedSpace.fromTangentSpace t.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t v) := by
  simp [openRealUnitBasis]

end SmoothLeviCivita

section UnitTimeGradient

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

private abbrev vlift (U : Opens ℝ) (W : Π y : F, TangentSpace JF y) :
    Π p : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) p :=
  prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W

private lemma vlift_eq_symm (U : Opens ℝ) (W : Π y : F, TangentSpace JF y) (p : U × F) :
    (tangentSpaceProdEquiv p).symm (0, W p.2) = vlift (JF := JF) U W p :=
  (tangentSpaceProdEquiv p).injective (by
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; rfl)

private lemma grwTangent_decomp (U : Opens ℝ) (p : U × F) (w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    w = NormedSpace.fromTangentSpace p.1.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1) •
        grwUnitTimeField (JF := JF) U F p +
      (tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p w).2) :=
  (tangentSpaceProdEquiv p).injective (by
    rw [map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
      ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext
      (by rw [Prod.fst_add, Prod.smul_fst, add_zero]; exact eq_smul_openRealUnitField U p.1 _)
      (by rw [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]))

private lemma mdifferentiableAt_timeDeriv_div (U : Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) (p : U × F) :
    MDiffAt (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) p :=
  ((((contMDiff_timeDeriv hf).comp contMDiff_fst).div₀ (hf.comp contMDiff_fst)
    fun q ↦ (hf_pos q.1).ne') p).mdifferentiableAt (by simp)

private lemma mvfderiv_timeDeriv_div (U : Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) (p : U × F) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) p
        (grwUnitTimeField (JF := JF) U F p) =
      timeDeriv U (timeDeriv U f) p.1 / f p.1 - (timeDeriv U f p.1 / f p.1) ^ 2 := by
  let κ₁ : U → ℝ := fun t ↦ timeDeriv U f t / f t
  have hκ₁ : MDiffAt κ₁ p.1 :=
    (((contMDiff_timeDeriv hf).div₀ hf fun t ↦ (hf_pos t).ne') p.1).mdifferentiableAt (by simp)
  rw [show (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) = κ₁ ∘ Prod.fst from rfl,
    grwUnitTimeField_def, TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, ← timeDeriv_def]
  have hprod := congr_arg (fun φ ↦ φ (openRealUnitField U p.1))
    (mvfderiv_mul (I := 𝓘(ℝ, ℝ)) hκ₁ ((hf p.1).mdifferentiableAt (by simp)))
  rw [show κ₁ * f = timeDeriv U f from funext fun t ↦ div_mul_cancel₀ _ (hf_pos t).ne'] at hprod
  simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ← timeDeriv_def] at hprod
  have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
  have hdiv := congr_arg (· / f p.1)
    (show timeDeriv U κ₁ p.1 * f p.1 =
      timeDeriv U (timeDeriv U f) p.1 - κ₁ p.1 * timeDeriv U f p.1 by linarith)
  simp only [mul_div_cancel_right₀ _ hf0, κ₁] at hdiv; rw [hdiv]; field_simp [hf0]

variable [IsManifold JF ∞ F]

/-- Metric dual of the unit timelike field $\partial_t$:
$\bar{g}(\partial_t, u) = d(-t \circ \pi_1)(u)$, equivalently
$\partial_t = \mathrm{grad}_{\bar{g}}(-t \circ \pi_1)$. -/
theorem grwWarpedMetric_grwUnitTimeField_eq_mvfderiv_negTime
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    grwWarpedMetric U f hf hf_pos gF p (grwUnitTimeField (JF := JF) U F p) u =
      mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ -q.1.val) p u := by
  have hcomp : mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ -q.1.val) p u =
      mvfderiv 𝓘(ℝ, ℝ) (fun t : U ↦ -t.val) p.1 (tangentSpaceProdEquiv p u).1 :=
    (TauCeti.mvfderiv_comp_fst_apply (I := 𝓘(ℝ, ℝ)) (J := JF) (fun t : U ↦ -t.val) p u).trans
      (by rw [tangentSpaceProdEquiv_apply])
  have hneg_td : timeDeriv U (fun t : U ↦ -t.val) p.1 = -1 := by
    have htd : timeDeriv U (Subtype.val : U → ℝ) p.1 = 1 := by
      simpa [Function.id_comp] using
        timeDeriv_comp_subtypeVal U (h := _root_.id) (t := p.1) differentiableAt_id
    rw [timeDeriv_def, show (fun t : U ↦ -t.val) = -(Subtype.val : U → ℝ) from rfl,
      mvfderiv_neg, neg_apply, ← timeDeriv_def, htd]
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField, hcomp, mvfderiv_openReal_eq_mul_timeDeriv, hneg_td]; simp

private lemma gF_inner_comm (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (y : F) (v w : TangentSpace JF y) : gF.inner y v w = gF.inner y w v := by
  simpa only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
    gF.toNondegenerateMetric.apply_comm y v w

private lemma contMDiff_vlift (U : Opens ℝ) {W : Π y : F, TangentSpace JF y}
    (hW : CMDiff ∞ (T% W)) : CMDiff ∞ (T% (vlift (JF := JF) U W)) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hW

private lemma grwWarpedMetric_horiz_vert (U : Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (v₂ : TangentSpace JF p.2) :
    grwWarpedMetric U f hf hf_pos gF p (grwUnitTimeField (JF := JF) U F p)
      ((tangentSpaceProdEquiv p).symm (0, v₂)) = 0 := by
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
    ContinuousLinearEquiv.apply_symm_apply, map_zero, map_zero, map_zero]; simp

end UnitTimeGradient

/-! ### 2. O'Neill Vertical Levi-Civita Connection, Divergence, and Torse-Forming Property -/

section VerticalConnection

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

private def fiberBasis (y : F) : Module.Basis (Fin (Module.finrank ℝ EF)) ℝ (TangentSpace JF y) :=
  (Module.finBasis ℝ EF).map (LinearEquiv.refl ℝ EF)

private def grwProdBasis (U : Opens ℝ) (p : U × F) :
    Module.Basis (Unit ⊕ Fin (Module.finrank ℝ EF)) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :=
  ((openRealUnitBasis U p.1).prod (fiberBasis (JF := JF) p.2)).map
    (tangentSpaceProdEquiv p).symm.toLinearEquiv

private lemma grwProdBasis_inl (U : Opens ℝ) (p : U × F) :
    grwProdBasis (JF := JF) U p (Sum.inl ()) = grwUnitTimeField (JF := JF) U F p :=
  (tangentSpaceProdEquiv p).injective (by
    rw [grwProdBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, openRealUnitBasis_apply,
      tangentSpaceProdEquiv_grwUnitTimeField])

private lemma grwProdBasis_inr (U : Opens ℝ) (p : U × F) (i : Fin (Module.finrank ℝ EF)) :
    grwProdBasis (JF := JF) U p (Sum.inr i) =
      (tangentSpaceProdEquiv p).symm (0, fiberBasis (JF := JF) p.2 i) := by
  rw [grwProdBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]

private lemma grwProdBasis_repr_inl (U : Opens ℝ) (p : U × F)
    (w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwProdBasis (JF := JF) U p).repr w (Sum.inl ()) =
      NormedSpace.fromTangentSpace p.1.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1) := by
  rw [grwProdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply]
  change ((openRealUnitBasis U p.1).prod (fiberBasis (JF := JF) p.2)).repr
    (tangentSpaceProdEquiv p w) (Sum.inl ()) = _
  rw [Module.Basis.prod_repr_inl, openRealUnitBasis_repr]

private lemma grwProdBasis_repr_inr (U : Opens ℝ) (p : U × F)
    (w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) (i : Fin (Module.finrank ℝ EF)) :
    (grwProdBasis (JF := JF) U p).repr w (Sum.inr i) =
      (fiberBasis (JF := JF) p.2).repr (tangentSpaceProdEquiv p w).2 i := by
  rw [grwProdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply]
  change ((openRealUnitBasis U p.1).prod (fiberBasis (JF := JF) p.2)).repr
    (tangentSpaceProdEquiv p w) (Sum.inr i) = _
  rw [Module.Basis.prod_repr_inr]

variable [IsManifold JF ∞ F]

private lemma mlieBracket_vlift_vlift (U : Opens ℝ) {X₂ Y₂ : Π y : F, TangentSpace JF y}
    {p : U × F} (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2) :
    mlieBracket (𝓘(ℝ, ℝ).prod JF) (vlift (JF := JF) U X₂) (vlift (JF := JF) U Y₂) p =
      vlift (JF := JF) U (mlieBracket JF X₂ Y₂) p := by
  have := isManifold_minSmoothness_two (I := 𝓘(ℝ, ℝ)) (M := U)
  have := isManifold_minSmoothness_two (I := JF) (M := F)
  have h0₁ : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) p.1).mdifferentiableAt one_ne_zero
  rw [mlieBracket_prodVectorField h0₁ h0₁ hX₂ hY₂]
  exact (tangentSpaceProdEquiv p).injective (by
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]; simp)

private lemma mlieBracket_vlift_grwUnitTimeField (U : Opens ℝ)
    {X₂ : Π y : F, TangentSpace JF y} {p : U × F} (hX₂ : MDiffAt (T% X₂) p.2) :
    mlieBracket (𝓘(ℝ, ℝ).prod JF) (vlift (JF := JF) U X₂) (grwUnitTimeField (JF := JF) U F) p =
      0 := by
  have := isManifold_minSmoothness_two (I := 𝓘(ℝ, ℝ)) (M := U)
  have := isManifold_minSmoothness_two (I := JF) (M := F)
  rw [mlieBracket_swap, Pi.neg_apply, grwUnitTimeField_def]
  exact neg_eq_zero.mpr (mlieBracket_prodVectorField_horizontal_vertical
    ((contMDiff_openRealUnitField U p.1).mdifferentiableAt (by simp)) hX₂)

variable (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

private lemma leviCivitaConnection_grwWarpedMetric_vertical_mvfderiv
    {Y₂ : Π y : F, TangentSpace JF y}
    {p : U × F} (hY₂ : MDiffAt (T% Y₂) p.2) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
          (prodVectorField (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t) Y₂) p u) =
      ((f p.1 * timeDeriv U f p.1 *
          gF.inner p.2 (tangentSpaceProdEquiv p u).2 (Y₂ p.2)) • openRealUnitField U p.1,
        (mvfderiv 𝓘(ℝ, ℝ) f p.1 (tangentSpaceProdEquiv p u).1 / f p.1) • Y₂ p.2 +
          gF.toNondegenerateMetric.leviCivitaConnection Y₂ p.2
            (tangentSpaceProdEquiv p u).2) := by
  rw [leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF hY₂ u]
  refine Prod.ext rfl ?_
  dsimp only
  rw [add_comm, mvfderiv_openReal_eq_mul_timeDeriv, smul_smul, mul_div_assoc,
    mul_comm (timeDeriv U f p.1 / f p.1)]

/-- Divergence of the unit timelike field $\partial_t$ on $U \times_f F$:
$$\mathrm{div}_{\bar{g}}(\partial_t) = m\,\frac{f'(t)}{f(t)}, \qquad m = \dim F.$$ -/
theorem divVec_grwUnitTimeField (p : U × F) :
    divVec (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) p =
      (Module.finrank ℝ EF : ℝ) * (timeDeriv U f p.1 / f p.1) := by
  rw [divVec_def, LinearMap.trace_eq_matrix_trace ℝ (grwProdBasis (JF := JF) U p),
    Matrix.trace, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    PUnit.default_eq_unit, grwProdBasis_inr, grwProdBasis_repr_inl, grwProdBasis_repr_inr,
    leviCivitaConnection_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply, map_zero,
    zero_add, map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- If $f' = f$ everywhere on $U$, then the unit timelike field $\partial_t$ satisfies the
torse-forming equation $\nabla_u \partial_t = u + \bar{g}(u, \partial_t)\,\partial_t$. -/
theorem grwUnitTimeField_torseForming_of_timeDeriv_eq (hf' : ∀ t : U, timeDeriv U f t = f t)
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) p u =
      u + grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) •
        grwUnitTimeField (JF := JF) U F p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [leviCivitaConnection_grwUnitTimeField, hf' p.1, div_self (hf_pos p.1).ne', one_smul,
    map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField, grwWarpedMetric_apply,
    tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField]
  simp only [mul_one, map_zero, mul_zero, add_zero, Prod.smul_mk, smul_zero]
  refine Prod.ext ?_ (by rw [Prod.snd_add]; exact (add_zero _).symm)
  change (0 : TangentSpace 𝓘(ℝ, ℝ) p.1) = (tangentSpaceProdEquiv p u).1 +
    -(NormedSpace.fromTangentSpace p.1.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)) •
      openRealUnitField U p.1
  rw [neg_smul, ← eq_smul_openRealUnitField U p.1 (tangentSpaceProdEquiv p u).1, add_neg_cancel]

/-- Characterization of the torse-forming equation
$\nabla_u \partial_t = u + \bar{g}(u, \partial_t)\,\partial_t$ on a nonempty GRW spacetime with
positive-dimensional fiber: it holds if and only if $f' = f$ on $U$. -/
theorem grwUnitTimeField_torseForming_iff [Nonempty F] (hdim : 0 < Module.finrank ℝ EF) :
    (∀ (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p),
      (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) p u =
      u + grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) •
        grwUnitTimeField (JF := JF) U F p) ↔
      ∀ t : U, timeDeriv U f t = f t := by
  refine ⟨fun h t ↦ ?_, grwUnitTimeField_torseForming_of_timeDeriv_eq U f hf hf_pos gF⟩
  obtain ⟨y⟩ := ‹Nonempty F›
  have : Nontrivial (TangentSpace JF y) :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank ℝ (TangentSpace JF y) from hdim)
  obtain ⟨v₂, hv₂⟩ := exists_ne (0 : TangentSpace JF y)
  have hu := congr_arg (fun w ↦ (tangentSpaceProdEquiv (t, y) w).2)
    (h (t, y) ((tangentSpaceProdEquiv (t, y)).symm (0, v₂)))
  rw [leviCivitaConnection_grwUnitTimeField, map_add, map_smul,
    tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply] at hu
  simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero] at hu
  exact (div_eq_one_iff_eq (hf_pos t).ne').mp
    (smul_left_injective ℝ hv₂ (by simpa [one_smul] using hu))

private lemma leviCivitaConnection_grwUnitTimeField_self :
    (fun q : U × F ↦ (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) q (grwUnitTimeField (JF := JF) U F q)) = 0 :=
  funext fun q ↦ (tangentSpaceProdEquiv q).injective (by
    rw [leviCivitaConnection_grwUnitTimeField, tangentSpaceProdEquiv_grwUnitTimeField,
      Pi.zero_apply, map_zero]; exact Prod.ext rfl (by simp))

private lemma leviCivitaConnection_grwUnitTimeField_vlift (W : Π y : F, TangentSpace JF y) :
    (fun q : U × F ↦ (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) q (vlift (JF := JF) U W q)) =
      (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) • vlift (JF := JF) U W :=
  funext fun q ↦ (tangentSpaceProdEquiv q).injective (by
    rw [leviCivitaConnection_grwUnitTimeField, Pi.smul_apply', map_smul,
      tangentSpaceProdEquiv_prodVectorField]; exact Prod.ext (smul_zero _).symm rfl)

private lemma leviCivitaConnection_vlift_grwUnitTimeField {W : Π y : F, TangentSpace JF y}
    {q : U × F} (hW : MDiffAt (T% W) q.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection (vlift (JF := JF) U W) q
        (grwUnitTimeField (JF := JF) U F q) =
      (timeDeriv U f q.1 / f q.1) • vlift (JF := JF) U W q :=
  (tangentSpaceProdEquiv q).injective (by
    rw [leviCivitaConnection_grwWarpedMetric_vertical_mvfderiv U f hf hf_pos gF hW,
      tangentSpaceProdEquiv_grwUnitTimeField, map_smul, tangentSpaceProdEquiv_prodVectorField,
      timeDeriv_def]; simp)

private lemma leviCivitaConnection_vlift_vlift {Y₂ Z₂ : Π y : F, TangentSpace JF y}
    {q : U × F} (hZ₂ : MDiffAt (T% Z₂) q.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection (vlift (JF := JF) U Z₂) q
        (vlift (JF := JF) U Y₂ q) =
      (f q.1 * timeDeriv U f q.1 * gF.inner q.2 (Y₂ q.2) (Z₂ q.2)) •
          grwUnitTimeField (JF := JF) U F q +
        vlift (JF := JF) U
          (fun y ↦ gF.toNondegenerateMetric.leviCivitaConnection Z₂ y (Y₂ y)) q :=
  (tangentSpaceProdEquiv q).injective (by
    rw [leviCivitaConnection_grwWarpedMetric_vertical_mvfderiv U f hf hf_pos gF hZ₂,
      tangentSpaceProdEquiv_prodVectorField, map_add, map_smul,
      tangentSpaceProdEquiv_grwUnitTimeField, tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext (by simp) ?_
    change (mvfderiv 𝓘(ℝ, ℝ) f q.1 0 / f q.1) • Z₂ q.2 + _ =
      (f q.1 * timeDeriv U f q.1 * gF.inner q.2 (Y₂ q.2) (Z₂ q.2)) • (0 : TangentSpace JF q.2) + _
    rw [map_zero, zero_div, zero_smul, smul_zero])

end VerticalConnection

/-! ### 3. Full O'Neill Riemann Curvature Blocks on GRW Spacetimes -/

section CurvatureBlocks

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
  (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

/-- **GRW mixed curvature block** $R((0, x_2), \partial_t)\,\partial_t = (0, -(f''/f)\,x_2)$. -/
theorem curvatureTensor_grwWarpedMetric_vert_horiz_horiz
    (p : U × F) (x₂ : TangentSpace JF p.2) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, x₂))
          (grwUnitTimeField (JF := JF) U F p)
          (grwUnitTimeField (JF := JF) U F p)) =
      (0, -(timeDeriv U (timeDeriv U f) p.1 / f p.1) • x₂) := by
  obtain ⟨X₂, hX₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ x₂
  let gw := grwWarpedMetric U f hf hf_pos gF
  have hX := contMDiff_vlift U hX₂
  have hdt := contMDiff_grwUnitTimeField (JF := JF) (F := F) U
  rw [vlift_eq_symm U X₂ p, gw.leviCivitaConnection.curvatureTensor_apply p hX hdt hdt,
    curvatureOperator_apply,
    mlieBracket_vlift_grwUnitTimeField U ((hX₂ p.2).mdifferentiableAt (by simp)),
    map_zero, sub_zero, leviCivitaConnection_grwUnitTimeField_self U f hf hf_pos gF,
    gw.leviCivitaConnection.isCovariantDerivativeOnUniv.zero, zero_apply, zero_sub,
    leviCivitaConnection_grwUnitTimeField_vlift U f hf hf_pos gF X₂,
    gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz ((hX p).mdifferentiableAt (by simp))
      (mdifferentiableAt_timeDeriv_div (JF := JF) U f hf hf_pos p) trivial]
  simp only [gw, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    leviCivitaConnection_vlift_grwUnitTimeField U f hf hf_pos gF
      ((hX₂ p.2).mdifferentiableAt (by simp)), mvfderiv_timeDeriv_div U f hf hf_pos p]
  rw [← mul_smul, ← add_smul, ← neg_smul, map_smul, tangentSpaceProdEquiv_prodVectorField,
    Prod.smul_mk, Pi.zero_apply, smul_zero]
  refine Prod.ext rfl ?_; congr 1; ring

/-- **GRW mixed curvature vanishing**: $R((0, x_2), (0, y_2))\,\partial_t = 0$. -/
theorem curvatureTensor_grwWarpedMetric_vert_vert_horiz
    (p : U × F) (x₂ y₂ : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
      ((tangentSpaceProdEquiv p).symm (0, x₂))
      ((tangentSpaceProdEquiv p).symm (0, y₂))
      (grwUnitTimeField (JF := JF) U F p) = 0 := by
  obtain ⟨X₂, hX₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ x₂
  obtain ⟨Y₂, hY₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ y₂
  let gw := grwWarpedMetric U f hf hf_pos gF
  have hX := contMDiff_vlift U hX₂; have hY := contMDiff_vlift U hY₂
  have hdt := contMDiff_grwUnitTimeField (JF := JF) (F := F) U
  have hκ_diff := mdifferentiableAt_timeDeriv_div (JF := JF) U f hf hf_pos p
  have hκ_vert (W : Π y : F, TangentSpace JF y) :
      mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) p
        (vlift (JF := JF) U W p) = 0 := by
    rw [show (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) = (fun t : U ↦ timeDeriv U f t / f t) ∘
      Prod.fst from rfl, TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, Pi.zero_apply,
      map_zero]
  rw [vlift_eq_symm U X₂ p, vlift_eq_symm U Y₂ p,
    gw.leviCivitaConnection.curvatureTensor_apply p hX hY hdt, curvatureOperator_apply,
    leviCivitaConnection_grwUnitTimeField_vlift U f hf hf_pos gF Y₂,
    leviCivitaConnection_grwUnitTimeField_vlift U f hf hf_pos gF X₂,
    gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hY p).mdifferentiableAt (by simp)) hκ_diff trivial,
    gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hX p).mdifferentiableAt (by simp)) hκ_diff trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hκ_vert, zero_smul,
    add_zero]
  have : IsManifold (𝓘(ℝ, ℝ).prod JF) 2 (U × F) := IsManifold.of_le (n := ∞) (by simp)
  have htf := (gw.leviCivitaConnection.torsion_eq_zero_iff.mp
    gw.isLeviCivitaConnection_leviCivitaConnection.torsion)
    ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))
  rw [← smul_sub, htf, mlieBracket_vlift_vlift U ((hX₂ p.2).mdifferentiableAt (by simp))
      ((hY₂ p.2).mdifferentiableAt (by simp)),
    congr_fun (leviCivitaConnection_grwUnitTimeField_vlift U f hf hf_pos gF
      (mlieBracket JF X₂ Y₂)) p, Pi.smul_apply', sub_self]

/-- **GRW mixed curvature block**
$R(\partial_t, (0, y_2))(0, z_2) = (f(t) f''(t)\,g_F(y_2, z_2)\,\partial_t, 0)$. -/
theorem curvatureTensor_grwWarpedMetric_horiz_vert_vert
    (p : U × F) (y₂ z₂ : TangentSpace JF p.2) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          (grwUnitTimeField (JF := JF) U F p)
          ((tangentSpaceProdEquiv p).symm (0, y₂))
          ((tangentSpaceProdEquiv p).symm (0, z₂))) =
      ((f p.1 * timeDeriv U (timeDeriv U f) p.1 * gF.inner p.2 y₂ z₂) •
        openRealUnitField U p.1, 0) := by
  let gw := grwWarpedMetric U f hf hf_pos gF
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  let c := f p.1 * timeDeriv U (timeDeriv U f) p.1 * gF.inner p.2 y₂ z₂
  let lhs := gw.leviCivitaConnection.curvatureTensor p (grwUnitTimeField (JF := JF) U F p)
    (e.symm (0, y₂)) (e.symm (0, z₂))
  let rhs := e.symm (c • openRealUnitField U p.1, 0)
  have hLC := gw.isLeviCivitaConnection_leviCivitaConnection
  have heq : lhs = rhs := by
    apply sub_eq_zero.mp; apply (gw.nondegenerate p).1; intro v
    change gw p (lhs - rhs) v = 0
    rw [map_sub, sub_apply, sub_eq_zero, grwTangent_decomp U p v,
      map_add, map_add, map_smul, map_smul]
    congr 1
    · congr 1
      rw [show gw p lhs (grwUnitTimeField (JF := JF) U F p) = _ from
          hLC.apply_curvatureTensor_eq_neg p (grwUnitTimeField (JF := JF) U F p)
            (e.symm (0, y₂)) (e.symm (0, z₂)) (grwUnitTimeField (JF := JF) U F p),
        gw.leviCivitaConnection.curvatureTensor_antisymm p _ (e.symm (0, y₂)),
        LinearMap.neg_apply, map_neg, neg_neg, grwWarpedMetric_apply, grwWarpedMetric_apply,
        curvatureTensor_grwWarpedMetric_vert_horiz_horiz U f hf hf_pos gF p y₂,
        e.apply_symm_apply, e.apply_symm_apply, tangentSpaceProdEquiv_grwUnitTimeField]
      simp only [map_zero, neg_zero, zero_add, map_smul, smul_eq_mul, mul_zero, add_zero,
        fromTangentSpace_openRealUnitField, mul_one, gF_inner_comm gF p.2 z₂ y₂]
      have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'; dsimp only [c]; field_simp [hf0]
    · have hrhs : rhs = c • grwUnitTimeField (JF := JF) U F p := e.injective (by
        rw [e.apply_symm_apply, map_smul, tangentSpaceProdEquiv_grwUnitTimeField, Prod.smul_mk,
          smul_zero])
      rw [show gw p lhs (e.symm (0, (e v).2)) = _ from
          hLC.apply_curvatureTensor_swap_pairs p (grwUnitTimeField (JF := JF) U F p)
            (e.symm (0, y₂)) (e.symm (0, z₂)) (e.symm (0, (e v).2)),
        curvatureTensor_grwWarpedMetric_vert_vert_horiz U f hf hf_pos gF p z₂ (e v).2,
        map_zero, zero_apply, hrhs, map_smul, smul_apply,
        grwWarpedMetric_horiz_vert U f hf hf_pos gF p (e v).2, smul_zero]
  rw [show _ = e lhs from rfl, heq, e.apply_symm_apply]

/-- **O'Neill Gauss equation** for vertical vectors on a GRW spacetime $U \times_f F$:
$$R((0, x_2), (0, y_2))(0, z_2) =
  \bigl(0,\; R^F(x_2, y_2)z_2 + (f'(t))^2 (g_F(y_2, z_2) x_2 - g_F(x_2, z_2) y_2)\bigr).$$ -/
theorem curvatureTensor_grwWarpedMetric_vert_vert_vert
    (p : U × F) (x₂ y₂ z₂ : TangentSpace JF p.2) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, x₂))
          ((tangentSpaceProdEquiv p).symm (0, y₂))
          ((tangentSpaceProdEquiv p).symm (0, z₂))) =
      (0, gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 x₂ y₂ z₂ +
        (timeDeriv U f p.1) ^ 2 • (gF.inner p.2 y₂ z₂ • x₂ - gF.inner p.2 x₂ z₂ • y₂)) := by
  let gw := grwWarpedMetric U f hf hf_pos gF
  let g₂ := gF.toNondegenerateMetric
  refine Prod.ext ?_ ?_
  · have hpair : gw p (gw.leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, x₂)) ((tangentSpaceProdEquiv p).symm (0, y₂))
        ((tangentSpaceProdEquiv p).symm (0, z₂))) (grwUnitTimeField (JF := JF) U F p) = 0 := by
      rw [gw.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg,
        curvatureTensor_grwWarpedMetric_vert_vert_horiz U f hf hf_pos gF p x₂ y₂,
        map_zero, neg_zero]
    rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
      fromTangentSpace_openRealUnitField] at hpair
    simp only [mul_one, map_zero, mul_zero, add_zero, neg_eq_zero] at hpair
    exact (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1).injective
      ((NormedSpace.fromTangentSpace p.1.val).injective (by rw [map_zero, map_zero]; exact hpair))
  · obtain ⟨X₂, hX₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ x₂
    obtain ⟨Y₂, hY₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ y₂
    obtain ⟨Z₂, hZ₂, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ z₂
    have hdt := contMDiff_grwUnitTimeField (JF := JF) (F := F) U
    rw [vlift_eq_symm U X₂ p, vlift_eq_symm U Y₂ p, vlift_eq_symm U Z₂ p,
      gw.leviCivitaConnection.curvatureTensor_apply p
        (contMDiff_vlift U hX₂) (contMDiff_vlift U hY₂) (contMDiff_vlift U hZ₂),
      g₂.leviCivitaConnection.curvatureTensor_apply p.2 hX₂ hY₂ hZ₂,
      curvatureOperator_apply, curvatureOperator_apply]
    have hstep (A₂ B₂ : Π y : F, TangentSpace JF y) (hA₂ : CMDiff ∞ (T% A₂))
        (hB₂ : CMDiff ∞ (T% B₂)) :
        (tangentSpaceProdEquiv p (gw.leviCivitaConnection
          (fun q ↦ gw.leviCivitaConnection (vlift (JF := JF) U Z₂) q (vlift (JF := JF) U B₂ q))
          p (vlift (JF := JF) U A₂ p))).2 =
        (timeDeriv U f p.1) ^ 2 • (gF.inner p.2 (B₂ p.2) (Z₂ p.2) • A₂ p.2) +
          g₂.leviCivitaConnection (fun y ↦ g₂.leviCivitaConnection Z₂ y (B₂ y)) p.2 (A₂ p.2) := by
      let α : U × F → ℝ := fun q ↦ f q.1 * timeDeriv U f q.1 * gF.inner q.2 (B₂ q.2) (Z₂ q.2)
      let W : Π y : F, TangentSpace JF y := fun y ↦ g₂.leviCivitaConnection Z₂ y (B₂ y)
      have hα_smooth : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ α := by
        have hi : (fun y ↦ gF.inner y (B₂ y) (Z₂ y)) = fun y ↦ g₂ y (B₂ y) (Z₂ y) :=
          funext fun y ↦ (gF.toNondegenerateMetric_apply y _ _).symm
        exact ((hf.comp contMDiff_fst).mul ((contMDiff_timeDeriv hf).comp contMDiff_fst)).mul
          ((hi ▸ contMDiff_metric_apply g₂ hB₂ hZ₂).comp contMDiff_snd)
      have hW_smooth : CMDiff ∞ (T% W) := g₂.leviCivitaConnection.contMDiff_apply hB₂ hZ₂
      rw [show (fun q ↦ gw.leviCivitaConnection (vlift (JF := JF) U Z₂) q
              (vlift (JF := JF) U B₂ q)) = α • grwUnitTimeField (JF := JF) U F +
              vlift (JF := JF) U W from funext fun q ↦ leviCivitaConnection_vlift_vlift U f hf
                hf_pos gF ((hZ₂ q.2).mdifferentiableAt (by simp)),
        gw.leviCivitaConnection.isCovariantDerivativeOnUniv.add
          ((hα_smooth.smul_section hdt p).mdifferentiableAt (by simp))
          ((contMDiff_vlift U hW_smooth p).mdifferentiableAt (by simp)) trivial,
        gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
          ((hdt p).mdifferentiableAt (by simp)) ((hα_smooth p).mdifferentiableAt (by simp)) trivial]
      simp only [gw, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
        Prod.snd_add, Prod.smul_snd, tangentSpaceProdEquiv_grwUnitTimeField, smul_zero, add_zero,
        leviCivitaConnection_grwUnitTimeField,
        leviCivitaConnection_grwWarpedMetric_vertical_mvfderiv U f hf hf_pos gF
          ((hW_smooth p.2).mdifferentiableAt (by simp)),
        tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply]
      rw [show (mvfderiv 𝓘(ℝ, ℝ) f p.1 0 / f p.1) • W p.2 = 0 by
        rw [map_zero, zero_div, zero_smul], zero_add]
      congr 1; dsimp only [α]; rw [smul_smul, smul_smul]; congr 1
      have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'; field_simp [hf0]
    have hbr_term : (tangentSpaceProdEquiv p (gw.leviCivitaConnection (vlift (JF := JF) U Z₂) p
          (mlieBracket (𝓘(ℝ, ℝ).prod JF) (vlift (JF := JF) U X₂) (vlift (JF := JF) U Y₂) p))).2 =
        g₂.leviCivitaConnection Z₂ p.2 (mlieBracket JF X₂ Y₂ p.2) := by
      rw [mlieBracket_vlift_vlift U ((hX₂ p.2).mdifferentiableAt (by simp))
            ((hY₂ p.2).mdifferentiableAt (by simp)),
        leviCivitaConnection_grwWarpedMetric_vertical_mvfderiv U f hf hf_pos gF
          ((hZ₂ p.2).mdifferentiableAt (by simp)), tangentSpaceProdEquiv_prodVectorField]
      change (mvfderiv 𝓘(ℝ, ℝ) f p.1 0 / f p.1) • Z₂ p.2 + _ = _
      rw [map_zero, zero_div, zero_smul, zero_add]
    simp only [map_sub, Prod.snd_sub, hstep X₂ Y₂ hX₂ hY₂, hstep Y₂ X₂ hY₂ hX₂, hbr_term, smul_sub]
    abel

/-! ### 4. Full GRW Ricci Tensor and Scalar Curvature Formulas -/

private lemma ricciTensor_grw_eq_sum (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p u v =
      NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
        (tangentSpaceProdEquiv p
          ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
            (grwUnitTimeField (JF := JF) U F p) u v)).1) +
      ∑ i, (fiberBasis (JF := JF) p.2).repr (tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, fiberBasis (JF := JF) p.2 i)) u v)).2 i := by
  rw [CovariantDerivative.ricciTensor_eq_sum _ p (grwProdBasis (JF := JF) U p) u v,
    Fintype.sum_sum_type, Fintype.sum_unique, grwProdBasis_inl, grwProdBasis_repr_inl]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [grwProdBasis_inr, grwProdBasis_repr_inr]

private lemma ricciTensor_grw_horiz_horiz (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        (grwUnitTimeField (JF := JF) U F p) (grwUnitTimeField (JF := JF) U F p) =
      -(Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) := by
  rw [ricciTensor_grw_eq_sum U f hf hf_pos gF p]
  simp only [CovariantDerivative.curvatureTensor_self, LinearMap.zero_apply, map_zero,
    Prod.fst_zero, zero_add, curvatureTensor_grwWarpedMetric_vert_horiz_horiz U f hf hf_pos gF p,
    map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma ricciTensor_grw_horiz_vert (p : U × F) (v₂ : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        (grwUnitTimeField (JF := JF) U F p) ((tangentSpaceProdEquiv p).symm (0, v₂)) = 0 := by
  rw [ricciTensor_grw_eq_sum U f hf hf_pos gF p]
  simp only [CovariantDerivative.curvatureTensor_self, LinearMap.zero_apply, map_zero,
    Prod.fst_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply, map_neg, Prod.snd_neg,
    curvatureTensor_grwWarpedMetric_horiz_vert_vert U f hf hf_pos gF p _ v₂]; simp

private lemma ricciTensor_grw_vert_vert (p : U × F) (u₂ v₂ : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v₂)) =
      gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2 u₂ v₂ +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((Module.finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1) ^ 2) * gF.inner p.2 u₂ v₂ := by
  let b₂ := fiberBasis (JF := JF) p.2
  rw [ricciTensor_grw_eq_sum U f hf hf_pos gF p,
    curvatureTensor_grwWarpedMetric_horiz_vert_vert U f hf hf_pos gF p u₂ v₂]
  simp only [map_smul, fromTangentSpace_openRealUnitField, smul_eq_mul, mul_one,
    curvatureTensor_grwWarpedMetric_vert_vert_vert U f hf hf_pos gF p _ u₂ v₂,
    map_add, map_sub, add_apply, sub_apply, smul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hsum_u : ∑ i, gF.inner p.2 (b₂ i) v₂ * b₂.repr u₂ i = gF.inner p.2 u₂ v₂ := by
    conv_rhs => rw [← b₂.sum_repr u₂]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← CovariantDerivative.ricciTensor_eq_sum _ p.2 b₂ u₂ v₂, hsum_u]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Full GRW Ricci tensor formula** on $U \times_f F$: for tangent vectors $u, v$ at $p$ with
scalar time components $u_1, v_1$ and vertical components $u_2, v_2$,
$$\mathrm{Ric}_{\bar{g}}(u, v) = -m\,\frac{f''(t)}{f(t)}\,u_1 v_1 + \mathrm{Ric}_{g_F}(u_2, v_2)
  + \bigl(f(t) f''(t) + (m - 1)(f'(t))^2\bigr)\,g_F(u_2, v_2).$$ -/
theorem ricciTensor_grwWarpedMetric
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p u v =
      -(Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) *
        (NormedSpace.fromTangentSpace p.1.val
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) *
          NormedSpace.fromTangentSpace p.1.val
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1)) +
        gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((Module.finrank ℝ EF : ℝ) - 1) * (timeDeriv U f p.1) ^ 2) *
          gF.inner p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  conv_lhs => rw [grwTangent_decomp U p u, grwTangent_decomp U p v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ricciTensor_grw_horiz_horiz U f hf hf_pos gF p,
    ricciTensor_grw_horiz_vert U f hf hf_pos gF p,
    (grwWarpedMetric U f hf hf_pos gF).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm
      p ((tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p u).2))
      (grwUnitTimeField (JF := JF) U F p),
    ricciTensor_grw_vert_vert U f hf hf_pos gF p]; ring

end CurvatureBlocks

end RobertsonWalker
