/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.SFTAlmostComplex
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# Standard Contact Structure and SFT-Like Almost Complex Structure on `ℝ × S³`

Concrete non-degenerate witness on the closed three-sphere $S^3 \subset \mathbb{R}^4$:

1. **Standard symplectic and contact structure** (`ContactGeometry`): `stdFourComplexStructure`
   $J_0$, `stdFourSymplecticForm` $\omega_0$, and `stdSphereThreeContactForm`
   $\alpha = \iota^*(\frac{1}{2} \omega_0(x, \cdot))$ with Reeb vector field
   $d\iota_x(R_\alpha) = J_0 x$.
2. **Explicit SFT-like structure and negative witness**: `stdSphereThreeSFTAlmostComplex` on
   $\mathbb{R} \times S^3$, compatibility with $\omega_\alpha = d(e^r \alpha)$, its constant
   $S^1$-family, and the negative witness `-stdSphereThreeSFTAlmostComplex` violating both
   `map_liouville` and `ker_compatible`.

## Main declarations

- `ContactGeometry.stdFourComplexStructure`, `ContactGeometry.stdFourSymplecticForm`,
  `ContactGeometry.stdSphereThreeContactForm`,
  `ContactGeometry.isContactForm_stdSphereThreeContactForm`,
  `ContactGeometry.mvfderiv_reebVectorField_stdSphereThreeContactForm`.
- `ContactGeometry.stdSphereThreeSFTAlmostComplex`,
  `ContactGeometry.isSFTLikeAlmostComplex_stdSphereThreeSFTAlmostComplex`,
  `ContactGeometry.compatible_symplectizationForm_stdSphereThreeSFTAlmostComplex`,
  `ContactGeometry.isSFTLikeAlmostComplexFamily_const_stdSphereThreeSFTAlmostComplex`,
  `ContactGeometry.neg_stdSphereThreeSFTAlmostComplex_map_liouville_ne`,
  `ContactGeometry.exists_neg_stdSphereThreeSFTAlmostComplex_ker_not_pos`,
  `ContactGeometry.not_isSFTLikeAlmostComplex_neg_stdSphereThreeSFTAlmostComplex`.

## References

* Urs Frauenfelder, *V-shaped action functional with delay*, arXiv:2206.06735 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Manifold Metric Module TauCeti TauCeti.SmoothForm
open scoped ContDiff InnerProductSpace Manifold

namespace ContactGeometry

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "dι₃" => mvfderiv (𝓡 3)
  ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))

/-- The standard orthogonal linear complex structure $J_0$ on $\mathbb{R}^4$, pairing coordinates
$(x_0, y_0, x_1, y_1) \mapsto (-y_0, x_0, -y_1, x_1)$. -/
def stdFourComplexStructure : ℝ⁴ →ₗᵢ[ℝ] ℝ⁴ where
  toLinearMap :=
    { toFun v := WithLp.toLp 2 ![-(v 1), v 0, -(v 3), v 2]
      map_add' u v := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c v := by ext i; fin_cases i <;> simp }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    simp only [Fin.sum_univ_four, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, norm_neg]; ring

/-- Coordinate formula for `stdFourComplexStructure`. -/
@[simp, grind =]
theorem stdFourComplexStructure_apply (v : ℝ⁴) (i : Fin 4) :
    stdFourComplexStructure v i =
      match i with | 0 => -(v 1) | 1 => v 0 | 2 => -(v 3) | 3 => v 2 := by
  fin_cases i <;> rfl

/-- The standard complex structure on $\mathbb{R}^4$ squares to $-\mathrm{id}$. -/
@[simp, grind =]
theorem stdFourComplexStructure_sq (v : ℝ⁴) :
    stdFourComplexStructure (stdFourComplexStructure v) = -v := by
  ext i; fin_cases i <;> simp

/-- Skew-adjointness: $\langle J_0 u, v\rangle = -\langle u, J_0 v\rangle$. -/
theorem inner_stdFourComplexStructure_left (u v : ℝ⁴) :
    inner ℝ (stdFourComplexStructure u) v = -inner ℝ u (stdFourComplexStructure v) := by
  have h := stdFourComplexStructure.inner_map_map (stdFourComplexStructure u) v
  rw [stdFourComplexStructure_sq u, inner_neg_left] at h; linarith

/-- Orthogonality: $\langle J_0 v, v\rangle = 0$. -/
theorem inner_stdFourComplexStructure_self (v : ℝ⁴) :
    inner ℝ (stdFourComplexStructure v) v = 0 := by
  have h := inner_stdFourComplexStructure_left v v; rw [real_inner_comm] at h ⊢; linarith

/-- The standard linear symplectic form $\omega_0(u, v) = 2\langle J_0 u, v\rangle$ on
$\mathbb{R}^4$. -/
def stdFourSymplecticForm : SymplecticForm ℝ⁴ where
  toBilinForm :=
    { toFun u :=
        { toFun v := 2 * inner ℝ (stdFourComplexStructure u) v
          map_add' _ _ := by rw [inner_add_right, mul_add]
          map_smul' c v := by simp [inner_smul_right]; ring }
      map_add' _ _ := by ext v; simp [map_add, inner_add_left, mul_add]
      map_smul' _ _ := by ext v; simp [map_smul, inner_smul_left]; ring }
  isAlt v := by simp [inner_stdFourComplexStructure_self]
  nondegenerate :=
    ⟨fun u hu ↦ by
      have h0 : 2 * inner ℝ (stdFourComplexStructure u) (stdFourComplexStructure u) = 0 :=
        hu (stdFourComplexStructure u)
      rw [stdFourComplexStructure.inner_map_map] at h0
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero),
    fun v hv ↦ by
      have h0 : 2 * inner ℝ (stdFourComplexStructure (-stdFourComplexStructure v)) v = 0 :=
        hv (-stdFourComplexStructure v)
      rw [map_neg, stdFourComplexStructure_sq, neg_neg] at h0
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)⟩

/-- Evaluation formula for `stdFourSymplecticForm`: $\omega_0(u, v) = 2\langle J_0 u, v\rangle$. -/
@[simp, grind =]
theorem stdFourSymplecticForm_apply (u v : ℝ⁴) :
    stdFourSymplecticForm u v = 2 * inner ℝ (stdFourComplexStructure u) v :=
  (rfl)

/-- Dimension witness $\dim \mathbb{R}^4 = 3 + 1$ for the sphere charts on $S^3$. -/
theorem fact_finrank_euclideanSpace_four : Fact (Module.finrank ℝ ℝ⁴ = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_euclideanSpace_four

/-- The standard contact one-form $\alpha = \iota^*(\frac{1}{2}\omega_0(x, \cdot))$ on $S^3$. -/
def stdSphereThreeContactForm : SmoothForm (𝓡 3) S³ ℝ 1 :=
  stdFourSymplecticForm.sphereContactForm 3

/-- Definitional unfolding of `stdSphereThreeContactForm`. -/
theorem stdSphereThreeContactForm_def :
    stdSphereThreeContactForm = stdFourSymplecticForm.sphereContactForm 3 :=
  (rfl)

/-- Evaluation of `stdSphereThreeContactForm`: $\alpha_x(v) = \langle J_0 x, d\iota_x(v)\rangle$. -/
@[simp]
theorem stdSphereThreeContactForm_apply (x : S³) (v : TangentSpace (𝓡 3) x) :
    stdSphereThreeContactForm.val x ![v] =
      inner ℝ (stdFourComplexStructure (x : ℝ⁴)) (dι₃ x v) := by
  rw [stdSphereThreeContactForm_def, SymplecticForm.sphereContactForm_apply,
    stdFourSymplecticForm_apply]; ring

/-- Exterior derivative: $d\alpha_x(v, w) = 2\langle J_0(d\iota_x v), d\iota_x w\rangle$. -/
@[simp]
theorem mextDeriv_stdSphereThreeContactForm_apply (x : S³) (v w : TangentSpace (𝓡 3) x) :
    mextDeriv stdSphereThreeContactForm.val x ![v, w] =
      2 * inner ℝ (stdFourComplexStructure (dι₃ x v)) (dι₃ x w) := by
  rw [stdSphereThreeContactForm_def, SymplecticForm.mextDeriv_sphereContactForm_apply,
    stdFourSymplecticForm_apply]

/-- The standard one-form `stdSphereThreeContactForm` on $S^3$ is a contact form. -/
theorem isContactForm_stdSphereThreeContactForm : stdSphereThreeContactForm.IsContactForm :=
  stdFourSymplecticForm.isContactForm_sphereContactForm

/-- Read in $\mathbb{R}^4$, the Reeb vector field of `stdSphereThreeContactForm` at $x$ is $J_0 x$.
-/
theorem mvfderiv_reebVectorField_stdSphereThreeContactForm (x : S³) :
    dι₃ x (stdSphereThreeContactForm.reebVectorField x) = stdFourComplexStructure (x : ℝ⁴) := by
  have hK : ∀ u v : ℝ⁴, stdFourSymplecticForm u ((2⁻¹ : ℝ) • stdFourComplexStructure v) =
      inner ℝ u v := fun u v ↦ by
    rw [stdFourSymplecticForm_apply, inner_smul_right, stdFourComplexStructure.inner_map_map]; ring
  rw [stdSphereThreeContactForm_def,
    stdFourSymplecticForm.mvfderiv_reebVectorField_sphereContactForm hK x, smul_smul]; norm_num

private def stdSphereThreePhi :
    ContMDiffSection (𝓡 3) (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : S³ ↦ TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :=
  (2⁻¹ : ℝ) • SmoothTwoForm.innerOperator (mextDerivₗ (𝓡 3) 1 stdSphereThreeContactForm)

private theorem mvfderiv_coe_stdSphereThreePhi (x : S³) (u : TangentSpace (𝓡 3) x) :
    dι₃ x (stdSphereThreePhi x u) =
      stdFourComplexStructure (dι₃ x u) + stdSphereThreeContactForm.val x ![u] • (x : ℝ⁴) := by
  have hmem : stdFourComplexStructure (dι₃ x u) +
      stdSphereThreeContactForm.val x ![u] • (x : ℝ⁴) ∈ (ℝ ∙ (x : ℝ⁴))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one,
      stdSphereThreeContactForm_apply, inner_stdFourComplexStructure_left]; ring
  let w : TangentSpace (𝓡 3) x := (sphereTangentEquiv x).symm ⟨_, hmem⟩
  have hw : dι₃ x w = stdFourComplexStructure (dι₃ x u) +
      stdSphereThreeContactForm.val x ![u] • (x : ℝ⁴) := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      ← coe_sphereTangentEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [← hw]; congr 1
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_tangentSpace_sphere x w z, hw, inner_add_left, real_inner_smul_left,
    inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero]
  change inner ℝ ((2⁻¹ : ℝ) • (SmoothTwoForm.innerOperator
    (mextDerivₗ (𝓡 3) 1 stdSphereThreeContactForm)) x u) z = _
  rw [real_inner_smul_left, SmoothTwoForm.inner_innerOperator_apply, SmoothBundleForm.eval₂_apply,
    mextDerivₗ_apply, mextDeriv_stdSphereThreeContactForm_apply]; ring

private theorem stdSphereThreePhi_sq (x : S³) (u : TangentSpace (𝓡 3) x) :
    stdSphereThreePhi x (stdSphereThreePhi x u) =
      -u + stdSphereThreeContactForm.val x ![u] • stdSphereThreeContactForm.reebVectorField x := by
  apply injective_mvfderiv_subtypeVal_sphere x
  have hαφ : stdSphereThreeContactForm.val x ![stdSphereThreePhi x u] = 0 := by
    rw [stdSphereThreeContactForm_apply, mvfderiv_coe_stdSphereThreePhi, inner_add_right,
      real_inner_smul_right, inner_stdFourComplexStructure_self, mul_zero, add_zero,
      stdFourComplexStructure.inner_map_map, inner_coe_mvfderiv_subtypeVal_sphere]
  rw [mvfderiv_coe_stdSphereThreePhi, hαφ, zero_smul, add_zero, mvfderiv_coe_stdSphereThreePhi,
    map_add, map_smul, stdFourComplexStructure_sq, map_add, map_neg, map_smul,
    mvfderiv_reebVectorField_stdSphereThreeContactForm]

/-- The standard SFT-like almost complex structure on $\mathbb{R} \times S^3$ associated to
`stdSphereThreeContactForm`, sending $\partial_r \mapsto R_\alpha$, $R_\alpha \mapsto -\partial_r$,
and acting on $\ker \alpha$ by $\varphi_x(u) = d\iota_x^{-1}(J_0(d\iota_x u) + \alpha_x(u) x)$. -/
def stdSphereThreeSFTAlmostComplex : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓡 3)) (ℝ × S³) :=
  cylindricalSmoothAlmostComplex stdSphereThreeContactForm isContactForm_stdSphereThreeContactForm
    stdSphereThreePhi stdSphereThreePhi_sq

/-- $\mathbb{R}$-coordinate of `stdSphereThreeSFTAlmostComplex`. -/
@[grind =]
theorem stdSphereThreeSFTAlmostComplex_fst (p : ℝ × S³)
    (v : TangentSpace (𝓘(ℝ).prod (𝓡 3)) p) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (Manifold.tangentSpaceProdEquiv p (stdSphereThreeSFTAlmostComplex p v)).1 =
      -stdSphereThreeContactForm.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] :=
  cylindricalSmoothAlmostComplex_fst _ _ _ _ p v

/-- Ambient $d\iota$-image of the $S^3$-component of `stdSphereThreeSFTAlmostComplex`. -/
theorem mvfderiv_coe_snd_stdSphereThreeSFTAlmostComplex (p : ℝ × S³)
    (v : TangentSpace (𝓘(ℝ).prod (𝓡 3)) p) :
    dι₃ p.2 (Manifold.tangentSpaceProdEquiv p (stdSphereThreeSFTAlmostComplex p v)).2 =
      stdFourComplexStructure (dι₃ p.2 (Manifold.tangentSpaceProdEquiv p v).2) +
        stdSphereThreeContactForm.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] • (p.2 : ℝ⁴) +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1 •
          stdFourComplexStructure (p.2 : ℝ⁴) := by
  have hsnd := cylindricalSmoothAlmostComplex_snd stdSphereThreeContactForm
    isContactForm_stdSphereThreeContactForm stdSphereThreePhi stdSphereThreePhi_sq p v
  change dι₃ p.2 (Manifold.tangentSpaceProdEquiv p
      (cylindricalSmoothAlmostComplex _ _ _ _ p v)).2 = _
  rw [hsnd, map_add, map_smul, mvfderiv_coe_stdSphereThreePhi,
    mvfderiv_reebVectorField_stdSphereThreeContactForm]

/-- The standard structure `stdSphereThreeSFTAlmostComplex` is SFT-like for
`stdSphereThreeContactForm` on $\mathbb{R} \times S^3$. -/
theorem isSFTLikeAlmostComplex_stdSphereThreeSFTAlmostComplex :
    stdSphereThreeContactForm.IsSFTLikeAlmostComplex stdSphereThreeSFTAlmostComplex := by
  refine isSFTLikeAlmostComplex_cylindricalSmoothAlmostComplex stdSphereThreeContactForm
    isContactForm_stdSphereThreeContactForm stdSphereThreePhi stdSphereThreePhi_sq
    fun x u w hu hw ↦ ?_
  simp only [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    mextDeriv_stdSphereThreeContactForm_apply, mvfderiv_coe_stdSphereThreePhi,
    mem_kerDistribution.mp hw, mem_kerDistribution.mp hu, zero_smul, add_zero,
    stdFourComplexStructure.inner_map_map]
  refine ⟨by rw [real_inner_comm], fun hne ↦ mul_pos two_pos (real_inner_self_pos.mpr
    fun h0 ↦ hne (injective_mvfderiv_subtypeVal_sphere x (h0.trans (map_zero _).symm)))⟩

/-- `stdSphereThreeSFTAlmostComplex` is compatible with $d(e^r \alpha)$ on $\mathbb{R} \times S^3$.
-/
theorem compatible_symplectizationForm_stdSphereThreeSFTAlmostComplex :
    stdSphereThreeContactForm.symplectizationForm.Compatible stdSphereThreeSFTAlmostComplex :=
  isSFTLikeAlmostComplex_stdSphereThreeSFTAlmostComplex.compatible_symplectization
    isContactForm_stdSphereThreeContactForm

/-- The constant $\mathrm{AddCircle}\,1$-family of `stdSphereThreeSFTAlmostComplex` is SFT-like. -/
theorem isSFTLikeAlmostComplexFamily_const_stdSphereThreeSFTAlmostComplex :
    stdSphereThreeContactForm.IsSFTLikeAlmostComplexFamily
      (ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ)) (P := AddCircle (1 : ℝ))
        (stdSphereThreeSFTAlmostComplex.toContMDiff ⊤)) :=
  IsSFTLikeAlmostComplexFamily.const isSFTLikeAlmostComplex_stdSphereThreeSFTAlmostComplex

/-- **Negative witness (failure of `map_liouville`):** `-stdSphereThreeSFTAlmostComplex` maps
$\partial_r$ to $-R_\alpha \neq R_\alpha$ at every point of $\mathbb{R} \times S^3$. -/
theorem neg_stdSphereThreeSFTAlmostComplex_map_liouville_ne (p : ℝ × S³) :
    (-stdSphereThreeSFTAlmostComplex) p (symplectizationLiouvilleField p) ≠
      symplectizationReebField stdSphereThreeContactForm p := by
  intro heq
  rw [SmoothAlmostComplexStructure.neg_apply,
    isSFTLikeAlmostComplex_stdSphereThreeSFTAlmostComplex.map_liouville p] at heq
  have hsnd := congrArg (fun v ↦ stdSphereThreeContactForm.val p.2
    ![(Manifold.tangentSpaceProdEquiv p v).2]) heq
  rw [map_neg, Prod.snd_neg, Manifold.tangentSpaceProdEquiv_apply, symplectizationReebField_snd,
    apply_neg_vec, isContactForm_stdSphereThreeContactForm.apply_reebVectorField] at hsnd
  linarith

/-- **Negative witness (failure of `ker_compatible`):** there exist a point on
$\mathbb{R} \times S^3$ and a nonzero horizontal vector $u \in \ker \alpha$ where
$d\alpha(u, (-J)_\xi u) = -2 < 0$. -/
theorem exists_neg_stdSphereThreeSFTAlmostComplex_ker_not_pos :
    ∃ (p : ℝ × S³) (u : TangentSpace (𝓡 3) p.2),
      u ∈ stdSphereThreeContactForm.kerDistribution p.2 ∧ u ≠ 0 ∧
        (mextDerivₗ (𝓡 3) 1 stdSphereThreeContactForm).eval₂ p.2 u
          (Manifold.tangentSpaceProdEquiv p
            ((-stdSphereThreeSFTAlmostComplex) p
              ((Manifold.tangentSpaceProdEquiv p).symm (0, u)))).2 < 0 := by
  let x₀amb : ℝ⁴ := WithLp.toLp 2 ![1, 0, 0, 0]
  let x₀ : S³ := ⟨x₀amb, mem_sphere_zero_iff_norm.mpr (by
    rw [EuclideanSpace.norm_eq]; simp [x₀amb, Fin.sum_univ_four])⟩
  let w₀ : ℝ⁴ := WithLp.toLp 2 ![0, 0, 1, 0]
  let u₀ : TangentSpace (𝓡 3) x₀ := (sphereTangentEquiv x₀).symm ⟨w₀, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [x₀, x₀amb, w₀, dotProduct, Fin.sum_univ_four]⟩
  have hu₀_dι : dι₃ x₀ u₀ = w₀ := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      ← coe_sphereTangentEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
  have hu₀_ker : u₀ ∈ stdSphereThreeContactForm.kerDistribution x₀ := by
    rw [mem_kerDistribution, stdSphereThreeContactForm_apply, hu₀_dι,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [x₀, x₀amb, w₀, dotProduct, Fin.sum_univ_four, stdFourComplexStructure_apply]
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hd : w₀ = 0 := by rw [← hu₀_dι, h0, map_zero]
    have h2 := congrArg (fun v : ℝ⁴ ↦ v 2) hd
    simp [w₀] at h2
  refine ⟨((0 : ℝ), x₀), u₀, hu₀_ker, hu₀_ne, ?_⟩
  have hneg : (Manifold.tangentSpaceProdEquiv ((0 : ℝ), x₀) ((-stdSphereThreeSFTAlmostComplex)
      ((0 : ℝ), x₀) ((Manifold.tangentSpaceProdEquiv ((0 : ℝ), x₀)).symm (0, u₀)))).2 =
      -stdSphereThreePhi x₀ u₀ := by
    rw [SmoothAlmostComplexStructure.neg_apply, map_neg, Prod.snd_neg,
      stdSphereThreeSFTAlmostComplex, cylindricalSmoothAlmostComplex_snd]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_smul, add_zero]
  rw [hneg, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    mextDeriv_stdSphereThreeContactForm_apply, mvfderiv_coe_stdSphereThreePhi,
    mem_kerDistribution.mp hu₀_ker, zero_smul, add_zero,
    stdFourComplexStructure.inner_map_map, hu₀_dι, EuclideanSpace.inner_eq_star_dotProduct]
  simp [w₀, dotProduct, Fin.sum_univ_four]

/-- **Negative witness:** `-stdSphereThreeSFTAlmostComplex` is not SFT-like for
`stdSphereThreeContactForm`. -/
theorem not_isSFTLikeAlmostComplex_neg_stdSphereThreeSFTAlmostComplex :
    ¬ stdSphereThreeContactForm.IsSFTLikeAlmostComplex (-stdSphereThreeSFTAlmostComplex) :=
  fun h ↦ neg_stdSphereThreeSFTAlmostComplex_map_liouville_ne ((0 : ℝ),
    ⟨WithLp.toLp 2 ![1, 0, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_four]⟩)
    (h.map_liouville _)

end ContactGeometry
