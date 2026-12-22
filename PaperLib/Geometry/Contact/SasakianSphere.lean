module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Canonical Sasakian Structure on Odd-Dimensional Round Spheres

We establish the Levi-Civita covariant derivative formula for height functions `p ↦ ⟪a, p⟫` on any
round unit sphere `Sᵐ ⊂ E`, construct the canonical smooth Sasakian structure `(φ, ξ, η, g)` on any
odd-dimensional round unit sphere `S²ⁿ⁺¹ ⊂ E` equipped with an orthogonal linear complex structure
`J₀ : E →ₗᵢ[ℝ] E` (`J₀² = -id`), prove that it is `1`-Sasakian and normal with `∇_u ξ = -φ u`, and
instantiate the standard coordinate model on `EuclideanSpace ℝ (Fin (2 * n + 2))` for every `n : ℕ`.

## Main declarations
- `TauCeti.Manifold.leviCivitaConnection_mgradient_inner_coe_sphere`:
  `∇_v (grad ⟪a, ·⟫) = -⟪a, p⟫ v` on `Sᵐ`.
- `TauCeti.Manifold.sphereSasakianStructure`: canonical almost contact metric structure on
  `S²ⁿ⁺¹ ⊂ E` induced by an orthogonal complex structure `J₀`.
- `TauCeti.Manifold.mvfderiv_coe_sphereSasakianStructure_ξ`,
  `TauCeti.Manifold.sphereSasakianStructure_η_apply`,
  `TauCeti.Manifold.mvfderiv_coe_sphereSasakianStructure_φ`: ambient evaluation formulas.
- `TauCeti.Manifold.isAlphaSasakian_one_sphereSasakianStructure`,
  `TauCeti.Manifold.isNormal_sphereSasakianStructure`,
  `TauCeti.Manifold.covDeriv_ξ_sphereSasakianStructure`: `1`-Sasakian, normality, and Reeb
  covariant derivative identities on `S²ⁿ⁺¹`.
- `TauCeti.Manifold.standardComplexStructure`, `TauCeti.Manifold.standardComplexStructure_sq`:
  standard orthogonal complex structure on `EuclideanSpace ℝ (Fin (2 * n + 2))`.
- `TauCeti.Manifold.stdSphereSasakianStructure`,
  `TauCeti.Manifold.isAlphaSasakian_one_stdSphereSasakianStructure`: standard Sasakian sphere
  model for every `n : ℕ`.
-/

public section

open Bundle CovariantDerivative Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-! ### Height-Function Covariant Derivative on Round Unit Spheres -/

section HeightFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)]

local notation "ι" => ((↑) : Metric.sphere (0 : E) 1 → E)

private theorem contMDiff_height_sphere (a : E) :
    ContMDiff (𝓡 m) 𝓘(ℝ) ω fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E) :=
  (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere

private theorem contMDiff_mgradient_height_sphere (a : E) :
    CMDiff ∞ (T% (mgradient (𝓡 m) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E)))) :=
  contMDiff_mgradient ((contMDiff_height_sphere (m := m) a).of_le le_top)

/-- The Levi-Civita covariant derivative of the gradient of a height function `q ↦ ⟪a, q⟫` on the
round unit sphere `Sᵐ` is `∇_v (grad ⟪a, ·⟫) = -⟪a, p⟫ • v`. -/
theorem leviCivitaConnection_mgradient_inner_coe_sphere (a : E) (p : Metric.sphere (0 : E) 1)
    (v : TangentSpace (𝓡 m) p) :
    CovariantDerivative.leviCivitaConnection (𝓡 m) (Metric.sphere (0 : E) 1)
        (mgradient (𝓡 m) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E))) p v =
      -inner ℝ a (p : E) • v :=
  leviCivitaConnection_mgradient_of_hessian_eq_mul_inner
    (TauCeti.hessian_inner_coe_sphere a p) v

/-- Smoothness criterion for vector fields on the round unit sphere: if the ambient image
`p ↦ dι_p (V p)` is smooth as a map `Sᵐ → E`, then `V` is a smooth vector field on `Sᵐ`. -/
private theorem contMDiff_of_mvfderiv_coe_eq
    {V : Π p : Metric.sphere (0 : E) 1, TangentSpace (𝓡 m) p}
    {W : Metric.sphere (0 : E) 1 → E}
    (hW : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ W)
    (hVW : ∀ p, mvfderiv (𝓡 m) ι p (V p) = W p) :
    CMDiff ∞ (T% V) := by
  have hfin : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := Module.finrank ℝ E = m + 1)]; positivity)
  let b := stdOrthonormalBasis ℝ E
  let term (i : Fin (Module.finrank ℝ E)) (p : Metric.sphere (0 : E) 1) : TangentSpace (𝓡 m) p :=
    inner ℝ (b i) (W p) •
      mgradient (𝓡 m) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ (b i) (q : E)) p
  have hterm : ∀ i, CMDiff ∞ (T% (term i)) := fun i ↦
    ((innerSL ℝ (b i)).contDiff.contMDiff.comp hW).smul_section
      (contMDiff_mgradient_height_sphere (m := m) (b i))
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      CMDiff ∞ (T% fun p : Metric.sphere (0 : E) 1 ↦ ∑ i ∈ s, term i p) := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa using contMDiff_tangentBundle_mk_zero (I := 𝓡 m) (n := ∞)
        (contMDiff_id (I := 𝓡 m) (M := Metric.sphere (0 : E) 1))
    · intro a s ha ih
      have heq : (fun p : Metric.sphere (0 : E) 1 ↦
          (⟨p, ∑ i ∈ insert a s, term i p⟩ : TangentBundle (𝓡 m) (Metric.sphere (0 : E) 1))) =
          fun p ↦ ⟨p, term a p + ∑ i ∈ s, term i p⟩ :=
        funext fun p ↦ by rw [Finset.sum_insert ha]
      rw [heq]
      exact (hterm a).add_section ih
  have hV_eq : V = fun p ↦ ∑ i : Fin (Module.finrank ℝ E), term i p := by
    funext p
    apply injective_mvfderiv_subtypeVal_sphere p
    rw [hVW p, map_sum]
    have hstep : ∀ i, mvfderiv (𝓡 m) ι p (term i p) =
        inner ℝ (b i) (W p) • b i - (inner ℝ (b i) (W p) * inner ℝ (b i) (p : E)) • (p : E) := by
      intro i
      rw [map_smul, mvfderiv_coe_mgradient_inner_coe_sphere, smul_sub, smul_smul]
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_smul, b.sum_repr' (W p)]
    have horth : (∑ i : Fin (Module.finrank ℝ E), inner ℝ (b i) (W p) * inner ℝ (b i) (p : E)) =
        0 := by
      have h1 : inner ℝ (W p) (p : E) =
          ∑ i : Fin (Module.finrank ℝ E), inner ℝ (b i) (W p) * inner ℝ (b i) (p : E) := by
        conv_lhs => rw [← b.sum_repr' (W p)]
        simp [sum_inner, real_inner_smul_left]
      rw [← h1, ← hVW p, real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere]
    rw [horth, zero_smul, sub_zero]
  rw [hV_eq]
  exact hsum Finset.univ

end HeightFunctions

/-! ### Canonical Sasakian Structure on Odd Round Spheres `S²ⁿ⁺¹` -/

section OddSphereSasakian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_complexStructure_left (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (u v : E) : inner ℝ (J₀ u) v = -inner ℝ u (J₀ v) := by
  have h := J₀.inner_map_map (J₀ u) v
  rw [hJ u, inner_neg_left] at h
  linarith

private theorem inner_complexStructure_self (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (v : E) : inner ℝ (J₀ v) v = 0 := by
  have h := inner_complexStructure_left J₀ hJ v v
  rw [real_inner_comm] at h ⊢
  linarith

variable {n : ℕ} [Fact (Module.finrank ℝ E = (2 * n + 1) + 1)]

local notation "ι" => ((↑) : Metric.sphere (0 : E) 1 → E)
local notation "dι" => mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : E) 1 → E)

private theorem mvfderiv_coe_sphereTangentEquiv_symm (p : Metric.sphere (0 : E) 1)
    (w : E) (hw : w ∈ (ℝ ∙ (p : E))ᗮ) :
    dι p ((TauCeti.sphereTangentEquiv p).symm ⟨w, hw⟩) = w := by
  rw [TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
    LinearIsometryEquiv.apply_symm_apply]

private theorem inner_self_coe_sphere (p : Metric.sphere (0 : E) 1) :
    inner ℝ (p : E) (p : E) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]

private def sphereSasakianEta (J₀ : E →ₗᵢ[ℝ] E) (p : Metric.sphere (0 : E) 1) :
    Module.Dual ℝ (TangentSpace (𝓡 (2 * n + 1)) p) where
  toFun u := inner ℝ (J₀ (dι p u)) (p : E)
  map_add' u v := by rw [map_add, map_add, inner_add_left]
  map_smul' c u := by rw [map_smul, map_smul, real_inner_smul_left]; rfl

private def sphereSasakianXi (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) : TangentSpace (𝓡 (2 * n + 1)) p :=
  (TauCeti.sphereTangentEquiv p).symm ⟨-J₀ (p : E), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_right, real_inner_comm,
      inner_complexStructure_self J₀ hJ, neg_zero]⟩

private def sphereSasakianPhi (J₀ : E →ₗᵢ[ℝ] E) (p : Metric.sphere (0 : E) 1) :
    TangentSpace (𝓡 (2 * n + 1)) p →ₗ[ℝ] TangentSpace (𝓡 (2 * n + 1)) p where
  toFun u :=
    (TauCeti.sphereTangentEquiv p).symm
      ⟨J₀ (dι p u) - sphereSasakianEta J₀ p u • (p : E), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, inner_self_coe_sphere, mul_one, real_inner_comm]
        exact sub_self _⟩
  map_add' u v := by
    apply injective_mvfderiv_subtypeVal_sphere p
    rw [mvfderiv_coe_sphereTangentEquiv_symm]
    simp only [map_add, mvfderiv_coe_sphereTangentEquiv_symm, add_smul]
    abel
  map_smul' c u := by
    apply injective_mvfderiv_subtypeVal_sphere p
    rw [mvfderiv_coe_sphereTangentEquiv_symm]
    simp only [RingHom.id_apply, map_smul, mvfderiv_coe_sphereTangentEquiv_symm, smul_sub,
      smul_smul, smul_eq_mul]

private theorem dι_sphereSasakianXi (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) :
    dι p (sphereSasakianXi J₀ hJ p) = -J₀ (p : E) :=
  mvfderiv_coe_sphereTangentEquiv_symm p _ _

private theorem dι_sphereSasakianPhi (J₀ : E →ₗᵢ[ℝ] E) (p : Metric.sphere (0 : E) 1)
    (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    dι p (sphereSasakianPhi J₀ p u) = J₀ (dι p u) - sphereSasakianEta J₀ p u • (p : E) :=
  mvfderiv_coe_sphereTangentEquiv_symm p _ _

private theorem sphereSasakianPhi_sq (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    sphereSasakianPhi J₀ p (sphereSasakianPhi J₀ p u) =
      -u + sphereSasakianEta J₀ p u • sphereSasakianXi J₀ hJ p := by
  apply injective_mvfderiv_subtypeVal_sphere p
  have hηφu : sphereSasakianEta J₀ p (sphereSasakianPhi J₀ p u) = 0 := by
    change inner ℝ (J₀ (dι p (sphereSasakianPhi J₀ p u))) (p : E) = 0
    rw [dι_sphereSasakianPhi, map_sub, map_smul, hJ, inner_sub_left, inner_neg_left,
      real_inner_smul_left, inner_complexStructure_self J₀ hJ, mul_zero, sub_zero,
      real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere, neg_zero]
  rw [dι_sphereSasakianPhi, dι_sphereSasakianPhi, hηφu, zero_smul, sub_zero, map_sub,
    map_smul, hJ, map_add, map_neg, map_smul, dι_sphereSasakianXi, smul_neg, sub_eq_add_neg]

private theorem sphereSasakianPhi_inner (J₀ : E →ₗᵢ[ℝ] E) (p : Metric.sphere (0 : E) 1)
    (u v : TangentSpace (𝓡 (2 * n + 1)) p) :
    inner ℝ (sphereSasakianPhi J₀ p u) (sphereSasakianPhi J₀ p v) =
      inner ℝ u v - sphereSasakianEta J₀ p u * sphereSasakianEta J₀ p v := by
  rw [inner_tangentSpace_sphere, inner_tangentSpace_sphere, dι_sphereSasakianPhi,
    dι_sphereSasakianPhi]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    J₀.inner_map_map, inner_self_coe_sphere]
  have hu : inner ℝ (J₀ (dι p u)) (p : E) = sphereSasakianEta J₀ p u := rfl
  have hv : inner ℝ (p : E) (J₀ (dι p v)) = sphereSasakianEta J₀ p v := by
    rw [real_inner_comm]; rfl
  rw [hu, hv]
  ring

private theorem contMDiff_sphereSasakianPhi_apply (J₀ : E →ₗᵢ[ℝ] E)
    {X : Π p : Metric.sphere (0 : E) 1, TangentSpace (𝓡 (2 * n + 1)) p}
    (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun p ↦ sphereSasakianPhi J₀ p (X p)) := by
  have hι : ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ, E) ∞ ι := contMDiff_coe_sphere.of_le le_top
  have hWX : ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ, E) ∞ (fun p ↦ dι p (X p)) :=
    ((contMDiff_coe_sphere (m := ω)).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX
  have hJWX : ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ, E) ∞ (fun p ↦ J₀ (dι p (X p))) :=
    J₀.toContinuousLinearMap.contDiff.contMDiff.comp hWX
  have hηX : ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ) ∞ (fun p ↦ sphereSasakianEta J₀ p (X p)) :=
    (contDiff_inner (𝕜 := ℝ)).contMDiff.comp (hJWX.prodMk_space hι)
  exact contMDiff_of_mvfderiv_coe_eq (hJWX.sub (hηX.smul hι))
    fun p ↦ dι_sphereSasakianPhi J₀ p (X p)

/-- The canonical smooth almost contact metric (Sasakian) structure `(φ, ξ, η, g)` on the odd
round unit sphere `S²ⁿ⁺¹ ⊂ E` induced by an orthogonal linear complex structure `J₀ : E →ₗᵢ[ℝ] E`
satisfying `J₀² = -id`. -/
def sphereSasakianStructure (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v) :
    AlmostContactMetricStructure (𝓡 (2 * n + 1)) (Metric.sphere (0 : E) 1) where
  toAlmostContact p :=
    { φ := sphereSasakianPhi J₀ p
      ξ := sphereSasakianXi J₀ hJ p
      η := sphereSasakianEta J₀ p
      η_ξ := by
        change inner ℝ (J₀ (dι p (sphereSasakianXi J₀ hJ p))) (p : E) = 1
        rw [dι_sphereSasakianXi, map_neg, hJ, neg_neg, inner_self_coe_sphere]
      φ_apply_φ := sphereSasakianPhi_sq J₀ hJ p }
  contMDiff_ξ :=
    contMDiff_of_mvfderiv_coe_eq
      ((-J₀.toContinuousLinearMap).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top))
      fun p ↦ dι_sphereSasakianXi J₀ hJ p
  contMDiff_φ_apply _ hX := contMDiff_sphereSasakianPhi_apply J₀ hX
  inner_φ_φ := sphereSasakianPhi_inner J₀

/-- Ambient evaluation of the Reeb vector field of `sphereSasakianStructure`:
`dι_p (ξ p) = -J₀ p`. -/
theorem mvfderiv_coe_sphereSasakianStructure_ξ (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) :
    dι p ((sphereSasakianStructure J₀ hJ).ξ p) = -J₀ (p : E) :=
  dι_sphereSasakianXi J₀ hJ p

/-- Ambient evaluation of the Reeb vector field of `sphereSasakianStructure` via `mfderiv`:
`mfderiv ι p (ξ p) = -J₀ p`. -/
@[simp]
theorem mfderiv_coe_sphereSasakianStructure_ξ (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) :
    mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, E) ι p ((sphereSasakianStructure J₀ hJ).ξ p) = -J₀ (p : E) := by
  rw [← TauCeti.coe_sphereTangentEquiv_apply,
    ← TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
    mvfderiv_coe_sphereSasakianStructure_ξ]

/-- Ambient evaluation of the contact `1`-form of `sphereSasakianStructure`:
`η_p u = ⟪J₀ (dι_p u), p⟫`. -/
@[simp]
theorem sphereSasakianStructure_η_apply (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    (sphereSasakianStructure J₀ hJ).η p u = inner ℝ (J₀ (dι p u)) (p : E) := by
  rfl

/-- Ambient evaluation of the `(1, 1)`-tensor `φ` of `sphereSasakianStructure`:
`dι_p (φ_p u) = J₀ (dι_p u) - η_p u • p`. -/
theorem mvfderiv_coe_sphereSasakianStructure_φ (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    dι p ((sphereSasakianStructure J₀ hJ).φ p u) =
      J₀ (dι p u) - (sphereSasakianStructure J₀ hJ).η p u • (p : E) :=
  dι_sphereSasakianPhi J₀ p u

/-- Ambient evaluation of the `(1, 1)`-tensor `φ` of `sphereSasakianStructure` via `mfderiv`:
`mfderiv ι p (φ_p u) = J₀ (mfderiv ι p u) - η_p u • p`. -/
@[simp]
theorem mfderiv_coe_sphereSasakianStructure_φ (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, E) ι p ((sphereSasakianStructure J₀ hJ).φ p u) =
      J₀ (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, E) ι p u) -
        (sphereSasakianStructure J₀ hJ).η p u • (p : E) := by
  rw [← TauCeti.coe_sphereTangentEquiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
    ← TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
    ← TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
    mvfderiv_coe_sphereSasakianStructure_φ]

/-- The canonical almost contact metric structure on an odd round unit sphere `S²ⁿ⁺¹` is
`1`-Sasakian (trans-Sasakian of type `(1, 0)`): `(∇_X φ)(Y) = ⟪X, Y⟫ ξ - η(Y) X`. -/
theorem isAlphaSasakian_one_sphereSasakianStructure (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v) :
    (sphereSasakianStructure (n := n) J₀ hJ).IsAlphaSasakian (fun _ ↦ 1) := by
  set S := sphereSasakianStructure (n := n) J₀ hJ
  rw [AlmostContactMetricStructure.isAlphaSasakian_iff]
  refine ⟨contMDiff_const, fun X Y hX hY p ↦ ?_⟩
  have hXd : MDiffAt (T% X) p := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) p := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hφYd : MDiffAt (T% fun y ↦ S.φ y (Y y)) p := S.mdifferentiableAt_φ_apply hY p
  have hι2 : ContMDiffAt (𝓡 (2 * n + 1)) 𝓘(ℝ, E) 2 ι p := contMDiff_coe_sphere (m := 2) p
  have hιd : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, E) ι p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have hYd_amb : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, E) (fun y ↦ dι y (Y y)) p :=
    mdifferentiableAt_mvfderiv_apply hι2 (by simp) hYd
  have hηd : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ) (fun y ↦ S.η y (Y y)) p :=
    S.mdifferentiableAt_η_apply hY p
  have hJYd_amb : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, E) (fun y ↦ J₀ (dι y (Y y))) p :=
    (J₀.toContinuousLinearMap.differentiableAt.mdifferentiableAt).comp p hYd_amb
  -- Ambient derivative of `dι (φ Y) = J₀ (dι Y) - η(Y) • ι`.
  have hDφY : mvfderiv (𝓡 (2 * n + 1)) (fun y ↦ dι y (S.φ y (Y y))) p (X p) =
      J₀ (mvfderiv (𝓡 (2 * n + 1)) (fun y ↦ dι y (Y y)) p (X p)) -
        (mvfderiv (𝓡 (2 * n + 1)) (fun y ↦ S.η y (Y y)) p (X p) • (p : E) +
          S.η p (Y p) • dι p (X p)) := by
    have heq : (fun y ↦ dι y (S.φ y (Y y))) =
        fun y ↦ J₀ (dι y (Y y)) - S.η y (Y y) • (y : E) :=
      funext fun y ↦ mvfderiv_coe_sphereSasakianStructure_φ J₀ hJ y (Y y)
    have hcomp : mvfderiv (𝓡 (2 * n + 1)) (fun y ↦ J₀ (dι y (Y y))) p (X p) =
        J₀ (mvfderiv (𝓡 (2 * n + 1)) (fun y ↦ dι y (Y y)) p (X p)) :=
      J₀.toContinuousLinearMap.mvfderiv_comp_apply hYd_amb (X p)
    have hηιd : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, E)
        (fun y : Metric.sphere (0 : E) 1 ↦ S.η y (Y y) • (y : E)) p :=
      hηd.smul hιd
    rw [heq, mvfderiv_fun_sub hJYd_amb hηιd, sub_apply, hcomp, mvfderiv_fun_smul hηd hιd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  -- Differentiating `⟪dι Y, ι⟫ = 0` gives `⟪D_X (dι Y), p⟫ = -⟪X p, Y p⟫`.
  have horth_diff :
      inner ℝ (mvfderiv (𝓡 (2 * n + 1)) (fun y ↦ dι y (Y y)) p (X p)) (p : E) =
        -inner ℝ (X p) (Y p) := by
    have hzero : (fun y : Metric.sphere (0 : E) 1 ↦ inner ℝ (dι y (Y y)) (y : E)) = 0 :=
      funext fun y ↦ by rw [real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere]; rfl
    have h0 := congrArg (fun L ↦ L (X p)) (congrArg (mvfderiv (𝓡 (2 * n + 1)) · p) hzero)
    rw [mvfderiv_zero, zero_apply, TauCeti.mvfderiv_inner_apply hYd_amb hιd,
      ← inner_tangentSpace_sphere, real_inner_comm (X p)] at h0
    linarith
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [AlmostContactMetricStructure.covDerivPhi_def, inner_sub_left,
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (2 * n + 1))).inner_apply_eq_inner_mvfderiv
      hι2 (Filter.Eventually.of_forall inner_tangentSpace_sphere) hXd hφYd,
    hDφY, S.inner_φ_left,
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (2 * n + 1))).inner_apply_eq_inner_mvfderiv
      hι2 (Filter.Eventually.of_forall inner_tangentSpace_sphere) hXd hYd,
    mvfderiv_coe_sphereSasakianStructure_φ]
  simp only [one_smul, inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, inner_coe_mvfderiv_subtypeVal_sphere, ← inner_tangentSpace_sphere,
    S.inner_ξ_left, inner_complexStructure_left J₀ hJ, horth_diff]
  ring

/-- The canonical Sasakian structure on an odd round unit sphere `S²ⁿ⁺¹` is normal. -/
theorem isNormal_sphereSasakianStructure (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v) :
    (sphereSasakianStructure (n := n) J₀ hJ).IsNormal :=
  (isAlphaSasakian_one_sphereSasakianStructure (n := n) J₀ hJ).isNormal

/-- On an odd round unit sphere `S²ⁿ⁺¹` with its canonical Sasakian structure, the Levi-Civita
covariant derivative of the Reeb vector field is `∇_u ξ = -φ u`. -/
theorem covDeriv_ξ_sphereSasakianStructure (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (p : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    CovariantDerivative.leviCivitaConnection (𝓡 (2 * n + 1)) (Metric.sphere (0 : E) 1)
        (sphereSasakianStructure J₀ hJ).ξ p u =
      -(sphereSasakianStructure J₀ hJ).φ p u := by
  simpa using (isAlphaSasakian_one_sphereSasakianStructure (n := n) J₀ hJ).covDeriv_ξ p u

end OddSphereSasakian

/-! ### Standard Orthogonal Complex Structure and Model Sasakian Sphere `S²ⁿ⁺¹` -/

section StandardModel

private def swapEvenOdd (n : ℕ) : Equiv.Perm (Fin (2 * n + 2)) where
  toFun i := if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  invFun i := if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val % 2 = 0
    · simp [h, show ¬ (i.val + 1) % 2 = 0 by omega]
    · simp [h, show (i.val - 1) % 2 = 0 by omega]; omega
  right_inv i := by
    ext; dsimp only
    by_cases h : i.val % 2 = 0
    · simp [h, show ¬ (i.val + 1) % 2 = 0 by omega]
    · simp [h, show (i.val - 1) % 2 = 0 by omega]; omega

private theorem swapEvenOdd_mod (n : ℕ) (i : Fin (2 * n + 2)) :
    (swapEvenOdd n i).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
  simp only [swapEvenOdd, Equiv.coe_fn_mk]
  by_cases h : i.val % 2 = 0 <;> simp [h] <;> omega

/-- The standard orthogonal linear complex structure on `EuclideanSpace ℝ (Fin (2 * n + 2))`,
sending `(x₀, y₀, x₁, y₁, …)` to `(-y₀, x₀, -y₁, x₁, …)` by pairing coordinates `2k` and
`2k + 1`. -/
def standardComplexStructure (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 2)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 2)) where
  toLinearMap :=
    { toFun v := WithLp.toLp 2 fun i : Fin (2 * n + 2) ↦
        if i.val % 2 = 0 then -v (swapEvenOdd n i) else v (swapEvenOdd n i)
      map_add' u v := by
        ext i; dsimp only [WithLp.ofLp_toLp, PiLp.add_apply]; split_ifs <;> ring
      map_smul' c v := by
        ext i; dsimp only [WithLp.ofLp_toLp, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hterm : ∀ i : Fin (2 * n + 2),
        ‖(if i.val % 2 = 0 then -v (swapEvenOdd n i) else v (swapEvenOdd n i))‖ ^ 2 =
          ‖v (swapEvenOdd n i)‖ ^ 2 := by
      intro i; split_ifs <;> simp
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hterm] using
      Equiv.sum_comp (swapEvenOdd n) (fun j : Fin (2 * n + 2) ↦ ‖v j‖ ^ 2)

/-- Coordinate formula for `standardComplexStructure`. -/
@[simp]
theorem standardComplexStructure_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 2)))
    (i : Fin (2 * n + 2)) :
    standardComplexStructure n v i =
      if h : i.val % 2 = 0 then -v ⟨i.val + 1, by omega⟩ else v ⟨i.val - 1, by omega⟩ := by
  change (if i.val % 2 = 0 then -v (swapEvenOdd n i) else v (swapEvenOdd n i)) = _
  simp only [swapEvenOdd, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- The standard orthogonal complex structure squares to `-id`: `J₀ (J₀ v) = -v`. -/
@[simp]
theorem standardComplexStructure_sq (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    standardComplexStructure n (standardComplexStructure n v) = -v := by
  ext i
  change (if i.val % 2 = 0 then
      -(if (swapEvenOdd n i).val % 2 = 0 then
          -v (swapEvenOdd n (swapEvenOdd n i))
        else v (swapEvenOdd n (swapEvenOdd n i)))
    else
      if (swapEvenOdd n i).val % 2 = 0 then
        -v (swapEvenOdd n (swapEvenOdd n i))
      else v (swapEvenOdd n (swapEvenOdd n i))) = -v i
  have hinv : swapEvenOdd n (swapEvenOdd n i) = i := (swapEvenOdd n).left_inv i
  rw [hinv]
  by_cases hi : i.val % 2 = 0
  · have hmod : (swapEvenOdd n i).val % 2 ≠ 0 := mt (swapEvenOdd_mod n i).mp (not_not.mpr hi)
    simp [hi, hmod]
  · have hmod : (swapEvenOdd n i).val % 2 = 0 := (swapEvenOdd_mod n i).mpr hi
    simp [hi, hmod]

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The standard Sasakian structure on the model odd-dimensional unit sphere
`S²ⁿ⁺¹ ⊂ EuclideanSpace ℝ (Fin (2 * n + 2))`. -/
def stdSphereSasakianStructure (n : ℕ) :
    AlmostContactMetricStructure (𝓡 (2 * n + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
  sphereSasakianStructure (standardComplexStructure n) (standardComplexStructure_sq n)

/-- Unfolding lemma for `stdSphereSasakianStructure`. -/
theorem stdSphereSasakianStructure_def (n : ℕ) :
    stdSphereSasakianStructure n =
      sphereSasakianStructure (standardComplexStructure n) (standardComplexStructure_sq n) := by
  rw [stdSphereSasakianStructure]

/-- The standard Sasakian structure on the model sphere `S²ⁿ⁺¹` is `1`-Sasakian. -/
theorem isAlphaSasakian_one_stdSphereSasakianStructure (n : ℕ) :
    (stdSphereSasakianStructure n).IsAlphaSasakian (fun _ ↦ 1) :=
  isAlphaSasakian_one_sphereSasakianStructure
    (standardComplexStructure n) (standardComplexStructure_sq n)

/-- The standard Sasakian structure on the model sphere `S²ⁿ⁺¹` is normal. -/
theorem isNormal_stdSphereSasakianStructure (n : ℕ) :
    (stdSphereSasakianStructure n).IsNormal :=
  isNormal_sphereSasakianStructure
    (standardComplexStructure n) (standardComplexStructure_sq n)

/-- On the model Sasakian sphere `S²ⁿ⁺¹`, the Reeb vector field satisfies `∇_u ξ = -φ u`. -/
theorem covDeriv_ξ_stdSphereSasakianStructure (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1)
    (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    CovariantDerivative.leviCivitaConnection (𝓡 (2 * n + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1)
        (stdSphereSasakianStructure n).ξ p u =
      -(stdSphereSasakianStructure n).φ p u :=
  covDeriv_ξ_sphereSasakianStructure
    (standardComplexStructure n) (standardComplexStructure_sq n) p u

end StandardModel

end TauCeti.Manifold
