module

public import PaperLib.Dynamics.Billiard.IntegrableFoliation
public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oriented Line Space, Projective Caustics, Inflection Wronskian, and Leaf Curvature

Self-contained foundations for oriented lines in $\mathbb{R}^2$ parametrized by
$(\alpha, p) \in \mathbb{R} \times \mathbb{R}$, ray pencils, projective and affine caustics,
the projective inflection Wronskian and cusp determinants, twist-map inflections, and intrinsic
symplectic leaf-tangency curvature, following.

An oriented line $(\alpha, p)$ has dual covector $\ell(\alpha, p) = (\sin\alpha, -\cos\alpha, -p)$,
incident to $q \in \mathbb{R}^2$ iff $q_0 \sin \alpha - q_1 \cos \alpha = p$. The projective
envelope of $\gamma = (\alpha, p)$ is $E = \ell(\gamma) \times_3 (\ell \circ \gamma)'$, with affine
caustic $q = (p \sin \alpha + (p'/\alpha')\cos\alpha, -p\cos\alpha + (p'/\alpha')\sin\alpha)$ for
$\alpha' \ne 0$. Its Wronskian $W_\gamma = p''\alpha' - p'\alpha'' + p(\alpha')^3$ satisfies
$E \times_3 E' = -W_\gamma \ell$ and $q' = (W_\gamma / (\alpha')^2)(\cos\alpha, \sin\alpha)$,
characterizing inflection points ($W_\gamma = 0$), ordinary inflection points
($W_\gamma = 0 \wedge W_\gamma' \ne 0$), ordinary caustic cusps, and twist-map inflections. For
curves tangent to a regular invariant leaf $\{f = c\}$, the intrinsic curvature
$\kappa_f(\gamma, s_0) = (f \circ \gamma)''(s_0)/(2\rho_f(\gamma, s_0)^2)$ is invariant under
planar symplectic maps fixing $f$ and determines $2$-jet matching.

## Main declarations

- `Dynamics.orientedLineCovector`, `Dynamics.IsIncidentToRay`,
  `Dynamics.isIncidentToRay_iff_dotProduct_eq_zero`, `Dynamics.rayPencilCurve`,
  `Dynamics.rayPencilCurve_polar`, `Dynamics.verticalPencilCurve`: oriented-line covectors,
  point-ray incidence, and ray pencils.
- `Dynamics.causticProj`, `Dynamics.causticProj_eq_crossProduct`, `Dynamics.causticProj_ne_zero`,
  `Dynamics.dotProduct_orientedLineCovector_causticProj`,
  `Dynamics.dotProduct_orientedLineCovector_deriv_causticProj`, `Dynamics.causticProj_comp`,
  `Dynamics.causticProj_eq_smul_of_matchingOneJet`, `Dynamics.contDiffAt_causticProj`,
  `Dynamics.analyticAt_causticProj`, `Dynamics.causticAffine`,
  `Dynamics.causticProj_eq_smul_affineToProj`, `Dynamics.isIncidentToRay_causticAffine`,
  `Dynamics.causticAffine_rayPencilCurve`, `Dynamics.causticAffine_comp`,
  `Dynamics.analyticAt_causticAffine`: projective and affine envelopes of ray families.
- `Dynamics.rayCurveWronskian`, `Dynamics.rayCurveWronskian_comp`,
  `Dynamics.crossProduct_causticProj_deriv`, `Dynamics.hasDerivAt_causticAffine`,
  `Dynamics.deriv_causticAffine`, `Dynamics.causticProj_normalized_cusp_det`,
  `Dynamics.causticAffine_cusp_det`, `Dynamics.HasMatchingThreeJetVia`,
  `Dynamics.IsInflectionPoint`, `Dynamics.IsOrdinaryInflectionPoint`,
  `Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero`,
  `Dynamics.isOrdinaryInflectionPoint_iff_wronskian`,
  `Dynamics.isInflectionPoint_of_hasMatchingTwoJetVia`, `Dynamics.isInflectionPoint_graph_iff`,
  `Dynamics.isInflectionPoint_verticalGraph_iff`, `Dynamics.isInflectionPoint_twistMap_iff`:
  projective Wronskian, cusp determinants, inflection criteria, and twist-map inflections.
- `Dynamics.symplecticLeafCurvature`, `Dynamics.symplecticLeafCurvature_comp_symplectic`,
  `Dynamics.exists_hasMatchingTwoJetVia_of_symplecticLeafCurvature_eq`: intrinsic symplectic
  leaf-tangency curvature and $2$-jet matching.
- `Dynamics.not_isIncidentToRay_origin_one`, `Dynamics.isInflectionPoint_rayPencilCurve`,
  `Dynamics.not_isOrdinaryInflectionPoint_rayPencilCurve`,
  `Dynamics.isOrdinaryInflectionPoint_cubic_witness`,
  `Dynamics.not_isInflectionPoint_const_witness`, `Dynamics.not_hasMatchingThreeJetVia_cubic_zero`:
  positive and negative witnesses on $\mathbb{R} \times \mathbb{R}$.

## References

* Gil Bor, Mark Spivakovsky, Serge Tabachnikov, *Cusps of caustics by reflection in ellipses*,
  arXiv:2406.11074 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Set
open scoped Topology ContDiff

/-! ### 1. Oriented line dual covectors and pencils -/
section OrientedLinePencils

/-- Dual homogeneous covector $(\sin \alpha, -\cos \alpha, -p) \in \mathbb{R}^3$ of `r = (α, p)`. -/
noncomputable def orientedLineCovector (r : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.sin r.1, -Real.cos r.1, -r.2]
lemma orientedLineCovector_def (r : ℝ × ℝ) :
    orientedLineCovector r = ![Real.sin r.1, -Real.cos r.1, -r.2] := rfl
@[simp, grind =] lemma orientedLineCovector_zero (r : ℝ × ℝ) :
    orientedLineCovector r 0 = Real.sin r.1 := rfl
@[simp, grind =] lemma orientedLineCovector_one (r : ℝ × ℝ) :
    orientedLineCovector r 1 = -Real.cos r.1 := rfl
@[simp, grind =] lemma orientedLineCovector_two (r : ℝ × ℝ) :
    orientedLineCovector r 2 = -r.2 := rfl
/-- Every oriented line covector is nonzero. -/
theorem orientedLineCovector_ne_zero (r : ℝ × ℝ) : orientedLineCovector r ≠ 0 := by
  intro h; have hsc := Real.sin_sq_add_cos_sq r.1
  rw [show Real.sin r.1 = 0 from congrFun h 0,
    show Real.cos r.1 = 0 from neg_eq_zero.mp (congrFun h 1)] at hsc
  norm_num at hsc
/-- The dual covector map `orientedLineCovector` is `C^n` for every `n : ℕ∞ω`. -/
theorem contDiff_orientedLineCovector {n : ℕ∞ω} : ContDiff ℝ n orientedLineCovector := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact Real.contDiff_sin.comp contDiff_fst
  · exact (Real.contDiff_cos.comp contDiff_fst).neg
  · exact contDiff_snd.neg
/-- The dual covector map `orientedLineCovector` is real analytic at every point. -/
theorem analyticAt_orientedLineCovector (r : ℝ × ℝ) : AnalyticAt ℝ orientedLineCovector r :=
  contDiff_orientedLineCovector.contDiffAt.analyticAt
/-- Incidence between an oriented line `r = (α, p)` and `q ∈ ℝ²`:
$q_0 \sin \alpha - q_1 \cos \alpha = p$. -/
def IsIncidentToRay (r : ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  q 0 * Real.sin r.1 - q 1 * Real.cos r.1 = r.2
lemma isIncidentToRay_def (r : ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    IsIncidentToRay r q = (q 0 * Real.sin r.1 - q 1 * Real.cos r.1 = r.2) := rfl
@[simp, grind =] lemma isIncidentToRay_iff (r : ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    IsIncidentToRay r q ↔ q 0 * Real.sin r.1 - q 1 * Real.cos r.1 = r.2 := Iff.rfl
/-- An affine point `q` is incident to `r` iff `affineToProj q` is orthogonal to
`orientedLineCovector r`. -/
theorem isIncidentToRay_iff_dotProduct_eq_zero (r : ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    IsIncidentToRay r q ↔
      dotProduct (orientedLineCovector r) (EuclideanGeometry.affineToProj q) = 0 := by
  rw [isIncidentToRay_iff, EuclideanGeometry.dotProduct_affineToProj,
    orientedLineCovector_zero, orientedLineCovector_one, orientedLineCovector_two]
  constructor <;> intro h <;> linarith
/-- Pencil of oriented lines through `O ∈ ℝ²`: `α ↦ (α, O 0 * sin α - O 1 * cos α)`. -/
noncomputable def rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : ℝ × ℝ :=
  (α, O 0 * Real.sin α - O 1 * Real.cos α)
lemma rayPencilCurve_def (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    rayPencilCurve O α = (α, O 0 * Real.sin α - O 1 * Real.cos α) := rfl
@[simp, grind =] lemma rayPencilCurve_fst (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    (rayPencilCurve O α).1 = α := rfl
@[simp, grind =] lemma rayPencilCurve_snd (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    (rayPencilCurve O α).2 = O 0 * Real.sin α - O 1 * Real.cos α := rfl
/-- Every ray on `rayPencilCurve O` is incident to `O`. -/
theorem isIncidentToRay_rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    IsIncidentToRay (rayPencilCurve O α) O := rfl
/-- Polar form of the ray pencil through $O = (r \cos \theta, r \sin \theta)$:
$p(\alpha) = r \sin(\alpha - \theta)$. -/
theorem rayPencilCurve_polar (r θ α : ℝ) :
    (rayPencilCurve (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) α).2 =
      r * Real.sin (α - θ) := by
  rw [rayPencilCurve_snd, Real.sin_sub]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- The ray pencil curve `rayPencilCurve O` is `C^n` for every `n : ℕ∞ω`. -/
theorem contDiff_rayPencilCurve {n : ℕ∞ω} (O : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (rayPencilCurve O) :=
  contDiff_id.prodMk
    ((contDiff_const.mul Real.contDiff_sin).sub (contDiff_const.mul Real.contDiff_cos))
/-- The ray pencil curve `rayPencilCurve O` is real analytic at every angle `α`. -/
theorem analyticAt_rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    AnalyticAt ℝ (rayPencilCurve O) α := (contDiff_rayPencilCurve O).contDiffAt.analyticAt
/-- The ray pencil curve `rayPencilCurve O` is regular everywhere. -/
theorem deriv_rayPencilCurve_ne_zero (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    deriv (rayPencilCurve O) α ≠ 0 := by
  have hd : HasDerivAt (rayPencilCurve O) (1, O 0 * Real.cos α - O 1 * -Real.sin α) α :=
    (hasDerivAt_id α).prodMk
      (((Real.hasDerivAt_sin α).const_mul (O 0)).sub ((Real.hasDerivAt_cos α).const_mul (O 1)))
  rw [hd.deriv]; intro h; have h1 := congrArg Prod.fst h; norm_num at h1
/-- Vertical pencil of parallel oriented lines with fixed direction `α₀`: `s ↦ (α₀, s)`. -/
def verticalPencilCurve (α₀ : ℝ) (s : ℝ) : ℝ × ℝ := (α₀, s)
lemma verticalPencilCurve_def (α₀ : ℝ) (s : ℝ) : verticalPencilCurve α₀ s = (α₀, s) := rfl
@[simp, grind =] lemma verticalPencilCurve_fst (α₀ : ℝ) (s : ℝ) :
    (verticalPencilCurve α₀ s).1 = α₀ := rfl
@[simp, grind =] lemma verticalPencilCurve_snd (α₀ : ℝ) (s : ℝ) :
    (verticalPencilCurve α₀ s).2 = s := rfl
/-- The vertical pencil curve `verticalPencilCurve α₀` is `C^n` for every `n : ℕ∞ω`. -/
theorem contDiff_verticalPencilCurve {n : ℕ∞ω} (α₀ : ℝ) : ContDiff ℝ n (verticalPencilCurve α₀) :=
  contDiff_const.prodMk contDiff_id
/-- The vertical pencil curve `verticalPencilCurve α₀` is real analytic at every `s`. -/
theorem analyticAt_verticalPencilCurve (α₀ s : ℝ) : AnalyticAt ℝ (verticalPencilCurve α₀) s :=
  (contDiff_verticalPencilCurve α₀).contDiffAt.analyticAt
/-- The vertical pencil curve `verticalPencilCurve α₀` is regular everywhere. -/
theorem deriv_verticalPencilCurve_ne_zero (α₀ s : ℝ) : deriv (verticalPencilCurve α₀) s ≠ 0 := by
  have hd : HasDerivAt (verticalPencilCurve α₀) (0, 1) s :=
    (hasDerivAt_const s α₀).prodMk (hasDerivAt_id s)
  rw [hd.deriv]; intro h; have h2 := congrArg Prod.snd h; norm_num at h2

end OrientedLinePencils

/-! ### 2. Projective and affine envelopes (caustics) -/
section CausticEnvelope

private lemma hasDerivAt_fst_comp {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    HasDerivAt (Prod.fst ∘ γ) (deriv γ s).1 s := hasFDerivAt_fst.comp_hasDerivAt s hγ.hasDerivAt

private lemma hasDerivAt_snd_comp {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    HasDerivAt (Prod.snd ∘ γ) (deriv γ s).2 s := hasFDerivAt_snd.comp_hasDerivAt s hγ.hasDerivAt

private lemma hasDerivAt_iteratedDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

private lemma contDiffAt_iteratedDeriv_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f : ℝ → E} {s : ℝ} (hf : ContDiffAt ℝ (n + 2) f s) :
    ContDiffAt ℝ n (iteratedDeriv 2 f) s := by
  rw [show iteratedDeriv 2 f = deriv (deriv f) from by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact (hf.derivWithin (by rw [add_assoc, one_add_one_eq_two])).derivWithin le_rfl

private lemma hasDerivAt_iteratedDeriv_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} (hf : ContDiffAt ℝ 3 f s) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f s) s := by
  have hd := ((contDiffAt_iteratedDeriv_two (n := 1) (hf.of_le (by norm_num))).differentiableAt
    one_ne_zero).hasDerivAt
  simpa only [← iteratedDeriv_succ (n := 2)] using hd

private lemma hasDerivAt_orientedLineCovector_comp {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    HasDerivAt (orientedLineCovector ∘ γ)
      ![deriv (Prod.fst ∘ γ) s * Real.cos (γ s).1,
        deriv (Prod.fst ∘ γ) s * Real.sin (γ s).1, -deriv (Prod.snd ∘ γ) s] s := by
  have hα := (hasDerivAt_fst_comp hγ).differentiableAt.hasDerivAt
  have hp := (hasDerivAt_snd_comp hγ).differentiableAt.hasDerivAt
  have hcos : HasDerivAt (-Real.cos ∘ (Prod.fst ∘ γ))
      (deriv (Prod.fst ∘ γ) s * Real.sin (γ s).1) s :=
    (((Real.hasDerivAt_cos (γ s).1).comp s hα).neg).congr_deriv (by ring)
  have hsin : HasDerivAt (Real.sin ∘ (Prod.fst ∘ γ))
      (deriv (Prod.fst ∘ γ) s * Real.cos (γ s).1) s :=
    ((Real.hasDerivAt_sin (γ s).1).comp s hα).congr_deriv (by ring)
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hsin
  · exact hcos
  · exact hp.neg

private lemma iteratedDeriv_two_prod_eq {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) :
    iteratedDeriv 2 γ s =
      (iteratedDeriv 2 (Prod.fst ∘ γ) s, iteratedDeriv 2 (Prod.snd ∘ γ) s) := by
  have h1 : deriv γ =ᶠ[𝓝 s] fun x ↦ (deriv (Prod.fst ∘ γ) x, deriv (Prod.snd ∘ γ) x) := by
    filter_upwards [hγ.eventually (by norm_num)] with x hγx
    have hd := hγx.differentiableAt (by norm_num)
    exact Prod.ext (hasDerivAt_fst_comp hd).deriv.symm (hasDerivAt_snd_comp hd).deriv.symm
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
  exact ((hasDerivAt_iteratedDeriv_one (contDiffAt_fst.comp s hγ)).prodMk
    (hasDerivAt_iteratedDeriv_one (contDiffAt_snd.comp s hγ))).deriv

private lemma iteratedDeriv_three_prod_eq {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 3 γ s) :
    iteratedDeriv 3 γ s =
      (iteratedDeriv 3 (Prod.fst ∘ γ) s, iteratedDeriv 3 (Prod.snd ∘ γ) s) := by
  have h2 : iteratedDeriv 2 γ =ᶠ[𝓝 s]
      fun x ↦ (iteratedDeriv 2 (Prod.fst ∘ γ) x, iteratedDeriv 2 (Prod.snd ∘ γ) x) := by
    filter_upwards [hγ.eventually (by norm_num)] with x hγx
    exact iteratedDeriv_two_prod_eq (hγx.of_le (by norm_num))
  rw [iteratedDeriv_succ (n := 2), h2.deriv_eq]
  exact ((hasDerivAt_iteratedDeriv_two (contDiffAt_fst.comp s hγ)).prodMk
    (hasDerivAt_iteratedDeriv_two (contDiffAt_snd.comp s hγ))).deriv
/-- Projective envelope (caustic) vector in $\mathbb{R}^3$ of `γ : ℝ → ℝ × ℝ` at `s`. -/
noncomputable def causticProj (γ : ℝ → ℝ × ℝ) (s : ℝ) : Fin 3 → ℝ :=
  ![deriv (Prod.snd ∘ γ) s * Real.cos (γ s).1 + (γ s).2 * deriv (Prod.fst ∘ γ) s * Real.sin (γ s).1,
    deriv (Prod.snd ∘ γ) s * Real.sin (γ s).1 - (γ s).2 * deriv (Prod.fst ∘ γ) s * Real.cos (γ s).1,
    deriv (Prod.fst ∘ γ) s]
lemma causticProj_def (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    causticProj γ s =
      ![deriv (Prod.snd ∘ γ) s * Real.cos (γ s).1 +
          (γ s).2 * deriv (Prod.fst ∘ γ) s * Real.sin (γ s).1,
        deriv (Prod.snd ∘ γ) s * Real.sin (γ s).1 -
          (γ s).2 * deriv (Prod.fst ∘ γ) s * Real.cos (γ s).1,
        deriv (Prod.fst ∘ γ) s] := rfl
@[simp, grind =] lemma causticProj_zero (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    causticProj γ s 0 = deriv (Prod.snd ∘ γ) s * Real.cos (γ s).1 +
      (γ s).2 * deriv (Prod.fst ∘ γ) s * Real.sin (γ s).1 := rfl
@[simp, grind =] lemma causticProj_one (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    causticProj γ s 1 = deriv (Prod.snd ∘ γ) s * Real.sin (γ s).1 -
      (γ s).2 * deriv (Prod.fst ∘ γ) s * Real.cos (γ s).1 := rfl
@[simp, grind =] lemma causticProj_two (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    causticProj γ s 2 = deriv (Prod.fst ∘ γ) s := rfl
/-- At a differentiable point `s` of `γ`, `causticProj γ s` equals
`orientedLineCovector (γ s) ⨯₃ deriv (orientedLineCovector ∘ γ) s`. -/
theorem causticProj_eq_crossProduct {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    causticProj γ s =
      crossProduct (orientedLineCovector (γ s)) (deriv (orientedLineCovector ∘ γ) s) := by
  rw [(hasDerivAt_orientedLineCovector_comp hγ).deriv]
  ext i; fin_cases i
  · simp [cross_apply]; ring
  · simp [cross_apply]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, causticProj_two, cross_apply,
      orientedLineCovector_zero, orientedLineCovector_one, Matrix.cons_val]
    linear_combination -deriv (Prod.fst ∘ γ) s * Real.sin_sq_add_cos_sq (γ s).1
/-- For a differentiable ray family `γ` with `deriv γ s ≠ 0`, `causticProj γ s` is nonzero. -/
theorem causticProj_ne_zero {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hγ' : deriv γ s ≠ 0) : causticProj γ s ≠ 0 := by
  intro hz
  have hα : deriv (Prod.fst ∘ γ) s = 0 := congrFun hz 2
  have h0 : deriv (Prod.snd ∘ γ) s * Real.cos (γ s).1 = 0 := by simpa [hα] using congrFun hz 0
  have h1 : deriv (Prod.snd ∘ γ) s * Real.sin (γ s).1 = 0 := by simpa [hα] using congrFun hz 1
  have hp : deriv (Prod.snd ∘ γ) s = 0 := sq_eq_zero_iff.mp <| by
    linear_combination -deriv (Prod.snd ∘ γ) s ^ 2 * Real.sin_sq_add_cos_sq (γ s).1 +
      deriv (Prod.snd ∘ γ) s * Real.sin (γ s).1 * h1 +
      deriv (Prod.snd ∘ γ) s * Real.cos (γ s).1 * h0
  exact hγ' (Prod.ext ((hasDerivAt_fst_comp hγ).deriv.symm.trans hα)
    ((hasDerivAt_snd_comp hγ).deriv.symm.trans hp))
/-- Incidence of `causticProj γ s` with the ray `γ s`:
`orientedLineCovector (γ s) ⬝ᵥ causticProj γ s = 0`. -/
theorem dotProduct_orientedLineCovector_causticProj (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    dotProduct (orientedLineCovector (γ s)) (causticProj γ s) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, orientedLineCovector_zero, orientedLineCovector_one,
    orientedLineCovector_two, causticProj_zero, causticProj_one, causticProj_two]
  linear_combination (γ s).2 * deriv (Prod.fst ∘ γ) s * Real.sin_sq_add_cos_sq (γ s).1

private lemma hasDerivAt_causticProj {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) :
    HasDerivAt (causticProj γ)
      ![(iteratedDeriv 2 (Prod.snd ∘ γ) s + (γ s).2 * deriv (Prod.fst ∘ γ) s ^ 2) *
          Real.cos (γ s).1 + (γ s).2 * iteratedDeriv 2 (Prod.fst ∘ γ) s * Real.sin (γ s).1,
        (iteratedDeriv 2 (Prod.snd ∘ γ) s + (γ s).2 * deriv (Prod.fst ∘ γ) s ^ 2) *
          Real.sin (γ s).1 - (γ s).2 * iteratedDeriv 2 (Prod.fst ∘ γ) s * Real.cos (γ s).1,
        iteratedDeriv 2 (Prod.fst ∘ γ) s] s := by
  have hα_cd := contDiffAt_fst.comp s hγ; have hp_cd := contDiffAt_snd.comp s hγ
  have hα1 := (hα_cd.differentiableAt (by norm_num)).hasDerivAt
  have hp1 := (hp_cd.differentiableAt (by norm_num)).hasDerivAt
  have hα2 := hasDerivAt_iteratedDeriv_one hα_cd; have hp2 := hasDerivAt_iteratedDeriv_one hp_cd
  have hcos : HasDerivAt (Real.cos ∘ (Prod.fst ∘ γ))
      (-Real.sin (γ s).1 * deriv (Prod.fst ∘ γ) s) s := (Real.hasDerivAt_cos (γ s).1).comp s hα1
  have hsin : HasDerivAt (Real.sin ∘ (Prod.fst ∘ γ))
      (Real.cos (γ s).1 * deriv (Prod.fst ∘ γ) s) s := (Real.hasDerivAt_sin (γ s).1).comp s hα1
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact ((hp2.mul hcos).add ((hp1.mul hα2).mul hsin)).congr_deriv
      (by dsimp [Function.comp_apply]; ring)
  · exact ((hp2.mul hsin).sub ((hp1.mul hα2).mul hcos)).congr_deriv
      (by dsimp [Function.comp_apply]; ring)
  · exact hα2
/-- First-order tangency of `causticProj γ` to the generating ray for a `C²` curve `γ`:
`orientedLineCovector (γ s) ⬝ᵥ deriv (causticProj γ) s = 0`. -/
theorem dotProduct_orientedLineCovector_deriv_causticProj {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) :
    dotProduct (orientedLineCovector (γ s)) (deriv (causticProj γ) s) = 0 := by
  rw [(hasDerivAt_causticProj hγ).deriv]
  simp only [dotProduct, Fin.sum_univ_three, orientedLineCovector_zero, orientedLineCovector_one,
    orientedLineCovector_two, Matrix.cons_val]
  linear_combination (γ s).2 * iteratedDeriv 2 (Prod.fst ∘ γ) s * Real.sin_sq_add_cos_sq (γ s).1
/-- Reparametrization covariance of `causticProj`: composing with `ψ` scales `causticProj` by
`deriv ψ u₀`. -/
theorem causticProj_comp {γ : ℝ → ℝ × ℝ} {ψ : ℝ → ℝ} {u₀ : ℝ}
    (hγ : DifferentiableAt ℝ γ (ψ u₀)) (hψ : DifferentiableAt ℝ ψ u₀) :
    causticProj (γ ∘ ψ) u₀ = deriv ψ u₀ • causticProj γ (ψ u₀) := by
  have hfst := deriv_comp u₀ (hasDerivAt_fst_comp hγ).differentiableAt hψ
  have hsnd := deriv_comp u₀ (hasDerivAt_snd_comp hγ).differentiableAt hψ
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, causticProj_zero, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    rw [show deriv (Prod.fst ∘ γ ∘ ψ) u₀ = _ from hfst,
      show deriv (Prod.snd ∘ γ ∘ ψ) u₀ = _ from hsnd]; ring
  · simp only [Fin.mk_one, Fin.isValue, causticProj_one, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    rw [show deriv (Prod.fst ∘ γ ∘ ψ) u₀ = _ from hfst,
      show deriv (Prod.snd ∘ γ ∘ ψ) u₀ = _ from hsnd]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, causticProj_two, Pi.smul_apply, smul_eq_mul]
    rw [show deriv (Prod.fst ∘ γ ∘ ψ) u₀ = _ from hfst]; ring
/-- Curves with matching 1-jets have proportionally scaled projective caustics. -/
theorem causticProj_eq_smul_of_matchingOneJet {γ₁ γ₂ : ℝ → ℝ × ℝ} {s₁ s₂ c : ℝ}
    (hγ₁ : DifferentiableAt ℝ γ₁ s₁) (hγ₂ : DifferentiableAt ℝ γ₂ s₂)
    (h0 : γ₁ s₁ = γ₂ s₂) (h1 : deriv γ₁ s₁ = c • deriv γ₂ s₂) :
    causticProj γ₁ s₁ = c • causticProj γ₂ s₂ := by
  have hfst : deriv (Prod.fst ∘ γ₁) s₁ = c * deriv (Prod.fst ∘ γ₂) s₂ := by
    rw [(hasDerivAt_fst_comp hγ₁).deriv, (hasDerivAt_fst_comp hγ₂).deriv, h1]; simp
  have hsnd : deriv (Prod.snd ∘ γ₁) s₁ = c * deriv (Prod.snd ∘ γ₂) s₂ := by
    rw [(hasDerivAt_snd_comp hγ₁).deriv, (hasDerivAt_snd_comp hγ₂).deriv, h1]; simp
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, causticProj_zero, Pi.smul_apply, smul_eq_mul,
      h0, hfst, hsnd]; ring
  · simp only [Fin.mk_one, Fin.isValue, causticProj_one, Pi.smul_apply, smul_eq_mul,
      h0, hfst, hsnd]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, causticProj_two, Pi.smul_apply, smul_eq_mul, hfst]
/-- If `γ` is `C^{n+1}` at `s₀`, then `causticProj γ` is `C^n` at `s₀`. -/
theorem contDiffAt_causticProj {n : ℕ∞ω} {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ (n + 1) γ s₀) : ContDiffAt ℝ n (causticProj γ) s₀ := by
  have hα := contDiffAt_fst.comp s₀ hγ; have hp := contDiffAt_snd.comp s₀ hγ
  have hcos := Real.contDiff_cos.contDiffAt.comp s₀ (hα.of_le le_self_add)
  have hsin := Real.contDiff_sin.contDiffAt.comp s₀ (hα.of_le le_self_add)
  rw [contDiffAt_pi]; intro i; fin_cases i
  · exact ((hp.derivWithin le_rfl).mul hcos).add
      (((hp.of_le le_self_add).mul (hα.derivWithin le_rfl)).mul hsin)
  · exact ((hp.derivWithin le_rfl).mul hsin).sub
      (((hp.of_le le_self_add).mul (hα.derivWithin le_rfl)).mul hcos)
  · exact hα.derivWithin le_rfl
/-- If `γ` is real analytic at `s₀`, then `causticProj γ` is real analytic at `s₀`. -/
theorem analyticAt_causticProj {γ : ℝ → ℝ × ℝ} {s₀ : ℝ} (hγ : AnalyticAt ℝ γ s₀) :
    AnalyticAt ℝ (causticProj γ) s₀ := by
  have hα : AnalyticAt ℝ (Prod.fst ∘ γ) s₀ := contDiff_fst.contDiffAt.analyticAt.comp hγ
  have hp : AnalyticAt ℝ (Prod.snd ∘ γ) s₀ := contDiff_snd.contDiffAt.analyticAt.comp hγ
  rw [analyticAt_pi_iff]; intro i; fin_cases i
  · exact (hp.deriv.mul (Real.analyticAt_cos.comp hα)).add
      ((hp.mul hα.deriv).mul (Real.analyticAt_sin.comp hα))
  · exact (hp.deriv.mul (Real.analyticAt_sin.comp hα)).sub
      ((hp.mul hα.deriv).mul (Real.analyticAt_cos.comp hα))
  · exact hα.deriv
/-- Affine envelope (caustic) point in $\mathbb{R}^2$ of `γ : ℝ → ℝ × ℝ` at `s`. -/
noncomputable def causticAffine (γ : ℝ → ℝ × ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(γ s).2 * Real.sin (γ s).1 +
        (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.cos (γ s).1,
      -(γ s).2 * Real.cos (γ s).1 +
        (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.sin (γ s).1]
lemma causticAffine_def (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    causticAffine γ s = WithLp.toLp 2
      ![(γ s).2 * Real.sin (γ s).1 +
          (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.cos (γ s).1,
        -(γ s).2 * Real.cos (γ s).1 +
          (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.sin (γ s).1] := rfl
@[simp, grind =] lemma causticAffine_zero (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    causticAffine γ s 0 = (γ s).2 * Real.sin (γ s).1 +
      (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.cos (γ s).1 := rfl
@[simp, grind =] lemma causticAffine_one (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    causticAffine γ s 1 = -(γ s).2 * Real.cos (γ s).1 +
      (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.sin (γ s).1 := rfl
/-- When `deriv (Prod.fst ∘ γ) s ≠ 0`, `causticProj γ s` equals
`deriv (Prod.fst ∘ γ) s • EuclideanGeometry.affineToProj (causticAffine γ s)`. -/
theorem causticProj_eq_smul_affineToProj {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hα' : deriv (Prod.fst ∘ γ) s ≠ 0) :
    causticProj γ s =
      deriv (Prod.fst ∘ γ) s • EuclideanGeometry.affineToProj (causticAffine γ s) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, causticProj_zero, Pi.smul_apply, smul_eq_mul,
      EuclideanGeometry.affineToProj_zero, causticAffine_zero]; field_simp [hα']; ring
  · simp only [Fin.mk_one, Fin.isValue, causticProj_one, Pi.smul_apply, smul_eq_mul,
      EuclideanGeometry.affineToProj_one, causticAffine_one]; field_simp [hα']; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, causticProj_two, Pi.smul_apply, smul_eq_mul,
      EuclideanGeometry.affineToProj_two, mul_one]
/-- The affine caustic point `causticAffine γ s` is incident to the ray `γ s`. -/
theorem isIncidentToRay_causticAffine (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    IsIncidentToRay (γ s) (causticAffine γ s) := by
  rw [isIncidentToRay_iff, causticAffine_zero, causticAffine_one]
  linear_combination (γ s).2 * Real.sin_sq_add_cos_sq (γ s).1

private lemma deriv_rayPencilCurve_snd (O : EuclideanSpace ℝ (Fin 2)) :
    deriv (Prod.snd ∘ rayPencilCurve O) = fun α ↦ O 0 * Real.cos α + O 1 * Real.sin α := by
  ext α
  have hd : HasDerivAt (Prod.snd ∘ rayPencilCurve O) (O 0 * Real.cos α - O 1 * -Real.sin α) α :=
    ((Real.hasDerivAt_sin α).const_mul (O 0)).sub ((Real.hasDerivAt_cos α).const_mul (O 1))
  rw [hd.deriv]; ring
/-- The affine caustic of the ray pencil through `O` is constantly `O`. -/
theorem causticAffine_rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    causticAffine (rayPencilCurve O) α = O := by
  have hfst : deriv (Prod.fst ∘ rayPencilCurve O) α = 1 := deriv_id α
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, causticAffine_zero, rayPencilCurve_fst,
      rayPencilCurve_snd, hfst, deriv_rayPencilCurve_snd, div_one]
    linear_combination O 0 * Real.sin_sq_add_cos_sq α
  · simp only [Fin.mk_one, Fin.isValue, causticAffine_one, rayPencilCurve_fst,
      rayPencilCurve_snd, hfst, deriv_rayPencilCurve_snd, div_one]
    linear_combination O 1 * Real.sin_sq_add_cos_sq α
/-- Reparametrization invariance of `causticAffine` under regular reparametrizations. -/
theorem causticAffine_comp {γ : ℝ → ℝ × ℝ} {ψ : ℝ → ℝ} {u₀ : ℝ}
    (hγ : DifferentiableAt ℝ γ (ψ u₀)) (hψ : DifferentiableAt ℝ ψ u₀)
    (hψ' : deriv ψ u₀ ≠ 0) : causticAffine (γ ∘ ψ) u₀ = causticAffine γ (ψ u₀) := by
  have hfst := deriv_comp u₀ (hasDerivAt_fst_comp hγ).differentiableAt hψ
  have hsnd := deriv_comp u₀ (hasDerivAt_snd_comp hγ).differentiableAt hψ
  have hdiv : deriv (Prod.snd ∘ γ ∘ ψ) u₀ / deriv (Prod.fst ∘ γ ∘ ψ) u₀ =
      deriv (Prod.snd ∘ γ) (ψ u₀) / deriv (Prod.fst ∘ γ) (ψ u₀) := by
    rw [show deriv (Prod.snd ∘ γ ∘ ψ) u₀ = _ from hsnd,
      show deriv (Prod.fst ∘ γ ∘ ψ) u₀ = _ from hfst, mul_div_mul_right _ _ hψ']
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, causticAffine_zero, causticAffine_one,
      Function.comp_apply, hdiv]
/-- If `γ` is real analytic at `s₀` and `deriv (Prod.fst ∘ γ) s₀ ≠ 0`, then `causticAffine γ` is
real analytic at `s₀`. -/
theorem analyticAt_causticAffine {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : AnalyticAt ℝ γ s₀) (hα' : deriv (Prod.fst ∘ γ) s₀ ≠ 0) :
    AnalyticAt ℝ (causticAffine γ) s₀ := by
  have hα : AnalyticAt ℝ (Prod.fst ∘ γ) s₀ := contDiff_fst.contDiffAt.analyticAt.comp hγ
  have hp : AnalyticAt ℝ (Prod.snd ∘ γ) s₀ := contDiff_snd.contDiffAt.analyticAt.comp hγ
  have hq := hp.deriv.div hα.deriv hα'
  have hpi : AnalyticAt ℝ (fun s ↦
      ![(γ s).2 * Real.sin (γ s).1 +
          (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.cos (γ s).1,
        -(γ s).2 * Real.cos (γ s).1 +
          (deriv (Prod.snd ∘ γ) s / deriv (Prod.fst ∘ γ) s) * Real.sin (γ s).1]) s₀ := by
    rw [analyticAt_pi_iff]; intro i; fin_cases i
    · exact (hp.mul (Real.analyticAt_sin.comp hα)).add (hq.mul (Real.analyticAt_cos.comp hα))
    · exact (hp.neg.mul (Real.analyticAt_cos.comp hα)).add (hq.mul (Real.analyticAt_sin.comp hα))
  exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.analyticAt _).comp hpi

end CausticEnvelope

/-! ### 3. Projective Wronskian, cusp determinants, and inflection points -/
section InflectionWronskian
/-- Projective Wronskian $W_\gamma(s) = p'' \alpha' - p' \alpha'' + p (\alpha')^3$ of `γ`. -/
noncomputable def rayCurveWronskian (γ : ℝ → ℝ × ℝ) (s : ℝ) : ℝ :=
  iteratedDeriv 2 (Prod.snd ∘ γ) s * deriv (Prod.fst ∘ γ) s -
    deriv (Prod.snd ∘ γ) s * iteratedDeriv 2 (Prod.fst ∘ γ) s +
    (γ s).2 * (deriv (Prod.fst ∘ γ) s) ^ 3
lemma rayCurveWronskian_def (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    rayCurveWronskian γ s =
      iteratedDeriv 2 (Prod.snd ∘ γ) s * deriv (Prod.fst ∘ γ) s -
        deriv (Prod.snd ∘ γ) s * iteratedDeriv 2 (Prod.fst ∘ γ) s +
        (γ s).2 * (deriv (Prod.fst ∘ γ) s) ^ 3 := rfl
@[simp, grind =] lemma rayCurveWronskian_apply (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    rayCurveWronskian γ s =
      iteratedDeriv 2 (Prod.snd ∘ γ) s * deriv (Prod.fst ∘ γ) s -
        deriv (Prod.snd ∘ γ) s * iteratedDeriv 2 (Prod.fst ∘ γ) s +
        (γ s).2 * (deriv (Prod.fst ∘ γ) s) ^ 3 := rfl

private lemma iteratedDeriv_two_rayPencilCurve_snd (O : EuclideanSpace ℝ (Fin 2)) :
    iteratedDeriv 2 (Prod.snd ∘ rayPencilCurve O) = fun α ↦ -(rayPencilCurve O α).2 := by
  ext α
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_rayPencilCurve_snd]
  have hd : HasDerivAt (fun x ↦ O 0 * Real.cos x + O 1 * Real.sin x)
      (O 0 * (-Real.sin α) + O 1 * Real.cos α) α :=
    ((Real.hasDerivAt_cos α).const_mul (O 0)).add ((Real.hasDerivAt_sin α).const_mul (O 1))
  rw [show deriv (fun x ↦ O 0 * Real.cos x + O 1 * Real.sin x) α = _ from hd.deriv,
    rayPencilCurve_snd]; ring

private lemma iteratedDeriv_three_rayPencilCurve_snd (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    iteratedDeriv 3 (Prod.snd ∘ rayPencilCurve O) α = -deriv (Prod.snd ∘ rayPencilCurve O) α := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_rayPencilCurve_snd]; exact deriv.fun_neg
/-- Every affine ray pencil curve has identically vanishing `rayCurveWronskian`. -/
theorem rayCurveWronskian_rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    rayCurveWronskian (rayPencilCurve O) α = 0 := by
  have h1 : deriv (Prod.fst ∘ rayPencilCurve O) α = 1 := deriv_id α
  have h2 : iteratedDeriv 2 (Prod.fst ∘ rayPencilCurve O) α = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; change deriv (deriv id) α = 0; simp
  rw [rayCurveWronskian_apply, h1, h2, iteratedDeriv_two_rayPencilCurve_snd]; ring
/-- Every vertical pencil curve has identically vanishing `rayCurveWronskian`. -/
theorem rayCurveWronskian_verticalPencilCurve (α₀ s : ℝ) :
    rayCurveWronskian (verticalPencilCurve α₀) s = 0 := by
  have h1 : deriv (Prod.fst ∘ verticalPencilCurve α₀) s = 0 := deriv_const s α₀
  have h2 : iteratedDeriv 2 (Prod.fst ∘ verticalPencilCurve α₀) s = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; change deriv (deriv (fun _ ↦ α₀)) s = 0; simp
  rw [rayCurveWronskian_apply, h1, h2]; ring
/-- Reparametrization transformation of `rayCurveWronskian`: composing with a `C²` map `ψ` scales
`rayCurveWronskian` by `(deriv ψ u₀) ^ 3`. -/
theorem rayCurveWronskian_comp {γ : ℝ → ℝ × ℝ} {ψ : ℝ → ℝ} {u₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (ψ u₀)) (hψ : ContDiffAt ℝ 2 ψ u₀) :
    rayCurveWronskian (γ ∘ ψ) u₀ = (deriv ψ u₀) ^ 3 * rayCurveWronskian γ (ψ u₀) := by
  have hα := contDiffAt_fst.comp (ψ u₀) hγ; have hp := contDiffAt_snd.comp (ψ u₀) hγ
  have hα1 := deriv_comp u₀ (hα.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num))
  have hp1 := deriv_comp u₀ (hp.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num))
  have hα2 := iteratedDeriv_comp_two hα hψ; have hp2 := iteratedDeriv_comp_two hp hψ
  change iteratedDeriv 2 ((Prod.snd ∘ γ) ∘ ψ) u₀ * deriv ((Prod.fst ∘ γ) ∘ ψ) u₀ -
      deriv ((Prod.snd ∘ γ) ∘ ψ) u₀ * iteratedDeriv 2 ((Prod.fst ∘ γ) ∘ ψ) u₀ +
      (γ (ψ u₀)).2 * deriv ((Prod.fst ∘ γ) ∘ ψ) u₀ ^ 3 =
    deriv ψ u₀ ^ 3 * (iteratedDeriv 2 (Prod.snd ∘ γ) (ψ u₀) * deriv (Prod.fst ∘ γ) (ψ u₀) -
      deriv (Prod.snd ∘ γ) (ψ u₀) * iteratedDeriv 2 (Prod.fst ∘ γ) (ψ u₀) +
      (γ (ψ u₀)).2 * deriv (Prod.fst ∘ γ) (ψ u₀) ^ 3)
  rw [hα1, hp1, hα2, hp2]; ring
/-- Projective Wronskian identity for `C²` curves `γ`:
`causticProj γ s ⨯₃ deriv (causticProj γ) s = -rayCurveWronskian γ s • orientedLineCovector (γ s)`.
-/
theorem crossProduct_causticProj_deriv {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) :
    crossProduct (causticProj γ s) (deriv (causticProj γ) s) =
      -rayCurveWronskian γ s • orientedLineCovector (γ s) := by
  rw [(hasDerivAt_causticProj hγ).deriv]
  ext i; fin_cases i
  · simp [cross_apply]; ring
  · simp [cross_apply]; ring
  · have hW : rayCurveWronskian γ s =
        iteratedDeriv 2 (Prod.snd ∘ γ) s * deriv (Prod.fst ∘ γ) s -
          deriv (Prod.snd ∘ γ) s * iteratedDeriv 2 (Prod.fst ∘ γ) s +
          (γ s).2 * (deriv (Prod.fst ∘ γ) s) ^ 3 := rfl
    simp only [Fin.reduceFinMk, Fin.isValue, cross_apply, causticProj_zero, causticProj_one,
      Matrix.cons_val, Pi.smul_apply, smul_eq_mul, orientedLineCovector_two]
    rw [hW]
    linear_combination (γ s).2 * (iteratedDeriv 2 (Prod.snd ∘ γ) s * deriv (Prod.fst ∘ γ) s -
      deriv (Prod.snd ∘ γ) s * iteratedDeriv 2 (Prod.fst ∘ γ) s +
      (γ s).2 * deriv (Prod.fst ∘ γ) s ^ 3) * Real.sin_sq_add_cos_sq (γ s).1
/-- Derivative of the affine caustic: when `γ` is `C²` at `s` and `deriv (Prod.fst ∘ γ) s ≠ 0`,
`causticAffine γ` has derivative
`(rayCurveWronskian γ s / (deriv (Prod.fst ∘ γ) s) ^ 2) • ![cos α, sin α]`. -/
theorem hasDerivAt_causticAffine {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) (hα' : deriv (Prod.fst ∘ γ) s ≠ 0) :
    HasDerivAt (causticAffine γ)
      ((rayCurveWronskian γ s / (deriv (Prod.fst ∘ γ) s) ^ 2) •
        WithLp.toLp 2 ![Real.cos (γ s).1, Real.sin (γ s).1]) s := by
  have hα_cd := contDiffAt_fst.comp s hγ; have hp_cd := contDiffAt_snd.comp s hγ
  have hα1 := (hα_cd.differentiableAt (by norm_num)).hasDerivAt
  have hp1 := (hp_cd.differentiableAt (by norm_num)).hasDerivAt
  have hdiv := (hasDerivAt_iteratedDeriv_one hp_cd).div (hasDerivAt_iteratedDeriv_one hα_cd) hα'
  have hcos : HasDerivAt (Real.cos ∘ (Prod.fst ∘ γ))
      (-Real.sin (γ s).1 * deriv (Prod.fst ∘ γ) s) s := (Real.hasDerivAt_cos (γ s).1).comp s hα1
  have hsin : HasDerivAt (Real.sin ∘ (Prod.fst ∘ γ))
      (Real.cos (γ s).1 * deriv (Prod.fst ∘ γ) s) s := (Real.hasDerivAt_sin (γ s).1).comp s hα1
  have hpi : HasDerivAt (fun x ↦
      ![(γ x).2 * Real.sin (γ x).1 +
          (deriv (Prod.snd ∘ γ) x / deriv (Prod.fst ∘ γ) x) * Real.cos (γ x).1,
        -(γ x).2 * Real.cos (γ x).1 +
          (deriv (Prod.snd ∘ γ) x / deriv (Prod.fst ∘ γ) x) * Real.sin (γ x).1])
      ((rayCurveWronskian γ s / (deriv (Prod.fst ∘ γ) s) ^ 2) •
        ![Real.cos (γ s).1, Real.sin (γ s).1]) s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact ((hp1.mul hsin).add (hdiv.mul hcos)).congr_deriv (by
        dsimp [rayCurveWronskian_apply]; field_simp [hα']; ring)
    · exact ((hp1.neg.mul hcos).add (hdiv.mul hsin)).congr_deriv (by
        dsimp [rayCurveWronskian_apply]; field_simp [hα']; ring)
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  exact (e.hasFDerivAt.comp_hasDerivAt s hpi).congr_deriv (map_smul e _ _)
/-- Explicit derivative value of `causticAffine γ` at a `C²` point with
`deriv (Prod.fst ∘ γ) s ≠ 0`. -/
theorem deriv_causticAffine {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) (hα' : deriv (Prod.fst ∘ γ) s ≠ 0) :
    deriv (causticAffine γ) s =
      (rayCurveWronskian γ s / (deriv (Prod.fst ∘ γ) s) ^ 2) •
        WithLp.toLp 2 ![Real.cos (γ s).1, Real.sin (γ s).1] :=
  (hasDerivAt_causticAffine hγ hα').deriv

private lemma hasDerivAt_rayCurveWronskian {γ : ℝ → ℝ × ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 3 γ s) :
    HasDerivAt (rayCurveWronskian γ)
      (iteratedDeriv 3 (Prod.snd ∘ γ) s * deriv (Prod.fst ∘ γ) s -
        deriv (Prod.snd ∘ γ) s * iteratedDeriv 3 (Prod.fst ∘ γ) s +
        deriv (Prod.snd ∘ γ) s * deriv (Prod.fst ∘ γ) s ^ 3 +
        3 * (γ s).2 * deriv (Prod.fst ∘ γ) s ^ 2 * iteratedDeriv 2 (Prod.fst ∘ γ) s) s := by
  have hα := contDiffAt_fst.comp s hγ; have hp := contDiffAt_snd.comp s hγ
  have hα2 := hasDerivAt_iteratedDeriv_one (hα.of_le (by norm_num))
  have hp2 := hasDerivAt_iteratedDeriv_one (hp.of_le (by norm_num))
  have hα3 := hasDerivAt_iteratedDeriv_two hα; have hp3 := hasDerivAt_iteratedDeriv_two hp
  have hp1 := (hp.differentiableAt (by norm_num)).hasDerivAt
  have hpow : HasDerivAt (fun x ↦ deriv (Prod.fst ∘ γ) x ^ 3)
      (3 * deriv (Prod.fst ∘ γ) s ^ 2 * iteratedDeriv 2 (Prod.fst ∘ γ) s) s :=
    (HasDerivAt.pow hα2 3).congr_deriv (by norm_num)
  exact (((hp3.mul hα2).sub (hp2.mul hα3)).add (hp1.mul hpow)).congr_deriv
    (by dsimp [Function.comp_apply]; ring)

private lemma contDiffAt_rayCurveWronskian {n : ℕ∞ω} {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ (n + 2) γ s) : ContDiffAt ℝ n (rayCurveWronskian γ) s := by
  have hα := contDiffAt_fst.comp s hγ; have hp := contDiffAt_snd.comp s hγ
  have hα1 := (hα.derivWithin (by rw [add_assoc, one_add_one_eq_two])).of_le le_self_add
  have hp1 := (hp.derivWithin (by rw [add_assoc, one_add_one_eq_two])).of_le le_self_add
  exact (((contDiffAt_iteratedDeriv_two hp).mul hα1).sub
    (hp1.mul (contDiffAt_iteratedDeriv_two hα))).add ((hp.of_le le_self_add).mul (hα1.pow 3))

private lemma hasDerivAt_crossProduct {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun x ↦ crossProduct (f x) (g x))
      (crossProduct f' (g s) + crossProduct (f s) g') s := by
  rw [hasDerivAt_pi] at hf hg ⊢; intro i; fin_cases i
  · exact (((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))).congr_deriv (by simp [cross_apply]; ring)
  · exact (((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))).congr_deriv (by simp [cross_apply]; ring)
  · exact (((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))).congr_deriv (by simp [cross_apply]; ring)

private lemma hasDerivAt_dotProduct_const {u : Fin 3 → ℝ} {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ}
    {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun x ↦ dotProduct u (f x)) (dotProduct u f') s := by
  rw [hasDerivAt_pi] at hf; simp only [dotProduct, Fin.sum_univ_three]
  exact (((hf 0).const_mul (u 0)).add ((hf 1).const_mul (u 1))).add ((hf 2).const_mul (u 2))

private lemma contDiffAt_dotProduct_const {n : ℕ∞ω} {u : Fin 3 → ℝ} {f : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) : ContDiffAt ℝ n (fun x ↦ dotProduct u (f x)) s := by
  rw [contDiffAt_pi] at hf; simp only [dotProduct, Fin.sum_univ_three]
  exact ((contDiffAt_const.mul (hf 0)).add (contDiffAt_const.mul (hf 1))).add
    (contDiffAt_const.mul (hf 2))
/-- **Projective cusp-determinant formula.** Let `γ` be `C⁴` at `s₀` with
`rayCurveWronskian γ s₀ = 0`, and `u : Fin 3 → ℝ` satisfy `u ⬝ᵥ causticProj γ s₀ = 1`.
For `Etilde s := (u ⬝ᵥ causticProj γ s)⁻¹ • causticProj γ s`, `deriv Etilde s₀ = 0` and
`Etilde s₀ ⬝ᵥ (iteratedDeriv 2 Etilde s₀ ⨯₃ iteratedDeriv 3 Etilde s₀) =
  2 * (deriv (rayCurveWronskian γ) s₀) ^ 2`. -/
theorem causticProj_normalized_cusp_det {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 4 γ s₀) (hW : rayCurveWronskian γ s₀ = 0)
    (u : Fin 3 → ℝ) (hu : dotProduct u (causticProj γ s₀) = 1) :
    let Etilde : ℝ → Fin 3 → ℝ := fun s ↦ (dotProduct u (causticProj γ s))⁻¹ • causticProj γ s
    deriv Etilde s₀ = 0 ∧
      dotProduct (Etilde s₀)
        (crossProduct (iteratedDeriv 2 Etilde s₀) (iteratedDeriv 3 Etilde s₀)) =
        2 * (deriv (rayCurveWronskian γ) s₀) ^ 2 := by
  intro Etilde
  set E := causticProj γ; set φ : ℝ → ℝ := fun s ↦ (dotProduct u (E s))⁻¹
  set ℓ := orientedLineCovector ∘ γ
  set g : ℝ → ℝ := fun s ↦ -(φ s) ^ 2 * rayCurveWronskian γ s
  set F : ℝ → Fin 3 → ℝ := fun s ↦ crossProduct (Etilde s) (deriv Etilde s)
  have hE_cd : ContDiffAt ℝ 3 E s₀ := contDiffAt_causticProj (n := 3) (hγ.of_le (by norm_num))
  have hφ_cd : ContDiffAt ℝ 3 φ s₀ :=
    (contDiffAt_dotProduct_const hE_cd).inv (by rw [hu]; exact one_ne_zero)
  have hEt_cd : ContDiffAt ℝ 3 Etilde s₀ := hφ_cd.smul hE_cd
  have hφ0 : φ s₀ = 1 := by simp [φ, E, hu]
  have hEt0 : Etilde s₀ = E s₀ := by simp [Etilde, E, hu]
  have hW_cd := contDiffAt_rayCurveWronskian (n := 2) (hγ.of_le (by norm_num))
  have hg_cd : ContDiffAt ℝ 2 g s₀ := ((hφ_cd.of_le (by norm_num)).pow 2).neg.mul hW_cd
  have hℓ_cd : ContDiffAt ℝ 2 ℓ s₀ :=
    contDiff_orientedLineCovector.contDiffAt.comp s₀ (hγ.of_le (by norm_num))
  have hF_eq : F =ᶠ[𝓝 s₀] fun s ↦ g s • ℓ s := by
    filter_upwards [hE_cd.eventually (by norm_num), hφ_cd.eventually (by norm_num),
      hγ.eventually (by norm_num)] with s hEs hφs hγs
    have hEt' : deriv Etilde s = φ s • deriv E s + deriv φ s • E s :=
      ((hφs.differentiableAt (by norm_num)).hasDerivAt.smul
        (hEs.differentiableAt (by norm_num)).hasDerivAt).deriv
    change crossProduct (φ s • E s) (deriv Etilde s) = g s • ℓ s
    rw [hEt', map_add, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, cross_self, smul_zero, smul_zero, add_zero, smul_smul,
      crossProduct_causticProj_deriv (hγs.of_le (by norm_num)), smul_smul]
    congr 1; simp only [g]; ring
  have hg0 : g s₀ = 0 := by simp only [g, hW, mul_zero]
  have hg' : deriv g s₀ = -deriv (rayCurveWronskian γ) s₀ := by
    have h1 : HasDerivAt (fun s ↦ -(φ s) ^ 2) (-(2 * φ s₀ * deriv φ s₀)) s₀ :=
      ((hφ_cd.differentiableAt (by norm_num)).hasDerivAt.pow 2).neg.congr_deriv (by norm_num)
    have h2 : HasDerivAt g _ s₀ := h1.mul (hW_cd.differentiableAt (by norm_num)).hasDerivAt
    rw [h2.deriv, hW, hφ0]; ring
  have huEt_ev : (fun s ↦ dotProduct u (Etilde s)) =ᶠ[𝓝 s₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(contDiffAt_dotProduct_const hE_cd).continuousAt.eventually_ne
      (by rw [hu]; exact one_ne_zero)] with s hs
    change dotProduct u ((dotProduct u (E s))⁻¹ • E s) = 1
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hs]
  have huEt' : dotProduct u (deriv Etilde s₀) = 0 := by
    rw [← (hasDerivAt_dotProduct_const (hEt_cd.differentiableAt (by norm_num)).hasDerivAt).deriv,
      huEt_ev.deriv_eq, deriv_const]
  have hEt'_zero : deriv Etilde s₀ = 0 := by
    have hF0 : crossProduct (Etilde s₀) (deriv Etilde s₀) = 0 := by
      change F s₀ = 0; rw [hF_eq.eq_of_nhds, hg0, zero_smul]
    have hbac := cross_cross_eq_smul_sub_smul' u (Etilde s₀) (deriv Etilde s₀)
    rw [hF0, map_zero, huEt', zero_smul, zero_sub, dotProduct_comm (Etilde s₀) u, hEt0, hu,
      one_smul] at hbac
    exact neg_eq_zero.mp hbac.symm
  have hF_deriv_ev :
      deriv F =ᶠ[𝓝 s₀] fun s ↦ crossProduct (Etilde s) (iteratedDeriv 2 Etilde s) := by
    filter_upwards [hEt_cd.eventually (by norm_num)] with s hEts
    have hcr := (hasDerivAt_crossProduct (hEts.differentiableAt (by norm_num)).hasDerivAt
      (hasDerivAt_iteratedDeriv_one (hEts.of_le (by norm_num)))).deriv
    change deriv F s = _; rw [hcr, cross_self, zero_add]
  have hF2_lhs : iteratedDeriv 2 F s₀ = crossProduct (Etilde s₀) (iteratedDeriv 3 Etilde s₀) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hF_deriv_ev.deriv_eq,
      (hasDerivAt_crossProduct (hEt_cd.differentiableAt (by norm_num)).hasDerivAt
        (hasDerivAt_iteratedDeriv_two hEt_cd)).deriv, hEt'_zero, map_zero, LinearMap.zero_apply,
      zero_add]
  have hF1_rhs_ev : deriv F =ᶠ[𝓝 s₀] fun s ↦ g s • deriv ℓ s + deriv g s • ℓ s := by
    filter_upwards [hF_eq.eventuallyEq_nhds, hg_cd.eventually (by norm_num),
      hℓ_cd.eventually (by norm_num)] with s hFs hgs hℓs
    rw [hFs.deriv_eq]
    exact ((hgs.differentiableAt (by norm_num)).hasDerivAt.smul
      (hℓs.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hF1_rhs : deriv F s₀ = -deriv (rayCurveWronskian γ) s₀ • ℓ s₀ := by
    rw [hF1_rhs_ev.eq_of_nhds, hg', hg0, zero_smul, zero_add]
  have hF2_rhs : iteratedDeriv 2 F s₀ =
      iteratedDeriv 2 g s₀ • ℓ s₀ + (2 * deriv g s₀) • deriv ℓ s₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hF1_rhs_ev.deriv_eq]
    have hsum := ((hg_cd.differentiableAt (by norm_num)).hasDerivAt.smul
      (hasDerivAt_iteratedDeriv_one hℓ_cd)).add
      ((hasDerivAt_iteratedDeriv_one hg_cd).smul (hℓ_cd.differentiableAt (by norm_num)).hasDerivAt)
    rw [show deriv (fun s ↦ g s • deriv ℓ s + deriv g s • ℓ s) s₀ =
      deriv (g • deriv ℓ + deriv g • ℓ) s₀ from rfl, hsum.deriv, hg0, zero_smul, zero_add]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hquad : crossProduct (deriv F s₀) (iteratedDeriv 2 F s₀) =
      dotProduct (Etilde s₀)
        (crossProduct (iteratedDeriv 2 Etilde s₀) (iteratedDeriv 3 Etilde s₀)) • Etilde s₀ := by
    rw [hF_deriv_ev.eq_of_nhds, hF2_lhs, cross_cross_eq_smul_sub_smul',
      dot_self_cross, zero_smul, sub_zero,
      dotProduct_comm _ (iteratedDeriv 3 Etilde s₀), triple_product_permutation]
  have hquad_rhs : crossProduct (deriv F s₀) (iteratedDeriv 2 F s₀) =
      (2 * (deriv (rayCurveWronskian γ) s₀) ^ 2) • Etilde s₀ := by
    rw [hF1_rhs, hF2_rhs, hg', map_add, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, cross_self, smul_zero, smul_zero, zero_add, smul_smul,
      hEt0, show crossProduct (ℓ s₀) (deriv ℓ s₀) = E s₀ from
        (causticProj_eq_crossProduct (hγ.differentiableAt (by norm_num))).symm]
    congr 1; ring
  have hdot := congrArg (dotProduct u) (hquad.symm.trans hquad_rhs)
  simp only [dotProduct_smul, smul_eq_mul] at hdot
  rw [show dotProduct u (Etilde s₀) = 1 by rw [hEt0, hu], mul_one, mul_one] at hdot
  exact ⟨hEt'_zero, hdot⟩
/-- **Affine cusp-determinant formula.** When `γ` is `C⁴` at `s₀`, `deriv (Prod.fst ∘ γ) s₀ ≠ 0`,
and `rayCurveWronskian γ s₀ = 0`, `deriv (causticAffine γ) s₀ = 0` and the second- and third-order
determinant equals `2 * (deriv (rayCurveWronskian γ) s₀) ^ 2 / (deriv (Prod.fst ∘ γ) s₀) ^ 3`. -/
theorem causticAffine_cusp_det {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 4 γ s₀) (hα' : deriv (Prod.fst ∘ γ) s₀ ≠ 0)
    (hW : rayCurveWronskian γ s₀ = 0) :
    deriv (causticAffine γ) s₀ = 0 ∧
      iteratedDeriv 2 (causticAffine γ) s₀ 0 * iteratedDeriv 3 (causticAffine γ) s₀ 1 -
        iteratedDeriv 2 (causticAffine γ) s₀ 1 * iteratedDeriv 3 (causticAffine γ) s₀ 0 =
        2 * (deriv (rayCurveWronskian γ) s₀) ^ 2 / (deriv (Prod.fst ∘ γ) s₀) ^ 3 := by
  set α'₀ := deriv (Prod.fst ∘ γ) s₀
  set g : ℝ → ℝ := fun s ↦ rayCurveWronskian γ s / deriv (Prod.fst ∘ γ) s ^ 2
  set v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![Real.cos (γ s).1, Real.sin (γ s).1]
  have hα_cd := contDiffAt_fst.comp s₀ hγ
  have hα1_cd : ContDiffAt ℝ 3 (deriv (Prod.fst ∘ γ)) s₀ := hα_cd.derivWithin (by norm_num)
  have hW_cd := contDiffAt_rayCurveWronskian (n := 2) (hγ.of_le (by norm_num))
  have hg_cd : ContDiffAt ℝ 2 g s₀ :=
    hW_cd.div ((hα1_cd.of_le (by norm_num)).pow 2) (pow_ne_zero 2 hα')
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have hv_cd : ContDiffAt ℝ 2 v s₀ := by
    have hpi : ContDiffAt ℝ 2 (fun s ↦ ![Real.cos (γ s).1, Real.sin (γ s).1]) s₀ := by
      rw [contDiffAt_pi]; intro i; fin_cases i
      · exact Real.contDiff_cos.contDiffAt.comp s₀ (hα_cd.of_le (by norm_num))
      · exact Real.contDiff_sin.contDiffAt.comp s₀ (hα_cd.of_le (by norm_num))
    exact e.contDiff.contDiffAt.comp s₀ hpi
  have hq'_ev : deriv (causticAffine γ) =ᶠ[𝓝 s₀] fun s ↦ g s • v s := by
    filter_upwards [hγ.eventually (by norm_num),
      hα1_cd.continuousAt.eventually_ne hα'] with s hγs hs
    exact deriv_causticAffine (hγs.of_le (by norm_num)) hs
  have hg0 : g s₀ = 0 := by simp only [g, hW, zero_div]
  have hq'_zero : deriv (causticAffine γ) s₀ = 0 := by rw [hq'_ev.eq_of_nhds, hg0, zero_smul]
  have hg' : deriv g s₀ = deriv (rayCurveWronskian γ) s₀ / α'₀ ^ 2 := by
    have hd := (hW_cd.differentiableAt (by norm_num)).hasDerivAt.div
      ((hα1_cd.differentiableAt (by norm_num)).hasDerivAt.pow 2) (pow_ne_zero 2 hα')
    rw [show deriv g s₀ = deriv (rayCurveWronskian γ / deriv (Prod.fst ∘ γ) ^ 2) s₀ from rfl,
      hd.deriv, hW]
    simp only [zero_mul, sub_zero, α'₀, Pi.pow_apply]; field_simp [hα']
  have hv' : deriv v s₀ = α'₀ • WithLp.toLp 2 ![-Real.sin (γ s₀).1, Real.cos (γ s₀).1] := by
    have hα1 := (hα_cd.differentiableAt (by norm_num)).hasDerivAt
    have hcos : HasDerivAt (Real.cos ∘ (Prod.fst ∘ γ)) (α'₀ * -Real.sin (γ s₀).1) s₀ :=
      ((Real.hasDerivAt_cos (γ s₀).1).comp s₀ hα1).congr_deriv
        (mul_comm (-Real.sin (γ s₀).1) α'₀)
    have hsin : HasDerivAt (Real.sin ∘ (Prod.fst ∘ γ)) (α'₀ * Real.cos (γ s₀).1) s₀ :=
      ((Real.hasDerivAt_sin (γ s₀).1).comp s₀ hα1).congr_deriv
        (mul_comm (Real.cos (γ s₀).1) α'₀)
    have hpi : HasDerivAt (fun s ↦ ![Real.cos (γ s).1, Real.sin (γ s).1])
        (α'₀ • ![-Real.sin (γ s₀).1, Real.cos (γ s₀).1]) s₀ := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hcos
      · exact hsin
    exact ((e.hasFDerivAt.comp_hasDerivAt s₀ hpi).congr_deriv (map_smul e _ _)).deriv
  have hq2_ev : iteratedDeriv 2 (causticAffine γ) =ᶠ[𝓝 s₀]
      fun s ↦ g s • deriv v s + deriv g s • v s := by
    filter_upwards [hq'_ev.eventuallyEq_nhds, hg_cd.eventually (by norm_num),
      hv_cd.eventually (by norm_num)] with s hqs hgs hvs
    rw [iteratedDeriv_succ, iteratedDeriv_one, hqs.deriv_eq]
    exact ((hgs.differentiableAt (by norm_num)).hasDerivAt.smul
      (hvs.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hq2 : iteratedDeriv 2 (causticAffine γ) s₀ = deriv g s₀ • v s₀ := by
    rw [hq2_ev.eq_of_nhds, hg0, zero_smul, zero_add]
  have hq3 : iteratedDeriv 3 (causticAffine γ) s₀ =
      iteratedDeriv 2 g s₀ • v s₀ + (2 * deriv g s₀) • deriv v s₀ := by
    rw [iteratedDeriv_succ (n := 2), hq2_ev.deriv_eq]
    have hsum := ((hg_cd.differentiableAt (by norm_num)).hasDerivAt.smul
      (hasDerivAt_iteratedDeriv_one hv_cd)).add
      ((hasDerivAt_iteratedDeriv_one hg_cd).smul (hv_cd.differentiableAt (by norm_num)).hasDerivAt)
    rw [show deriv (fun s ↦ g s • deriv v s + deriv g s • v s) s₀ =
      deriv (g • deriv v + deriv g • v) s₀ from rfl, hsum.deriv, hg0, zero_smul, zero_add]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨hq'_zero, ?_⟩
  rw [hq2, hq3, hv', hg']
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val]
  field_simp [hα']
  linear_combination 2 * deriv (rayCurveWronskian γ) s₀ ^ 2 * Real.sin_sq_add_cos_sq (γ s₀).1
/-- Two curves `γ₁, γ₂ : ℝ → E` have matching 3-jets at `s₁, s₂` via `ψ : ℝ → ℝ` if `γ₁, γ₂, ψ`
are `C³` at `s₁, s₂, s₁` with `ψ s₁ = s₂`, `deriv ψ s₁ ≠ 0`, and
`iteratedDeriv k (γ₁ - γ₂ ∘ ψ) s₁ = 0` for `k ≤ 3`. -/
def HasMatchingThreeJetVia {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ₁ γ₂ : ℝ → E) (s₁ s₂ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffAt ℝ 3 γ₁ s₁ ∧ ContDiffAt ℝ 3 γ₂ s₂ ∧
    ContDiffAt ℝ 3 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
    ∀ k ≤ 3, iteratedDeriv k (fun s ↦ γ₁ s - γ₂ (ψ s)) s₁ = 0
lemma hasMatchingThreeJetVia_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ₁ γ₂ : ℝ → E) (s₁ s₂ : ℝ) (ψ : ℝ → ℝ) :
    HasMatchingThreeJetVia γ₁ γ₂ s₁ s₂ ψ =
      (ContDiffAt ℝ 3 γ₁ s₁ ∧ ContDiffAt ℝ 3 γ₂ s₂ ∧
        ContDiffAt ℝ 3 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
        ∀ k ≤ 3, iteratedDeriv k (fun s ↦ γ₁ s - γ₂ (ψ s)) s₁ = 0) := rfl
@[simp, grind =] lemma hasMatchingThreeJetVia_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ₁ γ₂ : ℝ → E) (s₁ s₂ : ℝ) (ψ : ℝ → ℝ) :
    HasMatchingThreeJetVia γ₁ γ₂ s₁ s₂ ψ ↔
      ContDiffAt ℝ 3 γ₁ s₁ ∧ ContDiffAt ℝ 3 γ₂ s₂ ∧
        ContDiffAt ℝ 3 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
        ∀ k ≤ 3, iteratedDeriv k (fun s ↦ γ₁ s - γ₂ (ψ s)) s₁ = 0 := Iff.rfl

/-- Matching 3-jets implies matching 2-jets via the same reparametrization `ψ`. -/
theorem HasMatchingThreeJetVia.toHasMatchingTwoJetVia {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ₁ γ₂ : ℝ → E} {s₁ s₂ : ℝ} {ψ : ℝ → ℝ}
    (h : HasMatchingThreeJetVia γ₁ γ₂ s₁ s₂ ψ) :
    HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ :=
  ⟨h.1.of_le (by norm_num), h.2.1.of_le (by norm_num), h.2.2.1.of_le (by norm_num), h.2.2.2.1,
    h.2.2.2.2.1, fun k hk ↦ h.2.2.2.2.2 k (Nat.le_succ_of_le hk)⟩

/-- Reflexivity of `HasMatchingThreeJetVia` for a `C³` curve. -/
theorem HasMatchingThreeJetVia.refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {s : ℝ} (hγ : ContDiffAt ℝ 3 γ s) : HasMatchingThreeJetVia γ γ s s id :=
  ⟨hγ, hγ, contDiffAt_id, rfl, by simp, fun _ _ ↦ by
    simp only [id_eq, sub_self]; exact iteratedDeriv_const_zero⟩

/-- For `C³` curves `γ₁, γ₂`, matching 3-jets via `ψ` is equivalent to equality of the `0`-, `1`-,
`2`-, and `3`-rd derivatives of `γ₁` and `γ₂ ∘ ψ` at `s₁`. -/
theorem hasMatchingThreeJetVia_iff_iteratedDeriv_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ₁ γ₂ : ℝ → E} {s₁ s₂ : ℝ} {ψ : ℝ → ℝ}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ s₁) (hγ₂ : ContDiffAt ℝ 3 γ₂ s₂) :
    HasMatchingThreeJetVia γ₁ γ₂ s₁ s₂ ψ ↔
      ContDiffAt ℝ 3 ψ s₁ ∧ ψ s₁ = s₂ ∧ deriv ψ s₁ ≠ 0 ∧
        γ₁ s₁ = γ₂ s₂ ∧ deriv γ₁ s₁ = deriv (γ₂ ∘ ψ) s₁ ∧
        iteratedDeriv 2 γ₁ s₁ = iteratedDeriv 2 (γ₂ ∘ ψ) s₁ ∧
        iteratedDeriv 3 γ₁ s₁ = iteratedDeriv 3 (γ₂ ∘ ψ) s₁ := by
  constructor
  · rintro ⟨_, _, hψ, hψ₀, hψ', hk⟩
    have hcomp : ContDiffAt ℝ 3 (γ₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hγ₂).comp s₁ hψ
    refine ⟨hψ, hψ₀, hψ', ?_, ?_, ?_, ?_⟩
    · have := hk 0 (by norm_num); rwa [iteratedDeriv_zero, sub_eq_zero, hψ₀] at this
    · have h1 := hk 1 (by norm_num); rw [iteratedDeriv_one] at h1
      change deriv (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0 at h1
      rwa [deriv_fun_sub (hγ₁.differentiableAt (by norm_num))
        (hcomp.differentiableAt (by norm_num)), sub_eq_zero] at h1
    · have h2 : iteratedDeriv 2 (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0 := hk 2 (by norm_num)
      rwa [iteratedDeriv_fun_sub (hγ₁.of_le (by norm_num)) (hcomp.of_le (by norm_num)),
        sub_eq_zero] at h2
    · have h3 : iteratedDeriv 3 (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0 := hk 3 le_rfl
      rwa [iteratedDeriv_fun_sub hγ₁ hcomp, sub_eq_zero] at h3
  · rintro ⟨hψ, hψ₀, hψ', h0, h1, h2, h3⟩
    have hcomp : ContDiffAt ℝ 3 (γ₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hγ₂).comp s₁ hψ
    refine ⟨hγ₁, hγ₂, hψ, hψ₀, hψ', fun k hk ↦ ?_⟩
    interval_cases k
    · rw [iteratedDeriv_zero, hψ₀, h0, sub_self]
    · rw [iteratedDeriv_one]; change deriv (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0
      rw [deriv_fun_sub (hγ₁.differentiableAt (by norm_num))
        (hcomp.differentiableAt (by norm_num)), h1, sub_self]
    · change iteratedDeriv 2 (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0
      rw [iteratedDeriv_fun_sub (hγ₁.of_le (by norm_num)) (hcomp.of_le (by norm_num)), h2, sub_self]
    · change iteratedDeriv 3 (fun s ↦ γ₁ s - (γ₂ ∘ ψ) s) s₁ = 0
      rw [iteratedDeriv_fun_sub hγ₁ hcomp, h3, sub_self]
/-- A curve `γ : ℝ → ℝ × ℝ` has an inflection point at `s₀` if it has matching 2-jets at `s₀` with
either an affine ray pencil or the vertical pencil. -/
def IsInflectionPoint (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) : Prop :=
  (∃ O : EuclideanSpace ℝ (Fin 2), ∃ ψ : ℝ → ℝ,
    HasMatchingTwoJetVia γ (rayPencilCurve O) s₀ (γ s₀).1 ψ) ∨
  (∃ ψ : ℝ → ℝ, HasMatchingTwoJetVia γ (verticalPencilCurve (γ s₀).1) s₀ (γ s₀).2 ψ)
lemma isInflectionPoint_def (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) :
    IsInflectionPoint γ s₀ =
      ((∃ O : EuclideanSpace ℝ (Fin 2), ∃ ψ : ℝ → ℝ,
        HasMatchingTwoJetVia γ (rayPencilCurve O) s₀ (γ s₀).1 ψ) ∨
      (∃ ψ : ℝ → ℝ, HasMatchingTwoJetVia γ (verticalPencilCurve (γ s₀).1) s₀ (γ s₀).2 ψ)) := rfl
@[simp, grind =] lemma isInflectionPoint_iff (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) :
    IsInflectionPoint γ s₀ ↔
      (∃ O : EuclideanSpace ℝ (Fin 2), ∃ ψ : ℝ → ℝ,
        HasMatchingTwoJetVia γ (rayPencilCurve O) s₀ (γ s₀).1 ψ) ∨
      (∃ ψ : ℝ → ℝ, HasMatchingTwoJetVia γ (verticalPencilCurve (γ s₀).1) s₀ (γ s₀).2 ψ) := Iff.rfl
/-- An inflection point `s₀` of `γ` is ordinary if `γ` is `C³` at `s₀`, has an inflection point at
`s₀`, and does not have matching 3-jets at `s₀` with any affine or vertical ray pencil. -/
def IsOrdinaryInflectionPoint (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) : Prop :=
  ContDiffAt ℝ 3 γ s₀ ∧ IsInflectionPoint γ s₀ ∧
    ¬ ((∃ O : EuclideanSpace ℝ (Fin 2), ∃ ψ : ℝ → ℝ,
        HasMatchingThreeJetVia γ (rayPencilCurve O) s₀ (γ s₀).1 ψ) ∨
      (∃ ψ : ℝ → ℝ, HasMatchingThreeJetVia γ (verticalPencilCurve (γ s₀).1) s₀ (γ s₀).2 ψ))
lemma isOrdinaryInflectionPoint_def (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) :
    IsOrdinaryInflectionPoint γ s₀ =
      (ContDiffAt ℝ 3 γ s₀ ∧ IsInflectionPoint γ s₀ ∧
        ¬ ((∃ O : EuclideanSpace ℝ (Fin 2), ∃ ψ : ℝ → ℝ,
            HasMatchingThreeJetVia γ (rayPencilCurve O) s₀ (γ s₀).1 ψ) ∨
          (∃ ψ : ℝ → ℝ,
            HasMatchingThreeJetVia γ (verticalPencilCurve (γ s₀).1) s₀ (γ s₀).2 ψ))) := rfl
@[simp, grind =] lemma isOrdinaryInflectionPoint_iff (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) :
    IsOrdinaryInflectionPoint γ s₀ ↔
      ContDiffAt ℝ 3 γ s₀ ∧ IsInflectionPoint γ s₀ ∧
        ¬ ((∃ O : EuclideanSpace ℝ (Fin 2), ∃ ψ : ℝ → ℝ,
            HasMatchingThreeJetVia γ (rayPencilCurve O) s₀ (γ s₀).1 ψ) ∨
          (∃ ψ : ℝ → ℝ,
            HasMatchingThreeJetVia γ (verticalPencilCurve (γ s₀).1) s₀ (γ s₀).2 ψ)) := Iff.rfl

private lemma rayCurveWronskian_eq_of_hasMatchingTwoJetVia {γ₁ γ₂ : ℝ → ℝ × ℝ} {s₁ s₂ : ℝ}
    {ψ : ℝ → ℝ} (hγ₁ : ContDiffAt ℝ 2 γ₁ s₁) (hγ₂ : ContDiffAt ℝ 2 γ₂ s₂)
    (hmatch : HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ) :
    rayCurveWronskian γ₁ s₁ = (deriv ψ s₁) ^ 3 * rayCurveWronskian γ₂ s₂ := by
  obtain ⟨hψ, hψ₀, _, h0, h1, h2⟩ := (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₂).mp hmatch
  have hcomp : ContDiffAt ℝ 2 (γ₂ ∘ ψ) s₁ := (hψ₀.symm ▸ hγ₂).comp s₁ hψ
  have hfst1 : deriv (Prod.fst ∘ γ₁) s₁ = deriv (Prod.fst ∘ γ₂ ∘ ψ) s₁ := by
    rw [(hasDerivAt_fst_comp (hγ₁.differentiableAt (by norm_num))).deriv,
      (hasDerivAt_fst_comp (hcomp.differentiableAt (by norm_num))).deriv, h1]
  have hsnd1 : deriv (Prod.snd ∘ γ₁) s₁ = deriv (Prod.snd ∘ γ₂ ∘ ψ) s₁ := by
    rw [(hasDerivAt_snd_comp (hγ₁.differentiableAt (by norm_num))).deriv,
      (hasDerivAt_snd_comp (hcomp.differentiableAt (by norm_num))).deriv, h1]
  rw [iteratedDeriv_two_prod_eq hγ₁, iteratedDeriv_two_prod_eq hcomp] at h2
  have hfst2 : iteratedDeriv 2 (Prod.fst ∘ γ₁) s₁ = iteratedDeriv 2 (Prod.fst ∘ γ₂ ∘ ψ) s₁ :=
    congrArg Prod.fst h2
  have hsnd2 : iteratedDeriv 2 (Prod.snd ∘ γ₁) s₁ = iteratedDeriv 2 (Prod.snd ∘ γ₂ ∘ ψ) s₁ :=
    congrArg Prod.snd h2
  have hW : rayCurveWronskian γ₁ s₁ = rayCurveWronskian (γ₂ ∘ ψ) s₁ := by
    rw [rayCurveWronskian_apply, rayCurveWronskian_apply, hfst1, hsnd1, hfst2, hsnd2]
    simp only [Function.comp_apply, hψ₀, h0]
  rw [hW, rayCurveWronskian_comp (hψ₀.symm ▸ hγ₂) hψ, hψ₀]

private lemma causticAffine_rayPencil_jets {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hα' : deriv (Prod.fst ∘ γ) s₀ ≠ 0)
    (hW : rayCurveWronskian γ s₀ = 0) :
    let O := causticAffine γ s₀
    γ s₀ = rayPencilCurve O (γ s₀).1 ∧
      deriv γ s₀ = deriv (rayPencilCurve O ∘ (Prod.fst ∘ γ)) s₀ ∧
      iteratedDeriv 2 γ s₀ = iteratedDeriv 2 (rayPencilCurve O ∘ (Prod.fst ∘ γ)) s₀ ∧
      deriv (Prod.snd ∘ rayPencilCurve O) (γ s₀).1 =
        deriv (Prod.snd ∘ γ) s₀ / deriv (Prod.fst ∘ γ) s₀ ∧
      iteratedDeriv 2 (Prod.snd ∘ rayPencilCurve O) (γ s₀).1 = -(γ s₀).2 := by
  intro O
  have hα_cd := contDiffAt_fst.comp s₀ hγ
  have hO_cd : ContDiffAt ℝ 2 (rayPencilCurve O) (γ s₀).1 := (contDiff_rayPencilCurve O).contDiffAt
  have hcomp_cd := hO_cd.comp s₀ hα_cd
  have hO_p0 : (rayPencilCurve O (γ s₀).1).2 = (γ s₀).2 := isIncidentToRay_causticAffine γ s₀
  have hO_p1 : deriv (Prod.snd ∘ rayPencilCurve O) (γ s₀).1 =
      deriv (Prod.snd ∘ γ) s₀ / deriv (Prod.fst ∘ γ) s₀ := by
    rw [deriv_rayPencilCurve_snd]; simp only [O, causticAffine_zero, causticAffine_one]
    linear_combination (deriv (Prod.snd ∘ γ) s₀ / deriv (Prod.fst ∘ γ) s₀) *
      Real.sin_sq_add_cos_sq (γ s₀).1
  have hO_p2 : iteratedDeriv 2 (Prod.snd ∘ rayPencilCurve O) (γ s₀).1 = -(γ s₀).2 := by
    rw [iteratedDeriv_two_rayPencilCurve_snd]; exact congrArg Neg.neg hO_p0
  refine ⟨Prod.ext rfl hO_p0.symm, ?_, ?_, hO_p1, hO_p2⟩
  · apply Prod.ext
    · rw [← (hasDerivAt_fst_comp (hγ.differentiableAt (by norm_num))).deriv,
        ← (hasDerivAt_fst_comp (hcomp_cd.differentiableAt (by norm_num))).deriv]; rfl
    · rw [← (hasDerivAt_snd_comp (hγ.differentiableAt (by norm_num))).deriv,
        ← (hasDerivAt_snd_comp (hcomp_cd.differentiableAt (by norm_num))).deriv]
      change deriv (Prod.snd ∘ γ) s₀ = deriv ((Prod.snd ∘ rayPencilCurve O) ∘ (Prod.fst ∘ γ)) s₀
      rw [deriv_comp s₀ ((contDiffAt_snd.comp _ hO_cd).differentiableAt (by norm_num))
        (hα_cd.differentiableAt (by norm_num)), Function.comp_apply, hO_p1, div_mul_cancel₀ _ hα']
  · rw [iteratedDeriv_two_prod_eq hγ, iteratedDeriv_two_prod_eq hcomp_cd]
    refine Prod.ext rfl ?_
    change iteratedDeriv 2 (Prod.snd ∘ γ) s₀ =
      iteratedDeriv 2 ((Prod.snd ∘ rayPencilCurve O) ∘ (Prod.fst ∘ γ)) s₀
    rw [iteratedDeriv_comp_two (contDiffAt_snd.comp _ hO_cd) hα_cd, Function.comp_apply,
      hO_p2, hO_p1]
    rw [rayCurveWronskian_apply] at hW; field_simp [hα']; linarith

private lemma verticalPencil_jets {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hα' : deriv (Prod.fst ∘ γ) s₀ = 0)
    (hα2 : iteratedDeriv 2 (Prod.fst ∘ γ) s₀ = 0) :
    deriv γ s₀ = deriv (verticalPencilCurve (γ s₀).1 ∘ (Prod.snd ∘ γ)) s₀ ∧
      iteratedDeriv 2 γ s₀ =
        iteratedDeriv 2 (verticalPencilCurve (γ s₀).1 ∘ (Prod.snd ∘ γ)) s₀ := by
  have hcomp_cd : ContDiffAt ℝ 2 (verticalPencilCurve (γ s₀).1 ∘ (Prod.snd ∘ γ)) s₀ :=
    (contDiff_verticalPencilCurve _).contDiffAt.comp s₀ (contDiffAt_snd.comp s₀ hγ)
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · rw [← (hasDerivAt_fst_comp (hγ.differentiableAt (by norm_num))).deriv,
      ← (hasDerivAt_fst_comp (hcomp_cd.differentiableAt (by norm_num))).deriv, hα']
    exact (deriv_const s₀ (γ s₀).1).symm
  · rw [← (hasDerivAt_snd_comp (hγ.differentiableAt (by norm_num))).deriv,
      ← (hasDerivAt_snd_comp (hcomp_cd.differentiableAt (by norm_num))).deriv]; rfl
  · rw [iteratedDeriv_two_prod_eq hγ, iteratedDeriv_two_prod_eq hcomp_cd]
    refine Prod.ext ?_ rfl
    rw [hα2]; change (0 : ℝ) = iteratedDeriv 2 (fun _ ↦ (γ s₀).1) s₀
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]

/-- **Wronskian characterization of inflection points.** A `C²` regular curve `γ` in oriented-line
space has an inflection point at `s₀` iff `rayCurveWronskian γ s₀ = 0`. -/
theorem isInflectionPoint_iff_rayCurveWronskian_eq_zero {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hγ' : deriv γ s₀ ≠ 0) :
    IsInflectionPoint γ s₀ ↔ rayCurveWronskian γ s₀ = 0 := by
  constructor
  · rintro (⟨O, ψ, hmatch⟩ | ⟨ψ, hmatch⟩)
    · rw [rayCurveWronskian_eq_of_hasMatchingTwoJetVia hγ
        (contDiff_rayPencilCurve O).contDiffAt hmatch, rayCurveWronskian_rayPencilCurve, mul_zero]
    · rw [rayCurveWronskian_eq_of_hasMatchingTwoJetVia hγ
        (contDiff_verticalPencilCurve _).contDiffAt hmatch,
        rayCurveWronskian_verticalPencilCurve, mul_zero]
  · intro hW
    by_cases hα' : deriv (Prod.fst ∘ γ) s₀ ≠ 0
    · obtain ⟨h0, h1, h2, _, _⟩ := causticAffine_rayPencil_jets hγ hα' hW
      exact Or.inl ⟨causticAffine γ s₀, Prod.fst ∘ γ,
        (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ (contDiff_rayPencilCurve _).contDiffAt).mpr
          ⟨contDiffAt_fst.comp s₀ hγ, rfl, hα', h0, h1, h2⟩⟩
    · push Not at hα'
      have hp' : deriv (Prod.snd ∘ γ) s₀ ≠ 0 := fun hp0 ↦
        hγ' (Prod.ext ((hasDerivAt_fst_comp (hγ.differentiableAt (by norm_num))).deriv.symm.trans
          hα') ((hasDerivAt_snd_comp (hγ.differentiableAt (by norm_num))).deriv.symm.trans hp0))
      have hα2 : iteratedDeriv 2 (Prod.fst ∘ γ) s₀ = 0 := by
        rw [rayCurveWronskian_apply, hα'] at hW
        exact (mul_eq_zero.mp (by linarith :
          deriv (Prod.snd ∘ γ) s₀ * iteratedDeriv 2 (Prod.fst ∘ γ) s₀ = 0)).resolve_left hp'
      obtain ⟨h1, h2⟩ := verticalPencil_jets hγ hα' hα2
      exact Or.inr ⟨Prod.snd ∘ γ,
        (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ
          (contDiff_verticalPencilCurve _).contDiffAt).mpr
          ⟨contDiffAt_snd.comp s₀ hγ, rfl, hp', rfl, h1, h2⟩⟩

/-- **Wronskian characterization of ordinary inflection points.** A `C³` regular curve `γ` in
oriented-line space has an ordinary inflection point at `s₀` iff `rayCurveWronskian γ s₀ = 0` and
`deriv (rayCurveWronskian γ) s₀ ≠ 0`. -/
theorem isOrdinaryInflectionPoint_iff_wronskian {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s₀) (hγ' : deriv γ s₀ ≠ 0) :
    IsOrdinaryInflectionPoint γ s₀ ↔
      rayCurveWronskian γ s₀ = 0 ∧ deriv (rayCurveWronskian γ) s₀ ≠ 0 := by
  have hγ2 : ContDiffAt ℝ 2 γ s₀ := hγ.of_le (by norm_num)
  rw [isOrdinaryInflectionPoint_iff, isInflectionPoint_iff_rayCurveWronskian_eq_zero hγ2 hγ']
  suffices hdeg : rayCurveWronskian γ s₀ = 0 →
      (((∃ O : EuclideanSpace ℝ (Fin 2), ∃ ψ : ℝ → ℝ,
          HasMatchingThreeJetVia γ (rayPencilCurve O) s₀ (γ s₀).1 ψ) ∨
        (∃ ψ : ℝ → ℝ, HasMatchingThreeJetVia γ (verticalPencilCurve (γ s₀).1) s₀ (γ s₀).2 ψ)) ↔
        deriv (rayCurveWronskian γ) s₀ = 0) by
    exact ⟨fun ⟨_, hW, h⟩ ↦ ⟨hW, fun hd ↦ h ((hdeg hW).mpr hd)⟩,
      fun ⟨hW, hd⟩ ↦ ⟨hγ, hW, fun h3 ↦ hd ((hdeg hW).mp h3)⟩⟩
  intro hW
  have hW'_eq : ∀ {η : ℝ → ℝ × ℝ} {t₀ : ℝ} {ψ : ℝ → ℝ},
      ContDiffAt ℝ 3 η t₀ → (∀ t, rayCurveWronskian η t = 0) →
      HasMatchingThreeJetVia γ η s₀ t₀ ψ → deriv (rayCurveWronskian γ) s₀ = 0 := by
    intro η t₀ ψ hη hηW hmatch
    obtain ⟨hψ, hψ₀, _, h0, h1, h2, h3⟩ :=
      (hasMatchingThreeJetVia_iff_iteratedDeriv_eq hγ hη).mp hmatch
    have hcomp : ContDiffAt ℝ 3 (η ∘ ψ) s₀ := (hψ₀.symm ▸ hη).comp s₀ hψ
    have hfst1 : deriv (Prod.fst ∘ γ) s₀ = deriv (Prod.fst ∘ η ∘ ψ) s₀ := by
      rw [(hasDerivAt_fst_comp (hγ.differentiableAt (by norm_num))).deriv,
        (hasDerivAt_fst_comp (hcomp.differentiableAt (by norm_num))).deriv, h1]
    have hsnd1 : deriv (Prod.snd ∘ γ) s₀ = deriv (Prod.snd ∘ η ∘ ψ) s₀ := by
      rw [(hasDerivAt_snd_comp (hγ.differentiableAt (by norm_num))).deriv,
        (hasDerivAt_snd_comp (hcomp.differentiableAt (by norm_num))).deriv, h1]
    rw [iteratedDeriv_two_prod_eq hγ2, iteratedDeriv_two_prod_eq (hcomp.of_le (by norm_num))] at h2
    rw [iteratedDeriv_three_prod_eq hγ, iteratedDeriv_three_prod_eq hcomp] at h3
    have hfst2 : iteratedDeriv 2 (Prod.fst ∘ γ) s₀ = iteratedDeriv 2 (Prod.fst ∘ η ∘ ψ) s₀ :=
      congrArg Prod.fst h2
    have hfst3 : iteratedDeriv 3 (Prod.fst ∘ γ) s₀ = iteratedDeriv 3 (Prod.fst ∘ η ∘ ψ) s₀ :=
      congrArg Prod.fst h3
    have hsnd3 : iteratedDeriv 3 (Prod.snd ∘ γ) s₀ = iteratedDeriv 3 (Prod.snd ∘ η ∘ ψ) s₀ :=
      congrArg Prod.snd h3
    have hWev : rayCurveWronskian (η ∘ ψ) =ᶠ[𝓝 s₀] fun _ ↦ (0 : ℝ) := by
      have hη_ev : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 η (ψ s) := hψ.continuousAt.tendsto.eventually
        (by rw [hψ₀]; exact (hη.of_le (by norm_num)).eventually (by norm_num))
      have hψ_ev : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 ψ s :=
        (hψ.of_le (by norm_num)).eventually (by norm_num)
      filter_upwards [hη_ev, hψ_ev] with s hηs hψs
      rw [rayCurveWronskian_comp hηs hψs, hηW, mul_zero]
    rw [(hasDerivAt_rayCurveWronskian hγ).deriv, hfst1, hsnd1, hfst2, hfst3, hsnd3,
      show (γ s₀).2 = ((η ∘ ψ) s₀).2 from by simp [h0, hψ₀],
      ← (hasDerivAt_rayCurveWronskian hcomp).deriv, hWev.deriv_eq, deriv_const]
  constructor
  · rintro (⟨O, ψ, hm⟩ | ⟨ψ, hm⟩)
    · exact hW'_eq (contDiff_rayPencilCurve O).contDiffAt (rayCurveWronskian_rayPencilCurve O) hm
    · exact hW'_eq (contDiff_verticalPencilCurve _).contDiffAt
        (rayCurveWronskian_verticalPencilCurve _) hm
  · intro hW'
    rw [(hasDerivAt_rayCurveWronskian hγ).deriv] at hW'
    by_cases hα' : deriv (Prod.fst ∘ γ) s₀ ≠ 0
    · obtain ⟨h0, h1, h2, hO_p1, hO_p2⟩ := causticAffine_rayPencil_jets hγ2 hα' hW
      let O := causticAffine γ s₀
      have hO_cd : ContDiffAt ℝ 3 (rayPencilCurve O) (γ s₀).1 :=
        (contDiff_rayPencilCurve O).contDiffAt
      have hα_cd := contDiffAt_fst.comp s₀ hγ; have hcomp_cd := hO_cd.comp s₀ hα_cd
      refine Or.inl ⟨O, Prod.fst ∘ γ, (hasMatchingThreeJetVia_iff_iteratedDeriv_eq hγ hO_cd).mpr
        ⟨hα_cd, rfl, hα', h0, h1, h2, ?_⟩⟩
      rw [iteratedDeriv_three_prod_eq hγ, iteratedDeriv_three_prod_eq hcomp_cd]
      refine Prod.ext rfl ?_
      change iteratedDeriv 3 (Prod.snd ∘ γ) s₀ =
        iteratedDeriv 3 ((Prod.snd ∘ rayPencilCurve O) ∘ (Prod.fst ∘ γ)) s₀
      rw [iteratedDeriv_comp_three (contDiffAt_snd.comp _ hO_cd) hα_cd, Function.comp_apply,
        iteratedDeriv_three_rayPencilCurve_snd, hO_p1, hO_p2]
      field_simp [hα']; linarith
    · push Not at hα'
      have hp' : deriv (Prod.snd ∘ γ) s₀ ≠ 0 := fun hp0 ↦
        hγ' (Prod.ext ((hasDerivAt_fst_comp (hγ.differentiableAt (by norm_num))).deriv.symm.trans
          hα') ((hasDerivAt_snd_comp (hγ.differentiableAt (by norm_num))).deriv.symm.trans hp0))
      have hα2 : iteratedDeriv 2 (Prod.fst ∘ γ) s₀ = 0 := by
        rw [rayCurveWronskian_apply, hα'] at hW
        exact (mul_eq_zero.mp (by linarith :
          deriv (Prod.snd ∘ γ) s₀ * iteratedDeriv 2 (Prod.fst ∘ γ) s₀ = 0)).resolve_left hp'
      have hα3 : iteratedDeriv 3 (Prod.fst ∘ γ) s₀ = 0 := by
        rw [hα'] at hW'
        exact (mul_eq_zero.mp (by linarith :
          deriv (Prod.snd ∘ γ) s₀ * iteratedDeriv 3 (Prod.fst ∘ γ) s₀ = 0)).resolve_left hp'
      obtain ⟨h1, h2⟩ := verticalPencil_jets hγ2 hα' hα2
      have hV_cd : ContDiffAt ℝ 3 (verticalPencilCurve (γ s₀).1) (γ s₀).2 :=
        (contDiff_verticalPencilCurve _).contDiffAt
      have hcomp_cd := hV_cd.comp s₀ (contDiffAt_snd.comp s₀ hγ)
      refine Or.inr ⟨Prod.snd ∘ γ, (hasMatchingThreeJetVia_iff_iteratedDeriv_eq hγ hV_cd).mpr
        ⟨contDiffAt_snd.comp s₀ hγ, rfl, hp', rfl, h1, h2, ?_⟩⟩
      rw [iteratedDeriv_three_prod_eq hγ, iteratedDeriv_three_prod_eq hcomp_cd]
      refine Prod.ext ?_ rfl
      rw [hα3]; change (0 : ℝ) = iteratedDeriv 3 (fun _ ↦ (γ s₀).1) s₀
      rw [iteratedDeriv_succ', deriv_const']; exact iteratedDeriv_const_zero.symm

/-- Matching 2-jets transfers inflection points between `C²` curves in oriented-line space. -/
theorem isInflectionPoint_of_hasMatchingTwoJetVia {γ₁ γ₂ : ℝ → ℝ × ℝ} {s₁ s₂ : ℝ} {ψ : ℝ → ℝ}
    (hγ₁ : ContDiffAt ℝ 2 γ₁ s₁) (hγ₂ : ContDiffAt ℝ 2 γ₂ s₂)
    (hmatch : HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ) (hinf : IsInflectionPoint γ₂ s₂) :
    IsInflectionPoint γ₁ s₁ := by
  have hγ₂' : deriv γ₂ s₂ ≠ 0 := by
    rcases hinf with ⟨O, ψ₂, h2⟩ | ⟨ψ₂, h2⟩
    · obtain ⟨hψ₂, hψ₂0, hψ₂', _, hd, _⟩ :=
        (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₂ (contDiff_rayPencilCurve O).contDiffAt).mp h2
      have hO_d : DifferentiableAt ℝ (rayPencilCurve O) (ψ₂ s₂) :=
        ((contDiff_rayPencilCurve O).contDiffAt (n := 1)).differentiableAt (by norm_num)
      rw [hd, (hO_d.hasDerivAt.scomp s₂ (hψ₂.differentiableAt (by norm_num)).hasDerivAt).deriv,
        hψ₂0]
      exact smul_ne_zero hψ₂' (deriv_rayPencilCurve_ne_zero O (γ₂ s₂).1)
    · obtain ⟨hψ₂, hψ₂0, hψ₂', _, hd, _⟩ := (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₂
        (contDiff_verticalPencilCurve _).contDiffAt).mp h2
      have hV_d : DifferentiableAt ℝ (verticalPencilCurve (γ₂ s₂).1) (ψ₂ s₂) :=
        ((contDiff_verticalPencilCurve _).contDiffAt (n := 1)).differentiableAt (by norm_num)
      rw [hd, (hV_d.hasDerivAt.scomp s₂ (hψ₂.differentiableAt (by norm_num)).hasDerivAt).deriv,
        hψ₂0]
      exact smul_ne_zero hψ₂' (deriv_verticalPencilCurve_ne_zero (γ₂ s₂).1 (γ₂ s₂).2)
  obtain ⟨hψ, hψ₀, hψ', _, hd, _⟩ := (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₂).mp hmatch
  have hγ₂_d := (hψ₀.symm ▸ hγ₂).differentiableAt (by norm_num)
  have hγ₁' : deriv γ₁ s₁ ≠ 0 := by
    rw [hd, (hγ₂_d.hasDerivAt.scomp s₁ (hψ.differentiableAt (by norm_num)).hasDerivAt).deriv, hψ₀]
    exact smul_ne_zero hψ' hγ₂'
  rw [isInflectionPoint_iff_rayCurveWronskian_eq_zero hγ₁ hγ₁',
    rayCurveWronskian_eq_of_hasMatchingTwoJetVia hγ₁ hγ₂ hmatch,
    (isInflectionPoint_iff_rayCurveWronskian_eq_zero hγ₂ hγ₂').mp hinf, mul_zero]

/-- Graph inflection criterion: a `C²` graph `α ↦ (α, p α)` has an inflection point at `α₀` iff
`iteratedDeriv 2 p α₀ + p α₀ = 0`. -/
theorem isInflectionPoint_graph_iff {p : ℝ → ℝ} {α₀ : ℝ} (hp : ContDiffAt ℝ 2 p α₀) :
    IsInflectionPoint (fun α ↦ (α, p α)) α₀ ↔ iteratedDeriv 2 p α₀ + p α₀ = 0 := by
  have hγ' : deriv (fun α ↦ (α, p α)) α₀ ≠ 0 := by
    have hd : HasDerivAt (fun α ↦ (α, p α)) (1, deriv p α₀) α₀ :=
      (hasDerivAt_id α₀).prodMk (hp.differentiableAt (by norm_num)).hasDerivAt
    rw [hd.deriv]; intro h; have := congrArg Prod.fst h; norm_num at this
  have hW : IsInflectionPoint (fun α ↦ (α, p α)) α₀ ↔
      rayCurveWronskian (fun α ↦ (α, p α)) α₀ = 0 :=
    isInflectionPoint_iff_rayCurveWronskian_eq_zero (contDiffAt_id.prodMk hp) hγ'
  rw [hW, rayCurveWronskian_apply]
  have h1 : deriv (Prod.fst ∘ fun α ↦ (α, p α)) α₀ = 1 := deriv_id α₀
  have h2 : iteratedDeriv 2 (Prod.fst ∘ fun α ↦ (α, p α)) α₀ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; change deriv (deriv id) α₀ = 0; simp
  rw [h1, h2]
  change iteratedDeriv 2 p α₀ * 1 - deriv p α₀ * 0 + p α₀ * 1 ^ 3 = 0 ↔ _
  ring_nf

/-- Vertical graph inflection criterion: if `α` is `C²` at `p₀` with `deriv α p₀ = 0`, then
`p ↦ (α p, p)` has an inflection point at `p₀` iff `iteratedDeriv 2 α p₀ = 0`. -/
theorem isInflectionPoint_verticalGraph_iff {α : ℝ → ℝ} {p₀ : ℝ}
    (hα : ContDiffAt ℝ 2 α p₀) (hα' : deriv α p₀ = 0) :
    IsInflectionPoint (fun p ↦ (α p, p)) p₀ ↔ iteratedDeriv 2 α p₀ = 0 := by
  have hγ' : deriv (fun p ↦ (α p, p)) p₀ ≠ 0 := by
    have hd : HasDerivAt (fun p ↦ (α p, p)) (deriv α p₀, 1) p₀ :=
      (hα.differentiableAt (by norm_num)).hasDerivAt.prodMk (hasDerivAt_id p₀)
    rw [hd.deriv]; intro h; have := congrArg Prod.snd h; norm_num at this
  have hW : IsInflectionPoint (fun p ↦ (α p, p)) p₀ ↔
      rayCurveWronskian (fun p ↦ (α p, p)) p₀ = 0 :=
    isInflectionPoint_iff_rayCurveWronskian_eq_zero (hα.prodMk contDiffAt_id) hγ'
  rw [hW, rayCurveWronskian_apply]
  have h1 : deriv (Prod.snd ∘ fun p ↦ (α p, p)) p₀ = 1 := deriv_id p₀
  have h2 : iteratedDeriv 2 (Prod.snd ∘ fun p ↦ (α p, p)) p₀ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; change deriv (deriv id) p₀ = 0; simp
  rw [h1, h2]
  change 0 * deriv α p₀ - 1 * iteratedDeriv 2 α p₀ + p₀ * deriv α p₀ ^ 3 = 0 ↔ _
  rw [hα']; constructor <;> intro h <;> linarith

/-- **Twist-map inflection criterion.** For `C²` functions `p` at `α₀` and `φ` at `p α₀`,
`α ↦ (α + φ (p α), p α)` has an inflection point at `α₀` iff
`iteratedDeriv 2 p α₀ + p α₀ * (1 + deriv p α₀ * deriv φ (p α₀)) ^ 3 =
  (deriv p α₀) ^ 3 * iteratedDeriv 2 φ (p α₀)`,
uniformly regardless of whether `1 + deriv p α₀ * deriv φ (p α₀)` vanishes. -/
theorem isInflectionPoint_twistMap_iff {p φ : ℝ → ℝ} {α₀ : ℝ}
    (hp : ContDiffAt ℝ 2 p α₀) (hφ : ContDiffAt ℝ 2 φ (p α₀)) :
    IsInflectionPoint (fun α ↦ (α + φ (p α), p α)) α₀ ↔
      iteratedDeriv 2 p α₀ + p α₀ * (1 + deriv p α₀ * deriv φ (p α₀)) ^ 3 =
        (deriv p α₀) ^ 3 * iteratedDeriv 2 φ (p α₀) := by
  let g : ℝ → ℝ := fun α ↦ α + φ (p α)
  have hφp : ContDiffAt ℝ 2 (φ ∘ p) α₀ := hφ.comp α₀ hp
  have hg : ContDiffAt ℝ 2 g α₀ := contDiffAt_id.add hφp
  have hg1 : deriv g α₀ = 1 + deriv p α₀ * deriv φ (p α₀) := by
    have hd : HasDerivAt g (1 + deriv φ (p α₀) * deriv p α₀) α₀ :=
      (hasDerivAt_id α₀).add ((hφ.differentiableAt (by norm_num)).hasDerivAt.comp α₀
        (hp.differentiableAt (by norm_num)).hasDerivAt)
    rw [hd.deriv]; ring
  have hg2 : iteratedDeriv 2 g α₀ =
      iteratedDeriv 2 φ (p α₀) * deriv p α₀ ^ 2 + deriv φ (p α₀) * iteratedDeriv 2 p α₀ := by
    change iteratedDeriv 2 (fun α ↦ id α + (φ ∘ p) α) α₀ = _
    rw [iteratedDeriv_fun_add contDiffAt_id hφp, iteratedDeriv_comp_two hφ hp,
      show iteratedDeriv 2 (id : ℝ → ℝ) α₀ = 0 by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; simp, zero_add]
  have hγ' : deriv (fun α ↦ (g α, p α)) α₀ ≠ 0 := by
    rw [((hg.differentiableAt (by norm_num)).hasDerivAt.prodMk
      (hp.differentiableAt (by norm_num)).hasDerivAt).deriv]
    intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    rw [hg1, h2, zero_mul, add_zero] at h1; norm_num at h1
  rw [isInflectionPoint_iff_rayCurveWronskian_eq_zero (hg.prodMk hp) hγ', rayCurveWronskian_apply]
  change iteratedDeriv 2 p α₀ * deriv g α₀ - deriv p α₀ * iteratedDeriv 2 g α₀ +
      p α₀ * deriv g α₀ ^ 3 = 0 ↔ _
  rw [hg1, hg2]; constructor <;> intro h <;> linarith

end InflectionWronskian

/-! ### 4. Intrinsic symplectic leaf-tangency curvature -/
section SymplecticLeafCurvature

/-- Intrinsic symplectic leaf-tangency curvature
$\kappa_f(\gamma, s_0) = (f \circ \gamma)''(s_0) / (2 \, \rho_f(\gamma, s_0)^2)$ of a curve `γ`
tangent to the level leaf of `f` at `s₀`. -/
noncomputable def symplecticLeafCurvature (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) : ℝ :=
  iteratedDeriv 2 (f ∘ γ) s₀ / (2 * (leafFormDensity f γ s₀) ^ 2)
lemma symplecticLeafCurvature_def (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) :
    symplecticLeafCurvature f γ s₀ =
      iteratedDeriv 2 (f ∘ γ) s₀ / (2 * (leafFormDensity f γ s₀) ^ 2) := rfl
@[simp, grind =] lemma symplecticLeafCurvature_apply (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s₀ : ℝ) :
    symplecticLeafCurvature f γ s₀ =
      iteratedDeriv 2 (f ∘ γ) s₀ / (2 * (leafFormDensity f γ s₀) ^ 2) := rfl

/-- **Symplectic invariance of `symplecticLeafCurvature`.** A planar symplectic map `T` preserving
`f` locally maps a regular leaf-tangent curve `γ` to `T ∘ γ` with the same
`symplecticLeafCurvature`. -/
theorem symplecticLeafCurvature_comp_symplectic {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hT : IsPlanarSymplecticAt T (γ s₀)) (hf : DifferentiableAt ℝ f (T (γ s₀)))
    (hinv : f ∘ T =ᶠ[𝓝 (γ s₀)] f) (hreg : fderiv ℝ f (γ s₀) ≠ 0)
    (hγ : DifferentiableAt ℝ γ s₀) (htang : deriv (f ∘ γ) s₀ = 0) (hγ' : deriv γ s₀ ≠ 0) :
    deriv (f ∘ (T ∘ γ)) s₀ = 0 ∧ deriv (T ∘ γ) s₀ ≠ 0 ∧
      symplecticLeafCurvature f (T ∘ γ) s₀ = symplecticLeafCurvature f γ s₀ := by
  have hf_γ := (hf.comp (γ s₀) hT.differentiableAt).congr_of_eventuallyEq hinv.symm
  have hfev : f ∘ (T ∘ γ) =ᶠ[𝓝 s₀] f ∘ γ := hγ.continuousAt.tendsto.eventually hinv
  have hTγ_deriv : deriv (T ∘ γ) s₀ = fderiv ℝ T (γ s₀) (deriv γ s₀) :=
    (hT.differentiableAt.hasFDerivAt.comp_hasDerivAt s₀ hγ.hasDerivAt).deriv
  have hTγ' : deriv (T ∘ γ) s₀ ≠ 0 := fun hz ↦
    hγ' (hT.fderiv_bijective.injective ((hTγ_deriv.symm.trans hz).trans (map_zero _).symm))
  have hker : fderiv ℝ f (γ s₀) (deriv γ s₀) = 0 := by
    rw [← (hf_γ.hasFDerivAt.comp_hasDerivAt s₀ hγ.hasDerivAt).deriv, htang]
  have hX_T := fderiv_planarHamField_of_isPlanarSymplecticAt hT hf hinv
  have hreg_T : fderiv ℝ f ((T ∘ γ) s₀) ≠ 0 := by
    change fderiv ℝ f (T (γ s₀)) ≠ 0
    rw [← planarHamField_ne_zero_iff, ← hX_T]
    exact fun hz ↦ (planarHamField_ne_zero_iff f (γ s₀)).2 hreg
      (hT.fderiv_bijective.injective (hz.trans (map_zero _).symm))
  have hrho : leafFormDensity f γ s₀ = leafFormDensity f (T ∘ γ) s₀ :=
    eq_leafFormDensity_of_deriv_eq_smul hreg_T <| by
      rw [hTγ_deriv, deriv_eq_leafFormDensity_smul_planarHamField_of_fderiv_eq_zero hker hreg,
        map_smul, hX_T]; rfl
  exact ⟨by rw [hfev.deriv_eq, htang], hTγ',
    by rw [symplecticLeafCurvature_apply, symplecticLeafCurvature_apply, hfev.iteratedDeriv_eq 2,
      hrho]⟩

/-- **2-jet matching from equal intrinsic symplectic leaf-tangency curvature.** Two `C²` regular
curves `γ₁, γ₂` meeting at a regular point `r₀` of `f`, both tangent to `{f = f r₀}` with equal
`symplecticLeafCurvature`, admit a `C²` reparametrization matching their 2-jets. -/
theorem exists_hasMatchingTwoJetVia_of_symplecticLeafCurvature_eq
    {f : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ} {r₀ : ℝ × ℝ} {s₁ s₂ : ℝ}
    (hf : ContDiffAt ℝ 2 f r₀) (hreg : fderiv ℝ f r₀ ≠ 0)
    (hγ₁ : ContDiffAt ℝ 2 γ₁ s₁) (hγ₂ : ContDiffAt ℝ 2 γ₂ s₂)
    (hγ₁0 : γ₁ s₁ = r₀) (hγ₂0 : γ₂ s₂ = r₀)
    (htang₁ : deriv (f ∘ γ₁) s₁ = 0) (htang₂ : deriv (f ∘ γ₂) s₂ = 0)
    (hγ₁' : deriv γ₁ s₁ ≠ 0) (hγ₂' : deriv γ₂ s₂ ≠ 0)
    (hcurv : symplecticLeafCurvature f γ₁ s₁ = symplecticLeafCurvature f γ₂ s₂) :
    ∃ ψ : ℝ → ℝ, HasMatchingTwoJetVia γ₁ γ₂ s₁ s₂ ψ := by
  have hf₁ : DifferentiableAt ℝ f (γ₁ s₁) := hγ₁0.symm ▸ hf.differentiableAt (by norm_num)
  have hf₂ : DifferentiableAt ℝ f (γ₂ s₂) := hγ₂0.symm ▸ hf.differentiableAt (by norm_num)
  have hker₁ : fderiv ℝ f (γ₁ s₁) (deriv γ₁ s₁) = 0 := by
    rw [← (hf₁.hasFDerivAt.comp_hasDerivAt s₁
      (hγ₁.differentiableAt (by norm_num)).hasDerivAt).deriv, htang₁]
  have hker₂ : fderiv ℝ f (γ₂ s₂) (deriv γ₂ s₂) = 0 := by
    rw [← (hf₂.hasFDerivAt.comp_hasDerivAt s₂
      (hγ₂.differentiableAt (by norm_num)).hasDerivAt).deriv, htang₂]
  set c₁ := leafFormDensity f γ₁ s₁; set c₂ := leafFormDensity f γ₂ s₂
  set X := planarHamField f r₀
  have hv₁ : deriv γ₁ s₁ = c₁ • X := by
    simpa only [hγ₁0] using
      deriv_eq_leafFormDensity_smul_planarHamField_of_fderiv_eq_zero hker₁ (hγ₁0.symm ▸ hreg)
  have hv₂ : deriv γ₂ s₂ = c₂ • X := by
    simpa only [hγ₂0] using
      deriv_eq_leafFormDensity_smul_planarHamField_of_fderiv_eq_zero hker₂ (hγ₂0.symm ▸ hreg)
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hγ₁' (by rw [hv₁, h0, zero_smul])
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ hγ₂' (by rw [hv₂, h0, zero_smul])
  set a := c₁ / c₂
  have hv_rel : deriv γ₁ s₁ = a • deriv γ₂ s₂ := by rw [hv₁, hv₂, smul_smul, div_mul_cancel₀ _ hc₂]
  set w : ℝ × ℝ := iteratedDeriv 2 γ₁ s₁ - a ^ 2 • iteratedDeriv 2 γ₂ s₂
  have hw_ker : fderiv ℝ f r₀ w = 0 := by
    have h2₁ := iteratedDeriv_vcomp_two (hγ₁0.symm ▸ hf) hγ₁; rw [hγ₁0] at h2₁
    have h2₂ := iteratedDeriv_vcomp_two (hγ₂0.symm ▸ hf) hγ₂; rw [hγ₂0] at h2₂
    have hbilin : iteratedFDeriv ℝ 2 f r₀ (fun _ : Fin 2 ↦ deriv γ₁ s₁) =
        a ^ 2 * iteratedFDeriv ℝ 2 f r₀ (fun _ : Fin 2 ↦ deriv γ₂ s₂) := by
      rw [hv_rel]
      simpa [Finset.prod_const, Finset.card_fin, smul_eq_mul] using
        (iteratedFDeriv ℝ 2 f r₀).map_smul_univ (fun _ : Fin 2 ↦ a) (fun _ : Fin 2 ↦ deriv γ₂ s₂)
    rw [symplecticLeafCurvature_apply, symplecticLeafCurvature_apply] at hcurv
    have hcurv' : iteratedDeriv 2 (f ∘ γ₁) s₁ = a ^ 2 * iteratedDeriv 2 (f ∘ γ₂) s₂ := by
      have hc := (div_eq_div_iff (by positivity) (by positivity)).mp hcurv
      dsimp only [a]; field_simp [hc₂]; linarith
    simp only [w, map_sub, map_smul, smul_eq_mul]
    rw [hcurv', h2₂, hbilin] at h2₁
    linarith
  have hX_pos : 0 < X.1 ^ 2 + X.2 ^ 2 := by
    by_contra h; push Not at h
    have hX1 : X.1 = 0 := by
      have hsq : X.1 ^ 2 ≤ 0 := by linarith [sq_nonneg X.2]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg X.1))
    have hX2 : X.2 = 0 := by
      have hsq : X.2 ^ 2 ≤ 0 := by linarith [sq_nonneg X.1]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg X.2))
    exact (planarHamField_ne_zero_iff f r₀).2 hreg (Prod.ext hX1 hX2)
  have hdet : w.1 * X.2 - w.2 * X.1 = 0 := by
    have h := (stdSymplecticForm_planarHamField_right f r₀ w).trans hw_ker
    rw [TauCeti.stdSymplecticForm_apply] at h; simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  set μ := (w.1 * X.1 + w.2 * X.2) / (X.1 ^ 2 + X.2 ^ 2)
  have hw_eq : w = μ • X := Prod.ext
    (by change w.1 = μ * X.1; rw [div_mul_eq_mul_div, eq_div_iff hX_pos.ne']
        linear_combination X.2 * hdet)
    (by change w.2 = μ * X.2; rw [div_mul_eq_mul_div, eq_div_iff hX_pos.ne']
        linear_combination -X.1 * hdet)
  set b := μ / c₂
  let ψ : ℝ → ℝ := fun s ↦ s₂ + a * (s - s₁) + (b / 2) * (s - s₁) ^ 2
  have hψ_cd : ContDiffAt ℝ 2 ψ s₁ :=
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).add
      (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2))
  have hψ₀ : ψ s₁ = s₂ := by simp [ψ]
  have hψ_d : ∀ s, HasDerivAt ψ (a + b * (s - s₁)) s := fun s ↦ by
    have hsub : HasDerivAt (fun x ↦ x - s₁) 1 s := (hasDerivAt_id s).sub_const s₁
    exact (((hasDerivAt_const s s₂).add (hsub.const_mul a)).add
      ((hsub.pow 2).const_mul (b / 2))).congr_deriv (by
      change 0 + a * 1 + b / 2 * (↑2 * (s - s₁) ^ (2 - 1) * 1) = a + b * (s - s₁)
      norm_num; ring)
  have hψ1 : deriv ψ s₁ = a := by simp [(hψ_d s₁).deriv]
  have hψ2 : iteratedDeriv 2 ψ s₁ = b := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv ψ = fun s ↦ a + b * (s - s₁) from funext fun s ↦ (hψ_d s).deriv]
    have hd : HasDerivAt (fun x ↦ a + b * (x - s₁)) (b * 1) s₁ :=
      (((hasDerivAt_id s₁).sub_const s₁).const_mul b).const_add a
    rw [hd.deriv]; ring
  have hγ₂_d := (hψ₀.symm ▸ hγ₂).differentiableAt (by norm_num)
  refine ⟨ψ, (hasMatchingTwoJetVia_iff_iteratedDeriv_eq hγ₁ hγ₂).mpr
    ⟨hψ_cd, hψ₀, hψ1.symm ▸ div_ne_zero hc₁ hc₂, hγ₁0.trans hγ₂0.symm, ?_, ?_⟩⟩
  · rw [(hγ₂_d.hasDerivAt.scomp s₁ (hψ_cd.differentiableAt (by norm_num)).hasDerivAt).deriv,
      hψ₀, hψ1, hv_rel]
  · rw [iteratedDeriv_scomp_two (hψ₀.symm ▸ hγ₂) hψ_cd, hψ₀, hψ1, hψ2, hv₂, smul_smul,
      div_mul_cancel₀ _ hc₂, ← hw_eq]
    simp only [w, add_sub_cancel]

end SymplecticLeafCurvature

/-! ### 5. Positive and negative witnesses -/
section Witnesses

/-- Negative witness for `IsIncidentToRay`: the origin is not incident to `(0, 1)`. -/
theorem not_isIncidentToRay_origin_one : ¬ IsIncidentToRay (0, 1) 0 := by
  rw [isIncidentToRay_iff]; norm_num
/-- Positive witness for `IsInflectionPoint`: every affine ray pencil curve has an inflection point
at every angle. -/
theorem isInflectionPoint_rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    IsInflectionPoint (rayPencilCurve O) α :=
  Or.inl ⟨O, id, HasMatchingTwoJetVia.refl (contDiff_rayPencilCurve O).contDiffAt⟩
/-- Negative witness for `IsOrdinaryInflectionPoint`: no affine ray pencil curve has an ordinary
inflection point. -/
theorem not_isOrdinaryInflectionPoint_rayPencilCurve (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    ¬ IsOrdinaryInflectionPoint (rayPencilCurve O) α := fun ⟨_, _, hnot⟩ ↦
  hnot (Or.inl ⟨O, id, HasMatchingThreeJetVia.refl (contDiff_rayPencilCurve O).contDiffAt⟩)
/-- Positive witness for `IsOrdinaryInflectionPoint`: `α ↦ (α, α ^ 3)` has an ordinary inflection
point at `0` (`W(0) = 0`, `W'(0) = 6 ≠ 0`). -/
theorem isOrdinaryInflectionPoint_cubic_witness :
    IsOrdinaryInflectionPoint (fun α : ℝ ↦ (α, α ^ 3)) 0 := by
  let γ : ℝ → ℝ × ℝ := fun α ↦ (α, α ^ 3)
  have hγ : ContDiffAt ℝ 3 γ 0 := contDiffAt_id.prodMk (contDiffAt_id.pow 3)
  have hγ' : deriv γ 0 ≠ 0 := by
    have hd : HasDerivAt γ (1, (3 : ℕ) * (0 : ℝ) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_pow 3 (0 : ℝ))
    rw [hd.deriv]; intro h; have := congrArg Prod.fst h; norm_num at this
  have hd1 : deriv (fun α : ℝ ↦ α ^ 3) = fun α ↦ 3 * α ^ 2 := funext fun α ↦ by
    rw [(hasDerivAt_pow 3 α).deriv]; norm_num
  have hd2 : iteratedDeriv 2 (fun α : ℝ ↦ α ^ 3) = fun α ↦ 6 * α := funext fun α ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, ((hasDerivAt_pow 2 α).const_mul 3).deriv]; ring
  have hW : rayCurveWronskian γ = fun α ↦ 6 * α + α ^ 3 := funext fun α ↦ by
    rw [rayCurveWronskian_apply]
    have hfst1 : deriv (Prod.fst ∘ γ) α = 1 := deriv_id α
    have hfst2 : iteratedDeriv 2 (Prod.fst ∘ γ) α = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; change deriv (deriv id) α = 0; simp
    rw [hfst1, hfst2]
    change iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) α * 1 -
      deriv (fun x : ℝ ↦ x ^ 3) α * 0 + α ^ 3 * 1 ^ 3 = _
    rw [hd2]; ring
  rw [isOrdinaryInflectionPoint_iff_wronskian hγ hγ', hW]
  refine ⟨by norm_num, ?_⟩
  have hW' : HasDerivAt (fun α : ℝ ↦ 6 * α + α ^ 3) (6 * 1 + (3 : ℕ) * (0 : ℝ) ^ 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 6).add (hasDerivAt_pow 3 (0 : ℝ))
  rw [hW'.deriv]; norm_num
/-- Negative witness for `IsInflectionPoint`: `α ↦ (α, 1)` has no inflection point at `0`. -/
theorem not_isInflectionPoint_const_witness :
    ¬ IsInflectionPoint (fun α : ℝ ↦ (α, (1 : ℝ))) 0 := by
  rw [isInflectionPoint_graph_iff (p := fun _ ↦ (1 : ℝ)) contDiffAt_const,
    iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
  norm_num
/-- Negative witness: a discontinuous jump curve fails `IsInflectionPoint` at `0`. -/
theorem not_isInflectionPoint_jump :
    ¬ IsInflectionPoint (fun s : ℝ ↦ if s = 0 then ((0 : ℝ), (0 : ℝ)) else (s, 100)) 0 := by
  rintro (⟨O, ψ, h⟩ | ⟨ψ, h⟩)
  · exact not_hasMatchingTwoJetVia_jump (rayPencilCurve O) _ ψ h
  · exact not_hasMatchingTwoJetVia_jump (verticalPencilCurve _) _ ψ h
/-- Negative witness for `HasMatchingThreeJetVia`: `α ↦ (α, α ^ 3)` and `α ↦ (α, 0)` do not have
matching 3-jets at `0` via any reparametrization. -/
theorem not_hasMatchingThreeJetVia_cubic_zero :
    ¬ ∃ ψ : ℝ → ℝ,
      HasMatchingThreeJetVia (fun α : ℝ ↦ (α, α ^ 3)) (fun α : ℝ ↦ (α, (0 : ℝ))) 0 0 ψ := by
  rintro ⟨ψ, hψ⟩
  apply ((isOrdinaryInflectionPoint_iff _ _).mp isOrdinaryInflectionPoint_cubic_witness).2.2
  refine Or.inl ⟨0, ψ, ?_⟩
  have h0 : rayPencilCurve (0 : EuclideanSpace ℝ (Fin 2)) = fun α : ℝ ↦ (α, (0 : ℝ)) := by
    ext α <;> simp [rayPencilCurve_def]
  simpa [h0] using hψ

end Witnesses

end Dynamics
