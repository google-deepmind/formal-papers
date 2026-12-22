module

public import PaperLib.Geometry.Complex.Norden.Basic
public import PaperLib.Geometry.Complex.Norden.Curvature
public import PaperLib.Geometry.Complex.NordenCurvature
public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformal Transformations of Almost Complex Manifolds with Norden Metric

Domain-agnostic smooth differential-geometric theory of conformal metric transformations
`ḡ = e^{2u} g` on smooth almost complex manifolds with Norden metric: exterior derivatives
(`TauCeti.mextDerivₗ`) and pluriharmonic functions, Levi-Civita connection transformation
`(∇̄_x y)` (via `ContMDiffNondegenerateMetric.conformalScale` and `ConformalChange`),
transformation of `∇J`, fundamental tensor `F`, Lee forms `θ, θ*` and Lee vector `Ω`, conformal
invariance of `𝒲₁` and `𝒲₁⁰` (for pluriharmonic `u`), and the conformal transformation law of
the Riemann `(0, 4)`-curvature tensor, rebased onto `Manifold.NordenStructure` with thin
compatibility wrappers for `Norden.AlmostComplexNordenStructure`.

## Main declarations

- **Scalar exterior derivatives, pluriharmonic functions, and conformal metrics (`Norden`)**:
  `duForm`, `compJForm`, `IsPluriharmonicFunction`, `conformalMetric`, `duVector`,
  `conformalLeviCivita_eq`, `conformalCurvatureV`, `conformalCurvature_eq`.
- **Canonical conformal transformations on `Manifold.NordenStructure`**:
  `conformal`, `conformal_covDerivJ`, `conformal_tensorF`, `conformal_leeFormTheta`,
  `conformal_leeFormThetaStar`, `IsW1.conformal`, `conformal_curv`.
- **Compatibility wrappers on `Norden.AlmostComplexNordenStructure`**:
  `conformalNordenStructure`, `conformalNordenStructure_covDerivJ`,
  `conformalNordenStructure_tensorF`, `conformalNordenStructure_leeFormTheta`,
  `conformalNordenStructure_leeFormThetaStar`, `conformalNordenStructure_leeVector`,
  `AlmostComplexNordenStructure.IsW1.conformal`,
  `AlmostComplexNordenStructure.IsConformalKahlerNorden.conformal_of_isPluriharmonic`,
  `conformalNordenStructure_curvTensor4`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Norden

section Conformal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The exterior derivative `du` of a smooth scalar function `u : M → ℝ` as a smooth `1`-form,
defined via `TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction ⟨u, hu⟩)`. -/
@[expose] def duForm (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) : SmoothForm I M ℝ 1 :=
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction ⟨u, hu⟩)

omit [FiniteDimensional ℝ E] in
theorem duForm_def (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    duForm u hu =
      have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction ⟨u, hu⟩) := rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem duForm_apply (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M)
    (v : Fin 1 → TangentSpace I x) : (duForm u hu).val x v = mvfderiv I u x (v 0) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hv : v = ![v 0] := by ext i; rw [Subsingleton.elim i 0]; rfl
  rw [duForm_def, hv, TauCeti.mextDerivₗ_zero_apply,
    TauCeti.SmoothForm.ofFunction_apply_zero ⟨u, hu⟩]
  rfl

omit [FiniteDimensional ℝ E] in
theorem degreeOneEquiv_duForm (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M)
    (v : TangentSpace I x) : SmoothForm.degreeOneEquiv (duForm u hu) x v = mvfderiv I u x v := by
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, duForm_apply]; rfl

omit [FiniteDimensional ℝ E] in
/-- The exterior derivative `du` of a smooth function `u` is closed (`d(du) = 0`). -/
theorem isClosed_duForm (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) : (duForm u hu).IsClosed :=
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  TauCeti.SmoothForm.isClosed_mextDerivₗ _

omit [FiniteDimensional ℝ E] in
/-- Precomposing a smooth `1`-form `φ` with `J`: `(φ ∘ J)(v) = φ(J v)`. -/
@[expose] def compJForm (J : SmoothAlmostComplexStructure I M) (φ : SmoothForm I M ℝ 1) :
    SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ (SmoothForm.degreeOneEquiv φ x).comp (J.toEndomorphism x),
      (SmoothForm.degreeOneEquiv φ).contMDiff.clm_bundle_comp J.toEndomorphism.contMDiff⟩

omit [FiniteDimensional ℝ E] in
theorem compJForm_def (J : SmoothAlmostComplexStructure I M) (φ : SmoothForm I M ℝ 1) :
    compJForm J φ =
      SmoothForm.degreeOneEquiv.symm
        ⟨fun x ↦ (SmoothForm.degreeOneEquiv φ x).comp (J.toEndomorphism x),
          (SmoothForm.degreeOneEquiv φ).contMDiff.clm_bundle_comp J.toEndomorphism.contMDiff⟩ :=
  rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem compJForm_apply (J : SmoothAlmostComplexStructure I M)
    (φ : SmoothForm I M ℝ 1) (x : M) (v : Fin 1 → TangentSpace I x) :
    (compJForm J φ).val x v = SmoothForm.degreeOneEquiv φ x (J x (v 0)) :=
  SmoothForm.degreeOneEquiv_symm_apply_apply
    ⟨fun x ↦ (SmoothForm.degreeOneEquiv φ x).comp (J.toEndomorphism x),
      (SmoothForm.degreeOneEquiv φ).contMDiff.clm_bundle_comp J.toEndomorphism.contMDiff⟩ x v

omit [FiniteDimensional ℝ E] in
theorem degreeOneEquiv_compJForm (J : SmoothAlmostComplexStructure I M)
    (φ : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    SmoothForm.degreeOneEquiv (compJForm J φ) x v = SmoothForm.degreeOneEquiv φ x (J x v) := by
  rw [compJForm_def, SmoothForm.degreeOneEquiv.apply_symm_apply]; rfl

omit [FiniteDimensional ℝ E] in
theorem compJForm_add (J : SmoothAlmostComplexStructure I M) (φ₁ φ₂ : SmoothForm I M ℝ 1) :
    compJForm J (φ₁ + φ₂) = compJForm J φ₁ + compJForm J φ₂ := by
  ext x v; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]

omit [FiniteDimensional ℝ E] in
theorem compJForm_sub (J : SmoothAlmostComplexStructure I M) (φ₁ φ₂ : SmoothForm I M ℝ 1) :
    compJForm J (φ₁ - φ₂) = compJForm J φ₁ - compJForm J φ₂ := by
  ext x v; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]

omit [FiniteDimensional ℝ E] in
theorem compJForm_smul (J : SmoothAlmostComplexStructure I M) (c : ℝ) (φ : SmoothForm I M ℝ 1) :
    compJForm J (c • φ) = c • compJForm J φ := by
  ext x v; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]

omit [FiniteDimensional ℝ E] in
/-- A smooth scalar function `u : M → ℝ` is **pluriharmonic** with respect to `J`
if `d(du ∘ J) = 0`. -/
@[expose] def IsPluriharmonicFunction (J : SmoothAlmostComplexStructure I M) (u : M → ℝ) : Prop :=
  ∃ hu : ContMDiff I 𝓘(ℝ) ∞ u, (compJForm J (duForm u hu)).IsClosed

omit [FiniteDimensional ℝ E] in
theorem isPluriharmonicFunction_def (J : SmoothAlmostComplexStructure I M) (u : M → ℝ) :
    IsPluriharmonicFunction J u =
      ∃ hu : ContMDiff I 𝓘(ℝ) ∞ u, (compJForm J (duForm u hu)).IsClosed := rfl

omit [FiniteDimensional ℝ E] in
theorem IsPluriharmonicFunction.contMDiff {J : SmoothAlmostComplexStructure I M} {u : M → ℝ}
    (h : IsPluriharmonicFunction J u) : ContMDiff I 𝓘(ℝ) ∞ u := h.1

omit [FiniteDimensional ℝ E] in
theorem isPluriharmonicFunction_iff {J : SmoothAlmostComplexStructure I M} {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    IsPluriharmonicFunction J u ↔ (compJForm J (duForm u hu)).IsClosed :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩

/-- The conformal rescaling `ḡ = e^{2u} g` of a smooth nondegenerate metric `g`, defined via
`ContMDiffNondegenerateMetric.conformalScale` with conformal factor `e^u`. -/
@[expose] def conformalMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) : ContMDiffNondegenerateMetric (I := I) (M := M) :=
  g.conformalScale (fun x ↦ Real.exp (u x)) (Real.contDiff_exp.contMDiff.comp hu)
    (fun x ↦ Real.exp_pos (u x))

omit [FiniteDimensional ℝ E] in
theorem conformalMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    conformalMetric g u hu =
      g.conformalScale (fun x ↦ Real.exp (u x)) (Real.contDiff_exp.contMDiff.comp hu)
        (fun x ↦ Real.exp_pos (u x)) := rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem conformalMetric_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    conformalMetric g u hu x v w = Real.exp (2 * u x) * g x v w := by
  rw [conformalMetric_def, ContMDiffNondegenerateMetric.conformalScale_apply, pow_two,
    ← Real.exp_add, ← two_mul]

omit [FiniteDimensional ℝ E] in
theorem conformalMetric_toBilinForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (conformalMetric g u hu x).toBilinForm = Real.exp (2 * u x) • (g x).toBilinForm := by
  ext v w; simp [conformalMetric_apply]

/-- The gradient vector field `Θ = g♯(du)` of `u` with respect to `g`. -/
@[expose] def duVector (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (x : M) : TangentSpace I x :=
  g.sharp x (mvfderiv I u x)

theorem duVector_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (x : M) :
    duVector g u x = g.sharp x (mvfderiv I u x) := rfl

@[simp, grind =] theorem metric_duVector_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x (duVector g u x) v = mvfderiv I u x v := by
  rw [duVector_def, g.apply_sharp_apply]; rfl

@[simp, grind =] theorem metric_apply_duVector
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x v (duVector g u x) = mvfderiv I u x v := by
  rw [g.apply_comm, metric_duVector_apply]

theorem contMDiff_duVector (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) : CMDiff ∞ (T% (duVector g u)) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact g.contMDiff_sharp le_rfl hu.contMDiff_totalSpaceMk_mvfderiv

/-- **Conformal transformation of the Levi-Civita connection** `(con-trans1)`:
for `ḡ = e^{2u} g`, `σ = du`, and `Θ = g♯(σ)`,
`∇̄_x y = ∇_x y + σ(x) y + σ(y) x - g(x, y) Θ`. -/
theorem conformalLeviCivita_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (conformalMetric g u hu).leviCivitaConnection Y x v =
      g.leviCivitaConnection Y x v + mvfderiv I u x v • Y x + mvfderiv I u x (Y x) • v -
        g x v (Y x) • duVector g u x := by
  let Θ : M → ℝ := fun y ↦ Real.exp (u y)
  have hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ := Real.contDiff_exp.contMDiff.comp hu
  have hΘ_pos (y : M) : 0 < Θ y := Real.exp_pos (u y)
  have hlog (y : M) :
      ContMDiffNondegenerateMetric.logDerivForm (I := I) Θ y = mvfderiv I u y := by
    rw [ContMDiffNondegenerateMetric.logDerivForm_eq_mvfderiv_log
      ((hΘ y).mdifferentiableAt (by simp)) (hΘ_pos y).ne']
    congr 1; ext z; exact Real.log_exp (u z)
  have hlc := g.leviCivitaConnection_of_conformalScale Θ hΘ hΘ_pos hY v
  rw [ContMDiffNondegenerateMetric.weylConnection_apply,
    ContMDiffNondegenerateMetric.conformalTransitionTensor_apply, hlog x,
    ContMDiffNondegenerateMetric.conformalScale_apply, g.sharp_conformalScale Θ hΘ hΘ_pos x,
    ← conformalMetric_def g u hu] at hlc
  have hexp : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 (hΘ_pos x).ne'
  have hsharp :
      (Θ x ^ 2 * g x (Y x) v) • ((Θ x ^ 2)⁻¹ • g.sharp x (mvfderiv I u x)) =
        g x v (Y x) • duVector g u x := by
    rw [smul_smul, mul_comm (Θ x ^ 2), mul_assoc, mul_inv_cancel₀ hexp, mul_one,
      g.apply_comm x (Y x) v, duVector_def]
  rw [hsharp] at hlc
  have hlc' := sub_eq_iff_eq_add.mp hlc.symm
  rw [hlc']
  abel

/-- The conformal curvature tensor correction `V(x, y) = (∇_x (du)) y - (du)(x) (du)(y)`. -/
@[expose] def conformalCurvatureV (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ covDerivForm g.leviCivitaConnection (duForm u hu) x v w -
      mvfderiv I u x v * mvfderiv I u x w)
    (fun _ _ _ ↦ by simp only [map_add, add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

theorem conformalCurvatureV_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    conformalCurvatureV g u hu x v w =
      covDerivForm g.leviCivitaConnection (duForm u hu) x v w -
        mvfderiv I u x v * mvfderiv I u x w := rfl

@[simp, grind =] theorem conformalCurvatureV_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    conformalCurvatureV g u hu x v w =
      covDerivForm g.leviCivitaConnection (duForm u hu) x v w -
        mvfderiv I u x v * mvfderiv I u x w := rfl

theorem conformalCurvatureV_isSymm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (conformalCurvatureV g u hu x).IsSymm := by
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero g.leviCivitaConnection).mpr
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hsym := (isClosed_smoothOneForm_iff_covDerivForm ht (duForm u hu)).mp (isClosed_duForm u hu)
  refine ⟨fun v w ↦ ?_⟩
  simp only [conformalCurvatureV_apply, hsym x v w, mul_comm]

/-- **Conformal transformation of the Riemann `(0, 4)`-curvature tensor**:
under `ḡ = e^{2u} g`, `R̄ = e^{2u} (R - ψ₁(g, V) - σ(Θ) π₁(g))` where
`V(x, y) = (∇_x σ) y - σ(x) σ(y)`, `σ = du`, and `Θ = g♯(σ)`. -/
theorem conformalCurvature_eq [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (p : M) (x y z w : TangentSpace I p) :
    (conformalMetric g u hu).riemannTensor
        (conformalMetric g u hu).leviCivitaConnection p x y z w =
      Real.exp (2 * u p) *
        (g.riemannTensor g.leviCivitaConnection p x y z w -
          psi1 (g p).toBilinForm (conformalCurvatureV g u hu p) x y z w -
          mvfderiv I u p (duVector g u p) * pi1 (g p).toBilinForm x y z w) := by
  let Θ : M → ℝ := fun q ↦ Real.exp (u q)
  have hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ := Real.contDiff_exp.contMDiff.comp hu
  have hΘ_pos (q : M) : 0 < Θ q := Real.exp_pos (u q)
  let g' := g.conformalScale Θ hΘ hΘ_pos
  let Υ := ContMDiffNondegenerateMetric.logDerivForm (I := I) Θ
  have hΥ_eq (q : M) : Υ q = mvfderiv I u q := by
    dsimp only [Υ]
    rw [ContMDiffNondegenerateMetric.logDerivForm_eq_mvfderiv_log
      ((hΘ q).mdifferentiableAt (by simp)) (hΘ_pos q).ne']
    congr 1; ext r; exact Real.log_exp (u r)
  have hΥ_cm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] ℝ) q (Υ q)) :=
    ContMDiffNondegenerateMetric.contMDiff_logDerivForm hΘ fun q ↦ (hΘ_pos q).ne'
  have hΥ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun r ↦ TotalSpace.mk' (E →L[ℝ] ℝ) r (Υ r)) p :=
    (hΥ_cm p).mdifferentiableAt (by simp)
  let _ : ContMDiffCovariantDerivative (g'.weylConnection Υ) ∞ :=
    g'.contMDiffCovariantDerivative_weylConnection hΥ_cm
  have hcurv_eq := g.curvatureTensor_of_conformalScale Θ hΘ hΘ_pos p
  have hweyl := g'.curvatureTensor_weylConnection_leviCivita hΥ_cm p x y z
  dsimp only at hweyl
  have hcomm :
      g'.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ p x y =
        g'.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ p y x :=
    ContMDiffNondegenerateMetric.hom_trivial_logDerivForm_comm
      g'.leviCivitaConnection g'.isLeviCivitaConnection_leviCivitaConnection.torsion
      hΘ (fun q ↦ (hΘ_pos q).ne') p x y
  have hcov_du (a b : TangentSpace I p) :
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ p a b =
        covDerivForm g.leviCivitaConnection (duForm u hu) p a b := by
    have h_eq : (fun r ↦ Υ r (extend E b r)) =
        fun r ↦ SmoothForm.degreeOneEquiv (duForm u hu) r (extend E b r) :=
      funext fun r ↦ by rw [hΥ_eq r, degreeOneEquiv_duForm]
    rw [g.leviCivitaConnection.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hΥ_md a b,
      CovariantDerivative.trivial_apply, covDerivForm_apply_extend, h_eq, hΥ_eq p,
      degreeOneEquiv_duForm]
  have hexp_sq_ne : Θ p ^ 2 ≠ 0 := pow_ne_zero 2 (hΘ_pos p).ne'
  have hexp_two : Θ p ^ 2 = Real.exp (2 * u p) := by
    simp only [Θ, pow_two, ← Real.exp_add, ← two_mul]
  have hhom (a b : TangentSpace I p) :
      g'.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ p a b =
        covDerivForm g.leviCivitaConnection (duForm u hu) p a b -
          2 * mvfderiv I u p a * mvfderiv I u p b +
          g p a b * mvfderiv I u p (duVector g u p) := by
    have htr := g.hom_trivial_of_conformalScale Θ hΘ hΘ_pos hΥ_md a b
    have hΥ_raw : ContMDiffNondegenerateMetric.logDerivForm (I := I) Θ p = mvfderiv I u p :=
      hΥ_eq p
    rw [hcov_du a b, ContMDiffNondegenerateMetric.conformalTransitionTensor_apply,
      ContMDiffNondegenerateMetric.conformalScale_apply, g.sharp_conformalScale Θ hΘ hΘ_pos p,
      map_sub, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hΥ_raw, hΥ_eq p, ← duVector_def, map_smul, smul_eq_mul] at htr
    have hmul : Θ p ^ 2 * g p a b * ((Θ p ^ 2)⁻¹ * mvfderiv I u p (duVector g u p)) =
        g p a b * mvfderiv I u p (duVector g u p) := by
      rw [mul_comm (Θ p ^ 2), mul_assoc, ← mul_assoc (Θ p ^ 2), mul_inv_cancel₀ hexp_sq_ne,
        one_mul]
    rw [hmul] at htr
    linarith
  have hLHS : g' p ((g'.weylConnection Υ).curvatureTensor p x y z) w =
      Real.exp (2 * u p) * g.riemannTensor g.leviCivitaConnection p x y z w := by
    have hcurv_pt : (g'.weylConnection Υ).curvatureTensor p =
        g.leviCivitaConnection.curvatureTensor p := hcurv_eq.symm
    rw [hcurv_pt]
    dsimp only [g']
    rw [ContMDiffNondegenerateMetric.conformalScale_apply, hexp_two,
      ContMDiffNondegenerateMetric.riemannTensor_apply]
  have hnorm : g' p (g'.sharp p (Υ p)) (g'.sharp p (Υ p)) =
      (Real.exp (2 * u p))⁻¹ * mvfderiv I u p (duVector g u p) := by
    rw [g'.apply_sharp_apply, ContinuousLinearMap.coe_coe]
    dsimp only [g']
    rw [g.sharp_conformalScale Θ hΘ hΘ_pos p, map_smul, smul_eq_mul, hexp_two, hΥ_eq p,
      ← duVector_def]
  have hpair := congrArg (fun v ↦ g' p v w) hweyl
  rw [hLHS, hcomm, sub_self, zero_smul, sub_zero, hnorm] at hpair
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    g'.apply_sharp_apply, ContinuousLinearMap.coe_coe, hΥ_eq p, hhom] at hpair
  have hg'p (a b : TangentSpace I p) : g' p a b = Real.exp (2 * u p) * g p a b := by
    dsimp only [g']
    rw [ContMDiffNondegenerateMetric.conformalScale_apply, hexp_two]
  have hR' : g' p (g'.leviCivitaConnection.curvatureTensor p x y z) w =
      (conformalMetric g u hu).riemannTensor
        (conformalMetric g u hu).leviCivitaConnection p x y z w := by
    rw [← g'.riemannTensor_apply, conformalMetric_def g u hu]
  rw [hR'] at hpair
  simp only [hg'p] at hpair
  have hpair' : Real.exp (2 * u p) * g.riemannTensor g.leviCivitaConnection p x y z w =
      (conformalMetric g u hu).riemannTensor
          (conformalMetric g u hu).leviCivitaConnection p x y z w -
        (covDerivForm g.leviCivitaConnection (duForm u hu) p x z -
            2 * mvfderiv I u p x * mvfderiv I u p z +
            g p x z * mvfderiv I u p (duVector g u p)) *
          (Real.exp (2 * u p) * g p y w) +
        (covDerivForm g.leviCivitaConnection (duForm u hu) p y z -
            2 * mvfderiv I u p y * mvfderiv I u p z +
            g p y z * mvfderiv I u p (duVector g u p)) *
          (Real.exp (2 * u p) * g p x w) +
        Real.exp (2 * u p) * g p y z *
          (covDerivForm g.leviCivitaConnection (duForm u hu) p x w -
            2 * mvfderiv I u p x * mvfderiv I u p w +
            g p x w * mvfderiv I u p (duVector g u p)) -
        Real.exp (2 * u p) * g p x z *
          (covDerivForm g.leviCivitaConnection (duForm u hu) p y w -
            2 * mvfderiv I u p y * mvfderiv I u p w +
            g p y w * mvfderiv I u p (duVector g u p)) -
        (mvfderiv I u p x * mvfderiv I u p z -
            (Real.exp (2 * u p))⁻¹ * mvfderiv I u p (duVector g u p) *
              (Real.exp (2 * u p) * g p x z)) *
          (Real.exp (2 * u p) * g p y w) +
        (mvfderiv I u p y * mvfderiv I u p z -
            (Real.exp (2 * u p))⁻¹ * mvfderiv I u p (duVector g u p) *
              (Real.exp (2 * u p) * g p y z)) *
          (Real.exp (2 * u p) * g p x w) +
        (mvfderiv I u p x * (Real.exp (2 * u p) * g p y z) -
            mvfderiv I u p y * (Real.exp (2 * u p) * g p x z)) *
          mvfderiv I u p w := hpair
  have he1 : (Real.exp (2 * u p))⁻¹ * mvfderiv I u p (duVector g u p) *
      (Real.exp (2 * u p) * g p x z) =
      mvfderiv I u p (duVector g u p) * g p x z := by
    calc (Real.exp (2 * u p))⁻¹ * mvfderiv I u p (duVector g u p) *
            (Real.exp (2 * u p) * g p x z)
        = (Real.exp (2 * u p) * (Real.exp (2 * u p))⁻¹) *
            (mvfderiv I u p (duVector g u p) * g p x z) := by ring
      _ = mvfderiv I u p (duVector g u p) * g p x z := by
            rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  have he2 : (Real.exp (2 * u p))⁻¹ * mvfderiv I u p (duVector g u p) *
      (Real.exp (2 * u p) * g p y z) =
      mvfderiv I u p (duVector g u p) * g p y z := by
    calc (Real.exp (2 * u p))⁻¹ * mvfderiv I u p (duVector g u p) *
            (Real.exp (2 * u p) * g p y z)
        = (Real.exp (2 * u p) * (Real.exp (2 * u p))⁻¹) *
            (mvfderiv I u p (duVector g u p) * g p y z) := by ring
      _ = mvfderiv I u p (duVector g u p) * g p y z := by
            rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  rw [he1, he2] at hpair'
  simp only [psi1_apply, conformalCurvatureV_apply, pi1_apply,
    ContinuousLinearMap.toBilinForm_apply]
  linear_combination -hpair'

end Conformal
end Norden

/-! ### 2. Canonical Conformal Transformations on `Manifold.NordenStructure` -/

namespace Manifold.NordenStructure

section Conformal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The conformally transformed smooth Norden structure `(M, J, e^{2u} g)`. -/
@[expose] def conformal (S : NordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    NordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := Norden.conformalMetric S.metric u hu
  metric_apply_J_J x v w := by
    simp only [Norden.conformalMetric_apply, S.metric_apply_J_J x v w]; ring

omit [FiniteDimensional ℝ E] in
@[simp] theorem conformal_toAlmostComplex (S : NordenStructure I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (S.conformal u hu).toAlmostComplex = S.toAlmostComplex := rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem conformal_metric (S : NordenStructure I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (S.conformal u hu).metric = Norden.conformalMetric S.metric u hu := rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem conformal_J (S : NordenStructure I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (S.conformal u hu).J x = S.J x := by
  rw [J_def, J_def, conformal_toAlmostComplex]

omit [FiniteDimensional ℝ E] in
theorem conformal_halfDim (S : NordenStructure I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (S.conformal u hu).halfDim = S.halfDim := by
  rw [halfDim_def, halfDim_def]

/-- Conformal transformation of `∇J` on `NordenStructure` under `ḡ = e^{2u} g`. -/
theorem conformal_covDerivJ (S : NordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (x : M) (v w : TangentSpace I x) :
    (S.conformal u hu).covDerivJ x v w =
      S.covDerivJ x v w +
        mvfderiv I u x (S.J x w) • v - mvfderiv I u x w • S.J x v -
        S.metric x v (S.J x w) • Norden.duVector S.metric u x +
        S.metric x v w • S.J x (Norden.duVector S.metric u x) := by
  let S' := S.conformal u hu
  let W := extend E w
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hJW : MDiffAt (T% fun y ↦ S.J y (W y)) x := S.toAlmostComplex.mdifferentiableAt_apply hW
  have hJ'eq : (fun y ↦ S'.J y (W y)) = fun y ↦ S.J y (W y) :=
    funext fun y ↦ by rw [conformal_J]
  have hw : W x = w := extend_apply_self ..
  rw [← hw, S'.covDerivJ_apply hW v, S.covDerivJ_apply hW v, S'.cov_def, S.cov_def,
    conformal_metric S u hu, hJ'eq, conformal_J,
    Norden.conformalLeviCivita_eq S.metric u hu hJW v,
    Norden.conformalLeviCivita_eq S.metric u hu hW v, hw]
  simp only [map_sub, map_add, map_smul]; abel

/-- Conformal transformation of the fundamental tensor `F` on `NordenStructure`. -/
theorem conformal_tensorF (S : NordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (x : M) (v w z : TangentSpace I x) :
    (S.conformal u hu).tensorF x v w z =
      Real.exp (2 * u x) *
        (S.tensorF x v w z +
          mvfderiv I u x (S.J x w) * S.metric x v z -
          mvfderiv I u x w * S.metric x v (S.J x z) -
          S.metric x v (S.J x w) * mvfderiv I u x z +
          S.metric x v w * mvfderiv I u x (S.J x z)) := by
  rw [tensorF_apply_eq, S.conformal_covDerivJ u hu x v w, conformal_metric]
  simp only [Norden.conformalMetric_apply, map_add, map_sub, map_smul, add_apply, sub_apply,
    smul_apply, smul_eq_mul, ← S.tensorF_apply_eq]
  have h1 : S.metric x (S.J x v) z = S.metric x v (S.J x z) := S.metric_J_apply x v z
  have h2 : S.metric x (S.J x (Norden.duVector S.metric u x)) z = mvfderiv I u x (S.J x z) := by
    rw [S.metric_J_apply, Norden.metric_duVector_apply]
  rw [h1, h2, Norden.metric_duVector_apply]; ring

/-- Conformal transformation of the Lee `1`-form `θ` under `ḡ = e^{2u} g`:
`θ̄ = θ + 2n (σ ∘ J)`. -/
theorem conformal_leeFormTheta (S : NordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (x : M) (z : TangentSpace I x) :
    (S.conformal u hu).leeFormTheta x z =
      S.leeFormTheta x z + (2 * (S.halfDim : ℝ)) * mvfderiv I u x (S.J x z) := by
  let S' := S.conformal u hu
  let gx := (S.metric x).toBilinForm
  let hnd : gx.Nondegenerate := S.metric.nondegenerate x
  have hnd' : (Real.exp (2 * u x) • gx).Nondegenerate := by
    rw [← Norden.conformalMetric_toBilinForm S.metric u hu x]
    exact S'.metric.nondegenerate x
  let hsym : gx.IsSymm := S.metric.symm x
  have htr_assoc :
      gx.metricTrace hnd
        ((S.toAlmostComplex.almostComplexStructureAt x).associatedNordenMetric gx) = 0 := by
    rw [(S.isNordenMetric x).associatedNordenMetric_eq_compLeft,
      LinearMap.BilinForm.metricTrace_compLeft,
      (S.toAlmostComplex.almostComplexStructureAt x).trace_J_eq_zero]
  have hdec : LinearMap.mk₂ ℝ (fun a b ↦ S'.tensorF x a b z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) =
      Real.exp (2 * u x) •
        (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b z)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) +
          (gx.toDual hnd z).smulRight (mvfderiv I u x ∘ₗ (S.J x).toLinearMap) -
          (gx.toDual hnd (S.J x z)).smulRight (mvfderiv I u x).toLinearMap -
          mvfderiv I u x z •
            (S.toAlmostComplex.almostComplexStructureAt x).associatedNordenMetric gx +
          mvfderiv I u x (S.J x z) • gx) := by
    ext a b
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, smul_eq_mul, LinearMap.smulRight_apply,
      TauCeti.AlmostComplexStructure.associatedNordenMetric_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ← S.J_apply]
    have ha : (gx.toDual hnd z) a = S.metric x a z := S.metric.apply_comm x z a
    have hja : (gx.toDual hnd (S.J x z)) a = S.metric x a (S.J x z) := by
      change S.metric x (S.J x z) a = S.metric x a (S.J x z)
      rw [S.metric.apply_comm]
    change S'.tensorF x a b z = Real.exp (2 * u x) *
      (S.tensorF x a b z + (gx.toDual hnd z) a * mvfderiv I u x (S.J x b) -
        (gx.toDual hnd (S.J x z)) a * mvfderiv I u x b -
        mvfderiv I u x z * gx a (S.J x b) +
        mvfderiv I u x (S.J x z) * gx a b)
    rw [S.conformal_tensorF u hu, ha, hja]
    dsimp only [gx]
    simp only [ContinuousLinearMap.toBilinForm_apply]
    ring
  rw [S'.leeFormTheta_def]
  have hm_eq : (S'.metric x).toBilinForm = Real.exp (2 * u x) • gx :=
    Norden.conformalMetric_toBilinForm S.metric u hu x
  have hexp : Real.exp (2 * u x) ≠ 0 := (Real.exp_pos _).ne'
  calc (S'.metric x).toBilinForm.metricTrace (S'.metric.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun a b ↦ S'.tensorF x a b z)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      = (Real.exp (2 * u x) • gx).metricTrace hnd'
          (Real.exp (2 * u x) •
            (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b z)
                (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
                (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) +
              (gx.toDual hnd z).smulRight (mvfderiv I u x ∘ₗ (S.J x).toLinearMap) -
              (gx.toDual hnd (S.J x z)).smulRight (mvfderiv I u x).toLinearMap -
              mvfderiv I u x z •
                (S.toAlmostComplex.almostComplexStructureAt x).associatedNordenMetric gx +
              mvfderiv I u x (S.J x z) • gx)) := by
        simpa only [← hm_eq] using congrArg (fun B ↦ (S'.metric x).toBilinForm.metricTrace
          (S'.metric.nondegenerate x) B) hdec
    _ = gx.metricTrace hnd
          (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b z)
              (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
              (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) +
            (gx.toDual hnd z).smulRight (mvfderiv I u x ∘ₗ (S.J x).toLinearMap) -
            (gx.toDual hnd (S.J x z)).smulRight (mvfderiv I u x).toLinearMap -
            mvfderiv I u x z •
              (S.toAlmostComplex.almostComplexStructureAt x).associatedNordenMetric gx +
            mvfderiv I u x (S.J x z) • gx) := by
        rw [LinearMap.BilinForm.metricTrace_smul_metric gx hnd hexp (hnd' := hnd'),
          LinearMap.BilinForm.metricTrace_smul, ← mul_assoc, inv_mul_cancel₀ hexp, one_mul]
    _ = S.leeFormTheta x z + (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          mvfderiv I u x (S.J x z) := by
        rw [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_sub,
          LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
          LinearMap.BilinForm.metricTrace_smulRight_symm hsym hnd,
          LinearMap.BilinForm.metricTrace_smulRight_symm hsym hnd,
          LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
          htr_assoc, LinearMap.BilinForm.metricTrace_self]
        simp only [LinearMap.BilinForm.metricSharp_toDual_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe]
        dsimp only [gx]
        rw [← S.leeFormTheta_def]
        ring
    _ = S.leeFormTheta x z + (2 * (S.halfDim : ℝ)) * mvfderiv I u x (S.J x z) := by
        have : Nonempty M := ⟨x⟩
        have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim :=
          S.finrank_eq_two_mul_halfDim
        rw [hdim]; push_cast; ring

/-- Conformal transformation of the associated Lee `1`-form `θ*` under `ḡ = e^{2u} g`. -/
theorem conformal_leeFormThetaStar (S : NordenStructure I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (z : TangentSpace I x) :
    (S.conformal u hu).leeFormThetaStar x z =
      S.leeFormThetaStar x z - (2 * (S.halfDim : ℝ)) * mvfderiv I u x z := by
  rw [leeFormThetaStar_apply, conformal_J, S.conformal_leeFormTheta u hu x (S.J x z),
    S.J_apply_J, map_neg, S.leeFormThetaStar_apply]
  ring

/-- Class `𝒲₁` on `NordenStructure` is preserved by every conformal transformation
`ḡ = e^{2u} g`. -/
theorem IsW1.conformal {S : NordenStructure I M} (h : S.IsW1)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (S.conformal u hu).IsW1 := by
  by_cases hn : S.halfDim = 0
  · rw [isW1_iff]; intro x v w z
    have : Nonempty M := ⟨x⟩
    have hfr : Module.finrank ℝ E = 0 := by rw [S.finrank_eq_two_mul_halfDim, hn]
    have : Subsingleton E := Module.finrank_zero_iff.mp hfr
    have hv0 : v = 0 := Subsingleton.elim (α := E) _ _
    simp [hv0]
  · have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
    rw [isW1_iff] at h ⊢
    intro x v w z
    simp only [conformal_halfDim, conformal_tensorF, conformal_metric, Norden.conformalMetric_apply,
      conformal_J, conformal_leeFormTheta, S.J_apply_J, map_neg]
    have hw1 := h x v w z
    have heq := congrArg (fun a ↦ Real.exp (2 * u x) * a) hw1
    field_simp [hn0] at heq ⊢
    linear_combination heq

omit [FiniteDimensional ℝ E] in
private theorem contMDiffCovariantDerivative_subsingleton
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    Subsingleton (cov'.ContMDiffCovariantDerivative ∞) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ by cases h₁; cases h₂; rfl⟩

private theorem riemannTensor_eq_leviCivita [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hc : cov'.ContMDiffCovariantDerivative ∞) (hcov : cov' = g.leviCivitaConnection) (p : M) :
    @ContMDiffNondegenerateMetric.riemannTensor E _ _ _ H _ I M _ _ _ _ g cov' hc p =
      g.riemannTensor g.leviCivitaConnection p := by
  subst hcov
  have heq : hc = g.instContMDiffCovariantDerivativeLeviCivita :=
    (contMDiffCovariantDerivative_subsingleton g.leviCivitaConnection).elim _ _
  subst heq; rfl

/-- Conformal transformation of `S.curv` under `ḡ = e^{2u} g`. -/
theorem conformal_curv [T2Space M] (S : NordenStructure I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (p : M) (x y z w : TangentSpace I p) :
    (S.conformal u hu).curv p x y z w =
      Real.exp (2 * u p) *
        (S.curv p x y z w -
          Norden.psi1 (S.metric p).toBilinForm (Norden.conformalCurvatureV S.metric u hu p)
            x y z w -
          mvfderiv I u p (Norden.duVector S.metric u p) * S.pi1 p x y z w) := by
  have h1 : (S.conformal u hu).curv p =
      (Norden.conformalMetric S.metric u hu).riemannTensor
        (Norden.conformalMetric S.metric u hu).leviCivitaConnection p := by
    rw [curv_eq_riemannTensor]
    exact riemannTensor_eq_leviCivita (S.conformal u hu).metric
      (S.conformal u hu).instContMDiffCovariantDerivative (S.conformal u hu).cov_def p
  have h2 : S.curv p = S.metric.riemannTensor S.metric.leviCivitaConnection p := by
    rw [curv_eq_riemannTensor]
    exact riemannTensor_eq_leviCivita S.metric S.instContMDiffCovariantDerivative S.cov_def p
  rw [h1, h2]
  simpa only [pi1_apply, ContinuousLinearMap.toBilinForm_apply, Norden.pi1_apply] using
    Norden.conformalCurvature_eq S.metric u hu p x y z w

end Conformal
end Manifold.NordenStructure

/-! ### 3. Compatibility Wrappers for `Norden.AlmostComplexNordenStructure` -/

namespace Norden

section Compat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def toNordenStructure (S : AlmostComplexNordenStructure I M) :
    Manifold.NordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := S.metric
  metric_apply_J_J := S.norden

theorem leeFormThetaStarForm_eq_compJForm (S : AlmostComplexNordenStructure I M) :
    S.leeFormThetaStarForm = compJForm S.toAlmostComplex S.leeFormThetaForm := by
  ext x v
  rw [S.leeFormThetaStarForm_apply, S.leeFormThetaStar_apply, compJForm_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec]
  simp [S.leeFormThetaForm_apply]

/-- The conformally transformed smooth almost complex Norden structure `(M, J, e^{2u} g)`. -/
@[expose] def conformalNordenStructure (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) : AlmostComplexNordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := conformalMetric S.metric u hu
  norden x v w := by
    simp only [conformalMetric_apply, S.norden x v w]
    ring

@[simp] theorem conformalNordenStructure_toAlmostComplex (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (conformalNordenStructure S u hu).toAlmostComplex = S.toAlmostComplex := rfl

@[simp] theorem conformalNordenStructure_metric (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (conformalNordenStructure S u hu).metric = conformalMetric S.metric u hu := rfl

@[simp] theorem conformalNordenStructure_J (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (conformalNordenStructure S u hu).J x = S.J x := by
  rw [AlmostComplexNordenStructure.J_def, AlmostComplexNordenStructure.J_def,
    conformalNordenStructure_toAlmostComplex]

theorem conformalNordenStructure_halfDim (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (conformalNordenStructure S u hu).halfDim = S.halfDim := by
  rw [AlmostComplexNordenStructure.halfDim_def, AlmostComplexNordenStructure.halfDim_def]

private theorem toNordenStructure_metric (S : AlmostComplexNordenStructure I M) :
    (toNordenStructure S).metric = S.metric := rfl

private theorem toNordenStructure_halfDim (S : AlmostComplexNordenStructure I M) :
    (toNordenStructure S).halfDim = S.halfDim := by
  rw [Manifold.NordenStructure.halfDim_def, AlmostComplexNordenStructure.halfDim_def]

private theorem toNordenStructure_J (S : AlmostComplexNordenStructure I M) (x : M)
    (v : TangentSpace I x) :
    (toNordenStructure S).J x v = S.J x v := by
  rw [Manifold.NordenStructure.J_apply, AlmostComplexNordenStructure.J_apply]; rfl

private theorem toNordenStructure_covDerivJ (S : AlmostComplexNordenStructure I M) (x : M)
    (v w : TangentSpace I x) :
    (toNordenStructure S).covDerivJ x v w = S.covDerivJ x v w := by
  let W := extend E w
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hw : W x = w := extend_apply_self ..
  have hJfn : (fun y ↦ (toNordenStructure S).J y (W y)) = fun y ↦ S.J y (W y) :=
    funext fun y ↦ toNordenStructure_J S y (W y)
  rw [← hw, (toNordenStructure S).covDerivJ_apply hW v, S.covDerivJ_apply hW v,
    Manifold.NordenStructure.cov_def, AlmostComplexNordenStructure.cov_def, hJfn,
    toNordenStructure_J, toNordenStructure_metric]

private theorem toNordenStructure_tensorF (S : AlmostComplexNordenStructure I M) (x : M)
    (v w z : TangentSpace I x) :
    (toNordenStructure S).tensorF x v w z = S.tensorF x v w z := by
  rw [Manifold.NordenStructure.tensorF_apply_eq, AlmostComplexNordenStructure.tensorF_apply_eq,
    toNordenStructure_covDerivJ, toNordenStructure_metric]

private theorem toNordenStructure_leeFormTheta (S : AlmostComplexNordenStructure I M) (x : M)
    (z : TangentSpace I x) :
    (toNordenStructure S).leeFormTheta x z = S.leeFormTheta x z := by
  rw [Manifold.NordenStructure.leeFormTheta_def, AlmostComplexNordenStructure.leeFormTheta_def,
    toNordenStructure_metric]
  congr 1

private theorem toNordenStructure_leeFormThetaStar (S : AlmostComplexNordenStructure I M) (x : M)
    (z : TangentSpace I x) :
    (toNordenStructure S).leeFormThetaStar x z = S.leeFormThetaStar x z := by
  rw [Manifold.NordenStructure.leeFormThetaStar_apply,
    AlmostComplexNordenStructure.leeFormThetaStar_apply,
    toNordenStructure_leeFormTheta, toNordenStructure_J]

private theorem toNordenStructure_conformal_eq (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (toNordenStructure S).conformal u hu =
      toNordenStructure (conformalNordenStructure S u hu) := by rfl

/-- Conformal transformation of `∇J` under `ḡ = e^{2u} g`. -/
theorem conformalNordenStructure_covDerivJ (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    (conformalNordenStructure S u hu).covDerivJ x v w =
      S.covDerivJ x v w +
        mvfderiv I u x (S.J x w) • v - mvfderiv I u x w • S.J x v -
        S.metric x v (S.J x w) • duVector S.metric u x +
        S.metric x v w • S.J x (duVector S.metric u x) := by
  rw [← toNordenStructure_covDerivJ, ← toNordenStructure_conformal_eq]
  simpa only [toNordenStructure_covDerivJ, toNordenStructure_J, toNordenStructure_metric] using
    (toNordenStructure S).conformal_covDerivJ u hu x v w

/-- Conformal transformation of the fundamental tensor `F` under `ḡ = e^{2u} g`:
`F̄(x, y, z) = e^{2u} (F(x, y, z) + σ(J y) g(x, z) - σ(y) g(x, J z) - g(x, J y) σ(z) +`
`g(x, y) σ(J z))`. -/
theorem conformalNordenStructure_tensorF (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w z : TangentSpace I x) :
    (conformalNordenStructure S u hu).tensorF x v w z =
      Real.exp (2 * u x) *
        (S.tensorF x v w z +
          mvfderiv I u x (S.J x w) * S.metric x v z -
          mvfderiv I u x w * S.metric x v (S.J x z) -
          S.metric x v (S.J x w) * mvfderiv I u x z +
          S.metric x v w * mvfderiv I u x (S.J x z)) := by
  rw [← toNordenStructure_tensorF, ← toNordenStructure_conformal_eq]
  simpa only [toNordenStructure_tensorF, toNordenStructure_J, toNordenStructure_metric] using
    (toNordenStructure S).conformal_tensorF u hu x v w z

/-- Conformal transformation of the Lee `1`-form `θ` under `ḡ = e^{2u} g`:
`θ̄ = θ + 2n (σ ∘ J)`. -/
theorem conformalNordenStructure_leeFormTheta (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (z : TangentSpace I x) :
    (conformalNordenStructure S u hu).leeFormTheta x z =
      S.leeFormTheta x z + (2 * (S.halfDim : ℝ)) * mvfderiv I u x (S.J x z) := by
  rw [← toNordenStructure_leeFormTheta, ← toNordenStructure_conformal_eq]
  simpa only [toNordenStructure_leeFormTheta, toNordenStructure_J, toNordenStructure_halfDim]
    using (toNordenStructure S).conformal_leeFormTheta u hu x z

/-- Conformal transformation of the associated Lee `1`-form `θ*` under `ḡ = e^{2u} g`:
`θ̄* = θ* - 2n σ`. -/
theorem conformalNordenStructure_leeFormThetaStar (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (z : TangentSpace I x) :
    (conformalNordenStructure S u hu).leeFormThetaStar x z =
      S.leeFormThetaStar x z - (2 * (S.halfDim : ℝ)) * mvfderiv I u x z := by
  rw [← toNordenStructure_leeFormThetaStar, ← toNordenStructure_conformal_eq]
  simpa only [toNordenStructure_leeFormThetaStar, toNordenStructure_halfDim] using
    (toNordenStructure S).conformal_leeFormThetaStar u hu x z

/-- Conformal transformation of the Lee vector field `Ω` under `ḡ = e^{2u} g`:
`Ω̄ = e^{-2u} (Ω + 2n J Θ)`. -/
theorem conformalNordenStructure_leeVector (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (conformalNordenStructure S u hu).leeVector x =
      Real.exp (-2 * u x) •
        (S.leeVector x + (2 * (S.halfDim : ℝ)) • S.J x (duVector S.metric u x)) := by
  let S' := conformalNordenStructure S u hu
  refine sub_eq_zero.mp ((S'.metric.nondegenerate x).1 _ fun z ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, S'.metric_leeVector_apply,
    conformalNordenStructure_leeFormTheta S u hu x z]
  dsimp only [S']
  simp only [conformalNordenStructure_metric, conformalMetric_apply, map_smul, map_add,
    smul_apply, add_apply, smul_eq_mul, S.metric_leeVector_apply,
    S.metric_J_apply, metric_duVector_apply]
  rw [show (-2 * u x) = -(2 * u x) by ring, Real.exp_neg]
  field_simp

/-- Class `𝒲₁` is preserved by every conformal metric transformation `ḡ = e^{2u} g`. -/
theorem AlmostComplexNordenStructure.IsW1.conformal
    {S : AlmostComplexNordenStructure I M} (h : S.IsW1)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (conformalNordenStructure S u hu).IsW1 := by
  rw [AlmostComplexNordenStructure.isW1_iff] at h ⊢
  intro x v w z
  simp only [conformalNordenStructure_halfDim, conformalNordenStructure_tensorF,
    conformalNordenStructure_metric, conformalMetric_apply, conformalNordenStructure_J,
    conformalNordenStructure_leeFormTheta, S.J_apply_J, map_neg]
  have hw1 := h x v w z
  linear_combination Real.exp (2 * u x) * hw1

/-- Class `𝒲₁⁰` (conformal Kähler Norden) is preserved by conformal transformations `ḡ = e^{2u} g`
whenever `u` is pluriharmonic (`d(du ∘ J) = 0`). -/
theorem AlmostComplexNordenStructure.IsConformalKahlerNorden.conformal_of_isPluriharmonic
    {S : AlmostComplexNordenStructure I M} (h : S.IsConformalKahlerNorden)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hph : IsPluriharmonicFunction S.toAlmostComplex u) :
    (conformalNordenStructure S u hu).IsConformalKahlerNorden := by
  rw [AlmostComplexNordenStructure.isConformalKahlerNorden_iff]
  refine ⟨h.isW1.conformal u hu, ?_, ?_⟩
  · have htheta : (conformalNordenStructure S u hu).leeFormThetaForm =
        S.leeFormThetaForm +
          (2 * (S.halfDim : ℝ)) • compJForm S.toAlmostComplex (duForm u hu) := by
      apply SmoothForm.degreeOneEquiv.injective
      ext x v
      simp only [map_add, map_smul, ContMDiffSection.coe_add, ContMDiffSection.coe_smul,
        Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul,
        degreeOneEquiv_compJForm, degreeOneEquiv_duForm]
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothForm.degreeOneEquiv_apply_apply_vec,
        AlmostComplexNordenStructure.leeFormThetaForm_apply,
        AlmostComplexNordenStructure.leeFormThetaForm_apply]
      change (conformalNordenStructure S u hu).leeFormTheta x v =
        S.leeFormTheta x v + (2 * (S.halfDim : ℝ)) * mvfderiv I u x (S.toAlmostComplex x v)
      rw [← S.J_apply]
      exact conformalNordenStructure_leeFormTheta S u hu x v
    rw [htheta]
    exact h.isClosed_theta.add (((isPluriharmonicFunction_iff hu).mp hph).smul _)
  · have hthetas : (conformalNordenStructure S u hu).leeFormThetaStarForm =
        S.leeFormThetaStarForm - (2 * (S.halfDim : ℝ)) • duForm u hu := by
      apply SmoothForm.degreeOneEquiv.injective
      ext x v
      simp only [map_sub, map_smul, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul,
        Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul, degreeOneEquiv_duForm]
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothForm.degreeOneEquiv_apply_apply_vec,
        AlmostComplexNordenStructure.leeFormThetaStarForm_apply,
        AlmostComplexNordenStructure.leeFormThetaStarForm_apply]
      exact conformalNordenStructure_leeFormThetaStar S u hu x v
    rw [hthetas]
    exact h.isClosed_thetaStar.sub ((isClosed_duForm u hu).smul _)

/-- **Conformal transformation of the Riemann `(0, 4)`-curvature tensor on a Norden manifold**:
under `ḡ = e^{2u} g`, `R̄ = e^{2u} (R - ψ₁(g, V) - σ(Θ) π₁(g))`. -/
theorem conformalNordenStructure_curvTensor4 [T2Space M]
    (S : AlmostComplexNordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (p : M) (x y z w : TangentSpace I p) :
    (conformalNordenStructure S u hu).curvTensor4 p x y z w =
      Real.exp (2 * u p) *
        (S.curvTensor4 p x y z w -
          psi1 (S.metric p).toBilinForm (conformalCurvatureV S.metric u hu p) x y z w -
          mvfderiv I u p (duVector S.metric u p) *
            pi1 (S.metric p).toBilinForm x y z w) := by
  rw [AlmostComplexNordenStructure.curvTensor4_eq_riemannTensor,
    AlmostComplexNordenStructure.curvTensor4_eq_riemannTensor,
    conformalNordenStructure_metric]
  exact conformalCurvature_eq S.metric u hu p x y z w

end Compat
end Norden
