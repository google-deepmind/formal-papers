module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Hawking Quasi-Local Mass, Inverse Mean Curvature Flow, and Rotational Penrose Rigidity

This module develops Hawking's quasi-local mass, manifold Willmore energy, Geroch--Huisken--Ilmanen
monotonicity along inverse mean curvature flow, and the spherically symmetric Riemannian Penrose
inequality with if-and-only-if Schwarzschild rigidity:

1. **Hawking mass formula, manifold Willmore energy, and manifold Hawking mass**:
   `TauCeti.hawkingMassFormula`, `TauCeti.Manifold.willmoreEnergy`, and
   `TauCeti.Manifold.manifoldHawkingMass` built on `CovariantDerivative.manifoldMeanCurvature` and
   `TauCeti.riemannianTotalVolume`, with minimal-horizon reduction
   $\mathcal{M}_{\mathrm{H}}(f) = \sqrt{A_g(M)/(16\pi)}$, Willmore $4\pi$ threshold criteria,
   ambient rigid-motion invariance, and the exact extrinsic second fundamental form and mean
   curvature vector of round unit spheres $S^n \subset E$.
2. **Rotational area-radius invariants and Schwarzschild profiles**:
   `TauCeti.rotationalHawkingMass`, `TauCeti.rotationalScalarCurv`, and
   `TauCeti.schwarzschildMetricCoeff`, establishing area-radius sphere consistency
   $m_{\mathrm{H}}(4\pi r^2, 16\pi u(r)) = \frac{r}{2}(1 - u(r))$ and exact mass/scalar-flatness
   identities of Euclidean and exterior Schwarzschild metrics.
3. **Geroch--Huisken--Ilmanen monotonicity and saturation along inverse mean curvature flow**:
   exponential area growth $A(t) = A(a)e^{t - a}$, exact Hawking-mass time derivative
   $M'(t) = \frac{1}{16\pi}\sqrt{A(t)/(16\pi)}(8\pi - \frac{1}{2}I(t) - I'(t))$, monotonicity under
   Geroch's curvature evolution inequality $I'(t) \le 8\pi - \frac{1}{2}I(t)$, and three-way
   constant-mass saturation equivalence (`TauCeti.imcf_hawkingMassFormula_eq_tfae`).
4. **Spherically symmetric Riemannian Penrose inequality and Schwarzschild rigidity**:
   the differential and integral Misner--Sharp mass laws
   $\frac{d}{dr}m_{\mathrm{rot}}(u, r) = \frac{1}{4}r^2 R_{\mathrm{rot}}(u, r)$, monotonicity and
   the sharp Penrose bound $m_{\mathrm{ADM}} \ge \frac{r_0}{2} = \sqrt{A_0/(16\pi)}$, three-way
   Schwarzschild rigidity (`TauCeti.rotational_penrose_eq_tfae`), and the negative-scalar-curvature
   counterexample `TauCeti.negScalarHorizonCoeff`.

## Main declarations

- `TauCeti.hawkingMassFormula`, `TauCeti.Manifold.willmoreEnergy`,
  `TauCeti.Manifold.manifoldHawkingMass`
- `TauCeti.Manifold.manifoldHawkingMass_of_manifoldMeanCurvature_eq_zero`,
  `TauCeti.Manifold.manifoldHawkingMass_nonpos_iff_four_pi_le_willmoreEnergy`,
  `TauCeti.Manifold.manifoldHawkingMass_eq_zero_iff_willmoreEnergy_eq_four_pi`,
  `TauCeti.Manifold.willmoreEnergy_comp_affine_isometry`,
  `TauCeti.Manifold.manifoldHawkingMass_comp_affine_isometry`
- `TauCeti.manifoldSecondFundamentalForm_sphere`, `TauCeti.manifoldMeanCurvature_sphere`,
  `TauCeti.willmoreEnergy_sphere`
- `TauCeti.rotationalHawkingMass`, `TauCeti.rotationalScalarCurv`,
  `TauCeti.schwarzschildMetricCoeff`, `TauCeti.hawkingMassFormula_four_pi_sq_sixteen_pi`
- `TauCeti.imcf_area_eq_mul_exp`, `TauCeti.hasDerivAt_hawkingMassFormula_of_imcf`,
  `TauCeti.monotoneOn_hawkingMassFormula_of_imcf`, `TauCeti.imcf_hawkingMassFormula_eq_tfae`
- `TauCeti.hasDerivAt_rotationalHawkingMass`, `TauCeti.rotationalHawkingMass_sub_eq_integral`,
  `TauCeti.monotoneOn_rotationalHawkingMass`, `TauCeti.rotational_penrose_inequality`,
  `TauCeti.rotational_penrose_eq_tfae`, `TauCeti.negScalarHorizonCoeff`,
  `TauCeti.negScalarHorizonCoeff_penrose_counterexample`
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

/-! ### 1. Abstract Hawking quasi-local mass formula -/

namespace TauCeti
/-- The **Hawking quasi-local mass formula**
$m_{\mathrm{H}}(A, I) = \sqrt{\frac{A}{16\pi}}\bigl(1 - \frac{I}{16\pi}\bigr)$ associated with
surface area $A$ and integrated squared mean curvature $I$. -/
def hawkingMassFormula (A I_curv : ℝ) : ℝ :=
  √(A / (16 * Real.pi)) * (1 - I_curv / (16 * Real.pi))

theorem hawkingMassFormula_def (A I_curv : ℝ) :
    hawkingMassFormula A I_curv = √(A / (16 * Real.pi)) * (1 - I_curv / (16 * Real.pi)) := rfl

@[simp, grind =]
theorem hawkingMassFormula_zero_left (I_curv : ℝ) : hawkingMassFormula 0 I_curv = 0 := by
  simp [hawkingMassFormula_def]

@[simp, grind =]
theorem hawkingMassFormula_zero_right (A : ℝ) :
    hawkingMassFormula A 0 = √(A / (16 * Real.pi)) := by
  simp [hawkingMassFormula_def]

@[simp, grind =]
theorem hawkingMassFormula_sixteen_pi (A : ℝ) :
    hawkingMassFormula A (16 * Real.pi) = 0 := by
  simp [hawkingMassFormula_def, Real.pi_ne_zero]

/-- Scaling the area argument by $c^2$ ($c \ge 0$) scales `TauCeti.hawkingMassFormula` by $c$. -/
theorem hawkingMassFormula_mul_sq_left {c : ℝ} (hc : 0 ≤ c) (A I_curv : ℝ) :
    hawkingMassFormula (c ^ 2 * A) I_curv = c * hawkingMassFormula A I_curv := by
  rw [hawkingMassFormula_def, hawkingMassFormula_def, mul_div_assoc, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc, mul_assoc]

/-- For positive area $A > 0$, `TauCeti.hawkingMassFormula A I_curv ≤ 0` iff
$16\pi \le I_{\mathrm{curv}}$. -/
theorem hawkingMassFormula_nonpos_iff {A I_curv : ℝ} (hA : 0 < A) :
    hawkingMassFormula A I_curv ≤ 0 ↔ 16 * Real.pi ≤ I_curv := by
  have hpi : 0 < 16 * Real.pi := by positivity
  have hsqrt : 0 < √(A / (16 * Real.pi)) := Real.sqrt_pos_of_pos (div_pos hA hpi)
  rw [hawkingMassFormula_def, mul_nonpos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact (one_le_div hpi).mp (by linarith)
    · linarith
  · intro hI
    exact Or.inl ⟨hsqrt.le, sub_nonpos.mpr ((one_le_div hpi).mpr hI)⟩

/-- For positive area $A > 0$, `0 ≤ TauCeti.hawkingMassFormula A I_curv` iff
$I_{\mathrm{curv}} \le 16\pi$. -/
theorem hawkingMassFormula_nonneg_iff {A I_curv : ℝ} (hA : 0 < A) :
    0 ≤ hawkingMassFormula A I_curv ↔ I_curv ≤ 16 * Real.pi := by
  have hpi : 0 < 16 * Real.pi := by positivity
  have hsqrt : 0 < √(A / (16 * Real.pi)) := Real.sqrt_pos_of_pos (div_pos hA hpi)
  rw [hawkingMassFormula_def, mul_nonneg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact (div_le_one hpi).mp (by linarith)
    · linarith
  · intro hI
    exact Or.inl ⟨hsqrt.le, sub_nonneg.mpr ((div_le_one hpi).mpr hI)⟩

/-- For positive area $A > 0$, `TauCeti.hawkingMassFormula A I_curv = 0` iff
$I_{\mathrm{curv}} = 16\pi$. -/
theorem hawkingMassFormula_eq_zero_iff {A I_curv : ℝ} (hA : 0 < A) :
    hawkingMassFormula A I_curv = 0 ↔ I_curv = 16 * Real.pi := by
  rw [le_antisymm_iff, hawkingMassFormula_nonpos_iff hA, hawkingMassFormula_nonneg_iff hA,
    and_comm, ← le_antisymm_iff]
end TauCeti

/-! ### 2. Manifold Willmore energy and manifold Hawking quasi-local mass -/

namespace TauCeti.Manifold
section ManifoldConstExtrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a constant map $f(x) = c$, `CovariantDerivative.manifoldSecondFundamentalForm` vanishes. -/
@[simp]
theorem manifoldSecondFundamentalForm_const (c : F) (x : M) :
    manifoldSecondFundamentalForm I (fun _ : M ↦ c) x = 0 := by
  ext u v
  have hY : MDiffAt (T% (extend E v : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_extend I E v
  have hv : extend E v x = v := extend_apply_self E v
  rw [← hv, manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
    (contMDiffAt_const (c := c)) u hY]
  simp [mvfderiv_const]

/-- For a constant map $f(x) = c$, `CovariantDerivative.manifoldMeanCurvature` vanishes. -/
@[simp] theorem manifoldMeanCurvature_const (c : F) (x : M) :
    manifoldMeanCurvature I (fun _ : M ↦ c) x = 0 := by simp [manifoldMeanCurvature_def]

/-- **Rigid-motion covariance of the manifold mean curvature vector**: for a linear isometric
equivalence $Q : F \simeq_{\ell i} F'$ and translation $b \in F'$, if $f$ is $C^2$ at $x$, then
$\vec{H}_{Q \circ f + b}(x) = Q(\vec{H}_f(x))$. -/
theorem manifoldMeanCurvature_comp_affine_isometry {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (Q : F ≃ₗᵢ[ℝ] F') (b : F') {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) :
    manifoldMeanCurvature I (fun y ↦ Q (f y) + b) x = Q (manifoldMeanCurvature I f x) := by
  let QL : F →L[ℝ] F' := Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hQf : ContMDiffAt I 𝓘(ℝ, F') 2 (fun y ↦ Q (f y) + b) x :=
    (QL.contDiff.contMDiff.contMDiffAt.comp x hf).add contMDiffAt_const
  have hII (u v : TangentSpace I x) :
      manifoldSecondFundamentalForm I (fun y ↦ Q (f y) + b) x u v =
        Q (manifoldSecondFundamentalForm I f x u v) := by
    let _ : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    let V : Π y : M, TangentSpace I y := extend E v
    have hVd : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
    have hVx : V x = v := extend_apply_self E v
    have hmv (y : M) (w : TangentSpace I y) :
        mvfderiv I (fun z ↦ Q (f z) + b) y w = Q (mvfderiv I f y w) := by
      by_cases hfy : MDifferentiableAt I 𝓘(ℝ, F) f y
      · have hQcomp : HasMFDerivAt I 𝓘(ℝ, F') (QL ∘ f) y (QL.comp (mfderiv I 𝓘(ℝ, F) f y)) :=
          QL.hasFDerivAt.hasMFDerivAt.comp y hfy.hasMFDerivAt
        have hQy : MDifferentiableAt I 𝓘(ℝ, F') (fun z ↦ Q (f z)) y := hQcomp.mdifferentiableAt
        rw [mvfderiv_fun_add hQy mdifferentiableAt_const, add_apply, mvfderiv_const,
          zero_apply, add_zero]
        exact DFunLike.congr_fun hQcomp.mfderiv w
      · have hQfy : ¬ MDifferentiableAt I 𝓘(ℝ, F') (fun z ↦ Q (f z) + b) y := by
          intro hcontra
          have hsub : (fun z ↦ Q (f z)) = fun z ↦ (Q (f z) + b) - b :=
            funext fun z ↦ (add_sub_cancel_right _ _).symm
          have hQdiff : MDifferentiableAt I 𝓘(ℝ, F') (fun z ↦ Q (f z)) y := by
            rw [hsub]; exact hcontra.sub mdifferentiableAt_const
          have hleft : f = Q.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘
              fun z ↦ Q (f z) := by ext z; simp
          exact hfy (hleft ▸
            (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp y
              hQdiff.hasMFDerivAt).mdifferentiableAt)
        simp [mvfderiv, mfderiv, hfy, hQfy]
    have hdY : MDiffAt (fun y ↦ mvfderiv I f y (V y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hVd
    rw [← hVx, manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hQf u hVd,
      manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hf u hVd]
    simp_rw [hmv]
    have hcomp : mvfderiv I (fun y ↦ Q (mvfderiv I f y (V y))) x u =
        Q (mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u) :=
      DFunLike.congr_fun (QL.hasFDerivAt.hasMFDerivAt.comp x hdY.hasMFDerivAt).mfderiv u
    rw [hcomp, ← map_sub]
  rw [manifoldMeanCurvature_def, manifoldMeanCurvature_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hII _ _
end ManifoldConstExtrinsic
section ManifoldWillmoreHawking
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **Willmore energy**
$\mathcal{W}_{\mathrm{Will}}(f) = \frac{1}{4}\int_M \lVert \vec{H}_f \rVert^2\,d\mu_g$
of a map $f : M \to F$ from a compact Riemannian manifold into a real inner product space, where
$\vec{H}_f$ is `CovariantDerivative.manifoldMeanCurvature`. -/
def willmoreEnergy (f : M → F) : ℝ :=
  (1 / 4 : ℝ) * ∫ x, ‖manifoldMeanCurvature I f x‖ ^ 2 ∂riemannianVolume I M

theorem willmoreEnergy_def (f : M → F) :
    willmoreEnergy I f =
      (1 / 4 : ℝ) * ∫ x, ‖manifoldMeanCurvature I f x‖ ^ 2 ∂riemannianVolume I M := rfl

/-- The **manifold Hawking quasi-local mass**
$\mathcal{M}_{\mathrm{H}}(f) =
m_{\mathrm{H}}\bigl(A_g(M), \int_M \lVert \vec{H}_f \rVert^2\,d\mu_g\bigr)$
of a map $f : M \to F$ from a compact Riemannian manifold into a real inner product space. -/
def manifoldHawkingMass (f : M → F) : ℝ :=
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  hawkingMassFormula (riemannianTotalVolume I M)
    (∫ x, ‖manifoldMeanCurvature I f x‖ ^ 2 ∂riemannianVolume I M)

theorem manifoldHawkingMass_def (f : M → F) :
    manifoldHawkingMass I f =
      let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
      hawkingMassFormula (riemannianTotalVolume I M)
        (∫ x, ‖manifoldMeanCurvature I f x‖ ^ 2 ∂riemannianVolume I M) := rfl

variable {I}

/-- Representation of `TauCeti.Manifold.manifoldHawkingMass` in terms of
`TauCeti.Manifold.willmoreEnergy`:
$\mathcal{M}_{\mathrm{H}}(f) =
\sqrt{\frac{A_g(M)}{16\pi}}\bigl(1 - \frac{\mathcal{W}_{\mathrm{Will}}(f)}{4\pi}\bigr)$. -/
theorem manifoldHawkingMass_eq_sqrt_mul_sub_willmoreEnergy (f : M → F) :
    let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    manifoldHawkingMass I f =
      √(riemannianTotalVolume I M / (16 * Real.pi)) *
        (1 - willmoreEnergy I f / (4 * Real.pi)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [manifoldHawkingMass_def, hawkingMassFormula_def, willmoreEnergy_def]
  congr 1
  ring

/-- The Willmore energy of any map $f : M \to F$ is nonnegative. -/
theorem willmoreEnergy_nonneg (f : M → F) : 0 ≤ willmoreEnergy I f := by
  rw [willmoreEnergy_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Vanishing manifold mean curvature implies zero Willmore energy. -/
theorem willmoreEnergy_eq_zero_of_manifoldMeanCurvature_eq_zero {f : M → F}
    (hmin : ∀ x : M, manifoldMeanCurvature I f x = 0) : willmoreEnergy I f = 0 := by
  simp [willmoreEnergy_def, hmin]

/-- **Minimal-horizon reduction of Hawking mass**: if $f : M \to F$ has vanishing manifold mean
curvature ($\vec{H}_f \equiv 0$), then
$\mathcal{M}_{\mathrm{H}}(f) = \sqrt{A_g(M) / (16\pi)} \ge 0$. -/
theorem manifoldHawkingMass_of_manifoldMeanCurvature_eq_zero {f : M → F}
    (hmin : ∀ x : M, manifoldMeanCurvature I f x = 0) :
    let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    manifoldHawkingMass I f = √(riemannianTotalVolume I M / (16 * Real.pi)) ∧
      0 ≤ manifoldHawkingMass I f := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have heq : manifoldHawkingMass I f = √(riemannianTotalVolume I M / (16 * Real.pi)) := by
    simp [manifoldHawkingMass_def, hmin]
  exact ⟨heq, heq.symm ▸ Real.sqrt_nonneg _⟩

/-- The Willmore energy of a constant map vanishes. -/
@[simp] theorem willmoreEnergy_const (c : F) : willmoreEnergy I (fun _ : M ↦ c) = 0 :=
  willmoreEnergy_eq_zero_of_manifoldMeanCurvature_eq_zero (manifoldMeanCurvature_const c)

/-- On a nonempty compact manifold ($A_g(M) > 0$), $\mathcal{M}_{\mathrm{H}}(f) \le 0$ iff
$\mathcal{W}_{\mathrm{Will}}(f) \ge 4\pi$. -/
theorem manifoldHawkingMass_nonpos_iff_four_pi_le_willmoreEnergy [Nonempty M] (f : M → F) :
    manifoldHawkingMass I f ≤ 0 ↔ 4 * Real.pi ≤ willmoreEnergy I f := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [manifoldHawkingMass_def, hawkingMassFormula_nonpos_iff (riemannianTotalVolume_pos (I := I)),
    willmoreEnergy_def]
  constructor <;> intro h <;> linarith

/-- On a nonempty compact manifold ($A_g(M) > 0$), $0 \le \mathcal{M}_{\mathrm{H}}(f)$ iff
$\mathcal{W}_{\mathrm{Will}}(f) \le 4\pi$. -/
theorem manifoldHawkingMass_nonneg_iff_willmoreEnergy_le_four_pi [Nonempty M] (f : M → F) :
    0 ≤ manifoldHawkingMass I f ↔ willmoreEnergy I f ≤ 4 * Real.pi := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [manifoldHawkingMass_def, hawkingMassFormula_nonneg_iff (riemannianTotalVolume_pos (I := I)),
    willmoreEnergy_def]
  constructor <;> intro h <;> linarith

/-- On a nonempty compact manifold ($A_g(M) > 0$), $\mathcal{M}_{\mathrm{H}}(f) = 0$ iff
$\mathcal{W}_{\mathrm{Will}}(f) = 4\pi$. -/
theorem manifoldHawkingMass_eq_zero_iff_willmoreEnergy_eq_four_pi [Nonempty M] (f : M → F) :
    manifoldHawkingMass I f = 0 ↔ willmoreEnergy I f = 4 * Real.pi := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [manifoldHawkingMass_def, hawkingMassFormula_eq_zero_iff (riemannianTotalVolume_pos (I := I)),
    willmoreEnergy_def]
  constructor <;> intro h <;> linarith

/-- **Ambient rigid-motion invariance of Willmore energy** for $C^2$ maps $f : M \to F$. -/
theorem willmoreEnergy_comp_affine_isometry {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (Q : F ≃ₗᵢ[ℝ] F') (b : F') {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    willmoreEnergy I (fun y ↦ Q (f y) + b) = willmoreEnergy I f := by
  rw [willmoreEnergy_def, willmoreEnergy_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [manifoldMeanCurvature_comp_affine_isometry Q b (hf x), Q.norm_map]

/-- **Ambient rigid-motion invariance of manifold Hawking mass** for $C^2$ maps $f : M \to F$. -/
theorem manifoldHawkingMass_comp_affine_isometry {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (Q : F ≃ₗᵢ[ℝ] F') (b : F') {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    manifoldHawkingMass I (fun y ↦ Q (f y) + b) = manifoldHawkingMass I f := by
  rw [manifoldHawkingMass_eq_sqrt_mul_sub_willmoreEnergy,
    manifoldHawkingMass_eq_sqrt_mul_sub_willmoreEnergy,
    willmoreEnergy_comp_affine_isometry Q b hf]
end ManifoldWillmoreHawking
end TauCeti.Manifold

/-! ### 3. Extrinsic curvature, Willmore energy, and Hawking mass of round unit spheres -/

namespace TauCeti
section RoundSphereExtrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "ι" => ((↑) : sphere (0 : E) 1 → E)

private def sphereHeightField (a : E) (p : sphere (0 : E) 1) : TangentSpace (𝓡 n) p :=
  Manifold.mgradient (𝓡 n) (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) p

private theorem mdifferentiableAt_sphereHeightField (a : E) (p : sphere (0 : E) 1) :
    MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun q ↦ (⟨q, sphereHeightField (n := n) a q⟩ :
        TangentBundle (𝓡 n) (sphere (0 : E) 1))) p := by
  have hh : ContMDiff (𝓡 n) 𝓘(ℝ) (∞ + 1) fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E) :=
    ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  exact (Manifold.contMDiff_mgradient (n := ∞) hh p).mdifferentiableAt (by simp)

private theorem sphereHeightField_mvfderiv_coe (p : sphere (0 : E) 1)
    (w : TangentSpace (𝓡 n) p) :
    sphereHeightField (n := n) (mvfderiv (𝓡 n) ι p w) p = w := by
  apply injective_mvfderiv_subtypeVal_sphere p
  rw [sphereHeightField, mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
    inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]


/-- **Second fundamental form of the round unit $n$-sphere**: for the canonical isometric inclusion
$\iota : S^n \hookrightarrow E$, $\mathrm{II}_p(u, v) = -\langle u, v \rangle\,p$. -/
theorem manifoldSecondFundamentalForm_sphere (p : sphere (0 : E) 1)
    (u v : TangentSpace (𝓡 n) p) :
    manifoldSecondFundamentalForm (𝓡 n) ι p u v = -inner ℝ u v • (p : E) := by
  let b : E := mvfderiv (𝓡 n) ι p v
  have hvb : sphereHeightField (n := n) b p = v := sphereHeightField_mvfderiv_coe p v
  have hderiv : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) ι y (sphereHeightField (n := n) b y)) p u =
      -(inner ℝ v u • (p : E) + inner ℝ b (p : E) • mvfderiv (𝓡 n) ι p u) := by
    have heq : (fun y ↦ mvfderiv (𝓡 n) ι y (sphereHeightField (n := n) b y)) =
        fun y : sphere (0 : E) 1 ↦ b - inner ℝ b (y : E) • (y : E) :=
      funext fun y ↦ mvfderiv_coe_mgradient_inner_coe_sphere b y
    have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ι p :=
      (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
    have hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q : sphere (0 : E) 1 ↦ inner ℝ b (q : E)) p :=
      (((innerSL ℝ b).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := 1))) p).mdifferentiableAt
        one_ne_zero
    have hhι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
        (fun q : sphere (0 : E) 1 ↦ inner ℝ b (q : E) • (q : E)) p := hh.smul hι
    rw [heq, mvfderiv_fun_sub mdifferentiableAt_const hhι, mvfderiv_const,
      mvfderiv_fun_smul hh hι]
    have hinner_u : inner ℝ b (mvfderiv (𝓡 n) ι p u) = inner ℝ v u := by
      rw [← hvb, sphereHeightField, Manifold.inner_mgradient, mvfderiv_inner_coe_sphere]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      mvfderiv_inner_coe_sphere, hinner_u]
    rw [add_comm]
  have hconn : leviCivitaConnection (𝓡 n) (sphere (0 : E) 1) (sphereHeightField (n := n) b) p u =
      -inner ℝ b (p : E) • u := by
    let a : E := mvfderiv (𝓡 n) ι p u
    have hua : sphereHeightField (n := n) a p = u := sphereHeightField_mvfderiv_coe p u
    rw [← hua]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_apply_eq_inner_mvfderiv
        (contMDiff_coe_sphere (m := 2) p) (Eventually.of_forall inner_tangentSpace_sphere)
        (mdifferentiableAt_sphereHeightField a p) (mdifferentiableAt_sphereHeightField b p),
      hua, hderiv]
    simp only [inner_neg_left, inner_add_left, real_inner_smul_left,
      inner_coe_mvfderiv_subtypeVal_sphere]
    have haw : inner ℝ (mvfderiv (𝓡 n) ι p u) (mvfderiv (𝓡 n) ι p w) = inner ℝ u w :=
      (inner_tangentSpace_sphere p u w).symm
    rw [haw]
    ring
  rw [← hvb, manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
    (contMDiff_coe_sphere (m := 2) p) u (mdifferentiableAt_sphereHeightField b p),
    hvb, hderiv, hconn, (mvfderiv (𝓡 n) ι p).map_smul, real_inner_comm v u]
  module

/-- **Mean curvature vector of the round unit $n$-sphere**:
$\vec{H}_\iota(p) = -(n : \mathbb{R}) \bullet p$. -/
theorem manifoldMeanCurvature_sphere (p : sphere (0 : E) 1) :
    manifoldMeanCurvature (𝓡 n) ι p = -(n : ℝ) • (p : E) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  have hsum : (∑ k, manifoldSecondFundamentalForm (𝓡 n) ι p (b k) (b k)) =
      ∑ _k : Fin (finrank ℝ (TangentSpace (𝓡 n) p)), -(p : E) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [manifoldSecondFundamentalForm_sphere, b.inner_eq_one, neg_one_smul]
  rw [manifoldMeanCurvature_def, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    (tangentSpaceCastModel (𝓡 n) p).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin,
    smul_neg, ← Nat.cast_smul_eq_nsmul ℝ n (p : E), neg_smul]

/-- **Willmore energy of the round unit $n$-sphere**:
$\mathcal{W}_{\mathrm{Will}}(\iota_{S^n}) = \frac{n^2}{4}\,A_g(S^n)$. -/
theorem willmoreEnergy_sphere [FiniteDimensional ℝ E] [MeasurableSpace (sphere (0 : E) 1)]
    [BorelSpace (sphere (0 : E) 1)] :
    Manifold.willmoreEnergy (𝓡 n) ι =
      ((n : ℝ) ^ 2 / 4) * riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) := by
  have hnorm (p : sphere (0 : E) 1) :
      ‖manifoldMeanCurvature (𝓡 n) ι p‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [manifoldMeanCurvature_sphere, norm_smul, norm_neg, Real.norm_natCast,
      mem_sphere_zero_iff_norm.mp p.property, mul_one]
  rw [Manifold.willmoreEnergy_def, riemannianTotalVolume_def]
  simp_rw [hnorm]
  rw [integral_const, smul_eq_mul]
  ring
end RoundSphereExtrinsic
/-! ### 4. Rotational area-radius invariants and Schwarzschild profiles -/

section RotationalModels
/-- The **rotational Hawking (Misner--Sharp) mass** $m_{\mathrm{rot}}(u, r) = \frac{r}{2}(1 - u(r))$
of the spherically symmetric metric $u(r)^{-1}dr^2 + r^2 g_{S^2}$ at area radius $r$. -/
def rotationalHawkingMass (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r / 2) * (1 - u r)

/-- Evaluation formula for `TauCeti.rotationalHawkingMass`. -/
@[simp, grind =]
theorem rotationalHawkingMass_apply (u : ℝ → ℝ) (r : ℝ) :
    rotationalHawkingMass u r = (r / 2) * (1 - u r) := rfl

/-- The **rotational scalar curvature**
$R_{\mathrm{rot}}(u, r) = \frac{2}{r^2}\bigl(1 - u(r) - r u'(r)\bigr)$ of the spherically symmetric
metric $u(r)^{-1}dr^2 + r^2 g_{S^2}$ at area radius $r$. -/
def rotationalScalarCurv (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 / r ^ 2) * (1 - u r - r * deriv u r)

/-- Evaluation formula for `TauCeti.rotationalScalarCurv`. -/
@[simp, grind =]
theorem rotationalScalarCurv_apply (u : ℝ → ℝ) (r : ℝ) :
    rotationalScalarCurv u r = (2 / r ^ 2) * (1 - u r - r * deriv u r) := rfl

/-- The **exterior Schwarzschild radial metric coefficient**
$u_{\mathrm{Schw}, m}(r) = 1 - \frac{2m}{r}$
of ADM mass $m \in \mathbb{R}$. -/
def schwarzschildMetricCoeff (m r : ℝ) : ℝ :=
  1 - 2 * m / r

/-- Evaluation formula for `TauCeti.schwarzschildMetricCoeff`. -/
@[simp, grind =]
theorem schwarzschildMetricCoeff_apply (m r : ℝ) :
    schwarzschildMetricCoeff m r = 1 - 2 * m / r := rfl

/-- **Area-radius sphere consistency**: for $r > 0$, substituting coordinate-sphere area
$A(r) = 4\pi r^2$ and integrated squared mean curvature $I_u(r) = 16\pi u(r)$ into
`TauCeti.hawkingMassFormula` yields `TauCeti.rotationalHawkingMass u r`. -/
theorem hawkingMassFormula_four_pi_sq_sixteen_pi (u : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    hawkingMassFormula (4 * Real.pi * r ^ 2) (16 * Real.pi * u r) =
      rotationalHawkingMass u r := by
  have hpi : (16 : ℝ) * Real.pi ≠ 0 := by positivity
  have hdiv1 : 4 * Real.pi * r ^ 2 / (16 * Real.pi) = (r / 2) ^ 2 := by
    field_simp
    ring
  have hdiv2 : 16 * Real.pi * u r / (16 * Real.pi) = u r :=
    mul_div_cancel_left₀ (u r) hpi
  rw [hawkingMassFormula_def, rotationalHawkingMass_apply, hdiv1, hdiv2,
    Real.sqrt_sq (half_pos hr).le]

/-- For the flat Euclidean profile $u \equiv 1$, the rotational Hawking mass vanishes
identically. -/
theorem rotationalHawkingMass_const_one (r : ℝ) :
    rotationalHawkingMass (fun _ : ℝ ↦ (1 : ℝ)) r = 0 := by simp

/-- For the flat Euclidean profile $u \equiv 1$, the rotational scalar curvature vanishes. -/
theorem rotationalScalarCurv_const_one (r : ℝ) :
    rotationalScalarCurv (fun _ : ℝ ↦ (1 : ℝ)) r = 0 := by simp

/-- On the Schwarzschild metric of mass $m$, `TauCeti.rotationalHawkingMass` equals $m$ for all
$r \neq 0$. -/
theorem rotationalHawkingMass_schwarzschildMetricCoeff (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    rotationalHawkingMass (schwarzschildMetricCoeff m) r = m := by
  rw [rotationalHawkingMass_apply, schwarzschildMetricCoeff_apply]
  field_simp [hr]
  ring

/-- The Schwarzschild metric of mass $m$ is scalar-flat ($R_{\mathrm{rot}} = 0$) at every
$r \neq 0$. -/
theorem rotationalScalarCurv_schwarzschildMetricCoeff (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    rotationalScalarCurv (schwarzschildMetricCoeff m) r = 0 := by
  have hd : HasDerivAt (schwarzschildMetricCoeff m) (2 * m / r ^ 2) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * m * s⁻¹) (0 - 2 * m * (-(r ^ 2)⁻¹)) r :=
      (hasDerivAt_const r 1).sub ((hasDerivAt_inv hr).const_mul (2 * m))
    convert h1 using 1
    · ext s; simp [div_eq_mul_inv]
    · ring
  rw [rotationalScalarCurv_apply, hd.deriv, schwarzschildMetricCoeff_apply]
  field_simp [hr]
  ring

/-- At $m > 0$, the Schwarzschild horizon radius $r_0 = 2m > 0$ satisfies
$u_{\mathrm{Schw}, m}(2m) = 0$ and saturates $\sqrt{4\pi(2m)^2 / (16\pi)} = m$. -/
theorem schwarzschildMetricCoeff_horizon {m : ℝ} (hm : 0 < m) :
    schwarzschildMetricCoeff m (2 * m) = 0 ∧
      √((4 * Real.pi * (2 * m) ^ 2) / (16 * Real.pi)) = m := by
  have hm0 : (2 : ℝ) * m ≠ 0 := by positivity
  refine ⟨by rw [schwarzschildMetricCoeff_apply, div_self hm0, sub_self], ?_⟩
  have hsq : (4 * Real.pi * (2 * m) ^ 2) / (16 * Real.pi) = m ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_sq hm.le]
end RotationalModels
/-! ### 5. Geroch--Huisken--Ilmanen monotonicity and saturation along inverse mean curvature flow -/

section InverseMeanCurvatureFlow
private lemma eq_on_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) :
    ∀ t ∈ Icc a b, g t = g a := by
  have hd : ∀ t ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) t := fun t ht ↦
    (hg_deriv t (by rwa [interior_Icc] at ht)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hd fun _ _ ↦ le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hd fun _ _ ↦ le_rfl
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, hab⟩ ht ht.1) (hmono ⟨le_rfl, hab⟩ ht ht.1)

/-- **Exponential area law along inverse mean curvature flow**: if $A$ is continuous on $[a, b]$
($a \le b$) and satisfies $A'(t) = A(t)$ on $(a, b)$, then $A(t) = A(a)e^{t - a}$ on $[a, b]$. -/
theorem imcf_area_eq_mul_exp {A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Icc a b))
    (hA_deriv : ∀ t ∈ Ioo a b, HasDerivAt A (A t) t) :
    ∀ t ∈ Icc a b, A t = A a * Real.exp (t - a) := by
  let g : ℝ → ℝ := fun t ↦ A t * Real.exp (-t)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hA_cont.mul (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g 0 t := fun t ht ↦ by
    convert (hA_deriv t ht).mul ((hasDerivAt_neg t).exp) using 1
    ring
  intro t ht
  have hgt : A t * Real.exp (-t) = A a * Real.exp (-a) :=
    eq_on_Icc_of_hasDerivAt_zero hab hg_cont hg_deriv t ht
  calc A t = (A t * Real.exp (-t)) * Real.exp t := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = (A a * Real.exp (-a)) * Real.exp t := by rw [hgt]
    _ = A a * Real.exp (t - a) := by rw [mul_assoc, ← Real.exp_add, sub_eq_neg_add]

/-- **Exact Hawking-mass evolution identity along inverse mean curvature flow**: if $A(t) > 0$,
$A'(t) = A(t)$, and $I$ has derivative $I'$ at $t$, then $s \mapsto m_{\mathrm{H}}(A(s), I(s))$ has
derivative
$\frac{1}{16\pi}\sqrt{\frac{A(t)}{16\pi}}\bigl(8\pi - \frac{1}{2}I(t) - I'\bigr)$ at $t$. -/
theorem hasDerivAt_hawkingMassFormula_of_imcf {A I_curv : ℝ → ℝ} {t I' : ℝ}
    (hAt : 0 < A t) (hA : HasDerivAt A (A t) t) (hI : HasDerivAt I_curv I' t) :
    HasDerivAt (fun s ↦ hawkingMassFormula (A s) (I_curv s))
      ((1 / (16 * Real.pi)) * √(A t / (16 * Real.pi)) *
        (8 * Real.pi - (1 / 2) * I_curv t - I')) t := by
  have hpi : 0 < 16 * Real.pi := by positivity
  have hpos : 0 < A t / (16 * Real.pi) := div_pos hAt hpi
  have hsqrt_pos : 0 < √(A t / (16 * Real.pi)) := Real.sqrt_pos_of_pos hpos
  have h1 : HasDerivAt (fun s ↦ √(A s / (16 * Real.pi)))
      (((A t / (16 * Real.pi)) / (2 * √(A t / (16 * Real.pi))))) t :=
    (hA.div_const (16 * Real.pi)).sqrt hpos.ne'
  have h2 : HasDerivAt (fun s ↦ 1 - I_curv s / (16 * Real.pi)) (0 - I' / (16 * Real.pi)) t :=
    (hasDerivAt_const t 1).sub (hI.div_const (16 * Real.pi))
  have hdiv_sqrt : (A t / (16 * Real.pi)) / (2 * √(A t / (16 * Real.pi))) =
      √(A t / (16 * Real.pi)) / 2 := by
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hsqrt_pos.ne')
    rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsqrt_pos.ne')]
    exact (calc √(A t / (16 * Real.pi)) / 2 * (2 * √(A t / (16 * Real.pi)))
        = √(A t / (16 * Real.pi)) ^ 2 := by ring
      _ = A t / (16 * Real.pi) := Real.sq_sqrt hpos.le).symm
  rw [hdiv_sqrt] at h1
  convert h1.fun_mul h2 using 1
  · rfl
  · field_simp [hpi.ne']
    ring

/-- **Geroch--Huisken--Ilmanen monotonicity along inverse mean curvature flow**: if $A > 0$ and $I$
are continuous on $[a, b]$ and satisfy $A'(t) = A(t)$ and the Geroch inequality
$I'(t) \le 8\pi - \frac{1}{2}I(t)$ on $(a, b)$, then $t \mapsto m_{\mathrm{H}}(A(t), I(t))$ is
nondecreasing on $[a, b]$. -/
theorem monotoneOn_hawkingMassFormula_of_imcf {A I_curv : ℝ → ℝ} {a b : ℝ}
    (hA_pos : ∀ t ∈ Icc a b, 0 < A t)
    (hA_cont : ContinuousOn A (Icc a b)) (hI_cont : ContinuousOn I_curv (Icc a b))
    (hA_deriv : ∀ t ∈ Ioo a b, HasDerivAt A (A t) t)
    (hgeroch :
      ∀ t ∈ Ioo a b, ∃ I', HasDerivAt I_curv I' t ∧ I' ≤ 8 * Real.pi - (1 / 2) * I_curv t) :
    MonotoneOn (fun t ↦ hawkingMassFormula (A t) (I_curv t)) (Icc a b) := by
  let M : ℝ → ℝ := fun t ↦ hawkingMassFormula (A t) (I_curv t)
  have hM_cont : ContinuousOn M (Icc a b) := by
    dsimp only [M, hawkingMassFormula_def]
    exact (Real.continuous_sqrt.comp_continuousOn (hA_cont.div_const _)).mul
      (continuousOn_const.sub (hI_cont.div_const _))
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hM_cont ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨I', hI', _⟩ := hgeroch t ht
    exact (hasDerivAt_hawkingMassFormula_of_imcf (hA_pos t (Ioo_subset_Icc_self ht))
      (hA_deriv t ht) hI').differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨I', hI', hle⟩ := hgeroch t ht
    have hd := hasDerivAt_hawkingMassFormula_of_imcf (hA_pos t (Ioo_subset_Icc_self ht))
      (hA_deriv t ht) hI'
    rw [hd.deriv]
    have hpref : 0 ≤ (1 / (16 * Real.pi)) * √(A t / (16 * Real.pi)) := by positivity
    exact mul_nonneg hpref (by linarith)

/-- **Three-way constant-mass saturation along inverse mean curvature flow**: for $a < b$, if
$A > 0$ satisfies $A'(t) = A(t)$ on $[a, b]$ and $I$ is differentiable on $[a, b]$ with
$I'(t) \le 8\pi - \frac{1}{2}I(t)$ on $[a, b]$, then the following are equivalent:
1. $m_{\mathrm{H}}(A(b), I(b)) = m_{\mathrm{H}}(A(a), I(a))$;
2. $I'(t) = 8\pi - \frac{1}{2}I(t)$ for all $t \in [a, b]$;
3. $I(t) = 16\pi - (16\pi - I(a))e^{-(t - a)/2}$ for all $t \in [a, b]$. -/
theorem imcf_hawkingMassFormula_eq_tfae {A I_curv : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA_pos : ∀ t ∈ Icc a b, 0 < A t)
    (hA_deriv : ∀ t ∈ Icc a b, HasDerivAt A (A t) t)
    (hI_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ I_curv t)
    (hgeroch : ∀ t ∈ Icc a b, deriv I_curv t ≤ 8 * Real.pi - (1 / 2) * I_curv t) :
    List.TFAE
      [hawkingMassFormula (A b) (I_curv b) = hawkingMassFormula (A a) (I_curv a),
       ∀ t ∈ Icc a b, deriv I_curv t = 8 * Real.pi - (1 / 2) * I_curv t,
       ∀ t ∈ Icc a b,
         I_curv t = 16 * Real.pi - (16 * Real.pi - I_curv a) * Real.exp (-(t - a) / 2)] := by
  have hA_cont : ContinuousOn A (Icc a b) :=
    fun t ht ↦ (hA_deriv t ht).continuousAt.continuousWithinAt
  have hI_cont : ContinuousOn I_curv (Icc a b) :=
    fun t ht ↦ (hI_diff t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (fun t ↦ hawkingMassFormula (A t) (I_curv t)) (Icc a b) :=
    monotoneOn_hawkingMassFormula_of_imcf hA_pos hA_cont hI_cont
      (fun t ht ↦ hA_deriv t (Ioo_subset_Icc_self ht))
      (fun t ht ↦ ⟨deriv I_curv t, (hI_diff t (Ioo_subset_Icc_self ht)).hasDerivAt,
        hgeroch t (Ioo_subset_Icc_self ht)⟩)
  tfae_have 1 → 2 := by
    intro heq t ht
    have hconst : ∀ s ∈ Icc a b,
        hawkingMassFormula (A s) (I_curv s) = hawkingMassFormula (A a) (I_curv a) := fun s hs ↦
      le_antisymm ((hmono hs ⟨hab.le, le_rfl⟩ hs.2).trans_eq heq)
        (hmono ⟨le_rfl, hab.le⟩ hs hs.1)
    have hd1 : HasDerivWithinAt (fun s ↦ hawkingMassFormula (A s) (I_curv s))
        ((1 / (16 * Real.pi)) * √(A t / (16 * Real.pi)) *
          (8 * Real.pi - (1 / 2) * I_curv t - deriv I_curv t)) (Icc a b) t :=
      (hasDerivAt_hawkingMassFormula_of_imcf (hA_pos t ht) (hA_deriv t ht)
        (hI_diff t ht).hasDerivAt).hasDerivWithinAt
    have hd0 : HasDerivWithinAt (fun s ↦ hawkingMassFormula (A s) (I_curv s)) 0 (Icc a b) t :=
      (hasDerivWithinAt_const t (Icc a b) (hawkingMassFormula (A a) (I_curv a))).congr
        hconst (hconst t ht)
    have hzero : (1 / (16 * Real.pi)) * √(A t / (16 * Real.pi)) *
        (8 * Real.pi - (1 / 2) * I_curv t - deriv I_curv t) = 0 :=
      (hd1.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
        (hd0.derivWithin (uniqueDiffOn_Icc hab t ht))
    have hpi : 0 < 16 * Real.pi := by positivity
    have hpos : 0 < (1 / (16 * Real.pi)) * √(A t / (16 * Real.pi)) :=
      mul_pos (div_pos one_pos hpi) (Real.sqrt_pos_of_pos (div_pos (hA_pos t ht) hpi))
    have hsub := (mul_eq_zero.mp hzero).resolve_left hpos.ne'
    linarith
  tfae_have 2 → 3 := by
    intro hode
    let q : ℝ → ℝ := fun t ↦ (I_curv t - 16 * Real.pi) * Real.exp (t / 2)
    have hq_cont : ContinuousOn q (Icc a b) :=
      (hI_cont.sub continuousOn_const).mul
        (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn
    have hq_deriv : ∀ t ∈ Ioo a b, HasDerivAt q 0 t := fun t ht ↦ by
      have ht' := Ioo_subset_Icc_self ht
      have hdI : HasDerivAt (fun s ↦ I_curv s - 16 * Real.pi) (deriv I_curv t - 0) t :=
        (hI_diff t ht').hasDerivAt.sub (hasDerivAt_const t (16 * Real.pi))
      have hde : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        simpa [mul_comm] using hlin.exp
      convert hdI.fun_mul hde using 1
      rw [hode t ht']
      ring
    intro t ht
    have hqt : (I_curv t - 16 * Real.pi) * Real.exp (t / 2) =
        (I_curv a - 16 * Real.pi) * Real.exp (a / 2) :=
      eq_on_Icc_of_hasDerivAt_zero hab.le hq_cont hq_deriv t ht
    have hmul : I_curv t - 16 * Real.pi =
        (I_curv a - 16 * Real.pi) * Real.exp (-(t - a) / 2) := by
      calc I_curv t - 16 * Real.pi
          = ((I_curv t - 16 * Real.pi) * Real.exp (t / 2)) * Real.exp (-(t / 2)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = ((I_curv a - 16 * Real.pi) * Real.exp (a / 2)) * Real.exp (-(t / 2)) := by rw [hqt]
        _ = (I_curv a - 16 * Real.pi) * Real.exp (-(t - a) / 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    linarith
  tfae_have 3 → 1 := by
    intro hform
    have hA_exp := imcf_area_eq_mul_exp hab.le hA_cont
      (fun t ht ↦ hA_deriv t (Ioo_subset_Icc_self ht)) b ⟨hab.le, le_rfl⟩
    have hIb := hform b ⟨hab.le, le_rfl⟩
    have hpi : 0 < 16 * Real.pi := by positivity
    have hAa_nn : 0 ≤ A a / (16 * Real.pi) :=
      div_nonneg (hA_pos a ⟨le_rfl, hab.le⟩).le hpi.le
    have hAb_div : A b / (16 * Real.pi) = (A a / (16 * Real.pi)) * Real.exp (b - a) := by
      rw [hA_exp, mul_div_right_comm]
    have hsqrt_exp : √(Real.exp (b - a)) = Real.exp ((b - a) / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos ((b - a) / 2)).le, sq, ← Real.exp_add]
      congr 2
      ring
    have hI_factor : 1 - I_curv b / (16 * Real.pi) =
        (1 - I_curv a / (16 * Real.pi)) * Real.exp (-(b - a) / 2) := by
      rw [hIb]
      field_simp [hpi.ne']
      ring
    calc hawkingMassFormula (A b) (I_curv b)
        = √((A a / (16 * Real.pi)) * Real.exp (b - a)) *
            ((1 - I_curv a / (16 * Real.pi)) * Real.exp (-(b - a) / 2)) := by
          rw [hawkingMassFormula_def, hAb_div, hI_factor]
      _ = √(A a / (16 * Real.pi)) * (1 - I_curv a / (16 * Real.pi)) *
            (Real.exp ((b - a) / 2) * Real.exp (-(b - a) / 2)) := by
          rw [Real.sqrt_mul hAa_nn, hsqrt_exp]
          ring
      _ = hawkingMassFormula (A a) (I_curv a) := by
          rw [← Real.exp_add, show (b - a) / 2 + -(b - a) / 2 = 0 by ring, Real.exp_zero,
            mul_one, ← hawkingMassFormula_def]
  tfae_finish
end InverseMeanCurvatureFlow
/-! ### 6. Spherically symmetric Riemannian Penrose inequality and Schwarzschild rigidity -/

section RotationalPenrose
/-- **Differential Misner--Sharp mass law**: if $r \neq 0$ and $u$ is differentiable at $r$, then
$s \mapsto m_{\mathrm{rot}}(u, s)$ has derivative $\frac{1}{4} r^2 R_{\mathrm{rot}}(u, r)$
at $r$. -/
theorem hasDerivAt_rotationalHawkingMass {u : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hu : DifferentiableAt ℝ u r) :
    HasDerivAt (rotationalHawkingMass u) ((r ^ 2 / 4) * rotationalScalarCurv u r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) r := (hasDerivAt_id r).div_const 2
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - u s) (0 - deriv u r) r :=
    (hasDerivAt_const r 1).sub hu.hasDerivAt
  convert h1.fun_mul h2 using 1
  · rfl
  · rw [rotationalScalarCurv_apply]
    field_simp [hr]
    ring

/-- **Integral Misner--Sharp mass formula**: for $0 < r_0 \le R$, if $u$ is differentiable on
$[r_0, R]$ with continuous derivative on $[r_0, R]$, then
$m_{\mathrm{rot}}(u, R) - m_{\mathrm{rot}}(u, r_0) =
\frac{1}{4}\int_{r_0}^R r^2 R_{\mathrm{rot}}(u, r)\,dr$. -/
theorem rotationalHawkingMass_sub_eq_integral {u : ℝ → ℝ} {r₀ R : ℝ} (hr₀ : 0 < r₀)
    (hR : r₀ ≤ R) (hu_diff : ∀ r ∈ Icc r₀ R, DifferentiableAt ℝ u r)
    (hu_cont : ContinuousOn (deriv u) (Icc r₀ R)) :
    rotationalHawkingMass u R - rotationalHawkingMass u r₀ =
      (1 / 4 : ℝ) * ∫ r in r₀..R, r ^ 2 * rotationalScalarCurv u r := by
  have hu_c : ContinuousOn u (Icc r₀ R) :=
    fun r hr ↦ (hu_diff r hr).continuousAt.continuousWithinAt
  have hcont_integrand : ContinuousOn (fun r ↦ r ^ 2 * rotationalScalarCurv u r) (Icc r₀ R) := by
    have hpt : EqOn (fun r ↦ r ^ 2 * rotationalScalarCurv u r)
        (fun r ↦ 2 * (1 - u r - r * deriv u r)) (Icc r₀ R) := fun r hr ↦ by
      have hr_ne : r ≠ 0 := (hr₀.trans_le hr.1).ne'
      dsimp only
      rw [rotationalScalarCurv_apply]
      field_simp [hr_ne]
    exact (continuousOn_const.mul ((continuousOn_const.sub hu_c).sub
      (continuousOn_id.mul hu_cont))).congr hpt
  have hint : IntervalIntegrable (fun r ↦ (1 / 4 : ℝ) * (r ^ 2 * rotationalScalarCurv u r))
      volume r₀ R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    exact (continuousOn_const.mul hcont_integrand).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := rotationalHawkingMass u)
    (f' := fun r ↦ (1 / 4 : ℝ) * (r ^ 2 * rotationalScalarCurv u r))
    (fun r hr ↦ by
      rw [uIcc_of_le hR] at hr
      have hr_ne : r ≠ 0 := (hr₀.trans_le hr.1).ne'
      convert hasDerivAt_rotationalHawkingMass hr_ne (hu_diff r hr) using 1
      ring)
    hint
  rw [← hftc, intervalIntegral.integral_const_mul]

/-- **Radial monotonicity of rotational Hawking mass** under nonnegative scalar curvature on
$[r_0, \infty)$ ($r_0 > 0$). -/
theorem monotoneOn_rotationalHawkingMass {u : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hu_diff : ∀ r ∈ Ici r₀, DifferentiableAt ℝ u r)
    (hscal : ∀ r ∈ Ici r₀, 0 ≤ rotationalScalarCurv u r) :
    MonotoneOn (rotationalHawkingMass u) (Ici r₀) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r₀)
    (fun r hr ↦ (hasDerivAt_rotationalHawkingMass (hr₀.trans_le hr).ne'
      (hu_diff r hr)).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hasDerivAt_rotationalHawkingMass (hr₀.trans_le (interior_subset hr)).ne'
      (hu_diff r (interior_subset hr))).hasDerivWithinAt)
    (fun r hr ↦ mul_nonneg (by positivity) (hscal r (interior_subset hr)))

/-- **Spherically symmetric Riemannian Penrose inequality**: if $r_0 > 0$, $u$ is differentiable on
$[r_0, \infty)$ with minimal horizon $u(r_0) = 0$ of area $A_0 = 4\pi r_0^2$, nonnegative scalar
curvature $R_{\mathrm{rot}}(u, r) \ge 0$ on $[r_0, \infty)$, and asymptotic ADM mass
$\lim_{r \to \infty} m_{\mathrm{rot}}(u, r) = m_{\mathrm{ADM}}$, then
$\sqrt{A_0 / (16\pi)} = \frac{r_0}{2} \le m_{\mathrm{ADM}}$. -/
theorem rotational_penrose_inequality {u : ℝ → ℝ} {r₀ m_adm : ℝ} (hr₀ : 0 < r₀)
    (hu_diff : ∀ r ∈ Ici r₀, DifferentiableAt ℝ u r) (hu₀ : u r₀ = 0)
    (hscal : ∀ r ∈ Ici r₀, 0 ≤ rotationalScalarCurv u r)
    (hadm : Tendsto (rotationalHawkingMass u) atTop (𝓝 m_adm)) :
    √((4 * Real.pi * r₀ ^ 2) / (16 * Real.pi)) = r₀ / 2 ∧
      √((4 * Real.pi * r₀ ^ 2) / (16 * Real.pi)) ≤ m_adm := by
  have harea : √((4 * Real.pi * r₀ ^ 2) / (16 * Real.pi)) = r₀ / 2 := by
    have hsq : (4 * Real.pi * r₀ ^ 2) / (16 * Real.pi) = (r₀ / 2) ^ 2 := by
      field_simp
      ring
    rw [hsq, Real.sqrt_sq (half_pos hr₀).le]
  have hmono := monotoneOn_rotationalHawkingMass hr₀ hu_diff hscal
  have hm₀ : rotationalHawkingMass u r₀ = r₀ / 2 := by simp [hu₀]
  have hev : ∀ᶠ r in atTop, r₀ / 2 ≤ rotationalHawkingMass u r := by
    filter_upwards [eventually_ge_atTop r₀] with r hr
    exact hm₀ ▸ hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
  exact ⟨harea, harea.symm ▸ ge_of_tendsto hadm hev⟩

/-- **Three-way Schwarzschild rigidity in the spherically symmetric Riemannian Penrose inequality**:
under the hypotheses of `TauCeti.rotational_penrose_inequality`, the following are equivalent:
1. $m_{\mathrm{ADM}} = \sqrt{4\pi r_0^2 / (16\pi)}$;
2. $R_{\mathrm{rot}}(u, r) = 0$ for all $r \ge r_0$;
3. $u(r) = 1 - \frac{r_0}{r} = u_{\mathrm{Schw}, r_0 / 2}(r)$ for all $r \ge r_0$. -/
theorem rotational_penrose_eq_tfae {u : ℝ → ℝ} {r₀ m_adm : ℝ} (hr₀ : 0 < r₀)
    (hu_diff : ∀ r ∈ Ici r₀, DifferentiableAt ℝ u r) (hu₀ : u r₀ = 0)
    (hscal : ∀ r ∈ Ici r₀, 0 ≤ rotationalScalarCurv u r)
    (hadm : Tendsto (rotationalHawkingMass u) atTop (𝓝 m_adm)) :
    List.TFAE
      [m_adm = √((4 * Real.pi * r₀ ^ 2) / (16 * Real.pi)),
       ∀ r ∈ Ici r₀, rotationalScalarCurv u r = 0,
       ∀ r ∈ Ici r₀, u r = schwarzschildMetricCoeff (r₀ / 2) r] := by
  obtain ⟨harea, _⟩ := rotational_penrose_inequality hr₀ hu_diff hu₀ hscal hadm
  have hmono := monotoneOn_rotationalHawkingMass hr₀ hu_diff hscal
  have hm₀ : rotationalHawkingMass u r₀ = r₀ / 2 := by simp [hu₀]
  tfae_have 1 → 3 := by
    intro heq R hR
    have hmadm : m_adm = r₀ / 2 := heq.trans harea
    have hlow : r₀ / 2 ≤ rotationalHawkingMass u R := hm₀ ▸ hmono le_rfl hR hR
    have hupp : rotationalHawkingMass u R ≤ m_adm :=
      ge_of_tendsto hadm (by
        filter_upwards [eventually_ge_atTop R] with r hr
        exact hmono hR (mem_Ici.mpr (mem_Ici.mp hR |>.trans hr)) hr)
    have hmR : rotationalHawkingMass u R = r₀ / 2 := le_antisymm (hupp.trans_eq hmadm) hlow
    have hR_pos : 0 < R := hr₀.trans_le hR
    rw [rotationalHawkingMass_apply] at hmR
    rw [schwarzschildMetricCoeff_apply]
    field_simp [hR_pos.ne'] at hmR ⊢
    linarith
  tfae_have 3 → 2 := by
    intro huschw r hr
    have hr_pos : 0 < r := hr₀.trans_le hr
    have hconst : ∀ s ∈ Ici r₀, rotationalHawkingMass u s = r₀ / 2 := fun s hs ↦ by
      have hs_pos : 0 < s := hr₀.trans_le hs
      rw [rotationalHawkingMass_apply, huschw s hs, schwarzschildMetricCoeff_apply]
      field_simp [hs_pos.ne']
      ring
    have hd1 : HasDerivWithinAt (rotationalHawkingMass u)
        ((r ^ 2 / 4) * rotationalScalarCurv u r) (Ici r₀) r :=
      (hasDerivAt_rotationalHawkingMass hr_pos.ne' (hu_diff r hr)).hasDerivWithinAt
    have hd0 : HasDerivWithinAt (rotationalHawkingMass u) 0 (Ici r₀) r :=
      (hasDerivWithinAt_const r (Ici r₀) (r₀ / 2)).congr hconst (hconst r hr)
    have hzero : (r ^ 2 / 4) * rotationalScalarCurv u r = 0 :=
      (hd1.derivWithin (uniqueDiffOn_Ici r₀ r hr)).symm.trans
        (hd0.derivWithin (uniqueDiffOn_Ici r₀ r hr))
    have hr2_ne : r ^ 2 / 4 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hzero).resolve_left hr2_ne
  tfae_have 2 → 1 := by
    intro hflat
    have hconst : ∀ R ∈ Ici r₀, rotationalHawkingMass u R = r₀ / 2 := fun R hR ↦ by
      have hm_cont : ContinuousOn (rotationalHawkingMass u) (Icc r₀ R) := fun s hs ↦
        (hasDerivAt_rotationalHawkingMass (hr₀.trans_le hs.1).ne'
          (hu_diff s hs.1)).continuousAt.continuousWithinAt
      have hm_d0 : ∀ s ∈ Ioo r₀ R, HasDerivAt (rotationalHawkingMass u) 0 s := fun s hs ↦ by
        have hd := hasDerivAt_rotationalHawkingMass (hr₀.trans hs.1).ne' (hu_diff s hs.1.le)
        rwa [hflat s hs.1.le, mul_zero] at hd
      exact (eq_on_Icc_of_hasDerivAt_zero hR hm_cont hm_d0 R ⟨hR, le_rfl⟩).trans hm₀
    have htend : Tendsto (rotationalHawkingMass u) atTop (𝓝 (r₀ / 2)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop r₀] with r hr
        exact (hconst r hr).symm)
    exact (tendsto_nhds_unique hadm htend).trans harea.symm
  tfae_finish

/-- Negative-scalar-curvature radial metric coefficient $u_{\mathrm{neg}}(r_0, r) = 1 - r_0^2 / r^2$
exhibiting strict failure of the Riemannian Penrose inequality when $R_{\mathrm{rot}} \ge 0$ is
omitted. -/
def negScalarHorizonCoeff (r₀ r : ℝ) : ℝ :=
  1 - r₀ ^ 2 / r ^ 2

/-- Evaluation formula for `TauCeti.negScalarHorizonCoeff`. -/
@[simp, grind =]
theorem negScalarHorizonCoeff_apply (r₀ r : ℝ) :
    negScalarHorizonCoeff r₀ r = 1 - r₀ ^ 2 / r ^ 2 := rfl

/-- **Necessity of nonnegative scalar curvature for the Penrose inequality**: for every $r_0 > 0$,
`TauCeti.negScalarHorizonCoeff r₀` vanishes at the horizon $r_0$, is strictly positive on
$(r_0, \infty)$, has strictly negative rotational scalar curvature $-2r_0^2 / r^4 < 0$ on
$(r_0, \infty)$, and has asymptotic ADM mass $0 < \frac{r_0}{2} = \sqrt{4\pi r_0^2 / (16\pi)}$. -/
theorem negScalarHorizonCoeff_penrose_counterexample {r₀ : ℝ} (hr₀ : 0 < r₀) :
    negScalarHorizonCoeff r₀ r₀ = 0 ∧
      (∀ r > r₀, 0 < negScalarHorizonCoeff r₀ r) ∧
      (∀ r > r₀,
        rotationalScalarCurv (negScalarHorizonCoeff r₀) r = -2 * r₀ ^ 2 / r ^ 4 ∧
          rotationalScalarCurv (negScalarHorizonCoeff r₀) r < 0) ∧
      Tendsto (rotationalHawkingMass (negScalarHorizonCoeff r₀)) atTop (𝓝 0) ∧
      0 < √((4 * Real.pi * r₀ ^ 2) / (16 * Real.pi)) := by
  have hr₀_sq_ne : r₀ ^ 2 ≠ 0 := by positivity
  refine ⟨by rw [negScalarHorizonCoeff_apply, div_self hr₀_sq_ne, sub_self], ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hr_pos : 0 < r := hr₀.trans hr
    have hlt : r₀ ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr₀, abs_of_pos hr_pos]; exact hr)
    rw [negScalarHorizonCoeff_apply, sub_pos, div_lt_one (sq_pos_of_pos hr_pos)]
    exact hlt
  · intro r hr
    have hr_pos : 0 < r := hr₀.trans hr
    have hd : HasDerivAt (negScalarHorizonCoeff r₀) (2 * r₀ ^ 2 / r ^ 3) r := by
      have hpow : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) r :=
        (hasDerivAt_pow 2 r).inv (sq_pos_of_pos hr_pos).ne'
      have hsub := (hasDerivAt_const r 1).sub (hpow.const_mul (r₀ ^ 2))
      convert hsub using 1
      · ext s; simp [div_eq_mul_inv]
      · field_simp [hr_pos.ne']
        ring
    have hcurv : rotationalScalarCurv (negScalarHorizonCoeff r₀) r = -2 * r₀ ^ 2 / r ^ 4 := by
      rw [rotationalScalarCurv_apply, hd.deriv, negScalarHorizonCoeff_apply]
      field_simp [hr_pos.ne']
      ring
    refine ⟨hcurv,
      hcurv ▸ div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hr₀]) (by positivity)⟩
  · have hmass : ∀ᶠ r in atTop,
        rotationalHawkingMass (negScalarHorizonCoeff r₀) r = (r₀ ^ 2 / 2) * r⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [rotationalHawkingMass_apply, negScalarHorizonCoeff_apply]
      field_simp [hr.ne']
      ring
    simpa only [mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (r₀ ^ 2 / 2)).congr' (hmass.mono fun _ h ↦ h.symm)
  · exact Real.sqrt_pos_of_pos (by positivity)
end RotationalPenrose
end TauCeti

end
