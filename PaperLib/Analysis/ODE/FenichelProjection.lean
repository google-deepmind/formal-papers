/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Factored Critical-Manifold Linearization, Oblique Fenichel Projectors, and QSS Vector Fields

This module develops the coordinate-free operator and matrix algebra underlying geometric singular
perturbation theory (GSPT) and classical quasi-steady-state (QSS) reduction in non-standard form
$\dot{x} = N(x) f(x) + \varepsilon G(x, \varepsilon)$ under standard Lean axioms:

1. **Factored critical-manifold linearization**: critical locus `ODE.factoredCriticalSet`,
   Fréchet derivative $Dh(x) = N(x) \circ Df(x)$ at any zero $f(x) = 0$ under continuity of $N$ at
   $x$, and direct-sum splitting $E = \ker Df(x) \oplus \mathrm{im}\, N(x)$ under two-sided
   invertibility of $Df(x) \circ N(x)$.
2. **Oblique Fenichel tangent projector and reduced vector field**: projector
   `ODE.fenichelProj` ($I - N \circ S^{-1} \circ Df$), idempotence, fiber annihilation, exact
   kernel/range, oblique-projector uniqueness, and `ODE.fenichelReducedField` with tangency and
   first-integral conservation on convex time domains.
3. **Finite-dimensional matrix formulation**: `ODE.fenichelMatrixProj` ($I - N (Df\, N)^{-1} Df$)
   and `ODE.fenichelMatrixReducedField` under `IsUnit (Df * N).det`, operator bridge via
   `LinearMap.toContinuousLinearMap`, and scalar-fiber ($r = \mathrm{Fin}\, 1$) entrywise formula.
4. **Standard fast/slow form and implicit-graph equivalence (`E₁ × E₂`)**:
   `ODE.fenichelStandardProj` and `ODE.fenichelStandardReducedField`, consistency with `N = inr`
   and `Df = Dx.coprod Dy`, implicit graph derivative $DX = -D_y^{-1} \circ D_x$, and trajectory
   equivalence on $y = X(x)$.
5. **Loss of normal hyperbolicity and witnesses**: rank-drop non-splitting criteria when
   $\ker(Df \circ N) \neq \{0\}$ or $\det(Df\, N) = 0$, planar oblique projector witness
   ($P^{\mathsf{T}} \neq P$), and transcritical bifurcation witness $h(x, y) = (0, x^2 - y^2)$.

## References

* N. Fenichel (1979), *Geometric singular perturbation theory for ordinary differential
  equations*, J. Differential Equations 31, 53–98.
* A. Goeke, S. Walcher, and E. Zerz (2015), J. Differential Equations 259, 1149–1180; (2017),
  Physica D 345, 11–26.
* M. Wechselberger (2020), *Geometric Singular Perturbation Theory Beyond the Standard Forms*,
  Springer, Chapter 3.
* Justin Eilertsen, Malgorzata Anna Tyczynska, Santiago Schnell, *Hunting $\varepsilon$: The
  origin and validity of quasi-steady-state reductions in enzyme kinetics*, arXiv:2109.03957
  (2021) (source licensed under CC BY 4.0).

## Main declarations

* `ODE.factoredCriticalSet`, `ODE.hasFDerivAt_factoredField_of_eq_zero`,
  `ODE.isCompl_ker_range_of_twoSidedInv`, `ODE.isCompl_ker_range_factoredLinearization`.
* `ODE.fenichelProj`, `ODE.fenichelProj_comp_self`, `ODE.eq_fenichelProj_iff`,
  `ODE.fenichelReducedField`, `ODE.mem_factoredCriticalSet_of_fenichelReducedField`.
* `ODE.fenichelMatrixProj`, `ODE.fenichelMatrixReducedField`, `ODE.isUnit_det_mul_fin_one_iff`,
  `ODE.toContinuousLinearMap_fenichelMatrixProj`, `ODE.fenichelMatrixProj_fin_one_apply`.
* `ODE.fenichelStandardProj`, `ODE.fenichelStandardReducedField`, `ODE.implicitGraph_fderiv_eq`,
  `ODE.hasDerivWithinAt_graph_iff_fenichelStandardReducedField`.
* `ODE.not_isCompl_ker_range_of_injective`, `ODE.not_isCompl_ker_range_of_det_eq_zero`,
  `ODE.oblique_fenichelMatrixProj_planar_witness`,
  `ODE.transcritical_fenichel_hyperbolicity_witness`.

## Source correspondence

-

  (Section 1);

  (Section 2);
 (Section 3);
  (Section 4);
  (Sections 5–6).
-/

public section

open Filter Function Set
open scoped Matrix Topology

namespace ODE

/-! ## 1. Factored Critical-Manifold Linearization -/

section FactoredCriticalSet

variable {E F : Type*} [Zero F]

/-- The **factored critical locus** $\{x \in E \mid f(x) = 0\}$ defined by `f : E → F`. -/
def factoredCriticalSet (f : E → F) : Set E := {x | f x = 0}

/-- Defining equality for `ODE.factoredCriticalSet`. -/
theorem factoredCriticalSet_def (f : E → F) : factoredCriticalSet f = {x | f x = 0} := by rfl

@[simp, grind =]
theorem mem_factoredCriticalSet_iff {f : E → F} {x : E} :
    x ∈ factoredCriticalSet f ↔ f x = 0 := by rfl

end FactoredCriticalSet

section FactoredLinearization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- When `N x` is injective, `N x (f x) = 0` is equivalent to `f x = 0`. -/
theorem factoredField_eq_zero_iff {N : E → F →L[ℝ] E} {f : E → F} {x : E}
    (hN : Injective (N x)) : N x (f x) = 0 ↔ f x = 0 :=
  ⟨fun h ↦ hN (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

/-- Membership in `factoredCriticalSet f` is equivalent to `N x (f x) = 0` when `N x` is
injective. -/
theorem mem_factoredCriticalSet_iff_factoredField_eq_zero {N : E → F →L[ℝ] E} {f : E → F}
    {x : E} (hN : Injective (N x)) : x ∈ factoredCriticalSet f ↔ N x (f x) = 0 :=
  (factoredField_eq_zero_iff hN).symm

/-- **Product-rule linearization at a critical point**: if `f x = 0`, `f` has Fréchet derivative
`Df` at `x`, and `N : E → F →L[ℝ] E` is continuous at `x`, then `y ↦ N y (f y)` has Fréchet
derivative `(N x).comp Df` at `x`. -/
theorem hasFDerivAt_factoredField_of_eq_zero {N : E → F →L[ℝ] E} {f : E → F}
    {Df : E →L[ℝ] F} {x : E} (hN : ContinuousAt N x) (hf : HasFDerivAt f Df x) (hx : f x = 0) :
    HasFDerivAt (fun y ↦ N y (f y)) ((N x).comp Df) x := by
  have hmain : HasFDerivAt (fun y ↦ N x (f y)) ((N x).comp Df) x := (N x).hasFDerivAt.comp x hf
  have hrem : HasFDerivAt (fun y ↦ (N y - N x) (f y)) (0 : E →L[ℝ] E) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hM_pos : 0 < 1 + ‖Df‖ := by positivity
    have hε : 0 < c / (1 + ‖Df‖) := div_pos hc hM_pos
    have hshift : ContinuousAt (fun h : E ↦ x + h) 0 := by fun_prop
    have hN0 : ContinuousAt (fun h : E ↦ ‖N (x + h) - N x‖) 0 := by
      have hNx : ContinuousAt N (x + 0) := by simpa using hN
      exact ((hNx.comp_of_eq hshift rfl).sub continuousAt_const).norm
    have hN_ev : ∀ᶠ h : E in 𝓝 0, ‖N (x + h) - N x‖ < c / (1 + ‖Df‖) := by
      have hlim : Tendsto (fun h : E ↦ ‖N (x + h) - N x‖) (𝓝 0) (𝓝 0) := by
        simpa using hN0.tendsto
      exact hlim.eventually (gt_mem_nhds hε)
    have hf_ev : ∀ᶠ h : E in 𝓝 0, ‖f (x + h) - f x - Df h‖ ≤ 1 * ‖h‖ :=
      Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf) zero_lt_one
    filter_upwards [hN_ev, hf_ev] with h hNh hfh
    have hfy : ‖f (x + h)‖ ≤ (1 + ‖Df‖) * ‖h‖ := by
      calc
        ‖f (x + h)‖ = ‖(f (x + h) - f x - Df h) + Df h‖ := by simp [hx]
        _ ≤ ‖f (x + h) - f x - Df h‖ + ‖Df h‖ := norm_add_le _ _
        _ ≤ 1 * ‖h‖ + ‖Df‖ * ‖h‖ := add_le_add hfh (Df.le_opNorm h)
        _ = (1 + ‖Df‖) * ‖h‖ := by ring
    simp only [hx, map_zero, sub_zero, zero_apply]
    calc
      ‖(N (x + h) - N x) (f (x + h))‖
          ≤ ‖N (x + h) - N x‖ * ‖f (x + h)‖ := (N (x + h) - N x).le_opNorm _
      _ ≤ (c / (1 + ‖Df‖)) * ((1 + ‖Df‖) * ‖h‖) :=
          mul_le_mul hNh.le hfy (norm_nonneg _) hε.le
      _ = c * ‖h‖ := by field_simp
  refine (hmain.add hrem).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_fderiv
    (add_zero _)
  simp

/-- Formula `fderiv ℝ (fun y ↦ N y (f y)) x = (N x).comp (fderiv ℝ f x)` at `f x = 0`. -/
theorem fderiv_factoredField_of_eq_zero {N : E → F →L[ℝ] E} {f : E → F} {x : E}
    (hN : ContinuousAt N x) (hf : DifferentiableAt ℝ f x) (hx : f x = 0) :
    fderiv ℝ (fun y ↦ N y (f y)) x = (N x).comp (fderiv ℝ f x) :=
  (hasFDerivAt_factoredField_of_eq_zero hN hf.hasFDerivAt hx).fderiv

/-- Linearization of a constant-operator factored field `y ↦ N₀ (f y)` at any point `x`. -/
theorem hasFDerivAt_const_factoredField (N₀ : F →L[ℝ] E) {f : E → F} {Df : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f Df x) : HasFDerivAt (fun y ↦ N₀ (f y)) (N₀.comp Df) x :=
  N₀.hasFDerivAt.comp x hf

/-- If `Df.comp N` admits a continuous linear left inverse `SInv`, then `N` is injective. -/
theorem injective_of_comp_left_inv {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F) : Injective N := by
  intro w₁ w₂ hw
  have h₁ := DFunLike.congr_fun hleft w₁
  have h₂ := DFunLike.congr_fun hleft w₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₁ h₂
  rw [← h₁, ← h₂, hw]

/-- If `Df.comp N` admits a continuous linear right inverse `SInv`, then `Df` is surjective. -/
theorem surjective_of_comp_right_inv {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) : Surjective Df := fun w ↦
  ⟨N (SInv w), by simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hright w⟩

/-- Whenever `N` is injective, `ker (N.comp Df) = ker Df`. -/
theorem ker_comp_eq_ker_of_injective {N : F →L[ℝ] E} (Df : E →L[ℝ] F) (hN : Injective N) :
    LinearMap.ker (N.comp Df).toLinearMap = LinearMap.ker Df.toLinearMap := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  exact ⟨fun h ↦ hN (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

/-- When `Df.comp N` has a left inverse `SInv`, `ker (N.comp Df) = ker Df`. -/
theorem ker_factoredLinearization_eq_ker {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F) :
    LinearMap.ker (N.comp Df).toLinearMap = LinearMap.ker Df.toLinearMap :=
  ker_comp_eq_ker_of_injective Df (injective_of_comp_left_inv hleft)

/-- Whenever `Df` is surjective, `range (N.comp Df) = range N`. -/
theorem range_comp_eq_range_of_surjective (N : F →L[ℝ] E) {Df : E →L[ℝ] F} (hDf : Surjective Df) :
    LinearMap.range (N.comp Df).toLinearMap = LinearMap.range N.toLinearMap := by
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨Df u, hu⟩, fun ⟨w, hw⟩ ↦ let ⟨u, hu⟩ := hDf w; ⟨u, hu ▸ hw⟩⟩

/-- When `Df.comp N` has a right inverse `SInv`, `range (N.comp Df) = range N`. -/
theorem range_factoredLinearization_eq_range {N : F →L[ℝ] E} {Df : E →L[ℝ] F}
    {SInv : F →L[ℝ] F} (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) :
    LinearMap.range (N.comp Df).toLinearMap = LinearMap.range N.toLinearMap :=
  range_comp_eq_range_of_surjective N (surjective_of_comp_right_inv hright)

/-- **Normal-hyperbolicity direct-sum splitting**: if `Df.comp N` admits a two-sided continuous
linear inverse `SInv`, then `E` decomposes as `ker Df ⊕ range N`. -/
theorem isCompl_ker_range_of_twoSidedInv {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F)
    (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) :
    IsCompl (LinearMap.ker Df.toLinearMap) (LinearMap.range N.toLinearMap) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨fun ⟨hv, w, hw⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨map_zero Df, 0, map_zero N⟩⟩
    subst hw
    have h := DFunLike.congr_fun hleft w
    have hw0 : w = 0 := by simpa [ContinuousLinearMap.comp_apply, hv] using h.symm
    simp [hw0]
  · ext v
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_sup.mpr ⟨v - N (SInv (Df v)), ?_, N (SInv (Df v)), ⟨SInv (Df v), rfl⟩,
      sub_add_cancel _ _⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    simpa [ContinuousLinearMap.comp_apply, sub_eq_zero] using
      (DFunLike.congr_fun hright (Df v)).symm

/-- Direct-sum splitting `ker Df ⊕ range N` when `Df.comp N` comes from `S : F ≃L[ℝ] F`. -/
theorem isCompl_ker_range_of_continuousLinearEquiv {N : F →L[ℝ] E} {Df : E →L[ℝ] F}
    (S : F ≃L[ℝ] F) (hS : Df.comp N = S.toContinuousLinearMap) :
    IsCompl (LinearMap.ker Df.toLinearMap) (LinearMap.range N.toLinearMap) := by
  refine isCompl_ker_range_of_twoSidedInv (SInv := S.symm.toContinuousLinearMap) ?_ ?_ <;>
    · rw [hS]; ext w; simp

/-- Direct-sum splitting `E = ker (N.comp Df) ⊕ range (N.comp Df)` for `Dh(x) = (N x).comp Df`. -/
theorem isCompl_ker_range_factoredLinearization {N : F →L[ℝ] E} {Df : E →L[ℝ] F}
    {SInv : F →L[ℝ] F} (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F)
    (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) :
    IsCompl (LinearMap.ker (N.comp Df).toLinearMap)
      (LinearMap.range (N.comp Df).toLinearMap) := by
  rw [ker_factoredLinearization_eq_ker hleft, range_factoredLinearization_eq_range hright]
  exact isCompl_ker_range_of_twoSidedInv hleft hright

end FactoredLinearization

/-! ## 2. Oblique Fenichel Tangent Projector and Leading-Order QSS Vector Field -/

section FenichelProjector

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **oblique Fenichel tangent projector** `I - N ∘ SInv ∘ Df` projecting `E` onto `ker Df`
along the fast fiber `range N`. -/
def fenichelProj (N : F →L[ℝ] E) (Df : E →L[ℝ] F) (SInv : F →L[ℝ] F) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - N.comp (SInv.comp Df)

/-- Defining operator identity for `ODE.fenichelProj`. -/
theorem fenichelProj_def (N : F →L[ℝ] E) (Df : E →L[ℝ] F) (SInv : F →L[ℝ] F) :
    fenichelProj N Df SInv = ContinuousLinearMap.id ℝ E - N.comp (SInv.comp Df) := by rfl

@[simp, grind =]
theorem fenichelProj_apply (N : F →L[ℝ] E) (Df : E →L[ℝ] F) (SInv : F →L[ℝ] F) (v : E) :
    fenichelProj N Df SInv v = v - N (SInv (Df v)) := by rfl

/-- `fenichelProj` fixes every tangent vector `v` with `Df v = 0`. -/
theorem fenichelProj_apply_of_eq_zero (N : F →L[ℝ] E) {Df : E →L[ℝ] F} (SInv : F →L[ℝ] F)
    {v : E} (hv : Df v = 0) : fenichelProj N Df SInv v = v := by simp [hv]

/-- When `SInv` is a left inverse of `Df.comp N`, `(fenichelProj N Df SInv).comp N = 0`. -/
theorem fenichelProj_comp_right {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F) :
    (fenichelProj N Df SInv).comp N = 0 := by
  ext w
  have h := DFunLike.congr_fun hleft w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  simp [h]

/-- When `SInv` is a left inverse of `Df.comp N`, `fenichelProj` annihilates `range N`. -/
theorem fenichelProj_apply_eq_zero_of_mem_range {N : F →L[ℝ] E} {Df : E →L[ℝ] F}
    {SInv : F →L[ℝ] F} (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F) {v : E}
    (hv : v ∈ LinearMap.range N.toLinearMap) : fenichelProj N Df SInv v = 0 := by
  obtain ⟨w, rfl⟩ := hv
  simpa using DFunLike.congr_fun (fenichelProj_comp_right hleft) w

/-- When `SInv` is a right inverse of `Df.comp N`, `Df.comp (fenichelProj N Df SInv) = 0`. -/
theorem comp_fenichelProj_eq_zero {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) :
    Df.comp (fenichelProj N Df SInv) = 0 := by
  ext v
  have h := DFunLike.congr_fun hright (Df v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  simp [h]

/-- Every projected vector `fenichelProj N Df SInv v` lies in `ker Df` under `hright`. -/
theorem apply_fenichelProj_eq_zero {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) (v : E) :
    Df (fenichelProj N Df SInv v) = 0 := by
  simpa using DFunLike.congr_fun (comp_fenichelProj_eq_zero hright) v

/-- **Idempotence** of `fenichelProj` when `SInv` is a left inverse of `Df.comp N`. -/
theorem fenichelProj_comp_self {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F) :
    (fenichelProj N Df SInv).comp (fenichelProj N Df SInv) = fenichelProj N Df SInv := by
  ext v
  have hzero := DFunLike.congr_fun (fenichelProj_comp_right hleft) (SInv (Df v))
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hzero
  calc
    fenichelProj N Df SInv (fenichelProj N Df SInv v)
        = fenichelProj N Df SInv v - fenichelProj N Df SInv (N (SInv (Df v))) := map_sub _ _ _
    _ = fenichelProj N Df SInv v := by rw [hzero, sub_zero]

/-- Pointwise idempotence of `fenichelProj` when `SInv` is a left inverse of `Df.comp N`. -/
theorem fenichelProj_apply_idem {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F) (v : E) :
    fenichelProj N Df SInv (fenichelProj N Df SInv v) = fenichelProj N Df SInv v := by
  simpa using DFunLike.congr_fun (fenichelProj_comp_self hleft) v

/-- `range (fenichelProj N Df SInv) = ker Df` when `SInv` is a right inverse of `Df.comp N`. -/
theorem range_fenichelProj {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) :
    LinearMap.range (fenichelProj N Df SInv).toLinearMap = LinearMap.ker Df.toLinearMap := by
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ apply_fenichelProj_eq_zero hright u,
    fun hv ↦ ⟨v, fenichelProj_apply_of_eq_zero N SInv hv⟩⟩

/-- `ker (fenichelProj N Df SInv) = range N` whenever `SInv` is a left inverse of `Df.comp N`. -/
theorem ker_fenichelProj {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F) :
    LinearMap.ker (fenichelProj N Df SInv).toLinearMap = LinearMap.range N.toLinearMap := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  refine ⟨fun hv ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ fenichelProj_apply_eq_zero_of_mem_range hleft ⟨w, rfl⟩⟩
  rw [fenichelProj_apply, sub_eq_zero] at hv
  exact ⟨SInv (Df v), hv.symm⟩

/-- **Uniqueness of the oblique Fenichel projector**: under `hright`, any `P : E →L[ℝ] E` fixing
`ker Df` pointwise and annihilating `range N` equals `fenichelProj N Df SInv`. -/
theorem eq_fenichelProj_of_ker_of_range {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    {P : E →L[ℝ] E} (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F)
    (hker : ∀ u : E, Df u = 0 → P u = u) (hrange : ∀ w : F, P (N w) = 0) :
    P = fenichelProj N Df SInv := by
  ext v
  have hdecomp : v = fenichelProj N Df SInv v + N (SInv (Df v)) := by simp [fenichelProj_apply]
  calc
    P v = P (fenichelProj N Df SInv v + N (SInv (Df v))) := by rw [← hdecomp]
    _ = P (fenichelProj N Df SInv v) + P (N (SInv (Df v))) := map_add P _ _
    _ = fenichelProj N Df SInv v := by
        rw [hker _ (apply_fenichelProj_eq_zero hright v), hrange, add_zero]

/-- Characterization of `fenichelProj N Df SInv` under a two-sided inverse `SInv`. -/
theorem eq_fenichelProj_iff {N : F →L[ℝ] E} {Df : E →L[ℝ] F} {SInv : F →L[ℝ] F}
    {P : E →L[ℝ] E} (hleft : SInv.comp (Df.comp N) = ContinuousLinearMap.id ℝ F)
    (hright : (Df.comp N).comp SInv = ContinuousLinearMap.id ℝ F) :
    P = fenichelProj N Df SInv ↔ (∀ u : E, Df u = 0 → P u = u) ∧ (∀ w : F, P (N w) = 0) :=
  ⟨fun h ↦ h ▸ ⟨fun _ hu ↦ fenichelProj_apply_of_eq_zero N SInv hu,
      fun w ↦ fenichelProj_apply_eq_zero_of_mem_range hleft ⟨w, rfl⟩⟩,
    fun ⟨hker, hrange⟩ ↦ eq_fenichelProj_of_ker_of_range hright hker hrange⟩

/-- The **leading-order Fenichel reduced vector field** applying `fenichelProj` to `G₀ x`. -/
def fenichelReducedField (N : E → F →L[ℝ] E) (Df : E → E →L[ℝ] F) (SInv : E → F →L[ℝ] F)
    (G₀ : E → E) (x : E) : E :=
  fenichelProj (N x) (Df x) (SInv x) (G₀ x)

/-- Defining equality for `ODE.fenichelReducedField`. -/
theorem fenichelReducedField_def (N : E → F →L[ℝ] E) (Df : E → E →L[ℝ] F)
    (SInv : E → F →L[ℝ] F) (G₀ : E → E) :
    fenichelReducedField N Df SInv G₀ = fun x ↦ fenichelProj (N x) (Df x) (SInv x) (G₀ x) := by
  rfl

/-- Pointwise expression of `ODE.fenichelReducedField` via `ODE.fenichelProj`. -/
theorem fenichelReducedField_eq_fenichelProj (N : E → F →L[ℝ] E) (Df : E → E →L[ℝ] F)
    (SInv : E → F →L[ℝ] F) (G₀ : E → E) (x : E) :
    fenichelReducedField N Df SInv G₀ x = fenichelProj (N x) (Df x) (SInv x) (G₀ x) := by rfl

@[simp, grind =]
theorem fenichelReducedField_apply (N : E → F →L[ℝ] E) (Df : E → E →L[ℝ] F)
    (SInv : E → F →L[ℝ] F) (G₀ : E → E) (x : E) :
    fenichelReducedField N Df SInv G₀ x = G₀ x - N x (SInv x (Df x (G₀ x))) := by rfl

/-- **Tangency of the Fenichel reduced field**: `Df x (fenichelReducedField ... x) = 0`. -/
theorem apply_fenichelReducedField_eq_zero {N : E → F →L[ℝ] E} {Df : E → E →L[ℝ] F}
    {SInv : E → F →L[ℝ] F} (G₀ : E → E) {x : E}
    (hright : ((Df x).comp (N x)).comp (SInv x) = ContinuousLinearMap.id ℝ F) :
    Df x (fenichelReducedField N Df SInv G₀ x) = 0 :=
  apply_fenichelProj_eq_zero hright (G₀ x)

/-- **Infinitesimal invariance of `f`**: `f ∘ γ` has zero derivative within `s` at `t` along any
curve `γ` tangent to `fenichelReducedField`. -/
theorem hasDerivWithinAt_comp_fenichelReducedField {N : E → F →L[ℝ] E} {Df : E → E →L[ℝ] F}
    {SInv : E → F →L[ℝ] F} {G₀ : E → E} {f : E → F} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (fenichelReducedField N Df SInv G₀ (γ t)) s t)
    (hf : HasFDerivAt f (Df (γ t)) (γ t))
    (hright : ((Df (γ t)).comp (N (γ t))).comp (SInv (γ t)) = ContinuousLinearMap.id ℝ F) :
    HasDerivWithinAt (f ∘ γ) 0 s t := by
  have hcomp := hf.comp_hasDerivWithinAt t hγ
  rwa [fenichelReducedField_eq_fenichelProj, apply_fenichelProj_eq_zero hright] at hcomp

/-- Unconstrained derivative version of `hasDerivWithinAt_comp_fenichelReducedField`. -/
theorem hasDerivAt_comp_fenichelReducedField {N : E → F →L[ℝ] E} {Df : E → E →L[ℝ] F}
    {SInv : E → F →L[ℝ] F} {G₀ : E → E} {f : E → F} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (fenichelReducedField N Df SInv G₀ (γ t)) t)
    (hf : HasFDerivAt f (Df (γ t)) (γ t))
    (hright : ((Df (γ t)).comp (N (γ t))).comp (SInv (γ t)) = ContinuousLinearMap.id ℝ F) :
    HasDerivAt (f ∘ γ) 0 t := by
  rw [← hasDerivWithinAt_univ] at hγ ⊢
  exact hasDerivWithinAt_comp_fenichelReducedField hγ hf hright

private theorem eq_on_Icc_of_hasDerivWithinAt_zero {a b : ℝ} (hab : a < b) {φ : ℝ → F}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ 0 (Icc a b) t) : φ a = φ b := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hφ t ht).hasFDerivWithinAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  simpa using (hφ t ht).hasFDerivWithinAt.fderivWithin (hud t ht)

/-- **First-integral conservation along Fenichel reduced trajectories** on any convex `s ⊆ ℝ`. -/
theorem comp_fenichelReducedField_eq_const_on_convex {N : E → F →L[ℝ] E}
    {Df : E → E →L[ℝ] F} {SInv : E → F →L[ℝ] F} {G₀ : E → E} {f : E → F} {γ : ℝ → E}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (fenichelReducedField N Df SInv G₀ (γ t)) s t)
    (hf : ∀ t ∈ s, HasFDerivAt f (Df (γ t)) (γ t))
    (hright : ∀ t ∈ s,
      ((Df (γ t)).comp (N (γ t))).comp (SInv (γ t)) = ContinuousLinearMap.id ℝ F)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f (γ t₁) = f (γ t₂) := by
  have hzero : ∀ t ∈ s, HasDerivWithinAt (f ∘ γ) 0 s t := fun t ht ↦
    hasDerivWithinAt_comp_fenichelReducedField (hγ t ht) (hf t ht) (hright t ht)
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hsub : Icc t₁ t₂ ⊆ s := hs.ordConnected.out ht₁ ht₂
    exact eq_on_Icc_of_hasDerivWithinAt_zero hlt fun t ht ↦ (hzero t (hsub ht)).mono hsub
  · rfl
  · have hsub : Icc t₂ t₁ ⊆ s := hs.ordConnected.out ht₂ ht₁
    exact (eq_on_Icc_of_hasDerivWithinAt_zero hgt fun t ht ↦ (hzero t (hsub ht)).mono hsub).symm

/-- **Invariance of `factoredCriticalSet f`** under `fenichelReducedField` on convex `s ⊆ ℝ`. -/
theorem mem_factoredCriticalSet_of_fenichelReducedField {N : E → F →L[ℝ] E}
    {Df : E → E →L[ℝ] F} {SInv : E → F →L[ℝ] F} {G₀ : E → E} {f : E → F} {γ : ℝ → E}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (fenichelReducedField N Df SInv G₀ (γ t)) s t)
    (hf : ∀ t ∈ s, HasFDerivAt f (Df (γ t)) (γ t))
    (hright : ∀ t ∈ s,
      ((Df (γ t)).comp (N (γ t))).comp (SInv (γ t)) = ContinuousLinearMap.id ℝ F)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) (hinit : γ t₀ ∈ factoredCriticalSet f) :
    γ t ∈ factoredCriticalSet f := by
  rw [mem_factoredCriticalSet_iff] at hinit ⊢
  rw [comp_fenichelReducedField_eq_const_on_convex hs hγ hf hright ht ht₀, hinit]

end FenichelProjector

/-! ## 3. Finite-Dimensional Matrix Form (`Matrix n r ℝ`) -/

section FenichelMatrix

variable {n r : Type*}

/-- Closed-form **Fenichel oblique projector matrix** $\Pi^M = I - N (Df\, N)^{-1} Df$. -/
noncomputable def fenichelMatrixProj [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (N : Matrix n r ℝ) (Df : Matrix r n ℝ) : Matrix n n ℝ :=
  1 - N * (Df * N)⁻¹ * Df

/-- Defining identity for `ODE.fenichelMatrixProj`. -/
theorem fenichelMatrixProj_def [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (N : Matrix n r ℝ) (Df : Matrix r n ℝ) :
    fenichelMatrixProj N Df = 1 - N * (Df * N)⁻¹ * Df := by rfl

@[simp, grind =]
theorem fenichelMatrixProj_mulVec [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (N : Matrix n r ℝ) (Df : Matrix r n ℝ) (v : n → ℝ) :
    (fenichelMatrixProj N Df).mulVec v = v - N.mulVec ((Df * N)⁻¹.mulVec (Df.mulVec v)) := by
  rw [fenichelMatrixProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Closed-form **matrix Fenichel reduced vector field** on `n → ℝ`. -/
noncomputable def fenichelMatrixReducedField [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (N : (n → ℝ) → Matrix n r ℝ) (Df : (n → ℝ) → Matrix r n ℝ)
    (G₀ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : n → ℝ :=
  (fenichelMatrixProj (N x) (Df x)).mulVec (G₀ x)

/-- Defining equality for `ODE.fenichelMatrixReducedField`. -/
theorem fenichelMatrixReducedField_def [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (N : (n → ℝ) → Matrix n r ℝ) (Df : (n → ℝ) → Matrix r n ℝ) (G₀ : (n → ℝ) → (n → ℝ)) :
    fenichelMatrixReducedField N Df G₀ =
      fun x ↦ (fenichelMatrixProj (N x) (Df x)).mulVec (G₀ x) := by rfl

/-- Pointwise expression of `ODE.fenichelMatrixReducedField` via `ODE.fenichelMatrixProj`. -/
theorem fenichelMatrixReducedField_eq_mulVec [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (N : (n → ℝ) → Matrix n r ℝ) (Df : (n → ℝ) → Matrix r n ℝ)
    (G₀ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    fenichelMatrixReducedField N Df G₀ x = (fenichelMatrixProj (N x) (Df x)).mulVec (G₀ x) := by
  rfl

@[simp, grind =]
theorem fenichelMatrixReducedField_apply [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (N : (n → ℝ) → Matrix n r ℝ) (Df : (n → ℝ) → Matrix r n ℝ)
    (G₀ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    fenichelMatrixReducedField N Df G₀ x =
      G₀ x - (N x).mulVec ((Df x * N x)⁻¹.mulVec ((Df x).mulVec (G₀ x))) := by
  rw [fenichelMatrixReducedField_eq_mulVec, fenichelMatrixProj_mulVec]

/-- Matrix idempotence `Π^M * Π^M = Π^M` whenever `Df * N` is nonsingular. -/
theorem fenichelMatrixProj_mul_self [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hS : IsUnit (Df * N).det) :
    fenichelMatrixProj N Df * fenichelMatrixProj N Df = fenichelMatrixProj N Df := by
  rw [fenichelMatrixProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  have hmid : (N * (Df * N)⁻¹ * Df) * (N * (Df * N)⁻¹ * Df) = N * (Df * N)⁻¹ * Df := by
    calc
      (N * (Df * N)⁻¹ * Df) * (N * (Df * N)⁻¹ * Df)
          = N * (Df * N)⁻¹ * ((Df * N) * (Df * N)⁻¹) * Df := by simp only [Matrix.mul_assoc]
      _ = N * (Df * N)⁻¹ * Df := by rw [Matrix.mul_nonsing_inv (Df * N) hS, Matrix.mul_one]
  rw [hmid]; abel

/-- Fast-fiber annihilation `Π^M * N = 0` whenever `Df * N` is nonsingular. -/
theorem fenichelMatrixProj_mul_right [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hS : IsUnit (Df * N).det) :
    fenichelMatrixProj N Df * N = 0 := by
  rw [fenichelMatrixProj_def, Matrix.sub_mul, Matrix.one_mul]
  have h : N * (Df * N)⁻¹ * Df * N = N := by
    calc
      N * (Df * N)⁻¹ * Df * N = N * ((Df * N)⁻¹ * (Df * N)) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [Matrix.nonsing_inv_mul (Df * N) hS, Matrix.mul_one]
  rw [h, sub_self]

/-- Left constraint annihilation `Df * Π^M = 0` whenever `Df * N` is nonsingular. -/
theorem mul_fenichelMatrixProj [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hS : IsUnit (Df * N).det) :
    Df * fenichelMatrixProj N Df = 0 := by
  rw [fenichelMatrixProj_def, Matrix.mul_sub, Matrix.mul_one]
  have h : Df * (N * (Df * N)⁻¹ * Df) = Df := by
    calc
      Df * (N * (Df * N)⁻¹ * Df) = ((Df * N) * (Df * N)⁻¹) * Df := by simp only [Matrix.mul_assoc]
      _ = Df := by rw [Matrix.mul_nonsing_inv (Df * N) hS, Matrix.one_mul]
  rw [h, sub_self]

/-- `fenichelMatrixProj N Df` fixes every tangent vector `v` with `Df.mulVec v = 0`. -/
theorem fenichelMatrixProj_mulVec_of_eq_zero [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (N : Matrix n r ℝ) {Df : Matrix r n ℝ} {v : n → ℝ} (hv : Df.mulVec v = 0) :
    (fenichelMatrixProj N Df).mulVec v = v := by simp [hv]

/-- Every projected vector `(fenichelMatrixProj N Df).mulVec v` lies in `ker Df`. -/
theorem mulVec_fenichelMatrixProj_eq_zero [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hS : IsUnit (Df * N).det) (v : n → ℝ) :
    Df.mulVec ((fenichelMatrixProj N Df).mulVec v) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_fenichelMatrixProj hS, Matrix.zero_mulVec]

/-- Tangency of `fenichelMatrixReducedField`: `(Df x).mulVec` vanishes on the reduced field. -/
theorem mulVec_fenichelMatrixReducedField_eq_zero [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {N : (n → ℝ) → Matrix n r ℝ} {Df : (n → ℝ) → Matrix r n ℝ}
    (G₀ : (n → ℝ) → (n → ℝ)) {x : n → ℝ} (hS : IsUnit (Df x * N x).det) :
    (Df x).mulVec (fenichelMatrixReducedField N Df G₀ x) = 0 := by
  rw [fenichelMatrixReducedField_eq_mulVec]; exact mulVec_fenichelMatrixProj_eq_zero hS (G₀ x)

/-- **Operator–matrix bridge**: the continuous linear operator on `n → ℝ` induced by
`fenichelMatrixProj N Df` equals `fenichelProj` on `N`, `Df`, and `(Df * N)⁻¹`. -/
theorem toContinuousLinearMap_fenichelMatrixProj [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (N : Matrix n r ℝ) (Df : Matrix r n ℝ) :
    LinearMap.toContinuousLinearMap (fenichelMatrixProj N Df).mulVecLin =
      fenichelProj (LinearMap.toContinuousLinearMap N.mulVecLin)
        (LinearMap.toContinuousLinearMap Df.mulVecLin)
        (LinearMap.toContinuousLinearMap (Df * N)⁻¹.mulVecLin) := by
  ext v i; simp

/-- Left-inverse operator identity for `(Df * N)⁻¹` on `r → ℝ` when `IsUnit (Df * N).det`. -/
theorem fenichelMatrix_comp_left_inv [Fintype n] [Fintype r] [DecidableEq r]
    {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hS : IsUnit (Df * N).det) :
    (LinearMap.toContinuousLinearMap (Df * N)⁻¹.mulVecLin).comp
        ((LinearMap.toContinuousLinearMap Df.mulVecLin).comp
          (LinearMap.toContinuousLinearMap N.mulVecLin)) =
      ContinuousLinearMap.id ℝ (r → ℝ) := by
  ext w i
  have hmul : (Df * N)⁻¹.mulVec ((Df * N).mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (Df * N) hS, Matrix.one_mulVec]
  simpa [Matrix.mulVec_mulVec] using congr_fun hmul i

/-- Right-inverse operator identity for `(Df * N)⁻¹` on `r → ℝ` when `IsUnit (Df * N).det`. -/
theorem fenichelMatrix_comp_right_inv [Fintype n] [Fintype r] [DecidableEq r]
    {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hS : IsUnit (Df * N).det) :
    ((LinearMap.toContinuousLinearMap Df.mulVecLin).comp
        (LinearMap.toContinuousLinearMap N.mulVecLin)).comp
          (LinearMap.toContinuousLinearMap (Df * N)⁻¹.mulVecLin) =
      ContinuousLinearMap.id ℝ (r → ℝ) := by
  ext w i
  have hmul : Df.mulVec (N.mulVec ((Df * N)⁻¹.mulVec w)) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Df * N) hS,
      Matrix.one_mulVec]
  simpa using congr_fun hmul i

/-- Nonsingularity criterion for scalar (`r = Fin 1`) fast fibers: `IsUnit (Df * N).det ↔
(Df * N) 0 0 ≠ 0`. -/
theorem isUnit_det_mul_fin_one_iff [Fintype n] (N : Matrix n (Fin 1) ℝ)
    (Df : Matrix (Fin 1) n ℝ) : IsUnit (Df * N).det ↔ (Df * N) 0 0 ≠ 0 := by
  rw [Matrix.det_fin_one, isUnit_iff_ne_zero]

/-- **Rank-1 fast-fiber closed-form entrywise formula** for `r = Fin 1`. -/
theorem fenichelMatrixProj_fin_one_apply [Fintype n] [DecidableEq n] (N : Matrix n (Fin 1) ℝ)
    (Df : Matrix (Fin 1) n ℝ) (i j : n) :
    fenichelMatrixProj N Df i j =
      (if i = j then 1 else 0) - ((Df * N) 0 0)⁻¹ * N i 0 * Df 0 j := by
  have hinv : (Df * N)⁻¹ 0 0 = ((Df * N) 0 0)⁻¹ := by
    rw [Matrix.inv_def, Matrix.det_fin_one]; simp [Matrix.adjugate_fin_one]
  simp only [fenichelMatrixProj_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_one, hinv]
  ring

end FenichelMatrix

/-! ## 4. Standard Fast/Slow Form and Implicit-Graph Equivalence (`E₁ × E₂`) -/

section StandardForm

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The **standard-form Fenichel projector** `(u, v) ↦ (u, -DyInv (Dx u))` on `E₁ × E₂`. -/
def fenichelStandardProj (Dx : E₁ →L[ℝ] E₂) (DyInv : E₂ →L[ℝ] E₂) :
    (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).prod
    (-((DyInv.comp Dx).comp (ContinuousLinearMap.fst ℝ E₁ E₂)))

/-- Defining operator identity for `ODE.fenichelStandardProj`. -/
theorem fenichelStandardProj_def (Dx : E₁ →L[ℝ] E₂) (DyInv : E₂ →L[ℝ] E₂) :
    fenichelStandardProj Dx DyInv =
      (ContinuousLinearMap.fst ℝ E₁ E₂).prod
        (-((DyInv.comp Dx).comp (ContinuousLinearMap.fst ℝ E₁ E₂))) := by rfl

@[simp, grind =]
theorem fenichelStandardProj_apply (Dx : E₁ →L[ℝ] E₂) (DyInv : E₂ →L[ℝ] E₂) (p : E₁ × E₂) :
    fenichelStandardProj Dx DyInv p = (p.1, -DyInv (Dx p.1)) := by rfl

/-- **Consistency with non-standard form**: for `N = inr` and `Df = Dx.coprod Dy`, `fenichelProj`
equals `fenichelStandardProj Dx DyInv` whenever `DyInv.comp Dy = id`. -/
theorem fenichelProj_inr_coprod_eq (Dx : E₁ →L[ℝ] E₂) {Dy DyInv : E₂ →L[ℝ] E₂}
    (hleft : DyInv.comp Dy = ContinuousLinearMap.id ℝ E₂) :
    fenichelProj (ContinuousLinearMap.inr ℝ E₁ E₂) (Dx.coprod Dy) DyInv =
      fenichelStandardProj Dx DyInv := by
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext (by simp) ?_
  have hv : DyInv (Dy v) = v := by simpa using DFunLike.congr_fun hleft v
  simp [ContinuousLinearMap.coprod_apply, map_add, hv, sub_eq_add_neg]

/-- The **standard-form Fenichel reduced vector field** `p ↦ (g₁ p, -DyInv p (Dx p (g₁ p)))`. -/
def fenichelStandardReducedField (Dx : E₁ × E₂ → E₁ →L[ℝ] E₂) (DyInv : E₁ × E₂ → E₂ →L[ℝ] E₂)
    (g₁ : E₁ × E₂ → E₁) (p : E₁ × E₂) : E₁ × E₂ :=
  (g₁ p, -DyInv p (Dx p (g₁ p)))

/-- Defining equality for `ODE.fenichelStandardReducedField`. -/
theorem fenichelStandardReducedField_def (Dx : E₁ × E₂ → E₁ →L[ℝ] E₂)
    (DyInv : E₁ × E₂ → E₂ →L[ℝ] E₂) (g₁ : E₁ × E₂ → E₁) :
    fenichelStandardReducedField Dx DyInv g₁ = fun p ↦ (g₁ p, -DyInv p (Dx p (g₁ p))) := by rfl

@[simp, grind =]
theorem fenichelStandardReducedField_apply (Dx : E₁ × E₂ → E₁ →L[ℝ] E₂)
    (DyInv : E₁ × E₂ → E₂ →L[ℝ] E₂) (g₁ : E₁ × E₂ → E₁) (p : E₁ × E₂) :
    fenichelStandardReducedField Dx DyInv g₁ p = (g₁ p, -DyInv p (Dx p (g₁ p))) := by rfl

/-- Reduction of `fenichelReducedField` to `fenichelStandardReducedField` for `(0, g)` plus
`ε (g₁, g₂)` independently of `g₂` whenever `DyInv p ∘ Dy p = id`. -/
theorem fenichelReducedField_inr_coprod_eq (Dx : E₁ × E₂ → E₁ →L[ℝ] E₂)
    {Dy DyInv : E₁ × E₂ → E₂ →L[ℝ] E₂} (g₁ : E₁ × E₂ → E₁) (g₂ : E₁ × E₂ → E₂) {p : E₁ × E₂}
    (hleft : (DyInv p).comp (Dy p) = ContinuousLinearMap.id ℝ E₂) :
    fenichelReducedField (fun _ ↦ ContinuousLinearMap.inr ℝ E₁ E₂)
        (fun q ↦ (Dx q).coprod (Dy q)) DyInv (fun q ↦ (g₁ q, g₂ q)) p =
      fenichelStandardReducedField Dx DyInv g₁ p := by
  rw [fenichelReducedField_eq_fenichelProj, fenichelProj_inr_coprod_eq (Dx p) hleft,
    fenichelStandardProj_apply, fenichelStandardReducedField_apply]

/-- **Implicit critical-graph derivative formula**: if `g (u, X u) = 0` near `x`, `g` has Fréchet
derivative `Dx.coprod Dy` at `(x, X x)` with `DyInv.comp Dy = id`, and `X` has Fréchet derivative
`DX` at `x`, then `DX = -DyInv.comp Dx`. -/
theorem implicitGraph_fderiv_eq {g : E₁ × E₂ → E₂} {X : E₁ → E₂} {Dx DX : E₁ →L[ℝ] E₂}
    {Dy DyInv : E₂ →L[ℝ] E₂} {x : E₁} (hg_zero : ∀ᶠ u in 𝓝 x, g (u, X u) = 0)
    (hg : HasFDerivAt g (Dx.coprod Dy) (x, X x)) (hX : HasFDerivAt X DX x)
    (hleft : DyInv.comp Dy = ContinuousLinearMap.id ℝ E₂) :
    DX = -DyInv.comp Dx := by
  have hcomp : HasFDerivAt (fun u ↦ g (u, X u))
      ((Dx.coprod Dy).comp ((ContinuousLinearMap.id ℝ E₁).prod DX)) x :=
    hg.comp x ((hasFDerivAt_id x).prodMk hX)
  have hconst : HasFDerivAt (fun u ↦ g (u, X u)) (0 : E₁ →L[ℝ] E₂) x :=
    (hasFDerivAt_const (0 : E₂) x).congr_of_eventuallyEq hg_zero
  have hzero := hcomp.unique hconst
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hu := DFunLike.congr_fun hzero u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply, zero_apply] at hu
  have hdy : Dy (DX u) = -Dx u := eq_neg_of_add_eq_zero_right hu
  have hinv := DFunLike.congr_fun hleft (DX u)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
  calc
    DX u = DyInv (Dy (DX u)) := hinv.symm
    _ = DyInv (-Dx u) := by rw [hdy]
    _ = (-DyInv.comp Dx) u := by simp

/-- **Implicit-graph equivalence for reduced trajectories (`HasDerivWithinAt`)**: along a curve on
the critical graph `y τ = X (x τ)` (`τ ∈ s`), `x'(t) = g₁(x(t), X(x(t)))` within `s` iff `(x, y)`
solves `(x', y') = fenichelStandardReducedField Dx DyInv g₁ (x(t), y(t))` within `s`. -/
theorem hasDerivWithinAt_graph_iff_fenichelStandardReducedField {g : E₁ × E₂ → E₂}
    {X : E₁ → E₂} {Dx : E₁ × E₂ → E₁ →L[ℝ] E₂} {Dy DyInv : E₁ × E₂ → E₂ →L[ℝ] E₂}
    {DX : E₁ →L[ℝ] E₂} {g₁ : E₁ × E₂ → E₁} {x : ℝ → E₁} {y : ℝ → E₂} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hy : ∀ τ ∈ s, y τ = X (x τ))
    (hg_zero : ∀ᶠ u in 𝓝 (x t), g (u, X u) = 0)
    (hg : HasFDerivAt g ((Dx (x t, X (x t))).coprod (Dy (x t, X (x t)))) (x t, X (x t)))
    (hX : HasFDerivAt X DX (x t))
    (hleft : (DyInv (x t, X (x t))).comp (Dy (x t, X (x t))) = ContinuousLinearMap.id ℝ E₂) :
    HasDerivWithinAt x (g₁ (x t, X (x t))) s t ↔
      HasDerivWithinAt (fun τ ↦ (x τ, y τ))
        (fenichelStandardReducedField Dx DyInv g₁ (x t, y t)) s t := by
  have hyt : y t = X (x t) := hy t ht
  have hDX : DX = -(DyInv (x t, X (x t))).comp (Dx (x t, X (x t))) :=
    implicitGraph_fderiv_eq hg_zero hg hX hleft
  constructor
  · intro hx'
    have hy' : HasDerivWithinAt y (DX (g₁ (x t, X (x t)))) s t :=
      (hX.comp_hasDerivWithinAt t hx').congr (fun τ hτ ↦ hy τ hτ) hyt
    rw [hyt, fenichelStandardReducedField_apply]
    have hDX_apply : DX (g₁ (x t, X (x t))) =
        -DyInv (x t, X (x t)) (Dx (x t, X (x t)) (g₁ (x t, X (x t)))) := by simp [hDX]
    rw [hDX_apply] at hy'
    exact hx'.prodMk hy'
  · intro hxy'
    simpa [Function.comp_def, hyt] using
      (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt t hxy'

/-- Unconstrained `HasDerivAt` version of
`hasDerivWithinAt_graph_iff_fenichelStandardReducedField`. -/
theorem hasDerivAt_graph_iff_fenichelStandardReducedField {g : E₁ × E₂ → E₂} {X : E₁ → E₂}
    {Dx : E₁ × E₂ → E₁ →L[ℝ] E₂} {Dy DyInv : E₁ × E₂ → E₂ →L[ℝ] E₂} {DX : E₁ →L[ℝ] E₂}
    {g₁ : E₁ × E₂ → E₁} {x : ℝ → E₁} {y : ℝ → E₂} {t : ℝ} (hy : ∀ τ : ℝ, y τ = X (x τ))
    (hg_zero : ∀ᶠ u in 𝓝 (x t), g (u, X u) = 0)
    (hg : HasFDerivAt g ((Dx (x t, X (x t))).coprod (Dy (x t, X (x t)))) (x t, X (x t)))
    (hX : HasFDerivAt X DX (x t))
    (hleft : (DyInv (x t, X (x t))).comp (Dy (x t, X (x t))) = ContinuousLinearMap.id ℝ E₂) :
    HasDerivAt x (g₁ (x t, X (x t))) t ↔
      HasDerivAt (fun τ ↦ (x τ, y τ))
        (fenichelStandardReducedField Dx DyInv g₁ (x t, y t)) t := by
  simp only [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_graph_iff_fenichelStandardReducedField (mem_univ t)
    (fun τ _ ↦ hy τ) hg_zero hg hX hleft

end StandardForm

/-! ## 5. Loss of Normal Hyperbolicity (Rank-Drop / Non-Splitting Criterion) -/

section LossOfHyperbolicity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Rank-drop tangency**: if `N` is injective and `Df.comp N` annihilates `w ≠ 0`, then `N w` is
a nonzero vector in `ker Df ⊓ range N`. -/
theorem exists_ne_zero_mem_ker_inf_range_of_injective {N : F →L[ℝ] E} {Df : E →L[ℝ] F}
    (hN : Injective N) (hw : ∃ w : F, w ≠ 0 ∧ (Df.comp N) w = 0) :
    ∃ v : E, v ≠ 0 ∧ v ∈ LinearMap.ker Df.toLinearMap ⊓ LinearMap.range N.toLinearMap := by
  obtain ⟨w, hw_ne, hw_ker⟩ := hw
  refine ⟨N w, fun hNw ↦ hw_ne (hN (by rw [hNw, map_zero])), ?_⟩
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    LinearMap.mem_range]
  exact ⟨by simpa using hw_ker, w, rfl⟩

/-- **Loss of normal hyperbolicity**: if `N` is injective and `Df.comp N` has a nontrivial kernel,
then `ker Df` and `range N` are not complementary subspaces of `E`. -/
theorem not_isCompl_ker_range_of_injective {N : F →L[ℝ] E} {Df : E →L[ℝ] F}
    (hN : Injective N) (hw : ∃ w : F, w ≠ 0 ∧ (Df.comp N) w = 0) :
    ¬ IsCompl (LinearMap.ker Df.toLinearMap) (LinearMap.range N.toLinearMap) := by
  intro hcompl
  obtain ⟨v, hv_ne, hv_mem⟩ := exists_ne_zero_mem_ker_inf_range_of_injective hN hw
  rw [disjoint_iff.mp hcompl.disjoint, Submodule.mem_bot] at hv_mem
  exact hv_ne hv_mem

/-- **Matrix rank-drop tangency**: if `N.mulVec` is injective and `(Df * N).det = 0`, then
`ker Df ∩ range N` contains a nonzero vector in `n → ℝ`. -/
theorem exists_ne_zero_mem_ker_inf_range_of_det_eq_zero {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hN : Injective N.mulVec)
    (hdet : (Df * N).det = 0) :
    ∃ v : n → ℝ, v ≠ 0 ∧
      v ∈ LinearMap.ker Df.mulVecLin ⊓ LinearMap.range N.mulVecLin := by
  obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨N.mulVec w, fun hNw ↦ hw_ne (hN (by rw [hNw, Matrix.mulVec_zero])), ?_⟩
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.mem_range]
  exact ⟨by rwa [Matrix.mulVec_mulVec], w, rfl⟩

/-- **Matrix loss of normal hyperbolicity**: if `N.mulVec` is injective and `(Df * N).det = 0`,
then `ker Df` and `range N` fail to be complementary subspaces of `n → ℝ`. -/
theorem not_isCompl_ker_range_of_det_eq_zero {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {N : Matrix n r ℝ} {Df : Matrix r n ℝ} (hN : Injective N.mulVec)
    (hdet : (Df * N).det = 0) :
    ¬ IsCompl (LinearMap.ker Df.mulVecLin) (LinearMap.range N.mulVecLin) := by
  intro hcompl
  obtain ⟨v, hv_ne, hv_mem⟩ := exists_ne_zero_mem_ker_inf_range_of_det_eq_zero hN hdet
  rw [disjoint_iff.mp hcompl.disjoint, Submodule.mem_bot] at hv_mem
  exact hv_ne hv_mem

end LossOfHyperbolicity

/-! ## 6. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- **Planar oblique Fenichel projector witness**: for `N = (1, -2)ᵀ` and `Df = (0, 1)` on
`Fin 2 → ℝ`, `P = fenichelMatrixProj N Df` satisfies `IsUnit (Df * N).det`, `P * P = P`,
`Pᵀ ≠ P`, `(P.mulVec v) 1 = 0`, and `P.mulVec ![1, -2] = 0`. -/
theorem oblique_fenichelMatrixProj_planar_witness :
    let N : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-2]]
    let Df : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let P := fenichelMatrixProj N Df
    IsUnit (Df * N).det ∧
      P * P = P ∧
      Pᵀ ≠ P ∧
      (∀ v : Fin 2 → ℝ, (P.mulVec v) 1 = 0) ∧
      P.mulVec ![1, -2] = 0 := by
  dsimp only
  set N : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-2]]
  set Df : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  have hSN : (Df * N) 0 0 = -2 := by simp [N, Df, Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : IsUnit (Df * N).det := by rw [isUnit_det_mul_fin_one_iff, hSN]; norm_num
  refine ⟨hunit, fenichelMatrixProj_mul_self hunit, ?_, ?_, ?_⟩
  · intro hsymm
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hsymm
    simp only [Matrix.transpose_apply, fenichelMatrixProj_fin_one_apply, hSN, N, Df] at h01
    norm_num at h01
  · intro v
    simpa [Df, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun (mulVec_fenichelMatrixProj_eq_zero hunit v) 0
  · have hmul := fenichelMatrixProj_mul_right hunit
    ext i
    have hi := congr_arg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M i 0) hmul
    fin_cases i <;>
      simpa [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] using hi

/-- **Transcritical hyperbolicity and loss-of-splitting witness**: for `h(x, y) = (0, x^2 - y^2)`
with `g(x, y) = x^2 - y^2` and `N = inr`: normal hyperbolicity (`IsCompl`) holds at `(x₀, x₀)` for
every `x₀ ≠ 0`, while at `(0, 0)` one has `fderiv ℝ h (0, 0) = 0`, `ker Dh(0, 0) = ⊤`, and failure
of `IsCompl`. -/
theorem transcritical_fenichel_hyperbolicity_witness :
    let g : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
    let h : ℝ × ℝ → ℝ × ℝ := fun p ↦ (0, g p)
    let N : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
    (∀ x₀ : ℝ, x₀ ≠ 0 →
      (x₀, x₀) ∈ factoredCriticalSet g ∧
        IsCompl (LinearMap.ker (fderiv ℝ g (x₀, x₀)).toLinearMap)
          (LinearMap.range N.toLinearMap)) ∧
      ((0, 0) ∈ factoredCriticalSet g ∧
        fderiv ℝ h (0, 0) = 0 ∧
        LinearMap.ker (fderiv ℝ h (0, 0)).toLinearMap = ⊤ ∧
        ¬ IsCompl (LinearMap.ker (fderiv ℝ g (0, 0)).toLinearMap)
          (LinearMap.range N.toLinearMap)) := by
  dsimp only
  set g : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
  set h : ℝ × ℝ → ℝ × ℝ := fun p ↦ (0, g p)
  set N : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hfg : ∀ p : ℝ × ℝ, HasFDerivAt g
      (((2 * p.1) • ContinuousLinearMap.id ℝ ℝ).coprod
        ((-(2 * p.2)) • ContinuousLinearMap.id ℝ ℝ)) p := fun p ↦ by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hfst.mul hfst).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ sq q.1)
        |>.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [two_mul, add_mul])
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        ((2 * p.2) • (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hsnd.mul hsnd).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ sq q.2)
        |>.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [two_mul, add_mul])
    exact (h1.sub h2).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [sub_eq_add_neg])
  refine ⟨fun x₀ hx₀ ↦ ⟨by simp [g], ?_⟩, ?_⟩
  · rw [(hfg (x₀, x₀)).fderiv]
    refine isCompl_ker_range_of_twoSidedInv
      (SInv := (-(2 * x₀))⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
    · refine ContinuousLinearMap.ext fun w ↦ ?_
      simp only [N, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coprod_apply, map_zero, zero_add, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hx₀]
  · have hg0 : HasFDerivAt g (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) :=
      (hfg (0, 0)).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp)
    have hh_fd : HasFDerivAt h (N.comp (0 : ℝ × ℝ →L[ℝ] ℝ)) (0, 0) :=
      hasFDerivAt_const_factoredField N hg0
    have hh0 : fderiv ℝ h (0, 0) = 0 := by simpa using hh_fd.fderiv
    refine ⟨by simp [g], hh0, by rw [hh0]; ext v; simp, ?_⟩
    rw [hg0.fderiv]
    refine not_isCompl_ker_range_of_injective (N := N) (Df := 0) ?_ ⟨1, one_ne_zero, rfl⟩
    intro w₁ w₂ hw; simpa [N] using hw

end Witnesses

end ODE
