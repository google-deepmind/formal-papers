module

public import PaperLib.Geometry.Euclidean.FedererReach
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Eikonal Signed-Distance Functions, Tubular Geometry, and Euclidean Operators

Foundational theory for eikonal signed-distance functions, tubular neighborhoods, normal-ray
constancy, parallel level-set homeomorphisms, nearest-point projection bridges, Euclidean
vector calculus operators, and canonical models in the `EuclideanGeometry` namespace.

## Main declarations

- `EuclideanGeometry.levelSet`, `EuclideanGeometry.openTube`, `EuclideanGeometry.closedTube`,
  `EuclideanGeometry.IsEikonalOn`: level sets, open/closed tubes, and eikonal predicate.
- `EuclideanGeometry.closestPointMap`, `EuclideanGeometry.levelRetractMap`,
  `EuclideanGeometry.levelShiftMap`, `EuclideanGeometry.normalRay`: normal-ray maps.
- `EuclideanGeometry.fderiv_gradient_self_eq_zero`, `EuclideanGeometry.gradient_normalRay_eq`,
  `EuclideanGeometry.signedDist_normalRay_eq`, `EuclideanGeometry.levelSetHomeomorph`:
  characteristic normal-ray constancy and parallel level-set homeomorphism.
- `EuclideanGeometry.closestPointMap_mem_metricProjSet`,
  `EuclideanGeometry.closestPointMap_eq_nearestPointProj`,
  `EuclideanGeometry.closestPointMap_eq_nearestPointProj_of_le_federerReachEdist`,
  `EuclideanGeometry.inner_fderiv_eq_zero_of_isLocalMin_half_norm_sq`: bridges to
  `Metric.metricProjSet`, `Metric.nearestPointProj`, `Metric.federerReachEdist`, and first-order
  squared-distance stationarity.
- `EuclideanGeometry.stdBasisVec`, `EuclideanGeometry.matVecMul`,
  `EuclideanGeometry.euclideanDiv`, `EuclideanGeometry.euclideanHessian`: Euclidean standard
  basis, matrix-vector action via `Matrix.toEuclideanCLM`, divergence, and Hessian matrix.
- `EuclideanGeometry.coordSignedDist`, `EuclideanGeometry.sphereSignedDist`,
  `EuclideanGeometry.exists_isEikonalOn`, `EuclideanGeometry.exists_not_isEikonalOn`:
  hyperplane and sphere signed-distance models and witnesses.

## References

* Ashkan Javaherian, Ben Cox, *Ray-based inversion accounting for scattering for biomedical
  ultrasound computed tomography*, arXiv:2105.14098 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff ENNReal Matrix RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Eikonal signed-distance functions, tubes, and normal-ray maps -/

section LevelSetsAndTubes

variable {α : Type*}

/-- The $h$-level set $\{x \mid \varphi(x) = h\}$ of a real-valued function $\varphi$. -/
def levelSet (φ : α → ℝ) (h : ℝ) : Set α := {x | φ x = h}

lemma levelSet_def (φ : α → ℝ) (h : ℝ) : levelSet φ h = {x | φ x = h} := rfl

@[simp, grind =]
lemma mem_levelSet_iff {φ : α → ℝ} {h : ℝ} {x : α} : x ∈ levelSet φ h ↔ φ x = h := Iff.rfl

/-- The open $R$-tubular neighborhood $\{x \mid |\varphi(x)| < R\}$ of the zero level set. -/
def openTube (φ : α → ℝ) (R : ℝ) : Set α := {x | |φ x| < R}

lemma openTube_def (φ : α → ℝ) (R : ℝ) : openTube φ R = {x | |φ x| < R} := rfl

@[simp, grind =]
lemma mem_openTube_iff {φ : α → ℝ} {R : ℝ} {x : α} : x ∈ openTube φ R ↔ |φ x| < R := Iff.rfl

/-- The closed $R$-tubular neighborhood $\{x \mid |\varphi(x)| \le R\}$ of the zero level set. -/
def closedTube (φ : α → ℝ) (R : ℝ) : Set α := {x | |φ x| ≤ R}

lemma closedTube_def (φ : α → ℝ) (R : ℝ) : closedTube φ R = {x | |φ x| ≤ R} := rfl

@[simp, grind =]
lemma mem_closedTube_iff {φ : α → ℝ} {R : ℝ} {x : α} : x ∈ closedTube φ R ↔ |φ x| ≤ R := Iff.rfl

lemma openTube_subset_closedTube (φ : α → ℝ) (R : ℝ) : openTube φ R ⊆ closedTube φ R :=
  fun _ hx ↦ mem_closedTube_iff.mpr (le_of_lt (mem_openTube_iff.mp hx))

lemma levelSet_subset_openTube {φ : α → ℝ} {h R : ℝ} (hh : |h| < R) :
    levelSet φ h ⊆ openTube φ R :=
  fun _ hx ↦ by simpa [mem_openTube_iff, mem_levelSet_iff.mp hx] using hh

lemma levelSet_subset_closedTube {φ : α → ℝ} {h R : ℝ} (hh : |h| ≤ R) :
    levelSet φ h ⊆ closedTube φ R :=
  fun _ hx ↦ by simpa [mem_closedTube_iff, mem_levelSet_iff.mp hx] using hh

lemma isClosed_levelSet [TopologicalSpace α] {φ : α → ℝ} (hφ : Continuous φ) (h : ℝ) :
    IsClosed (levelSet φ h) := isClosed_eq hφ continuous_const

lemma isOpen_openTube [TopologicalSpace α] {φ : α → ℝ} (hφ : Continuous φ) (R : ℝ) :
    IsOpen (openTube φ R) := isOpen_lt hφ.abs continuous_const

lemma isClosed_closedTube [TopologicalSpace α] {φ : α → ℝ} (hφ : Continuous φ) (R : ℝ) :
    IsClosed (closedTube φ R) := isClosed_le hφ.abs continuous_const

end LevelSetsAndTubes

section EikonalDefs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Predicate asserting that $\varphi \colon V \to \mathbb{R}$ is differentiable on $U$ and
satisfies $\|\nabla \varphi(x)\| = 1$ for all $x \in U$. -/
def IsEikonalOn (φ : V → ℝ) (U : Set V) : Prop :=
  DifferentiableOn ℝ φ U ∧ ∀ x ∈ U, ‖gradient φ x‖ = 1

lemma isEikonalOn_def (φ : V → ℝ) (U : Set V) :
    IsEikonalOn φ U = (DifferentiableOn ℝ φ U ∧ ∀ x ∈ U, ‖gradient φ x‖ = 1) := rfl

@[simp, grind =]
lemma isEikonalOn_iff {φ : V → ℝ} {U : Set V} :
    IsEikonalOn φ U ↔ DifferentiableOn ℝ φ U ∧ ∀ x ∈ U, ‖gradient φ x‖ = 1 := Iff.rfl

lemma IsEikonalOn.mono {φ : V → ℝ} {U W : Set V} (h : IsEikonalOn φ U) (hWU : W ⊆ U) :
    IsEikonalOn φ W := ⟨h.1.mono hWU, fun x hx ↦ h.2 x (hWU hx)⟩

/-- The closest-point retraction $P_\varphi(x) = x - \varphi(x)\,\nabla\varphi(x)$. -/
noncomputable def closestPointMap (φ : V → ℝ) (x : V) : V := x - φ x • gradient φ x

lemma closestPointMap_def (φ : V → ℝ) (x : V) :
    closestPointMap φ x = x - φ x • gradient φ x := rfl

/-- The level-retraction map $R_{\varphi,h}(x) = x - h\,\nabla\varphi(x)$. -/
noncomputable def levelRetractMap (φ : V → ℝ) (h : ℝ) (x : V) : V := x - h • gradient φ x

lemma levelRetractMap_def (φ : V → ℝ) (h : ℝ) (x : V) :
    levelRetractMap φ h x = x - h • gradient φ x := rfl

/-- The level-shift map $S_{\varphi,h}(y) = y + h\,\nabla\varphi(y)$. -/
noncomputable def levelShiftMap (φ : V → ℝ) (h : ℝ) (y : V) : V := y + h • gradient φ y

lemma levelShiftMap_def (φ : V → ℝ) (h : ℝ) (y : V) :
    levelShiftMap φ h y = y + h • gradient φ y := rfl

/-- The normal ray $\gamma_{\varphi,y}(t) = y + t\,\nabla\varphi(y)$. -/
noncomputable def normalRay (φ : V → ℝ) (y : V) (t : ℝ) : V := y + t • gradient φ y

lemma normalRay_def (φ : V → ℝ) (y : V) (t : ℝ) :
    normalRay φ y t = y + t • gradient φ y := rfl

@[simp, grind =]
lemma normalRay_zero (φ : V → ℝ) (y : V) : normalRay φ y 0 = y := by simp [normalRay_def]

@[simp, grind =]
lemma levelRetractMap_zero (φ : V → ℝ) (x : V) : levelRetractMap φ 0 x = x := by
  simp [levelRetractMap_def]

@[simp, grind =]
lemma levelShiftMap_zero (φ : V → ℝ) (y : V) : levelShiftMap φ 0 y = y := by
  simp [levelShiftMap_def]

lemma levelShiftMap_eq_normalRay (φ : V → ℝ) (h : ℝ) (y : V) :
    levelShiftMap φ h y = normalRay φ y h := rfl

lemma levelRetractMap_eq_normalRay (φ : V → ℝ) (h : ℝ) (x : V) :
    levelRetractMap φ h x = normalRay φ x (-h) := by
  simp [levelRetractMap_def, normalRay_def, sub_eq_add_neg]

lemma closestPointMap_eq_normalRay (φ : V → ℝ) (x : V) :
    closestPointMap φ x = normalRay φ x (-φ x) := by
  simp [closestPointMap_def, normalRay_def, sub_eq_add_neg]

lemma closestPointMap_of_mem_levelSet_zero {φ : V → ℝ} {x : V} (hx : x ∈ levelSet φ 0) :
    closestPointMap φ x = x := by simp [closestPointMap_def, mem_levelSet_iff.mp hx]

lemma closestPointMap_eq_levelRetractMap_of_mem_levelSet {φ : V → ℝ} {h : ℝ} {x : V}
    (hx : x ∈ levelSet φ h) : closestPointMap φ x = levelRetractMap φ h x := by
  simp [closestPointMap_def, levelRetractMap_def, mem_levelSet_iff.mp hx]

end EikonalDefs

/-! ### Normal-ray eikonal constancy, parallel level sets, and nearest-point bridges -/

section NormalRays

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma contDiffAt_gradient_of_contDiffAt_two {φ : V → ℝ} {x : V}
    (hφ : ContDiffAt ℝ 2 φ x) : ContDiffAt ℝ 1 (gradient φ) x :=
  ((InnerProductSpace.toDual ℝ V).symm.toLinearIsometry.toContinuousLinearMap).contDiff
    |>.contDiffAt.comp x (hφ.fderiv_right (m := 1) (by norm_num))

private lemma differentiableAt_gradient_of_contDiffAt_two {φ : V → ℝ} {x : V}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (gradient φ) x :=
  (contDiffAt_gradient_of_contDiffAt_two hφ).differentiableAt one_ne_zero

private lemma inner_fderiv_gradient_eq_fderiv_fderiv {φ : V → ℝ} {x : V}
    (hφ : DifferentiableAt ℝ (gradient φ) x) (v w : V) :
    ⟪fderiv ℝ (gradient φ) x v, w⟫ = fderiv ℝ (fderiv ℝ φ) x v w := by
  let L : V →L[ℝ] StrongDual ℝ V :=
    (InnerProductSpace.toDual ℝ V).toLinearIsometry.toContinuousLinearMap
  have hcomp : fderiv ℝ φ = L ∘ gradient φ := by
    ext y z
    change (fderiv ℝ φ y) z = (InnerProductSpace.toDual ℝ V (gradient φ y)) z
    rw [toDual_gradient]
  have hfd : HasFDerivAt (fderiv ℝ φ) (L.comp (fderiv ℝ (gradient φ) x)) x := by
    rw [hcomp]; exact L.hasFDerivAt.comp x hφ.hasFDerivAt
  rw [hfd.fderiv]; rfl

/-- For a $C^2$ function $\varphi$ at $x$, the derivative $D(\nabla \varphi)(x)$ is symmetric
with respect to the inner product. -/
theorem inner_fderiv_gradient_symm {φ : V → ℝ} {x : V} (hφ : ContDiffAt ℝ 2 φ x) (v w : V) :
    ⟪fderiv ℝ (gradient φ) x v, w⟫ = ⟪fderiv ℝ (gradient φ) x w, v⟫ := by
  have hg := differentiableAt_gradient_of_contDiffAt_two hφ
  rw [inner_fderiv_gradient_eq_fderiv_fderiv hg v w, inner_fderiv_gradient_eq_fderiv_fderiv hg w v]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq v w

/-- Differentiating $\|\nabla \varphi\|^2 = 1$ on an open set where $\varphi$ is $C^2$ and eikonal
yields $D(\nabla \varphi)(x)(\nabla \varphi(x)) = 0$. -/
theorem fderiv_gradient_self_eq_zero {φ : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U) {x : V} (hx : x ∈ U) :
    fderiv ℝ (gradient φ) x (gradient φ x) = 0 := by
  have hφ2 : ContDiffAt ℝ 2 φ x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  have hg := differentiableAt_gradient_of_contDiffAt_two hφ2
  have hnorm_sq : (fun y ↦ ‖gradient φ y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy; rw [heik.2 y hy, one_pow]
  have hderiv_zero : fderiv ℝ (fun y ↦ ‖gradient φ y‖ ^ 2) x = 0 := by
    rw [hnorm_sq.fderiv_eq, fderiv_const_apply]
  have hfd := hg.hasFDerivAt.norm_sq
  have hinner_zero : ∀ w : V, ⟪gradient φ x, fderiv ℝ (gradient φ) x w⟫ = 0 := fun w ↦ by
    have h0 : (2 • (innerSL ℝ (gradient φ x)).comp (fderiv ℝ (gradient φ) x)) w = 0 := by
      rw [← hfd.fderiv, hderiv_zero]; rfl
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat] at h0
    linarith
  have hself : ⟪fderiv ℝ (gradient φ) x (gradient φ x),
      fderiv ℝ (gradient φ) x (gradient φ x)⟫ = 0 := by
    rw [inner_fderiv_gradient_symm hφ2, real_inner_comm]
    exact hinner_zero _
  exact inner_self_eq_zero.mp hself

private lemma gradient_normalRay_eq_of_Icc {φ : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U) {y : V} {a σ : ℝ} (ha : 0 ≤ a)
    (hσ : |σ| = 1) (hseg : ∀ s ∈ Icc 0 a, normalRay φ y (σ * s) ∈ U) :
    ∀ s ∈ Icc 0 a, gradient φ (normalRay φ y (σ * s)) = gradient φ y := by
  let n : V := gradient φ y
  let γ : ℝ → V := fun s ↦ normalRay φ y (σ * s)
  have hγ_cont : Continuous γ := by change Continuous (fun s ↦ y + (σ * s) • n); fun_prop
  have hcont_op : ContinuousOn (fun s ↦ ‖fderiv ℝ (gradient φ) (γ s)‖) (Icc 0 a) := by
    have hC1 : ContDiffOn ℝ 1 (gradient φ) U := fun z hz ↦
      (contDiffAt_gradient_of_contDiffAt_two
        ((hC2 z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
    have hfd_cont : ContinuousOn (fderiv ℝ (gradient φ)) U :=
      (hC1.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun z hz ↦
        (fderivWithin_of_isOpen hU hz).symm
    exact (continuous_norm.comp_continuousOn hfd_cont).comp hγ_cont.continuousOn hseg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_op
  let K' : ℝ := max K 0
  have hK'_bound : ∀ s ∈ Icc 0 a, ‖fderiv ℝ (gradient φ) (γ s)‖ ≤ K' := fun s hs ↦ by
    have hle := hK s hs; rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left K 0)
  let g : ℝ → V := fun s ↦ gradient φ (γ s) - n
  let h : ℝ → ℝ := fun s ↦ Real.exp (-2 * K' * s) * ‖g s‖ ^ 2
  have hg_deriv : ∀ s ∈ Icc 0 a, HasDerivAt g (σ • fderiv ℝ (gradient φ) (γ s) n) s := fun s hs ↦ by
    have hgd := (differentiableAt_gradient_of_contDiffAt_two
      ((hC2 (γ s) (hseg s hs)).contDiffAt (hU.mem_nhds (hseg s hs)))).hasFDerivAt
    have hγd : HasDerivAt γ (σ • n) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ σ * u) σ s := by simpa using (hasDerivAt_id' s).const_mul σ
      simpa only [γ, normalRay_def, n] using (h1.smul_const n).const_add y
    simpa [g, map_smul] using (hgd.comp_hasDerivAt s hγd).sub_const n
  have hh_deriv : ∀ s ∈ Icc 0 a, HasDerivAt h (Real.exp (-2 * K' * s) *
      (2 * ⟪g s, σ • fderiv ℝ (gradient φ) (γ s) n⟫ - 2 * K' * ‖g s‖ ^ 2)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * K' * u))
        (Real.exp (-2 * K' * s) * (-2 * K')) s := by
      simpa using ((hasDerivAt_id' s).const_mul (-2 * K')).exp
    convert hexp.mul (hg_deriv s hs).norm_sq using 1; ring
  have hh_nonpos : ∀ s ∈ Icc 0 a, deriv h s ≤ 0 := fun s hs ↦ by
    rw [(hh_deriv s hs).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hself := fderiv_gradient_self_eq_zero hU hC2 heik (hseg s hs)
    have hrewrite : fderiv ℝ (gradient φ) (γ s) n = -fderiv ℝ (gradient φ) (γ s) (g s) := by
      have : n = gradient φ (γ s) - g s := by simp [g]
      rw [this, map_sub, hself, zero_sub]
    have hbound : ‖σ • fderiv ℝ (gradient φ) (γ s) n‖ ≤ K' * ‖g s‖ := by
      rw [hrewrite, norm_smul, Real.norm_eq_abs, hσ, one_mul, norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK'_bound s hs) (norm_nonneg _))
    have hcs : ⟪g s, σ • fderiv ℝ (gradient φ) (γ s) n⟫ ≤ K' * ‖g s‖ ^ 2 :=
      (real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (by ring)
    linarith
  have hh_anti : AntitoneOn h (Icc 0 a) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
      (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ hh_nonpos s (interior_subset hs))
  intro s hs
  have hle : h s ≤ 0 := (hh_anti (left_mem_Icc.mpr ha) hs hs.1).trans_eq (by simp [h, g, γ, n])
  have hsq_le : ‖g s‖ ^ 2 ≤ 0 := by nlinarith [Real.exp_pos (-2 * K' * s), sq_nonneg ‖g s‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))

/-- Along any normal ray segment contained in an open set $U$ where $\varphi$ is $C^2$ and eikonal,
the gradient $\nabla\varphi$ is constant. -/
theorem gradient_normalRay_eq {φ : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U) {y : V} {t : ℝ}
    (hseg : ∀ s ∈ uIcc 0 t, normalRay φ y s ∈ U) :
    gradient φ (normalRay φ y t) = gradient φ y := by
  by_cases ht : 0 ≤ t
  · simpa using gradient_normalRay_eq_of_Icc hU hC2 heik ht (σ := 1) (by norm_num)
      (fun s hs ↦ by rw [one_mul]; exact hseg s (by rwa [uIcc_of_le ht])) t (right_mem_Icc.mpr ht)
  · push Not at ht
    simpa using gradient_normalRay_eq_of_Icc hU hC2 heik (a := -t) (by linarith) (σ := -1)
      (by norm_num) (fun s hs ↦ hseg ((-1) * s) (by
        rw [uIcc_of_ge ht.le]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (-t) (right_mem_Icc.mpr (by linarith))

/-- Along any normal ray segment contained in an open set $U$ where $\varphi$ is $C^2$ and eikonal,
$\varphi(y + t\nabla\varphi(y)) = \varphi(y) + t$. -/
theorem signedDist_normalRay_eq {φ : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U) {y : V} {t : ℝ}
    (hseg : ∀ s ∈ uIcc 0 t, normalRay φ y s ∈ U) :
    φ (normalRay φ y t) = φ y + t := by
  let f : ℝ → ℝ := fun s ↦ φ (normalRay φ y s) - (φ y + s)
  have hf_deriv : ∀ s ∈ uIcc 0 t, HasDerivAt f 0 s := fun s hs ↦ by
    have hgrad_at := heik.1.hasGradientAt (hU.mem_nhds (hseg s hs))
    have hray : HasDerivAt (normalRay φ y) (gradient φ y) s := by
      change HasDerivAt (fun u : ℝ ↦ y + u • gradient φ y) (gradient φ y) s
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (gradient φ y)).const_add y
    have hcomp : HasDerivAt (fun u ↦ φ (normalRay φ y u))
        ⟪gradient φ (normalRay φ y s), gradient φ y⟫ s := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hgrad_at.hasFDerivAt.comp_hasDerivAt s hray
    have hconst : gradient φ (normalRay φ y s) = gradient φ y :=
      gradient_normalRay_eq hU hC2 heik fun u hu ↦ hseg u (uIcc_subset_uIcc left_mem_uIcc hs hu)
    have hnorm1 : ‖gradient φ y‖ = 1 := heik.2 y (by simpa using hseg 0 left_mem_uIcc)
    have hval : ⟪gradient φ (normalRay φ y s), gradient φ y⟫ - 1 = 0 := by
      rw [hconst, real_inner_self_eq_norm_sq, hnorm1]; norm_num
    have hsub : HasDerivAt f (⟪gradient φ (normalRay φ y s), gradient φ y⟫ - 1) s :=
      hcomp.sub (by simpa using (hasDerivAt_id' s).const_add (φ y))
    rwa [hval] at hsub
  have hf_mono : MonotoneOn f (uIcc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_uIcc 0 t)
      (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hf_deriv s (interior_subset hs)).deriv])
  have hf_anti : AntitoneOn f (uIcc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_uIcc 0 t)
      (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hf_deriv s (interior_subset hs)).deriv])
  have hf_const : f t = f 0 := by
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (hf_anti left_mem_uIcc right_mem_uIcc ht)
        (hf_mono left_mem_uIcc right_mem_uIcc ht)
    · exact le_antisymm (hf_mono right_mem_uIcc left_mem_uIcc ht)
        (hf_anti right_mem_uIcc left_mem_uIcc ht)
  simp only [f, normalRay_zero, add_zero, sub_self] at hf_const
  linarith

private lemma normalRay_mem_openTube_of_Icc {φ : V → ℝ} {R : ℝ} (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    {y : V} (hy : y ∈ openTube φ R) {a σ : ℝ} (ha : 0 ≤ a) (hσ : σ = 1 ∨ σ = -1)
    (hend : |φ y + σ * a| < R) :
    ∀ s ∈ Icc 0 a, normalRay φ y (σ * s) ∈ openTube φ R := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  let S : Set ℝ := {s ∈ Icc 0 a | ∀ u ∈ Icc 0 s, normalRay φ y (σ * u) ∈ openTube φ R}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr ha, fun u hu ↦ by
    simpa [le_antisymm hu.2 hu.1] using hy⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨a, fun _ hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup S
  have hs₀_ge : 0 ≤ s₀ := le_csSup hS_bdd h0S
  have hs₀_le : s₀ ≤ a := csSup_le hS_ne fun _ hs ↦ hs.1.2
  have hIco : ∀ u ∈ Ico 0 s₀, normalRay φ y (σ * u) ∈ openTube φ R := fun u hu ↦ by
    obtain ⟨s, hsS, hus⟩ := exists_lt_of_lt_csSup hS_ne hu.2; exact hsS.2 u ⟨hu.1, hus.le⟩
  have hphi_Ico : ∀ u ∈ Ico 0 s₀, φ (normalRay φ y (σ * u)) = φ y + σ * u := fun u hu ↦ by
    refine signedDist_normalRay_eq hU hC2 heik fun v hv ↦ ?_
    rcases hσ with rfl | rfl
    · rw [one_mul, uIcc_of_le hu.1] at hv
      simpa [one_mul] using hIco v ⟨hv.1, hv.2.trans_lt hu.2⟩
    · have hv' : v ∈ Icc (-u) 0 := by rwa [neg_one_mul, uIcc_of_ge (by linarith [hu.1])] at hv
      simpa using hIco (-v) ⟨by linarith [hv'.2], by linarith [hv'.1, hu.2]⟩
  have hray_cont : Continuous (fun u : ℝ ↦ normalRay φ y (σ * u)) := by
    change Continuous (fun u : ℝ ↦ y + (σ * u) • gradient φ y); fun_prop
  have hs₀_end : normalRay φ y (σ * s₀) ∈ openTube φ R := by
    by_cases hs₀0 : s₀ = 0
    · simpa [hs₀0] using hy
    · have hlim1 : Tendsto (fun u : ℝ ↦ φ (normalRay φ y (σ * u))) (𝓝[<] s₀)
          (𝓝 (φ (normalRay φ y (σ * s₀)))) :=
        (hcont.comp hray_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun u : ℝ ↦ φ y + σ * u) (𝓝[<] s₀) (𝓝 (φ y + σ * s₀)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hev : (fun u : ℝ ↦ φ (normalRay φ y (σ * u))) =ᶠ[𝓝[<] s₀] fun u ↦ φ y + σ * u := by
        filter_upwards [Ioo_mem_nhdsLT (lt_of_le_of_ne hs₀_ge (Ne.symm hs₀0))] with u hu
        exact hphi_Ico u ⟨hu.1.le, hu.2⟩
      have hval : φ (normalRay φ y (σ * s₀)) = φ y + σ * s₀ :=
        tendsto_nhds_unique (hlim1.congr' hev) hlim2
      rw [mem_openTube_iff, hval, abs_lt]; rw [mem_openTube_iff, abs_lt] at hy
      rw [abs_lt] at hend; rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hs₀S : s₀ ∈ S := ⟨⟨hs₀_ge, hs₀_le⟩, fun u hu ↦
    (eq_or_lt_of_le hu.2).elim (fun h ↦ h ▸ hs₀_end) (fun hlt ↦ hIco u ⟨hu.1, hlt⟩)⟩
  have hs₀_eq : s₀ = a := by
    by_contra hne
    have hlt : s₀ < a := lt_of_le_of_ne hs₀_le hne
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hU.preimage hray_cont) s₀ hs₀_end
    let s' : ℝ := min a (s₀ + δ / 2)
    have hs'_mem : s' ∈ S := by
      refine ⟨⟨by linarith [le_min hlt.le (by linarith : s₀ ≤ s₀ + δ / 2)], min_le_left _ _⟩,
        fun u hu ↦ ?_⟩
      by_cases hus : u ≤ s₀
      · exact hs₀S.2 u ⟨hu.1, hus⟩
      · push Not at hus
        refine hδ_sub ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hus)]
        linarith [hu.2.trans (min_le_right a (s₀ + δ / 2))]
    linarith [le_csSup hS_bdd hs'_mem, lt_min hlt (by linarith : s₀ < s₀ + δ / 2)]
  rw [← hs₀_eq]; exact hs₀S.2

/-- Bootstrapping of normal rays inside an open eikonal tube: if $\varphi$ is continuous globally,
$C^2$ and eikonal on `openTube φ R`, $y \in \mathrm{openTube}\,\varphi\,R$, and
$|\varphi(y) + t| < R$, then the normal-ray segment from $0$ to $t$ stays in `openTube φ R`. -/
theorem normalRay_mem_openTube {φ : V → ℝ} {R : ℝ} (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    {y : V} (hy : y ∈ openTube φ R) {t : ℝ} (hend : |φ y + t| < R) :
    ∀ s ∈ uIcc 0 t, normalRay φ y s ∈ openTube φ R := by
  by_cases ht : 0 ≤ t
  · intro s hs; rw [uIcc_of_le ht] at hs
    simpa [one_mul] using normalRay_mem_openTube_of_Icc hcont hC2 heik hy ht (Or.inl rfl)
      (by simpa using hend) s hs
  · push Not at ht; intro s hs; rw [uIcc_of_ge ht.le] at hs
    simpa using normalRay_mem_openTube_of_Icc hcont hC2 heik hy (a := -t) (by linarith) (Or.inr rfl)
      (by simpa using hend) (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

section OpenTube

variable {φ : V → ℝ} {R : ℝ} (hcont : Continuous φ)
  (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))

include hcont hC2 heik

/-- For $x$ in a $C^2$ eikonal open tube `openTube φ R`, `closestPointMap φ x ∈ levelSet φ 0`. -/
theorem closestPointMap_mem_levelSet_zero {x : V} (hx : x ∈ openTube φ R) :
    closestPointMap φ x ∈ levelSet φ 0 := by
  have hseg := normalRay_mem_openTube hcont hC2 heik hx (t := -φ x)
    (by simpa using lt_of_le_of_lt (abs_nonneg _) hx)
  rw [mem_levelSet_iff, closestPointMap_eq_normalRay,
    signedDist_normalRay_eq (isOpen_openTube hcont R) hC2 heik hseg]; ring

/-- Along a $C^2$ eikonal open tube, $\nabla\varphi(P_\varphi(x)) = \nabla\varphi(x)$. -/
theorem gradient_closestPointMap_eq {x : V} (hx : x ∈ openTube φ R) :
    gradient φ (closestPointMap φ x) = gradient φ x := by
  have hseg := normalRay_mem_openTube hcont hC2 heik hx (t := -φ x)
    (by simpa using lt_of_le_of_lt (abs_nonneg _) hx)
  rw [closestPointMap_eq_normalRay]
  exact gradient_normalRay_eq (isOpen_openTube hcont R) hC2 heik hseg

/-- The closest-point map is idempotent on any $C^2$ eikonal open tube `openTube φ R`. -/
theorem closestPointMap_idempotent {x : V} (hx : x ∈ openTube φ R) :
    closestPointMap φ (closestPointMap φ x) = closestPointMap φ x :=
  closestPointMap_of_mem_levelSet_zero (closestPointMap_mem_levelSet_zero hcont hC2 heik hx)

/-- Shifting a point $y \in \{\varphi = 0\}$ by $h$ with $|h| < R$ lands in $\{\varphi = h\}$. -/
theorem levelShiftMap_mem_levelSet {h : ℝ} (hh : |h| < R) {y : V} (hy : y ∈ levelSet φ 0) :
    levelShiftMap φ h y ∈ levelSet φ h := by
  have hy_tube : y ∈ openTube φ R := by
    simpa [mem_openTube_iff, mem_levelSet_iff.mp hy] using lt_of_le_of_lt (abs_nonneg _) hh
  have hseg := normalRay_mem_openTube hcont hC2 heik hy_tube (t := h)
    (by simpa [mem_levelSet_iff.mp hy] using hh)
  rw [mem_levelSet_iff, levelShiftMap_eq_normalRay,
    signedDist_normalRay_eq (isOpen_openTube hcont R) hC2 heik hseg, mem_levelSet_iff.mp hy,
    zero_add]

/-- Shifting a point $y \in \{\varphi = 0\}$ by $h$ with $|h| < R$ preserves $\nabla\varphi$. -/
theorem gradient_levelShiftMap_eq {h : ℝ} (hh : |h| < R) {y : V} (hy : y ∈ levelSet φ 0) :
    gradient φ (levelShiftMap φ h y) = gradient φ y := by
  have hy_tube : y ∈ openTube φ R := by
    simpa [mem_openTube_iff, mem_levelSet_iff.mp hy] using lt_of_le_of_lt (abs_nonneg _) hh
  have hseg := normalRay_mem_openTube hcont hC2 heik hy_tube (t := h)
    (by simpa [mem_levelSet_iff.mp hy] using hh)
  rw [levelShiftMap_eq_normalRay]
  exact gradient_normalRay_eq (isOpen_openTube hcont R) hC2 heik hseg

/-- Retracting a point $x \in \{\varphi = h\}$ ($|h| < R$) lands in $\{\varphi = 0\}$. -/
theorem levelRetractMap_mem_levelSet_zero {h : ℝ} (hh : |h| < R) {x : V} (hx : x ∈ levelSet φ h) :
    levelRetractMap φ h x ∈ levelSet φ 0 := by
  rw [← closestPointMap_eq_levelRetractMap_of_mem_levelSet hx]
  exact closestPointMap_mem_levelSet_zero hcont hC2 heik (levelSet_subset_openTube hh hx)

/-- Retracting a point $x \in \{\varphi = h\}$ ($|h| < R$) preserves $\nabla\varphi$. -/
theorem gradient_levelRetractMap_eq {h : ℝ} (hh : |h| < R) {x : V} (hx : x ∈ levelSet φ h) :
    gradient φ (levelRetractMap φ h x) = gradient φ x := by
  rw [← closestPointMap_eq_levelRetractMap_of_mem_levelSet hx]
  exact gradient_closestPointMap_eq hcont hC2 heik (levelSet_subset_openTube hh hx)

/-- On `levelSet φ h` ($|h| < R$), `levelShiftMap φ h` is a left inverse to
`levelRetractMap φ h`. -/
theorem levelShiftMap_levelRetractMap {h : ℝ} (hh : |h| < R) {x : V} (hx : x ∈ levelSet φ h) :
    levelShiftMap φ h (levelRetractMap φ h x) = x := by
  rw [levelShiftMap_def, gradient_levelRetractMap_eq hcont hC2 heik hh hx, levelRetractMap_def]
  abel

/-- On `levelSet φ 0` ($|h| < R$), `levelRetractMap φ h` is a left inverse to
`levelShiftMap φ h`. -/
theorem levelRetractMap_levelShiftMap {h : ℝ} (hh : |h| < R) {y : V} (hy : y ∈ levelSet φ 0) :
    levelRetractMap φ h (levelShiftMap φ h y) = y := by
  rw [levelRetractMap_def, gradient_levelShiftMap_eq hcont hC2 heik hh hy, levelShiftMap_def]
  abel

/-- Parallel level-set homeomorphism `levelSet φ h ≃ₜ levelSet φ 0` for $|h| < R$, given by
`levelRetractMap φ h` with inverse `levelShiftMap φ h`. -/
noncomputable def levelSetHomeomorph {h : ℝ} (hh : |h| < R) : levelSet φ h ≃ₜ levelSet φ 0 where
  toFun x := ⟨levelRetractMap φ h x.val, levelRetractMap_mem_levelSet_zero hcont hC2 heik hh
      x.property⟩
  invFun y := ⟨levelShiftMap φ h y.val, levelShiftMap_mem_levelSet hcont hC2 heik hh y.property⟩
  left_inv x := Subtype.ext (levelShiftMap_levelRetractMap hcont hC2 heik hh x.property)
  right_inv y := Subtype.ext (levelRetractMap_levelShiftMap hcont hC2 heik hh y.property)
  continuous_toFun := by
    have hgrad : ContinuousOn (gradient φ) (openTube φ R) := fun x hx ↦
      (contDiffAt_gradient_of_contDiffAt_two ((hC2 x hx).contDiffAt
        ((isOpen_openTube hcont R).mem_nhds hx))).continuousAt.continuousWithinAt
    have hc : ContinuousOn (levelRetractMap φ h) (levelSet φ h) :=
      continuousOn_id.sub (continuousOn_const.smul (hgrad.mono (levelSet_subset_openTube hh)))
    exact (hc.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
  continuous_invFun := by
    have hgrad : ContinuousOn (gradient φ) (openTube φ R) := fun x hx ↦
      (contDiffAt_gradient_of_contDiffAt_two ((hC2 x hx).contDiffAt
        ((isOpen_openTube hcont R).mem_nhds hx))).continuousAt.continuousWithinAt
    have hsub : levelSet φ 0 ⊆ openTube φ R :=
      levelSet_subset_openTube (by simpa using lt_of_le_of_lt (abs_nonneg _) hh)
    have hc : ContinuousOn (levelShiftMap φ h) (levelSet φ 0) :=
      continuousOn_id.add (continuousOn_const.smul (hgrad.mono hsub))
    exact (hc.comp_continuous continuous_subtypeVal fun y ↦ y.property).subtype_mk _

@[simp, grind =]
lemma levelSetHomeomorph_apply {h : ℝ} (hh : |h| < R) (x : levelSet φ h) :
    (levelSetHomeomorph hcont hC2 heik hh x : V) = levelRetractMap φ h x.val := rfl

@[simp, grind =]
lemma levelSetHomeomorph_symm_apply {h : ℝ} (hh : |h| < R) (y : levelSet φ 0) :
    ((levelSetHomeomorph hcont hC2 heik hh).symm y : V) = levelShiftMap φ h y.val := rfl

/-- If $\varphi$ is continuous, $C^2$ and eikonal on `openTube φ R`,
$x \in \mathrm{openTube}\,\varphi\,R$, and $|\varphi(x)| \le \|x - y\|$ for every
$y \in \{\varphi = 0\}$, then `closestPointMap φ x ∈ Metric.metricProjSet (levelSet φ 0) x`. -/
theorem closestPointMap_mem_metricProjSet {x : V} (hx : x ∈ openTube φ R)
    (hlb : ∀ y ∈ levelSet φ 0, |φ x| ≤ ‖x - y‖) :
    closestPointMap φ x ∈ Metric.metricProjSet (levelSet φ 0) x := by
  refine Metric.mem_metricProjSet_iff.mpr
    ⟨closestPointMap_mem_levelSet_zero hcont hC2 heik hx, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, closestPointMap_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
    heik.2 x hx, mul_one]
  exact hlb y hy

/-- Under the hypotheses of `closestPointMap_mem_metricProjSet`,
`Metric.infDist x (levelSet φ 0) = |φ x|`. -/
theorem infDist_levelSet_zero_eq_abs {x : V} (hx : x ∈ openTube φ R)
    (hlb : ∀ y ∈ levelSet φ 0, |φ x| ≤ ‖x - y‖) :
    Metric.infDist x (levelSet φ 0) = |φ x| := by
  have hdist := (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp
    (closestPointMap_mem_metricProjSet hcont hC2 heik hx hlb)).2
  rw [← hdist, dist_eq_norm, closestPointMap_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
    heik.2 x hx, mul_one]

/-- When `x` has a unique nearest point in `levelSet φ 0`, `closestPointMap φ x` coincides with
`Metric.nearestPointProj (levelSet φ 0) x`. -/
theorem closestPointMap_eq_nearestPointProj {x : V} (hx : x ∈ openTube φ R)
    (hlb : ∀ y ∈ levelSet φ 0, |φ x| ≤ ‖x - y‖)
    (huniq : Metric.HasUniqueNearestPoint (levelSet φ 0) x) :
    closestPointMap φ x = Metric.nearestPointProj (levelSet φ 0) x :=
  Metric.eq_nearestPointProj_of_mem_unpSet (Metric.mem_unpSet_iff.mpr huniq)
    (closestPointMap_mem_metricProjSet hcont hC2 heik hx hlb)

/-- In a proper real Hilbert space, if `ENNReal.ofReal R ≤ Metric.federerReachEdist (levelSet φ 0)`,
then `closestPointMap φ x = Metric.nearestPointProj (levelSet φ 0) x` on `openTube φ R`. -/
theorem closestPointMap_eq_nearestPointProj_of_le_federerReachEdist [ProperSpace V]
    (hreach : ENNReal.ofReal R ≤ Metric.federerReachEdist (levelSet φ 0))
    {x : V} (hx : x ∈ openTube φ R) (hlb : ∀ y ∈ levelSet φ 0, |φ x| ≤ ‖x - y‖) :
    closestPointMap φ x = Metric.nearestPointProj (levelSet φ 0) x := by
  have hne : (levelSet φ 0).Nonempty :=
    ⟨closestPointMap φ x, closestPointMap_mem_levelSet_zero hcont hC2 heik hx⟩
  have hinf : Metric.infDist x (levelSet φ 0) < R := by
    rw [infDist_levelSet_zero_eq_abs hcont hC2 heik hx hlb]; exact hx
  have hunp := Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hne
    (isClosed_levelSet hcont 0) hreach hinf
  exact closestPointMap_eq_nearestPointProj hcont hC2 heik hx hlb (Metric.mem_unpSet_iff.mp hunp)

end OpenTube

end NormalRays

section FirstOrderOptimality

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- First-order optimality condition for parameterized squared-distance minimization: if $s$ is a
local minimizer of $t \mapsto \frac{1}{2}\|f(t) - x\|^2$ and $f$ is differentiable at $s$, then
$\langle f(s) - x, Df(s)(v) \rangle = 0$ for every direction $v$. -/
theorem inner_fderiv_eq_zero_of_isLocalMin_half_norm_sq {f : E → V} {x : V} {s : E}
    (hmin : IsLocalMin (fun t ↦ (1 / 2 : ℝ) * ‖f t - x‖ ^ 2) s)
    (hf : DifferentiableAt ℝ f s) (v : E) :
    ⟪f s - x, fderiv ℝ f s v⟫ = 0 := by
  have hhalf := (hf.hasFDerivAt.sub_const x).norm_sq.const_mul (1 / 2 : ℝ)
  have heval : ((1 / 2 : ℝ) • (2 • (innerSL ℝ (f s - x)).comp (fderiv ℝ f s))) v = 0 := by
    rw [← hhalf.fderiv, hmin.fderiv_eq_zero]; rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at heval
  linarith

end FirstOrderOptimality

/-! ### Euclidean vector calculus and matrix-vector bridge -/

section EuclideanOperators

variable {d : ℕ}

/-- The $i$-th standard basis vector $e_i \in \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdBasisVec (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1

lemma stdBasisVec_def (i : Fin d) : stdBasisVec i = EuclideanSpace.single i (1 : ℝ) := rfl

@[simp, grind =]
lemma stdBasisVec_apply (i j : Fin d) : stdBasisVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [stdBasisVec_def, PiLp.single_apply]

lemma stdBasisVec_eq_basisFun (i : Fin d) :
    stdBasisVec i = EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext j; simp [EuclideanSpace.basisFun_apply]

@[simp] lemma norm_stdBasisVec (i : Fin d) : ‖stdBasisVec i‖ = 1 := by simp [stdBasisVec_def]

@[simp] lemma inner_stdBasisVec_left (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪stdBasisVec i, x⟫ = x i := by simp [stdBasisVec_def, EuclideanSpace.inner_single_left]

@[simp] lemma inner_stdBasisVec_right (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪x, stdBasisVec i⟫ = x i := by simp [stdBasisVec_def, EuclideanSpace.inner_single_right]

lemma inner_stdBasisVec (i j : Fin d) :
    ⟪stdBasisVec i, stdBasisVec j⟫ = if i = j then (1 : ℝ) else 0 := by
  rw [inner_stdBasisVec_left, stdBasisVec_apply]

lemma sum_smul_stdBasisVec (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, x i • stdBasisVec i = x := by ext j; simp [stdBasisVec_apply]

/-- Matrix-vector multiplication on `EuclideanSpace ℝ (Fin d)` via `Matrix.toEuclideanCLM`. -/
noncomputable def matVecMul (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A v

lemma matVecMul_def (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul A v = Matrix.toEuclideanCLM (𝕜 := ℝ) A v := rfl

@[simp, grind =]
lemma matVecMul_apply (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matVecMul A v i = ∑ j : Fin d, A i j * v j := by
  change (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) A v)) i = _
  rw [Matrix.ofLp_toEuclideanCLM]; rfl

@[simp, grind =] lemma matVecMul_zero_matrix (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (0 : Matrix (Fin d) (Fin d) ℝ) v = 0 := by simp [matVecMul_def]

@[simp, grind =] lemma matVecMul_zero (A : Matrix (Fin d) (Fin d) ℝ) :
    matVecMul A 0 = 0 := by simp [matVecMul_def]

@[simp, grind =] lemma matVecMul_one (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by simp [matVecMul_def]

@[simp, grind =] lemma matVecMul_add (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    matVecMul A (u + v) = matVecMul A u + matVecMul A v := by simp [matVecMul_def]

@[simp, grind =] lemma matVecMul_sub (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    matVecMul A (u - v) = matVecMul A u - matVecMul A v := by simp [matVecMul_def]

@[simp, grind =] lemma matVecMul_neg (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul A (-v) = -matVecMul A v := by simp [matVecMul_def]

@[simp, grind =] lemma matVecMul_smul (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul A (c • v) = c • matVecMul A v := by simp [matVecMul_def]

@[simp, grind =] lemma add_matVecMul (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (A + B) v = matVecMul A v + matVecMul B v := by simp [matVecMul_def]

@[simp, grind =] lemma sub_matVecMul (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (A - B) v = matVecMul A v - matVecMul B v := by simp [matVecMul_def]

@[simp, grind =] lemma neg_matVecMul (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (-A) v = -matVecMul A v := by simp [matVecMul_def]

@[simp, grind =] lemma smul_matVecMul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (c • A) v = c • matVecMul A v := by simp [matVecMul_def]

@[simp, grind =] lemma matVecMul_mul (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (A * B) v = matVecMul A (matVecMul B v) := by simp [matVecMul_def]

lemma matVecMul_inv_mul {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (v : EuclideanSpace ℝ (Fin d)) : matVecMul A⁻¹ (matVecMul A v) = v := by
  rw [← matVecMul_mul, Matrix.nonsing_inv_mul _ hA, matVecMul_one]

lemma matVecMul_mul_inv {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (v : EuclideanSpace ℝ (Fin d)) : matVecMul A (matVecMul A⁻¹ v) = v := by
  rw [← matVecMul_mul, Matrix.mul_nonsing_inv _ hA, matVecMul_one]

/-- Over $\mathbb{R}$, the Hilbert-space adjoint of `Matrix.toEuclideanCLM A` is
`Matrix.toEuclideanCLM Aᵀ`. -/
lemma adjoint_toEuclideanCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Aᵀ := by
  have hstar := map_star (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A
  simpa [ContinuousLinearMap.star_eq_adjoint, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hstar.symm

lemma inner_matVecMul_right (A : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, matVecMul A v⟫ = ⟪matVecMul Aᵀ u, v⟫ := by
  rw [matVecMul_def, matVecMul_def, ← adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_left]

lemma inner_matVecMul_left (A : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪matVecMul A u, v⟫ = ⟪u, matVecMul Aᵀ v⟫ := by
  rw [matVecMul_def, matVecMul_def, ← adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_right]

lemma inner_matVecMul_of_isSymm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪matVecMul A u, v⟫ = ⟪u, matVecMul A v⟫ := by
  rw [inner_matVecMul_left, hA.eq]

lemma matVecMul_stdBasisVec_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    matVecMul A (stdBasisVec j) i = A i j := by simp [matVecMul_apply, stdBasisVec_apply]

lemma inner_stdBasisVec_matVecMul_stdBasisVec (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ⟪stdBasisVec i, matVecMul A (stdBasisVec j)⟫ = A i j := by
  rw [inner_stdBasisVec_left, matVecMul_stdBasisVec_apply]

/-- Euclidean divergence $\mathrm{div}\,F(x) = \sum_i \partial_i F_i(x)$ of a vector field
$F \colon \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def euclideanDiv (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

lemma euclideanDiv_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := rfl

private lemma fderiv_coord_eq_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → EuclideanSpace ℝ (Fin d)} {x : E} (hF : DifferentiableAt ℝ F x) (i : Fin d) (v : E) :
    fderiv ℝ (fun y ↦ F y i) x v = fderiv ℝ F x v i := by
  let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i
  have hproj : HasFDerivAt (fun y ↦ F y i) (p.comp (fderiv ℝ F x)) x :=
    p.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hproj.fderiv]; rfl

lemma euclideanDiv_eq_sum_inner {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    euclideanDiv F x = ∑ i : Fin d, ⟪stdBasisVec i, fderiv ℝ F x (stdBasisVec i)⟫ := by
  rw [euclideanDiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_stdBasisVec_left, stdBasisVec_def, fderiv_coord_eq_proj hF]

/-- At a differentiability point, `euclideanDiv F x` equals the linear-algebraic trace of
`fderiv ℝ F x`. -/
theorem euclideanDiv_eq_trace {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    euclideanDiv F x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x).toLinearMap := by
  rw [euclideanDiv_eq_sum_inner hF,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_stdBasisVec_left, stdBasisVec_eq_basisFun]

@[simp] lemma euclideanDiv_const (c x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun _ ↦ c) x = 0 := by simp [euclideanDiv_def]

@[simp] lemma euclideanDiv_id (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = (d : ℝ) := by
  rw [euclideanDiv_eq_sum_inner differentiableAt_id]; simp

@[simp] lemma euclideanDiv_matVecMul (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : euclideanDiv (matVecMul A) x = A.trace := by
  have hclm : matVecMul A = Matrix.toEuclideanCLM (𝕜 := ℝ) A := funext (matVecMul_def A)
  have hd : DifferentiableAt ℝ (matVecMul A) x := by
    rw [hclm]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).differentiableAt
  rw [euclideanDiv_eq_sum_inner hd, show fderiv ℝ (matVecMul A) x = Matrix.toEuclideanCLM (𝕜 := ℝ) A
    by rw [hclm]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.fderiv, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← matVecMul_def, inner_stdBasisVec_matVecMul_stdBasisVec]; rfl

/-- The Euclidean Hessian matrix $H_\varphi(x)_{ij} = \partial_j (\nabla\varphi)_i(x)$ of a scalar
function $\varphi \colon \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def euclideanHessian (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ gradient φ y i) x (EuclideanSpace.single j 1)

lemma euclideanHessian_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanHessian φ x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ gradient φ y i) x (EuclideanSpace.single j 1) := rfl

@[simp, grind =]
lemma euclideanHessian_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    euclideanHessian φ x i j =
      fderiv ℝ (fun y ↦ gradient φ y i) x (EuclideanSpace.single j 1) := rfl

lemma euclideanHessian_apply_eq_inner {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ (gradient φ) x) (i j : Fin d) :
    euclideanHessian φ x i j = ⟪stdBasisVec i, fderiv ℝ (gradient φ) x (stdBasisVec j)⟫ := by
  rw [euclideanHessian_apply, inner_stdBasisVec_left, stdBasisVec_def, fderiv_coord_eq_proj hφ]

lemma euclideanHessian_apply_eq_fderiv_fderiv {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ (gradient φ) x) (i j : Fin d) :
    euclideanHessian φ x i j = fderiv ℝ (fderiv ℝ φ) x (stdBasisVec j) (stdBasisVec i) := by
  rw [euclideanHessian_apply_eq_inner hφ, real_inner_comm,
    inner_fderiv_gradient_eq_fderiv_fderiv hφ]

/-- Schwarz symmetry: the Euclidean Hessian matrix of a $C^2$ function is symmetric. -/
theorem euclideanHessian_isSymm {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) : (euclideanHessian φ x).IsSymm := by
  ext i j
  have hg := differentiableAt_gradient_of_contDiffAt_two hφ
  rw [Matrix.transpose_apply, euclideanHessian_apply_eq_inner hg j i,
    euclideanHessian_apply_eq_inner hg i j, real_inner_comm,
    inner_fderiv_gradient_symm hφ (stdBasisVec i) (stdBasisVec j), real_inner_comm]

/-- When $\nabla\varphi$ is differentiable at $x$, its Fréchet derivative acts by matrix-vector
multiplication with `euclideanHessian φ x`. -/
theorem fderiv_gradient_eq_matVecMul_euclideanHessian {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ (gradient φ) x)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradient φ) x v = matVecMul (euclideanHessian φ x) v := by
  ext i
  rw [← inner_stdBasisVec_left, matVecMul_apply]
  conv_lhs => rw [← sum_smul_stdBasisVec v]
  rw [map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, real_inner_smul_right, euclideanHessian_apply_eq_inner hφ, mul_comm]

/-- For a $C^2$ eikonal function on an open set $U$, $H_\varphi(x)\,\nabla\varphi(x) = 0$. -/
theorem matVecMul_euclideanHessian_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    matVecMul (euclideanHessian φ x) (gradient φ x) = 0 := by
  have hg := differentiableAt_gradient_of_contDiffAt_two ((hC2 x hx).contDiffAt (hU.mem_nhds hx))
  rw [← fderiv_gradient_eq_matVecMul_euclideanHessian hg]
  exact fderiv_gradient_self_eq_zero hU hC2 heik hx

lemma trace_euclideanHessian_eq_euclideanDiv_gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanHessian φ x).trace = euclideanDiv (gradient φ) x := rfl

end EuclideanOperators

/-! ### Canonical models and witnesses -/

section CanonicalModels

/-- Hyperplane signed-distance function $\varphi(x) = x_0$ on $\mathbb{R}^{d+1}$. -/
def coordSignedDist (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := x 0

lemma coordSignedDist_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    coordSignedDist d x = x 0 := rfl

@[simp, grind =] lemma coordSignedDist_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    coordSignedDist d x = x 0 := rfl

lemma continuous_coordSignedDist (d : ℕ) : Continuous (coordSignedDist d) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).continuous

lemma contDiff_coordSignedDist (d : ℕ) : ContDiff ℝ ⊤ (coordSignedDist d) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).contDiff

lemma hasGradientAt_coordSignedDist (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (coordSignedDist d) (stdBasisVec 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) (stdBasisVec 0) =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) ↦ ℝ) 0 by ext v; simp [inner_stdBasisVec_left]]
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).hasFDerivAt

@[simp] lemma gradient_coordSignedDist (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    gradient (coordSignedDist d) x = stdBasisVec 0 := (hasGradientAt_coordSignedDist d x).gradient

/-- `coordSignedDist d` is eikonal on every subset $U \subseteq \mathbb{R}^{d+1}$. -/
theorem isEikonalOn_coordSignedDist (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    IsEikonalOn (coordSignedDist d) U :=
  ⟨fun x _ ↦ (hasGradientAt_coordSignedDist d x).differentiableAt.differentiableWithinAt,
    fun x _ ↦ by simp⟩

lemma closestPointMap_coordSignedDist (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    closestPointMap (coordSignedDist d) x = x - x 0 • stdBasisVec 0 := by simp [closestPointMap_def]

@[simp] lemma euclideanHessian_coordSignedDist (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanHessian (coordSignedDist d) x = 0 := by ext i j; simp [euclideanHessian_apply]

/-- For the hyperplane signed distance `coordSignedDist d`, `closestPointMap` equals
`Metric.nearestPointProj` onto the hyperplane $\{x \mid x_0 = 0\}$. -/
theorem closestPointMap_coordSignedDist_eq_nearestPointProj (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    closestPointMap (coordSignedDist d) x =
      Metric.nearestPointProj (levelSet (coordSignedDist d) 0) x := by
  have hconv : Convex ℝ (levelSet (coordSignedDist d) 0) := fun u hu v hv a b _ _ _ ↦ by
    simp only [mem_levelSet_iff, coordSignedDist_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hu hv ⊢; rw [hu, hv]; ring
  have hunp : Metric.HasUniqueNearestPoint (levelSet (coordSignedDist d) 0) x := by
    have h := Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, by simp [mem_levelSet_iff]⟩
      (isClosed_levelSet (continuous_coordSignedDist d) 0) hconv
    exact Metric.mem_unpSet_iff.mp (by rw [h]; trivial)
  have hlb : ∀ y ∈ levelSet (coordSignedDist d) 0, |coordSignedDist d x| ≤ ‖x - y‖ := fun y hy ↦ by
    have h0 : (x - y) 0 = x 0 := by simp [show y 0 = 0 by simpa using hy]
    calc |coordSignedDist d x| = ‖(x - y) 0‖ := by rw [coordSignedDist_apply, h0, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
  exact closestPointMap_eq_nearestPointProj (continuous_coordSignedDist d)
    ((contDiff_coordSignedDist d).of_le le_top).contDiffOn (isEikonalOn_coordSignedDist d _)
    (by simp [mem_openTube_iff] : x ∈ openTube (coordSignedDist d) (|x 0| + 1)) hlb hunp

/-- Sphere signed-distance function $\varphi_r(x) = \|x\| - r$ on $\mathbb{R}^d$. -/
noncomputable def sphereSignedDist {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x‖ - r

lemma sphereSignedDist_def {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphereSignedDist r x = ‖x‖ - r := rfl

@[simp, grind =] lemma sphereSignedDist_apply {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphereSignedDist r x = ‖x‖ - r := rfl

lemma continuous_sphereSignedDist {d : ℕ} (r : ℝ) : Continuous (sphereSignedDist (d := d) r) :=
  continuous_norm.sub continuous_const

@[simp] lemma levelSet_zero_sphereSignedDist {d : ℕ} (r : ℝ) :
    levelSet (sphereSignedDist (d := d) r) 0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
  ext x; simp [mem_levelSet_iff, sub_eq_zero]

/-- At any $x \ne 0$, the gradient of `sphereSignedDist r` is $\|x\|^{-1} x$. -/
theorem hasGradientAt_sphereSignedDist {d : ℕ} (r : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) : HasGradientAt (sphereSignedDist r) (‖x‖⁻¹ • x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hsqrt
    convert hsqrt using 1; ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Real.sqrt_sq hpos.le]; field_simp [hpos.ne']
  rw [hasGradientAt_iff_hasFDerivAt,
    show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (‖x‖⁻¹ • x) =
      ‖x‖⁻¹ • innerSL ℝ x by ext v; simp]
  exact hnorm.sub_const r

lemma gradient_sphereSignedDist {d : ℕ} (r : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    gradient (sphereSignedDist r) x = ‖x‖⁻¹ • x := (hasGradientAt_sphereSignedDist r hx).gradient

/-- `sphereSignedDist r` is eikonal on the punctured space $\{0\}^c$. -/
theorem isEikonalOn_sphereSignedDist {d : ℕ} (r : ℝ) :
    IsEikonalOn (sphereSignedDist (d := d) r) ({0}ᶜ) := by
  refine ⟨fun x hx ↦
    (hasGradientAt_sphereSignedDist r hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  rw [gradient_sphereSignedDist r hx, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma closestPointMap_sphereSignedDist {d : ℕ} (r : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) : closestPointMap (sphereSignedDist r) x = (r / ‖x‖) • x := by
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [closestPointMap_def, sphereSignedDist_apply, gradient_sphereSignedDist r hx, smul_smul]
  calc x - ((‖x‖ - r) * ‖x‖⁻¹) • x
      = (1 - (‖x‖ - r) * ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
    _ = (r / ‖x‖) • x := by congr 1; field_simp [hne]; ring

/-- At any $x \ne 0$, the Fréchet derivative of $\nabla\varphi_r$ acts as the tangential projection
scaled by $\|x\|^{-1}$. -/
theorem fderiv_gradient_sphereSignedDist {d : ℕ} (r : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradient (sphereSignedDist r)) x v =
      ‖x‖⁻¹ • (v - ⟪‖x‖⁻¹ • x, v⟫ • (‖x‖⁻¹ • x)) := by
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hg := (hasGradientAt_sphereSignedDist r hx).hasFDerivAt.add_const r
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ sphereSignedDist r y + r) = fun y ↦ ‖y‖ from
      funext fun y ↦ by simp] at hg
    convert hg using 1; ext w; simp
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((-1 / ‖x‖ ^ 2) • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x) x :=
    (((hasDerivAt_id' ‖x‖).inv hne).comp_hasFDerivAt x hnorm_fd).smul (hasFDerivAt_id x)
  have hev : gradient (sphereSignedDist r) =ᶠ[𝓝 x] fun y ↦ ‖y‖⁻¹ • y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact gradient_sphereSignedDist r hy
  rw [hev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, smul_sub, real_inner_smul_left, smul_smul]
  have hc : -1 / ‖x‖ ^ 2 * (‖x‖⁻¹ * ⟪x, v⟫) = -(‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫ * ‖x‖⁻¹)) := by
    field_simp [hne]
  rw [mul_assoc, hc, neg_smul, ← sub_eq_add_neg]

/-- Explicit Hessian matrix of `sphereSignedDist r` at $x \ne 0$:
$H_{\varphi_r}(x) = \|x\|^{-1}(I - n \otimes n)$ where $n = \|x\|^{-1} x$. -/
theorem euclideanHessian_sphereSignedDist {d : ℕ} (r : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    euclideanHessian (sphereSignedDist r) x =
      ‖x‖⁻¹ • (1 - Matrix.vecMulVec (‖x‖⁻¹ • x.ofLp) (‖x‖⁻¹ • x.ofLp)) := by
  have hC2 : ContDiffAt ℝ 2 (sphereSignedDist r) x := (contDiffAt_norm ℝ hx).sub contDiffAt_const
  have hg := differentiableAt_gradient_of_contDiffAt_two hC2
  ext i j
  rw [euclideanHessian_apply_eq_inner hg i j, fderiv_gradient_sphereSignedDist r hx]
  simp only [inner_stdBasisVec_left, PiLp.smul_apply, PiLp.sub_apply, stdBasisVec_apply,
    real_inner_smul_left, inner_stdBasisVec_right, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- For $r > 0$ and any $x \ne 0$, `closestPointMap (sphereSignedDist r) x` coincides with
`Metric.nearestPointProj (Metric.sphere 0 r) x`. -/
theorem closestPointMap_sphereSignedDist_eq_nearestPointProj {d : ℕ} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    closestPointMap (sphereSignedDist r) x =
      Metric.nearestPointProj (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hne : ‖x‖ ≠ 0 := hpos.ne'
  let p : EuclideanSpace ℝ (Fin d) := (r / ‖x‖) • x
  have hp_norm : ‖p‖ = r := by simp [p, norm_smul, abs_of_pos hr, hne]
  have hdist_p : dist x p = |‖x‖ - r| := by
    rw [dist_eq_norm, show x - p = ((‖x‖ - r) / ‖x‖) • x by
      rw [show x - p = (1 - r / ‖x‖) • x by rw [sub_smul, one_smul]]; congr 1; field_simp [hne],
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hne]
  have hp_proj : p ∈ Metric.metricProjSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) x := by
    refine Metric.mem_metricProjSet_iff.mpr ⟨by simp [hp_norm], fun y hy ↦ ?_⟩
    rw [hdist_p, dist_eq_norm, ← show ‖y‖ = r by simpa [Metric.mem_sphere] using hy]
    exact abs_norm_sub_norm_le x y
  have hunp : Metric.HasUniqueNearestPoint (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) x := by
    refine Metric.hasUniqueNearestPoint_iff.mpr ⟨p, hp_proj, fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ = r := by
      simpa [Metric.mem_sphere] using (Metric.mem_metricProjSet_iff.mp hy).1
    have hdy : ‖x - y‖ = |‖x‖ - r| := by
      have := Metric.dist_eq_of_mem_metricProjSet hy hp_proj; rwa [dist_eq_norm, hdist_p] at this
    have hinner : ⟪x, y⟫ = ‖x‖ * r := by
      have h1 := norm_sub_sq_real x y; rw [hdy, sq_abs, hy_norm] at h1; linarith
    have hsq_py : ‖p - y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hp_norm, hy_norm,
        show ⟪p, y⟫ = r ^ 2 by simp only [p, real_inner_smul_left, hinner]; field_simp [hne]]; ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_py))).symm
  rw [closestPointMap_sphereSignedDist r hx]
  exact Metric.eq_nearestPointProj_of_mem_unpSet (Metric.mem_unpSet_iff.mpr hunp) hp_proj

/-- Non-vacuity witness: there exists a globally eikonal function on $\mathbb{R}^2$. -/
theorem exists_isEikonalOn :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, IsEikonalOn φ Set.univ :=
  ⟨coordSignedDist 1, isEikonalOn_coordSignedDist 1 Set.univ⟩

/-- Non-tautology witness: the constant zero function on $\mathbb{R}^2$ is not eikonal. -/
theorem exists_not_isEikonalOn :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ IsEikonalOn φ Set.univ := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h1 := h.2 0 (Set.mem_univ 0)
  rw [show gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0 = 0 by simp [gradient],
    norm_zero] at h1
  norm_num at h1

end CanonicalModels

end EuclideanGeometry
