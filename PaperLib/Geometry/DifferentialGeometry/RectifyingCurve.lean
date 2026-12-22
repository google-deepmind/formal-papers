module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rectifying Curves in Euclidean Three-Space

Building on `PaperLib.Geometry.DifferentialGeometry.FrenetSerret`,
`PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix`, and
`PaperLib.Geometry.DifferentialGeometry.Lancret`, this module develops the differential geometry
of rectifying curves in oriented Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Unit-speed Frenet curves**: `InnerProductGeometry.IsFrenetCurveOn` characterizes curves with
   unit speed $\|\gamma'(t)\| = 1$ and nonvanishing normal acceleration
   $(\gamma''(t))^\perp \neq 0$, together with unit-speed acceleration and cross-product identities.
2. **Rectifying curves and unique rectifying coordinates**:
   `InnerProductGeometry.IsRectifyingCurveOn` requires $\gamma(t)$ to lie in the rectifying plane
   spanned by $T_\gamma(t)$ and $B_\gamma(t)$, with uniquely determined coordinates
   `InnerProductGeometry.rectifyingTangentCoord` and
   `InnerProductGeometry.rectifyingBinormalCoord`, characterized equivalently by
   $\langle \gamma(t), N_\gamma(t) \rangle = 0$.
3. **Chen's distance-squared characterization and translation non-invariance**:
   `InnerProductGeometry.isRectifyingCurveOn_Ioo_iff_norm_sq_eq` proves B.-Y. Chen's theorem that
   a $C^2$ unit-speed Frenet curve on $(a, b)$ is rectifying if and only if
   $\|\gamma(s)\|^2 = s^2 + c_1 s + c_0$ on $(a, b)$, while
   `InnerProductGeometry.not_isRectifyingCurveOn_add_const` and
   `InnerProductGeometry.exists_not_isRectifyingCurveOn_add_const` show that translating along any
   vector not orthogonal to $N_\gamma(t_0)$ destroys the rectifying property.
4. **Domain-authentic separating witnesses**: `InnerProductGeometry.cylindricalRectifyingCurve`
   provides a smooth unit-speed Frenet rectifying curve on all of $\mathbb{R}$, whereas the
   zero-pitch circular helix `InnerProductGeometry.circularHelix r 0` is a unit-speed Frenet curve
   that fails to be rectifying on every nonempty parameter set.

## Main declarations

- `InnerProductGeometry.IsFrenetCurveOn`, `InnerProductGeometry.cross3_deriv_deriv_of_unitSpeed`:
  unit-speed Frenet curves and unit-speed cross-product identity.
- `InnerProductGeometry.IsRectifyingCurveOn`, `InnerProductGeometry.rectifyingTangentCoord`,
  `InnerProductGeometry.rectifyingBinormalCoord`,
  `InnerProductGeometry.eq_rectifyingTangentCoord_smul_add_rectifyingBinormalCoord`,
  `InnerProductGeometry.isRectifyingCurveOn_iff_inner_principalNormal_eq_zero`: rectifying curves,
  unique rectifying coordinates, and principal-normal orthogonality criterion.
- `InnerProductGeometry.isRectifyingCurveOn_Ioo_iff_norm_sq_eq`,
  `InnerProductGeometry.not_isRectifyingCurveOn_add_const`,
  `InnerProductGeometry.exists_not_isRectifyingCurveOn_add_const`: Chen's quadratic distance-squared
  characterization and translation non-invariance.
- `InnerProductGeometry.cylindricalRectifyingCurve`,
  `InnerProductGeometry.isFrenetCurveOn_cylindricalRectifyingCurve`,
  `InnerProductGeometry.isRectifyingCurveOn_cylindricalRectifyingCurve`,
  `InnerProductGeometry.not_isRectifyingCurveOn_circularHelix_zero`,
  `InnerProductGeometry.exists_isRectifyingCurveOn_frenet`,
  `InnerProductGeometry.exists_not_isRectifyingCurveOn_frenet`: separating unit-speed Frenet
  rectifying and non-rectifying curve witnesses.

## Source correspondence

- `InnerProductGeometry.IsFrenetCurveOn`,
  `InnerProductGeometry.IsRectifyingCurveOn`,
  `InnerProductGeometry.isRectifyingCurveOn_Ioo_iff_norm_sq_eq`
- `InnerProductGeometry.IsFrenetCurveOn`,
  `InnerProductGeometry.isFrenetCurveOn_def`, `InnerProductGeometry.isFrenetCurveOn_iff`,
  `InnerProductGeometry.IsFrenetCurveOn.mono`, `InnerProductGeometry.IsRectifyingCurveOn`,
  `InnerProductGeometry.isRectifyingCurveOn_def`, `InnerProductGeometry.isRectifyingCurveOn_iff`,
  `InnerProductGeometry.IsRectifyingCurveOn.mono`, `InnerProductGeometry.rectifyingTangentCoord`,
  `InnerProductGeometry.rectifyingTangentCoord_def`,
  `InnerProductGeometry.rectifyingTangentCoord_const`,
  `InnerProductGeometry.rectifyingBinormalCoord`,
  `InnerProductGeometry.rectifyingBinormalCoord_def`,
  `InnerProductGeometry.rectifyingBinormalCoord_const`
-
  `InnerProductGeometry.IsFrenetCurveOn.norm_deriv`,
  `InnerProductGeometry.IsFrenetCurveOn.deriv_ne_zero`,
  `InnerProductGeometry.IsFrenetCurveOn.curveNormalAccel_ne_zero`,
  `InnerProductGeometry.IsFrenetCurveOn.frenetCurvature_pos`,
  `InnerProductGeometry.IsFrenetCurveOn.inner_deriv_deriv_eq_zero`,
  `InnerProductGeometry.IsFrenetCurveOn.curveNormalAccel_eq_deriv_deriv`,
  `InnerProductGeometry.IsFrenetCurveOn.norm_deriv_deriv_eq_frenetCurvature`,
  `InnerProductGeometry.IsFrenetCurveOn.deriv_deriv_eq_frenetCurvature_smul_principalNormal`,
  `InnerProductGeometry.cross3_deriv_deriv_of_unitSpeed`,
  `InnerProductGeometry.eq_rectifyingTangentCoord_smul_add_rectifyingBinormalCoord`,
  `InnerProductGeometry.isRectifyingCurveOn_iff_inner_principalNormal_eq_zero`
-
  `InnerProductGeometry.isRectifyingCurveOn_Ioo_iff_norm_sq_eq`,
  `InnerProductGeometry.not_isRectifyingCurveOn_add_const`,
  `InnerProductGeometry.exists_not_isRectifyingCurveOn_add_const`
-
  `InnerProductGeometry.cylindricalRectifyingCurve`,
  `InnerProductGeometry.cylindricalRectifyingCurve_def`,
  `InnerProductGeometry.cylindricalRectifyingCurve_apply_zero`,
  `InnerProductGeometry.cylindricalRectifyingCurve_apply_one`,
  `InnerProductGeometry.cylindricalRectifyingCurve_apply_two`,
  `InnerProductGeometry.contDiff_cylindricalRectifyingCurve`,
  `InnerProductGeometry.norm_sq_cylindricalRectifyingCurve`,
  `InnerProductGeometry.isFrenetCurveOn_cylindricalRectifyingCurve`,
  `InnerProductGeometry.isRectifyingCurveOn_cylindricalRectifyingCurve`,
  `InnerProductGeometry.not_isRectifyingCurveOn_circularHelix_zero`,
  `InnerProductGeometry.exists_isRectifyingCurveOn_frenet`,
  `InnerProductGeometry.exists_not_isRectifyingCurveOn_frenet`

## References

* Absos Ali Shaikh, Pinaki Ranjan Ghosh, *Rectifying curves on a smooth surface immersed in the
  euclidean space*, arXiv:1808.03270 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

section RectifyingCurves

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma apply_eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]
  ring

private lemma hasDerivAt_euclidean_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³))
      (toLp 2 ![a₀, a₁, a₂]) t := by
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-! ### Unit-speed Frenet curves -/

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a *unit-speed Frenet curve* on
$s \subseteq \mathbb{R}$ if at every parameter $t \in s$ it has unit speed $\|\gamma'(t)\| = 1$
and nonvanishing normal acceleration $(\gamma''(t))^\perp \neq 0$. -/
def IsFrenetCurveOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ‖deriv γ t‖ = 1 ∧ curveNormalAccel γ t ≠ 0

/-- Definitional unfolding of `InnerProductGeometry.IsFrenetCurveOn`. -/
lemma isFrenetCurveOn_def (γ : ℝ → ℝ³) (s : Set ℝ) :
    IsFrenetCurveOn γ s = (∀ t ∈ s, ‖deriv γ t‖ = 1 ∧ curveNormalAccel γ t ≠ 0) := by
  rfl

/-- Logical characterization of `InnerProductGeometry.IsFrenetCurveOn`. -/
@[simp, grind =]
lemma isFrenetCurveOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsFrenetCurveOn γ s ↔ ∀ t ∈ s, ‖deriv γ t‖ = 1 ∧ curveNormalAccel γ t ≠ 0 := by
  rfl

/-- Restriction of a unit-speed Frenet curve to a subset remains a unit-speed Frenet curve. -/
theorem IsFrenetCurveOn.mono {γ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : IsFrenetCurveOn γ s₂) (hsub : s₁ ⊆ s₂) :
    IsFrenetCurveOn γ s₁ :=
  fun t ht ↦ h t (hsub ht)

namespace IsFrenetCurveOn

variable {γ : ℝ → ℝ³} {s : Set ℝ}

/-- A unit-speed Frenet curve on $s$ has unit speed $\|\gamma'(t)\| = 1$ at every $t \in s$. -/
theorem norm_deriv (h : IsFrenetCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    ‖deriv γ t‖ = 1 :=
  (h t ht).1

/-- A unit-speed Frenet curve on $s$ is regular ($\gamma'(t) \neq 0$) at every $t \in s$. -/
theorem deriv_ne_zero (h : IsFrenetCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    deriv γ t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.norm_deriv ht]; exact one_ne_zero)

/-- A unit-speed Frenet curve on $s$ has nonvanishing normal acceleration at every $t \in s$. -/
theorem curveNormalAccel_ne_zero (h : IsFrenetCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    curveNormalAccel γ t ≠ 0 :=
  (h t ht).2

/-- A unit-speed Frenet curve on $s$ has strictly positive Frenet curvature at every $t \in s$. -/
theorem frenetCurvature_pos (h : IsFrenetCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    0 < frenetCurvature γ t :=
  frenetCurvature_pos_iff.mpr ⟨h.deriv_ne_zero ht, h.curveNormalAccel_ne_zero ht⟩

/-- When $\gamma$ is $C^2$ at $t$ and $s$ is a neighborhood of $t$, the acceleration $\gamma''(t)$
of a unit-speed Frenet curve on $s$ is orthogonal to $\gamma'(t)$. -/
theorem inner_deriv_deriv_eq_zero (h : IsFrenetCurveOn γ s) {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hs : s ∈ nhds t) :
    ⟪deriv (deriv γ) t, deriv γ t⟫ = 0 :=
  inner_deriv_deriv_of_unitSpeed hγ (Filter.eventually_of_mem hs fun _ hu ↦ h.norm_deriv hu)

/-- When $\gamma$ is $C^2$ at $t$ and $s$ is a neighborhood of $t$, the normal acceleration of a
unit-speed Frenet curve on $s$ agrees with $\gamma''(t)$. -/
theorem curveNormalAccel_eq_deriv_deriv (h : IsFrenetCurveOn γ s) {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hs : s ∈ nhds t) :
    curveNormalAccel γ t = deriv (deriv γ) t :=
  curveNormalAccel_of_unitSpeed hγ (Filter.eventually_of_mem hs fun _ hu ↦ h.norm_deriv hu)

/-- When $\gamma$ is $C^2$ at $t$ and $s$ is a neighborhood of $t$, the norm of $\gamma''(t)$ for a
unit-speed Frenet curve on $s$ equals $\kappa_\gamma(t)$. -/
theorem norm_deriv_deriv_eq_frenetCurvature (h : IsFrenetCurveOn γ s) {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hs : s ∈ nhds t) :
    ‖deriv (deriv γ) t‖ = frenetCurvature γ t :=
  (frenetCurvature_of_unitSpeed hγ (Filter.eventually_of_mem hs fun _ hu ↦ h.norm_deriv hu)).symm

/-- When $\gamma$ is $C^2$ at $t$ and $s$ is a neighborhood of $t$, the acceleration of a
unit-speed Frenet curve on $s$ satisfies $\gamma''(t) = \kappa_\gamma(t) N_\gamma(t)$. -/
theorem deriv_deriv_eq_frenetCurvature_smul_principalNormal (h : IsFrenetCurveOn γ s) {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hs : s ∈ nhds t) :
    deriv (deriv γ) t = frenetCurvature γ t • principalNormal γ t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  rw [← h.curveNormalAccel_eq_deriv_deriv hγ hs, frenetCurvature_def, principalNormal_def,
    h.norm_deriv ht, one_pow, inv_one, one_mul, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (h.curveNormalAccel_ne_zero ht)), one_smul]

end IsFrenetCurveOn

/-- At any parameter $t$ where $\|\gamma'(t)\| = 1$, the cross product of velocity and
acceleration satisfies $\gamma'(t) \times \gamma''(t) = \kappa_\gamma(t) B_\gamma(t)$. -/
theorem cross3_deriv_deriv_of_unitSpeed {γ : ℝ → ℝ³} {t : ℝ} (hunit : ‖deriv γ t‖ = 1) :
    cross3 (deriv γ t) (deriv (deriv γ) t) = frenetCurvature γ t • curveBinormal γ t := by
  rw [cross3_def, curveBinormal_eq_crossProduct_deriv, frenetCurvature_eq_norm_crossProduct_div,
    hunit, one_pow, div_one, smul_smul]
  set W : ℝ³ := toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))
  by_cases hW : W = 0
  · simp [hW]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hW), one_smul]

/-! ### Rectifying curves and unique rectifying coordinates -/

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a *rectifying curve* on
$s \subseteq \mathbb{R}$ if for every $t \in s$, its position vector $\gamma(t)$ lies in the
rectifying plane $\mathrm{span}\{T_\gamma(t), B_\gamma(t)\}$. -/
def IsRectifyingCurveOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ lam mu : ℝ, γ t = lam • curveTangent γ t + mu • curveBinormal γ t

/-- Definitional unfolding of `InnerProductGeometry.IsRectifyingCurveOn`. -/
lemma isRectifyingCurveOn_def (γ : ℝ → ℝ³) (s : Set ℝ) :
    IsRectifyingCurveOn γ s =
      (∀ t ∈ s, ∃ lam mu : ℝ, γ t = lam • curveTangent γ t + mu • curveBinormal γ t) := by
  rfl

/-- Logical characterization of `InnerProductGeometry.IsRectifyingCurveOn`. -/
@[simp, grind =]
lemma isRectifyingCurveOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsRectifyingCurveOn γ s ↔
      ∀ t ∈ s, ∃ lam mu : ℝ, γ t = lam • curveTangent γ t + mu • curveBinormal γ t := by
  rfl

/-- Restriction of a rectifying curve to a subset remains a rectifying curve. -/
theorem IsRectifyingCurveOn.mono {γ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : IsRectifyingCurveOn γ s₂) (hsub : s₁ ⊆ s₂) :
    IsRectifyingCurveOn γ s₁ :=
  fun t ht ↦ h t (hsub ht)

/-- The tangential rectifying coordinate $\lambda_\gamma(t) = \langle \gamma(t), T_\gamma(t)
\rangle$ of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def rectifyingTangentCoord (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  ⟪γ t, curveTangent γ t⟫

/-- Definitional unfolding of `InnerProductGeometry.rectifyingTangentCoord`. -/
lemma rectifyingTangentCoord_def (γ : ℝ → ℝ³) (t : ℝ) :
    rectifyingTangentCoord γ t = ⟪γ t, curveTangent γ t⟫ := by
  rfl

/-- The tangential rectifying coordinate of a constant curve vanishes everywhere. -/
@[simp]
lemma rectifyingTangentCoord_const (x : ℝ³) (t : ℝ) :
    rectifyingTangentCoord (fun _ ↦ x) t = 0 := by
  simp [rectifyingTangentCoord_def]

/-- The binormal rectifying coordinate $\mu_\gamma(t) = \langle \gamma(t), B_\gamma(t) \rangle$
of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def rectifyingBinormalCoord (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  ⟪γ t, curveBinormal γ t⟫

/-- Definitional unfolding of `InnerProductGeometry.rectifyingBinormalCoord`. -/
lemma rectifyingBinormalCoord_def (γ : ℝ → ℝ³) (t : ℝ) :
    rectifyingBinormalCoord γ t = ⟪γ t, curveBinormal γ t⟫ := by
  rfl

/-- The binormal rectifying coordinate of a constant curve vanishes everywhere. -/
@[simp]
lemma rectifyingBinormalCoord_const (x : ℝ³) (t : ℝ) :
    rectifyingBinormalCoord (fun _ ↦ x) t = 0 := by
  simp [rectifyingBinormalCoord_def]

/-- Whenever $\gamma'(t) \neq 0$ and $(\gamma''(t))^\perp \neq 0$, the rectifying coordinates in
$\gamma(t) = \lambda T_\gamma(t) + \mu B_\gamma(t)$ are uniquely determined by
$\lambda = \langle \gamma(t), T_\gamma(t) \rangle$ and
$\mu = \langle \gamma(t), B_\gamma(t) \rangle$. -/
theorem eq_rectifyingTangentCoord_smul_add_rectifyingBinormalCoord {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) {lam mu : ℝ}
    (hrect : γ t = lam • curveTangent γ t + mu • curveBinormal γ t) :
    lam = rectifyingTangentCoord γ t ∧ mu = rectifyingBinormalCoord γ t := by
  constructor
  · rw [rectifyingTangentCoord_def, hrect, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_curveTangent hreg,
      inner_curveBinormal_curveTangent]
    ring
  · rw [rectifyingBinormalCoord_def, hrect, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_curveTangent_curveBinormal, real_inner_self_eq_norm_sq,
      norm_curveBinormal hreg hacc]
    ring

/-- A regular space curve with nonvanishing normal acceleration on $s$ is a rectifying curve on
$s$ if and only if $\langle \gamma(t), N_\gamma(t) \rangle = 0$ for all $t \in s$. -/
theorem isRectifyingCurveOn_iff_inner_principalNormal_eq_zero {γ : ℝ → ℝ³} {s : Set ℝ}
    (hreg : ∀ t ∈ s, deriv γ t ≠ 0) (hacc : ∀ t ∈ s, curveNormalAccel γ t ≠ 0) :
    IsRectifyingCurveOn γ s ↔ ∀ t ∈ s, ⟪γ t, principalNormal γ t⟫ = 0 := by
  refine ⟨fun hrect t ht ↦ ?_, fun hnorm t ht ↦ ?_⟩
  · obtain ⟨lam, mu, hlin⟩ := hrect t ht
    rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_curveTangent_principalNormal, inner_curveBinormal_principalNormal, mul_zero, mul_zero,
      add_zero]
  · refine ⟨rectifyingTangentCoord γ t, rectifyingBinormalCoord γ t, ?_⟩
    have hexp := (isRightHandedFrame3_frenetFrame (hreg t ht) (hacc t ht)).eq_inner_smul_add (γ t)
    have hN0 : ⟪principalNormal γ t, γ t⟫ = 0 := by
      rw [real_inner_comm, hnorm t ht]
    rw [hN0, zero_smul, add_zero] at hexp
    rw [rectifyingTangentCoord_def, rectifyingBinormalCoord_def,
      real_inner_comm (curveTangent γ t) (γ t), real_inner_comm (curveBinormal γ t) (γ t)]
    exact hexp

/-! ### Chen's distance-squared characterization and translation non-invariance -/

/-- **Chen's characterization of rectifying curves**: a $C^2$ unit-speed Frenet curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on an open interval $(a, b)$ is a rectifying curve on
$(a, b)$ if and only if there exist constants $c_1, c_0 \in \mathbb{R}$ such that
$\|\gamma(s)\|^2 = s^2 + c_1 s + c_0$ for all $s \in (a, b)$. -/
theorem isRectifyingCurveOn_Ioo_iff_norm_sq_eq {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hfrenet : IsFrenetCurveOn γ (Ioo a b)) :
    IsRectifyingCurveOn γ (Ioo a b) ↔
      ∃ c₁ c₀ : ℝ, ∀ s ∈ Ioo a b, ‖γ s‖ ^ 2 = s ^ 2 + c₁ * s + c₀ := by
  by_cases hab : a < b
  · have hopen : IsOpen (Ioo a b) := isOpen_Ioo
    let t₀ : ℝ := (a + b) / 2
    have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    let g : ℝ → ℝ := fun r ↦ ‖γ r‖ ^ 2 - r ^ 2
    let g₁ : ℝ → ℝ := fun r ↦ 2 * ⟪γ r, deriv γ r⟫ - 2 * r
    have hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g (g₁ s) s := fun s hs ↦ by
      have hγs := ((hγ.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      refine (hγs.norm_sq.sub (hasDerivAt_pow 2 s)).congr_deriv ?_
      dsimp only [g₁]
      ring
    have hg₁_deriv : ∀ s ∈ Ioo a b,
        HasDerivAt g₁ (2 * frenetCurvature γ s * ⟪γ s, principalNormal γ s⟫) s := fun s hs ↦ by
      have hγs : ContDiffAt ℝ 2 γ s := hγ.contDiffAt (hopen.mem_nhds hs)
      have hd1 := (hγs.differentiableAt (by norm_num)).hasDerivAt
      have hd2 := ((hγs.derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt
      have hin := ((hd1.inner ℝ hd2).const_mul 2).sub ((hasDerivAt_id' s).const_mul 2)
      refine hin.congr_deriv ?_
      rw [real_inner_self_eq_norm_sq, hfrenet.norm_deriv hs, one_pow,
        hfrenet.deriv_deriv_eq_frenetCurvature_smul_principalNormal hγs (hopen.mem_nhds hs),
        real_inner_smul_right]
      ring
    rw [isRectifyingCurveOn_iff_inner_principalNormal_eq_zero
      (fun s hs ↦ hfrenet.deriv_ne_zero hs) (fun s hs ↦ hfrenet.curveNormalAccel_ne_zero hs)]
    refine ⟨fun hnorm ↦ ?_, fun ⟨c₁, c₀, hquad⟩ s hs ↦ ?_⟩
    · have hg₁_has : ∀ s ∈ Ioo a b, HasDerivAt g₁ 0 s := fun s hs ↦ by
        simpa [hnorm s hs] using hg₁_deriv s hs
      have hg₁_const : ∀ s ∈ Ioo a b, g₁ s = g₁ t₀ := fun s hs ↦
        apply_eq_of_hasDerivAt_zero_Ioo hg₁_has hs ht₀
      let hfn : ℝ → ℝ := fun r ↦ g r - g₁ t₀ * r
      have hh_has : ∀ s ∈ Ioo a b, HasDerivAt hfn 0 s := fun s hs ↦ by
        refine ((hg_deriv s hs).sub ((hasDerivAt_id' s).const_mul (g₁ t₀))).congr_deriv ?_
        rw [hg₁_const s hs]
        ring
      refine ⟨g₁ t₀, hfn t₀, fun s hs ↦ ?_⟩
      have heq := apply_eq_of_hasDerivAt_zero_Ioo hh_has hs ht₀
      dsimp only [hfn, g] at heq
      linarith
    · have hg_ev : g =ᶠ[nhds s] fun r ↦ c₁ * r + c₀ := by
        filter_upwards [hopen.mem_nhds hs] with r hr
        dsimp only [g]
        linarith [hquad r hr]
      have hg₁_eq : ∀ u ∈ Ioo a b, g₁ u = c₁ := fun u hu ↦ by
        have hgu_ev : g =ᶠ[nhds u] fun r ↦ c₁ * r + c₀ := by
          filter_upwards [hopen.mem_nhds hu] with r hr
          dsimp only [g]
          linarith [hquad r hr]
        have hlin : HasDerivAt (fun r ↦ c₁ * r + c₀) c₁ u := by
          simpa using ((hasDerivAt_id' u).const_mul c₁).add_const c₀
        exact (hg_deriv u hu).unique (hlin.congr_of_eventuallyEq hgu_ev)
      have hg₁_ev : g₁ =ᶠ[nhds s] fun _ ↦ c₁ :=
        Filter.eventually_of_mem (hopen.mem_nhds hs) hg₁_eq
      have h0 := (hg₁_deriv s hs).unique ((hasDerivAt_const s c₁).congr_of_eventuallyEq hg₁_ev)
      have hκ_pos : 0 < frenetCurvature γ s := hfrenet.frenetCurvature_pos hs
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  · have hempty : Ioo a b = ∅ := Ioo_eq_empty hab
    rw [hempty]
    refine ⟨fun _ ↦ ⟨0, 0, fun _ hs ↦ False.elim hs⟩, fun _ _ hs ↦ False.elim hs⟩

/-- Translating a curve by a constant vector $v \in \mathbb{R}^3$ that is not orthogonal to
$N_\gamma(t_0)$ destroys the rectifying property on any parameter set containing $t_0$. -/
theorem not_isRectifyingCurveOn_add_const {γ : ℝ → ℝ³} {s : Set ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) (hreg : deriv γ t₀ ≠ 0) (hacc : curveNormalAccel γ t₀ ≠ 0)
    (hrect : ⟪γ t₀, principalNormal γ t₀⟫ = 0) {v : ℝ³}
    (hv : ⟪v, principalNormal γ t₀⟫ ≠ 0) :
    ¬ IsRectifyingCurveOn (fun t ↦ γ t + v) s := by
  have hd_eq : deriv (fun t ↦ γ t + v) = deriv γ := by
    funext t
    exact deriv_add_const (f := γ) v
  have hacc_eq : curveNormalAccel (fun t ↦ γ t + v) t₀ = curveNormalAccel γ t₀ := by
    simp [curveNormalAccel_def, hd_eq]
  have hN_eq : principalNormal (fun t ↦ γ t + v) t₀ = principalNormal γ t₀ := by
    rw [principalNormal_def, principalNormal_def, hacc_eq]
  intro htrans
  have hreg' : ∀ t ∈ ({t₀} : Set ℝ), deriv (fun u ↦ γ u + v) t ≠ 0 := by
    rintro t rfl
    rw [hd_eq]
    exact hreg
  have hacc' : ∀ t ∈ ({t₀} : Set ℝ), curveNormalAccel (fun u ↦ γ u + v) t ≠ 0 := by
    rintro t rfl
    rw [hacc_eq]
    exact hacc
  have hzero := (isRectifyingCurveOn_iff_inner_principalNormal_eq_zero hreg' hacc').mp
    (htrans.mono (singleton_subset_iff.mpr ht₀)) t₀ (mem_singleton t₀)
  rw [hN_eq, inner_add_left, hrect, zero_add] at hzero
  exact hv hzero

/-- Whenever $\gamma$ has well-defined Frenet frame at $t_0 \in s$ and
$\langle \gamma(t_0), N_\gamma(t_0) \rangle = 0$, translating $\gamma$ by $v = N_\gamma(t_0)$
yields a curve that is not rectifying on $s$. -/
theorem exists_not_isRectifyingCurveOn_add_const {γ : ℝ → ℝ³} {s : Set ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) (hreg : deriv γ t₀ ≠ 0) (hacc : curveNormalAccel γ t₀ ≠ 0)
    (hrect : ⟪γ t₀, principalNormal γ t₀⟫ = 0) :
    ∃ v : ℝ³, ¬ IsRectifyingCurveOn (fun t ↦ γ t + v) s := by
  refine ⟨principalNormal γ t₀, not_isRectifyingCurveOn_add_const ht₀ hreg hacc hrect ?_⟩
  rw [real_inner_self_eq_norm_sq, norm_principalNormal hacc, one_pow]
  exact one_ne_zero

/-! ### Domain-authentic separating witnesses -/

private noncomputable def cylAngle (R s : ℝ) : ℝ :=
  √2 * Real.arsinh (s / √2) / R

/-- A canonical unit-speed cylindrical rectifying curve on $\mathbb{R}$:
$\gamma_R(s) = \bigl(R \cos(\tfrac{\sqrt{2}}{R}\mathrm{arsinh}(s/\sqrt{2})),\,
R \sin(\tfrac{\sqrt{2}}{R}\mathrm{arsinh}(s/\sqrt{2})),\, \sqrt{s^2 + 2}\bigr)$. -/
noncomputable def cylindricalRectifyingCurve (R : ℝ) (s : ℝ) : ℝ³ :=
  toLp 2 ![R * Real.cos (√2 * Real.arsinh (s / √2) / R),
    R * Real.sin (√2 * Real.arsinh (s / √2) / R), √(s ^ 2 + 2)]

/-- Definitional unfolding of `InnerProductGeometry.cylindricalRectifyingCurve`. -/
lemma cylindricalRectifyingCurve_def (R : ℝ) (s : ℝ) :
    cylindricalRectifyingCurve R s =
      toLp 2 ![R * Real.cos (√2 * Real.arsinh (s / √2) / R),
        R * Real.sin (√2 * Real.arsinh (s / √2) / R), √(s ^ 2 + 2)] := by
  rfl

/-- First coordinate of `InnerProductGeometry.cylindricalRectifyingCurve`. -/
@[simp, grind =]
lemma cylindricalRectifyingCurve_apply_zero (R : ℝ) (s : ℝ) :
    (cylindricalRectifyingCurve R s).ofLp 0 =
      R * Real.cos (√2 * Real.arsinh (s / √2) / R) := by
  rfl

/-- Second coordinate of `InnerProductGeometry.cylindricalRectifyingCurve`. -/
@[simp, grind =]
lemma cylindricalRectifyingCurve_apply_one (R : ℝ) (s : ℝ) :
    (cylindricalRectifyingCurve R s).ofLp 1 =
      R * Real.sin (√2 * Real.arsinh (s / √2) / R) := by
  rfl

/-- Third coordinate of `InnerProductGeometry.cylindricalRectifyingCurve`. -/
@[simp, grind =]
lemma cylindricalRectifyingCurve_apply_two (R : ℝ) (s : ℝ) :
    (cylindricalRectifyingCurve R s).ofLp 2 = √(s ^ 2 + 2) := by
  rfl

/-- For every $R \in \mathbb{R}$, `InnerProductGeometry.cylindricalRectifyingCurve R` is $C^n$
for every order $n$. -/
theorem contDiff_cylindricalRectifyingCurve (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cylindricalRectifyingCurve R) := by
  have hθ : ContDiff ℝ n (fun s : ℝ ↦ √2 * Real.arsinh (s / √2) / R) :=
    (contDiff_const.mul (Real.contDiff_arsinh.comp (contDiff_id.div_const √2))).div_const R
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cos.comp hθ)
  · exact contDiff_const.mul (Real.contDiff_sin.comp hθ)
  · exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity

/-- Squared norm identity $\|\gamma_R(s)\|^2 = s^2 + (R^2 + 2)$ for
`InnerProductGeometry.cylindricalRectifyingCurve`. -/
theorem norm_sq_cylindricalRectifyingCurve {R : ℝ} (_hR : R ≠ 0) (s : ℝ) :
    ‖cylindricalRectifyingCurve R s‖ ^ 2 = s ^ 2 + (R ^ 2 + 2) := by
  rw [cylindricalRectifyingCurve_def, norm_sq_toLp_vec3, Real.sq_sqrt (by positivity)]
  linear_combination R ^ 2 *
    Real.cos_sq_add_sin_sq (√2 * Real.arsinh (s / √2) / R)

private lemma hasDerivAt_cylAngle (R s : ℝ) :
    HasDerivAt (cylAngle R) (√2 / (R * √(s ^ 2 + 2))) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u / √2) (1 / √2) s :=
    (hasDerivAt_id' s).div_const √2
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.arsinh (u / √2))
      ((√(1 + (s / √2) ^ 2))⁻¹ * (1 / √2)) s :=
    h1.arsinh
  have h3 : HasDerivAt (cylAngle R)
      (√2 * ((√(1 + (s / √2) ^ 2))⁻¹ * (1 / √2)) / R) s :=
    (h2.const_mul √2).div_const R
  refine h3.congr_deriv ?_
  have hprod : √(1 + (s / √2) ^ 2) * √2 = √(s ^ 2 + 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [one_div, mul_comm _ (√2)⁻¹, ← _root_.mul_inv_rev, mul_comm √2, hprod]
  ring

private lemma deriv_cylindricalRectifyingCurve {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    deriv (cylindricalRectifyingCurve R) s =
      toLp 2 ![-(√2 / √(s ^ 2 + 2)) * Real.sin (cylAngle R s),
        (√2 / √(s ^ 2 + 2)) * Real.cos (cylAngle R s), s / √(s ^ 2 + 2)] := by
  rw [funext (cylindricalRectifyingCurve_def R)]
  have hθ := hasDerivAt_cylAngle R s
  have h0 : HasDerivAt (fun u ↦ R * Real.cos (cylAngle R u))
      (-(√2 / √(s ^ 2 + 2)) * Real.sin (cylAngle R s)) s := by
    refine (((Real.hasDerivAt_cos (cylAngle R s)).comp s hθ).const_mul R).congr_deriv ?_
    field_simp [hR]
  have h1 : HasDerivAt (fun u ↦ R * Real.sin (cylAngle R u))
      ((√2 / √(s ^ 2 + 2)) * Real.cos (cylAngle R s)) s := by
    refine (((Real.hasDerivAt_sin (cylAngle R s)).comp s hθ).const_mul R).congr_deriv ?_
    field_simp [hR]
  have h2 : HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + 2)) (s / √(s ^ 2 + 2)) s := by
    refine (((hasDerivAt_pow 2 s).add_const 2).sqrt (by positivity)).congr_deriv ?_
    have hsq : √(s ^ 2 + 2) ≠ 0 := by positivity
    field_simp [hsq]
    ring
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

private lemma norm_deriv_cylindricalRectifyingCurve {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    ‖deriv (cylindricalRectifyingCurve R) s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, deriv_cylindricalRectifyingCurve hR, norm_sq_toLp_vec3]
  have hsq : √(s ^ 2 + 2) ^ 2 = s ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hsin : Real.sin (cylAngle R s) ^ 2 + Real.cos (cylAngle R s) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (cylAngle R s)
  calc
    (-(√2 / √(s ^ 2 + 2)) * Real.sin (cylAngle R s)) ^ 2 +
        ((√2 / √(s ^ 2 + 2)) * Real.cos (cylAngle R s)) ^ 2 +
        (s / √(s ^ 2 + 2)) ^ 2
      = (2 / √(s ^ 2 + 2) ^ 2) *
          (Real.sin (cylAngle R s) ^ 2 + Real.cos (cylAngle R s) ^ 2) +
        s ^ 2 / √(s ^ 2 + 2) ^ 2 := by
          rw [neg_mul, neg_sq, mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity)]
          ring
    _ = (2 + s ^ 2) / (s ^ 2 + 2) := by rw [hsin, hsq]; ring
    _ = 1 := by
          have hne : s ^ 2 + 2 ≠ 0 := by positivity
          field_simp [hne]
          ring

private lemma curveNormalAccel_cylindricalRectifyingCurve_ne_zero
    {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    curveNormalAccel (cylindricalRectifyingCurve R) s ≠ 0 := by
  have hγs : ContDiffAt ℝ 2 (cylindricalRectifyingCurve R) s :=
    (contDiff_cylindricalRectifyingCurve R).contDiffAt
  have hunit : ∀ᶠ u in nhds s, ‖deriv (cylindricalRectifyingCurve R) u‖ = 1 :=
    Filter.Eventually.of_forall (norm_deriv_cylindricalRectifyingCurve hR)
  rw [curveNormalAccel_of_unitSpeed hγs hunit]
  have hdiff : DifferentiableAt ℝ (deriv (cylindricalRectifyingCurve R)) s :=
    (hγs.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd2 : HasDerivAt (fun u ↦ (deriv (cylindricalRectifyingCurve R) u).ofLp 2)
      ((deriv (deriv (cylindricalRectifyingCurve R)) s).ofLp 2) s :=
    hasDerivAt_euclidean_iff.mp hdiff.hasDerivAt 2
  have heq2 : (fun u ↦ (deriv (cylindricalRectifyingCurve R) u).ofLp 2) =
      fun u : ℝ ↦ u / √(u ^ 2 + 2) := by
    ext u
    rw [deriv_cylindricalRectifyingCurve hR]
    rfl
  rw [heq2] at hd2
  have hsqrt_deriv : HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + 2)) (s / √(s ^ 2 + 2)) s := by
    refine (((hasDerivAt_pow 2 s).add_const 2).sqrt (by positivity)).congr_deriv ?_
    have hsq : √(s ^ 2 + 2) ≠ 0 := by positivity
    field_simp [hsq]
    ring
  have hquot : HasDerivAt (fun u : ℝ ↦ u / √(u ^ 2 + 2))
      (2 / ((s ^ 2 + 2) * √(s ^ 2 + 2))) s := by
    refine ((hasDerivAt_id' s).div hsqrt_deriv (by positivity)).congr_deriv ?_
    have hsqrt : √(s ^ 2 + 2) ≠ 0 := by positivity
    have hsq : √(s ^ 2 + 2) ^ 2 = s ^ 2 + 2 := Real.sq_sqrt (by positivity)
    field_simp [hsqrt]
    rw [hsq]
    ring
  have hval : (deriv (deriv (cylindricalRectifyingCurve R)) s).ofLp 2 =
      2 / ((s ^ 2 + 2) * √(s ^ 2 + 2)) :=
    hd2.unique hquot
  intro hzero
  have hzero2 : (deriv (deriv (cylindricalRectifyingCurve R)) s).ofLp 2 = 0 := by
    rw [hzero]
    rfl
  rw [hval] at hzero2
  have hpos : 0 < 2 / ((s ^ 2 + 2) * √(s ^ 2 + 2)) := by positivity
  exact hpos.ne' hzero2

/-- For every $R \neq 0$, `InnerProductGeometry.cylindricalRectifyingCurve R` is a unit-speed
Frenet curve on all of $\mathbb{R}$. -/
theorem isFrenetCurveOn_cylindricalRectifyingCurve {R : ℝ} (hR : R ≠ 0) :
    IsFrenetCurveOn (cylindricalRectifyingCurve R) univ :=
  fun s _ ↦ ⟨norm_deriv_cylindricalRectifyingCurve hR s,
    curveNormalAccel_cylindricalRectifyingCurve_ne_zero hR s⟩

/-- For every $R \neq 0$, `InnerProductGeometry.cylindricalRectifyingCurve R` is a rectifying
curve on all of $\mathbb{R}$. -/
theorem isRectifyingCurveOn_cylindricalRectifyingCurve {R : ℝ} (hR : R ≠ 0) :
    IsRectifyingCurveOn (cylindricalRectifyingCurve R) univ := by
  intro t _
  have ht : t ∈ Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hrect : IsRectifyingCurveOn (cylindricalRectifyingCurve R) (Ioo (t - 1) (t + 1)) := by
    rw [isRectifyingCurveOn_Ioo_iff_norm_sq_eq
      (contDiff_cylindricalRectifyingCurve R).contDiffOn
      ((isFrenetCurveOn_cylindricalRectifyingCurve hR).mono (subset_univ _))]
    refine ⟨0, R ^ 2 + 2, fun s _ ↦ ?_⟩
    rw [norm_sq_cylindricalRectifyingCurve hR s]
    ring
  exact hrect t ht

private lemma deriv_circularHelix_zero (r t : ℝ) :
    deriv (circularHelix r 0) t = toLp 2 ![-r * Real.sin t, r * Real.cos t, 0] := by
  rw [funext (circularHelix_def r 0)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul r).congr_deriv (by ring))
    (((hasDerivAt_id' t).const_mul 0).congr_deriv (by ring))).deriv

private lemma deriv_deriv_circularHelix_zero (r t : ℝ) :
    deriv (deriv (circularHelix r 0)) t = toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0] := by
  rw [funext (deriv_circularHelix_zero r)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_sin t).const_mul (-r)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (hasDerivAt_const t (0 : ℝ))).deriv

private lemma curveNormalAccel_circularHelix_zero (r t : ℝ) :
    curveNormalAccel (circularHelix r 0) t =
      toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0] := by
  rw [curveNormalAccel_def, deriv_deriv_circularHelix_zero, deriv_circularHelix_zero,
    inner_toLp_vec3]
  have hinner : (-r * Real.cos t) * (-r * Real.sin t) +
      (-r * Real.sin t) * (r * Real.cos t) + 0 * 0 = 0 := by ring
  rw [hinner, zero_smul, smul_zero, sub_zero]

private lemma norm_curveNormalAccel_circularHelix_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖curveNormalAccel (circularHelix r 0) t‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ?_
  rw [curveNormalAccel_circularHelix_zero, norm_sq_toLp_vec3]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t

private lemma norm_deriv_circularHelix_one (t : ℝ) :
    ‖deriv (circularHelix 1 0) t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, deriv_circularHelix_zero, norm_sq_toLp_vec3]
  linear_combination Real.sin_sq_add_cos_sq t

/-- For $r > 0$, the planar circle `InnerProductGeometry.circularHelix r 0` is not a rectifying
curve on any subset $s \subseteq \mathbb{R}$ containing a point $t_0$. -/
theorem not_isRectifyingCurveOn_circularHelix_zero {r : ℝ} (hr : 0 < r)
    {s : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ¬ IsRectifyingCurveOn (circularHelix r 0) s := by
  have hreg : deriv (circularHelix r 0) t₀ ≠ 0 := deriv_circularHelix_ne_zero hr 0 t₀
  have hacc : curveNormalAccel (circularHelix r 0) t₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_curveNormalAccel_circularHelix_zero hr]
    exact hr.ne'
  intro hrect
  have h0 := (isRectifyingCurveOn_iff_inner_principalNormal_eq_zero
    (fun t _ ↦ deriv_circularHelix_ne_zero hr 0 t)
    (fun t _ ↦ by
      rw [← norm_ne_zero_iff, norm_curveNormalAccel_circularHelix_zero hr]
      exact hr.ne')).mp hrect t₀ ht₀
  rw [principalNormal_def, norm_curveNormalAccel_circularHelix_zero hr,
    curveNormalAccel_circularHelix_zero, circularHelix_def, real_inner_smul_right,
    inner_toLp_vec3] at h0
  have hinner : (r * Real.cos t₀) * (-r * Real.cos t₀) +
      (r * Real.sin t₀) * (-r * Real.sin t₀) + (0 * t₀) * 0 = -r ^ 2 := by
    linear_combination -r ^ 2 * Real.cos_sq_add_sin_sq t₀
  rw [hinner] at h0
  have hval : r⁻¹ * -r ^ 2 = -r := by
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [hr0]
  rw [hval] at h0
  linarith

/-- Positive witness: there exists a $C^3$ unit-speed Frenet curve on $\mathbb{R}$ that is a
rectifying curve on all of $\mathbb{R}$. -/
theorem exists_isRectifyingCurveOn_frenet :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ 3 γ ∧ IsFrenetCurveOn γ univ ∧ IsRectifyingCurveOn γ univ :=
  ⟨cylindricalRectifyingCurve 1, contDiff_cylindricalRectifyingCurve 1,
    isFrenetCurveOn_cylindricalRectifyingCurve one_ne_zero,
    isRectifyingCurveOn_cylindricalRectifyingCurve one_ne_zero⟩

/-- Negative witness: there exists a $C^3$ unit-speed Frenet curve on $\mathbb{R}$ that is not a
rectifying curve on $\mathbb{R}$. -/
theorem exists_not_isRectifyingCurveOn_frenet :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ 3 γ ∧ IsFrenetCurveOn γ univ ∧ ¬ IsRectifyingCurveOn γ univ := by
  refine ⟨circularHelix 1 0, contDiff_circularHelix 1 0, fun t _ ↦
    ⟨norm_deriv_circularHelix_one t, ?_⟩,
    not_isRectifyingCurveOn_circularHelix_zero zero_lt_one (mem_univ 0)⟩
  rw [← norm_ne_zero_iff, norm_curveNormalAccel_circularHelix_zero zero_lt_one]
  exact one_ne_zero

end RectifyingCurves

end InnerProductGeometry
