/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The Fundamental Theorem of Space Curves
Building on `PaperLib.Geometry.DifferentialGeometry.FrenetSerret` and
`PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix`, this module establishes the
**Fundamental Theorem of Space Curves** (congruence rigidity and Bonnet's existence theorem) in
oriented Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Direct and indirect Euclidean isometries and curve congruence**: we classify linear isometries
   $Q : \mathbb{R}^3 \to_{\mathrm{li}} \mathbb{R}^3$ into orientation-preserving
   (`InnerProductGeometry.IsDirectIsometry3`, $Q(u \times v) = Q u \times Q v$) and
   orientation-reversing (`InnerProductGeometry.IsIndirectIsometry3`,
   $Q(u \times v) = -(Q u \times Q v)$) transformations (identifying direct isometric equivalences
   with $\det \rho = 1$), prove unique transitive action of direct isometries on right-handed
   orthonormal frames (`existsUnique_directIsometry_map_frame`), construct the explicit reflection
   `InnerProductGeometry.reflectionZ`, establish the transformation laws of the Frenet frame and
   torsion under direct/indirect rigid motions and time reversal $s \mapsto t_0 - s$ (preserving
   both $\kappa_\gamma$ and $\tau_\gamma$), and define curve congruence
   `InnerProductGeometry.AreDirectCongruentOn` and `InnerProductGeometry.AreCongruentOn`.
2. **Congruence uniqueness (rigidity)**: two $C^3$ unit-speed space curves on $(a, b)$ with
   $\kappa_{\gamma_1} > 0$ are directly congruent on $(a, b)$ if and only if
   $\kappa_{\gamma_1} = \kappa_{\gamma_2}$ and $\tau_{\gamma_1} = \tau_{\gamma_2}$ on $(a, b)$
   (`areDirectCongruentOn_Ioo_iff`), and congruent by an ambient Euclidean rigid motion if and only
   if $\kappa_{\gamma_1} = \kappa_{\gamma_2}$ and either $\tau_{\gamma_1} = \tau_{\gamma_2}$ or
   $\tau_{\gamma_2} = -\tau_{\gamma_1}$ (`areCongruentOn_Ioo_iff`).
3. **Existence (Bonnet's theorem)**: via step-chained Picard–Lindelöf integration and uniqueness
   gluing for the linear skew-symmetric Frenet–Serret moving-frame ODE, any prescribed continuous
   functions $\kappa, \tau$ on an open convex interval $U \subseteq \mathbb{R}$ admit a global
   right-handed moving frame (`exists_frenetFrame_ode_on_open_convex`); when $\kappa > 0$ is $C^1$
   and $\tau$ is continuous (`exists_unitSpeed_curve_of_contDiffOn_one_continuousOn`), or $\kappa,
   \tau$ are $C^n$ / $C^\infty$ (`exists_unitSpeed_curve_on_Ioo`,
   `exists_smooth_unitSpeed_curve_on_Ioo`, `exists_smooth_unitSpeed_curve_univ`), there exists a
   unit-speed curve realizing the prescribed curvature, torsion, initial point, and initial frame.

## Main declarations
- `InnerProductGeometry.IsDirectIsometry3`, `InnerProductGeometry.IsIndirectIsometry3`,
  `InnerProductGeometry.isDirectIsometry3_iff_det_eq_one`, `InnerProductGeometry.reflectionZ`,
  `InnerProductGeometry.existsUnique_directIsometry_map_frame`,
  `InnerProductGeometry.exists_directIsometry_map_frame`: orientation-preserving and
  orientation-reversing linear isometries of $\mathbb{R}^3$, reflection across $z = 0$, and frame
  transitivity.
- `InnerProductGeometry.IsDirectIsometry3.frenetTorsion_rigidMotion`,
  `InnerProductGeometry.IsIndirectIsometry3.frenetTorsion_rigidMotion`,
  `InnerProductGeometry.frenetCurvature_timeReversal`,
  `InnerProductGeometry.frenetTorsion_timeReversal`: torsion and curvature transformation laws under
  direct/indirect rigid motions and time reversal.
- `InnerProductGeometry.AreDirectCongruentOn`, `InnerProductGeometry.AreCongruentOn`: direct and
  general Euclidean congruence of parametrized space curves on a parameter set.
- `InnerProductGeometry.areDirectCongruentOn_Ioo_of_frenetCurvature_eq_of_frenetTorsion_eq`,
  `InnerProductGeometry.areDirectCongruentOn_Ioo_iff`,
  `InnerProductGeometry.areIndirectCongruentOn_Ioo_of_frenetTorsion_eq_neg`,
  `InnerProductGeometry.areCongruentOn_Ioo_iff`: Fundamental Theorem uniqueness and full
  rigid-motion classification on open intervals.
- `InnerProductGeometry.exists_frenetFrame_ode_on_open_convex`,
  `InnerProductGeometry.exists_unitSpeed_curve_of_contDiffOn_one_continuousOn`,
  `InnerProductGeometry.exists_unitSpeed_curve_on_Ioo`,
  `InnerProductGeometry.exists_smooth_unitSpeed_curve_on_Ioo`,
  `InnerProductGeometry.exists_smooth_unitSpeed_curve_univ`: Bonnet's existence theorem for
  Frenet–Serret frames and $C^3$, $C^{n+2}$, and $C^\infty$ unit-speed space curves.

## References

- B. O'Neill, *Elementary Differential Geometry*, Academic Press, 1966 (`10.1016/c2013-0-12417-8`).
- T. Banchoff and S. Lovett, *Differential Geometry of Curves and Surfaces*, CRC Press, 2016
  (`10.1201/b18913`).
- S. Kobayashi, *Differential Geometry of Curves and Surfaces*, Springer, 2019
  (`10.1007/978-981-15-1739-6`).
* Dmitry Fuchs, Ivan Izmestiev, Matteo Raffaelli, Gudrun Szewieczek, Serge Tabachnikov,
  *Differential geometry of space curves: Forgotten chapters*, arXiv:2212.09716 (2022) (source
  licensed under CC BY 4.0). -/

public section

open Filter Metric Set WithLp
open scoped ContDiff EuclideanSpace Matrix NNReal RealInnerProductSpace Topology

namespace InnerProductGeometry

section DirectAndIndirectIsometries

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A linear isometry $Q : \mathbb{R}^3 \to_{\mathrm{li}} \mathbb{R}^3$ is **direct**
(orientation-preserving) if $Q(u \times v) = Q u \times Q v$ for all $u, v \in \mathbb{R}^3$. -/
def IsDirectIsometry3 (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) : Prop :=
  ∀ u v : ℝ³, Q (cross3 u v) = cross3 (Q u) (Q v)

/-- Definitional unfolding of `InnerProductGeometry.IsDirectIsometry3`. -/
lemma isDirectIsometry3_def (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) :
    IsDirectIsometry3 Q = (∀ u v : ℝ³, Q (cross3 u v) = cross3 (Q u) (Q v)) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsDirectIsometry3`. -/
@[simp, grind =]
lemma isDirectIsometry3_iff {Q : ℝ³ →ₗᵢ[ℝ] ℝ³} :
    IsDirectIsometry3 Q ↔ ∀ u v : ℝ³, Q (cross3 u v) = cross3 (Q u) (Q v) := by rfl

/-- A linear isometry $Q : \mathbb{R}^3 \to_{\mathrm{li}} \mathbb{R}^3$ is **indirect**
(orientation-reversing) if $Q(u \times v) = -(Q u \times Q v)$ for all $u, v \in \mathbb{R}^3$. -/
def IsIndirectIsometry3 (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) : Prop :=
  ∀ u v : ℝ³, Q (cross3 u v) = -cross3 (Q u) (Q v)

/-- Definitional unfolding of `InnerProductGeometry.IsIndirectIsometry3`. -/
lemma isIndirectIsometry3_def (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) :
    IsIndirectIsometry3 Q = (∀ u v : ℝ³, Q (cross3 u v) = -cross3 (Q u) (Q v)) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsIndirectIsometry3`. -/
@[simp, grind =]
lemma isIndirectIsometry3_iff {Q : ℝ³ →ₗᵢ[ℝ] ℝ³} :
    IsIndirectIsometry3 Q ↔ ∀ u v : ℝ³, Q (cross3 u v) = -cross3 (Q u) (Q v) := by rfl

/-- The identity linear isometry of $\mathbb{R}^3$ is direct. -/
theorem isDirectIsometry3_id : IsDirectIsometry3 LinearIsometry.id := fun _ _ ↦ rfl

/-- The composition of two direct linear isometries of $\mathbb{R}^3$ is direct. -/
theorem IsDirectIsometry3.comp {Q₁ Q₂ : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (h₁ : IsDirectIsometry3 Q₁) (h₂ : IsDirectIsometry3 Q₂) :
    IsDirectIsometry3 (Q₁.comp Q₂) := fun u v ↦ by
  change Q₁ (Q₂ (cross3 u v)) = cross3 (Q₁ (Q₂ u)) (Q₁ (Q₂ v))
  rw [h₂ u v, h₁ (Q₂ u) (Q₂ v)]

/-- The inverse of a direct linear isometric equivalence of $\mathbb{R}^3$ is direct. -/
theorem IsDirectIsometry3.symm {e : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (he : IsDirectIsometry3 e.toLinearIsometry) :
    IsDirectIsometry3 e.symm.toLinearIsometry := fun u v ↦ by
  apply e.injective
  have h := he (e.symm u) (e.symm v)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at h ⊢
  exact h.symm

/-- A direct linear isometry preserves the scalar triple product $[u, v, w]$. -/
theorem IsDirectIsometry3.tripleProduct3_map {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hQ : IsDirectIsometry3 Q) (u v w : ℝ³) :
    tripleProduct3 (Q u) (Q v) (Q w) = tripleProduct3 u v w := by
  rw [tripleProduct3_def, ← hQ v w, Q.inner_map_map, ← tripleProduct3_def]

/-- The composition of an indirect linear isometry with a direct linear isometry is indirect. -/
theorem IsIndirectIsometry3.comp_direct {Q₁ Q₂ : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (h₁ : IsIndirectIsometry3 Q₁) (h₂ : IsDirectIsometry3 Q₂) :
    IsIndirectIsometry3 (Q₁.comp Q₂) := fun u v ↦ by
  change Q₁ (Q₂ (cross3 u v)) = -cross3 (Q₁ (Q₂ u)) (Q₁ (Q₂ v))
  rw [h₂ u v, h₁ (Q₂ u) (Q₂ v)]

/-- The composition of a direct linear isometry with an indirect linear isometry is indirect. -/
theorem IsDirectIsometry3.comp_indirect {Q₁ Q₂ : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (h₁ : IsDirectIsometry3 Q₁) (h₂ : IsIndirectIsometry3 Q₂) :
    IsIndirectIsometry3 (Q₁.comp Q₂) := fun u v ↦ by
  change Q₁ (Q₂ (cross3 u v)) = -cross3 (Q₁ (Q₂ u)) (Q₁ (Q₂ v))
  rw [h₂ u v, map_neg, h₁ (Q₂ u) (Q₂ v)]

/-- The composition of two indirect linear isometries of $\mathbb{R}^3$ is direct. -/
theorem IsIndirectIsometry3.comp_indirect {Q₁ Q₂ : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (h₁ : IsIndirectIsometry3 Q₁) (h₂ : IsIndirectIsometry3 Q₂) :
    IsDirectIsometry3 (Q₁.comp Q₂) := fun u v ↦ by
  change Q₁ (Q₂ (cross3 u v)) = cross3 (Q₁ (Q₂ u)) (Q₁ (Q₂ v))
  rw [h₂ u v, map_neg, h₁ (Q₂ u) (Q₂ v), neg_neg]

/-- The inverse of an indirect linear isometric equivalence of $\mathbb{R}^3$ is indirect. -/
theorem IsIndirectIsometry3.symm {e : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (he : IsIndirectIsometry3 e.toLinearIsometry) :
    IsIndirectIsometry3 e.symm.toLinearIsometry := fun u v ↦ by
  apply e.injective
  have h := he (e.symm u) (e.symm v)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at h ⊢
  rw [map_neg, h, neg_neg]

/-- An indirect linear isometry negates the scalar triple product $[u, v, w]$. -/
theorem IsIndirectIsometry3.tripleProduct3_map {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hQ : IsIndirectIsometry3 Q) (u v w : ℝ³) :
    tripleProduct3 (Q u) (Q v) (Q w) = -tripleProduct3 u v w := by
  rw [tripleProduct3_def, ← neg_inj, ← inner_neg_right, ← hQ v w, Q.inner_map_map,
    ← tripleProduct3_def, neg_neg]

/-- No linear isometry of $\mathbb{R}^3$ is simultaneously direct and indirect. -/
theorem IsDirectIsometry3.not_isIndirectIsometry3 {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hQ : IsDirectIsometry3 Q) : ¬ IsIndirectIsometry3 Q := by
  intro hind
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 := hQ.tripleProduct3_map (b 0) (b 1) (b 2)
  have h2 := hind.tripleProduct3_map (b 0) (b 1) (b 2)
  rw [isRightHandedFrame3_basisFun.tripleProduct3_eq_one] at h1 h2
  linarith

/-- A direct linear isometry maps any right-handed orthonormal frame to a right-handed orthonormal
frame. -/
theorem IsRightHandedFrame3.map_directIsometry {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b)
    {Q : ℝ³ →ₗᵢ[ℝ] ℝ³} (hQ : IsDirectIsometry3 Q) :
    IsRightHandedFrame3 (Q t) (Q n) (Q b) := by
  rw [isRightHandedFrame3_iff]
  exact ⟨by rw [Q.norm_map, hf.norm_t], by rw [Q.norm_map, hf.norm_n],
    by rw [Q.inner_map_map, hf.inner_t_n], by rw [← hQ t n, hf.cross3_t_n]⟩

/-- An indirect linear isometry maps a right-handed frame $(t, n, b)$ to the right-handed frame
$(Q t, Q n, -Q b)$. -/
theorem IsRightHandedFrame3.map_indirectIsometry {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b)
    {Q : ℝ³ →ₗᵢ[ℝ] ℝ³} (hQ : IsIndirectIsometry3 Q) :
    IsRightHandedFrame3 (Q t) (Q n) (-Q b) := by
  rw [isRightHandedFrame3_iff]
  exact ⟨by rw [Q.norm_map, hf.norm_t], by rw [Q.norm_map, hf.norm_n],
    by rw [Q.inner_map_map, hf.inner_t_n], by rw [← hf.cross3_t_n, hQ t n, neg_neg]⟩

/-- Reflection across the horizontal plane $z = 0$ in `EuclideanSpace ℝ (Fin 3)`, sending
$(x, y, z) \mapsto (x, y, -z)$. -/
noncomputable def reflectionZ : ℝ³ →ₗᵢ[ℝ] ℝ³ where
  toFun u := toLp 2 ![u.ofLp 0, u.ofLp 1, -u.ofLp 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_three, dotProduct]

/-- Definitional unfolding of `InnerProductGeometry.reflectionZ`. -/
lemma reflectionZ_def (u : ℝ³) :
    reflectionZ u = toLp 2 ![u.ofLp 0, u.ofLp 1, -u.ofLp 2] := by rfl

/-- First coordinate of `InnerProductGeometry.reflectionZ`. -/
@[simp, grind =]
lemma reflectionZ_apply_zero (u : ℝ³) : (reflectionZ u).ofLp 0 = u.ofLp 0 := by rfl

/-- Second coordinate of `InnerProductGeometry.reflectionZ`. -/
@[simp, grind =]
lemma reflectionZ_apply_one (u : ℝ³) : (reflectionZ u).ofLp 1 = u.ofLp 1 := by rfl

/-- Third coordinate of `InnerProductGeometry.reflectionZ`. -/
@[simp, grind =]
lemma reflectionZ_apply_two (u : ℝ³) : (reflectionZ u).ofLp 2 = -u.ofLp 2 := by rfl

/-- `InnerProductGeometry.reflectionZ` is an involution. -/
@[simp]
theorem reflectionZ_reflectionZ (u : ℝ³) : reflectionZ (reflectionZ u) = u := by
  ext i; fin_cases i <;> simp

/-- `InnerProductGeometry.reflectionZ` is an orientation-reversing (indirect) linear isometry of
$\mathbb{R}^3$. -/
theorem isIndirectIsometry3_reflectionZ : IsIndirectIsometry3 reflectionZ := by
  intro u v; ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;> ring

/-- `InnerProductGeometry.reflectionZ` is not a direct linear isometry of $\mathbb{R}^3$. -/
theorem not_isDirectIsometry3_reflectionZ : ¬ IsDirectIsometry3 reflectionZ :=
  fun h ↦ h.not_isIndirectIsometry3 isIndirectIsometry3_reflectionZ

private lemma isDirectIsometry3_of_map_frame {t n b : ℝ³} {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hf₁ : IsRightHandedFrame3 t n b) (hf₂ : IsRightHandedFrame3 (Q t) (Q n) (Q b)) :
    IsDirectIsometry3 Q := by
  have hexp_right : ∀ e : ℝ³, Q (cross3 e t) = cross3 (Q e) (Q t) →
      Q (cross3 e n) = cross3 (Q e) (Q n) → Q (cross3 e b) = cross3 (Q e) (Q b) →
      ∀ v : ℝ³, Q (cross3 e v) = cross3 (Q e) (Q v) := fun e het hen heb v ↦ by
    conv_lhs => rw [hf₁.eq_inner_smul_add v]
    conv_rhs => rw [hf₁.eq_inner_smul_add v]
    simp only [cross3_add_right, cross3_smul_right, map_add, map_smul, het, hen, heb]
  intro u v
  have ht_v := hexp_right t (by simp) (by rw [hf₁.cross3_t_n, hf₂.cross3_t_n])
    (by rw [hf₁.cross3_t_b, map_neg, hf₂.cross3_t_b]) v
  have hn_v := hexp_right n (by rw [hf₁.cross3_n_t, map_neg, hf₂.cross3_n_t]) (by simp)
    (by rw [hf₁.cross3_n_b, hf₂.cross3_n_b]) v
  have hb_v := hexp_right b (by rw [hf₁.cross3_b_t, hf₂.cross3_b_t])
    (by rw [hf₁.cross3_b_n, map_neg, hf₂.cross3_b_n]) (by simp) v
  conv_lhs => rw [hf₁.eq_inner_smul_add u]
  conv_rhs => rw [hf₁.eq_inner_smul_add u]
  simp only [cross3_add_left, cross3_smul_left, map_add, map_smul, ht_v, hn_v, hb_v]

/-- Every linear isometry of $\mathbb{R}^3$ is either direct (orientation-preserving) or indirect
(orientation-reversing). -/
theorem isDirectIsometry3_or_isIndirectIsometry3 (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) :
    IsDirectIsometry3 Q ∨ IsIndirectIsometry3 Q := by
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hf₀ : IsRightHandedFrame3 e₀ e₁ e₂ := isRightHandedFrame3_basisFun
  let c : ℝ³ := cross3 (Q e₀) (Q e₁)
  have hf_c : IsRightHandedFrame3 (Q e₀) (Q e₁) c :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨by rw [Q.norm_map, hf₀.norm_t],
      by rw [Q.norm_map, hf₀.norm_n], by rw [Q.inner_map_map, hf₀.inner_t_n], rfl⟩
  have hexp := hf_c.eq_inner_smul_add (Q e₂)
  rw [Q.inner_map_map, hf₀.inner_t_b, zero_smul, zero_add,
    Q.inner_map_map, hf₀.inner_n_b, zero_smul, zero_add] at hexp
  have hnorm : |⟪c, Q e₂⟫| = 1 := by
    have h1 : ‖Q e₂‖ = 1 := by rw [Q.norm_map, hf₀.norm_b]
    rwa [hexp, norm_smul, hf_c.norm_b, mul_one, Real.norm_eq_abs] at h1
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with hc1 | hc_neg1
  · left
    have hQe₂ : Q e₂ = c := by rw [hexp, hc1, one_smul]
    exact isDirectIsometry3_of_map_frame hf₀ (hQe₂ ▸ hf_c)
  · right
    have hR0 : reflectionZ e₀ = e₀ := by
      ext i; fin_cases i <;> simp [e₀, EuclideanSpace.basisFun_apply]
    have hR1 : reflectionZ e₁ = e₁ := by
      ext i; fin_cases i <;> simp [e₁, EuclideanSpace.basisFun_apply]
    have hR2 : reflectionZ e₂ = -e₂ := by
      ext i; fin_cases i <;> simp [e₂, EuclideanSpace.basisFun_apply]
    have hQR : IsDirectIsometry3 (Q.comp reflectionZ) := by
      apply isDirectIsometry3_of_map_frame hf₀
      have hQe₂ : Q (-e₂) = c := by rw [map_neg, hexp, hc_neg1, neg_one_smul, neg_neg]
      change IsRightHandedFrame3 (Q (reflectionZ e₀)) (Q (reflectionZ e₁)) (Q (reflectionZ e₂))
      rwa [hR0, hR1, hR2, hQe₂]
    have hQeq : Q = (Q.comp reflectionZ).comp reflectionZ := by
      ext u i
      change (Q u).ofLp i = (Q (reflectionZ (reflectionZ u))).ofLp i
      rw [reflectionZ_reflectionZ]
    rw [hQeq]
    exact hQR.comp_indirect isIndirectIsometry3_reflectionZ

/-- A linear isometric equivalence $\rho : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$ is
direct if and only if its determinant equals $1$. -/
theorem isDirectIsometry3_iff_det_eq_one (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    IsDirectIsometry3 ρ.toLinearIsometry ↔ ρ.toLinearMap.det = 1 := by
  have : Fact (Module.finrank ℝ ℝ³ = 3) := ⟨by simp⟩
  let e₀ : Module.Basis (Fin 3) ℝ ℝ³ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet_tri : ∀ u v w : ℝ³, e₀.det ![u, v, w] = tripleProduct3 u v w := fun u v w ↦ by
    rw [← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
      ← tripleProduct3_eq_volumeForm]
  have hmap_det : tripleProduct3 (ρ (e₀ 0)) (ρ (e₀ 1)) (ρ (e₀ 2)) = ρ.toLinearMap.det := by
    have h1 := e₀.det_comp ρ.toLinearMap ![e₀ 0, e₀ 1, e₀ 2]
    have hvec : (ρ.toLinearMap ∘ ![e₀ 0, e₀ 1, e₀ 2]) = ![ρ (e₀ 0), ρ (e₀ 1), ρ (e₀ 2)] := by
      ext i; fin_cases i <;> rfl
    rw [← hdet_tri, ← hvec, h1, hdet_tri,
      show tripleProduct3 (e₀ 0) (e₀ 1) (e₀ 2) = 1 from
        isRightHandedFrame3_basisFun.tripleProduct3_eq_one,
      mul_one]
  refine ⟨fun hdir ↦ ?_, fun hdet ↦ ?_⟩
  · have htri := hdir.tripleProduct3_map (e₀ 0) (e₀ 1) (e₀ 2)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at htri
    rw [← hmap_det, htri]
    exact isRightHandedFrame3_basisFun.tripleProduct3_eq_one
  · have hf0 : IsRightHandedFrame3 (e₀ 0) (e₀ 1) (e₀ 2) := isRightHandedFrame3_basisFun
    have hc : IsRightHandedFrame3 (ρ (e₀ 0)) (ρ (e₀ 1)) (cross3 (ρ (e₀ 0)) (ρ (e₀ 1))) :=
      (isRightHandedFrame3_iff _ _ _).mpr ⟨by rw [ρ.norm_map, hf0.norm_t],
        by rw [ρ.norm_map, hf0.norm_n], by rw [ρ.inner_map_map, hf0.inner_t_n], rfl⟩
    have hnorm : ‖ρ (e₀ 2) - cross3 (ρ (e₀ 0)) (ρ (e₀ 1))‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ρ.norm_map, hf0.norm_b, hc.norm_b, ← tripleProduct3_def,
        tripleProduct3_cyclic, hmap_det, hdet]
      norm_num
    have hcross : ρ (e₀ 2) = cross3 (ρ (e₀ 0)) (ρ (e₀ 1)) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    apply isDirectIsometry3_of_map_frame hf0
    change IsRightHandedFrame3 (ρ (e₀ 0)) (ρ (e₀ 1)) (ρ (e₀ 2))
    exact (isRightHandedFrame3_iff _ _ _).mpr ⟨by rw [ρ.norm_map, hf0.norm_t],
      by rw [ρ.norm_map, hf0.norm_n], by rw [ρ.inner_map_map, hf0.inner_t_n], hcross⟩

private noncomputable def frameOrthonormalBasis {t n b : ℝ³}
    (hf : IsRightHandedFrame3 t n b) : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
  (basisOfOrthonormalOfCardEqFinrank hf.orthonormal (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hf.orthonormal)

/-- Existence and uniqueness of a direct linear isometry $Q : \mathbb{R}^3 \to_{\mathrm{li}}
\mathbb{R}^3$ mapping one right-handed orthonormal frame $(t_1, n_1, b_1)$ to another
$(t_2, n_2, b_2)$. -/
theorem existsUnique_directIsometry_map_frame {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    ∃! Q : ℝ³ →ₗᵢ[ℝ] ℝ³, IsDirectIsometry3 Q ∧ Q t₁ = t₂ ∧ Q n₁ = n₂ ∧ Q b₁ = b₂ := by
  let B₁ := frameOrthonormalBasis hf₁
  let B₂ := frameOrthonormalBasis hf₂
  let e : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := B₁.equiv B₂ (Equiv.refl (Fin 3))
  have hB₁ : ∀ i, B₁ i = ![t₁, n₁, b₁] i := fun i ↦ by
    simp [B₁, frameOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hB₂ : ∀ i, B₂ i = ![t₂, n₂, b₂] i := fun i ↦ by
    simp [B₂, frameOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have het : e t₁ = t₂ := by simpa [hB₁ 0, hB₂ 0] using B₁.equiv_apply_basis B₂ (Equiv.refl _) 0
  have hen : e n₁ = n₂ := by simpa [hB₁ 1, hB₂ 1] using B₁.equiv_apply_basis B₂ (Equiv.refl _) 1
  have heb : e b₁ = b₂ := by simpa [hB₁ 2, hB₂ 2] using B₁.equiv_apply_basis B₂ (Equiv.refl _) 2
  refine ⟨e.toLinearIsometry, ⟨isDirectIsometry3_of_map_frame hf₁ ?_, het, hen, heb⟩, ?_⟩
  · simpa only [LinearIsometryEquiv.coe_toLinearIsometry, het, hen, heb] using hf₂
  · rintro Q ⟨_, hQt, hQn, hQb⟩
    have hlin : Q.toLinearMap = e.toLinearMap := B₁.toBasis.ext fun i ↦ by
      change Q (B₁ i) = e (B₁ i)
      rw [hB₁ i]; fin_cases i <;> simp [hQt, hQn, hQb, het, hen, heb]
    exact LinearIsometry.ext fun x ↦ LinearMap.congr_fun hlin x

/-- Given any two right-handed orthonormal frames $(t_1, n_1, b_1)$ and $(t_2, n_2, b_2)$ in
$\mathbb{R}^3$, there exists a direct linear isometry $Q : \mathbb{R}^3 \to_{\mathrm{li}}
\mathbb{R}^3$ mapping $(t_1, n_1, b_1)$ to $(t_2, n_2, b_2)$. -/
theorem exists_directIsometry_map_frame {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    ∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, IsDirectIsometry3 Q ∧ Q t₁ = t₂ ∧ Q n₁ = n₂ ∧ Q b₁ = b₂ := by
  obtain ⟨Q, hQ, _⟩ := existsUnique_directIsometry_map_frame hf₁ hf₂
  exact ⟨Q, hQ⟩

end DirectAndIndirectIsometries

section FrameAndInvariantTransformations

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma deriv_neg_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ) : deriv (fun s ↦ -g s) t = -deriv g t :=
  deriv.neg

private lemma deriv_linearIsometry_add_const (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (v : ℝ³) (f : ℝ → ℝ³) (s : ℝ) :
    deriv (fun r ↦ Q (f r) + v) s = Q (deriv f s) := by
  rw [deriv_add_const]
  by_cases hf : DifferentiableAt ℝ f s
  · exact (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv
  · have hQf : ¬ DifferentiableAt ℝ (fun r ↦ Q (f r)) s := fun hg ↦ by
      let e := Q.toLinearIsometryEquiv rfl
      have heq : f = fun r ↦ e.symm (Q (f r)) := funext fun r ↦ (e.symm_apply_apply (f r)).symm
      rw [heq] at hf
      exact hf (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        hg.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hQf, deriv_zero_of_not_differentiableAt hf, map_zero]

private lemma curveTangent_linearIsometry_add_const (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (v : ℝ³)
    (γ : ℝ → ℝ³) (t : ℝ) :
    curveTangent (fun s ↦ Q (γ s) + v) t = Q (curveTangent γ t) := by
  rw [curveTangent_def, curveTangent_def, deriv_linearIsometry_add_const, Q.norm_map, map_smul]

private lemma curveNormalAccel_linearIsometry_add_const (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (v : ℝ³)
    (γ : ℝ → ℝ³) (t : ℝ) :
    curveNormalAccel (fun s ↦ Q (γ s) + v) t = Q (curveNormalAccel γ t) := by
  have hd1 : deriv (fun s ↦ Q (γ s) + v) = fun s ↦ Q (deriv γ s) + 0 :=
    funext fun s ↦ by simp [deriv_linearIsometry_add_const]
  have hd2 : deriv (deriv (fun s ↦ Q (γ s) + v)) t = Q (deriv (deriv γ) t) := by
    rw [hd1, deriv_linearIsometry_add_const]
  rw [curveNormalAccel_def, curveNormalAccel_def, deriv_linearIsometry_add_const, hd2, Q.norm_map,
    Q.inner_map_map, map_sub, map_smul, map_smul]

private lemma principalNormal_linearIsometry_add_const (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (v : ℝ³)
    (γ : ℝ → ℝ³) (t : ℝ) :
    principalNormal (fun s ↦ Q (γ s) + v) t = Q (principalNormal γ t) := by
  rw [principalNormal_def, principalNormal_def, curveNormalAccel_linearIsometry_add_const,
    Q.norm_map, map_smul]

/-- Direct rigid motions $x \mapsto Q x + v$ ($Q$ orientation-preserving) map the binormal
$B_\gamma(t)$ to $Q(B_\gamma(t))$. -/
theorem IsDirectIsometry3.curveBinormal_rigidMotion {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hQ : IsDirectIsometry3 Q) (v : ℝ³) (γ : ℝ → ℝ³) (t : ℝ) :
    curveBinormal (fun s ↦ Q (γ s) + v) t = Q (curveBinormal γ t) := by
  rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, curveTangent_linearIsometry_add_const,
    principalNormal_linearIsometry_add_const, hQ]

/-- Direct rigid motions $x \mapsto Q x + v$ ($Q$ orientation-preserving) preserve Frenet torsion:
$\tau_{Q \gamma + v}(t) = \tau_\gamma(t)$. -/
theorem IsDirectIsometry3.frenetTorsion_rigidMotion {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hQ : IsDirectIsometry3 Q) (v : ℝ³) (γ : ℝ → ℝ³) (t : ℝ) :
    frenetTorsion (fun s ↦ Q (γ s) + v) t = frenetTorsion γ t := by
  have hB : curveBinormal (fun s ↦ Q (γ s) + v) = fun s ↦ Q (curveBinormal γ s) + 0 :=
    funext fun s ↦ by simp [hQ.curveBinormal_rigidMotion]
  rw [frenetTorsion_def, frenetTorsion_def, hB, deriv_linearIsometry_add_const,
    deriv_linearIsometry_add_const, principalNormal_linearIsometry_add_const,
    Q.norm_map, Q.inner_map_map]

/-- Indirect rigid motions $x \mapsto Q x + v$ ($Q$ orientation-reversing) map the binormal
$B_\gamma(t)$ to $-Q(B_\gamma(t))$. -/
theorem IsIndirectIsometry3.curveBinormal_rigidMotion {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hQ : IsIndirectIsometry3 Q) (v : ℝ³) (γ : ℝ → ℝ³) (t : ℝ) :
    curveBinormal (fun s ↦ Q (γ s) + v) t = -Q (curveBinormal γ t) := by
  rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, curveTangent_linearIsometry_add_const,
    principalNormal_linearIsometry_add_const, hQ, neg_neg]

/-- Indirect rigid motions $x \mapsto Q x + v$ ($Q$ orientation-reversing) negate Frenet torsion:
$\tau_{Q \gamma + v}(t) = -\tau_\gamma(t)$. -/
theorem IsIndirectIsometry3.frenetTorsion_rigidMotion {Q : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hQ : IsIndirectIsometry3 Q) (v : ℝ³) (γ : ℝ → ℝ³) (t : ℝ) :
    frenetTorsion (fun s ↦ Q (γ s) + v) t = -frenetTorsion γ t := by
  have hB : curveBinormal (fun s ↦ Q (γ s) + v) = fun s ↦ -(Q (curveBinormal γ s) + 0) :=
    funext fun s ↦ by simp [hQ.curveBinormal_rigidMotion]
  rw [frenetTorsion_def, frenetTorsion_def, hB, deriv_neg_fun, deriv_linearIsometry_add_const,
    deriv_linearIsometry_add_const, principalNormal_linearIsometry_add_const, Q.norm_map,
    inner_neg_left, Q.inner_map_map]
  ring

section TimeReversal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma deriv_timeReversal (f : ℝ → E) (t₀ t : ℝ) :
    deriv (fun s ↦ f (t₀ - s)) t = -deriv f (t₀ - t) := by
  have hφ : ∀ r : ℝ, HasDerivAt (fun s ↦ t₀ - s) (-1) r := fun r ↦
    ((hasDerivAt_const r t₀).sub (hasDerivAt_id r)).congr_deriv (by ring)
  by_cases hf : DifferentiableAt ℝ f (t₀ - t)
  · exact ((hf.hasDerivAt.scomp t (hφ t)).congr_deriv (by simp)).deriv
  · have hgf : ¬ DifferentiableAt ℝ (fun s ↦ f (t₀ - s)) t := fun hg ↦ by
      have heq : f = fun u ↦ (fun s ↦ f (t₀ - s)) (t₀ - u) := funext fun u ↦ by simp
      have hg' : DifferentiableAt ℝ (fun s ↦ f (t₀ - s)) (t₀ - (t₀ - t)) := by simpa using hg
      exact hf (heq ▸ (hg'.hasDerivAt.scomp (t₀ - t) (hφ (t₀ - t))).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hgf, deriv_zero_of_not_differentiableAt hf, neg_zero]

/-- Time reversal $s \mapsto \gamma(t_0 - s)$ negates the unit tangent vector:
$T_{\gamma(t_0 - \cdot)}(t) = -T_\gamma(t_0 - t)$. -/
theorem curveTangent_timeReversal (γ : ℝ → E) (t₀ t : ℝ) :
    curveTangent (fun s ↦ γ (t₀ - s)) t = -curveTangent γ (t₀ - t) := by
  rw [curveTangent_def, curveTangent_def, deriv_timeReversal, norm_neg, smul_neg]

/-- Time reversal $s \mapsto \gamma(t_0 - s)$ preserves the normal acceleration:
$(\gamma(t_0 - \cdot)'')^\perp(t) = (\gamma'')^\perp(t_0 - t)$. -/
theorem curveNormalAccel_timeReversal (γ : ℝ → E) (t₀ t : ℝ) :
    curveNormalAccel (fun s ↦ γ (t₀ - s)) t = curveNormalAccel γ (t₀ - t) := by
  have hd1 : deriv (fun s ↦ γ (t₀ - s)) = fun s ↦ -deriv γ (t₀ - s) :=
    funext (deriv_timeReversal γ t₀)
  have hd2 : deriv (deriv (fun s ↦ γ (t₀ - s))) t = deriv (deriv γ) (t₀ - t) := by
    rw [hd1, deriv_neg_fun, deriv_timeReversal, neg_neg]
  rw [curveNormalAccel_def, curveNormalAccel_def, hd2, deriv_timeReversal, norm_neg,
    inner_neg_right, smul_neg, neg_smul, neg_neg]

/-- Time reversal $s \mapsto \gamma(t_0 - s)$ preserves Frenet curvature:
$\kappa_{\gamma(t_0 - \cdot)}(t) = \kappa_\gamma(t_0 - t)$. -/
theorem frenetCurvature_timeReversal (γ : ℝ → E) (t₀ t : ℝ) :
    frenetCurvature (fun s ↦ γ (t₀ - s)) t = frenetCurvature γ (t₀ - t) := by
  rw [frenetCurvature_def, frenetCurvature_def, deriv_timeReversal, norm_neg,
    curveNormalAccel_timeReversal]

/-- Time reversal $s \mapsto \gamma(t_0 - s)$ preserves the principal normal vector:
$N_{\gamma(t_0 - \cdot)}(t) = N_\gamma(t_0 - t)$. -/
theorem principalNormal_timeReversal (γ : ℝ → E) (t₀ t : ℝ) :
    principalNormal (fun s ↦ γ (t₀ - s)) t = principalNormal γ (t₀ - t) := by
  rw [principalNormal_def, principalNormal_def, curveNormalAccel_timeReversal]

end TimeReversal

/-- Time reversal $s \mapsto \gamma(t_0 - s)$ negates the binormal vector in $\mathbb{R}^3$:
$B_{\gamma(t_0 - \cdot)}(t) = -B_\gamma(t_0 - t)$. -/
theorem curveBinormal_timeReversal (γ : ℝ → ℝ³) (t₀ t : ℝ) :
    curveBinormal (fun s ↦ γ (t₀ - s)) t = -curveBinormal γ (t₀ - t) := by
  rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, curveTangent_timeReversal,
    principalNormal_timeReversal, cross3_neg_left]

/-- Time reversal $s \mapsto \gamma(t_0 - s)$ preserves Frenet torsion in $\mathbb{R}^3$:
$\tau_{\gamma(t_0 - \cdot)}(t) = \tau_\gamma(t_0 - t)$. -/
theorem frenetTorsion_timeReversal (γ : ℝ → ℝ³) (t₀ t : ℝ) :
    frenetTorsion (fun s ↦ γ (t₀ - s)) t = frenetTorsion γ (t₀ - t) := by
  have hB : curveBinormal (fun s ↦ γ (t₀ - s)) = fun s ↦ -curveBinormal γ (t₀ - s) :=
    funext (curveBinormal_timeReversal γ t₀)
  have hdB : deriv (curveBinormal (fun s ↦ γ (t₀ - s))) t =
      deriv (curveBinormal γ) (t₀ - t) := by
    rw [hB, deriv_neg_fun, deriv_timeReversal, neg_neg]
  rw [frenetTorsion_def, frenetTorsion_def, deriv_timeReversal, norm_neg, hdB,
    principalNormal_timeReversal]

end FrameAndInvariantTransformations

section CurveCongruence

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Two parametrized space curves $\gamma_1, \gamma_2 : \mathbb{R} \to \mathbb{R}^3$ are **directly
congruent** on $s \subseteq \mathbb{R}$ if there exist a direct linear isometry $Q$ and
$v \in \mathbb{R}^3$ such that $\gamma_2(t) = Q(\gamma_1(t)) + v$ for all $t \in s$. -/
def AreDirectCongruentOn (γ₁ γ₂ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, IsDirectIsometry3 Q ∧ ∃ v : ℝ³, ∀ t ∈ s, γ₂ t = Q (γ₁ t) + v

/-- Definitional unfolding of `InnerProductGeometry.AreDirectCongruentOn`. -/
lemma areDirectCongruentOn_def (γ₁ γ₂ : ℝ → ℝ³) (s : Set ℝ) :
    AreDirectCongruentOn γ₁ γ₂ s =
      (∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, IsDirectIsometry3 Q ∧ ∃ v : ℝ³, ∀ t ∈ s, γ₂ t = Q (γ₁ t) + v) := by
  rfl

/-- Logical characterization of `InnerProductGeometry.AreDirectCongruentOn`. -/
@[simp, grind =]
lemma areDirectCongruentOn_iff {γ₁ γ₂ : ℝ → ℝ³} {s : Set ℝ} :
    AreDirectCongruentOn γ₁ γ₂ s ↔
      ∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, IsDirectIsometry3 Q ∧ ∃ v : ℝ³, ∀ t ∈ s, γ₂ t = Q (γ₁ t) + v := by
  rfl

/-- Reflexivity of `InnerProductGeometry.AreDirectCongruentOn`. -/
theorem AreDirectCongruentOn.refl (γ : ℝ → ℝ³) (s : Set ℝ) : AreDirectCongruentOn γ γ s :=
  ⟨LinearIsometry.id, isDirectIsometry3_id, 0, fun _ _ ↦ by simp⟩

/-- Symmetry of `InnerProductGeometry.AreDirectCongruentOn`. -/
theorem AreDirectCongruentOn.symm {γ₁ γ₂ : ℝ → ℝ³} {s : Set ℝ}
    (h : AreDirectCongruentOn γ₁ γ₂ s) : AreDirectCongruentOn γ₂ γ₁ s := by
  rcases h with ⟨Q, hQ, v, hv⟩
  let e : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := Q.toLinearIsometryEquiv rfl
  have heQ : e.toLinearIsometry = Q := by ext x; rfl
  refine ⟨e.symm.toLinearIsometry, (heQ.symm ▸ hQ).symm, -e.symm v, fun t ht ↦ ?_⟩
  have h1 : e.symm (γ₂ t) = e.symm (e (γ₁ t) + v) := by rw [hv t ht]; rfl
  rw [map_add, e.symm_apply_apply] at h1
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, h1, add_neg_cancel_right]

/-- Transitivity of `InnerProductGeometry.AreDirectCongruentOn`. -/
theorem AreDirectCongruentOn.trans {γ₁ γ₂ γ₃ : ℝ → ℝ³} {s : Set ℝ}
    (h₁₂ : AreDirectCongruentOn γ₁ γ₂ s) (h₂₃ : AreDirectCongruentOn γ₂ γ₃ s) :
    AreDirectCongruentOn γ₁ γ₃ s := by
  rcases h₁₂ with ⟨Q₁, hQ₁, v₁, hv₁⟩
  rcases h₂₃ with ⟨Q₂, hQ₂, v₂, hv₂⟩
  refine ⟨Q₂.comp Q₁, hQ₂.comp hQ₁, Q₂ v₁ + v₂, fun t ht ↦ ?_⟩
  change γ₃ t = Q₂ (Q₁ (γ₁ t)) + (Q₂ v₁ + v₂)
  rw [hv₂ t ht, hv₁ t ht, map_add, add_assoc]

/-- Monotonicity of `InnerProductGeometry.AreDirectCongruentOn` under subset inclusion. -/
theorem AreDirectCongruentOn.mono {γ₁ γ₂ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : AreDirectCongruentOn γ₁ γ₂ s₂) (hsub : s₁ ⊆ s₂) : AreDirectCongruentOn γ₁ γ₂ s₁ := by
  rcases h with ⟨Q, hQ, v, hv⟩
  exact ⟨Q, hQ, v, fun t ht ↦ hv t (hsub ht)⟩

/-- Two parametrized space curves $\gamma_1, \gamma_2 : \mathbb{R} \to \mathbb{R}^3$ are
**congruent** on $s \subseteq \mathbb{R}$ if there exist a linear isometry $Q$ and
$v \in \mathbb{R}^3$ such that $\gamma_2(t) = Q(\gamma_1(t)) + v$ for all $t \in s$. -/
def AreCongruentOn (γ₁ γ₂ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, ∃ v : ℝ³, ∀ t ∈ s, γ₂ t = Q (γ₁ t) + v

/-- Definitional unfolding of `InnerProductGeometry.AreCongruentOn`. -/
lemma areCongruentOn_def (γ₁ γ₂ : ℝ → ℝ³) (s : Set ℝ) :
    AreCongruentOn γ₁ γ₂ s =
      (∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, ∃ v : ℝ³, ∀ t ∈ s, γ₂ t = Q (γ₁ t) + v) := by rfl

/-- Logical characterization of `InnerProductGeometry.AreCongruentOn`. -/
@[simp, grind =]
lemma areCongruentOn_iff {γ₁ γ₂ : ℝ → ℝ³} {s : Set ℝ} :
    AreCongruentOn γ₁ γ₂ s ↔
      ∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, ∃ v : ℝ³, ∀ t ∈ s, γ₂ t = Q (γ₁ t) + v := by rfl

/-- Direct congruence implies Euclidean congruence. -/
theorem AreDirectCongruentOn.areCongruentOn {γ₁ γ₂ : ℝ → ℝ³} {s : Set ℝ}
    (h : AreDirectCongruentOn γ₁ γ₂ s) : AreCongruentOn γ₁ γ₂ s := by
  rcases h with ⟨Q, _, v, hv⟩; exact ⟨Q, v, hv⟩

/-- Reflexivity of `InnerProductGeometry.AreCongruentOn`. -/
theorem AreCongruentOn.refl (γ : ℝ → ℝ³) (s : Set ℝ) : AreCongruentOn γ γ s :=
  (AreDirectCongruentOn.refl γ s).areCongruentOn

/-- Symmetry of `InnerProductGeometry.AreCongruentOn`. -/
theorem AreCongruentOn.symm {γ₁ γ₂ : ℝ → ℝ³} {s : Set ℝ}
    (h : AreCongruentOn γ₁ γ₂ s) : AreCongruentOn γ₂ γ₁ s := by
  rcases h with ⟨Q, v, hv⟩
  let e : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := Q.toLinearIsometryEquiv rfl
  refine ⟨e.symm.toLinearIsometry, -e.symm v, fun t ht ↦ ?_⟩
  have h1 : e.symm (γ₂ t) = e.symm (e (γ₁ t) + v) := by rw [hv t ht]; rfl
  rw [map_add, e.symm_apply_apply] at h1
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, h1, add_neg_cancel_right]

/-- Transitivity of `InnerProductGeometry.AreCongruentOn`. -/
theorem AreCongruentOn.trans {γ₁ γ₂ γ₃ : ℝ → ℝ³} {s : Set ℝ}
    (h₁₂ : AreCongruentOn γ₁ γ₂ s) (h₂₃ : AreCongruentOn γ₂ γ₃ s) :
    AreCongruentOn γ₁ γ₃ s := by
  rcases h₁₂ with ⟨Q₁, v₁, hv₁⟩
  rcases h₂₃ with ⟨Q₂, v₂, hv₂⟩
  refine ⟨Q₂.comp Q₁, Q₂ v₁ + v₂, fun t ht ↦ ?_⟩
  change γ₃ t = Q₂ (Q₁ (γ₁ t)) + (Q₂ v₁ + v₂)
  rw [hv₂ t ht, hv₁ t ht, map_add, add_assoc]

/-- Monotonicity of `InnerProductGeometry.AreCongruentOn` under subset inclusion. -/
theorem AreCongruentOn.mono {γ₁ γ₂ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : AreCongruentOn γ₁ γ₂ s₂) (hsub : s₁ ⊆ s₂) : AreCongruentOn γ₁ γ₂ s₁ := by
  rcases h with ⟨Q, v, hv⟩; exact ⟨Q, v, fun t ht ↦ hv t (hsub ht)⟩

/-- Euclidean congruence on $s$ splits into direct or indirect congruence. -/
theorem areCongruentOn_iff_direct_or_indirect {γ₁ γ₂ : ℝ → ℝ³} {s : Set ℝ} :
    AreCongruentOn γ₁ γ₂ s ↔
      AreDirectCongruentOn γ₁ γ₂ s ∨
        ∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, IsIndirectIsometry3 Q ∧ ∃ v : ℝ³, ∀ t ∈ s, γ₂ t = Q (γ₁ t) + v := by
  refine ⟨fun ⟨Q, v, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (isDirectIsometry3_or_isIndirectIsometry3 Q).imp (⟨Q, ·, v, hv⟩) (⟨Q, ·, v, hv⟩)
  · rcases h with hdir | ⟨Q, _, v, hv⟩
    · exact hdir.areCongruentOn
    · exact ⟨Q, v, hv⟩

end CurveCongruence

section FundamentalTheoremUniqueness

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivAt_zero_open_convex {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U : Set ℝ} (hopen : IsOpen U) (hconv : Convex ℝ U) {f : ℝ → G}
    (hf : ∀ s ∈ U, HasDerivAt f 0 s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    f t₁ = f t₂ := by
  refine hconv.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen hopen hs]; ext; simp [(hf s hs).deriv]

private lemma frenetCurvature_congr_nhds {γ₁ γ₂ : ℝ → ℝ³} {t : ℝ} (h : γ₁ =ᶠ[nhds t] γ₂) :
    frenetCurvature γ₁ t = frenetCurvature γ₂ t := by
  have hd1 : deriv γ₁ =ᶠ[nhds t] deriv γ₂ := h.deriv
  rw [frenetCurvature_def, frenetCurvature_def, curveNormalAccel_def, curveNormalAccel_def,
    hd1.self_of_nhds, hd1.deriv_eq]

private lemma frenetTorsion_congr_nhds {γ₁ γ₂ : ℝ → ℝ³} {t : ℝ} (h : γ₁ =ᶠ[nhds t] γ₂) :
    frenetTorsion γ₁ t = frenetTorsion γ₂ t := by
  have hd1 : deriv γ₁ =ᶠ[nhds t] deriv γ₂ := h.deriv
  have hacc : curveNormalAccel γ₁ =ᶠ[nhds t] curveNormalAccel γ₂ := by
    filter_upwards [hd1, hd1.deriv] with s hs1 hs2
    rw [curveNormalAccel_def, curveNormalAccel_def, hs1, hs2]
  have hT : curveTangent γ₁ =ᶠ[nhds t] curveTangent γ₂ :=
    hd1.mono fun s hs1 ↦ by rw [curveTangent_def, curveTangent_def, hs1]
  have hN : principalNormal γ₁ =ᶠ[nhds t] principalNormal γ₂ :=
    hacc.mono fun s hsa ↦ by rw [principalNormal_def, principalNormal_def, hsa]
  have hB : curveBinormal γ₁ =ᶠ[nhds t] curveBinormal γ₂ := by
    filter_upwards [hT, hN] with s hsT hsN
    rw [curveBinormal_def, curveBinormal_def, hsT, hsN]
  rw [frenetTorsion_def, frenetTorsion_def, hd1.self_of_nhds, hN.self_of_nhds, hB.deriv_eq]

/-- **Fundamental Theorem of Space Curves (Uniqueness / Rigidity)**: if two $C^3$ unit-speed space
curves $\gamma_1, \gamma_2 : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ (containing $t_0$) have
strictly positive curvature $\kappa_{\gamma_1} > 0$ and satisfy $\kappa_{\gamma_1} =
\kappa_{\gamma_2}$ and $\tau_{\gamma_1} = \tau_{\gamma_2}$ everywhere on $(a, b)$, then $\gamma_1$
and $\gamma_2$ are directly congruent on $(a, b)$. -/
theorem areDirectCongruentOn_Ioo_of_frenetCurvature_eq_of_frenetTorsion_eq
    {γ₁ γ₂ : ℝ → ℝ³} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hγ₁ : ContDiffOn ℝ 3 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 3 γ₂ (Ioo a b))
    (hunit₁ : ∀ t ∈ Ioo a b, ‖deriv γ₁ t‖ = 1) (hunit₂ : ∀ t ∈ Ioo a b, ‖deriv γ₂ t‖ = 1)
    (hκ₁ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ₁ t)
    (hκ : ∀ t ∈ Ioo a b, frenetCurvature γ₁ t = frenetCurvature γ₂ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ₁ t = frenetTorsion γ₂ t) :
    AreDirectCongruentOn γ₁ γ₂ (Ioo a b) := by
  have hκ₂ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ₂ t := fun t ht ↦ hκ t ht ▸ hκ₁ t ht
  obtain ⟨hreg₁₀, hacc₁₀⟩ := frenetCurvature_pos_iff.mp (hκ₁ t₀ ht₀)
  obtain ⟨hreg₂₀, hacc₂₀⟩ := frenetCurvature_pos_iff.mp (hκ₂ t₀ ht₀)
  obtain ⟨Q, hQ, hQT₀, hQN₀, hQB₀⟩ := exists_directIsometry_map_frame
    (isRightHandedFrame3_frenetFrame hreg₁₀ hacc₁₀)
    (isRightHandedFrame3_frenetFrame hreg₂₀ hacc₂₀)
  let Φ : ℝ → ℝ := fun s ↦ ⟪Q (curveTangent γ₁ s), curveTangent γ₂ s⟫ +
    ⟪Q (principalNormal γ₁ s), principalNormal γ₂ s⟫ +
    ⟪Q (curveBinormal γ₁ s), curveBinormal γ₂ s⟫
  have hΦ_deriv : ∀ s ∈ Ioo a b, HasDerivAt Φ 0 s := fun s hs ↦ by
    have hc₁ := hγ₁.contDiffAt (isOpen_Ioo.mem_nhds hs)
    have hc₂ := hγ₂.contDiffAt (isOpen_Ioo.mem_nhds hs)
    obtain ⟨hr₁, ha₁⟩ := frenetCurvature_pos_iff.mp (hκ₁ s hs)
    obtain ⟨hr₂, ha₂⟩ := frenetCurvature_pos_iff.mp (hκ₂ s hs)
    have hdT₁ := Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_curveTangent (hc₁.of_le (by norm_num)) hr₁)
    have hdN₁ := Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_principalNormal hc₁ hr₁ ha₁)
    have hdB₁ := Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_curveBinormal hc₁ hr₁ ha₁)
    refine (((hdT₁.inner ℝ (hasDerivAt_curveTangent (hc₂.of_le (by norm_num)) hr₂)).add
      (hdN₁.inner ℝ (hasDerivAt_principalNormal hc₂ hr₂ ha₂))).add
      (hdB₁.inner ℝ (hasDerivAt_curveBinormal hc₂ hr₂ ha₂))).congr_deriv ?_
    simp only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      hunit₁ s hs, hunit₂ s hs, one_mul, hκ s hs, hτ s hs, map_add, map_smul,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hΦ_t₀ : Φ t₀ = 3 := by
    have hf₂₀ := isRightHandedFrame3_frenetFrame hreg₂₀ hacc₂₀
    simp only [Φ, hQT₀, hQN₀, hQB₀, hf₂₀.inner_t_t, hf₂₀.inner_n_n, hf₂₀.inner_b_b]; norm_num
  have hQT_eq : ∀ s ∈ Ioo a b, Q (deriv γ₁ s) = deriv γ₂ s := fun s hs ↦ by
    obtain ⟨hr₁, ha₁⟩ := frenetCurvature_pos_iff.mp (hκ₁ s hs)
    obtain ⟨hr₂, ha₂⟩ := frenetCurvature_pos_iff.mp (hκ₂ s hs)
    have hΦs : Φ s = 3 :=
      (eq_of_hasDerivAt_zero_open_convex isOpen_Ioo (convex_Ioo a b) hΦ_deriv hs ht₀).trans hΦ_t₀
    have hsum_sq : ‖Q (curveTangent γ₁ s) - curveTangent γ₂ s‖ ^ 2 +
        ‖Q (principalNormal γ₁ s) - principalNormal γ₂ s‖ ^ 2 +
        ‖Q (curveBinormal γ₁ s) - curveBinormal γ₂ s‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, Q.norm_map, Q.norm_map, Q.norm_map,
        norm_curveTangent hr₁, norm_curveTangent hr₂, norm_principalNormal ha₁,
        norm_principalNormal ha₂, norm_curveBinormal hr₁ ha₁, norm_curveBinormal hr₂ ha₂]
      dsimp only [Φ] at hΦs; linarith
    have hT_sq : ‖Q (curveTangent γ₁ s) - curveTangent γ₂ s‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Q (curveTangent γ₁ s) - curveTangent γ₂ s‖,
        sq_nonneg ‖Q (principalNormal γ₁ s) - principalNormal γ₂ s‖,
        sq_nonneg ‖Q (curveBinormal γ₁ s) - curveBinormal γ₂ s‖]
    simpa [curveTangent_def, hunit₁ s hs, hunit₂ s hs] using
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hT_sq))
  let v : ℝ³ := γ₂ t₀ - Q (γ₁ t₀)
  refine ⟨Q, hQ, v, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ³ := fun s ↦ γ₂ s - (Q (γ₁ s) + v)
  have hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
    have hnhds := isOpen_Ioo.mem_nhds hs
    have hd₁ := ((hγ₁.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
    have hd₂ := ((hγ₂.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
    refine (hd₂.sub ((Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd₁).add_const
      v)).congr_deriv ?_
    simp [hQT_eq s hs]
  exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_open_convex isOpen_Ioo (convex_Ioo a b)
    hg_deriv ht ht₀).trans (by simp [g, v]))

/-- **Direct congruence characterization on open intervals**: two $C^3$ unit-speed space curves on
$(a, b)$ with $\kappa_{\gamma_1} > 0$ are directly congruent on $(a, b)$ if and only if they have
identical Frenet curvature and Frenet torsion on $(a, b)$. -/
theorem areDirectCongruentOn_Ioo_iff {γ₁ γ₂ : ℝ → ℝ³} {a b : ℝ}
    (hγ₁ : ContDiffOn ℝ 3 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 3 γ₂ (Ioo a b))
    (hunit₁ : ∀ t ∈ Ioo a b, ‖deriv γ₁ t‖ = 1) (hunit₂ : ∀ t ∈ Ioo a b, ‖deriv γ₂ t‖ = 1)
    (hκ₁ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ₁ t) :
    AreDirectCongruentOn γ₁ γ₂ (Ioo a b) ↔
      (∀ t ∈ Ioo a b, frenetCurvature γ₁ t = frenetCurvature γ₂ t) ∧
        ∀ t ∈ Ioo a b, frenetTorsion γ₁ t = frenetTorsion γ₂ t := by
  refine ⟨fun ⟨Q, hQ, v, hv⟩ ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun ⟨hκ, hτ⟩ ↦ ?_⟩
  · rw [frenetCurvature_congr_nhds (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hv),
      frenetCurvature_rigidMotion Q v ((hγ₁.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le
        (by norm_num))]
  · rw [frenetTorsion_congr_nhds (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hv),
      hQ.frenetTorsion_rigidMotion]
  · by_cases hab : a < b
    · exact areDirectCongruentOn_Ioo_of_frenetCurvature_eq_of_frenetTorsion_eq
        (t₀ := (a + b) / 2) ⟨by linarith, by linarith⟩ hγ₁ hγ₂ hunit₁ hunit₂ hκ₁ hκ hτ
    · exact ⟨LinearIsometry.id, isDirectIsometry3_id, 0, by simp [Ioo_eq_empty hab]⟩

/-- **Indirect congruence from negated torsion**: if two $C^3$ unit-speed space curves on $(a, b)$
(containing $t_0$) have $\kappa_{\gamma_1} > 0$, $\kappa_{\gamma_1} = \kappa_{\gamma_2}$, and
$\tau_{\gamma_2} = -\tau_{\gamma_1}$ on $(a, b)$, then $\gamma_2$ is the image of $\gamma_1$ on
$(a, b)$ under an indirect rigid motion $x \mapsto Q x + v$. -/
theorem areIndirectCongruentOn_Ioo_of_frenetTorsion_eq_neg
    {γ₁ γ₂ : ℝ → ℝ³} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hγ₁ : ContDiffOn ℝ 3 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 3 γ₂ (Ioo a b))
    (hunit₁ : ∀ t ∈ Ioo a b, ‖deriv γ₁ t‖ = 1) (hunit₂ : ∀ t ∈ Ioo a b, ‖deriv γ₂ t‖ = 1)
    (hκ₁ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ₁ t)
    (hκ : ∀ t ∈ Ioo a b, frenetCurvature γ₁ t = frenetCurvature γ₂ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ₂ t = -frenetTorsion γ₁ t) :
    ∃ Q : ℝ³ →ₗᵢ[ℝ] ℝ³, IsIndirectIsometry3 Q ∧ ∃ v : ℝ³, ∀ t ∈ Ioo a b, γ₂ t = Q (γ₁ t) + v := by
  let η : ℝ → ℝ³ := fun s ↦ reflectionZ (γ₁ s) + 0
  have hη_cd : ContDiffOn ℝ 3 η (Ioo a b) :=
    (reflectionZ.toContinuousLinearMap.contDiff.comp_contDiffOn hγ₁).add contDiffOn_const
  have hη_unit : ∀ t ∈ Ioo a b, ‖deriv η t‖ = 1 := fun t ht ↦ by
    rw [deriv_linearIsometry_add_const, reflectionZ.norm_map, hunit₁ t ht]
  have hη_κ : ∀ t ∈ Ioo a b, frenetCurvature η t = frenetCurvature γ₁ t := fun t ht ↦
    frenetCurvature_rigidMotion reflectionZ 0
      ((hγ₁.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
  have hη_τ : ∀ t ∈ Ioo a b, frenetTorsion η t = frenetTorsion γ₂ t := fun t ht ↦ by
    rw [isIndirectIsometry3_reflectionZ.frenetTorsion_rigidMotion, hτ t ht]
  obtain ⟨Q₀, hQ₀, v, hv⟩ := areDirectCongruentOn_Ioo_of_frenetCurvature_eq_of_frenetTorsion_eq
    ht₀ hη_cd hγ₂ hη_unit hunit₂ (fun t ht ↦ (hη_κ t ht).symm ▸ hκ₁ t ht)
    (fun t ht ↦ (hη_κ t ht).trans (hκ t ht)) hη_τ
  refine ⟨Q₀.comp reflectionZ, hQ₀.comp_indirect isIndirectIsometry3_reflectionZ, v, fun t ht ↦ ?_⟩
  simpa [η] using hv t ht

/-- **Full Euclidean congruence characterization on open intervals**: two $C^3$ unit-speed space
curves on $(a, b)$ with $\kappa_{\gamma_1} > 0$ are congruent under an ambient rigid motion of
$\mathbb{R}^3$ if and only if $\kappa_{\gamma_1} = \kappa_{\gamma_2}$ on $(a, b)$ and either
$\tau_{\gamma_1} = \tau_{\gamma_2}$ on $(a, b)$ or $\tau_{\gamma_2} = -\tau_{\gamma_1}$ on
$(a, b)$. -/
theorem areCongruentOn_Ioo_iff {γ₁ γ₂ : ℝ → ℝ³} {a b : ℝ}
    (hγ₁ : ContDiffOn ℝ 3 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 3 γ₂ (Ioo a b))
    (hunit₁ : ∀ t ∈ Ioo a b, ‖deriv γ₁ t‖ = 1) (hunit₂ : ∀ t ∈ Ioo a b, ‖deriv γ₂ t‖ = 1)
    (hκ₁ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ₁ t) :
    AreCongruentOn γ₁ γ₂ (Ioo a b) ↔
      (∀ t ∈ Ioo a b, frenetCurvature γ₁ t = frenetCurvature γ₂ t) ∧
        ((∀ t ∈ Ioo a b, frenetTorsion γ₁ t = frenetTorsion γ₂ t) ∨
          ∀ t ∈ Ioo a b, frenetTorsion γ₂ t = -frenetTorsion γ₁ t) := by
  rw [areCongruentOn_iff_direct_or_indirect]
  refine ⟨fun h ↦ ?_, fun ⟨hκ, hτ_or⟩ ↦ ?_⟩
  · rcases h with hdir | ⟨Q, hQ, v, hv⟩
    · exact ((areDirectCongruentOn_Ioo_iff hγ₁ hγ₂ hunit₁ hunit₂ hκ₁).mp hdir).imp_right Or.inl
    · refine ⟨fun t ht ↦ ?_, Or.inr fun t ht ↦ ?_⟩
      · rw [frenetCurvature_congr_nhds (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hv),
          frenetCurvature_rigidMotion Q v ((hγ₁.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le
            (by norm_num))]
      · rw [frenetTorsion_congr_nhds (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hv),
          hQ.frenetTorsion_rigidMotion]
  · rcases hτ_or with hτ | hτ_neg
    · exact Or.inl ((areDirectCongruentOn_Ioo_iff hγ₁ hγ₂ hunit₁ hunit₂ hκ₁).mpr ⟨hκ, hτ⟩)
    · by_cases hab : a < b
      · exact Or.inr (areIndirectCongruentOn_Ioo_of_frenetTorsion_eq_neg
          (t₀ := (a + b) / 2) ⟨by linarith, by linarith⟩ hγ₁ hγ₂ hunit₁ hunit₂ hκ₁ hκ hτ_neg)
      · exact Or.inl ⟨LinearIsometry.id, isDirectIsometry3_id, 0, by simp [Ioo_eq_empty hab]⟩

end FundamentalTheoremUniqueness

section BonnetExistence

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private abbrev Frame3 := Fin 3 → ℝ³

private lemma hasDerivAt_frame_iff {F : ℝ → Frame3} {F' : Frame3} {s : ℝ} :
    HasDerivAt F F' s ↔ ∀ i : Fin 3, HasDerivAt (fun u ↦ F u i) (F' i) s := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_pi]

private lemma contDiffOn_smul_eucl {n : WithTop ℕ∞} {c : ℝ → ℝ} {g : ℝ → ℝ³} {U : Set ℝ}
    (hc : ContDiffOn ℝ n c U) (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ n (fun t ↦ c t • g t) U :=
  contDiffOn_euclidean.mpr fun i ↦ hc.mul (contDiffOn_euclidean.mp hg i)

private noncomputable def frenetVecField (κ τ : ℝ → ℝ) (t : ℝ) (F : Frame3) : Frame3 :=
  fun i ↦ ∑ j : Fin 3, frenetMatrix3 (κ t) (τ t) i j • F j

private lemma frenetVecField_zero (κ τ : ℝ → ℝ) (t : ℝ) (F : Frame3) :
    frenetVecField κ τ t F 0 = κ t • F 1 := by simp [frenetVecField, Fin.sum_univ_three]

private lemma frenetVecField_one (κ τ : ℝ → ℝ) (t : ℝ) (F : Frame3) :
    frenetVecField κ τ t F 1 = (-κ t) • F 0 + τ t • F 2 := by
  simp [frenetVecField, Fin.sum_univ_three]

private lemma frenetVecField_two (κ τ : ℝ → ℝ) (t : ℝ) (F : Frame3) :
    frenetVecField κ τ t F 2 = (-τ t) • F 1 := by simp [frenetVecField, Fin.sum_univ_three]

private lemma frenetVecField_sub (κ τ : ℝ → ℝ) (t : ℝ) (F₁ F₂ : Frame3) :
    frenetVecField κ τ t F₁ - frenetVecField κ τ t F₂ = frenetVecField κ τ t (F₁ - F₂) := by
  ext i; simp [frenetVecField, smul_sub, Finset.sum_sub_distrib]

private lemma frenetVecField_norm_le {κ τ : ℝ → ℝ} {t M : ℝ} (hM0 : 0 ≤ M)
    (hκ : ‖κ t‖ ≤ M) (hτ : ‖τ t‖ ≤ M) (F : Frame3) :
    ‖frenetVecField κ τ t F‖ ≤ 2 * M * ‖F‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i
  · dsimp only [Fin.zero_eta]; rw [frenetVecField_zero, norm_smul]
    nlinarith [norm_le_pi_norm F 1, norm_nonneg (F 1), norm_nonneg F]
  · dsimp only [Fin.mk_one]; rw [frenetVecField_one]
    have h0 := mul_le_mul hκ (norm_le_pi_norm F 0) (norm_nonneg _) hM0
    have h2 := mul_le_mul hτ (norm_le_pi_norm F 2) (norm_nonneg _) hM0
    have htri := norm_add_le ((-κ t) • F 0) (τ t • F 2)
    rw [norm_smul, norm_smul, norm_neg] at htri
    linarith
  · dsimp only [Fin.reduceFinMk]; rw [frenetVecField_two, norm_smul, norm_neg]
    nlinarith [norm_le_pi_norm F 1, norm_nonneg (F 1), norm_nonneg F]

private lemma frenetVecField_lipschitzOnWith {κ τ : ℝ → ℝ} {t : ℝ} {M : ℝ≥0}
    (hκ : ‖κ t‖ ≤ M) (hτ : ‖τ t‖ ≤ M) (S : Set Frame3) :
    LipschitzOnWith (2 * M) (frenetVecField κ τ t) S := by
  refine LipschitzOnWith.of_dist_le_mul fun F₁ _ F₂ _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, frenetVecField_sub]
  exact (frenetVecField_norm_le M.coe_nonneg hκ hτ (F₁ - F₂)).trans_eq (by push_cast; ring)

private lemma contDiffOn_frenetVecField {n : WithTop ℕ∞} {κ τ : ℝ → ℝ} {F : ℝ → Frame3}
    {s : Set ℝ} (hκ : ContDiffOn ℝ n κ s) (hτ : ContDiffOn ℝ n τ s) (hF : ContDiffOn ℝ n F s) :
    ContDiffOn ℝ n (fun t ↦ frenetVecField κ τ t (F t)) s := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta]; rw [funext fun t ↦ frenetVecField_zero κ τ t (F t)]
    exact contDiffOn_smul_eucl hκ (contDiffOn_pi.mp hF 1)
  · dsimp only [Fin.mk_one]; rw [funext fun t ↦ frenetVecField_one κ τ t (F t)]
    exact (contDiffOn_smul_eucl hκ.neg (contDiffOn_pi.mp hF 0)).add
      (contDiffOn_smul_eucl hτ (contDiffOn_pi.mp hF 2))
  · dsimp only [Fin.reduceFinMk]; rw [funext fun t ↦ frenetVecField_two κ τ t (F t)]
    exact contDiffOn_smul_eucl hτ.neg (contDiffOn_pi.mp hF 1)

private lemma continuousOn_frenetVecField_const {κ τ : ℝ → ℝ} {s : Set ℝ}
    (hκ : ContinuousOn κ s) (hτ : ContinuousOn τ s) (F : Frame3) :
    ContinuousOn (fun t ↦ frenetVecField κ τ t F) s :=
  (contDiffOn_frenetVecField (n := 0) (contDiffOn_zero.mpr hκ) (contDiffOn_zero.mpr hτ)
    contDiffOn_const).continuousOn

private lemma glue_frenetODE_Icc {κ τ : ℝ → ℝ} {c m d : ℝ} (hcm : c ≤ m) (hmd : m ≤ d)
    {F₁ F₂ : ℝ → Frame3} (hm_eq : F₁ m = F₂ m)
    (h₁ : ∀ t ∈ Icc c m, HasDerivWithinAt F₁ (frenetVecField κ τ t (F₁ t)) (Icc c m) t)
    (h₂ : ∀ t ∈ Icc m d, HasDerivWithinAt F₂ (frenetVecField κ τ t (F₂ t)) (Icc m d) t) :
    let F : ℝ → Frame3 := fun t ↦ if t ≤ m then F₁ t else F₂ t
    F c = F₁ c ∧ F m = F₁ m ∧
      ∀ t ∈ Icc c d, HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c d) t := by
  intro F
  have hF_left : EqOn F F₁ (Icc c m) := fun t ht ↦ by simp [F, ht.2]
  have hF_right : EqOn F F₂ (Icc m d) := fun t ht ↦ by
    by_cases htm : t ≤ m
    · obtain rfl : t = m := le_antisymm htm ht.1; simp [F, hm_eq]
    · simp [F, htm]
  refine ⟨by simp [F, hcm], by simp [F], fun t ht ↦ ?_⟩
  rcases lt_trichotomy t m with hlt | htm | hgt
  · have hmem : t ∈ Icc c m := ⟨ht.1, hlt.le⟩
    have hd : HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c m) t := by
      simpa [hF_left hmem] using (h₁ t hmem).congr hF_left (hF_left hmem)
    exact hd.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio m, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1.le⟩⟩)
  · subst htm
    have hm1 : t ∈ Icc c t := ⟨ht.1, le_rfl⟩
    have hm2 : t ∈ Icc t d := ⟨le_rfl, ht.2⟩
    have hd1 : HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c t) t := by
      simpa [hF_left hm1] using (h₁ t hm1).congr hF_left (hF_left hm1)
    have hd2 : HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc t d) t := by
      simpa [hF_right hm2] using (h₂ t hm2).congr hF_right (hF_right hm2)
    rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
    exact hd1.union hd2
  · have hmem : t ∈ Icc m d := ⟨hgt.le, ht.2⟩
    have hd : HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc m d) t := by
      simpa [hF_right hmem] using (h₂ t hmem).congr hF_right (hF_right hmem)
    exact hd.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioi m, isOpen_Ioi, hgt, fun u hu ↦ ⟨hu.1.le, hu.2.2⟩⟩)

private lemma exists_frenetODE_short {κ τ : ℝ → ℝ} {c d t₀ : ℝ} {M : ℝ≥0}
    (ht₀ : t₀ ∈ Icc c d) (hκ : ContinuousOn κ (Icc c d)) (hτ : ContinuousOn τ (Icc c d))
    (hMκ : ∀ t ∈ Icc c d, ‖κ t‖ ≤ M) (hMτ : ∀ t ∈ Icc c d, ‖τ t‖ ≤ M)
    (hshort : 4 * (M : ℝ) * (d - c) ≤ 1) (F₀ : Frame3) :
    ∃ F : ℝ → Frame3, F t₀ = F₀ ∧
      ∀ t ∈ Icc c d, HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c d) t := by
  let R : ℝ≥0 := ⟨‖F₀‖ + 1, add_nonneg (norm_nonneg F₀) zero_le_one⟩
  have hR_val : (R : ℝ) = ‖F₀‖ + 1 := rfl
  let t₀_sub : Icc c d := ⟨t₀, ht₀⟩
  have hpl : IsPicardLindelof (frenetVecField κ τ) t₀_sub F₀ R 0 (4 * M * R) (2 * M) := by
    refine ⟨fun t ht ↦ frenetVecField_lipschitzOnWith (hMκ t ht) (hMτ t ht) _,
      fun F _ ↦ continuousOn_frenetVecField_const hκ hτ F, ?_, ?_⟩
    · intro t ht F hF
      have hdist : ‖F - F₀‖ ≤ (R : ℝ) := by simpa [mem_closedBall, dist_eq_norm] using hF
      have hF_le : ‖F‖ ≤ 2 * (R : ℝ) := by
        have htri : ‖F‖ ≤ ‖F - F₀‖ + ‖F₀‖ := by simpa using norm_add_le (F - F₀) F₀
        linarith [hR_val]
      have hbound := (frenetVecField_norm_le M.coe_nonneg (hMκ t ht) (hMτ t ht) F).trans
        (mul_le_mul_of_nonneg_left hF_le (by positivity))
      simpa [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc] using hbound.trans_eq (by ring)
    · rw [NNReal.coe_zero, sub_zero]
      have hmax : max (d - (t₀_sub : ℝ)) ((t₀_sub : ℝ) - c) ≤ d - c :=
        max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
      have hmul : 4 * (M : ℝ) * (R : ℝ) * max (d - (t₀_sub : ℝ)) ((t₀_sub : ℝ) - c) ≤
          4 * (M : ℝ) * (R : ℝ) * (d - c) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      nlinarith [R.coe_nonneg, hmul]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma exists_frenetODE_steps (N : ℕ) :
    ∀ {κ τ : ℝ → ℝ} {c d : ℝ} {M : ℝ≥0},
      c ≤ d → ContinuousOn κ (Icc c d) → ContinuousOn τ (Icc c d) →
      (∀ t ∈ Icc c d, ‖κ t‖ ≤ M) → (∀ t ∈ Icc c d, ‖τ t‖ ≤ M) →
      4 * (M : ℝ) * (d - c) ≤ (N + 1 : ℕ) → ∀ F₀ : Frame3,
      ∃ F : ℝ → Frame3, F c = F₀ ∧
        ∀ t ∈ Icc c d, HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c d) t := by
  induction N with
  | zero =>
    intro κ τ c d M hcd hκ hτ hMκ hMτ hbound F₀
    exact exists_frenetODE_short (left_mem_Icc.mpr hcd) hκ hτ hMκ hMτ (by simpa using hbound) F₀
  | succ N ih =>
    intro κ τ c d M hcd hκ hτ hMκ hMτ hbound F₀
    let m : ℝ := c + (d - c) / ((N + 2 : ℕ) : ℝ)
    have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have hcm : c ≤ m := by dsimp [m]; linarith [div_nonneg (sub_nonneg.mpr hcd) hpos.le]
    have hmd : m ≤ d := by
      dsimp [m]
      have h1 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 2)
      linarith [div_le_self (sub_nonneg.mpr hcd) h1]
    have hsub1 : Icc c m ⊆ Icc c d := Icc_subset_Icc_right hmd
    have hsub2 : Icc m d ⊆ Icc c d := Icc_subset_Icc_left hcm
    have hshort1 : 4 * (M : ℝ) * (m - c) ≤ 1 := by
      have hmc : m - c = (d - c) / ((N + 2 : ℕ) : ℝ) := by simp [m]
      rw [hmc, ← mul_div_assoc, div_le_one hpos]; exact_mod_cast hbound
    have hbound2 : 4 * (M : ℝ) * (d - m) ≤ (N + 1 : ℕ) := by
      have hdm : d - m = (d - c) * ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
        dsimp [m]; field_simp [hpos.ne']; push_cast; ring
      rw [hdm, ← mul_div_assoc, div_le_iff₀ hpos]
      have h1 : 4 * (M : ℝ) * (d - c) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast hbound
      nlinarith [Nat.cast_nonneg (α := ℝ) (N + 1)]
    obtain ⟨F₁, hF₁_init, hF₁_d⟩ := exists_frenetODE_short (left_mem_Icc.mpr hcm)
      (hκ.mono hsub1) (hτ.mono hsub1) (fun t ht ↦ hMκ t (hsub1 ht))
      (fun t ht ↦ hMτ t (hsub1 ht)) hshort1 F₀
    obtain ⟨F₂, hF₂_init, hF₂_d⟩ := ih hmd (hκ.mono hsub2) (hτ.mono hsub2)
      (fun t ht ↦ hMκ t (hsub2 ht)) (fun t ht ↦ hMτ t (hsub2 ht)) hbound2 (F₁ m)
    obtain ⟨hFc, _, hFd⟩ := glue_frenetODE_Icc hcm hmd hF₂_init.symm hF₁_d hF₂_d
    exact ⟨_, hFc.trans hF₁_init, hFd⟩

private lemma exists_frenetODE_Icc_left {κ τ : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hκ : ContinuousOn κ (Icc c d)) (hτ : ContinuousOn τ (Icc c d))
    (F₀ : Frame3) :
    ∃ F : ℝ → Frame3, F c = F₀ ∧
      ∀ t ∈ Icc c d, HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c d) t := by
  obtain ⟨Cκ, hCκ⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ
  obtain ⟨Cτ, hCτ⟩ := isCompact_Icc.exists_bound_of_continuousOn hτ
  let M : ℝ≥0 := ⟨max (max Cκ Cτ) 1, by positivity⟩
  have hMκ : ∀ t ∈ Icc c d, ‖κ t‖ ≤ M := fun t ht ↦
    (hCκ t ht).trans ((le_max_left Cκ Cτ).trans (le_max_left _ 1))
  have hMτ : ∀ t ∈ Icc c d, ‖τ t‖ ≤ M := fun t ht ↦
    (hCτ t ht).trans ((le_max_right Cκ Cτ).trans (le_max_left _ 1))
  let N : ℕ := Nat.ceil (4 * (M : ℝ) * (d - c))
  have hbound : 4 * (M : ℝ) * (d - c) ≤ (N + 1 : ℕ) := by
    have h1 : 4 * (M : ℝ) * (d - c) ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    linarith
  exact exists_frenetODE_steps N hcd hκ hτ hMκ hMτ hbound F₀

private lemma exists_frenetODE_Icc_right {κ τ : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hκ : ContinuousOn κ (Icc c d)) (hτ : ContinuousOn τ (Icc c d))
    (F₀ : Frame3) :
    ∃ F : ℝ → Frame3, F d = F₀ ∧
      ∀ t ∈ Icc c d, HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c d) t := by
  have hmaps : MapsTo Neg.neg (Icc (-d) (-c)) (Icc c d) :=
    fun _ ht ↦ ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  obtain ⟨G, hG_init, hG_d⟩ := exists_frenetODE_Icc_left (neg_le_neg hcd)
    (hκ.comp continuousOn_neg hmaps).neg (hτ.comp continuousOn_neg hmaps).neg F₀
  refine ⟨fun t ↦ G (-t), by simp [hG_init], fun t ht ↦ ?_⟩
  have hnt : -t ∈ Icc (-d) (-c) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  have hmt : MapsTo Neg.neg (Icc c d) (Icc (-d) (-c)) :=
    fun _ hu ↦ ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
  refine (HasFDerivWithinAt.comp_hasDerivWithinAt t (hG_d (-t) hnt)
    (hasDerivAt_neg t).hasDerivWithinAt hmt).congr_deriv ?_
  ext i
  fin_cases i <;> simp [frenetVecField_zero, frenetVecField_one, frenetVecField_two, neg_smul]

private lemma exists_frenetODE_Icc {κ τ : ℝ → ℝ} {c d t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc c d) (hκ : ContinuousOn κ (Icc c d)) (hτ : ContinuousOn τ (Icc c d))
    (F₀ : Frame3) :
    ∃ F : ℝ → Frame3, F t₀ = F₀ ∧
      ∀ t ∈ Icc c d, HasDerivWithinAt F (frenetVecField κ τ t (F t)) (Icc c d) t := by
  obtain ⟨F₁, hF₁_init, hF₁_d⟩ := exists_frenetODE_Icc_right ht₀.1
    (hκ.mono (Icc_subset_Icc_right ht₀.2)) (hτ.mono (Icc_subset_Icc_right ht₀.2)) F₀
  obtain ⟨F₂, hF₂_init, hF₂_d⟩ := exists_frenetODE_Icc_left ht₀.2
    (hκ.mono (Icc_subset_Icc_left ht₀.1)) (hτ.mono (Icc_subset_Icc_left ht₀.1)) F₀
  obtain ⟨_, hFm, hFd⟩ := glue_frenetODE_Icc ht₀.1 ht₀.2 (hF₁_init.trans hF₂_init.symm) hF₁_d hF₂_d
  exact ⟨_, hFm.trans hF₁_init, hFd⟩

private lemma frenetODE_unique_Icc {κ τ : ℝ → ℝ} {c d t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc c d) (hκ : ContinuousOn κ (Icc c d)) (hτ : ContinuousOn τ (Icc c d))
    {F₁ F₂ : ℝ → Frame3}
    (h₁ : ∀ t ∈ Icc c d, HasDerivWithinAt F₁ (frenetVecField κ τ t (F₁ t)) (Icc c d) t)
    (h₂ : ∀ t ∈ Icc c d, HasDerivWithinAt F₂ (frenetVecField κ τ t (F₂ t)) (Icc c d) t)
    (heq : F₁ t₀ = F₂ t₀) : EqOn F₁ F₂ (Icc c d) := by
  obtain ⟨Cκ, hCκ⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ
  obtain ⟨Cτ, hCτ⟩ := isCompact_Icc.exists_bound_of_continuousOn hτ
  let M : ℝ≥0 := ⟨max (max Cκ Cτ) 0, le_max_right _ 0⟩
  have hMκ : ∀ t ∈ Icc c d, ‖κ t‖ ≤ M := fun t ht ↦
    (hCκ t ht).trans ((le_max_left Cκ Cτ).trans (le_max_left _ 0))
  have hMτ : ∀ t ∈ Icc c d, ‖τ t‖ ≤ M := fun t ht ↦
    (hCτ t ht).trans ((le_max_right Cκ Cτ).trans (le_max_left _ 0))
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  apply EqOn.union
  · have hsub : Icc c t₀ ⊆ Icc c d := Icc_subset_Icc_right ht₀.2
    have hnhds : ∀ t ∈ Ioc c t₀, Icc c d ∈ 𝓝[Iic t] t := fun t ht ↦
      mem_nhdsWithin.mpr
        ⟨Ioi c, isOpen_Ioi, ht.1, fun u hu ↦ ⟨hu.1.le, hu.2.trans (ht.2.trans ht₀.2)⟩⟩
    exact ODE_solution_unique_of_mem_Icc_left (K := 2 * M) (v := frenetVecField κ τ)
      (s := fun _ ↦ univ)
      (fun t ht ↦ frenetVecField_lipschitzOnWith
        (hMκ t (hsub (Ioc_subset_Icc_self ht))) (hMτ t (hsub (Ioc_subset_Icc_self ht))) univ)
      (fun t ht ↦ (h₁ t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht ↦ (h₁ t (hsub (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial)
      (fun t ht ↦ (h₂ t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht ↦ (h₂ t (hsub (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial) heq
  · have hsub : Icc t₀ d ⊆ Icc c d := Icc_subset_Icc_left ht₀.1
    have hnhds : ∀ t ∈ Ico t₀ d, Icc c d ∈ 𝓝[Ici t] t := fun t ht ↦
      mem_nhdsWithin.mpr
        ⟨Iio d, isOpen_Iio, ht.2, fun u hu ↦ ⟨ht₀.1.trans (ht.1.trans hu.2), hu.1.le⟩⟩
    exact ODE_solution_unique_of_mem_Icc_right (K := 2 * M) (v := frenetVecField κ τ)
      (s := fun _ ↦ univ)
      (fun t ht ↦ frenetVecField_lipschitzOnWith
        (hMκ t (hsub (Ico_subset_Icc_self ht))) (hMτ t (hsub (Ico_subset_Icc_self ht))) univ)
      (fun t ht ↦ (h₁ t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht ↦ (h₁ t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial)
      (fun t ht ↦ (h₂ t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht ↦ (h₂ t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hnhds t ht))
      (fun _ _ ↦ trivial) heq

private lemma icc_subset_of_convex {U : Set ℝ} (hconv : Convex ℝ U) {x y : ℝ}
    (hx : x ∈ U) (hy : y ∈ U) : Icc x y ⊆ U := fun z hz ↦ by
  by_cases hxy : x ≤ y
  · exact hconv.segment_subset hx hy (segment_eq_Icc hxy ▸ hz)
  · exact False.elim (hxy (hz.1.trans hz.2))

private lemma exists_frenetODE_open_convex {κ τ : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (ht₀ : t₀ ∈ U)
    (hκ : ContinuousOn κ U) (hτ : ContinuousOn τ U) (F₀ : Frame3) :
    ∃ F : ℝ → Frame3, F t₀ = F₀ ∧
      ∀ t ∈ U, HasDerivAt F (frenetVecField κ τ t (F t)) t := by
  classical
  have hsub_mm : ∀ t ∈ U, Icc (min t₀ t) (max t₀ t) ⊆ U := fun t ht ↦ by
    rcases le_total t₀ t with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using icc_subset_of_convex hconv ht₀ ht
    · simpa [min_eq_right hle, max_eq_left hle] using icc_subset_of_convex hconv ht ht₀
  have hex_pt : ∀ t (ht : t ∈ U), ∃ G : ℝ → Frame3, G t₀ = F₀ ∧
      ∀ s ∈ Icc (min t₀ t) (max t₀ t),
        HasDerivWithinAt G (frenetVecField κ τ s (G s)) (Icc (min t₀ t) (max t₀ t)) s :=
    fun t ht ↦ exists_frenetODE_Icc ⟨min_le_left t₀ t, le_max_left t₀ t⟩
      (hκ.mono (hsub_mm t ht)) (hτ.mono (hsub_mm t ht)) F₀
  choose G hG_init hG_deriv using hex_pt
  let F : ℝ → Frame3 := fun t ↦ if ht : t ∈ U then G t ht t else F₀
  refine ⟨F, by simp [F, ht₀, hG_init t₀ ht₀], fun s hs ↦ ?_⟩
  have hmin_mem : min t₀ s ∈ U := by rcases min_choice t₀ s with h | h <;> simp [h, ht₀, hs]
  have hmax_mem : max t₀ s ∈ U := by rcases max_choice t₀ s with h | h <;> simp [h, ht₀, hs]
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hopen (min t₀ s) hmin_mem
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hopen (max t₀ s) hmax_mem
  let C : ℝ := min t₀ s - ε₁ / 2
  let D : ℝ := max t₀ s + ε₂ / 2
  have hC_mem : C ∈ U := hball₁
    (by rw [Real.ball_eq_Ioo]; exact ⟨by dsimp [C]; linarith, by dsimp [C]; linarith⟩)
  have hD_mem : D ∈ U := hball₂
    (by rw [Real.ball_eq_Ioo]; exact ⟨by dsimp [D]; linarith, by dsimp [D]; linarith⟩)
  have hCD_sub : Icc C D ⊆ U := icc_subset_of_convex hconv hC_mem hD_mem
  have ht₀_CD : t₀ ∈ Ioo C D :=
    ⟨by dsimp [C]; linarith [min_le_left t₀ s], by dsimp [D]; linarith [le_max_left t₀ s]⟩
  have hs_CD : s ∈ Ioo C D :=
    ⟨by dsimp [C]; linarith [min_le_right t₀ s], by dsimp [D]; linarith [le_max_right t₀ s]⟩
  obtain ⟨H, hH_init, hH_deriv⟩ := exists_frenetODE_Icc (Ioo_subset_Icc_self ht₀_CD)
    (hκ.mono hCD_sub) (hτ.mono hCD_sub) F₀
  have hF_eq_H : EqOn F H (Icc C D) := fun t ht ↦ by
    have htU : t ∈ U := hCD_sub ht
    simp only [F, htU, ↓reduceDIte]
    have hsub_t : Icc (min t₀ t) (max t₀ t) ⊆ Icc C D :=
      Icc_subset_Icc (le_min ht₀_CD.1.le ht.1) (max_le ht₀_CD.2.le ht.2)
    exact frenetODE_unique_Icc ⟨min_le_left t₀ t, le_max_left t₀ t⟩
      (hκ.mono (hsub_mm t htU)) (hτ.mono (hsub_mm t htU)) (hG_deriv t htU)
      (fun u hu ↦ (hH_deriv u (hsub_t hu)).mono hsub_t) ((hG_init t htU).trans hH_init.symm)
      ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  have hnhds : Icc C D ∈ nhds s := Icc_mem_nhds hs_CD.1 hs_CD.2
  simpa [hF_eq_H (Ioo_subset_Icc_self hs_CD)] using
    ((hH_deriv s (Ioo_subset_Icc_self hs_CD)).hasDerivAt hnhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds hF_eq_H)

private lemma norm_eq_one_of_inner_self {v : ℝ³} (h : ⟪v, v⟫ = 1) : ‖v‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow, ← real_inner_self_eq_norm_sq, h])

private lemma frenetODE_components {κ τ : ℝ → ℝ} {U : Set ℝ} {F : ℝ → Frame3}
    (hF : ∀ s ∈ U, HasDerivAt F (frenetVecField κ τ s (F s)) s) :
    (∀ s ∈ U, HasDerivAt (fun u ↦ F u 0) (κ s • F s 1) s) ∧
    (∀ s ∈ U, HasDerivAt (fun u ↦ F u 1) ((-κ s) • F s 0 + τ s • F s 2) s) ∧
    (∀ s ∈ U, HasDerivAt (fun u ↦ F u 2) ((-τ s) • F s 1) s) :=
  ⟨fun s hs ↦ by simpa [frenetVecField_zero] using (hasDerivAt_frame_iff.mp (hF s hs)) 0,
   fun s hs ↦ by simpa [frenetVecField_one] using (hasDerivAt_frame_iff.mp (hF s hs)) 1,
   fun s hs ↦ by simpa [frenetVecField_two] using (hasDerivAt_frame_iff.mp (hF s hs)) 2⟩

private lemma frenetODE_preserves_rightHandedFrame {κ τ : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (ht₀ : t₀ ∈ U) {F : ℝ → Frame3}
    (hF : ∀ s ∈ U, HasDerivAt F (frenetVecField κ τ s (F s)) s)
    (hf₀ : IsRightHandedFrame3 (F t₀ 0) (F t₀ 1) (F t₀ 2)) :
    ∀ t ∈ U, IsRightHandedFrame3 (F t 0) (F t 1) (F t 2) := by
  obtain ⟨hd0, hd1, hd2⟩ := frenetODE_components hF
  let Egram : ℝ → ℝ := fun s ↦
    (⟪F s 0, F s 0⟫ - 1) ^ 2 + (⟪F s 1, F s 1⟫ - 1) ^ 2 + (⟪F s 2, F s 2⟫ - 1) ^ 2 +
      2 * ⟪F s 0, F s 1⟫ ^ 2 + 2 * ⟪F s 0, F s 2⟫ ^ 2 + 2 * ⟪F s 1, F s 2⟫ ^ 2
  have hEgram_deriv : ∀ s ∈ U, HasDerivAt Egram 0 s := fun s hs ↦ by
    refine (((((((((hd0 s hs).inner ℝ (hd0 s hs)).sub_const 1).pow 2).add
      ((((hd1 s hs).inner ℝ (hd1 s hs)).sub_const 1).pow 2)).add
      ((((hd2 s hs).inner ℝ (hd2 s hs)).sub_const 1).pow 2)).add
      ((((hd0 s hs).inner ℝ (hd1 s hs)).pow 2).const_mul 2)).add
      ((((hd0 s hs).inner ℝ (hd2 s hs)).pow 2).const_mul 2)).add
      ((((hd1 s hs).inner ℝ (hd2 s hs)).pow 2).const_mul 2)).congr_deriv ?_
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (F s 1) (F s 0), real_inner_comm (F s 2) (F s 0),
      real_inner_comm (F s 2) (F s 1)]
    ring
  have hEgram_t₀ : Egram t₀ = 0 := by
    simp only [Egram, hf₀.inner_t_t, hf₀.inner_n_n, hf₀.inner_b_b,
      hf₀.inner_t_n, hf₀.inner_t_b, hf₀.inner_n_b]; norm_num
  let ψ : ℝ → ℝ := fun s ↦ ⟪F s 2, cross3 (F s 0) (F s 1)⟫
  have hψ_deriv : ∀ s ∈ U, HasDerivAt ψ 0 s := fun s hs ↦ by
    refine ((hd2 s hs).inner ℝ (hasDerivAt_cross3 (hd0 s hs) (hd1 s hs))).congr_deriv ?_
    simp [cross3_add_right, real_inner_smul_left, real_inner_smul_right]
  have hψ_t₀ : ψ t₀ = 1 := by simp only [ψ, hf₀.cross3_t_n, hf₀.inner_b_b]
  intro t ht
  have hEt : Egram t = 0 :=
    (eq_of_hasDerivAt_zero_open_convex hopen hconv hEgram_deriv ht ht₀).trans hEgram_t₀
  have hψt : ψ t = 1 :=
    (eq_of_hasDerivAt_zero_open_convex hopen hconv hψ_deriv ht ht₀).trans hψ_t₀
  have hsq : (⟪F t 0, F t 0⟫ - 1) ^ 2 = 0 ∧ (⟪F t 1, F t 1⟫ - 1) ^ 2 = 0 ∧
      (⟪F t 2, F t 2⟫ - 1) ^ 2 = 0 ∧ ⟪F t 0, F t 1⟫ ^ 2 = 0 := by
    have hnn := fun x : ℝ ↦ sq_nonneg x
    dsimp only [Egram] at hEt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hnn (⟪F t 0, F t 0⟫ - 1), hnn (⟪F t 1, F t 1⟫ - 1),
      hnn (⟪F t 2, F t 2⟫ - 1), hnn ⟪F t 0, F t 1⟫, hnn ⟪F t 0, F t 2⟫, hnn ⟪F t 1, F t 2⟫]
  have hn0 : ‖F t 0‖ = 1 := norm_eq_one_of_inner_self (by linarith [sq_eq_zero_iff.mp hsq.1])
  have hn1 : ‖F t 1‖ = 1 := norm_eq_one_of_inner_self (by linarith [sq_eq_zero_iff.mp hsq.2.1])
  have hn2 : ‖F t 2‖ = 1 := norm_eq_one_of_inner_self (by linarith [sq_eq_zero_iff.mp hsq.2.2.1])
  have h01 : ⟪F t 0, F t 1⟫ = 0 := sq_eq_zero_iff.mp hsq.2.2.2
  have hdiff_sq : ‖F t 2 - cross3 (F t 0) (F t 1)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hn2, norm_cross3_of_inner_eq_zero h01, hn0, hn1, mul_one]
    dsimp only [ψ] at hψt; linarith
  exact (isRightHandedFrame3_iff _ _ _).mpr
    ⟨hn0, hn1, h01, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))⟩

private lemma contDiffOn_frenetODE (n : ℕ) {κ τ : ℝ → ℝ} {U : Set ℝ} (hopen : IsOpen U)
    (hκ : ContDiffOn ℝ n κ U) (hτ : ContDiffOn ℝ n τ U) {F : ℝ → Frame3}
    (hF : ∀ s ∈ U, HasDerivAt F (frenetVecField κ τ s (F s)) s) :
    ContDiffOn ℝ (n + 1 : ℕ) F U := by
  have hdiff : DifferentiableOn ℝ F U :=
    fun s hs ↦ (hF s hs).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv F) (fun s ↦ frenetVecField κ τ s (F s)) U :=
    fun s hs ↦ (hF s hs).deriv
  induction n with
  | zero =>
    rw [Nat.zero_add, show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨hdiff, by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl]
    exact (contDiffOn_frenetVecField (contDiffOn_zero.mpr hκ.continuousOn)
      (contDiffOn_zero.mpr hτ.continuousOn)
      (contDiffOn_zero.mpr hdiff.continuousOn)).congr fun s hs ↦ hderiv_eq hs
  | succ k ih =>
    have hF_k1 := ih (hκ.of_le (by exact_mod_cast Nat.le_succ k))
      (hτ.of_le (by exact_mod_cast Nat.le_succ k))
    rw [show ((k + 1 + 1 : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨hdiff, by simp,
      (contDiffOn_frenetVecField hκ hτ hF_k1).congr fun s hs ↦ hderiv_eq hs⟩

private lemma bonnet_curve_from_frame {κ τ : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (ht₀ : t₀ ∈ U)
    (hκ_pos : ∀ t ∈ U, 0 < κ t) (x₀ t₁ n₁ b₁ : ℝ³) {F : ℝ → Frame3}
    (hF_init : F t₀ = ![t₁, n₁, b₁])
    (hF : ∀ s ∈ U, HasDerivAt F (frenetVecField κ τ s (F s)) s)
    (hf₀ : IsRightHandedFrame3 t₁ n₁ b₁) :
    let γ : ℝ → ℝ³ := fun t ↦ x₀ + ∫ s in t₀..t, F s 0
    (∀ t ∈ U, HasDerivAt γ (F t 0) t) ∧ (∀ t ∈ U, ‖deriv γ t‖ = 1) ∧
      (∀ t ∈ U, frenetCurvature γ t = κ t) ∧ (∀ t ∈ U, frenetTorsion γ t = τ t) ∧
      γ t₀ = x₀ ∧ curveTangent γ t₀ = t₁ ∧
      principalNormal γ t₀ = n₁ ∧ curveBinormal γ t₀ = b₁ := by
  intro γ
  have hf_all : ∀ t ∈ U, IsRightHandedFrame3 (F t 0) (F t 1) (F t 2) :=
    frenetODE_preserves_rightHandedFrame hopen hconv ht₀ hF (by simpa [hF_init] using hf₀)
  obtain ⟨hd0, _, hd2⟩ := frenetODE_components hF
  have hF0_cont : ContinuousOn (fun s ↦ F s 0) U :=
    fun s hs ↦ (hd0 s hs).continuousAt.continuousWithinAt
  have hγ_hasDeriv : ∀ t ∈ U, HasDerivAt γ (F t 0) t := fun t ht ↦ by
    have huIcc : uIcc t₀ t ⊆ U := by
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle]; exact icc_subset_of_convex hconv ht₀ ht
      · rw [uIcc_of_ge hle]; exact icc_subset_of_convex hconv ht ht₀
    exact ((hasDerivAt_const t x₀).add
      (intervalIntegral.integral_hasDerivAt_right (hF0_cont.mono huIcc).intervalIntegrable
        (hF0_cont.stronglyMeasurableAtFilter hopen t ht)
        (hd0 t ht).continuousAt)).congr_deriv (zero_add _)
  have hγ_deriv : ∀ t ∈ U, deriv γ t = F t 0 := fun t ht ↦ (hγ_hasDeriv t ht).deriv
  have hγ_unit : ∀ t ∈ U, ‖deriv γ t‖ = 1 := fun t ht ↦ by
    rw [hγ_deriv t ht, (hf_all t ht).norm_t]
  have hγ_T : ∀ t ∈ U, curveTangent γ t = F t 0 := fun t ht ↦ by
    rw [curveTangent_def, hγ_unit t ht, inv_one, one_smul, hγ_deriv t ht]
  have hγ_dd : ∀ t ∈ U, deriv (deriv γ) t = κ t • F t 1 := fun t ht ↦
    ((hd0 t ht).congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds ht) hγ_deriv)).deriv
  have hγ_acc : ∀ t ∈ U, curveNormalAccel γ t = κ t • F t 1 := fun t ht ↦ by
    rw [curveNormalAccel_def, hγ_dd t ht, hγ_deriv t ht, (hf_all t ht).norm_t,
      real_inner_smul_left, (hf_all t ht).inner_n_t, mul_zero, zero_smul, smul_zero, sub_zero]
  have hγ_κ : ∀ t ∈ U, frenetCurvature γ t = κ t := fun t ht ↦ by
    rw [frenetCurvature_def, hγ_unit t ht, one_pow, inv_one, one_mul, hγ_acc t ht,
      norm_smul, (hf_all t ht).norm_n, mul_one, Real.norm_eq_abs, abs_of_pos (hκ_pos t ht)]
  have hγ_N : ∀ t ∈ U, principalNormal γ t = F t 1 := fun t ht ↦ by
    rw [principalNormal_def, hγ_acc t ht, norm_smul, (hf_all t ht).norm_n, mul_one,
      Real.norm_eq_abs, abs_of_pos (hκ_pos t ht), smul_smul,
      inv_mul_cancel₀ (hκ_pos t ht).ne', one_smul]
  have hγ_B : ∀ t ∈ U, curveBinormal γ t = F t 2 := fun t ht ↦ by
    rw [curveBinormal_eq_cross3, hγ_T t ht, hγ_N t ht, (hf_all t ht).cross3_t_n]
  have hγ_τ : ∀ t ∈ U, frenetTorsion γ t = τ t := fun t ht ↦ by
    have hdB : deriv (curveBinormal γ) t = (-τ t) • F t 1 :=
      ((hd2 t ht).congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds ht) hγ_B)).deriv
    rw [frenetTorsion_def, hγ_unit t ht, inv_one, hdB, hγ_N t ht,
      real_inner_smul_left, (hf_all t ht).inner_n_n]; ring
  refine ⟨hγ_hasDeriv, hγ_unit, hγ_κ, hγ_τ, by simp [γ], ?_, ?_, ?_⟩
  · rw [hγ_T t₀ ht₀, hF_init]; rfl
  · rw [hγ_N t₀ ht₀, hF_init]; rfl
  · rw [hγ_B t₀ ht₀, hF_init]; rfl

private lemma exists_smooth_unitSpeed_curve_open_convex {κ τ : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (ht₀ : t₀ ∈ U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hτ : ContDiffOn ℝ ∞ τ U)
    (hκ_pos : ∀ t ∈ U, 0 < κ t) (x₀ : ℝ³) {t₁ n₁ b₁ : ℝ³}
    (hf₀ : IsRightHandedFrame3 t₁ n₁ b₁) :
    ∃ γ : ℝ → ℝ³, ContDiffOn ℝ ∞ γ U ∧ (∀ t ∈ U, ‖deriv γ t‖ = 1) ∧
      (∀ t ∈ U, frenetCurvature γ t = κ t) ∧ (∀ t ∈ U, frenetTorsion γ t = τ t) ∧
      γ t₀ = x₀ ∧ curveTangent γ t₀ = t₁ ∧
      principalNormal γ t₀ = n₁ ∧ curveBinormal γ t₀ = b₁ := by
  obtain ⟨F, hF_init, hF⟩ := exists_frenetODE_open_convex hopen hconv ht₀
    hκ.continuousOn hτ.continuousOn ![t₁, n₁, b₁]
  obtain ⟨hγ_hd, hγ_unit, hγ_κ, hγ_τ, hγ0, hT0, hN0, hB0⟩ :=
    bonnet_curve_from_frame hopen hconv ht₀ hκ_pos x₀ t₁ n₁ b₁ hF_init hF hf₀
  let γ : ℝ → ℝ³ := fun t ↦ x₀ + ∫ s in t₀..t, F s 0
  have hγ_cd : ContDiffOn ℝ ∞ γ U := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen hopen]
    refine ⟨fun s hs ↦ (hγ_hd s hs).differentiableAt.differentiableWithinAt, ?_⟩
    refine (contDiffOn_infty.mpr fun n ↦ ?_).congr fun s hs ↦ (hγ_hd s hs).deriv
    have hF_n1 := contDiffOn_frenetODE n hopen (contDiffOn_infty.mp hκ n)
      (contDiffOn_infty.mp hτ n) hF
    exact (contDiffOn_pi.mp hF_n1 0).of_le (by exact_mod_cast Nat.le_succ n)
  exact ⟨γ, hγ_cd, hγ_unit, hγ_κ, hγ_τ, hγ0, hT0, hN0, hB0⟩

/-- **Existence of Frenet–Serret frame solutions on open convex intervals**: given continuous
$\kappa, \tau : \mathbb{R} \to \mathbb{R}$ on an open convex set $U \subseteq \mathbb{R}$,
$s_0 \in U$, and a right-handed frame $(t_0, n_0, b_0)$, there exist $T, N, B : \mathbb{R} \to
\mathbb{R}^3$ solving the Frenet–Serret ODEs on $U$ with initial value $(t_0, n_0, b_0)$ at $s_0$
that remain a right-handed orthonormal frame everywhere on $U$. -/
theorem exists_frenetFrame_ode_on_open_convex {U : Set ℝ} (hopen : IsOpen U) (hconv : Convex ℝ U)
    {s₀ : ℝ} (hs₀ : s₀ ∈ U) {κ τ : ℝ → ℝ} (hκ : ContinuousOn κ U) (hτ : ContinuousOn τ U)
    {t₀ n₀ b₀ : ℝ³} (hf₀ : IsRightHandedFrame3 t₀ n₀ b₀) :
    ∃ T N B : ℝ → ℝ³, T s₀ = t₀ ∧ N s₀ = n₀ ∧ B s₀ = b₀ ∧
      (∀ s ∈ U, HasDerivAt T (κ s • N s) s) ∧
      (∀ s ∈ U, HasDerivAt N (-(κ s • T s) + τ s • B s) s) ∧
      (∀ s ∈ U, HasDerivAt B (-(τ s • N s)) s) ∧
      (∀ s ∈ U, IsRightHandedFrame3 (T s) (N s) (B s)) := by
  obtain ⟨F, hF_init, hF⟩ := exists_frenetODE_open_convex hopen hconv hs₀ hκ hτ ![t₀, n₀, b₀]
  obtain ⟨hd0, hd1, hd2⟩ := frenetODE_components hF
  have hf_all :=
    frenetODE_preserves_rightHandedFrame hopen hconv hs₀ hF (by simpa [hF_init] using hf₀)
  exact ⟨fun s ↦ F s 0, fun s ↦ F s 1, fun s ↦ F s 2, by simp [hF_init], by simp [hF_init],
    by simp [hF_init], fun s hs ↦ by simpa [neg_smul] using hd0 s hs,
    fun s hs ↦ by simpa [neg_smul] using hd1 s hs,
    fun s hs ↦ by simpa [neg_smul] using hd2 s hs, hf_all⟩

/-- **Bonnet existence under $C^1$ curvature and continuous torsion**: on an open convex set
$U \subseteq \mathbb{R}$, given $C^1$ strictly positive curvature $\kappa$, continuous torsion
$\tau$, $s_0 \in U$, $p_0 \in \mathbb{R}^3$, and a right-handed frame $(t_0, n_0, b_0)$, there
exists a $C^3$ unit-speed space curve on $U$ realizing $\kappa$, $\tau$, $p_0$, and
$(t_0, n_0, b_0)$ at $s_0$. -/
theorem exists_unitSpeed_curve_of_contDiffOn_one_continuousOn {U : Set ℝ} (hopen : IsOpen U)
    (hconv : Convex ℝ U) {s₀ : ℝ} (hs₀ : s₀ ∈ U) {κ τ : ℝ → ℝ} (hκ : ContDiffOn ℝ 1 κ U)
    (hκ_pos : ∀ s ∈ U, 0 < κ s) (hτ : ContinuousOn τ U) (p₀ : ℝ³) {t₀ n₀ b₀ : ℝ³}
    (hf₀ : IsRightHandedFrame3 t₀ n₀ b₀) :
    ∃ γ : ℝ → ℝ³, ContDiffOn ℝ 3 γ U ∧ (∀ s ∈ U, ‖deriv γ s‖ = 1) ∧ γ s₀ = p₀ ∧
      curveTangent γ s₀ = t₀ ∧ principalNormal γ s₀ = n₀ ∧ curveBinormal γ s₀ = b₀ ∧
      (∀ s ∈ U, frenetCurvature γ s = κ s) ∧ (∀ s ∈ U, frenetTorsion γ s = τ s) := by
  obtain ⟨F, hF_init, hF⟩ :=
    exists_frenetODE_open_convex hopen hconv hs₀ hκ.continuousOn hτ ![t₀, n₀, b₀]
  obtain ⟨hγ_hd, hγ_unit, hγ_κ, hγ_τ, hγ0, hT0, hN0, hB0⟩ :=
    bonnet_curve_from_frame hopen hconv hs₀ hκ_pos p₀ t₀ n₀ b₀ hF_init hF hf₀
  obtain ⟨hd0, hd1, hd2⟩ := frenetODE_components hF
  have hF1_c1 : ContDiffOn ℝ 1 (fun s ↦ F s 1) U := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨fun s hs ↦ (hd1 s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    refine (((hκ.continuousOn.smul fun s hs ↦ (hd0 s hs).continuousAt.continuousWithinAt).neg).add
      (hτ.smul fun s hs ↦ (hd2 s hs).continuousAt.continuousWithinAt)).congr fun s hs ↦ by
        simpa [neg_smul] using (hd1 s hs).deriv
  have hF0_c2 : ContDiffOn ℝ 2 (fun s ↦ F s 0) U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨fun s hs ↦ (hd0 s hs).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_smul_eucl hκ hF1_c1).congr fun s hs ↦ (hd0 s hs).deriv⟩
  have hγ_c3 : ContDiffOn ℝ 3 (fun t ↦ p₀ + ∫ s in s₀..t, F s 0) U := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨fun s hs ↦ (hγ_hd s hs).differentiableAt.differentiableWithinAt, by simp,
      hF0_c2.congr fun s hs ↦ (hγ_hd s hs).deriv⟩
  exact ⟨_, hγ_c3, hγ_unit, hγ0, hT0, hN0, hB0, hγ_κ, hγ_τ⟩

/-- **Fundamental Theorem of Space Curves — Existence (Bonnet's theorem)**: given an open interval
$(a, b)$ containing $t_0$, $C^n$ functions $\kappa, \tau : \mathbb{R} \to \mathbb{R}$ on $(a, b)$
with $\kappa(t) > 0$ for all $t \in (a, b)$, an initial point $x_0 \in \mathbb{R}^3$, and a
right-handed orthonormal frame $(t_1, n_1, b_1)$ in $\mathbb{R}^3$, there exists a $C^{n+2}$
unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ with curvature $\kappa$,
torsion $\tau$, initial position $\gamma(t_0) = x_0$, and initial Frenet frame
$(T_\gamma(t_0), N_\gamma(t_0), B_\gamma(t_0)) = (t_1, n_1, b_1)$. -/
theorem exists_unitSpeed_curve_on_Ioo {κ τ : ℝ → ℝ} {a b t₀ : ℝ} (n : ℕ) (ht₀ : t₀ ∈ Ioo a b)
    (hκ : ContDiffOn ℝ n κ (Ioo a b)) (hτ : ContDiffOn ℝ n τ (Ioo a b))
    (hκ_pos : ∀ t ∈ Ioo a b, 0 < κ t) (x₀ : ℝ³) {t₁ n₁ b₁ : ℝ³}
    (hf₀ : IsRightHandedFrame3 t₁ n₁ b₁) :
    ∃ γ : ℝ → ℝ³, ContDiffOn ℝ (n + 2 : ℕ) γ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1) ∧ (∀ t ∈ Ioo a b, frenetCurvature γ t = κ t) ∧
      (∀ t ∈ Ioo a b, frenetTorsion γ t = τ t) ∧ γ t₀ = x₀ ∧ curveTangent γ t₀ = t₁ ∧
      principalNormal γ t₀ = n₁ ∧ curveBinormal γ t₀ = b₁ := by
  obtain ⟨F, hF_init, hF⟩ := exists_frenetODE_open_convex isOpen_Ioo (convex_Ioo a b) ht₀
    hκ.continuousOn hτ.continuousOn ![t₁, n₁, b₁]
  have hF_cd := contDiffOn_frenetODE n isOpen_Ioo hκ hτ hF
  obtain ⟨hγ_hd, hγ_unit, hγ_κ, hγ_τ, hγ0, hT0, hN0, hB0⟩ :=
    bonnet_curve_from_frame isOpen_Ioo (convex_Ioo a b) ht₀ hκ_pos x₀ t₁ n₁ b₁ hF_init hF hf₀
  refine ⟨fun t ↦ x₀ + ∫ s in t₀..t, F s 0, ?_, hγ_unit, hγ_κ, hγ_τ, hγ0, hT0, hN0, hB0⟩
  rw [show ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun s hs ↦ (hγ_hd s hs).differentiableAt.differentiableWithinAt, by simp,
    (contDiffOn_pi.mp hF_cd 0).congr fun s hs ↦ (hγ_hd s hs).deriv⟩

/-- **Smooth Bonnet existence theorem on open intervals**: given smooth ($C^\infty$) functions
$\kappa, \tau : \mathbb{R} \to \mathbb{R}$ on $(a, b)$ with $\kappa > 0$ on $(a, b)$, an initial
point $x_0 \in \mathbb{R}^3$, and a right-handed orthonormal frame $(t_1, n_1, b_1)$ at
$t_0 \in (a, b)$, there exists a smooth ($C^\infty$) unit-speed space curve on $(a, b)$ realizing
$\kappa$, $\tau$, $x_0$, and $(t_1, n_1, b_1)$. -/
theorem exists_smooth_unitSpeed_curve_on_Ioo {κ τ : ℝ → ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hκ : ContDiffOn ℝ ∞ κ (Ioo a b)) (hτ : ContDiffOn ℝ ∞ τ (Ioo a b))
    (hκ_pos : ∀ t ∈ Ioo a b, 0 < κ t) (x₀ : ℝ³) {t₁ n₁ b₁ : ℝ³}
    (hf₀ : IsRightHandedFrame3 t₁ n₁ b₁) :
    ∃ γ : ℝ → ℝ³, ContDiffOn ℝ ∞ γ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1) ∧ (∀ t ∈ Ioo a b, frenetCurvature γ t = κ t) ∧
      (∀ t ∈ Ioo a b, frenetTorsion γ t = τ t) ∧ γ t₀ = x₀ ∧ curveTangent γ t₀ = t₁ ∧
      principalNormal γ t₀ = n₁ ∧ curveBinormal γ t₀ = b₁ :=
  exists_smooth_unitSpeed_curve_open_convex isOpen_Ioo (convex_Ioo a b) ht₀ hκ hτ hκ_pos x₀ hf₀

/-- **Global smooth Bonnet existence theorem on $\mathbb{R}$**: given globally smooth ($C^\infty$)
functions $\kappa, \tau : \mathbb{R} \to \mathbb{R}$ with $\kappa(t) > 0$ for all
$t \in \mathbb{R}$, a base time $t_0 \in \mathbb{R}$, an initial point $x_0 \in \mathbb{R}^3$, and
a right-handed orthonormal frame $(t_1, n_1, b_1)$, there exists a globally smooth ($C^\infty$)
unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ realizing $\kappa$, $\tau$, $x_0$, and
$(t_1, n_1, b_1)$ across all of $\mathbb{R}$. -/
theorem exists_smooth_unitSpeed_curve_univ {κ τ : ℝ → ℝ} (t₀ : ℝ)
    (hκ : ContDiff ℝ ∞ κ) (hτ : ContDiff ℝ ∞ τ)
    (hκ_pos : ∀ t : ℝ, 0 < κ t) (x₀ : ℝ³) {t₁ n₁ b₁ : ℝ³}
    (hf₀ : IsRightHandedFrame3 t₁ n₁ b₁) :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ ∞ γ ∧
      (∀ t : ℝ, ‖deriv γ t‖ = 1) ∧ (∀ t : ℝ, frenetCurvature γ t = κ t) ∧
      (∀ t : ℝ, frenetTorsion γ t = τ t) ∧ γ t₀ = x₀ ∧ curveTangent γ t₀ = t₁ ∧
      principalNormal γ t₀ = n₁ ∧ curveBinormal γ t₀ = b₁ := by
  obtain ⟨γ, hcd, hunit, hκ', hτ', h0, hT, hN, hB⟩ :=
    exists_smooth_unitSpeed_curve_open_convex isOpen_univ convex_univ (mem_univ t₀)
      hκ.contDiffOn hτ.contDiffOn (fun t _ ↦ hκ_pos t) x₀ hf₀
  exact ⟨γ, contDiffOn_univ.mp hcd, fun t ↦ hunit t (mem_univ t),
    fun t ↦ hκ' t (mem_univ t), fun t ↦ hτ' t (mem_univ t), h0, hT, hN, hB⟩

/-- **Positive non-vacuity witness**: there exists a smooth unit-speed curve on $(-1, 1)$ through
the origin realizing the non-constant prescribed curvature $\kappa(t) = 1 + t^2$ and non-constant
prescribed torsion $\tau(t) = t$. -/
theorem exists_smooth_unitSpeed_curve_prescribed :
    ∃ γ : ℝ → ℝ³, ContDiffOn ℝ ∞ γ (Ioo (-1) 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, ‖deriv γ t‖ = 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, frenetCurvature γ t = 1 + t ^ 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, frenetTorsion γ t = t) ∧ γ 0 = 0 := by
  obtain ⟨γ, hcd, hunit, hκ, hτ, h0, _, _, _⟩ :=
    exists_smooth_unitSpeed_curve_on_Ioo (κ := fun t ↦ 1 + t ^ 2) (τ := fun t ↦ t)
      (a := -1) (b := 1) (t₀ := 0) ⟨by norm_num, by norm_num⟩
      (contDiff_const.add (contDiff_id.pow 2)).contDiffOn
      contDiff_id.contDiffOn (fun t _ ↦ by positivity) 0 isRightHandedFrame3_basisFun
  exact ⟨γ, hcd, hunit, hκ, hτ, h0⟩

/-- **Chirality witness**: there exist two smooth unit-speed space curves on $(-1, 1)$ that are
congruent under an ambient Euclidean rigid motion (`AreCongruentOn`) yet not directly congruent
(`¬ AreDirectCongruentOn`). -/
theorem exists_areCongruentOn_not_areDirectCongruentOn :
    ∃ γ₁ γ₂ : ℝ → ℝ³, ContDiffOn ℝ ∞ γ₁ (Ioo (-1) 1) ∧ ContDiffOn ℝ ∞ γ₂ (Ioo (-1) 1) ∧
      AreCongruentOn γ₁ γ₂ (Ioo (-1) 1) ∧ ¬ AreDirectCongruentOn γ₁ γ₂ (Ioo (-1) 1) := by
  obtain ⟨γ, hcd, hunit, hκ, hτ, _⟩ := exists_smooth_unitSpeed_curve_prescribed
  have hη_cd : ContDiffOn ℝ ∞ (fun s ↦ reflectionZ (γ s) + 0) (Ioo (-1) 1) :=
    (reflectionZ.toContinuousLinearMap.contDiff.comp_contDiffOn hcd).add contDiffOn_const
  refine ⟨γ, fun s ↦ reflectionZ (γ s) + 0, hcd, hη_cd, ⟨reflectionZ, 0, fun _ _ ↦ rfl⟩, ?_⟩
  intro hdir
  have hτ_eq := ((areDirectCongruentOn_Ioo_iff (hcd.of_le (by simp)) (hη_cd.of_le (by simp))
    hunit (fun t ht ↦ by rw [deriv_linearIsometry_add_const, reflectionZ.norm_map, hunit t ht])
    (fun t ht ↦ by rw [hκ t ht]; positivity)).mp hdir).2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [isIndirectIsometry3_reflectionZ.frenetTorsion_rigidMotion,
    hτ (1 / 2) ⟨by norm_num, by norm_num⟩] at hτ_eq
  linarith

/-- **Negative sharpness witness**: no curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ can realize
strictly negative prescribed Frenet curvature $\kappa_\gamma(t) = -1$ on $(0, 1)$. -/
theorem not_exists_curve_frenetCurvature_eq_neg_one :
    ¬ ∃ γ : ℝ → ℝ³, ∀ t ∈ Ioo (0 : ℝ) 1, frenetCurvature γ t = -1 := fun ⟨γ, hγ⟩ ↦ by
  linarith [hγ (1 / 2) ⟨by norm_num, by norm_num⟩, frenetCurvature_nonneg γ (1 / 2)]

end BonnetExistence

end InnerProductGeometry
