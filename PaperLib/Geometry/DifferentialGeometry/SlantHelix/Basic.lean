module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Mathlib.Data.List.TFAE

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Slant Helices, Normal Geodesic Curvature, and Izumiya–Takeuchi / Menninger Characterizations

This module introduces `IsSlantHelixOn`, `IsProperSlantHelixOn`, `normalGeodesicCurvature`, and
`menningerVector` for curves in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$), together with
monotonicity, rigid-motion invariance, the Izumiya–Takeuchi characterization, and Menninger's
three-way characterization.

## Main declarations

- `InnerProductGeometry.IsSlantHelixOn`, `InnerProductGeometry.IsProperSlantHelixOn`,
  `InnerProductGeometry.normalGeodesicCurvature`,
  `InnerProductGeometry.normalGeodesicCurvature_eq_rpow`,
  `InnerProductGeometry.normalGeodesicCurvature_rigidMotion_of_det_one`.
- `InnerProductGeometry.isSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const`,
  `InnerProductGeometry.isProperSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const_ne_zero`.
- `InnerProductGeometry.menningerVector`,
  `InnerProductGeometry.hasDerivAt_menningerVector_eq_zero_of_neg`,
  `InnerProductGeometry.hasDerivAt_menningerVector_neg_eq_zero_of_pos`,
  `InnerProductGeometry.isProperSlantHelixOn_Ioo_tfae`.

## References

* Cetin Camci, Levent Kula, Mesut Altinok, *On Spherical Slant Helices in Euclidean 3-Space*,
  arXiv:1308.5532 (2013) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

section SlantHelices

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private analytic and Frenet regularity helpers -/

private lemma apply_eq_of_hasDerivAt_zero_Ioo_sh {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma mem_uIcc_Ioo {a b t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hs : s ∈ uIcc t₁ t₂) : s ∈ Ioo a b :=
  ⟨lt_of_lt_of_le (lt_min ht₁.1 ht₂.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₁.2 ht₂.2)⟩

private lemma contDiffAt_cross3 {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ cross3 (f s) (g s)) t := by
  have hfi := contDiffAt_euclidean.mp hf; have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_; fin_cases i
  · simpa [cross3_apply_zero] using ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simpa [cross3_apply_one] using ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simpa [cross3_apply_two] using ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma eventually_frenet_regular_3 {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ∀ᶠ s in nhds t, ContDiffAt ℝ 3 γ s ∧ deriv γ s ≠ 0 ∧ curveNormalAccel γ s ≠ 0 := by
  have hd1 := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 := hd1.derivWithin (m := 1) (by norm_num)
  have hW := (contDiffAt_cross3 (hd1.of_le (by norm_num)) hd2).continuousAt
  have hW0 : cross3 (deriv γ t) (deriv (deriv γ) t) ≠ 0 := by
    rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  filter_upwards [hγ.eventually (by simp), hd1.continuousAt.eventually_ne hreg,
    hW.eventually_ne hW0] with s hs3 hs_reg hs_W
  exact ⟨hs3, hs_reg, (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hs_reg).mpr
    (by simpa only [← cross3_def] using hs_W)⟩

private lemma contDiffAt_frenetCurvature {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContDiffAt ℝ 1 (frenetCurvature γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 := hd1.derivWithin (m := 1) (by norm_num)
  have hW0 : cross3 (deriv γ t) (deriv (deriv γ) t) ≠ 0 := by
    rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  rw [show frenetCurvature γ = fun s ↦ ‖cross3 (deriv γ s) (deriv (deriv γ) s)‖ /
      ‖deriv γ s‖ ^ 3 from funext fun s ↦ by
        rw [frenetCurvature_eq_norm_crossProduct_div, cross3_def]]
  exact ((contDiffAt_cross3 (hd1.of_le (m := 1) (by norm_num)) hd2).norm ℝ hW0).div
    (((hd1.of_le (m := 1) (by norm_num)).norm ℝ hreg).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))

private lemma contDiffAt_frenetTorsion {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContDiffAt ℝ 1 (frenetTorsion γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 := hγ.derivWithin (m := 3) (by norm_num)
  have hd2 := hd1.derivWithin (m := 2) (by norm_num)
  have hd3 := hd2.derivWithin (m := 1) (by norm_num)
  have hW := contDiffAt_cross3 (hd1.of_le (m := 1) (by norm_num)) (hd2.of_le (m := 1) (by norm_num))
  have hW0 : cross3 (deriv γ t) (deriv (deriv γ) t) ≠ 0 := by
    rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  refine ((hW.inner ℝ hd3).div ((hW.norm ℝ hW0).pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW0))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_frenet_regular_3 (hγ.of_le (by norm_num)) hreg hacc] with s
    ⟨hs3, hsreg, hsacc⟩
  simpa only [← cross3_def, Pi.div_apply, Pi.pow_apply] using
    frenetTorsion_eq_inner_crossProduct_div hs3 hsreg hsacc

/-! ### Part 1: Slant Helices, Proper Slant Helices, and Normal Geodesic Curvature -/

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a **slant helix** on $s \subseteq \mathbb{R}$
if $\kappa_\gamma > 0$ on $s$ and $\langle N_\gamma(t), u \rangle = c$ on $s$ for some unit vector
$u$ and $c \in \mathbb{R}$. -/
def IsSlantHelixOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, 0 < frenetCurvature γ t) ∧
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ t ∈ s, ⟪principalNormal γ t, u⟫ = c

/-- Definitional unfolding of `InnerProductGeometry.IsSlantHelixOn`. -/
lemma isSlantHelixOn_def (γ : ℝ → ℝ³) (s : Set ℝ) : IsSlantHelixOn γ s =
    ((∀ t ∈ s, 0 < frenetCurvature γ t) ∧
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ t ∈ s, ⟪principalNormal γ t, u⟫ = c) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsSlantHelixOn`. -/
@[simp, grind =] lemma isSlantHelixOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} : IsSlantHelixOn γ s ↔
    (∀ t ∈ s, 0 < frenetCurvature γ t) ∧
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ t ∈ s, ⟪principalNormal γ t, u⟫ = c := by rfl

/-- Restriction of a slant helix to a subset remains a slant helix. -/
theorem IsSlantHelixOn.mono {γ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : IsSlantHelixOn γ s₂) (hsub : s₁ ⊆ s₂) : IsSlantHelixOn γ s₁ :=
  ⟨fun t ht ↦ h.1 t (hsub ht), h.2.imp fun _ ⟨hu, c, hc⟩ ↦ ⟨hu, c, fun t ht ↦ hc t (hsub ht)⟩⟩

/-- Every parameter of a slant helix on $s$ has strictly positive Frenet curvature. -/
theorem IsSlantHelixOn.frenetCurvature_pos {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsSlantHelixOn γ s) {t : ℝ} (ht : t ∈ s) : 0 < frenetCurvature γ t := h.1 t ht

/-- Ambient Euclidean rigid motions preserve `InnerProductGeometry.IsSlantHelixOn`. -/
theorem IsSlantHelixOn.rigidMotion {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsSlantHelixOn γ s) (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t)
    (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (b : ℝ³) : IsSlantHelixOn (fun t ↦ Q (γ t) + b) s := by
  rcases h with ⟨hκ, u, hu, c, hc⟩
  exact ⟨fun t ht ↦ (frenetCurvature_rigidMotion Q b (hγ t ht)).symm ▸ hκ t ht, Q u,
    by simpa [Q.norm_map] using hu, c, fun t ht ↦ by
      rw [principalNormal_rigidMotion Q b (hγ t ht), Q.inner_map_map]; exact hc t ht⟩

/-- Equivalence of `InnerProductGeometry.IsSlantHelixOn` under isometric automorphisms. -/
theorem isSlantHelixOn_rigidMotion_iff {γ : ℝ → ℝ³} {s : Set ℝ}
    (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (b : ℝ³) :
    IsSlantHelixOn (fun t ↦ Q (γ t) + b) s ↔ IsSlantHelixOn γ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rigidMotion hγ Q.toLinearIsometry b⟩
  have hγ' : ∀ t ∈ s, ContDiffAt ℝ 2 (fun r ↦ Q (γ r) + b) t := fun t ht ↦
    (Q.toContinuousLinearMap.contDiff.contDiffAt.comp t (hγ t ht)).add contDiffAt_const
  convert h.rigidMotion hγ' Q.symm.toLinearIsometry (-Q.symm b) using 1; ext t i; simp

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a **proper slant helix** on $s \subseteq
\mathbb{R}$ if $\kappa_\gamma > 0$ on $s$ and $\langle N_\gamma(t), u \rangle = c \neq 0$ on $s$
for some unit vector $u$. -/
def IsProperSlantHelixOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, 0 < frenetCurvature γ t) ∧
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ s, ⟪principalNormal γ t, u⟫ = c

/-- Definitional unfolding of `InnerProductGeometry.IsProperSlantHelixOn`. -/
lemma isProperSlantHelixOn_def (γ : ℝ → ℝ³) (s : Set ℝ) : IsProperSlantHelixOn γ s =
    ((∀ t ∈ s, 0 < frenetCurvature γ t) ∧
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ s, ⟪principalNormal γ t, u⟫ = c) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsProperSlantHelixOn`. -/
@[simp, grind =] lemma isProperSlantHelixOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsProperSlantHelixOn γ s ↔ (∀ t ∈ s, 0 < frenetCurvature γ t) ∧
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ s, ⟪principalNormal γ t, u⟫ = c := by rfl

/-- Restriction of a proper slant helix to a subset remains a proper slant helix. -/
theorem IsProperSlantHelixOn.mono {γ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : IsProperSlantHelixOn γ s₂) (hsub : s₁ ⊆ s₂) : IsProperSlantHelixOn γ s₁ :=
  ⟨fun t ht ↦ h.1 t (hsub ht),
    h.2.imp fun _ ⟨hu, c, hc0, hc⟩ ↦ ⟨hu, c, hc0, fun t ht ↦ hc t (hsub ht)⟩⟩

/-- Every proper slant helix is in particular a slant helix. -/
theorem IsProperSlantHelixOn.isSlantHelixOn {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsProperSlantHelixOn γ s) : IsSlantHelixOn γ s :=
  ⟨h.1, h.2.imp fun _ ⟨hu, c, _, hc⟩ ↦ ⟨hu, c, hc⟩⟩

/-- Every parameter of a proper slant helix on $s$ has strictly positive Frenet curvature. -/
theorem IsProperSlantHelixOn.frenetCurvature_pos {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsProperSlantHelixOn γ s) {t : ℝ} (ht : t ∈ s) : 0 < frenetCurvature γ t := h.1 t ht

/-- Ambient Euclidean rigid motions preserve `InnerProductGeometry.IsProperSlantHelixOn`. -/
theorem IsProperSlantHelixOn.rigidMotion {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsProperSlantHelixOn γ s) (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t)
    (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (b : ℝ³) : IsProperSlantHelixOn (fun t ↦ Q (γ t) + b) s := by
  rcases h with ⟨hκ, u, hu, c, hc0, hc⟩
  exact ⟨fun t ht ↦ (frenetCurvature_rigidMotion Q b (hγ t ht)).symm ▸ hκ t ht, Q u,
    by simpa [Q.norm_map] using hu, c, hc0, fun t ht ↦ by
      rw [principalNormal_rigidMotion Q b (hγ t ht), Q.inner_map_map]; exact hc t ht⟩

/-- Equivalence of `InnerProductGeometry.IsProperSlantHelixOn` under isometric automorphisms. -/
theorem isProperSlantHelixOn_rigidMotion_iff {γ : ℝ → ℝ³} {s : Set ℝ}
    (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (b : ℝ³) :
    IsProperSlantHelixOn (fun t ↦ Q (γ t) + b) s ↔ IsProperSlantHelixOn γ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rigidMotion hγ Q.toLinearIsometry b⟩
  have hγ' : ∀ t ∈ s, ContDiffAt ℝ 2 (fun r ↦ Q (γ r) + b) t := fun t ht ↦
    (Q.toContinuousLinearMap.contDiff.contDiffAt.comp t (hγ t ht)).add contDiffAt_const
  convert h.rigidMotion hγ' Q.symm.toLinearIsometry (-Q.symm b) using 1; ext t i; simp

/-- The **normal geodesic curvature** $\sigma_\gamma(t) = \frac{\kappa_\gamma(t)^2}
{\|\gamma'(t)\| (\kappa_\gamma(t)^2 + \tau_\gamma(t)^2)^{3/2}} (\tau_\gamma / \kappa_\gamma)'(t)$.
-/
noncomputable def normalGeodesicCurvature (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  (frenetCurvature γ t ^ 2 /
      (‖deriv γ t‖ * (frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) *
        √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) *
    deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t

/-- Definitional unfolding of `InnerProductGeometry.normalGeodesicCurvature`. -/
lemma normalGeodesicCurvature_def (γ : ℝ → ℝ³) (t : ℝ) : normalGeodesicCurvature γ t =
    (frenetCurvature γ t ^ 2 /
        (‖deriv γ t‖ * (frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) *
          √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) *
      deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t := by rfl

/-- The normal geodesic curvature of a constant space curve vanishes at every parameter. -/
@[simp] lemma normalGeodesicCurvature_const (x : ℝ³) (t : ℝ) :
    normalGeodesicCurvature (fun _ ↦ x) t = 0 := by simp [normalGeodesicCurvature_def]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * √x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hxpos, Real.rpow_one,
      Real.sqrt_eq_rpow, one_div]

/-- Real-power (`3 / 2`) form of `InnerProductGeometry.normalGeodesicCurvature`. -/
theorem normalGeodesicCurvature_eq_rpow (γ : ℝ → ℝ³) (t : ℝ) :
    normalGeodesicCurvature γ t = (frenetCurvature γ t ^ 2 /
        (‖deriv γ t‖ * (frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) ^ ((3 : ℝ) / 2))) *
      deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t := by
  rw [normalGeodesicCurvature_def, rpow_three_halves_eq_mul_sqrt (by positivity), mul_assoc]

/-- Proper Euclidean rigid motions ($\det \rho = 1$) preserve `normalGeodesicCurvature`. -/
theorem normalGeodesicCurvature_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    normalGeodesicCurvature (fun s ↦ ρ (γ s) + c) t = normalGeodesicCurvature γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hev : (fun s ↦ frenetTorsion (fun r ↦ ρ (γ r) + c) s /
        frenetCurvature (fun r ↦ ρ (γ r) + c) s) =ᶠ[nhds t]
      fun s ↦ frenetTorsion γ s / frenetCurvature γ s := by
    filter_upwards [eventually_frenet_regular_3 hγ hreg hacc] with s ⟨hs3, hsreg, hsacc⟩
    have hc := frenetCurvature_rigidMotion ρ.toLinearIsometry c (hs3.of_le (by norm_num))
    change frenetCurvature (fun r ↦ ρ (γ r) + c) s = frenetCurvature γ s at hc
    rw [frenetTorsion_rigidMotion_of_det_one hdet c hs3 hsreg hsacc, hc]
  have hd_norm : ‖deriv (fun s ↦ ρ (γ s) + c) t‖ = ‖deriv γ t‖ := by
    have hd := ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiableAt (by norm_num)).hasDerivAt).add_const c).deriv
    change deriv (fun s ↦ ρ (γ s) + c) t = ρ (deriv γ t) at hd; rw [hd, ρ.norm_map]
  have hc0 := frenetCurvature_rigidMotion ρ.toLinearIsometry c (hγ.of_le (by norm_num))
  change frenetCurvature (fun r ↦ ρ (γ r) + c) t = frenetCurvature γ t at hc0
  rw [normalGeodesicCurvature_def, normalGeodesicCurvature_def, hc0,
    frenetTorsion_rigidMotion_of_det_one hdet c hγ hreg hacc, hd_norm, hev.deriv_eq]

/-! ### Part 2: The Izumiya–Takeuchi Characterization -/

private noncomputable def normalTangentVec (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  (√(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))⁻¹ •
    ((-frenetCurvature γ t) • curveTangent γ t + frenetTorsion γ t • curveBinormal γ t)

private noncomputable def normalBinormalVec (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  (√(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))⁻¹ •
    (frenetTorsion γ t • curveTangent γ t + frenetCurvature γ t • curveBinormal γ t)

private lemma isRightHandedFrame3_normalFrame {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) :
    IsRightHandedFrame3 (principalNormal γ t) (normalTangentVec γ t) (normalBinormalVec γ t) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  set w : ℝ := √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2)
  have hw2 : w ^ 2 = frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2 := Real.sq_sqrt (by positivity)
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  rw [isRightHandedFrame3_iff]
  refine ⟨hf.norm_n, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq, normalTangentVec]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      hf.inner_t_t, hf.inner_t_b, hf.inner_b_t, hf.inner_b_b, mul_zero, add_zero, zero_add,
      mul_one]
    change w⁻¹ * (-frenetCurvature γ t * (w⁻¹ * -frenetCurvature γ t) +
      frenetTorsion γ t * (w⁻¹ * frenetTorsion γ t)) = 1
    field_simp [hwpos.ne']; nlinarith [hw2]
  · simp only [normalTangentVec, real_inner_smul_right, inner_add_right, hf.inner_n_t,
      hf.inner_n_b, mul_zero, add_zero]
  · rw [normalBinormalVec, normalTangentVec, cross3_smul_right, cross3_add_right,
      cross3_smul_right, cross3_smul_right, hf.cross3_n_t, hf.cross3_n_b]
    congr 1; module

private lemma principalNormal_deriv_eq_normalTangentVec {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (principalNormal γ)
      ((‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2)) •
        normalTangentVec γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hw : 0 < √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  refine (hasDerivAt_principalNormal hγ hreg hacc).congr_deriv ?_
  rw [normalTangentVec, smul_smul, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one, smul_add, smul_smul,
    smul_smul, mul_neg, neg_smul]

private lemma hasDerivAt_normalFrame {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (normalTangentVec γ)
        ((‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) *
            normalGeodesicCurvature γ t) • normalBinormalVec γ t -
          (‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2)) •
            principalNormal γ t) t ∧
      HasDerivAt (normalBinormalVec γ)
        (-(‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) *
            normalGeodesicCurvature γ t) • normalTangentVec γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ3 := hγ.of_le (m := 3) (by norm_num)
  have hκ_diff := (contDiffAt_frenetCurvature hγ3 hκ).differentiableAt one_ne_zero
  have hτ_diff := (contDiffAt_frenetTorsion hγ hκ).differentiableAt one_ne_zero
  have hw2_pos : 0 < frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2 := by positivity
  have hw_pos : 0 < √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) :=
    Real.sqrt_pos.mpr hw2_pos
  let w : ℝ → ℝ := fun s ↦ √(frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2)
  have hw_deriv : DifferentiableAt ℝ w t := ((hκ_diff.pow 2).add (hτ_diff.pow 2)).sqrt hw2_pos.ne'
  let α : ℝ → ℝ := fun s ↦ -frenetCurvature γ s / w s
  let β : ℝ → ℝ := fun s ↦ frenetTorsion γ s / w s
  have hα_deriv : DifferentiableAt ℝ α t := hκ_diff.neg.div hw_deriv hw_pos.ne'
  have hβ_deriv : DifferentiableAt ℝ β t := hτ_diff.div hw_deriv hw_pos.ne'
  have hTN_eq : normalTangentVec γ = fun s ↦ α s • curveTangent γ s + β s • curveBinormal γ s :=
    by ext s i; simp [normalTangentVec, α, β, w, div_eq_inv_mul, smul_add, smul_smul]
  have hSN_eq : normalBinormalVec γ = fun s ↦ β s • curveTangent γ s - α s • curveBinormal γ s :=
    by ext s i; simp [normalBinormalVec, α, β, w, div_eq_inv_mul, smul_add, smul_smul,
      sub_eq_add_neg, add_comm]
  have hT_has := hasDerivAt_curveTangent (hγ.of_le (by norm_num)) hreg
  have hB_has := hasDerivAt_curveBinormal hγ3 hreg hacc
  have hαβ_sq : ∀ᶠ s in nhds t, α s ^ 2 + β s ^ 2 = 1 := by
    filter_upwards [eventually_frenet_regular_3 hγ3 hreg hacc] with s ⟨_, hsreg, hsacc⟩
    have hsκ : 0 < frenetCurvature γ s := frenetCurvature_pos_iff.mpr ⟨hsreg, hsacc⟩
    have hsw2 : 0 < frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2 := by positivity
    dsimp [α, β, w]
    rw [div_pow, div_pow, Real.sq_sqrt hsw2.le, ← add_div, neg_sq, div_self hsw2.ne']
  have hαβ_t : α t ^ 2 + β t ^ 2 = 1 := hαβ_sq.self_of_nhds
  have hαβ_orth : α t * deriv α t + β t * deriv β t = 0 := by
    have hsum := ((hα_deriv.hasDerivAt.pow 2).add (hβ_deriv.hasDerivAt.pow 2)).unique
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hαβ_sq)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hsum; linarith
  have hquot_eq : (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) =ᶠ[nhds t]
      fun s ↦ -β s / α s := by
    filter_upwards [eventually_frenet_regular_3 hγ3 hreg hacc] with s ⟨_, hsreg, hsacc⟩
    have hsκ : 0 < frenetCurvature γ s := frenetCurvature_pos_iff.mpr ⟨hsreg, hsacc⟩
    have hsw : w s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp [α, β, w]; field_simp [hsκ.ne', hsw]
  have hα0 : α t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hκ.ne') hw_pos.ne'
  set k : ℝ := ‖deriv γ t‖ * w t * normalGeodesicCurvature γ t
  have hw0 : w t ≠ 0 := hw_pos.ne'
  have hw2_sq : w t ^ 2 = frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2 := Real.sq_sqrt hw2_pos.le
  have hαβ_det : deriv α t * β t - deriv β t * α t = k := by
    have hd := (hβ_deriv.hasDerivAt.neg.div hα_deriv.hasDerivAt hα0).deriv
    change deriv (fun s ↦ -β s / α s) t = (-deriv β t * α t - -β t * deriv α t) / α t ^ 2 at hd
    change _ = ‖deriv γ t‖ * w t * normalGeodesicCurvature γ t
    rw [normalGeodesicCurvature_def, hquot_eq.deriv_eq, hd]
    have hα_sq : α t ^ 2 = frenetCurvature γ t ^ 2 / (frenetCurvature γ t ^ 2 +
        frenetTorsion γ t ^ 2) := by dsimp [α]; rw [div_pow, neg_sq, hw2_sq]
    change _ = ‖deriv γ t‖ * w t * (frenetCurvature γ t ^ 2 /
      (‖deriv γ t‖ * (frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) * w t) * _)
    rw [hα_sq]; field_simp [norm_ne_zero_iff.mpr hreg, hw0, hw2_pos.ne', hκ.ne']; ring
  have hdα : deriv α t = k * β t := by
    linear_combination -deriv α t * hαβ_t + α t * hαβ_orth + β t * hαβ_det
  have hdβ : deriv β t = -(k * α t) := by
    linear_combination -deriv β t * hαβ_t + β t * hαβ_orth - α t * hαβ_det
  have hN1 : α t * (‖deriv γ t‖ * frenetCurvature γ t) -
      β t * (‖deriv γ t‖ * frenetTorsion γ t) = -(‖deriv γ t‖ * w t) := by
    dsimp [α, β]; field_simp [hw0]; nlinarith [hw2_sq]
  have hN2 : β t * (‖deriv γ t‖ * frenetCurvature γ t) +
      α t * (‖deriv γ t‖ * frenetTorsion γ t) = 0 := by dsimp [α, β]; field_simp [hw0]; ring
  have hTN_exp : normalTangentVec γ t = α t • curveTangent γ t + β t • curveBinormal γ t := by
    rw [hTN_eq]
  have hSN_exp : normalBinormalVec γ t = β t • curveTangent γ t - α t • curveBinormal γ t := by
    rw [hSN_eq]
  constructor
  · have h_has := ((hα_deriv.hasDerivAt.smul hT_has).add (hβ_deriv.hasDerivAt.smul hB_has))
    change HasDerivAt (fun s ↦ α s • curveTangent γ s + β s • curveBinormal γ s) _ t at h_has
    rw [← hTN_eq] at h_has; refine h_has.congr_deriv ?_
    rw [hdα, hdβ, hSN_exp, sub_eq_add_neg, ← neg_smul]
    change _ = k • (β t • curveTangent γ t - α t • curveBinormal γ t) +
      (-(‖deriv γ t‖ * w t)) • principalNormal γ t
    rw [← hN1]; module
  · have h_has := ((hβ_deriv.hasDerivAt.smul hT_has).sub (hα_deriv.hasDerivAt.smul hB_has))
    change HasDerivAt (fun s ↦ β s • curveTangent γ s - α s • curveBinormal γ s) _ t at h_has
    rw [← hSN_eq] at h_has; refine h_has.congr_deriv ?_; rw [hdα, hdβ, hTN_exp]
    have h0 : (β t * (‖deriv γ t‖ * frenetCurvature γ t) +
        α t * (‖deriv γ t‖ * frenetTorsion γ t)) • principalNormal γ t = 0 := by
      rw [hN2, zero_smul]
    calc
      (β t • ((‖deriv γ t‖ * frenetCurvature γ t) • principalNormal γ t) +
          -(k * α t) • curveTangent γ t) -
        (α t • (-(‖deriv γ t‖ * frenetTorsion γ t) • principalNormal γ t) +
          (k * β t) • curveBinormal γ t)
        = -k • (α t • curveTangent γ t + β t • curveBinormal γ t) +
            (β t * (‖deriv γ t‖ * frenetCurvature γ t) +
              α t * (‖deriv γ t‖ * frenetTorsion γ t)) • principalNormal γ t := by module
      _ = -k • (α t • curveTangent γ t + β t • curveBinormal γ t) := by rw [h0, add_zero]

private lemma slant_helix_normalFrame_inner {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 4 γ (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    {u : ℝ³} (hu1 : ‖u‖ = 1) {c : ℝ} (hc : ∀ t ∈ Ioo a b, ⟪principalNormal γ t, u⟫ = c) :
    (∀ t ∈ Ioo a b, ⟪normalTangentVec γ t, u⟫ = 0) ∧
      ∃ d : ℝ, d ≠ 0 ∧ ∀ t ∈ Ioo a b,
        ⟪normalBinormalVec γ t, u⟫ = d ∧ normalGeodesicCurvature γ t * d = c := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hTN_zero : ∀ s ∈ Ioo a b, ⟪normalTangentVec γ s, u⟫ = 0 := fun s hs ↦ by
    have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
    obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hin := (principalNormal_deriv_eq_normalTangentVec (hγs.of_le (by norm_num))
      (hκ s hs)).inner ℝ (hasDerivAt_const s u)
    rw [inner_zero_right, zero_add, real_inner_smul_left] at hin
    have h0 := hin.unique ((hasDerivAt_const s c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hs) hc))
    have hw : 0 < frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2 := by have := hκ s hs; positivity
    exact (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (norm_ne_zero_iff.mpr hregs) (Real.sqrt_pos.mpr hw).ne')
  have hSN_has : ∀ s ∈ Ioo a b, HasDerivAt (fun q ↦ ⟪normalBinormalVec γ q, u⟫) 0 s :=
    fun s hs ↦ by
      have hS := (hasDerivAt_normalFrame (hγ.contDiffAt (hopen.mem_nhds hs)) (hκ s hs)).2
      simpa [real_inner_smul_left, hTN_zero s hs] using hS.inner ℝ (hasDerivAt_const s u)
  let d : ℝ := ⟪normalBinormalVec γ t₀, u⟫
  have hSN_const : ∀ s ∈ Ioo a b, ⟪normalBinormalVec γ s, u⟫ = d :=
    fun s hs ↦ apply_eq_of_hasDerivAt_zero_Ioo_sh hSN_has hs ht₀
  have hrel : ∀ s ∈ Ioo a b, normalGeodesicCurvature γ s * d = c := fun s hs ↦ by
    have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
    obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hin := (hasDerivAt_normalFrame hγs (hκ s hs)).1.inner ℝ (hasDerivAt_const s u)
    rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hSN_const s hs, hc s hs] at hin
    have h0 := hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hs) hTN_zero))
    have hw : 0 < frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2 := by have := hκ s hs; positivity
    have hpos : ‖deriv γ s‖ * √(frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2) ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hregs) (Real.sqrt_pos.mpr hw).ne'
    linarith [(mul_eq_zero.mp (by linarith :
      (‖deriv γ s‖ * √(frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2)) *
        (normalGeodesicCurvature γ s * d - c) = 0)).resolve_left hpos]
  have hd_ne : d ≠ 0 := by
    have hf := isRightHandedFrame3_normalFrame (hκ t₀ ht₀)
    have hexp := hf.eq_inner_smul_add u
    rw [hc t₀ ht₀, hTN_zero t₀ ht₀, zero_smul, add_zero] at hexp
    change u = c • principalNormal γ t₀ + d • normalBinormalVec γ t₀ at hexp
    have hcd : c ^ 2 + d ^ 2 = 1 := by
      have hnorm : ‖u‖ ^ 2 = c ^ 2 + d ^ 2 := by
        nth_rw 1 [hexp]; rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hf.inner_t_t, hf.inner_t_b, hf.inner_b_t, hf.inner_b_b]; ring
      rw [hu1, one_pow] at hnorm; exact hnorm.symm
    intro hd0; have hc0 : c = 0 := by simpa [hd0] using (hrel t₀ ht₀).symm
    rw [hd0, hc0] at hcd; norm_num at hcd
  exact ⟨hTN_zero, d, hd_ne, fun t ht ↦ ⟨hSN_const t ht, hrel t ht⟩⟩

private lemma normalBinormalVec_add_const_smul_principalNormal_const {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) {σ₀ : ℝ}
    (hσ : ∀ t ∈ Ioo a b, normalGeodesicCurvature γ t = σ₀) :
    ∀ t ∈ Ioo a b, σ₀ • principalNormal γ t + normalBinormalVec γ t =
      σ₀ • principalNormal γ ((a + b) / 2) + normalBinormalVec γ ((a + b) / 2) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hW_has : ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ σ₀ • principalNormal γ r + normalBinormalVec γ r) 0 s := fun s hs ↦ by
    have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
    have hN := principalNormal_deriv_eq_normalTangentVec (hγs.of_le (by norm_num)) (hκ s hs)
    have hS := (hasDerivAt_normalFrame hγs (hκ s hs)).2
    refine ((hN.const_smul σ₀).add hS).congr_deriv ?_
    rw [hσ s hs, smul_smul, neg_smul, mul_comm σ₀, add_neg_cancel]
  intro t ht; exact apply_eq_of_hasDerivAt_zero_Ioo_sh hW_has ht ht₀

/-- **Izumiya–Takeuchi characterization of slant helices** on $(a, b)$: $\gamma$ is a slant
helix on $(a, b)$ iff $\sigma_\gamma$ is constant on $(a, b)$. -/
theorem isSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    IsSlantHelixOn γ (Ioo a b) ↔
      ∃ σ₀ : ℝ, ∀ t ∈ Ioo a b, normalGeodesicCurvature γ t = σ₀ := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun ⟨_, u, hu1, c, hc⟩ ↦ ?_, fun ⟨σ₀, hσ⟩ ↦ ?_⟩
  · obtain ⟨_, d, hd_ne, hrel⟩ := slant_helix_normalFrame_inner hab hγ hκ hu1 hc
    exact ⟨c / d, fun t ht ↦ (eq_div_iff hd_ne).mpr (hrel t ht).2⟩
  · have hW_const := normalBinormalVec_add_const_smul_principalNormal_const hab hγ hκ hσ
    let W₀ : ℝ³ := σ₀ • principalNormal γ t₀ + normalBinormalVec γ t₀
    have hf₀ := isRightHandedFrame3_normalFrame (hκ t₀ ht₀)
    have hW₀_norm : ‖W₀‖ = √(σ₀ ^ 2 + 1) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
      simp only [W₀, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hf₀.inner_t_t, hf₀.inner_t_b, hf₀.inner_b_t, hf₀.inner_b_b]; ring
    have hW₀_ne : W₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, hW₀_norm]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
    refine ⟨hκ, ‖W₀‖⁻¹ • W₀, ?_, σ₀ / √(σ₀ ^ 2 + 1), fun t ht ↦ ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hW₀_ne)]
    · have ht_eq : W₀ = σ₀ • principalNormal γ t + normalBinormalVec γ t := (hW_const t ht).symm
      have hft := isRightHandedFrame3_normalFrame (hκ t ht)
      rw [real_inner_smul_right, hW₀_norm, ht_eq, inner_add_right, real_inner_smul_right,
        hft.inner_t_t, hft.inner_t_b, mul_one, add_zero]; ring

/-- **Izumiya–Takeuchi characterization of proper slant helices** on $(a, b)$: $\gamma$ is a
proper slant helix on $(a, b)$ iff $\sigma_\gamma$ is a nonzero constant on $(a, b)$. -/
theorem isProperSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const_ne_zero {γ : ℝ → ℝ³}
    {a b : ℝ} (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    IsProperSlantHelixOn γ (Ioo a b) ↔
      ∃ σ₀ : ℝ, σ₀ ≠ 0 ∧ ∀ t ∈ Ioo a b, normalGeodesicCurvature γ t = σ₀ := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun ⟨_, u, hu1, c, hc0, hc⟩ ↦ ?_, fun ⟨σ₀, hσ0, hσ⟩ ↦ ?_⟩
  · obtain ⟨_, d, hd_ne, hrel⟩ := slant_helix_normalFrame_inner hab hγ hκ hu1 hc
    exact ⟨c / d, div_ne_zero hc0 hd_ne, fun t ht ↦ (eq_div_iff hd_ne).mpr (hrel t ht).2⟩
  · obtain ⟨_, u, hu1, c, hc⟩ :=
      (isSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const hab hγ hκ).mpr ⟨σ₀, hσ⟩
    obtain ⟨_, d, hd_ne, hrel⟩ := slant_helix_normalFrame_inner hab hγ hκ hu1 hc
    have hc0 : c ≠ 0 := fun h0 ↦ by
      have h1 := (hrel t₀ ht₀).2; rw [hσ t₀ ht₀, h0] at h1
      exact hσ0 ((mul_eq_zero.mp h1).resolve_right hd_ne)
    exact ⟨hκ, u, hu1, c, hc0, hc⟩

/-! ### Part 3: Menninger's Characterization of Proper Slant Helices -/

/-- The **Menninger vector** of $\gamma$ with parameter $a_0$ at $t$:
$U_\gamma(a_0, t) = \frac{\tau_\gamma(t)}{a_0 \sqrt{\kappa_\gamma(t)^2 + \tau_\gamma(t)^2}}
T_\gamma(t) + N_\gamma(t) + \frac{\kappa_\gamma(t)}{a_0 \sqrt{\kappa_\gamma(t)^2 +
\tau_\gamma(t)^2}} B_\gamma(t)$. -/
noncomputable def menningerVector (γ : ℝ → ℝ³) (a₀ t : ℝ) : ℝ³ :=
  (frenetTorsion γ t / (a₀ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) •
      curveTangent γ t +
    principalNormal γ t +
    (frenetCurvature γ t / (a₀ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) •
      curveBinormal γ t

/-- Definitional unfolding of `InnerProductGeometry.menningerVector`. -/
lemma menningerVector_def (γ : ℝ → ℝ³) (a₀ t : ℝ) : menningerVector γ a₀ t =
    (frenetTorsion γ t / (a₀ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) •
        curveTangent γ t +
      principalNormal γ t +
      (frenetCurvature γ t / (a₀ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) •
        curveBinormal γ t := by rfl

private lemma hasDerivAt_menninger_trig_zero {γ : ℝ → ℝ³} {θ : ℝ → ℝ} {a₀ θ' t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (ha₀ : a₀ ≠ 0)
    (hθ : HasDerivAt θ θ' t)
    (hκ_eq : frenetCurvature γ t = (a₀ * ‖deriv γ t‖)⁻¹ * θ' * Real.sin (θ t))
    (hτ_eq : frenetTorsion γ t = (a₀ * ‖deriv γ t‖)⁻¹ * θ' * Real.cos (θ t)) :
    HasDerivAt (fun s ↦ -(Real.cos (θ s) / a₀) • curveTangent γ s + principalNormal γ s -
      (Real.sin (θ s) / a₀) • curveBinormal γ s) 0 t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hcos : HasDerivAt (fun s ↦ -(Real.cos (θ s) / a₀)) (θ' * Real.sin (θ t) / a₀) t :=
    ((hθ.cos).div_const a₀).neg.congr_deriv (by ring)
  have hsin : HasDerivAt (fun s ↦ Real.sin (θ s) / a₀) (θ' * Real.cos (θ t) / a₀) t :=
    ((hθ.sin).div_const a₀).congr_deriv (by ring)
  refine (((hcos.smul (hasDerivAt_curveTangent (hγ.of_le (by norm_num)) hreg)).add
    (hasDerivAt_principalNormal hγ hreg hacc)).sub (hsin.smul
      (hasDerivAt_curveBinormal hγ hreg hacc))).congr_deriv ?_
  have hv0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hvκ : ‖deriv γ t‖ * frenetCurvature γ t = θ' * Real.sin (θ t) / a₀ := by
    rw [hκ_eq]; field_simp [ha₀, hv0]
  have hvτ : ‖deriv γ t‖ * frenetTorsion γ t = θ' * Real.cos (θ t) / a₀ := by
    rw [hτ_eq]; field_simp [ha₀, hv0]
  rw [hvκ, hvτ]
  have hN0 : -(Real.cos (θ t) / a₀) • ((θ' * Real.sin (θ t) / a₀) • principalNormal γ t) -
      (Real.sin (θ t) / a₀) • (-(θ' * Real.cos (θ t) / a₀) • principalNormal γ t) = 0 := by
    simp only [smul_smul, ← sub_smul]; convert zero_smul ℝ (principalNormal γ t); ring
  have h0 : (-(Real.cos (θ t) / a₀) • ((θ' * Real.sin (θ t) / a₀) • principalNormal γ t) +
        (θ' * Real.sin (θ t) / a₀) • curveTangent γ t) +
      (-(θ' * Real.sin (θ t) / a₀) • curveTangent γ t +
        (θ' * Real.cos (θ t) / a₀) • curveBinormal γ t) -
      ((Real.sin (θ t) / a₀) • (-(θ' * Real.cos (θ t) / a₀) • principalNormal γ t) +
        (θ' * Real.cos (θ t) / a₀) • curveBinormal γ t) =
      -(Real.cos (θ t) / a₀) • ((θ' * Real.sin (θ t) / a₀) • principalNormal γ t) -
        (Real.sin (θ t) / a₀) • (-(θ' * Real.cos (θ t) / a₀) • principalNormal γ t) := by module
  rw [h0, hN0]

private lemma menninger_hasDerivAt_of_sgn {γ : ℝ → ℝ³} {θ : ℝ → ℝ} {a₀ t sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t)
    (ha₀ : a₀ ≠ 0) (hθ : ContDiffAt ℝ 1 θ t)
    (hsgn_pos : 0 < sgn * (deriv θ t / (a₀ * ‖deriv γ t‖)))
    (heq : ∀ᶠ s in nhds t,
      frenetCurvature γ s = (a₀ * ‖deriv γ s‖)⁻¹ * deriv θ s * Real.sin (θ s) ∧
      frenetTorsion γ s = (a₀ * ‖deriv γ s‖)⁻¹ * deriv θ s * Real.cos (θ s)) :
    HasDerivAt (menningerVector γ (-sgn * a₀)) 0 t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hrc : ContinuousAt (fun s ↦ sgn * (deriv θ s / (a₀ * ‖deriv γ s‖))) t :=
    continuousAt_const.mul <| (hθ.derivWithin (m := 0) (by norm_num)).continuousAt.div
      (continuousAt_const.mul ((hγ.derivWithin (m := 2) (by norm_num)).norm ℝ hreg).continuousAt)
      (mul_ne_zero ha₀ (norm_ne_zero_iff.mpr hreg))
  have hev : menningerVector γ (-sgn * a₀) =ᶠ[nhds t] fun s ↦
      -(Real.cos (θ s) / a₀) • curveTangent γ s + principalNormal γ s -
        (Real.sin (θ s) / a₀) • curveBinormal γ s := by
    filter_upwards [heq, hrc.eventually (Ioi_mem_nhds hsgn_pos)] with s ⟨hsκ, hsτ⟩ hsr
    let r : ℝ := deriv θ s / (a₀ * ‖deriv γ s‖)
    have hsκ' : frenetCurvature γ s = r * Real.sin (θ s) := by dsimp [r]; rw [hsκ]; ring
    have hsτ' : frenetTorsion γ s = r * Real.cos (θ s) := by dsimp [r]; rw [hsτ]; ring
    have hsq : frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2 = (sgn * r) ^ 2 := by
      rw [hsκ', hsτ']
      rcases hsgn with rfl | rfl <;> linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ s)
    have hw : √(frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2) = sgn * r := by
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hsr]
    have hr0 : r ≠ 0 := right_ne_zero_of_mul hsr.ne'
    have hc1 : frenetTorsion γ s / ((-sgn * a₀) * √(frenetCurvature γ s ^ 2 +
        frenetTorsion γ s ^ 2)) = -(Real.cos (θ s) / a₀) := by
      rw [hw, hsτ']; rcases hsgn with rfl | rfl <;> field_simp [ha₀, hr0]
    have hc2 : frenetCurvature γ s / ((-sgn * a₀) * √(frenetCurvature γ s ^ 2 +
        frenetTorsion γ s ^ 2)) = -(Real.sin (θ s) / a₀) := by
      rw [hw, hsκ']; rcases hsgn with rfl | rfl <;> field_simp [ha₀, hr0]
    simp only [menningerVector_def, hc1, hc2, neg_smul, sub_eq_add_neg]
  obtain ⟨htκ, htτ⟩ := heq.self_of_nhds
  exact (hasDerivAt_menninger_trig_zero hγ hκ ha₀ (hθ.differentiableAt one_ne_zero).hasDerivAt
    htκ htτ).congr_of_eventuallyEq hev

/-- **Signed constancy of the Menninger vector (negative sign branch)**: when
$\theta'(t) / (a_0 \|\gamma'(t)\|) < 0$, `menningerVector γ a₀` has derivative $0$ at $t$. -/
theorem hasDerivAt_menningerVector_eq_zero_of_neg {γ : ℝ → ℝ³} {θ : ℝ → ℝ} {a₀ t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (ha₀ : a₀ ≠ 0)
    (hθ : ContDiffAt ℝ 1 θ t) (hneg : deriv θ t / (a₀ * ‖deriv γ t‖) < 0)
    (heq : ∀ᶠ s in nhds t,
      frenetCurvature γ s = (a₀ * ‖deriv γ s‖)⁻¹ * deriv θ s * Real.sin (θ s) ∧
      frenetTorsion γ s = (a₀ * ‖deriv γ s‖)⁻¹ * deriv θ s * Real.cos (θ s)) :
    HasDerivAt (menningerVector γ a₀) 0 t := by
  simpa using menninger_hasDerivAt_of_sgn (Or.inr rfl) hγ hκ ha₀ hθ (by linarith) heq

/-- **Signed constancy of the Menninger vector (positive sign branch)**: when
$\theta'(t) / (a_0 \|\gamma'(t)\|) > 0$, `menningerVector γ (-a₀)` has derivative $0$ at $t$. -/
theorem hasDerivAt_menningerVector_neg_eq_zero_of_pos {γ : ℝ → ℝ³} {θ : ℝ → ℝ} {a₀ t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (ha₀ : a₀ ≠ 0)
    (hθ : ContDiffAt ℝ 1 θ t) (hpos : 0 < deriv θ t / (a₀ * ‖deriv γ t‖))
    (heq : ∀ᶠ s in nhds t,
      frenetCurvature γ s = (a₀ * ‖deriv γ s‖)⁻¹ * deriv θ s * Real.sin (θ s) ∧
      frenetTorsion γ s = (a₀ * ‖deriv γ s‖)⁻¹ * deriv θ s * Real.cos (θ s)) :
    HasDerivAt (menningerVector γ (-a₀)) 0 t := by
  simpa using menninger_hasDerivAt_of_sgn (Or.inl rfl) hγ hκ ha₀ hθ (by linarith) heq

private lemma exists_angle_lift_on_Ioo {a b : ℝ} (hab : a < b) {x y : ℝ → ℝ}
    (hx : ContDiffOn ℝ 1 x (Ioo a b)) (hy : ContDiffOn ℝ 1 y (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, x t ^ 2 + y t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt θ (x t * deriv y t - y t * deriv x t) t) ∧
      ∀ t ∈ Ioo a b, x t = Real.cos (θ t) ∧ y t = Real.sin (θ t) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hx0_bd : -1 ≤ x t₀ ∧ x t₀ ≤ 1 := abs_le.mp <| by
    have hsq : x t₀ ^ 2 ≤ 1 := by nlinarith [hunit t₀ ht₀, sq_nonneg (y t₀)]
    nlinarith [sq_abs (x t₀), abs_nonneg (x t₀)]
  let θ₀ : ℝ := if 0 ≤ y t₀ then Real.arccos (x t₀) else -Real.arccos (x t₀)
  have hcos₀ : Real.cos θ₀ = x t₀ := by
    dsimp [θ₀]; split_ifs
    · exact Real.cos_arccos hx0_bd.1 hx0_bd.2
    · rw [Real.cos_neg, Real.cos_arccos hx0_bd.1 hx0_bd.2]
  have hsin₀ : Real.sin θ₀ = y t₀ := by
    have hsq : 1 - x t₀ ^ 2 = y t₀ ^ 2 := by linarith [hunit t₀ ht₀]
    dsimp [θ₀]; split_ifs with hy0
    · rw [Real.sin_arccos, hsq, Real.sqrt_sq hy0]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs,
        abs_of_neg (lt_of_not_ge hy0), neg_neg]
  let θ' : ℝ → ℝ := fun s ↦ x s * deriv y s - y s * deriv x s
  have hθ'_cont : ContinuousOn θ' (Ioo a b) :=
    (hx.continuousOn.mul (hy.continuousOn_deriv_of_isOpen hopen le_rfl)).sub
      (hy.continuousOn.mul (hx.continuousOn_deriv_of_isOpen hopen le_rfl))
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, θ' s
  have hθ_deriv : ∀ t ∈ Ioo a b, HasDerivAt θ (θ' t) t := fun t ht ↦ by
    have hint :=
      (hθ'_cont.mono (fun _ hs ↦ mem_uIcc_Ioo ht₀ ht hs)).intervalIntegrable (μ := volume)
    have hcont := hθ'_cont.continuousAt (hopen.mem_nhds ht)
    exact ((hasDerivAt_const t θ₀).add (intervalIntegral.integral_hasDerivAt_right hint
      (hθ'_cont.stronglyMeasurableAtFilter hopen t ht) hcont)).congr_deriv (by ring)
  refine ⟨θ, hθ_deriv, fun t ht ↦ ?_⟩
  let p : ℝ → ℝ := fun s ↦ x s * Real.cos (θ s) + y s * Real.sin (θ s)
  let q : ℝ → ℝ := fun s ↦ y s * Real.cos (θ s) - x s * Real.sin (θ s)
  have hpq : ∀ s ∈ Ioo a b, HasDerivAt p 0 s ∧ HasDerivAt q 0 s := fun s hs ↦ by
    have hxs := ((hx.contDiffAt (hopen.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
    have hys := ((hy.contDiffAt (hopen.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
    have hθs := hθ_deriv s hs
    have horth : x s * deriv x s + y s * deriv y s = 0 := by
      have h1 := ((hxs.pow 2).add (hys.pow 2)).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hs) hunit))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1; linarith
    have hxy := hunit s hs
    refine ⟨((hxs.mul hθs.cos).add (hys.mul hθs.sin)).congr_deriv ?_,
      ((hys.mul hθs.cos).sub (hxs.mul hθs.sin)).congr_deriv ?_⟩
    · dsimp [θ']
      linear_combination Real.cos (θ s) * (x s * horth - deriv x s * hxy) +
        Real.sin (θ s) * (y s * horth - deriv y s * hxy)
    · dsimp [θ']
      linear_combination Real.cos (θ s) * (y s * horth - deriv y s * hxy) -
        Real.sin (θ s) * (x s * horth - deriv x s * hxy)
  have hp1 : p t = 1 := by
    rw [apply_eq_of_hasDerivAt_zero_Ioo_sh (fun s hs ↦ (hpq s hs).1) ht ht₀]
    simp only [p, show θ t₀ = θ₀ by simp [θ], hcos₀, hsin₀]; linear_combination hunit t₀ ht₀
  have hq0 : q t = 0 := by
    rw [apply_eq_of_hasDerivAt_zero_Ioo_sh (fun s hs ↦ (hpq s hs).2) ht ht₀]
    simp only [q, show θ t₀ = θ₀ by simp [θ], hcos₀, hsin₀]; ring
  dsimp [p, q] at hp1 hq0; have htrig := Real.sin_sq_add_cos_sq (θ t)
  exact ⟨by linear_combination -x t * htrig + Real.cos (θ t) * hp1 - Real.sin (θ t) * hq0,
    by linear_combination -y t * htrig + Real.sin (θ t) * hp1 + Real.cos (θ t) * hq0⟩

/-- **Menninger's characterization of proper slant helices** on `(a, b)`: equivalence of
proper slant helices, $C^2$ angle representations, and constancy of the Menninger vector. -/
theorem isProperSlantHelixOn_Ioo_tfae {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    List.TFAE
      [ IsProperSlantHelixOn γ (Ioo a b)
      , ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ 2 θ (Ioo a b) ∧
          ∀ t ∈ Ioo a b,
            frenetCurvature γ t = (a₀ * ‖deriv γ t‖)⁻¹ * deriv θ t * Real.sin (θ t) ∧
            frenetTorsion γ t = (a₀ * ‖deriv γ t‖)⁻¹ * deriv θ t * Real.cos (θ t)
      , ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ t ∈ Ioo a b,
          (frenetTorsion γ t / (a₀ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) •
              curveTangent γ t +
            principalNormal γ t +
            (frenetCurvature γ t /
                (a₀ * √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2))) •
              curveBinormal γ t = U ] := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have h13 : IsProperSlantHelixOn γ (Ioo a b) →
      ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ t ∈ Ioo a b, menningerVector γ a₀ t = U := by
    intro hprop
    obtain ⟨σ₀, hσ0, hσ⟩ :=
      (isProperSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const_ne_zero hab hγ hκ).mp hprop
    have hW_const := normalBinormalVec_add_const_smul_principalNormal_const hab hγ hκ hσ
    refine ⟨σ₀, hσ0, σ₀⁻¹ • (σ₀ • principalNormal γ t₀ + normalBinormalVec γ t₀), fun t ht ↦ ?_⟩
    have hU := congrArg (σ₀⁻¹ • ·) (hW_const t ht)
    rw [smul_add, smul_smul, inv_mul_cancel₀ hσ0, one_smul] at hU
    rw [menningerVector_def, ← hU]
    simp only [normalBinormalVec, smul_add, smul_smul, div_eq_inv_mul, mul_inv_rev]; module
  have h31 : (∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ t ∈ Ioo a b, menningerVector γ a₀ t = U) →
      IsProperSlantHelixOn γ (Ioo a b) := by
    rintro ⟨a₀, ha₀, U, hU⟩
    have hU_eq : ∀ s ∈ Ioo a b, U = principalNormal γ s + a₀⁻¹ • normalBinormalVec γ s :=
      fun s hs ↦ by
        rw [← hU s hs, menningerVector_def, normalBinormalVec, smul_add, smul_smul, smul_smul]
        simp only [div_eq_inv_mul, mul_inv_rev]; module
    have hf₀ := isRightHandedFrame3_normalFrame (hκ t₀ ht₀)
    have hU_norm : ‖U‖ = √(1 + a₀⁻¹ ^ 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, hU_eq t₀ ht₀]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hf₀.inner_t_t, hf₀.inner_t_b, hf₀.inner_b_t, hf₀.inner_b_b]; ring
    have hU_ne : U ≠ 0 := by
      rw [← norm_ne_zero_iff, hU_norm]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
    refine ⟨hκ, ‖U‖⁻¹ • U, ?_, (√(1 + a₀⁻¹ ^ 2))⁻¹,
      inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne', fun t ht ↦ ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hU_ne)]
    · have hf := isRightHandedFrame3_normalFrame (hκ t ht)
      rw [real_inner_smul_right, hU_norm, hU_eq t ht, inner_add_right, real_inner_smul_right,
        hf.inner_t_t, hf.inner_t_b, mul_zero, add_zero, mul_one]
  have h32 : (∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ t ∈ Ioo a b, menningerVector γ a₀ t = U) →
      ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ 2 θ (Ioo a b) ∧
        ∀ t ∈ Ioo a b,
          frenetCurvature γ t = (a₀ * ‖deriv γ t‖)⁻¹ * deriv θ t * Real.sin (θ t) ∧
          frenetTorsion γ t = (a₀ * ‖deriv γ t‖)⁻¹ * deriv θ t * Real.cos (θ t) := by
    rintro ⟨a₀, ha₀, U, hU⟩
    let w : ℝ → ℝ := fun s ↦ √(frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2)
    let x : ℝ → ℝ := fun s ↦ -frenetTorsion γ s / w s
    let y : ℝ → ℝ := fun s ↦ -frenetCurvature γ s / w s
    have hκ_c1 : ContDiffOn ℝ 1 (frenetCurvature γ) (Ioo a b) := fun s hs ↦
      (contDiffAt_frenetCurvature ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num))
        (hκ s hs)).contDiffWithinAt
    have hτ_c1 : ContDiffOn ℝ 1 (frenetTorsion γ) (Ioo a b) := fun s hs ↦
      (contDiffAt_frenetTorsion (hγ.contDiffAt (hopen.mem_nhds hs)) (hκ s hs)).contDiffWithinAt
    have hw_c1 : ContDiffOn ℝ 1 w (Ioo a b) := fun s hs ↦
      (((hκ_c1 s hs).pow 2).add ((hτ_c1 s hs).pow 2)).sqrt (by have := hκ s hs; positivity)
    have hw_pos : ∀ s ∈ Ioo a b, 0 < w s := fun s hs ↦
      Real.sqrt_pos.mpr (by have := hκ s hs; positivity)
    have hx_c1 : ContDiffOn ℝ 1 x (Ioo a b) :=
      fun s hs ↦ (hτ_c1 s hs).neg.div (hw_c1 s hs) (hw_pos s hs).ne'
    have hy_c1 : ContDiffOn ℝ 1 y (Ioo a b) :=
      fun s hs ↦ (hκ_c1 s hs).neg.div (hw_c1 s hs) (hw_pos s hs).ne'
    have hunit : ∀ s ∈ Ioo a b, x s ^ 2 + y s ^ 2 = 1 := fun s hs ↦ by
      have hw2 : w s ^ 2 = frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2 :=
        Real.sq_sqrt (by positivity)
      dsimp [x, y]; rw [div_pow, div_pow, ← add_div, neg_sq, neg_sq, add_comm, ← hw2]
      exact div_self (pow_ne_zero 2 (hw_pos s hs).ne')
    obtain ⟨θ, hθ_has, hθ_trig⟩ := exists_angle_lift_on_Ioo hab hx_c1 hy_c1 hunit
    have hθ_deriv_eq : ∀ s ∈ Ioo a b, deriv θ s = -a₀ * ‖deriv γ s‖ * w s := fun s hs ↦ by
      have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hf := isRightHandedFrame3_frenetFrame hregs haccs
      have hx_has :=
        ((hx_c1.contDiffAt (hopen.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
      have hy_has :=
        ((hy_c1.contDiffAt (hopen.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
      let F : ℝ → ℝ³ := fun r ↦
        principalNormal γ r - a₀⁻¹ • (x r • curveTangent γ r + y r • curveBinormal γ r)
      have hF_eq : ∀ r ∈ Ioo a b, F r = U := fun r hr ↦ by
        rw [← hU r hr, menningerVector_def]
        simp only [F, x, y, w, smul_add, smul_smul, div_eq_inv_mul, mul_inv_rev, mul_neg]; module
      have hF0 := ((hasDerivAt_principalNormal (hγs.of_le (by norm_num)) hregs haccs).sub
        (((hx_has.smul (hasDerivAt_curveTangent (hγs.of_le (by norm_num)) hregs)).add
          (hy_has.smul (hasDerivAt_curveBinormal (hγs.of_le (by norm_num)) hregs
            haccs))).const_smul a₀⁻¹)).unique ((hasDerivAt_const s U).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hF_eq))
      have hT_in := congrArg (⟪curveTangent γ s, ·⟫) hF0
      have hB_in := congrArg (⟪curveBinormal γ s, ·⟫) hF0
      simp only [inner_zero_right, inner_sub_right, inner_add_right, real_inner_smul_right,
        hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b,
        mul_zero, mul_one, add_zero, zero_add] at hT_in hB_in
      have hdx : deriv x s = -a₀ * ‖deriv γ s‖ * frenetCurvature γ s := by
        have h2 := congrArg (a₀ * ·) (by linarith :
          -(‖deriv γ s‖ * frenetCurvature γ s) = a₀⁻¹ * deriv x s)
        simp only [← mul_assoc, mul_inv_cancel₀ ha₀, one_mul] at h2; linarith
      have hdy : deriv y s = a₀ * ‖deriv γ s‖ * frenetTorsion γ s := by
        have h2 := congrArg (a₀ * ·) (by linarith :
          ‖deriv γ s‖ * frenetTorsion γ s = a₀⁻¹ * deriv y s)
        simp only [← mul_assoc, mul_inv_cancel₀ ha₀, one_mul] at h2; linarith
      rw [(hθ_has s hs).deriv, hdx, hdy]; simp only [x, y]
      have hw0 : w s ≠ 0 := (hw_pos s hs).ne'
      have hsq : w s ^ 2 = frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2 :=
        Real.sq_sqrt (by positivity)
      field_simp [hw0]; nlinarith [hsq]
    have hθ_c2 : ContDiffOn ℝ 2 θ (Ioo a b) := by
      rw [show (2 : WithTop ℕ∞) = ((1 : WithTop ℕ∞) + 1) by norm_num,
        contDiffOn_succ_iff_deriv_of_isOpen hopen]
      refine ⟨fun s hs ↦ (hθ_has s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hdγ_c1 : ContDiffOn ℝ 1 (fun s ↦ ‖deriv γ s‖) (Ioo a b) := fun s hs ↦ by
        obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
        exact (((hγ.contDiffAt (hopen.mem_nhds hs)).derivWithin (m := 3) (by norm_num)).of_le
          (m := 1) (by norm_num)).norm ℝ hregs |>.contDiffWithinAt
      exact ((contDiffOn_const.mul hdγ_c1).mul hw_c1).congr hθ_deriv_eq
    refine ⟨a₀, ha₀, θ, hθ_c2, fun s hs ↦ ?_⟩
    have hv0 : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr (frenetCurvature_pos_iff.mp (hκ s hs)).1
    have hw0 : w s ≠ 0 := (hw_pos s hs).ne'
    obtain ⟨hx_cos, hy_sin⟩ := hθ_trig s hs
    rw [hθ_deriv_eq s hs, ← hx_cos, ← hy_sin]; dsimp only [x, y]
    constructor <;> (rw [← div_eq_inv_mul]; field_simp [ha₀, hv0, hw0])
  have h23 : (∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ 2 θ (Ioo a b) ∧
        ∀ t ∈ Ioo a b,
          frenetCurvature γ t = (a₀ * ‖deriv γ t‖)⁻¹ * deriv θ t * Real.sin (θ t) ∧
          frenetTorsion γ t = (a₀ * ‖deriv γ t‖)⁻¹ * deriv θ t * Real.cos (θ t)) →
      ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ t ∈ Ioo a b, menningerVector γ a₀ t = U := by
    rintro ⟨a₀, ha₀, θ, hθ_c2, heq⟩
    let r : ℝ → ℝ := fun s ↦ deriv θ s / (a₀ * ‖deriv γ s‖)
    have hr_cont : ContinuousOn r (Ioo a b) := by
      have hdθ := hθ_c2.continuousOn_deriv_of_isOpen hopen (by norm_num)
      have hdγ : ContinuousOn (fun s ↦ ‖deriv γ s‖) (Ioo a b) := fun s hs ↦ by
        obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
        exact ((((hγ.contDiffAt (hopen.mem_nhds hs)).derivWithin (m := 3) (by norm_num)).of_le
          (m := 1) (by norm_num)).norm ℝ hregs).continuousAt.continuousWithinAt
      exact hdθ.div (continuousOn_const.mul hdγ) fun s hs ↦
        mul_ne_zero ha₀ (norm_ne_zero_iff.mpr (frenetCurvature_pos_iff.mp (hκ s hs)).1)
    have hr_ne : ∀ s ∈ Ioo a b, r s ≠ 0 := fun s hs h0 ↦ by
      have hκs := hκ s hs
      have h1 : frenetCurvature γ s = r s * Real.sin (θ s) := by dsimp [r]; rw [(heq s hs).1]; ring
      rw [h0, zero_mul] at h1; linarith
    have hr_sign : (∀ s ∈ Ioo a b, r s < 0) ∨ (∀ s ∈ Ioo a b, 0 < r s) := by
      rcases lt_or_gt_of_ne (hr_ne t₀ ht₀) with h0 | h0
      · left; intro s hs; by_contra hle; rw [not_lt] at hle
        obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
          (hr_cont.mono fun _ h ↦ mem_uIcc_Ioo hs ht₀ h)
          ⟨min_le_iff.mpr (Or.inr h0.le), le_max_iff.mpr (Or.inl hle)⟩
        exact hr_ne u (mem_uIcc_Ioo hs ht₀ hu) hu0
      · right; intro s hs; by_contra hle; rw [not_lt] at hle
        obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
          (hr_cont.mono fun _ h ↦ mem_uIcc_Ioo hs ht₀ h)
          ⟨min_le_iff.mpr (Or.inl hle), le_max_iff.mpr (Or.inr h0.le)⟩
        exact hr_ne u (mem_uIcc_Ioo hs ht₀ hu) hu0
    rcases hr_sign with hneg | hpos
    · exact ⟨a₀, ha₀, menningerVector γ a₀ t₀, fun t ht ↦ apply_eq_of_hasDerivAt_zero_Ioo_sh
        (fun s hs ↦ hasDerivAt_menningerVector_eq_zero_of_neg
          ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) (hκ s hs) ha₀
          ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) (hneg s hs)
          (Filter.eventually_of_mem (hopen.mem_nhds hs) heq)) ht ht₀⟩
    · exact ⟨-a₀, neg_ne_zero.mpr ha₀, menningerVector γ (-a₀) t₀, fun t ht ↦
        apply_eq_of_hasDerivAt_zero_Ioo_sh
          (fun s hs ↦ hasDerivAt_menningerVector_neg_eq_zero_of_pos
            ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) (hκ s hs) ha₀
            ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) (hpos s hs)
            (Filter.eventually_of_mem (hopen.mem_nhds hs) heq)) ht ht₀⟩
  tfae_have 1 → 3 := h13; tfae_have 3 → 1 := h31
  tfae_have 3 → 2 := h32; tfae_have 2 → 3 := h23
  tfae_finish

end SlantHelices

end InnerProductGeometry
