module

public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Basic

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Salkowski and Anti-Salkowski Curves, Spherical Obstructions, and Witnesses

This module introduces `IsSalkowskiCurveOn` and `IsAntiSalkowskiCurveOn` on top of
`SlantHelix.Basic`, establishes planar and spherical non-existence theorems, and constructs explicit
smooth witnesses (`unitCircle3` and `unitSpeedProperSlantHelix`).

## Main declarations

- `InnerProductGeometry.IsSalkowskiCurveOn`, `InnerProductGeometry.IsAntiSalkowskiCurveOn`,
  `InnerProductGeometry.not_isProperSlantHelixOn_of_frenetTorsion_eq_zero`,
  `InnerProductGeometry.frenetTorsion_eq_zero_of_sphere_of_frenetCurvature_const`,
  `InnerProductGeometry.not_exists_sphere_of_isProperSlantHelix_curvature_one`,
  `InnerProductGeometry.not_exists_sphere_of_isSlantHelix_torsion_one`.
- `InnerProductGeometry.unitCircle3`, `InnerProductGeometry.unitSpeedProperSlantHelix`,
  `InnerProductGeometry.isSlantHelixOn_unitCircle3`,
  `InnerProductGeometry.isSalkowskiCurveOn_unitCircle3`,
  `InnerProductGeometry.not_isProperSlantHelixOn_unitCircle3`,
  `InnerProductGeometry.isProperSlantHelixOn_unitSpeedProperSlantHelix`,
  `InnerProductGeometry.exists_isProperSlantHelixOn_nonplanar`,
  `InnerProductGeometry.exists_isSlantHelixOn_not_isProperSlantHelixOn`.

## References

* Cetin Camci, Levent Kula, Mesut Altinok, *On Spherical Slant Helices in Euclidean 3-Space*,
  arXiv:1308.5532 (2013) (source licensed under CC BY 3.0).
-/

public section

open Filter Polynomial Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

section SlantHelixSalkowski

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma mem_uIcc_Ioo_sh {a b t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hs : s ∈ uIcc t₁ t₂) : s ∈ Ioo a b :=
  ⟨lt_of_lt_of_le (lt_min ht₁.1 ht₂.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₁.2 ht₂.2)⟩

private lemma inner_toLp_vec3_sh (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3_sh (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3_sh]; ring

private lemma hasDerivAt_vec3_sh {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma hasDerivAt_cos_mul (a c t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.cos (c * s)) (-a * c * Real.sin (c * t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  exact (((Real.hasDerivAt_cos (c * t)).comp t h).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a c t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.sin (c * s)) (a * c * Real.cos (c * t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  exact (((Real.hasDerivAt_sin (c * t)).comp t h).const_mul a).congr_deriv (by ring)

private lemma contDiffAt_cross3_sh {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ cross3 (f s) (g s)) t := by
  have hfi := contDiffAt_euclidean.mp hf; have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_; fin_cases i
  · simpa [cross3_apply_zero] using ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simpa [cross3_apply_one] using ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simpa [cross3_apply_two] using ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma contDiffAt_frenetCurvature_sh {γ : ℝ → ℝ³} {t : ℝ}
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
  exact ((contDiffAt_cross3_sh (hd1.of_le (m := 1) (by norm_num)) hd2).norm ℝ hW0).div
    (((hd1.of_le (m := 1) (by norm_num)).norm ℝ hreg).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))

/-! ### Part 5: Salkowski and Anti-Salkowski Curves and Spherical Obstruction -/

/-- A curve $\gamma$ is a **Salkowski curve** on $s$ if it is a slant helix on $s$ with
$\kappa_\gamma(t) = 1$ on $s$. -/
def IsSalkowskiCurveOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  IsSlantHelixOn γ s ∧ ∀ t ∈ s, frenetCurvature γ t = 1

/-- Definitional unfolding of `InnerProductGeometry.IsSalkowskiCurveOn`. -/
lemma isSalkowskiCurveOn_def (γ : ℝ → ℝ³) (s : Set ℝ) :
    IsSalkowskiCurveOn γ s = (IsSlantHelixOn γ s ∧ ∀ t ∈ s, frenetCurvature γ t = 1) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsSalkowskiCurveOn`. -/
@[simp, grind =] lemma isSalkowskiCurveOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsSalkowskiCurveOn γ s ↔ IsSlantHelixOn γ s ∧ ∀ t ∈ s, frenetCurvature γ t = 1 := by rfl

/-- Restriction of a Salkowski curve to a subset remains a Salkowski curve. -/
theorem IsSalkowskiCurveOn.mono {γ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : IsSalkowskiCurveOn γ s₂) (hsub : s₁ ⊆ s₂) : IsSalkowskiCurveOn γ s₁ :=
  ⟨h.1.mono hsub, fun t ht ↦ h.2 t (hsub ht)⟩

/-- Every Salkowski curve on $s$ is a slant helix on $s$. -/
theorem IsSalkowskiCurveOn.isSlantHelixOn {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsSalkowskiCurveOn γ s) : IsSlantHelixOn γ s := h.1

/-- Ambient rigid motions preserve `InnerProductGeometry.IsSalkowskiCurveOn`. -/
theorem IsSalkowskiCurveOn.rigidMotion {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsSalkowskiCurveOn γ s) (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t)
    (Q : ℝ³ →ₗᵢ[ℝ] ℝ³) (b : ℝ³) : IsSalkowskiCurveOn (fun t ↦ Q (γ t) + b) s :=
  ⟨h.1.rigidMotion hγ Q b, fun t ht ↦ (frenetCurvature_rigidMotion Q b (hγ t ht)).trans (h.2 t ht)⟩

/-- A curve $\gamma$ is an **anti-Salkowski curve** on $s$ if it is a slant helix on $s$ with
$\tau_\gamma(t) = 1$ on $s$. -/
def IsAntiSalkowskiCurveOn (γ : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  IsSlantHelixOn γ s ∧ ∀ t ∈ s, frenetTorsion γ t = 1

/-- Definitional unfolding of `InnerProductGeometry.IsAntiSalkowskiCurveOn`. -/
lemma isAntiSalkowskiCurveOn_def (γ : ℝ → ℝ³) (s : Set ℝ) :
    IsAntiSalkowskiCurveOn γ s = (IsSlantHelixOn γ s ∧ ∀ t ∈ s, frenetTorsion γ t = 1) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsAntiSalkowskiCurveOn`. -/
@[simp, grind =] lemma isAntiSalkowskiCurveOn_iff {γ : ℝ → ℝ³} {s : Set ℝ} :
    IsAntiSalkowskiCurveOn γ s ↔ IsSlantHelixOn γ s ∧ ∀ t ∈ s, frenetTorsion γ t = 1 := by rfl

/-- Restriction of an anti-Salkowski curve to a subset remains an anti-Salkowski curve. -/
theorem IsAntiSalkowskiCurveOn.mono {γ : ℝ → ℝ³} {s₁ s₂ : Set ℝ}
    (h : IsAntiSalkowskiCurveOn γ s₂) (hsub : s₁ ⊆ s₂) : IsAntiSalkowskiCurveOn γ s₁ :=
  ⟨h.1.mono hsub, fun t ht ↦ h.2 t (hsub ht)⟩

/-- Every anti-Salkowski curve on $s$ is a slant helix on $s$. -/
theorem IsAntiSalkowskiCurveOn.isSlantHelixOn {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsAntiSalkowskiCurveOn γ s) : IsSlantHelixOn γ s := h.1

/-- Proper Euclidean rigid motions ($\det \rho = 1$) preserve `IsAntiSalkowskiCurveOn`. -/
theorem IsAntiSalkowskiCurveOn.rigidMotion_of_det_one {γ : ℝ → ℝ³} {s : Set ℝ}
    (h : IsAntiSalkowskiCurveOn γ s) (hγ : ∀ t ∈ s, ContDiffAt ℝ 3 γ t)
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³) :
    IsAntiSalkowskiCurveOn (fun t ↦ ρ (γ t) + c) s := by
  refine ⟨h.1.rigidMotion (fun t ht ↦ (hγ t ht).of_le (by norm_num)) ρ.toLinearIsometry c,
    fun t ht ↦ ?_⟩
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (h.1.frenetCurvature_pos ht)
  rw [frenetTorsion_rigidMotion_of_det_one hdet c (hγ t ht) hreg hacc]; exact h.2 t ht

/-- A planar $C^3$ space curve ($\tau_\gamma = 0$) on $(a, b)$ cannot be a proper slant helix. -/
theorem not_isProperSlantHelixOn_of_frenetTorsion_eq_zero {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t = 0) :
    ¬ IsProperSlantHelixOn γ (Ioo a b) := by
  rw [isProperSlantHelixOn_iff]
  rintro ⟨hκ, u, _, c, hc0, hc⟩
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hTu : ∀ s ∈ Ioo a b, ⟪curveTangent γ s, u⟫ = 0 := fun s hs ↦ by
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hin := (hasDerivAt_principalNormal (hγ.contDiffAt (hopen.mem_nhds hs)) hregs
      haccs).inner ℝ (hasDerivAt_const s u)
    rw [hτ s hs, inner_zero_right, zero_add, inner_add_left, real_inner_smul_left, mul_zero,
      zero_smul, inner_zero_left, add_zero] at hin
    have h0 := hin.unique ((hasDerivAt_const s c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hs) hc))
    exact (mul_eq_zero.mp h0).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mpr hregs) (hκ s hs).ne'))
  obtain ⟨hreg₀, _⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
  have hin := (hasDerivAt_curveTangent ((hγ.contDiffAt (hopen.mem_nhds ht₀)).of_le (by norm_num))
    hreg₀).inner ℝ (hasDerivAt_const t₀ u)
  rw [inner_zero_right, zero_add, real_inner_smul_left, hc t₀ ht₀] at hin
  have h0 := hin.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds ht₀) hTu))
  exact hc0 ((mul_eq_zero.mp h0).resolve_left
    (mul_ne_zero (norm_ne_zero_iff.mpr hreg₀) (hκ t₀ ht₀).ne'))

private lemma sphere_curve_frame_relations {γ : ℝ → ℝ³} {a b r : ℝ} {c : ℝ³}
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hsph : ∀ t ∈ Ioo a b, ‖γ t - c‖ = r) :
    (∀ t ∈ Ioo a b, ⟪γ t - c, curveTangent γ t⟫ = 0) ∧
    (∀ t ∈ Ioo a b, ⟪γ t - c, principalNormal γ t⟫ = -(frenetCurvature γ t)⁻¹) ∧
    (∀ t ∈ Ioo a b,
      r ^ 2 = (frenetCurvature γ t)⁻¹ ^ 2 + ⟪γ t - c, curveBinormal γ t⟫ ^ 2) ∧
    (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ ⟪γ s - c, curveBinormal γ s⟫)
      (‖deriv γ t‖ * frenetTorsion γ t * (frenetCurvature γ t)⁻¹) t) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have h_tan : ∀ t ∈ Ioo a b, ⟪γ t - c, curveTangent γ t⟫ = 0 := fun t ht ↦ by
    have hγt := ((hγ.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hconst : (fun s ↦ ⟪γ s - c, γ s - c⟫) =ᶠ[nhds t] fun _ ↦ r ^ 2 := by
      filter_upwards [hopen.mem_nhds ht] with s hs; rw [real_inner_self_eq_norm_sq, hsph s hs]
    have h0 := ((hγt.sub_const c).inner ℝ (hγt.sub_const c)).unique
      ((hasDerivAt_const t (r ^ 2)).congr_of_eventuallyEq hconst)
    have hcomm : ⟪γ t - c, deriv γ t⟫ = ⟪deriv γ t, γ t - c⟫ := real_inner_comm _ _
    have hgd : ⟪γ t - c, deriv γ t⟫ = 0 := by linarith
    rw [curveTangent_def, real_inner_smul_right, hgd, mul_zero]
  have h_nor : ∀ t ∈ Ioo a b, ⟪γ t - c, principalNormal γ t⟫ = -(frenetCurvature γ t)⁻¹ :=
    fun t ht ↦ by
      have hγt := hγ.contDiffAt (hopen.mem_nhds ht)
      obtain ⟨hregt, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
      have h0 := (((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
        (hasDerivAt_curveTangent (hγt.of_le (by norm_num)) hregt)).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds ht) h_tan))
      have hgd : ⟪deriv γ t, curveTangent γ t⟫ = ‖deriv γ t‖ := by
        have hds : deriv γ t = ‖deriv γ t‖ • curveTangent γ t := by
          rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hregt), one_smul]
        nth_rw 1 [hds]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_curveTangent hregt, one_pow, mul_one]
      rw [hgd, real_inner_smul_right] at h0
      have hlin := (mul_eq_zero.mp (by linarith :
        ‖deriv γ t‖ * (1 + frenetCurvature γ t * ⟪γ t - c, principalNormal γ t⟫) = 0)).resolve_left
        (norm_ne_zero_iff.mpr hregt)
      field_simp [(hκ t ht).ne']; linarith
  have h_pyth : ∀ t ∈ Ioo a b,
      r ^ 2 = (frenetCurvature γ t)⁻¹ ^ 2 + ⟪γ t - c, curveBinormal γ t⟫ ^ 2 := fun t ht ↦ by
    obtain ⟨hregt, hacct⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hf := isRightHandedFrame3_frenetFrame hregt hacct
    have hexp := hf.eq_inner_smul_add (γ t - c)
    have ht1 : ⟪curveTangent γ t, γ t - c⟫ = 0 := by rw [real_inner_comm, h_tan t ht]
    have hn1 : ⟪principalNormal γ t, γ t - c⟫ = -(frenetCurvature γ t)⁻¹ := by
      rw [real_inner_comm, h_nor t ht]
    have hb1 : ⟪curveBinormal γ t, γ t - c⟫ = ⟪γ t - c, curveBinormal γ t⟫ := real_inner_comm _ _
    rw [ht1, hn1, hb1, zero_smul, zero_add] at hexp
    have hnorm : ‖γ t - c‖ ^ 2 =
        (frenetCurvature γ t)⁻¹ ^ 2 + ⟪γ t - c, curveBinormal γ t⟫ ^ 2 := by
      nth_rw 1 [hexp]; rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b]; ring
    rwa [hsph t ht] at hnorm
  have h_derivB : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ ⟪γ s - c, curveBinormal γ s⟫)
      (‖deriv γ t‖ * frenetTorsion γ t * (frenetCurvature γ t)⁻¹) t := fun t ht ↦ by
    have hγt := hγ.contDiffAt (hopen.mem_nhds ht)
    obtain ⟨hregt, hacct⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    refine (((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
      (hasDerivAt_curveBinormal hγt hregt hacct)).congr_deriv ?_
    have hgd : ⟪deriv γ t, curveBinormal γ t⟫ = 0 := by
      rw [show deriv γ t = ‖deriv γ t‖ • curveTangent γ t by
          rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hregt), one_smul],
        real_inner_smul_left, inner_curveTangent_curveBinormal, mul_zero]
    rw [hgd, add_zero, real_inner_smul_right, h_nor t ht]; ring
  exact ⟨h_tan, h_nor, h_pyth, h_derivB⟩

/-- A $C^3$ spherical curve on $(a, b)$ with constant positive curvature $\kappa_0 > 0$ has
vanishing torsion $\tau_\gamma = 0$ on $(a, b)$. -/
theorem frenetTorsion_eq_zero_of_sphere_of_frenetCurvature_const {γ : ℝ → ℝ³} {a b r κ₀ : ℝ}
    {c : ℝ³} (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hκpos : 0 < κ₀)
    (hκ : ∀ t ∈ Ioo a b, frenetCurvature γ t = κ₀)
    (hsph : ∀ t ∈ Ioo a b, ‖γ t - c‖ = r) : ∀ t ∈ Ioo a b, frenetTorsion γ t = 0 := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hκp : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t := fun t ht ↦ (hκ t ht).symm ▸ hκpos
  obtain ⟨h_tan, h_nor, h_pyth, h_derivB⟩ := sphere_curve_frame_relations hγ hκp hsph
  have hτβ : ∀ t ∈ Ioo a b, frenetTorsion γ t * ⟪γ t - c, curveBinormal γ t⟫ = 0 := fun t ht ↦ by
    have hγt := hγ.contDiffAt (hopen.mem_nhds ht)
    obtain ⟨hregt, hacct⟩ := frenetCurvature_pos_iff.mp (hκp t ht)
    have hconst : (fun s ↦ ⟪γ s - c, principalNormal γ s⟫) =ᶠ[nhds t] fun _ ↦ -κ₀⁻¹ := by
      filter_upwards [hopen.mem_nhds ht] with s hs; rw [h_nor s hs, hκ s hs]
    have h0 := (((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
      (hasDerivAt_principalNormal hγt hregt hacct)).unique
      ((hasDerivAt_const t (-κ₀⁻¹)).congr_of_eventuallyEq hconst)
    have hgd : ⟪deriv γ t, principalNormal γ t⟫ = 0 := by
      rw [show deriv γ t = ‖deriv γ t‖ • curveTangent γ t by
          rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hregt), one_smul],
        real_inner_smul_left, inner_curveTangent_principalNormal, mul_zero]
    rw [hgd, add_zero, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      h_tan t ht, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp (by linarith :
      ‖deriv γ t‖ * (frenetTorsion γ t * ⟪γ t - c, curveBinormal γ t⟫) = 0)).resolve_left
      (norm_ne_zero_iff.mpr hregt)
  intro t ht
  by_cases hrr : r ^ 2 - κ₀⁻¹ ^ 2 = 0
  · have hβ_zero : ∀ s ∈ Ioo a b, ⟪γ s - c, curveBinormal γ s⟫ = 0 := fun s hs ↦
      sq_eq_zero_iff.mp (by have hpy := h_pyth s hs; rw [hκ s hs] at hpy; linarith)
    have h0 := (h_derivB t ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ht) hβ_zero))
    have hv0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (frenetCurvature_pos_iff.mp (hκp t ht)).1
    exact (mul_eq_zero.mp (by linarith : ‖deriv γ t‖ * (frenetCurvature γ t)⁻¹ *
      frenetTorsion γ t = 0)).resolve_left (mul_ne_zero hv0 (inv_ne_zero (hκp t ht).ne'))
  · exact (mul_eq_zero.mp (hτβ t ht)).resolve_right fun h0 ↦ hrr (by
      have hsq := h_pyth t ht; rw [h0, zero_pow two_ne_zero, add_zero, hκ t ht] at hsq; linarith)

/-- No $C^4$ spherical curve on $(a, b)$ with constant unit curvature $\kappa_\gamma = 1$ can be
a proper slant helix. -/
theorem not_exists_sphere_of_isProperSlantHelix_curvature_one {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hprop : IsProperSlantHelixOn γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, frenetCurvature γ t = 1) :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ³, ∀ t ∈ Ioo a b, ‖γ t - c‖ = r := by
  rintro ⟨r, _, c, hsph⟩; have hγ3 := hγ.of_le (m := 3) (by norm_num)
  exact not_isProperSlantHelixOn_of_frenetTorsion_eq_zero hab hγ3
    (frenetTorsion_eq_zero_of_sphere_of_frenetCurvature_const hγ3 one_pos hκ hsph) hprop

/-- No $C^4$ slant helix on $(a, b)$ with constant unit torsion $\tau_\gamma = 1$ can lie on a
sphere $\|\gamma(t) - c\| = r$ ($r > 0$). -/
theorem not_exists_sphere_of_isSlantHelix_torsion_one {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hsl : IsSlantHelixOn γ (Ioo a b)) (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t = 1) :
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ³, ∀ t ∈ Ioo a b, ‖γ t - c‖ = r := by
  rintro ⟨r, _, c, hsph⟩
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t := fun t ht ↦ hsl.frenetCurvature_pos ht
  obtain ⟨σ₀, hσ⟩ := (isSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const hab hγ hκ).mp hsl
  obtain ⟨h_tan, h_nor, h_pyth, h_derivB⟩ :=
    sphere_curve_frame_relations (hγ.of_le (by norm_num)) hκ hsph
  let ρ : ℝ → ℝ := fun t ↦ (frenetCurvature γ t)⁻¹
  let β : ℝ → ℝ := fun t ↦ ⟪γ t - c, curveBinormal γ t⟫
  have hρ_pos : ∀ t ∈ Ioo a b, 0 < ρ t := fun t ht ↦ inv_pos.mpr (hκ t ht)
  have hρ_c1 : ContDiffOn ℝ 1 ρ (Ioo a b) := fun t ht ↦
    ((contDiffAt_frenetCurvature_sh ((hγ.contDiffAt (hopen.mem_nhds ht)).of_le (by norm_num))
      (hκ t ht)).inv (hκ t ht).ne').contDiffWithinAt
  have hρ_deriv : ∀ t ∈ Ioo a b, HasDerivAt ρ (-(‖deriv γ t‖ * β t)) t := fun t ht ↦ by
    have hγt := hγ.contDiffAt (hopen.mem_nhds ht)
    obtain ⟨hregt, hacct⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hin := ((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
      (hasDerivAt_principalNormal (hγt.of_le (by norm_num)) hregt hacct)
    have hgd : ⟪deriv γ t, principalNormal γ t⟫ = 0 := by
      rw [show deriv γ t = ‖deriv γ t‖ • curveTangent γ t by
          rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hregt), one_smul],
        real_inner_smul_left, inner_curveTangent_principalNormal, mul_zero]
    rw [hgd, add_zero, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      h_tan t ht, mul_zero, zero_add, hτ t ht, mul_one] at hin
    have hneg_ρ : HasDerivAt (fun s ↦ -ρ s) (‖deriv γ t‖ * β t) t :=
      hin.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds ht)
        fun s hs ↦ (h_nor s hs).symm)
    exact hneg_ρ.neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)
  have hσ_eq : ∀ t ∈ Ioo a b, σ₀ * ((1 + ρ t ^ 2) * √(1 + ρ t ^ 2)) = -(ρ t * β t) :=
    fun t ht ↦ by
      have hquot : (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) =ᶠ[nhds t] ρ := by
        filter_upwards [hopen.mem_nhds ht] with s hs
        dsimp [ρ]; rw [hτ s hs, div_eq_mul_inv, one_mul]
      have hdrv : deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t =
          -(‖deriv γ t‖ * β t) := by rw [hquot.deriv_eq, (hρ_deriv t ht).deriv]
      have hκ_eq : frenetCurvature γ t = (ρ t)⁻¹ := (inv_inv _).symm
      have hv0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (frenetCurvature_pos_iff.mp (hκ t ht)).1
      have hρ0 : ρ t ≠ 0 := (hρ_pos t ht).ne'
      have h1ρ : 0 < 1 + ρ t ^ 2 := by positivity
      have hsq_sum : frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2 = (1 + ρ t ^ 2) / ρ t ^ 2 := by
        rw [hκ_eq, hτ t ht]; field_simp [hρ0]
      have hrt : √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) = √(1 + ρ t ^ 2) / ρ t := by
        rw [hsq_sum, Real.sqrt_div h1ρ.le, Real.sqrt_sq (hρ_pos t ht).le]
      have hσt := hσ t ht
      rw [normalGeodesicCurvature_def, hdrv, hrt, hsq_sum, hκ_eq] at hσt
      rw [← hσt]; field_simp [hv0, hρ0, h1ρ.ne', (Real.sqrt_pos.mpr h1ρ).ne']
  let P : ℝ[X] := C (σ₀ ^ 2) * (1 + X) ^ 3 - X * (C (r ^ 2) - X)
  have hP_coeff2 : P.coeff 2 = 3 * σ₀ ^ 2 + 1 := by
    have h13 : (1 + X : ℝ[X]) ^ 3 = 1 + C 3 * X + C 3 * X ^ 2 + X ^ 3 := by
      simp only [map_ofNat]; ring
    have hexp : P = C (σ₀ ^ 2) * (1 + C 3 * X + C 3 * X ^ 2 + X ^ 3) -
        (C (r ^ 2) * X - X ^ 2) := by dsimp [P]; rw [h13]; ring
    rw [hexp]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    norm_num; ring
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h2 : P.coeff 2 = 0 := by simp [h0]
    rw [hP_coeff2] at h2; linarith [sq_nonneg σ₀]
  have hP_eval : ∀ t ∈ Ioo a b, P.eval (ρ t ^ 2) = 0 := fun t ht ↦ by
    have h1 := congrArg (· ^ 2) (hσ_eq t ht)
    have hpow : ((1 + ρ t ^ 2) * √(1 + ρ t ^ 2)) ^ 2 = (1 + ρ t ^ 2) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hβ2 : β t ^ 2 = r ^ 2 - ρ t ^ 2 := by have := h_pyth t ht; dsimp [ρ, β]; linarith
    rw [mul_pow, hpow, neg_sq, mul_pow, hβ2] at h1
    simp only [P, eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C]; linarith
  have hu_const : ∀ t ∈ Ioo a b, ρ t ^ 2 = ρ t₀ ^ 2 := fun t ht ↦ by
    by_contra hne
    have hcont := (hρ_c1.continuousOn.pow 2).mono fun _ h ↦ mem_uIcc_Ioo_sh ht₀ ht h
    have hsub : Icc (min (ρ t₀ ^ 2) (ρ t ^ 2)) (max (ρ t₀ ^ 2) (ρ t ^ 2)) ⊆
        ↑P.roots.toFinset := fun y hy ↦ by
      obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hcont hy
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      exact hP_eval s (mem_uIcc_Ioo_sh ht₀ ht hs)
    exact (Set.Icc_infinite (min_lt_max.mpr (Ne.symm hne))).mono hsub P.roots.toFinset.finite_toSet
  have hρ_const : ∀ t ∈ Ioo a b, ρ t = ρ t₀ := fun t ht ↦
    (sq_eq_sq₀ (hρ_pos t ht).le (hρ_pos t₀ ht₀).le).mp (hu_const t ht)
  have hβ_zero : ∀ t ∈ Ioo a b, β t = 0 := fun t ht ↦ by
    have h0 := (hρ_deriv t ht).unique ((hasDerivAt_const t (ρ t₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ht) hρ_const))
    have hv0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (frenetCurvature_pos_iff.mp (hκ t ht)).1
    exact (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left hv0
  have h0_eq := ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds ht₀) hβ_zero)).unique (h_derivB t₀ ht₀)
  rw [hτ t₀ ht₀, mul_one] at h0_eq
  have hpos : 0 < ‖deriv γ t₀‖ * (frenetCurvature γ t₀)⁻¹ :=
    mul_pos (norm_pos_iff.mpr (frenetCurvature_pos_iff.mp (hκ t₀ ht₀)).1) (hρ_pos t₀ ht₀)
  linarith

/-! ### Part 6: Domain-Authentic Witnesses -/

/-- The planar unit circle $\gamma_0(t) = (\cos t, \sin t, 0) \in \mathbb{R}^3$. -/
noncomputable def unitCircle3 (t : ℝ) : ℝ³ := toLp 2 ![Real.cos t, Real.sin t, 0]

/-- Definitional unfolding of `InnerProductGeometry.unitCircle3`. -/
lemma unitCircle3_def (t : ℝ) : unitCircle3 t = toLp 2 ![Real.cos t, Real.sin t, 0] := by rfl

/-- First coordinate of `InnerProductGeometry.unitCircle3`. -/
@[simp, grind =] lemma unitCircle3_apply_zero (t : ℝ) :
    (unitCircle3 t).ofLp 0 = Real.cos t := by rfl

/-- Second coordinate of `InnerProductGeometry.unitCircle3`. -/
@[simp, grind =] lemma unitCircle3_apply_one (t : ℝ) :
    (unitCircle3 t).ofLp 1 = Real.sin t := by rfl

/-- Third coordinate of `InnerProductGeometry.unitCircle3`. -/
@[simp, grind =] lemma unitCircle3_apply_two (t : ℝ) :
    (unitCircle3 t).ofLp 2 = 0 := by rfl

private lemma unitCircle3_eq_circularHelix : unitCircle3 = circularHelix 1 0 := by
  ext t i; fin_cases i <;> simp [unitCircle3_def, circularHelix_def]

/-- `InnerProductGeometry.unitCircle3` is $C^n$ for every $n$. -/
theorem contDiff_unitCircle3 {n : WithTop ℕ∞} : ContDiff ℝ n unitCircle3 := by
  rw [unitCircle3_eq_circularHelix]; exact contDiff_circularHelix 1 0

/-- The Frenet curvature of `InnerProductGeometry.unitCircle3` is identically $1$. -/
@[simp, grind =] theorem frenetCurvature_unitCircle3 (t : ℝ) :
    frenetCurvature unitCircle3 t = 1 := by
  rw [unitCircle3_eq_circularHelix, frenetCurvature_circularHelix one_pos]; norm_num

/-- The Frenet torsion of `InnerProductGeometry.unitCircle3` is identically $0$. -/
@[simp, grind =] theorem frenetTorsion_unitCircle3 (t : ℝ) :
    frenetTorsion unitCircle3 t = 0 := by
  rw [unitCircle3_eq_circularHelix, frenetTorsion_circularHelix one_pos]; norm_num

/-- The normal geodesic curvature of `InnerProductGeometry.unitCircle3` is identically $0$. -/
@[simp, grind =] theorem normalGeodesicCurvature_unitCircle3 (t : ℝ) :
    normalGeodesicCurvature unitCircle3 t = 0 := by
  have hq : (fun s ↦ frenetTorsion unitCircle3 s / frenetCurvature unitCircle3 s) = fun _ ↦ 0 := by
    ext s; simp
  rw [normalGeodesicCurvature_def, hq, deriv_const, mul_zero]

/-- `InnerProductGeometry.unitCircle3` is a slant helix (with $u = e_3$ and $c = 0$) on every
parameter set $s \subseteq \mathbb{R}$. -/
theorem isSlantHelixOn_unitCircle3 (s : Set ℝ) : IsSlantHelixOn unitCircle3 s := by
  rw [isSlantHelixOn_iff]
  refine ⟨fun t _ ↦ by simp, toLp 2 ![0, 0, 1], ?_, 0, fun t _ ↦ ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_toLp_vec3_sh]; norm_num
  · have hd1 : ∀ r, deriv unitCircle3 r = toLp 2 ![-Real.sin r, Real.cos r, 0] := fun r ↦ by
      rw [funext unitCircle3_def]
      exact (hasDerivAt_vec3_sh (Real.hasDerivAt_cos r) (Real.hasDerivAt_sin r)
        (hasDerivAt_const r (0 : ℝ))).deriv
    have hnorm1 : ∀ r, ‖deriv unitCircle3 r‖ = 1 := fun r ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, hd1, norm_sq_toLp_vec3_sh]; linear_combination Real.sin_sq_add_cos_sq r
    have hdd : deriv (deriv unitCircle3) t = toLp 2 ![-Real.cos t, -Real.sin t, 0] := by
      rw [funext hd1]
      exact (hasDerivAt_vec3_sh (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
        (hasDerivAt_const t (0 : ℝ))).deriv
    rw [principalNormal_def, curveNormalAccel_of_unitSpeed contDiff_unitCircle3.contDiffAt
      (Filter.Eventually.of_forall hnorm1), hdd, real_inner_smul_left, inner_toLp_vec3_sh]; ring

/-- `InnerProductGeometry.unitCircle3` is a Salkowski curve on every $s \subseteq \mathbb{R}$. -/
theorem isSalkowskiCurveOn_unitCircle3 (s : Set ℝ) : IsSalkowskiCurveOn unitCircle3 s :=
  ⟨isSlantHelixOn_unitCircle3 s, fun t _ ↦ frenetCurvature_unitCircle3 t⟩

/-- `InnerProductGeometry.unitCircle3` is not a proper slant helix on any $(a, b)$. -/
theorem not_isProperSlantHelixOn_unitCircle3 {a b : ℝ} (hab : a < b) :
    ¬ IsProperSlantHelixOn unitCircle3 (Ioo a b) :=
  not_isProperSlantHelixOn_of_frenetTorsion_eq_zero hab contDiff_unitCircle3.contDiffOn
    (fun t _ ↦ frenetTorsion_unitCircle3 t)

/-- Explicit unit-speed non-planar proper slant helix in $\mathbb{R}^3$:
$\gamma_1(t) = (\frac{1}{40}\cos(8t) + \frac{2}{5}\cos(2t),\;
\frac{1}{40}\sin(8t) + \frac{2}{5}\sin(2t),\; \frac{4}{15}\cos(3t))$. -/
noncomputable def unitSpeedProperSlantHelix (t : ℝ) : ℝ³ := toLp 2 ![
  (1 / 40 : ℝ) * Real.cos (8 * t) + (2 / 5 : ℝ) * Real.cos (2 * t),
  (1 / 40 : ℝ) * Real.sin (8 * t) + (2 / 5 : ℝ) * Real.sin (2 * t),
  (4 / 15 : ℝ) * Real.cos (3 * t)]

/-- Definitional unfolding of `InnerProductGeometry.unitSpeedProperSlantHelix`. -/
lemma unitSpeedProperSlantHelix_def (t : ℝ) : unitSpeedProperSlantHelix t = toLp 2 ![
    (1 / 40 : ℝ) * Real.cos (8 * t) + (2 / 5 : ℝ) * Real.cos (2 * t),
    (1 / 40 : ℝ) * Real.sin (8 * t) + (2 / 5 : ℝ) * Real.sin (2 * t),
    (4 / 15 : ℝ) * Real.cos (3 * t)] := by rfl

/-- First coordinate of `InnerProductGeometry.unitSpeedProperSlantHelix`. -/
@[simp, grind =] lemma unitSpeedProperSlantHelix_apply_zero (t : ℝ) :
    (unitSpeedProperSlantHelix t).ofLp 0 =
      (1 / 40 : ℝ) * Real.cos (8 * t) + (2 / 5 : ℝ) * Real.cos (2 * t) := by rfl

/-- Second coordinate of `InnerProductGeometry.unitSpeedProperSlantHelix`. -/
@[simp, grind =] lemma unitSpeedProperSlantHelix_apply_one (t : ℝ) :
    (unitSpeedProperSlantHelix t).ofLp 1 =
      (1 / 40 : ℝ) * Real.sin (8 * t) + (2 / 5 : ℝ) * Real.sin (2 * t) := by rfl

/-- Third coordinate of `InnerProductGeometry.unitSpeedProperSlantHelix`. -/
@[simp, grind =] lemma unitSpeedProperSlantHelix_apply_two (t : ℝ) :
    (unitSpeedProperSlantHelix t).ofLp 2 = (4 / 15 : ℝ) * Real.cos (3 * t) := by rfl

/-- `InnerProductGeometry.unitSpeedProperSlantHelix` is $C^n$ for every $n$. -/
theorem contDiff_unitSpeedProperSlantHelix {n : WithTop ℕ∞} :
    ContDiff ℝ n unitSpeedProperSlantHelix := by
  refine contDiff_euclidean.mpr fun i ↦ ?_; fin_cases i
  · exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  · exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma deriv_unitSpeedProperSlantHelix (t : ℝ) : deriv unitSpeedProperSlantHelix t =
    toLp 2 ![-(1 / 5 : ℝ) * Real.sin (8 * t) - (4 / 5 : ℝ) * Real.sin (2 * t),
      (1 / 5 : ℝ) * Real.cos (8 * t) + (4 / 5 : ℝ) * Real.cos (2 * t),
      -(4 / 5 : ℝ) * Real.sin (3 * t)] := by
  rw [funext unitSpeedProperSlantHelix_def]
  refine Eq.trans (hasDerivAt_vec3_sh ((hasDerivAt_cos_mul (1 / 40) 8 t).add
      (hasDerivAt_cos_mul (2 / 5) 2 t)) ((hasDerivAt_sin_mul (1 / 40) 8 t).add
      (hasDerivAt_sin_mul (2 / 5) 2 t)) (hasDerivAt_cos_mul (4 / 15) 3 t)).deriv ?_
  ext i; fin_cases i <;> dsimp <;> ring

private lemma deriv_deriv_unitSpeedProperSlantHelix (t : ℝ) :
    deriv (deriv unitSpeedProperSlantHelix) t = (-4 * Real.cos (3 * t)) •
      toLp 2 ![(4 / 5 : ℝ) * Real.cos (5 * t), (4 / 5 : ℝ) * Real.sin (5 * t), 3 / 5] := by
  rw [funext deriv_unitSpeedProperSlantHelix]
  refine Eq.trans (hasDerivAt_vec3_sh ((hasDerivAt_sin_mul (-(1 / 5)) 8 t).sub
      (hasDerivAt_sin_mul (4 / 5) 2 t)) ((hasDerivAt_cos_mul (1 / 5) 8 t).add
      (hasDerivAt_cos_mul (4 / 5) 2 t)) (hasDerivAt_sin_mul (-(4 / 5)) 3 t)).deriv ?_
  have hcos_sum : Real.cos (8 * t) + Real.cos (2 * t) = 2 * Real.cos (3 * t) * Real.cos (5 * t) :=
    by rw [show 8 * t = 5 * t + 3 * t by ring, show 2 * t = 5 * t - 3 * t by ring,
      Real.cos_add, Real.cos_sub]; ring
  have hsin_sum : Real.sin (8 * t) + Real.sin (2 * t) = 2 * Real.cos (3 * t) * Real.sin (5 * t) :=
    by rw [show 8 * t = 5 * t + 3 * t by ring, show 2 * t = 5 * t - 3 * t by ring,
      Real.sin_add, Real.sin_sub]; ring
  ext i; fin_cases i <;> dsimp
  · linear_combination -(8 / 5 : ℝ) * hcos_sum
  · linear_combination -(8 / 5 : ℝ) * hsin_sum
  · ring

/-- `InnerProductGeometry.unitSpeedProperSlantHelix` has unit speed $\|\gamma'_1(t)\| = 1$. -/
@[simp, grind =] theorem norm_deriv_unitSpeedProperSlantHelix (t : ℝ) :
    ‖deriv unitSpeedProperSlantHelix t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, deriv_unitSpeedProperSlantHelix, norm_sq_toLp_vec3_sh]
  have hcos6 : Real.sin (8 * t) * Real.sin (2 * t) + Real.cos (8 * t) * Real.cos (2 * t) =
      1 - 2 * Real.sin (3 * t) ^ 2 := by
    have h6 : Real.cos (6 * t) = 1 - 2 * Real.sin (3 * t) ^ 2 := by
      rw [show 6 * t = 2 * (3 * t) by ring, Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq (3 * t)
    rw [← h6, show 6 * t = 8 * t - 2 * t by ring, Real.cos_sub]; ring
  linear_combination (1 / 25 : ℝ) * Real.sin_sq_add_cos_sq (8 * t) +
    (16 / 25 : ℝ) * Real.sin_sq_add_cos_sq (2 * t) + (8 / 25 : ℝ) * hcos6

private lemma norm_unitVec_properSlantNormal (t : ℝ) :
    ‖(toLp 2 ![(4 / 5 : ℝ) * Real.cos (5 * t), (4 / 5 : ℝ) * Real.sin (5 * t), 3 / 5] : ℝ³)‖ =
      1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_; rw [one_pow, norm_sq_toLp_vec3_sh]
  linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq (5 * t)

/-- Frenet curvature of `unitSpeedProperSlantHelix`: $\kappa_{\gamma_1}(t) = 4 |\cos(3t)|$. -/
theorem frenetCurvature_unitSpeedProperSlantHelix (t : ℝ) :
    frenetCurvature unitSpeedProperSlantHelix t = 4 * |Real.cos (3 * t)| := by
  rw [frenetCurvature_of_unitSpeed contDiff_unitSpeedProperSlantHelix.contDiffAt
      (Filter.Eventually.of_forall norm_deriv_unitSpeedProperSlantHelix),
    deriv_deriv_unitSpeedProperSlantHelix, norm_smul, norm_unitVec_properSlantNormal, mul_one,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Explicit principal normal of `unitSpeedProperSlantHelix` on $(-\pi/6, \pi/6)$. -/
theorem principalNormal_unitSpeedProperSlantHelix {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6)) :
    principalNormal unitSpeedProperSlantHelix t =
      -toLp 2 ![(4 / 5 : ℝ) * Real.cos (5 * t), (4 / 5 : ℝ) * Real.sin (5 * t), 3 / 5] := by
  have hcos : 0 < Real.cos (3 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc_acc : curveNormalAccel unitSpeedProperSlantHelix t = (-4 * Real.cos (3 * t)) •
      toLp 2 ![(4 / 5 : ℝ) * Real.cos (5 * t), (4 / 5 : ℝ) * Real.sin (5 * t), 3 / 5] := by
    rw [curveNormalAccel_of_unitSpeed contDiff_unitSpeedProperSlantHelix.contDiffAt
        (Filter.Eventually.of_forall norm_deriv_unitSpeedProperSlantHelix),
      deriv_deriv_unitSpeedProperSlantHelix]
  rw [principalNormal_def, hc_acc, norm_smul, norm_unitVec_properSlantNormal, mul_one,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hcos,
    smul_smul, show (4 * Real.cos (3 * t))⁻¹ * (-4 * Real.cos (3 * t)) = -1 by
      have := hcos.ne'; field_simp, neg_one_smul]

/-- Frenet torsion of `unitSpeedProperSlantHelix` on $(-\pi/6, \pi/6)$:
$\tau_{\gamma_1}(t) = -4 \sin(3t)$. -/
theorem frenetTorsion_unitSpeedProperSlantHelix {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6)) :
    frenetTorsion unitSpeedProperSlantHelix t = -4 * Real.sin (3 * t) := by
  have hcos : 0 < Real.cos (3 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hκ_pos : 0 < frenetCurvature unitSpeedProperSlantHelix t := by
    rw [frenetCurvature_unitSpeedProperSlantHelix, abs_of_pos hcos]; linarith
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ_pos
  have hT_eq : curveTangent unitSpeedProperSlantHelix t = deriv unitSpeedProperSlantHelix t := by
    rw [curveTangent_def, norm_deriv_unitSpeedProperSlantHelix, inv_one, one_smul]
  have hN_deriv : deriv (principalNormal unitSpeedProperSlantHelix) t =
      toLp 2 ![4 * Real.sin (5 * t), -4 * Real.cos (5 * t), 0] := by
    have hev : principalNormal unitSpeedProperSlantHelix =ᶠ[nhds t]
        fun s ↦ toLp 2 ![-(4 / 5 : ℝ) * Real.cos (5 * s), -(4 / 5 : ℝ) * Real.sin (5 * s),
          -(3 / 5 : ℝ)] := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [principalNormal_unitSpeedProperSlantHelix hs]; ext i; fin_cases i <;> simp [neg_mul]
    rw [hev.deriv_eq, (hasDerivAt_vec3_sh (hasDerivAt_cos_mul (-(4 / 5)) 5 t)
      (hasDerivAt_sin_mul (-(4 / 5)) 5 t) (hasDerivAt_const t _)).deriv]
    ext i; fin_cases i <;> simp
  have hB_inner := congrArg (⟪·, curveBinormal unitSpeedProperSlantHelix t⟫)
    (deriv_principalNormal contDiff_unitSpeedProperSlantHelix.contDiffAt hreg hacc)
  rw [norm_deriv_unitSpeedProperSlantHelix, one_mul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_curveTangent_curveBinormal, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, norm_curveBinormal hreg hacc, one_pow, mul_one, one_mul,
    curveBinormal_eq_cross3, hT_eq, principalNormal_unitSpeedProperSlantHelix ht,
    deriv_unitSpeedProperSlantHelix] at hB_inner
  rw [← hB_inner, hN_deriv, cross3_def, ofLp_toLp, ofLp_neg, ofLp_toLp]
  simp only [inner_toLp_vec3_sh, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.neg_apply]
  have hcos_d1 : Real.sin (5 * t) * Real.cos (8 * t) - Real.cos (5 * t) * Real.sin (8 * t) =
      -Real.sin (3 * t) := by rw [show 3 * t = 8 * t - 5 * t by ring, Real.sin_sub]; ring
  have hcos_d2 : Real.sin (5 * t) * Real.cos (2 * t) - Real.cos (5 * t) * Real.sin (2 * t) =
      Real.sin (3 * t) := by rw [show 3 * t = 5 * t - 2 * t by ring, Real.sin_sub]
  linear_combination -(12 / 25 : ℝ) * hcos_d1 - (48 / 25 : ℝ) * hcos_d2 -
    (64 / 25 : ℝ) * Real.sin (3 * t) * Real.sin_sq_add_cos_sq (5 * t)

/-- `InnerProductGeometry.unitSpeedProperSlantHelix` is a proper slant helix on $(0, \pi/6)$. -/
theorem isProperSlantHelixOn_unitSpeedProperSlantHelix :
    IsProperSlantHelixOn unitSpeedProperSlantHelix (Ioo 0 (Real.pi / 6)) := by
  rw [isProperSlantHelixOn_iff]
  refine ⟨fun t ht ↦ ?_, toLp 2 ![0, 0, 1], ?_, -(3 / 5 : ℝ), by norm_num, fun t ht ↦ ?_⟩
  · have hcos : 0 < Real.cos (3 * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    rw [frenetCurvature_unitSpeedProperSlantHelix, abs_of_pos hcos]; linarith
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_toLp_vec3_sh]; norm_num
  · rw [principalNormal_unitSpeedProperSlantHelix ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩,
      inner_neg_left, inner_toLp_vec3_sh]; ring

/-- The normal geodesic curvature of `unitSpeedProperSlantHelix` on $(-\pi/6, \pi/6)$ is $-3/4$. -/
theorem normalGeodesicCurvature_unitSpeedProperSlantHelix {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6)) :
    normalGeodesicCurvature unitSpeedProperSlantHelix t = -(3 / 4 : ℝ) := by
  have hcos : 0 < Real.cos (3 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hκ : frenetCurvature unitSpeedProperSlantHelix t = 4 * Real.cos (3 * t) := by
    rw [frenetCurvature_unitSpeedProperSlantHelix, abs_of_pos hcos]
  have hev : (fun s ↦ frenetTorsion unitSpeedProperSlantHelix s /
      frenetCurvature unitSpeedProperSlantHelix s) =ᶠ[nhds t]
      fun s ↦ -(Real.sin (3 * s) / Real.cos (3 * s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hcs : 0 < Real.cos (3 * s) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [frenetTorsion_unitSpeedProperSlantHelix hs, frenetCurvature_unitSpeedProperSlantHelix,
      abs_of_pos hcs]; ring
  have htan : HasDerivAt (fun s ↦ -(Real.sin (3 * s) / Real.cos (3 * s)))
      (-(3 / Real.cos (3 * t) ^ 2)) t := by
    have hnum : HasDerivAt (fun s ↦ Real.sin (3 * s)) (3 * Real.cos (3 * t)) t := by
      simpa using (hasDerivAt_sin_mul 1 3 t).congr_deriv (by ring)
    have hden : HasDerivAt (fun s ↦ Real.cos (3 * s)) (-3 * Real.sin (3 * t)) t := by
      simpa using (hasDerivAt_cos_mul 1 3 t).congr_deriv (by ring)
    refine (hnum.div hden hcos.ne').neg.congr_deriv ?_
    have htrig := Real.sin_sq_add_cos_sq (3 * t)
    field_simp [hcos.ne']; nlinarith [htrig]
  have hsum : frenetCurvature unitSpeedProperSlantHelix t ^ 2 +
      frenetTorsion unitSpeedProperSlantHelix t ^ 2 = 16 := by
    rw [hκ, frenetTorsion_unitSpeedProperSlantHelix ht]
    linear_combination 16 * Real.cos_sq_add_sin_sq (3 * t)
  rw [normalGeodesicCurvature_def, hev.deriv_eq, htan.deriv, hsum, hκ,
    norm_deriv_unitSpeedProperSlantHelix, show √(16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp [hcos.ne']; ring

/-- Non-trivial positive witness on `EuclideanSpace ℝ (Fin 3)`: smooth unit-speed proper slant
helix on $(0, \pi/6)$ with strictly positive curvature and nonvanishing torsion. -/
theorem exists_isProperSlantHelixOn_nonplanar :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ 4 γ ∧
      (∀ t ∈ Ioo (0 : ℝ) (Real.pi / 6), 0 < frenetCurvature γ t ∧ frenetTorsion γ t ≠ 0) ∧
      IsProperSlantHelixOn γ (Ioo 0 (Real.pi / 6)) := by
  refine ⟨unitSpeedProperSlantHelix, contDiff_unitSpeedProperSlantHelix, fun t ht ↦ ?_,
    isProperSlantHelixOn_unitSpeedProperSlantHelix⟩
  have hsin : 0 < Real.sin (3 * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  refine ⟨isProperSlantHelixOn_unitSpeedProperSlantHelix.frenetCurvature_pos ht, ?_⟩
  rw [frenetTorsion_unitSpeedProperSlantHelix ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩]; linarith

/-- Separating witness showing `IsSlantHelixOn` is strictly weaker than `IsProperSlantHelixOn`
on nonempty open intervals. -/
theorem exists_isSlantHelixOn_not_isProperSlantHelixOn :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ 4 γ ∧ IsSlantHelixOn γ (Ioo (0 : ℝ) 1) ∧
      ¬ IsProperSlantHelixOn γ (Ioo (0 : ℝ) 1) :=
  ⟨unitCircle3, contDiff_unitCircle3, isSlantHelixOn_unitCircle3 (Ioo 0 1),
    not_isProperSlantHelixOn_unitCircle3 zero_lt_one⟩

end SlantHelixSalkowski

end InnerProductGeometry
