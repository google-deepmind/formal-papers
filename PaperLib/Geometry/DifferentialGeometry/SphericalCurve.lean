module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.TFAE

/-!
# Spherical Space Curves, Wong's Characterization, and the Sabban Frame

Building on `PaperLib.Geometry.DifferentialGeometry.FrenetSerret`,
`PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix`, and
`PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem`, this module develops the extrinsic
differential geometry of spherical curves in Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)`
($\mathbb{R}^3$):

1. **Spherical curves and the Sabban frame**: `InnerProductGeometry.IsSphericalCurveOn` encodes
   curves lying on a sphere of positive radius $r > 0$ centered at some $c \in \mathbb{R}^3$,
   with monotonicity, translation, orthogonal, and scaling invariance. For unit-sphere curves,
   `InnerProductGeometry.sabbanBinormal` defines $S_\gamma(t) = \gamma(t) \times T_\gamma(t)$,
   completing $(\gamma(t), T_\gamma(t), S_\gamma(t))$ to a right-handed orthonormal Sabban frame
   (`InnerProductGeometry.isRightHandedFrame3_sabbanFrame`).
2. **Spherical Frenet identities and Wong's characterization**: for a $C^3$ space curve with
   $\kappa_\gamma > 0$ on $(a, b)$, sphericality implies $\langle \gamma - c, T_\gamma \rangle = 0$,
   $\langle \gamma - c, N_\gamma \rangle = -\kappa_\gamma^{-1}$ (whence $\kappa_\gamma \ge r^{-1}$),
   and $(v \tau_\gamma) \langle \gamma - c, B_\gamma \rangle = -(\kappa_\gamma^{-1})'$. Constant
   curvature on a spherical curve forces $\tau_\gamma = 0$. When $\tau_\gamma \neq 0$, sphericality
   gives Wong's radius-squared identity and second-order ODE; conversely, Wong's ODE implies
   sphericality, Wong's trigonometric formula characterizes spherical curves even without
   $\tau_\gamma \neq 0$, and all four characterizations are equivalent when
   $(\kappa_\gamma^{-1})' \neq 0$.
3. **Sabban indicatrix Frenet invariants**: for a unit-sphere $C^3$ curve with $\kappa_\gamma > 1$,
   we compute the derivative, speed, curvature, principal normal, binormal, and torsion of
   $S_\gamma$.
4. **Canonical witnesses**: small circles `InnerProductGeometry.smallCircleOnSphere` on $S^2$ and
   the non-spherical circular helix `InnerProductGeometry.unitSpeedHelix` satisfying Wong's
   radius-squared identity while failing sphericality, Wong's ODE, and the trigonometric formula.

## Main declarations

- `InnerProductGeometry.IsSphericalCurveOn`, `InnerProductGeometry.sabbanBinormal`,
  `InnerProductGeometry.isRightHandedFrame3_sabbanFrame`: spherical curves and Sabban frame.
- `InnerProductGeometry.inner_sub_curveTangent_eq_zero_of_isSpherical`,
  `InnerProductGeometry.inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical`,
  `InnerProductGeometry.inv_le_frenetCurvature_of_isSpherical`,
  `InnerProductGeometry.inner_sub_curveBinormal_eq_of_isSpherical`: spherical Frenet identities.
- `InnerProductGeometry.frenetTorsion_eq_zero_of_isSpherical_of_curvature_const`,
  `InnerProductGeometry.wong_sq_eq_of_isSpherical`, `InnerProductGeometry.wong_ode_of_isSpherical`,
  `InnerProductGeometry.isSphericalCurveOn_Ioo_of_wong_ode`,
  `InnerProductGeometry.wong_trig_of_isSpherical`,
  `InnerProductGeometry.isSphericalCurveOn_Ioo_of_wong_trig`,
  `InnerProductGeometry.wong_spherical_tfae_of_nonzero_deriv_inv_curvature`: Wong's theorem.
- `InnerProductGeometry.hasDerivAt_sabbanBinormal`,
  `InnerProductGeometry.norm_deriv_sabbanBinormal`,
  `InnerProductGeometry.frenetCurvature_sabbanBinormal`,
  `InnerProductGeometry.principalNormal_sabbanBinormal`,
  `InnerProductGeometry.curveBinormal_sabbanBinormal`,
  `InnerProductGeometry.frenetTorsion_sabbanBinormal`: Frenet invariants of the Sabban indicatrix.
- `InnerProductGeometry.smallCircleOnSphere`, `InnerProductGeometry.wong_sq_unitSpeedHelix`,
  `InnerProductGeometry.not_isSphericalCurveOn_unitSpeedHelix`: witnesses and counterexample.

## References

* Cetin Camci, Levent Kula, Mesut Altinok, *On Spherical Slant Helices in Euclidean 3-Space*,
  arXiv:1308.5532 (2013) (source licensed under CC BY 3.0).
-/

public section

open Filter Matrix Set WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace Topology

namespace InnerProductGeometry

section SphericalCurves

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivAt_zero_on_Ioo_sph {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

private lemma inner_toLp_vec3_sph (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3_sph (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3_sph]; ring

private lemma hasDerivAt_vec3_sph {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma inv_abs_mul_eq_ite {x : ℝ} (hx : x ≠ 0) :
    |x|⁻¹ * x = if 0 < x then (1 : ℝ) else -1 := by
  split_ifs with h
  · rw [abs_of_pos h, inv_mul_cancel₀ h.ne']
  · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne]

private lemma deriv_eq_speed_smul_tangent {γ : ℝ → ℝ³} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    deriv γ t = ‖deriv γ t‖ • curveTangent γ t := by
  rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]

private lemma inner_deriv_principalNormal_self_eq_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) : ⟪deriv γ t, principalNormal γ t⟫ = 0 := by
  rw [deriv_eq_speed_smul_tangent hreg, real_inner_smul_left,
    inner_curveTangent_principalNormal, mul_zero]

private lemma inner_deriv_curveBinormal_self_eq_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) : ⟪deriv γ t, curveBinormal γ t⟫ = 0 := by
  rw [deriv_eq_speed_smul_tangent hreg, real_inner_smul_left,
    inner_curveTangent_curveBinormal, mul_zero]

private lemma contDiffAt_cross3_sph {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ cross3 (f s) (g s)) t := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma cross_deriv_contDiffAt_ne_zero {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContDiffAt ℝ 2 (deriv γ) t ∧ ContDiffAt ℝ 1 (deriv (deriv γ)) t ∧
      ContDiffAt ℝ 1 (fun s ↦ cross3 (deriv γ s) (deriv (deriv γ) s)) t ∧
      cross3 (deriv γ t) (deriv (deriv γ) t) ≠ 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 : ContDiffAt ℝ 2 (deriv γ) t := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv γ)) t := hd1.derivWithin (m := 1) (by norm_num)
  refine ⟨hd1, hd2, contDiffAt_cross3_sph (hd1.of_le (by norm_num)) hd2, ?_⟩
  rw [cross3_def]
  exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc

private lemma eventually_regular_on_nhds {γ : ℝ → ℝ³} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hκ : 0 < frenetCurvature γ t) :
    ∀ᶠ s in nhds t,
      s ∈ Ioo a b ∧ ContDiffAt ℝ 3 γ s ∧ deriv γ s ≠ 0 ∧ 0 < frenetCurvature γ s := by
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  obtain ⟨hd1, _, hW, hW0⟩ := cross_deriv_contDiffAt_ne_zero hγt hκ
  filter_upwards [isOpen_Ioo.mem_nhds ht, hγt.eventually (by simp),
    hd1.continuousAt.eventually_ne hreg, hW.continuousAt.eventually_ne hW0] with
    s hs_mem hs3 hs_reg hs_W
  have hs_acc : curveNormalAccel γ s ≠ 0 := by
    rw [curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hs_reg]
    simpa [cross3_def] using hs_W
  exact ⟨hs_mem, hs3, hs_reg, frenetCurvature_pos_iff.mpr ⟨hs_reg, hs_acc⟩⟩

private lemma contDiffAt_frenetCurvature_sph {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContDiffAt ℝ 1 (frenetCurvature γ) t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  obtain ⟨hd1, _, hW, hW0⟩ := cross_deriv_contDiffAt_ne_zero hγ hκ
  have hdiv : ContDiffAt ℝ 1
      (fun s ↦ ‖cross3 (deriv γ s) (deriv (deriv γ) s)‖ / ‖deriv γ s‖ ^ 3) t :=
    (hW.norm ℝ hW0).div (((hd1.of_le (by norm_num)).norm ℝ hreg).pow 3)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))
  refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [frenetCurvature_eq_norm_crossProduct_div, cross3_def]

private lemma contDiffAt_inv_frenetCurvature_sph {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContDiffAt ℝ 1 (fun u ↦ (frenetCurvature γ u)⁻¹) t :=
  (contDiffAt_frenetCurvature_sph hγ hκ).inv hκ.ne'

private lemma continuousAt_frenetTorsion_sph {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContinuousAt (frenetTorsion γ) t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  obtain ⟨hd1, hd2, hW, hW0⟩ := cross_deriv_contDiffAt_ne_zero hγ hκ
  have hd3 : ContDiffAt ℝ 0 (deriv (deriv (deriv γ))) t := hd2.derivWithin (m := 0) (by norm_num)
  have hdiv : ContinuousAt
      (fun s ↦ ⟪cross3 (deriv γ s) (deriv (deriv γ) s), deriv (deriv (deriv γ)) s⟫ /
        ‖cross3 (deriv γ s) (deriv (deriv γ) s)‖ ^ 2) t :=
    ((hW.of_le zero_le_one).continuousAt.inner hd3.continuousAt).div
      ((hW.of_le zero_le_one).continuousAt.norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW0))
  refine hdiv.congr ?_
  filter_upwards [hγ.eventually (by simp), hd1.continuousAt.eventually_ne hreg,
    hW.continuousAt.eventually_ne hW0] with s hs3 hs_reg hs_W
  have hs_acc : curveNormalAccel γ s ≠ 0 := by
    rw [curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hs_reg]
    simpa [cross3_def] using hs_W
  rw [frenetTorsion_eq_inner_crossProduct_div hs3 hs_reg hs_acc, cross3_def]

private lemma norm_sq_eq_frenet_coords {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (v : ℝ³) :
    ‖v‖ ^ 2 = ⟪v, curveTangent γ t⟫ ^ 2 + ⟪v, principalNormal γ t⟫ ^ 2 +
      ⟪v, curveBinormal γ t⟫ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  calc
    ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
    _ = ⟪⟪curveTangent γ t, v⟫ • curveTangent γ t +
            ⟪principalNormal γ t, v⟫ • principalNormal γ t +
            ⟪curveBinormal γ t, v⟫ • curveBinormal γ t,
          ⟪curveTangent γ t, v⟫ • curveTangent γ t +
            ⟪principalNormal γ t, v⟫ • principalNormal γ t +
            ⟪curveBinormal γ t, v⟫ • curveBinormal γ t⟫ := by
        rw [← hf.eq_inner_smul_add v]
    _ = ⟪v, curveTangent γ t⟫ ^ 2 + ⟪v, principalNormal γ t⟫ ^ 2 +
          ⟪v, curveBinormal γ t⟫ ^ 2 := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hf.inner_t_t, hf.inner_n_n, hf.inner_b_b, hf.inner_t_n, hf.inner_n_t,
          hf.inner_t_b, hf.inner_b_t, hf.inner_n_b, hf.inner_b_n]
        rw [real_inner_comm (curveTangent γ t) v, real_inner_comm (principalNormal γ t) v,
          real_inner_comm (curveBinormal γ t) v]
        ring

private lemma norm_sq_sub_frenet_center {γ : ℝ → ℝ³} {t : ℝ} {c₀ : ℝ³} {ρ ψ : ℝ}
    (hκ : 0 < frenetCurvature γ t)
    (hc : γ t + ρ • principalNormal γ t + ψ • curveBinormal γ t = c₀) :
    ‖γ t - c₀‖ ^ 2 = ρ ^ 2 + ψ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hdiff : γ t - c₀ = -(ρ • principalNormal γ t + ψ • curveBinormal γ t) := by
    rw [← hc]; abel
  have hcoords := norm_sq_eq_frenet_coords hκ (γ t - c₀)
  rw [hdiff, inner_neg_left, inner_neg_left, inner_neg_left, inner_add_left, inner_add_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hf.inner_n_t, hf.inner_b_t,
    hf.inner_n_n, hf.inner_b_n, hf.inner_n_b, hf.inner_b_b, ← hdiff] at hcoords
  linarith

private lemma hasDerivAt_frenet_center_zero {γ : ℝ → ℝ³} {ρ ψ : ℝ → ℝ} {s : ℝ}
    (hγs : ContDiffAt ℝ 3 γ s) (hκ : 0 < frenetCurvature γ s)
    (hρ_eq : ρ s = (frenetCurvature γ s)⁻¹)
    (hρ_has : HasDerivAt ρ ((‖deriv γ s‖ * frenetTorsion γ s) * ψ s) s)
    (hψ_has : HasDerivAt ψ (-(‖deriv γ s‖ * frenetTorsion γ s) * ρ s) s) :
    HasDerivAt (fun u ↦ γ u + ρ u • principalNormal γ u + ψ u • curveBinormal γ u) 0 s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγd : HasDerivAt γ (‖deriv γ s‖ • curveTangent γ s) s := by
    rw [← deriv_eq_speed_smul_tangent hreg]
    exact (hγs.differentiableAt (by norm_num)).hasDerivAt
  refine ((hγd.add (hρ_has.smul (hasDerivAt_principalNormal hγs hreg hacc))).add
    (hψ_has.smul (hasDerivAt_curveBinormal hγs hreg hacc))).congr_deriv ?_
  have h1 : ‖deriv γ s‖ - ρ s * (‖deriv γ s‖ * frenetCurvature γ s) = 0 := by
    rw [hρ_eq]; field_simp [hκ.ne']; ring
  have hlin :
      ‖deriv γ s‖ • curveTangent γ s +
          (ρ s • (-(‖deriv γ s‖ * frenetCurvature γ s) • curveTangent γ s +
            (‖deriv γ s‖ * frenetTorsion γ s) • curveBinormal γ s) +
          (‖deriv γ s‖ * frenetTorsion γ s * ψ s) • principalNormal γ s) +
          (ψ s • (-(‖deriv γ s‖ * frenetTorsion γ s) • principalNormal γ s) +
            (-(‖deriv γ s‖ * frenetTorsion γ s) * ρ s) • curveBinormal γ s) =
        (‖deriv γ s‖ - ρ s * (‖deriv γ s‖ * frenetCurvature γ s)) • curveTangent γ s := by
    module
  rw [hlin, h1, zero_smul]

/-! ### Spherical Curves and the Sabban Frame -/

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a **spherical curve** of radius $r$ on
a parameter set $s \subseteq \mathbb{R}$ if $r > 0$ and there exists a center $c \in \mathbb{R}^3$
such that $\|\gamma(t) - c\| = r$ for all $t \in s$. -/
def IsSphericalCurveOn (γ : ℝ → ℝ³) (r : ℝ) (s : Set ℝ) : Prop :=
  0 < r ∧ ∃ c : ℝ³, ∀ t ∈ s, ‖γ t - c‖ = r

/-- Definitional unfolding of `InnerProductGeometry.IsSphericalCurveOn`. -/
lemma isSphericalCurveOn_def (γ : ℝ → ℝ³) (r : ℝ) (s : Set ℝ) :
    IsSphericalCurveOn γ r s = (0 < r ∧ ∃ c : ℝ³, ∀ t ∈ s, ‖γ t - c‖ = r) := by rfl

/-- Logical characterization of `InnerProductGeometry.IsSphericalCurveOn`. -/
lemma isSphericalCurveOn_iff {γ : ℝ → ℝ³} {r : ℝ} {s : Set ℝ} :
    IsSphericalCurveOn γ r s ↔ 0 < r ∧ ∃ c : ℝ³, ∀ t ∈ s, ‖γ t - c‖ = r := Iff.rfl

/-- Restriction of a spherical curve to a subset remains spherical with the same radius. -/
theorem IsSphericalCurveOn.mono {γ : ℝ → ℝ³} {r : ℝ} {s₁ s₂ : Set ℝ}
    (h : IsSphericalCurveOn γ r s₂) (hsub : s₁ ⊆ s₂) :
    IsSphericalCurveOn γ r s₁ :=
  ⟨h.1, h.2.imp fun _ hc t ht ↦ hc t (hsub ht)⟩

/-- Left translation invariance of `InnerProductGeometry.IsSphericalCurveOn`. -/
theorem IsSphericalCurveOn.const_add {γ : ℝ → ℝ³} {r : ℝ} {s : Set ℝ}
    (h : IsSphericalCurveOn γ r s) (a : ℝ³) :
    IsSphericalCurveOn (fun t ↦ a + γ t) r s := by
  rcases h with ⟨hr, c, hc⟩
  exact ⟨hr, a + c, fun t ht ↦ by simpa [add_sub_add_left_eq_sub] using hc t ht⟩

/-- Right translation invariance of `InnerProductGeometry.IsSphericalCurveOn`. -/
theorem IsSphericalCurveOn.add_const {γ : ℝ → ℝ³} {r : ℝ} {s : Set ℝ}
    (h : IsSphericalCurveOn γ r s) (a : ℝ³) :
    IsSphericalCurveOn (fun t ↦ γ t + a) r s := by
  rcases h with ⟨hr, c, hc⟩
  exact ⟨hr, c + a, fun t ht ↦ by simpa [add_sub_add_right_eq_sub] using hc t ht⟩

/-- Linear isometry invariance of `InnerProductGeometry.IsSphericalCurveOn`. -/
theorem IsSphericalCurveOn.linearIsometryEquiv {γ : ℝ → ℝ³} {r : ℝ} {s : Set ℝ}
    (h : IsSphericalCurveOn γ r s) (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    IsSphericalCurveOn (fun t ↦ ρ (γ t)) r s := by
  rcases h with ⟨hr, c, hc⟩
  exact ⟨hr, ρ c, fun t ht ↦ by rw [← map_sub, ρ.norm_map, hc t ht]⟩

/-- Scaling invariance of `InnerProductGeometry.IsSphericalCurveOn` for nonzero scalar factors. -/
theorem IsSphericalCurveOn.smul {γ : ℝ → ℝ³} {r : ℝ} {s : Set ℝ}
    (h : IsSphericalCurveOn γ r s) {k : ℝ} (hk : k ≠ 0) :
    IsSphericalCurveOn (fun t ↦ k • γ t) (|k| * r) s := by
  rcases h with ⟨hr, c, hc⟩
  refine ⟨mul_pos (abs_pos.mpr hk) hr, k • c, fun t ht ↦ ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, hc t ht]

/-- Positive scaling invariance of `InnerProductGeometry.IsSphericalCurveOn`. -/
theorem IsSphericalCurveOn.smul_pos {γ : ℝ → ℝ³} {r : ℝ} {s : Set ℝ}
    (h : IsSphericalCurveOn γ r s) {k : ℝ} (hk : 0 < k) :
    IsSphericalCurveOn (fun t ↦ k • γ t) (k * r) s := by
  simpa [abs_of_pos hk] using h.smul hk.ne'

/-- The **Sabban binormal** $S_\gamma(t) = \gamma(t) \times T_\gamma(t)$ of a space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $t \in \mathbb{R}$. -/
noncomputable def sabbanBinormal (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  cross3 (γ t) (curveTangent γ t)

/-- Definitional unfolding of `InnerProductGeometry.sabbanBinormal`. -/
lemma sabbanBinormal_def (γ : ℝ → ℝ³) (t : ℝ) :
    sabbanBinormal γ t = cross3 (γ t) (curveTangent γ t) := by rfl

/-- The Sabban binormal of a constant space curve vanishes at every parameter. -/
@[simp]
lemma sabbanBinormal_const (x : ℝ³) (t : ℝ) : sabbanBinormal (fun _ ↦ x) t = 0 := by
  simp [sabbanBinormal_def]

/-- The curve vector $\gamma(t)$ is orthogonal to its Sabban binormal $S_\gamma(t)$. -/
@[simp, grind =]
theorem inner_self_sabbanBinormal (γ : ℝ → ℝ³) (t : ℝ) : ⟪γ t, sabbanBinormal γ t⟫ = 0 := by
  rw [sabbanBinormal_def, inner_self_cross3]

/-- The Sabban binormal $S_\gamma(t)$ is orthogonal to $\gamma(t)$. -/
@[simp, grind =]
theorem inner_sabbanBinormal_self (γ : ℝ → ℝ³) (t : ℝ) : ⟪sabbanBinormal γ t, γ t⟫ = 0 := by
  rw [real_inner_comm, inner_self_sabbanBinormal]

/-- The unit tangent $T_\gamma(t)$ is orthogonal to the Sabban binormal $S_\gamma(t)$. -/
@[simp, grind =]
theorem inner_curveTangent_sabbanBinormal (γ : ℝ → ℝ³) (t : ℝ) :
    ⟪curveTangent γ t, sabbanBinormal γ t⟫ = 0 := by
  rw [sabbanBinormal_def, inner_cross3_self]

/-- The Sabban binormal $S_\gamma(t)$ is orthogonal to the unit tangent $T_\gamma(t)$. -/
@[simp, grind =]
theorem inner_sabbanBinormal_curveTangent (γ : ℝ → ℝ³) (t : ℝ) :
    ⟪sabbanBinormal γ t, curveTangent γ t⟫ = 0 := by
  rw [real_inner_comm, inner_curveTangent_sabbanBinormal]

/-- At a regular point on the unit sphere where $\langle \gamma(t), T_\gamma(t) \rangle = 0$, the
Sabban binormal $S_\gamma(t)$ has unit norm $\|S_\gamma(t)\| = 1$. -/
theorem norm_sabbanBinormal {γ : ℝ → ℝ³} {t : ℝ}
    (hsph : ‖γ t‖ = 1) (hreg : deriv γ t ≠ 0) (horth : ⟪γ t, curveTangent γ t⟫ = 0) :
    ‖sabbanBinormal γ t‖ = 1 := by
  rw [sabbanBinormal_def, norm_cross3_of_inner_eq_zero horth, hsph, norm_curveTangent hreg, mul_one]

/-- At a regular point on the unit sphere where $\langle \gamma(t), T_\gamma(t) \rangle = 0$, the
triple $(\gamma(t), T_\gamma(t), S_\gamma(t))$ forms a right-handed orthonormal frame in
$\mathbb{R}^3$. -/
theorem isRightHandedFrame3_sabbanFrame {γ : ℝ → ℝ³} {t : ℝ}
    (hsph : ‖γ t‖ = 1) (hreg : deriv γ t ≠ 0) (horth : ⟪γ t, curveTangent γ t⟫ = 0) :
    IsRightHandedFrame3 (γ t) (curveTangent γ t) (sabbanBinormal γ t) :=
  (isRightHandedFrame3_iff _ _ _).mpr
    ⟨hsph, norm_curveTangent hreg, horth, sabbanBinormal_def γ t⟩

/-- Any proper orthogonal linear isometry $\rho : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$
($\det \rho = 1$) commutes with `InnerProductGeometry.sabbanBinormal` at differentiable points. -/
theorem sabbanBinormal_linearIsometryEquiv_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (hγ : DifferentiableAt ℝ γ t) :
    sabbanBinormal (fun s ↦ ρ (γ s)) t = ρ (sabbanBinormal γ t) := by
  have hT : curveTangent (fun s ↦ ρ (γ s)) t = ρ (curveTangent γ t) := by
    simpa using curveTangent_rigidMotion ρ.toLinearIsometry 0 hγ
  rw [sabbanBinormal_def, sabbanBinormal_def, hT, cross3_linearIsometryEquiv_of_det_one hdet]

/-! ### Spherical Frenet Identities and Wong's Characterization -/

/-- If a curve $\gamma$ is differentiable at $t \in (a, b)$ and lies on a sphere of radius $r$
centered at $c$ on $(a, b)$, then $\langle \gamma(t) - c, T_\gamma(t) \rangle = 0$. -/
theorem inner_sub_curveTangent_eq_zero_of_isSpherical {γ : ℝ → ℝ³} {c : ℝ³} {a b r t : ℝ}
    (ht : t ∈ Ioo a b) (hγ : DifferentiableAt ℝ γ t) (hsph : ∀ s ∈ Ioo a b, ‖γ s - c‖ = r) :
    ⟪γ t - c, curveTangent γ t⟫ = 0 := by
  have hnorm_sq : (fun s ↦ ⟪γ s - c, γ s - c⟫) =ᶠ[nhds t] fun _ ↦ r ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [real_inner_self_eq_norm_sq, hsph s hs]
  have hd : HasDerivAt (fun s ↦ ⟪γ s - c, γ s - c⟫) (2 * ⟪γ t - c, deriv γ t⟫) t := by
    have hsub := hγ.hasDerivAt.sub_const c
    refine (hsub.inner ℝ hsub).congr_deriv ?_
    rw [real_inner_comm (deriv γ t) (γ t - c)]
    ring
  have h0 : 2 * ⟪γ t - c, deriv γ t⟫ = 0 :=
    hd.unique ((hasDerivAt_const t (r ^ 2)).congr_of_eventuallyEq hnorm_sq)
  rw [curveTangent_def, real_inner_smul_right, show ⟪γ t - c, deriv γ t⟫ = 0 by linarith,
    mul_zero]

/-- If $\gamma$ is $C^2$ on $(a, b)$, lies on a sphere of radius $r$ centered at $c$ on $(a, b)$,
and has $\kappa_\gamma(t) > 0$ at $t \in (a, b)$, then
$\langle \gamma(t) - c, N_\gamma(t) \rangle = -\kappa_\gamma(t)^{-1}$. -/
theorem inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical
    {γ : ℝ → ℝ³} {c : ℝ³} {a b r t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s - c‖ = r)
    (hκ : 0 < frenetCurvature γ t) :
    ⟪γ t - c, principalNormal γ t⟫ = -(frenetCurvature γ t)⁻¹ := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hγt : ContDiffAt ℝ 2 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hev : (fun s ↦ ⟪γ s - c, curveTangent γ s⟫) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact inner_sub_curveTangent_eq_zero_of_isSpherical hs
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)) hsph
  have h0 : ⟪γ t - c, (‖deriv γ t‖ * frenetCurvature γ t) • principalNormal γ t⟫ +
      ⟪deriv γ t, curveTangent γ t⟫ = 0 :=
    ((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
      (hasDerivAt_curveTangent hγt hreg)
    |>.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hderiv_T : ⟪deriv γ t, curveTangent γ t⟫ = ‖deriv γ t‖ := by
    nth_rw 1 [deriv_eq_speed_smul_tangent hreg]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_curveTangent hreg, one_pow, mul_one]
  rw [hderiv_T, real_inner_smul_right] at h0
  have hlin : 1 + frenetCurvature γ t * ⟪γ t - c, principalNormal γ t⟫ = 0 :=
    (mul_eq_zero.mp (show ‖deriv γ t‖ *
      (1 + frenetCurvature γ t * ⟪γ t - c, principalNormal γ t⟫) = 0 by linarith)).resolve_left
      (norm_ne_zero_iff.mpr hreg)
  field_simp [hκ.ne']
  linarith

/-- Curvature lower bound for spherical curves: if $\gamma$ is $C^2$ and spherical of radius $r$ on
$(a, b)$ with $\kappa_\gamma(t) > 0$ at $t \in (a, b)$, then $r^{-1} \le \kappa_\gamma(t)$. -/
theorem inv_le_frenetCurvature_of_isSpherical {γ : ℝ → ℝ³} {a b r t : ℝ}
    (ht : t ∈ Ioo a b) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hsph : IsSphericalCurveOn γ r (Ioo a b)) (hκ : 0 < frenetCurvature γ t) :
    r⁻¹ ≤ frenetCurvature γ t := by
  rcases hsph with ⟨_, c, hc⟩
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hN := inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical ht hγ hc hκ
  have hcs := abs_real_inner_le_norm (γ t - c) (principalNormal γ t)
  rw [hN, hc t ht, norm_principalNormal hacc, mul_one, abs_neg,
    abs_of_pos (inv_pos.mpr hκ)] at hcs
  exact inv_le_of_inv_le₀ hκ hcs

/-- Unit-sphere curvature lower bound for spherical curves of radius $1$:
$1 \le \kappa_\gamma(t)$. -/
theorem one_le_frenetCurvature_of_isSpherical {γ : ℝ → ℝ³} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hsph : IsSphericalCurveOn γ 1 (Ioo a b)) (hκ : 0 < frenetCurvature γ t) :
    1 ≤ frenetCurvature γ t := by
  simpa using inv_le_frenetCurvature_of_isSpherical ht hγ hsph hκ

/-- Unit-sphere curvature lower bound: if $\|\gamma(s)\| = 1$ on $(a, b)$, then
$1 \le \kappa_\gamma(t)$ whenever $\kappa_\gamma(t) > 0$. -/
theorem one_le_frenetCurvature_of_unitSphere {γ : ℝ → ℝ³} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1) (hκ : 0 < frenetCurvature γ t) :
    1 ≤ frenetCurvature γ t :=
  one_le_frenetCurvature_of_isSpherical ht hγ ⟨one_pos, 0, fun s hs ↦ by simpa using hsph s hs⟩ hκ

/-- Spherical binormal inner-product relation without assuming nonvanishing torsion:
$(\|\gamma'(t)\| \tau_\gamma(t)) \langle \gamma(t) - c, B_\gamma(t) \rangle =
-(\kappa_\gamma^{-1})'(t)$. -/
theorem mul_frenetTorsion_mul_inner_sub_curveBinormal_of_isSpherical
    {γ : ℝ → ℝ³} {c : ℝ³} {a b r t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s - c‖ = r)
    (hκ : 0 < frenetCurvature γ t) :
    (‖deriv γ t‖ * frenetTorsion γ t) * ⟪γ t - c, curveBinormal γ t⟫ =
      -deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hlhs := ((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
    (hasDerivAt_principalNormal hγt hreg hacc)
  have hρ_diff : DifferentiableAt ℝ (fun u ↦ (frenetCurvature γ u)⁻¹) t :=
    (contDiffAt_inv_frenetCurvature_sph hγt hκ).differentiableAt one_ne_zero
  have hev : (fun s ↦ -(frenetCurvature γ s)⁻¹) =ᶠ[nhds t]
      fun s ↦ ⟪γ s - c, principalNormal γ s⟫ := by
    filter_upwards [eventually_regular_on_nhds ht hγ hκ] with s ⟨hs_mem, _, _, hs_κ⟩
    exact (inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical
      hs_mem (hγ.of_le (by norm_num)) hsph hs_κ).symm
  have heq := (hlhs.congr_of_eventuallyEq hev).unique hρ_diff.hasDerivAt.neg
  have hT0 : ⟪γ t - c, curveTangent γ t⟫ = 0 :=
    inner_sub_curveTangent_eq_zero_of_isSpherical ht (hγt.differentiableAt (by norm_num)) hsph
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_deriv_principalNormal_self_eq_zero hreg, add_zero, hT0, mul_zero, zero_add] at heq
  exact heq

/-- Explicit binormal component of $\gamma(t) - c$ for a $C^3$ spherical curve with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$:
$\langle \gamma(t) - c, B_\gamma(t) \rangle = -(\|\gamma'(t)\| \tau_\gamma(t))^{-1}
(\kappa_\gamma^{-1})'(t)$. -/
theorem inner_sub_curveBinormal_eq_of_isSpherical
    {γ : ℝ → ℝ³} {c : ℝ³} {a b r t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s - c‖ = r)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    ⟪γ t - c, curveBinormal γ t⟫ =
      -(‖deriv γ t‖ * frenetTorsion γ t)⁻¹ * deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hmul := mul_frenetTorsion_mul_inner_sub_curveBinormal_of_isSpherical ht hγ hsph hκ
  have hvt : ‖deriv γ t‖ * frenetTorsion γ t ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hreg) hτ
  calc
    ⟪γ t - c, curveBinormal γ t⟫ =
        (‖deriv γ t‖ * frenetTorsion γ t)⁻¹ *
          ((‖deriv γ t‖ * frenetTorsion γ t) * ⟪γ t - c, curveBinormal γ t⟫) := by
      rw [← mul_assoc, inv_mul_cancel₀ hvt, one_mul]
    _ = -(‖deriv γ t‖ * frenetTorsion γ t)⁻¹ * deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t := by
      rw [hmul]; ring

/-- **Constant-curvature spherical curves have vanishing torsion** (zero-derivative form): if
$\gamma$ is $C^3$ and spherical on $(a, b)$ with $\kappa_\gamma > 0$ and $(\kappa_\gamma^{-1})' = 0$
on $(a, b)$, then $\tau_\gamma(t) = 0$ for all $t \in (a, b)$. -/
theorem frenetTorsion_eq_zero_of_isSpherical_of_deriv_inv_curvature_eq_zero
    {γ : ℝ → ℝ³} {a b r : ℝ} (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hsph : IsSphericalCurveOn γ r (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hκ' : ∀ t ∈ Ioo a b, deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t = 0) :
    ∀ t ∈ Ioo a b, frenetTorsion γ t = 0 := by
  rcases hsph with ⟨_, c, hc⟩
  intro t ht
  have hρ_const : ∀ s ∈ Ioo a b, (frenetCurvature γ s)⁻¹ = (frenetCurvature γ t)⁻¹ := fun s hs ↦ by
    refine eq_of_hasDerivAt_zero_on_Ioo_sph (f := fun u ↦ (frenetCurvature γ u)⁻¹)
      (fun u hu ↦ ?_) hs ht
    have hdu := (contDiffAt_inv_frenetCurvature_sph
      (hγ.contDiffAt (isOpen_Ioo.mem_nhds hu)) (hκ u hu)).differentiableAt one_ne_zero
    simpa [hκ' u hu] using hdu.hasDerivAt
  have hBsq : ∀ s ∈ Ioo a b,
      ⟪γ s - c, curveBinormal γ s⟫ ^ 2 = r ^ 2 - (frenetCurvature γ t)⁻¹ ^ 2 := fun s hs ↦ by
    have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
    have hcoords := norm_sq_eq_frenet_coords (hκ s hs) (γ s - c)
    rw [hc s hs,
      inner_sub_curveTangent_eq_zero_of_isSpherical hs (hγs.differentiableAt (by norm_num)) hc,
      inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical hs (hγ.of_le (by norm_num)) hc
        (hκ s hs),
      hρ_const s hs] at hcoords
    linarith
  by_cases hzero : r ^ 2 - (frenetCurvature γ t)⁻¹ ^ 2 = 0
  · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hev : (fun s ↦ ⟪γ s - c, curveBinormal γ s⟫) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact sq_eq_zero_iff.mp (by rw [hBsq s hs, hzero])
    have h0 := ((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
      (hasDerivAt_curveBinormal hγt hreg hacc)
      |>.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    rw [inner_deriv_curveBinormal_self_eq_zero hreg, add_zero, real_inner_smul_right,
      inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical ht (hγ.of_le (by norm_num)) hc
        (hκ t ht)] at h0
    have hvt : ‖deriv γ t‖ * (frenetCurvature γ t)⁻¹ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hreg) (inv_ne_zero (hκ t ht).ne')
    exact (mul_eq_zero.mp (show frenetTorsion γ t *
      (‖deriv γ t‖ * (frenetCurvature γ t)⁻¹) = 0 by linarith)).resolve_right hvt
  · have hBt_ne : ⟪γ t - c, curveBinormal γ t⟫ ≠ 0 := fun h0 ↦
      hzero (by simpa [h0] using (hBsq t ht).symm)
    obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hmul := mul_frenetTorsion_mul_inner_sub_curveBinormal_of_isSpherical ht hγ hc (hκ t ht)
    rw [hκ' t ht, neg_zero] at hmul
    exact (mul_eq_zero.mp (show frenetTorsion γ t *
      (‖deriv γ t‖ * ⟪γ t - c, curveBinormal γ t⟫) = 0 by linarith)).resolve_right
      (mul_ne_zero (norm_ne_zero_iff.mpr hreg) hBt_ne)

/-- **Constant-curvature spherical curves have vanishing torsion**: if $\gamma$ is $C^3$ and
spherical on $(a, b)$ with constant Frenet curvature $\kappa_\gamma(t) = \kappa_0$ on $(a, b)$,
then $\tau_\gamma(t) = 0$ for all $t \in (a, b)$. -/
theorem frenetTorsion_eq_zero_of_isSpherical_of_curvature_const
    {γ : ℝ → ℝ³} {a b r κ₀ : ℝ} (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hsph : IsSphericalCurveOn γ r (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, frenetCurvature γ t = κ₀) :
    ∀ t ∈ Ioo a b, frenetTorsion γ t = 0 := by
  by_cases hκpos : 0 < κ₀
  · refine frenetTorsion_eq_zero_of_isSpherical_of_deriv_inv_curvature_eq_zero hγ hsph
      (fun t ht ↦ by rw [hκ t ht]; exact hκpos) (fun t ht ↦ ?_)
    have hev : (fun u ↦ (frenetCurvature γ u)⁻¹) =ᶠ[nhds t] fun _ ↦ κ₀⁻¹ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      rw [hκ u hu]
    rw [hev.deriv_eq, deriv_const]
  · intro t ht
    have hκ0 : frenetCurvature γ t = 0 :=
      le_antisymm (by rw [hκ t ht]; exact not_lt.mp hκpos) (frenetCurvature_nonneg γ t)
    rw [frenetCurvature_def, mul_eq_zero, inv_eq_zero, sq_eq_zero_iff, norm_eq_zero,
      norm_eq_zero] at hκ0
    rcases hκ0 with hreg | hacc
    · simp [frenetTorsion_def, hreg]
    · simp [frenetTorsion_def, principalNormal_def, hacc]

/-- **Wong's radius-squared identity** for spherical curves: if $\gamma$ is $C^3$ and spherical of
radius $r$ on $(a, b)$ with $\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$ at $t \in (a, b)$,
then $\kappa_\gamma(t)^{-2} + \bigl((\|\gamma'(t)\|\tau_\gamma(t))^{-1}
(\kappa_\gamma^{-1})'(t)\bigr)^2 = r^2$. -/
theorem wong_sq_eq_of_isSpherical {γ : ℝ → ℝ³} {a b r t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : IsSphericalCurveOn γ r (Ioo a b))
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    (frenetCurvature γ t)⁻¹ ^ 2 +
        ((‖deriv γ t‖ * frenetTorsion γ t)⁻¹ * deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t) ^ 2 =
      r ^ 2 := by
  rcases hsph with ⟨_, c, hc⟩
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hcoords := norm_sq_eq_frenet_coords hκ (γ t - c)
  rw [hc t ht,
    inner_sub_curveTangent_eq_zero_of_isSpherical ht (hγt.differentiableAt (by norm_num)) hc,
    inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical ht (hγ.of_le (by norm_num)) hc
      hκ,
    inner_sub_curveBinormal_eq_of_isSpherical ht hγ hc hκ hτ] at hcoords
  linarith

/-- **Wong's differential equation** for spherical curves: if $\gamma$ is $C^3$ and spherical of
radius $r$ on $(a, b)$ with $\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$ at $t \in (a, b)$,
then $\|\gamma'(t)\|^{-1} \bigl((\|\gamma'\| \tau_\gamma)^{-1} (\kappa_\gamma^{-1})'\bigr)'(t) +
\tau_\gamma(t) / \kappa_\gamma(t) = 0$. -/
theorem wong_ode_of_isSpherical {γ : ℝ → ℝ³} {a b r t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : IsSphericalCurveOn γ r (Ioo a b))
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    ‖deriv γ t‖⁻¹ *
        deriv (fun u ↦ (‖deriv γ u‖ * frenetTorsion γ u)⁻¹ *
          deriv (fun v ↦ (frenetCurvature γ v)⁻¹) u) t +
      frenetTorsion γ t / frenetCurvature γ t = 0 := by
  rcases hsph with ⟨_, c, hc⟩
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hτ_cont : ContinuousAt (frenetTorsion γ) t := continuousAt_frenetTorsion_sph hγt hκ
  have hev :
      (fun u ↦ (‖deriv γ u‖ * frenetTorsion γ u)⁻¹ *
        deriv (fun v ↦ (frenetCurvature γ v)⁻¹) u) =ᶠ[nhds t]
      fun u ↦ -⟪γ u - c, curveBinormal γ u⟫ := by
    filter_upwards [eventually_regular_on_nhds ht hγ hκ, hτ_cont.eventually_ne hτ] with
      u ⟨hu_mem, _, _, hu_κ⟩ hu_τ
    rw [inner_sub_curveBinormal_eq_of_isSpherical hu_mem hγ hc hu_κ hu_τ]; ring
  have hneg : HasDerivAt (fun u ↦ -⟪γ u - c, curveBinormal γ u⟫)
      (-(⟪γ t - c, -(‖deriv γ t‖ * frenetTorsion γ t) • principalNormal γ t⟫ +
        ⟪deriv γ t, curveBinormal γ t⟫)) t :=
    (((hγt.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
      (hasDerivAt_curveBinormal hγt hreg hacc)).neg
  rw [hev.deriv_eq, hneg.deriv, inner_deriv_curveBinormal_self_eq_zero hreg, add_zero,
    real_inner_smul_right,
    inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical ht (hγ.of_le (by norm_num)) hc
      hκ]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hκ0 : frenetCurvature γ t ≠ 0 := hκ.ne'
  field_simp [hn0, hκ0]
  ring

/-- **Sufficiency of Wong's differential equation (fixed radius)**: if $\gamma$ is $C^3$ on
$(a, b)$ with $\kappa_\gamma > 0$, $\tau_\gamma \neq 0$, Wong's ODE holds on $(a, b)$, and
Wong's radius-squared expression equals $r^2$ ($r > 0$) at some $t_0 \in (a, b)$, then $\gamma$
is spherical of radius $r$ on $(a, b)$. -/
theorem isSphericalCurveOn_Ioo_of_wong_ode_of_eq {γ : ℝ → ℝ³} {a b r t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hr : 0 < r) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (hode : ∀ t ∈ Ioo a b,
      ‖deriv γ t‖⁻¹ *
          deriv (fun u ↦ (‖deriv γ u‖ * frenetTorsion γ u)⁻¹ *
            deriv (fun v ↦ (frenetCurvature γ v)⁻¹) u) t +
        frenetTorsion γ t / frenetCurvature γ t = 0)
    (hr0 : (frenetCurvature γ t₀)⁻¹ ^ 2 +
      ((‖deriv γ t₀‖ * frenetTorsion γ t₀)⁻¹ *
        deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t₀) ^ 2 = r ^ 2) :
    IsSphericalCurveOn γ r (Ioo a b) := by
  let ρ : ℝ → ℝ := fun u ↦ (frenetCurvature γ u)⁻¹
  let σ : ℝ → ℝ := fun u ↦ (‖deriv γ u‖ * frenetTorsion γ u)⁻¹ * deriv ρ u
  let c : ℝ → ℝ³ := fun u ↦ γ u + ρ u • principalNormal γ u + σ u • curveBinormal γ u
  have hc_has : ∀ s ∈ Ioo a b, HasDerivAt c 0 s := fun s hs ↦ by
    obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hγs : ContDiffAt ℝ 3 γ s := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
    have hn0 : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    have hκ0 : frenetCurvature γ s ≠ 0 := (hκ s hs).ne'
    have hσ_deriv : deriv σ s = -(‖deriv γ s‖ * frenetTorsion γ s) / frenetCurvature γ s := by
      have ho := hode s hs
      change ‖deriv γ s‖⁻¹ * deriv σ s + frenetTorsion γ s / frenetCurvature γ s = 0 at ho
      field_simp [hn0, hκ0] at ho ⊢; linarith
    have hρ_has : HasDerivAt ρ ((‖deriv γ s‖ * frenetTorsion γ s) * σ s) s := by
      refine ((contDiffAt_inv_frenetCurvature_sph hγs (hκ s hs)).differentiableAt
        one_ne_zero).hasDerivAt.congr_deriv ?_
      dsimp only [ρ, σ]; field_simp [hn0, hτ s hs]
    have hσ_has : HasDerivAt σ (-(‖deriv γ s‖ * frenetTorsion γ s) * ρ s) s := by
      refine (differentiableAt_of_deriv_ne_zero (by
        rw [hσ_deriv]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn0 (hτ s hs))) hκ0)).hasDerivAt.congr_deriv
        ?_
      dsimp only [ρ]; rw [hσ_deriv]; field_simp [hκ0]
    exact hasDerivAt_frenet_center_zero hγs (hκ s hs) rfl hρ_has hσ_has
  have hc_const : ∀ s ∈ Ioo a b, c s = c t₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on_Ioo_sph hc_has hs ht₀
  refine ⟨hr, c t₀, fun s hs ↦ ?_⟩
  have hnorm_sq_has : ∀ u ∈ Ioo a b, HasDerivAt (fun w ↦ ‖γ w - c t₀‖ ^ 2) 0 u := fun u hu ↦ by
    obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ u hu)
    have hγu := hγ.contDiffAt (isOpen_Ioo.mem_nhds hu)
    have hsq := ((hγu.differentiableAt (by norm_num)).hasDerivAt.sub_const (c t₀)).inner ℝ
      ((hγu.differentiableAt (by norm_num)).hasDerivAt.sub_const (c t₀))
    simp only [← real_inner_self_eq_norm_sq] at hsq ⊢
    refine hsq.congr_deriv ?_
    have hdiff_vec : γ u - c t₀ = -(ρ u • principalNormal γ u + σ u • curveBinormal γ u) := by
      rw [← hc_const u hu]; dsimp only [c]; abel
    have horth : ⟪γ u - c t₀, deriv γ u⟫ = 0 := by
      rw [hdiff_vec, deriv_eq_speed_smul_tangent hreg, inner_neg_left, real_inner_smul_right,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_principalNormal_curveTangent, inner_curveBinormal_curveTangent,
        mul_zero, mul_zero, add_zero, mul_zero, neg_zero]
    rw [horth, zero_add, real_inner_comm, horth]
  have hsq_eq := eq_of_hasDerivAt_zero_on_Ioo_sph hnorm_sq_has hs ht₀
  rw [show ‖γ t₀ - c t₀‖ ^ 2 = r ^ 2 by
    rw [norm_sq_sub_frenet_center (hκ t₀ ht₀) (rfl : c t₀ = c t₀)]; exact hr0] at hsq_eq
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq_eq

/-- **Sufficiency of Wong's differential equation**: if $\gamma$ is $C^3$ on $(a, b)$ ($a < b$)
with $\kappa_\gamma > 0$, $\tau_\gamma \neq 0$, and Wong's ODE holds on $(a, b)$, then there exists
$r > 0$ such that $\gamma$ is spherical of radius $r$ on $(a, b)$. -/
theorem isSphericalCurveOn_Ioo_of_wong_ode {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (hode : ∀ t ∈ Ioo a b,
      ‖deriv γ t‖⁻¹ *
          deriv (fun u ↦ (‖deriv γ u‖ * frenetTorsion γ u)⁻¹ *
            deriv (fun v ↦ (frenetCurvature γ v)⁻¹) u) t +
        frenetTorsion γ t / frenetCurvature γ t = 0) :
    ∃ r > 0, IsSphericalCurveOn γ r (Ioo a b) := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let rsq : ℝ := (frenetCurvature γ t₀)⁻¹ ^ 2 +
    ((‖deriv γ t₀‖ * frenetTorsion γ t₀)⁻¹ * deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t₀) ^ 2
  have hrsq_pos : 0 < rsq := by
    dsimp only [rsq]
    linarith [pow_pos (inv_pos.mpr (hκ t₀ ht₀)) 2,
      sq_nonneg ((‖deriv γ t₀‖ * frenetTorsion γ t₀)⁻¹ *
        deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t₀)]
  exact ⟨√rsq, Real.sqrt_pos.mpr hrsq_pos, isSphericalCurveOn_Ioo_of_wong_ode_of_eq ht₀
    (Real.sqrt_pos.mpr hrsq_pos) hγ hκ hτ hode (Real.sq_sqrt hrsq_pos.le).symm⟩

/-- **Wong's trigonometric representation (necessity)**: if $\gamma$ is $C^3$ and spherical of
radius $r$ on $(a, b)$ ($a < b$) with $\kappa_\gamma > 0$, and $\theta$ satisfies
$\theta'(t) = \|\gamma'(t)\| \tau_\gamma(t)$ on $(a, b)$, then there exist $A, B \in \mathbb{R}$
with $\sqrt{A^2 + B^2} = r$ and $\kappa_\gamma(t)^{-1} = A \cos\theta(t) + B \sin\theta(t)$ for
all $t \in (a, b)$. -/
theorem wong_trig_of_isSpherical {γ : ℝ → ℝ³} {θ : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hθ : ∀ t ∈ Ioo a b, HasDerivAt θ (‖deriv γ t‖ * frenetTorsion γ t) t)
    (hsph : IsSphericalCurveOn γ r (Ioo a b)) :
    ∃ A B : ℝ, √(A ^ 2 + B ^ 2) = r ∧
      ∀ t ∈ Ioo a b, (frenetCurvature γ t)⁻¹ = A * Real.cos (θ t) + B * Real.sin (θ t) := by
  rcases hsph with ⟨hr, c, hc⟩
  let u : ℝ → ℝ := fun s ↦ ⟪γ s - c, principalNormal γ s⟫
  let v : ℝ → ℝ := fun s ↦ ⟪γ s - c, curveBinormal γ s⟫
  let X : ℝ → ℝ := fun s ↦ u s * Real.cos (θ s) - v s * Real.sin (θ s)
  let Y : ℝ → ℝ := fun s ↦ u s * Real.sin (θ s) + v s * Real.cos (θ s)
  have hu_has : ∀ s ∈ Ioo a b, HasDerivAt u ((‖deriv γ s‖ * frenetTorsion γ s) * v s) s :=
    fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
      refine (((hγs.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
        (hasDerivAt_principalNormal hγs hreg hacc)).congr_deriv ?_
      rw [inner_deriv_principalNormal_self_eq_zero hreg, add_zero, inner_add_right,
        real_inner_smul_right, real_inner_smul_right,
        inner_sub_curveTangent_eq_zero_of_isSpherical hs (hγs.differentiableAt (by norm_num)) hc,
        mul_zero, zero_add]
  have hv_has : ∀ s ∈ Ioo a b, HasDerivAt v (-(‖deriv γ s‖ * frenetTorsion γ s) * u s) s :=
    fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
      refine (((hγs.differentiableAt (by norm_num)).hasDerivAt.sub_const c).inner ℝ
        (hasDerivAt_curveBinormal hγs hreg hacc)).congr_deriv ?_
      rw [inner_deriv_curveBinormal_self_eq_zero hreg, add_zero, real_inner_smul_right]
  have hX_has : ∀ s ∈ Ioo a b, HasDerivAt X 0 s := fun s hs ↦ by
    refine (((hu_has s hs).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθ s hs))).sub
      ((hv_has s hs).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθ s hs)))).congr_deriv ?_
    dsimp only [Function.comp_def]; ring
  have hY_has : ∀ s ∈ Ioo a b, HasDerivAt Y 0 s := fun s hs ↦ by
    refine (((hu_has s hs).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθ s hs))).add
      ((hv_has s hs).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθ s hs)))).congr_deriv ?_
    dsimp only [Function.comp_def]; ring
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨-X t₀, -Y t₀, ?_, fun t ht ↦ ?_⟩
  · have hsum : (-X t₀) ^ 2 + (-Y t₀) ^ 2 = u t₀ ^ 2 + v t₀ ^ 2 := by
      dsimp only [X, Y]
      linear_combination (u t₀ ^ 2 + v t₀ ^ 2) * Real.sin_sq_add_cos_sq (θ t₀)
    have hγt0 := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht₀)
    have hcoords := norm_sq_eq_frenet_coords (hκ t₀ ht₀) (γ t₀ - c)
    rw [hc t₀ ht₀,
      inner_sub_curveTangent_eq_zero_of_isSpherical ht₀ (hγt0.differentiableAt (by norm_num)) hc]
      at hcoords
    rw [hsum, show u t₀ ^ 2 + v t₀ ^ 2 = r ^ 2 by dsimp only [u, v]; linarith,
      Real.sqrt_sq hr.le]
  · have hXt : X t = X t₀ := eq_of_hasDerivAt_zero_on_Ioo_sph hX_has ht ht₀
    have hYt : Y t = Y t₀ := eq_of_hasDerivAt_zero_on_Ioo_sph hY_has ht ht₀
    have hu_eq : u t = -(frenetCurvature γ t)⁻¹ :=
      inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical ht (hγ.of_le (by norm_num)) hc
        (hκ t ht)
    have hcomb : X t * Real.cos (θ t) + Y t * Real.sin (θ t) = u t := by
      dsimp only [X, Y]
      linear_combination u t * Real.sin_sq_add_cos_sq (θ t)
    rw [hXt, hYt, hu_eq] at hcomb
    linarith

/-- **Wong's trigonometric representation (sufficiency)**: if $\gamma$ is $C^3$ on $(a, b)$
($a < b$) with $\kappa_\gamma > 0$, $\theta'(t) = \|\gamma'(t)\| \tau_\gamma(t)$ on $(a, b)$,
$r > 0$, and $\kappa_\gamma(t)^{-1} = A \cos\theta(t) + B \sin\theta(t)$ on $(a, b)$ with
$\sqrt{A^2 + B^2} = r$, then $\gamma$ is spherical of radius $r$ on $(a, b)$. -/
theorem isSphericalCurveOn_Ioo_of_wong_trig {γ : ℝ → ℝ³} {θ : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hr : 0 < r) (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hθ : ∀ t ∈ Ioo a b, HasDerivAt θ (‖deriv γ t‖ * frenetTorsion γ t) t)
    (htrig : ∃ A B : ℝ, √(A ^ 2 + B ^ 2) = r ∧
      ∀ t ∈ Ioo a b, (frenetCurvature γ t)⁻¹ = A * Real.cos (θ t) + B * Real.sin (θ t)) :
    IsSphericalCurveOn γ r (Ioo a b) := by
  rcases htrig with ⟨A, B, hAB, hκ_eq⟩
  let ρ : ℝ → ℝ := fun s ↦ A * Real.cos (θ s) + B * Real.sin (θ s)
  let ψ : ℝ → ℝ := fun s ↦ -A * Real.sin (θ s) + B * Real.cos (θ s)
  let c : ℝ → ℝ³ := fun s ↦ γ s + ρ s • principalNormal γ s + ψ s • curveBinormal γ s
  have hc_has : ∀ s ∈ Ioo a b, HasDerivAt c 0 s := fun s hs ↦ by
    have hγs := hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)
    have hcos := (Real.hasDerivAt_cos (θ s)).comp s (hθ s hs)
    have hsin := (Real.hasDerivAt_sin (θ s)).comp s (hθ s hs)
    have hρ_has : HasDerivAt ρ ((‖deriv γ s‖ * frenetTorsion γ s) * ψ s) s := by
      refine ((hcos.const_mul A).add (hsin.const_mul B)).congr_deriv ?_
      dsimp only [ψ, Function.comp_def]; ring
    have hψ_has : HasDerivAt ψ (-(‖deriv γ s‖ * frenetTorsion γ s) * ρ s) s := by
      refine ((hsin.const_mul (-A)).add (hcos.const_mul B)).congr_deriv ?_
      dsimp only [ρ, Function.comp_def]; ring
    exact hasDerivAt_frenet_center_zero hγs (hκ s hs) (hκ_eq s hs).symm hρ_has hψ_has
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨hr, c t₀, fun s hs ↦ ?_⟩
  have hsq : ‖γ s - c t₀‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_sub_frenet_center (hκ s hs) (eq_of_hasDerivAt_zero_on_Ioo_sph hc_has hs ht₀)]
    have hABsq : A ^ 2 + B ^ 2 = r ^ 2 := by rw [← hAB, Real.sq_sqrt (by positivity)]
    have hρψ : ρ s ^ 2 + ψ s ^ 2 = A ^ 2 + B ^ 2 := by
      dsimp only [ρ, ψ]; linear_combination (A ^ 2 + B ^ 2) * Real.sin_sq_add_cos_sq (θ s)
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq

/-- **Wong's trigonometric characterization** (iff form): for a $C^3$ curve $\gamma$ on
$(a, b)$ ($a < b$) with $\kappa_\gamma > 0$, $\theta'(t) = \|\gamma'(t)\| \tau_\gamma(t)$, and
$r > 0$, $\gamma$ is spherical of radius $r$ on $(a, b)$ iff $\kappa_\gamma(t)^{-1} =
A \cos\theta(t) + B \sin\theta(t)$ on $(a, b)$ for some $A, B$ with $\sqrt{A^2 + B^2} = r$. -/
theorem isSphericalCurveOn_Ioo_iff_wong_trig {γ : ℝ → ℝ³} {θ : ℝ → ℝ} {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hθ : ∀ t ∈ Ioo a b, HasDerivAt θ (‖deriv γ t‖ * frenetTorsion γ t) t) :
    IsSphericalCurveOn γ r (Ioo a b) ↔
      ∃ A B : ℝ, √(A ^ 2 + B ^ 2) = r ∧
        ∀ t ∈ Ioo a b, (frenetCurvature γ t)⁻¹ = A * Real.cos (θ t) + B * Real.sin (θ t) :=
  ⟨wong_trig_of_isSpherical hab hγ hκ hθ, isSphericalCurveOn_Ioo_of_wong_trig hab hr hγ hκ hθ⟩

/-- **Wong's four-way spherical characterization (`TFAE`)**: for a $C^3$ curve $\gamma$ on
$(a, b)$ ($a < b$) with $\kappa_\gamma > 0$, $\tau_\gamma \neq 0$,
$(\kappa_\gamma^{-1})' \neq 0$, an antiderivative $\theta$ with
$\theta' = \|\gamma'\| \tau_\gamma$, and fixed $r > 0$, the spherical condition, Wong's
radius-squared identity, Wong's ODE with matching radius at a point, and Wong's trigonometric
curvature representation are equivalent. -/
theorem wong_spherical_tfae_of_nonzero_deriv_inv_curvature {γ : ℝ → ℝ³} {θ : ℝ → ℝ}
    {a b r : ℝ} (hab : a < b) (hr : 0 < r) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (hκ' : ∀ t ∈ Ioo a b, deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t ≠ 0)
    (hθ : ∀ t ∈ Ioo a b, HasDerivAt θ (‖deriv γ t‖ * frenetTorsion γ t) t) :
    List.TFAE
      [IsSphericalCurveOn γ r (Ioo a b),
       ∀ t ∈ Ioo a b, (frenetCurvature γ t)⁻¹ ^ 2 +
         ((‖deriv γ t‖ * frenetTorsion γ t)⁻¹ * deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t) ^ 2 =
         r ^ 2,
       (∀ t ∈ Ioo a b,
         ‖deriv γ t‖⁻¹ *
             deriv (fun u ↦ (‖deriv γ u‖ * frenetTorsion γ u)⁻¹ *
               deriv (fun v ↦ (frenetCurvature γ v)⁻¹) u) t +
           frenetTorsion γ t / frenetCurvature γ t = 0) ∧
         ∃ t₀ ∈ Ioo a b, (frenetCurvature γ t₀)⁻¹ ^ 2 +
           ((‖deriv γ t₀‖ * frenetTorsion γ t₀)⁻¹ *
             deriv (fun u ↦ (frenetCurvature γ u)⁻¹) t₀) ^ 2 = r ^ 2,
       ∃ A B : ℝ, √(A ^ 2 + B ^ 2) = r ∧
         ∀ t ∈ Ioo a b, (frenetCurvature γ t)⁻¹ = A * Real.cos (θ t) + B * Real.sin (θ t)] := by
  let ρ : ℝ → ℝ := fun u ↦ (frenetCurvature γ u)⁻¹
  let σ : ℝ → ℝ := fun u ↦ (‖deriv γ u‖ * frenetTorsion γ u)⁻¹ * deriv ρ u
  tfae_have 1 → 2 := fun hsph t ht ↦ wong_sq_eq_of_isSpherical ht hγ hsph (hκ t ht) (hτ t ht)
  tfae_have 2 → 3 := fun hsq ↦ by
    let t₀ : ℝ := (a + b) / 2
    have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    refine ⟨fun t ht ↦ ?_, t₀, ht₀, hsq t₀ ht₀⟩
    obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hρ_on : ContDiffOn ℝ 1 ρ (Ioo a b) := fun u hu ↦
      (contDiffAt_inv_frenetCurvature_sph (hγ.contDiffAt (isOpen_Ioo.mem_nhds hu))
        (hκ u hu)).contDiffWithinAt
    have hρ'_cont : ContinuousAt (deriv ρ) t :=
      (hρ_on.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds ht)
    have hvt_ne : ‖deriv γ t‖ * frenetTorsion γ t ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mpr hreg) (hτ t ht)
    have hσ_cont : ContinuousAt σ t :=
      (((hγt.derivWithin (m := 2) (by norm_num)).continuousAt.norm.mul
        (continuousAt_frenetTorsion_sph hγt (hκ t ht))).inv₀ hvt_ne).mul hρ'_cont
    have hσ_ne : σ t ≠ 0 := mul_ne_zero (inv_ne_zero hvt_ne) (hκ' t ht)
    have hρ_diff : DifferentiableAt ℝ ρ t :=
      (contDiffAt_inv_frenetCurvature_sph hγt (hκ t ht)).differentiableAt one_ne_zero
    have hσ_sq : ∀ u ∈ Ioo a b, σ u ^ 2 = r ^ 2 - ρ u ^ 2 := fun u hu ↦ by
      have hsqu := hsq u hu; change ρ u ^ 2 + σ u ^ 2 = r ^ 2 at hsqu; linarith
    have hrad_diff : DifferentiableAt ℝ (fun u ↦ √(r ^ 2 - ρ u ^ 2)) t :=
      ((differentiableAt_const (r ^ 2)).sub (hρ_diff.pow 2)).sqrt
        (by change r ^ 2 - ρ t ^ 2 ≠ 0; rw [← hσ_sq t ht]; exact (sq_pos_of_ne_zero hσ_ne).ne')
    have hσ_diff : DifferentiableAt ℝ σ t := by
      rcases lt_or_gt_of_ne hσ_ne with hneg | hpos
      · refine hrad_diff.neg.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht, hσ_cont.eventually (Iio_mem_nhds hneg)] with
          u hu hu_neg
        change σ u = -√(r ^ 2 - ρ u ^ 2)
        rw [← hσ_sq u hu, Real.sqrt_sq_eq_abs, abs_of_neg hu_neg, neg_neg]
      · refine hrad_diff.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht, hσ_cont.eventually (Ioi_mem_nhds hpos)] with
          u hu hu_pos
        rw [← hσ_sq u hu, Real.sqrt_sq hu_pos.le]
    have h0 := ((hρ_diff.hasDerivAt.pow 2).add (hσ_diff.hasDerivAt.pow 2)).unique
      ((hasDerivAt_const t (r ^ 2)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu; exact hsq u hu))
    have hderiv_rel : 2 * ρ t * deriv ρ t + 2 * σ t * deriv σ t = 0 := by
      simpa [mul_assoc, mul_comm] using h0
    have hlin : (frenetCurvature γ t)⁻¹ +
        (‖deriv γ t‖ * frenetTorsion γ t)⁻¹ * deriv σ t = 0 :=
      (mul_eq_zero.mp (show 2 * deriv ρ t * ((frenetCurvature γ t)⁻¹ +
        (‖deriv γ t‖ * frenetTorsion γ t)⁻¹ * deriv σ t) = 0 by
        dsimp only [ρ, σ] at hderiv_rel ⊢; linarith)).resolve_left
        (mul_ne_zero two_ne_zero (hκ' t ht))
    have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    have hκ0 : frenetCurvature γ t ≠ 0 := (hκ t ht).ne'
    change ‖deriv γ t‖⁻¹ * deriv σ t + frenetTorsion γ t / frenetCurvature γ t = 0
    field_simp [hn0, hκ0]; field_simp [hn0, hτ t ht, hκ0] at hlin; linarith
  tfae_have 3 → 1 := fun ⟨hode, t₀, ht₀, hr0⟩ ↦
    isSphericalCurveOn_Ioo_of_wong_ode_of_eq ht₀ hr hγ hκ hτ hode hr0
  tfae_have 1 → 4 := wong_trig_of_isSpherical hab hγ hκ hθ
  tfae_have 4 → 1 := isSphericalCurveOn_Ioo_of_wong_trig hab hr hγ hκ hθ
  tfae_finish

/-! ### Frenet Invariants of the Sabban Indicatrix -/

/-- For a $C^2$ curve on the unit sphere ($\|\gamma(s)\| = 1$ on $(a, b)$) with
$\kappa_\gamma(t) > 0$, $\langle \gamma(t), B_\gamma(t) \rangle^2 = 1 - \kappa_\gamma(t)^{-2}$. -/
theorem inner_curveBinormal_sq_of_unitSphere {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    ⟪γ t, curveBinormal γ t⟫ ^ 2 = 1 - (frenetCurvature γ t)⁻¹ ^ 2 := by
  have hγt : ContDiffAt ℝ 2 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hc : ∀ s ∈ Ioo a b, ‖γ s - 0‖ = 1 := fun s hs ↦ by simpa using hsph s hs
  have hcoords := norm_sq_eq_frenet_coords hκ (γ t - 0)
  rw [hc t ht,
    inner_sub_curveTangent_eq_zero_of_isSpherical ht (hγt.differentiableAt (by norm_num)) hc,
    inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical ht hγ hc hκ] at hcoords
  simp only [sub_zero] at hcoords
  linarith

/-- For a $C^2$ curve on the unit sphere with $\kappa_\gamma(t) > 1$, the normal component
$\langle \gamma(t), B_\gamma(t) \rangle$ is nonzero. -/
theorem inner_curveBinormal_ne_zero_of_unitSphere {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    ⟪γ t, curveBinormal γ t⟫ ≠ 0 := by
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  have hsq := inner_curveBinormal_sq_of_unitSphere ht hγ hsph hκpos
  have hinv_lt : (frenetCurvature γ t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
  have hinv_sq_lt : (frenetCurvature γ t)⁻¹ ^ 2 < 1 := by
    have hnonneg : 0 ≤ (frenetCurvature γ t)⁻¹ := inv_nonneg.mpr hκpos.le
    nlinarith
  exact sq_pos_iff.mp (by linarith)

/-- Derivative (`HasDerivAt`) of the Sabban binormal $S_\gamma = \gamma \times T_\gamma$ at any
$C^2$ regular point:
$S'_\gamma(t) = (\|\gamma'(t)\| \kappa_\gamma(t)) (\gamma(t) \times N_\gamma(t))$. -/
theorem hasDerivAt_sabbanBinormal {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (sabbanBinormal γ)
      ((‖deriv γ t‖ * frenetCurvature γ t) • cross3 (γ t) (principalNormal γ t)) t := by
  have hcross0 : cross3 (deriv γ t) (curveTangent γ t) = 0 := by
    rw [deriv_eq_speed_smul_tangent hreg, cross3_smul_left, cross3_self, smul_zero]
  refine (hasDerivAt_cross3 ((hγ.differentiableAt (by norm_num)).hasDerivAt)
    (hasDerivAt_curveTangent hγ hreg)).congr_deriv ?_
  rw [hcross0, zero_add, cross3_smul_right]

/-- On the unit sphere with $\kappa_\gamma(t) > 0$,
$\gamma(t) \times N_\gamma(t) = -\langle \gamma(t), B_\gamma(t) \rangle T_\gamma(t)$. -/
theorem cross3_principalNormal_of_unitSphere {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    cross3 (γ t) (principalNormal γ t) = -⟪γ t, curveBinormal γ t⟫ • curveTangent γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hc : ∀ s ∈ Ioo a b, ‖γ s - 0‖ = 1 := fun s hs ↦ by simpa using hsph s hs
  have hγt : ContDiffAt ℝ 2 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hT0 : ⟪curveTangent γ t, γ t⟫ = 0 := by
    rw [real_inner_comm]
    simpa using inner_sub_curveTangent_eq_zero_of_isSpherical ht
      (hγt.differentiableAt (by norm_num)) hc
  have hexp := hf.eq_inner_smul_add (γ t)
  rw [hT0, zero_smul, zero_add] at hexp
  nth_rw 1 [hexp]
  rw [cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, zero_add,
    hf.cross3_b_n, smul_neg, real_inner_comm (curveBinormal γ t) (γ t), neg_smul]

/-- Tangent-collinear `HasDerivAt` formula for the Sabban binormal on the unit sphere:
$S'_\gamma(t) = -\bigl(\|\gamma'(t)\| \kappa_\gamma(t) \langle \gamma(t), B_\gamma(t) \rangle\bigr)
T_\gamma(t)$. -/
theorem hasDerivAt_sabbanBinormal_of_unitSphere {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) :
    HasDerivAt (sabbanBinormal γ)
      (-(‖deriv γ t‖ * frenetCurvature γ t * ⟪γ t, curveBinormal γ t⟫) • curveTangent γ t) t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  refine (hasDerivAt_sabbanBinormal (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)) hreg).congr_deriv ?_
  rw [cross3_principalNormal_of_unitSphere ht hγ hsph hκ, smul_smul, mul_neg, mul_assoc]

/-- Speed of the Sabban binormal indicatrix on the unit sphere: for $\kappa_\gamma(t) > 1$,
$\|S'_\gamma(t)\| = \|\gamma'(t)\| \sqrt{\kappa_\gamma(t)^2 - 1}$. -/
theorem norm_deriv_sabbanBinormal {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 2 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    ‖deriv (sabbanBinormal γ) t‖ = ‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 - 1) := by
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκpos
  have hd := (hasDerivAt_sabbanBinormal_of_unitSphere ht hγ hsph hκpos).deriv
  have hBsq := inner_curveBinormal_sq_of_unitSphere ht hγ hsph hκpos
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hd, norm_smul, norm_curveTangent hreg, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (by nlinarith), neg_sq, mul_pow, mul_pow, hBsq]
  field_simp [hκpos.ne']

private noncomputable def sabbanSpeedFactor (γ : ℝ → ℝ³) (s : ℝ) : ℝ :=
  -(‖deriv γ s‖ * frenetCurvature γ s * ⟪γ s, curveBinormal γ s⟫)

private lemma sabban_factor_eq_and_accel {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    deriv (sabbanBinormal γ) t = sabbanSpeedFactor γ t • curveTangent γ t ∧
      |sabbanSpeedFactor γ t| = ‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 - 1) ∧
      |sabbanSpeedFactor γ t|⁻¹ * sabbanSpeedFactor γ t =
        -(if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) ∧
      curveNormalAccel (sabbanBinormal γ) t =
        (sabbanSpeedFactor γ t * ‖deriv γ t‖ * frenetCurvature γ t) • principalNormal γ t := by
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκpos
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hf_eq : deriv (sabbanBinormal γ) t = sabbanSpeedFactor γ t • curveTangent γ t :=
    (hasDerivAt_sabbanBinormal_of_unitSphere ht (hγ.of_le (by norm_num)) hsph hκpos).deriv
  have hnorm_f : |sabbanSpeedFactor γ t| = ‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 - 1) := by
    have h := norm_deriv_sabbanBinormal ht (hγ.of_le (by norm_num)) hsph hκ
    rwa [hf_eq, norm_smul, norm_curveTangent hreg, mul_one, Real.norm_eq_abs] at h
  have hBne : ⟪γ t, curveBinormal γ t⟫ ≠ 0 :=
    inner_curveBinormal_ne_zero_of_unitSphere ht (hγ.of_le (by norm_num)) hsph hκ
  have hvk : 0 < ‖deriv γ t‖ * frenetCurvature γ t := mul_pos (norm_pos_iff.mpr hreg) hκpos
  have hsgn : |sabbanSpeedFactor γ t|⁻¹ * sabbanSpeedFactor γ t =
      -(if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) := by
    have h1 : sabbanSpeedFactor γ t =
        (‖deriv γ t‖ * frenetCurvature γ t) * (-⟪γ t, curveBinormal γ t⟫) := by
      dsimp only [sabbanSpeedFactor]; ring
    rw [h1, abs_mul, abs_of_pos hvk, _root_.mul_inv_rev, abs_neg]
    have hcancel : |⟪γ t, curveBinormal γ t⟫|⁻¹ * (‖deriv γ t‖ * frenetCurvature γ t)⁻¹ *
        ((‖deriv γ t‖ * frenetCurvature γ t) * -⟪γ t, curveBinormal γ t⟫) =
        -(|⟪γ t, curveBinormal γ t⟫|⁻¹ * ⟪γ t, curveBinormal γ t⟫) := by
      field_simp [hvk.ne']
    rw [hcancel, inv_abs_mul_eq_ite hBne]
  have hev_deriv :
      deriv (sabbanBinormal γ) =ᶠ[nhds t] fun s ↦ sabbanSpeedFactor γ s • curveTangent γ s := by
    filter_upwards [eventually_regular_on_nhds ht hγ hκpos] with s ⟨hs_mem, _, _, hs_κ⟩
    exact (hasDerivAt_sabbanBinormal_of_unitSphere hs_mem (hγ.of_le (by norm_num)) hsph
      hs_κ).deriv
  have hf_diff : DifferentiableAt ℝ (sabbanSpeedFactor γ) t := by
    have h1 : DifferentiableAt ℝ (fun s ↦ ‖deriv γ s‖) t :=
      ((hγt.derivWithin (m := 2) (by norm_num)).of_le one_le_two).norm ℝ hreg
        |>.differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (frenetCurvature γ) t :=
      (contDiffAt_frenetCurvature_sph hγt hκpos).differentiableAt one_ne_zero
    have h3 : DifferentiableAt ℝ (fun s ↦ ⟪γ s, curveBinormal γ s⟫) t :=
      ((hγt.differentiableAt (by norm_num)).hasDerivAt.inner ℝ
        (hasDerivAt_curveBinormal hγt hreg hacc)).differentiableAt
    exact ((h1.mul h2).mul h3).neg
  have hσ2 : deriv (deriv (sabbanBinormal γ)) t =
      deriv (sabbanSpeedFactor γ) t • curveTangent γ t +
        (sabbanSpeedFactor γ t * (‖deriv γ t‖ * frenetCurvature γ t)) • principalNormal γ t := by
    have hdd := (hf_diff.hasDerivAt.smul
      (hasDerivAt_curveTangent (hγt.of_le (by norm_num)) hreg)).congr_of_eventuallyEq hev_deriv
    rw [hdd.deriv, smul_smul, add_comm]
  have hf0 : sabbanSpeedFactor γ t ≠ 0 := by
    have hpos : 0 < ‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 - 1) :=
      mul_pos (norm_pos_iff.mpr hreg) (Real.sqrt_pos.mpr (by nlinarith))
    rw [← hnorm_f] at hpos; exact abs_pos.mp hpos
  have hσ_accel : curveNormalAccel (sabbanBinormal γ) t =
      (sabbanSpeedFactor γ t * ‖deriv γ t‖ * frenetCurvature γ t) • principalNormal γ t := by
    rw [curveNormalAccel_def, hσ2, hf_eq, norm_smul, norm_curveTangent hreg, mul_one,
      Real.norm_eq_abs, sq_abs, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_curveTangent hreg, one_pow, mul_one,
      real_inner_smul_left, real_inner_smul_right, inner_principalNormal_curveTangent,
      mul_zero, mul_zero, add_zero, smul_smul, smul_smul]
    have hcoef : (sabbanSpeedFactor γ t ^ 2)⁻¹ *
        (deriv (sabbanSpeedFactor γ) t * sabbanSpeedFactor γ t) * sabbanSpeedFactor γ t =
        deriv (sabbanSpeedFactor γ) t := by field_simp [hf0]
    rw [hcoef, add_sub_cancel_left, mul_assoc]
  exact ⟨hf_eq, hnorm_f, hsgn, hσ_accel⟩

/-- Frenet curvature of the Sabban binormal indicatrix on the unit sphere: for
$\kappa_\gamma(t) > 1$,
$\kappa_{S_\gamma}(t) = \kappa_\gamma(t) / \sqrt{\kappa_\gamma(t)^2 - 1}$. -/
theorem frenetCurvature_sabbanBinormal {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    frenetCurvature (sabbanBinormal γ) t =
      frenetCurvature γ t / √(frenetCurvature γ t ^ 2 - 1) := by
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκpos
  obtain ⟨hf_eq, hnorm_f, _, hσ_accel⟩ := sabban_factor_eq_and_accel ht hγ hsph hκ
  have hnorm_deriv : ‖deriv (sabbanBinormal γ) t‖ = |sabbanSpeedFactor γ t| := by
    rw [hf_eq, norm_smul, norm_curveTangent hreg, mul_one, Real.norm_eq_abs]
  have hnorm_accel : ‖curveNormalAccel (sabbanBinormal γ) t‖ =
      |sabbanSpeedFactor γ t| * (‖deriv γ t‖ * frenetCurvature γ t) := by
    rw [hσ_accel, norm_smul, norm_principalNormal hacc, mul_one, Real.norm_eq_abs, mul_assoc,
      abs_mul, abs_of_pos (mul_pos (norm_pos_iff.mpr hreg) hκpos)]
  have hf0 : |sabbanSpeedFactor γ t| ≠ 0 := by
    rw [hnorm_f]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hreg) (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [frenetCurvature_def, hnorm_deriv, hnorm_accel,
    show (|sabbanSpeedFactor γ t| ^ 2)⁻¹ *
      (|sabbanSpeedFactor γ t| * (‖deriv γ t‖ * frenetCurvature γ t)) =
      (‖deriv γ t‖ * frenetCurvature γ t) / |sabbanSpeedFactor γ t| by field_simp [hf0], hnorm_f]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq_ne : √(frenetCurvature γ t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp [hn0, hsq_ne]

/-- Principal normal of the Sabban binormal indicatrix on the unit sphere: for
$\kappa_\gamma(t) > 1$,
$N_{S_\gamma}(t) = -\mathrm{sgn}\langle \gamma(t), B_\gamma(t) \rangle N_\gamma(t)$. -/
theorem principalNormal_sabbanBinormal {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    principalNormal (sabbanBinormal γ) t =
      -(if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) • principalNormal γ t := by
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκpos
  obtain ⟨_, _, hsgn, hσ_accel⟩ := sabban_factor_eq_and_accel ht hγ hsph hκ
  have hvk : 0 < ‖deriv γ t‖ * frenetCurvature γ t := mul_pos (norm_pos_iff.mpr hreg) hκpos
  rw [principalNormal_def, hσ_accel, norm_smul, norm_principalNormal hacc, mul_one,
    Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos hvk, smul_smul]
  rw [show (|sabbanSpeedFactor γ t| * (‖deriv γ t‖ * frenetCurvature γ t))⁻¹ *
      (sabbanSpeedFactor γ t * (‖deriv γ t‖ * frenetCurvature γ t)) =
      |sabbanSpeedFactor γ t|⁻¹ * sabbanSpeedFactor γ t by field_simp [hvk.ne'], hsgn]

/-- Binormal of the Sabban binormal indicatrix on the unit sphere: for $\kappa_\gamma(t) > 1$,
$B_{S_\gamma}(t) = B_\gamma(t)$. -/
theorem curveBinormal_sabbanBinormal {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    curveBinormal (sabbanBinormal γ) t = curveBinormal γ t := by
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκpos
  obtain ⟨hf_eq, _, hsgn, _⟩ := sabban_factor_eq_and_accel ht hγ hsph hκ
  have hT_σ : curveTangent (sabbanBinormal γ) t =
      -(if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) • curveTangent γ t := by
    rw [curveTangent_def, hf_eq, norm_smul, norm_curveTangent hreg, mul_one, Real.norm_eq_abs,
      smul_smul, hsgn]
  have hN_σ := principalNormal_sabbanBinormal ht hγ hsph hκ
  rw [curveBinormal_eq_cross3, hT_σ, hN_σ, cross3_smul_left, cross3_smul_right, smul_smul,
    ← curveBinormal_eq_cross3]
  split_ifs <;> norm_num

/-- Torsion of the Sabban binormal indicatrix on the unit sphere: for $\kappa_\gamma(t) > 1$,
$\tau_{S_\gamma}(t) = -\mathrm{sgn}\langle \gamma(t), B_\gamma(t) \rangle \tau_\gamma(t) /
\sqrt{\kappa_\gamma(t)^2 - 1}$. -/
theorem frenetTorsion_sabbanBinormal {γ : ℝ → ℝ³} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hγ : ContDiffOn ℝ 3 γ (Ioo a b)) (hsph : ∀ s ∈ Ioo a b, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    frenetTorsion (sabbanBinormal γ) t =
      -(if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) * frenetTorsion γ t /
        √(frenetCurvature γ t ^ 2 - 1) := by
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκpos
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hκ_cont : ContinuousAt (frenetCurvature γ) t :=
    (contDiffAt_frenetCurvature_sph hγt hκpos).continuousAt
  have hev_B : curveBinormal (sabbanBinormal γ) =ᶠ[nhds t] curveBinormal γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht, hκ_cont.eventually (Ioi_mem_nhds hκ)] with s hs hs_κ
    exact curveBinormal_sabbanBinormal hs hγ hsph hs_κ
  have hB' : deriv (curveBinormal (sabbanBinormal γ)) t =
      -(‖deriv γ t‖ * frenetTorsion γ t) • principalNormal γ t := by
    rw [hev_B.deriv_eq]; exact (hasDerivAt_curveBinormal hγt hreg hacc).deriv
  have hN_σ := principalNormal_sabbanBinormal ht hγ hsph hκ
  have hnorm_σ := norm_deriv_sabbanBinormal ht (hγ.of_le (by norm_num)) hsph hκ
  rw [frenetTorsion_def, hnorm_σ, hB', hN_σ, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_principalNormal hacc, one_pow, mul_one]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq_ne : √(frenetCurvature γ t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp [hn0, hsq_ne]

/-! ### Canonical Witnesses: Small Circles on $S^2$ and Non-Spherical Circular Helices -/

/-- A small circle of radius $R$ on the unit sphere $S^2$ in $\mathbb{R}^3$:
$\gamma_R(t) = (R \cos t,\; R \sin t,\; \sqrt{1 - R^2})$. -/
noncomputable def smallCircleOnSphere (R t : ℝ) : ℝ³ :=
  toLp 2 ![R * Real.cos t, R * Real.sin t, √(1 - R ^ 2)]

/-- Definitional unfolding of `InnerProductGeometry.smallCircleOnSphere`. -/
lemma smallCircleOnSphere_def (R t : ℝ) :
    smallCircleOnSphere R t = toLp 2 ![R * Real.cos t, R * Real.sin t, √(1 - R ^ 2)] := by rfl

/-- First coordinate of `InnerProductGeometry.smallCircleOnSphere`. -/
@[simp, grind =]
lemma smallCircleOnSphere_apply_zero (R t : ℝ) :
    (smallCircleOnSphere R t).ofLp 0 = R * Real.cos t := by rfl

/-- Second coordinate of `InnerProductGeometry.smallCircleOnSphere`. -/
@[simp, grind =]
lemma smallCircleOnSphere_apply_one (R t : ℝ) :
    (smallCircleOnSphere R t).ofLp 1 = R * Real.sin t := by rfl

/-- Third coordinate of `InnerProductGeometry.smallCircleOnSphere`. -/
@[simp, grind =]
lemma smallCircleOnSphere_apply_two (R t : ℝ) :
    (smallCircleOnSphere R t).ofLp 2 = √(1 - R ^ 2) := by rfl

/-- `InnerProductGeometry.smallCircleOnSphere R` is $C^n$ for every $n$. -/
theorem contDiff_smallCircleOnSphere (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (smallCircleOnSphere R) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

/-- For $0 \le R \le 1$, every point of `smallCircleOnSphere R` lies on the unit sphere $S^2$. -/
theorem norm_smallCircleOnSphere {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (t : ℝ) :
    ‖smallCircleOnSphere R t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, smallCircleOnSphere_def, norm_sq_toLp_vec3_sph, Real.sq_sqrt (by nlinarith)]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t

/-- For $0 \le R \le 1$, `smallCircleOnSphere R` is spherical of radius $1$ on every parameter set
$s \subseteq \mathbb{R}$. -/
theorem isSphericalCurveOn_smallCircleOnSphere {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (s : Set ℝ) :
    IsSphericalCurveOn (smallCircleOnSphere R) 1 s :=
  ⟨one_pos, 0, fun t _ ↦ by simpa using norm_smallCircleOnSphere hR0 hR1 t⟩

private lemma deriv_smallCircleOnSphere (R t : ℝ) :
    deriv (smallCircleOnSphere R) t = toLp 2 ![-R * Real.sin t, R * Real.cos t, 0] := by
  rw [funext (smallCircleOnSphere_def R)]
  exact (hasDerivAt_vec3_sph (((Real.hasDerivAt_cos t).const_mul R).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul R).congr_deriv (by ring))
    (hasDerivAt_const t √(1 - R ^ 2))).deriv

private lemma deriv_deriv_smallCircleOnSphere (R t : ℝ) :
    deriv (deriv (smallCircleOnSphere R)) t = toLp 2 ![-R * Real.cos t, -R * Real.sin t, 0] := by
  rw [funext (deriv_smallCircleOnSphere R)]
  exact (hasDerivAt_vec3_sph (((Real.hasDerivAt_sin t).const_mul (-R)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul R).congr_deriv (by ring))
    (hasDerivAt_const t (0 : ℝ))).deriv

private lemma deriv3_smallCircleOnSphere (R t : ℝ) :
    deriv (deriv (deriv (smallCircleOnSphere R))) t =
      toLp 2 ![R * Real.sin t, -R * Real.cos t, 0] := by
  rw [funext (deriv_deriv_smallCircleOnSphere R)]
  exact (hasDerivAt_vec3_sph (((Real.hasDerivAt_cos t).const_mul (-R)).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul (-R)).congr_deriv (by ring))
    (hasDerivAt_const t (0 : ℝ))).deriv

/-- For $0 \le R$, the speed of `smallCircleOnSphere R` is constantly $R$. -/
theorem norm_deriv_smallCircleOnSphere {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (smallCircleOnSphere R) t‖ = R := by
  refine (sq_eq_sq₀ (norm_nonneg _) hR).mp ?_
  rw [deriv_smallCircleOnSphere, norm_sq_toLp_vec3_sph]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t

/-- For $0 < R$, `smallCircleOnSphere R` is regular everywhere. -/
theorem deriv_smallCircleOnSphere_ne_zero {R : ℝ} (hR : 0 < R) (t : ℝ) :
    deriv (smallCircleOnSphere R) t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_deriv_smallCircleOnSphere hR.le]; exact hR.ne'

private lemma cross_deriv_smallCircleOnSphere (R t : ℝ) :
    toLp 2 (ofLp (deriv (smallCircleOnSphere R) t) ⨯₃
      ofLp (deriv (deriv (smallCircleOnSphere R)) t)) = toLp 2 ![0, 0, R ^ 2] := by
  rw [deriv_smallCircleOnSphere, deriv_deriv_smallCircleOnSphere]
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.mk_one, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t

private lemma norm_cross_deriv_smallCircleOnSphere (R t : ℝ) :
    ‖toLp 2 (ofLp (deriv (smallCircleOnSphere R) t) ⨯₃
      ofLp (deriv (deriv (smallCircleOnSphere R)) t))‖ = R ^ 2 := by
  rw [cross_deriv_smallCircleOnSphere]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_toLp_vec3_sph]; ring

/-- For $0 < R$, the Frenet curvature of `smallCircleOnSphere R` is constantly $R^{-1}$. -/
@[simp, grind =]
theorem frenetCurvature_smallCircleOnSphere {R : ℝ} (hR : 0 < R) (t : ℝ) :
    frenetCurvature (smallCircleOnSphere R) t = R⁻¹ := by
  rw [frenetCurvature_eq_norm_crossProduct_div, norm_cross_deriv_smallCircleOnSphere,
    norm_deriv_smallCircleOnSphere hR.le]
  field_simp [hR.ne']

/-- For $0 < R$, the Frenet torsion of `smallCircleOnSphere R` is identically $0$. -/
@[simp, grind =]
theorem frenetTorsion_smallCircleOnSphere {R : ℝ} (hR : 0 < R) (t : ℝ) :
    frenetTorsion (smallCircleOnSphere R) t = 0 := by
  have hreg := deriv_smallCircleOnSphere_ne_zero hR t
  have hW : toLp 2 (ofLp (deriv (smallCircleOnSphere R) t) ⨯₃
      ofLp (deriv (deriv (smallCircleOnSphere R)) t)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cross_deriv_smallCircleOnSphere]; exact pow_ne_zero 2 hR.ne'
  have hacc := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr hW
  rw [frenetTorsion_eq_inner_crossProduct_div (contDiff_smallCircleOnSphere R).contDiffAt hreg hacc,
    cross_deriv_smallCircleOnSphere, deriv3_smallCircleOnSphere, inner_toLp_vec3_sph]
  ring

/-- Explicit formula for the Sabban binormal indicatrix of `smallCircleOnSphere R` ($0 < R$):
$S_{\gamma_R}(t) = (-\sqrt{1 - R^2} \cos t,\; -\sqrt{1 - R^2} \sin t,\; R)$. -/
theorem sabbanBinormal_smallCircleOnSphere {R : ℝ} (hR : 0 < R) (t : ℝ) :
    sabbanBinormal (smallCircleOnSphere R) t =
      toLp 2 ![-√(1 - R ^ 2) * Real.cos t, -√(1 - R ^ 2) * Real.sin t, R] := by
  have hT : curveTangent (smallCircleOnSphere R) t = toLp 2 ![-Real.sin t, Real.cos t, 0] := by
    rw [curveTangent_def, norm_deriv_smallCircleOnSphere hR.le, deriv_smallCircleOnSphere]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp [hR.ne']
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hR.ne']
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val,
        mul_zero]
  rw [sabbanBinormal_def, smallCircleOnSphere_def, hT]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ofLp_cross3, cross_apply, Matrix.cons_val]; ring
  · simp only [Fin.mk_one, Fin.isValue, ofLp_cross3, cross_apply, Matrix.cons_val]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, ofLp_cross3, cross_apply, Matrix.cons_val]
    linear_combination R * Real.sin_sq_add_cos_sq t

/-- For $0 < R < 1$, the Sabban indicatrix of `smallCircleOnSphere R` has constant curvature
$(\sqrt{1 - R^2})^{-1}$. -/
theorem frenetCurvature_sabbanBinormal_smallCircleOnSphere {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (t : ℝ) :
    frenetCurvature (sabbanBinormal (smallCircleOnSphere R)) t = (√(1 - R ^ 2))⁻¹ := by
  have hκ : 1 < frenetCurvature (smallCircleOnSphere R) t := by
    rw [frenetCurvature_smallCircleOnSphere hR0]; exact one_lt_inv_iff₀.mpr ⟨hR0, hR1⟩
  have hinv := frenetCurvature_sabbanBinormal (a := t - 1) (b := t + 1) ⟨by linarith, by linarith⟩
    (contDiff_smallCircleOnSphere R).contDiffOn
    (fun s _ ↦ norm_smallCircleOnSphere hR0.le hR1.le s) hκ
  rw [hinv, frenetCurvature_smallCircleOnSphere hR0]
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  have hRinv : 0 ≤ R⁻¹ ^ 2 - 1 := by
    rw [inv_pow, ← one_div, sub_nonneg, one_le_div (sq_pos_of_pos hR0)]; nlinarith
  have hsq : √(R⁻¹ ^ 2 - 1) = √(1 - R ^ 2) / R := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt hRinv, div_pow, Real.sq_sqrt h1R.le]; field_simp [hR0.ne']
  rw [hsq]
  have hsqrt_ne : √(1 - R ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1R).ne'
  field_simp [hR0.ne', hsqrt_ne]

/-- For $0 < R < 1$, the Sabban indicatrix of `smallCircleOnSphere R` has torsion $0$. -/
theorem frenetTorsion_sabbanBinormal_smallCircleOnSphere {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (t : ℝ) :
    frenetTorsion (sabbanBinormal (smallCircleOnSphere R)) t = 0 := by
  have hκ : 1 < frenetCurvature (smallCircleOnSphere R) t := by
    rw [frenetCurvature_smallCircleOnSphere hR0]; exact one_lt_inv_iff₀.mpr ⟨hR0, hR1⟩
  have hτ := frenetTorsion_sabbanBinormal (a := t - 1) (b := t + 1) ⟨by linarith, by linarith⟩
    (contDiff_smallCircleOnSphere R).contDiffOn
    (fun s _ ↦ norm_smallCircleOnSphere hR0.le hR1.le s) hκ
  rw [hτ, frenetTorsion_smallCircleOnSphere hR0, mul_zero, zero_div]

/-- Nontrivial positive witness: there exists a smooth curve on the unit sphere with
$\kappa_\gamma > 1$ everywhere. -/
theorem exists_isSphericalCurveOn_unitSphere :
    ∃ γ : ℝ → ℝ³, ContDiff ℝ 3 γ ∧ IsSphericalCurveOn γ 1 univ ∧
      ∀ t : ℝ, 1 < frenetCurvature γ t := by
  refine ⟨smallCircleOnSphere (1 / 2), contDiff_smallCircleOnSphere _,
    isSphericalCurveOn_smallCircleOnSphere (by norm_num) (by norm_num) univ, fun t ↦ ?_⟩
  rw [frenetCurvature_smallCircleOnSphere (by norm_num)]; norm_num

/-- **Sharpness of Wong's radius-squared identity**: for any $r > 0$, the circular helix
`unitSpeedHelix (r⁻¹) 1` satisfies Wong's radius-squared identity everywhere on $\mathbb{R}$. -/
theorem wong_sq_unitSpeedHelix {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (frenetCurvature (unitSpeedHelix r⁻¹ 1) t)⁻¹ ^ 2 +
        ((‖deriv (unitSpeedHelix r⁻¹ 1) t‖ * frenetTorsion (unitSpeedHelix r⁻¹ 1) t)⁻¹ *
          deriv (fun u ↦ (frenetCurvature (unitSpeedHelix r⁻¹ 1) u)⁻¹) t) ^ 2 =
      r ^ 2 := by
  have hκ : ∀ u : ℝ, (frenetCurvature (unitSpeedHelix r⁻¹ 1) u)⁻¹ = r := fun u ↦ by
    rw [frenetCurvature_unitSpeedHelix (inv_pos.mpr hr), inv_inv]
  have hderiv : deriv (fun u ↦ (frenetCurvature (unitSpeedHelix r⁻¹ 1) u)⁻¹) t = 0 := by
    rw [show (fun u ↦ (frenetCurvature (unitSpeedHelix r⁻¹ 1) u)⁻¹) = fun _ ↦ r from
      funext hκ, deriv_const]
  rw [hκ t, hderiv, mul_zero, zero_pow two_ne_zero, add_zero]

/-- For any $r > 0$, $r' \in \mathbb{R}$, and $a < b$, `unitSpeedHelix (r⁻¹) 1` is not spherical of
radius $r'$ on $(a, b)$. -/
theorem not_isSphericalCurveOn_unitSpeedHelix {r r' a b : ℝ} (hr : 0 < r) (hab : a < b) :
    ¬ IsSphericalCurveOn (unitSpeedHelix r⁻¹ 1) r' (Ioo a b) := by
  intro hsph
  have hτ0 := frenetTorsion_eq_zero_of_isSpherical_of_curvature_const
    (contDiff_unitSpeedHelix r⁻¹ 1).contDiffOn hsph
    (fun t _ ↦ frenetCurvature_unitSpeedHelix (inv_pos.mpr hr) 1 t)
    ((a + b) / 2) ⟨by linarith, by linarith⟩
  rw [frenetTorsion_unitSpeedHelix (inv_pos.mpr hr)] at hτ0
  norm_num at hτ0

/-- For any $r > 0$, `unitSpeedHelix (r⁻¹) 1` fails Wong's ODE at every $t \in \mathbb{R}$. -/
theorem wong_ode_unitSpeedHelix_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖deriv (unitSpeedHelix r⁻¹ 1) t‖⁻¹ *
        deriv (fun u ↦ (‖deriv (unitSpeedHelix r⁻¹ 1) u‖ *
          frenetTorsion (unitSpeedHelix r⁻¹ 1) u)⁻¹ *
          deriv (fun v ↦ (frenetCurvature (unitSpeedHelix r⁻¹ 1) v)⁻¹) u) t +
      frenetTorsion (unitSpeedHelix r⁻¹ 1) t / frenetCurvature (unitSpeedHelix r⁻¹ 1) t ≠ 0 := by
  have hκ : ∀ v : ℝ, (frenetCurvature (unitSpeedHelix r⁻¹ 1) v)⁻¹ = r := fun v ↦ by
    rw [frenetCurvature_unitSpeedHelix (inv_pos.mpr hr), inv_inv]
  have hderiv2 :
      deriv (fun u ↦ (‖deriv (unitSpeedHelix r⁻¹ 1) u‖ *
        frenetTorsion (unitSpeedHelix r⁻¹ 1) u)⁻¹ *
        deriv (fun v ↦ (frenetCurvature (unitSpeedHelix r⁻¹ 1) v)⁻¹) u) t = 0 := by
    have h0 : (fun u ↦ (‖deriv (unitSpeedHelix r⁻¹ 1) u‖ *
        frenetTorsion (unitSpeedHelix r⁻¹ 1) u)⁻¹ *
        deriv (fun v ↦ (frenetCurvature (unitSpeedHelix r⁻¹ 1) v)⁻¹) u) = fun _ ↦ (0 : ℝ) :=
      funext fun u ↦ by
        rw [show (fun v ↦ (frenetCurvature (unitSpeedHelix r⁻¹ 1) v)⁻¹) = fun _ ↦ r from
          funext hκ, deriv_const, mul_zero]
    rw [h0, deriv_const]
  rw [hderiv2, mul_zero, zero_add, frenetTorsion_unitSpeedHelix (inv_pos.mpr hr),
    frenetCurvature_unitSpeedHelix (inv_pos.mpr hr), one_div, inv_inv]
  exact hr.ne'

/-- For any $r > 0$ and $a < b$, `unitSpeedHelix (r⁻¹) 1` admits no trigonometric representation
of $\kappa_\gamma(t)^{-1}$ on $(a, b)$ for any antiderivative $\theta$ with
$\theta' = \|\gamma'\| \tau_\gamma$. -/
theorem not_wong_trig_unitSpeedHelix {r a b : ℝ} {θ : ℝ → ℝ} (hr : 0 < r) (hab : a < b)
    (hθ : ∀ t ∈ Ioo a b,
      HasDerivAt θ (‖deriv (unitSpeedHelix r⁻¹ 1) t‖ * frenetTorsion (unitSpeedHelix r⁻¹ 1) t)
        t) :
    ¬ ∃ A B : ℝ, ∀ t ∈ Ioo a b,
      (frenetCurvature (unitSpeedHelix r⁻¹ 1) t)⁻¹ = A * Real.cos (θ t) + B * Real.sin (θ t) := by
  rintro ⟨A, B, hAB⟩
  have hAB_pos : 0 < √(A ^ 2 + B ^ 2) := by
    by_contra hle
    have h0 : A ^ 2 + B ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp
      (le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _))
    have hA0 : A = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg A, sq_nonneg B])
    have hB0 : B = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg A, sq_nonneg B])
    let t₀ : ℝ := (a + b) / 2
    have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hpt := hAB t₀ ht₀
    rw [frenetCurvature_unitSpeedHelix (inv_pos.mpr hr), inv_inv, hA0, hB0, zero_mul, zero_mul,
      add_zero] at hpt
    exact hr.ne' hpt
  exact not_isSphericalCurveOn_unitSpeedHelix hr hab (isSphericalCurveOn_Ioo_of_wong_trig hab
    hAB_pos (contDiff_unitSpeedHelix r⁻¹ 1).contDiffOn
    (fun t _ ↦ by rw [frenetCurvature_unitSpeedHelix (inv_pos.mpr hr)]; exact inv_pos.mpr hr)
    hθ ⟨A, B, rfl, hAB⟩)

end SphericalCurves

end InnerProductGeometry
