module

public import PaperLib.Geometry.CirclePacking.GeneralizedDisc
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tangent Pairs, Tangent Triples, and the Descartes Circle Theorem

Lorentzian inversive inner product and external tangency on `GeneralizedDisc`, unique tangency
points and Euclidean criteria, simple transitivity of `PSL(2, ℂ)` on `TangentTriple` with its
cocycle `faceMap`, and the Descartes circle theorem.

## Main declarations

* `SphericalPacking.GeneralizedDisc.inversiveProd`, `inversiveProd_smul`: Möbius-invariant
  inversive inner product.
* `SphericalPacking.GeneralizedDisc.AreTangent`, `areTangent_iff_disjoint_and_inversiveProd`,
  `tangencyPoint`: external tangency, unique tangency point, and Euclidean criteria.
* `SphericalPacking.TangentTriple`, `canonicalTriple`, `existsUnique_psl_smul_tangentTriple`,
  `faceMap`: tangent triples and `PSL(2, ℂ)` simple transitivity.
* `SphericalPacking.descartes_circle_eq`, `descartes_ofBall_eq`,
  `descartes_upperHalfPlane_ofBall_eq`: Descartes circle theorem.

## References

* Kenneth Stephenson, *A discrete Schwarzian derivative via circle packing*, arXiv:2503.06334
  (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Matrix OnePoint Set
open scoped MatrixGroups Pointwise

namespace SphericalPacking

/-! ### 1. Inversive Inner Product -/

namespace GeneralizedDisc

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply]

private lemma normSq_sub_eq (z w : ℂ) :
    Complex.normSq (z - w) = Complex.normSq z - 2 * (star z * w).re + Complex.normSq w := by
  simp only [Complex.normSq_apply, RCLike.star_def, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Normalized inversive inner product `(α₁ γ₂ + α₂ γ₁) / 2 - Re(conj(β₁) β₂)`. -/
def inversiveProd (D₁ D₂ : GeneralizedDisc) : ℝ :=
  (D₁.alpha * D₂.gamma + D₂.alpha * D₁.gamma) / 2 - (star D₁.beta * D₂.beta).re

theorem inversiveProd_def (D₁ D₂ : GeneralizedDisc) : D₁.inversiveProd D₂ =
    (D₁.alpha * D₂.gamma + D₂.alpha * D₁.gamma) / 2 - (star D₁.beta * D₂.beta).re := by rfl

theorem inversiveProd_comm (D₁ D₂ : GeneralizedDisc) :
    D₁.inversiveProd D₂ = D₂.inversiveProd D₁ := by
  have hre : (star D₁.beta * D₂.beta).re = (star D₂.beta * D₁.beta).re := by
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [inversiveProd_def, hre]; ring

@[simp, grind =] theorem inversiveProd_self (D : GeneralizedDisc) : D.inversiveProd D = -1 := by
  rw [inversiveProd_def, re_star_mul_self]; linarith [D.det_eq]

@[simp, grind =] theorem inversiveProd_compl_left (D₁ D₂ : GeneralizedDisc) :
    D₁.compl.inversiveProd D₂ = -D₁.inversiveProd D₂ := by simp [inversiveProd_def]; ring

@[simp, grind =] theorem inversiveProd_compl_right (D₁ D₂ : GeneralizedDisc) :
    D₁.inversiveProd D₂.compl = -D₁.inversiveProd D₂ := by
  rw [inversiveProd_comm, inversiveProd_compl_left, inversiveProd_comm]

/-- Relation `⟨D₁, D₂⟩ = 1 + Re(det(H_{D₁} + H_{D₂})) / 2` to the Hermitian sum determinant. -/
theorem inversiveProd_eq_one_add_det_hermMatrix_add (D₁ D₂ : GeneralizedDisc) :
    D₁.inversiveProd D₂ = 1 + ((D₁.hermMatrix + D₂.hermMatrix).det).re / 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero,
    hermMatrix_one_one, RCLike.star_def, ← Complex.ofReal_add, ← map_add, Complex.mul_conj]
  have hns := normSq_sub_eq D₁.beta (-D₂.beta)
  rw [sub_neg_eq_add, mul_neg, Complex.neg_re, Complex.normSq_neg] at hns
  rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, hns,
    inversiveProd_def]; linarith [D₁.det_eq, D₂.det_eq]

@[simp] theorem inversiveProd_smul (g : GL (Fin 2) ℂ) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).inversiveProd (g • D₂) = D₁.inversiveProd D₂ := by
  rw [inversiveProd_eq_one_add_det_hermMatrix_add, inversiveProd_eq_one_add_det_hermMatrix_add,
    hermMatrix_smul, hermMatrix_smul]
  set M := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hnorm : ‖M.det‖ ≠ 0 := norm_ne_zero_iff.mpr g.det_ne_zero
  have hadj : M.adjugate.det = M.det := by
    rw [Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]; simp; ring
  rw [show (‖M.det‖⁻¹ : ℝ) • (M.adjugate.conjTranspose * D₁.hermMatrix * M.adjugate) +
      (‖M.det‖⁻¹ : ℝ) • (M.adjugate.conjTranspose * D₂.hermMatrix * M.adjugate) =
      ((‖M.det‖⁻¹ : ℝ) : ℂ) •
        (M.adjugate.conjTranspose * (D₁.hermMatrix + D₂.hermMatrix) * M.adjugate) by
    rw [← smul_add, Matrix.mul_add, Matrix.add_mul]; ext i j; simp [Complex.real_smul]; ring,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    hadj, RCLike.star_def, mul_right_comm _ _ M.det,
    show (starRingEnd ℂ) M.det * M.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq], ← mul_assoc,
    show (((‖M.det‖⁻¹ : ℝ) : ℂ) ^ 2 * ((‖M.det‖ ^ 2 : ℝ) : ℂ)) = 1 by
      push_cast; field_simp [hnorm], one_mul]

@[simp] theorem inversiveProd_pgl_smul (g : PGL(2, ℂ)) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).inversiveProd (g • D₂) = D₁.inversiveProd D₂ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => simp

@[simp] theorem inversiveProd_psl_smul (g : PSL(2, ℂ)) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).inversiveProd (g • D₂) = D₁.inversiveProd D₂ := by
  rw [← toPGL_smul, ← toPGL_smul, inversiveProd_pgl_smul]

@[simp] theorem inversiveProd_sl_smul (g : SL(2, ℂ)) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).inversiveProd (g • D₂) = D₁.inversiveProd D₂ := by
  rw [sl_smul_def, sl_smul_def, inversiveProd_smul]

theorem inversiveProd_ofBall_ofBall (c₁ c₂ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofBall c₁ r₁ hr₁).inversiveProd (ofBall c₂ r₂ hr₂) =
      (dist c₁ c₂ ^ 2 - r₁ ^ 2 - r₂ ^ 2) / (2 * r₁ * r₂) := by
  have hbeta : (star (-c₁ / (r₁ : ℂ)) * (-c₂ / (r₂ : ℂ))).re = (star c₁ * c₂).re / (r₁ * r₂) := by
    simp [RCLike.star_def, Complex.mul_re]; ring
  rw [inversiveProd_def, alpha_ofBall, beta_ofBall, gamma_ofBall, alpha_ofBall, beta_ofBall,
    gamma_ofBall, hbeta, dist_eq_norm, ← Complex.normSq_eq_norm_sq, normSq_sub_eq]
  field_simp [hr₁.ne', hr₂.ne']; ring

@[simp, grind =] theorem inversiveProd_upperHalfPlane_left (D : GeneralizedDisc) :
    upperHalfPlane.inversiveProd D = D.beta.im := by simp [inversiveProd_def, RCLike.star_def]

@[simp, grind =] theorem inversiveProd_upperHalfPlane_right (D : GeneralizedDisc) :
    D.inversiveProd upperHalfPlane = D.beta.im := by
  rw [inversiveProd_comm, inversiveProd_upperHalfPlane_left]

theorem inversiveProd_upperHalfPlane_ofBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    upperHalfPlane.inversiveProd (ofBall c r hr) = -c.im / r := by simp [neg_div]

theorem inversiveProd_lowerHalfPlaneAt_ofBall (d : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (lowerHalfPlaneAt d).inversiveProd (ofBall c r hr) = (c.im - d) / r := by
  rw [inversiveProd_def, alpha_lowerHalfPlaneAt, beta_lowerHalfPlaneAt, gamma_lowerHalfPlaneAt,
    alpha_ofBall, beta_ofBall, gamma_ofBall]
  simp [RCLike.star_def, Complex.mul_re]; field_simp [hr.ne']; ring

/-! ### 2. External Tangency and Unique Tangency Point -/

/-- Two generalized discs are externally tangent when they are not complements, their open
interiors are disjoint, and their boundary circles intersect. -/
def AreTangent (D₁ D₂ : GeneralizedDisc) : Prop :=
  D₁ ≠ D₂.compl ∧ Disjoint D₁.openDisc D₂.openDisc ∧
    (D₁.boundaryCircle ∩ D₂.boundaryCircle).Nonempty

section TangencyAPI
variable {D₁ D₂ : GeneralizedDisc}
theorem areTangent_def (D₁ D₂ : GeneralizedDisc) : D₁.AreTangent D₂ ↔ D₁ ≠ D₂.compl ∧
    Disjoint D₁.openDisc D₂.openDisc ∧ (D₁.boundaryCircle ∩ D₂.boundaryCircle).Nonempty := by rfl

theorem areTangent_symm (h : D₁.AreTangent D₂) : D₂.AreTangent D₁ :=
  ⟨fun heq ↦ h.1 (by rw [heq, compl_compl]), h.2.1.symm, by simpa [Set.inter_comm] using h.2.2⟩

theorem AreTangent.symm (h : D₁.AreTangent D₂) : D₂.AreTangent D₁ := areTangent_symm h

theorem areTangent_comm (D₁ D₂ : GeneralizedDisc) :
    D₁.AreTangent D₂ ↔ D₂.AreTangent D₁ := ⟨areTangent_symm, areTangent_symm⟩

theorem AreTangent.ne_compl (h : D₁.AreTangent D₂) : D₁ ≠ D₂.compl := h.1

theorem AreTangent.disjoint (h : D₁.AreTangent D₂) : Disjoint D₁.openDisc D₂.openDisc := h.2.1

theorem AreTangent.inter_nonempty (h : D₁.AreTangent D₂) :
    (D₁.boundaryCircle ∩ D₂.boundaryCircle).Nonempty := h.2.2

theorem AreTangent.ne (h : D₁.AreTangent D₂) : D₁ ≠ D₂ := by
  rintro rfl; obtain ⟨p, hp⟩ := D₁.openDisc_nonempty; exact Set.disjoint_left.mp h.disjoint hp hp

@[simp] theorem not_areTangent_self (D : GeneralizedDisc) : ¬D.AreTangent D := fun h ↦ h.ne rfl

@[simp] theorem not_areTangent_compl (D : GeneralizedDisc) : ¬D.AreTangent D.compl :=
  fun h ↦ h.ne_compl (compl_compl D).symm

@[simp] theorem areTangent_smul (g : GL (Fin 2) ℂ) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).AreTangent (g • D₂) ↔ D₁.AreTangent D₂ := by
  simp only [areTangent_def, ← compl_smul, ne_eq, (MulAction.injective g).eq_iff,
    openDisc_smul, boundaryCircle_smul, ← Set.smul_set_inter, Set.disjoint_left,
    Set.mem_smul_set_iff_inv_smul_mem]
  exact and_congr_right fun _ ↦ and_congr
    ⟨fun h p h₁ h₂ ↦ h (a := g • p) (by simpa) (by simpa), fun h p h₁ h₂ ↦ h h₁ h₂⟩
    ⟨fun ⟨p, hp⟩ ↦ ⟨g⁻¹ • p, by simpa [Set.mem_smul_set_iff_inv_smul_mem] using hp⟩,
      fun ⟨p, hp⟩ ↦ ⟨g • p, Set.smul_mem_smul_set hp⟩⟩

@[simp] theorem areTangent_pgl_smul (g : PGL(2, ℂ)) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).AreTangent (g • D₂) ↔ D₁.AreTangent D₂ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => simp

@[simp] theorem areTangent_psl_smul (g : PSL(2, ℂ)) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).AreTangent (g • D₂) ↔ D₁.AreTangent D₂ := by
  rw [← toPGL_smul, ← toPGL_smul, areTangent_pgl_smul]

@[simp] theorem areTangent_sl_smul (g : SL(2, ℂ)) (D₁ D₂ : GeneralizedDisc) :
    (g • D₁).AreTangent (g • D₂) ↔ D₁.AreTangent D₂ := by
  rw [sl_smul_def, sl_smul_def, areTangent_smul]
end TangencyAPI

private lemma alpha_nonneg_of_disjoint_upperHalfPlane {D : GeneralizedDisc}
    (hdisj : Disjoint upperHalfPlane.openDisc D.openDisc) : 0 ≤ D.alpha := by
  by_contra hlt; push Not at hlt
  set c : ℂ := -D.beta / D.alpha; set r : ℝ := -1 / D.alpha
  set z : ℂ := ((‖c‖ + r + 1 : ℝ) : ℂ) + Complex.I
  refine Set.disjoint_left.mp hdisj ((coe_mem_openDisc_upperHalfPlane z).mpr (by simp [z])) ?_
  rw [eq_compl_ofBall_of_alpha_neg hlt, openDisc_compl, Set.mem_compl_iff,
    coe_mem_closedDisc_ofBall, Metric.mem_closedBall, not_le, dist_eq_norm]
  linarith [Complex.re_le_norm c, Complex.re_le_norm (z - c),
    show (z - c).re = ‖c‖ + r + 1 - c.re by simp [z]]

private lemma beta_eq_I_and_gamma_nonneg_of_disjoint_upperHalfPlane {D : GeneralizedDisc}
    (hdisj : Disjoint upperHalfPlane.openDisc D.openDisc) (hα : D.alpha = 0) :
    D.beta = Complex.I ∧ 0 ≤ D.gamma := by
  have hmem (x y : ℝ) (hy : 0 < y) : ¬D.beta.re * x + D.beta.im * y < -D.gamma / 2 := by
    have h := Set.disjoint_left.mp hdisj
      ((coe_mem_openDisc_upperHalfPlane ((x : ℂ) + (y : ℂ) * Complex.I)).mpr (by simpa))
    rw [coe_mem_openDisc_of_alpha_eq_zero hα] at h
    simpa [RCLike.star_def, Complex.mul_re] using h
  have hre : D.beta.re = 0 := by_contra fun hne ↦ by
    have h1 := hmem ((-D.gamma / 2 - D.beta.im - 1) / D.beta.re) 1 zero_lt_one
    rw [mul_div_cancel₀ _ hne] at h1; exact h1 (by linarith)
  have him : D.beta.im = 1 := by
    have hns := normSq_beta_eq_one_of_alpha_eq_zero hα; rw [Complex.normSq_apply, hre] at hns
    refine (sq_eq_one_iff.mp (by nlinarith)).resolve_right fun hm1 ↦
      hmem 0 (max 1 (D.gamma / 2 + 1)) (by positivity)
        (by rw [hre, hm1]; linarith [le_max_right 1 (D.gamma / 2 + 1)])
  refine ⟨Complex.ext hre him, by_contra fun hlt ↦ ?_⟩; push Not at hlt
  exact hmem 0 (-D.gamma / 4) (by linarith) (by rw [hre, him]; linarith)

private lemma im_le_neg_radius_of_disjoint_upperHalfPlane {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hdisj : Disjoint upperHalfPlane.openDisc (ofBall c r hr).openDisc) : c.im ≤ -r := by
  by_contra hgt; push Not at hgt
  by_cases hc : 0 < c.im
  · exact Set.disjoint_left.mp hdisj ((coe_mem_openDisc_upperHalfPlane c).mpr hc)
      ((coe_mem_openDisc_ofBall c r hr c).mpr (Metric.mem_ball_self hr))
  · set t : ℝ := (r - c.im) / 2
    refine Set.disjoint_left.mp hdisj
      ((coe_mem_openDisc_upperHalfPlane (c + (t : ℂ) * Complex.I)).mpr (by simp [t]; linarith)) ?_
    rw [coe_mem_openDisc_ofBall, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by dsimp [t]; linarith)]
    dsimp [t]; linarith

private lemma re_mem_upperHalfPlane_inter_ofBall {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : c.im = -r) :
    ((c.re : ℂ) : OnePoint ℂ) ∈ upperHalfPlane.boundaryCircle ∧
      ((c.re : ℂ) : OnePoint ℂ) ∈ (ofBall c r hr).boundaryCircle :=
  ⟨(coe_mem_boundaryCircle_upperHalfPlane _).mpr (by simp), by
    rw [coe_mem_boundaryCircle_ofBall, Metric.mem_sphere, dist_eq_norm,
      show ((c.re : ℂ) - c) = (r : ℂ) * Complex.I by apply Complex.ext <;> simp [hc]]
    simp [Real.norm_of_nonneg hr.le]⟩

private lemma upperHalfPlane_classify_of_disjoint {D : GeneralizedDisc}
    (hnc : upperHalfPlane ≠ D.compl) (hdisj : Disjoint upperHalfPlane.openDisc D.openDisc)
    (hcond : (upperHalfPlane.boundaryCircle ∩ D.boundaryCircle).Nonempty ∨
      upperHalfPlane.inversiveProd D = 1) :
    upperHalfPlane.inversiveProd D = 1 ∧
      ∃ p₀ : OnePoint ℂ, upperHalfPlane.boundaryCircle ∩ D.boundaryCircle = {p₀} := by
  rcases eq_or_lt_of_le (alpha_nonneg_of_disjoint_upperHalfPlane hdisj) with hα0 | hαpos
  · obtain ⟨hb, hg⟩ := beta_eq_I_and_gamma_nonneg_of_disjoint_upperHalfPlane hdisj hα0.symm
    have hgp : 0 < D.gamma := lt_of_le_of_ne hg fun hg0 ↦
      hnc (by ext <;> simp [hα0.symm, hb, ← hg0])
    refine ⟨by simp [hb], ∞, Set.eq_singleton_iff_unique_mem.mpr
      ⟨by simp [hα0.symm], fun p hp ↦ ?_⟩⟩
    cases p with
    | infty => rfl
    | coe z =>
      rw [Set.mem_inter_iff, coe_mem_boundaryCircle_upperHalfPlane,
        coe_mem_boundaryCircle_of_alpha_eq_zero hα0.symm, hb] at hp
      simp [RCLike.star_def, Complex.mul_re, hp.1] at hp; linarith
  · set c : ℂ := -D.beta / D.alpha; set r : ℝ := 1 / D.alpha
    have hr : 0 < r := one_div_pos.mpr hαpos
    have hD : D = ofBall c r hr := eq_ofBall_of_alpha_pos hαpos
    have hle := im_le_neg_radius_of_disjoint_upperHalfPlane hr (hD ▸ hdisj)
    have hcim : c.im = -r := by
      rcases hcond with ⟨p, hpU, hpD⟩ | hip
      · cases p with
        | infty => exact absurd (hD ▸ hpD) (infty_notMem_boundaryCircle_ofBall c r hr)
        | coe z =>
          rw [coe_mem_boundaryCircle_upperHalfPlane] at hpU
          rw [hD, coe_mem_boundaryCircle_ofBall, Metric.mem_sphere, dist_eq_norm] at hpD
          have h1 := Complex.abs_im_le_norm (z - c); rw [Complex.sub_im, hpU, zero_sub] at h1
          linarith [le_abs_self (-c.im)]
      · rw [hD, inversiveProd_upperHalfPlane_ofBall] at hip
        linarith [(div_eq_one_iff_eq hr.ne').mp hip]
    have hre := re_mem_upperHalfPlane_inter_ofBall hr hcim
    refine ⟨by rw [hD, inversiveProd_upperHalfPlane_ofBall, hcim, neg_neg, div_self hr.ne'],
      ((c.re : ℂ) : OnePoint ℂ), Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨hre.1, hD ▸ hre.2⟩, fun p ⟨hzU, hzB⟩ ↦ ?_⟩⟩
    cases p with
    | infty => exact absurd (hD ▸ hzB) (infty_notMem_boundaryCircle_ofBall c r hr)
    | coe z =>
      rw [coe_mem_boundaryCircle_upperHalfPlane] at hzU
      rw [hD, coe_mem_boundaryCircle, affineForm_ofBall, div_eq_zero_iff, Complex.normSq_apply]
        at hzB
      simp only [hr.ne', or_false, Complex.sub_re, Complex.sub_im, hzU, hcim, zero_sub,
        neg_neg, ← sq] at hzB
      exact congr_arg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp; nlinarith) (by simp [hzU]))

private lemma psl_smul_upperHalfPlane_data {D₁ D₂ : GeneralizedDisc}
    (hnc : D₁ ≠ D₂.compl) (hdisj : Disjoint D₁.openDisc D₂.openDisc) :
    ∃ g : PSL(2, ℂ), g • D₁ = upperHalfPlane ∧ upperHalfPlane ≠ (g • D₂).compl ∧
      Disjoint upperHalfPlane.openDisc (g • D₂).openDisc := by
  obtain ⟨g, hg⟩ := exists_sl_smul_eq_upperHalfPlane D₁
  refine ⟨(g : PSL(2, ℂ)), hg, fun heq ↦ hnc ?_, ?_⟩
  · exact (MulAction.injective (g : PSL(2, ℂ))) (by dsimp only; rw [hg, compl_psl_smul, heq])
  · rw [← hg, openDisc_psl_smul, openDisc_psl_smul, Set.disjoint_left]; intro p hp₁ hp₂
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hp₁ hp₂; exact Set.disjoint_left.mp hdisj hp₁ hp₂

private lemma psl_smul_upperHalfPlane_tang {D₁ D₂ : GeneralizedDisc} (h : D₁.AreTangent D₂) :
    ∃ (g : PSL(2, ℂ)) (p₀ : OnePoint ℂ), g • D₁ = upperHalfPlane ∧
      upperHalfPlane.inversiveProd (g • D₂) = 1 ∧
      upperHalfPlane.boundaryCircle ∩ (g • D₂).boundaryCircle = {p₀} := by
  obtain ⟨g, hg, hnc', hdisj'⟩ := psl_smul_upperHalfPlane_data h.ne_compl h.disjoint
  obtain ⟨p, hp₁, hp₂⟩ := h.inter_nonempty
  obtain ⟨hip, p₀, hp₀⟩ := upperHalfPlane_classify_of_disjoint hnc' hdisj' (Or.inl ⟨g • p,
    by rw [← hg, boundaryCircle_psl_smul]; exact Set.smul_mem_smul_set hp₁,
    by rw [boundaryCircle_psl_smul]; exact Set.smul_mem_smul_set hp₂⟩)
  exact ⟨g, p₀, hg, hip, hp₀⟩

private lemma mem_inter_of_psl_smul {g : PSL(2, ℂ)} {D₁ D₂ : GeneralizedDisc} {p₀ : OnePoint ℂ}
    (hg : g • D₁ = upperHalfPlane)
    (hp₀ : upperHalfPlane.boundaryCircle ∩ (g • D₂).boundaryCircle = {p₀}) :
    g⁻¹ • p₀ ∈ D₁.boundaryCircle ∩ D₂.boundaryCircle := by
  have hm : p₀ ∈ upperHalfPlane.boundaryCircle ∩ (g • D₂).boundaryCircle := hp₀ ▸ rfl
  rwa [← hg, boundaryCircle_psl_smul, boundaryCircle_psl_smul, ← Set.smul_set_inter,
    Set.mem_smul_set_iff_inv_smul_mem] at hm

theorem AreTangent.inversiveProd_eq_one {D₁ D₂ : GeneralizedDisc} (h : D₁.AreTangent D₂) :
    D₁.inversiveProd D₂ = 1 := by
  obtain ⟨g, _, hg, hip, _⟩ := psl_smul_upperHalfPlane_tang h
  rwa [← inversiveProd_psl_smul g D₁ D₂, hg]

theorem areTangent_iff_disjoint_and_inversiveProd (D₁ D₂ : GeneralizedDisc) :
    D₁.AreTangent D₂ ↔
      D₁ ≠ D₂.compl ∧ Disjoint D₁.openDisc D₂.openDisc ∧ D₁.inversiveProd D₂ = 1 := by
  refine ⟨fun h ↦ ⟨h.ne_compl, h.disjoint, h.inversiveProd_eq_one⟩, fun ⟨hnc, hdisj, hip⟩ ↦ ?_⟩
  obtain ⟨g, hg, hnc', hdisj'⟩ := psl_smul_upperHalfPlane_data hnc hdisj
  obtain ⟨p₀, hp₀⟩ := (upperHalfPlane_classify_of_disjoint hnc' hdisj'
    (Or.inr (by rw [← hg, inversiveProd_psl_smul]; exact hip))).2
  exact ⟨hnc, hdisj, ⟨g⁻¹ • p₀, mem_inter_of_psl_smul hg hp₀⟩⟩

theorem AreTangent.existsUnique_mem_boundaryCircle_inter {D₁ D₂ : GeneralizedDisc}
    (h : D₁.AreTangent D₂) : ∃! p : OnePoint ℂ, p ∈ D₁.boundaryCircle ∩ D₂.boundaryCircle := by
  obtain ⟨g, p₀, hg, _, hp₀⟩ := psl_smul_upperHalfPlane_tang h
  refine ⟨g⁻¹ • p₀, mem_inter_of_psl_smul hg hp₀, fun q hq ↦ ?_⟩
  have hq' : g • q ∈ ({p₀} : Set (OnePoint ℂ)) := hp₀ ▸ by
    rw [← hg, boundaryCircle_psl_smul, boundaryCircle_psl_smul, ← Set.smul_set_inter]
    exact Set.smul_mem_smul_set hq
  rw [← Set.mem_singleton_iff.mp hq', inv_smul_smul]

/-- The unique boundary intersection point of two externally tangent generalized discs. -/
def tangencyPoint {D₁ D₂ : GeneralizedDisc} (h : D₁.AreTangent D₂) : OnePoint ℂ :=
  Classical.choose h.existsUnique_mem_boundaryCircle_inter.exists

section TangencyPointAPI
variable {D₁ D₂ : GeneralizedDisc}
theorem tangencyPoint_mem_left (h : D₁.AreTangent D₂) : tangencyPoint h ∈ D₁.boundaryCircle :=
  (Classical.choose_spec h.existsUnique_mem_boundaryCircle_inter.exists).1

theorem tangencyPoint_mem_right (h : D₁.AreTangent D₂) : tangencyPoint h ∈ D₂.boundaryCircle :=
  (Classical.choose_spec h.existsUnique_mem_boundaryCircle_inter.exists).2

theorem tangencyPoint_eq_of_mem (h : D₁.AreTangent D₂) {p : OnePoint ℂ}
    (hp₁ : p ∈ D₁.boundaryCircle) (hp₂ : p ∈ D₂.boundaryCircle) : tangencyPoint h = p :=
  h.existsUnique_mem_boundaryCircle_inter.unique
    ⟨tangencyPoint_mem_left h, tangencyPoint_mem_right h⟩ ⟨hp₁, hp₂⟩

theorem tangencyPoint_comm (h : D₁.AreTangent D₂) : tangencyPoint h.symm = tangencyPoint h :=
  tangencyPoint_eq_of_mem h.symm (tangencyPoint_mem_right h) (tangencyPoint_mem_left h)

@[simp] theorem tangencyPoint_smul (g : GL (Fin 2) ℂ) (h : (g • D₁).AreTangent (g • D₂)) :
    tangencyPoint h = g • tangencyPoint ((areTangent_smul g D₁ D₂).mp h) :=
  tangencyPoint_eq_of_mem h
    (by rw [boundaryCircle_smul]; exact Set.smul_mem_smul_set (tangencyPoint_mem_left _))
    (by rw [boundaryCircle_smul]; exact Set.smul_mem_smul_set (tangencyPoint_mem_right _))

@[simp] theorem tangencyPoint_pgl_smul (g : PGL(2, ℂ)) (h : (g • D₁).AreTangent (g • D₂)) :
    tangencyPoint h = g • tangencyPoint ((areTangent_pgl_smul g D₁ D₂).mp h) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => simp

theorem tangencyPoint_psl_smul (g : PSL(2, ℂ)) (h : (g • D₁).AreTangent (g • D₂)) :
    tangencyPoint h = g • tangencyPoint ((areTangent_psl_smul g D₁ D₂).mp h) :=
  tangencyPoint_eq_of_mem h
    (by rw [boundaryCircle_psl_smul]; exact Set.smul_mem_smul_set (tangencyPoint_mem_left _))
    (by rw [boundaryCircle_psl_smul]; exact Set.smul_mem_smul_set (tangencyPoint_mem_right _))

theorem tangencyPoint_sl_smul (g : SL(2, ℂ)) (h : (g • D₁).AreTangent (g • D₂)) :
    tangencyPoint h = (g : GL (Fin 2) ℂ) • tangencyPoint ((areTangent_sl_smul g D₁ D₂).mp h) :=
  tangencyPoint_smul (g : GL (Fin 2) ℂ) h
end TangencyPointAPI

private lemma ne_compl_ofBall_of_alpha_nonneg {D : GeneralizedDisc} (hα : 0 ≤ D.alpha)
    (c : ℂ) {r : ℝ} (hr : 0 < r) : D ≠ (ofBall c r hr).compl := fun hEq ↦ by
  have ha := congr_arg alpha hEq; simp only [alpha_compl, alpha_ofBall, one_div] at ha
  linarith [inv_pos.mpr hr]

theorem areTangent_ofBall_iff {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofBall c₁ r₁ hr₁).AreTangent (ofBall c₂ r₂ hr₂) ↔ dist c₁ c₂ = r₁ + r₂ := by
  rw [areTangent_iff_disjoint_and_inversiveProd, inversiveProd_ofBall_ofBall]
  refine ⟨fun ⟨_, _, hip⟩ ↦ (sq_eq_sq₀ dist_nonneg (by positivity)).mp (by
    linarith [(div_eq_one_iff_eq (by positivity)).mp hip]), fun hd ↦
    ⟨ne_compl_ofBall_of_alpha_nonneg (by simp [hr₁.le]) c₂ hr₂, Set.disjoint_left.mpr
      fun p h₁ h₂ ↦ ?_, by rw [hd]; field_simp [hr₁.ne', hr₂.ne']; ring⟩⟩
  cases p with
  | infty => exact absurd h₁ (infty_notMem_openDisc_ofBall c₁ r₁ hr₁)
  | coe z =>
    rw [coe_mem_openDisc_ofBall, Metric.mem_ball] at h₁ h₂
    linarith [dist_triangle c₁ z c₂, dist_comm c₁ z]

private lemma norm_weighted_sub {a b : ℝ} {c₁ c₂ : ℂ} (ha : 0 < a) (hb : 0 < b)
    (hdist : dist c₁ c₂ = a + b) :
    ‖((b / (a + b) : ℝ) : ℂ) * c₁ + ((a / (a + b) : ℝ) : ℂ) * c₂ - c₁‖ = a := by
  have hsum : (a + b : ℝ) ≠ 0 := by positivity
  have hsumC : (a : ℂ) + b ≠ 0 := by exact_mod_cast hsum
  rw [show ((b / (a + b) : ℝ) : ℂ) * c₁ + ((a / (a + b) : ℝ) : ℂ) * c₂ - c₁ =
      ((a / (a + b) : ℝ) : ℂ) * (c₂ - c₁) by push_cast; field_simp [hsumC]; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
    dist_comm, hdist]; field_simp [hsum]

theorem tangencyPoint_ofBall_ofBall {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : (ofBall c₁ r₁ hr₁).AreTangent (ofBall c₂ r₂ hr₂)) : tangencyPoint h =
      (((((r₂ / (r₁ + r₂) : ℝ) : ℂ) * c₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * c₂) : ℂ) :
        OnePoint ℂ) := by
  have hd := (areTangent_ofBall_iff hr₁ hr₂).mp h
  refine tangencyPoint_eq_of_mem h ?_ ?_ <;>
    rw [coe_mem_boundaryCircle_ofBall, Metric.mem_sphere, dist_eq_norm]
  · exact norm_weighted_sub hr₁ hr₂ hd
  · rw [add_comm (((r₂ / (r₁ + r₂) : ℝ) : ℂ) * c₁), add_comm r₁ r₂]
    exact norm_weighted_sub hr₂ hr₁ (by rw [dist_comm, add_comm]; exact hd)

private lemma disjoint_ofBall_of_im_sep {S : Set (OnePoint ℂ)} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ z : ℂ, (z : OnePoint ℂ) ∈ S → r ≤ |z.im - c.im|) :
    Disjoint S (ofBall c r hr).openDisc := Set.disjoint_left.mpr fun p hpS hpB ↦ by
  cases p with
  | infty => exact absurd hpB (infty_notMem_openDisc_ofBall c r hr)
  | coe z =>
    rw [coe_mem_openDisc_ofBall, Metric.mem_ball, dist_eq_norm] at hpB
    have h1 := Complex.abs_im_le_norm (z - c); rw [Complex.sub_im] at h1; linarith [hsep z hpS]

theorem areTangent_upperHalfPlane_ofBall_iff (c : ℂ) {r : ℝ} (hr : 0 < r) :
    upperHalfPlane.AreTangent (ofBall c r hr) ↔ c.im = -r := by
  rw [areTangent_iff_disjoint_and_inversiveProd, inversiveProd_upperHalfPlane_ofBall]
  refine ⟨fun ⟨_, _, hip⟩ ↦ by linarith [(div_eq_one_iff_eq hr.ne').mp hip], fun hc ↦
    ⟨ne_compl_ofBall_of_alpha_nonneg (by simp) c hr, disjoint_ofBall_of_im_sep hr fun z hz ↦ by
      rw [coe_mem_openDisc_upperHalfPlane] at hz; rw [hc, abs_of_pos (by linarith)]; linarith,
      by rw [hc, neg_neg, div_self hr.ne']⟩⟩

theorem tangencyPoint_upperHalfPlane_ofBall {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : upperHalfPlane.AreTangent (ofBall c r hr)) :
    tangencyPoint h = ((c.re : ℂ) : OnePoint ℂ) :=
  let hp := re_mem_upperHalfPlane_inter_ofBall hr
    ((areTangent_upperHalfPlane_ofBall_iff c hr).mp h)
  tangencyPoint_eq_of_mem h hp.1 hp.2

theorem areTangent_lowerHalfPlaneAt_ofBall_iff (d : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (lowerHalfPlaneAt d).AreTangent (ofBall c r hr) ↔ c.im = d + r := by
  rw [areTangent_iff_disjoint_and_inversiveProd, inversiveProd_lowerHalfPlaneAt_ofBall]
  refine ⟨fun ⟨_, _, hip⟩ ↦ by linarith [(div_eq_one_iff_eq hr.ne').mp hip], fun hc ↦
    ⟨ne_compl_ofBall_of_alpha_nonneg (by simp) c hr, disjoint_ofBall_of_im_sep hr fun z hz ↦ by
      rw [coe_mem_openDisc_lowerHalfPlaneAt] at hz; rw [hc, abs_of_neg (by linarith)]; linarith,
      by rw [hc]; ring_nf; field_simp [hr.ne']⟩⟩

theorem tangencyPoint_lowerHalfPlaneAt_ofBall (d : ℝ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : (lowerHalfPlaneAt d).AreTangent (ofBall c r hr)) :
    tangencyPoint h = (((c.re : ℂ) + (d : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
  have hc := (areTangent_lowerHalfPlaneAt_ofBall_iff d c hr).mp h
  refine tangencyPoint_eq_of_mem h
    ((coe_mem_boundaryCircle_lowerHalfPlaneAt _ _).mpr (by simp)) ?_
  rw [coe_mem_boundaryCircle_ofBall, Metric.mem_sphere, dist_eq_norm,
    show (((c.re : ℂ) + (d : ℂ) * Complex.I) - c) = (-r : ℝ) * Complex.I by
      apply Complex.ext <;> simp [hc]]; simp [Real.norm_of_nonneg hr.le]

end GeneralizedDisc

/-! ### 3. Tangent Triples and `PSL(2, ℂ)` Simple Transitivity -/

/-- An ordered triple `(d0, d1, d2)` of pairwise externally tangent generalized discs. -/
@[ext]
structure TangentTriple where
  /-- First generalized disc of the triple. -/
  d0 : GeneralizedDisc
  /-- Second generalized disc of the triple. -/
  d1 : GeneralizedDisc
  /-- Third generalized disc of the triple. -/
  d2 : GeneralizedDisc
  /-- External tangency between `d0` and `d1`. -/
  tang01 : d0.AreTangent d1
  /-- External tangency between `d1` and `d2`. -/
  tang12 : d1.AreTangent d2
  /-- External tangency between `d2` and `d0`. -/
  tang20 : d2.AreTangent d0

namespace TangentTriple

section TangencyPoints
variable (T : TangentTriple)
/-- Unique tangency point between `T.d0` and `T.d1`. -/
def t01 : OnePoint ℂ := GeneralizedDisc.tangencyPoint T.tang01

/-- Unique tangency point between `T.d1` and `T.d2`. -/
def t12 : OnePoint ℂ := GeneralizedDisc.tangencyPoint T.tang12

/-- Unique tangency point between `T.d2` and `T.d0`. -/
def t20 : OnePoint ℂ := GeneralizedDisc.tangencyPoint T.tang20

theorem t01_def : T.t01 = GeneralizedDisc.tangencyPoint T.tang01 := by rfl

theorem t12_def : T.t12 = GeneralizedDisc.tangencyPoint T.tang12 := by rfl

theorem t20_def : T.t20 = GeneralizedDisc.tangencyPoint T.tang20 := by rfl

theorem t01_mem_d0 : T.t01 ∈ T.d0.boundaryCircle := GeneralizedDisc.tangencyPoint_mem_left _

theorem t01_mem_d1 : T.t01 ∈ T.d1.boundaryCircle := GeneralizedDisc.tangencyPoint_mem_right _

theorem t12_mem_d1 : T.t12 ∈ T.d1.boundaryCircle := GeneralizedDisc.tangencyPoint_mem_left _

theorem t12_mem_d2 : T.t12 ∈ T.d2.boundaryCircle := GeneralizedDisc.tangencyPoint_mem_right _

theorem t20_mem_d2 : T.t20 ∈ T.d2.boundaryCircle := GeneralizedDisc.tangencyPoint_mem_left _

theorem t20_mem_d0 : T.t20 ∈ T.d0.boundaryCircle := GeneralizedDisc.tangencyPoint_mem_right _

private lemma eq_of_normSq_one_of_re {u v : ℂ} (hu : Complex.normSq u = 1)
    (hv : Complex.normSq v = 1) (huv : (star u * v).re = 1) : v = u :=
  (sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    (by rw [GeneralizedDisc.normSq_sub_eq]; linarith))).symm

private lemma eq_neg_of_normSq_one_of_re {u v : ℂ} (hu : Complex.normSq u = 1)
    (hv : Complex.normSq v = 1) (huv : (star u * v).re = -1) : v = -u :=
  eq_of_normSq_one_of_re (by simpa using hu) hv
    (by simp only [star_neg, neg_mul, Complex.neg_re, huv, neg_neg])

open GeneralizedDisc in
private lemma not_mem_three {D₀ D₁ D₂ : GeneralizedDisc}
    (h01 : D₀.AreTangent D₁) (h12 : D₁.AreTangent D₂) (h20 : D₂.AreTangent D₀)
    {p : OnePoint ℂ} (hp0 : p ∈ D₀.boundaryCircle) (hp1 : p ∈ D₁.boundaryCircle)
    (hp2 : p ∈ D₂.boundaryCircle) : False := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ℂ) p ∞
  have hα {D : GeneralizedDisc} (hp : p ∈ D.boundaryCircle) : (g • D).alpha = 0 :=
    (infty_mem_boundaryCircle _).mp
      (by rw [← hg, boundaryCircle_psl_smul]; exact Set.smul_mem_smul_set hp)
  have hb {D : GeneralizedDisc} (h : (g • D).alpha = 0) : Complex.normSq (g • D).beta = 1 :=
    normSq_beta_eq_one_of_alpha_eq_zero h
  have hip {A B : GeneralizedDisc} (hAB : A.AreTangent B) (hA : (g • A).alpha = 0)
      (hB : (g • B).alpha = 0) : (star (g • A).beta * (g • B).beta).re = -1 := by
    have h := ((areTangent_psl_smul g A B).mpr hAB).inversiveProd_eq_one
    rw [inversiveProd_def, hA, hB] at h; linarith
  have hα₀ := hα hp0; have hα₁ := hα hp1; have hα₂ := hα hp2
  have h1 := eq_neg_of_normSq_one_of_re (hb hα₀) (hb hα₁) (hip h01 hα₀ hα₁)
  have h2 := eq_neg_of_normSq_one_of_re (hb hα₁) (hb hα₂) (hip h12 hα₁ hα₂)
  have h0 := eq_neg_of_normSq_one_of_re (hb hα₂) (hb hα₀) (hip h20 hα₂ hα₀)
  have hz : (g • D₀).beta = 0 := by
    linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  have hhb := hb hα₀; simp [hz] at hhb

theorem t01_ne_t12 : T.t01 ≠ T.t12 := fun h ↦
  not_mem_three T.tang01 T.tang12 T.tang20 T.t01_mem_d0 T.t01_mem_d1 (h ▸ T.t12_mem_d2)

theorem t12_ne_t20 : T.t12 ≠ T.t20 := fun h ↦
  not_mem_three T.tang01 T.tang12 T.tang20 (h ▸ T.t20_mem_d0) T.t12_mem_d1 T.t12_mem_d2

theorem t20_ne_t01 : T.t20 ≠ T.t01 := fun h ↦
  not_mem_three T.tang01 T.tang12 T.tang20 T.t20_mem_d0 (h ▸ T.t01_mem_d1) T.t20_mem_d2

theorem injective_tangencyPoints : Function.Injective ![T.t12, T.t20, T.t01] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [T.t01_ne_t12, T.t01_ne_t12.symm,
    T.t12_ne_t20, T.t12_ne_t20.symm, T.t20_ne_t01, T.t20_ne_t01.symm]
end TangencyPoints

section Actions
/-- Left action of `GL (Fin 2) ℂ` on `TangentTriple`. -/
instance instMulActionGL : MulAction (GL (Fin 2) ℂ) TangentTriple where
  smul g T :=
    { d0 := g • T.d0, d1 := g • T.d1, d2 := g • T.d2
      tang01 := (GeneralizedDisc.areTangent_smul g T.d0 T.d1).mpr T.tang01
      tang12 := (GeneralizedDisc.areTangent_smul g T.d1 T.d2).mpr T.tang12
      tang20 := (GeneralizedDisc.areTangent_smul g T.d2 T.d0).mpr T.tang20 }
  one_smul _ := TangentTriple.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := TangentTriple.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)

@[simp] theorem scalar_smul (u : ℂˣ) (T : TangentTriple) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • T = T :=
  TangentTriple.ext (GeneralizedDisc.scalar_smul u _) (GeneralizedDisc.scalar_smul u _)
    (GeneralizedDisc.scalar_smul u _)
variable (T : TangentTriple)
@[simp, grind =] theorem d0_smul (g : GL (Fin 2) ℂ) : (g • T).d0 = g • T.d0 := by rfl

@[simp, grind =] theorem d1_smul (g : GL (Fin 2) ℂ) : (g • T).d1 = g • T.d1 := by rfl

@[simp, grind =] theorem d2_smul (g : GL (Fin 2) ℂ) : (g • T).d2 = g • T.d2 := by rfl

@[simp] theorem t01_smul (g : GL (Fin 2) ℂ) : (g • T).t01 = g • T.t01 := by simp [t01_def]

@[simp] theorem t12_smul (g : GL (Fin 2) ℂ) : (g • T).t12 = g • T.t12 := by simp [t12_def]

@[simp] theorem t20_smul (g : GL (Fin 2) ℂ) : (g • T).t20 = g • T.t20 := by simp [t20_def]

/-- Descended left action of `PGL(2, ℂ)` on `TangentTriple`. -/
instance instMulActionPGL : MulAction PGL(2, ℂ) TangentTriple :=
  Matrix.ProjGenLinGroup.mulActionOfGL scalar_smul

@[simp] theorem pglMk_smul (g : GL (Fin 2) ℂ) : Matrix.ProjGenLinGroup.mk g • T = g • T := by rfl

@[simp, grind =] theorem d0_pgl_smul (g : PGL(2, ℂ)) : (g • T).d0 = g • T.d0 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => rfl

@[simp, grind =] theorem d1_pgl_smul (g : PGL(2, ℂ)) : (g • T).d1 = g • T.d1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => rfl

@[simp, grind =] theorem d2_pgl_smul (g : PGL(2, ℂ)) : (g • T).d2 = g • T.d2 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => rfl

@[simp] theorem t01_pgl_smul (g : PGL(2, ℂ)) : (g • T).t01 = g • T.t01 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => simp

@[simp] theorem t12_pgl_smul (g : PGL(2, ℂ)) : (g • T).t12 = g • T.t12 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => simp

@[simp] theorem t20_pgl_smul (g : PGL(2, ℂ)) : (g • T).t20 = g • T.t20 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => simp

/-- Descended left action of `PSL(2, ℂ)` on `TangentTriple`. -/
instance instMulActionPSL : MulAction PSL(2, ℂ) TangentTriple :=
  MulAction.compHom TangentTriple Matrix.ProjectiveSpecialLinearGroup.toPGL

@[simp] theorem toPGL_smul (g : PSL(2, ℂ)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • T = g • T := by rfl

@[simp] theorem pslMk_smul (g : SL(2, ℂ)) : (g : PSL(2, ℂ)) • T = (g : GL (Fin 2) ℂ) • T := by rfl

@[simp, grind =] theorem d0_psl_smul (g : PSL(2, ℂ)) : (g • T).d0 = g • T.d0 := d0_pgl_smul T _

@[simp, grind =] theorem d1_psl_smul (g : PSL(2, ℂ)) : (g • T).d1 = g • T.d1 := d1_pgl_smul T _

@[simp, grind =] theorem d2_psl_smul (g : PSL(2, ℂ)) : (g • T).d2 = g • T.d2 := d2_pgl_smul T _

@[simp] theorem t01_psl_smul (g : PSL(2, ℂ)) : (g • T).t01 = g • T.t01 := by simp [t01_def]

@[simp] theorem t12_psl_smul (g : PSL(2, ℂ)) : (g • T).t12 = g • T.t12 := by simp [t12_def]

@[simp] theorem t20_psl_smul (g : PSL(2, ℂ)) : (g • T).t20 = g • T.t20 := by simp [t20_def]

/-- Induced left action of `SL(2, ℂ)` on `TangentTriple`. -/
instance instMulActionSL : MulAction SL(2, ℂ) TangentTriple :=
  MulAction.compHom TangentTriple Matrix.SpecialLinearGroup.toGL

theorem sl_smul_def (g : SL(2, ℂ)) : g • T = (g : GL (Fin 2) ℂ) • T := by rfl

@[simp, grind =] theorem d0_sl_smul (g : SL(2, ℂ)) : (g • T).d0 = g • T.d0 := by rfl

@[simp, grind =] theorem d1_sl_smul (g : SL(2, ℂ)) : (g • T).d1 = g • T.d1 := by rfl

@[simp, grind =] theorem d2_sl_smul (g : SL(2, ℂ)) : (g • T).d2 = g • T.d2 := by rfl

@[simp] theorem t01_sl_smul (g : SL(2, ℂ)) : (g • T).t01 = (g : GL (Fin 2) ℂ) • T.t01 :=
  GeneralizedDisc.tangencyPoint_sl_smul g _

@[simp] theorem t12_sl_smul (g : SL(2, ℂ)) : (g • T).t12 = (g : GL (Fin 2) ℂ) • T.t12 :=
  GeneralizedDisc.tangencyPoint_sl_smul g _

@[simp] theorem t20_sl_smul (g : SL(2, ℂ)) : (g • T).t20 = (g : GL (Fin 2) ℂ) • T.t20 :=
  GeneralizedDisc.tangencyPoint_sl_smul g _
end Actions

section SimpleTransitivity
open GeneralizedDisc

/-- Canonical tangent triple consisting of `{Re > 1}`, `{Re < 0}`, and `B(1 / 2, 1 / 2)`, whose
tangency points `(t12, t20, t01)` are `(0, 1, ∞)`. -/
def canonicalTriple : TangentTriple where
  d0 := ⟨0, -1, 2, by norm_num⟩
  d1 := ⟨0, 1, 0, by norm_num⟩
  d2 := ofBall (1 / 2) (1 / 2) (by norm_num)
  tang01 := ⟨fun h ↦ by have := congr_arg gamma h; norm_num at this,
    Set.disjoint_left.mpr fun p h0 h1 ↦ by cases p <;> simp_all [affineForm_def]; linarith,
    ⟨∞, by simp, by simp⟩⟩
  tang12 := ⟨fun h ↦ by have := congr_arg alpha h; simp at this,
    Set.disjoint_left.mpr fun p h1 h2 ↦ by cases p with
      | infty => exact absurd h2 (infty_notMem_openDisc_ofBall _ _ _)
      | coe z => simp [affineForm_def, Complex.normSq_apply] at h1 h2; nlinarith,
    ⟨((0 : ℂ) : OnePoint ℂ), by simp [affineForm_def], by simp [Complex.normSq_apply]; norm_num⟩⟩
  tang20 := ⟨fun h ↦ by have := congr_arg alpha h; simp at this,
    Set.disjoint_left.mpr fun p h2 h0 ↦ by cases p with
      | infty => exact absurd h2 (infty_notMem_openDisc_ofBall _ _ _)
      | coe z => simp [affineForm_def, Complex.normSq_apply] at h2 h0; nlinarith,
    ⟨((1 : ℂ) : OnePoint ℂ), by simp [Complex.normSq_apply]; norm_num, by simp [affineForm_def]⟩⟩

theorem d0_canonicalTriple : canonicalTriple.d0 = ⟨0, -1, 2, by norm_num⟩ := by rfl

theorem d1_canonicalTriple : canonicalTriple.d1 = ⟨0, 1, 0, by norm_num⟩ := by rfl

theorem d2_canonicalTriple :
    canonicalTriple.d2 = ofBall (1 / 2) (1 / 2) (by norm_num) := by rfl

@[simp] theorem t01_canonicalTriple : canonicalTriple.t01 = (∞ : OnePoint ℂ) :=
  tangencyPoint_eq_of_mem _ (by simp [d0_canonicalTriple]) (by simp [d1_canonicalTriple])

@[simp] theorem t12_canonicalTriple : canonicalTriple.t12 = ((0 : ℂ) : OnePoint ℂ) :=
  tangencyPoint_eq_of_mem _ (by simp [d1_canonicalTriple, affineForm_def])
    (by simp [d2_canonicalTriple, Complex.normSq_apply]; norm_num)

@[simp] theorem t20_canonicalTriple : canonicalTriple.t20 = ((1 : ℂ) : OnePoint ℂ) :=
  tangencyPoint_eq_of_mem _ (by simp [d2_canonicalTriple, Complex.normSq_apply]; norm_num)
    (by simp [d0_canonicalTriple, affineForm_def])

private lemma eq_canonicalTriple_of_tangencyPoints {T : TangentTriple}
    (h12 : T.t12 = ((0 : ℂ) : OnePoint ℂ)) (h20 : T.t20 = ((1 : ℂ) : OnePoint ℂ))
    (h01 : T.t01 = (∞ : OnePoint ℂ)) : T = canonicalTriple := by
  have hα0 : T.d0.alpha = 0 := (infty_mem_boundaryCircle _).mp (h01 ▸ T.t01_mem_d0)
  have hα1 : T.d1.alpha = 0 := (infty_mem_boundaryCircle _).mp (h01 ▸ T.t01_mem_d1)
  have hb0 := normSq_beta_eq_one_of_alpha_eq_zero hα0
  have hb1 := normSq_beta_eq_one_of_alpha_eq_zero hα1
  have hd1b := eq_neg_of_normSq_one_of_re hb0 hb1 (by
    have h := T.tang01.inversiveProd_eq_one; rw [inversiveProd_def, hα0, hα1] at h; linarith)
  have hd0g : T.d0.gamma = -2 * T.d0.beta.re := by
    have hm := h20 ▸ T.t20_mem_d0; simp [affineForm_def, hα0] at hm; linarith
  have hd1g : T.d1.gamma = 0 := by
    have hm := h12 ▸ T.t12_mem_d1; simpa [affineForm_def, hα1] using hm
  have hre_ne : T.d0.beta.re ≠ 0 := fun h0 ↦
    T.tang01.ne_compl (by ext <;> simp [hα0, hα1, hd1b, hd0g, hd1g, h0])
  have hre_neg : T.d0.beta.re < 0 := by_contra fun hle ↦ by
    have hre_pos : 0 < T.d0.beta.re := lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hre_ne)
    have hz : (star T.d0.beta * (((T.d0.beta.re / 2 : ℝ) : ℂ) * T.d0.beta)).re =
        T.d0.beta.re / 2 := by
      rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self, hb0, mul_one]
    exact Set.disjoint_left.mp T.tang01.disjoint
      (by rw [coe_mem_openDisc, affineForm_def, hα0, hz, hd0g]; linarith)
      (by rw [coe_mem_openDisc, affineForm_def, hα1, hd1b, hd1g]
          simp only [zero_mul, zero_add, star_neg, neg_mul, Complex.neg_re, add_zero, hz]
          linarith)
  have hd2g : T.d2.gamma = 0 := by
    have hm := h12 ▸ T.t12_mem_d2; simpa [affineForm_def] using hm
  have hb2 : Complex.normSq T.d2.beta = 1 := by
    have h := T.d2.det_eq; rw [hd2g] at h; linarith
  have hd2a : T.d2.alpha = -2 * T.d2.beta.re := by
    have hm := h20 ▸ T.t20_mem_d2; simp [affineForm_def, hd2g] at hm; linarith
  have hd2b : T.d2.beta = T.d0.beta := eq_of_normSq_one_of_re hb0 hb2 (by
    have h := T.tang12.inversiveProd_eq_one
    rw [inversiveProd_def, hα1, hd1g, hd1b] at h; simpa using h)
  have hre_eq : T.d0.beta.re = -1 := by
    have h := T.tang20.inversiveProd_eq_one
    rw [inversiveProd_def, hα0, hd2a, hd0g, hd2b, re_star_mul_self, hb0] at h; nlinarith
  have hd0b : T.d0.beta = -1 := Complex.ext (by simp [hre_eq])
    (by rw [Complex.normSq_apply, hre_eq] at hb0; simp; nlinarith)
  ext <;> simp [d0_canonicalTriple, d1_canonicalTriple, d2_canonicalTriple,
    hα0, hα1, hd0b, hd1b, hd2b, hd0g, hd1g, hd2g, hd2a]; norm_num

/-- `PSL(2, ℂ)` acts simply transitively on `TangentTriple`. -/
theorem existsUnique_psl_smul_tangentTriple (T₁ T₂ : TangentTriple) :
    ∃! g : PSL(2, ℂ), g • T₁ = T₂ := by
  have hcan (T : TangentTriple) : ∃! g : PSL(2, ℂ), g • canonicalTriple = T := by
    obtain ⟨g, ⟨hg0, hg1, hgInf⟩, hu⟩ :=
      OnePoint.existsUnique_psl_smul_zero_one_infty_eq T.t12_ne_t20 T.t01_ne_t12.symm T.t20_ne_t01
    refine ⟨g, ?_, fun h hh ↦ hu h ⟨by simpa using congr_arg t12 hh,
      by simpa using congr_arg t20 hh, by simpa using congr_arg t01 hh⟩⟩
    have hinv : g⁻¹ • T = canonicalTriple :=
      eq_canonicalTriple_of_tangencyPoints (by simp [← hg0]) (by simp [← hg1]) (by simp [← hgInf])
    dsimp only; rw [← hinv, smul_inv_smul]
  obtain ⟨g₁, hg₁, -⟩ := hcan T₁; obtain ⟨g₂, hg₂, hu₂⟩ := hcan T₂
  refine ⟨g₂ * g₁⁻¹, by dsimp only; rw [mul_smul, ← hg₁, inv_smul_smul, hg₂], fun g hg ↦
    eq_mul_inv_iff_mul_eq.mpr (hu₂ (g * g₁) (by dsimp only; rw [mul_smul, hg₁, hg]))⟩

/-- Transitivity of the `PSL(2, ℂ)` action on `TangentTriple`. -/
instance instIsPretransitivePSL : MulAction.IsPretransitive PSL(2, ℂ) TangentTriple where
  exists_smul_eq T₁ T₂ := (existsUnique_psl_smul_tangentTriple T₁ T₂).exists

/-- Faithfulness of the `PSL(2, ℂ)` action on `TangentTriple`. -/
instance instFaithfulSMulPSL : FaithfulSMul PSL(2, ℂ) TangentTriple where
  eq_of_smul_eq_smul h :=
    (existsUnique_psl_smul_tangentTriple canonicalTriple (_ • canonicalTriple)).unique
      (h canonicalTriple) rfl

/-- The unique Möbius transformation in `PSL(2, ℂ)` carrying tangent triple `T₁` to `T₂`. -/
def faceMap (T₁ T₂ : TangentTriple) : PSL(2, ℂ) :=
  Classical.choose (existsUnique_psl_smul_tangentTriple T₁ T₂).exists

theorem faceMap_smul (T₁ T₂ : TangentTriple) : faceMap T₁ T₂ • T₁ = T₂ :=
  Classical.choose_spec (existsUnique_psl_smul_tangentTriple T₁ T₂).exists

theorem faceMap_eq_iff {T₁ T₂ : TangentTriple} {g : PSL(2, ℂ)} :
    faceMap T₁ T₂ = g ↔ g • T₁ = T₂ :=
  ⟨fun h ↦ h ▸ faceMap_smul T₁ T₂,
    fun h ↦ (existsUnique_psl_smul_tangentTriple T₁ T₂).unique (faceMap_smul T₁ T₂) h⟩

@[simp] theorem faceMap_self (T : TangentTriple) : faceMap T T = 1 :=
  faceMap_eq_iff.mpr (one_smul _ T)

theorem faceMap_symm (T₁ T₂ : TangentTriple) : (faceMap T₁ T₂)⁻¹ = faceMap T₂ T₁ :=
  (faceMap_eq_iff.mpr (inv_smul_eq_iff.mpr (faceMap_smul T₁ T₂).symm)).symm

theorem faceMap_trans (T₁ T₂ T₃ : TangentTriple) :
    faceMap T₂ T₃ * faceMap T₁ T₂ = faceMap T₁ T₃ :=
  (faceMap_eq_iff.mpr (by rw [mul_smul, faceMap_smul, faceMap_smul])).symm

theorem faceMap_smul_left (g : PSL(2, ℂ)) (T₁ T₂ : TangentTriple) :
    faceMap (g • T₁) T₂ = faceMap T₁ T₂ * g⁻¹ :=
  faceMap_eq_iff.mpr (by rw [mul_smul, inv_smul_smul, faceMap_smul])

theorem faceMap_smul_right (g : PSL(2, ℂ)) (T₁ T₂ : TangentTriple) :
    faceMap T₁ (g • T₂) = g * faceMap T₁ T₂ := faceMap_eq_iff.mpr (by rw [mul_smul, faceMap_smul])

theorem faceMap_smul_both (g : PSL(2, ℂ)) (T₁ T₂ : TangentTriple) :
    faceMap (g • T₁) (g • T₂) = g * faceMap T₁ T₂ * g⁻¹ := by
  rw [faceMap_smul_left, faceMap_smul_right, mul_assoc]
end SimpleTransitivity
end TangentTriple

/-! ### 4. Descartes Circle Theorem for Generalized Discs -/

private def lorentzVec (D : GeneralizedDisc) : Fin 4 → ℝ :=
  ![(D.alpha + D.gamma) / 2, (D.alpha - D.gamma) / 2, D.beta.re, D.beta.im]

private def lorentzSig : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

private lemma lorentzSig_mul_self : lorentzSig * lorentzSig = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzSig, Matrix.mul_apply, Fin.sum_univ_four]

private lemma lorentzVec_pairing (D E : GeneralizedDisc) :
    (∑ k : Fin 4, lorentzVec D k * lorentzSig k k * lorentzVec E k) = D.inversiveProd E := by
  simp only [Fin.sum_univ_four, lorentzVec, lorentzSig, Matrix.diagonal_apply_eq,
    GeneralizedDisc.inversiveProd_def, RCLike.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

section Descartes
open GeneralizedDisc
/-- Descartes' circle equation from unit pairwise inversive products of four generalized discs. -/
theorem descartes_circle_eq_of_inversiveProd {D₀ D₁ D₂ D₃ : GeneralizedDisc}
    (h01 : D₀.inversiveProd D₁ = 1) (h02 : D₀.inversiveProd D₂ = 1)
    (h03 : D₀.inversiveProd D₃ = 1) (h12 : D₁.inversiveProd D₂ = 1)
    (h13 : D₁.inversiveProd D₃ = 1) (h23 : D₂.inversiveProd D₃ = 1) :
    (D₀.alpha + D₁.alpha + D₂.alpha + D₃.alpha) ^ 2 =
      2 * (D₀.alpha ^ 2 + D₁.alpha ^ 2 + D₂.alpha ^ 2 + D₃.alpha ^ 2) := by
  set Ds : Fin 4 → GeneralizedDisc := ![D₀, D₁, D₂, D₃]
  set V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k ↦ lorentzVec (Ds i) k
  set G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
  have hVG : V * lorentzSig * Vᵀ = G := by
    ext i j
    rw [show (V * lorentzSig * Vᵀ) i j =
        ∑ k : Fin 4, lorentzVec (Ds i) k * lorentzSig k k * lorentzVec (Ds j) k by
      simp [Matrix.mul_apply, V, lorentzSig, Fin.sum_univ_four], lorentzVec_pairing]
    fin_cases i <;> fin_cases j <;> simp [Ds, G, h01, h02, h03, h12, h13, h23,
      inversiveProd_comm D₁ D₀, inversiveProd_comm D₂ D₀, inversiveProd_comm D₃ D₀,
      inversiveProd_comm D₂ D₁, inversiveProd_comm D₃ D₁, inversiveProd_comm D₃ D₂]
  have hright : V * (lorentzSig * Vᵀ * ((1 / 4 : ℝ) • G)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVG, Matrix.mul_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hVGV : Vᵀ * G * V = (4 : ℝ) • lorentzSig := by
    have hl : lorentzSig * (Vᵀ * G * V) = (4 : ℝ) • 1 := by
      rw [← mul_eq_one_comm.mp hright]; ext i j
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [← Matrix.one_mul (Vᵀ * G * V), ← lorentzSig_mul_self, Matrix.mul_assoc, hl,
      Matrix.mul_smul, Matrix.mul_one]
  set e : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hzero : e ⬝ᵥ ((Vᵀ * G * V) *ᵥ e) = 0 := by
    rw [hVGV]; simp [e, lorentzSig, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  have hVe : V *ᵥ e = fun i ↦ (Ds i).alpha := by
    ext i; simp [V, e, lorentzVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hVe] at hzero
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, G, Matrix.of_apply, Ds] at hzero
  norm_num at hzero; linarith

/-- **Descartes circle theorem** for four mutually externally tangent generalized discs:
`(α₀ + α₁ + α₂ + α₃)² = 2 (α₀² + α₁² + α₂² + α₃²)`. -/
theorem descartes_circle_eq {D₀ D₁ D₂ D₃ : GeneralizedDisc}
    (h01 : D₀.AreTangent D₁) (h02 : D₀.AreTangent D₂) (h03 : D₀.AreTangent D₃)
    (h12 : D₁.AreTangent D₂) (h13 : D₁.AreTangent D₃) (h23 : D₂.AreTangent D₃) :
    (D₀.alpha + D₁.alpha + D₂.alpha + D₃.alpha) ^ 2 =
      2 * (D₀.alpha ^ 2 + D₁.alpha ^ 2 + D₂.alpha ^ 2 + D₃.alpha ^ 2) :=
  descartes_circle_eq_of_inversiveProd h01.inversiveProd_eq_one h02.inversiveProd_eq_one
    h03.inversiveProd_eq_one h12.inversiveProd_eq_one h13.inversiveProd_eq_one
    h23.inversiveProd_eq_one

/-- Classical Descartes circle theorem for four mutually externally tangent Euclidean balls. -/
theorem descartes_ofBall_eq {c₀ c₁ c₂ c₃ : ℂ} {r₀ r₁ r₂ r₃ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (h01 : dist c₀ c₁ = r₀ + r₁) (h02 : dist c₀ c₂ = r₀ + r₂) (h03 : dist c₀ c₃ = r₀ + r₃)
    (h12 : dist c₁ c₂ = r₁ + r₂) (h13 : dist c₁ c₃ = r₁ + r₃) (h23 : dist c₂ c₃ = r₂ + r₃) :
    (1 / r₀ + 1 / r₁ + 1 / r₂ + 1 / r₃) ^ 2 =
      2 * ((1 / r₀) ^ 2 + (1 / r₁) ^ 2 + (1 / r₂) ^ 2 + (1 / r₃) ^ 2) := by
  simpa using descartes_circle_eq ((areTangent_ofBall_iff hr₀ hr₁).mpr h01)
    ((areTangent_ofBall_iff hr₀ hr₂).mpr h02) ((areTangent_ofBall_iff hr₀ hr₃).mpr h03)
    ((areTangent_ofBall_iff hr₁ hr₂).mpr h12) ((areTangent_ofBall_iff hr₁ hr₃).mpr h13)
    ((areTangent_ofBall_iff hr₂ hr₃).mpr h23)

/-- Limiting Descartes circle identity for three mutually externally tangent Euclidean balls all
externally tangent to the upper half-plane (equivalently, `cᵢ.im = -rᵢ`). -/
theorem descartes_upperHalfPlane_ofBall_eq {c₁ c₂ c₃ : ℂ} {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (h01 : c₁.im = -r₁) (h02 : c₂.im = -r₂) (h03 : c₃.im = -r₃)
    (h12 : dist c₁ c₂ = r₁ + r₂) (h13 : dist c₁ c₃ = r₁ + r₃) (h23 : dist c₂ c₃ = r₂ + r₃) :
    (1 / r₁ + 1 / r₂ + 1 / r₃) ^ 2 =
      2 * ((1 / r₁) ^ 2 + (1 / r₂) ^ 2 + (1 / r₃) ^ 2) := by
  simpa using descartes_circle_eq
    ((areTangent_upperHalfPlane_ofBall_iff c₁ hr₁).mpr h01)
    ((areTangent_upperHalfPlane_ofBall_iff c₂ hr₂).mpr h02)
    ((areTangent_upperHalfPlane_ofBall_iff c₃ hr₃).mpr h03)
    ((areTangent_ofBall_iff hr₁ hr₂).mpr h12) ((areTangent_ofBall_iff hr₁ hr₃).mpr h13)
    ((areTangent_ofBall_iff hr₂ hr₃).mpr h23)
end Descartes

end SphericalPacking
end
