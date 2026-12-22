module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovCardy
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness

/-!
# Topological Quads, Conformal Cross-Ratios, Cardy Ratios, and Curve Metrics

Under standard Lean axioms, conformal geometry of Jordan topological quads, cross-ratio
invariance, Cardy's
Schwarz–Christoffel regularized incomplete beta formula, Cardy equilateral-triangle maps,
and the uniform-modulo-reparametrization curve metric with polygonal walk interpolation.

## Main declarations

* **Topological & symmetric quads**: `IsTopologicalQuad`, `isTopologicalQuad_iff`,
  `IsTopologicalQuad.isSimplyConnected`, `isTopologicalQuad_cyclic`,
  `not_isTopologicalQuad_repeat`, `IsConformallySymmetricQuad`,
  `isConformallySymmetricQuad_iff`, `isConformallySymmetricQuad_unitDisc`.
* **Cardy Schwarz–Christoffel ratio**: `cardySchwarzChristoffelRatio`,
  `cardySchwarzChristoffelRatio_def`, `cardySchwarzChristoffelRatio_zero`,
  `cardySchwarzChristoffelRatio_one`, `cardySchwarzChristoffelRatio_add_sub`,
  `cardySchwarzChristoffelRatio_half`, `cardySchwarzChristoffelRatio_mem_Ioo`,
  `strictMonoOn_cardySchwarzChristoffelRatio`, `continuous_cardySchwarzChristoffelRatio`.
* **Conformal cross-ratio & Cardy crossing limit**: `complexCrossRatio`,
  `complexCrossRatio_def`, `complexCrossRatio_self_left`, `complexCrossRatio_self_right`,
  `complexCrossRatio_cyclic`, `IsQuadCrossRatio`, `isQuadCrossRatio_iff`,
  `existsUnique_isQuadCrossRatio`, `isQuadCrossRatio_cyclic`,
  `isQuadCrossRatio_of_isConformallySymmetricQuad`, `isQuadCrossRatio_unitDisc`,
  `not_isQuadCrossRatio_zero`, `cardyQuadCrossingLimit`, `cardyQuadCrossingLimit_def`,
  `cardyQuadCrossingLimit_eq_of_isQuadCrossRatio`, `cardyQuadCrossingLimit_mem_Ioo`,
  `cardyQuadCrossingLimit_add_cyclic`, `cardyQuadCrossingLimit_eq_half_of_symmetric`,
  `cardyQuadCrossingLimit_unitDisc`.
* **Cardy triangle maps**: `IsCardyTriangleMap`, `isCardyTriangleMap_iff`,
  `isCardyTriangleMap_id`, `not_isCardyTriangleMap_const`, `eqOn_closure_of_isCardyTriangleMap`.
* **Reparametrization metric & polygonal walks**: `IsUnitIntervalReparam`,
  `isUnitIntervalReparam_iff`, `isUnitIntervalReparam_id`, `not_isUnitIntervalReparam_const`,
  `IsUnitIntervalReparam.map_zero`, `IsUnitIntervalReparam.map_one`,
  `IsUnitIntervalReparam.comp`, `IsUnitIntervalReparam.symm`, `unifModReparamDist`,
  `unifModReparamDist_def`, `unifModReparamDist_nonneg`, `unifModReparamDist_self`,
  `unifModReparamDist_symm`, `unifModReparamDist_le_of_reparam`, `polygonalWalkCurve`,
  `polygonalWalkCurve_def`, `polygonalWalkCurve_nil`, `polygonalWalkCurve_singleton`,
  `polygonalWalkCurve_zero`, `polygonalWalkCurve_one`, `continuous_polygonalWalkCurve`,
  `continuousOn_polygonalWalkCurve`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace ProbabilityTheory

/-! ### 1. Topological and Conformally Symmetric Quads -/

section TopologicalQuads

/-- Bounded Jordan quad $(D; a, b, c, d)$ with four distinct boundary points ordered
counterclockwise along $\partial D$ via a Carathéodory homeomorphism from $\overline{\mathbb{D}}$.
-/
def IsTopologicalQuad (D : Set ℂ) (a b c d : ℂ) : Prop :=
  TauCeti.IsJordanDomain D ∧
    ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi ∧
      ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
        BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
        φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
        φ (Complex.exp (θ₃ * I)) = c ∧ φ (Complex.exp (θ₄ * I)) = d

@[simp, grind =]
theorem isTopologicalQuad_iff (D : Set ℂ) (a b c d : ℂ) :
    IsTopologicalQuad D a b c d ↔
      TauCeti.IsJordanDomain D ∧
        ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi ∧
          ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
            BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
            φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
            φ (Complex.exp (θ₃ * I)) = c ∧ φ (Complex.exp (θ₄ * I)) = d := Iff.rfl

/-- Every topological quad has a simply connected underlying domain. -/
theorem IsTopologicalQuad.isSimplyConnected {D : Set ℂ} {a b c d : ℂ}
    (hq : IsTopologicalQuad D a b c d) : IsSimplyConnected D :=
  hq.1.isSimplyConnected

private lemma exp_add_two_pi_mul_I (θ : ℝ) :
    Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
  rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring]
  exact Complex.exp_periodic _

/-- Cyclic boundary permutation $(a, b, c, d) \mapsto (b, c, d, a)$ preserves
`IsTopologicalQuad`. -/
theorem isTopologicalQuad_cyclic {D : Set ℂ} {a b c d : ℂ} (hq : IsTopologicalQuad D a b c d) :
    IsTopologicalQuad D b c d a := by
  obtain ⟨hJ, θ₁, θ₂, θ₃, θ₄, h12, h23, h34, h41, φ, hd, hc, hb, hbc, ha, hbp, hcp, hdp⟩ := hq
  refine ⟨hJ, θ₂, θ₃, θ₄, θ₁ + 2 * Real.pi, h23, h34, h41, by linarith, φ, hd, hc, hb, hbc,
    hbp, hcp, hdp, ?_⟩
  rw [exp_add_two_pi_mul_I, ha]

/-- Negative witness: repeated adjacent boundary marks cannot form a topological quad. -/
theorem not_isTopologicalQuad_repeat (D : Set ℂ) (a c d : ℂ) : ¬ IsTopologicalQuad D a a c d := by
  rintro ⟨_, θ₁, θ₂, θ₃, θ₄, h12, h23, h34, h41, φ, _, _, _, hbij, ha, hb, _, _⟩
  have hexp (θ : ℝ) : Complex.exp ((θ : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := by
    simp [mem_closedBall, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (hbij.injOn (hexp θ₁) (hexp θ₂) (ha.trans hb.symm))
  have him : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by
    have h0 := congrArg Complex.im hn; simp at h0; linarith
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
    nlinarith [Real.pi_pos]
  · simp at him; linarith
  · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hn_pos
    nlinarith [Real.pi_pos]

/-- Topological quad $(D; a, b, c, d)$ admitting a conformal automorphism cyclically permuting
$(a, b, c, d) \mapsto (b, c, d, a)$. -/
def IsConformallySymmetricQuad (D : Set ℂ) (a b c d : ℂ) : Prop :=
  IsTopologicalQuad D a b c d ∧
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ D ∧ ContinuousOn ψ (closure D) ∧
      BijOn ψ D D ∧ BijOn ψ (closure D) (closure D) ∧
      ψ a = b ∧ ψ b = c ∧ ψ c = d ∧ ψ d = a

@[simp, grind =]
theorem isConformallySymmetricQuad_iff (D : Set ℂ) (a b c d : ℂ) :
    IsConformallySymmetricQuad D a b c d ↔
      IsTopologicalQuad D a b c d ∧
        ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ D ∧ ContinuousOn ψ (closure D) ∧
          BijOn ψ D D ∧ BijOn ψ (closure D) (closure D) ∧
          ψ a = b ∧ ψ b = c ∧ ψ c = d ∧ ψ d = a := Iff.rfl

/-- Positive witness: $(\mathbb{D}; 1, i, -1, -i)$ is a conformally symmetric topological quad
under $90^\circ$ rotation $z \mapsto i z$. -/
theorem isConformallySymmetricQuad_unitDisc :
    IsConformallySymmetricQuad (ball (0 : ℂ) 1) 1 I (-1) (-I) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  refine ⟨⟨TauCeti.isJordanDomain_ball 0 zero_lt_one, 0, Real.pi / 2, Real.pi, 3 * Real.pi / 2,
    by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    id, differentiableOn_id, continuousOn_id, bijOn_id _, hcl ▸ bijOn_id _,
    by simp, ?_, ?_, ?_⟩, fun z ↦ I * z, differentiableOn_id.const_mul I,
    (continuous_const.mul continuous_id).continuousOn, ?_, ?_, by ring, by simp, by ring, by simp⟩
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
    simp
  · rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.sin_pi, Real.cos_pi]; simp
  · refine ⟨fun z hz ↦ by simpa [mem_ball, dist_zero_right] using hz,
      fun _ _ _ _ h ↦ mul_left_cancel₀ I_ne_zero h,
      fun w hw ↦ ⟨-I * w, by simpa [mem_ball, dist_zero_right] using hw,
        by dsimp only; rw [← mul_assoc]; simp⟩⟩
  · rw [hcl]
    refine ⟨fun z hz ↦ by simpa [mem_closedBall, dist_zero_right] using hz,
      fun _ _ _ _ h ↦ mul_left_cancel₀ I_ne_zero h,
      fun w hw ↦ ⟨-I * w, by simpa [mem_closedBall, dist_zero_right] using hw,
        by dsimp only; rw [← mul_assoc]; simp⟩⟩

end TopologicalQuads

/-! ### 2. Cardy Schwarz–Christoffel Ratio via Regularized Incomplete Beta -/

section CardyRatio

/-- Cardy's Schwarz–Christoffel crossing ratio
$I_\eta(1/3, 1/3) = B(1/3, 1/3)^{-1} \int_0^\eta u^{-2/3} (1 - u)^{-2/3}\,du$ via
`TauCeti.regularizedIncompleteBeta`. -/
def cardySchwarzChristoffelRatio (η : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta (1 / 3) (1 / 3) η

theorem cardySchwarzChristoffelRatio_def (η : ℝ) :
    cardySchwarzChristoffelRatio η = TauCeti.regularizedIncompleteBeta (1 / 3) (1 / 3) η := rfl

/-- At cross-ratio $\eta = 0$, Cardy's Schwarz–Christoffel ratio vanishes. -/
@[simp, grind =]
theorem cardySchwarzChristoffelRatio_zero : cardySchwarzChristoffelRatio 0 = 0 :=
  TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos (by norm_num) (1 / 3) le_rfl

/-- At cross-ratio $\eta = 1$, Cardy's Schwarz–Christoffel ratio equals $1$. -/
@[simp, grind =]
theorem cardySchwarzChristoffelRatio_one : cardySchwarzChristoffelRatio 1 = 1 :=
  TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by norm_num) (by norm_num) le_rfl

/-- Self-dual reflection identity $F(\eta) + F(1 - \eta) = 1$ for Cardy's ratio. -/
theorem cardySchwarzChristoffelRatio_add_sub (η : ℝ) :
    cardySchwarzChristoffelRatio η + cardySchwarzChristoffelRatio (1 - η) = 1 := by
  rw [cardySchwarzChristoffelRatio_def, cardySchwarzChristoffelRatio_def,
    TauCeti.regularizedIncompleteBeta_symm (by norm_num) (by norm_num) η]
  ring

/-- At the self-dual cross-ratio $\eta = 1 / 2$, Cardy's ratio equals $1 / 2$. -/
@[grind =]
theorem cardySchwarzChristoffelRatio_half : cardySchwarzChristoffelRatio (1 / 2) = 1 / 2 := by
  have h := cardySchwarzChristoffelRatio_add_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h; linarith

/-- For $\eta \in (0, 1)$, Cardy's Schwarz–Christoffel ratio lies in $(0, 1)$. -/
theorem cardySchwarzChristoffelRatio_mem_Ioo {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    cardySchwarzChristoffelRatio η ∈ Ioo (0 : ℝ) 1 :=
  ⟨(TauCeti.regularizedIncompleteBeta_pos_iff (by norm_num) (by norm_num)).mpr hη.1,
    (TauCeti.regularizedIncompleteBeta_lt_one_iff (by norm_num) (by norm_num)).mpr hη.2⟩

/-- Cardy's Schwarz–Christoffel ratio is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_cardySchwarzChristoffelRatio :
    StrictMonoOn cardySchwarzChristoffelRatio (Icc (0 : ℝ) 1) :=
  TauCeti.strictMonoOn_regularizedIncompleteBeta (by norm_num) (by norm_num)

/-- Cardy's Schwarz–Christoffel ratio is continuous on $\mathbb{R}$. -/
theorem continuous_cardySchwarzChristoffelRatio : Continuous cardySchwarzChristoffelRatio :=
  TauCeti.continuous_regularizedIncompleteBeta (by norm_num) (1 / 3)

end CardyRatio

/-! ### 3. Complex Cross-Ratio, Conformal Quad Cross-Ratio, and Cardy Limit -/

section QuadCrossRatio

/-- Complex cross-ratio
$\mathrm{cr}(z_1, z_2, z_3, z_4) = \frac{(z_4 - z_3)(z_1 - z_2)}{(z_4 - z_2)(z_1 - z_3)}$. -/
def complexCrossRatio (z₁ z₂ z₃ z₄ : ℂ) : ℂ :=
  ((z₄ - z₃) * (z₁ - z₂)) / ((z₄ - z₂) * (z₁ - z₃))

theorem complexCrossRatio_def (z₁ z₂ z₃ z₄ : ℂ) :
    complexCrossRatio z₁ z₂ z₃ z₄ = ((z₄ - z₃) * (z₁ - z₂)) / ((z₄ - z₂) * (z₁ - z₃)) := rfl

@[simp, grind =]
theorem complexCrossRatio_self_left (z z₃ z₄ : ℂ) : complexCrossRatio z z z₃ z₄ = 0 := by
  simp [complexCrossRatio_def]

@[simp, grind =]
theorem complexCrossRatio_self_right (z₁ z₂ z : ℂ) : complexCrossRatio z₁ z₂ z z = 0 := by
  simp [complexCrossRatio_def]

/-- Cyclic complementarity $\mathrm{cr}(z_1, z_2, z_3, z_4) + \mathrm{cr}(z_2, z_3, z_4, z_1) = 1$
for $z_4 \ne z_2$ and $z_1 \ne z_3$. -/
theorem complexCrossRatio_cyclic {z₁ z₂ z₃ z₄ : ℂ} (h42 : z₄ ≠ z₂) (h13 : z₁ ≠ z₃) :
    complexCrossRatio z₁ z₂ z₃ z₄ + complexCrossRatio z₂ z₃ z₄ z₁ = 1 := by
  have hd1 : (z₄ - z₂) * (z₁ - z₃) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h42) (sub_ne_zero.mpr h13)
  have hd2 : (z₁ - z₃) * (z₂ - z₄) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h42.symm)
  rw [complexCrossRatio_def, complexCrossRatio_def]; field_simp [hd1, hd2]; ring

private lemma exp_sub_exp_mul_I (α β : ℝ) : Complex.exp ((α : ℂ) * I) - Complex.exp ((β : ℂ) * I) =
    2 * I * Complex.exp (((α + β) / 2 : ℝ) * I) * (Real.sin ((α - β) / 2) : ℂ) := by
  rw [show (α : ℂ) * I = ((α + β) / 2 : ℝ) * I + ((α - β) / 2 : ℝ) * I by push_cast; ring,
    show (β : ℂ) * I = ((α + β) / 2 : ℝ) * I + (-((α - β) / 2) : ℝ) * I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_mul_I (((α - β) / 2 : ℝ)),
    Complex.exp_mul_I ((-((α - β) / 2) : ℝ)), ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_mul_I_ne_of_sin_ne_zero {α β : ℝ} (hs : Real.sin ((α - β) / 2) ≠ 0) :
    Complex.exp ((α : ℂ) * I) ≠ Complex.exp ((β : ℂ) * I) := fun h ↦ by
  have hm := exp_sub_exp_mul_I α β; rw [sub_eq_zero.mpr h] at hm
  exact (mul_eq_zero.mp hm.symm).elim
    (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.exp_ne_zero _))
    (hs ∘ Complex.ofReal_eq_zero.mp)

private lemma complexCrossRatio_exp_mul_I (α₁ α₂ α₃ α₄ : ℝ) :
    complexCrossRatio (cexp ((α₁ : ℂ) * I)) (cexp ((α₂ : ℂ) * I))
      (cexp ((α₃ : ℂ) * I)) (cexp ((α₄ : ℂ) * I)) =
      (((Real.sin ((α₄ - α₃) / 2) * Real.sin ((α₂ - α₁) / 2)) /
        (Real.sin ((α₄ - α₂) / 2) * Real.sin ((α₃ - α₁) / 2)) : ℝ) : ℂ) := by
  rw [complexCrossRatio_def, exp_sub_exp_mul_I α₄ α₃, exp_sub_exp_mul_I α₁ α₂,
    exp_sub_exp_mul_I α₄ α₂, exp_sub_exp_mul_I α₁ α₃,
    show (α₁ - α₂) / 2 = -((α₂ - α₁) / 2) by ring, show (α₁ - α₃) / 2 = -((α₃ - α₁) / 2) by ring,
    Real.sin_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_neg,
    Complex.ofReal_div (Real.sin _ * Real.sin _), Complex.ofReal_mul (Real.sin _),
    Complex.ofReal_mul (Real.sin _)]
  have hexp : cexp (((α₄ + α₃) / 2 : ℝ) * I) * cexp (((α₁ + α₂) / 2 : ℝ) * I) =
      cexp (((α₄ + α₂) / 2 : ℝ) * I) * cexp (((α₁ + α₃) / 2 : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hnz : (2 * I) ^ 2 *
      (cexp (((α₄ + α₂) / 2 : ℝ) * I) * cexp (((α₁ + α₃) / 2 : ℝ) * I)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero two_ne_zero I_ne_zero))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  refine (show _ = ((2 * I) ^ 2 *
        (cexp (((α₄ + α₃) / 2 : ℝ) * I) * cexp (((α₁ + α₂) / 2 : ℝ) * I))) *
      (↑(Real.sin ((α₄ - α₃) / 2)) * ↑(Real.sin ((α₂ - α₁) / 2))) /
    (((2 * I) ^ 2 * (cexp (((α₄ + α₂) / 2 : ℝ) * I) * cexp (((α₁ + α₃) / 2 : ℝ) * I))) *
      (↑(Real.sin ((α₄ - α₂) / 2)) * ↑(Real.sin ((α₃ - α₁) / 2)))) by ring).trans ?_
  rw [hexp, mul_div_mul_left _ _ hnz]

private lemma one_sub_conj_mul_ne_zero_of_norm_le_one {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - starRingEnd ℂ c * w ≠ 0 := fun h0 ↦ by
  have h1 : ‖c‖ * ‖w‖ = 1 := by
    simpa [norm_mul, Complex.norm_conj] using congrArg norm (sub_eq_zero.mp h0).symm
  nlinarith [norm_nonneg w, norm_nonneg c]

private lemma continuousOn_unitDiscAuto_closedBall (u : Circle) (c : Complex.UnitDisc) :
    ContinuousOn (fun z : ℂ ↦ (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z)))
      (closedBall 0 1) := fun z hz ↦
  (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    (one_sub_conj_mul_ne_zero_of_norm_le_one c.norm_lt_one
      (by simpa [mem_closedBall, dist_zero_right] using hz)))).continuousWithinAt

private lemma mapsTo_unitDiscAuto_ball (u : Circle) (c : Complex.UnitDisc) :
    MapsTo (fun z : ℂ ↦ (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z)))
      (ball 0 1) (ball 0 1) := fun z hz ↦ by
  have hnorm : ‖(z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z)‖ < 1 := by
    simpa [mem_ball, dist_zero_right] using
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one c.norm_lt_one hz
  simpa [mem_ball, dist_zero_right, norm_mul, Circle.norm_coe] using hnorm

private lemma mapsTo_unitDiscAuto_closedBall (u : Circle) (c : Complex.UnitDisc) :
    MapsTo (fun z : ℂ ↦ (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z)))
      (closedBall 0 1) (closedBall 0 1) := by
  let M : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z))
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  intro z hz
  have : (𝓝[ball (0 : ℂ) 1] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hz)
  have ht : Tendsto M (𝓝[ball (0 : ℂ) 1] z) (𝓝 (M z)) :=
    (continuousOn_unitDiscAuto_closedBall u c z hz).mono ball_subset_closedBall
  exact isClosed_closedBall.mem_of_tendsto ht
    (eventually_nhdsWithin_of_forall fun w hw ↦
      ball_subset_closedBall (mapsTo_unitDiscAuto_ball u c hw))

private lemma complexCrossRatio_unitDiscAuto (u : Circle) (c : Complex.UnitDisc)
    {z₁ z₂ z₃ z₄ : ℂ} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) (hz₃ : ‖z₃‖ ≤ 1) (hz₄ : ‖z₄‖ ≤ 1) :
    let M : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z))
    complexCrossRatio (M z₁) (M z₂) (M z₃) (M z₄) = complexCrossRatio z₁ z₂ z₃ z₄ := by
  intro M
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have h1 := one_sub_conj_mul_ne_zero_of_norm_le_one c.norm_lt_one hz₁
  have h2 := one_sub_conj_mul_ne_zero_of_norm_le_one c.norm_lt_one hz₂
  have h3 := one_sub_conj_mul_ne_zero_of_norm_le_one c.norm_lt_one hz₃
  have h4 := one_sub_conj_mul_ne_zero_of_norm_le_one c.norm_lt_one hz₄
  have hdiff (w₁ w₂ : ℂ) (hw₁ : 1 - starRingEnd ℂ (c : ℂ) * w₁ ≠ 0)
      (hw₂ : 1 - starRingEnd ℂ (c : ℂ) * w₂ ≠ 0) :
      M w₁ - M w₂ = (u : ℂ) * (1 - starRingEnd ℂ (c : ℂ) * (c : ℂ)) * (w₁ - w₂) /
        ((1 - starRingEnd ℂ (c : ℂ) * w₁) * (1 - starRingEnd ℂ (c : ℂ) * w₂)) := by
    dsimp only [M]
    rw [← mul_sub, div_sub_div _ _ hw₁ hw₂, mul_div_assoc']
    congr 1; ring
  have hc1 : 1 - starRingEnd ℂ (c : ℂ) * (c : ℂ) ≠ 0 := by
    rw [Complex.conj_mul', ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr
      (sub_ne_zero.mpr (pow_lt_one₀ (norm_nonneg (c : ℂ)) c.norm_lt_one two_ne_zero).ne')
  rw [complexCrossRatio_def, complexCrossRatio_def, hdiff z₄ z₃ h4 h3, hdiff z₁ z₂ h1 h2,
    hdiff z₄ z₂ h4 h2, hdiff z₁ z₃ h1 h3]
  by_cases hz42 : z₄ = z₂; · simp [hz42]
  by_cases hz13 : z₁ = z₃; · simp [hz13]
  field_simp [h1, h2, h3, h4, hu, hc1, sub_ne_zero.mpr hz42, sub_ne_zero.mpr hz13]

/-- Conformal cross-ratio $\eta \in (0, 1)$ of a counterclockwise topological quad
$(D; a, b, c, d)$. -/
def IsQuadCrossRatio (D : Set ℂ) (a b c d : ℂ) (η : ℝ) : Prop :=
  IsTopologicalQuad D a b c d ∧ η ∈ Ioo (0 : ℝ) 1 ∧
    ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi ∧
      ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
        BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
        φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
        φ (Complex.exp (θ₃ * I)) = c ∧ φ (Complex.exp (θ₄ * I)) = d ∧
        complexCrossRatio (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))
          (Complex.exp (θ₃ * I)) (Complex.exp (θ₄ * I)) = η

@[simp, grind =]
theorem isQuadCrossRatio_iff (D : Set ℂ) (a b c d : ℂ) (η : ℝ) :
    IsQuadCrossRatio D a b c d η ↔
      IsTopologicalQuad D a b c d ∧ η ∈ Ioo (0 : ℝ) 1 ∧
        ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi ∧
          ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ ContinuousOn φ (closedBall 0 1) ∧
            BijOn φ (ball 0 1) D ∧ BijOn φ (closedBall 0 1) (closure D) ∧
            φ (Complex.exp (θ₁ * I)) = a ∧ φ (Complex.exp (θ₂ * I)) = b ∧
            φ (Complex.exp (θ₃ * I)) = c ∧ φ (Complex.exp (θ₄ * I)) = d ∧
            complexCrossRatio (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))
              (Complex.exp (θ₃ * I)) (Complex.exp (θ₄ * I)) = η := Iff.rfl

/-- Every topological quad $(D; a, b, c, d)$ possesses a unique conformal cross-ratio
$\eta \in (0, 1)$. -/
theorem existsUnique_isQuadCrossRatio {D : Set ℂ} {a b c d : ℂ} (hq : IsTopologicalQuad D a b c d) :
    ∃! η : ℝ, IsQuadCrossRatio D a b c d η := by
  obtain ⟨hJ, θ₁, θ₂, θ₃, θ₄, h12, h23, h34, h41, φ, hd, hc, hb, hbc, ha, hbp, hcp, hdp⟩ := hq
  have hs43 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₄ - θ₃) / 2) (by linarith) (by linarith)
  have hs21 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₂ - θ₁) / 2) (by linarith) (by linarith)
  have hs42 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₄ - θ₂) / 2) (by linarith) (by linarith)
  have hs31 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₃ - θ₁) / 2) (by linarith) (by linarith)
  have hs14 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₁ + 2 * Real.pi - θ₄) / 2) (by linarith)
    (by linarith)
  have hs32 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₃ - θ₂) / 2) (by linarith) (by linarith)
  set η : ℝ := (Real.sin ((θ₄ - θ₃) / 2) * Real.sin ((θ₂ - θ₁) / 2)) /
    (Real.sin ((θ₄ - θ₂) / 2) * Real.sin ((θ₃ - θ₁) / 2))
  set η' : ℝ := (Real.sin ((θ₁ + 2 * Real.pi - θ₄) / 2) * Real.sin ((θ₃ - θ₂) / 2)) /
    (Real.sin ((θ₃ - θ₁) / 2) * Real.sin ((θ₄ - θ₂) / 2))
  have hη_eq := complexCrossRatio_exp_mul_I θ₁ θ₂ θ₃ θ₄
  have hη'_eq := complexCrossRatio_exp_mul_I θ₂ θ₃ θ₄ (θ₁ + 2 * Real.pi)
  rw [exp_add_two_pi_mul_I, show (θ₁ + 2 * Real.pi - θ₃) / 2 = Real.pi - (θ₃ - θ₁) / 2 by ring,
    Real.sin_pi_sub] at hη'_eq
  have hsum : η + η' = 1 := by
    have hsumC : (η : ℂ) + (η' : ℂ) = 1 := by
      rw [← hη_eq, ← hη'_eq]; exact complexCrossRatio_cyclic
        (exp_mul_I_ne_of_sin_ne_zero hs42.ne') (exp_mul_I_ne_of_sin_ne_zero hs31.ne').symm
    exact_mod_cast hsumC
  have hη_pos : 0 < η := by positivity
  have hη'_pos : 0 < η' := by positivity
  refine ⟨η, ⟨⟨hJ, θ₁, θ₂, θ₃, θ₄, h12, h23, h34, h41, φ, hd, hc, hb, hbc, ha, hbp, hcp, hdp⟩,
    ⟨hη_pos, by linarith⟩, θ₁, θ₂, θ₃, θ₄, h12, h23, h34, h41, φ, hd, hc, hb, hbc, ha, hbp, hcp,
    hdp, hη_eq⟩, fun η₂ ⟨_, _, α₁, α₂, α₃, α₄, _, _, _, _, φ₂, hd₂, hc₂, hb₂, hbc₂, ha₂, hb₂p,
      hc₂p, hd₂p, hcr₂⟩ ↦ ?_⟩
  let g₁ := Function.invFunOn φ (ball 0 1)
  let g₂ := Function.invFunOn φ₂ (ball 0 1)
  have hg₁d : DifferentiableOn ℂ g₁ D := hb.image_eq ▸ hd.invFunOn isOpen_ball hb.injOn
  have hg₂d : DifferentiableOn ℂ g₂ D := hb₂.image_eq ▸ hd₂.invFunOn isOpen_ball hb₂.injOn
  have hg₁i : InjOn g₁ D := hb.image_eq ▸ Function.invFunOn_injOn_image φ (ball 0 1)
  have hg₂i : InjOn g₂ D := hb₂.image_eq ▸ Function.invFunOn_injOn_image φ₂ (ball 0 1)
  have hg₁im : g₁ '' D = ball 0 1 := hb.image_eq ▸ hb.injOn.invFunOn_image Subset.rfl
  have hg₂im : g₂ '' D = ball 0 1 := hb₂.image_eq ▸ hb₂.injOn.invFunOn_image Subset.rfl
  obtain ⟨u, c, hM⟩ := TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp hJ.isOpen
    hg₁d hg₂d hg₁i hg₂i hg₁im hg₂im
  let M : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z))
  have hmob : EqOn φ (φ₂ ∘ M) (ball 0 1) := fun z hz ↦ by
    have hgz := hM (hb.mapsTo hz)
    have hg1z : g₁ (φ z) = z := hb.injOn.leftInvOn_invFunOn hz
    have hMval : g₂ (φ z) = M z := by simpa only [M, hg1z] using hgz
    have hφ2g2 : φ₂ (g₂ (φ z)) = φ z := hb₂.surjOn.rightInvOn_invFunOn (hb.mapsTo hz)
    dsimp only [Function.comp_apply]; rw [← hMval, hφ2g2]
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hmob_cl : EqOn φ (φ₂ ∘ M) (closedBall 0 1) :=
    EqOn.of_subset_closure hmob hc
      (hc₂.comp (continuousOn_unitDiscAuto_closedBall u c) (mapsTo_unitDiscAuto_closedBall u c))
      ball_subset_closedBall (hcl.symm ▸ Subset.rfl)
  have hmem (θ : ℝ) : Complex.exp ((θ : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := by
    simp [mem_closedBall, Complex.norm_exp_ofReal_mul_I]
  have hpt (θ α : ℝ) {p : ℂ} (h1 : φ (Complex.exp ((θ : ℂ) * I)) = p)
      (h2 : φ₂ (Complex.exp ((α : ℂ) * I)) = p) :
      Complex.exp ((α : ℂ) * I) = M (Complex.exp ((θ : ℂ) * I)) :=
    hbc₂.injOn (hmem α) (mapsTo_unitDiscAuto_closedBall u c (hmem θ))
      (h2.trans (h1.symm.trans (hmob_cl (hmem θ))))
  rw [hpt θ₁ α₁ ha ha₂, hpt θ₂ α₂ hbp hb₂p, hpt θ₃ α₃ hcp hc₂p, hpt θ₄ α₄ hdp hd₂p,
    complexCrossRatio_unitDiscAuto u c (by simp) (by simp) (by simp) (by simp), hη_eq] at hcr₂
  exact Complex.ofReal_injective hcr₂.symm

/-- Cyclic permutation $(a, b, c, d) \mapsto (b, c, d, a)$ maps $\eta \mapsto 1 - \eta$. -/
theorem isQuadCrossRatio_cyclic {D : Set ℂ} {a b c d : ℂ} {η : ℝ}
    (hcr : IsQuadCrossRatio D a b c d η) : IsQuadCrossRatio D b c d a (1 - η) := by
  obtain ⟨hq, hη, θ₁, θ₂, θ₃, θ₄, _, h23, h34, h41, φ, hd, hc, hb, hbc, ha, hbp, hcp, hdp, heq⟩ :=
    hcr
  have hexp_per := exp_add_two_pi_mul_I θ₁
  have hs42 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₄ - θ₂) / 2) (by linarith) (by linarith)
  have hs31 := Real.sin_pos_of_pos_of_lt_pi (x := (θ₃ - θ₁) / 2) (by linarith) (by linarith)
  refine ⟨isTopologicalQuad_cyclic hq, ⟨sub_pos.mpr hη.2, sub_lt_self 1 hη.1⟩,
    θ₂, θ₃, θ₄, θ₁ + 2 * Real.pi, h23, h34, h41, by linarith, φ, hd, hc, hb, hbc,
    hbp, hcp, hdp, hexp_per ▸ ha, ?_⟩
  rw [hexp_per, Complex.ofReal_sub, Complex.ofReal_one, ← heq]
  exact eq_sub_iff_add_eq'.mpr (complexCrossRatio_cyclic
    (exp_mul_I_ne_of_sin_ne_zero hs42.ne') (exp_mul_I_ne_of_sin_ne_zero hs31.ne').symm)

/-- Every conformally symmetric quad $(D; a, b, c, d)$ has conformal cross-ratio $\eta = 1 / 2$. -/
theorem isQuadCrossRatio_of_isConformallySymmetricQuad {D : Set ℂ} {a b c d : ℂ}
    (hsym : IsConformallySymmetricQuad D a b c d) : IsQuadCrossRatio D a b c d (1 / 2) := by
  rcases hsym with ⟨hq, ψ, hdψ, hcψ, hbψ, hbcψ, hab, hbc_eq, hcd, hda⟩
  obtain ⟨η, hcr1, _⟩ := existsUnique_isQuadCrossRatio hq
  obtain ⟨_, hη, θ₁, θ₂, θ₃, θ₄, h12, h23, h34, h41, φ, hd, hc, hb, hbc, ha, hbp, hcp, hdp, heq⟩ :=
    id hcr1
  have hcr_sym : IsQuadCrossRatio D b c d a η := ⟨isTopologicalQuad_cyclic hq, hη,
    θ₁, θ₂, θ₃, θ₄, h12, h23, h34, h41, ψ ∘ φ, hdψ.comp hd hb.mapsTo, hcψ.comp hc hbc.mapsTo,
    hbψ.comp hb, hbcψ.comp hbc, by simp [ha, hab], by simp [hbp, hbc_eq], by simp [hcp, hcd],
    by simp [hdp, hda], heq⟩
  have h_eq := (existsUnique_isQuadCrossRatio (isTopologicalQuad_cyclic hq)).unique
    hcr_sym (isQuadCrossRatio_cyclic hcr1)
  exact (show η = 1 / 2 by linarith) ▸ hcr1

/-- Positive witness: $(\mathbb{D}; 1, i, -1, -i)$ has conformal cross-ratio $1 / 2$. -/
theorem isQuadCrossRatio_unitDisc :
    IsQuadCrossRatio (ball (0 : ℂ) 1) 1 I (-1) (-I) (1 / 2) :=
  isQuadCrossRatio_of_isConformallySymmetricQuad isConformallySymmetricQuad_unitDisc

/-- Negative witness: $0$ is never the cross-ratio of a topological quad. -/
theorem not_isQuadCrossRatio_zero (D : Set ℂ) (a b c d : ℂ) : ¬ IsQuadCrossRatio D a b c d 0 :=
  fun h ↦ lt_irrefl 0 h.2.1.1

/-- Cardy crossing probability limit $p(D; a, b, c, d) = I_\eta(1/3, 1/3)$ of a topological quad
$(D; a, b, c, d)$ with unique conformal cross-ratio $\eta \in (0, 1)$ (totalized to $0$ outside
topological quads). -/
def cardyQuadCrossingLimit (D : Set ℂ) (a b c d : ℂ) : ℝ :=
  @dite _ (IsTopologicalQuad D a b c d) (Classical.propDecidable _)
    (fun h ↦ cardySchwarzChristoffelRatio (Classical.choose (existsUnique_isQuadCrossRatio h)))
    (fun _ ↦ 0)

theorem cardyQuadCrossingLimit_def (D : Set ℂ) (a b c d : ℂ) :
    cardyQuadCrossingLimit D a b c d =
      @dite _ (IsTopologicalQuad D a b c d) (Classical.propDecidable _)
        (fun h ↦ cardySchwarzChristoffelRatio (Classical.choose (existsUnique_isQuadCrossRatio h)))
        (fun _ ↦ 0) := rfl

/-- Evaluation of `cardyQuadCrossingLimit` from any cross-ratio witness `IsQuadCrossRatio`. -/
theorem cardyQuadCrossingLimit_eq_of_isQuadCrossRatio {D : Set ℂ} {a b c d : ℂ} {η : ℝ}
    (hcr : IsQuadCrossRatio D a b c d η) :
    cardyQuadCrossingLimit D a b c d = cardySchwarzChristoffelRatio η := by
  have hq : IsTopologicalQuad D a b c d := hcr.1
  rw [cardyQuadCrossingLimit_def, dite_eq_left hq]
  have hspec := Classical.choose_spec (existsUnique_isQuadCrossRatio hq)
  rw [hspec.2 η hcr]

/-- For every topological quad, `cardyQuadCrossingLimit` lies in $(0, 1)$. -/
theorem cardyQuadCrossingLimit_mem_Ioo {D : Set ℂ} {a b c d : ℂ}
    (hq : IsTopologicalQuad D a b c d) :
    cardyQuadCrossingLimit D a b c d ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨η, hcr, _⟩ := existsUnique_isQuadCrossRatio hq
  rw [cardyQuadCrossingLimit_eq_of_isQuadCrossRatio hcr]
  exact cardySchwarzChristoffelRatio_mem_Ioo hcr.2.1

/-- Complementary cyclic sum law $p(D; a, b, c, d) + p(D; b, c, d, a) = 1$. -/
theorem cardyQuadCrossingLimit_add_cyclic {D : Set ℂ} {a b c d : ℂ}
    (hq : IsTopologicalQuad D a b c d) :
    cardyQuadCrossingLimit D a b c d + cardyQuadCrossingLimit D b c d a = 1 := by
  obtain ⟨η, hcr, _⟩ := existsUnique_isQuadCrossRatio hq
  rw [cardyQuadCrossingLimit_eq_of_isQuadCrossRatio hcr,
    cardyQuadCrossingLimit_eq_of_isQuadCrossRatio (isQuadCrossRatio_cyclic hcr)]
  exact cardySchwarzChristoffelRatio_add_sub η

/-- Every conformally symmetric quad has Cardy crossing limit $1 / 2$. -/
theorem cardyQuadCrossingLimit_eq_half_of_symmetric {D : Set ℂ} {a b c d : ℂ}
    (hsym : IsConformallySymmetricQuad D a b c d) :
    cardyQuadCrossingLimit D a b c d = 1 / 2 := by
  rw [cardyQuadCrossingLimit_eq_of_isQuadCrossRatio
    (isQuadCrossRatio_of_isConformallySymmetricQuad hsym), cardySchwarzChristoffelRatio_half]

/-- Positive witness: `cardyQuadCrossingLimit` on $(\mathbb{D}; 1, i, -1, -i)$ equals $1 / 2$. -/
theorem cardyQuadCrossingLimit_unitDisc :
    cardyQuadCrossingLimit (ball (0 : ℂ) 1) 1 I (-1) (-I) = 1 / 2 :=
  cardyQuadCrossingLimit_eq_half_of_symmetric isConformallySymmetricQuad_unitDisc

end QuadCrossRatio

/-! ### 4. Cardy Conformal Triangle Maps -/

section CardyTriangleMap

/-- Cardy's conformal isomorphism $\varphi : D \to T$ onto `equilateralTriangle` extending
continuously and bijectively to $\overline{D} \to \overline{T}$ with
$\varphi(a) = 1$, $\varphi(b) = \tau = \mathrm{equilateralTopVertex}$, and $\varphi(c) = 0$. -/
def IsCardyTriangleMap (D : Set ℂ) (a b c : ℂ) (φ : ℂ → ℂ) : Prop :=
  IsOpen D ∧ DifferentiableOn ℂ φ D ∧ ContinuousOn φ (closure D) ∧
    BijOn φ D equilateralTriangle ∧ BijOn φ (closure D) (closure equilateralTriangle) ∧
    a ∈ closure D ∧ b ∈ closure D ∧ c ∈ closure D ∧
    φ a = 1 ∧ φ b = equilateralTopVertex ∧ φ c = 0

@[simp, grind =]
theorem isCardyTriangleMap_iff (D : Set ℂ) (a b c : ℂ) (φ : ℂ → ℂ) :
    IsCardyTriangleMap D a b c φ ↔
      IsOpen D ∧ DifferentiableOn ℂ φ D ∧ ContinuousOn φ (closure D) ∧
        BijOn φ D equilateralTriangle ∧ BijOn φ (closure D) (closure equilateralTriangle) ∧
        a ∈ closure D ∧ b ∈ closure D ∧ c ∈ closure D ∧
        φ a = 1 ∧ φ b = equilateralTopVertex ∧ φ c = 0 := Iff.rfl

private lemma vertices_mem_closure_equilateralTriangle :
    (0 : ℂ) ∈ closure equilateralTriangle ∧ (1 : ℂ) ∈ closure equilateralTriangle ∧
      equilateralTopVertex ∈ closure equilateralTriangle := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : Real.sqrt 3 / 2 / Real.sqrt 3 = (1 : ℝ) / 2 := by field_simp [hs3.ne']
  rw [closure_equilateralTriangle]
  refine ⟨by simp, by simp, ?_⟩
  exact ⟨by simp only [im_equilateralTopVertex]; positivity, by simp [hdiv],
    by simp [hdiv]; norm_num⟩

/-- Positive witness: the identity map is Cardy's triangle conformal map on
`equilateralTriangle`. -/
theorem isCardyTriangleMap_id :
    IsCardyTriangleMap equilateralTriangle 1 equilateralTopVertex 0 id :=
  ⟨isOpen_equilateralTriangle, differentiableOn_id, continuousOn_id, bijOn_id _, bijOn_id _,
    vertices_mem_closure_equilateralTriangle.2.1, vertices_mem_closure_equilateralTriangle.2.2,
    vertices_mem_closure_equilateralTriangle.1, rfl, rfl, rfl⟩

/-- Negative witness: no constant map is a Cardy triangle conformal map. -/
theorem not_isCardyTriangleMap_const (D : Set ℂ) (a b c w : ℂ) :
    ¬ IsCardyTriangleMap D a b c (fun _ ↦ w) := by
  rintro ⟨_, _, _, _, _, _, _, _, ha, _, hc⟩; exact one_ne_zero (ha.symm.trans hc)

/-- Any two Cardy triangle conformal maps on $(D; a, b, c)$ coincide everywhere on
$\overline{D}$. -/
theorem eqOn_closure_of_isCardyTriangleMap {D : Set ℂ} {a b c : ℂ} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsCardyTriangleMap D a b c φ₁) (h₂ : IsCardyTriangleMap D a b c φ₂) :
    EqOn φ₁ φ₂ (closure D) := by
  rcases h₁ with ⟨hDo, hd₁, hc₁, hb₁, hbc₁, haD, hbD, hcD, ha₁, hb₁v, hc₁v⟩
  rcases h₂ with ⟨_, hd₂, hc₂, hb₂, hbc₂, _, _, _, ha₂, hb₂v, hc₂v⟩
  have hTJ := isJordanDomain_equilateralTriangle
  obtain ⟨g, hgc, hgd, hgb⟩ :=
    TauCeti.exists_continuousOn_closedBall_bijOn_ball_of_isJordanCurve_frontier
      hTJ.isOpen hTJ.isConnected hTJ.isBounded hTJ.isJordanCurve_frontier
  have hgim : g '' ball (0 : ℂ) 1 = equilateralTriangle := hgb.image_eq
  have hgi : InjOn g (closedBall 0 1) :=
    TauCeti.injOn_closedBall_of_isJordanCurve_frontier hgd hgb.injOn
      (hgim ▸ hTJ.isBounded) (hgim ▸ hTJ.isJordanCurve_frontier) hgc fun _ _ ↦ rfl
  have hclB : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hgc' : ContinuousOn g (closure (ball (0 : ℂ) 1)) := hclB.symm ▸ hgc
  have hgi' : InjOn g (closure (ball (0 : ℂ) 1)) := hclB.symm ▸ hgi
  have hbij_cl : BijOn g (closedBall 0 1) (closure equilateralTriangle) := by
    have h := TauCeti.bijOn_closure_closure_image (isBounded_ball (x := (0 : ℂ)) (r := 1))
      hgc' (eqOn_refl g _) hgi'
    rwa [hclB, hgim] at h
  let hHomeo := TauCeti.closureHomeomorph (isBounded_ball (x := (0 : ℂ)) (r := 1))
    hgc' (eqOn_refl g _) hgi'
  let gInv : ℂ → ℂ := Function.invFunOn g (closedBall 0 1)
  have hgInv_eq_open : EqOn gInv (Function.invFunOn g (ball 0 1)) equilateralTriangle := by
    intro w hw
    have hex1 : ∃ x ∈ ball (0 : ℂ) 1, g x = w := hgb.surjOn hw
    have hex2 : ∃ x ∈ closedBall (0 : ℂ) 1, g x = w := hbij_cl.surjOn (subset_closure hw)
    exact hgi (Function.invFunOn_mem hex2) (ball_subset_closedBall (Function.invFunOn_mem hex1))
      ((Function.invFunOn_eq hex2).trans (Function.invFunOn_eq hex1).symm)
  have hgInv_diff : DifferentiableOn ℂ gInv equilateralTriangle :=
    (hgim ▸ hgd.invFunOn isOpen_ball hgb.injOn).congr hgInv_eq_open
  have hgInv_cont : ContinuousOn gInv (closure equilateralTriangle) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (closure equilateralTriangle).domRestrict gInv =
        fun y : closure equilateralTriangle ↦
          ((hHomeo.symm ⟨y.val, hgim.symm ▸ y.property⟩ : closure (ball (0 : ℂ) 1)) : ℂ) := by
      ext y
      change Function.invFunOn g (closedBall 0 1) y.val = _
      rw [TauCeti.coe_closureHomeomorph_symm_apply, hclB]
    rw [hEq]
    exact continuous_subtypeVal.comp (hHomeo.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtypeVal _))
  have hgInv_bij_open : BijOn gInv equilateralTriangle (ball 0 1) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ h ↦ ?_, fun z hz ↦ ⟨g z, hgb.mapsTo hz, ?_⟩⟩
    · rw [hgInv_eq_open hw]; exact hgb.surjOn.mapsTo_invFunOn hw
    · rw [hgInv_eq_open hw₁, hgInv_eq_open hw₂] at h
      exact (hgim ▸ Function.invFunOn_injOn_image g (ball 0 1)) hw₁ hw₂ h
    · rw [hgInv_eq_open (hgb.mapsTo hz)]; exact hgb.injOn.leftInvOn_invFunOn hz
  have hgInv_bij_cl : BijOn gInv (closure equilateralTriangle) (closedBall 0 1) :=
    ⟨hbij_cl.surjOn.mapsTo_invFunOn,
      hbij_cl.image_eq ▸ Function.invFunOn_injOn_image g (closedBall 0 1),
      fun z hz ↦ ⟨g z, hbij_cl.mapsTo hz, hbij_cl.injOn.leftInvOn_invFunOn hz⟩⟩
  let f₁ : ℂ → ℂ := gInv ∘ φ₁
  let f₂ : ℂ → ℂ := gInv ∘ φ₂
  have hf₁d : DifferentiableOn ℂ f₁ D := hgInv_diff.comp hd₁ hb₁.mapsTo
  have hf₂d : DifferentiableOn ℂ f₂ D := hgInv_diff.comp hd₂ hb₂.mapsTo
  have hf₁i : InjOn f₁ D := hgInv_bij_open.injOn.comp hb₁.injOn hb₁.mapsTo
  have hf₂i : InjOn f₂ D := hgInv_bij_open.injOn.comp hb₂.injOn hb₂.mapsTo
  have hf₁im : f₁ '' D = ball 0 1 := by rw [image_comp, hb₁.image_eq, hgInv_bij_open.image_eq]
  have hf₂im : f₂ '' D = ball 0 1 := by rw [image_comp, hb₂.image_eq, hgInv_bij_open.image_eq]
  obtain ⟨u, c₀, hM⟩ := TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp hDo
    hf₁d hf₂d hf₁i hf₂i hf₁im hf₂im
  let M : ℂ → ℂ := fun w ↦ (u : ℂ) * ((w - (c₀ : ℂ)) / (1 - starRingEnd ℂ (c₀ : ℂ) * w))
  have hf₁c : ContinuousOn f₁ (closure D) := hgInv_cont.comp hc₁ hbc₁.mapsTo
  have hf₂c : ContinuousOn f₂ (closure D) := hgInv_cont.comp hc₂ hbc₂.mapsTo
  have hM_cl : EqOn f₂ (M ∘ f₁) (closure D) :=
    EqOn.of_subset_closure hM hf₂c
      ((continuousOn_unitDiscAuto_closedBall u c₀).comp hf₁c
        (hgInv_bij_cl.mapsTo.comp hbc₁.mapsTo))
      subset_closure Subset.rfl
  have hfix : ∀ z ∈ closure D, φ₁ z = φ₂ z → M (f₁ z) = f₁ z := fun z hz hφ ↦ by
    have h2 : f₂ z = M (f₁ z) := hM_cl hz
    have h12 : f₂ z = f₁ z := by dsimp only [f₁, f₂, Function.comp_apply]; rw [hφ]
    exact h2.symm.trans h12
  have hne_top_one : equilateralTopVertex ≠ (1 : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hne_top_zero : equilateralTopVertex ≠ (0 : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hV := vertices_mem_closure_equilateralTriangle
  have hw₁₂ : gInv 1 ≠ gInv equilateralTopVertex := fun h ↦
    hne_top_one.symm (hgInv_bij_cl.injOn hV.2.1 hV.2.2 h)
  have hw₁₃ : gInv 1 ≠ gInv 0 := fun h ↦ one_ne_zero (hgInv_bij_cl.injOn hV.2.1 hV.1 h)
  have hw₂₃ : gInv equilateralTopVertex ≠ gInv 0 := fun h ↦
    hne_top_zero (hgInv_bij_cl.injOn hV.2.2 hV.1 h)
  have hfix1 : M (gInv 1) = gInv 1 := by
    simpa only [f₁, Function.comp_apply, ha₁] using hfix a haD (ha₁.trans ha₂.symm)
  have hfix2 : M (gInv equilateralTopVertex) = gInv equilateralTopVertex := by
    simpa only [f₁, Function.comp_apply, hb₁v] using hfix b hbD (hb₁v.trans hb₂v.symm)
  have hfix3 : M (gInv 0) = gInv 0 := by
    simpa only [f₁, Function.comp_apply, hc₁v] using hfix c hcD (hc₁v.trans hc₂v.symm)
  obtain ⟨hc0, hu1⟩ := TauCeti.eq_zero_and_eq_one_of_unitDiscStandardAutomorphismFormula_eq_self
    hw₁₂ hw₁₃ hw₂₃ hfix1 hfix2 hfix3
  intro z hz
  have hf_eq : f₂ z = f₁ z := by
    have h := hM_cl hz
    dsimp only [Function.comp_apply, M] at h
    simpa [hc0, hu1] using h
  have h1 : g (f₁ z) = φ₁ z := hbij_cl.surjOn.rightInvOn_invFunOn (hbc₁.mapsTo hz)
  have h2 : g (f₂ z) = φ₂ z := hbij_cl.surjOn.rightInvOn_invFunOn (hbc₂.mapsTo hz)
  rw [← h1, ← h2, hf_eq]

end CardyTriangleMap

/-! ### 5. Unit-Interval Reparametrization Metric and Polygonal Interpolation -/

section ReparamMetricAndPolygonal

/-- Strictly increasing continuous reparametrizations $\alpha : [0, 1] \to [0, 1]$. -/
def IsUnitIntervalReparam (α : ℝ → ℝ) : Prop :=
  BijOn α (Icc 0 1) (Icc 0 1) ∧ ContinuousOn α (Icc 0 1) ∧ StrictMonoOn α (Icc 0 1)

@[simp, grind =]
theorem isUnitIntervalReparam_iff (α : ℝ → ℝ) :
    IsUnitIntervalReparam α ↔
      BijOn α (Icc 0 1) (Icc 0 1) ∧ ContinuousOn α (Icc 0 1) ∧ StrictMonoOn α (Icc 0 1) := Iff.rfl

/-- Positive witness: `id` is a unit-interval reparametrization. -/
theorem isUnitIntervalReparam_id : IsUnitIntervalReparam id :=
  ⟨bijOn_id _, continuousOn_id, strictMonoOn_id⟩

/-- Negative witness: no constant function is a unit-interval reparametrization. -/
theorem not_isUnitIntervalReparam_const (c : ℝ) : ¬ IsUnitIntervalReparam (fun _ ↦ c) := fun h ↦
  (h.2.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one).ne rfl

/-- Every unit-interval reparametrization fixes $0$. -/
theorem IsUnitIntervalReparam.map_zero {α : ℝ → ℝ} (hα : IsUnitIntervalReparam α) : α 0 = 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h0_le : 0 ≤ α 0 := (hα.1.mapsTo h0_mem).1
  obtain ⟨x, hx, hax⟩ := hα.1.surjOn h0_mem
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · exact hax
  · exact absurd (hax ▸ hα.2.2 h0_mem hx hlt) (not_lt_of_ge h0_le)

/-- Every unit-interval reparametrization fixes $1$. -/
theorem IsUnitIntervalReparam.map_one {α : ℝ → ℝ} (hα : IsUnitIntervalReparam α) : α 1 = 1 := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h1_le : α 1 ≤ 1 := (hα.1.mapsTo h1_mem).2
  obtain ⟨x, hx, hax⟩ := hα.1.surjOn h1_mem
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact hax
  · have hlt' := hα.2.2 hx h1_mem hlt
    rw [hax] at hlt'
    exact absurd hlt' (not_lt_of_ge h1_le)

/-- Composition preserves unit-interval reparametrizations. -/
theorem IsUnitIntervalReparam.comp {α β : ℝ → ℝ} (hα : IsUnitIntervalReparam α)
    (hβ : IsUnitIntervalReparam β) : IsUnitIntervalReparam (α ∘ β) :=
  ⟨hα.1.comp hβ.1, hα.2.1.comp hβ.2.1 hβ.1.mapsTo, hα.2.2.comp hβ.2.2 hβ.1.mapsTo⟩

/-- Set-theoretic inverse of a unit-interval reparametrization on $[0, 1]$ is again a
unit-interval reparametrization. -/
theorem IsUnitIntervalReparam.symm {α : ℝ → ℝ} (hα : IsUnitIntervalReparam α) :
    IsUnitIntervalReparam (Function.invFunOn α (Icc 0 1)) := by
  let β : ℝ → ℝ := Function.invFunOn α (Icc 0 1)
  have hbij : BijOn β (Icc 0 1) (Icc 0 1) :=
    ⟨hα.1.surjOn.mapsTo_invFunOn,
      hα.1.image_eq ▸ Function.invFunOn_injOn_image α (Icc 0 1),
      fun x hx ↦ ⟨α x, hα.1.mapsTo hx, hα.1.injOn.leftInvOn_invFunOn hx⟩⟩
  have hmono : StrictMonoOn β (Icc 0 1) := fun x hx y hy hxy ↦ by
    by_contra hle; push Not at hle
    have hαle : α (β y) ≤ α (β x) := hα.2.2.monotoneOn (hbij.mapsTo hy) (hbij.mapsTo hx) hle
    rw [hα.1.surjOn.rightInvOn_invFunOn hx, hα.1.surjOn.rightInvOn_invFunOn hy] at hαle
    exact hxy.not_ge hαle
  have hcont : ContinuousOn β (Icc 0 1) := by
    have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    let e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 :=
      Continuous.homeoOfEquivCompactToT2 (f := hα.1.equiv α)
        (hα.2.1.mapsToRestrict hα.1.mapsTo)
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Icc (0 : ℝ) 1).domRestrict β = fun y : Icc (0 : ℝ) 1 ↦ (e.symm y : ℝ) := by
      ext y
      have hαe : α (e.symm y : ℝ) = y.val := by
        have h := congrArg Subtype.val (e.apply_symm_apply y)
        exact h
      exact hα.1.injOn (hbij.mapsTo y.property) (e.symm y).property
        ((hα.1.surjOn.rightInvOn_invFunOn y.property).trans hαe.symm)
    rw [hEq]
    exact continuous_subtypeVal.comp e.symm.continuous
  exact ⟨hbij, hcont, hmono⟩

/-- Uniform-modulo-reparametrization distance on curves $[0, 1] \to \mathbb{C}$, defined as
$\inf_{\alpha} \sup_{s \in [0, 1]} \|\gamma_1(\alpha(s)) - \gamma_2(s)\|$ over all unit-interval
reparametrizations $\alpha$. -/
def unifModReparamDist (γ₁ γ₂ : ℝ → ℂ) : ℝ :=
  sInf ((fun α : ℝ → ℝ ↦ sSup ((fun s : ℝ ↦ ‖γ₁ (α s) - γ₂ s‖) '' Icc 0 1)) ''
    {α : ℝ → ℝ | IsUnitIntervalReparam α})

theorem unifModReparamDist_def (γ₁ γ₂ : ℝ → ℂ) :
    unifModReparamDist γ₁ γ₂ =
      sInf ((fun α : ℝ → ℝ ↦ sSup ((fun s : ℝ ↦ ‖γ₁ (α s) - γ₂ s‖) '' Icc 0 1)) ''
        {α : ℝ → ℝ | IsUnitIntervalReparam α}) := rfl

private lemma sSup_curve_diff_nonneg (γ₁ γ₂ : ℝ → ℂ) (α : ℝ → ℝ) :
    0 ≤ sSup ((fun s : ℝ ↦ ‖γ₁ (α s) - γ₂ s‖) '' Icc 0 1) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- The uniform-modulo-reparametrization distance is nonnegative. -/
theorem unifModReparamDist_nonneg (γ₁ γ₂ : ℝ → ℂ) : 0 ≤ unifModReparamDist γ₁ γ₂ :=
  Real.sInf_nonneg fun _ ⟨α, _, hr⟩ ↦ hr ▸ sSup_curve_diff_nonneg γ₁ γ₂ α

/-- Every curve has zero uniform-modulo-reparametrization distance to itself. -/
@[simp, grind =]
theorem unifModReparamDist_self (γ : ℝ → ℂ) : unifModReparamDist γ γ = 0 := by
  refine le_antisymm ?_ (unifModReparamDist_nonneg γ γ)
  have hbdd : BddBelow ((fun α : ℝ → ℝ ↦ sSup ((fun s : ℝ ↦ ‖γ (α s) - γ s‖) '' Icc 0 1)) ''
      {α : ℝ → ℝ | IsUnitIntervalReparam α}) :=
    ⟨0, fun _ ⟨α, _, hr⟩ ↦ hr ▸ sSup_curve_diff_nonneg γ γ α⟩
  have h0 : sSup ((fun s : ℝ ↦ ‖γ (id s) - γ s‖) '' Icc 0 1) = 0 := by
    have him : ((fun s : ℝ ↦ ‖γ (id s) - γ s‖) '' Icc (0 : ℝ) 1) = {0} := by
      ext r; simp only [mem_image, mem_Icc, id_eq, sub_self, norm_zero, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hr.symm⟩⟩
    rw [him, csSup_singleton]
  exact (csInf_le hbdd ⟨id, isUnitIntervalReparam_id, rfl⟩).trans h0.le

/-- Symmetry of the uniform-modulo-reparametrization distance. -/
theorem unifModReparamDist_symm (γ₁ γ₂ : ℝ → ℂ) :
    unifModReparamDist γ₁ γ₂ = unifModReparamDist γ₂ γ₁ := by
  have him_eq : ∀ (c₁ c₂ : ℝ → ℂ) {α : ℝ → ℝ}, IsUnitIntervalReparam α →
      ((fun s : ℝ ↦ ‖c₂ (Function.invFunOn α (Icc 0 1) s) - c₁ s‖) '' Icc 0 1) =
        ((fun t : ℝ ↦ ‖c₁ (α t) - c₂ t‖) '' Icc 0 1) := fun c₁ c₂ {α} hα ↦ by
    ext r; simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Function.invFunOn α (Icc 0 1) s, hα.symm.1.mapsTo hs, ?_⟩
      rw [hα.1.surjOn.rightInvOn_invFunOn hs, norm_sub_rev]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨α t, hα.1.mapsTo ht, ?_⟩
      rw [hα.1.injOn.leftInvOn_invFunOn ht, norm_sub_rev]
  have hset : ((fun α : ℝ → ℝ ↦ sSup ((fun s : ℝ ↦ ‖γ₁ (α s) - γ₂ s‖) '' Icc 0 1)) ''
      {α : ℝ → ℝ | IsUnitIntervalReparam α}) =
      ((fun β : ℝ → ℝ ↦ sSup ((fun s : ℝ ↦ ‖γ₂ (β s) - γ₁ s‖) '' Icc 0 1)) ''
      {β : ℝ → ℝ | IsUnitIntervalReparam β}) := by
    ext r; simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨α, hα, hr⟩ ↦ ⟨Function.invFunOn α (Icc 0 1), hα.symm,
        by rw [him_eq γ₁ γ₂ hα, hr]⟩,
      fun ⟨β, hβ, hr⟩ ↦ ⟨Function.invFunOn β (Icc 0 1), hβ.symm,
        by rw [him_eq γ₂ γ₁ hβ, hr]⟩⟩
  rw [unifModReparamDist_def, unifModReparamDist_def, hset]

/-- Upper bound on `unifModReparamDist` from an explicit unit-interval reparametrization. -/
theorem unifModReparamDist_le_of_reparam {γ₁ γ₂ : ℝ → ℂ} {α : ℝ → ℝ} {C : ℝ}
    (hα : IsUnitIntervalReparam α) (hC : 0 ≤ C)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ₁ (α s) - γ₂ s‖ ≤ C) :
    unifModReparamDist γ₁ γ₂ ≤ C := by
  have hbdd : BddBelow ((fun β : ℝ → ℝ ↦ sSup ((fun s : ℝ ↦ ‖γ₁ (β s) - γ₂ s‖) '' Icc 0 1)) ''
      {β : ℝ → ℝ | IsUnitIntervalReparam β}) :=
    ⟨0, fun _ ⟨β, _, hr⟩ ↦ hr ▸ sSup_curve_diff_nonneg γ₁ γ₂ β⟩
  refine (csInf_le hbdd ⟨α, hα, rfl⟩).trans ?_
  exact Real.sSup_le (fun _ ⟨s, hs, hr⟩ ↦ hr ▸ hbound s hs) hC

/-- Piecewise-linear curve $[0, 1] \to \mathbb{C}$ interpolating a discrete vertex list `γ`,
clamped to its endpoints outside $[0, 1]$. -/
def polygonalWalkCurve (γ : List ℂ) (t : ℝ) : ℂ :=
  if γ.length ≤ 1 then γ.getD 0 0 else
    let n : ℕ := γ.length - 1
    let u : ℝ := min 1 (max 0 t) * (n : ℝ)
    let k : ℕ := min (n - 1) ⌊u⌋₊
    let s : ℝ := u - (k : ℝ)
    ((1 - s : ℝ) : ℂ) * γ.getD k 0 + (s : ℂ) * γ.getD (k + 1) 0

theorem polygonalWalkCurve_def (γ : List ℂ) (t : ℝ) :
    polygonalWalkCurve γ t =
      if γ.length ≤ 1 then γ.getD 0 0 else
        let n : ℕ := γ.length - 1
        let u : ℝ := min 1 (max 0 t) * (n : ℝ)
        let k : ℕ := min (n - 1) ⌊u⌋₊
        let s : ℝ := u - (k : ℝ)
        ((1 - s : ℝ) : ℂ) * γ.getD k 0 + (s : ℂ) * γ.getD (k + 1) 0 := rfl

/-- On the empty walk `[]`, `polygonalWalkCurve` is identically $0$. -/
@[simp, grind =]
theorem polygonalWalkCurve_nil (t : ℝ) : polygonalWalkCurve [] t = 0 := by
  simp [polygonalWalkCurve_def]

/-- On a singleton walk `[z]`, `polygonalWalkCurve` is identically `z`. -/
@[simp, grind =]
theorem polygonalWalkCurve_singleton (z : ℂ) (t : ℝ) : polygonalWalkCurve [z] t = z := by
  simp [polygonalWalkCurve_def]

/-- At $t = 0$, `polygonalWalkCurve` evaluates to the starting vertex (or $0$ if empty). -/
@[simp, grind =]
theorem polygonalWalkCurve_zero (γ : List ℂ) : polygonalWalkCurve γ 0 = γ.getD 0 0 := by
  simp [polygonalWalkCurve_def, zero_le_one]

private lemma list_getD_length_sub_one (γ : List ℂ) : γ.getD (γ.length - 1) 0 = γ.getLastD 0 := by
  induction γ with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => simpa using ih

/-- At $t = 1$, `polygonalWalkCurve` evaluates to the terminal vertex (or $0$ if empty). -/
@[simp, grind =]
theorem polygonalWalkCurve_one (γ : List ℂ) : polygonalWalkCurve γ 1 = γ.getLastD 0 := by
  rw [polygonalWalkCurve_def]
  split_ifs with hlen
  · rcases γ with _ | ⟨z, _ | ⟨w, ws⟩⟩
    · simp
    · simp
    · simp at hlen
  · have hn : 1 ≤ γ.length - 1 := by omega
    have hmin : min (γ.length - 1 - 1) ⌊((γ.length - 1 : ℕ) : ℝ)⌋₊ = γ.length - 1 - 1 := by
      rw [Nat.floor_natCast]; omega
    have hsub : ((γ.length - 1 : ℕ) : ℝ) - ((γ.length - 1 - 1 : ℕ) : ℝ) = 1 := by
      have : γ.length - 1 - 1 + 1 = γ.length - 1 := by omega
      have hcast : ((γ.length - 1 - 1 : ℕ) : ℝ) + 1 = ((γ.length - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hget : γ.getD (γ.length - 1 - 1 + 1) 0 = γ.getLastD 0 := by
      rw [show γ.length - 1 - 1 + 1 = γ.length - 1 by omega]
      exact list_getD_length_sub_one γ
    simp only [max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), min_self, one_mul, hmin, hsub,
      sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul, hget]

private lemma continuousOn_polygonalParam (γ : List ℂ) (hn : 1 ≤ γ.length - 1) :
    let n : ℕ := γ.length - 1
    let F : ℝ → ℂ := fun u ↦
      let k : ℕ := min (n - 1) ⌊u⌋₊
      let s : ℝ := u - (k : ℝ)
      ((1 - s : ℝ) : ℂ) * γ.getD k 0 + (s : ℂ) * γ.getD (k + 1) 0
    ContinuousOn F (Icc (0 : ℝ) (n : ℝ)) := by
  intro n F
  have hseg : ∀ k : ℕ, k < n → ContinuousOn F (Icc (k : ℝ) ((k : ℝ) + 1)) := fun k hk ↦ by
    let L : ℝ → ℂ := fun u ↦
      ((1 - (u - (k : ℝ)) : ℝ) : ℂ) * γ.getD k 0 + ((u - (k : ℝ) : ℝ) : ℂ) * γ.getD (k + 1) 0
    have hLc : Continuous L := by fun_prop
    refine hLc.continuousOn.congr fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      by_cases hkn : k + 1 ≤ n - 1
      · have hm : min (n - 1) ⌊(k : ℝ) + 1⌋₊ = k + 1 := by rw [hfl]; omega
        simp only [F, L, hm]
        push_cast; ring
      · have hkeq : k = n - 1 := by omega
        have hm : min (n - 1) ⌊(k : ℝ) + 1⌋₊ = k := by rw [hfl]; omega
        simp only [F, L, hm]
    · have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hu.1)).mpr
        ⟨hu.1, hlt⟩
      have hm : min (n - 1) ⌊u⌋₊ = k := by rw [hfl]; omega
      simp only [F, L, hm]
  have hprefix : ∀ m : ℕ, m ≤ n → ContinuousOn F (Icc (0 : ℝ) (m : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.cast_zero, Icc_self]
      exact continuousOn_singleton F 0
    | succ m ih =>
      intro hm
      have hcov : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Icc (0 : ℝ) (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
        ext u; simp only [mem_Icc, mem_union, Nat.cast_add, Nat.cast_one]
        constructor
        · intro ⟨h0, h1⟩
          rcases le_total u (m : ℝ) with h | h
          · exact Or.inl ⟨h0, h⟩
          · exact Or.inr ⟨h, h1⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
          · exact ⟨h0, h1.trans (by linarith)⟩
          · exact ⟨(Nat.cast_nonneg m).trans h0, h1⟩
      rw [hcov]
      exact (ih (Nat.le_of_succ_le hm)).union_of_isClosed (hseg m (Nat.lt_of_succ_le hm))
        isClosed_Icc isClosed_Icc
  exact hprefix n le_rfl

/-- Every polygonal walk interpolation is continuous on $\mathbb{R}$. -/
theorem continuous_polygonalWalkCurve (γ : List ℂ) : Continuous (polygonalWalkCurve γ) := by
  by_cases hlen : γ.length ≤ 1
  · have hEq : polygonalWalkCurve γ = fun _ ↦ γ.getD 0 0 :=
      funext fun t ↦ by simp [polygonalWalkCurve_def, hlen]
    rw [hEq]; exact continuous_const
  · have hn : 1 ≤ γ.length - 1 := by omega
    let n : ℕ := γ.length - 1
    let F : ℝ → ℂ := fun u ↦
      let k : ℕ := min (n - 1) ⌊u⌋₊
      let s : ℝ := u - (k : ℝ)
      ((1 - s : ℝ) : ℂ) * γ.getD k 0 + (s : ℂ) * γ.getD (k + 1) 0
    have hEq : polygonalWalkCurve γ = fun t ↦ F (min 1 (max 0 t) * (n : ℝ)) :=
      funext fun t ↦ by simp [polygonalWalkCurve_def, hlen, F, n]
    rw [hEq]
    refine (continuousOn_polygonalParam γ hn).comp_continuous
      (((continuous_const.min (continuous_const.max continuous_id)).mul continuous_const)) fun t ↦
      ⟨mul_nonneg (le_min zero_le_one (le_max_left 0 t)) (Nat.cast_nonneg n), ?_⟩
    simpa using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (max 0 t)) (Nat.cast_nonneg n)

/-- Every polygonal walk interpolation is continuous on $[0, 1]$. -/
theorem continuousOn_polygonalWalkCurve (γ : List ℂ) :
    ContinuousOn (polygonalWalkCurve γ) (Icc 0 1) :=
  (continuous_polygonalWalkCurve γ).continuousOn

end ReparamMetricAndPolygonal

end ProbabilityTheory
