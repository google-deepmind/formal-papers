/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quantitative Two-Dimensional $L^{p'}$–$W^{-1,p}$ Div–Curl Inequality

This module formalizes the planar wedge product `ConservationLaw.planarWedge`, the negative Sobolev
distributional divergence bound `ConservationLaw.HasWeakDivNegSobolevBound` and dual seminorms
`ConservationLaw.weakDivNegSobolevENorm` / `ConservationLaw.weakDivNegSobolevNorm` on open subsets
$\Omega \subseteq \mathbb{R}^2$, and the quantitative two-dimensional $L^{p'}$–$W^{-1,p}$ div–curl
inequality of Ghiraldin and Lamy (*Comm. Pure Appl. Math.* **73** (2020), Lemma 4.2): for
$1 < p < \infty$ with Hölder conjugate $q = p' \in (1, \infty)$ and compact $K \subseteq \Omega$,
there exists $C > 0$ depending only on $(p, q, \Omega, K)$ such that for all vector fields
$E, B \in L^2(\mathbb{R}^2; \mathbb{R}^2) \cap L^q(\mathbb{R}^2; \mathbb{R}^2)$ supported in $K$
with $W^{-1,p}(\Omega)$ divergence bounds $M_E, M_B$,
$$
  \left|\int_{\mathbb{R}^2} E(x) \wedge B(x)\,dx\right|
  \le C \bigl(\|E\|_{L^q(\mathbb{R}^2)} M_B + \|B\|_{L^q(\mathbb{R}^2)} M_E\bigr).
$$

## Main declarations

* `ConservationLaw.planarWedge`: the alternating planar wedge product
  $u \wedge v = u_0 v_1 - u_1 v_0$ on `EuclideanSpace ℝ (Fin 2)`, with bilinearity, skew-symmetry,
  orthogonal-turn identity `ConservationLaw.planarWedge_eq_inner_perp`, and Cauchy–Schwarz bound
  `ConservationLaw.abs_planarWedge_le_norm_mul_norm`.
* `ConservationLaw.HasWeakDivNegSobolevBound`, `ConservationLaw.weakDivNegSobolevENorm`,
  `ConservationLaw.weakDivNegSobolevNorm`: negative-order $W^{-1,p}(\Omega)$ distributional
  divergence bound and seminorm tested against smooth compactly supported functions in $W^{1,q}$.
* `ConservationLaw.exists_abs_integral_planarWedge_le_weakDivNegSobolev`: quantitative planar
  $L^q$–$W^{-1,p}$ div–curl inequality on $L^2 \cap L^q$ fields supported in $K \subseteq \Omega$.
* `ConservationLaw.exists_abs_integral_planarWedge_le_of_memLp_top`: specialization to compactly
  supported $L^\infty$ vector fields across all $1 < p < \infty$.
* `ConservationLaw.exists_abs_integral_planarWedge_le_of_two_le`,
  `ConservationLaw.exists_abs_integral_planarWedge_le_four`: supercritical $q \ge 2$ and
  $(p = 4/3, q = 4)$ specializations requiring no $L^\infty$ bound.
* `ConservationLaw.integral_planarWedge_smul_right_eq_zero`,
  `ConservationLaw.exists_smooth_compactSupport_planarWedge_pos`: collinear-vanishing and
  nondegenerate smooth compactly supported positive-pairing benchmarks.

## References

* Andrew Lorent, Guanying Peng, *Factorization for entropy production of the Eikonal equation
  and regularity*, arXiv:2104.01467 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ConservationLaw

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Convolution Distributions ENNReal
  FourierTransform Gradient InnerProductSpace LineDeriv NNReal Real SchwartzMap
open TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : E2 := EuclideanSpace.single 0 1

private abbrev e1 : E2 := EuclideanSpace.single 1 1

/-! ### Section 1: Planar Wedge Product -/

/-- The alternating planar wedge product $u \wedge v = u_0 v_1 - u_1 v_0$ of two vectors in
$\mathbb{R}^2$. -/
def planarWedge (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Point-free definitional unfolding of `planarWedge`. -/
theorem planarWedge_def :
    planarWedge = fun u v : EuclideanSpace ℝ (Fin 2) ↦ u 0 * v 1 - u 1 * v 0 := by rfl

@[simp, grind =]
theorem planarWedge_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- `planarWedge` vanishes on identical vectors. -/
theorem planarWedge_self (u : EuclideanSpace ℝ (Fin 2)) : planarWedge u u = 0 := by
  rw [planarWedge_apply]; ring

/-- `planarWedge` is alternating (skew-symmetric). -/
theorem planarWedge_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge v u = -planarWedge u v := by
  rw [planarWedge_apply, planarWedge_apply]; ring

/-- Left additivity of `planarWedge`. -/
theorem planarWedge_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (u₁ + u₂) v = planarWedge u₁ v + planarWedge u₂ v := by
  simp only [planarWedge_apply, PiLp.add_apply]; ring

/-- Right additivity of `planarWedge`. -/
theorem planarWedge_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (v₁ + v₂) = planarWedge u v₁ + planarWedge u v₂ := by
  simp only [planarWedge_apply, PiLp.add_apply]; ring

/-- Left real scalar homogeneity of `planarWedge`. -/
theorem planarWedge_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (c • u) v = c * planarWedge u v := by
  simp only [planarWedge_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Right real scalar homogeneity of `planarWedge`. -/
theorem planarWedge_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (c • v) = c * planarWedge u v := by
  simp only [planarWedge_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Left subtraction linearity of `planarWedge`. -/
theorem planarWedge_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge (u₁ - u₂) v = planarWedge u₁ v - planarWedge u₂ v := by
  simp only [planarWedge_apply, PiLp.sub_apply]; ring

/-- Right subtraction linearity of `planarWedge`. -/
theorem planarWedge_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u (v₁ - v₂) = planarWedge u v₁ - planarWedge u v₂ := by
  simp only [planarWedge_apply, PiLp.sub_apply]; ring

/-- Orthogonal-turn inner-product representation $u \wedge v = \langle (-u_1, u_0), v \rangle$. -/
theorem planarWedge_eq_inner_perp (u v : EuclideanSpace ℝ (Fin 2)) :
    planarWedge u v = ⟪!₂[-u 1, u 0], v⟫_ℝ := by
  simp only [planarWedge_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Pointwise Cauchy–Schwarz inequality $|u \wedge v| \le \|u\| \|v\|$ for the planar wedge
product. -/
theorem abs_planarWedge_le_norm_mul_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |planarWedge u v| ≤ ‖u‖ * ‖v‖ := by
  have hnorm : ‖(!₂[-u 1, u 0] : E2)‖ = ‖u‖ := by
    have hsq : ‖(!₂[-u 1, u 0] : E2)‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [planarWedge_eq_inner_perp]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm])

/-! ### Section 2: Negative-Order $W^{-1,p}(\Omega)$ Distributional Divergence Bound & Seminorm -/

/-- `HasWeakDivNegSobolevBound Ω q F M` states that $M \ge 0$ bounds the distributional divergence
of a planar vector field $F$ on $\Omega$ against all smooth compactly supported test functions
$\zeta \in \mathcal{D}(\Omega, \mathbb{R})$ equipped with the $W^{1,q}(\Omega)$ norm
$\|\zeta\|_{L^q(\Omega)} + \|\nabla \zeta\|_{L^q(\Omega)}$. When $p$ and $q$ are Hölder conjugate,
this expresses $\|\mathrm{div}\,F\|_{W^{-1,p}(\Omega)} \le M$. -/
def HasWeakDivNegSobolevBound (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ ζ : 𝓓(Ω, ℝ),
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪F x, ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ| ≤
      M * (lpNorm (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) +
          lpNorm (fun x ↦ ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))

/-- Definitional unfolding of `HasWeakDivNegSobolevBound`. -/
theorem hasWeakDivNegSobolevBound_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (M : ℝ) :
    HasWeakDivNegSobolevBound Ω q F M =
      (0 ≤ M ∧ ∀ ζ : 𝓓(Ω, ℝ),
        |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪F x, ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ| ≤
          M * (lpNorm (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) q
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) +
              lpNorm (fun x ↦ ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x) q
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) := by rfl

@[simp, grind =]
theorem hasWeakDivNegSobolevBound_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {q : ℝ≥0∞}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {M : ℝ} :
    HasWeakDivNegSobolevBound Ω q F M ↔
      0 ≤ M ∧ ∀ ζ : 𝓓(Ω, ℝ),
        |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪F x, ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ| ≤
          M * (lpNorm (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) q
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) +
              lpNorm (fun x ↦ ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x) q
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) := by
  exact Iff.rfl

/-- Extended-nonnegative-real dual seminorm of $\mathrm{div}\,F$ on
$\mathcal{D}(\Omega, \mathbb{R})$ with respect to the $W^{1,q}(\Omega)$ test norm, guarding
$\zeta = 0$ so that the zero field and empty domain evaluate to $0$. -/
def weakDivNegSobolevENorm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (ζ : 𝓓(Ω, ℝ)) (_ : ζ ≠ 0),
    ENNReal.ofReal |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪F x, ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ| /
    ENNReal.ofReal
      (lpNorm (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) +
        lpNorm (fun x ↦ ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))

/-- Definitional unfolding of `weakDivNegSobolevENorm`. -/
theorem weakDivNegSobolevENorm_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    weakDivNegSobolevENorm Ω q F =
      ⨆ (ζ : 𝓓(Ω, ℝ)) (_ : ζ ≠ 0),
        ENNReal.ofReal |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪F x, ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ| /
        ENNReal.ofReal
          (lpNorm (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) q
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) +
            lpNorm (fun x ↦ ∇ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ) x) q
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) := by rfl

/-- Real-valued negative Sobolev divergence seminorm
`(weakDivNegSobolevENorm Ω q F).toReal`. -/
def weakDivNegSobolevNorm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (weakDivNegSobolevENorm Ω q F).toReal

/-- Definitional unfolding of `weakDivNegSobolevNorm`. -/
theorem weakDivNegSobolevNorm_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    weakDivNegSobolevNorm Ω q F = (weakDivNegSobolevENorm Ω q F).toReal := by rfl

@[simp]
theorem weakDivNegSobolevNorm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ weakDivNegSobolevNorm Ω q F :=
  ENNReal.toReal_nonneg

@[simp]
theorem weakDivNegSobolevENorm_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞) :
    weakDivNegSobolevENorm Ω q 0 = 0 := by simp [weakDivNegSobolevENorm]

@[simp]
theorem weakDivNegSobolevNorm_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞) :
    weakDivNegSobolevNorm Ω q 0 = 0 := by simp [weakDivNegSobolevNorm]

@[simp]
theorem weakDivNegSobolevENorm_neg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    weakDivNegSobolevENorm Ω q (-F) = weakDivNegSobolevENorm Ω q F := by
  simp only [weakDivNegSobolevENorm, Pi.neg_apply, inner_neg_left, integral_neg, abs_neg]

@[simp]
theorem weakDivNegSobolevNorm_neg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    weakDivNegSobolevNorm Ω q (-F) = weakDivNegSobolevNorm Ω q F := by
  rw [weakDivNegSobolevNorm, weakDivNegSobolevENorm_neg, ← weakDivNegSobolevNorm]

@[simp]
theorem weakDivNegSobolevENorm_smul (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (c : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    weakDivNegSobolevENorm Ω q (c • F) = ENNReal.ofReal |c| * weakDivNegSobolevENorm Ω q F := by
  rcases eq_or_ne c 0 with rfl | _
  · simp
  · simp only [weakDivNegSobolevENorm, ENNReal.mul_iSup, Pi.smul_apply, real_inner_smul_left,
      integral_const_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg c), mul_div_assoc]

@[simp]
theorem weakDivNegSobolevNorm_smul (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (q : ℝ≥0∞)
    (c : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    weakDivNegSobolevNorm Ω q (c • F) = |c| * weakDivNegSobolevNorm Ω q F := by
  rw [weakDivNegSobolevNorm, weakDivNegSobolevENorm_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), ← weakDivNegSobolevNorm]

private lemma integrableOn_inner_gradient_testFunction {Ω : Opens E2} {F : E2 → E2}
    (hF : LocallyIntegrableOn F (Ω : Set E2) volume) (ζ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x ↦ ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ) (Ω : Set E2) volume := by
  have hF_int : IntegrableOn F (tsupport (ζ : E2 → ℝ)) volume :=
    hF.integrableOn_compact_subset ζ.tsupport_subset ζ.hasCompactSupport
  have hgrad_cont : Continuous (∇ (ζ : E2 → ℝ)) :=
    (ζ.contDiff.of_le (by simp)).continuous_gradient one_ne_zero
  obtain ⟨B, hB⟩ := ζ.hasCompactSupport.gradient.exists_bound_of_continuous hgrad_cont
  have h_on_supp : IntegrableOn (fun x ↦ ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ)
      (tsupport (ζ : E2 → ℝ)) volume := by
    refine (hF_int.norm.mul_const B).mono'
      (hF_int.aestronglyMeasurable.inner hgrad_cont.aestronglyMeasurable.restrict) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
  rw [← integrable_indicator_iff (isClosed_tsupport (ζ : E2 → ℝ)).measurableSet] at h_on_supp
  refine h_on_supp.integrableOn.congr_fun (fun x _ ↦ ?_) Ω.isOpen.measurableSet
  by_cases hx : x ∈ tsupport (ζ : E2 → ℝ)
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, gradient_of_notMem_tsupport hx, inner_zero_right]

/-- Subadditivity of `weakDivNegSobolevENorm` for locally integrable vector fields on `Ω`. -/
theorem weakDivNegSobolevENorm_add_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {q : ℝ≥0∞}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF₁ : LocallyIntegrableOn F₁ (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume)
    (hF₂ : LocallyIntegrableOn F₂ (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume) :
    weakDivNegSobolevENorm Ω q (F₁ + F₂) ≤
      weakDivNegSobolevENorm Ω q F₁ + weakDivNegSobolevENorm Ω q F₂ := by
  rw [weakDivNegSobolevENorm]
  refine iSup₂_le fun ζ hζ ↦ ?_
  have heq : ∫ x in (Ω : Set E2), ⟪(F₁ + F₂) x, ∇ (ζ : E2 → ℝ) x⟫_ℝ =
      (∫ x in (Ω : Set E2), ⟪F₁ x, ∇ (ζ : E2 → ℝ) x⟫_ℝ) +
        ∫ x in (Ω : Set E2), ⟪F₂ x, ∇ (ζ : E2 → ℝ) x⟫_ℝ := by
    rw [← integral_add (integrableOn_inner_gradient_testFunction hF₁ ζ)
      (integrableOn_inner_gradient_testFunction hF₂ ζ)]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ inner_add_left _ _ _
  set D := ENNReal.ofReal
    (lpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) +
      lpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2)))
  calc ENNReal.ofReal |∫ x in (Ω : Set E2), ⟪(F₁ + F₂) x, ∇ (ζ : E2 → ℝ) x⟫_ℝ| / D
      ≤ (ENNReal.ofReal |∫ x in (Ω : Set E2), ⟪F₁ x, ∇ (ζ : E2 → ℝ) x⟫_ℝ| +
          ENNReal.ofReal |∫ x in (Ω : Set E2), ⟪F₂ x, ∇ (ζ : E2 → ℝ) x⟫_ℝ|) / D := by
        gcongr
        rw [heq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |∫ x in (Ω : Set E2), ⟪F₁ x, ∇ (ζ : E2 → ℝ) x⟫_ℝ| / D +
          ENNReal.ofReal |∫ x in (Ω : Set E2), ⟪F₂ x, ∇ (ζ : E2 → ℝ) x⟫_ℝ| / D :=
        ENNReal.add_div
    _ ≤ weakDivNegSobolevENorm Ω q F₁ + weakDivNegSobolevENorm Ω q F₂ :=
        add_le_add (le_iSup₂_of_le ζ hζ le_rfl) (le_iSup₂_of_le ζ hζ le_rfl)

/-- Subadditivity of `weakDivNegSobolevNorm` for locally integrable vector fields with finite
negative Sobolev divergence seminorm. -/
theorem weakDivNegSobolevNorm_add_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {q : ℝ≥0∞}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF₁ : LocallyIntegrableOn F₁ (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume)
    (hF₂ : LocallyIntegrableOn F₂ (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume)
    (h₁ : weakDivNegSobolevENorm Ω q F₁ ≠ ⊤) (h₂ : weakDivNegSobolevENorm Ω q F₂ ≠ ⊤) :
    weakDivNegSobolevNorm Ω q (F₁ + F₂) ≤
      weakDivNegSobolevNorm Ω q F₁ + weakDivNegSobolevNorm Ω q F₂ := by
  rw [weakDivNegSobolevNorm, weakDivNegSobolevNorm, weakDivNegSobolevNorm,
    ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
    (weakDivNegSobolevENorm_add_le hF₁ hF₂)

private lemma lpNorm_testFunction_pos_of_ne_zero {Ω : Opens E2} {q : ℝ≥0∞} (hq0 : q ≠ 0)
    {ζ : 𝓓(Ω, ℝ)} (hζ : ζ ≠ 0) :
    0 < lpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) := by
  have hmem : MemLp (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) :=
    ζ.continuous.memLp_of_hasCompactSupport ζ.hasCompactSupport
  refine lpNorm_nonneg.lt_of_ne' fun h0 ↦ hζ ?_
  have hae := (lpNorm_eq_zero hmem hq0).mp h0
  ext x
  by_cases hxΩ : x ∈ (Ω : Set E2)
  · by_contra hne
    have hopen : IsOpen ((Ω : Set E2) ∩ {y : E2 | ζ y ≠ 0}) :=
      Ω.isOpen.inter (isOpen_ne_fun ζ.continuous continuous_const)
    have hpos : 0 < volume ((Ω : Set E2) ∩ {y : E2 | ζ y ≠ 0}) :=
      hopen.measure_pos volume ⟨x, hxΩ, hne⟩
    have hr : (volume.restrict (Ω : Set E2)) {y : E2 | ζ y ≠ 0} = 0 :=
      measure_mono_null (fun y hy ↦ hy) (ae_iff.mp hae)
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet, inter_comm] at hr
    exact hpos.ne' hr
  · exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (ζ.tsupport_subset hm)

/-- Equivalence between `HasWeakDivNegSobolevBound Ω q F M` and the extended seminorm bound
`weakDivNegSobolevENorm Ω q F ≤ ENNReal.ofReal M` whenever `1 ≤ q`. -/
theorem hasWeakDivNegSobolevBound_iff_weakDivNegSobolevENorm_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {M : ℝ} :
    HasWeakDivNegSobolevBound Ω q F M ↔
      0 ≤ M ∧ weakDivNegSobolevENorm Ω q F ≤ ENNReal.ofReal M := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  refine ⟨fun ⟨hM, hbound⟩ ↦ ⟨hM, iSup₂_le fun ζ hζ ↦ ?_⟩, fun ⟨hM, hle⟩ ↦ ⟨hM, fun ζ ↦ ?_⟩⟩
  · set D := lpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) +
      lpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2))
    have hD_pos : 0 < D := add_pos_of_pos_of_nonneg
      (lpNorm_testFunction_pos_of_ne_zero hq0 hζ) lpNorm_nonneg
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hD_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (hbound ζ)
  · rcases eq_or_ne ζ 0 with rfl | hζ
    · have h0 : (∇ ((0 : 𝓓(Ω, ℝ)) : E2 → ℝ)) = 0 := by ext x i; simp [gradient]
      rw [h0]; simp
    · set D := lpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) +
        lpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2))
      have hD_pos : 0 < D := add_pos_of_pos_of_nonneg
        (lpNorm_testFunction_pos_of_ne_zero hq0 hζ) lpNorm_nonneg
      have hζ_le : ENNReal.ofReal |∫ x in (Ω : Set E2), ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ| /
          ENNReal.ofReal D ≤ ENNReal.ofReal M := by
        rw [weakDivNegSobolevENorm] at hle
        exact (le_iSup₂_of_le ζ hζ le_rfl).trans hle
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hD_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hM] at hζ_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hD_pos.le)).mp hζ_le

/-- Every vector field $F \in L^p(\Omega; \mathbb{R}^2)$ satisfies a $W^{-1,p}(\Omega)$
distributional divergence bound with constant $\|F\|_{L^p(\Omega)}$. -/
theorem hasWeakDivNegSobolevBound_of_memLp {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : MemLp F p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    HasWeakDivNegSobolevBound Ω q F
      (lpNorm F p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) := by
  have : p.HolderConjugate q := hpq
  refine ⟨lpNorm_nonneg, fun ζ ↦ ?_⟩
  set μΩ := volume.restrict (Ω : Set E2)
  have hgrad : MemLp (fun x ↦ ∇ (ζ : E2 → ℝ) x) q μΩ :=
    ζ.hasCompactSupport.memLp_gradient (ζ.contDiff.of_le (by simp))
  have hholder := TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (H := E2) (μ := μΩ)
    (p := p) (q := q) (u := F) (v := fun x ↦ ∇ (ζ : E2 → ℝ) x)
  rw [Real.eNorm_eq_ofReal_abs, ← ofReal_lpNorm hF, ← ofReal_lpNorm hgrad,
    ← ENNReal.ofReal_mul lpNorm_nonneg] at hholder
  exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg lpNorm_nonneg lpNorm_nonneg)).mp hholder).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lpNorm_nonneg) lpNorm_nonneg)

/-! ### Section 3: Real Planar Riesz Transforms & Smooth Curl-Free Potentials -/

private lemma rieszSymbol_neg_right (v ξ : E2) :
    rieszSymbol v (-ξ) = -rieszSymbol v ξ := by
  simp only [rieszSymbol_apply, inner_neg_left, norm_neg, neg_div, Complex.ofReal_neg, mul_neg]

private lemma star_fourier_ofReal_schwartz (φ : 𝓢(E2, ℝ)) (ξ : E2) :
    star (𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ) =
      𝓕 (φ.postcompCLM Complex.ofRealCLM) (-ξ) := by
  set Φ : 𝓢(E2, ℂ) := φ.postcompCLM Complex.ofRealCLM
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, Complex.star_def,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Φ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Circle.smul_def,
    smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal, Complex.conj_I, inner_neg_right, mul_neg, neg_mul, neg_neg,
    Complex.ofReal_neg]

private lemma im_inner_rieszTransform_ofReal_schwartz (v : E2) (φ ψ : 𝓢(E2, ℝ)) :
    (inner ℂ (rieszTransform ℂ v ((φ.postcompCLM Complex.ofRealCLM).toLp 2))
      ((ψ.postcompCLM Complex.ofRealCLM).toLp 2)).im = 0 := by
  set Φ : 𝓢(E2, ℂ) := φ.postcompCLM Complex.ofRealCLM
  set Ψ : 𝓢(E2, ℂ) := ψ.postcompCLM Complex.ofRealCLM
  rw [← Lp.inner_fourier_eq, fourier_rieszTransform, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.toLp_fourier_eq, L2.inner_def]
  have hcongr : ∫ ξ : E2, inner ℂ
      ((rieszSymbolLp v • (𝓕 Φ).toLp 2 : Lp ℂ 2 (volume : Measure E2)) ξ)
      (((𝓕 Ψ).toLp 2 : Lp ℂ 2 (volume : Measure E2)) ξ) =
      ∫ ξ : E2, star (rieszSymbol v ξ * 𝓕 Φ ξ) * 𝓕 Ψ ξ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszSymbolLp v) ((𝓕 Φ).toLp 2),
      coeFn_rieszSymbolLp v, (𝓕 Φ).coeFn_toLp (p := 2) two_ne_zero,
      (𝓕 Ψ).coeFn_toLp (p := 2) two_ne_zero] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul, RCLike.inner_apply, Complex.star_def,
      mul_comm]
  rw [hcongr]
  set H : E2 → ℂ := fun ξ ↦ star (rieszSymbol v ξ * 𝓕 Φ ξ) * 𝓕 Ψ ξ
  have hH_symm : ∀ ξ : E2, star (H ξ) = H (-ξ) := fun ξ ↦ by
    dsimp only [H]
    rw [star_mul', star_star, star_mul', star_rieszSymbol v (-ξ), rieszSymbol_neg_right, neg_neg,
      star_fourier_ofReal_schwartz φ (-ξ), neg_neg, star_fourier_ofReal_schwartz ψ ξ]
  have hconj : star (∫ ξ : E2, H ξ) = ∫ ξ : E2, H ξ := by
    rw [Complex.star_def, ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self H volume]
    exact integral_congr_ae (.of_forall fun ξ ↦ hH_symm ξ)
  exact Complex.conj_eq_iff_im.mp hconj

private lemma postcomp_ofRealCLM_toLp_eq (φ : 𝓢(E2, ℝ)) :
    (φ.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure E2) =
      Complex.ofRealCLM.compLp (φ.toLp 2 (volume : Measure E2)) := by
  apply Lp.ext
  filter_upwards [(φ.postcompCLM Complex.ofRealCLM).coeFn_toLp (p := 2) two_ne_zero volume,
    Complex.ofRealCLM.coeFn_compLp (φ.toLp 2 volume),
    φ.coeFn_toLp (p := 2) two_ne_zero volume] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

private lemma im_inner_rieszTransform_ofRealLp (v : E2)
    (f g : Lp ℝ 2 (volume : Measure E2)) :
    (inner ℂ (rieszTransform ℂ v (Complex.ofRealCLM.compLp f))
      (Complex.ofRealCLM.compLp g)).im = 0 := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E2)) :=
    SchwartzMap.denseRange_toLpCLM (E := E2) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
  refine hd.induction_on f ?_ fun φ ↦ hd.induction_on g ?_ fun ψ ↦ ?_
  · exact isClosed_eq
      (Complex.continuous_im.comp (((rieszTransform ℂ v).continuous.comp
        (Complex.ofRealCLM.compLpL 2 volume).continuous).inner continuous_const))
      continuous_const
  · exact isClosed_eq
      (Complex.continuous_im.comp (continuous_const.inner
        (Complex.ofRealCLM.compLpL 2 volume).continuous))
      continuous_const
  · simpa only [SchwartzMap.toLpCLM_apply, ← postcomp_ofRealCLM_toLp_eq] using
      im_inner_rieszTransform_ofReal_schwartz v φ ψ

private def realRieszTransform (v : E2) :
    Lp ℝ 2 (volume : Measure E2) →L[ℝ] Lp ℝ 2 (volume : Measure E2) :=
  Complex.reCLM.compLpL 2 volume ∘L
    (rieszTransform (E := E2) ℂ v).restrictScalars ℝ ∘L
    Complex.ofRealCLM.compLpL 2 volume

private lemma inner_ofRealCLM_compLp_eq (a b : Lp ℝ 2 (volume : Measure E2)) :
    inner ℂ (Complex.ofRealCLM.compLp a) (Complex.ofRealCLM.compLp b) =
      ((⟪a, b⟫_ℝ : ℝ) : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have hint : Integrable (fun x : E2 ↦ ⟪a x, b x⟫_ℝ) volume := L2.integrable_inner a b
  change _ = Complex.ofRealCLM (∫ x : E2, ⟪a x, b x⟫_ℝ)
  rw [← Complex.ofRealCLM.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp a, Complex.ofRealCLM.coeFn_compLp b]
    with x ha hb
  simp [ha, hb, RCLike.inner_apply]

private lemma ofRealCLM_compLp_realRieszTransform (v : E2) (f : Lp ℝ 2 (volume : Measure E2)) :
    Complex.ofRealCLM.compLp (realRieszTransform v f) =
      rieszTransform ℂ v (Complex.ofRealCLM.compLp f) := by
  set u : Lp ℂ 2 (volume : Measure E2) := rieszTransform ℂ v (Complex.ofRealCLM.compLp f)
  set uIm : Lp ℝ 2 (volume : Measure E2) := Complex.imCLM.compLp u
  have hdecomp : u = Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) +
      Complex.I • Complex.ofRealCLM.compLp uIm := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u))
        (Complex.I • Complex.ofRealCLM.compLp uIm),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp uIm),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u), Complex.reCLM.coeFn_compLp u,
      Complex.ofRealCLM.coeFn_compLp uIm, Complex.imCLM.coeFn_compLp u]
      with x hadd hsmul h1 h2 h3 h4
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h1, h2, h3, h4]
    simp [Complex.ext_iff]
  have huIm : uIm = 0 := by
    have h0 := im_inner_rieszTransform_ofRealLp v f uIm
    change (inner ℂ u (Complex.ofRealCLM.compLp uIm)).im = 0 at h0
    rw [hdecomp, inner_add_left, inner_smul_left, inner_ofRealCLM_compLp_eq,
      inner_ofRealCLM_compLp_eq] at h0
    have hsq : ‖uIm‖ ^ 2 = 0 := by
      simpa [Complex.conj_I, real_inner_self_eq_norm_sq, ← Complex.ofReal_pow] using h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hzero : Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure E2)) = 0 :=
    (Complex.ofRealCLM.compLpL 2 (volume : Measure E2)).map_zero
  have hId : Complex.reCLM.compLp (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u)) =
      Complex.reCLM.compLp u := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp
        (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u)),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u)] with x h1 h2
    rw [h1, h2]; simp
  change Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) = u
  rw [hdecomp, huIm, hzero, smul_zero, add_zero, hId]

private lemma ofRealCLM_compLp_injective :
    Function.Injective (Complex.ofRealCLM.compLp (p := 2) (μ := (volume : Measure E2))) := by
  intro a b hab
  have hre := congrArg (Complex.reCLM.compLp (p := 2) (μ := (volume : Measure E2))) hab
  have hid : ∀ f : Lp ℝ 2 (volume : Measure E2),
      Complex.reCLM.compLp (Complex.ofRealCLM.compLp f) = f := fun f ↦ by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
    rw [h1, h2]; simp
  rwa [hid, hid] at hre

private lemma inner_realRieszTransform_left (v : E2) (f g : Lp ℝ 2 (volume : Measure E2)) :
    ⟪realRieszTransform v f, g⟫_ℝ = -⟪f, realRieszTransform v g⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← inner_ofRealCLM_compLp_eq, ← inner_ofRealCLM_compLp_eq,
    ofRealCLM_compLp_realRieszTransform, ofRealCLM_compLp_realRieszTransform,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_rieszTransform, neg_apply, inner_neg_right]

private lemma realRieszTransform_comm (v w : E2) (f : Lp ℝ 2 (volume : Measure E2)) :
    realRieszTransform v (realRieszTransform w f) =
      realRieszTransform w (realRieszTransform v f) := by
  apply ofRealCLM_compLp_injective
  rw [ofRealCLM_compLp_realRieszTransform, ofRealCLM_compLp_realRieszTransform,
    ofRealCLM_compLp_realRieszTransform, ofRealCLM_compLp_realRieszTransform,
    rieszTransform_rieszTransform_apply, rieszTransform_rieszTransform_apply]
  have hsym : hessianSymbolLp v w = hessianSymbolLp w v := by
    apply Lp.ext
    filter_upwards [coeFn_hessianSymbolLp v w, coeFn_hessianSymbolLp w v] with ξ h1 h2
    rw [h1, h2, hessianSymbol_apply, hessianSymbol_apply, mul_comm ⟪ξ, v⟫_ℝ]
  rw [hsym]

private lemma realRieszTransform_e0_sq_add_e1_sq (f : Lp ℝ 2 (volume : Measure E2)) :
    realRieszTransform e0 (realRieszTransform e0 f) +
      realRieszTransform e1 (realRieszTransform e1 f) = -f := by
  apply ofRealCLM_compLp_injective
  change (Complex.ofRealCLM.compLpL 2 (volume : Measure E2))
      (realRieszTransform e0 (realRieszTransform e0 f) +
        realRieszTransform e1 (realRieszTransform e1 f)) =
    (Complex.ofRealCLM.compLpL 2 (volume : Measure E2)) (-f)
  rw [map_add, map_neg]
  change Complex.ofRealCLM.compLp _ + Complex.ofRealCLM.compLp _ = -Complex.ofRealCLM.compLp f
  rw [ofRealCLM_compLp_realRieszTransform, ofRealCLM_compLp_realRieszTransform,
    ofRealCLM_compLp_realRieszTransform, ofRealCLM_compLp_realRieszTransform]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsum := congrArg (fun T ↦ T (Complex.ofRealCLM.compLp f))
    (sum_rieszTransform_compL_rieszTransform (F := ℂ) b)
  simpa [Fin.sum_univ_two, b, e0, e1] using hsum

private lemma divCurl_realRiesz_inner_identity (E₀ E₁ B₀ B₁ : Lp ℝ 2 (volume : Measure E2)) :
    ⟪E₀, B₁⟫_ℝ - ⟪E₁, B₀⟫_ℝ =
      ⟪realRieszTransform e0 E₀ + realRieszTransform e1 E₁,
        realRieszTransform e0 B₁ - realRieszTransform e1 B₀⟫_ℝ +
      ⟪realRieszTransform e1 E₀ - realRieszTransform e0 E₁,
        realRieszTransform e0 B₀ + realRieszTransform e1 B₁⟫_ℝ := by
  have hsq : ∀ u w : Lp ℝ 2 (volume : Measure E2),
      ⟪u, w⟫_ℝ = ⟪realRieszTransform e0 u, realRieszTransform e0 w⟫_ℝ +
        ⟪realRieszTransform e1 u, realRieszTransform e1 w⟫_ℝ := fun u w ↦ by
    have heq : u = -(realRieszTransform e0 (realRieszTransform e0 u) +
        realRieszTransform e1 (realRieszTransform e1 u)) := by
      rw [realRieszTransform_e0_sq_add_e1_sq u, neg_neg]
    conv_lhs => rw [heq]
    rw [inner_neg_left, inner_add_left,
      inner_realRieszTransform_left e0 (realRieszTransform e0 u) w,
      inner_realRieszTransform_left e1 (realRieszTransform e1 u) w]
    ring
  have hcross1 : ⟪realRieszTransform e0 E₀, realRieszTransform e1 B₀⟫_ℝ =
      ⟪realRieszTransform e1 E₀, realRieszTransform e0 B₀⟫_ℝ := by
    rw [inner_realRieszTransform_left, realRieszTransform_comm e0 e1,
      ← inner_realRieszTransform_left]
  have hcross2 : ⟪realRieszTransform e1 E₁, realRieszTransform e0 B₁⟫_ℝ =
      ⟪realRieszTransform e0 E₁, realRieszTransform e1 B₁⟫_ℝ := by
    rw [inner_realRieszTransform_left, realRieszTransform_comm e1 e0,
      ← inner_realRieszTransform_left]
  have hexp1 : ⟪realRieszTransform e0 E₀ + realRieszTransform e1 E₁,
      realRieszTransform e0 B₁ - realRieszTransform e1 B₀⟫_ℝ =
      ⟪realRieszTransform e0 E₀, realRieszTransform e0 B₁⟫_ℝ -
        ⟪realRieszTransform e0 E₀, realRieszTransform e1 B₀⟫_ℝ +
        ⟪realRieszTransform e1 E₁, realRieszTransform e0 B₁⟫_ℝ -
        ⟪realRieszTransform e1 E₁, realRieszTransform e1 B₀⟫_ℝ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right]; ring
  have hexp2 : ⟪realRieszTransform e1 E₀ - realRieszTransform e0 E₁,
      realRieszTransform e0 B₀ + realRieszTransform e1 B₁⟫_ℝ =
      ⟪realRieszTransform e1 E₀, realRieszTransform e0 B₀⟫_ℝ +
        ⟪realRieszTransform e1 E₀, realRieszTransform e1 B₁⟫_ℝ -
        ⟪realRieszTransform e0 E₁, realRieszTransform e0 B₀⟫_ℝ -
        ⟪realRieszTransform e0 E₁, realRieszTransform e1 B₁⟫_ℝ := by
    rw [inner_sub_left, inner_add_right, inner_add_right]; ring
  linear_combination hsq E₀ B₁ - hsq E₁ B₀ - hexp1 - hexp2 + hcross1 - hcross2

private lemma exists_eLpNorm_realRieszTransform_le {r : ℝ≥0∞} (hr : 1 < r) (hr_top : r ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (v : E2) (f : Lp ℝ 2 (volume : Measure E2)),
      eLpNorm (realRieszTransform v f) r volume ≤ C * ‖v‖₊ * eLpNorm f r volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszTransform_le (E := E2) (F := ℂ) hr hr_top
  refine ⟨C, fun v f ↦ ?_⟩
  have h1 : eLpNorm (realRieszTransform v f) r volume =
      eLpNorm (rieszTransform ℂ v (Complex.ofRealCLM.compLp f)) r volume := by
    rw [← ofRealCLM_compLp_realRieszTransform]
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (realRieszTransform v f)] with x hx
    simp [hx]
  have h2 : eLpNorm (Complex.ofRealCLM.compLp f) r volume = eLpNorm f r volume := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    simp [hx]
  rw [h1, ← h2]
  exact hC v (Complex.ofRealCLM.compLp f)

private lemma integral_realRieszTransform_curl_eq (f : Lp ℝ 2 (volume : Measure E2))
    {θ : E2 → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) :
    ∫ x : E2, realRieszTransform e0 f x * fderiv ℝ θ x e1 =
      ∫ x : E2, realRieszTransform e1 f x * fderiv ℝ θ x e0 := by
  set θS : 𝓢(E2, ℝ) := hθc.toSchwartzMap hθ
  set Θ : 𝓢(E2, ℂ) := θS.postcompCLM Complex.ofRealCLM
  set F : Lp ℂ 2 (volume : Measure E2) := Complex.ofRealCLM.compLp f
  have hval : ∀ w v : E2,
      ((∫ x : E2, realRieszTransform w f x * fderiv ℝ θ x v : ℝ) : ℂ) =
        ∫ ξ : E2, ((-2 * π * (⟪ξ, w⟫_ℝ * ⟪ξ, v⟫_ℝ / ‖ξ‖) : ℝ) : ℂ) *
          inner ℂ ((𝓕 F : Lp ℂ 2 (volume : Measure E2)) ξ) (𝓕 Θ ξ) := fun w v ↦ by
    have hdΘ : ((∂_{v} Θ : 𝓢(E2, ℂ)) : E2 → ℂ) = fun x ↦ ((fderiv ℝ θ x v : ℝ) : ℂ) := by
      ext x
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp x
        ((hθ.differentiable (by simp) x).hasFDerivAt)).fderiv
      have h1 : fderiv ℝ (Θ : E2 → ℂ) x v = ((fderiv ℝ θ x v : ℝ) : ℂ) := by
        change fderiv ℝ (⇑Complex.ofRealCLM ∘ θ) x v = _
        simpa using congrArg (fun L : E2 →L[ℝ] ℂ ↦ L v) hd
      rwa [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hL2 : ((∫ x : E2, realRieszTransform w f x * fderiv ℝ θ x v : ℝ) : ℂ) =
        inner ℂ (rieszTransform ℂ w F) ((∂_{v} Θ).toLp 2 (volume : Measure E2)) := by
      have hd_mem : MemLp (fun x : E2 ↦ fderiv ℝ θ x v) 2 volume :=
        (((hθ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          ((hθc.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ ↦ L v) (by simp)))
      have hd_eq : (∂_{v} Θ).toLp 2 (volume : Measure E2) =
          Complex.ofRealCLM.compLp (hd_mem.toLp _) := by
        apply Lp.ext
        filter_upwards [(∂_{v} Θ).coeFn_toLp (p := 2) two_ne_zero volume,
          Complex.ofRealCLM.coeFn_compLp (hd_mem.toLp _), hd_mem.coeFn_toLp] with x h1 h2 h3
        rw [h1, hdΘ, h2, Complex.ofRealCLM_apply, h3]
      rw [hd_eq, ← ofRealCLM_compLp_realRieszTransform, inner_ofRealCLM_compLp_eq, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hd_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hL2, ← Lp.inner_fourier_eq, fourier_rieszTransform, SchwartzMap.toLp_fourier_eq,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszSymbolLp w) (𝓕 F),
      coeFn_rieszSymbolLp w, (𝓕 (∂_{v} Θ)).coeFn_toLp (p := 2) two_ne_zero volume] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, SchwartzMap.fourier_lineDerivOp_apply,
      inner_smul_left, inner_smul_right, ← Complex.star_def, star_rieszSymbol, rieszSymbol_apply]
    simp only [← mul_assoc]
    congr 1
    have hI : -(-Complex.I) * (2 * (π : ℂ) * Complex.I) = -2 * (π : ℂ) := by
      linear_combination 2 * (π : ℂ) * Complex.I_sq
    push_cast
    rw [div_eq_mul_inv]
    linear_combination (⟪ξ, w⟫_ℝ : ℂ) * (‖ξ‖ : ℂ)⁻¹ * (⟪ξ, v⟫_ℝ : ℂ) * hI
  apply Complex.ofReal_injective
  rw [hval e0 e1, hval e1 e0]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [mul_comm ⟪ξ, e0⟫_ℝ ⟪ξ, e1⟫_ℝ]

private lemma fderiv_mollify_curl_eq (f : Lp ℝ 2 (volume : Measure E2))
    (β : ContDiffBump (0 : E2)) (x₀ : E2) :
    fderiv ℝ (β.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] realRieszTransform e0 f)
        x₀ e1 =
      fderiv ℝ (β.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] realRieszTransform e1 f)
        x₀ e0 := by
  set ρ : E2 → ℝ := β.normed volume
  have hρ_cpt : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ := β.contDiff_normed
  have hfderiv : ∀ (g : Lp ℝ 2 (volume : Measure E2)) (v : E2),
      fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ v =
        ∫ t : E2, g t * fderiv ℝ ρ (x₀ - t) v := fun g v ↦ by
    have hg_loc : LocallyIntegrable g volume := (Lp.memLp g).locallyIntegrable one_le_two
    simp +singlePass only [← convolution_flip]
    have hd := (hρ_cpt.hasFDerivAt_convolution_right (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
      hg_loc (hρ_smooth.of_le (by simp)) x₀).fderiv
    rw [hd, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hg_loc
      (hρ_cpt.fderiv ℝ) ((hρ_smooth.of_le (by simp)).continuous_fderiv one_ne_zero),
      convolution_def]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  set θ : E2 → ℝ := fun t ↦ ρ (x₀ - t)
  have hθ_smooth : ContDiff ℝ (⊤ : ℕ∞) θ := hρ_smooth.comp (contDiff_const.sub contDiff_id)
  have hθ_cpt : HasCompactSupport θ := hρ_cpt.comp_homeomorph (Homeomorph.subLeft x₀)
  have hθ_fderiv : ∀ (t v : E2), fderiv ℝ θ t v = -fderiv ℝ ρ (x₀ - t) v := fun t v ↦ by
    have hd1 : HasFDerivAt (fun s : E2 ↦ x₀ - s) (-ContinuousLinearMap.id ℝ E2) t := by
      simpa using (hasFDerivAt_const x₀ t).fun_sub (hasFDerivAt_id t)
    have hd : HasFDerivAt θ ((fderiv ℝ ρ (x₀ - t)).comp (-ContinuousLinearMap.id ℝ E2)) t :=
      ((hρ_smooth.differentiable (by simp) (x₀ - t)).hasFDerivAt).comp t hd1
    simpa using congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) hd.fderiv
  have hneg : ∀ (g : Lp ℝ 2 (volume : Measure E2)) (v : E2),
      ∫ t : E2, g t * fderiv ℝ ρ (x₀ - t) v = -(∫ t : E2, g t * fderiv ℝ θ t v) := fun g v ↦ by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [hθ_fderiv t v]; ring
  rw [hfderiv, hfderiv, hneg, hneg, integral_realRieszTransform_curl_eq f hθ_smooth hθ_cpt]

private lemma exists_smooth_potential_of_curl_eq {G₀ G₁ : E2 → ℝ}
    (hG₀ : ContDiff ℝ (⊤ : ℕ∞) G₀) (hG₁ : ContDiff ℝ (⊤ : ℕ∞) G₁)
    (hcurl : ∀ y : E2, fderiv ℝ G₀ y e1 = fderiv ℝ G₁ y e0) :
    ∃ Ψ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ ∀ x : E2, ∇ Ψ x = G₀ x • e0 + G₁ x • e1 := by
  let G : E2 → E2 := fun y ↦ G₀ y • e0 + G₁ y • e1
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := (hG₀.smul contDiff_const).add (hG₁.smul contDiff_const)
  have he00 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_right]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_right]
  have he11 : ⟪e1, e1⟫_ℝ = 1 := by simp [e1]
  have hG_symm : ∀ y u v : E2, ⟪fderiv ℝ G y u, v⟫_ℝ = ⟪u, fderiv ℝ G y v⟫_ℝ := by
    intro y u v
    have hd₀ := (hG₀.differentiable (by simp) y).hasFDerivAt
    have hd₁ := (hG₁.differentiable (by simp) y).hasFDerivAt
    have hdecomp : ∀ w : E2, w = w 0 • e0 + w 1 • e1 := fun w ↦ by
      ext i; fin_cases i <;> simp [e0, e1]
    have hfG : ∀ w : E2, fderiv ℝ G y w =
        (w 0 * fderiv ℝ G₀ y e0 + w 1 * fderiv ℝ G₀ y e1) • e0 +
          (w 0 * fderiv ℝ G₁ y e0 + w 1 * fderiv ℝ G₁ y e1) • e1 := fun w ↦ by
      have hdG : HasFDerivAt G ((fderiv ℝ G₀ y).smulRight e0 + (fderiv ℝ G₁ y).smulRight e1) y :=
        (hd₀.smul_const e0).add (hd₁.smul_const e1)
      have hw : fderiv ℝ G y w = fderiv ℝ G₀ y w • e0 + fderiv ℝ G₁ y w • e1 := by
        simpa using congrArg (fun L : E2 →L[ℝ] E2 ↦ L w) hdG.fderiv
      rw [hw]; conv_lhs => rw [hdecomp w]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hfG u, hfG v]
    conv_lhs => rw [hdecomp v]
    conv_rhs => rw [hdecomp u]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he00, he01, he10, he11, mul_one, mul_zero, add_zero, zero_add]
    rw [hcurl y]; ring
  let F : E2 → ℝ → ℝ := fun x t ↦ ⟪x, G (t • x)⟫_ℝ
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F.uncurry := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun p : E2 × ℝ ↦ ⟪p.1, G (p.2 • p.1)⟫_ℝ)
    exact contDiff_fst.inner ℝ (hG.comp (contDiff_snd.smul contDiff_fst))
  let Ψ : E2 → ℝ := fun x ↦ ∫ t in Ioc (0 : ℝ) 1, F x t
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    hF_smooth.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by simp)
  refine ⟨Ψ, hΨ_smooth, fun x₀ ↦ ?_⟩
  have hpt_clm : ∀ t : ℝ, fderiv ℝ (fun x ↦ F x t) x₀ =
      InnerProductSpace.toDual ℝ E2 (G (t • x₀) + t • fderiv ℝ G (t • x₀) x₀) := fun t ↦ by
    ext v
    have hd_scale : HasFDerivAt (fun x : E2 ↦ t • x) (t • ContinuousLinearMap.id ℝ E2) x₀ :=
      (hasFDerivAt_id x₀).fun_const_smul t
    have hd_G : HasFDerivAt (fun x : E2 ↦ G (t • x))
        ((fderiv ℝ G (t • x₀)).comp (t • ContinuousLinearMap.id ℝ E2)) x₀ :=
      ((hG.differentiable (by simp) (t • x₀)).hasFDerivAt).comp x₀ hd_scale
    have hd_F : HasFDerivAt (fun x : E2 ↦ F x t) _ x₀ := (hasFDerivAt_id x₀).inner ℝ hd_G
    rw [hd_F.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, smul_apply, fderivInnerCLM_apply, id_eq, map_smul,
      real_inner_smul_right, InnerProductSpace.toDual_apply_apply, inner_add_left,
      real_inner_smul_left]
    rw [real_inner_comm v (G (t • x₀)), ← hG_symm (t • x₀) x₀ v]; ring
  have hcont_fd : Continuous fun t : ℝ ↦ fderiv ℝ (fun x ↦ F x t) x₀ := by
    simp_rw [hpt_clm]
    have hcG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
    fun_prop
  have hint_fd : IntegrableOn (fun t : ℝ ↦ fderiv ℝ (fun x ↦ F x t) x₀) (Ioc 0 1) volume :=
    (hcont_fd.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hΨ_fderiv : HasFDerivAt Ψ (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ (fun x ↦ F x t) x₀) x₀ :=
    hasFDerivAt_integral_of_contDiffOn (u := univ) Filter.univ_mem isCompact_Icc (by simp)
      Ioc_subset_Icc_self (hF_smooth.of_le (by simp)).contDiffOn
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hΨ_fderiv.congr_fderiv ?_
  ext v
  have happly : (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ (fun x ↦ F x t) x₀) v =
      ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ (fun x ↦ F x t) x₀ v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_fd).symm
  rw [happly, InnerProductSpace.toDual_apply_apply]
  have hpt : ∀ t : ℝ, fderiv ℝ (fun x ↦ F x t) x₀ v =
      ⟪G (t • x₀), v⟫_ℝ + t * ⟪fderiv ℝ G (t • x₀) x₀, v⟫_ℝ := fun t ↦ by
    rw [hpt_clm t, InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  simp_rw [hpt, ← intervalIntegral.integral_of_le zero_le_one]
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s * ⟪G (s • x₀), v⟫_ℝ)
        (⟪G (t • x₀), v⟫_ℝ + t * ⟪fderiv ℝ G (t • x₀) x₀, v⟫_ℝ) t := by
    intro t _
    have hd_ray : HasDerivAt (fun s : ℝ ↦ s • x₀) x₀ t := by
      simpa using (hasDerivAt_id t).smul_const x₀
    have hd_Gt : HasDerivAt (fun s : ℝ ↦ G (s • x₀)) (fderiv ℝ G (t • x₀) x₀) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ s • x₀) t
        ((hG.differentiable (by simp) (t • x₀)).hasFDerivAt) hd_ray
    have hd_in : HasDerivAt (fun s : ℝ ↦ ⟪G (s • x₀), v⟫_ℝ) ⟪fderiv ℝ G (t • x₀) x₀, v⟫_ℝ t := by
      simpa using hd_Gt.inner ℝ (hasDerivAt_const t v)
    simpa [one_mul] using (hasDerivAt_id t).fun_mul hd_in
  have hint_iv : IntervalIntegrable
      (fun t : ℝ ↦ ⟪G (t • x₀), v⟫_ℝ + t * ⟪fderiv ℝ G (t • x₀) x₀, v⟫_ℝ) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_iv]
  simp [G]

/-! ### Section 4: `L^p` Bound on Riesz-Divergence via Duality & Quantitative Div–Curl -/

private abbrev projL (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

private def coordLp2 (i : Fin 2) {F : E2 → E2} (hF : MemLp F 2 volume) :
    Lp ℝ 2 (volume : Measure E2) :=
  ((projL i).comp_memLp' hF).toLp _

private lemma eLpNorm_le_of_norm_le_const_mul {W V : Type*} [NormedAddCommGroup W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure E2} {q : ℝ≥0∞} {f : E2 → W}
    {g : E2 → V} {M : ℝ} (hM : 0 ≤ M) (hf : AEStronglyMeasurable f μ)
    (hle : ∀ x, ‖f x‖ ≤ M * ‖g x‖) :
    eLpNorm f q μ ≤ ENNReal.ofReal M * eLpNorm g q μ := by
  calc eLpNorm f q μ ≤ eLpNorm (M • g) q μ :=
        eLpNorm_mono_ae hf (.of_forall fun x ↦ by
          rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]; exact hle x)
    _ = ENNReal.ofReal M * eLpNorm g q μ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]

private lemma exists_cutoff_potential_bound {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    {Ω : Opens E2} {K : Set E2} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E2)) :
    ∃ C_cut : ℝ, 0 < C_cut ∧ ∀ {G₀ G₁ : E2 → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) G₀ → ContDiff ℝ (⊤ : ℕ∞) G₁ →
      (∀ y : E2, fderiv ℝ G₀ y e1 = fderiv ℝ G₁ y e0) →
      ∃ ζ : 𝓓(Ω, ℝ),
        (∀ x ∈ K, ∇ (ζ : E2 → ℝ) x = G₀ x • e0 + G₁ x • e1) ∧
        eLpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) +
          eLpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2)) ≤
          ENNReal.ofReal C_cut * (eLpNorm G₀ q volume + eLpNorm G₁ q volume) := by
  obtain ⟨ηfun, M_η, hη_smooth, -, hη_one, hη_cs, hη_ts, hM_η_nn, hη_bdd, hgradη_bdd⟩ :=
    hK.exists_contDiff_cutoff_with_bounds Ω.isOpen hKΩ
  let η : 𝓓(Ω, ℝ) := ⟨ηfun, hη_smooth, hη_cs, hη_ts⟩
  obtain ⟨R₀, hR₀⟩ := hη_cs.isCompact.isBounded.subset_ball (0 : E2)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hη_ball : tsupport (η : E2 → ℝ) ⊆ ball (0 : E2) R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  set B_R : Set E2 := ball (0 : E2) R
  have hBR_ne_zero : volume B_R ≠ 0 := (measure_ball_pos volume (0 : E2) hR_pos).ne'
  set C_P : ℝ := volume.real (ball (0 : E2) 1) * diam B_R ^ (Module.finrank ℝ E2 + 1) /
    volume.real B_R
  have hC_P_nn : 0 ≤ C_P :=
    div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg diam_nonneg _)) measureReal_nonneg
  set C_cut : ℝ := max (2 * M_η * C_P + M_η) 1
  refine ⟨C_cut, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun {G₀ G₁} hG₀ hG₁ hcurl ↦ ?_⟩
  obtain ⟨Ψ, hΨ_smooth, hgradΨ⟩ := exists_smooth_potential_of_curl_eq hG₀ hG₁ hcurl
  let Gn : E2 → E2 := fun x ↦ G₀ x • e0 + G₁ x • e1
  have hGn_cont : Continuous Gn :=
    (hG₀.continuous.smul continuous_const).add (hG₁.continuous.smul continuous_const)
  set c_n : ℝ := ⨍ y in B_R, Ψ y ∂volume
  let ζ : 𝓓(Ω, ℝ) := ⟨fun x ↦ η x * (Ψ x - c_n),
    hη_smooth.mul (hΨ_smooth.sub contDiff_const),
    hη_cs.mul_right, tsupport_mul_subset_left.trans hη_ts⟩
  have hgradζ : ∀ x : E2, ∇ (ζ : E2 → ℝ) x =
      (Ψ x - c_n) • ∇ (η : E2 → ℝ) x + η x • Gn x := fun x ↦ by
    have hd₁ : HasFDerivAt (η : E2 → ℝ) (InnerProductSpace.toDual ℝ E2 (∇ (η : E2 → ℝ) x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp ((hη_smooth.differentiable (by simp) x).hasGradientAt)
    have hd₂ : HasFDerivAt (fun y ↦ Ψ y - c_n) (InnerProductSpace.toDual ℝ E2 (Gn x)) x := by
      simpa [hgradΨ x, Gn] using
        (hasGradientAt_iff_hasFDerivAt.mp
          ((hΨ_smooth.differentiable (by simp) x).hasGradientAt)).fun_sub (hasFDerivAt_const c_n x)
    have hmul : HasFDerivAt (ζ : E2 → ℝ)
        (η x • (InnerProductSpace.toDual ℝ E2 (Gn x)) +
          (Ψ x - c_n) • (InnerProductSpace.toDual ℝ E2 (∇ (η : E2 → ℝ) x))) x :=
      hd₁.fun_mul hd₂
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul, add_comm]
    exact hmul
  have hgradζ_on_K : ∀ x ∈ K, ∇ (ζ : E2 → ℝ) x = Gn x := fun x hx ↦ by
    have hev : (η : E2 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := mem_interior_iff_mem_nhds.mp (hη_one hx)
    have hη1 : η x = 1 := interior_subset (hη_one hx)
    have hgradη0 : ∇ (η : E2 → ℝ) x = 0 := by rw [gradient, hev.fderiv_eq]; simp
    rw [hgradζ x, hgradη0, hη1, smul_zero, zero_add, one_smul]
  refine ⟨ζ, hgradζ_on_K, ?_⟩
  have hGn_le : eLpNorm Gn q volume ≤ eLpNorm G₀ q volume + eLpNorm G₁ q volume := by
    have he0_eq : eLpNorm (fun x ↦ G₀ x • e0) q volume = eLpNorm G₀ q volume :=
      eLpNorm_congr_norm_ae (hG₀.continuous.smul continuous_const).aestronglyMeasurable
        hG₀.continuous.aestronglyMeasurable (.of_forall fun x ↦ by simp [norm_smul, e0])
    have he1_eq : eLpNorm (fun x ↦ G₁ x • e1) q volume = eLpNorm G₁ q volume :=
      eLpNorm_congr_norm_ae (hG₁.continuous.smul continuous_const).aestronglyMeasurable
        hG₁.continuous.aestronglyMeasurable (.of_forall fun x ↦ by simp [norm_smul, e1])
    exact (eLpNorm_add_le hq).trans_eq (by rw [he0_eq, he1_eq])
  have hpoinc : eLpNorm (fun x ↦ Ψ x - c_n) q (volume.restrict B_R) ≤
      ENNReal.ofReal C_P * (eLpNorm G₀ q volume + eLpNorm G₁ q volume) := by
    have hp1 := eLpNorm_sub_setAverage_le_of_convex (convex_ball (0 : E2) R)
      isBounded_ball (hΨ_smooth.of_le (by simp)).contDiffOn Subset.rfl hBR_ne_zero hq hq_top
    have hfd_eq : eLpNorm (fderiv ℝ Ψ) q (volume.restrict B_R) =
        eLpNorm Gn q (volume.restrict B_R) :=
      eLpNorm_congr_norm_ae
        ((hΨ_smooth.of_le (by simp)).continuous_fderiv one_ne_zero).aestronglyMeasurable
        hGn_cont.aestronglyMeasurable
        (.of_forall fun x ↦ by rw [← norm_gradient_eq_norm_fderiv, hgradΨ x])
    refine hp1.trans ?_
    rw [hfd_eq]
    have hm := (eLpNorm_mono_measure Gn (Measure.restrict_le_self (s := B_R))).trans hGn_le
    gcongr
  have hζ_eLp : eLpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) ≤
      ENNReal.ofReal M_η * eLpNorm (fun x ↦ Ψ x - c_n) q (volume.restrict B_R) := by
    have hsupp : eLpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) ≤
        eLpNorm (ζ : E2 → ℝ) q (volume.restrict B_R) := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_ball.measurableSet.nullMeasurableSet]
      refine eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ B_R
      · exact (indicator_of_mem hx _).symm
      · rw [indicator_of_notMem hx]
        change η x * (Ψ x - c_n) = 0
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hη_ball hm), zero_mul]
    refine hsupp.trans (eLpNorm_le_of_norm_le_const_mul hM_η_nn
      ζ.continuous.aestronglyMeasurable fun x ↦ ?_)
    change |η x * (Ψ x - c_n)| ≤ M_η * |Ψ x - c_n|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hη_bdd x) (abs_nonneg _)
  have hgradζ_eLp : eLpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2)) ≤
      ENNReal.ofReal M_η * eLpNorm (fun x ↦ Ψ x - c_n) q (volume.restrict B_R) +
        ENNReal.ofReal M_η * (eLpNorm G₀ q volume + eLpNorm G₁ q volume) := by
    have hsupp : eLpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2)) ≤
        eLpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict B_R) := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_ball.measurableSet.nullMeasurableSet]
      refine eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ B_R
      · exact (indicator_of_mem hx _).symm
      · rw [indicator_of_notMem hx]
        exact gradient_of_notMem_tsupport
          fun hm ↦ hx (hη_ball (tsupport_mul_subset_left hm))
    have hterm1 : eLpNorm (fun x ↦ (Ψ x - c_n) • ∇ (η : E2 → ℝ) x) q (volume.restrict B_R) ≤
        ENNReal.ofReal M_η * eLpNorm (fun x ↦ Ψ x - c_n) q (volume.restrict B_R) :=
      eLpNorm_le_of_norm_le_const_mul hM_η_nn
        ((hΨ_smooth.continuous.sub continuous_const).smul
          ((hη_smooth.of_le (by simp)).continuous_gradient one_ne_zero)).aestronglyMeasurable
        fun x ↦ by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hgradη_bdd x) (norm_nonneg _)
    have hterm2 : eLpNorm (fun x ↦ η x • Gn x) q (volume.restrict B_R) ≤
        ENNReal.ofReal M_η * (eLpNorm G₀ q volume + eLpNorm G₁ q volume) := by
      refine (eLpNorm_le_of_norm_le_const_mul (g := Gn) hM_η_nn
        (η.continuous.smul hGn_cont).aestronglyMeasurable fun x ↦ ?_).trans ?_
      · rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hη_bdd x) (norm_nonneg _)
      · have hm := (eLpNorm_mono_measure Gn (Measure.restrict_le_self (s := B_R))).trans hGn_le
        gcongr
    refine hsupp.trans ?_
    rw [show (fun x ↦ ∇ (ζ : E2 → ℝ) x) =
      (fun x ↦ (Ψ x - c_n) • ∇ (η : E2 → ℝ) x) + (fun x ↦ η x • Gn x) from funext hgradζ]
    exact (eLpNorm_add_le hq).trans (add_le_add hterm1 hterm2)
  set S := eLpNorm G₀ q volume + eLpNorm G₁ q volume
  calc eLpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) +
        eLpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2))
      ≤ ENNReal.ofReal M_η * (ENNReal.ofReal C_P * S) +
          (ENNReal.ofReal M_η * (ENNReal.ofReal C_P * S) + ENNReal.ofReal M_η * S) := by
        refine add_le_add (hζ_eLp.trans ?_) (hgradζ_eLp.trans ?_) <;> gcongr
    _ = (ENNReal.ofReal M_η * ENNReal.ofReal C_P +
          ENNReal.ofReal M_η * ENNReal.ofReal C_P + ENNReal.ofReal M_η) * S := by ring
    _ = ENNReal.ofReal (2 * M_η * C_P + M_η) * S := by
        congr 1
        rw [← ENNReal.ofReal_mul hM_η_nn, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hM_η_nn]
        congr 1; ring
    _ ≤ ENNReal.ofReal C_cut * S := by
        gcongr; exact le_max_left _ _

private lemma eLpNorm_rieszDiv_le_of_weakDivNegSobolev {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hpq : p.HolderConjugate q) {Ω : Opens E2} {K : Set E2} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set E2)) :
    ∃ C_div : ℝ, 0 < C_div ∧ ∀ (F : E2 → E2) (M_F : ℝ) (hF2 : MemLp F 2 volume),
      Function.support F ⊆ K → HasWeakDivNegSobolevBound Ω q F M_F →
      eLpNorm (realRieszTransform e0 (coordLp2 0 hF2) + realRieszTransform e1 (coordLp2 1 hF2))
        p volume ≤ ENNReal.ofReal (C_div * M_F) := by
  have : p.HolderConjugate q := hpq
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨C_R, hC_R⟩ := exists_eLpNorm_realRieszTransform_le hq hq_top
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := exists_cutoff_potential_bound hq.le hq_top hK hKΩ
  set C_div : ℝ := max (C_cut * (2 * (C_R : ℝ))) 1
  have hC_div_pos : 0 < C_div := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_div, hC_div_pos, fun F M_F hF2 hFK ⟨hMF_nn, hF_div⟩ ↦ ?_⟩
  set dF : Lp ℝ 2 (volume : Measure E2) :=
    realRieszTransform e0 (coordLp2 0 hF2) + realRieszTransform e1 (coordLp2 1 hF2)
  refine (Lp.aestronglyMeasurable dF).eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := ℝ) (q' := q) fun φ s hs hφs hφ_top ↦ ?_
  have hφ2 : MemLp φ 2 volume := hφ_top.mono_exponent_of_measure_support_ne_top hφs hs le_top
  have hφq : MemLp φ q volume := hφ_top.mono_exponent_of_measure_support_ne_top hφs hs le_top
  set φ₂ : Lp ℝ 2 (volume : Measure E2) := hφ2.toLp φ
  set g₀ : Lp ℝ 2 (volume : Measure E2) := realRieszTransform e0 φ₂
  set g₁ : Lp ℝ 2 (volume : Measure E2) := realRieszTransform e1 φ₂
  have hφ₂_q : eLpNorm φ₂ q volume = eLpNorm φ q volume := eLpNorm_congr_ae hφ2.coeFn_toLp
  have hg₀_le : eLpNorm g₀ q volume ≤ C_R * eLpNorm φ q volume := by
    simpa [e0, hφ₂_q] using hC_R e0 φ₂
  have hg₁_le : eLpNorm g₁ q volume ≤ C_R * eLpNorm φ q volume := by
    simpa [e1, hφ₂_q] using hC_R e1 φ₂
  have hg₀_memq : MemLp g₀ q volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hq).ne').mpr
      (hg₀_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hφq.eLpNorm_lt_top))
  have hg₁_memq : MemLp g₁ q volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hq).ne').mpr
      (hg₁_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hφq.eLpNorm_lt_top))
  let β : ℕ → ContDiffBump (0 : E2) := fun n ↦
    ⟨1 / (2 * ((n + 1 : ℕ) : ℝ)), 1 / ((n + 1 : ℕ) : ℝ), by positivity,
      div_lt_div_of_pos_left zero_lt_one (by positivity)
        (by linarith [(by positivity : (0 : ℝ) < (n + 1 : ℕ))])⟩
  let G₀ : ℕ → E2 → ℝ := fun n ↦
    (β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀
  let G₁ : ℕ → E2 → ℝ := fun n ↦
    (β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₁
  have hpair_n : ∀ n : ℕ, |∫ x : E2, (F x 0 * G₀ n x + F x 1 * G₁ n x)| ≤
      (C_div * M_F) * lpNorm φ q volume := fun n ↦ by
    have hG₀_sm : ContDiff ℝ (⊤ : ℕ∞) (G₀ n) :=
      (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed
        ((Lp.memLp g₀).locallyIntegrable one_le_two)
    have hG₁_sm : ContDiff ℝ (⊤ : ℕ∞) (G₁ n) :=
      (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed
        ((Lp.memLp g₁).locallyIntegrable one_le_two)
    obtain ⟨ζ, hζK, hζ_eLp⟩ := hC_cut hG₀_sm hG₁_sm (fderiv_mollify_curl_eq φ₂ (β n))
    have hint_eq : ∫ x in (Ω : Set E2), ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ =
        ∫ x : E2, (F x 0 * G₀ n x + F x 1 * G₁ n x) := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem (hKΩ hxK), hζK x hxK]
        simp only [inner_add_right, real_inner_smul_right, e0, e1,
          EuclideanSpace.inner_single_right, conj_trivial, one_mul]; ring
      · have hF0 : F x = 0 := Function.notMem_support.mp fun hm ↦ hxK (hFK hm)
        by_cases hxΩ : x ∈ (Ω : Set E2) <;> simp [hxΩ, hF0]
    have hlpφ_nn : 0 ≤ lpNorm φ q volume := lpNorm_nonneg
    have hsum_q : eLpNorm (G₀ n) q volume + eLpNorm (G₁ n) q volume ≤
        ENNReal.ofReal (2 * (C_R : ℝ) * lpNorm φ q volume) := by
      calc eLpNorm (G₀ n) q volume + eLpNorm (G₁ n) q volume
          ≤ C_R * eLpNorm φ q volume + C_R * eLpNorm φ q volume :=
            add_le_add ((eLpNorm_normed_convolution_le hq_top (β n) hg₀_memq).trans hg₀_le)
              ((eLpNorm_normed_convolution_le hq_top (β n) hg₁_memq).trans hg₁_le)
        _ = ENNReal.ofReal (2 * (C_R : ℝ) * lpNorm φ q volume) := by
            rw [← ofReal_lpNorm hφq, ← ENNReal.ofReal_coe_nnreal]
            repeat rw [← ENNReal.ofReal_mul (by positivity)]
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have htot_eLp : eLpNorm (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) +
        eLpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2)) ≤
        ENNReal.ofReal (C_div * lpNorm φ q volume) := by
      calc _ ≤ ENNReal.ofReal C_cut * ENNReal.ofReal (2 * (C_R : ℝ) * lpNorm φ q volume) := by
            refine hζ_eLp.trans ?_; gcongr
        _ = ENNReal.ofReal (C_cut * (2 * (C_R : ℝ)) * lpNorm φ q volume) := by
            rw [← ENNReal.ofReal_mul hC_cut_pos.le]; congr 1; ring
        _ ≤ ENNReal.ofReal (C_div * lpNorm φ q volume) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg)
    have hζ_mem : MemLp (ζ : E2 → ℝ) q (volume.restrict (Ω : Set E2)) :=
      ζ.continuous.memLp_of_hasCompactSupport ζ.hasCompactSupport
    have hgradζ_mem : MemLp (fun x ↦ ∇ (ζ : E2 → ℝ) x) q (volume.restrict (Ω : Set E2)) :=
      ζ.hasCompactSupport.memLp_gradient (ζ.contDiff.of_le (by simp))
    rw [← ofReal_lpNorm hζ_mem, ← ofReal_lpNorm hgradζ_mem,
      ← ENNReal.ofReal_add lpNorm_nonneg lpNorm_nonneg] at htot_eLp
    have htot_real :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_div_pos.le lpNorm_nonneg)).mp htot_eLp
    rw [← hint_eq]
    exact (hF_div ζ).trans ((mul_le_mul_of_nonneg_left htot_real hMF_nn).trans_eq (by ring))
  have hβ_tendsto : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) := by
    simpa [β, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim₀ : Tendsto (fun n ↦ ∫ x : E2, (projL 0 ∘ F) x * G₀ n x) atTop
      (𝓝 (∫ x : E2, (projL 0 ∘ F) x * g₀ x)) :=
    tendsto_integral_smul_normed_convolution (p := 2) (q := 2) hβ_tendsto
      ((projL 0).comp_memLp' hF2) (Lp.memLp g₀)
  have hlim₁ : Tendsto (fun n ↦ ∫ x : E2, (projL 1 ∘ F) x * G₁ n x) atTop
      (𝓝 (∫ x : E2, (projL 1 ∘ F) x * g₁ x)) :=
    tendsto_integral_smul_normed_convolution (p := 2) (q := 2) hβ_tendsto
      ((projL 1).comp_memLp' hF2) (Lp.memLp g₁)
  have hsum_eq : ∀ n : ℕ, ∫ x : E2, (F x 0 * G₀ n x + F x 1 * G₁ n x) =
      (∫ x : E2, (projL 0 ∘ F) x * G₀ n x) + ∫ x : E2, (projL 1 ∘ F) x * G₁ n x := fun n ↦ by
    have hG₀_mem2 : MemLp (G₀ n) 2 volume := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
      ((eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (β n) (Lp.memLp g₀)).trans_lt
        (Lp.memLp g₀).eLpNorm_lt_top)
    have hG₁_mem2 : MemLp (G₁ n) 2 volume := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
      ((eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (β n) (Lp.memLp g₁)).trans_lt
        (Lp.memLp g₁).eLpNorm_lt_top)
    exact integral_add (((projL 0).comp_memLp' hF2).integrable_mul hG₀_mem2)
      (((projL 1).comp_memLp' hF2).integrable_mul hG₁_mem2)
  have hlim_abs : Tendsto (fun n ↦ |∫ x : E2, (F x 0 * G₀ n x + F x 1 * G₁ n x)|) atTop
      (𝓝 |(∫ x : E2, (projL 0 ∘ F) x * g₀ x) + ∫ x : E2, (projL 1 ∘ F) x * g₁ x|) := by
    simp_rw [hsum_eq]; exact (hlim₀.add hlim₁).abs
  have hlim_le := le_of_tendsto' hlim_abs hpair_n
  have htarget_eq : ∫ x : E2, ⟪dF x, φ x⟫_ℝ =
      -((∫ x : E2, (projL 0 ∘ F) x * g₀ x) + ∫ x : E2, (projL 1 ∘ F) x * g₁ x) := by
    have hdF_L2 : ∫ x : E2, ⟪dF x, φ x⟫_ℝ = ⟪dF, φ₂⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (hφ2.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only [φ₂]; rw [hx]
    have hFi_L2 : ∀ (i : Fin 2) (g : Lp ℝ 2 (volume : Measure E2)),
        ∫ x : E2, (projL i ∘ F) x * g x = ⟪coordLp2 i hF2, g⟫_ℝ := fun i g ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae (((projL i).comp_memLp' hF2).coeFn_toLp.mono fun x hx ↦ ?_)
      change (projL i ∘ F) x * g x = g x * coordLp2 i hF2 x
      rw [coordLp2, hx, mul_comm]
    rw [hdF_L2, hFi_L2 0 g₀, hFi_L2 1 g₁]
    dsimp only [dF, g₀, g₁]
    rw [inner_add_left, inner_realRieszTransform_left, inner_realRieszTransform_left]; ring
  rw [Real.eNorm_eq_ofReal_abs, htarget_eq, abs_neg, ← ofReal_lpNorm hφq,
    ← ENNReal.ofReal_mul (mul_nonneg hC_div_pos.le hMF_nn)]
  exact ENNReal.ofReal_le_ofReal hlim_le

/-- **Quantitative two-dimensional $L^{p'}$–$W^{-1,p}$ div–curl inequality.**
For $1 < p < \infty$ with Hölder conjugate $q \in (1, \infty)$, an open set
$\Omega \subseteq \mathbb{R}^2$, and a compact subset $K \subseteq \Omega$, there exists a constant
$C > 0$ depending only on $(p, q, \Omega, K)$ such that for all vector fields
$E, B \in L^2(\mathbb{R}^2; \mathbb{R}^2) \cap L^q(\mathbb{R}^2; \mathbb{R}^2)$ supported in $K$
satisfying $W^{-1,p}(\Omega)$ distributional divergence bounds with constants $M_E, M_B$,
$\left|\int_{\mathbb{R}^2} E(x) \wedge B(x)\,dx\right| \le
C (\|E\|_{L^q(\mathbb{R}^2)} M_B + \|B\|_{L^q(\mathbb{R}^2)} M_E)$. -/
theorem exists_abs_integral_planarWedge_le_weakDivNegSobolev {p q : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hpq : p.HolderConjugate q)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (M_E M_B : ℝ),
        Function.support E ⊆ K → Function.support B ⊆ K →
        MemLp E 2 volume → MemLp B 2 volume →
        MemLp E q volume → MemLp B q volume →
        HasWeakDivNegSobolevBound Ω q E M_E →
        HasWeakDivNegSobolevBound Ω q B M_B →
        |∫ x : EuclideanSpace ℝ (Fin 2), planarWedge (E x) (B x)| ≤
          C * (lpNorm E q volume * M_B + lpNorm B q volume * M_E) := by
  have : p.HolderConjugate q := hpq
  have : q.HolderConjugate p := hpq.symm
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  obtain ⟨C_R, hC_R⟩ := exists_eLpNorm_realRieszTransform_le hq hq_top
  obtain ⟨C_div, hC_div_pos, hC_div⟩ :=
    eLpNorm_rieszDiv_le_of_weakDivNegSobolev hp hp_top hpq hK hKΩ
  let C : ℝ := max (2 * (C_R : ℝ) * C_div) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun E B M_E M_B hEK hBK hE2 hB2 hEq hBq hEd hBd ↦ ?_⟩
  set E₀ := coordLp2 0 hE2
  set E₁ := coordLp2 1 hE2
  set B₀ := coordLp2 0 hB2
  set B₁ := coordLp2 1 hB2
  have hwedge_eq : ∫ x : E2, planarWedge (E x) (B x) = ⟪E₀, B₁⟫_ℝ - ⟪E₁, B₀⟫_ℝ := by
    have hi01 : Integrable (fun x : E2 ↦ E x 0 * B x 1) volume :=
      ((projL 0).comp_memLp' hE2).integrable_mul ((projL 1).comp_memLp' hB2)
    have hi10 : Integrable (fun x : E2 ↦ E x 1 * B x 0) volume :=
      ((projL 1).comp_memLp' hE2).integrable_mul ((projL 0).comp_memLp' hB2)
    simp only [planarWedge_apply]
    rw [integral_sub hi01 hi10, L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [((projL 0).comp_memLp' hE2).coeFn_toLp,
        ((projL 1).comp_memLp' hB2).coeFn_toLp] with x h0 h1
      dsimp only [E₀, B₁, coordLp2]
      change (projL 0 ∘ E) x * (projL 1 ∘ B) x = _
      rw [h0, h1, mul_comm]; rfl
    · refine integral_congr_ae ?_
      filter_upwards [((projL 1).comp_memLp' hE2).coeFn_toLp,
        ((projL 0).comp_memLp' hB2).coeFn_toLp] with x h1 h0
      dsimp only [E₁, B₀, coordLp2]
      change (projL 1 ∘ E) x * (projL 0 ∘ B) x = _
      rw [h1, h0, mul_comm]; rfl
  have hcoord_le : ∀ (F : E2 → E2) (hF2 : MemLp F 2 volume) (i : Fin 2),
      eLpNorm (coordLp2 i hF2) q volume ≤ eLpNorm F q volume := fun F hF2 i ↦ by
    rw [coordLp2, eLpNorm_congr_ae ((projL i).comp_memLp' hF2).coeFn_toLp]
    exact eLpNorm_mono_ae ((projL i).comp_memLp' hF2).aestronglyMeasurable
      (.of_forall fun x ↦ PiLp.norm_apply_le (F x) i)
  have hcurl_le : ∀ (F : E2 → E2) (hFq : MemLp F q volume)
      (u v : Lp ℝ 2 (volume : Measure E2)) (w₁ w₂ : E2),
      ‖w₁‖ = 1 → ‖w₂‖ = 1 →
      eLpNorm u q volume ≤ eLpNorm F q volume →
      eLpNorm v q volume ≤ eLpNorm F q volume →
      eLpNorm (realRieszTransform w₁ u - realRieszTransform w₂ v) q volume ≤
        ENNReal.ofReal (2 * (C_R : ℝ) * lpNorm F q volume) := by
    intro F hFq u v w₁ w₂ hw₁ hw₂ hu hv
    have hlp_nn : 0 ≤ lpNorm F q volume := lpNorm_nonneg
    rw [eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    calc eLpNorm (⇑(realRieszTransform w₁ u) - ⇑(realRieszTransform w₂ v)) q volume
        ≤ eLpNorm (realRieszTransform w₁ u) q volume +
            eLpNorm (realRieszTransform w₂ v) q volume := eLpNorm_sub_le hq.le
      _ ≤ C_R * ‖w₁‖₊ * eLpNorm u q volume + C_R * ‖w₂‖₊ * eLpNorm v q volume :=
          add_le_add (hC_R w₁ u) (hC_R w₂ v)
      _ ≤ C_R * 1 * eLpNorm F q volume + C_R * 1 * eLpNorm F q volume := by
          have hn₁ : (‖w₁‖₊ : ℝ≥0∞) = 1 := by simp [← NNReal.coe_eq_one, hw₁]
          have hn₂ : (‖w₂‖₊ : ℝ≥0∞) = 1 := by simp [← NNReal.coe_eq_one, hw₂]
          rw [hn₁, hn₂]; gcongr
      _ = ENNReal.ofReal (2 * (C_R : ℝ) * lpNorm F q volume) := by
          rw [← ofReal_lpNorm hFq, ← ENNReal.ofReal_coe_nnreal]
          have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
          rw [h1]
          repeat rw [← ENNReal.ofReal_mul (by positivity)]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hB_curl := hcurl_le B hBq B₁ B₀ e0 e1 (by simp [e0]) (by simp [e1])
    (hcoord_le B hB2 1) (hcoord_le B hB2 0)
  have hE_curl := hcurl_le E hEq E₀ E₁ e1 e0 (by simp [e1]) (by simp [e0])
    (hcoord_le E hE2 0) (hcoord_le E hE2 1)
  have hE_div := hC_div E M_E hE2 hEK hEd
  have hB_div := hC_div B M_B hB2 hBK hBd
  have hlpE_nn : 0 ≤ lpNorm E q volume := lpNorm_nonneg
  have hlpB_nn : 0 ≤ lpNorm B q volume := lpNorm_nonneg
  have hpair1 : |⟪realRieszTransform e0 E₀ + realRieszTransform e1 E₁,
      realRieszTransform e0 B₁ - realRieszTransform e1 B₀⟫_ℝ| ≤
      (2 * (C_R : ℝ) * C_div) * (lpNorm B q volume * M_E) := by
    rw [L2.inner_def]
    have hle : ‖∫ x : E2, ⟪(realRieszTransform e0 E₀ + realRieszTransform e1 E₁) x,
        (realRieszTransform e0 B₁ - realRieszTransform e1 B₀) x⟫_ℝ‖ₑ ≤
        ENNReal.ofReal (C_div * M_E) * ENNReal.ofReal (2 * (C_R : ℝ) * lpNorm B q volume) := by
      refine (TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (H := ℝ) (μ := (volume : Measure E2))
        (p := p) (q := q)
        (u := ⇑(realRieszTransform e0 E₀ + realRieszTransform e1 E₁))
        (v := ⇑(realRieszTransform e0 B₁ - realRieszTransform e1 B₀))).trans ?_
      gcongr
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hC_div_pos.le hEd.1)] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff (by have := hEd.1; positivity)).mp hle).trans_eq (by ring)
  have hpair2 : |⟪realRieszTransform e1 E₀ - realRieszTransform e0 E₁,
      realRieszTransform e0 B₀ + realRieszTransform e1 B₁⟫_ℝ| ≤
      (2 * (C_R : ℝ) * C_div) * (lpNorm E q volume * M_B) := by
    rw [L2.inner_def]
    have hle : ‖∫ x : E2, ⟪(realRieszTransform e1 E₀ - realRieszTransform e0 E₁) x,
        (realRieszTransform e0 B₀ + realRieszTransform e1 B₁) x⟫_ℝ‖ₑ ≤
        ENNReal.ofReal (2 * (C_R : ℝ) * lpNorm E q volume) * ENNReal.ofReal (C_div * M_B) := by
      refine (TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (H := ℝ) (μ := (volume : Measure E2))
        (p := q) (q := p)
        (u := ⇑(realRieszTransform e1 E₀ - realRieszTransform e0 E₁))
        (v := ⇑(realRieszTransform e0 B₀ + realRieszTransform e1 B₁))).trans ?_
      gcongr
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff (by have := hBd.1; positivity)).mp hle).trans_eq (by ring)
  rw [hwedge_eq, divCurl_realRiesz_inner_identity]
  calc _ ≤ |⟪realRieszTransform e0 E₀ + realRieszTransform e1 E₁,
            realRieszTransform e0 B₁ - realRieszTransform e1 B₀⟫_ℝ| +
          |⟪realRieszTransform e1 E₀ - realRieszTransform e0 E₁,
            realRieszTransform e0 B₀ + realRieszTransform e1 B₁⟫_ℝ| := abs_add_le _ _
    _ ≤ (2 * (C_R : ℝ) * C_div) * (lpNorm B q volume * M_E) +
          (2 * (C_R : ℝ) * C_div) * (lpNorm E q volume * M_B) := add_le_add hpair1 hpair2
    _ = (2 * (C_R : ℝ) * C_div) * (lpNorm E q volume * M_B + lpNorm B q volume * M_E) := by ring
    _ ≤ C * (lpNorm E q volume * M_B + lpNorm B q volume * M_E) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (add_nonneg (mul_nonneg lpNorm_nonneg hBd.1) (mul_nonneg lpNorm_nonneg hEd.1))

/-- Specialization of the quantitative planar div–curl inequality to compactly supported $L^\infty$
vector fields across all $1 < p < \infty$. -/
theorem exists_abs_integral_planarWedge_le_of_memLp_top {p q : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hpq : p.HolderConjugate q)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (M_E M_B : ℝ),
        Function.support E ⊆ K → Function.support B ⊆ K →
        MemLp E ⊤ volume → MemLp B ⊤ volume →
        HasWeakDivNegSobolevBound Ω q E M_E →
        HasWeakDivNegSobolevBound Ω q B M_B →
        |∫ x : EuclideanSpace ℝ (Fin 2), planarWedge (E x) (B x)| ≤
          C * (lpNorm E q volume * M_B + lpNorm B q volume * M_E) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_integral_planarWedge_le_weakDivNegSobolev hp hp_top hpq hK hKΩ
  refine ⟨C, hC_pos, fun E B M_E M_B hEK hBK hE_top hB_top hEd hBd ↦ ?_⟩
  have hE_zero : ∀ x, x ∉ K → E x = 0 :=
    fun x hx ↦ Function.notMem_support.mp fun hm ↦ hx (hEK hm)
  have hB_zero : ∀ x, x ∉ K → B x = 0 :=
    fun x hx ↦ Function.notMem_support.mp fun hm ↦ hx (hBK hm)
  exact hC E B M_E M_B hEK hBK
    (hE_top.mono_exponent_of_measure_support_ne_top hE_zero hK.measure_lt_top.ne le_top)
    (hB_top.mono_exponent_of_measure_support_ne_top hB_zero hK.measure_lt_top.ne le_top)
    (hE_top.mono_exponent_of_measure_support_ne_top hE_zero hK.measure_lt_top.ne le_top)
    (hB_top.mono_exponent_of_measure_support_ne_top hB_zero hK.measure_lt_top.ne le_top)
    hEd hBd

/-- Supercritical specialization ($q \ge 2$) of the quantitative planar div–curl inequality:
compact support in $K$ together with $L^q$ integrability automatically implies $L^2$
integrability, requiring no $L^\infty$ hypothesis. -/
theorem exists_abs_integral_planarWedge_le_of_two_le {p q : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hpq : p.HolderConjugate q) (hq2 : 2 ≤ q)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (M_E M_B : ℝ),
        Function.support E ⊆ K → Function.support B ⊆ K →
        MemLp E q volume → MemLp B q volume →
        HasWeakDivNegSobolevBound Ω q E M_E →
        HasWeakDivNegSobolevBound Ω q B M_B →
        |∫ x : EuclideanSpace ℝ (Fin 2), planarWedge (E x) (B x)| ≤
          C * (lpNorm E q volume * M_B + lpNorm B q volume * M_E) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_integral_planarWedge_le_weakDivNegSobolev hp hp_top hpq hK hKΩ
  refine ⟨C, hC_pos, fun E B M_E M_B hEK hBK hEq hBq hEd hBd ↦ ?_⟩
  have hE_zero : ∀ x, x ∉ K → E x = 0 :=
    fun x hx ↦ Function.notMem_support.mp fun hm ↦ hx (hEK hm)
  have hB_zero : ∀ x, x ∉ K → B x = 0 :=
    fun x hx ↦ Function.notMem_support.mp fun hm ↦ hx (hBK hm)
  exact hC E B M_E M_B hEK hBK
    (hEq.mono_exponent_of_measure_support_ne_top hE_zero hK.measure_lt_top.ne hq2)
    (hBq.mono_exponent_of_measure_support_ne_top hB_zero hK.measure_lt_top.ne hq2)
    hEq hBq hEd hBd

/-- Quantitative planar $L^4$–$W^{-1, 4/3}$ div–curl inequality ($p = 4/3$, $q = 4$) for compactly
supported $L^4$ vector fields. -/
theorem exists_abs_integral_planarWedge_le_four
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (M_E M_B : ℝ),
        Function.support E ⊆ K → Function.support B ⊆ K →
        MemLp E 4 volume → MemLp B 4 volume →
        HasWeakDivNegSobolevBound Ω 4 E M_E →
        HasWeakDivNegSobolevBound Ω 4 B M_B →
        |∫ x : EuclideanSpace ℝ (Fin 2), planarWedge (E x) (B x)| ≤
          C * (lpNorm E 4 volume * M_B + lpNorm B 4 volume * M_E) := by
  have hpq_real : Real.HolderConjugate (4 / 3) 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpq : (4 / 3 : ℝ≥0∞).HolderConjugate 4 := by
    have h := hpq_real.ennrealOfReal
    have h43 : ENNReal.ofReal (4 / 3 : ℝ) = (4 / 3 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h4 : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
    rwa [h43, h4] at h
  have hp : (1 : ℝ≥0∞) < 4 / 3 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hp_top : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  exact exists_abs_integral_planarWedge_le_of_two_le hp hp_top hpq (by norm_num) hK hKΩ

/-! ### Section 5: Collinear Vanishing & Nondegenerate Smooth Compact-Support Benchmarks -/

/-- Pointwise collinear vector fields $B(x) = c(x) E(x)$ have identically zero integral wedge
product. -/
theorem integral_planarWedge_smul_right_eq_zero
    (E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), planarWedge (E x) (c x • E x) = 0 := by
  simp_rw [planarWedge_smul_right, planarWedge_self, mul_zero, integral_zero]

/-- Nondegenerate joint-consistency benchmark: on $\Omega = B(0, 2)$ and $K = \overline{B}(0, 1)$,
for any Hölder conjugate exponents $p$ and $q$, there exist smooth vector fields
$E, B : \mathbb{R}^2 \to \mathbb{R}^2$ supported in $K$ satisfying all integrability and
$W^{-1,p}(\Omega)$ divergence hypotheses simultaneously while
$\int_{\mathbb{R}^2} E(x) \wedge B(x)\,dx > 0$. -/
theorem exists_smooth_compactSupport_planarWedge_pos {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 2, isOpen_ball⟩
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    ∃ (E B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (M_E M_B : ℝ),
      IsCompact K ∧ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiff ℝ (⊤ : ℕ∞) E ∧ ContDiff ℝ (⊤ : ℕ∞) B ∧
      Function.support E ⊆ K ∧ Function.support B ⊆ K ∧
      MemLp E ⊤ volume ∧ MemLp B ⊤ volume ∧
      MemLp E 2 volume ∧ MemLp B 2 volume ∧
      MemLp E q volume ∧ MemLp B q volume ∧
      HasWeakDivNegSobolevBound Ω q E M_E ∧
      HasWeakDivNegSobolevBound Ω q B M_B ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin 2), planarWedge (E x) (B x) := by
  intro Ω K
  let χ : ContDiffBump (0 : E2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let E : E2 → E2 := fun x ↦ (χ : E2 → ℝ) x • e0
  let B : E2 → E2 := fun x ↦ (χ : E2 → ℝ) x • e1
  have hE_smooth : ContDiff ℝ (⊤ : ℕ∞) E := χ.contDiff.smul contDiff_const
  have hB_smooth : ContDiff ℝ (⊤ : ℕ∞) B := χ.contDiff.smul contDiff_const
  have hE_supp : Function.support E ⊆ K := fun x hx ↦
    ball_subset_closedBall (χ.support_eq ▸ Function.mem_support.mpr fun h0 ↦ hx (by simp [E, h0]))
  have hB_supp : Function.support B ⊆ K := fun x hx ↦
    ball_subset_closedBall (χ.support_eq ▸ Function.mem_support.mpr fun h0 ↦ hx (by simp [B, h0]))
  have hE_cs : HasCompactSupport E :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hE_supp
  have hB_cs : HasCompactSupport B :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hB_supp
  have hEp : MemLp E p (volume.restrict (Ω : Set E2)) :=
    hE_smooth.continuous.memLp_of_hasCompactSupport (μ := volume.restrict (Ω : Set E2)) hE_cs
  have hBp : MemLp B p (volume.restrict (Ω : Set E2)) :=
    hB_smooth.continuous.memLp_of_hasCompactSupport (μ := volume.restrict (Ω : Set E2)) hB_cs
  refine ⟨E, B, lpNorm E p (volume.restrict (Ω : Set E2)),
    lpNorm B p (volume.restrict (Ω : Set E2)), isCompact_closedBall 0 1,
    closedBall_subset_ball (by norm_num), hE_smooth, hB_smooth, hE_supp, hB_supp,
    hE_smooth.continuous.memLp_of_hasCompactSupport (μ := volume) hE_cs,
    hB_smooth.continuous.memLp_of_hasCompactSupport (μ := volume) hB_cs,
    hE_smooth.continuous.memLp_of_hasCompactSupport (μ := volume) hE_cs,
    hB_smooth.continuous.memLp_of_hasCompactSupport (μ := volume) hB_cs,
    hE_smooth.continuous.memLp_of_hasCompactSupport (μ := volume) hE_cs,
    hB_smooth.continuous.memLp_of_hasCompactSupport (μ := volume) hB_cs,
    hasWeakDivNegSobolevBound_of_memLp hpq hEp,
    hasWeakDivNegSobolevBound_of_memLp hpq hBp, ?_⟩
  have hwedge : (fun x : E2 ↦ planarWedge (E x) (B x)) =
      fun x : E2 ↦ (χ : E2 → ℝ) x * (χ : E2 → ℝ) x := by
    ext x
    have hw01 : planarWedge e0 e1 = 1 := by simp [e0, e1]
    rw [planarWedge_smul_left, planarWedge_smul_right, hw01]; ring
  rw [hwedge]
  have hint : Integrable (fun x : E2 ↦ (χ : E2 → ℝ) x * (χ : E2 → ℝ) x) volume :=
    (χ.continuous.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right
  calc (0 : ℝ) < volume.real (ball (0 : E2) (1 / 2)) :=
        ENNReal.toReal_pos (measure_ball_pos volume (0 : E2) (by norm_num)).ne'
          measure_ball_lt_top.ne
    _ = ∫ x in ball (0 : E2) (1 / 2), (1 : ℝ) := by simp
    _ ≤ ∫ x in ball (0 : E2) (1 / 2), (χ : E2 → ℝ) x * (χ : E2 → ℝ) x := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
          isOpen_ball.measurableSet fun x hx ↦ ?_
        have h1 : (χ : E2 → ℝ) x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
        rw [h1]; norm_num
    _ ≤ ∫ x : E2, (χ : E2 → ℝ) x * (χ : E2 → ℝ) x :=
        setIntegral_le_integral hint (.of_forall fun x ↦ mul_self_nonneg _)

end ConservationLaw
