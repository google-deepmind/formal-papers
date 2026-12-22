module

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Characteristic Existence and Bielecki Contraction for 1D Backstepping Kernels

This module develops the continuous-coefficient ($C^0$) existence, uniqueness, and characteristic
differentiability theory for the 1D normalized hyperbolic backstepping kernel equation:
$$
  \tilde{k}(\alpha, \beta)
    = \int_0^\alpha \tilde{k}(\alpha - \eta, \eta)\,G(\eta)\,\mathrm{d}\eta - G(\alpha)
    + \int_0^\beta \left(\int_s^{\alpha + s} \tilde{k}(\alpha + s - \xi, \xi)\,F(\xi, s)\,
        \mathrm{d}\xi - F(\alpha + s, s)\right)\mathrm{d}s
$$
on the characteristic simplex $\Delta = \{(\alpha, \beta) : 0 \le \alpha, 0 \le \beta,
\alpha + \beta \le 1\}$, together with its pullback $k(\sigma, y) = \tilde{k}(\sigma - y, y)$ on
the triangular domain $\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$.

## Main declarations

* `BacksteppingKernel.backsteppingTriangle`, `BacksteppingKernel.backsteppingCharSimplex`,
  `BacksteppingKernel.backsteppingCharToTriangle`,
  `BacksteppingKernel.backsteppingTriangleToChar`,
  `BacksteppingKernel.isCompact_backsteppingTriangle`,
  `BacksteppingKernel.isCompact_backsteppingCharSimplex`,
  `BacksteppingKernel.mapsTo_backsteppingCharToTriangle`,
  `BacksteppingKernel.mapsTo_backsteppingTriangleToChar`: triangular and characteristic-simplex
  domains, bijective coordinate transformations, continuity, and compactness.
* `BacksteppingKernel.backsteppingCharOp`, `BacksteppingKernel.IsBacksteppingCharKernelSol`,
  `BacksteppingKernel.backsteppingCharKernel`,
  `BacksteppingKernel.continuousOn_backsteppingCharKernel`,
  `BacksteppingKernel.isBacksteppingCharKernelSol_backsteppingCharKernel`,
  `BacksteppingKernel.IsBacksteppingCharKernelSol.eqOn`,
  `BacksteppingKernel.hasDerivWithinAt_snd_backsteppingCharKernel`: characteristic integral
  operator, weighted Bielecki contraction fixed-point construction in $C(\Delta, \mathbb{R})$ with
  weight $\exp(M(2\alpha + \beta))$ ($M = 3 C_G + 3 \sqrt{C_F} + 3$), existence, uniqueness, and
  $\beta$-differentiability on $[0, 1 - \alpha]$ for mere $C^0$ coefficients $(G, F)$.
* `BacksteppingKernel.backsteppingKernel`, `BacksteppingKernel.continuousOn_backsteppingKernel`,
  `BacksteppingKernel.backsteppingKernel_zero_snd`,
  `BacksteppingKernel.IsBacksteppingKernelIntegralSol`,
  `BacksteppingKernel.isBacksteppingKernelIntegralSol_backsteppingKernel`,
  `BacksteppingKernel.IsBacksteppingKernelIntegralSol.eqOn`: triangular backstepping kernel,
  boundary trace at $y = 0$, and unique integral solvability on $\mathcal{T}$.

## References

* Mohamed Camil Belhadjoudja, *Backstepping Control of First-Order Hyperbolic Equations in
  Arbitrary Dimensions with Non-Trapping Characteristics*, arXiv:2605.25217 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BacksteppingKernel

open Filter MeasureTheory Set Topology
open scoped Interval NNReal


section Domains

/-- The closed triangular backstepping kernel domain
$\mathcal{T} = \{(\sigma, y) \in \mathbb{R}^2 : 0 \le y \le \sigma \le 1\}$. -/
@[expose] def backsteppingTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- Definitional equation for `backsteppingTriangle`. -/
theorem backsteppingTriangle_def :
    backsteppingTriangle = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := rfl

/-- Membership characterization for `backsteppingTriangle`. -/
@[simp, grind =]
theorem mem_backsteppingTriangle {p : ℝ × ℝ} :
    p ∈ backsteppingTriangle ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := Iff.rfl

/-- The closed characteristic simplex
$\Delta = \{(\alpha, \beta) \in \mathbb{R}^2 : 0 \le \alpha,\ 0 \le \beta,\
\alpha + \beta \le 1\}$. -/
@[expose] def backsteppingCharSimplex : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- Definitional equation for `backsteppingCharSimplex`. -/
theorem backsteppingCharSimplex_def :
    backsteppingCharSimplex = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} := rfl

/-- Membership characterization for `backsteppingCharSimplex`. -/
@[simp, grind =]
theorem mem_backsteppingCharSimplex {q : ℝ × ℝ} :
    q ∈ backsteppingCharSimplex ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 := Iff.rfl

/-- Linear coordinate map sending characteristic coordinates $(\alpha, \beta)$ to triangular
coordinates $(\sigma, y) = (\alpha + \beta, \beta)$. -/
@[expose] def backsteppingCharToTriangle (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + q.2, q.2)

/-- Definitional equation for `backsteppingCharToTriangle`. -/
theorem backsteppingCharToTriangle_def :
    backsteppingCharToTriangle = fun q : ℝ × ℝ ↦ (q.1 + q.2, q.2) := rfl

/-- Evaluation formula for `backsteppingCharToTriangle`. -/
@[simp, grind =]
theorem backsteppingCharToTriangle_apply (q : ℝ × ℝ) :
    backsteppingCharToTriangle q = (q.1 + q.2, q.2) := rfl

/-- Inverse linear coordinate map sending triangular coordinates $(\sigma, y)$ to characteristic
coordinates $(\alpha, \beta) = (\sigma - y, y)$. -/
@[expose] def backsteppingTriangleToChar (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - p.2, p.2)

/-- Definitional equation for `backsteppingTriangleToChar`. -/
theorem backsteppingTriangleToChar_def :
    backsteppingTriangleToChar = fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2) := rfl

/-- Evaluation formula for `backsteppingTriangleToChar`. -/
@[simp, grind =]
theorem backsteppingTriangleToChar_apply (p : ℝ × ℝ) :
    backsteppingTriangleToChar p = (p.1 - p.2, p.2) := rfl

/-- `backsteppingCharToTriangle` maps `backsteppingCharSimplex` into `backsteppingTriangle`. -/
theorem mapsTo_backsteppingCharToTriangle :
    MapsTo backsteppingCharToTriangle backsteppingCharSimplex backsteppingTriangle := by
  intro q hq
  simp only [mem_backsteppingCharSimplex] at hq
  simp only [backsteppingCharToTriangle_apply, mem_backsteppingTriangle]
  exact ⟨hq.2.1, le_add_of_nonneg_left hq.1, hq.2.2⟩

/-- `backsteppingTriangleToChar` maps `backsteppingTriangle` into `backsteppingCharSimplex`. -/
theorem mapsTo_backsteppingTriangleToChar :
    MapsTo backsteppingTriangleToChar backsteppingTriangle backsteppingCharSimplex := by
  intro p hp
  simp only [mem_backsteppingTriangle] at hp
  simp only [backsteppingTriangleToChar_apply, mem_backsteppingCharSimplex]
  exact ⟨sub_nonneg.mpr hp.2.1, hp.1, by linarith [hp.2.2]⟩

@[grind =]
theorem backsteppingTriangleToChar_backsteppingCharToTriangle (q : ℝ × ℝ) :
    backsteppingTriangleToChar (backsteppingCharToTriangle q) = q := by
  ext <;> simp

@[grind =]
theorem backsteppingCharToTriangle_backsteppingTriangleToChar (p : ℝ × ℝ) :
    backsteppingCharToTriangle (backsteppingTriangleToChar p) = p := by
  ext <;> simp

theorem continuous_backsteppingCharToTriangle : Continuous backsteppingCharToTriangle := by
  rw [backsteppingCharToTriangle_def]
  fun_prop

theorem continuous_backsteppingTriangleToChar : Continuous backsteppingTriangleToChar := by
  rw [backsteppingTriangleToChar_def]
  fun_prop

theorem isClosed_backsteppingTriangle : IsClosed backsteppingTriangle := by
  rw [backsteppingTriangle_def]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

theorem isClosed_backsteppingCharSimplex : IsClosed backsteppingCharSimplex := by
  rw [backsteppingCharSimplex_def]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem backsteppingTriangle_subset_unitSquare :
    backsteppingTriangle ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  intro p hp
  simp only [mem_backsteppingTriangle] at hp
  exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

theorem backsteppingCharSimplex_subset_unitSquare :
    backsteppingCharSimplex ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  intro q hq
  simp only [mem_backsteppingCharSimplex] at hq
  exact ⟨⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩, ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩⟩

theorem isCompact_backsteppingTriangle : IsCompact backsteppingTriangle :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_backsteppingTriangle
    backsteppingTriangle_subset_unitSquare

theorem isCompact_backsteppingCharSimplex : IsCompact backsteppingCharSimplex :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_backsteppingCharSimplex
    backsteppingCharSimplex_subset_unitSquare

theorem nonempty_backsteppingTriangle : backsteppingTriangle.Nonempty :=
  ⟨(0, 0), by simp⟩

theorem nonempty_backsteppingCharSimplex : backsteppingCharSimplex.Nonempty :=
  ⟨(0, 0), by simp⟩

end Domains

/-! ### 2. Characteristic Integral Operator and Continuous Extension Helpers -/

section CharOpAndRetractions

/-- Characteristic integral operator for the normalized 1D hyperbolic backstepping kernel equation:
$$
  (\mathcal{K}_{G, F} u)(\alpha, \beta)
    = \int_0^\alpha u(\alpha - \eta, \eta)\,G(\eta)\,\mathrm{d}\eta - G(\alpha)
    + \int_0^\beta \left(\int_s^{\alpha + s} u(\alpha + s - \xi, \xi)\,F(\xi, s)\,\mathrm{d}\xi
        - F(\alpha + s, s)\right)\mathrm{d}s.
$$ -/
@[expose] def backsteppingCharOp (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..q.1, u (q.1 - η, η) * G η) - G q.1 +
    ∫ s in (0 : ℝ)..q.2,
      ((∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s)

/-- Definitional equation for `backsteppingCharOp`. -/
theorem backsteppingCharOp_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    backsteppingCharOp G F u = fun q ↦
      (∫ η in (0 : ℝ)..q.1, u (q.1 - η, η) * G η) - G q.1 +
        ∫ s in (0 : ℝ)..q.2,
          ((∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s) := rfl

/-- Evaluation formula for `backsteppingCharOp`. -/
@[simp, grind =]
theorem backsteppingCharOp_apply (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    backsteppingCharOp G F u q =
      (∫ η in (0 : ℝ)..q.1, u (q.1 - η, η) * G η) - G q.1 +
        ∫ s in (0 : ℝ)..q.2,
          ((∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s) := rfl

/-- Predicate expressing that `kTilde` is a continuous fixed point of `backsteppingCharOp G F` on
the characteristic simplex `backsteppingCharSimplex`. -/
@[expose] def IsBacksteppingCharKernelSol (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (kTilde : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn kTilde backsteppingCharSimplex ∧
    ∀ q ∈ backsteppingCharSimplex, kTilde q = backsteppingCharOp G F kTilde q

/-- Definitional equation for `IsBacksteppingCharKernelSol`. -/
theorem isBacksteppingCharKernelSol_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (kTilde : ℝ × ℝ → ℝ) :
    IsBacksteppingCharKernelSol G F kTilde =
      (ContinuousOn kTilde backsteppingCharSimplex ∧
        ∀ q ∈ backsteppingCharSimplex, kTilde q = backsteppingCharOp G F kTilde q) := rfl

/-- Equivalence characterization for `IsBacksteppingCharKernelSol`. -/
@[simp, grind =]
theorem isBacksteppingCharKernelSol_iff {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {kTilde : ℝ × ℝ → ℝ} :
    IsBacksteppingCharKernelSol G F kTilde ↔
      ContinuousOn kTilde backsteppingCharSimplex ∧
        ∀ q ∈ backsteppingCharSimplex, kTilde q = backsteppingCharOp G F kTilde q := Iff.rfl

private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min 1 x)

private lemma continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  fun_prop

private lemma clampUnit_mem (x : ℝ) : clampUnit x ∈ Icc 0 1 := by
  simp only [clampUnit, mem_Icc, le_max_iff, max_le_iff]
  exact ⟨Or.inl le_rfl, zero_le_one, min_le_left _ _⟩

private lemma clampUnit_of_mem {x : ℝ} (hx : x ∈ Icc 0 1) : clampUnit x = x := by
  simp only [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

private def retractCharSimplex (q : ℝ × ℝ) : ℝ × ℝ :=
  let a := max 0 q.1
  let b := max 0 q.2
  let s := max 1 (a + b)
  (a / s, b / s)

private lemma continuous_retractCharSimplex : Continuous retractCharSimplex := by
  unfold retractCharSimplex
  have hden : ∀ q : ℝ × ℝ, max 1 (max 0 q.1 + max 0 q.2) ≠ 0 := fun q ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine Continuous.prodMk ?_ ?_ <;> exact Continuous.div (by fun_prop) (by fun_prop) hden

private lemma retractCharSimplex_mem (q : ℝ × ℝ) :
    retractCharSimplex q ∈ backsteppingCharSimplex := by
  simp only [retractCharSimplex, mem_backsteppingCharSimplex]
  have ha : 0 ≤ max 0 q.1 := le_max_left _ _
  have hb : 0 ≤ max 0 q.2 := le_max_left _ _
  have hs : 0 < max 1 (max 0 q.1 + max 0 q.2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨div_nonneg ha hs.le, div_nonneg hb hs.le, ?_⟩
  rw [← add_div]
  exact div_le_one_of_le₀ (le_max_right _ _) hs.le

private lemma retractCharSimplex_of_mem {q : ℝ × ℝ} (hq : q ∈ backsteppingCharSimplex) :
    retractCharSimplex q = q := by
  simp only [mem_backsteppingCharSimplex] at hq
  simp only [retractCharSimplex, max_eq_right hq.1, max_eq_right hq.2.1, max_eq_left hq.2.2,
    div_one]

private def retractTriangle (p : ℝ × ℝ) : ℝ × ℝ :=
  backsteppingCharToTriangle (retractCharSimplex (backsteppingTriangleToChar p))

private lemma continuous_retractTriangle : Continuous retractTriangle :=
  continuous_backsteppingCharToTriangle.comp
    (continuous_retractCharSimplex.comp continuous_backsteppingTriangleToChar)

private lemma retractTriangle_mem (p : ℝ × ℝ) : retractTriangle p ∈ backsteppingTriangle :=
  mapsTo_backsteppingCharToTriangle (retractCharSimplex_mem _)

private lemma retractTriangle_of_mem {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    retractTriangle p = p := by
  simp only [retractTriangle, retractCharSimplex_of_mem (mapsTo_backsteppingTriangleToChar hp),
    backsteppingCharToTriangle_backsteppingTriangleToChar]

private def extG (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  G (clampUnit x)

private def extF (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Function.uncurry F (retractTriangle (x, y))

private def extU (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  u (retractCharSimplex q)

private lemma continuous_extG {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1)) :
    Continuous (extG G) :=
  hG.comp_continuous continuous_clampUnit clampUnit_mem

private lemma continuous_extF {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    Continuous (Function.uncurry (extF F)) :=
  hF.comp_continuous (continuous_retractTriangle) retractTriangle_mem

private lemma continuous_extU {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u backsteppingCharSimplex) :
    Continuous (extU u) :=
  hu.comp_continuous continuous_retractCharSimplex retractCharSimplex_mem

private lemma backsteppingCharOp_eq_ext {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hq : q ∈ backsteppingCharSimplex) :
    backsteppingCharOp G F u q = backsteppingCharOp (extG G) (extF F) (extU u) q := by
  simp only [mem_backsteppingCharSimplex] at hq
  simp only [backsteppingCharOp_apply]
  have hq1_mem : q.1 ∈ Icc 0 1 := ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩
  have hterm1 : (∫ η in (0 : ℝ)..q.1, u (q.1 - η, η) * G η) =
      ∫ η in (0 : ℝ)..q.1, extU u (q.1 - η, η) * extG G η := by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le hq.1] at hη
    have hq_sub : (q.1 - η, η) ∈ backsteppingCharSimplex := by
      simp only [mem_backsteppingCharSimplex]
      exact ⟨sub_nonneg.mpr hη.2, hη.1, by linarith [hq1_mem.2]⟩
    have hη_mem : η ∈ Icc 0 1 := ⟨hη.1, hη.2.trans hq1_mem.2⟩
    simp only [extU, extG, retractCharSimplex_of_mem hq_sub, clampUnit_of_mem hη_mem]
  have hterm2 : G q.1 = extG G q.1 := by simp [extG, clampUnit_of_mem hq1_mem]
  have hterm3 : (∫ s in (0 : ℝ)..q.2,
        ((∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s)) =
      ∫ s in (0 : ℝ)..q.2,
        ((∫ ξ in s..(q.1 + s), extU u (q.1 + s - ξ, ξ) * extF F ξ s) - extF F (q.1 + s) s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hq.2.1] at hs
    have htri_s : (q.1 + s, s) ∈ backsteppingTriangle := by
      simp only [mem_backsteppingTriangle]
      exact ⟨hs.1, by linarith [hq.1], by linarith [hs.2, hq.2.2]⟩
    have hF_top : F (q.1 + s) s = extF F (q.1 + s) s := by
      simp [extF, retractTriangle_of_mem htri_s]
    have hinner : (∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) =
        ∫ ξ in s..(q.1 + s), extU u (q.1 + s - ξ, ξ) * extF F ξ s := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by linarith [hq.1])] at hξ
      have hξ_sim : (q.1 + s - ξ, ξ) ∈ backsteppingCharSimplex := by
        simp only [mem_backsteppingCharSimplex]
        exact ⟨sub_nonneg.mpr hξ.2, hs.1.trans hξ.1, by linarith [hs.2, hq.2.2]⟩
      have hξ_tri : (ξ, s) ∈ backsteppingTriangle := by
        simp only [mem_backsteppingTriangle]
        exact ⟨hs.1, hξ.1, hξ.2.trans (by linarith [hs.2, hq.2.2])⟩
      simp only [extU, extF, retractCharSimplex_of_mem hξ_sim, retractTriangle_of_mem hξ_tri]
      rfl
    rw [hinner, hF_top]
  rw [hterm1, hterm2, hterm3]

private lemma continuous_parametric_intervalIntegral_both {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} {Ψ : X → ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hΨ : Continuous Ψ.uncurry) :
    Continuous fun x ↦ ∫ ξ in a x..b x, Ψ x ξ := by
  have hA : Continuous fun x ↦ ∫ ξ in (0 : ℝ)..b x, Ψ x ξ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ hb
  have hB : Continuous fun x ↦ ∫ ξ in (0 : ℝ)..a x, Ψ x ξ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ ha
  have heq : (fun x ↦ ∫ ξ in a x..b x, Ψ x ξ) =
      fun x ↦ (∫ ξ in (0 : ℝ)..b x, Ψ x ξ) - ∫ ξ in (0 : ℝ)..a x, Ψ x ξ := by
    ext x
    have h1 : IntervalIntegrable (Ψ x) volume 0 (a x) :=
      (hΨ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (Ψ x) volume (a x) (b x) :=
      (hΨ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  exact heq ▸ hA.sub hB

private lemma continuous_charInnerF_ext {F : ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hu : Continuous u) :
    Continuous fun p : ℝ × ℝ ↦
      (∫ ξ in p.2..(p.1 + p.2), u (p.1 + p.2 - ξ, ξ) * F ξ p.2) - F (p.1 + p.2) p.2 := by
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun p ξ ↦ u (p.1 + p.2 - ξ, ξ) * F ξ p.2
  have hΦ : Continuous Φ.uncurry :=
    (hu.comp ((((continuous_fst.comp continuous_fst).add
      (continuous_snd.comp continuous_fst)).sub continuous_snd).prodMk continuous_snd)).mul
      (hF.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  exact (continuous_parametric_intervalIntegral_both continuous_snd
    (continuous_fst.add continuous_snd) hΦ).sub
    (hF.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd))

private lemma continuous_backsteppingCharOp_of_continuous {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hG : Continuous G) (hF : Continuous (Function.uncurry F))
    (hu : Continuous u) :
    Continuous (backsteppingCharOp G F u) := by
  let Ψ₁ : (ℝ × ℝ) → ℝ → ℝ := fun q η ↦ u (q.1 - η, η) * G η
  have hΨ₁ : Continuous Ψ₁.uncurry :=
    (hu.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
      continuous_snd)).mul (hG.comp continuous_snd)
  have h1 : Continuous fun q : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..q.1, u (q.1 - η, η) * G η :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ₁ continuous_fst
  let Ψ₃ : (ℝ × ℝ) → ℝ → ℝ := fun q s ↦
    (∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s
  have hΨ₃ : Continuous Ψ₃.uncurry :=
    (continuous_charInnerF_ext hF hu).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h3 : Continuous fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.2,
      ((∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ₃ continuous_snd
  exact (h1.sub (hG.comp continuous_fst)).add h3

/-- Continuity preservation for `backsteppingCharOp` on `backsteppingCharSimplex` under mere $C^0$
assumptions on `(G, F)`. -/
theorem continuousOn_backsteppingCharOp {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    (hu : ContinuousOn u backsteppingCharSimplex) :
    ContinuousOn (backsteppingCharOp G F u) backsteppingCharSimplex := by
  have hcont := continuous_backsteppingCharOp_of_continuous
    (continuous_extG hG) (continuous_extF hF) (continuous_extU hu)
  exact hcont.continuousOn.congr fun _ hq ↦ backsteppingCharOp_eq_ext hq

end CharOpAndRetractions

/-! ### 3. Bielecki Contraction, Existence, Uniqueness, and Characteristic Differentiability -/

section BieleckiExistence

private lemma exists_nonneg_bound_G {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1)) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ η ∈ Icc 0 1, |G η| ≤ C_G := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  exact ⟨C, (norm_nonneg (G 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩),
    fun η hη ↦ by simpa [Real.norm_eq_abs] using hC η hη⟩

private lemma exists_nonneg_bound_F {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ p ∈ backsteppingTriangle, |Function.uncurry F p| ≤ C_F := by
  obtain ⟨C, hC⟩ := isCompact_backsteppingTriangle.exists_bound_of_continuousOn hF
  exact ⟨C, (norm_nonneg _).trans (hC (0, 0) (by simp)),
    fun p hp ↦ by simpa [Real.norm_eq_abs] using hC p hp⟩

private lemma integral_exp_neg_mul_le {M a b : ℝ} (hM : 0 < M) :
    (∫ x in a..b, Real.exp (-M * x)) ≤ Real.exp (-M * a) / M := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ -Real.exp (-M * t) / M) (Real.exp (-M * x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -M * t) (-M) x := by
      simpa using (hasDerivAt_id x).const_mul (-M)
    have hexp := ((Real.hasDerivAt_exp (-M * x)).comp x hlin).neg.div_const M
    refine hexp.congr_deriv ?_; field_simp [hM.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-M * t)).intervalIntegrable a b)]
  have hpos : 0 < Real.exp (-M * b) := Real.exp_pos _
  rw [show -Real.exp (-M * b) / M - -Real.exp (-M * a) / M =
    (Real.exp (-M * a) - Real.exp (-M * b)) / M by ring]
  exact div_le_div_of_nonneg_right (by linarith) hM.le

private lemma integral_exp_mul_le {M a b : ℝ} (hM : 0 < M) :
    (∫ x in a..b, Real.exp (M * x)) ≤ Real.exp (M * b) / M := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (M * t) / M) (Real.exp (M * x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ M * t) M x := by
      simpa using (hasDerivAt_id x).const_mul M
    have hexp := ((Real.hasDerivAt_exp (M * x)).comp x hlin).div_const M
    refine hexp.congr_deriv ?_; field_simp [hM.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (M * t)).intervalIntegrable a b)]
  have hpos : 0 < Real.exp (M * a) := Real.exp_pos _
  rw [show Real.exp (M * b) / M - Real.exp (M * a) / M =
    (Real.exp (M * b) - Real.exp (M * a)) / M by ring]
  exact div_le_div_of_nonneg_right (by linarith) hM.le

private lemma bielecki_constants {C_G C_F : ℝ} (hCG : 0 ≤ C_G) (hCF : 0 ≤ C_F) :
    let M : ℝ := 3 * C_G + 3 * Real.sqrt C_F + 3
    0 < M ∧ C_G / M + C_F / M ^ 2 ≤ 1 / 2 := by
  intro M
  have hsqrt : 0 ≤ Real.sqrt C_F := Real.sqrt_nonneg C_F
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have h1 : C_G / M ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num)]; dsimp [M]; linarith
  have h2 : C_F / M ^ 2 ≤ 1 / 9 := by
    have hsq : (3 * Real.sqrt C_F) ^ 2 = 9 * C_F := by rw [mul_pow, Real.sq_sqrt hCF]; norm_num
    have hle : 3 * Real.sqrt C_F ≤ M := by dsimp [M]; linarith
    have h9 : 9 * C_F ≤ M ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) (by norm_num)]; linarith
  exact ⟨hM_pos, by linarith⟩

private lemma bielecki_diff_bound {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {C_G C_F M D : ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    (hCG : ∀ η ∈ Icc 0 1, |G η| ≤ C_G)
    (hCF : ∀ p ∈ backsteppingTriangle, |Function.uncurry F p| ≤ C_F)
    (hM_pos : 0 < M) (hD : 0 ≤ D)
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ backsteppingCharSimplex)
    (hu₂ : ContinuousOn u₂ backsteppingCharSimplex)
    (hdiff : ∀ p ∈ backsteppingCharSimplex,
      |u₁ p - u₂ p| ≤ D * Real.exp (M * (2 * p.1 + p.2)))
    {q : ℝ × ℝ} (hq : q ∈ backsteppingCharSimplex) :
    Real.exp (-M * (2 * q.1 + q.2)) * |backsteppingCharOp G F u₁ q - backsteppingCharOp G F u₂ q| ≤
      (C_G / M + C_F / M ^ 2) * D := by
  simp only [mem_backsteppingCharSimplex] at hq
  have hq1_le : q.1 ≤ 1 := by linarith [hq.2.1, hq.2.2]
  have h1_eq : (∫ η in (0 : ℝ)..q.1, u₁ (q.1 - η, η) * G η) -
      (∫ η in (0 : ℝ)..q.1, u₂ (q.1 - η, η) * G η) =
      ∫ η in (0 : ℝ)..q.1, (u₁ (q.1 - η, η) - u₂ (q.1 - η, η)) * G η := by
    have hint : ∀ u, ContinuousOn u backsteppingCharSimplex →
        IntervalIntegrable (fun η ↦ u (q.1 - η, η) * G η) volume 0 q.1 := fun u hu ↦ by
      have hc : ContinuousOn (fun η ↦ u (q.1 - η, η) * G η) (Icc 0 q.1) := by
        refine (hu.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
          fun η hη ↦ ?_).mul (hG.mono (Icc_subset_Icc_right hq1_le))
        simp only [mem_Icc] at hη; simp only [mem_backsteppingCharSimplex]
        exact ⟨sub_nonneg.mpr hη.2, hη.1, by dsimp; linarith [hq1_le]⟩
      exact (uIcc_of_le hq.1 ▸ hc).intervalIntegrable
    rw [← intervalIntegral.integral_sub (hint u₁ hu₁) (hint u₂ hu₂)]
    exact intervalIntegral.integral_congr fun η _ ↦ by ring
  have hterm1 : |(∫ η in (0 : ℝ)..q.1, u₁ (q.1 - η, η) * G η) -
      (∫ η in (0 : ℝ)..q.1, u₂ (q.1 - η, η) * G η)| ≤
      (C_G / M) * D * Real.exp (M * (2 * q.1 + q.2)) := by
    rw [h1_eq, ← Real.norm_eq_abs]
    have hpt : ∀ η ∈ Ioc (0 : ℝ) q.1,
        ‖(u₁ (q.1 - η, η) - u₂ (q.1 - η, η)) * G η‖ ≤
          (C_G * D * Real.exp (2 * M * q.1)) * Real.exp (-M * η) := fun η hη ↦ by
      have hη_mem : η ∈ Icc 0 1 := ⟨hη.1.le, hη.2.trans hq1_le⟩
      have hp_mem : (q.1 - η, η) ∈ backsteppingCharSimplex :=
        ⟨sub_nonneg.mpr hη.2, hη.1.le, by linarith [hq1_le]⟩
      have hexp : Real.exp (M * (2 * (q.1 - η) + η)) =
          Real.exp (2 * M * q.1) * Real.exp (-M * η) := by rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs, abs_mul]
      calc |u₁ (q.1 - η, η) - u₂ (q.1 - η, η)| * |G η|
          ≤ (D * Real.exp (M * (2 * (q.1 - η) + η))) * C_G :=
            mul_le_mul (hdiff _ hp_mem) (hCG η hη_mem) (abs_nonneg _) (by positivity)
        _ = (C_G * D * Real.exp (2 * M * q.1)) * Real.exp (-M * η) := by rw [hexp]; ring
    have hint_bd : IntervalIntegrable
        (fun η ↦ (C_G * D * Real.exp (2 * M * q.1)) * Real.exp (-M * η)) volume 0 q.1 :=
      (by fun_prop : Continuous fun η ↦
        (C_G * D * Real.exp (2 * M * q.1)) * Real.exp (-M * η)).intervalIntegrable _ _
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hq.1 (ae_of_all _ hpt) hint_bd
    rw [intervalIntegral.integral_const_mul] at hnorm
    have hexp_bd : (∫ η in (0 : ℝ)..q.1, Real.exp (-M * η)) ≤ 1 / M := by
      simpa using integral_exp_neg_mul_le (a := 0) (b := q.1) hM_pos
    have hmono : Real.exp (2 * M * q.1) ≤ Real.exp (M * (2 * q.1 + q.2)) :=
      Real.exp_le_exp.mpr (by nlinarith [hq.2.1, hM_pos])
    have hCG_nn : 0 ≤ C_G := (abs_nonneg (G 0)).trans (hCG 0 ⟨le_rfl, zero_le_one⟩)
    calc ‖∫ η in (0 : ℝ)..q.1, (u₁ (q.1 - η, η) - u₂ (q.1 - η, η)) * G η‖
        ≤ (C_G * D * Real.exp (2 * M * q.1)) * ∫ η in (0 : ℝ)..q.1, Real.exp (-M * η) := hnorm
      _ ≤ (C_G * D * Real.exp (2 * M * q.1)) * (1 / M) :=
          mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ ≤ (C_G * D * Real.exp (M * (2 * q.1 + q.2))) * (1 / M) := by gcongr
      _ = (C_G / M) * D * Real.exp (M * (2 * q.1 + q.2)) := by ring
  let I_u (u : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
    (∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s
  have hIu_cont : ∀ u, ContinuousOn u backsteppingCharSimplex →
      ContinuousOn (I_u u) (Icc 0 q.2) := fun u hu ↦ by
    have hint_g := (continuous_charInnerF_ext (continuous_extF hF) (continuous_extU hu)).comp
      ((continuous_const (y := q.1)).prodMk continuous_id)
    refine hint_g.continuousOn.congr fun s hs ↦ ?_
    have htri_s : (q.1 + s, s) ∈ backsteppingTriangle :=
      ⟨hs.1, by linarith [hq.1], by linarith [hs.2, hq.2.2]⟩
    have hin : (∫ ξ in s..(q.1 + s), extU u (q.1 + s - ξ, ξ) * extF F ξ s) =
        ∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * F ξ s := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by linarith [hq.1])] at hξ
      have hξ_sim : (q.1 + s - ξ, ξ) ∈ backsteppingCharSimplex :=
        ⟨sub_nonneg.mpr hξ.2, hs.1.trans hξ.1, by linarith [hs.2, hq.2.2]⟩
      have hξ_tri : (ξ, s) ∈ backsteppingTriangle :=
        ⟨hs.1, hξ.1, hξ.2.trans (by linarith [hs.2, hq.2.2])⟩
      simp [extU, extF, retractCharSimplex_of_mem hξ_sim, retractTriangle_of_mem hξ_tri]
    dsimp [I_u]
    simp only [hin]
    have hF_top : extF F (q.1 + s) s = F (q.1 + s) s := by
      simp [extF, retractTriangle_of_mem htri_s]
    rw [hF_top]
  have hterm2 : |(∫ s in (0 : ℝ)..q.2, I_u u₁ s) - (∫ s in (0 : ℝ)..q.2, I_u u₂ s)| ≤
      (C_F / M ^ 2) * D * Real.exp (M * (2 * q.1 + q.2)) := by
    have h2_eq : (∫ s in (0 : ℝ)..q.2, I_u u₁ s) - (∫ s in (0 : ℝ)..q.2, I_u u₂ s) =
        ∫ s in (0 : ℝ)..q.2, (I_u u₁ s - I_u u₂ s) :=
      (intervalIntegral.integral_sub
        ((uIcc_of_le hq.2.1 ▸ hIu_cont u₁ hu₁).intervalIntegrable)
        ((uIcc_of_le hq.2.1 ▸ hIu_cont u₂ hu₂).intervalIntegrable)).symm
    rw [h2_eq, ← Real.norm_eq_abs]
    have hCF_nn : 0 ≤ C_F := (abs_nonneg (F 0 0)).trans (hCF (0, 0) (by simp))
    have hpt_s : ∀ s ∈ Ioc (0 : ℝ) q.2,
        ‖I_u u₁ s - I_u u₂ s‖ ≤ (C_F / M * D * Real.exp (2 * M * q.1)) * Real.exp (M * s) := by
      intro s hs
      have hsub_diff : I_u u₁ s - I_u u₂ s =
          ∫ ξ in s..(q.1 + s), (u₁ (q.1 + s - ξ, ξ) - u₂ (q.1 + s - ξ, ξ)) * F ξ s := by
        have hint : ∀ u, ContinuousOn u backsteppingCharSimplex →
            IntervalIntegrable (fun ξ ↦ u (q.1 + s - ξ, ξ) * F ξ s) volume s (q.1 + s) :=
          fun u hu ↦ by
            have hc : ContinuousOn (fun ξ ↦ u (q.1 + s - ξ, ξ) * F ξ s) (Icc s (q.1 + s)) := by
              refine (hu.comp ((continuous_const.sub continuous_id).prodMk
                continuous_id).continuousOn fun ξ hξ ↦ ?_).mul
                (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦ ?_)
              · simp only [mem_Icc] at hξ; simp only [mem_backsteppingCharSimplex]
                exact ⟨sub_nonneg.mpr hξ.2, hs.1.le.trans hξ.1, by dsimp; linarith [hs.2, hq.2.2]⟩
              · simp only [mem_Icc] at hξ; simp only [mem_backsteppingTriangle]
                exact ⟨hs.1.le, hξ.1, hξ.2.trans (by linarith [hs.2, hq.2.2])⟩
            exact (uIcc_of_le (show s ≤ q.1 + s by linarith [hq.1]) ▸ hc).intervalIntegrable
        dsimp [I_u]
        rw [sub_sub_sub_cancel_right, ← intervalIntegral.integral_sub (hint u₁ hu₁) (hint u₂ hu₂)]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      rw [hsub_diff]
      have hpt_ξ : ∀ ξ ∈ Ioc s (q.1 + s),
          ‖(u₁ (q.1 + s - ξ, ξ) - u₂ (q.1 + s - ξ, ξ)) * F ξ s‖ ≤
            (C_F * D * Real.exp (M * (2 * q.1 + 2 * s))) * Real.exp (-M * ξ) := fun ξ hξ ↦ by
        have hξ_sim : (q.1 + s - ξ, ξ) ∈ backsteppingCharSimplex :=
          ⟨sub_nonneg.mpr hξ.2, hs.1.le.trans hξ.1.le, by linarith [hs.2, hq.2.2]⟩
        have hξ_tri : (ξ, s) ∈ backsteppingTriangle :=
          ⟨hs.1.le, hξ.1.le, hξ.2.trans (by linarith [hs.2, hq.2.2])⟩
        have hexp : Real.exp (M * (2 * (q.1 + s - ξ) + ξ)) =
            Real.exp (M * (2 * q.1 + 2 * s)) * Real.exp (-M * ξ) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [Real.norm_eq_abs, abs_mul]
        calc |u₁ (q.1 + s - ξ, ξ) - u₂ (q.1 + s - ξ, ξ)| * |F ξ s|
            ≤ (D * Real.exp (M * (2 * (q.1 + s - ξ) + ξ))) * C_F :=
              mul_le_mul (hdiff _ hξ_sim) (hCF (ξ, s) hξ_tri) (abs_nonneg _) (by positivity)
          _ = (C_F * D * Real.exp (M * (2 * q.1 + 2 * s))) * Real.exp (-M * ξ) := by
              rw [hexp]; ring
      have hint_bd : IntervalIntegrable
          (fun ξ ↦ (C_F * D * Real.exp (M * (2 * q.1 + 2 * s))) * Real.exp (-M * ξ))
          volume s (q.1 + s) :=
        (by fun_prop : Continuous fun ξ ↦
          (C_F * D * Real.exp (M * (2 * q.1 + 2 * s))) * Real.exp (-M * ξ)).intervalIntegrable _ _
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le
        (show s ≤ q.1 + s by linarith [hq.1]) (ae_of_all _ hpt_ξ) hint_bd
      rw [intervalIntegral.integral_const_mul] at hnorm
      have hexp_bd := integral_exp_neg_mul_le (a := s) (b := q.1 + s) hM_pos
      have hexp_combine : Real.exp (M * (2 * q.1 + 2 * s)) * (Real.exp (-M * s) / M) =
          (Real.exp (2 * M * q.1) * Real.exp (M * s)) / M := by
        rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      calc ‖∫ ξ in s..(q.1 + s), (u₁ (q.1 + s - ξ, ξ) - u₂ (q.1 + s - ξ, ξ)) * F ξ s‖
          ≤ (C_F * D * Real.exp (M * (2 * q.1 + 2 * s))) *
              ∫ ξ in s..(q.1 + s), Real.exp (-M * ξ) := hnorm
        _ ≤ (C_F * D * Real.exp (M * (2 * q.1 + 2 * s))) * (Real.exp (-M * s) / M) :=
            mul_le_mul_of_nonneg_left hexp_bd (by positivity)
        _ = (C_F / M * D * Real.exp (2 * M * q.1)) * Real.exp (M * s) := by
            rw [mul_assoc (C_F * D), hexp_combine]; ring
    have hint_bd_s : IntervalIntegrable
        (fun s ↦ (C_F / M * D * Real.exp (2 * M * q.1)) * Real.exp (M * s)) volume 0 q.2 :=
      (by fun_prop : Continuous fun s ↦
        (C_F / M * D * Real.exp (2 * M * q.1)) * Real.exp (M * s)).intervalIntegrable _ _
    have hnorm_s := intervalIntegral.norm_integral_le_of_norm_le hq.2.1 (ae_of_all _ hpt_s)
      hint_bd_s
    rw [intervalIntegral.integral_const_mul] at hnorm_s
    have hexp_bd_s := integral_exp_mul_le (a := 0) (b := q.2) hM_pos
    have hexp_comb : Real.exp (2 * M * q.1) * (Real.exp (M * q.2) / M) =
        Real.exp (M * (2 * q.1 + q.2)) / M := by
      rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
    calc ‖∫ s in (0 : ℝ)..q.2, (I_u u₁ s - I_u u₂ s)‖
        ≤ (C_F / M * D * Real.exp (2 * M * q.1)) * ∫ s in (0 : ℝ)..q.2, Real.exp (M * s) := hnorm_s
      _ ≤ (C_F / M * D * Real.exp (2 * M * q.1)) * (Real.exp (M * q.2) / M) :=
          mul_le_mul_of_nonneg_left hexp_bd_s (by positivity)
      _ = (C_F / M ^ 2) * D * Real.exp (M * (2 * q.1 + q.2)) := by
          rw [mul_assoc (C_F / M * D), hexp_comb]; ring
  have hsplit : backsteppingCharOp G F u₁ q - backsteppingCharOp G F u₂ q =
      ((∫ η in (0 : ℝ)..q.1, u₁ (q.1 - η, η) * G η) -
        (∫ η in (0 : ℝ)..q.1, u₂ (q.1 - η, η) * G η)) +
        ((∫ s in (0 : ℝ)..q.2, I_u u₁ s) - (∫ s in (0 : ℝ)..q.2, I_u u₂ s)) := by
    simp only [backsteppingCharOp_apply, I_u]; ring
  have htot : |backsteppingCharOp G F u₁ q - backsteppingCharOp G F u₂ q| ≤
      (C_G / M + C_F / M ^ 2) * D * Real.exp (M * (2 * q.1 + q.2)) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  calc Real.exp (-M * (2 * q.1 + q.2)) * |backsteppingCharOp G F u₁ q - backsteppingCharOp G F u₂ q|
      ≤ Real.exp (-M * (2 * q.1 + q.2)) *
          ((C_G / M + C_F / M ^ 2) * D * Real.exp (M * (2 * q.1 + q.2))) :=
        mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le
    _ = (C_G / M + C_F / M ^ 2) * D := by
        have hmul : Real.exp (-M * (2 * q.1 + q.2)) * Real.exp (M * (2 * q.1 + q.2)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [mul_left_comm, hmul, mul_one]

private def weightedCharOp {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    (M : ℝ) (v : C(backsteppingCharSimplex, ℝ)) :
    C(backsteppingCharSimplex, ℝ) :=
  let u_v : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (M * (2 * q.1 + q.2)) *
      v ⟨retractCharSimplex q, retractCharSimplex_mem q⟩
  have hu_v : ContinuousOn u_v backsteppingCharSimplex :=
    ((Real.continuous_exp.comp (by fun_prop)).mul
      (v.continuous.comp (continuous_retractCharSimplex.subtype_mk
        retractCharSimplex_mem))).continuousOn
  have hOp : ContinuousOn (backsteppingCharOp G F u_v) backsteppingCharSimplex :=
    continuousOn_backsteppingCharOp hG hF hu_v
  ⟨fun q ↦ Real.exp (-M * (2 * q.val.1 + q.val.2)) * backsteppingCharOp G F u_v q.val,
    (Real.continuous_exp.comp
      ((continuous_const.mul
        ((continuous_const.mul (continuous_fst.comp continuous_subtypeVal)).add
        (continuous_snd.comp continuous_subtypeVal))))).mul
      (continuousOn_iff_continuous_domRestrict.mp hOp)⟩

private instance instCompactSpaceBacksteppingCharSimplex :
    CompactSpace backsteppingCharSimplex :=
  isCompact_iff_compactSpace.mp isCompact_backsteppingCharSimplex

private lemma backsteppingCharOp_congr {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu : EqOn u₁ u₂ backsteppingCharSimplex) {q : ℝ × ℝ}
    (hq : q ∈ backsteppingCharSimplex) :
    backsteppingCharOp G F u₁ q = backsteppingCharOp G F u₂ q := by
  simp only [mem_backsteppingCharSimplex] at hq
  simp only [backsteppingCharOp_apply]
  have h1 : (∫ η in (0 : ℝ)..q.1, u₁ (q.1 - η, η) * G η) =
      ∫ η in (0 : ℝ)..q.1, u₂ (q.1 - η, η) * G η := by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le hq.1] at hη
    rw [hu ⟨sub_nonneg.mpr hη.2, hη.1, by linarith [hq.2.1, hq.2.2]⟩]
  have h2 : (∫ s in (0 : ℝ)..q.2,
        ((∫ ξ in s..(q.1 + s), u₁ (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s)) =
      ∫ s in (0 : ℝ)..q.2,
        ((∫ ξ in s..(q.1 + s), u₂ (q.1 + s - ξ, ξ) * F ξ s) - F (q.1 + s) s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hq.2.1] at hs
    congr 1
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by linarith [hq.1])] at hξ
    rw [hu ⟨sub_nonneg.mpr hξ.2, hs.1.trans hξ.1, by linarith [hs.2, hq.2.2]⟩]
  rw [h1, h2]

private lemma weightedCharOp_contracting {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {C_G C_F : ℝ} (hCG0 : 0 ≤ C_G) (hCF0 : 0 ≤ C_F)
    (hCG : ∀ η ∈ Icc 0 1, |G η| ≤ C_G)
    (hCF : ∀ p ∈ backsteppingTriangle, |Function.uncurry F p| ≤ C_F) :
    ContractingWith (1 / 2 : ℝ≥0)
      (weightedCharOp hG hF (3 * C_G + 3 * Real.sqrt C_F + 3)) := by
  set M : ℝ := 3 * C_G + 3 * Real.sqrt C_F + 3
  obtain ⟨hM_pos, hcontr⟩ := bielecki_constants hCG0 hCF0
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
  intro ⟨q, hq⟩
  let u₁ : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (M * (2 * p.1 + p.2)) * v₁ ⟨retractCharSimplex p, retractCharSimplex_mem p⟩
  let u₂ : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (M * (2 * p.1 + p.2)) * v₂ ⟨retractCharSimplex p, retractCharSimplex_mem p⟩
  have hu₁ : ContinuousOn u₁ backsteppingCharSimplex :=
    ((Real.continuous_exp.comp (by fun_prop)).mul
      (v₁.continuous.comp (continuous_retractCharSimplex.subtype_mk
        retractCharSimplex_mem))).continuousOn
  have hu₂ : ContinuousOn u₂ backsteppingCharSimplex :=
    ((Real.continuous_exp.comp (by fun_prop)).mul
      (v₂.continuous.comp (continuous_retractCharSimplex.subtype_mk
        retractCharSimplex_mem))).continuousOn
  have hdiff : ∀ p ∈ backsteppingCharSimplex,
      |u₁ p - u₂ p| ≤ dist v₁ v₂ * Real.exp (M * (2 * p.1 + p.2)) := fun p _ ↦ by
    have hpt := ContinuousMap.dist_apply_le_dist (f := v₁) (g := v₂)
      ⟨retractCharSimplex p, retractCharSimplex_mem p⟩
    rw [Real.dist_eq] at hpt
    have hsub : u₁ p - u₂ p =
        Real.exp (M * (2 * p.1 + p.2)) *
          (v₁ ⟨retractCharSimplex p, retractCharSimplex_mem p⟩ -
            v₂ ⟨retractCharSimplex p, retractCharSimplex_mem p⟩) := by
      dsimp [u₁, u₂]; ring
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (dist v₁ v₂)]
    exact mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
  have hbd := bielecki_diff_bound hG hF hCG hCF hM_pos dist_nonneg hu₁ hu₂ hdiff hq
  rw [Real.dist_eq]
  have hsub_op : (weightedCharOp hG hF M v₁) ⟨q, hq⟩ - (weightedCharOp hG hF M v₂) ⟨q, hq⟩ =
      Real.exp (-M * (2 * q.1 + q.2)) *
        (backsteppingCharOp G F u₁ q - backsteppingCharOp G F u₂ q) := by
    simp only [weightedCharOp, ContinuousMap.coe_mk]; ring
  rw [hsub_op, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact hbd.trans (mul_le_mul_of_nonneg_right hcontr dist_nonneg)

private noncomputable def bieleckiCG {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1)) : ℝ :=
  Classical.choose (exists_nonneg_bound_G hG)

private noncomputable def bieleckiCF {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) : ℝ :=
  Classical.choose (exists_nonneg_bound_F hF)

private noncomputable def bieleckiWeightM {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) : ℝ :=
  3 * bieleckiCG hG + 3 * Real.sqrt (bieleckiCF hF) + 3

private lemma bielecki_contracting {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    ContractingWith (1 / 2 : ℝ≥0) (weightedCharOp hG hF (bieleckiWeightM hG hF)) := by
  have hCG_spec := Classical.choose_spec (exists_nonneg_bound_G hG)
  have hCF_spec := Classical.choose_spec (exists_nonneg_bound_F hF)
  exact weightedCharOp_contracting hG hF hCG_spec.1 hCF_spec.1 hCG_spec.2 hCF_spec.2

private noncomputable def backsteppingCharFixed {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    C(backsteppingCharSimplex, ℝ) :=
  have _ : Nonempty C(backsteppingCharSimplex, ℝ) :=
    ⟨ContinuousMap.const backsteppingCharSimplex 0⟩
  (bielecki_contracting hG hF).fixedPoint (weightedCharOp hG hF (bieleckiWeightM hG hF))

/-- Characteristic backstepping kernel $\tilde{k}(\alpha, \beta)$ constructed via weighted Picard
iteration in $C(\Delta, \mathbb{R})$ with Bielecki weight $\exp(M(2\alpha + \beta))$
($M = 3 C_G + 3\sqrt{C_F} + 3$), extended by $0$ outside $\Delta$. -/
noncomputable def backsteppingCharKernel (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  @dite ℝ (ContinuousOn G (Icc 0 1) ∧ ContinuousOn (Function.uncurry F) backsteppingTriangle)
    (Classical.propDecidable _)
    (fun h ↦ @dite ℝ (q ∈ backsteppingCharSimplex) (Classical.propDecidable _)
      (fun hq ↦ Real.exp (bieleckiWeightM h.1 h.2 * (2 * q.1 + q.2)) *
        backsteppingCharFixed h.1 h.2 ⟨q, hq⟩)
      (fun _ ↦ 0))
    (fun _ ↦ 0)

private lemma backsteppingCharKernel_eq_of_mem {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {q : ℝ × ℝ} (hq : q ∈ backsteppingCharSimplex) :
    backsteppingCharKernel G F q =
      Real.exp (bieleckiWeightM hG hF * (2 * q.1 + q.2)) *
        backsteppingCharFixed hG hF ⟨q, hq⟩ := by
  classical
  simp only [backsteppingCharKernel]
  split_ifs with h1
  · rfl
  · exact absurd ⟨hG, hF⟩ h1

/-- Outside `backsteppingCharSimplex`, `backsteppingCharKernel G F` vanishes identically. -/
theorem backsteppingCharKernel_eq_zero_of_not_mem (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    {q : ℝ × ℝ} (hq : q ∉ backsteppingCharSimplex) :
    backsteppingCharKernel G F q = 0 := by
  classical
  simp only [backsteppingCharKernel]
  split_ifs <;> rfl

/-- Joint continuity of `backsteppingCharKernel G F` on `backsteppingCharSimplex` under mere $C^0$
assumptions on `(G, F)`. -/
theorem continuousOn_backsteppingCharKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    ContinuousOn (backsteppingCharKernel G F) backsteppingCharSimplex := by
  have hcont_sub : Continuous (fun q : backsteppingCharSimplex ↦
      Real.exp (bieleckiWeightM hG hF * (2 * q.val.1 + q.val.2)) *
        backsteppingCharFixed hG hF q) :=
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul
      (continuous_fst.comp continuous_subtypeVal)).add
      (continuous_snd.comp continuous_subtypeVal)))).mul
      (backsteppingCharFixed hG hF).continuous
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont_sub.congr fun q ↦ ?_
  rw [Set.domRestrict_apply, backsteppingCharKernel_eq_of_mem hG hF q.property]

/-- Existence: `backsteppingCharKernel G F` satisfies `IsBacksteppingCharKernelSol G F` whenever
`G` is continuous on `[0, 1]` and `F` is continuous on `backsteppingTriangle`. -/
theorem isBacksteppingCharKernelSol_backsteppingCharKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    IsBacksteppingCharKernelSol G F (backsteppingCharKernel G F) := by
  refine ⟨continuousOn_backsteppingCharKernel hG hF, fun q hq ↦ ?_⟩
  have hfix : weightedCharOp hG hF (bieleckiWeightM hG hF) (backsteppingCharFixed hG hF) =
      backsteppingCharFixed hG hF :=
    (bielecki_contracting hG hF).fixedPoint_isFixedPt
  have hpt := DFunLike.congr_fun hfix ⟨q, hq⟩
  set M := bieleckiWeightM hG hF
  let u_v : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (M * (2 * p.1 + p.2)) *
      backsteppingCharFixed hG hF ⟨retractCharSimplex p, retractCharSimplex_mem p⟩
  have heq_u : EqOn u_v (backsteppingCharKernel G F) backsteppingCharSimplex := fun p hp ↦ by
    simp only [u_v, retractCharSimplex_of_mem hp, M]
    exact (backsteppingCharKernel_eq_of_mem hG hF hp).symm
  have hop_eq := backsteppingCharOp_congr (G := G) (F := F) heq_u hq
  rw [backsteppingCharKernel_eq_of_mem hG hF hq, ← hpt]
  simp only [weightedCharOp, ContinuousMap.coe_mk]
  have hcancel : Real.exp (M * (2 * q.1 + q.2)) * Real.exp (-M * (2 * q.1 + q.2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [← mul_assoc, hcancel, one_mul, hop_eq]

/-- Uniqueness: any two continuous solutions of the characteristic backstepping integral equation on
`backsteppingCharSimplex` agree throughout `backsteppingCharSimplex`. -/
theorem IsBacksteppingCharKernelSol.eqOn {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : IsBacksteppingCharKernelSol G F u₁)
    (hu₂ : IsBacksteppingCharKernelSol G F u₂) :
    EqOn u₁ u₂ backsteppingCharSimplex := by
  have hfixed : ∀ {u : ℝ × ℝ → ℝ}, IsBacksteppingCharKernelSol G F u →
      EqOn u (backsteppingCharKernel G F) backsteppingCharSimplex := fun {u} hu ↦ by
    set M := bieleckiWeightM hG hF
    let v : C(backsteppingCharSimplex, ℝ) :=
      ⟨fun q ↦ Real.exp (-M * (2 * q.val.1 + q.val.2)) * u q.val,
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul
          (continuous_fst.comp continuous_subtypeVal)).add
          (continuous_snd.comp continuous_subtypeVal)))).mul
          (continuousOn_iff_continuous_domRestrict.mp hu.1)⟩
    have hv_fix : Function.IsFixedPt (weightedCharOp hG hF M) v := by
      ext ⟨q, hq⟩
      simp only [weightedCharOp, ContinuousMap.coe_mk, v]
      let u_v : ℝ × ℝ → ℝ := fun p ↦
        Real.exp (M * (2 * p.1 + p.2)) * v ⟨retractCharSimplex p, retractCharSimplex_mem p⟩
      have heq_u : EqOn u_v u backsteppingCharSimplex := fun p hp ↦ by
        simp only [u_v, retractCharSimplex_of_mem hp, v, ContinuousMap.coe_mk]
        have hc : Real.exp (M * (2 * p.1 + p.2)) * Real.exp (-M * (2 * p.1 + p.2)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [← mul_assoc, hc, one_mul]
      change Real.exp (-M * (2 * q.1 + q.2)) * backsteppingCharOp G F u_v q =
        Real.exp (-M * (2 * q.1 + q.2)) * u q
      rw [backsteppingCharOp_congr heq_u hq, ← hu.2 q hq]
    have hv_eq : v = backsteppingCharFixed hG hF :=
      (bielecki_contracting hG hF).fixedPoint_unique hv_fix
    intro q hq
    have hq_eq := DFunLike.congr_fun hv_eq ⟨q, hq⟩
    rw [backsteppingCharKernel_eq_of_mem hG hF hq, ← hq_eq]
    simp only [v, ContinuousMap.coe_mk]
    have hc : Real.exp (M * (2 * q.1 + q.2)) * Real.exp (-M * (2 * q.1 + q.2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [← mul_assoc, hc, one_mul]
  intro q hq
  rw [hfixed hu₁ hq, hfixed hu₂ hq]

/-- Evaluation of `backsteppingCharKernel G F` on the boundary $\beta = 0$. -/
theorem backsteppingCharKernel_zero_snd {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {α : ℝ} (hα : α ∈ Icc 0 1) :
    backsteppingCharKernel G F (α, 0) =
      (∫ η in (0 : ℝ)..α, backsteppingCharKernel G F (α - η, η) * G η) - G α := by
  have hmem : (α, (0 : ℝ)) ∈ backsteppingCharSimplex :=
    ⟨hα.1, le_rfl, by linarith [hα.2]⟩
  simpa [backsteppingCharOp_apply] using
    (isBacksteppingCharKernelSol_backsteppingCharKernel hG hF).2 (α, 0) hmem

/-- Relative $\beta$-differentiability of `backsteppingCharKernel G F (α, ·)` on $[0, 1 - \alpha]$
under mere $C^0$ assumptions on `(G, F)`. -/
theorem hasDerivWithinAt_snd_backsteppingCharKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {α β : ℝ} (hα : α ∈ Icc 0 1) (hβ : β ∈ Icc 0 (1 - α)) :
    HasDerivWithinAt (fun s ↦ backsteppingCharKernel G F (α, s))
      ((∫ ξ in β..(α + β), backsteppingCharKernel G F (α + β - ξ, ξ) * F ξ β) - F (α + β) β)
      (Icc 0 (1 - α)) β := by
  let kT' := extU (backsteppingCharKernel G F)
  let F' := extF F
  let C0 : ℝ := (∫ η in (0 : ℝ)..α, backsteppingCharKernel G F (α - η, η) * G η) - G α
  let g' : ℝ → ℝ := fun s ↦
    (∫ ξ in s..(α + s), kT' (α + s - ξ, ξ) * F' ξ s) - F' (α + s) s
  have hg'_cont : Continuous g' :=
    (continuous_charInnerF_ext (continuous_extF hF)
      (continuous_extU (continuousOn_backsteppingCharKernel hG hF))).comp
      (continuous_const.prodMk continuous_id)
  have hg'_eq : ∀ s ∈ Icc 0 (1 - α), g' s =
      (∫ ξ in s..(α + s), backsteppingCharKernel G F (α + s - ξ, ξ) * F ξ s) - F (α + s) s := by
    intro s hs
    have htri_top : (α + s, s) ∈ backsteppingTriangle :=
      ⟨hs.1, by linarith [hα.1], by linarith [hs.2]⟩
    have hin : (∫ ξ in s..(α + s), kT' (α + s - ξ, ξ) * F' ξ s) =
        ∫ ξ in s..(α + s), backsteppingCharKernel G F (α + s - ξ, ξ) * F ξ s := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by linarith [hα.1])] at hξ
      have hξ_sim : (α + s - ξ, ξ) ∈ backsteppingCharSimplex :=
        ⟨sub_nonneg.mpr hξ.2, hs.1.trans hξ.1, by linarith [hs.2]⟩
      have hξ_tri : (ξ, s) ∈ backsteppingTriangle :=
        ⟨hs.1, hξ.1, hξ.2.trans (by linarith [hs.2])⟩
      simp [kT', F', extU, extF, retractCharSimplex_of_mem hξ_sim, retractTriangle_of_mem hξ_tri]
    dsimp [g']
    rw [hin]
    simp [F', extF, retractTriangle_of_mem htri_top]
  have hval_eq : ∀ s ∈ Icc 0 (1 - α),
      backsteppingCharKernel G F (α, s) = C0 + ∫ τ in (0 : ℝ)..s, g' τ := by
    intro s hs
    have hsol := (isBacksteppingCharKernelSol_backsteppingCharKernel hG hF).2 (α, s)
      ⟨hα.1, hs.1, by linarith [hs.2]⟩
    rw [hsol, backsteppingCharOp_apply]
    have hint_eq : (∫ τ in (0 : ℝ)..s,
          ((∫ ξ in τ..(α + τ), backsteppingCharKernel G F (α + τ - ξ, ξ) * F ξ τ) -
            F (α + τ) τ)) =
        ∫ τ in (0 : ℝ)..s, g' τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hs.1] at hτ
      exact (hg'_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩).symm
    rw [hint_eq]
  have hd : HasDerivAt (fun s ↦ C0 + ∫ τ in (0 : ℝ)..s, g' τ) (g' β) β :=
    (intervalIntegral.integral_hasDerivAt_right (hg'_cont.intervalIntegrable 0 β)
      hg'_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg'_cont.continuousAt).const_add C0
  rw [← hg'_eq β hβ]
  exact hd.hasDerivWithinAt.congr hval_eq (hval_eq β hβ)

end BieleckiExistence

/-! ### 4. Triangular Backstepping Kernel and Integral Solvability -/

section TriangleKernel

/-- The backstepping kernel $k(\sigma, y) = \tilde{k}(\sigma - y, y)$ on the triangular domain
$\mathcal{T} = \{(\sigma, y) : 0 \le y \le \sigma \le 1\}$. -/
@[expose] noncomputable def backsteppingKernel (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  backsteppingCharKernel G F (p.1 - p.2, p.2)

/-- Definitional equation for `backsteppingKernel`. -/
theorem backsteppingKernel_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    backsteppingKernel G F = fun p ↦ backsteppingCharKernel G F (p.1 - p.2, p.2) := rfl

/-- Evaluation formula for `backsteppingKernel`. -/
@[simp, grind =]
theorem backsteppingKernel_apply (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    backsteppingKernel G F p = backsteppingCharKernel G F (p.1 - p.2, p.2) := rfl

/-- Joint continuity of `backsteppingKernel G F` on `backsteppingTriangle` under mere $C^0$
assumptions on `(G, F)`. -/
theorem continuousOn_backsteppingKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    ContinuousOn (backsteppingKernel G F) backsteppingTriangle :=
  (continuousOn_backsteppingCharKernel hG hF).comp
    continuous_backsteppingTriangleToChar.continuousOn mapsTo_backsteppingTriangleToChar

/-- Boundary integral equation for `backsteppingKernel G F` along $y = 0$:
$$
  k(\sigma, 0) = \int_0^\sigma k(\sigma, y)\,G(y)\,\mathrm{d}y - G(\sigma)
  \qquad (\sigma \in [0, 1]).
$$ -/
theorem backsteppingKernel_zero_snd {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {σ : ℝ} (hσ : σ ∈ Icc 0 1) :
    backsteppingKernel G F (σ, 0) =
      (∫ y in (0 : ℝ)..σ, backsteppingKernel G F (σ, y) * G y) - G σ := by
  simp only [backsteppingKernel_apply, sub_zero]
  exact backsteppingCharKernel_zero_snd hG hF hσ

/-- Predicate expressing that `k : ℝ × ℝ → ℝ` is continuous on `backsteppingTriangle` and its
characteristic pullback $q \mapsto k(q_1 + q_2, q_2)$ satisfies
`IsBacksteppingCharKernelSol G F`. -/
@[expose] def IsBacksteppingKernelIntegralSol (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (k : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn k backsteppingTriangle ∧
    IsBacksteppingCharKernelSol G F (fun q ↦ k (q.1 + q.2, q.2))

/-- Definitional equation for `IsBacksteppingKernelIntegralSol`. -/
theorem isBacksteppingKernelIntegralSol_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (k : ℝ × ℝ → ℝ) :
    IsBacksteppingKernelIntegralSol G F k =
      (ContinuousOn k backsteppingTriangle ∧
        IsBacksteppingCharKernelSol G F (fun q ↦ k (q.1 + q.2, q.2))) := rfl

/-- Equivalence characterization for `IsBacksteppingKernelIntegralSol`. -/
@[simp, grind =]
theorem isBacksteppingKernelIntegralSol_iff {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {k : ℝ × ℝ → ℝ} :
    IsBacksteppingKernelIntegralSol G F k ↔
      ContinuousOn k backsteppingTriangle ∧
        IsBacksteppingCharKernelSol G F (fun q ↦ k (q.1 + q.2, q.2)) := Iff.rfl

/-- `backsteppingKernel G F` solves `IsBacksteppingKernelIntegralSol G F`. -/
theorem isBacksteppingKernelIntegralSol_backsteppingKernel {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    IsBacksteppingKernelIntegralSol G F (backsteppingKernel G F) := by
  refine ⟨continuousOn_backsteppingKernel hG hF, ?_⟩
  have heq : (fun q : ℝ × ℝ ↦ backsteppingKernel G F (q.1 + q.2, q.2)) =
      backsteppingCharKernel G F := by
    ext q
    simp [backsteppingKernel_apply]
  rw [heq]
  exact isBacksteppingCharKernelSol_backsteppingCharKernel hG hF

/-- Uniqueness of triangular backstepping integral solutions on `backsteppingTriangle`. -/
theorem IsBacksteppingKernelIntegralSol.eqOn {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {k₁ k₂ : ℝ × ℝ → ℝ}
    (hk₁ : IsBacksteppingKernelIntegralSol G F k₁)
    (hk₂ : IsBacksteppingKernelIntegralSol G F k₂) :
    EqOn k₁ k₂ backsteppingTriangle := by
  have hchar := hk₁.2.eqOn hG hF hk₂.2
  intro p hp
  have hq := hchar (mapsTo_backsteppingTriangleToChar hp)
  simpa only [backsteppingTriangleToChar_apply, sub_add_cancel] using hq

end TriangleKernel


end BacksteppingKernel
