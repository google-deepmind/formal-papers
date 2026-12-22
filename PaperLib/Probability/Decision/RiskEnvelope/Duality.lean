/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Probability.Decision.RiskEnvelope.Basic

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Fenchel–Perspective Duality and Exact Dual Attainment for Coherent Risk Measures

This module develops Fenchel–perspective strong duality and exact dual attainment for finite-state
convex risk-envelope generators `g : (ι → ℝ) → EReal`. Pairing `ι → ℝ` with itself via the
canonical Euclidean dot product `PaperLib.ProbabilityTheory.RiskEnvelope.dotPairing`, it
establishes the Fenchel–Moreau biconjugacy `(g⋆)⋆ = g` for generators, identifies the recession
function of `g⋆` with the support function of `dom(g)`, defines the closed perspective extension
`PaperLib.ProbabilityTheory.RiskEnvelope.closedPerspective`, proves weak duality and 2D
Hahn–Banach Lagrange multiplier separation, derives unconditional strong duality, and proves exact
dual attainment under either ambient neighborhood boundedness or simplex-supported domains.

## Main declarations

All declarations below reside in `namespace PaperLib.ProbabilityTheory.RiskEnvelope`.

* `PaperLib.ProbabilityTheory.RiskEnvelope.dotPairing`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.toStrongDualDot`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.fromStrongDualDot`: canonical Euclidean bilinear
  pairing on `ι → ℝ` and mutual-inverse identification with `StrongDual ℝ (ι → ℝ)`.
* `PaperLib.ProbabilityTheory.RiskEnvelope.fenchelConjugate_dotPairing_eq_topDualPairing`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.fenchelConjugate_topDualPairing_eq_dotPairing`:
  conjugate bridges to `topDualPairing`.
* `PaperLib.ProbabilityTheory.RiskEnvelope.IsGenerator.isProper_fenchelConjugate`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.convex_epigraph_fenchelConjugate_dotPairing`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.lowerSemicontinuous_fenchelConjugate_dotPairing`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.IsGenerator.fenchelConjugate_fenchelConjugate`:
  Fenchel–Moreau regularity and biconjugacy for risk-envelope generators.
* `PaperLib.ProbabilityTheory.RiskEnvelope.closedPerspective`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.closedPerspective_zero_zero`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.recessionFun_fenchelConjugate_eq_sSup`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.convex_epigraph_closedPerspective`: closed perspective
  extension, support-function recession formula, and joint epigraph convexity.
* `PaperLib.ProbabilityTheory.RiskEnvelope.coe_riskMeasure_le_closedPerspective_sub`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.coe_riskMeasure_le_mul_fenchelConjugate_sub`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.exists_nonneg_riskMeasure_eq_sSup_sub_mul`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.coe_riskMeasure_eq_iInf_pos_sSup_sub_mul`: weak duality,
  nonnegative Slater multiplier separation, and positive-multiplier inf-sup duality.
* `PaperLib.ProbabilityTheory.RiskEnvelope.coe_riskMeasure_eq_sInf_posPerspective`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.coe_riskMeasure_eq_sInf_closedPerspective`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.exists_closedPerspective_attainment_of_eventually_le`,
  and `RiskEnvelope.exists_closedPerspective_attainment_of_dom_subset_isProbDist`: strong
  Fenchel–perspective duality and exact dual attainment under ambient neighborhood boundedness
  or simplex-supported effective domain.
* `PaperLib.ProbabilityTheory.RiskEnvelope.exists_closedPerspective_attainment_fin2_pos`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.exists_closedPerspective_attainment_fin2_zero`,
  and `RiskEnvelope.exists_closedPerspective_attainment_dom_subset_isProbDist_fin2`: `Fin 2`
  witnesses for positive-`λ`, `λ = 0` boundary, and simplex-supported attainment.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer, 2001,
  doi:10.1007/978-3-642-56468-0.
* A. Philpott, V. de Matos, and E. Finardi, *On solving multistage stochastic programs with
  coherent risk measures*, Operations Research **61** (2013), no. 4, 957–970,
  doi:10.1287/opre.2013.1175.
* F. Riedel, *Dynamic coherent risk measures*, Stochastic Processes and their Applications **112**
  (2004), no. 2, 185–200, doi:10.1016/j.spa.2004.03.004.
* A. Ruszczyński and A. Shapiro, *Optimization of convex risk functions*, Mathematics of
  Operations Research **31** (2006), no. 3, 433–452, doi:10.1287/moor.1050.0186.
* B. Simon, *Convexity*, Cambridge University Press, 2011, doi:10.1017/cbo9780511910135.
* Yue Yu, Zhenyu Gao, Sarah H. Q. Li, Qinshuang Wei, John-Paul Clarke, et al., *Alpha-Fair
  Routing in Urban Air Mobility with Risk-Aware Constraints*, arXiv:2310.00135 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib.ProbabilityTheory.RiskEnvelope

open _root_.ProbabilityTheory

section StrongDualCoord

variable {ι : Type*}

/-- Coordinate representation of a continuous linear functional `ℓ : StrongDual ℝ (ι → ℝ)` via
evaluation on standard basis vectors `Pi.single i 1`. -/
@[expose]
def fromStrongDualDot (ℓ : StrongDual ℝ (ι → ℝ)) : ι → ℝ := by
  classical exact fun i ↦ ℓ (Pi.single i (1 : ℝ))

/-- Unfolding formula for `PaperLib.ProbabilityTheory.RiskEnvelope.fromStrongDualDot`. -/
lemma fromStrongDualDot_def [DecidableEq ι] (ℓ : StrongDual ℝ (ι → ℝ)) :
    fromStrongDualDot ℓ = fun i ↦ ℓ (Pi.single i (1 : ℝ)) := by
  ext i; dsimp only [fromStrongDualDot]; congr 1; ext j; simp [Pi.single_apply]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.fromStrongDualDot`. -/
@[grind =]
lemma fromStrongDualDot_apply [DecidableEq ι] (ℓ : StrongDual ℝ (ι → ℝ)) (i : ι) :
    fromStrongDualDot ℓ i = ℓ (Pi.single i (1 : ℝ)) := by rw [fromStrongDualDot_def]

end StrongDualCoord

section DotPairingAndDual

/-- Canonical Euclidean dot-product pairing `(x, y) ↦ ∑ i, x i * y i` on `ι → ℝ`. -/
@[expose]
def dotPairing (ι : Type*) [Fintype ι] : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∑ i, x i * y i)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum])

/-- Unfolding formula for `PaperLib.ProbabilityTheory.RiskEnvelope.dotPairing`. -/
lemma dotPairing_def (ι : Type*) [Fintype ι] :
    (fun x y ↦ dotPairing ι x y) = fun x y ↦ ∑ i, x i * y i := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.dotPairing`. -/
@[grind =]
lemma dotPairing_apply (ι : Type*) [Fintype ι] (x y : ι → ℝ) :
    dotPairing ι x y = ∑ i, x i * y i := rfl

/-- Flipping `PaperLib.ProbabilityTheory.RiskEnvelope.dotPairing` yields itself. -/
@[simp, grind =]
lemma dotPairing_flip (ι : Type*) [Fintype ι] :
    (dotPairing ι).flip = dotPairing ι :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [dotPairing_apply, mul_comm]

/-- Symmetry of `PaperLib.ProbabilityTheory.RiskEnvelope.dotPairing`. -/
lemma dotPairing_comm (ι : Type*) [Fintype ι] (x y : ι → ℝ) :
    dotPairing ι x y = dotPairing ι y x := by simp [dotPairing_apply, mul_comm]

variable {ι : Type*} [Fintype ι]

/-- Continuous linear functional `x ↦ ∑ i, x i * y i` on `ι → ℝ` associated to `y : ι → ℝ`. -/
@[expose]
def toStrongDualDot (y : ι → ℝ) : StrongDual ℝ (ι → ℝ) where
  toLinearMap := (dotPairing ι).flip y
  cont := by
    change Continuous fun x : ι → ℝ ↦ dotPairing ι x y
    simp only [dotPairing_apply]; fun_prop

/-- Linear-map unfolding formula for `PaperLib.ProbabilityTheory.RiskEnvelope.toStrongDualDot`. -/
lemma toStrongDualDot_def (y : ι → ℝ) :
    (toStrongDualDot y).toLinearMap = (dotPairing ι).flip y := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.toStrongDualDot`. -/
@[grind =]
lemma toStrongDualDot_apply (y x : ι → ℝ) :
    toStrongDualDot y x = ∑ i, x i * y i := by
  change dotPairing ι x y = ∑ i, x i * y i; rw [dotPairing_apply]

/-- Left-inverse identity: `fromStrongDualDot (toStrongDualDot y) = y`. -/
@[simp, grind =]
theorem fromStrongDualDot_toStrongDualDot (y : ι → ℝ) :
    fromStrongDualDot (toStrongDualDot y) = y := by
  classical
  ext i; simp [fromStrongDualDot_apply, toStrongDualDot_apply, Pi.single_apply]

/-- Right-inverse identity: `toStrongDualDot (fromStrongDualDot ℓ) = ℓ`. -/
@[simp, grind =]
theorem toStrongDualDot_fromStrongDualDot (ℓ : StrongDual ℝ (ι → ℝ)) :
    toStrongDualDot (fromStrongDualDot ℓ) = ℓ := by
  classical
  ext x
  have hdecomp : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc toStrongDualDot (fromStrongDualDot ℓ) x
      = ∑ i : ι, x i * ℓ (Pi.single i (1 : ℝ)) := by
          simp [toStrongDualDot_apply, fromStrongDualDot_apply]
    _ = ℓ (∑ i : ι, x i • Pi.single i (1 : ℝ)) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = ℓ x := by rw [← hdecomp]

/-- Relates the `dotPairing ι` Fenchel conjugate at `y : ι → ℝ` to the `topDualPairing` Fenchel
conjugate at `toStrongDualDot y`. -/
theorem fenchelConjugate_dotPairing_eq_topDualPairing (f : (ι → ℝ) → EReal) (y : ι → ℝ) :
    TauCeti.fenchelConjugate (dotPairing ι) f y =
      TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip f (toStrongDualDot y) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun q ↦ by
    simp [LinearMap.flip_apply, topDualPairing_apply, dotPairing_apply, toStrongDualDot_apply]

/-- Relates the `topDualPairing` Fenchel conjugate at `ℓ : StrongDual ℝ (ι → ℝ)` to the
`dotPairing ι` Fenchel conjugate at `fromStrongDualDot ℓ`. -/
theorem fenchelConjugate_topDualPairing_eq_dotPairing (f : (ι → ℝ) → EReal)
    (ℓ : StrongDual ℝ (ι → ℝ)) :
    TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip f ℓ =
      TauCeti.fenchelConjugate (dotPairing ι) f (fromStrongDualDot ℓ) := by
  conv_lhs => rw [← toStrongDualDot_fromStrongDualDot ℓ]
  exact (fenchelConjugate_dotPairing_eq_topDualPairing f (fromStrongDualDot ℓ)).symm

private lemma fenchelConjugate_biconj_eq_self {f : (ι → ℝ) → EReal}
    (hconv : Convex ℝ {p : (ι → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ q, f q ≠ ⊥) :
    TauCeti.fenchelConjugate (dotPairing ι) (TauCeti.fenchelConjugate (dotPairing ι) f) = f := by
  have hrep : ∀ ℓ : (ι → ℝ) →L[ℝ] ℝ, ∃ y : ι → ℝ, ∀ x : ι → ℝ, dotPairing ι x y = ℓ x :=
    fun ℓ ↦ ⟨fromStrongDualDot ℓ, fun x ↦ by
      have hval := DFunLike.congr_fun (toStrongDualDot_fromStrongDualDot ℓ) x
      rwa [toStrongDualDot_apply, ← dotPairing_apply] at hval⟩
  have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hrep hconv hlsc hbot
  rwa [dotPairing_flip] at h

private lemma isProper_fenchelConjugate_of_convex_lsc {f : (ι → ℝ) → EReal}
    (hf : TauCeti.IsProper f) (hconv : Convex ℝ {p : (ι → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) :
    TauCeti.IsProper (TauCeti.fenchelConjugate (dotPairing ι) f) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun w ↦ ?_, ?_⟩
  · obtain ⟨_, hq₀⟩ := hf.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (dotPairing ι) hq₀ w
  · by_contra! htop
    have hconst : TauCeti.fenchelConjugate (dotPairing ι) f = ⊤ := funext htop
    have hbiconj := congrFun (fenchelConjugate_biconj_eq_self hconv hlsc hf.ne_bot) 0
    rw [hconst, TauCeti.fenchelConjugate_top] at hbiconj
    exact hf.ne_bot 0 hbiconj.symm

/-- Fenchel–Moreau biconjugacy `(g⋆)⋆ = g` for any risk-envelope generator `g`. -/
theorem IsGenerator.fenchelConjugate_fenchelConjugate {g : (ι → ℝ) → EReal}
    (hg : IsGenerator g) :
    TauCeti.fenchelConjugate (dotPairing ι) (TauCeti.fenchelConjugate (dotPairing ι) g) = g :=
  fenchelConjugate_biconj_eq_self hg.convex_epigraph hg.lowerSemicontinuous hg.ne_bot

/-- The Legendre–Fenchel conjugate `g⋆` of a risk-envelope generator `g` is proper. -/
theorem IsGenerator.isProper_fenchelConjugate {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    TauCeti.IsProper (TauCeti.fenchelConjugate (dotPairing ι) g) :=
  isProper_fenchelConjugate_of_convex_lsc hg.isProper hg.convex_epigraph hg.lowerSemicontinuous

/-- The Legendre–Fenchel conjugate `g⋆` wrt `dotPairing ι` has convex real epigraph. -/
theorem convex_epigraph_fenchelConjugate_dotPairing (g : (ι → ℝ) → EReal) :
    Convex ℝ {p : (ι → ℝ) × ℝ |
      TauCeti.fenchelConjugate (dotPairing ι) g p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (dotPairing ι) g

/-- The Legendre–Fenchel conjugate `g⋆` wrt `dotPairing ι` is lower semicontinuous on
`ι → ℝ`. -/
theorem lowerSemicontinuous_fenchelConjugate_dotPairing (g : (ι → ℝ) → EReal) :
    LowerSemicontinuous (TauCeti.fenchelConjugate (dotPairing ι) g) :=
  TauCeti.lowerSemicontinuous_fenchelConjugate (dotPairing ι) (fun x ↦ by
    change Continuous fun y : ι → ℝ ↦ dotPairing ι x y
    simp only [dotPairing_apply]
    fun_prop) g

end DotPairingAndDual

section ClosedPerspective

variable {ι : Type*}

/-- Closed perspective extension $\widetilde{P}_f(w, \lambda)$ of `f : (ι → ℝ) → EReal`,
equal to `TauCeti.erealPerspective f (w, lam)` on `0 < lam`, `TauCeti.recessionFun f w` at
`lam = 0`, and `⊤` for `lam < 0`. -/
@[expose]
def closedPerspective (f : (ι → ℝ) → EReal) (w : ι → ℝ) (lam : ℝ) : EReal :=
  if 0 < lam then TauCeti.erealPerspective f (w, lam)
  else if lam = 0 then TauCeti.recessionFun f w
  else ⊤

/-- Unfolding formula for `PaperLib.ProbabilityTheory.RiskEnvelope.closedPerspective`. -/
lemma closedPerspective_def (f : (ι → ℝ) → EReal) (w : ι → ℝ) (lam : ℝ) :
    closedPerspective f w lam =
      if 0 < lam then TauCeti.erealPerspective f (w, lam)
      else if lam = 0 then TauCeti.recessionFun f w
      else ⊤ :=
  rfl

/-- Evaluation of `closedPerspective` on the open cone `0 < lam`. -/
@[simp, grind =]
lemma closedPerspective_of_pos (f : (ι → ℝ) → EReal) (w : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    closedPerspective f w lam = (lam : EReal) * f (lam⁻¹ • w) := by
  rw [closedPerspective_def, ite_eq_left hlam, TauCeti.erealPerspective_of_pos f hlam]

/-- Evaluation of `closedPerspective` on the boundary hyperplane `lam = 0`. -/
@[simp, grind =]
lemma closedPerspective_zero (f : (ι → ℝ) → EReal) (w : ι → ℝ) :
    closedPerspective f w 0 = TauCeti.recessionFun f w := by
  rw [closedPerspective_def, ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl]

/-- Evaluation of `closedPerspective` for negative scale `lam < 0`. -/
@[simp, grind =]
lemma closedPerspective_of_neg (f : (ι → ℝ) → EReal) (w : ι → ℝ) {lam : ℝ} (hlam : lam < 0) :
    closedPerspective f w lam = ⊤ := by
  rw [closedPerspective_def, ite_eq_right hlam.not_gt, ite_eq_right hlam.ne]

/-- At the origin `(0, 0)`, `closedPerspective f 0 0 = 0` for any proper functional `f`. -/
lemma closedPerspective_zero_zero {f : (ι → ℝ) → EReal} (hf : TauCeti.IsProper f) :
    closedPerspective f 0 0 = 0 := by
  rw [closedPerspective_zero, TauCeti.recessionFun_zero hf]

private lemma closedPerspective_combo_pos_zero {f : (ι → ℝ) → EReal} (hf : TauCeti.IsProper f)
    {w₁ w₂ : ι → ℝ} {lam₁ r₁ r₂ a b : ℝ} (hlam₁ : 0 < lam₁)
    (hle₁ : closedPerspective f w₁ lam₁ ≤ (r₁ : EReal))
    (hle₂ : closedPerspective f w₂ 0 ≤ (r₂ : EReal)) (ha : 0 < a) (hb : 0 ≤ b) :
    closedPerspective f (a • w₁ + b • w₂) (a * lam₁ + b * 0) ≤
      ((a * r₁ + b * r₂ : ℝ) : EReal) := by
  rw [closedPerspective_of_pos f w₁ hlam₁] at hle₁
  rw [closedPerspective_zero] at hle₂
  have hlam : 0 < a * lam₁ + b * 0 := by simpa using mul_pos ha hlam₁
  rw [closedPerspective_of_pos f _ hlam]
  have hfx_top : f (lam₁⁻¹ • w₁) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_mul_top_of_pos hlam₁, top_le_iff] at hle₁
    exact EReal.coe_ne_top r₁ hle₁
  have hfx_le : f (lam₁⁻¹ • w₁) ≤ ((lam₁⁻¹ * r₁ : ℝ) : EReal) := by
    have hmul := mul_le_mul_of_nonneg_left hle₁ (EReal.coe_nonneg.2 (inv_pos.2 hlam₁).le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hlam₁.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at hmul
  have halam : 0 < a * lam₁ := mul_pos ha hlam₁
  have hcomb : (a * lam₁ + b * 0)⁻¹ • (a • w₁ + b • w₂) =
      lam₁⁻¹ • w₁ + ((a * lam₁)⁻¹ * b) • w₂ := by
    rw [mul_zero, add_zero, smul_add, smul_smul, smul_smul]
    congr 2
    field_simp [ha.ne', hlam₁.ne']
  have hrec_le : TauCeti.recessionFun f (((a * lam₁)⁻¹ * b) • w₂) ≤
      (((a * lam₁)⁻¹ * b * r₂ : ℝ) : EReal) := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [TauCeti.recessionFun_zero hf]
    · have hc_pos : 0 < (a * lam₁)⁻¹ * b := mul_pos (inv_pos.2 halam) hb_pos
      rw [TauCeti.recessionFun_smul_of_pos hc_pos]
      have hmul := mul_le_mul_of_nonneg_left hle₂ (EReal.coe_nonneg.2 hc_pos.le)
      rwa [← EReal.coe_mul] at hmul
  rw [hcomb]
  have hadd := (hf.apply_add_le_add_recessionFun hfx_top).trans (add_le_add hfx_le hrec_le)
  refine (mul_le_mul_of_nonneg_left hadd (EReal.coe_nonneg.2 hlam.le)).trans_eq ?_
  rw [← EReal.coe_add, ← EReal.coe_mul]
  congr 1
  rw [mul_zero, add_zero]
  field_simp [ha.ne', hlam₁.ne']

/-- Joint epigraph convexity of `(w, lam) ↦ closedPerspective f w lam` whenever `f` is proper and
has convex real epigraph. -/
theorem convex_epigraph_closedPerspective {f : (ι → ℝ) → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : (ι → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {q : ((ι → ℝ) × ℝ) × ℝ | closedPerspective f q.1.1 q.1.2 ≤ (q.2 : EReal)} := by
  intro ⟨⟨w₁, lam₁⟩, r₁⟩ hq₁ ⟨⟨w₂, lam₂⟩, r₂⟩ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hq₁ hq₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hq₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hq₁
  have hlam₁_nonneg : 0 ≤ lam₁ := by
    by_contra! hneg; rw [closedPerspective_of_neg f w₁ hneg, top_le_iff] at hq₁
    exact EReal.coe_ne_top r₁ hq₁
  have hlam₂_nonneg : 0 ≤ lam₂ := by
    by_contra! hneg; rw [closedPerspective_of_neg f w₂ hneg, top_le_iff] at hq₂
    exact EReal.coe_ne_top r₂ hq₂
  rcases eq_or_lt_of_le hlam₁_nonneg with rfl | hlam₁_pos
  · rcases eq_or_lt_of_le hlam₂_nonneg with rfl | hlam₂_pos
    · rw [closedPerspective_zero] at hq₁ hq₂
      simpa using TauCeti.convex_epigraph_recessionFun hf.ne_bot
        (x := (w₁, r₁)) (y := (w₂, r₂)) hq₁ hq₂ ha hb hab
    · have hswap := closedPerspective_combo_pos_zero hf hlam₂_pos hq₂ hq₁ hb_pos ha_pos.le
      simpa only [add_comm (b • w₂), add_comm (b * lam₂), add_comm (b * r₂)] using hswap
  · rcases eq_or_lt_of_le hlam₂_nonneg with rfl | hlam₂_pos
    · exact closedPerspective_combo_pos_zero hf hlam₁_pos hq₁ hq₂ ha_pos hb_pos.le
    · have hpos : 0 < a * lam₁ + b * lam₂ :=
        add_pos (mul_pos ha_pos hlam₁_pos) (mul_pos hb_pos hlam₂_pos)
      rw [closedPerspective_of_pos f w₁ hlam₁_pos,
        ← TauCeti.erealPerspective_of_pos f (p := (w₁, lam₁)) hlam₁_pos] at hq₁
      rw [closedPerspective_of_pos f w₂ hlam₂_pos,
        ← TauCeti.erealPerspective_of_pos f (p := (w₂, lam₂)) hlam₂_pos] at hq₂
      have hepi := TauCeti.convex_epigraph_erealPerspective hconv
        (x := ((w₁, lam₁), r₁)) (y := ((w₂, lam₂), r₂)) hq₁ hq₂ ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at hepi
      rwa [closedPerspective_of_pos f _ hpos,
        ← TauCeti.erealPerspective_of_pos f
          (p := (a • w₁ + b • w₂, a * lam₁ + b * lam₂)) hpos]

/-- Support-function characterization of the recession function of `g⋆` for a risk-envelope
generator `g`: `(g⋆)^∞(w) = sup_{q ∈ dom(g)} ⟨q, w⟩`. -/
theorem recessionFun_fenchelConjugate_eq_sSup [Fintype ι] {g : (ι → ℝ) → EReal}
    (hg : IsGenerator g) (w : ι → ℝ) :
    TauCeti.recessionFun (TauCeti.fenchelConjugate (dotPairing ι) g) w =
      sSup ((fun q : ι → ℝ ↦ ((dotPairing ι q w : ℝ) : EReal)) '' {q | g q ≠ ⊤}) := by
  rw [TauCeti.recessionFun_eq_sSup_strongDual hg.isProper_fenchelConjugate
    (convex_epigraph_fenchelConjugate_dotPairing g)
    (lowerSemicontinuous_fenchelConjugate_dotPairing g) w]
  congr 1; ext x; constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    rw [Set.mem_ofPred_eq, fenchelConjugate_topDualPairing_eq_dotPairing,
      hg.fenchelConjugate_fenchelConjugate] at hℓ
    refine ⟨fromStrongDualDot ℓ, hℓ, ?_⟩
    have hval := DFunLike.congr_fun (toStrongDualDot_fromStrongDualDot ℓ) w
    simp only [toStrongDualDot_apply] at hval; dsimp only
    rw [← hval, dotPairing_apply, EReal.coe_eq_coe_iff]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rintro ⟨q, hq, rfl⟩
    refine ⟨toStrongDualDot q, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, fenchelConjugate_topDualPairing_eq_dotPairing,
        fromStrongDualDot_toStrongDualDot, hg.fenchelConjugate_fenchelConjugate]; exact hq
    · simp only [toStrongDualDot_apply, dotPairing_apply, EReal.coe_eq_coe_iff]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end ClosedPerspective

section WeakDualityAndLagrangeSep

variable {ι : Type*} [Fintype ι]

private lemma convex_isProbDist : Convex ℝ {q : ι → ℝ | IsProbDist q} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hq₁.nonneg i)) (mul_nonneg hb (hq₂.nonneg i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hq₁.sum_eq_one, hq₂.sum_eq_one, mul_one]; exact hab

private lemma isClosed_isProbDist : IsClosed {q : ι → ℝ | IsProbDist q} := by
  have heq : {q : ι → ℝ | IsProbDist q} =
      (⋂ i : ι, {q : ι → ℝ | 0 ≤ q i}) ∩ {q : ι → ℝ | ∑ i : ι, q i = 1} := by
    ext q; simp [isProbDist_iff]
  rw [heq]; exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
    (continuous_apply i)).inter (isClosed_eq (by fun_prop) continuous_const)

/-- Weak duality for the closed perspective extension: for any `lam ≥ 0` and `(w, ν)` with
`∀ i, η i ≤ w i - ν`, `ρ_g(η) ≤ closedPerspective g⋆ w lam - ν`. -/
theorem coe_riskMeasure_le_closedPerspective_sub {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    {η w : ι → ℝ} {ν lam : ℝ} (hlam : 0 ≤ lam) (hle : ∀ i, η i ≤ w i - ν) :
    ((riskMeasure g η : ℝ) : EReal) ≤
      closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam - (ν : EReal) := by
  obtain ⟨q, hq, hmax⟩ := exists_mem_ambiguitySet_isGreatest hg η
  have hval : riskMeasure g η = ∑ i, q i * η i := by rw [riskMeasure_apply, hmax.csSup_eq]
  rw [hval]
  have hq_prob : IsProbDist q := (mem_ambiguitySet_iff.mp hq).1
  have hgq : g q ≤ (0 : EReal) := (mem_ambiguitySet_iff.mp hq).2
  have hq_top : g q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hgq
  have hdot : ∑ i, q i * η i ≤ dotPairing ι q w - ν := by
    calc ∑ i, q i * η i
        ≤ ∑ i, q i * (w i - ν) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hq_prob.nonneg i)
      _ = (∑ i, q i * w i) - (∑ i, q i) * ν := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = dotPairing ι q w - ν := by rw [hq_prob.sum_eq_one, one_mul, dotPairing_apply]
  refine (EReal.coe_le_coe_iff.2 hdot).trans (EReal.coe_sub _ _ ▸ EReal.sub_le_sub ?_ le_rfl)
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [closedPerspective_zero, recessionFun_fenchelConjugate_eq_sSup hg w]
    exact le_sSup ⟨q, hq_top, rfl⟩
  · rw [closedPerspective_of_pos _ w hlam_pos]
    have hfy := TauCeti.le_add_fenchelConjugate (dotPairing ι) (hg.ne_bot q)
      (hg.isProper_fenchelConjugate.ne_bot (lam⁻¹ • w)) (x := q) (y := lam⁻¹ • w)
    have hle_conj : (dotPairing ι q (lam⁻¹ • w) : EReal) ≤
        TauCeti.fenchelConjugate (dotPairing ι) g (lam⁻¹ • w) :=
      hfy.trans ((add_le_add hgq le_rfl).trans_eq (zero_add _))
    have hmul := mul_le_mul_of_nonneg_left hle_conj (EReal.coe_nonneg.2 hlam_pos.le)
    refine le_trans ?_ hmul
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    simp only [map_smul, smul_eq_mul]
    field_simp [hlam_pos.ne']
    exact le_rfl

/-- Weak duality specialized to positive scale `0 < lam`. -/
theorem coe_riskMeasure_le_mul_fenchelConjugate_sub {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    {η w : ι → ℝ} {ν lam : ℝ} (hlam : 0 < lam) (hle : ∀ i, η i ≤ w i - ν) :
    ((riskMeasure g η : ℝ) : EReal) ≤
      (lam : EReal) * TauCeti.fenchelConjugate (dotPairing ι) g (lam⁻¹ • w) - (ν : EReal) := by
  simpa [closedPerspective_of_pos _ w hlam] using
    coe_riskMeasure_le_closedPerspective_sub hg hlam.le hle

/-- **Lagrange multiplier separation** on the 2D perturbation set `E ⊆ ℝ × ℝ`: there exists
`lam₀ ≥ 0` such that `ρ_g(η) = sup_{q ∈ Δ_ι ∩ dom(g)} (⟨q, η⟩ - lam₀ * g(q))`. -/
theorem exists_nonneg_riskMeasure_eq_sSup_sub_mul {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (η : ι → ℝ) :
    ∃ lam₀ : ℝ, 0 ≤ lam₀ ∧
      ((riskMeasure g η : ℝ) : EReal) =
        sSup ((fun q : ι → ℝ ↦ ((∑ i, q i * η i : ℝ) : EReal) - (lam₀ : EReal) * g q) ''
          {q | IsProbDist q ∧ g q ≠ ⊤}) := by
  let E : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | ∃ q : ι → ℝ, IsProbDist q ∧ g q ≤ (p.1 : EReal) ∧ p.2 ≤ ∑ i, q i * η i}
  have hE_conv : Convex ℝ E := by
    rintro ⟨α₁, t₁⟩ ⟨q₁, hq₁, hg₁, ht₁⟩ ⟨α₂, t₂⟩ ⟨q₂, hq₂, hg₂, ht₂⟩ a b ha hb hab
    refine ⟨a • q₁ + b • q₂, convex_isProbDist hq₁ hq₂ ha hb hab, ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] using hg.convex_epigraph (x := (q₁, α₁)) (y := (q₂, α₂)) hg₁ hg₂ ha hb hab
    · have hadd := add_le_add (mul_le_mul_of_nonneg_left ht₁ ha) (mul_le_mul_of_nonneg_left ht₂ hb)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      exact hadd.trans_eq (by simp only [Finset.mul_sum, mul_assoc])
  obtain ⟨p, hp, hgp⟩ := hg.exists_slater
  have hgp_top : g p ≠ ⊤ := ne_top_of_lt hgp
  let ap : ℝ := (g p).toReal
  have hap_eq : (ap : EReal) = g p := EReal.coe_toReal hgp_top (hg.ne_bot p)
  have hap_neg : ap < 0 := by rwa [← hap_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hgp
  let tp : ℝ := ∑ i, p i * η i
  have hbox_sub : Ioi ap ×ˢ Iio tp ⊆ E := fun ⟨α, t⟩ ⟨hα, ht⟩ ↦
    ⟨p, hp, hap_eq ▸ EReal.coe_le_coe_iff.2 hα.le, ht.le⟩
  have hbox_mem : (ap / 2, tp - 1) ∈ Ioi ap ×ˢ Iio tp :=
    ⟨by simp only [mem_Ioi]; linarith, by simp only [mem_Iio]; linarith⟩
  have hint_pt : (ap / 2, tp - 1) ∈ interior E :=
    interior_maximal hbox_sub (isOpen_Ioi.prod isOpen_Iio) hbox_mem
  have hdisj : (0, riskMeasure g η) ∉ interior E := by
    intro hmem
    have hnhds : ∀ᶠ ε : ℝ in 𝓝 0, (0, riskMeasure g η + ε) ∈ interior E :=
      ((continuous_const.prodMk (continuous_const.add continuous_id)).tendsto 0).eventually
        (by simpa using isOpen_interior.mem_nhds hmem)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hnhds
    obtain ⟨q, hq, hgq, hq_le⟩ := interior_subset (hδ (y := δ / 2)
      (by rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ_pos)]; linarith))
    have hle_max := (isGreatest_riskMeasure hg η).2
      ⟨q, mem_ambiguitySet_iff.mpr ⟨hq, by simpa using hgq⟩, rfl⟩
    linarith
  obtain ⟨Φ, hΦ_sep⟩ := geometric_hahn_banach_point_open hE_conv.interior isOpen_interior hdisj
  let γ : ℝ := -Φ (1, 0); let θ : ℝ := -Φ (0, 1)
  have hΦ_eq (α t : ℝ) : -Φ (α, t) = γ * α + θ * t := by
    have hdecomp : ((α, t) : ℝ × ℝ) = α • (1, 0) + t • (0, 1) := by ext <;> simp
    conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [γ, θ]; ring
  have hE_le : ∀ α t : ℝ, (α, t) ∈ E → γ * α + θ * t ≤ θ * riskMeasure g η := by
    have hcl := hE_conv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint_pt⟩
    have hsub : interior E ⊆ {z : ℝ × ℝ | γ * z.1 + θ * z.2 ≤ θ * riskMeasure g η} := by
      rintro ⟨α, t⟩ hz
      have hlt := neg_lt_neg (hΦ_sep (α, t) hz)
      rw [hΦ_eq α t, hΦ_eq 0 (riskMeasure g η), mul_zero, zero_add] at hlt; exact hlt.le
    exact fun α t hmem ↦ (closure_minimal hsub
      (isClosed_le (by fun_prop) continuous_const)) (hcl ▸ subset_closure hmem)
  have hray_ap (R : ℝ) (hR : 0 ≤ R) : (ap + R, tp) ∈ E :=
    ⟨p, hp, hap_eq ▸ EReal.coe_le_coe_iff.2 (by linarith), le_rfl⟩
  have hray_tp (R : ℝ) (hR : 0 ≤ R) : (ap, tp - R) ∈ E := ⟨p, hp, hap_eq.symm.le, by linarith⟩
  have hγ_nonpos : γ ≤ 0 := by
    by_contra! hγ_pos
    let R := max 0 ((θ * riskMeasure g η - γ * ap - θ * tp + 1) / γ)
    have h1 := hE_le (ap + R) tp (hray_ap R (le_max_left _ _))
    have h2 : θ * riskMeasure g η - γ * ap - θ * tp + 1 ≤ γ * R := by
      have hm := mul_le_mul_of_nonneg_left
        (le_max_right 0 ((θ * riskMeasure g η - γ * ap - θ * tp + 1) / γ)) hγ_pos.le
      rwa [mul_div_cancel₀ _ hγ_pos.ne'] at hm
    linarith
  have hθ_nonneg : 0 ≤ θ := by
    by_contra! hθ_neg; have hnegθ_pos : 0 < -θ := neg_pos.2 hθ_neg
    let R := max 0 ((θ * riskMeasure g η - γ * ap - θ * tp + 1) / (-θ))
    have h1 := hE_le ap (tp - R) (hray_tp R (le_max_left _ _))
    have h2 : θ * riskMeasure g η - γ * ap - θ * tp + 1 ≤ (-θ) * R := by
      have hm := mul_le_mul_of_nonneg_left
        (le_max_right 0 ((θ * riskMeasure g η - γ * ap - θ * tp + 1) / (-θ))) hnegθ_pos.le
      rwa [mul_div_cancel₀ _ hnegθ_pos.ne'] at hm
    linarith
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
    · exfalso; have h0 := hE_le (ap + 0) tp (hray_ap 0 le_rfl)
      rw [add_zero, ← hθ0, zero_mul, zero_mul] at h0
      have hγ0 : γ = 0 := le_antisymm hγ_nonpos (by nlinarith)
      have hstrict := hΦ_sep (ap / 2, tp - 1) hint_pt
      have hL := hΦ_eq 0 (riskMeasure g η); have hR := hΦ_eq (ap / 2) (tp - 1)
      rw [hγ0, ← hθ0] at hL hR; linarith
    · exact hθ_pos
  refine ⟨-γ / θ, div_nonneg (neg_nonneg.2 hγ_nonpos) hθ_pos.le, le_antisymm ?_ ?_⟩
  · obtain ⟨q₀, hq₀, hmax⟩ := exists_mem_ambiguitySet_isGreatest hg η
    have hval : riskMeasure g η = ∑ i, q₀ i * η i := by rw [riskMeasure_apply, hmax.csSup_eq]
    have hq₀_le : g q₀ ≤ (0 : EReal) := (mem_ambiguitySet_iff.mp hq₀).2
    have hq₀_top : g q₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hq₀_le
    have htoReal_nonpos : (g q₀).toReal ≤ 0 := by
      rwa [← EReal.coe_toReal hq₀_top (hg.ne_bot q₀), ← EReal.coe_zero, EReal.coe_le_coe_iff]
        at hq₀_le
    refine le_trans ?_ (le_sSup ⟨q₀, ⟨(mem_ambiguitySet_iff.mp hq₀).1, hq₀_top⟩, rfl⟩)
    dsimp only
    rw [← EReal.coe_toReal hq₀_top (hg.ne_bot q₀), ← EReal.coe_mul, ← EReal.coe_sub,
      EReal.coe_le_coe_iff, hval]
    have hnonneg : 0 ≤ (-γ / θ) * (-(g q₀).toReal) :=
      mul_nonneg (div_nonneg (neg_nonneg.2 hγ_nonpos) hθ_pos.le) (neg_nonneg.2 htoReal_nonpos)
    linarith
  · refine sSup_le ?_
    rintro _ ⟨q, ⟨hq_prob, hq_top⟩, rfl⟩
    have hsep := hE_le (g q).toReal (∑ i, q i * η i)
      ⟨q, hq_prob, EReal.le_coe_toReal hq_top, le_rfl⟩
    dsimp only
    rw [← EReal.coe_toReal hq_top (hg.ne_bot q), ← EReal.coe_mul, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hsep (inv_pos.2 hθ_pos).le
    refine le_trans ?_ (hmul.trans_eq ?_)
    · refine le_of_eq ?_; field_simp [hθ_pos.ne']; ring
    · field_simp [hθ_pos.ne']

/-- Positive-multiplier inf-sup duality:
`ρ_g(η) = inf_{lam > 0} sup_{q ∈ Δ_ι} (⟨q, η⟩ - lam * g(q))`. -/
theorem coe_riskMeasure_eq_iInf_pos_sSup_sub_mul {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (η : ι → ℝ) :
    ((riskMeasure g η : ℝ) : EReal) =
      ⨅ lam : {lam : ℝ // 0 < lam},
        sSup ((fun q : ι → ℝ ↦ ((∑ i, q i * η i : ℝ) : EReal) - (lam.val : EReal) * g q) ''
          {q | IsProbDist q}) := by
  let S : Set (ι → ℝ) := {q | IsProbDist q}
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      isClosed_isProbDist fun _ hq i _ ↦ hq.mem_Icc i
  obtain ⟨p, hp, hgp⟩ := hg.exists_slater
  obtain ⟨q_min, _, hmin⟩ :=
    (hg.lowerSemicontinuous.lowerSemicontinuousOn S).exists_isMinOn ⟨p, hp⟩ hS_comp
  have hg_min_lt : g q_min < (0 : EReal) := (hmin hp).trans_lt hgp
  let m : ℝ := (g q_min).toReal
  have hm_eq : (m : EReal) = g q_min := EReal.coe_toReal (ne_top_of_lt hg_min_lt) (hg.ne_bot q_min)
  have hm_neg : m < 0 := by rwa [← hm_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hg_min_lt
  refine le_antisymm ?_ ?_
  · refine le_iInf fun lam ↦ ?_
    obtain ⟨q₀, hq₀, hmax⟩ := exists_mem_ambiguitySet_isGreatest hg η
    have hval : riskMeasure g η = ∑ i, q₀ i * η i := by rw [riskMeasure_apply, hmax.csSup_eq]
    have hq₀_le : g q₀ ≤ (0 : EReal) := (mem_ambiguitySet_iff.mp hq₀).2
    have hq₀_top : g q₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hq₀_le
    have hle_sum : ((riskMeasure g η : ℝ) : EReal) ≤
        ((∑ i, q₀ i * η i : ℝ) : EReal) - (lam.val : EReal) * g q₀ := by
      rw [hval, ← EReal.coe_toReal hq₀_top (hg.ne_bot q₀), ← EReal.coe_mul, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have htoReal : (g q₀).toReal ≤ 0 := by
        rwa [← EReal.coe_toReal hq₀_top (hg.ne_bot q₀), ← EReal.coe_zero, EReal.coe_le_coe_iff]
          at hq₀_le
      nlinarith [lam.property]
    exact hle_sum.trans (le_sSup ⟨q₀, (mem_ambiguitySet_iff.mp hq₀).1, rfl⟩)
  · obtain ⟨lam₀, hlam₀_nonneg, hlam₀_eq⟩ := exists_nonneg_riskMeasure_eq_sSup_sub_mul hg η
    rcases eq_or_lt_of_le hlam₀_nonneg with rfl | hlam₀_pos
    · have hbound : ∀ q : ι → ℝ, IsProbDist q → g q ≠ ⊤ → ∑ i, q i * η i ≤ riskMeasure g η :=
        fun q hq hq_top ↦ by
          have hle := le_sSup (s := (fun q : ι → ℝ ↦
              ((∑ i, q i * η i : ℝ) : EReal) - ((0 : ℝ) : EReal) * g q) ''
              {q | IsProbDist q ∧ g q ≠ ⊤}) ⟨q, ⟨hq, hq_top⟩, rfl⟩
          dsimp only at hle
          rwa [← hlam₀_eq, ← EReal.coe_toReal hq_top (hg.ne_bot q), ← EReal.coe_mul, zero_mul,
            EReal.coe_zero, sub_zero, EReal.coe_le_coe_iff] at hle
      refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hr
      let ε := r - riskMeasure g η; have hm_pos : 0 < -m := neg_pos.2 hm_neg
      let lam := ε / (-m); have hlam_pos : 0 < lam := div_pos (sub_pos.2 hr) hm_pos
      refine (iInf_le (fun l : {lam : ℝ // 0 < lam} ↦ sSup ((fun q : ι → ℝ ↦
          ((∑ i, q i * η i : ℝ) : EReal) - (l.val : EReal) * g q) '' {q | IsProbDist q}))
          ⟨lam, hlam_pos⟩).trans (sSup_le ?_)
      rintro _ ⟨q, hq, rfl⟩; dsimp only
      rcases eq_or_ne (g q) ⊤ with hq_top | hq_top
      · rw [hq_top, EReal.coe_mul_top_of_pos hlam_pos, EReal.sub_top]; exact bot_le
      · have hm_le : m ≤ (g q).toReal := by
          have h1 : (m : EReal) ≤ g q := hm_eq ▸ hmin hq
          rwa [← EReal.coe_toReal hq_top (hg.ne_bot q), EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_toReal hq_top (hg.ne_bot q), ← EReal.coe_mul, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        have h1 := hbound q hq hq_top
        have h2 : -(lam * (g q).toReal) ≤ lam * (-m) := by nlinarith
        have h3 : lam * (-m) = ε := div_mul_cancel₀ ε hm_pos.ne'
        linarith
    · refine (iInf_le _ ⟨lam₀, hlam₀_pos⟩).trans (hlam₀_eq ▸ sSup_le ?_)
      rintro _ ⟨q, hq, rfl⟩
      rcases eq_or_ne (g q) ⊤ with hq_top | hq_top
      · dsimp only; rw [hq_top, EReal.coe_mul_top_of_pos hlam₀_pos, EReal.sub_top]; exact bot_le
      · exact le_sSup ⟨q, ⟨hq, hq_top⟩, rfl⟩

end WeakDualityAndLagrangeSep

section StrongDualityAndAttainment

variable {ι : Type*} [Fintype ι]

private lemma coe_add_iSup {α : Type*} (r : ℝ) (f : α → EReal) :
    (r : EReal) + (⨆ x, f x) = ⨆ x, ((r : EReal) + f x) := by
  refine le_antisymm ?_ (iSup_le fun x ↦ add_le_add le_rfl (le_iSup f x))
  have h1 : (⨆ x, f x) ≤ ((-r : ℝ) : EReal) + ⨆ x, ((r : EReal) + f x) := iSup_le fun x ↦
    (by rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add] :
      f x = ((-r : ℝ) : EReal) + ((r : EReal) + f x)).trans_le
      (add_le_add le_rfl (le_iSup (fun y ↦ (r : EReal) + f y) x))
  exact (add_le_add le_rfl h1).trans_eq
    (by rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add])

private lemma convexOn_finset_sup' [Nonempty ι] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : ι → E → ℝ) (hf : ∀ i, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    ((hf i).2 trivial trivial ha hb hab).trans (add_le_add
      (smul_le_smul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ i)) ha)
      (smul_le_smul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j y) (Finset.mem_univ i)) hb))⟩

private lemma sup'_sub_fenchelConjugate_neg_shift [Nonempty ι] (η q : ι → ℝ) :
    TauCeti.fenchelConjugate (dotPairing ι)
      (fun w : ι → ℝ ↦
        ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i - w i) : ℝ) : EReal)) (-q) =
      ((-(∑ i, q i * η i) : ℝ) : EReal) +
        ⨆ u : ι → ℝ,
          (((∑ i, q i * u i - Finset.univ.sup' Finset.univ_nonempty u : ℝ) : EReal)) := by
  rw [TauCeti.fenchelConjugate_apply, ← (Equiv.subLeft η).iSup_comp, coe_add_iSup]
  refine iSup_congr fun u ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, ← EReal.coe_sub, ← EReal.coe_add,
    dotPairing_apply, Pi.neg_apply, mul_neg, Pi.sub_apply, sub_mul, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, EReal.coe_eq_coe_iff]
  simp_rw [mul_comm (η _) (q _), mul_comm (u _) (q _)]; ring

private lemma sup'_sub_fenchelConjugate_neg_of_isProbDist [Nonempty ι] (η : ι → ℝ)
    {q : ι → ℝ} (hq : IsProbDist q) :
    TauCeti.fenchelConjugate (dotPairing ι)
      (fun w : ι → ℝ ↦
        ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i - w i) : ℝ) : EReal)) (-q) =
      ((-(∑ i, q i * η i) : ℝ) : EReal) := by
  rw [sup'_sub_fenchelConjugate_neg_shift]
  have hsup : (⨆ u : ι → ℝ,
      ((∑ i, q i * u i - Finset.univ.sup' Finset.univ_nonempty u : ℝ) : EReal)) = 0 := by
    refine le_antisymm (iSup_le fun u ↦ ?_) ?_
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
      calc ∑ i, q i * u i
          ≤ ∑ i, q i * Finset.univ.sup' Finset.univ_nonempty u :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' u (Finset.mem_univ i)) (hq.nonneg i)
        _ = Finset.univ.sup' Finset.univ_nonempty u := by
            rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
    · exact le_trans (by simp) (le_iSup (fun u : ι → ℝ ↦
        ((∑ i, q i * u i - Finset.univ.sup' Finset.univ_nonempty u : ℝ) : EReal)) 0)
  rw [hsup, add_zero]

private lemma sup'_sub_fenchelConjugate_neg_of_not_isProbDist [Nonempty ι] (η : ι → ℝ)
    {q : ι → ℝ} (hq : ¬ IsProbDist q) :
    TauCeti.fenchelConjugate (dotPairing ι)
      (fun w : ι → ℝ ↦
        ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i - w i) : ℝ) : EReal)) (-q) = ⊤ := by
  classical
  rw [sup'_sub_fenchelConjugate_neg_shift]
  have htop : (⨆ u : ι → ℝ,
      ((∑ i, q i * u i - Finset.univ.sup' Finset.univ_nonempty u : ℝ) : EReal)) = ⊤ := by
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    rw [isProbDist_iff] at hq; push Not at hq
    by_cases hnonneg : ∀ i, 0 ≤ q i
    · have hdiff_ne : ∑ i, q i - 1 ≠ 0 := sub_ne_zero.2 (hq hnonneg)
      let t : ℝ := (z + 1) / (∑ i, q i - 1)
      refine le_trans ?_ (le_iSup (fun u : ι → ℝ ↦
          ((∑ i, q i * u i - Finset.univ.sup' Finset.univ_nonempty u : ℝ) : EReal)) (fun _ ↦ t))
      rw [EReal.coe_le_coe_iff, Finset.sup'_const]
      have hsum : ∑ i, q i * t - t = t * (∑ i, q i - 1) := by rw [← Finset.sum_mul]; ring
      rw [hsum, div_mul_cancel₀ _ hdiff_ne]; linarith
    · push Not at hnonneg; obtain ⟨k, hk⟩ := hnonneg
      have hnegk : 0 < -q k := neg_pos.2 hk
      let t : ℝ := max 0 ((z + 1) / (-q k))
      let u : ι → ℝ := fun i ↦ if i = k then -t else 0
      refine le_trans ?_ (le_iSup (fun u' : ι → ℝ ↦
          ((∑ i, q i * u' i - Finset.univ.sup' Finset.univ_nonempty u' : ℝ) : EReal)) u)
      rw [EReal.coe_le_coe_iff]
      have hu_nonpos : Finset.univ.sup' Finset.univ_nonempty u ≤ 0 :=
        Finset.sup'_le _ _ fun i _ ↦ by
          dsimp only [u]; have ht_nonneg : 0 ≤ t := le_max_left _ _; split_ifs <;> linarith
      have hu_sum : ∑ i, q i * u i = (-q k) * t := by
        simp only [u, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hmul : z + 1 ≤ (-q k) * t := by
        have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 ((z + 1) / (-q k))) hnegk.le
        rwa [mul_div_cancel₀ _ hnegk.ne'] at h1
      linarith
  rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private lemma lowerSemicontinuous_coe_mul {E : Type*} [TopologicalSpace E] {g : E → EReal}
    (hlsc : LowerSemicontinuous g) {lam : ℝ} (hlam : 0 < lam) :
    LowerSemicontinuous (fun q ↦ (lam : EReal) * g q) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hpre : (fun q ↦ (lam : EReal) * g q) ⁻¹' Iic ⊥ = g ⁻¹' Iic ⊥ := by
      ext q; simp only [mem_preimage, mem_Iic, le_bot_iff]
      refine ⟨fun hq ↦ ?_, fun hq ↦ by rw [hq, EReal.coe_mul_bot_of_pos hlam]⟩
      rw [EReal.mul_eq_bot] at hq
      rcases hq with h1 | h1 | h1 | h1
      · exact absurd h1.1 (EReal.coe_ne_bot _)
      · exact h1.2
      · exact absurd h1.1 (EReal.coe_ne_top _)
      · exfalso
        have hlt : (lam : EReal) < 0 := h1.1
        rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt; linarith
    exact hpre ▸ hlsc.isClosed_preimage ⊥
  · lift y to ℝ using ⟨hy_top, hy_bot⟩
    have hpre : (fun q ↦ (lam : EReal) * g q) ⁻¹' Iic (y : EReal) =
        g ⁻¹' Iic ((lam⁻¹ * y : ℝ) : EReal) := by
      ext q; simp only [mem_preimage, mem_Iic]
      rw [← EReal.coe_mul_le_coe_mul_iff (inv_pos.2 hlam), ← mul_assoc, ← EReal.coe_mul,
        inv_mul_cancel₀ hlam.ne', EReal.coe_one, one_mul, ← EReal.coe_mul]
    exact hpre ▸ hlsc.isClosed_preimage _

private lemma fixed_lam_perspective_duality {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (η : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    sInf {v : EReal | ∃ (w : ι → ℝ) (ν : ℝ), (∀ i, η i ≤ w i - ν) ∧
        v = (lam : EReal) * TauCeti.fenchelConjugate (dotPairing ι) g (lam⁻¹ • w) -
          (ν : EReal)} =
      sSup ((fun q : ι → ℝ ↦ ((∑ i, q i * η i : ℝ) : EReal) - (lam : EReal) * g q) ''
        {q | IsProbDist q}) := by
  have : Nonempty ι := hg.nonempty_type
  let h : (ι → ℝ) → EReal := fun q ↦ (lam : EReal) * g q
  let F : (ι → ℝ) → EReal := fun w ↦
    (lam : EReal) * TauCeti.fenchelConjugate (dotPairing ι) g (lam⁻¹ • w)
  let gReal : (ι → ℝ) → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i - w i)
  let G : (ι → ℝ) → EReal := fun w ↦ (gReal w : EReal)
  have hF_eq : F = TauCeti.fenchelConjugate (dotPairing ι) h :=
    funext fun w ↦ (TauCeti.fenchelConjugate_const_mul (dotPairing ι) hlam g w).symm
  have hh_conv : Convex ℝ {p : (ι → ℝ) × ℝ | h p.1 ≤ (p.2 : EReal)} :=
    (TauCeti.convex_epigraph_coe_mul_iff hlam g).2 hg.convex_epigraph
  have hh_bot : ∀ q, h q ≠ ⊥ := fun q ↦
    (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hg.ne_bot q),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hlam.le)⟩
  have hh_lsc : LowerSemicontinuous h := lowerSemicontinuous_coe_mul hg.lowerSemicontinuous hlam
  have hF_biconj : TauCeti.fenchelConjugate (dotPairing ι) F = h :=
    hF_eq ▸ fenchelConjugate_biconj_eq_self hh_conv hh_lsc hh_bot
  obtain ⟨p, _, hgp⟩ := hg.exists_slater
  have hh_prop : TauCeti.IsProper h := TauCeti.isProper_iff.2 ⟨hh_bot, p, by
    dsimp only [h]; rw [← EReal.coe_toReal (ne_top_of_lt hgp) (hg.ne_bot p), ← EReal.coe_mul]
    exact EReal.coe_ne_top _⟩
  have hF_prop : TauCeti.IsProper F :=
    hF_eq ▸ isProper_fenchelConjugate_of_convex_lsc hh_prop hh_conv hh_lsc
  have hF_conv : Convex ℝ {p : (ι → ℝ) × ℝ | F p.1 ≤ (p.2 : EReal)} :=
    hF_eq ▸ TauCeti.convex_epigraph_fenchelConjugate (dotPairing ι) h
  have hgReal_cont : Continuous gReal :=
    Continuous.finset_sup'_apply (f := fun i (w : ι → ℝ) ↦ η i - w i) Finset.univ_nonempty
      fun i _ ↦ continuous_const.sub (continuous_apply i)
  have hgReal_conv : ConvexOn ℝ univ gReal := by
    refine convexOn_finset_sup' (E := ι → ℝ) (fun i w ↦ η i - w i)
      fun i ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc : (a + b) * η i = η i := by rw [hab, one_mul]
    linarith
  have hG_conv : Convex ℝ {p : (ι → ℝ) × ℝ | G p.1 ≤ (p.2 : EReal)} := by
    simpa [G] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hgReal_conv
  obtain ⟨w₀, hw₀⟩ := hF_prop.exists_ne_top
  have hqual : ∃ w₀ : ι → ℝ, F w₀ ≠ ⊤ ∧ G w₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 w₀, G w ≤ (M : EReal) :=
    ⟨w₀, hw₀, EReal.coe_ne_top _, gReal w₀ + 1,
      (hgReal_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (gReal w₀)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hμ_bot : (⨅ w : ι → ℝ, (F w + G w)) ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (riskMeasure g η)) (le_iInf fun w ↦ ?_)
    have hle_i : ∀ i, η i ≤ w i - (-gReal w) := fun i ↦ by
      have hi := Finset.le_sup' (fun j ↦ η j - w j) (Finset.mem_univ i)
      dsimp only [gReal]; linarith
    simpa [F, G, sub_eq_add_neg, EReal.coe_neg] using
      coe_riskMeasure_le_mul_fenchelConjugate_sub hg hlam hle_i
  obtain ⟨_, ⟨ψ, _, hψG, hgap⟩, hgreatest⟩ := TauCeti.fenchel_rockafellar_duality_id
    hF_conv hG_conv hF_prop.ne_bot (fun w ↦ EReal.coe_ne_bot (gReal w)) hqual hμ_bot
  have hinf_eq : sInf {v : EReal | ∃ (w : ι → ℝ) (ν : ℝ), (∀ i, η i ≤ w i - ν) ∧
      v = F w - (ν : EReal)} = ⨅ w : ι → ℝ, (F w + G w) := by
    refine le_antisymm (le_iInf fun w ↦ sInf_le ⟨w, -gReal w, fun i ↦ ?_, by
        simp [G, sub_eq_add_neg]⟩) (le_sInf ?_)
    · have hi := Finset.le_sup' (fun j ↦ η j - w j) (Finset.mem_univ i)
      dsimp only [gReal]; linarith
    · rintro _ ⟨w, ν, hle_i, rfl⟩
      have hg_le : gReal w ≤ -ν := Finset.sup'_le _ _ fun i _ ↦ by linarith [hle_i i]
      exact (iInf_le (fun u ↦ F u + G u) w).trans
        (add_le_add le_rfl (by simpa [G, sub_eq_add_neg] using EReal.coe_le_coe_iff.2 hg_le))
  rw [hinf_eq, hgap]
  have hdual_prob : ∀ φ : StrongDual ℝ (ι → ℝ), IsProbDist (fromStrongDualDot φ) →
      -TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip F φ -
          TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip G (-φ) =
        ((∑ i, fromStrongDualDot φ i * η i : ℝ) : EReal) -
          (lam : EReal) * g (fromStrongDualDot φ) := by
    intro φ hprob
    have hneg_from : fromStrongDualDot (-φ) = -fromStrongDualDot φ := by
      classical ext i; simp [fromStrongDualDot_apply]
    rw [fenchelConjugate_topDualPairing_eq_dotPairing, hF_biconj,
      fenchelConjugate_topDualPairing_eq_dotPairing, hneg_from,
      sup'_sub_fenchelConjugate_neg_of_isProbDist η hprob]
    dsimp only [h]
    rcases eq_or_ne (g (fromStrongDualDot φ)) ⊤ with hgt | hgt
    · rw [hgt, EReal.coe_mul_top_of_pos hlam, EReal.sub_top, EReal.neg_top, sub_eq_add_neg,
        EReal.bot_add]
    · rw [← EReal.coe_toReal hgt (hg.ne_bot _), ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_sub,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
  refine Eq.symm (le_antisymm (sSup_le ?_) ?_)
  · rintro _ ⟨q, hq, rfl⟩
    rcases eq_or_ne (g q) ⊤ with hgt | hgt
    · dsimp only; rw [hgt, EReal.coe_mul_top_of_pos hlam, EReal.sub_top]; exact bot_le
    · let φ : StrongDual ℝ (ι → ℝ) := toStrongDualDot q
      have hφF : TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip F φ ≠ ⊤ := by
        rw [fenchelConjugate_topDualPairing_eq_dotPairing, hF_biconj,
          fromStrongDualDot_toStrongDualDot]
        dsimp only [h]; rw [← EReal.coe_toReal hgt (hg.ne_bot q), ← EReal.coe_mul]
        exact EReal.coe_ne_top _
      have hφG : TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip G (-φ) ≠ ⊤ := by
        have hneg : fromStrongDualDot (-φ) = -q := by
          classical
          ext i; simp [φ, fromStrongDualDot_apply, toStrongDualDot_apply, Pi.single_apply]
        rw [fenchelConjugate_topDualPairing_eq_dotPairing, hneg,
          sup'_sub_fenchelConjugate_neg_of_isProbDist η hq]
        exact EReal.coe_ne_top _
      have hle := hgreatest.2 ⟨φ, ⟨hφF, hφG⟩, rfl⟩
      rw [hgap] at hle
      have hq' : IsProbDist (fromStrongDualDot φ) := by simpa [φ] using hq
      have hd := hdual_prob φ hq'
      rw [fromStrongDualDot_toStrongDualDot] at hd
      dsimp only; exact hd ▸ hle
  · have hψ_prob : IsProbDist (fromStrongDualDot ψ) := by
      by_contra hnot
      have hneg : fromStrongDualDot (-ψ) = -fromStrongDualDot ψ := by
        classical ext i; simp [fromStrongDualDot_apply]
      rw [fenchelConjugate_topDualPairing_eq_dotPairing, hneg,
        sup'_sub_fenchelConjugate_neg_of_not_isProbDist η hnot] at hψG
      exact hψG rfl
    rw [hdual_prob ψ hψ_prob]
    exact le_sSup ⟨fromStrongDualDot ψ, hψ_prob, rfl⟩

/-- **Unconditional strong duality** over positive scale parameters `lam > 0`. -/
theorem coe_riskMeasure_eq_sInf_posPerspective {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (η : ι → ℝ) :
    ((riskMeasure g η : ℝ) : EReal) =
      sInf {v : EReal | ∃ (w : ι → ℝ) (ν lam : ℝ), 0 < lam ∧ (∀ i, η i ≤ w i - ν) ∧
        v = (lam : EReal) * TauCeti.fenchelConjugate (dotPairing ι) g (lam⁻¹ • w) -
          (ν : EReal)} := by
  rw [coe_riskMeasure_eq_iInf_pos_sSup_sub_mul hg η]
  have hstep : (⨅ lam : {lam : ℝ // 0 < lam},
      sSup ((fun q : ι → ℝ ↦ ((∑ i, q i * η i : ℝ) : EReal) - (lam.val : EReal) * g q) ''
        {q | IsProbDist q})) =
      ⨅ lam : {lam : ℝ // 0 < lam}, sInf {v : EReal | ∃ (w : ι → ℝ) (ν : ℝ),
        (∀ i, η i ≤ w i - ν) ∧
        v = (lam.val : EReal) * TauCeti.fenchelConjugate (dotPairing ι) g (lam.val⁻¹ • w) -
          (ν : EReal)} :=
    iInf_congr fun lam ↦ (fixed_lam_perspective_duality hg η lam.property).symm
  rw [hstep]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro v ⟨w, ν, lam, hlam, hle, rfl⟩
    exact (iInf_le _ ⟨lam, hlam⟩).trans (sInf_le ⟨w, ν, hle, rfl⟩)
  · refine le_iInf fun lam ↦ le_sInf ?_
    rintro v ⟨w, ν, hle, rfl⟩
    exact sInf_le ⟨w, ν, lam.val, lam.property, hle, rfl⟩

/-- **Unconditional strong Fenchel–perspective duality** over `lam ≥ 0` with `closedPerspective`. -/
theorem coe_riskMeasure_eq_sInf_closedPerspective {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (η : ι → ℝ) :
    ((riskMeasure g η : ℝ) : EReal) =
      sInf {v : EReal | ∃ (w : ι → ℝ) (ν lam : ℝ), 0 ≤ lam ∧ (∀ i, η i ≤ w i - ν) ∧
        v = closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam -
          (ν : EReal)} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro v ⟨w, ν, lam, hlam, hle, rfl⟩
    exact coe_riskMeasure_le_closedPerspective_sub hg hlam hle
  · rw [coe_riskMeasure_eq_sInf_posPerspective hg η]
    refine sInf_le_sInf ?_
    rintro v ⟨w, ν, lam, hlam, hle, rfl⟩
    exact ⟨w, ν, lam, hlam.le, hle, by rw [closedPerspective_of_pos _ w hlam]⟩

private lemma fenchelConjugate_indicator_isProbDist_sub_dot [Nonempty ι] (η w : ι → ℝ) :
    TauCeti.fenchelConjugate (dotPairing ι)
      (fun q : ι → ℝ ↦ TauCeti.erealIndicator {q | IsProbDist q} q -
        ((∑ i, q i * η i : ℝ) : EReal)) (-w) =
      ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i - w i) : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun q ↦ ?_) ?_
  · by_cases hq : IsProbDist q
    · rw [TauCeti.erealIndicator_of_mem hq, zero_sub, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      simp only [dotPairing_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      calc (-∑ i, q i * w i) + ∑ i, q i * η i
          = ∑ i, q i * (η i - w i) := by simp only [mul_sub, Finset.sum_sub_distrib]; ring
        _ ≤ ∑ i, q i * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ η j - w j) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ η j - w j) (Finset.mem_univ i))
                (hq.nonneg i)
        _ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i - w i) := by
            rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
    · rw [TauCeti.erealIndicator_of_notMem hq, EReal.top_sub_coe, EReal.sub_top]
      exact bot_le
  · classical
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ η i - w i)
    let q₀ : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hq₀ : IsProbDist q₀ := isProbDist_ite_eq i₀
    refine le_trans ?_ (le_iSup (fun q : ι → ℝ ↦
        (dotPairing ι q (-w) : EReal) -
          (TauCeti.erealIndicator {q | IsProbDist q} q - ((∑ i, q i * η i : ℝ) : EReal))) q₀)
    rw [TauCeti.erealIndicator_of_mem hq₀, zero_sub, ← EReal.coe_neg, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    simp only [q₀, dotPairing_apply, Pi.neg_apply, mul_neg, ite_mul, one_mul, zero_mul,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith [hi₀]

private lemma attainment_of_fenchel_rockafellar_gap [Nonempty ι] {g : (ι → ℝ) → EReal} (η : ι → ℝ)
    {f₁ f₂ : (ι → ℝ) → EReal}
    (hf₁ : f₁ = fun q ↦
      TauCeti.erealIndicator {q | IsProbDist q} q - ((∑ i, q i * η i : ℝ) : EReal))
    (hf₁_conv : Convex ℝ {p : (ι → ℝ) × ℝ | f₁ p.1 ≤ (p.2 : EReal)})
    (hf₂_conv : Convex ℝ {p : (ι → ℝ) × ℝ | f₂ p.1 ≤ (p.2 : EReal)})
    (hf₁_bot : ∀ q, f₁ q ≠ ⊥) (hf₂_bot : ∀ q, f₂ q ≠ ⊥)
    (hqual : ∃ q₀ : ι → ℝ, f₁ q₀ ≠ ⊤ ∧ f₂ q₀ ≠ ⊤ ∧
      ∃ M' : ℝ, ∀ᶠ q in 𝓝 q₀, f₂ q ≤ (M' : EReal))
    (hinf_eq : (⨅ q : ι → ℝ, (f₁ q + f₂ q)) = ((-riskMeasure g η : ℝ) : EReal)) {lam : ℝ}
    (hf₂_conj : ∀ w : ι → ℝ, TauCeti.fenchelConjugate (dotPairing ι) f₂ w =
      closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam) :
    ∃ (w : ι → ℝ) (ν : ℝ), (∀ i, η i ≤ w i - ν) ∧
      ((riskMeasure g η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam - (ν : EReal) := by
  obtain ⟨_, ⟨ψ, _, _, hgap⟩, -⟩ := TauCeti.fenchel_rockafellar_duality_id
    hf₁_conv hf₂_conv hf₁_bot hf₂_bot hqual (by rw [hinf_eq]; exact EReal.coe_ne_bot _)
  let w : ι → ℝ := -fromStrongDualDot ψ
  let ν : ℝ := -Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i - w i)
  have hle_i : ∀ i, η i ≤ w i - ν := fun i ↦ by
    have hi := Finset.le_sup' (fun j ↦ η j - w j) (Finset.mem_univ i)
    dsimp only [ν]; linarith
  have hf₁_val : TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip f₁ ψ =
      ((-ν : ℝ) : EReal) := by
    rw [fenchelConjugate_topDualPairing_eq_dotPairing, show fromStrongDualDot ψ = -w by simp [w],
      hf₁, fenchelConjugate_indicator_isProbDist_sub_dot]
    simp [ν]
  have hf₂_val : TauCeti.fenchelConjugate (topDualPairing ℝ (ι → ℝ)).flip f₂ (-ψ) =
      closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam := by
    have hneg : fromStrongDualDot (-ψ) = w := by
      classical ext i; simp [w, fromStrongDualDot_apply]
    rw [fenchelConjugate_topDualPairing_eq_dotPairing, hneg, hf₂_conj w]
  rw [hinf_eq, hf₁_val, hf₂_val, ← EReal.coe_neg, sub_eq_add_neg, neg_neg] at hgap
  refine ⟨w, ν, hle_i, ?_⟩
  set P := closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam
  have hP_top : P ≠ ⊤ := fun htop ↦ by simp [htop] at hgap
  have hP_bot : P ≠ ⊥ := fun hbot ↦ by simp [hbot] at hgap
  obtain ⟨r, hr⟩ : ∃ r : ℝ, P = (r : EReal) :=
    ⟨P.toReal, (EReal.coe_toReal hP_top hP_bot).symm⟩
  rw [hr] at hgap ⊢; norm_cast at hgap ⊢; linarith

private lemma exists_closedPerspective_zero_attainment_of_eventually_le [Nonempty ι]
    {g : (ι → ℝ) → EReal} (hg : IsGenerator g) {q₀ : ι → ℝ} (hq₀ : IsProbDist q₀) {M : ℝ}
    (hM : ∀ᶠ q in 𝓝 q₀, g q ≤ (M : EReal)) (η : ι → ℝ)
    (hlam₀_eq : ((riskMeasure g η : ℝ) : EReal) =
      sSup ((fun q : ι → ℝ ↦ ((∑ i, q i * η i : ℝ) : EReal) - ((0 : ℝ) : EReal) * g q) ''
        {q | IsProbDist q ∧ g q ≠ ⊤}))
    {f₁ : (ι → ℝ) → EReal}
    (hf₁ : f₁ = fun q ↦
      TauCeti.erealIndicator {q | IsProbDist q} q - ((∑ i, q i * η i : ℝ) : EReal))
    (hf₁_conv : Convex ℝ {p : (ι → ℝ) × ℝ | f₁ p.1 ≤ (p.2 : EReal)})
    (hf₁_bot : ∀ q, f₁ q ≠ ⊥) (hf₁_q₀ : f₁ q₀ ≠ ⊤) :
    ∃ (w : ι → ℝ) (ν lam : ℝ), 0 ≤ lam ∧ (∀ i, η i ≤ w i - ν) ∧
      ((riskMeasure g η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam - (ν : EReal) := by
  let D : Set (ι → ℝ) := {q : ι → ℝ | g q ≠ ⊤}; let K : Set (ι → ℝ) := closure D
  have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hg.convex_epigraph
  obtain ⟨W, hW_sub, hW_open, hq₀W⟩ := mem_nhds_iff.1 hM
  have hW_D : W ⊆ D := fun q hq ↦ ne_top_of_lt ((hW_sub hq).trans_lt (EReal.coe_lt_top M))
  have hq₀_int : q₀ ∈ interior D := interior_maximal hW_D hW_open hq₀W
  have hK_bound : ∀ q : ι → ℝ, IsProbDist q → q ∈ K → ∑ i, q i * η i ≤ riskMeasure g η := by
    intro q hq hqK
    have hsub_t : ∀ t : ℝ, 0 < t → t < 1 →
        t * (∑ i, q₀ i * η i) + (1 - t) * (∑ i, q i * η i) ≤ riskMeasure g η := fun t ht0 ht1 ↦ by
      let qt := t • q₀ + (1 - t) • q
      have hqt_D : qt ∈ D := interior_subset (hD_conv.combo_interior_closure_mem_interior
        hq₀_int hqK ht0 (sub_nonneg.2 ht1.le) (by ring))
      have hle := le_sSup (s := (fun p : ι → ℝ ↦
          ((∑ i, p i * η i : ℝ) : EReal) - ((0 : ℝ) : EReal) * g p) ''
          {p | IsProbDist p ∧ g p ≠ ⊤})
        ⟨qt, ⟨convex_isProbDist hq₀ hq ht0.le (sub_nonneg.2 ht1.le) (by ring), hqt_D⟩, rfl⟩
      dsimp only at hle
      rw [← hlam₀_eq, ← EReal.coe_toReal hqt_D (hg.ne_bot qt), ← EReal.coe_mul, zero_mul,
        EReal.coe_zero, sub_zero, EReal.coe_le_coe_iff] at hle
      refine le_trans ?_ hle
      simp only [qt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]; exact le_rfl
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let d := |(∑ i, q₀ i * η i) - (∑ i, q i * η i)| + 1
    have hd_pos : 0 < d := by positivity
    let t := min (1 / 2) (ε / d); have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε hd_pos)
    have h1 := hsub_t t ht0 ((min_le_left _ _).trans_lt (by norm_num))
    have h2 : t * ((∑ i, q i * η i) - (∑ i, q₀ i * η i)) ≤ t * d := mul_le_mul_of_nonneg_left
      (by have := neg_abs_le ((∑ i, q₀ i * η i) - (∑ i, q i * η i)); dsimp only [d]; linarith)
      ht0.le
    have h3 : t * d ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / d))
      hd_pos.le).trans_eq (div_mul_cancel₀ _ hd_pos.ne')
    linarith
  let f₂ : (ι → ℝ) → EReal := TauCeti.erealIndicator K
  have hf₂_bot : ∀ q, f₂ q ≠ ⊥ := TauCeti.erealIndicator_ne_bot K
  have hinf_eq : (⨅ q : ι → ℝ, (f₁ q + f₂ q)) = ((-riskMeasure g η : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_iInf fun q ↦ ?_)
    · obtain ⟨q_att, hq_att, hmax⟩ := exists_mem_ambiguitySet_isGreatest hg η
      have hval : riskMeasure g η = ∑ i, q_att i * η i := by rw [riskMeasure_apply, hmax.csSup_eq]
      have hq_K : q_att ∈ K := subset_closure
        (ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_ambiguitySet_iff.mp hq_att).2)
      have hval_q : f₁ q_att + f₂ q_att = ((-riskMeasure g η : ℝ) : EReal) := by
        dsimp only [f₂]; rw [hf₁]; dsimp only
        rw [TauCeti.erealIndicator_of_mem (s := {q | IsProbDist q})
            (mem_ambiguitySet_iff.mp hq_att).1,
          TauCeti.erealIndicator_of_mem hq_K, zero_sub, add_zero, hval, EReal.coe_neg]
      exact hval_q ▸ iInf_le (fun q ↦ f₁ q + f₂ q) q_att
    · by_cases hq : IsProbDist q
      · by_cases hqK : q ∈ K
        · dsimp only [f₂]; rw [hf₁]; dsimp only
          rw [TauCeti.erealIndicator_of_mem (s := {p | IsProbDist p}) hq,
            TauCeti.erealIndicator_of_mem hqK, zero_sub, add_zero, ← EReal.coe_neg,
            EReal.coe_le_coe_iff]; linarith [hK_bound q hq hqK]
        · dsimp only [f₂]; rw [TauCeti.erealIndicator_of_notMem hqK,
            EReal.add_top_of_ne_bot (hf₁_bot q)]; exact le_top
      · rw [hf₁]; dsimp only; rw [TauCeti.erealIndicator_of_notMem (s := {p | IsProbDist p}) hq,
          EReal.top_sub_coe, EReal.top_add_of_ne_bot (hf₂_bot q)]; exact le_top
  have hf₂_conj : ∀ w : ι → ℝ, TauCeti.fenchelConjugate (dotPairing ι) f₂ w =
      closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w 0 := fun w ↦ by
    rw [closedPerspective_zero, recessionFun_fenchelConjugate_eq_sSup hg w,
      TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun q ↦ ?_) (sSup_le ?_)
    · by_cases hqK : q ∈ K
      · dsimp only [f₂]; rw [TauCeti.erealIndicator_of_mem hqK, sub_zero]
        have hclosed : IsClosed {p : ι → ℝ | ((dotPairing ι p w : ℝ) : EReal) ≤
            sSup ((fun q : ι → ℝ ↦ ((dotPairing ι q w : ℝ) : EReal)) '' D)} := by
          refine isClosed_Iic.preimage (continuous_coe_real_ereal.comp ?_)
          simp only [dotPairing_apply]; fun_prop
        have hsub : D ⊆ {p : ι → ℝ | ((dotPairing ι p w : ℝ) : EReal) ≤
            sSup ((fun q : ι → ℝ ↦ ((dotPairing ι q w : ℝ) : EReal)) '' D)} := fun p hp ↦ by
          simpa only [Set.mem_ofPred_eq] using le_sSup
            (s := (fun q : ι → ℝ ↦ ((dotPairing ι q w : ℝ) : EReal)) '' D) ⟨p, hp, rfl⟩
        exact (closure_minimal hsub hclosed) hqK
      · dsimp only [f₂]; rw [TauCeti.erealIndicator_of_notMem hqK, EReal.sub_top]; exact bot_le
    · rintro _ ⟨q, hqD, rfl⟩; have hle := TauCeti.sub_le_fenchelConjugate (dotPairing ι) f₂ q w
      dsimp only [f₂] at hle; rwa [TauCeti.erealIndicator_of_mem (subset_closure hqD), sub_zero,
        TauCeti.fenchelConjugate_apply] at hle
  have hqual_K : ∃ q₀ : ι → ℝ, f₁ q₀ ≠ ⊤ ∧ f₂ q₀ ≠ ⊤ ∧
      ∃ M' : ℝ, ∀ᶠ q in 𝓝 q₀, f₂ q ≤ (M' : EReal) :=
    ⟨q₀, hf₁_q₀, by dsimp only [f₂]; rw [TauCeti.erealIndicator_of_mem
        (subset_closure (hW_D hq₀W))]; exact EReal.zero_ne_top,
      0, Filter.Eventually.mono (hW_open.mem_nhds hq₀W) fun q hq ↦ by
        dsimp only [f₂]; rw [TauCeti.erealIndicator_of_mem (subset_closure (hW_D hq))]
        exact le_rfl⟩
  obtain ⟨w, ν, hle_i, hatt⟩ := attainment_of_fenchel_rockafellar_gap η hf₁ hf₁_conv
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hD_conv.closure) hf₁_bot hf₂_bot
    hqual_K hinf_eq hf₂_conj
  exact ⟨w, ν, 0, le_rfl, hle_i, hatt⟩

/-- **Exact dual attainment under ambient neighborhood boundedness**:
if `g` is bounded above on a neighborhood of some probability distribution `q₀`, then there exist
`w, ν, lam` with `0 ≤ lam`, `∀ i, η i ≤ w i - ν`, and
`ρ_g(η) = closedPerspective g⋆ w lam - ν`. -/
theorem exists_closedPerspective_attainment_of_eventually_le {g : (ι → ℝ) → EReal}
    (hg : IsGenerator g)
    (hqual : ∃ q₀ : ι → ℝ, IsProbDist q₀ ∧ ∃ M : ℝ, ∀ᶠ q in 𝓝 q₀, g q ≤ (M : EReal))
    (η : ι → ℝ) :
    ∃ (w : ι → ℝ) (ν lam : ℝ), 0 ≤ lam ∧ (∀ i, η i ≤ w i - ν) ∧
      ((riskMeasure g η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) w lam - (ν : EReal) := by
  obtain ⟨lam₀, hlam₀_nonneg, hlam₀_eq⟩ := exists_nonneg_riskMeasure_eq_sSup_sub_mul hg η
  obtain ⟨q₀, hq₀, M, hM⟩ := hqual; have : Nonempty ι := hq₀.nonempty
  let f₁ : (ι → ℝ) → EReal := fun q ↦
    TauCeti.erealIndicator {q | IsProbDist q} q - ((∑ i, q i * η i : ℝ) : EReal)
  have hf₁_conv : Convex ℝ {p : (ι → ℝ) × ℝ | f₁ p.1 ≤ (p.2 : EReal)} := by
    have hf₁_eq : f₁ = fun q ↦ TauCeti.erealIndicator {q | IsProbDist q} q +
        (((dotPairing ι q (-η) + (0 : ℝ) : ℝ) : EReal)) := by
      ext q; simp [f₁, sub_eq_add_neg, dotPairing_apply]
    rw [hf₁_eq]
    exact (TauCeti.convex_epigraph_add_affine_iff (dotPairing ι) (-η) 0).2
      (TauCeti.convex_epigraph_erealIndicator_iff.2 convex_isProbDist)
  have hf₁_bot : ∀ q, f₁ q ≠ ⊥ := fun q ↦ by
    dsimp only [f₁]; rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
    exact ⟨TauCeti.erealIndicator_ne_bot _ q, EReal.coe_ne_bot _⟩
  have hf₁_q₀ : f₁ q₀ ≠ ⊤ := by
    dsimp only [f₁]; rw [TauCeti.erealIndicator_of_mem (s := {q | IsProbDist q}) hq₀, zero_sub,
      ← EReal.coe_neg]; exact EReal.coe_ne_top _
  rcases eq_or_lt_of_le hlam₀_nonneg with rfl | hlam₀_pos
  · exact exists_closedPerspective_zero_attainment_of_eventually_le hg hq₀ hM η hlam₀_eq rfl
      hf₁_conv hf₁_bot hf₁_q₀
  · let f₂ : (ι → ℝ) → EReal := fun q ↦ (lam₀ : EReal) * g q
    have hf₂_bot : ∀ q, f₂ q ≠ ⊥ := fun q ↦
      (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hg.ne_bot q),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hlam₀_pos.le)⟩
    have hinf_eq : (⨅ q : ι → ℝ, (f₁ q + f₂ q)) = ((-riskMeasure g η : ℝ) : EReal) := by
      refine le_antisymm ?_ (le_iInf fun q ↦ ?_)
      · refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_; rw [EReal.coe_lt_coe_iff] at hr
        have hlt_sup : ((-r : ℝ) : EReal) <
            sSup ((fun q : ι → ℝ ↦ ((∑ i, q i * η i : ℝ) : EReal) - (lam₀ : EReal) * g q) ''
              {q | IsProbDist q ∧ g q ≠ ⊤}) := by rw [← hlam₀_eq, EReal.coe_lt_coe_iff]; linarith
        obtain ⟨_, ⟨q, ⟨hq, hq_top⟩, rfl⟩, hq_lt⟩ := lt_sSup_iff.1 hlt_sup; dsimp only at hq_lt
        rw [← EReal.coe_toReal hq_top (hg.ne_bot q), ← EReal.coe_mul, ← EReal.coe_sub,
          EReal.coe_lt_coe_iff] at hq_lt
        refine (iInf_le (fun p ↦ f₁ p + f₂ p) q).trans ?_; dsimp only [f₁, f₂]
        rw [TauCeti.erealIndicator_of_mem (s := {p | IsProbDist p}) hq, zero_sub,
          ← EReal.coe_toReal hq_top (hg.ne_bot q), ← EReal.coe_mul, ← EReal.coe_neg,
          ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      · by_cases hq : IsProbDist q
        · rcases eq_or_ne (g q) ⊤ with hqt | hqt
          · dsimp only [f₁, f₂]; rw [hqt, EReal.coe_mul_top_of_pos hlam₀_pos,
              EReal.add_top_of_ne_bot (hf₁_bot q)]; exact le_top
          · have hle := le_sSup (s := (fun p : ι → ℝ ↦
                ((∑ i, p i * η i : ℝ) : EReal) - (lam₀ : EReal) * g p) ''
                {p | IsProbDist p ∧ g p ≠ ⊤}) ⟨q, ⟨hq, hqt⟩, rfl⟩
            dsimp only at hle; rw [← hlam₀_eq, ← EReal.coe_toReal hqt (hg.ne_bot q),
              ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
            dsimp only [f₁, f₂]; rw [TauCeti.erealIndicator_of_mem (s := {p | IsProbDist p}) hq,
              zero_sub, ← EReal.coe_toReal hqt (hg.ne_bot q), ← EReal.coe_mul, ← EReal.coe_neg,
              ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
        · dsimp only [f₁]; rw [TauCeti.erealIndicator_of_notMem (s := {p | IsProbDist p}) hq,
            EReal.top_sub_coe, EReal.top_add_of_ne_bot (hf₂_bot q)]; exact le_top
    have hgq₀_top : g q₀ ≠ ⊤ := ne_top_of_lt ((hM.self_of_nhds).trans_lt (EReal.coe_lt_top M))
    have hf₂_q₀ : f₂ q₀ ≠ ⊤ := by
      dsimp only [f₂]; rw [← EReal.coe_toReal hgq₀_top (hg.ne_bot q₀), ← EReal.coe_mul]
      exact EReal.coe_ne_top _
    have hqual_f₂ : ∃ q₀ : ι → ℝ, f₁ q₀ ≠ ⊤ ∧ f₂ q₀ ≠ ⊤ ∧
        ∃ M' : ℝ, ∀ᶠ q in 𝓝 q₀, f₂ q ≤ (M' : EReal) :=
      ⟨q₀, hf₁_q₀, hf₂_q₀, lam₀ * M, hM.mono fun q hq ↦ by
        simpa only [f₂, EReal.coe_mul] using
          mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.2 hlam₀_pos.le)⟩
    obtain ⟨w, ν, hle_i, hatt⟩ := attainment_of_fenchel_rockafellar_gap η rfl hf₁_conv
      ((TauCeti.convex_epigraph_coe_mul_iff hlam₀_pos g).2 hg.convex_epigraph) hf₁_bot hf₂_bot
      hqual_f₂ hinf_eq fun w ↦ by
        rw [closedPerspective_of_pos _ w hlam₀_pos]
        exact TauCeti.fenchelConjugate_const_mul (dotPairing ι) hlam₀_pos g w
    exact ⟨w, ν, lam₀, hlam₀_pos.le, hle_i, hatt⟩

/-- **Exact dual attainment under simplex-supported domain**:
if `dom(g) ⊆ Δ_ι`, then there exists `lam ≥ 0` attaining `ρ_g(η) = closedPerspective g⋆ η lam` at
`w = η, ν = 0`. -/
theorem exists_closedPerspective_attainment_of_dom_subset_isProbDist {g : (ι → ℝ) → EReal}
    (hg : IsGenerator g) (hdom : ∀ q : ι → ℝ, g q ≠ ⊤ → IsProbDist q) (η : ι → ℝ) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      ((riskMeasure g η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) g) η lam := by
  obtain ⟨lam₀, hlam₀_nonneg, hlam₀_eq⟩ := exists_nonneg_riskMeasure_eq_sSup_sub_mul hg η
  refine ⟨lam₀, hlam₀_nonneg, ?_⟩
  rcases eq_or_lt_of_le hlam₀_nonneg with rfl | hlam₀_pos
  · have hz : ∀ q, g q ≠ ⊤ → ((∑ i, q i * η i : ℝ) : EReal) - ((0 : ℝ) : EReal) * g q =
        ((dotPairing ι q η : ℝ) : EReal) := fun q hqt ↦ by
      rw [← EReal.coe_toReal hqt (hg.ne_bot q), ← EReal.coe_mul, zero_mul, EReal.coe_zero,
        sub_zero, dotPairing_apply]
    rw [closedPerspective_zero, recessionFun_fenchelConjugate_eq_sSup hg η, hlam₀_eq]
    congr 1; ext x; exact
      ⟨fun ⟨q, ⟨_, h⟩, he⟩ ↦ ⟨q, h, (hz q h).symm.trans he⟩,
       fun ⟨q, h, he⟩ ↦ ⟨q, ⟨hdom q h, h⟩, (hz q h).trans he⟩⟩
  · rw [closedPerspective_of_pos _ η hlam₀_pos,
      ← TauCeti.fenchelConjugate_const_mul (dotPairing ι) hlam₀_pos g η,
      TauCeti.fenchelConjugate_apply, hlam₀_eq]
    refine le_antisymm (sSup_le ?_) (iSup_le fun q ↦ ?_)
    · rintro _ ⟨q, ⟨_, _⟩, rfl⟩
      exact le_iSup (fun p : ι → ℝ ↦ (dotPairing ι p η : EReal) - (lam₀ : EReal) * g p) q
    · rcases eq_or_ne (g q) ⊤ with hgt | hgt
      · rw [hgt, EReal.coe_mul_top_of_pos hlam₀_pos, EReal.sub_top]; exact bot_le
      · exact le_sSup ⟨q, ⟨hdom q hgt, hgt⟩, rfl⟩

end StrongDualityAndAttainment

section Witnesses

private lemma convexOn_norm_sub_const_fin2 {c : ℝ} :
    ConvexOn ℝ Set.univ (fun q : Fin 2 → ℝ ↦ ‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hsub : a • x + b • y - (fun _ ↦ (1 / 2 : ℝ)) =
      a • (x - (fun _ ↦ (1 / 2 : ℝ))) + b • (y - (fun _ ↦ (1 / 2 : ℝ))) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - 1 / 2 = a * x i + b * y i - (a + b) * (1 / 2) := by rw [hab, one_mul]
      _ = a * (x i - 1 / 2) + b * (y i - 1 / 2) := by ring
  have hnorm := (norm_add_le (a • (x - fun _ ↦ (1 / 2 : ℝ)))
      (b • (y - fun _ ↦ (1 / 2 : ℝ)))).trans (add_le_add
    (by rw [norm_smul, Real.norm_of_nonneg ha]) (by rw [norm_smul, Real.norm_of_nonneg hb]))
  rw [← hsub] at hnorm; have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith [hnorm, hc]

private lemma isGenerator_norm_sub_pos_fin2 {c : ℝ} (hc : 0 < c) :
    IsGenerator (fun q : Fin 2 → ℝ ↦ ((‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - c : ℝ) : EReal)) := by
  refine ⟨TauCeti.isProper_coe _, ?_, (continuous_coe_real_ereal.comp
      ((continuous_id.sub continuous_const).norm.sub continuous_const)).lowerSemicontinuous,
    fun _ ↦ (1 / 2 : ℝ), ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_⟩
  · simpa only [Set.mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.mp convexOn_norm_sub_const_fin2
  · change ((‖(fun _ : Fin 2 ↦ (1 / 2 : ℝ)) - (fun _ ↦ (1 / 2 : ℝ))‖ - c : ℝ) : EReal) < 0
    rw [sub_self, norm_zero, zero_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith

private lemma eventually_le_of_norm_sub_const_fin2 {c : ℝ} :
    ∃ q₀ : Fin 2 → ℝ, IsProbDist q₀ ∧ ∃ M : ℝ,
      ∀ᶠ q in 𝓝 q₀, ((‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - c : ℝ) : EReal) ≤ (M : EReal) := by
  let u : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  refine ⟨u, ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, 1 - c, ?_⟩
  have hcont : Continuous (fun q : Fin 2 → ℝ ↦ ‖q - u‖ - c) :=
    (continuous_id.sub continuous_const).norm.sub continuous_const
  exact (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simp : ‖u - u‖ - c < 1 - c))).mono
    fun _ hq ↦ EReal.coe_le_coe_iff.2 hq.le

private lemma riskMeasure_norm_sub_quarter_fin2 {g : (Fin 2 → ℝ) → EReal}
    (hg_prob : ∀ q, IsProbDist q →
      g q = ((‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - (1 / 4 : ℝ) : ℝ) : EReal)) :
    riskMeasure g ![0, 1] = 3 / 4 := by
  let u : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ); let q_att : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hq_prob : IsProbDist q_att := ⟨fun i ↦ by fin_cases i <;> norm_num [q_att],
    by rw [Fin.sum_univ_two]; norm_num [q_att]⟩
  have hq_norm : ‖q_att - u‖ ≤ 1 / 4 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
    fin_cases i <;> simp [q_att, u, Real.norm_eq_abs] <;> norm_num
  have hq_amb : q_att ∈ ambiguitySet g := mem_ambiguitySet_iff.mpr ⟨hq_prob, by
    rw [hg_prob q_att hq_prob, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith⟩
  have hmax : IsGreatest ((fun p : Fin 2 → ℝ ↦ ∑ i, p i * (![0, 1] : Fin 2 → ℝ) i) ''
      ambiguitySet g) (3 / 4) := by
    refine ⟨⟨q_att, hq_amb, by dsimp only; rw [Fin.sum_univ_two]; norm_num [q_att]⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hqp := (mem_ambiguitySet_iff.mp hq).1; have hqg := (mem_ambiguitySet_iff.mp hq).2
    rw [hg_prob q hqp, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hqg
    have h0 : ‖(q - u) 0‖ ≤ ‖q - u‖ := norm_le_pi_norm (q - u) 0
    rw [Pi.sub_apply, Real.norm_eq_abs] at h0
    have hle_abs := neg_abs_le (q 0 - u 0)
    have hsum1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hqp.sum_eq_one
    dsimp only; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      mul_one, zero_add]
    dsimp only [u] at hle_abs; linarith
  rw [riskMeasure_apply, hmax.csSup_eq]

/-- Concrete `Fin 2` witness for `exists_closedPerspective_attainment_of_eventually_le` with
strictly positive multiplier `lam = 1 > 0` (`g(q) = ‖q - (1/2, 1/2)‖ - 1/4`, `η = ![0, 1]`),
together with verification that no `lam = 0` triple attains the optimum `3 / 4`. -/
theorem exists_closedPerspective_attainment_fin2_pos :
    ∃ (g : (Fin 2 → ℝ) → EReal) (η w : Fin 2 → ℝ) (ν lam : ℝ),
      IsGenerator g ∧ (∃ q₀ : Fin 2 → ℝ, IsProbDist q₀ ∧
        ∃ M : ℝ, ∀ᶠ q in 𝓝 q₀, g q ≤ (M : EReal)) ∧
      0 < lam ∧ (∀ i, η i ≤ w i - ν) ∧ riskMeasure g η = 3 / 4 ∧
      ((riskMeasure g η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing (Fin 2)) g) w lam - (ν : EReal) ∧
      ∀ (w' : Fin 2 → ℝ) (ν' : ℝ), (∀ i, η i ≤ w' i - ν') →
        ((riskMeasure g η : ℝ) : EReal) <
          closedPerspective (TauCeti.fenchelConjugate (dotPairing (Fin 2)) g) w' 0 -
            (ν' : EReal) := by
  let u : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let g : (Fin 2 → ℝ) → EReal := fun q ↦ ((‖q - u‖ - (1 / 4 : ℝ) : ℝ) : EReal)
  let η : Fin 2 → ℝ := ![0, 1]; let w : Fin 2 → ℝ := ![-1 / 2, 1 / 2]; let ν : ℝ := -1 / 2
  have hg : IsGenerator g := isGenerator_norm_sub_pos_fin2 (by norm_num)
  have hrisk : riskMeasure g η = 3 / 4 := riskMeasure_norm_sub_quarter_fin2 fun _ _ ↦ rfl
  have hconj_w : TauCeti.fenchelConjugate (dotPairing (Fin 2)) g w = ((1 / 4 : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]; refine le_antisymm (iSup_le fun q ↦ ?_) ?_
    · dsimp only [g]; rw [← EReal.coe_sub, EReal.coe_le_coe_iff, dotPairing_apply, Fin.sum_univ_two]
      have h0 : |q 0 - 1 / 2| ≤ ‖q - u‖ := by
        simpa [u, Real.norm_eq_abs] using norm_le_pi_norm (q - u) 0
      have h1 : |q 1 - 1 / 2| ≤ ‖q - u‖ := by
        simpa [u, Real.norm_eq_abs] using norm_le_pi_norm (q - u) 1
      have ha0 := neg_abs_le (q 0 - 1 / 2); have ha1 := le_abs_self (q 1 - 1 / 2)
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · refine le_trans ?_ (le_iSup (fun q : Fin 2 → ℝ ↦ (dotPairing (Fin 2) q w : EReal) - g q) u)
      dsimp only [g]; rw [sub_self, norm_zero, zero_sub, dotPairing_apply, Fin.sum_univ_two,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      simp only [u, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  refine ⟨g, η, w, ν, 1, hg, eventually_le_of_norm_sub_const_fin2, one_pos,
    fun i ↦ by fin_cases i <;> norm_num [η, w, ν], hrisk, ?_, fun w' ν' hle' ↦ ?_⟩
  · rw [hrisk, closedPerspective_of_pos _ w one_pos, inv_one, one_smul, hconj_w, EReal.coe_one,
      one_mul, ← EReal.coe_sub]; norm_num [ν]
  · rw [hrisk, closedPerspective_zero, recessionFun_fenchelConjugate_eq_sSup hg w']
    by_cases hw' : w' = 0
    · have hrec0 : sSup ((fun q : Fin 2 → ℝ ↦ ((dotPairing (Fin 2) q w' : ℝ) : EReal)) ''
          {q | g q ≠ ⊤}) = 0 := by
        rw [← recessionFun_fenchelConjugate_eq_sSup hg w', hw']
        exact TauCeti.recessionFun_zero hg.isProper_fenchelConjugate
      have h1 : 1 ≤ -ν' := by simpa [η, hw'] using hle' 1
      rw [hrec0, zero_sub, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
    · obtain ⟨k, hwk⟩ : ∃ k : Fin 2, w' k ≠ 0 := by by_contra! hzero; exact hw' (funext hzero)
      have htop : sSup ((fun q : Fin 2 → ℝ ↦ ((dotPairing (Fin 2) q w' : ℝ) : EReal)) ''
          {q | g q ≠ ⊤}) = ⊤ := by
        refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
        let qz : Fin 2 → ℝ := fun i ↦ if i = k then (z + 1) / w' k else 0
        refine le_trans ?_ (le_sSup ⟨qz, EReal.coe_ne_top _, rfl⟩)
        rw [EReal.coe_le_coe_iff, dotPairing_apply]
        have hsum_qz : ∑ i : Fin 2, qz i * w' i = z + 1 := by
          simp only [qz, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact div_mul_cancel₀ (z + 1) hwk
        linarith
      rw [htop, EReal.top_sub_coe]; exact EReal.coe_lt_top (3 / 4)

/-- Concrete `Fin 2` witness for `exists_closedPerspective_attainment_of_eventually_le` attaining
at the boundary `lam = 0` (`g(q) = ‖q - (1/2, 1/2)‖ - 1/2`, `η = ![0, 1]`,
`(w, ν, lam) = (0, -1, 0)`). -/
theorem exists_closedPerspective_attainment_fin2_zero :
    ∃ (g : (Fin 2 → ℝ) → EReal) (η w : Fin 2 → ℝ) (ν : ℝ),
      IsGenerator g ∧ (∃ q₀ : Fin 2 → ℝ, IsProbDist q₀ ∧
        ∃ M : ℝ, ∀ᶠ q in 𝓝 q₀, g q ≤ (M : EReal)) ∧
      (∀ i, η i ≤ w i - ν) ∧ riskMeasure g η = 1 ∧
      ((riskMeasure g η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing (Fin 2)) g) w 0 -
          (ν : EReal) := by
  let u : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let g : (Fin 2 → ℝ) → EReal := fun q ↦ ((‖q - u‖ - (1 / 2 : ℝ) : ℝ) : EReal)
  let η : Fin 2 → ℝ := ![0, 1]
  have hg : IsGenerator g := isGenerator_norm_sub_pos_fin2 (by norm_num)
  have hrisk : riskMeasure g η = 1 := by
    let q_att : Fin 2 → ℝ := ![0, 1]
    have hq_prob : IsProbDist q_att := ⟨fun i ↦ by fin_cases i <;> norm_num [q_att],
      by rw [Fin.sum_univ_two]; norm_num [q_att]⟩
    have hq_norm : ‖q_att - u‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
      fin_cases i <;> norm_num [q_att, u, Real.norm_eq_abs]
    have hq_amb : q_att ∈ ambiguitySet g := mem_ambiguitySet_iff.mpr ⟨hq_prob, by
      dsimp only [g]; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith⟩
    have hmax : IsGreatest ((fun p : Fin 2 → ℝ ↦ ∑ i, p i * η i) '' ambiguitySet g) 1 := by
      refine ⟨⟨q_att, hq_amb, by dsimp only; rw [Fin.sum_univ_two]; norm_num [q_att, η]⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩; dsimp only; rw [Fin.sum_univ_two]
      simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        mul_one, zero_add]; exact (mem_ambiguitySet_iff.mp hq).1.le_one 1
    rw [riskMeasure_apply, hmax.csSup_eq]
  refine ⟨g, η, 0, -1, hg, eventually_le_of_norm_sub_const_fin2,
    fun i ↦ by fin_cases i <;> norm_num [η], hrisk, ?_⟩
  rw [hrisk, closedPerspective_zero_zero hg.isProper_fenchelConjugate, zero_sub, EReal.coe_neg,
    neg_neg]

/-- Concrete `Fin 2` witness for `exists_closedPerspective_attainment_of_dom_subset_isProbDist`
with simplex-supported domain (`dom(g) = Δ_{Fin 2}`), attaining `ρ_g(η) = 3 / 4` at
`w = η`, `ν = 0`, `lam = 1`. -/
theorem exists_closedPerspective_attainment_dom_subset_isProbDist_fin2 :
    ∃ (g : (Fin 2 → ℝ) → EReal) (η : Fin 2 → ℝ) (lam : ℝ),
      IsGenerator g ∧ (∀ q : Fin 2 → ℝ, g q ≠ ⊤ → IsProbDist q) ∧ 0 ≤ lam ∧
      riskMeasure g η = 3 / 4 ∧
      ((riskMeasure g η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing (Fin 2)) g) η lam := by
  classical
  let u : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let g : (Fin 2 → ℝ) → EReal := fun q ↦
    if IsProbDist q then ((‖q - u‖ - (1 / 4 : ℝ) : ℝ) : EReal) else ⊤
  let η : Fin 2 → ℝ := ![0, 1]
  have hu_prob : IsProbDist u := ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_iff.2 ⟨fun q ↦ by
      dsimp only [g]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot],
    ⟨u, by dsimp only [g]; rw [ite_eq_left hu_prob]; exact EReal.coe_ne_top _⟩⟩
  have hg_conv : Convex ℝ {p : (Fin 2 → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1
      (convexOn_norm_sub_const_fin2.subset (Set.subset_univ _) convex_isProbDist)
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · simp [isClosed_univ]
    rcases eq_or_ne y ⊥ with rfl | hy_bot
    · have hemp : g ⁻¹' Iic ⊥ = ∅ := by
        ext q; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false, g]
        split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
      exact hemp ▸ isClosed_empty
    · lift y to ℝ using ⟨hy_top, hy_bot⟩
      have hpre : g ⁻¹' Iic (y : EReal) =
          {q : Fin 2 → ℝ | IsProbDist q} ∩ {q : Fin 2 → ℝ | ‖q - u‖ - (1 / 4 : ℝ) ≤ y} := by
        ext q; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]; dsimp only [g]
        by_cases hq : IsProbDist q
        · rw [ite_eq_left hq, EReal.coe_le_coe_iff]; exact ⟨fun h ↦ ⟨hq, h⟩, fun h ↦ h.2⟩
        · rw [ite_eq_right hq, top_le_iff]
          exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _), fun h ↦ absurd h.1 hq⟩
      exact hpre ▸ isClosed_isProbDist.inter (isClosed_le
        ((continuous_id.sub continuous_const).norm.sub continuous_const) continuous_const)
  have hg_slater : g u < (0 : EReal) := by
    dsimp only [g]; rw [ite_eq_left hu_prob, sub_self, norm_zero, zero_sub, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]; norm_num
  have hg : IsGenerator g := ⟨hg_prop, hg_conv, hg_lsc, u, hu_prob, hg_slater⟩
  have hdom : ∀ q : Fin 2 → ℝ, g q ≠ ⊤ → IsProbDist q := fun q hqt ↦ by
    by_contra hnot; dsimp only [g] at hqt; rw [ite_eq_right hnot] at hqt; exact hqt rfl
  have hrisk : riskMeasure g η = 3 / 4 :=
    riskMeasure_norm_sub_quarter_fin2 fun q hqp ↦ by dsimp only [g]; rw [ite_eq_left hqp]
  let q_att : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hq_prob : IsProbDist q_att := ⟨fun i ↦ by fin_cases i <;> norm_num [q_att],
    by rw [Fin.sum_univ_two]; norm_num [q_att]⟩
  have hq_norm : ‖q_att - u‖ ≤ 1 / 4 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
    fin_cases i <;> simp [q_att, u, Real.norm_eq_abs] <;> norm_num
  have hconj_η : TauCeti.fenchelConjugate (dotPairing (Fin 2)) g η = ((3 / 4 : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]; refine le_antisymm (iSup_le fun q ↦ ?_) ?_
    · by_cases hqp : IsProbDist q
      · dsimp only [g]; rw [ite_eq_left hqp, ← EReal.coe_sub, EReal.coe_le_coe_iff,
          dotPairing_apply, Fin.sum_univ_two]
        have h0 : |q 0 - 1 / 2| ≤ ‖q - u‖ := by
          simpa [u, Real.norm_eq_abs] using norm_le_pi_norm (q - u) 0
        have hneg := neg_le_abs (q 0 - 1 / 2)
        have hsum1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hqp.sum_eq_one
        simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      · have htop : g q = ⊤ := by dsimp only [g]; rw [ite_eq_right hqp]
        rw [htop, EReal.sub_top]; exact bot_le
    · refine le_trans ?_
        (le_iSup (fun q : Fin 2 → ℝ ↦ (dotPairing (Fin 2) q η : EReal) - g q) q_att)
      dsimp only [g]; rw [ite_eq_left hq_prob, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        dotPairing_apply, Fin.sum_univ_two]
      norm_num [q_att, η] at hq_norm ⊢; linarith
  refine ⟨g, η, 1, hg, hdom, zero_le_one, hrisk, ?_⟩
  rw [hrisk, closedPerspective_of_pos _ η one_pos, inv_one, one_smul, hconj_η, EReal.coe_one,
    one_mul]

end Witnesses

end PaperLib.ProbabilityTheory.RiskEnvelope

end
