/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.Control.BolzaProblem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Radial Perspective Slopes, Suslin Selection, and McShane–Whitney Extension

Interval characterization of the radial perspective convex subdifferential
$\partial_\mu \bigl(\Lambda(s, y, u / \mu)\,\mu\bigr)\big|_{\mu = 1}$, Suslin measurable
projection and Borel selection of slope witnesses for Borel-reduced Lagrangians, and the
McShane–Whitney $W^{1,1}$ Lipschitz-potential extension on full-measure subsets of compact
intervals.

## Main declarations

* `OptimalControl.radialMuSlope`, `OptimalControl.radialMuLeftSup`,
  `OptimalControl.radialMuRightInf`: perspective secant slope and left/right endpoints of
  `OptimalControl.radialMuSubdiff`.
* `OptimalControl.mem_radialMuSubdiff_iff_radialMuLeftSup_le_and_le_radialMuRightInf`: exact
  interval characterization of `OptimalControl.radialMuSubdiff`.
* `OptimalControl.radialMuLeftSup_ne_bot_of_isOpen`,
  `OptimalControl.radialMuRightInf_ne_top_of_isOpen`: finiteness criteria from radial domain
  openness.
* `OptimalControl.nullMeasurableSet_radialMuLeftSup_gt`,
  `OptimalControl.nullMeasurableSet_radialMuRightInf_lt`,
  `OptimalControl.exists_borel_subset_radialMuLeftSup_gt_and_selector`,
  `OptimalControl.exists_borel_subset_radialMuRightInf_lt_and_selector`: universal measurability
  and Borel slope selection on positive-measure subsets via `MeasurableProjection` and
  `FilippovSelection`.
* `OptimalControl.mcshaneAcExtension`,
  `OptimalControl.memW11_and_ae_abs_deriv_le_of_mcshaneAcExtension`: McShane–Whitney $W^{1,1}$
  selection between $\alpha$ and $\beta$ with a.e. derivative bounded by an integrable weight.

## Literature references

* E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. 40 (1934), 837--842.
* P. Bettiol and C. Mariconda, *Regularity and necessary conditions for a Bolza optimal control
  problem*, J. Math. Anal. Appl. 489 (2020), no. 1, 124123.
* P. Bettiol and C. Mariconda, *A Du Bois--Reymond convex inclusion for non-autonomous problems of
  the Calculus of Variations and regularity of minimizers*, Appl. Math. Optim. 83 (2021),
  2083--2107.

## References

* Piernicola Bettiol, Carlo Mariconda, *Uniform boundedness for the optimal controls of a
  discontinuous, non-convex Bolza problem*, arXiv:2201.06158 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimalControl

section RadialSlopes

variable {E F : Type*}

/-- Secant slope of the perspective function $\mu \mapsto \Lambda(s, y, \mu^{-1} u)\,\mu$
between $1$ and $\mu \neq 1$:
$\bigl((\Lambda(s, y, \mu^{-1} u)).\mathrm{toReal}\,\mu - (\Lambda(s, y, u)).\mathrm{toReal}\bigr)
/ (\mu - 1)$. -/
def radialMuSlope [SMul ℝ F] (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) (μ : ℝ) : ℝ :=
  ((Λ s y (μ⁻¹ • u)).toReal * μ - (Λ s y u).toReal) / (μ - 1)

/-- Definitional unfolding of `OptimalControl.radialMuSlope`. -/
theorem radialMuSlope_def [SMul ℝ F] (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) (μ : ℝ) :
    radialMuSlope Λ s y u μ =
      ((Λ s y (μ⁻¹ • u)).toReal * μ - (Λ s y u).toReal) / (μ - 1) := by rfl

/-- Evaluation formula for `OptimalControl.radialMuSlope`. -/
@[simp, grind =]
theorem radialMuSlope_apply [SMul ℝ F] (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) (μ : ℝ) :
    radialMuSlope Λ s y u μ =
      ((Λ s y (μ⁻¹ • u)).toReal * μ - (Λ s y u).toReal) / (μ - 1) := by rfl

/-- Left perspective subdifferential endpoint
$\alpha(s, y, u) := \sup \{ \text{radialMuSlope}(\mu) : 0 < \mu < 1,\ \Lambda(s, y, u/\mu) <
+\infty \} \in [-\infty, +\infty]$. -/
def radialMuLeftSup [SMul ℝ F] (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) : EReal :=
  ⨆ μ ∈ {μ : ℝ | 0 < μ ∧ μ < 1 ∧ Λ s y (μ⁻¹ • u) < ⊤},
    (radialMuSlope Λ s y u μ : EReal)

/-- Definitional unfolding of `OptimalControl.radialMuLeftSup`. -/
theorem radialMuLeftSup_def [SMul ℝ F] (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) :
    radialMuLeftSup Λ s y u =
      ⨆ μ ∈ {μ : ℝ | 0 < μ ∧ μ < 1 ∧ Λ s y (μ⁻¹ • u) < ⊤},
        (radialMuSlope Λ s y u μ : EReal) := by rfl

/-- Right perspective subdifferential endpoint
$\beta(s, y, u) := \inf \{ \text{radialMuSlope}(\mu) : \mu > 1,\ \Lambda(s, y, u/\mu) < +\infty \}
\in [-\infty, +\infty]$. -/
def radialMuRightInf [SMul ℝ F] (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) : EReal :=
  ⨅ μ ∈ {μ : ℝ | 1 < μ ∧ Λ s y (μ⁻¹ • u) < ⊤},
    (radialMuSlope Λ s y u μ : EReal)

/-- Definitional unfolding of `OptimalControl.radialMuRightInf`. -/
theorem radialMuRightInf_def [SMul ℝ F] (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) :
    radialMuRightInf Λ s y u =
      ⨅ μ ∈ {μ : ℝ | 1 < μ ∧ Λ s y (μ⁻¹ • u) < ⊤},
        (radialMuSlope Λ s y u μ : EReal) := by rfl

/-- Strict lower-bound characterization for `OptimalControl.radialMuLeftSup`. -/
theorem lt_radialMuLeftSup_iff [SMul ℝ F] {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F}
    {q : ℝ} :
    (q : EReal) < radialMuLeftSup Λ s y u ↔
      ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ Λ s y (μ⁻¹ • u) < ⊤ ∧ q < radialMuSlope Λ s y u μ := by
  simp only [radialMuLeftSup_def, lt_iSup_iff, mem_ofPred_eq, EReal.coe_lt_coe_iff, exists_prop]
  tauto

/-- Strict upper-bound characterization for `OptimalControl.radialMuRightInf`. -/
theorem radialMuRightInf_lt_iff [SMul ℝ F] {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F}
    {q : ℝ} :
    radialMuRightInf Λ s y u < (q : EReal) ↔
      ∃ μ : ℝ, 1 < μ ∧ Λ s y (μ⁻¹ • u) < ⊤ ∧ radialMuSlope Λ s y u μ < q := by
  simp only [radialMuRightInf_def, iInf_lt_iff, mem_ofPred_eq, EReal.coe_lt_coe_iff, exists_prop]
  tauto

/-- Upper-bound characterization for `OptimalControl.radialMuLeftSup`. -/
theorem radialMuLeftSup_le_iff [SMul ℝ F] {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F}
    {p : ℝ} :
    radialMuLeftSup Λ s y u ≤ (p : EReal) ↔
      ∀ μ : ℝ, 0 < μ → μ < 1 → Λ s y (μ⁻¹ • u) < ⊤ → radialMuSlope Λ s y u μ ≤ p := by
  simp only [radialMuLeftSup_def, iSup₂_le_iff, mem_ofPred_eq, EReal.coe_le_coe_iff]
  exact ⟨fun h μ h0 h1 hf ↦ h μ ⟨h0, h1, hf⟩, fun h μ ⟨h0, h1, hf⟩ ↦ h μ h0 h1 hf⟩

/-- Lower-bound characterization for `OptimalControl.radialMuRightInf`. -/
theorem le_radialMuRightInf_iff [SMul ℝ F] {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F}
    {p : ℝ} :
    (p : EReal) ≤ radialMuRightInf Λ s y u ↔
      ∀ μ : ℝ, 1 < μ → Λ s y (μ⁻¹ • u) < ⊤ → p ≤ radialMuSlope Λ s y u μ := by
  simp only [radialMuRightInf_def, le_iInf₂_iff, mem_ofPred_eq, EReal.coe_le_coe_iff]
  exact ⟨fun h μ h1 hf ↦ h μ ⟨h1, hf⟩, fun h μ ⟨h1, hf⟩ ↦ h μ h1 hf⟩

/-- Exact interval characterization of `OptimalControl.radialMuSubdiff` when $\Lambda(s, y, u)$ is
finite and $\Lambda(s, y, \cdot)$ avoids $-\infty$:
$p \in \partial_\mu \bigl(\Lambda(s, y, u/\mu)\mu\bigr)\big|_{\mu = 1} \iff \alpha(s, y, u) \le p
\le \beta(s, y, u)$. -/
theorem mem_radialMuSubdiff_iff_radialMuLeftSup_le_and_le_radialMuRightInf [MulAction ℝ F]
    {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F} {p : ℝ}
    (hbot : Λ s y u ≠ ⊥) (htop : Λ s y u ≠ ⊤) (hnb : ∀ w, Λ s y w ≠ ⊥) :
    p ∈ radialMuSubdiff Λ s y u ↔
      radialMuLeftSup Λ s y u ≤ (p : EReal) ∧ (p : EReal) ≤ radialMuRightInf Λ s y u := by
  rw [mem_radialMuSubdiff_iff, radialMuLeftSup_le_iff, le_radialMuRightInf_iff]
  set ℓ : ℝ := (Λ s y u).toReal
  have hℓ : Λ s y u = (ℓ : EReal) := (EReal.coe_toReal htop hbot).symm
  constructor
  · rintro ⟨_, _, hμ_all⟩
    refine ⟨fun μ h0 h1 hfin ↦ ?_, fun μ h1 hfin ↦ ?_⟩
    · have hμ := hμ_all μ h0
      have hne_bot := hnb (μ⁻¹ • u)
      set v : ℝ := (Λ s y (μ⁻¹ • u)).toReal
      have hv : Λ s y (μ⁻¹ • u) = (v : EReal) := (EReal.coe_toReal hfin.ne hne_bot).symm
      rw [hℓ, hv, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hμ
      rw [radialMuSlope_apply]
      have hneg : μ - 1 < 0 := sub_neg.mpr h1
      exact (div_le_iff_of_neg hneg).mpr (by linarith)
    · have hμ := hμ_all μ (zero_lt_one.trans h1)
      have hne_bot := hnb (μ⁻¹ • u)
      set v : ℝ := (Λ s y (μ⁻¹ • u)).toReal
      have hv : Λ s y (μ⁻¹ • u) = (v : EReal) := (EReal.coe_toReal hfin.ne hne_bot).symm
      rw [hℓ, hv, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hμ
      rw [radialMuSlope_apply]
      have hpos : 0 < μ - 1 := sub_pos.mpr h1
      exact (le_div_iff₀ hpos).mpr (by linarith)
  · rintro ⟨hleft, hright⟩
    refine ⟨hbot, htop, fun μ hμ ↦ ?_⟩
    cases hval : Λ s y (μ⁻¹ • u) with
    | bot => exact absurd hval (hnb (μ⁻¹ • u))
    | top =>
      rw [EReal.top_mul_of_pos (EReal.coe_pos.mpr hμ)]
      exact le_top
    | coe v =>
      rw [hℓ, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hv_fin : Λ s y (μ⁻¹ • u) < ⊤ := hval ▸ EReal.coe_lt_top v
      have hv_toReal : (Λ s y (μ⁻¹ • u)).toReal = v := by rw [hval, EReal.toReal_coe]
      rcases lt_trichotomy μ 1 with h1 | rfl | h1
      · have hle := hleft μ hμ h1 hv_fin
        rw [radialMuSlope_apply, hv_toReal] at hle
        have hneg : μ - 1 < 0 := sub_neg.mpr h1
        have hmul := (div_le_iff_of_neg hneg).mp hle
        linarith
      · have h1u : (1 : ℝ)⁻¹ • u = u := by simp
        rw [h1u] at hval
        have heqv : ℓ = v := EReal.coe_eq_coe_iff.mp (hℓ.symm.trans hval)
        linarith
      · have hle := hright μ h1 hv_fin
        rw [radialMuSlope_apply, hv_toReal] at hle
        have hpos : 0 < μ - 1 := sub_pos.mpr h1
        have hmul := (le_div_iff₀ hpos).mp hle
        linarith

/-- If $\Lambda(s, y, u) < +\infty$ and $\{r > 0 : \Lambda(s, y, r u) < +\infty\}$ is open, then
`OptimalControl.radialMuLeftSup Λ s y u ≠ ⊥`. -/
theorem radialMuLeftSup_ne_bot_of_isOpen [MulAction ℝ F]
    {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F}
    (hfin : Λ s y u < ⊤) (hopen : IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) :
    radialMuLeftSup Λ s y u ≠ ⊥ := by
  have h1_mem : (1 : ℝ) ∈ {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} :=
    ⟨zero_lt_one, by simpa using hfin⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1_mem
  let r₁ : ℝ := 1 + δ / 2
  have hr₁_mem : r₁ ∈ {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, r₁, add_sub_cancel_left,
      abs_of_pos (half_pos hδ)]
    linarith)
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith
  let μ₁ : ℝ := r₁⁻¹
  have hμ₁_pos : 0 < μ₁ := inv_pos.mpr (zero_lt_one.trans hr₁_gt)
  have hμ₁_lt : μ₁ < 1 := inv_lt_one_of_one_lt₀ hr₁_gt
  have hμ₁_fin : Λ s y (μ₁⁻¹ • u) < ⊤ := by
    have hinv : μ₁⁻¹ = r₁ := inv_inv r₁
    rw [hinv]
    exact hr₁_mem.2
  have hle : (radialMuSlope Λ s y u μ₁ : EReal) ≤ radialMuLeftSup Λ s y u :=
    le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℝ | 0 < μ ∧ μ < 1 ∧ Λ s y (μ⁻¹ • u) < ⊤}) ↦
      (radialMuSlope Λ s y u μ : EReal)) μ₁ ⟨hμ₁_pos, hμ₁_lt, hμ₁_fin⟩
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle

/-- If $\Lambda(s, y, u) < +\infty$ and $\{r > 0 : \Lambda(s, y, r u) < +\infty\}$ is open, then
`OptimalControl.radialMuRightInf Λ s y u ≠ ⊤`. -/
theorem radialMuRightInf_ne_top_of_isOpen [MulAction ℝ F]
    {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F}
    (hfin : Λ s y u < ⊤) (hopen : IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) :
    radialMuRightInf Λ s y u ≠ ⊤ := by
  have h1_mem : (1 : ℝ) ∈ {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} :=
    ⟨zero_lt_one, by simpa using hfin⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1_mem
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  let r₂ : ℝ := 1 - η
  have hr₂_mem : r₂ ∈ {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, r₂, sub_sub_cancel_left, abs_neg,
      abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith [min_le_right (δ / 2) (1 / 2)]
  have hr₂_lt : r₂ < 1 := by dsimp [r₂]; linarith
  let μ₂ : ℝ := r₂⁻¹
  have hμ₂_gt : 1 < μ₂ := one_lt_inv₀ hr₂_pos |>.mpr hr₂_lt
  have hμ₂_fin : Λ s y (μ₂⁻¹ • u) < ⊤ := by
    have hinv : μ₂⁻¹ = r₂ := inv_inv r₂
    rw [hinv]
    exact hr₂_mem.2
  have hle : radialMuRightInf Λ s y u ≤ (radialMuSlope Λ s y u μ₂ : EReal) :=
    iInf₂_le (f := fun μ (_ : μ ∈ {μ : ℝ | 1 < μ ∧ Λ s y (μ⁻¹ • u) < ⊤}) ↦
      (radialMuSlope Λ s y u μ : EReal)) μ₂ ⟨hμ₂_gt, hμ₂_fin⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

end RadialSlopes

section RadialMeasurableSelection

variable {E F : Type*} [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

private lemma measurable_radialMuComp {Λ_b : ℝ × (E × F) → EReal} {y_b : ℝ → E} {u_b : ℝ → F}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b) :
    Measurable (fun p : ℝ × ℝ ↦ Λ_b (p.1, (y_b p.1, p.2⁻¹ • u_b p.1))) := by
  have hsmul : Measurable (fun p : ℝ × ℝ ↦ p.2⁻¹ • u_b p.1) :=
    (measurable_snd.inv).smul (hub.comp measurable_fst)
  exact hΛb.comp (measurable_fst.prodMk ((hyb.comp measurable_fst).prodMk hsmul))

private lemma measurable_radialMuSlope_prod {Λ_b : ℝ × (E × F) → EReal}
    {y_b : ℝ → E} {u_b : ℝ → F}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b) :
    Measurable (fun p : ℝ × ℝ ↦
      radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) p.1 (y_b p.1) (u_b p.1) p.2) := by
  have hcomp := measurable_radialMuComp hΛb hyb hub
  have hbase : Measurable (fun p : ℝ × ℝ ↦ Λ_b (p.1, (y_b p.1, u_b p.1))) :=
    hΛb.comp (measurable_fst.prodMk ((hyb.comp measurable_fst).prodMk (hub.comp measurable_fst)))
  simp only [radialMuSlope_apply]
  exact (((measurable_ereal_toReal.comp hcomp).mul measurable_snd).sub
    (measurable_ereal_toReal.comp hbase)).div (measurable_snd.sub measurable_const)

/-- For Borel-measurable $\Lambda_b$, $y_b$, $u_b$, and $G_0 \subseteq \mathbb{R}$, the graph of
the left slope-selection correspondence $\{\mu \in (0, 1) : \Lambda_b(s, y_b(s), \mu^{-1} u_b(s))
< +\infty,\ q < \mathrm{radialMuSlope}(\mu)\}$ on $G_0$ is Borel measurable in
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_graph_radialMuLeftSup_gt {Λ_b : ℝ × (E × F) → EReal}
    {y_b : ℝ → E} {u_b : ℝ → F} {G₀ : Set ℝ}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b)
    (hG : MeasurableSet G₀) (q : ℝ) :
    MeasurableSet (SetValuedMap.graph fun s : ℝ ↦
      {μ : ℝ | s ∈ G₀ ∧ 0 < μ ∧ μ < 1 ∧ Λ_b (s, (y_b s, μ⁻¹ • u_b s)) < ⊤ ∧
        q < radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) μ}) := by
  have hcomp := measurable_radialMuComp hΛb hyb hub
  have hslope := measurable_radialMuSlope_prod hΛb hyb hub
  have heq : SetValuedMap.graph (fun s : ℝ ↦
      {μ : ℝ | s ∈ G₀ ∧ 0 < μ ∧ μ < 1 ∧ Λ_b (s, (y_b s, μ⁻¹ • u_b s)) < ⊤ ∧
        q < radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) μ}) =
      (Prod.fst ⁻¹' G₀) ∩ (Prod.snd ⁻¹' Ioi 0) ∩ (Prod.snd ⁻¹' Iio 1) ∩
        ((fun p : ℝ × ℝ ↦ Λ_b (p.1, (y_b p.1, p.2⁻¹ • u_b p.1))) ⁻¹' Iio ⊤) ∩
        {p : ℝ × ℝ | q <
          radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) p.1 (y_b p.1) (u_b p.1) p.2} := by
    ext ⟨s, μ⟩
    simp only [SetValuedMap.mem_graph_iff, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi,
      mem_Iio]
    tauto
  rw [heq]
  exact ((((measurable_fst hG).inter (measurable_snd measurableSet_Ioi)).inter
    (measurable_snd measurableSet_Iio)).inter (hcomp measurableSet_Iio)).inter
    (measurableSet_lt measurable_const hslope)

/-- For Borel-measurable $\Lambda_b$, $y_b$, $u_b$, and $G_0 \subseteq \mathbb{R}$, the graph of
the right slope-selection correspondence $\{\mu > 1 : \Lambda_b(s, y_b(s), \mu^{-1} u_b(s)) <
+\infty,\ \mathrm{radialMuSlope}(\mu) < q\}$ on $G_0$ is Borel measurable in
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_graph_radialMuRightInf_lt {Λ_b : ℝ × (E × F) → EReal}
    {y_b : ℝ → E} {u_b : ℝ → F} {G₀ : Set ℝ}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b)
    (hG : MeasurableSet G₀) (q : ℝ) :
    MeasurableSet (SetValuedMap.graph fun s : ℝ ↦
      {μ : ℝ | s ∈ G₀ ∧ 1 < μ ∧ Λ_b (s, (y_b s, μ⁻¹ • u_b s)) < ⊤ ∧
        radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) μ < q}) := by
  have hcomp := measurable_radialMuComp hΛb hyb hub
  have hslope := measurable_radialMuSlope_prod hΛb hyb hub
  have heq : SetValuedMap.graph (fun s : ℝ ↦
      {μ : ℝ | s ∈ G₀ ∧ 1 < μ ∧ Λ_b (s, (y_b s, μ⁻¹ • u_b s)) < ⊤ ∧
        radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) μ < q}) =
      (Prod.fst ⁻¹' G₀) ∩ (Prod.snd ⁻¹' Ioi 1) ∩
        ((fun p : ℝ × ℝ ↦ Λ_b (p.1, (y_b p.1, p.2⁻¹ • u_b p.1))) ⁻¹' Iio ⊤) ∩
        {p : ℝ × ℝ |
          radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) p.1 (y_b p.1) (u_b p.1) p.2 < q} := by
    ext ⟨s, μ⟩
    simp only [SetValuedMap.mem_graph_iff, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi,
      mem_Iio]
    tauto
  rw [heq]
  exact (((measurable_fst hG).inter (measurable_snd measurableSet_Ioi)).inter
    (hcomp measurableSet_Iio)).inter (measurableSet_lt hslope measurable_const)

omit [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma dom_left_eq {Λ_b : ℝ × (E × F) → EReal} {y_b : ℝ → E} {u_b : ℝ → F}
    {G₀ : Set ℝ} (q : ℝ) :
    SetValuedMap.dom (fun s : ℝ ↦
      {μ : ℝ | s ∈ G₀ ∧ 0 < μ ∧ μ < 1 ∧ Λ_b (s, (y_b s, μ⁻¹ • u_b s)) < ⊤ ∧
        q < radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) μ}) =
      {s ∈ G₀ | (q : EReal) <
        radialMuLeftSup (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s)} := by
  ext s
  simp only [SetValuedMap.mem_dom_iff, mem_ofPred_eq, lt_radialMuLeftSup_iff]
  constructor
  · rintro ⟨μ, hG, h0, h1, hfin, hq⟩
    exact ⟨hG, μ, h0, h1, hfin, hq⟩
  · rintro ⟨hG, μ, h0, h1, hfin, hq⟩
    exact ⟨μ, hG, h0, h1, hfin, hq⟩

omit [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private lemma dom_right_eq {Λ_b : ℝ × (E × F) → EReal} {y_b : ℝ → E} {u_b : ℝ → F}
    {G₀ : Set ℝ} (q : ℝ) :
    SetValuedMap.dom (fun s : ℝ ↦
      {μ : ℝ | s ∈ G₀ ∧ 1 < μ ∧ Λ_b (s, (y_b s, μ⁻¹ • u_b s)) < ⊤ ∧
        radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) μ < q}) =
      {s ∈ G₀ |
        radialMuRightInf (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) < (q : EReal)} := by
  ext s
  simp only [SetValuedMap.mem_dom_iff, mem_ofPred_eq, radialMuRightInf_lt_iff]
  constructor
  · rintro ⟨μ, hG, h1, hfin, hq⟩
    exact ⟨hG, μ, h1, hfin, hq⟩
  · rintro ⟨hG, μ, h1, hfin, hq⟩
    exact ⟨μ, hG, h1, hfin, hq⟩

/-- Universal measurability of $\{s \in G_0 : q < \alpha(s, y_b(s), u_b(s))\}$ via Suslin
projection. -/
theorem nullMeasurableSet_radialMuLeftSup_gt {Λ_b : ℝ × (E × F) → EReal}
    {y_b : ℝ → E} {u_b : ℝ → F} {G₀ : Set ℝ}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b)
    (hG : MeasurableSet G₀) (q : ℝ) :
    NullMeasurableSet {s ∈ G₀ | (q : EReal) <
      radialMuLeftSup (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s)} volume := by
  rw [← dom_left_eq]
  exact nullMeasurableSet_dom_of_measurableSet_graph volume
    (measurableSet_graph_radialMuLeftSup_gt hΛb hyb hub hG q)

/-- Universal measurability of $\{s \in G_0 : \beta(s, y_b(s), u_b(s)) < q\}$ via Suslin
projection. -/
theorem nullMeasurableSet_radialMuRightInf_lt {Λ_b : ℝ × (E × F) → EReal}
    {y_b : ℝ → E} {u_b : ℝ → F} {G₀ : Set ℝ}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b)
    (hG : MeasurableSet G₀) (q : ℝ) :
    NullMeasurableSet {s ∈ G₀ |
      radialMuRightInf (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) < (q : EReal)}
      volume := by
  rw [← dom_right_eq]
  exact nullMeasurableSet_dom_of_measurableSet_graph volume
    (measurableSet_graph_radialMuRightInf_lt hΛb hyb hub hG q)

private lemma exists_borel_subset_and_selector_of_measurableSet_graph {Φ : ℝ → Set ℝ}
    (hgraph : MeasurableSet (SetValuedMap.graph Φ))
    (hpos : 0 < volume (SetValuedMap.dom Φ)) :
    ∃ (B : Set ℝ) (μ : ℝ → ℝ),
      MeasurableSet B ∧ 0 < volume B ∧ B ⊆ SetValuedMap.dom Φ ∧
      Measurable μ ∧ ∀ s ∈ B, μ s ∈ Φ s := by
  obtain ⟨μ, hμ_meas, hμ_ae⟩ := exists_measurable_ae_mem_dom_of_measurableSet_graph volume hgraph
  have hdom_nm : NullMeasurableSet (SetValuedMap.dom Φ) volume :=
    nullMeasurableSet_dom_of_measurableSet_graph volume hgraph
  obtain ⟨A₀, hA₀_meas, hA₀_ae⟩ := (nullMeasurableSet_iff_eventuallyMeasurableSet _).mp hdom_nm
  let bad : Set ℝ := (A₀ \ SetValuedMap.dom Φ) ∪ {s ∈ SetValuedMap.dom Φ | μ s ∉ Φ s}
  have hbad_null : volume bad = 0 := by
    have h1 : volume (A₀ \ SetValuedMap.dom Φ) = 0 :=
      (measure_symmDiff_eq_zero_iff.mpr hA₀_ae.symm).trans_le le_rfl |>.antisymm bot_le |>
        fun _ ↦ le_antisymm ((measure_mono subset_union_left).trans
          (measure_symmDiff_eq_zero_iff.mpr hA₀_ae.symm).le) bot_le
    have h2 : volume {s ∈ SetValuedMap.dom Φ | μ s ∉ Φ s} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hμ_ae] with s hs ⟨hs_dom, hs_not⟩
      exact hs_not (hs hs_dom)
    exact measure_union_null h1 h2
  let B : Set ℝ := A₀ \ toMeasurable volume bad
  have hB_meas : MeasurableSet B := hA₀_meas.diff (measurableSet_toMeasurable volume bad)
  have hB_sub : B ⊆ SetValuedMap.dom Φ := fun s ⟨hsA₀, hs_nbad⟩ ↦ by
    by_contra hs_ndom
    exact hs_nbad (subset_toMeasurable volume bad (Or.inl ⟨hsA₀, hs_ndom⟩))
  have hB_mem : ∀ s ∈ B, μ s ∈ Φ s := fun s ⟨hsA₀, hs_nbad⟩ ↦ by
    have hs_dom : s ∈ SetValuedMap.dom Φ := hB_sub ⟨hsA₀, hs_nbad⟩
    by_contra hs_nmem
    exact hs_nbad (subset_toMeasurable volume bad (Or.inr ⟨hs_dom, hs_nmem⟩))
  have hvol_eq : volume B = volume (SetValuedMap.dom Φ) := by
    have hA₀_eq : volume A₀ = volume (SetValuedMap.dom Φ) :=
      measure_congr hA₀_ae.symm
    have hdiff_null : volume (toMeasurable volume bad) = 0 := by
      rw [measure_toMeasurable]; exact hbad_null
    rw [← hA₀_eq]
    exact measure_sdiff_null hdiff_null
  exact ⟨B, μ, hB_meas, hvol_eq ▸ hpos, hB_sub, hμ_meas, hB_mem⟩

/-- If $\{s \in G_0 : q < \alpha(s, y_b(s), u_b(s))\}$ has positive Lebesgue measure, there
exist a Borel subset $B \subseteq G_0$ of positive measure and a Borel measurable selector
$\mu_1 : \mathbb{R} \to \mathbb{R}$ selecting witnesses in $(0, 1)$ everywhere on $B$. -/
theorem exists_borel_subset_radialMuLeftSup_gt_and_selector {Λ_b : ℝ × (E × F) → EReal}
    {y_b : ℝ → E} {u_b : ℝ → F} {G₀ : Set ℝ}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b)
    (hG : MeasurableSet G₀) {q : ℝ}
    (hpos : 0 < volume {s ∈ G₀ | (q : EReal) <
      radialMuLeftSup (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s)}) :
    ∃ (B : Set ℝ) (μ₁ : ℝ → ℝ),
      MeasurableSet B ∧ 0 < volume B ∧ B ⊆ G₀ ∧ Measurable μ₁ ∧
      ∀ s ∈ B, 0 < μ₁ s ∧ μ₁ s < 1 ∧ Λ_b (s, (y_b s, (μ₁ s)⁻¹ • u_b s)) < ⊤ ∧
        q < radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) (μ₁ s) := by
  have hgraph := measurableSet_graph_radialMuLeftSup_gt hΛb hyb hub hG q
  rw [← dom_left_eq] at hpos
  obtain ⟨B, μ₁, hB_meas, hB_pos, hB_sub, hμ_meas, hB_mem⟩ :=
    exists_borel_subset_and_selector_of_measurableSet_graph hgraph hpos
  refine ⟨B, μ₁, hB_meas, hB_pos, fun s hs ↦ (hB_mem s hs).1, hμ_meas,
    fun s hs ↦ (hB_mem s hs).2⟩

/-- If $\{s \in G_0 : \beta(s, y_b(s), u_b(s)) < q\}$ has positive Lebesgue measure, there exist a
Borel subset $B \subseteq G_0$ of positive measure and a Borel measurable selector
$\mu_2 : \mathbb{R} \to \mathbb{R}$ selecting witnesses in $(1, \infty)$ everywhere on $B$. -/
theorem exists_borel_subset_radialMuRightInf_lt_and_selector {Λ_b : ℝ × (E × F) → EReal}
    {y_b : ℝ → E} {u_b : ℝ → F} {G₀ : Set ℝ}
    (hΛb : Measurable Λ_b) (hyb : Measurable y_b) (hub : Measurable u_b)
    (hG : MeasurableSet G₀) {q : ℝ}
    (hpos : 0 < volume {s ∈ G₀ |
      radialMuRightInf (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) < (q : EReal)}) :
    ∃ (B : Set ℝ) (μ₂ : ℝ → ℝ),
      MeasurableSet B ∧ 0 < volume B ∧ B ⊆ G₀ ∧ Measurable μ₂ ∧
      ∀ s ∈ B, 1 < μ₂ s ∧ Λ_b (s, (y_b s, (μ₂ s)⁻¹ • u_b s)) < ⊤ ∧
        radialMuSlope (fun s y u ↦ Λ_b (s, (y, u))) s (y_b s) (u_b s) (μ₂ s) < q := by
  have hgraph := measurableSet_graph_radialMuRightInf_lt hΛb hyb hub hG q
  rw [← dom_right_eq] at hpos
  obtain ⟨B, μ₂, hB_meas, hB_pos, hB_sub, hμ_meas, hB_mem⟩ :=
    exists_borel_subset_and_selector_of_measurableSet_graph hgraph hpos
  refine ⟨B, μ₂, hB_meas, hB_pos, fun s hs ↦ (hB_mem s hs).1, hμ_meas,
    fun s hs ↦ (hB_mem s hs).2⟩

end RadialMeasurableSelection

section McShaneExtension

/-- McShane–Whitney extension relative to a scalar cumulative potential $\Psi : \mathbb{R} \to
\mathbb{R}$ from a subset $G \subseteq \mathbb{R}$:
$p(s) := \sup_{r \in G} \bigl(\alpha(r) - |\Psi(s) - \Psi(r)|\bigr)$. -/
def mcshaneAcExtension (α : ℝ → EReal) (Ψ : ℝ → ℝ) (G : Set ℝ) (s : ℝ) : ℝ :=
  ⨆ r : G, ((α r.val).toReal - |Ψ s - Ψ r.val|)

/-- Definitional unfolding of `OptimalControl.mcshaneAcExtension`. -/
theorem mcshaneAcExtension_def (α : ℝ → EReal) (Ψ : ℝ → ℝ) (G : Set ℝ) (s : ℝ) :
    mcshaneAcExtension α Ψ G s = ⨆ r : G, ((α r.val).toReal - |Ψ s - Ψ r.val|) := by rfl

/-- Upper boundedness of the McShane–Whitney supremand family under compatibility between
$\alpha$ and $\beta$ relative to $|\Psi(r) - \Psi(s)|$. -/
theorem bddAbove_mcshaneAcExtension {α β : ℝ → EReal} {Ψ : ℝ → ℝ} {G : Set ℝ}
    (hG_ne : G.Nonempty)
    (hcompat : ∀ r ∈ G, ∀ s ∈ G, (α r).toReal - (β s).toReal ≤ |Ψ r - Ψ s|) (s : ℝ) :
    BddAbove (Set.range fun r : G ↦ (α r.val).toReal - |Ψ s - Ψ r.val|) := by
  obtain ⟨r₀, hr₀⟩ := hG_ne
  refine ⟨(β r₀).toReal + |Ψ s - Ψ r₀|, ?_⟩
  rintro _ ⟨r, rfl⟩
  have h1 := hcompat r.val r.property r₀ hr₀
  have htri : |Ψ r.val - Ψ r₀| ≤ |Ψ s - Ψ r.val| + |Ψ s - Ψ r₀| := by
    calc |Ψ r.val - Ψ r₀| = |(Ψ r.val - Ψ s) + (Ψ s - Ψ r₀)| := by ring_nf
      _ ≤ |Ψ r.val - Ψ s| + |Ψ s - Ψ r₀| := abs_add_le _ _
      _ = |Ψ s - Ψ r.val| + |Ψ s - Ψ r₀| := by rw [abs_sub_comm]
  linarith

/-- Variation bound: $|p(s_1) - p(s_2)| \le |\Psi(s_1) - \Psi(s_2)|$ everywhere on $\mathbb{R}$
for `OptimalControl.mcshaneAcExtension`. -/
theorem abs_mcshaneAcExtension_sub_le {α : ℝ → EReal} {Ψ : ℝ → ℝ} {G : Set ℝ}
    (hG_ne : G.Nonempty)
    (hbdd : ∀ s : ℝ, BddAbove (Set.range fun r : G ↦ (α r.val).toReal - |Ψ s - Ψ r.val|))
    (s₁ s₂ : ℝ) :
    |mcshaneAcExtension α Ψ G s₁ - mcshaneAcExtension α Ψ G s₂| ≤ |Ψ s₁ - Ψ s₂| := by
  have : Nonempty G := hG_ne.to_subtype
  have hle : ∀ a b : ℝ,
      mcshaneAcExtension α Ψ G a - mcshaneAcExtension α Ψ G b ≤ |Ψ a - Ψ b| := by
    intro a b
    refine sub_le_iff_le_add.mpr (ciSup_le fun r ↦ ?_)
    have htri : |Ψ b - Ψ r.val| ≤ |Ψ a - Ψ r.val| + |Ψ a - Ψ b| := by
      calc |Ψ b - Ψ r.val| = |(Ψ b - Ψ a) + (Ψ a - Ψ r.val)| := by ring_nf
        _ ≤ |Ψ b - Ψ a| + |Ψ a - Ψ r.val| := abs_add_le _ _
        _ = |Ψ a - Ψ b| + |Ψ a - Ψ r.val| := by rw [abs_sub_comm]
        _ = |Ψ a - Ψ r.val| + |Ψ a - Ψ b| := add_comm _ _
    have hr_le : (α r.val).toReal - |Ψ b - Ψ r.val| ≤ mcshaneAcExtension α Ψ G b :=
      le_ciSup (hbdd b) r
    linarith
  exact abs_le.mpr ⟨by linarith [hle s₂ s₁, abs_sub_comm (Ψ s₁) (Ψ s₂)], hle s₁ s₂⟩

/-- Pointwise lower bound $\alpha(s) \le p(s)$ for $s \in G$. -/
theorem le_mcshaneAcExtension_of_mem {α : ℝ → EReal} {Ψ : ℝ → ℝ} {G : Set ℝ}
    (hbdd : ∀ s : ℝ, BddAbove (Set.range fun r : G ↦ (α r.val).toReal - |Ψ s - Ψ r.val|))
    (hα_fin : ∀ r ∈ G, α r ≠ ⊥ ∧ α r ≠ ⊤) {s : ℝ} (hs : s ∈ G) :
    α s ≤ (mcshaneAcExtension α Ψ G s : EReal) := by
  have hcoe := (EReal.coe_toReal (hα_fin s hs).2 (hα_fin s hs).1).symm
  rw [hcoe, EReal.coe_le_coe_iff]
  have hsub : (α s).toReal - |Ψ s - Ψ s| ≤ mcshaneAcExtension α Ψ G s :=
    le_ciSup (hbdd s) ⟨s, hs⟩
  simpa using hsub

/-- Pointwise upper bound $p(s) \le \beta(s)$ for $s \in G$. -/
theorem mcshaneAcExtension_le_of_mem {α β : ℝ → EReal} {Ψ : ℝ → ℝ} {G : Set ℝ}
    (hG_ne : G.Nonempty)
    (hcompat : ∀ r ∈ G, ∀ s ∈ G, (α r).toReal - (β s).toReal ≤ |Ψ r - Ψ s|)
    (hβ_fin : ∀ r ∈ G, β r ≠ ⊥ ∧ β r ≠ ⊤) {s : ℝ} (hs : s ∈ G) :
    (mcshaneAcExtension α Ψ G s : EReal) ≤ β s := by
  have : Nonempty G := hG_ne.to_subtype
  have hcoe := (EReal.coe_toReal (hβ_fin s hs).2 (hβ_fin s hs).1).symm
  rw [hcoe, EReal.coe_le_coe_iff]
  refine ciSup_le fun r ↦ ?_
  have h1 := hcompat r.val r.property s hs
  rw [abs_sub_comm] at h1
  linarith

/-- Given $t < T$, a nonempty subset $G \subseteq [t, T]$, a nonnegative integrable weight
$\psi \in L^1([t, T])$, and finite extended-real bounds $\alpha, \beta$ on $G$ satisfying the
compatibility inequality $\alpha(r) - \beta(s) \le \bigl|\int_r^s \psi(\tau)\,d\tau\bigr|$ for all
$r, s \in G$, the McShane–Whitney extension belongs to $W^{1,1}([t, T]; \mathbb{R})$, lies in
$[\alpha(s), \beta(s)]$ on $G$, and satisfies $|p'(s)| \le \psi(s)$ almost everywhere on
$[t, T]$. -/
theorem memW11_and_ae_abs_deriv_le_of_mcshaneAcExtension {t T : ℝ}
    {G : Set ℝ} {α β : ℝ → EReal} {ψ : ℝ → ℝ}
    (htT : t < T) (hG_sub : G ⊆ Icc t T) (hG_ne : G.Nonempty)
    (hψ_int : IntegrableOn ψ (Icc t T) volume)
    (hψ_nn : ∀ᵐ s ∂volume.restrict (Icc t T), 0 ≤ ψ s)
    (hα_fin : ∀ r ∈ G, α r ≠ ⊥ ∧ α r ≠ ⊤)
    (hβ_fin : ∀ r ∈ G, β r ≠ ⊥ ∧ β r ≠ ⊤)
    (hcompat : ∀ r ∈ G, ∀ s ∈ G, (α r).toReal - (β s).toReal ≤ |∫ u in r..s, ψ u|) :
    let Ψ : ℝ → ℝ := fun s ↦ ∫ u in t..s, ψ u
    let p : ℝ → ℝ := mcshaneAcExtension α Ψ G
    MemW11 t T p ∧
      (∀ s ∈ G, α s ≤ (p s : EReal) ∧ (p s : EReal) ≤ β s) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T), |deriv p s| ≤ ψ s) := by
  intro Ψ p
  have hψ_ii : IntervalIntegrable ψ volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mpr hψ_int
  have hcompat' : ∀ r ∈ G, ∀ s ∈ G, (α r).toReal - (β s).toReal ≤ |Ψ r - Ψ s| := by
    intro r hr s hs
    have hr_u : r ∈ uIcc t T := (uIcc_of_le htT.le).symm ▸ hG_sub hr
    have hs_u : s ∈ uIcc t T := (uIcc_of_le htT.le).symm ▸ hG_sub hs
    have htr := hψ_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc hr_u)
    have hrs := hψ_ii.mono_set (uIcc_subset_uIcc hr_u hs_u)
    have hadj := intervalIntegral.integral_add_adjacent_intervals htr hrs
    have heq : ∫ u in r..s, ψ u = Ψ s - Ψ r := by
      dsimp only [Ψ]; linarith
    have hc := hcompat r hr s hs
    rw [heq, abs_sub_comm] at hc
    exact hc
  have hbdd : ∀ s : ℝ, BddAbove (Set.range fun r : G ↦ (α r.val).toReal - |Ψ s - Ψ r.val|) :=
    bddAbove_mcshaneAcExtension hG_ne hcompat'
  have hvar : ∀ s₁ s₂ : ℝ, |p s₁ - p s₂| ≤ |Ψ s₁ - Ψ s₂| :=
    abs_mcshaneAcExtension_sub_le hG_ne hbdd
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ t T :=
    hψ_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hp_ac : AbsolutelyContinuousOnInterval p t T := by
    change Tendsto _ _ (𝓝 0)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
      (Eventually.of_forall fun E ↦ Finset.sum_le_sum fun i _ ↦ ?_) hΨ_ac
    simpa only [Real.dist_eq] using hvar (E.2 i).1 (E.2 i).2
  have hp_w11 : MemW11 t T p := by
    rw [memW11_iff]
    refine ⟨hp_ac, ?_⟩
    rw [memLp_one_iff_integrable]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mp
      hp_ac.intervalIntegrable_deriv_of_finiteDimensional
  refine ⟨hp_w11, fun s hs ↦
    ⟨le_mcshaneAcExtension_of_mem hbdd hα_fin hs,
     mcshaneAcExtension_le_of_mem hG_ne hcompat' hβ_fin hs⟩, ?_⟩
  have hp_diff : ∀ᵐ s, s ∈ uIcc t T → DifferentiableAt ℝ p s :=
    hp_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hΨ_deriv : ∀ᵐ s, s ∈ uIcc t T → HasDerivAt Ψ (ψ s) s := by
    filter_upwards [hψ_ii.ae_hasDerivAt_integral] with s hs hs_mem
    exact hs hs_mem t left_mem_uIcc
  rw [ae_restrict_iff' measurableSet_Icc] at hψ_nn ⊢
  filter_upwards [hp_diff, hΨ_deriv, hψ_nn] with s hdp hdΨ hnn hs_mem
  have hs_uIcc : s ∈ uIcc t T := (uIcc_of_le htT.le).symm ▸ hs_mem
  have hp_slope : Tendsto (fun s' ↦ |slope p s s'|) (𝓝[≠] s) (𝓝 |deriv p s|) :=
    (hasDerivAt_iff_tendsto_slope.mp (hdp hs_uIcc).hasDerivAt).abs
  have hΨ_slope : Tendsto (fun s' ↦ |slope Ψ s s'|) (𝓝[≠] s) (𝓝 |ψ s|) :=
    (hasDerivAt_iff_tendsto_slope.mp (hdΨ hs_uIcc)).abs
  have hle_slope : ∀ s' ∈ ({s}ᶜ : Set ℝ), |slope p s s'| ≤ |slope Ψ s s'| := by
    intro s' hs'
    simp only [slope_def_field, abs_div]
    exact div_le_div_of_nonneg_right (hvar s' s) (abs_nonneg _)
  have hle_abs : |deriv p s| ≤ |ψ s| :=
    le_of_tendsto_of_tendsto' hp_slope hΨ_slope fun s' ↦ by
      by_cases hne : s' = s
      · subst hne; simp
      · exact hle_slope s' hne
  rwa [abs_of_nonneg (hnn hs_mem)] at hle_abs

end McShaneExtension

end OptimalControl
