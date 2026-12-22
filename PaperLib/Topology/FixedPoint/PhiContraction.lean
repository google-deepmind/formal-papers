/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.Wardowski

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Tactic.Positivity

/-!
# Metric $(\phi, F)$-Contractions, Piri–Kumam Functions, and Wardowski's Theorem

This module develops Piri–Kumam continuous auxiliary functions on $(0, \infty)$, positive control
functions $\phi$ with positive right-hand lower limits (`Filter.liminf` in `EReal`), single-valued
metric $(\phi, F)$-contractions in the sense of Wardowski, and Wardowski's fixed-point and global
Picard convergence theorem on nonempty complete metric spaces.

## Main definitions

- `FixedPoint.IsPiriKumamFunction`: Piri–Kumam continuous auxiliary functions on $(0, \infty)$.
- `FixedPoint.IsPhiControl`: right-hand positive control functions $\phi$ on $(0, \infty)$ with
  strictly positive `EReal`-valued `Filter.liminf` as $s \to \alpha^+$.
- `FixedPoint.IsWardowskiPhiPair`: pairs $(F, \phi)$ consisting of a Wardowski function $F$ and a
  right-hand positive control $\phi \in \Phi$.
- `FixedPoint.IsMetricPhiFContraction`, `FixedPoint.IsMetricPhiFContraction.fixedPoint`: metric
  $(\phi, F)$-contractions and their distinguished fixed point on nonempty complete metric spaces.

## Main results

- `FixedPoint.isPiriKumamFunction_iff_tendsto_nhdsWithin`,
  `FixedPoint.isPiriKumamFunction_of_isWardowskiFunction`,
  `FixedPoint.isPiriKumamFunction_real_log`, `FixedPoint.not_isPiriKumamFunction_const`:
  filter characterization, Wardowski bridge, logarithmic example, and constant counterexample for
  Piri–Kumam functions.
- `FixedPoint.isPhiControl_iff_exists_pos_lower_bound`,
  `FixedPoint.IsPhiControl.exists_pos_le_of_tendsto_of_eventually_ge`,
  `FixedPoint.IsPhiControl.tendsto_liminf_pos`, `FixedPoint.isPhiControl_of_continuousOn`,
  `FixedPoint.isPhiControl_const`, `FixedPoint.isPhiControl_inv_add_const`,
  `FixedPoint.isPhiControl_inv_one_add`, `FixedPoint.isPhiControl_inv_two_add`,
  `FixedPoint.isPhiControl_id`, `FixedPoint.not_isPhiControl_const_nonpos`: local lower-bound
  characterization, sequential positivity along limits from above, examples, and asymptotic decay
  lemmas.
- `FixedPoint.tendsto_zero_of_isWardowskiFunction_phi_add_le`,
  `FixedPoint.IsWardowskiPhiPair.tendsto_zero_of_phi_add_le`,
  `FixedPoint.IsPiriKumamFunction.tendsto_zero_of_phi_add_le`: asymptotic decay $u_n \to 0$
  under $\phi(u_n) + F(u_{n+1}) \le F(u_n)$.
- `FixedPoint.IsMetricPhiFContraction.of_isFContractionWith`,
  `FixedPoint.IsMetricPhiFContraction.dist_lt_of_ne`,
  `FixedPoint.IsMetricPhiFContraction.dist_le`,
  `FixedPoint.IsMetricPhiFContraction.continuous`,
  `FixedPoint.IsMetricPhiFContraction.cauchySeq_iterate`,
  `FixedPoint.IsMetricPhiFContraction.existsUnique_fixedPt`,
  `FixedPoint.IsMetricPhiFContraction.tendsto_iterate`,
  `FixedPoint.isMetricPhiFContraction_half_real`: bridge from constant-shift $F$-contractions,
  nonexpansiveness, continuity, Cauchyness of Picard orbits, Wardowski's fixed-point theorem,
  global Picard convergence, and a concrete halving witness on $\mathbb{R}$.

## References

- D. Wardowski, *Fixed points of a new type of contractive mappings in complete metric spaces*,
  Fixed Point Theory Appl. **2012** (2012), Art. 94, `doi:10.1186/1687-1812-2012-94`.
- H. Piri and P. Kumam, *Some fixed point theorems concerning $F$-contraction in complete metric
  spaces*, Fixed Point Theory Appl. **2014** (2014), Art. 210, `doi:10.1186/1687-1812-2014-210`.
- V. Berinde, *Iterative Approximation of Fixed Points*, Springer, 2007, ISBN 978-3-540-72233-5,
  `doi:10.1007/978-3-540-72234-2`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, 2003, ISBN 978-1-4419-1805-5,
  `doi:10.1007/978-0-387-21593-8`.
* Mohamed Rossafi, Abdelkarim Kari, *New fixed point theorems for $(\phi, F)-$contraction on
  rectangular b-metric spaces*, arXiv:2201.05689 (2022) (source licensed under CC BY 4.0).

## Tags

fixed point, Wardowski contraction, Piri-Kumam function, metric space, Picard iteration
-/

public section

open Filter Function Set
open scoped Topology

namespace FixedPoint

/-! ### Piri–Kumam Continuous Auxiliary Functions on $(0, \infty)$ -/

section PiriKumam

variable {F : ℝ → ℝ}

/-- A function $F : \mathbb{R} \to \mathbb{R}$ belongs to the *Piri–Kumam auxiliary family* on
$(0, \infty)$ if it is strictly increasing on $(0, \infty)$, sends positive sequences tending to $0$
(and only those) to $-\infty$, and is continuous on $(0, \infty)$. -/
@[expose] def IsPiriKumamFunction (F : ℝ → ℝ) : Prop :=
  StrictMonoOn F (Ioi 0) ∧
    (∀ α : ℕ → ℝ, (∀ n, 0 < α n) →
      (Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot)) ∧
    ContinuousOn F (Ioi 0)

/-- Definitional unfolding of `IsPiriKumamFunction`. -/
lemma isPiriKumamFunction_def (F : ℝ → ℝ) :
    IsPiriKumamFunction F = (StrictMonoOn F (Ioi 0) ∧
      (∀ α : ℕ → ℝ, (∀ n, 0 < α n) →
        (Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot)) ∧
      ContinuousOn F (Ioi 0)) := rfl

/-- Logical characterization of `IsPiriKumamFunction`. -/
lemma isPiriKumamFunction_iff :
    IsPiriKumamFunction F ↔ StrictMonoOn F (Ioi 0) ∧
      (∀ α : ℕ → ℝ, (∀ n, 0 < α n) →
        (Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot)) ∧
      ContinuousOn F (Ioi 0) := Iff.rfl

/-- Strict monotonicity of a Piri–Kumam function on $(0, \infty)$. -/
lemma IsPiriKumamFunction.strictMonoOn (hF : IsPiriKumamFunction F) :
    StrictMonoOn F (Ioi 0) := hF.1

/-- Sequential zero-to-$-\infty$ equivalence of a Piri–Kumam function on positive sequences. -/
lemma IsPiriKumamFunction.tendsto_zero_iff_tendsto_atBot (hF : IsPiriKumamFunction F)
    {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) :
    Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot := hF.2.1 α hα

/-- Continuity of a Piri–Kumam function on $(0, \infty)$. -/
lemma IsPiriKumamFunction.continuousOn (hF : IsPiriKumamFunction F) :
    ContinuousOn F (Ioi 0) := hF.2.2

/-- Pointwise continuity of a Piri–Kumam function at any $x > 0$. -/
lemma IsPiriKumamFunction.continuousAt (hF : IsPiriKumamFunction F) {x : ℝ} (hx : 0 < x) :
    ContinuousAt F x := hF.continuousOn.continuousAt (Ioi_mem_nhds hx)

/-- Strict order reflection for a Piri–Kumam function on $(0, \infty)$. -/
lemma IsPiriKumamFunction.lt_iff_lt (hF : IsPiriKumamFunction F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : F a < F b ↔ a < b := hF.strictMonoOn.lt_iff_lt ha hb

/-- Non-strict order reflection for a Piri–Kumam function on $(0, \infty)$. -/
lemma IsPiriKumamFunction.le_iff_le (hF : IsPiriKumamFunction F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : F a ≤ F b ↔ a ≤ b := hF.strictMonoOn.le_iff_le ha hb

/-- Positive additive shifts under a Piri–Kumam function force strict argument decrease. -/
lemma IsPiriKumamFunction.lt_of_add_le (hF : IsPiriKumamFunction F) {τ a b : ℝ}
    (hτ : 0 < τ) (hle : τ + F a ≤ F b) (ha : 0 < a) (hb : 0 < b) : a < b :=
  (hF.lt_iff_lt ha hb).mp (by linarith)

/-- Congruence of `IsPiriKumamFunction` under pointwise equality on $(0, \infty)$. -/
theorem IsPiriKumamFunction.congr {F₁ F₂ : ℝ → ℝ} (hF : IsPiriKumamFunction F₁)
    (heq : EqOn F₁ F₂ (Ioi 0)) : IsPiriKumamFunction F₂ := by
  refine ⟨fun a ha b hb hab ↦ ?_, fun α hα ↦ ?_, hF.continuousOn.congr heq.symm⟩
  · rw [← heq ha, ← heq hb]; exact hF.strictMonoOn ha hb hab
  · rw [show (fun n ↦ F₂ (α n)) = fun n ↦ F₁ (α n) from funext fun n ↦ (heq (hα n)).symm]
    exact hF.tendsto_zero_iff_tendsto_atBot hα

/-- Two functions agreeing on $(0, \infty)$ satisfy `IsPiriKumamFunction` simultaneously. -/
theorem isPiriKumamFunction_congr {F₁ F₂ : ℝ → ℝ} (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsPiriKumamFunction F₁ ↔ IsPiriKumamFunction F₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every Piri–Kumam function diverges to $-\infty$ as $x \to 0^+$. -/
theorem IsPiriKumamFunction.tendsto_atBot (hF : IsPiriKumamFunction F) :
    Tendsto F (nhdsWithin 0 (Ioi 0)) atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  have hα : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hFα : Tendsto (fun n : ℕ ↦ F (1 / ((n : ℝ) + 1))) atTop atBot :=
    (hF.tendsto_zero_iff_tendsto_atBot fun n ↦ by positivity).mp hα
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.tendsto_atBot.mp hFα M)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with x hx
  exact (hF.strictMonoOn hx.1 (mem_Ioi.mpr (by positivity)) hx.2).le.trans (hN N le_rfl)

/-- Constructor for `IsPiriKumamFunction` from strict monotonicity on $(0, \infty)$, the right-hand
limit $\lim_{x \to 0^+} F(x) = -\infty$, and continuity on $(0, \infty)$. -/
theorem isPiriKumamFunction_of_strictMonoOn (hmono : StrictMonoOn F (Ioi 0))
    (htend : Tendsto F (nhdsWithin 0 (Ioi 0)) atBot)
    (hcont : ContinuousOn F (Ioi 0)) : IsPiriKumamFunction F := by
  refine ⟨hmono, fun α hα ↦ ⟨fun h0 ↦ htend.comp ?_, fun hbot ↦ ?_⟩, hcont⟩
  · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 (Eventually.of_forall hα)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.tendsto_atBot.mp hbot (F (ε / 2)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : α n ≤ ε / 2 := (hmono.le_iff_le (hα n) (half_pos hε)).mp (hN n hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hα n)]
    linarith

/-- Filter characterization of `IsPiriKumamFunction` replacing the sequential condition with
$\lim_{x \to 0^+} F(x) = -\infty$. -/
theorem isPiriKumamFunction_iff_tendsto_nhdsWithin :
    IsPiriKumamFunction F ↔
      StrictMonoOn F (Ioi 0) ∧ Tendsto F (nhdsWithin 0 (Ioi 0)) atBot ∧
        ContinuousOn F (Ioi 0) :=
  ⟨fun hF ↦ ⟨hF.strictMonoOn, hF.tendsto_atBot, hF.continuousOn⟩,
    fun ⟨hmono, htend, hcont⟩ ↦ isPiriKumamFunction_of_strictMonoOn hmono htend hcont⟩

/-- Every Wardowski function that is continuous on $(0, \infty)$ is a Piri–Kumam function. -/
theorem isPiriKumamFunction_of_isWardowskiFunction (hF : IsWardowskiFunction F)
    (hcont : ContinuousOn F (Ioi 0)) : IsPiriKumamFunction F :=
  ⟨hF.strictMonoOn, fun _ hα ↦ hF.tendsto_zero_iff_tendsto_atBot hα, hcont⟩

/-- The natural logarithm `Real.log` belongs to the Piri–Kumam family on $(0, \infty)$. -/
theorem isPiriKumamFunction_real_log : IsPiriKumamFunction Real.log :=
  isPiriKumamFunction_of_isWardowskiFunction isWardowskiFunction_real_log
    (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- No constant function belongs to the Piri–Kumam family on $(0, \infty)$. -/
theorem not_isPiriKumamFunction_const (c : ℝ) : ¬ IsPiriKumamFunction (fun _ ↦ c) := by
  intro hF
  exact lt_irrefl c (hF.strictMonoOn (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr zero_lt_two) one_lt_two)

end PiriKumam

/-! ### Right-Hand Positive Control Family $\Phi$ and Wardowski $(\phi, F)$ Pairs -/

section PhiControl

variable {F φ : ℝ → ℝ}

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ belongs to the *control family $\Phi$* on
$(0, \infty)$ if $\phi(t) > 0$ for all $t > 0$ and $\liminf_{s \to \alpha^+} \phi(s) > 0$
(evaluated in `EReal` so unbounded-above behavior is not totalized to $0$) for every $\alpha > 0$.
-/
@[expose] def IsPhiControl (φ : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < φ t) ∧
    ∀ α > 0, (0 : EReal) < Filter.liminf (fun s ↦ (φ s : EReal)) (nhdsWithin α (Ioi α))

/-- Definitional unfolding of `IsPhiControl`. -/
lemma isPhiControl_def (φ : ℝ → ℝ) :
    IsPhiControl φ = ((∀ t > 0, 0 < φ t) ∧
      ∀ α > 0, (0 : EReal) < Filter.liminf (fun s ↦ (φ s : EReal)) (nhdsWithin α (Ioi α))) := rfl

/-- Logical characterization of `IsPhiControl`. -/
lemma isPhiControl_iff :
    IsPhiControl φ ↔ (∀ t > 0, 0 < φ t) ∧
      ∀ α > 0, (0 : EReal) < Filter.liminf (fun s ↦ (φ s : EReal)) (nhdsWithin α (Ioi α)) :=
  Iff.rfl

/-- Strict positivity of $\phi \in \Phi$ on $(0, \infty)$. -/
lemma IsPhiControl.pos (hφ : IsPhiControl φ) {t : ℝ} (ht : 0 < t) : 0 < φ t := hφ.1 t ht

/-- Strict positivity of the punctured right-hand `EReal` lower limit of $\phi \in \Phi$. -/
lemma IsPhiControl.liminf_pos (hφ : IsPhiControl φ) {α : ℝ} (hα : 0 < α) :
    (0 : EReal) < Filter.liminf (fun s ↦ (φ s : EReal)) (nhdsWithin α (Ioi α)) := hφ.2 α hα

/-- Congruence of `IsPhiControl` under pointwise agreement on $(0, \infty)$. -/
theorem IsPhiControl.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsPhiControl φ₁)
    (heq : EqOn φ₁ φ₂ (Ioi 0)) : IsPhiControl φ₂ := by
  refine ⟨fun t ht ↦ heq ht ▸ hφ.pos ht, fun α hα ↦ ?_⟩
  have hcongr : (fun s ↦ (φ₁ s : EReal)) =ᶠ[nhdsWithin α (Ioi α)] fun s ↦ (φ₂ s : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with s hs using by rw [heq (hα.trans hs)]
  rw [← Filter.liminf_congr hcongr]
  exact hφ.liminf_pos hα

/-- Two functions agreeing on $(0, \infty)$ belong to $\Phi$ simultaneously. -/
theorem isPhiControl_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsPhiControl φ₁ ↔ IsPhiControl φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Real-valued lower-bound characterization of `IsPhiControl`: $\phi \in \Phi$ if and only if
$\phi$ is positive on $(0, \infty)$ and at every $\alpha > 0$ admits a real $A > 0$ eventually
bounding $\phi(s)$ from below as $s \to \alpha^+$. -/
theorem isPhiControl_iff_exists_pos_lower_bound :
    IsPhiControl φ ↔ (∀ t > 0, 0 < φ t) ∧
      ∀ α > 0, ∃ A > 0, ∀ᶠ s in nhdsWithin α (Ioi α), A ≤ φ s := by
  refine and_congr_right fun _ ↦ forall₂_congr fun α _ ↦ ⟨fun hlim ↦ ?_, fun ⟨A, hA, hev⟩ ↦ ?_⟩
  · rw [Filter.liminf_eq, lt_sSup_iff] at hlim
    obtain ⟨b, hb_ev, hb_pos⟩ := hlim
    induction b using EReal.rec with
    | bot => exact absurd hb_pos (not_lt_of_ge bot_le)
    | coe r =>
      exact ⟨r, EReal.coe_pos.mp hb_pos, hb_ev.mono fun _ hs ↦ EReal.coe_le_coe_iff.mp hs⟩
    | top =>
      exact ⟨1, zero_lt_one, hb_ev.mono fun _ hs ↦ EReal.coe_le_coe_iff.mp (le_top.trans hs)⟩
  · exact (EReal.coe_pos.mpr hA).trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
      (hev.mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs))

/-- Local right-hand positive lower bound for $\phi \in \Phi$ at $\alpha > 0$. -/
theorem IsPhiControl.exists_pos_lower_bound (hφ : IsPhiControl φ) {α : ℝ} (hα : 0 < α) :
    ∃ A > 0, ∀ᶠ s in nhdsWithin α (Ioi α), A ≤ φ s :=
  (isPhiControl_iff_exists_pos_lower_bound.mp hφ).2 α hα

/-- If $u_n \to \alpha > 0$ with $\alpha \le u_n$ eventually and $\phi \in \Phi$, then $\phi(u_n)$
is eventually bounded below by a positive constant $A > 0$ (handling both $u_n = \alpha$ via
$\phi(\alpha) > 0$ and $u_n > \alpha$ via $\liminf_{s \to \alpha^+} \phi(s) > 0$). -/
theorem IsPhiControl.exists_pos_le_of_tendsto_of_eventually_ge (hφ : IsPhiControl φ)
    {u : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hu : Tendsto u atTop (nhds α))
    (hge : ∀ᶠ n in atTop, α ≤ u n) :
    ∃ A > 0, ∀ᶠ n in atTop, A ≤ φ (u n) := by
  obtain ⟨A₁, hA₁, hev⟩ := hφ.exists_pos_lower_bound hα
  rw [eventually_nhdsWithin_iff] at hev
  refine ⟨min (φ α) A₁, lt_min (hφ.pos hα) hA₁, ?_⟩
  filter_upwards [hu.eventually hev, hge] with n hn hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (hn hlt)

/-- Along any sequence $(u_n)$ converging to $\alpha > 0$ strictly from above ($\alpha < u_n$
eventually), $\phi \in \Phi$ stays eventually bounded below by some $A > 0$. -/
theorem IsPhiControl.tendsto_liminf_pos (hφ : IsPhiControl φ)
    {u : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hu : Tendsto u atTop (nhds α))
    (hgt : ∀ᶠ n in atTop, α < u n) :
    ∃ A > 0, ∀ᶠ n in atTop, A ≤ φ (u n) :=
  hφ.exists_pos_le_of_tendsto_of_eventually_ge hα hu (hgt.mono fun _ h ↦ h.le)

/-- Along any antitone sequence $(u_n)$ converging to $\alpha > 0$, $\phi \in \Phi$ stays
eventually bounded below by some $A > 0$. -/
theorem IsPhiControl.exists_pos_le_of_antitone (hφ : IsPhiControl φ)
    {u : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hanti : Antitone u) (hu : Tendsto u atTop (nhds α)) :
    ∃ A > 0, ∀ᶠ n in atTop, A ≤ φ (u n) := by
  refine hφ.exists_pos_le_of_tendsto_of_eventually_ge hα hu (Eventually.of_forall fun n ↦ ?_)
  exact le_of_tendsto hu (eventually_atTop.mpr ⟨n, fun m hm ↦ hanti hm⟩)

/-- Every function $\phi$ strictly positive and continuous on $(0, \infty)$ belongs to $\Phi$. -/
theorem isPhiControl_of_continuousOn (hpos : ∀ t > 0, 0 < φ t)
    (hcont : ContinuousOn φ (Ioi 0)) : IsPhiControl φ := by
  rw [isPhiControl_iff_exists_pos_lower_bound]
  refine ⟨hpos, fun α hα ↦ ⟨φ α / 2, half_pos (hpos α hα), ?_⟩⟩
  exact mem_nhdsWithin_of_mem_nhds
    ((hcont.continuousAt (Ioi_mem_nhds hα)).preimage_mem_nhds
      (Ici_mem_nhds (half_lt_self (hpos α hα))))

/-- Every positive constant function $t \mapsto c$ ($c > 0$) belongs to $\Phi$. -/
theorem isPhiControl_const {c : ℝ} (hc : 0 < c) : IsPhiControl (fun _ ↦ c) :=
  isPhiControl_of_continuousOn (fun _ _ ↦ hc) continuousOn_const

/-- Every rational control function $t \mapsto 1 / (c + t)$ with $c \ge 0$ belongs to $\Phi$. -/
theorem isPhiControl_inv_add_const {c : ℝ} (hc : 0 ≤ c) :
    IsPhiControl (fun t ↦ 1 / (c + t)) :=
  isPhiControl_of_continuousOn
    (fun _ ht ↦ one_div_pos.mpr (add_pos_of_nonneg_of_pos hc ht))
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun _ hx ↦ (add_pos_of_nonneg_of_pos hc (mem_Ioi.mp hx)).ne')

/-- The rational control function $t \mapsto 1 / (1 + t)$ belongs to $\Phi$. -/
theorem isPhiControl_inv_one_add : IsPhiControl (fun t ↦ 1 / (1 + t)) :=
  isPhiControl_inv_add_const zero_le_one

/-- The rational control function $t \mapsto 1 / (2 + t)$ belongs to $\Phi$. -/
theorem isPhiControl_inv_two_add : IsPhiControl (fun t ↦ 1 / (2 + t)) :=
  isPhiControl_inv_add_const zero_lt_two.le

/-- The identity function $t \mapsto t$ belongs to $\Phi$. -/
theorem isPhiControl_id : IsPhiControl id :=
  isPhiControl_of_continuousOn (fun _ ht ↦ ht) continuousOn_id

/-- Nonpositive constant functions do not belong to $\Phi$. -/
theorem not_isPhiControl_const_nonpos {c : ℝ} (hc : c ≤ 0) : ¬ IsPhiControl (fun _ ↦ c) :=
  fun hφ ↦ not_lt_of_ge hc (hφ.pos zero_lt_one)

private lemma tendsto_zero_of_strictMonoOn_phi_add_le
    (hmono : StrictMonoOn F (Ioi 0))
    (htend : ∀ α : ℕ → ℝ, (∀ n, 0 < α n) →
      (Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot))
    (hφ : IsPhiControl φ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, φ (u n) + F (u (n + 1)) ≤ F (u n)) : Tendsto u atTop (nhds 0) := by
  have hanti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    have hlt : F (u (n + 1)) < F (u n) := by linarith [hφ.pos (hu n), hstep n]
    exact ((hmono.lt_iff_lt (hu (n + 1)) (hu n)).mp hlt).le
  have hu_lim : Tendsto u atTop (nhds (⨅ n, u n)) :=
    tendsto_atTop_ciInf hanti ⟨0, forall_mem_range.mpr fun n ↦ (hu n).le⟩
  rcases eq_or_lt_of_le (le_ciInf fun n ↦ (hu n).le) with h0 | hpos
  · exact h0 ▸ hu_lim
  · exfalso
    obtain ⟨A, hA, hev⟩ := hφ.exists_pos_le_of_antitone hpos hanti hu_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hiter : ∀ k : ℕ, F (u (N + k)) ≤ F (u N) - (k : ℝ) * A := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        have hm := hstep (N + m)
        have hAm := hN (N + m) (Nat.le_add_right N m)
        rw [← Nat.add_assoc]; push_cast; linarith
    have hrhs : Tendsto (fun k : ℕ ↦ F (u N) - (k : ℝ) * A) atTop atBot := by
      have hmul : Tendsto (fun k : ℕ ↦ -((k : ℝ) * A)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hA)
      simpa only [sub_eq_add_neg] using (tendsto_const_nhds (x := F (u N))).add_atBot hmul
    have hshift : Tendsto (fun k ↦ u (k + N)) atTop (nhds 0) := by
      have hFbot : Tendsto (fun k ↦ F (u (k + N))) atTop atBot :=
        tendsto_atBot_mono (fun k ↦ by simpa [Nat.add_comm] using hiter k) hrhs
      exact (htend (fun k ↦ u (k + N)) fun k ↦ hu (k + N)).mpr hFbot
    have hu0 : Tendsto u atTop (nhds 0) := (tendsto_add_atTop_iff_nat N).mp hshift
    linarith [tendsto_nhds_unique hu_lim hu0]

/-- If $F$ is a Wardowski function, $\phi \in \Phi$, and a positive sequence $(u_n)$ satisfies
$\phi(u_n) + F(u_{n+1}) \le F(u_n)$ for all $n$, then $u_n \to 0$. -/
theorem tendsto_zero_of_isWardowskiFunction_phi_add_le
    (hF : IsWardowskiFunction F) (hφ : IsPhiControl φ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, φ (u n) + F (u (n + 1)) ≤ F (u n)) :
    Tendsto u atTop (nhds 0) :=
  tendsto_zero_of_strictMonoOn_phi_add_le hF.strictMonoOn
    (fun _ hα ↦ hF.tendsto_zero_iff_tendsto_atBot hα) hφ hu hstep

/-- If $F$ is a Piri–Kumam function, $\phi \in \Phi$, and a positive sequence $(u_n)$ satisfies
$\phi(u_n) + F(u_{n+1}) \le F(u_n)$ for all $n$, then $u_n \to 0$. -/
theorem IsPiriKumamFunction.tendsto_zero_of_phi_add_le
    (hF : IsPiriKumamFunction F) (hφ : IsPhiControl φ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, φ (u n) + F (u (n + 1)) ≤ F (u n)) :
    Tendsto u atTop (nhds 0) :=
  tendsto_zero_of_strictMonoOn_phi_add_le hF.strictMonoOn
    (fun _ hα ↦ hF.tendsto_zero_iff_tendsto_atBot hα) hφ hu hstep

/-- Wardowski $(\phi, F)$ pair: $F \in \mathcal{F}$ and $\phi \in \Phi$. -/
@[expose] def IsWardowskiPhiPair (F φ : ℝ → ℝ) : Prop := IsWardowskiFunction F ∧ IsPhiControl φ

/-- Definitional unfolding of `IsWardowskiPhiPair`. -/
lemma isWardowskiPhiPair_def (F φ : ℝ → ℝ) :
    IsWardowskiPhiPair F φ = (IsWardowskiFunction F ∧ IsPhiControl φ) := rfl

/-- Logical characterization of `IsWardowskiPhiPair`. -/
@[simp, grind =]
lemma isWardowskiPhiPair_iff :
    IsWardowskiPhiPair F φ ↔ IsWardowskiFunction F ∧ IsPhiControl φ := Iff.rfl

/-- Wardowski-function component of an `IsWardowskiPhiPair`. -/
lemma IsWardowskiPhiPair.isWardowskiFunction (h : IsWardowskiPhiPair F φ) :
    IsWardowskiFunction F := h.1

/-- Control-function component of an `IsWardowskiPhiPair`. -/
lemma IsWardowskiPhiPair.isPhiControl (h : IsWardowskiPhiPair F φ) : IsPhiControl φ := h.2

/-- Asymptotic decay $u_n \to 0$ for any positive sequence satisfying
$\phi(u_n) + F(u_{n+1}) \le F(u_n)$ under an `IsWardowskiPhiPair`. -/
theorem IsWardowskiPhiPair.tendsto_zero_of_phi_add_le (h : IsWardowskiPhiPair F φ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hstep : ∀ n, φ (u n) + F (u (n + 1)) ≤ F (u n)) :
    Tendsto u atTop (nhds 0) :=
  tendsto_zero_of_isWardowskiFunction_phi_add_le h.1 h.2 hu hstep

end PhiControl

/-! ### Metric $(\phi, F)$-Contractions and Wardowski's Fixed-Point Theorem -/

section MetricPhiFContraction

variable {X : Type*} [MetricSpace X] {F φ : ℝ → ℝ} {T : X → X}

/-- A self-mapping $T : X \to X$ on a metric space $(X, \mathrm{dist})$ is a
*$(\phi, F)$-contraction* if $(F, \phi)$ is a Wardowski $(\phi, F)$ pair and
$F(\mathrm{dist}(Tx, Ty)) + \phi(\mathrm{dist}(x, y)) \le F(\mathrm{dist}(x, y))$ holds for all
$x, y \in X$ with $Tx \ne Ty$. -/
@[expose] def IsMetricPhiFContraction (F φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsWardowskiPhiPair F φ ∧
    ∀ x y : X, T x ≠ T y → F (dist (T x) (T y)) + φ (dist x y) ≤ F (dist x y)

/-- Definitional unfolding of `IsMetricPhiFContraction`. -/
lemma isMetricPhiFContraction_def (F φ : ℝ → ℝ) (T : X → X) :
    IsMetricPhiFContraction F φ T = (IsWardowskiPhiPair F φ ∧
      ∀ x y : X, T x ≠ T y → F (dist (T x) (T y)) + φ (dist x y) ≤ F (dist x y)) := rfl

/-- Logical characterization of `IsMetricPhiFContraction`. -/
lemma isMetricPhiFContraction_iff :
    IsMetricPhiFContraction F φ T ↔ IsWardowskiPhiPair F φ ∧
      ∀ x y : X, T x ≠ T y → F (dist (T x) (T y)) + φ (dist x y) ≤ F (dist x y) := Iff.rfl

/-- Underlying `IsWardowskiPhiPair` of a metric $(\phi, F)$-contraction. -/
lemma IsMetricPhiFContraction.isWardowskiPhiPair (hT : IsMetricPhiFContraction F φ T) :
    IsWardowskiPhiPair F φ := hT.1

/-- Underlying Wardowski function of a metric $(\phi, F)$-contraction. -/
lemma IsMetricPhiFContraction.isWardowskiFunction (hT : IsMetricPhiFContraction F φ T) :
    IsWardowskiFunction F := hT.1.1

/-- Underlying control function $\phi \in \Phi$ of a metric $(\phi, F)$-contraction. -/
lemma IsMetricPhiFContraction.isPhiControl (hT : IsMetricPhiFContraction F φ T) :
    IsPhiControl φ := hT.1.2

/-- Contractive inequality of a metric $(\phi, F)$-contraction when $Tx \ne Ty$. -/
lemma IsMetricPhiFContraction.apply_add_phi_le (hT : IsMetricPhiFContraction F φ T)
    {x y : X} (hxy : T x ≠ T y) :
    F (dist (T x) (T y)) + φ (dist x y) ≤ F (dist x y) := hT.2 x y hxy

/-- Every constant-shift Wardowski contraction `IsFContractionWith F τ T` on a metric space is a
metric $(\phi, F)$-contraction with constant control $\phi(t) = \tau$. -/
theorem IsMetricPhiFContraction.of_isFContractionWith {τ : ℝ} (hT : IsFContractionWith F τ T) :
    IsMetricPhiFContraction F (fun _ ↦ τ) T := by
  refine ⟨⟨hT.isWardowskiFunction, isPhiControl_const hT.tau_pos⟩, fun x y hxy ↦ ?_⟩
  linarith [hT.add_apply_le (dist_pos.mpr hxy)]

/-- Every metric $(\phi, F)$-contraction strictly shrinks distances between distinct points. -/
theorem IsMetricPhiFContraction.dist_lt_of_ne (hT : IsMetricPhiFContraction F φ T) {x y : X}
    (hxy : x ≠ y) : dist (T x) (T y) < dist x y := by
  by_cases hTxy : T x = T y
  · rw [hTxy, dist_self]; exact dist_pos.mpr hxy
  · have hdxy : 0 < dist x y := dist_pos.mpr hxy
    exact hT.isWardowskiFunction.lt_of_add_le (hT.isPhiControl.pos hdxy)
      (by linarith [hT.apply_add_phi_le hTxy]) (dist_pos.mpr hTxy) hdxy

/-- Every metric $(\phi, F)$-contraction is nonexpansive ($1$-Lipschitz). -/
theorem IsMetricPhiFContraction.dist_le (hT : IsMetricPhiFContraction F φ T) (x y : X) :
    dist (T x) (T y) ≤ dist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  · exact (hT.dist_lt_of_ne hxy).le

/-- Every metric $(\phi, F)$-contraction is continuous. -/
theorem IsMetricPhiFContraction.continuous (hT : IsMetricPhiFContraction F φ T) : Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using hT.dist_le x y).continuous

/-- Fixed points of a metric $(\phi, F)$-contraction are unique. -/
theorem IsMetricPhiFContraction.eq_of_isFixedPt (hT : IsMetricPhiFContraction F φ T)
    {z w : X} (hz : IsFixedPt T z) (hw : IsFixedPt T w) : z = w := by
  by_contra hne
  have hlt := hT.dist_lt_of_ne hne
  rw [hz.eq, hw.eq] at hlt
  exact lt_irrefl _ hlt

private lemma exists_continuousAt_Ioo_of_monotoneOn
    (hmono : MonotoneOn F (Ioi 0)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo 0 ε₀, ContinuousAt F ε := by
  by_contra! hnc
  have hsub : Ioo 0 ε₀ ⊆ {x ∈ Ioi 0 | ¬ ContinuousWithinAt F (Ioi 0) x} := by
    intro ε hε
    refine ⟨hε.1, fun hcw ↦ hnc ε hε ?_⟩
    exact (continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hε.1)).mp hcw
  have hcnt : (Ioo 0 ε₀).Countable := hmono.countable_not_continuousWithinAt.mono hsub
  have hnotcnt : ¬ (Ioo 0 ε₀).Countable := by
    simp [Cardinal.Real.Ioo_countable_iff, not_le.mpr hε₀]
  exact hnotcnt hcnt

private lemma exists_strict_nonCauchy_pairs {x : ℕ → X} (hnotc : ¬ CauchySeq x) :
    ∃ ε₀ > 0, ∀ N : ℕ, ∃ m ≥ N, ∃ n > m, ε₀ ≤ dist (x m) (x n) := by
  rw [Metric.cauchySeq_iff] at hnotc
  push Not at hnotc
  obtain ⟨ε₀, hε₀, hN⟩ := hnotc
  refine ⟨ε₀, hε₀, fun N ↦ ?_⟩
  obtain ⟨m, hm, n, hn, hge⟩ := hN N
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact ⟨m, hm, n, hlt, hge⟩
  · simp only [dist_self] at hge; linarith
  · exact ⟨n, hn, m, hgt, dist_comm (x m) (x n) ▸ hge⟩

private lemma cauchySeq_iterate_of_succ_eq {T : X → X} (x₀ : X)
    (hzero : ∃ n₀ : ℕ, T^[n₀ + 1] x₀ = T^[n₀] x₀) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  obtain ⟨n₀, hn₀⟩ := hzero
  have hconst : ∀ k : ℕ, T^[n₀ + k] x₀ = T^[n₀] x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      have hsucc : T^[n₀ + (m + 1)] x₀ = T (T^[n₀ + m] x₀) := by
        rw [← Nat.add_assoc, iterate_succ_apply']
      have hbase : T (T^[n₀] x₀) = T^[n₀] x₀ := by simpa only [iterate_succ_apply'] using hn₀
      rw [hsucc, ih, hbase]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  refine ⟨n₀, fun m hm n hn ↦ ?_⟩
  have hm' : T^[m] x₀ = T^[n₀] x₀ := by simpa only [Nat.add_sub_of_le hm] using hconst (m - n₀)
  have hn' : T^[n] x₀ = T^[n₀] x₀ := by simpa only [Nat.add_sub_of_le hn] using hconst (n - n₀)
  change dist (T^[m] x₀) (T^[n] x₀) < ε
  rw [hm', hn', dist_self]
  exact hε

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a metric $(\phi, F)$-contraction is a Cauchy
sequence. -/
theorem IsMetricPhiFContraction.cauchySeq_iterate (hT : IsMetricPhiFContraction F φ T)
    (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) := by
  let x : ℕ → X := fun n ↦ T^[n] x₀
  let u : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  by_cases hzero : ∃ n₀ : ℕ, x (n₀ + 1) = x n₀
  · exact cauchySeq_iterate_of_succ_eq x₀ hzero
  · push Not at hzero
    -- Step 1: consecutive distances are positive and decay to `0`.
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ dist_pos.mpr (Ne.symm (hzero n))
    have hu_step : ∀ n : ℕ, φ (u n) + F (u (n + 1)) ≤ F (u n) := fun n ↦ by
      have hne : T (x n) ≠ T (x (n + 1)) := fun heq ↦
        hzero (n + 1) (by simpa only [x, iterate_succ_apply'] using heq.symm)
      have hle := hT.apply_add_phi_le hne
      have heq_u : dist (T (x n)) (T (x (n + 1))) = u (n + 1) := by
        simp only [u, x, iterate_succ_apply']
      rw [heq_u] at hle
      linarith
    have hu_tend : Tendsto u atTop (nhds 0) :=
      hT.isWardowskiPhiPair.tendsto_zero_of_phi_add_le hu_pos hu_step
    -- Step 2: assuming non-Cauchyness, choose a continuity point `ε` of `F` and minimal
    -- diverging index pairs `(m k, n k)`.
    by_contra hnotc
    obtain ⟨ε₀, hε₀, hpair₀⟩ := exists_strict_nonCauchy_pairs hnotc
    obtain ⟨ε, ⟨hε, hε_lt⟩, hcontF⟩ :=
      exists_continuousAt_Ioo_of_monotoneOn hT.isWardowskiFunction.strictMonoOn.monotoneOn hε₀
    have hpair : ∀ N : ℕ, ∃ m ≥ N, ∃ n, m < n ∧ ε ≤ dist (x m) (x n) := fun N ↦ by
      obtain ⟨m, hm, n, hmn, hge⟩ := hpair₀ N
      exact ⟨m, hm, n, hmn, hε_lt.le.trans hge⟩
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hu_tend (ε / 2) (half_pos hε)
    have hu_small : ∀ i ≥ K₀, u i < ε / 2 := fun i hi ↦ by
      have h := hK₀ i hi
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hu_pos i)] at h
    classical
    let m : ℕ → ℕ := fun k ↦ (hpair (max k K₀)).choose
    have hm_ge : ∀ k : ℕ, max k K₀ ≤ m k := fun k ↦ (hpair (max k K₀)).choose_spec.1
    have hn_ex : ∀ k : ℕ, ∃ n, m k < n ∧ ε ≤ dist (x (m k)) (x n) :=
      fun k ↦ (hpair (max k K₀)).choose_spec.2
    let n : ℕ → ℕ := fun k ↦ Nat.find (hn_ex k)
    have hmn : ∀ k : ℕ, m k < n k := fun k ↦ (Nat.find_spec (hn_ex k)).1
    have hd_ge : ∀ k : ℕ, ε ≤ dist (x (m k)) (x (n k)) := fun k ↦ (Nat.find_spec (hn_ex k)).2
    have hmn2 : ∀ k : ℕ, m k + 2 ≤ n k := fun k ↦ by
      have hlt := hmn k
      by_contra hlt2
      have heq1 : n k = m k + 1 := by omega
      have hge1 : ε ≤ u (m k) := by simpa only [u, heq1] using hd_ge k
      linarith [hu_small (m k) ((le_max_right k K₀).trans (hm_ge k))]
    have hd_pred_lt : ∀ k : ℕ, dist (x (m k)) (x (n k - 1)) < ε := fun k ↦ by
      have h2 := hmn2 k
      have hmin := Nat.find_min (hn_ex k) (show n k - 1 < n k by omega)
      exact not_le.mp fun hle ↦ hmin ⟨by omega, hle⟩
    -- Step 3: squeeze `d k = dist (x (m k)) (x (n k))` and
    -- `d' k = dist (x (m k + 1)) (x (n k + 1))` toward `ε`.
    let d : ℕ → ℝ := fun k ↦ dist (x (m k)) (x (n k))
    let d' : ℕ → ℝ := fun k ↦ dist (x (m k + 1)) (x (n k + 1))
    have hpred_atTop : Tendsto (fun k ↦ n k - 1) atTop atTop :=
      tendsto_atTop_mono
        (fun k ↦ by
          dsimp only [id]
          have hm_k : k ≤ m k := (le_max_left k K₀).trans (hm_ge k)
          have h2 : m k + 2 ≤ n k := hmn2 k
          omega)
        tendsto_id
    have hm_atTop : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (le_max_left k K₀).trans (hm_ge k)) tendsto_id
    have hn_atTop : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ ((le_max_left k K₀).trans (hm_ge k)).trans (hmn k).le)
        tendsto_id
    have hd_tend : Tendsto d atTop (nhds ε) := by
      have hub : ∀ k : ℕ, d k ≤ ε + u (n k - 1) := fun k ↦ by
        have h2 : m k + 2 ≤ n k := hmn2 k
        have h1 : n k - 1 + 1 = n k := by omega
        calc d k ≤ dist (x (m k)) (x (n k - 1)) + dist (x (n k - 1)) (x (n k)) :=
              dist_triangle _ _ _
          _ = dist (x (m k)) (x (n k - 1)) + u (n k - 1) := by simp only [u, h1]
          _ ≤ ε + u (n k - 1) := by linarith [hd_pred_lt k]
      have hrhs : Tendsto (fun k ↦ ε + u (n k - 1)) atTop (nhds ε) := by
        simpa only [add_zero, comp_apply] using tendsto_const_nhds.add (hu_tend.comp hpred_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs hd_ge hub
    have hd'_tend : Tendsto d' atTop (nhds ε) := by
      have hlb : ∀ k : ℕ, d k - u (m k) - u (n k) ≤ d' k := fun k ↦ by
        have htri := dist_triangle4 (x (m k)) (x (m k + 1)) (x (n k + 1)) (x (n k))
        have hsym : dist (x (n k + 1)) (x (n k)) = u (n k) := dist_comm _ _
        linarith
      have hub : ∀ k : ℕ, d' k ≤ d k := fun k ↦ by
        simpa only [d', d, x, iterate_succ_apply'] using hT.dist_le (x (m k)) (x (n k))
      have hlhs : Tendsto (fun k ↦ d k - u (m k) - u (n k)) atTop (nhds ε) := by
        simpa only [sub_zero, comp_apply] using
          (hd_tend.sub (hu_tend.comp hm_atTop)).sub (hu_tend.comp hn_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlhs hd_tend hlb hub
    -- Step 4: pass to the limit in `F (d' k) + A ≤ F (d k)` using continuity of `F` at `ε`.
    obtain ⟨A, hA, hevA⟩ := hT.isPhiControl.exists_pos_le_of_tendsto_of_eventually_ge
      hε hd_tend (Eventually.of_forall hd_ge)
    have hd'_pos : ∀ᶠ k in atTop, 0 < d' k := hd'_tend.eventually (Ioi_mem_nhds hε)
    have hineq : ∀ᶠ k in atTop, F (d' k) + A ≤ F (d k) := by
      filter_upwards [hd'_pos, hevA] with k hk_pos hkA
      have hne : T (x (m k)) ≠ T (x (n k)) := fun heq ↦ by
        have h0 : d' k = 0 := by simp only [d', x, iterate_succ_apply', heq, dist_self]
        linarith
      have hle : F (d' k) + φ (d k) ≤ F (d k) := by
        simpa only [d', d, x, iterate_succ_apply'] using hT.apply_add_phi_le hne
      linarith
    have hF_lhs : Tendsto (fun k ↦ F (d' k) + A) atTop (nhds (F ε + A)) :=
      (hcontF.tendsto.comp hd'_tend).add_const A
    have hF_rhs : Tendsto (fun k ↦ F (d k)) atTop (nhds (F ε)) :=
      hcontF.tendsto.comp hd_tend
    linarith [le_of_tendsto_of_tendsto hF_lhs hF_rhs hineq]

/-- **Wardowski's $(\phi, F)$-Contraction Theorem**: every $(\phi, F)$-contraction $T : X \to X$
on a nonempty complete metric space admits a unique fixed point. -/
theorem IsMetricPhiFContraction.existsUnique_fixedPt [CompleteSpace X] [Nonempty X]
    (hT : IsMetricPhiFContraction F φ T) : ∃! z : X, IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T z := isFixedPt_of_tendsto_iterate hz hT.continuous.continuousAt
  exact ⟨z, hfp, fun w hw ↦ hT.eq_of_isFixedPt hw hfp⟩

/-- Distinguished fixed point of a metric $(\phi, F)$-contraction on a nonempty complete metric
space. -/
@[expose] noncomputable def IsMetricPhiFContraction.fixedPoint [CompleteSpace X] [Nonempty X]
    (hT : IsMetricPhiFContraction F φ T) : X :=
  hT.existsUnique_fixedPt.choose

/-- Definitional characterization of `IsMetricPhiFContraction.fixedPoint`. -/
lemma IsMetricPhiFContraction.fixedPoint_def [CompleteSpace X] [Nonempty X]
    (hT : IsMetricPhiFContraction F φ T) : hT.fixedPoint = hT.existsUnique_fixedPt.choose := rfl

/-- `IsMetricPhiFContraction.fixedPoint` is fixed by $T$. -/
theorem IsMetricPhiFContraction.isFixedPt_fixedPoint [CompleteSpace X] [Nonempty X]
    (hT : IsMetricPhiFContraction F φ T) : IsFixedPt T hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.1

/-- Every fixed point of $T$ equals `IsMetricPhiFContraction.fixedPoint`. -/
theorem IsMetricPhiFContraction.eq_fixedPoint_of_isFixedPt [CompleteSpace X] [Nonempty X]
    (hT : IsMetricPhiFContraction F φ T) {w : X} (hw : IsFixedPt T w) : w = hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.2 w hw

/-- Global Picard convergence: every orbit $n \mapsto T^{[n]}(x_0)$ of a metric
$(\phi, F)$-contraction on a nonempty complete metric space converges to `hT.fixedPoint`. -/
theorem IsMetricPhiFContraction.tendsto_iterate [CompleteSpace X] [Nonempty X]
    (hT : IsMetricPhiFContraction F φ T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds hT.fixedPoint) := by
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T z := isFixedPt_of_tendsto_iterate hz hT.continuous.continuousAt
  rwa [hT.eq_fixedPoint_of_isFixedPt hfp] at hz

/-- Concrete witness: halving $x \mapsto x / 2$ on $\mathbb{R}$ is a metric $(\phi, F)$-contraction
with $F = \ln$ and $\phi(t) = \ln 2$. -/
theorem isMetricPhiFContraction_half_real :
    IsMetricPhiFContraction Real.log (fun _ ↦ Real.log 2) (fun x : ℝ ↦ x / 2) :=
  IsMetricPhiFContraction.of_isFContractionWith isFContractionWith_half

end MetricPhiFContraction

end FixedPoint
