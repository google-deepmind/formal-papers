/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceRisk
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

import PaperLib.Data.EReal.Scaling
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Finite-State Strong Duality and Dual Attainment for $f$-Divergence Induced Risk Measures

This module establishes the dual distributionally robust maximization representation, dual
attainment, empirical uniform specialization, and concrete non-vacuity witnesses for $f$-divergence
induced risk measures on finite probability spaces.

## Main declarations

* `ProbabilityTheory.discreteFDiv`, `ProbabilityTheory.fDivProbBall`: discrete $f$-divergence
  $D_\phi(q \,\|\, p)$ in `EReal` and feasible probability perturbation ball
  $\mathcal{Q}_{\phi,\delta}(p) = \{q \in \Delta(\Omega) : q \ll p,\; D_\phi(q \,\|\, p) \le
  \delta\}$.
* `ProbabilityTheory.mem_fDivProbBall_self`, `ProbabilityTheory.convex_fDivProbBall`,
  `ProbabilityTheory.isCompact_fDivProbBall`: nonemptiness, convexity, closedness, and compactness
  of $\mathcal{Q}_{\phi,\delta}(p)$ in $\mathbb{R}^\Omega$.
* `ProbabilityTheory.discreteFDiv_fDivExtension_eq`,
  `ProbabilityTheory.mem_fDivProbBall_fDivExtension_iff`: exact bridge identifying
  `discreteFDiv (fDivExtension f) q p` with `InformationTheory.fDiv f hq.toPMF.toMeasure
  hp.toPMF.toMeasure`.
* `ProbabilityTheory.fDivRisk_toMeasure_eq_iSup`,
  `ProbabilityTheory.fDivRisk_toMeasure_eq_supEnvelope`,
  `ProbabilityTheory.exists_isMaxOn_fDivProbBall`: strong primal--dual equality
  $\rho_{P,\phi,\delta}(X) = \max_{q \in \mathcal{Q}_{\phi,\delta}(p)} \sum_\omega q(\omega)
  X(\omega)$ via Fenchel--Moreau biconjugation and compact attainment.
* `ProbabilityTheory.fDivRisk_toMeasure_zero_radius`,
  `ProbabilityTheory.sum_div_le_fDivRisk_uniform`,
  `ProbabilityTheory.fDivRisk_toMeasure_le_sup`: zero-radius collapse to nominal expectation and
  empirical mean-to-maximum sandwich bounds.
* `ProbabilityTheory.fDivRisk_fin2_tv_witness`,
  `ProbabilityTheory.fDivRisk_fin2_strict_delta_witness`: concrete two-state non-vacuity and
  strict-monotonicity witnesses.

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set InformationTheory Optimization Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma coe_real_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, ((f i : ℝ≥0∞) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_ennreal_add, ih]

private lemma coe_mul_ne_bot' {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hx,
    Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr hc)⟩

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-! ### Discrete $f$-divergence and compact convex perturbation balls -/

section DiscreteBall

variable {Ω : Type*} [Fintype Ω]

/-- Discrete $f$-divergence $D_\phi(q \,\|\, p)$ in `EReal` on a finite state space $\Omega$:
equals $\sum_{\omega : p(\omega) \ne 0} p(\omega)\,\phi(q(\omega)/p(\omega))$ when
$\forall \omega, p(\omega) = 0 \to q(\omega) = 0$, and `⊤` otherwise. -/
noncomputable def discreteFDiv (φ : ℝ → EReal) (q p : Ω → ℝ) : EReal :=
  by
    classical
    exact if ∀ ω, p ω = 0 → q ω = 0 then
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ p ω ≠ 0), (p ω : EReal) * φ (q ω / p ω)
    else ⊤

/-- Definitional equality for `ProbabilityTheory.discreteFDiv` under absolute continuity. -/
theorem discreteFDiv_of_ac (φ : ℝ → EReal) {q p : Ω → ℝ} (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv φ q p =
      ∑ ω, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω) := by
  classical
  unfold discreteFDiv
  rw [ite_eq_left hac, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hp0 : p ω = 0 <;> simp [hp0]

/-- Evaluation of `ProbabilityTheory.discreteFDiv` when absolute continuity fails. -/
theorem discreteFDiv_of_not_ac (φ : ℝ → EReal) {q p : Ω → ℝ}
    (hac : ¬ ∀ ω, p ω = 0 → q ω = 0) : discreteFDiv φ q p = ⊤ := by
  classical
  unfold discreteFDiv
  exact ite_eq_right hac

/-- Simplified sum formula for `discreteFDiv` when `p` is strictly positive everywhere. -/
theorem discreteFDiv_of_pos (φ : ℝ → EReal) (q : Ω → ℝ) {p : Ω → ℝ}
    (hp : ∀ ω, 0 < p ω) :
    discreteFDiv φ q p = ∑ ω, (p ω : EReal) * φ (q ω / p ω) := by
  rw [discreteFDiv_of_ac φ (fun ω h0 ↦ absurd h0 (hp ω).ne')]
  exact Finset.sum_congr rfl fun ω _ ↦ ite_eq_right (hp ω).ne'

/-- Self-divergence vanishes when `φ 1 = 0`. -/
@[simp, grind =]
theorem discreteFDiv_self {φ : ℝ → EReal} (h1 : φ 1 = 0) (p : Ω → ℝ) :
    discreteFDiv φ p p = 0 := by
  rw [discreteFDiv_of_ac φ (fun _ h ↦ h)]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hp0 : p ω = 0 <;> simp [hp0, h1]

/-- Generator linear-shift invariance for `discreteFDiv` between probability distributions. -/
theorem discreteFDiv_add_linear {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (φ : ℝ → EReal) (C : ℝ) :
    discreteFDiv (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) q p = discreteFDiv φ q p := by
  by_cases hac : ∀ ω, p ω = 0 → q ω = 0
  · rw [discreteFDiv_of_ac _ hac, discreteFDiv_of_ac _ hac]
    have hsplit (ω : Ω) :
        (if p ω = 0 then (0 : EReal)
          else (p ω : EReal) * (φ (q ω / p ω) + ((C * (q ω / p ω - 1) : ℝ) : EReal))) =
        (if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) +
          ((C * (q ω - p ω) : ℝ) : EReal) := by
      by_cases hp0 : p ω = 0
      · simp [hp0, hac ω hp0]
      · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
        simp only [ite_eq_right hp0]
        rw [EReal.coe_mul_add_coe_of_pos hp_pos]
        congr 1
        congr 1
        field_simp [hp0]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hzero : ∑ ω : Ω, ((C * (q ω - p ω) : ℝ) : EReal) = 0 := by
      rw [← coe_real_finset_sum]
      have hreal : ∑ ω : Ω, C * (q ω - p ω) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hq.sum_eq_one, hp.sum_eq_one, sub_self,
          mul_zero]
      rw [hreal, EReal.coe_zero]
    rw [hzero, add_zero]
  · rw [discreteFDiv_of_not_ac _ hac, discreteFDiv_of_not_ac _ hac]

/-- Feasible probability perturbation ball $\mathcal{Q}_{\phi,\delta}(p)$ on a finite state space
$\Omega$: probability vectors $q \in \Delta(\Omega)$ absolutely continuous with respect to $p$
satisfying $D_\phi(q \,\|\, p) \le \delta$. -/
def fDivProbBall (p : Ω → ℝ) (φ : ℝ → EReal) (δ : ℝ) : Set (Ω → ℝ) :=
  {q | IsProbDist q ∧ (∀ ω, p ω = 0 → q ω = 0) ∧ discreteFDiv φ q p ≤ (δ : EReal)}

/-- Definitional equality for `ProbabilityTheory.fDivProbBall`. -/
lemma fDivProbBall_def (p : Ω → ℝ) (φ : ℝ → EReal) (δ : ℝ) :
    fDivProbBall p φ δ =
      {q | IsProbDist q ∧ (∀ ω, p ω = 0 → q ω = 0) ∧ discreteFDiv φ q p ≤ (δ : EReal)} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.fDivProbBall`. -/
@[simp, grind =]
theorem mem_fDivProbBall_iff {p : Ω → ℝ} {φ : ℝ → EReal} {δ : ℝ} {q : Ω → ℝ} :
    q ∈ fDivProbBall p φ δ ↔
      IsProbDist q ∧ (∀ ω, p ω = 0 → q ω = 0) ∧ discreteFDiv φ q p ≤ (δ : EReal) := by
  rfl

/-- The nominal distribution `p` lies in `fDivProbBall p φ δ` whenever `φ 1 = 0` and `0 ≤ δ`. -/
theorem mem_fDivProbBall_self {p : Ω → ℝ} (hp : IsProbDist p) {φ : ℝ → EReal} (h1 : φ 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) : p ∈ fDivProbBall p φ δ := by
  refine ⟨hp, fun _ h ↦ h, ?_⟩
  rw [discreteFDiv_self h1]
  exact EReal.coe_nonneg.mpr hδ

/-- `fDivProbBall p φ δ` is nonempty whenever `p` is a probability distribution, `φ 1 = 0`, and
`0 ≤ δ`. -/
theorem nonempty_fDivProbBall {p : Ω → ℝ} (hp : IsProbDist p) {φ : ℝ → EReal} (h1 : φ 1 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) : (fDivProbBall p φ δ).Nonempty :=
  ⟨p, mem_fDivProbBall_self hp h1 hδ⟩

/-- Generator linear-shift invariance for `fDivProbBall`. -/
theorem fDivProbBall_add_linear_eq {p : Ω → ℝ} (hp : IsProbDist p) (φ : ℝ → EReal) (C δ : ℝ) :
    fDivProbBall p (fun z ↦ φ z + ((C * (z - 1) : ℝ) : EReal)) δ = fDivProbBall p φ δ := by
  ext q
  simp only [mem_fDivProbBall_iff]
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  rw [discreteFDiv_add_linear hq hp φ C]

/-- Monotonicity of `fDivProbBall p φ δ` in the radius `δ`. -/
theorem fDivProbBall_mono_delta (p : Ω → ℝ) (φ : ℝ → EReal) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    fDivProbBall p φ δ₁ ⊆ fDivProbBall p φ δ₂ := by
  intro q ⟨hq, hac, hdiv⟩
  exact ⟨hq, hac, hdiv.trans (EReal.coe_le_coe_iff.mpr hδ)⟩

private lemma φ_convex_le {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hbot : ∀ z, φ z ≠ ⊥)
    {z₁ z₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a * z₁ + b * z₂) ≤ (a : EReal) * φ z₁ + (b : EReal) * φ z₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  induction h1 : φ z₁ with
  | bot => exact absurd h1 (hbot z₁)
  | top =>
    rw [EReal.coe_mul_top_of_pos ha_pos,
      EReal.top_add_of_ne_bot (coe_mul_ne_bot' hb_pos.le (hbot z₂))]
    exact le_top
  | coe r₁ =>
    induction h2 : φ z₂ with
    | bot => exact absurd h2 (hbot z₂)
    | top =>
      rw [EReal.coe_mul_top_of_pos hb_pos,
        EReal.add_top_of_ne_bot (coe_mul_ne_bot' ha_pos.le (EReal.coe_ne_bot r₁))]
      exact le_top
    | coe r₂ =>
      have hc := hconv
        (show (z₁, r₁) ∈ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} from h1.le)
        (show (z₂, r₂) ∈ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} from h2.le)
        ha_pos.le hb_pos.le hab
      simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        EReal.coe_add, EReal.coe_mul] using hc

/-- **Convexity of `fDivProbBall`**: when `φ` has a convex epigraph and never takes the value `⊥`,
`fDivProbBall p φ δ` is convex in `Ω → ℝ`. -/
theorem convex_fDivProbBall {p : Ω → ℝ} (hp : IsProbDist p) {φ : ℝ → EReal}
    (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)}) (hbot : ∀ z, φ z ≠ ⊥) (δ : ℝ) :
    Convex ℝ (fDivProbBall p φ δ) := by
  classical
  intro q₁ ⟨hq₁, hac₁, hdiv₁⟩ q₂ ⟨hq₂, hac₂, hdiv₂⟩ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using ⟨hq₂, hac₂, hdiv₂⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using ⟨hq₁, hac₁, hdiv₁⟩
  have hq_comb : IsProbDist (a • q₁ + b • q₂) := by
    rw [isProbDist_iff]
    refine ⟨fun ω ↦ add_nonneg (mul_nonneg ha (hq₁.nonneg ω)) (mul_nonneg hb (hq₂.nonneg ω)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hq₁.sum_eq_one, hq₂.sum_eq_one, mul_one, hab]
  have hac_comb : ∀ ω, p ω = 0 → (a • q₁ + b • q₂) ω = 0 := fun ω hp0 ↦ by
    simp [hac₁ ω hp0, hac₂ ω hp0]
  refine ⟨hq_comb, hac_comb, ?_⟩
  rw [discreteFDiv_of_ac _ hac₁] at hdiv₁
  rw [discreteFDiv_of_ac _ hac₂] at hdiv₂
  rw [discreteFDiv_of_ac _ hac_comb]
  have hterm_top₁ : ∀ ω, (if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₁ ω / p ω)) ≠ ⊤ := by
    intro ω
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · intro htop
      have hsum_top : (∑ ω', if p ω' = 0 then (0 : EReal)
          else (p ω' : EReal) * φ (q₁ ω' / p ω')) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω), htop, EReal.top_add_of_ne_bot]
        refine finset_sum_ne_bot _ fun ω' _ ↦ ?_
        by_cases h0 : p ω' = 0
        · simp [h0]
        · simp only [ite_eq_right h0]; exact coe_mul_ne_bot' (hp.nonneg ω') (hbot _)
      exact EReal.coe_ne_top δ (top_le_iff.mp (hsum_top ▸ hdiv₁))
  have hterm_top₂ : ∀ ω, (if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₂ ω / p ω)) ≠ ⊤ := by
    intro ω
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · intro htop
      have hsum_top : (∑ ω', if p ω' = 0 then (0 : EReal)
          else (p ω' : EReal) * φ (q₂ ω' / p ω')) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω), htop, EReal.top_add_of_ne_bot]
        refine finset_sum_ne_bot _ fun ω' _ ↦ ?_
        by_cases h0 : p ω' = 0
        · simp [h0]
        · simp only [ite_eq_right h0]; exact coe_mul_ne_bot' (hp.nonneg ω') (hbot _)
      exact EReal.coe_ne_top δ (top_le_iff.mp (hsum_top ▸ hdiv₂))
  have hterm_le (ω : Ω) :
      (if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ ((a • q₁ + b • q₂) ω / p ω)) ≤
      ((a * ((if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₁ ω / p ω)).toReal) +
        b * ((if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₂ ω / p ω)).toReal) : ℝ) :
        EReal) := by
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      have hφ₁_top : φ (q₁ ω / p ω) ≠ ⊤ := fun h ↦
        hterm_top₁ ω (by simp [hp0, EReal.coe_mul_top_of_pos hp_pos, h])
      have hφ₂_top : φ (q₂ ω / p ω) ≠ ⊤ := fun h ↦
        hterm_top₂ ω (by simp [hp0, EReal.coe_mul_top_of_pos hp_pos, h])
      set r₁ := (φ (q₁ ω / p ω)).toReal
      set r₂ := (φ (q₂ ω / p ω)).toReal
      have hr₁ : φ (q₁ ω / p ω) = (r₁ : EReal) := (EReal.coe_toReal hφ₁_top (hbot _)).symm
      have hr₂ : φ (q₂ ω / p ω) = (r₂ : EReal) := (EReal.coe_toReal hφ₂_top (hbot _)).symm
      simp only [ite_eq_right hp0, hr₁, hr₂, ← EReal.coe_mul, EReal.toReal_coe]
      have hdiv_comb : (a • q₁ + b • q₂) ω / p ω = a * (q₁ ω / p ω) + b * (q₂ ω / p ω) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiv_comb]
      have hcv := φ_convex_le hconv hbot ha_pos.le hb_pos.le hab (z₁ := q₁ ω / p ω)
        (z₂ := q₂ ω / p ω)
      rw [hr₁, hr₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hcv
      have hm : (p ω : EReal) * φ (a * (q₁ ω / p ω) + b * (q₂ ω / p ω)) ≤
          (p ω : EReal) * ((a * r₁ + b * r₂ : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left hcv (EReal.coe_nonneg.mpr hp_pos.le)
      rwa [← EReal.coe_mul, show p ω * (a * r₁ + b * r₂) = a * (p ω * r₁) + b * (p ω * r₂) by ring]
        at hm
  have hsum_real₁ : (∑ ω, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₁ ω / p ω)) =
      ((∑ ω, (if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₁ ω / p ω)).toReal : ℝ) :
        EReal) := by
    rw [coe_real_finset_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ (EReal.coe_toReal (hterm_top₁ ω) ?_).symm
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · simp only [ite_eq_right hp0]; exact coe_mul_ne_bot' (hp.nonneg ω) (hbot _)
  have hsum_real₂ : (∑ ω, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₂ ω / p ω)) =
      ((∑ ω, (if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q₂ ω / p ω)).toReal : ℝ) :
        EReal) := by
    rw [coe_real_finset_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ (EReal.coe_toReal (hterm_top₂ ω) ?_).symm
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · simp only [ite_eq_right hp0]; exact coe_mul_ne_bot' (hp.nonneg ω) (hbot _)
  rw [hsum_real₁, EReal.coe_le_coe_iff] at hdiv₁
  rw [hsum_real₂, EReal.coe_le_coe_iff] at hdiv₂
  refine (Finset.sum_le_sum fun ω _ ↦ hterm_le ω).trans ?_
  rw [← coe_real_finset_sum, EReal.coe_le_coe_iff]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have ha_le := mul_le_mul_of_nonneg_left hdiv₁ ha_pos.le
  have hb_le := mul_le_mul_of_nonneg_left hdiv₂ hb_pos.le
  linarith [show a * δ + b * δ = δ by linear_combination δ * hab]

/-- **Compactness of `fDivProbBall`**: when `φ` is lower semicontinuous and never `⊥`,
`fDivProbBall p φ δ` is compact in `Ω → ℝ`. -/
theorem isCompact_fDivProbBall {p : Ω → ℝ} (hp : IsProbDist p) {φ : ℝ → EReal}
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (δ : ℝ) :
    IsCompact (fDivProbBall p φ δ) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Ω ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : fDivProbBall p φ δ ⊆ Set.pi Set.univ fun _ : Ω ↦ Set.Icc (0 : ℝ) 1 :=
    fun q hq ω _ ↦ hq.1.mem_Icc ω
  have hclosed_prob : IsClosed {q : Ω → ℝ | IsProbDist q} := by
    have heq : {q : Ω → ℝ | IsProbDist q} =
        (⋂ ω : Ω, {q : Ω → ℝ | 0 ≤ q ω}) ∩ {q : Ω → ℝ | ∑ ω : Ω, q ω = 1} := by
      ext q; simp [isProbDist_iff]
    rw [heq]
    exact (isClosed_iInter fun ω ↦ isClosed_le continuous_const (continuous_apply ω)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hclosed_ac : IsClosed {q : Ω → ℝ | ∀ ω, p ω = 0 → q ω = 0} := by
    have heq : {q : Ω → ℝ | ∀ ω, p ω = 0 → q ω = 0} =
        ⋂ ω : Ω, if p ω = 0 then {q : Ω → ℝ | q ω = 0} else Set.univ := by
      ext q; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h ω ↦ ?_, fun h ω hp0 ↦ ?_⟩
      · by_cases hp0 : p ω = 0 <;> simp [hp0, h ω]
      · simpa only [ite_eq_left hp0, Set.mem_ofPred_eq] using h ω
    rw [heq]
    refine isClosed_iInter fun ω ↦ ?_
    by_cases hp0 : p ω = 0
    · simp only [ite_eq_left hp0]; exact isClosed_eq (continuous_apply ω) continuous_const
    · simp only [ite_eq_right hp0]; exact isClosed_univ
  have hlsc_sum : LowerSemicontinuous
      (fun q : Ω → ℝ ↦ ∑ ω, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) := by
    classical
    have hterm_lsc (ω : Ω) : LowerSemicontinuous
        (fun q : Ω → ℝ ↦ if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) := by
      by_cases hp0 : p ω = 0
      · simp only [ite_eq_left hp0]; exact lowerSemicontinuous_const
      · simp only [ite_eq_right hp0]
        have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
        have hcont_div : Continuous (fun q : Ω → ℝ ↦ q ω / p ω) := by fun_prop
        have hlsc_comp : LowerSemicontinuous (fun q : Ω → ℝ ↦ φ (q ω / p ω)) :=
          hlsc.comp hcont_div
        have hcont_mul : Continuous (fun x : EReal ↦ (p ω : EReal) * x) := by
          rw [← EReal.mulLeftCoeOrderIso_def (p ω) hp_pos]
          exact (EReal.mulLeftCoeOrderIso (p ω) hp_pos).toHomeomorph.continuous
        exact hcont_mul.comp_lowerSemicontinuous hlsc_comp
          fun x y hxy ↦ mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.mpr hp_pos.le)
    have hterm_bot (ω : Ω) (q : Ω → ℝ) :
        (if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) ≠ ⊥ := by
      by_cases hp0 : p ω = 0
      · simp [hp0]
      · simp only [ite_eq_right hp0]; exact coe_mul_ne_bot' (hp.nonneg ω) (hbot _)
    have hfinset : ∀ s : Finset Ω,
        LowerSemicontinuous (fun q : Ω → ℝ ↦
          ∑ ω ∈ s, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) ∧
        ∀ q : Ω → ℝ,
          (∑ ω ∈ s, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) ≠ ⊥ := by
      intro s
      refine Finset.induction_on s ⟨by simpa using lowerSemicontinuous_const, by simp⟩ ?_
      intro a s ha ⟨hlsc_s, hbot_s⟩
      simp_rw [Finset.sum_insert ha]
      refine ⟨?_, fun q ↦ EReal.add_ne_bot_iff.mpr ⟨hterm_bot a q, hbot_s q⟩⟩
      exact LowerSemicontinuous.add' (hterm_lsc a) hlsc_s fun q ↦
        EReal.continuousAt_add (Or.inr (hbot_s q)) (Or.inl (hterm_bot a q))
    exact (hfinset Finset.univ).1
  have hclosed_ball : IsClosed (fDivProbBall p φ δ) := by
    have heq : fDivProbBall p φ δ =
        ({q | IsProbDist q} ∩ {q | ∀ ω, p ω = 0 → q ω = 0}) ∩
          {q | (∑ ω, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) ≤
            (δ : EReal)} := by
      ext q
      simp only [mem_fDivProbBall_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hq, hac, hdiv⟩ ↦ ⟨⟨hq, hac⟩, ?_⟩, fun ⟨⟨hq, hac⟩, hsum⟩ ↦ ⟨hq, hac, ?_⟩⟩
      · rwa [← discreteFDiv_of_ac φ hac]
      · rwa [discreteFDiv_of_ac φ hac]
    rw [heq]
    exact (hclosed_prob.inter hclosed_ac).inter (hlsc_sum.isClosed_preimage (δ : EReal))
  exact hbox.of_isClosed_subset hclosed_ball hsub

end DiscreteBall

/-! ### Bridge to `InformationTheory.fDiv` and `PMF.toMeasure` -/

section MeasureBridge

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Integral of any function `X : Ω → ℝ` against `hp.toPMF.toMeasure` equals the finite weighted
sum `∑ ω, p ω * X ω`. -/
@[simp, grind =]
theorem integral_toPMF_toMeasure {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → ℝ) :
    ∫ ω, X ω ∂hp.toPMF.toMeasure = ∑ ω, p ω * X ω := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    hp.toReal_toPMF_apply]

/-- Absolute continuity between `hq.toPMF.toMeasure` and `hp.toPMF.toMeasure` is equivalent to
support containment `∀ ω, p ω = 0 → q ω = 0`. -/
theorem toPMF_toMeasure_ac_iff {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    hq.toPMF.toMeasure ≪ hp.toPMF.toMeasure ↔ ∀ ω, p ω = 0 → q ω = 0 := by
  refine ⟨fun hac ω hp0 ↦ ?_, fun hac ↦ ?_⟩
  · have hP0 : hp.toPMF.toMeasure {ω} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), hp.toPMF_apply, hp0,
        ENNReal.ofReal_zero]
    have hQ0 := hac hP0
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), hq.toPMF_apply] at hQ0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hQ0) (hq.nonneg ω)
  · refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
    rw [PMF.toMeasure_apply _ hs] at hPs ⊢
    rw [tsum_eq_zero_iff] at hPs ⊢
    intro ω
    have hPω := hPs ω
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs, hp.toPMF_apply] at hPω
      have hp0 : p ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hPω) (hp.nonneg ω)
      simp [Set.indicator_of_mem hωs, hq.toPMF_apply, hac ω hp0]
    · simp [Set.indicator_of_notMem hωs]

/-- **Exact bridge from discrete `f`-divergence to `InformationTheory.fDiv`**: for any convex
generator `f : (0, ∞) → ℝ` with `f 1 = 0`,
`discreteFDiv (fDivExtension f) q p = (fDiv f hq.toPMF.toMeasure hp.toPMF.toMeasure : EReal)`. -/
theorem discreteFDiv_fDivExtension_eq {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    discreteFDiv (fDivExtension f) q p =
      ((InformationTheory.fDiv f hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  by_cases hac : ∀ ω, p ω = 0 → q ω = 0
  · have hac_m : hq.toPMF.toMeasure ≪ hp.toPMF.toMeasure :=
      (toPMF_toMeasure_ac_iff hq hp).mpr hac
    set a := InformationTheory.fDivSubgrad f
    have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
    rw [← discreteFDiv_add_linear hq hp (fDivExtension f) (-a), discreteFDiv_of_ac _ hac,
      InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hac_m, lintegral_fintype,
      coe_ennreal_finset_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hp0 : p ω = 0
    · have hP0 : hp.toPMF.toMeasure {ω} = 0 := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), hp.toPMF_apply, hp0,
          ENNReal.ofReal_zero]
      simp [hp0, hP0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      have hP_pos : hp.toPMF.toMeasure {ω} ≠ 0 := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), hp.toPMF_apply]
        exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
      have hrn : (hq.toPMF.toMeasure.rnDeriv hp.toPMF.toMeasure ω).toReal = q ω / p ω := by
        rw [Measure.rnDeriv_eq_measure_singleton_div hP_pos
          (measure_ne_top hp.toPMF.toMeasure {ω}), ENNReal.toReal_div,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
          hq.toReal_toPMF_apply, hp.toReal_toPMF_apply]
      simp only [ite_eq_right hp0, hrn,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), hp.toPMF_apply]
      have hsh : fDivShifted f a (q ω / p ω) =
          (fDivExtension f (q ω / p ω) + (((-a) * (q ω / p ω - 1) : ℝ) : EReal)).toENNReal := by
        rw [fDivShifted_eq_toENNReal_fDivExtension_sub hf hf1 ha
          (div_nonneg (hq.nonneg ω) hp_pos.le)]
        congr 1
        simp only [sub_eq_add_neg, ← EReal.coe_neg]; congr 2; ring
      have hnn : 0 ≤ fDivExtension f (q ω / p ω) + (((-a) * (q ω / p ω - 1) : ℝ) : EReal) := by
        have heq_sub : fDivExtension f (q ω / p ω) + (((-a) * (q ω / p ω - 1) : ℝ) : EReal) =
            fDivExtension f (q ω / p ω) - ((a * (q ω / p ω - 1) : ℝ) : EReal) := by
          simp only [sub_eq_add_neg, ← EReal.coe_neg]; congr 2; ring
        rw [heq_sub, EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))]
        rcases (div_nonneg (hq.nonneg ω) hp_pos.le).eq_or_lt with h0 | hpos
        · rw [← h0, fDivExtension_zero]; simpa using neg_coe_le_fDivAtZero hf ha
        · rw [fDivExtension_of_pos f hpos, EReal.coe_le_coe_iff]; exact ha _ hpos
      rw [hsh, EReal.coe_ennreal_mul, mul_comm, EReal.coe_ennreal_ofReal, max_eq_left hp_pos.le,
        EReal.coe_toENNReal hnn]
  · have hnot_ac : ¬ hq.toPMF.toMeasure ≪ hp.toPMF.toMeasure := fun h ↦
      hac ((toPMF_toMeasure_ac_iff hq hp).mp h)
    rw [discreteFDiv_of_not_ac _ hac, InformationTheory.fDiv_of_not_ac f hnot_ac,
      EReal.coe_ennreal_top]

/-- Equivalence between `q ∈ fDivProbBall p (fDivExtension f) δ` and
`InformationTheory.fDiv f hq.toPMF.toMeasure hp.toPMF.toMeasure ≤ ENNReal.ofReal δ` for `0 ≤ δ`. -/
theorem mem_fDivProbBall_fDivExtension_iff {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    q ∈ fDivProbBall p (fDivExtension f) δ ↔
      InformationTheory.fDiv f hq.toPMF.toMeasure hp.toPMF.toMeasure ≤ ENNReal.ofReal δ := by
  rw [mem_fDivProbBall_iff, discreteFDiv_fDivExtension_eq hq hp hf hf1]
  have hδ_eq : (δ : EReal) = ((ENNReal.ofReal δ : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hδ]
  rw [hδ_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine ⟨fun ⟨_, _, hle⟩ ↦ hle, fun hle ↦ ⟨hq, ?_, hle⟩⟩
  by_contra hnot
  have hnot_ac : ¬ hq.toPMF.toMeasure ≪ hp.toPMF.toMeasure := fun h ↦
    hnot ((toPMF_toMeasure_ac_iff hq hp).mp h)
  rw [InformationTheory.fDiv_of_not_ac f hnot_ac] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

end MeasureBridge

/-! ### Finite-state strong duality via Fenchel--Moreau biconjugation and dual attainment -/

section StrongDuality

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private lemma φ_fin_sum_eq {p q : Ω → ℝ} {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    (hp : IsProbDist p) {δ : ℝ} (hac : ∀ ω, p ω = 0 → q ω = 0)
    (hdiv : discreteFDiv φ q p ≤ (δ : EReal)) :
    (∀ ω, p ω ≠ 0 → φ (q ω / p ω) ≠ ⊤) ∧
      ∑ ω, p ω * (φ (q ω / p ω)).toReal ≤ δ := by
  classical
  rw [discreteFDiv_of_ac φ hac] at hdiv
  have hterm_top (ω : Ω) (hp0 : p ω ≠ 0) : φ (q ω / p ω) ≠ ⊤ := by
    intro htop
    have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
    have hsum_top : (∑ ω', if p ω' = 0 then (0 : EReal)
        else (p ω' : EReal) * φ (q ω' / p ω')) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω), ite_eq_right hp0, htop,
        EReal.coe_mul_top_of_pos hp_pos, EReal.top_add_of_ne_bot]
      refine finset_sum_ne_bot _ fun ω' _ ↦ ?_
      by_cases h0 : p ω' = 0
      · simp [h0]
      · simp only [ite_eq_right h0]; exact coe_mul_ne_bot' (hp.nonneg ω') (hbot _)
    exact EReal.coe_ne_top δ (top_le_iff.mp (hsum_top ▸ hdiv))
  refine ⟨hterm_top, ?_⟩
  have hsum_eq : (∑ ω, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) =
      ((∑ ω, p ω * (φ (q ω / p ω)).toReal : ℝ) : EReal) := by
    rw [coe_real_finset_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · simp only [ite_eq_right hp0, EReal.coe_mul, EReal.coe_toReal (hterm_top ω hp0) (hbot _)]
  rw [hsum_eq, EReal.coe_le_coe_iff] at hdiv
  exact hdiv

/-- **Discrete weak duality**: for every `q ∈ fDivProbBall p φ δ`,
`∑ ω, q ω * X ω ≤ fDivRisk hp.toPMF.toMeasure φ δ X`. -/
theorem sum_mul_le_fDivRisk_toMeasure {p : Ω → ℝ} (hp : IsProbDist p)
    {φ : ℝ → EReal} (h1 : φ 1 = 0) (hbot : ∀ z, φ z ≠ ⊥) {δ : ℝ}
    {q : Ω → ℝ} (hq : q ∈ fDivProbBall p φ δ) (X : Ω → ℝ) :
    ((∑ ω, q ω * X ω : ℝ) : EReal) ≤ fDivRisk hp.toPMF.toMeasure φ δ X := by
  obtain ⟨hq_dist, hac, hdiv⟩ := hq
  obtain ⟨hφ_top, hφ_le⟩ := φ_fin_sum_eq hbot hp hac hdiv
  set Z : Ω → ℝ := fun ω ↦ if p ω = 0 then 1 else q ω / p ω
  have hZ_one : ∫ ω, Z ω ∂hp.toPMF.toMeasure = 1 := by
    rw [integral_toPMF_toMeasure hp]
    calc ∑ ω, p ω * Z ω
        = ∑ ω, q ω := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hp0 : p ω = 0
          · simp [Z, hp0, hac ω hp0]
          · simp [Z, hp0, mul_div_cancel₀ _ hp0]
      _ = 1 := hq_dist.sum_eq_one
  have hφZ_top : ∀ᵐ ω ∂hp.toPMF.toMeasure, φ (Z ω) ≠ ⊤ := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hp0 : p ω = 0
    · simp [Z, hp0, h1]
    · simp only [Z, ite_eq_right hp0]; exact hφ_top ω hp0
  have hφZ_le : ∫ ω, (φ (Z ω)).toReal ∂hp.toPMF.toMeasure ≤ δ := by
    rw [integral_toPMF_toMeasure hp]
    have heq : (∑ ω, p ω * (φ (Z ω)).toReal) = ∑ ω, p ω * (φ (q ω / p ω)).toReal := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hp0 : p ω = 0
      · simp [hp0]
      · simp [Z, hp0]
    rw [heq]; exact hφ_le
  have hXZ : ∫ ω, X ω * Z ω ∂hp.toPMF.toMeasure = ∑ ω, q ω * X ω := by
    rw [integral_toPMF_toMeasure hp]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hp0 : p ω = 0
    · simp [Z, hp0, hac ω hp0]
    · simp only [Z, ite_eq_right hp0]; field_simp [hp0]
  rw [← hXZ]
  exact integral_mul_le_fDivRisk h1 hbot δ Integrable.of_finite Integrable.of_finite
    Integrable.of_finite hZ_one hφZ_top Integrable.of_finite hφZ_le

private lemma fDivRisk_toMeasure_lt_top {p : Ω → ℝ} (hp : IsProbDist p) {φ : ℝ → EReal}
    (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (δ : ℝ) (Y : Ω → ℝ) :
    fDivRisk hp.toPMF.toMeasure φ δ Y < ⊤ := by
  obtain ⟨y₀, hy₀⟩ := exists_divConjugate_ne_top hconv hlsc hbot h1
  refine fDivRisk_lt_top_of_bddAbove hneg h1 hy₀ δ Integrable.of_finite
    (M := ∑ ω : Ω, |Y ω|) (ae_of_all _ fun ω ↦ (le_abs_self (Y ω)).trans ?_)
  exact Finset.single_le_sum (fun ω' _ ↦ abs_nonneg (Y ω')) (Finset.mem_univ ω)

private lemma mem_fDivProbBall_of_forall_le_fDivRisk {p : Ω → ℝ} (hp : IsProbDist p)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) {q : Ω → ℝ}
    (hle : ∀ Y : Ω → ℝ, ((∑ ω, q ω * Y ω : ℝ) : EReal) ≤ fDivRisk hp.toPMF.toMeasure φ δ Y) :
    q ∈ fDivProbBall p φ δ := by
  classical
  set P := hp.toPMF.toMeasure
  have hzero : fDivRisk P φ δ 0 = 0 := fDivRisk_zero hconv hlsc hbot h1 hδ
  have hq_nn (ω₀ : Ω) : 0 ≤ q ω₀ := by
    set Y : Ω → ℝ := Pi.single ω₀ (-1 : ℝ)
    have hY_le : Y ≤ 0 := fun ω ↦ by
      by_cases hω : ω = ω₀
      · subst hω; simp [Y]
      · simp [Y, hω]
    have h1' := (hle Y).trans
      ((fDivRisk_mono hneg h1 δ Integrable.of_finite Integrable.of_finite hY_le).trans_eq hzero)
    have hsum : ∑ ω, q ω * Y ω = -q ω₀ := by
      simp [Y, Pi.single_apply]
    rw [hsum, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1'
    linarith
  have hq_sum : ∑ ω, q ω = 1 := by
    have h_up := (hle (fun _ ↦ 1)).trans_eq (fDivRisk_const hconv hlsc hbot h1 hδ 1)
    have h_dn := (hle (fun _ ↦ -1)).trans_eq (fDivRisk_const hconv hlsc hbot h1 hδ (-1))
    simp only [mul_one, mul_neg, Finset.sum_neg_distrib, EReal.coe_le_coe_iff] at h_up h_dn
    linarith
  have hq_prob : IsProbDist q := isProbDist_iff.mpr ⟨hq_nn, hq_sum⟩
  have hac : ∀ ω, p ω = 0 → q ω = 0 := by
    intro ω₀ hp0
    have hP0 : P {ω₀} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω₀), hp.toPMF_apply, hp0,
        ENNReal.ofReal_zero]
    set Y : Ω → ℝ := Pi.single ω₀ (1 : ℝ)
    have hY_ae : Y =ᵐ[P] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hP0
      by_contra hne
      exact hω (Pi.single_eq_of_ne hne 1)
    have h1' := (hle Y).trans_eq ((fDivRisk_congr_ae φ δ hY_ae).trans hzero)
    have hsum : ∑ ω, q ω * Y ω = q ω₀ := by simp [Y, Pi.single_apply]
    rw [hsum, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1'
    exact le_antisymm h1' (hq_nn ω₀)
  refine ⟨hq_prob, hac, ?_⟩
  rw [discreteFDiv_of_ac φ hac]
  obtain ⟨y₀, hy₀⟩ := exists_divConjugate_ne_top hconv hlsc hbot h1
  have hbot₀ : divConjugate φ y₀ ≠ ⊥ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) y₀
  set r₀ := (divConjugate φ y₀).toReal
  have hr₀ : divConjugate φ y₀ = (r₀ : EReal) := (EReal.coe_toReal hy₀ hbot₀).symm
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, (LinearMap.mul ℝ ℝ) x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by
      have hmul : ℓ x = x * ℓ 1 := by simpa only [smul_eq_mul, mul_one] using ℓ.map_smul x (1 : ℝ)
      exact hmul.symm⟩
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hconv hlsc hbot
  -- Every finite tuple of real minorant points `y : Ω → ℝ` with `divConjugate φ (y ω) ≠ ⊤` bounds
  -- the sum by `δ`.
  have htuple (y : Ω → ℝ) (hy_top : ∀ ω, p ω ≠ 0 → divConjugate φ (y ω) ≠ ⊤) :
      ∑ ω, (if p ω = 0 then (0 : ℝ)
        else p ω * ((q ω / p ω) * y ω - (divConjugate φ (y ω)).toReal)) ≤ δ := by
    set Y : Ω → ℝ := fun ω ↦ if p ω = 0 then y₀ else y ω
    have hY_top : ∀ ω, divConjugate φ (Y ω) ≠ ⊤ := fun ω ↦ by
      by_cases hp0 : p ω = 0
      · simp [Y, hp0, hy₀]
      · simp [Y, hp0, hy_top ω hp0]
    have hobj := fDivRiskObj_eq_mul_add_integral (P := P) h1 δ Integrable.of_finite zero_lt_one 0
      (ae_of_all _ fun ω ↦ by simpa using hY_top ω) Integrable.of_finite
    have hle_obj := (hle Y).trans ((fDivRisk_le_obj P φ δ Y zero_lt_one 0).trans_eq hobj)
    rw [EReal.coe_le_coe_iff] at hle_obj
    simp only [div_one, sub_zero, one_mul, add_zero, P, integral_toPMF_toMeasure hp] at hle_obj
    have hdiff : (∑ ω, (if p ω = 0 then (0 : ℝ)
        else p ω * ((q ω / p ω) * y ω - (divConjugate φ (y ω)).toReal))) =
        (∑ ω, q ω * Y ω) - ∑ ω, p ω * (divConjugate φ (Y ω)).toReal := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hp0 : p ω = 0
      · simp [hp0, hac ω hp0]
      · simp only [hp0, ↓reduceIte, Y]
        field_simp [hp0]
    linarith
  have hpoint (ω : Ω) (hp0 : p ω ≠ 0) (c : ℝ) (hc : (c : EReal) < φ (q ω / p ω)) :
      ∃ yω : ℝ, divConjugate φ yω ≠ ⊤ ∧
        c < (q ω / p ω) * yω - (divConjugate φ yω).toReal := by
    have hsup : (c : EReal) < ⨆ yω : ℝ, (((LinearMap.mul ℝ ℝ).flip yω (q ω / p ω) : ℝ) : EReal) -
        divConjugate φ yω := by
      rw [← TauCeti.fenchelConjugate_apply, divConjugate_def, hbiconj]
      exact hc
    obtain ⟨yω, hyω⟩ := lt_iSup_iff.mp hsup
    simp only [LinearMap.flip_apply, LinearMap.mul_apply'] at hyω
    have hyω_top : divConjugate φ yω ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.sub_top] at hyω; exact not_lt_of_ge bot_le hyω
    have hyω_bot : divConjugate φ yω ≠ ⊥ := divConjugate_ne_bot (by simp [h1] : φ 1 ≠ ⊤) yω
    rw [← EReal.coe_toReal hyω_top hyω_bot, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hyω
    exact ⟨yω, hyω_top, hyω⟩
  by_cases hex_top : ∃ ω, p ω ≠ 0 ∧ φ (q ω / p ω) = ⊤
  · obtain ⟨ω₁, hp₁, htop₁⟩ := hex_top
    have hp₁_pos : 0 < p ω₁ := lt_of_le_of_ne (hp.nonneg ω₁) (Ne.symm hp₁)
    set rest := ∑ ω ∈ Finset.univ.erase ω₁,
      if p ω = 0 then (0 : ℝ) else p ω * ((q ω / p ω) * y₀ - r₀)
    set c := (δ + 1 - rest) / p ω₁
    obtain ⟨y₁, hy₁_top, hy₁_gt⟩ := hpoint ω₁ hp₁ c (htop₁ ▸ EReal.coe_lt_top c)
    set y : Ω → ℝ := fun ω ↦ if ω = ω₁ then y₁ else y₀
    have hy_top : ∀ ω, p ω ≠ 0 → divConjugate φ (y ω) ≠ ⊤ := fun ω _ ↦ by
      by_cases hω : ω = ω₁ <;> simp [y, hω, hy₁_top, hy₀]
    have hle_δ := htuple y hy_top
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₁)] at hle_δ
    have herase : (∑ ω ∈ Finset.univ.erase ω₁,
        if p ω = 0 then (0 : ℝ)
        else p ω * ((q ω / p ω) * y ω - (divConjugate φ (y ω)).toReal)) = rest := by
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hne : ω ≠ ω₁ := Finset.ne_of_mem_erase hω
      simp [y, hne, r₀]
    have hhead : (if p ω₁ = 0 then (0 : ℝ)
        else p ω₁ * ((q ω₁ / p ω₁) * y ω₁ - (divConjugate φ (y ω₁)).toReal)) =
        p ω₁ * ((q ω₁ / p ω₁) * y₁ - (divConjugate φ y₁).toReal) := by
      simp [hp₁, y]
    rw [herase, hhead] at hle_δ
    have hgt₁ : δ + 1 - rest < p ω₁ * ((q ω₁ / p ω₁) * y₁ - (divConjugate φ y₁).toReal) := by
      have hm := mul_lt_mul_of_pos_left hy₁_gt hp₁_pos
      rwa [show p ω₁ * c = δ + 1 - rest by dsimp [c]; field_simp [hp₁]] at hm
    linarith
  · push Not at hex_top
    have hsum_real : (∑ ω, if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω)) =
        ((∑ ω, if p ω = 0 then (0 : ℝ) else p ω * (φ (q ω / p ω)).toReal : ℝ) : EReal) := by
      rw [coe_real_finset_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hp0 : p ω = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte, EReal.coe_mul, EReal.coe_toReal (hex_top ω hp0) (hbot _)]
    rw [hsum_real]
    refine EReal.coe_le_coe_iff.mpr ?_
    by_contra hnot
    push Not at hnot
    set ε := (∑ ω, if p ω = 0 then (0 : ℝ) else p ω * (φ (q ω / p ω)).toReal) - δ
    have hε : 0 < ε := sub_pos.mpr hnot
    set N : ℝ := max (Fintype.card Ω : ℝ) 1
    have hN_pos : 0 < N := by positivity
    have hex_coord (ω : Ω) : ∃ yω : ℝ, (p ω ≠ 0 → divConjugate φ yω ≠ ⊤) ∧
        (if p ω = 0 then (0 : ℝ) else p ω * (φ (q ω / p ω)).toReal) - ε / (2 * N) ≤
          (if p ω = 0 then (0 : ℝ)
            else p ω * ((q ω / p ω) * yω - (divConjugate φ yω).toReal)) := by
      by_cases hp0 : p ω = 0
      · refine ⟨y₀, fun h ↦ absurd hp0 h, ?_⟩
        simp only [hp0, ↓reduceIte]
        linarith [div_pos hε (by positivity : 0 < 2 * N)]
      · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
        set c := (φ (q ω / p ω)).toReal - ε / (2 * N * p ω)
        have hc_lt : (c : EReal) < φ (q ω / p ω) := by
          rw [← EReal.coe_toReal (hex_top ω hp0) (hbot _), EReal.coe_lt_coe_iff]
          dsimp [c]; linarith [div_pos hε (by positivity : 0 < 2 * N * p ω)]
        obtain ⟨yω, hyω_top, hyω_gt⟩ := hpoint ω hp0 c hc_lt
        refine ⟨yω, fun _ ↦ hyω_top, ?_⟩
        simp only [hp0, ↓reduceIte]
        have hm := (mul_lt_mul_of_pos_left hyω_gt hp_pos).le
        have hpc : p ω * c = p ω * (φ (q ω / p ω)).toReal - ε / (2 * N) := by
          dsimp [c]; field_simp [hp0, hN_pos.ne']
        linarith
    choose y hy_top hy_ge using hex_coord
    have hle_δ := htuple y hy_top
    have hsum_ge := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ hy_ge ω
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_ge
    have hcard_le : (Fintype.card Ω : ℝ) * (ε / (2 * N)) ≤ ε / 2 := by
      have hcN : (Fintype.card Ω : ℝ) ≤ N := le_max_left _ _
      calc (Fintype.card Ω : ℝ) * (ε / (2 * N))
          ≤ N * (ε / (2 * N)) := mul_le_mul_of_nonneg_right hcN (by positivity)
        _ = ε / 2 := by field_simp [hN_pos.ne']
    dsimp [ε] at hsum_ge
    linarith

/-- **Finite-State Strong Duality for `f`-Divergence Induced Risk Measures**: on any finite state
space `Ω` with probability distribution `p : Ω → ℝ`, proper lower semicontinuous convex generator
`φ : ℝ → EReal` with `∀ z < 0, φ z = ⊤` and `φ 1 = 0`, and radius `δ ≥ 0`,
`fDivRisk hp.toPMF.toMeasure φ δ X` equals the `EReal` supremum of `∑ ω, q ω * X ω` over
`q ∈ fDivProbBall p φ δ`. -/
theorem fDivRisk_toMeasure_eq_iSup {p : Ω → ℝ} (hp : IsProbDist p)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (X : Ω → ℝ) :
    fDivRisk hp.toPMF.toMeasure φ δ X =
      ⨆ q ∈ fDivProbBall p φ δ, ((∑ ω, q ω * X ω : ℝ) : EReal) := by
  classical
  refine le_antisymm ?_ (iSup₂_le fun q hq ↦ sum_mul_le_fDivRisk_toMeasure hp h1 hbot hq X)
  set P := hp.toPMF.toMeasure
  set e := EuclideanSpace.equiv Ω ℝ
  set r : EuclideanSpace ℝ Ω → ℝ := fun Y ↦ (fDivRisk P φ δ (e Y)).toReal
  have hr_eq (Y : EuclideanSpace ℝ Ω) : (r Y : EReal) = fDivRisk P φ δ (e Y) :=
    coe_toReal_fDivRisk hδ (e Y) (fDivRisk_toMeasure_lt_top hp hconv hlsc hbot hneg h1 δ (e Y))
  have hr_posHom {c : ℝ} (hc : 0 ≤ c) (Y : EuclideanSpace ℝ Ω) : r (c • Y) = c * r Y := by
    have heq : e (c • Y) = fun ω ↦ c * (e Y) ω := rfl
    have h := fDivRisk_const_mul_of_nonneg (P := P) hconv hlsc hbot h1 hδ
      (Integrable.of_finite (f := e Y)) hc
    rw [← heq, ← hr_eq (c • Y), ← hr_eq Y, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at h
    exact h
  have hr_add (Y₁ Y₂ : EuclideanSpace ℝ Ω) : r (Y₁ + Y₂) ≤ r Y₁ + r Y₂ := by
    have heq : e (Y₁ + Y₂) = e Y₁ + e Y₂ := rfl
    have h := fDivRisk_add_le (P := P) h1 hδ
      (Integrable.of_finite (f := e Y₁)) (Integrable.of_finite (f := e Y₂))
    rw [← heq, ← hr_eq (Y₁ + Y₂), ← hr_eq Y₁, ← hr_eq Y₂, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
    exact h
  have hr_cvx : ConvexOn ℝ Set.univ r := by
    refine ⟨convex_univ, fun Y₁ _ Y₂ _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    exact (hr_add (a • Y₁) (b • Y₂)).trans_eq (by rw [hr_posHom ha, hr_posHom hb])
  have hr_cont : Continuous r :=
    continuousOn_univ.mp (hr_cvx.continuousOn isOpen_univ)
  have hΦ_conv : Convex ℝ {z : EuclideanSpace ℝ Ω × ℝ | (r z.1 : EReal) ≤ (z.2 : EReal)} := by
    intro ⟨Y₁, s₁⟩ h₁ ⟨Y₂, s₂⟩ h₂ a b ha hb hab
    change (r (a • Y₁ + b • Y₂) : EReal) ≤ ((a * s₁ + b * s₂ : ℝ) : EReal)
    change (r Y₁ : EReal) ≤ (s₁ : EReal) at h₁
    change (r Y₂ : EReal) ≤ (s₂ : EReal) at h₂
    rw [EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    exact (hr_cvx.2 trivial trivial ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
  have hΦ_lsc : LowerSemicontinuous (fun Y : EuclideanSpace ℝ Ω ↦ (r Y : EReal)) :=
    (continuous_coe_real_ereal.comp hr_cont).lowerSemicontinuous
  have hfm := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hΦ_conv hΦ_lsc (fun Y ↦ EReal.coe_ne_bot (r Y))) (e.symm X)
  have hrX : (r (e.symm X) : EReal) = fDivRisk P φ δ X := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hr_eq (e.symm X)
  rw [← hrX, ← hfm, TauCeti.fenchelConjugate_apply]
  refine iSup_le fun qE ↦ ?_
  set q : Ω → ℝ := e qE
  by_cases hle : ∀ Y : Ω → ℝ, ((∑ ω, q ω * Y ω : ℝ) : EReal) ≤ fDivRisk P φ δ Y
  · have hq_mem : q ∈ fDivProbBall p φ δ :=
      mem_fDivProbBall_of_forall_le_fDivRisk hp hconv hlsc hbot hneg h1 hδ hle
    have h0_le : (0 : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ Ω))
          (fun Y ↦ (r Y : EReal)) qE := by
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ Ω))
        (fun Y ↦ (r Y : EReal)) 0 qE
      have hr0 : r 0 = 0 := by simpa using hr_posHom le_rfl 0
      simpa [hr0] using hsub
    have hinner : ((innerₗ (EuclideanSpace ℝ Ω) qE (e.symm X) : ℝ) : EReal) =
        ((∑ ω, q ω * X ω : ℝ) : EReal) := by
      congr 1
      rw [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      change X ω * q ω = q ω * X ω
      exact mul_comm _ _
    calc ((innerₗ (EuclideanSpace ℝ Ω) qE (e.symm X) : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ Ω)) (fun Y ↦ (r Y : EReal)) qE
        ≤ ((innerₗ (EuclideanSpace ℝ Ω) qE (e.symm X) : ℝ) : EReal) - 0 :=
          EReal.sub_le_sub le_rfl h0_le
      _ = ((∑ ω, q ω * X ω : ℝ) : EReal) := by rw [sub_zero, hinner]
      _ ≤ ⨆ q' ∈ fDivProbBall p φ δ, ((∑ ω, q' ω * X ω : ℝ) : EReal) :=
          le_iSup₂_of_le q hq_mem le_rfl
  · push Not at hle
    obtain ⟨Y₀, hgt⟩ := hle
    have hconj_top : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ Ω))
        (fun Y ↦ (r Y : EReal)) qE = ⊤ := by
      rw [EReal.eq_top_iff_forall_lt]
      intro M
      have hrY₀ : (r (e.symm Y₀) : EReal) = fDivRisk P φ δ Y₀ := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using hr_eq (e.symm Y₀)
      rw [← hrY₀, EReal.coe_lt_coe_iff] at hgt
      set Δ := (∑ ω, q ω * Y₀ ω) - r (e.symm Y₀)
      have hΔ : 0 < Δ := sub_pos.mpr hgt
      set c : ℝ := max ((|M| + 1) / Δ) 1
      have hc_pos : 0 < c := by positivity
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ Ω))
        (fun Y ↦ (r Y : EReal)) (c • e.symm Y₀) qE
      have hinner_c : innerₗ (EuclideanSpace ℝ Ω) (c • e.symm Y₀) qE - r (c • e.symm Y₀) =
          c * Δ := by
        rw [hr_posHom hc_pos.le, innerₗ_apply_apply, real_inner_smul_left,
          EuclideanSpace.inner_eq_star_dotProduct]
        have hdot : qE.ofLp ⬝ᵥ star (e.symm Y₀).ofLp = ∑ ω, q ω * Y₀ ω := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rfl
        rw [hdot]
        dsimp [Δ]; ring
      have hMc : M < c * Δ := by
        have hc_ge : (|M| + 1) / Δ ≤ c := le_max_left _ _
        have hm := mul_le_mul_of_nonneg_right hc_ge hΔ.le
        rw [div_mul_cancel₀ _ hΔ.ne'] at hm
        linarith [le_abs_self M]
      exact (EReal.coe_lt_coe_iff.mpr hMc).trans_le
        (by simpa only [← EReal.coe_sub, hinner_c] using hsub)
    rw [hconj_top, EReal.sub_top]
    exact bot_le

/-- **Real `Optimization.supEnvelope` Dual Representation**: on a finite probability space, the
real value `(fDivRisk hp.toPMF.toMeasure φ δ X).toReal` equals
`Optimization.supEnvelope (fDivProbBall p φ δ) (fun q _ ↦ ∑ ω, q ω * X ω) ()`. -/
theorem fDivRisk_toMeasure_eq_supEnvelope {p : Ω → ℝ} (hp : IsProbDist p)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (X : Ω → ℝ) :
    (fDivRisk hp.toPMF.toMeasure φ δ X).toReal =
      supEnvelope (fDivProbBall p φ δ) (fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) () := by
  have hne := nonempty_fDivProbBall hp h1 hδ
  have hcomp := isCompact_fDivProbBall hp hlsc hbot δ
  have hcont : ContinuousOn (fun q : Ω → ℝ ↦ ∑ ω, q ω * X ω) (fDivProbBall p φ δ) :=
    (by fun_prop : Continuous (fun q : Ω → ℝ ↦ ∑ ω, q ω * X ω)).continuousOn
  obtain ⟨qStar, hqStar, hmax_eq⟩ := exists_mem_supEnvelope_eq hne hcomp
    (Φ := fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) (x := ()) hcont
  have heq := fDivRisk_toMeasure_eq_iSup hp hconv hlsc hbot hneg h1 hδ X
  have hiSup_eq : (⨆ q ∈ fDivProbBall p φ δ, ((∑ ω, q ω * X ω : ℝ) : EReal)) =
      ((supEnvelope (fDivProbBall p φ δ) (fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) () : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun q hq ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · exact le_supEnvelope hcomp (Φ := fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) (x := ()) hcont hq
    · rw [← hmax_eq]
      exact le_iSup₂_of_le qStar hqStar le_rfl
  rw [heq, hiSup_eq, EReal.toReal_coe]

/-- **Dual Attainment Theorem**: there exists an optimal perturbed distribution
`qStar ∈ fDivProbBall p φ δ` maximizing `q ↦ ∑ ω, q ω * X ω` on `fDivProbBall p φ δ` and attaining
`fDivRisk hp.toPMF.toMeasure φ δ X`. -/
theorem exists_isMaxOn_fDivProbBall {p : Ω → ℝ} (hp : IsProbDist p)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (X : Ω → ℝ) :
    ∃ qStar ∈ fDivProbBall p φ δ,
      IsMaxOn (fun q : Ω → ℝ ↦ ∑ ω, q ω * X ω) (fDivProbBall p φ δ) qStar ∧
        fDivRisk hp.toPMF.toMeasure φ δ X = ((∑ ω, qStar ω * X ω : ℝ) : EReal) ∧
        (fDivRisk hp.toPMF.toMeasure φ δ X).toReal = ∑ ω, qStar ω * X ω := by
  have hne := nonempty_fDivProbBall hp h1 hδ
  have hcomp := isCompact_fDivProbBall hp hlsc hbot δ
  have hcont : ContinuousOn (fun q : Ω → ℝ ↦ ∑ ω, q ω * X ω) (fDivProbBall p φ δ) :=
    (by fun_prop : Continuous (fun q : Ω → ℝ ↦ ∑ ω, q ω * X ω)).continuousOn
  obtain ⟨qStar, hqStar, hmax_eq⟩ := exists_mem_supEnvelope_eq hne hcomp
    (Φ := fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) (x := ()) hcont
  have hact : qStar ∈ activeSupSet (fDivProbBall p φ δ)
      (fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) () :=
    mem_activeSupSet_iff.mpr ⟨hqStar, hmax_eq⟩
  have hisMax : IsMaxOn (fun q : Ω → ℝ ↦ ∑ ω, q ω * X ω) (fDivProbBall p φ δ) qStar :=
    ((mem_activeSupSet_iff_isMaxOn hne hcomp hcont).mp hact).2
  have htoReal : (fDivRisk hp.toPMF.toMeasure φ δ X).toReal = ∑ ω, qStar ω * X ω := by
    rw [fDivRisk_toMeasure_eq_supEnvelope hp hconv hlsc hbot hneg h1 hδ X, ← hmax_eq]
  have hereal : fDivRisk hp.toPMF.toMeasure φ δ X = ((∑ ω, qStar ω * X ω : ℝ) : EReal) := by
    rw [← coe_toReal_fDivRisk hδ X
      (fDivRisk_toMeasure_lt_top hp hconv hlsc hbot hneg h1 δ X), htoReal]
  exact ⟨qStar, hqStar, hisMax, hereal, htoReal⟩

end StrongDuality

/-! ### Zero-radius collapse, empirical uniform distributions, and sandwich bounds -/

section EmpiricalUniform

/-- Strict convexity condition `∀ z, φ z = 0 → z = 1` collapses `fDivProbBall p φ 0` to `{p}`. -/
theorem fDivProbBall_zero_eq_singleton {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {φ : ℝ → EReal} (h1 : φ 1 = 0) (hbot : ∀ z, φ z ≠ ⊥)
    (hpos : ∀ z : ℝ, 0 ≤ z → z ≠ 1 → 0 < φ z) :
    fDivProbBall p φ 0 = {p} := by
  ext q
  simp only [Set.mem_singleton_iff]
  refine ⟨fun ⟨hq, hac, hdiv⟩ ↦ ?_, fun hqp ↦ hqp ▸ mem_fDivProbBall_self hp h1 le_rfl⟩
  obtain ⟨hφ_top, hφ_le⟩ := φ_fin_sum_eq hbot hp hac hdiv
  have hterm_nn (ω : Ω) : 0 ≤ p ω * (φ (q ω / p ω)).toReal := by
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      have hq_nn : 0 ≤ q ω / p ω := div_nonneg (hq.nonneg ω) hp_pos.le
      have hφ_nn : (0 : EReal) ≤ φ (q ω / p ω) := by
        by_cases h1eq : q ω / p ω = 1
        · simp [h1eq, h1]
        · exact (hpos _ hq_nn h1eq).le
      rw [← EReal.coe_toReal (hφ_top ω hp0) (hbot _), EReal.coe_nonneg] at hφ_nn
      exact mul_nonneg hp_pos.le hφ_nn
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hterm_nn ω).mp
    (le_antisymm hφ_le (Finset.sum_nonneg fun ω _ ↦ hterm_nn ω))
  ext ω
  by_cases hp0 : p ω = 0
  · rw [hp0, hac ω hp0]
  · have hω0 := hall_zero ω (Finset.mem_univ ω)
    have htr0 : (φ (q ω / p ω)).toReal = 0 := (mul_eq_zero.mp hω0).resolve_left hp0
    have hφ0 : φ (q ω / p ω) = 0 := by
      have hc := (EReal.coe_toReal (hφ_top ω hp0) (hbot _)).symm
      rwa [htr0, EReal.coe_zero] at hc
    by_contra hne
    have hdiv_ne : q ω / p ω ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hp0).mp h)
    have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
    exact (hpos _ (div_nonneg (hq.nonneg ω) hp_pos.le) hdiv_ne).ne' hφ0

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Under `∀ z ≥ 0, z ≠ 1 → 0 < φ z`, `fDivRisk` at radius `δ = 0` collapses to the nominal
expectation `∑ ω, p ω * X ω`. -/
theorem fDivRisk_toMeasure_zero_radius {p : Ω → ℝ} (hp : IsProbDist p)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hpos : ∀ z : ℝ, 0 ≤ z → z ≠ 1 → 0 < φ z) (X : Ω → ℝ) :
    fDivRisk hp.toPMF.toMeasure φ 0 X = ((∑ ω, p ω * X ω : ℝ) : EReal) := by
  rw [fDivRisk_toMeasure_eq_iSup hp hconv hlsc hbot hneg h1 le_rfl X,
    fDivProbBall_zero_eq_singleton hp h1 hbot hpos]
  simp

/-- Worst-case upper bound: on a nonempty finite state space, `(fDivRisk ... X).toReal` never
exceeds the maximum state loss `Finset.univ.sup' Finset.univ_nonempty X`. -/
theorem fDivRisk_toMeasure_le_sup {p : Ω → ℝ} [Nonempty Ω] (hp : IsProbDist p)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (X : Ω → ℝ) :
    (fDivRisk hp.toPMF.toMeasure φ δ X).toReal ≤ Finset.univ.sup' Finset.univ_nonempty X := by
  obtain ⟨qStar, hqStar, _, _, htoReal⟩ :=
    exists_isMaxOn_fDivProbBall hp hconv hlsc hbot hneg h1 hδ X
  rw [htoReal]
  set M := Finset.univ.sup' Finset.univ_nonempty X
  calc ∑ ω, qStar ω * X ω
      ≤ ∑ ω, qStar ω * M := Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' X (Finset.mem_univ ω)) (hqStar.1.nonneg ω)
    _ = (∑ ω, qStar ω) * M := (Finset.sum_mul _ _ M).symm
    _ = M := by rw [hqStar.1.sum_eq_one, one_mul]

/-- Empirical mean-to-maximum sandwich bound for `fDivRisk` under the uniform empirical
distribution `uniformDist Ω`:
`(∑ ω, X ω) / |Ω| ≤ (fDivRisk ... X).toReal ≤ max_ω X ω`. -/
theorem sum_div_le_fDivRisk_uniform [Nonempty Ω]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (X : Ω → ℝ) :
    (∑ ω, X ω) / (Fintype.card Ω : ℝ) ≤
      (fDivRisk (isProbDist_uniformDist Ω).toPMF.toMeasure φ δ X).toReal ∧
    (fDivRisk (isProbDist_uniformDist Ω).toPMF.toMeasure φ δ X).toReal ≤
      Finset.univ.sup' Finset.univ_nonempty X := by
  set hp := isProbDist_uniformDist Ω
  refine ⟨?_, fDivRisk_toMeasure_le_sup hp hconv hlsc hbot hneg h1 hδ X⟩
  have hle := integral_le_fDivRisk hp.toPMF.toMeasure φ hδ (Integrable.of_finite (f := X))
  rw [← coe_toReal_fDivRisk hδ X
    (fDivRisk_toMeasure_lt_top hp hconv hlsc hbot hneg h1 δ X),
    integral_toPMF_toMeasure hp, EReal.coe_le_coe_iff] at hle
  refine (le_of_eq ?_).trans hle
  simp only [uniformDist_apply, ← Finset.mul_sum, div_eq_inv_mul]

end EmpiricalUniform

/-! ### Non-vacuity and strict-monotonicity witnesses on `Fin 2` -/

section Witnesses

private noncomputable def tvGenEReal (z : ℝ) : EReal :=
  if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)

private lemma tvGenEReal_props :
    Convex ℝ {r : ℝ × ℝ | tvGenEReal r.1 ≤ (r.2 : EReal)} ∧
      LowerSemicontinuous tvGenEReal ∧
      (∀ z, tvGenEReal z ≠ ⊥) ∧
      (∀ z < 0, tvGenEReal z = ⊤) ∧
      tvGenEReal 1 = 0 := by
  have hcvx_on : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ |z - 1| / 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have heq : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linarith
    rw [heq]
    calc |a * (x - 1) + b * (y - 1)| / 2
        ≤ (|a * (x - 1)| + |b * (y - 1)|) / 2 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ = a * (|x - 1| / 2) + b * (|y - 1| / 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  have hconv : Convex ℝ {r : ℝ × ℝ | tvGenEReal r.1 ≤ (r.2 : EReal)} := by
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
    change tvGenEReal (a * x₁ + b * x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
    change tvGenEReal x₁ ≤ (y₁ : EReal) at h₁
    change tvGenEReal x₂ ≤ (y₂ : EReal) at h₂
    have hx₁ : 0 ≤ x₁ := by
      by_contra hlt
      have hlt' : x₁ < 0 := not_le.mp hlt
      simp [tvGenEReal, hlt'] at h₁
    have hx₂ : 0 ≤ x₂ := by
      by_contra hlt
      have hlt' : x₂ < 0 := not_le.mp hlt
      simp [tvGenEReal, hlt'] at h₂
    have hx_comb : ¬ a * x₁ + b * x₂ < 0 := not_lt.mpr (by positivity)
    have hx₁' : ¬ x₁ < 0 := not_lt.mpr hx₁
    have hx₂' : ¬ x₂ < 0 := not_lt.mpr hx₂
    simp only [tvGenEReal, hx₁', hx₂', hx_comb, ↓reduceIte, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    exact (hcvx_on.2 hx₁ hx₂ ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
  have hlsc : LowerSemicontinuous tvGenEReal := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top => simp [Set.preimage]
    | bot =>
      have heq : tvGenEReal ⁻¹' Set.Iic ⊥ = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        by_cases hz : z < 0 <;> simp [tvGenEReal, hz]
      rw [heq]; exact isClosed_empty
    | coe r =>
      have heq : tvGenEReal ⁻¹' Set.Iic (r : EReal) =
          Set.Ici (0 : ℝ) ∩ {z : ℝ | |z - 1| / 2 ≤ r} := by
        ext z
        change tvGenEReal z ≤ (r : EReal) ↔ 0 ≤ z ∧ |z - 1| / 2 ≤ r
        by_cases hz : z < 0
        · simp [tvGenEReal, hz, not_le_of_gt hz]
        · simp [tvGenEReal, hz, not_lt.mp hz]
      rw [heq]
      exact isClosed_Ici.inter (isClosed_le (by fun_prop) continuous_const)
  refine ⟨hconv, hlsc, fun z ↦ ?_, fun z hz ↦ by simp [tvGenEReal, hz], by simp [tvGenEReal]⟩
  by_cases hz : z < 0 <;> simp [tvGenEReal, hz]

/-- **Concrete two-state evaluation witness**: on `Fin 2` with uniform distribution
`p = (1/2, 1/2)`, total-variation generator `φ(z) = |z - 1|/2` (`z ≥ 0`), radius `δ = 1/4`, and
loss `X = (0, 2)`, the risk value is `3/2` (strictly between the mean `1` and maximum `2`),
attained at `q* = (1/4, 3/4)`. -/
theorem fDivRisk_fin2_tv_witness :
    let hp := isProbDist_uniformDist (Fin 2)
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let X : Fin 2 → ℝ := ![0, 2]
    (fDivRisk hp.toPMF.toMeasure φ (1 / 4) X).toReal = 3 / 2 := by
  change (fDivRisk (isProbDist_uniformDist (Fin 2)).toPMF.toMeasure tvGenEReal
    (1 / 4) ![0, 2]).toReal = 3 / 2
  obtain ⟨hconv, hlsc, hbot, hneg, h1⟩ := tvGenEReal_props
  set hp := isProbDist_uniformDist (Fin 2)
  set X : Fin 2 → ℝ := ![0, 2]
  rw [fDivRisk_toMeasure_eq_supEnvelope hp hconv hlsc hbot hneg h1
    (by norm_num : (0 : ℝ) ≤ 1 / 4) X]
  have hcomp := isCompact_fDivProbBall hp hlsc hbot (1 / 4)
  have hne := nonempty_fDivProbBall hp h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hcont : ContinuousOn (fun q : Fin 2 → ℝ ↦ ∑ ω, q ω * X ω)
      (fDivProbBall (uniformDist (Fin 2)) tvGenEReal (1 / 4)) :=
    (by fun_prop : Continuous (fun q : Fin 2 → ℝ ↦ ∑ ω, q ω * X ω)).continuousOn
  refine le_antisymm ?_ ?_
  · rw [supEnvelope_le_iff hne hcomp (Φ := fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) (x := ()) hcont]
    intro q ⟨hq, hac, hdiv⟩
    obtain ⟨_, hsum⟩ := φ_fin_sum_eq hbot hp hac hdiv
    rw [Fin.sum_univ_two] at hsum ⊢
    have hq_sum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.sum_eq_one
    have hp_val : uniformDist (Fin 2) 0 = 1 / 2 ∧ uniformDist (Fin 2) 1 = 1 / 2 := by
      simp only [uniformDist_apply, Fintype.card_fin]; norm_num
    have hnn0 : ¬ q 0 / (1 / 2) < 0 := not_lt.mpr (div_nonneg (hq.nonneg 0) (by norm_num))
    have hnn1 : ¬ q 1 / (1 / 2) < 0 := not_lt.mpr (div_nonneg (hq.nonneg 1) (by norm_num))
    rw [hp_val.1, hp_val.2] at hsum
    simp only [tvGenEReal, hnn0, hnn1, ↓reduceIte, EReal.toReal_coe] at hsum
    have hdiv0 : q 0 / (1 / 2) - 1 = -(2 * q 1 - 1) := by linarith
    have hdiv1 : q 1 / (1 / 2) - 1 = 2 * q 1 - 1 := by ring
    rw [hdiv0, abs_neg, hdiv1] at hsum
    have h1_le : 2 * q 1 - 1 ≤ |2 * q 1 - 1| := le_abs_self _
    simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
    linarith
  · set qStar : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    have hqStar_prob : IsProbDist qStar := by
      rw [isProbDist_iff, Fin.sum_univ_two]
      refine ⟨fun i ↦ ?_, by simp [qStar]; norm_num⟩
      fin_cases i <;> simp only [qStar, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one] <;> positivity
    have hqStar_mem : qStar ∈ fDivProbBall (uniformDist (Fin 2)) tvGenEReal (1 / 4) := by
      refine ⟨hqStar_prob, fun ω hp0 ↦ by
        simp only [uniformDist_apply, Fintype.card_fin] at hp0; norm_num at hp0, ?_⟩
      rw [discreteFDiv_of_pos _ _ (fun ω ↦ by
        simp only [uniformDist_apply, Fintype.card_fin]; positivity), Fin.sum_univ_two]
      have hp_val :
          uniformDist (Fin 2) 0 = 1 / 2 ∧ uniformDist (Fin 2) 1 = 1 / 2 := by
        simp only [uniformDist_apply, Fintype.card_fin]; norm_num
      rw [hp_val.1, hp_val.2]
      simp only [qStar, Matrix.cons_val_zero, Matrix.cons_val_one, tvGenEReal]
      norm_num [← EReal.coe_mul, ← EReal.coe_add]
    have hval : ∑ ω : Fin 2, qStar ω * X ω = 3 / 2 := by
      rw [Fin.sum_univ_two]; simp [qStar, X]; norm_num
    rw [← hval]
    exact le_supEnvelope hcomp (Φ := fun q (_ : Unit) ↦ ∑ ω, q ω * X ω) (x := ()) hcont hqStar_mem

/-- **Strict confidence-radius separation witness**: on `Fin 2` with `X = (0, 2)`,
`1 = (fDivRisk ... 0 X).toReal < (fDivRisk ... (1/4) X).toReal = 3 / 2`. -/
theorem fDivRisk_fin2_strict_delta_witness :
    let hp := isProbDist_uniformDist (Fin 2)
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let X : Fin 2 → ℝ := ![0, 2]
    (fDivRisk hp.toPMF.toMeasure φ 0 X).toReal <
      (fDivRisk hp.toPMF.toMeasure φ (1 / 4) X).toReal := by
  change (fDivRisk (isProbDist_uniformDist (Fin 2)).toPMF.toMeasure tvGenEReal 0
      ![0, 2]).toReal <
    (fDivRisk (isProbDist_uniformDist (Fin 2)).toPMF.toMeasure tvGenEReal (1 / 4)
      ![0, 2]).toReal
  obtain ⟨hconv, hlsc, hbot, hneg, h1⟩ := tvGenEReal_props
  set hp := isProbDist_uniformDist (Fin 2)
  set X : Fin 2 → ℝ := ![0, 2]
  have hpos : ∀ z : ℝ, 0 ≤ z → z ≠ 1 → 0 < tvGenEReal z := fun z hz hne ↦ by
    have hz' : ¬ z < 0 := not_lt.mpr hz
    simp only [tvGenEReal, hz', ↓reduceIte, EReal.coe_pos]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have h0 : (fDivRisk hp.toPMF.toMeasure tvGenEReal 0 X).toReal = 1 := by
    rw [fDivRisk_toMeasure_zero_radius hp hconv hlsc hbot hneg h1 hpos X, EReal.toReal_coe,
      Fin.sum_univ_two]
    simp only [uniformDist_apply, Fintype.card_fin, X, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have h14 : (fDivRisk hp.toPMF.toMeasure tvGenEReal (1 / 4) X).toReal = 3 / 2 :=
    fDivRisk_fin2_tv_witness
  linarith

end Witnesses

end ProbabilityTheory
