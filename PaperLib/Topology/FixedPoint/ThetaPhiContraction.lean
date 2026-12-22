module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.MetricSpace.Sequences

/-!
# $\Theta$-$\Phi$ Auxiliary Functions and Zheng–Cai–Wang Fixed-Point Theorems

This module develops the Jleli–Samet and Zheng–Cai–Wang auxiliary function families on $(0, \infty)$
and $[1, \infty)$ under standard Lean axioms, together with the continuous boundary extension
`thetaZeroExt` to $[0, \infty)$, existential $\theta$-$\phi$ contractions, explicit Zheng–Cai–Wang
metric $(\theta, \varphi)$-contractions via the generalized displacement `zhengN`, fixed-point
uniqueness, global Picard convergence on nonempty complete metric spaces, the Banach contraction
bridge, and concrete models alongside separating counterexamples.

## Main definitions

- `PaperLib.FixedPoint.IsWeakThetaFunction`: nondecreasing auxiliary family $\Theta_{\mathrm{weak}}$
  on $(0, \infty)$ with $x_n \to 0 \iff \theta(x_n) \to 1$.
- `PaperLib.FixedPoint.IsThetaFunction`: strict auxiliary family $\Theta$ on $(0, \infty)$.
- `PaperLib.FixedPoint.thetaZeroExt`: zero-boundary extension $\theta_0$ of $\theta$ to
  $[0, \infty)$.
- `PaperLib.FixedPoint.IsPhiFunction`: Zheng–Cai–Wang comparison family $\Phi$ on $[1, \infty)$.
- `PaperLib.FixedPoint.IsThetaPhiContraction`: existential $\theta$-$\phi$ contraction predicate.
- `PaperLib.FixedPoint.zhengN`, `PaperLib.FixedPoint.IsMetricThetaPhiContraction`: generalized
  orbital displacement $N_T(a, b)$ and explicit metric $(\theta, \varphi)$-contractions.
- `PaperLib.FixedPoint.IsThetaPhiContraction.fixedPoint`,
  `PaperLib.FixedPoint.IsMetricThetaPhiContraction.fixedPoint`: distinguished unique fixed points.

## Main results

- `PaperLib.FixedPoint.IsThetaFunction.isWeakThetaFunction`,
  `PaperLib.FixedPoint.IsWeakThetaFunction.tendsto_nhdsWithin_zero`,
  `PaperLib.FixedPoint.isWeakThetaFunction_of_tendsto_nhdsWithin`,
  `PaperLib.FixedPoint.IsThetaFunction.strictMonoOn_thetaZeroExt`,
  `PaperLib.FixedPoint.IsWeakThetaFunction.continuousOn_thetaZeroExt`: boundary limit and
  extension regularity for $\Theta_{\mathrm{weak}}$ and $\Theta$.
- `PaperLib.FixedPoint.IsPhiFunction.apply_lt_self`, `PaperLib.FixedPoint.IsPhiFunction.map_one`,
  `PaperLib.FixedPoint.IsPhiFunction.apply_le_self`,
  `PaperLib.FixedPoint.IsPhiFunction.continuousAt_of_one_lt`: structural properties of $\Phi$.
- `PaperLib.FixedPoint.IsThetaPhiContraction.existsUnique_fixedPt`,
  `PaperLib.FixedPoint.IsThetaPhiContraction.tendsto_iterate`,
  `PaperLib.ContractingWith.isThetaPhiContraction`,
  `PaperLib.FixedPoint.IsThetaPhiContraction.exists_isMetricThetaPhiContraction`: fixed-point
  theorem, Banach specialization, and embedding into metric $(\theta, \varphi)$-contractions.
- `PaperLib.FixedPoint.IsMetricThetaPhiContraction.existsUnique_fixedPt`,
  `PaperLib.FixedPoint.IsMetricThetaPhiContraction.tendsto_iterate`: Zheng–Cai–Wang metric
  $(\theta, \varphi)$-contraction fixed-point theorem and Picard convergence.
- `PaperLib.FixedPoint.isThetaFunction_exp`, `PaperLib.FixedPoint.isThetaFunction_exp_sqrt`,
  `PaperLib.FixedPoint.isThetaFunction_sqrt_add_one`, `PaperLib.FixedPoint.isPhiFunction_rpow`,
  `PaperLib.FixedPoint.isPhiFunction_linear`, `PaperLib.FixedPoint.isPhiFunction_add_one_div_two`,
  `PaperLib.FixedPoint.isThetaPhiContraction_half`,
  `PaperLib.FixedPoint.isMetricThetaPhiContraction_half_exp_rpow`,
  `PaperLib.FixedPoint.fixedPoint_half_exp_rpow_eq_zero`: models and separating non-examples.

## References

- M. Jleli and B. Samet, *A new generalization of the Banach contraction principle*, Journal of
  Inequalities and Applications 2014 (2014), DOI `10.1186/1029-242x-2014-38`.
- D. Zheng, Z. Cai, and P. Wang, *New fixed point theorems for $\theta$-$\phi$ contraction in
  complete metric spaces*, The Journal of Nonlinear Sciences and Applications 10 (2017), 2662–2670,
  DOI `10.22436/jnsa.010.05.32`.
- V. Berinde, *Iterative Approximation of Fixed Points*, Springer, 2007,
  DOI `10.1007/978-3-540-72234-2`.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  1990, DOI `10.1017/cbo9780511526152`.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer International
  Publishing, 2014, DOI `10.1007/978-3-319-10927-5`.
* Mohamed Rossafi, Abdelkarim Kari, *Best proximity point of generalized $\theta-\phi-$proximal
  non-self contractions*, arXiv:2309.08606 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FixedPoint

section WeakThetaFamily

open Set Filter
open scoped Topology

variable {θ : ℝ → ℝ}

/-- A function $\theta : \mathbb{R} \to \mathbb{R}$ lies in $\Theta_{\mathrm{weak}}$ if it
maps $(0, \infty)$ into $(1, \infty)$, is nondecreasing and continuous on $(0, \infty)$, and
satisfies $x_n \to 0 \iff \theta(x_n) \to 1$ on $(0, \infty)$. -/
def IsWeakThetaFunction (θ : ℝ → ℝ) : Prop :=
  MapsTo θ (Ioi 0) (Ioi 1) ∧
    MonotoneOn θ (Ioi 0) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (Tendsto x atTop (nhds 0) ↔ Tendsto (fun n ↦ θ (x n)) atTop (nhds 1))) ∧
    ContinuousOn θ (Ioi 0)

/-- Unfolding characterization of `IsWeakThetaFunction θ`. -/
@[grind =]
lemma isWeakThetaFunction_iff : IsWeakThetaFunction θ ↔
    MapsTo θ (Ioi 0) (Ioi 1) ∧
      MonotoneOn θ (Ioi 0) ∧
      (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (Tendsto x atTop (nhds 0) ↔ Tendsto (fun n ↦ θ (x n)) atTop (nhds 1))) ∧
      ContinuousOn θ (Ioi 0) := Iff.rfl

/-- Every $\theta \in \Theta_{\mathrm{weak}}$ maps $(0, \infty)$ into $(1, \infty)$. -/
lemma IsWeakThetaFunction.mapsTo (hθ : IsWeakThetaFunction θ) : MapsTo θ (Ioi 0) (Ioi 1) := hθ.1

/-- For $\theta \in \Theta_{\mathrm{weak}}$ and $t > 0$, $1 < \theta(t)$. -/
lemma IsWeakThetaFunction.one_lt (hθ : IsWeakThetaFunction θ) {t : ℝ} (ht : 0 < t) :
    1 < θ t := hθ.1 ht

/-- For $\theta \in \Theta_{\mathrm{weak}}$ and $t > 0$, $0 < \theta(t)$. -/
lemma IsWeakThetaFunction.pos (hθ : IsWeakThetaFunction θ) {t : ℝ} (ht : 0 < t) :
    0 < θ t := lt_trans zero_lt_one (hθ.one_lt ht)

/-- Every $\theta \in \Theta_{\mathrm{weak}}$ is nondecreasing on $(0, \infty)$. -/
lemma IsWeakThetaFunction.monotoneOn (hθ : IsWeakThetaFunction θ) : MonotoneOn θ (Ioi 0) := hθ.2.1

/-- For $\theta \in \Theta_{\mathrm{weak}}$ and $0 < a \le b$, $\theta(a) \le \theta(b)$. -/
lemma IsWeakThetaFunction.le_of_le (hθ : IsWeakThetaFunction θ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : θ a ≤ θ b := hθ.2.1 ha (lt_of_lt_of_le ha hab) hab

/-- Strict order reflection for $\theta \in \Theta_{\mathrm{weak}}$: $\theta(a) < \theta(b)$ with
$b > 0$ implies $a < b$. -/
lemma IsWeakThetaFunction.lt_of_apply_lt (hθ : IsWeakThetaFunction θ) {a b : ℝ} (hb : 0 < b)
    (h : θ a < θ b) : a < b := by
  by_contra! hba
  exact not_lt_of_ge (hθ.le_of_le hb hba) h

/-- Sequential limit equivalence $x_n \to 0 \iff \theta(x_n) \to 1$ for
$\theta \in \Theta_{\mathrm{weak}}$. -/
lemma IsWeakThetaFunction.tendsto_iff (hθ : IsWeakThetaFunction θ) {x : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) :
    Tendsto x atTop (nhds 0) ↔ Tendsto (fun n ↦ θ (x n)) atTop (nhds 1) := hθ.2.2.1 x hx

/-- For $\theta \in \Theta_{\mathrm{weak}}$ and $x_n > 0$, $x_n \to 0 \implies \theta(x_n) \to 1$.
-/
lemma IsWeakThetaFunction.tendsto_one_of_tendsto_zero (hθ : IsWeakThetaFunction θ) {x : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (htend : Tendsto x atTop (nhds 0)) :
    Tendsto (fun n ↦ θ (x n)) atTop (nhds 1) := (hθ.tendsto_iff hx).mp htend

/-- For $\theta \in \Theta_{\mathrm{weak}}$ and $x_n > 0$, $\theta(x_n) \to 1 \implies x_n \to 0$.
-/
lemma IsWeakThetaFunction.tendsto_zero_of_tendsto_one (hθ : IsWeakThetaFunction θ) {x : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (htend : Tendsto (fun n ↦ θ (x n)) atTop (nhds 1)) :
    Tendsto x atTop (nhds 0) := (hθ.tendsto_iff hx).mpr htend

/-- Every $\theta \in \Theta_{\mathrm{weak}}$ is continuous on $(0, \infty)$. -/
lemma IsWeakThetaFunction.continuousOn (hθ : IsWeakThetaFunction θ) :
    ContinuousOn θ (Ioi 0) := hθ.2.2.2

/-- Every $\theta \in \Theta_{\mathrm{weak}}$ is continuous at every $t > 0$. -/
lemma IsWeakThetaFunction.continuousAt (hθ : IsWeakThetaFunction θ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt θ t := hθ.continuousOn.continuousAt (Ioi_mem_nhds ht)

/-- Every $\theta \in \Theta_{\mathrm{weak}}$ satisfies $\lim_{t \to 0^+} \theta(t) = 1$. -/
theorem IsWeakThetaFunction.tendsto_nhdsWithin_zero (hθ : IsWeakThetaFunction θ) :
    Tendsto θ (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hθ_tend : Tendsto (fun n : ℕ ↦ θ (1 / ((n : ℝ) + 1))) atTop (nhds 1) :=
    hθ.tendsto_one_of_tendsto_zero ha_pos tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hθ_tend.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
  refine ⟨1 / ((N : ℝ) + 1), ha_pos N, fun t ht hdist ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have ht_lt : t < 1 / ((N : ℝ) + 1) := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist
  have h1 : 1 < θ t := hθ.one_lt ht_pos
  have h2 : θ t < 1 + ε := lt_of_le_of_lt (hθ.le_of_le ht_pos ht_lt.le) (hN N le_rfl)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Constructor for `IsWeakThetaFunction` via $\lim_{t \to 0^+} \theta(t) = 1$. -/
theorem isWeakThetaFunction_of_tendsto_nhdsWithin (hmaps : MapsTo θ (Ioi 0) (Ioi 1))
    (hmono : MonotoneOn θ (Ioi 0)) (htend : Tendsto θ (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hcont : ContinuousOn θ (Ioi 0)) : IsWeakThetaFunction θ := by
  refine ⟨hmaps, hmono, fun x hx ↦ ⟨fun hx0 ↦ ?_, fun hθ1 ↦ ?_⟩, hcont⟩
  · exact htend.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx0
      (Eventually.of_forall hx))
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hhalf : (0 : ℝ) < ε / 2 := half_pos hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hθ1.eventually (gt_mem_nhds (hmaps hhalf)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : x n < ε / 2 := by
      by_contra hge
      linarith [hmono hhalf (hx n) (not_lt.mp hge), hN n hn]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hx n)]
    linarith

/-- Congruence of `IsWeakThetaFunction` under pointwise agreement on $(0, \infty)$. -/
theorem IsWeakThetaFunction.congr {θ₁ θ₂ : ℝ → ℝ} (hθ : IsWeakThetaFunction θ₁)
    (heq : EqOn θ₁ θ₂ (Ioi 0)) : IsWeakThetaFunction θ₂ := by
  refine ⟨hθ.1.congr heq, hθ.2.1.congr heq, fun x hx ↦ ?_, hθ.2.2.2.congr heq.symm⟩
  have hseq : (fun n ↦ θ₂ (x n)) = fun n ↦ θ₁ (x n) := funext fun n ↦ (heq (hx n)).symm
  simpa only [hseq] using hθ.2.2.1 x hx

/-- Two functions agreeing on $(0, \infty)$ belong to $\Theta_{\mathrm{weak}}$ simultaneously. -/
theorem isWeakThetaFunction_congr {θ₁ θ₂ : ℝ → ℝ} (heq : EqOn θ₁ θ₂ (Ioi 0)) :
    IsWeakThetaFunction θ₁ ↔ IsWeakThetaFunction θ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

end WeakThetaFamily

section ThetaFamily

open Set Filter
open scoped Topology

variable {θ : ℝ → ℝ}

/-- A function $\theta : \mathbb{R} \to \mathbb{R}$ lies in the strict auxiliary family $\Theta$
if it maps $(0, \infty)$ into $(1, \infty)$, is strictly increasing and continuous on
$(0, \infty)$, and satisfies $x_n \to 0 \iff \theta(x_n) \to 1$ on $(0, \infty)$. -/
def IsThetaFunction (θ : ℝ → ℝ) : Prop :=
  MapsTo θ (Ioi 0) (Ioi 1) ∧
    StrictMonoOn θ (Ioi 0) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (Tendsto x atTop (nhds 0) ↔ Tendsto (fun n ↦ θ (x n)) atTop (nhds 1))) ∧
    ContinuousOn θ (Ioi 0)

/-- Unfolding identity for `IsThetaFunction θ`. -/
lemma isThetaFunction_def (θ : ℝ → ℝ) :
    IsThetaFunction θ = (MapsTo θ (Ioi 0) (Ioi 1) ∧
      StrictMonoOn θ (Ioi 0) ∧
      (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (Tendsto x atTop (nhds 0) ↔ Tendsto (fun n ↦ θ (x n)) atTop (nhds 1))) ∧
      ContinuousOn θ (Ioi 0)) := by rfl

/-- Unfolding characterization of `IsThetaFunction θ`. -/
@[grind =]
lemma isThetaFunction_iff : IsThetaFunction θ ↔
    MapsTo θ (Ioi 0) (Ioi 1) ∧
      StrictMonoOn θ (Ioi 0) ∧
      (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
        (Tendsto x atTop (nhds 0) ↔ Tendsto (fun n ↦ θ (x n)) atTop (nhds 1))) ∧
      ContinuousOn θ (Ioi 0) := Iff.rfl

/-- Every strict $\Theta$-function belongs to $\Theta_{\mathrm{weak}}$. -/
lemma IsThetaFunction.isWeakThetaFunction (hθ : IsThetaFunction θ) : IsWeakThetaFunction θ :=
  ⟨hθ.1, hθ.2.1.monotoneOn, hθ.2.2.1, hθ.2.2.2⟩

/-- Every $\theta \in \Theta$ maps $(0, \infty)$ into $(1, \infty)$. -/
lemma IsThetaFunction.mapsTo (hθ : IsThetaFunction θ) : MapsTo θ (Ioi 0) (Ioi 1) := hθ.1

/-- For $\theta \in \Theta$ and $t > 0$, $1 < \theta(t)$. -/
lemma IsThetaFunction.one_lt (hθ : IsThetaFunction θ) {t : ℝ} (ht : 0 < t) : 1 < θ t := hθ.1 ht

/-- For $\theta \in \Theta$ and $t > 0$, $0 < \theta(t)$. -/
lemma IsThetaFunction.pos (hθ : IsThetaFunction θ) {t : ℝ} (ht : 0 < t) :
    0 < θ t := lt_trans zero_lt_one (hθ.one_lt ht)

/-- Every $\theta \in \Theta$ is strictly increasing on $(0, \infty)$. -/
lemma IsThetaFunction.strictMonoOn (hθ : IsThetaFunction θ) : StrictMonoOn θ (Ioi 0) := hθ.2.1

/-- For $\theta \in \Theta$ and $0 < a < b$, $\theta(a) < \theta(b)$. -/
lemma IsThetaFunction.lt_of_lt (hθ : IsThetaFunction θ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    θ a < θ b := hθ.2.1 ha (lt_trans ha hab) hab

/-- For $\theta \in \Theta$ and $0 < a \le b$, $\theta(a) \le \theta(b)$. -/
lemma IsThetaFunction.le_of_le (hθ : IsThetaFunction θ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    θ a ≤ θ b := hθ.2.1.monotoneOn ha (lt_of_lt_of_le ha hab) hab

/-- Strict order reflection for $\theta \in \Theta$: $\theta(a) < \theta(b)$ with $b > 0$
implies $a < b$. -/
lemma IsThetaFunction.lt_of_apply_lt (hθ : IsThetaFunction θ) {a b : ℝ} (hb : 0 < b)
    (h : θ a < θ b) : a < b := hθ.isWeakThetaFunction.lt_of_apply_lt hb h

/-- Sequential limit equivalence $x_n \to 0 \iff \theta(x_n) \to 1$ for $\theta \in \Theta$. -/
lemma IsThetaFunction.tendsto_iff (hθ : IsThetaFunction θ) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) :
    Tendsto x atTop (nhds 0) ↔ Tendsto (fun n ↦ θ (x n)) atTop (nhds 1) := hθ.2.2.1 x hx

/-- For $\theta \in \Theta$ and $x_n > 0$, $x_n \to 0 \implies \theta(x_n) \to 1$. -/
lemma IsThetaFunction.tendsto_one_of_tendsto_zero (hθ : IsThetaFunction θ) {x : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (htend : Tendsto x atTop (nhds 0)) :
    Tendsto (fun n ↦ θ (x n)) atTop (nhds 1) := (hθ.tendsto_iff hx).mp htend

/-- For $\theta \in \Theta$ and $x_n > 0$, $\theta(x_n) \to 1 \implies x_n \to 0$. -/
lemma IsThetaFunction.tendsto_zero_of_tendsto_one (hθ : IsThetaFunction θ) {x : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (htend : Tendsto (fun n ↦ θ (x n)) atTop (nhds 1)) :
    Tendsto x atTop (nhds 0) := (hθ.tendsto_iff hx).mpr htend

/-- Every $\theta \in \Theta$ is continuous on $(0, \infty)$. -/
lemma IsThetaFunction.continuousOn (hθ : IsThetaFunction θ) : ContinuousOn θ (Ioi 0) := hθ.2.2.2

/-- Every $\theta \in \Theta$ is continuous at every $t > 0$. -/
lemma IsThetaFunction.continuousAt (hθ : IsThetaFunction θ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt θ t := hθ.isWeakThetaFunction.continuousAt ht

/-- Every $\theta \in \Theta$ satisfies $\lim_{t \to 0^+} \theta(t) = 1$. -/
theorem IsThetaFunction.tendsto_nhdsWithin_zero (hθ : IsThetaFunction θ) :
    Tendsto θ (nhdsWithin 0 (Ioi 0)) (nhds 1) := hθ.isWeakThetaFunction.tendsto_nhdsWithin_zero

/-- Constructor for `IsThetaFunction` via $\lim_{t \to 0^+} \theta(t) = 1$. -/
theorem isThetaFunction_of_tendsto_nhdsWithin (hmaps : MapsTo θ (Ioi 0) (Ioi 1))
    (hmono : StrictMonoOn θ (Ioi 0)) (htend : Tendsto θ (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hcont : ContinuousOn θ (Ioi 0)) : IsThetaFunction θ :=
  ⟨hmaps, hmono,
    (isWeakThetaFunction_of_tendsto_nhdsWithin hmaps hmono.monotoneOn htend hcont).2.2.1, hcont⟩

/-- Congruence of `IsThetaFunction` under pointwise agreement on $(0, \infty)$. -/
theorem IsThetaFunction.congr {θ₁ θ₂ : ℝ → ℝ} (hθ : IsThetaFunction θ₁)
    (heq : EqOn θ₁ θ₂ (Ioi 0)) : IsThetaFunction θ₂ :=
  ⟨hθ.1.congr heq, hθ.2.1.congr heq, (hθ.isWeakThetaFunction.congr heq).2.2.1,
    hθ.2.2.2.congr heq.symm⟩

/-- Two real functions agreeing on $(0, \infty)$ belong to $\Theta$ simultaneously. -/
theorem isThetaFunction_congr {θ₁ θ₂ : ℝ → ℝ} (heq : EqOn θ₁ θ₂ (Ioi 0)) :
    IsThetaFunction θ₁ ↔ IsThetaFunction θ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Boundary extension $\theta_0 : \mathbb{R} \to \mathbb{R}$ setting $\theta_0(t) = \theta(t)$
for $t > 0$ and $\theta_0(t) = 1$ for $t \le 0$. -/
noncomputable def thetaZeroExt (θ : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < t then θ t else 1

/-- Unfolding identity for `thetaZeroExt θ`. -/
lemma thetaZeroExt_def (θ : ℝ → ℝ) :
    thetaZeroExt θ = fun t ↦ if 0 < t then θ t else 1 := by rfl

/-- Evaluation formula for `thetaZeroExt θ t`. -/
lemma thetaZeroExt_apply (θ : ℝ → ℝ) (t : ℝ) :
    thetaZeroExt θ t = if 0 < t then θ t else 1 := by rfl

/-- Evaluation of `thetaZeroExt θ` at $0$. -/
@[simp, grind =]
lemma thetaZeroExt_zero (θ : ℝ → ℝ) : thetaZeroExt θ 0 = 1 := by simp [thetaZeroExt]

/-- Evaluation of `thetaZeroExt θ` on $(0, \infty)$. -/
lemma thetaZeroExt_of_pos {θ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    thetaZeroExt θ t = θ t := by simp [thetaZeroExt, ht]

/-- Evaluation of `thetaZeroExt θ` on $(-\infty, 0]$. -/
lemma thetaZeroExt_of_nonpos {θ : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) :
    thetaZeroExt θ t = 1 := by simp [thetaZeroExt, not_lt.mpr ht]

/-- For $\theta \in \Theta_{\mathrm{weak}}$ and $t > 0$, $1 < \theta_0(t)$. -/
lemma IsWeakThetaFunction.one_lt_thetaZeroExt (hθ : IsWeakThetaFunction θ) {t : ℝ} (ht : 0 < t) :
    1 < thetaZeroExt θ t := by rw [thetaZeroExt_of_pos ht]; exact hθ.one_lt ht

/-- For $\theta \in \Theta_{\mathrm{weak}}$ and $t \ge 0$, $1 \le \theta_0(t)$. -/
lemma IsWeakThetaFunction.one_le_thetaZeroExt (hθ : IsWeakThetaFunction θ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ thetaZeroExt θ t :=
  ht.eq_or_lt.elim (fun h ↦ by simp [← h]) (fun h ↦ (hθ.one_lt_thetaZeroExt h).le)

/-- For $\theta \in \Theta_{\mathrm{weak}}$, `thetaZeroExt θ` is nondecreasing on $[0, \infty)$. -/
theorem IsWeakThetaFunction.monotoneOn_thetaZeroExt (hθ : IsWeakThetaFunction θ) :
    MonotoneOn (thetaZeroExt θ) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := mem_Ici.mp ha
  rcases eq_or_lt_of_le (mem_Ici.mp hb) with rfl | hbpos
  · rw [le_antisymm hab ha0]
  · rw [thetaZeroExt_of_pos hbpos]
    rcases eq_or_lt_of_le ha0 with rfl | hapos
    · rw [thetaZeroExt_zero]
      exact (hθ.one_lt hbpos).le
    · rw [thetaZeroExt_of_pos hapos]
      exact hθ.le_of_le hapos hab

/-- For $\theta \in \Theta_{\mathrm{weak}}$, `thetaZeroExt θ` is continuous on $[0, \infty)$. -/
theorem IsWeakThetaFunction.continuousOn_thetaZeroExt (hθ : IsWeakThetaFunction θ) :
    ContinuousOn (thetaZeroExt θ) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rw [ContinuousWithinAt, thetaZeroExt_zero]
    have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [hIci, nhdsWithin_insert]
    refine Tendsto.sup ?_ ?_
    · exact tendsto_pure_left.mpr fun s hs ↦ by rw [thetaZeroExt_zero]; exact mem_of_mem_nhds hs
    · refine hθ.tendsto_nhdsWithin_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (thetaZeroExt_of_pos ht).symm
  · have hev : thetaZeroExt θ =ᶠ[nhds x] θ := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      exact thetaZeroExt_of_pos ht
    exact ((hθ.continuousAt hxpos).congr hev.symm).continuousWithinAt

/-- For $\theta \in \Theta$ and $t > 0$, $1 < \theta_0(t)$. -/
lemma IsThetaFunction.one_lt_thetaZeroExt (hθ : IsThetaFunction θ) {t : ℝ} (ht : 0 < t) :
    1 < thetaZeroExt θ t := hθ.isWeakThetaFunction.one_lt_thetaZeroExt ht

/-- For $\theta \in \Theta$ and $t \ge 0$, $1 \le \theta_0(t)$. -/
lemma IsThetaFunction.one_le_thetaZeroExt (hθ : IsThetaFunction θ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ thetaZeroExt θ t := hθ.isWeakThetaFunction.one_le_thetaZeroExt ht

/-- For $\theta \in \Theta$, `thetaZeroExt θ` is strictly increasing on $[0, \infty)$. -/
theorem IsThetaFunction.strictMonoOn_thetaZeroExt (hθ : IsThetaFunction θ) :
    StrictMonoOn (thetaZeroExt θ) (Ici 0) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := mem_Ici.mp ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  rw [thetaZeroExt_of_pos hb0]
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · rw [thetaZeroExt_zero]
    exact hθ.one_lt hb0
  · rw [thetaZeroExt_of_pos hapos]
    exact hθ.lt_of_lt hapos hab

/-- For $\theta \in \Theta$, `thetaZeroExt θ` is nondecreasing on $[0, \infty)$. -/
theorem IsThetaFunction.monotoneOn_thetaZeroExt (hθ : IsThetaFunction θ) :
    MonotoneOn (thetaZeroExt θ) (Ici 0) := hθ.isWeakThetaFunction.monotoneOn_thetaZeroExt

/-- For $\theta \in \Theta$, `thetaZeroExt θ` is continuous on $[0, \infty)$. -/
theorem IsThetaFunction.continuousOn_thetaZeroExt (hθ : IsThetaFunction θ) :
    ContinuousOn (thetaZeroExt θ) (Ici 0) := hθ.isWeakThetaFunction.continuousOn_thetaZeroExt

end ThetaFamily

section PhiFamily

open Set Filter Function
open scoped Topology

variable {φ : ℝ → ℝ}

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ belongs to the Zheng–Cai–Wang comparison
family $\Phi$ if it maps $[1, \infty)$ into $[1, \infty)$, is nondecreasing and continuous on
$[1, \infty)$, and satisfies $\lim_{n \to \infty} \varphi^{[n]}(t) = 1$ for every $t > 1$. -/
def IsPhiFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 1) (Ici 1) ∧
    MonotoneOn φ (Ici 1) ∧
    (∀ t ∈ Ioi (1 : ℝ), Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 1)) ∧
    ContinuousOn φ (Ici 1)

/-- Unfolding identity for `IsPhiFunction φ`. -/
lemma isPhiFunction_def (φ : ℝ → ℝ) :
    IsPhiFunction φ = (MapsTo φ (Ici 1) (Ici 1) ∧
      MonotoneOn φ (Ici 1) ∧
      (∀ t ∈ Ioi (1 : ℝ), Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 1)) ∧
      ContinuousOn φ (Ici 1)) := by rfl

/-- Unfolding characterization of `IsPhiFunction φ`. -/
@[grind =]
lemma isPhiFunction_iff : IsPhiFunction φ ↔
    MapsTo φ (Ici 1) (Ici 1) ∧
      MonotoneOn φ (Ici 1) ∧
      (∀ t ∈ Ioi (1 : ℝ), Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 1)) ∧
      ContinuousOn φ (Ici 1) := Iff.rfl

/-- Every $\varphi \in \Phi$ maps $[1, \infty)$ into $[1, \infty)$. -/
lemma IsPhiFunction.mapsTo (hφ : IsPhiFunction φ) : MapsTo φ (Ici 1) (Ici 1) := hφ.1

/-- For $\varphi \in \Phi$ and $t \ge 1$, $1 \le \varphi(t)$. -/
lemma IsPhiFunction.one_le (hφ : IsPhiFunction φ) {t : ℝ} (ht : 1 ≤ t) : 1 ≤ φ t := hφ.1 ht

/-- For $\varphi \in \Phi$ and $t \ge 1$, $0 < \varphi(t)$. -/
lemma IsPhiFunction.pos (hφ : IsPhiFunction φ) {t : ℝ} (ht : 1 ≤ t) :
    0 < φ t := lt_of_lt_of_le zero_lt_one (hφ.one_le ht)

/-- Every $\varphi \in \Phi$ is nondecreasing on $[1, \infty)$. -/
lemma IsPhiFunction.monotoneOn (hφ : IsPhiFunction φ) : MonotoneOn φ (Ici 1) := hφ.2.1

/-- For $\varphi \in \Phi$ and $1 \le a \le b$, $\varphi(a) \le \varphi(b)$. -/
lemma IsPhiFunction.le_of_le (hφ : IsPhiFunction φ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    φ a ≤ φ b := hφ.2.1 ha (le_trans ha hab) hab

/-- For $\varphi \in \Phi$ and $t > 1$, $\varphi^{[n]}(t) \to 1$ as $n \to \infty$. -/
lemma IsPhiFunction.tendsto_iterate (hφ : IsPhiFunction φ) {t : ℝ} (ht : 1 < t) :
    Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 1) := hφ.2.2.1 t ht

/-- Every $\varphi \in \Phi$ is continuous on $[1, \infty)$. -/
lemma IsPhiFunction.continuousOn (hφ : IsPhiFunction φ) : ContinuousOn φ (Ici 1) := hφ.2.2.2

/-- Every $\varphi \in \Phi$ is continuous at every $t > 1$. -/
lemma IsPhiFunction.continuousAt_of_one_lt (hφ : IsPhiFunction φ) {t : ℝ} (ht : 1 < t) :
    ContinuousAt φ t := (hφ.continuousOn.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds ht)

/-- Iterates of $\varphi \in \Phi$ preserve $[1, \infty)$. -/
theorem IsPhiFunction.iterate_mem (hφ : IsPhiFunction φ) (n : ℕ) {t : ℝ} (ht : t ∈ Ici 1) :
    (φ^[n]) t ∈ Ici 1 := hφ.1.iterate n ht

private lemma monotoneOn_iterate_Ici_one (hmaps : MapsTo φ (Ici 1) (Ici 1))
    (hmono : MonotoneOn φ (Ici 1)) (n : ℕ) : MonotoneOn (φ^[n]) (Ici 1) := by
  induction n with
  | zero => exact monotoneOn_id
  | succ k ih =>
    intro x hx y hy hxy
    simp only [Function.iterate_succ_apply']
    exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)

/-- Every iterate of $\varphi \in \Phi$ is nondecreasing on $[1, \infty)$. -/
theorem IsPhiFunction.monotoneOn_iterate (hφ : IsPhiFunction φ) (n : ℕ) :
    MonotoneOn (φ^[n]) (Ici 1) := monotoneOn_iterate_Ici_one hφ.1 hφ.2.1 n

private lemma eqOn_iterate_Ici_one {φ₁ φ₂ : ℝ → ℝ} (hmaps : MapsTo φ₁ (Ici 1) (Ici 1))
    (heq : EqOn φ₁ φ₂ (Ici 1)) (n : ℕ) : EqOn (φ₁^[n]) (φ₂^[n]) (Ici 1) := by
  induction n with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx
    simp only [Function.iterate_succ_apply', ← ih hx]
    exact heq (hmaps.iterate k hx)

/-- Congruence of `IsPhiFunction` under pointwise agreement on $[1, \infty)$. -/
theorem IsPhiFunction.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsPhiFunction φ₁)
    (heq : EqOn φ₁ φ₂ (Ici 1)) : IsPhiFunction φ₂ := by
  refine ⟨hφ.1.congr heq, hφ.2.1.congr heq, fun t ht ↦ ?_, hφ.2.2.2.congr heq.symm⟩
  have hiter : (fun n ↦ (φ₂^[n]) t) = fun n ↦ (φ₁^[n]) t :=
    funext fun n ↦ (eqOn_iterate_Ici_one hφ.1 heq n (le_of_lt ht)).symm
  exact hiter ▸ hφ.2.2.1 t ht

/-- Two real functions agreeing on $[1, \infty)$ belong to $\Phi$ simultaneously. -/
theorem isPhiFunction_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 1)) :
    IsPhiFunction φ₁ ↔ IsPhiFunction φ₂ := ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every $\varphi \in \Phi$ satisfies $\varphi(t) < t$ for all $t > 1$. -/
theorem IsPhiFunction.apply_lt_self (hφ : IsPhiFunction φ) {t : ℝ} (ht : 1 < t) : φ t < t := by
  by_contra hge
  have hle : t ≤ φ t := not_lt.mp hge
  have hiter : ∀ n : ℕ, t ≤ (φ^[n]) t := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans hle (hφ.le_of_le (le_of_lt ht) ih)
  linarith [ge_of_tendsto (hφ.tendsto_iterate ht) (Eventually.of_forall hiter)]

/-- Every $\varphi \in \Phi$ fixes $1$: $\varphi(1) = 1$. -/
theorem IsPhiFunction.map_one (hφ : IsPhiFunction φ) : φ 1 = 1 := by
  have hlim : Tendsto (fun n ↦ (φ^[n]) 2) atTop (nhds 1) := hφ.tendsto_iterate one_lt_two
  have hwithin : Tendsto (fun n ↦ (φ^[n]) 2) atTop (nhdsWithin 1 (Ici 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n ↦ hφ.iterate_mem n one_le_two)
  have hcomp : Tendsto (fun n ↦ φ ((φ^[n]) 2)) atTop (nhds (φ 1)) :=
    (hφ.continuousOn 1 le_rfl).tendsto.comp hwithin
  have hshift : Tendsto (fun n ↦ φ ((φ^[n]) 2)) atTop (nhds 1) := by
    simpa only [← Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hlim
  exact tendsto_nhds_unique hcomp hshift

/-- Every $\varphi \in \Phi$ satisfies $\varphi(t) \le t$ for all $t \ge 1$. -/
theorem IsPhiFunction.apply_le_self (hφ : IsPhiFunction φ) {t : ℝ} (ht : 1 ≤ t) : φ t ≤ t :=
  ht.eq_or_lt.elim (fun h ↦ by simp [← h, hφ.map_one]) (fun h ↦ (hφ.apply_lt_self h).le)

/-- Every iterate of $\varphi \in \Phi$ fixes $1$: $\varphi^{[n]}(1) = 1$. -/
theorem IsPhiFunction.iterate_one (hφ : IsPhiFunction φ) (n : ℕ) : (φ^[n]) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, hφ.map_one]

/-- For $\varphi \in \Phi$ and $t \ge 1$, the iterates $\varphi^{[n]}(t)$ converge to $1$. -/
theorem IsPhiFunction.tendsto_iterate_of_one_le (hφ : IsPhiFunction φ) {t : ℝ} (ht : 1 ≤ t) :
    Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 1) :=
  ht.eq_or_lt.elim (fun h ↦ by simp [← h, hφ.iterate_one]) (fun h ↦ hφ.tendsto_iterate h)

end PhiFamily

section SharedContractionHelpers

open Set Filter Function
open scoped Topology

private lemma tendsto_zero_of_theta_le_phi {θ φ : ℝ → ℝ} (hθ : IsWeakThetaFunction θ)
    (hφ : IsPhiFunction φ) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hstep : ∀ n, θ (d (n + 1)) ≤ φ (θ (d n))) : Tendsto d atTop (nhds 0) := by
  have hbound : ∀ n, θ (d n) ≤ (φ^[n]) (θ (d 0)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hstep k) (hφ.le_of_le (hθ.one_lt (hd k)).le ih)
  have hθ_tend : Tendsto (fun n ↦ θ (d n)) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hφ.tendsto_iterate (hθ.one_lt (hd 0))) (fun n ↦ (hθ.one_lt (hd n)).le) hbound
  exact hθ.tendsto_zero_of_tendsto_one hd hθ_tend

private lemma iterate_add_of_eq_succ {X : Type*} {T : X → X} {x₀ : X} {n₀ : ℕ}
    (heq : T^[n₀] x₀ = T^[n₀ + 1] x₀) (k : ℕ) : T^[n₀ + k] x₀ = T^[n₀] x₀ := by
  have hfp : IsFixedPt T (T^[n₀] x₀) := by
    simpa [IsFixedPt, Function.iterate_succ_apply'] using heq.symm
  rw [Nat.add_comm]
  simpa [Function.iterate_add_apply] using (hfp.iterate k).eq

private lemma cauchySeq_iterate_of_eq_succ {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {x₀ : X} {n₀ : ℕ} (heq : T^[n₀] x₀ = T^[n₀ + 1] x₀) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  refine ⟨n₀, fun m hm n hn ↦ ?_⟩
  have hm' : T^[m] x₀ = T^[n₀] x₀ := by
    rw [show m = n₀ + (m - n₀) from (Nat.add_sub_of_le hm).symm]
    exact iterate_add_of_eq_succ heq (m - n₀)
  have hn' : T^[n] x₀ = T^[n₀] x₀ := by
    rw [show n = n₀ + (n - n₀) from (Nat.add_sub_of_le hn).symm]
    exact iterate_add_of_eq_succ heq (n - n₀)
  change dist (T^[m] x₀) (T^[n] x₀) < ε
  rw [hm', hn', dist_self]
  exact hε

private lemma exists_pair_ge_dist_lt_of_not_cauchySeq {X : Type*} [MetricSpace X] {x : ℕ → X}
    (hnc : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      (∀ k, k ≤ m k ∧ m k < n k) ∧
      (∀ k, ε ≤ dist (x (m k)) (x (n k))) ∧
      (∀ k, dist (x (m k)) (x (n k - 1)) < ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hforall⟩ := hnc
  have hpair : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
      ∃ n : ℕ, m < n ∧ ε ≤ dist (x m) (x n) ∧ dist (x m) (x (n - 1)) < ε := by
    intro k
    obtain ⟨a, ha, b, hb, hab⟩ := hforall k
    have hne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab
      linarith
    have hex : ∃ m : ℕ, k ≤ m ∧ ∃ n : ℕ, m < n ∧ ε ≤ dist (x m) (x n) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, ha, b, hlt, hab⟩
      · exact ⟨b, hb, a, hgt, by rwa [dist_comm]⟩
    obtain ⟨m, hm, hex_n⟩ := hex
    let n₀ := Nat.find hex_n
    have hn₀_spec : m < n₀ ∧ ε ≤ dist (x m) (x n₀) := Nat.find_spec hex_n
    refine ⟨m, hm, n₀, hn₀_spec.1, hn₀_spec.2, ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hn₀_spec.1) with heq | hlt
    · rw [← heq, dist_self]
      exact hε
    · have hmin := Nat.find_min hex_n
        (Nat.sub_lt (Nat.zero_lt_of_lt hn₀_spec.1) Nat.one_pos)
      push Not at hmin
      exact hmin hlt
  refine ⟨ε, hε, fun k ↦ (hpair k).choose, fun k ↦ (hpair k).choose_spec.2.choose,
    fun k ↦ ⟨(hpair k).choose_spec.1, (hpair k).choose_spec.2.choose_spec.1⟩,
    fun k ↦ (hpair k).choose_spec.2.choose_spec.2.1,
    fun k ↦ (hpair k).choose_spec.2.choose_spec.2.2⟩

private lemma tendsto_dist_pair_of_step_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {ε : ℝ} {m n : ℕ → ℕ}
    (hstep : Tendsto (fun k ↦ dist (x k) (x (k + 1))) atTop (nhds 0))
    (hmn : ∀ k, k ≤ m k ∧ m k < n k) (hge : ∀ k, ε ≤ dist (x (m k)) (x (n k)))
    (hlt : ∀ k, dist (x (m k)) (x (n k - 1)) < ε) :
    Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (m k + 1))) atTop (nhds 0) ∧
      Tendsto (fun k ↦ dist (x (n k)) (x (n k + 1))) atTop (nhds 0) := by
  have hdm : Tendsto (fun k ↦ dist (x (m k)) (x (m k + 1))) atTop (nhds 0) :=
    hstep.comp (tendsto_atTop_mono (fun k ↦ (hmn k).1) tendsto_id)
  have hdn_pred : Tendsto (fun k ↦ dist (x (n k - 1)) (x (n k - 1 + 1))) atTop (nhds 0) :=
    hstep.comp (tendsto_atTop_mono
      (fun k ↦ le_trans (hmn k).1 (Nat.le_sub_one_of_lt (hmn k).2)) tendsto_id)
  have hdn : Tendsto (fun k ↦ dist (x (n k)) (x (n k + 1))) atTop (nhds 0) :=
    hstep.comp (tendsto_atTop_mono (fun k ↦ le_trans (hmn k).1 (hmn k).2.le) tendsto_id)
  have hdist_mn : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hdn_pred) hge (fun k ↦ ?_)
    have hsucc : n k - 1 + 1 = n k := Nat.sub_add_cancel (Nat.zero_lt_of_lt (hmn k).2)
    calc dist (x (m k)) (x (n k))
        ≤ dist (x (m k)) (x (n k - 1)) + dist (x (n k - 1)) (x (n k)) := dist_triangle _ _ _
      _ ≤ ε + dist (x (n k - 1)) (x (n k - 1 + 1)) := by
        gcongr
        · exact (hlt k).le
        · simp [hsucc]
  have hdist_succ : Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) := by
    have hlow : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) -
        dist (x (m k)) (x (m k + 1)) - dist (x (n k)) (x (n k + 1))) atTop (nhds ε) := by
      simpa using (hdist_mn.sub hdm).sub hdn
    have hhigh : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) +
        dist (x (m k)) (x (m k + 1)) + dist (x (n k)) (x (n k + 1))) atTop (nhds ε) := by
      simpa using (hdist_mn.add hdm).add hdn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun k ↦ ?_) (fun k ↦ ?_)
    · have h1 := dist_triangle (x (m k)) (x (m k + 1)) (x (n k))
      have h2 := dist_triangle (x (m k + 1)) (x (n k + 1)) (x (n k))
      rw [dist_comm (x (n k + 1)) (x (n k))] at h2
      linarith
    · have h1 := dist_triangle (x (m k + 1)) (x (m k)) (x (n k + 1))
      have h2 := dist_triangle (x (m k)) (x (n k)) (x (n k + 1))
      rw [dist_comm (x (m k + 1)) (x (m k))] at h1
      linarith
  exact ⟨hdist_mn, hdist_succ, hdm, hdn⟩

end SharedContractionHelpers

section ThetaPhiContraction

open Set Filter Function
open scoped Topology NNReal

variable {X : Type*} {T : X → X}

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *$\theta$-$\phi$ contraction* if
there exist $\theta \in \Theta$ and $\varphi \in \Phi$ such that
$d(Tx, Ty) > 0 \implies \theta(d(Tx, Ty)) \le \varphi(\theta(d(x, y)))$. -/
def IsThetaPhiContraction [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ θ φ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
    ∀ x y : X, 0 < dist (T x) (T y) → θ (dist (T x) (T y)) ≤ φ (θ (dist x y))

/-- Unfolding identity for `IsThetaPhiContraction T`. -/
lemma isThetaPhiContraction_def [PseudoMetricSpace X] (T : X → X) :
    IsThetaPhiContraction T =
      (∃ θ φ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
        ∀ x y : X, 0 < dist (T x) (T y) → θ (dist (T x) (T y)) ≤ φ (θ (dist x y))) := by rfl

/-- Unfolding characterization of `IsThetaPhiContraction T`. -/
@[grind =]
lemma isThetaPhiContraction_iff [PseudoMetricSpace X] : IsThetaPhiContraction T ↔
    ∃ θ φ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
      ∀ x y : X, 0 < dist (T x) (T y) → θ (dist (T x) (T y)) ≤ φ (θ (dist x y)) := Iff.rfl

/-- On a metric space, $0 < d(Tx, Ty) \implies d(Tx, Ty) < d(x, y)$ for a $\theta$-$\phi$
contraction. -/
lemma IsThetaPhiContraction.dist_lt_of_apply_pos [MetricSpace X] (h : IsThetaPhiContraction T)
    {x y : X} (hxy : 0 < dist (T x) (T y)) : dist (T x) (T y) < dist x y := by
  obtain ⟨θ, φ, hθ, hφ, hcontr⟩ := h
  have hxyd : 0 < dist x y := dist_pos.mpr fun heq ↦ (dist_pos.mp hxy) (congrArg T heq)
  have hθ_lt : θ (dist (T x) (T y)) < θ (dist x y) :=
    lt_of_le_of_lt (hcontr x y hxy) (hφ.apply_lt_self (hθ.one_lt hxyd))
  exact (hθ.strictMonoOn.lt_iff_lt hxy hxyd).mp hθ_lt

/-- Every $\theta$-$\phi$ contraction on a metric space is $1$-Lipschitz. -/
lemma IsThetaPhiContraction.dist_le [MetricSpace X] (h : IsThetaPhiContraction T) (x y : X) :
    dist (T x) (T y) ≤ dist x y :=
  (eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (T x) (T y))).elim
    (fun h0 ↦ h0 ▸ dist_nonneg) (fun hpos ↦ (h.dist_lt_of_apply_pos hpos).le)

/-- Every $\theta$-$\phi$ contraction on a metric space is continuous. -/
lemma IsThetaPhiContraction.continuous [MetricSpace X] (h : IsThetaPhiContraction T) :
    Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using h.dist_le x y).continuous

/-- A $\theta$-$\phi$ contraction strictly decreases distances between distinct points. -/
lemma IsThetaPhiContraction.dist_lt_of_ne [MetricSpace X] (h : IsThetaPhiContraction T)
    {x y : X} (hxy : x ≠ y) : dist (T x) (T y) < dist x y := by
  by_cases hT : T x = T y
  · rw [hT, dist_self]; exact dist_pos.mpr hxy
  · exact h.dist_lt_of_apply_pos (dist_pos.mpr hT)

/-- On a metric space, a $\theta$-$\phi$ contraction has at most one fixed point. -/
theorem IsThetaPhiContraction.eq_of_isFixedPt [MetricSpace X] (h : IsThetaPhiContraction T)
    {p q : X} (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  by_contra hne
  have hlt := h.dist_lt_of_ne hne
  rw [hp.eq, hq.eq] at hlt
  exact lt_irrefl _ hlt

/-- The fixed-point set of a $\theta$-$\phi$ contraction on a metric space is a subsingleton. -/
theorem IsThetaPhiContraction.fixedPoints_subsingleton [MetricSpace X]
    (h : IsThetaPhiContraction T) : (fixedPoints T).Subsingleton :=
  fun _ hp _ hq ↦ h.eq_of_isFixedPt hp hq

/-- Every Picard orbit of a $\theta$-$\phi$ contraction on a metric space is a Cauchy sequence. -/
theorem IsThetaPhiContraction.cauchySeq_iterate [MetricSpace X] (h : IsThetaPhiContraction T)
    (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) := by
  obtain ⟨θ, φ, hθ, hφ, hcontr⟩ := h
  let x : ℕ → X := fun n ↦ T^[n] x₀
  let d : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  by_cases hzero : ∃ n₀ : ℕ, d n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    exact cauchySeq_iterate_of_eq_succ (dist_eq_zero.mp hn₀)
  · push Not at hzero
    have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ lt_of_le_of_ne dist_nonneg (Ne.symm (hzero n))
    have hstep : ∀ n : ℕ, θ (d (n + 1)) ≤ φ (θ (d n)) := fun n ↦ by
      have hpos : 0 < dist (T (x n)) (T (x (n + 1))) := by
        simpa [d, x, Function.iterate_succ_apply'] using hd_pos (n + 1)
      simpa [d, x, Function.iterate_succ_apply'] using hcontr (x n) (x (n + 1)) hpos
    have hd_tend : Tendsto d atTop (nhds 0) :=
      tendsto_zero_of_theta_le_phi hθ.isWeakThetaFunction hφ hd_pos hstep
    by_contra hnc
    obtain ⟨ε, hε, m, n, hmn, hge, hlt⟩ := exists_pair_ge_dist_lt_of_not_cauchySeq hnc
    obtain ⟨hdist_mn, hdist_succ, _, _⟩ :=
      tendsto_dist_pair_of_step_tendsto_zero hd_tend hmn hge hlt
    have hθ_cont : ContinuousAt θ ε := hθ.continuousAt hε
    have hlhs_tend : Tendsto (fun k ↦ θ (dist (x (m k + 1)) (x (n k + 1))))
        atTop (nhds (θ ε)) := hθ_cont.tendsto.comp hdist_succ
    have hrhs_tend : Tendsto (fun k ↦ φ (θ (dist (x (m k)) (x (n k)))))
        atTop (nhds (φ (θ ε))) :=
      (hφ.continuousAt_of_one_lt (hθ.one_lt hε)).tendsto.comp (hθ_cont.tendsto.comp hdist_mn)
    have hev_le : ∀ᶠ k in atTop,
        θ (dist (x (m k + 1)) (x (n k + 1))) ≤ φ (θ (dist (x (m k)) (x (n k)))) := by
      filter_upwards [hdist_succ.eventually (lt_mem_nhds hε)] with k hk
      have hpos : 0 < dist (T (x (m k))) (T (x (n k))) := by
        simpa [x, Function.iterate_succ_apply'] using hk
      simpa [x, Function.iterate_succ_apply'] using hcontr (x (m k)) (x (n k)) hpos
    linarith [le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev_le, hφ.apply_lt_self (hθ.one_lt hε)]

/-- Global Picard convergence for $\theta$-$\phi$ contractions: every orbit converges to any
fixed point $p$ of $T$. -/
theorem IsThetaPhiContraction.tendsto_iterate_of_isFixedPt [MetricSpace X]
    (h : IsThetaPhiContraction T) {p : X} (hp : IsFixedPt T p) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p) := by
  obtain ⟨θ, φ, hθ, hφ, hcontr⟩ := h
  rw [tendsto_iff_dist_tendsto_zero]
  let e : ℕ → ℝ := fun n ↦ dist (T^[n] x₀) p
  by_cases hzero : ∃ n₀ : ℕ, e n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    have heq : T^[n₀] x₀ = p := dist_eq_zero.mp hn₀
    have hev : ∀ n ≥ n₀, e n = 0 := fun n hn ↦ by
      have hiter : T^[n] x₀ = p := by
        rw [show n = (n - n₀) + n₀ from (Nat.sub_add_cancel hn).symm,
          Function.iterate_add_apply, heq]
        exact (hp.iterate (n - n₀)).eq
      simp [e, hiter]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ (hev n hn).symm⟩)
  · push Not at hzero
    have he_pos : ∀ n : ℕ, 0 < e n := fun n ↦ lt_of_le_of_ne dist_nonneg (Ne.symm (hzero n))
    have hstep : ∀ n : ℕ, θ (e (n + 1)) ≤ φ (θ (e n)) := fun n ↦ by
      have hpos : 0 < dist (T (T^[n] x₀)) (T p) := by
        simpa [e, Function.iterate_succ_apply', hp.eq] using he_pos (n + 1)
      simpa [e, Function.iterate_succ_apply', hp.eq] using hcontr (T^[n] x₀) p hpos
    exact tendsto_zero_of_theta_le_phi hθ.isWeakThetaFunction hφ he_pos hstep

/-- **Zheng–Cai–Wang Fixed-Point Theorem**: every $\theta$-$\phi$ contraction on a nonempty
complete metric space admits a unique fixed point. -/
theorem IsThetaPhiContraction.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsThetaPhiContraction T) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T p := isFixedPt_of_tendsto_iterate hp h.continuous.continuousAt
  exact ⟨p, hfp, fun q hq ↦ h.eq_of_isFixedPt hq hfp⟩

/-- Distinguished fixed point of a $\theta$-$\phi$ contraction on a nonempty complete metric
space. -/
noncomputable def IsThetaPhiContraction.fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsThetaPhiContraction T) : X := h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsThetaPhiContraction.fixedPoint`. -/
lemma IsThetaPhiContraction.fixedPoint_def [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsThetaPhiContraction T) : h.fixedPoint = h.existsUnique_fixedPt.choose := by rfl

/-- `IsThetaPhiContraction.fixedPoint` is fixed by $T$. -/
theorem IsThetaPhiContraction.isFixedPt_fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsThetaPhiContraction T) : IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsThetaPhiContraction.fixedPoint`. -/
theorem IsThetaPhiContraction.eq_fixedPoint_of_isFixedPt [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsThetaPhiContraction T) {q : X} (hq : IsFixedPt T q) :
    q = h.fixedPoint := h.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a $\theta$-$\phi$ contraction on a nonempty complete metric space is a
singleton. -/
theorem IsThetaPhiContraction.fixedPoints_eq_singleton [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsThetaPhiContraction T) : fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hq, fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint⟩

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ converges to `IsThetaPhiContraction.fixedPoint`.
-/
theorem IsThetaPhiContraction.tendsto_iterate [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsThetaPhiContraction T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) :=
  h.tendsto_iterate_of_isFixedPt h.isFixedPt_fixedPoint x₀

end ThetaPhiContraction

section MetricThetaPhiContraction

open Set Filter Function
open scoped Topology

variable {X : Type*} {T : X → X} {θ φ : ℝ → ℝ}

/-- The generalized displacement $N_T(a, b) = \max\{d(a, b), d(a, Ta), d(b, Tb)\}$ in a
pseudometric space. -/
noncomputable def zhengN [PseudoMetricSpace X] (T : X → X) (a b : X) : ℝ :=
  max (dist a b) (max (dist a (T a)) (dist b (T b)))

/-- Evaluation formula for `zhengN T a b`. -/
@[grind =]
lemma zhengN_apply [PseudoMetricSpace X] (T : X → X) (a b : X) :
    zhengN T a b = max (dist a b) (max (dist a (T a)) (dist b (T b))) := by rfl

/-- Nonnegativity of `zhengN T a b`. -/
lemma zhengN_nonneg [PseudoMetricSpace X] (T : X → X) (a b : X) :
    0 ≤ zhengN T a b := le_trans dist_nonneg (le_max_left _ _)

/-- The distance $d(a, b)$ is bounded above by $N_T(a, b)$. -/
lemma dist_le_zhengN [PseudoMetricSpace X] (T : X → X) (a b : X) :
    dist a b ≤ zhengN T a b := le_max_left _ _

/-- The step displacement $d(a, Ta)$ is bounded above by $N_T(a, b)$. -/
lemma dist_apply_left_le_zhengN [PseudoMetricSpace X] (T : X → X) (a b : X) :
    dist a (T a) ≤ zhengN T a b := le_trans (le_max_left _ _) (le_max_right _ _)

/-- The step displacement $d(b, Tb)$ is bounded above by $N_T(a, b)$. -/
lemma dist_apply_right_le_zhengN [PseudoMetricSpace X] (T : X → X) (a b : X) :
    dist b (T b) ≤ zhengN T a b := le_trans (le_max_right _ _) (le_max_right _ _)

/-- Symmetry of `zhengN T a b` in $a$ and $b$. -/
lemma zhengN_symm [PseudoMetricSpace X] (T : X → X) (a b : X) :
    zhengN T a b = zhengN T b a := by
  simp only [zhengN_apply, dist_comm a b, max_comm (dist a (T a)) (dist b (T b))]

/-- Positivity of `zhengN T a b` whenever $d(a, b) > 0$. -/
lemma zhengN_pos_of_dist_pos [PseudoMetricSpace X] (T : X → X) {a b : X} (h : 0 < dist a b) :
    0 < zhengN T a b := lt_of_lt_of_le h (dist_le_zhengN T a b)

/-- Positivity of `zhengN T a b` whenever $d(a, Ta) > 0$. -/
lemma zhengN_pos_of_dist_apply_left_pos [PseudoMetricSpace X] (T : X → X) {a b : X}
    (h : 0 < dist a (T a)) : 0 < zhengN T a b := lt_of_lt_of_le h (dist_apply_left_le_zhengN T a b)

/-- A self-map $T : X \to X$ on a pseudometric space is a *Zheng–Cai–Wang metric
$(\theta, \varphi)$-contraction* if $\theta \in \Theta_{\mathrm{weak}}$, $\varphi \in \Phi$,
and $\theta(d(Ta, Tb)) \le \varphi(\theta(N_T(a, b)))$ whenever $d(Ta, Tb) > 0$. -/
def IsMetricThetaPhiContraction [PseudoMetricSpace X] (T : X → X) (θ φ : ℝ → ℝ) : Prop :=
  IsWeakThetaFunction θ ∧ IsPhiFunction φ ∧
    ∀ a b : X, 0 < dist (T a) (T b) → θ (dist (T a) (T b)) ≤ φ (θ (zhengN T a b))

/-- Unfolding characterization of `IsMetricThetaPhiContraction T θ φ`. -/
@[grind =]
lemma isMetricThetaPhiContraction_iff [PseudoMetricSpace X] :
    IsMetricThetaPhiContraction T θ φ ↔ IsWeakThetaFunction θ ∧ IsPhiFunction φ ∧
      ∀ a b : X, 0 < dist (T a) (T b) → θ (dist (T a) (T b)) ≤ φ (θ (zhengN T a b)) :=
  Iff.rfl

/-- Extract `IsWeakThetaFunction θ` from a metric $(\theta, \varphi)$-contraction. -/
lemma IsMetricThetaPhiContraction.isWeakTheta [PseudoMetricSpace X]
    (h : IsMetricThetaPhiContraction T θ φ) : IsWeakThetaFunction θ := h.1

/-- Extract `IsPhiFunction φ` from a metric $(\theta, \varphi)$-contraction. -/
lemma IsMetricThetaPhiContraction.isPhi [PseudoMetricSpace X]
    (h : IsMetricThetaPhiContraction T θ φ) : IsPhiFunction φ := h.2.1

/-- Extract the contraction inequality from a metric $(\theta, \varphi)$-contraction. -/
lemma IsMetricThetaPhiContraction.contraction [PseudoMetricSpace X]
    (h : IsMetricThetaPhiContraction T θ φ) {a b : X} (hab : 0 < dist (T a) (T b)) :
    θ (dist (T a) (T b)) ≤ φ (θ (zhengN T a b)) := h.2.2 a b hab

/-- Every existential $\theta$-$\phi$ contraction on a metric space is a metric
$(\theta, \varphi)$-contraction for suitable auxiliary functions $\theta, \varphi$. -/
theorem IsThetaPhiContraction.exists_isMetricThetaPhiContraction [MetricSpace X]
    (h : IsThetaPhiContraction T) : ∃ θ φ, IsMetricThetaPhiContraction T θ φ := by
  obtain ⟨θ, φ, hθ, hφ, hcontr⟩ := h
  refine ⟨θ, φ, hθ.isWeakThetaFunction, hφ, fun a b hab ↦ ?_⟩
  have hd_pos : 0 < dist a b := dist_pos.mpr fun heq ↦ (dist_pos.mp hab) (congrArg T heq)
  exact (hcontr a b hab).trans
    (hφ.le_of_le (hθ.one_lt hd_pos).le (hθ.le_of_le hd_pos (dist_le_zhengN T a b)))

/-- Fixed points of a metric $(\theta, \varphi)$-contraction are unique. -/
theorem IsMetricThetaPhiContraction.eq_of_isFixedPt [MetricSpace X]
    (h : IsMetricThetaPhiContraction T θ φ) {a b : X}
    (ha : IsFixedPt T a) (hb : IsFixedPt T b) : a = b := by
  by_contra hne
  have hpos : 0 < dist (T a) (T b) := by rw [ha.eq, hb.eq]; exact dist_pos.mpr hne
  have hN : zhengN T a b = dist a b := by
    simp only [zhengN_apply, ha.eq, hb.eq, dist_self, max_self, max_eq_left dist_nonneg]
  have hineq := h.contraction hpos
  rw [ha.eq, hb.eq, hN] at hineq
  exact not_lt_of_ge hineq (h.isPhi.apply_lt_self (h.isWeakTheta.one_lt (dist_pos.mpr hne)))

/-- The fixed-point set of a metric $(\theta, \varphi)$-contraction is a subsingleton. -/
theorem IsMetricThetaPhiContraction.fixedPoints_subsingleton [MetricSpace X]
    (h : IsMetricThetaPhiContraction T θ φ) : (fixedPoints T).Subsingleton :=
  fun _ ha _ hb ↦ h.eq_of_isFixedPt ha hb

private lemma step_dist_lt_of_pos [MetricSpace X] (h : IsMetricThetaPhiContraction T θ φ)
    {x : X} (hx : 0 < dist (T x) (T (T x))) : dist (T x) (T (T x)) < dist x (T x) := by
  have hineq := h.contraction hx
  by_contra! hle
  have hN : zhengN T x (T x) = dist (T x) (T (T x)) := by simp only [zhengN_apply, max_eq_right hle]
  rw [hN] at hineq
  exact not_lt_of_ge hineq (h.isPhi.apply_lt_self (h.isWeakTheta.one_lt hx))

private lemma tendsto_dist_iterate_succ [MetricSpace X] (h : IsMetricThetaPhiContraction T θ φ)
    (x₀ : X) : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) := by
  by_cases hfix : ∃ n : ℕ, T^[n] x₀ = T^[n + 1] x₀
  · obtain ⟨N, hN⟩ := hfix
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [iterate_add_of_eq_succ hN k, show N + k + 1 = N + (k + 1) by omega,
      iterate_add_of_eq_succ hN (k + 1), dist_self]
  · push Not at hfix
    have hpos : ∀ n : ℕ, 0 < dist (T^[n] x₀) (T^[n + 1] x₀) := fun n ↦ dist_pos.mpr (hfix n)
    have hstep : ∀ n : ℕ,
        θ (dist (T^[n + 1] x₀) (T^[n + 2] x₀)) ≤ φ (θ (dist (T^[n] x₀) (T^[n + 1] x₀))) :=
      fun n ↦ by
        have hpos' : 0 < dist (T (T^[n] x₀)) (T (T (T^[n] x₀))) := by
          simpa only [← Function.iterate_succ_apply'] using hpos (n + 1)
        have hlt : dist (T^[n + 1] x₀) (T^[n + 2] x₀) < dist (T^[n] x₀) (T^[n + 1] x₀) := by
          simpa only [Function.iterate_succ_apply'] using step_dist_lt_of_pos h hpos'
        have hN : zhengN T (T^[n] x₀) (T^[n + 1] x₀) = dist (T^[n] x₀) (T^[n + 1] x₀) := by
          simp only [zhengN_apply, ← Function.iterate_succ_apply', Nat.succ_eq_add_one]
          rw [max_eq_left hlt.le, max_self]
        simpa only [← Function.iterate_succ_apply', hN] using h.contraction hpos'
    exact tendsto_zero_of_theta_le_phi h.isWeakTheta h.isPhi hpos hstep

private lemma false_of_tendsto_zhengN {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {θ φ : ℝ → ℝ} (h : IsMetricThetaPhiContraction T θ φ) {a b : ℕ → X} {ε : ℝ} (hε : 0 < ε)
    (hT : Tendsto (fun k ↦ dist (T (a k)) (T (b k))) atTop (nhds ε))
    (hN : Tendsto (fun k ↦ zhengN T (a k) (b k)) atTop (nhds ε)) : False := by
  have hev_le : ∀ᶠ k in atTop,
      θ (dist (T (a k)) (T (b k))) ≤ φ (θ (zhengN T (a k) (b k))) := by
    filter_upwards [hT.eventually (lt_mem_nhds hε)] with k hk
    exact h.contraction hk
  have hθ_lhs : Tendsto (fun k ↦ θ (dist (T (a k)) (T (b k)))) atTop (nhds (θ ε)) :=
    (h.isWeakTheta.continuousAt hε).tendsto.comp hT
  have hφ_rhs : Tendsto (fun k ↦ φ (θ (zhengN T (a k) (b k)))) atTop (nhds (φ (θ ε))) :=
    ((h.isPhi.continuousAt_of_one_lt (h.isWeakTheta.one_lt hε)).tendsto.comp
      ((h.isWeakTheta.continuousAt hε).tendsto.comp hN))
  exact not_lt_of_ge (le_of_tendsto_of_tendsto hθ_lhs hφ_rhs hev_le)
    (h.isPhi.apply_lt_self (h.isWeakTheta.one_lt hε))

/-- Every Picard orbit of a metric $(\theta, \varphi)$-contraction is a Cauchy sequence. -/
theorem IsMetricThetaPhiContraction.cauchySeq_iterate [MetricSpace X]
    (h : IsMetricThetaPhiContraction T θ φ) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  have hstep_lim := tendsto_dist_iterate_succ h x₀
  by_contra hcauchy
  obtain ⟨ε, hε, m, n, hmn, hge, hlt⟩ := exists_pair_ge_dist_lt_of_not_cauchySeq hcauchy
  obtain ⟨hdist_mn, hdist_mn_succ, hdm, hdn⟩ :=
    tendsto_dist_pair_of_step_tendsto_zero hstep_lim hmn hge hlt
  have hN_lim : Tendsto (fun k ↦ zhengN T (T^[m k] x₀) (T^[n k] x₀)) atTop (nhds ε) := by
    have heq : (fun k ↦ zhengN T (T^[m k] x₀) (T^[n k] x₀)) =
        fun k ↦ max (dist (T^[m k] x₀) (T^[n k] x₀))
          (max (dist (T^[m k] x₀) (T^[m k + 1] x₀))
            (dist (T^[n k] x₀) (T^[n k + 1] x₀))) := by
      funext k
      simp only [zhengN_apply, ← Function.iterate_succ_apply']
    rw [heq]
    simpa only [max_self, max_eq_left hε.le] using hdist_mn.max (hdm.max hdn)
  have hT_lim : Tendsto (fun k ↦ dist (T (T^[m k] x₀)) (T (T^[n k] x₀))) atTop (nhds ε) := by
    simpa only [← Function.iterate_succ_apply'] using hdist_mn_succ
  exact false_of_tendsto_zhengN h hε hT_lim hN_lim

private lemma isFixedPt_of_tendsto_iterate [MetricSpace X]
    (h : IsMetricThetaPhiContraction T θ φ) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p)) : IsFixedPt T p := by
  by_contra hne
  have hpos : 0 < dist p (T p) := dist_pos.mpr (Ne.symm hne)
  have hp1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (nhds p) :=
    (tendsto_add_atTop_iff_nat 1).mpr hp
  have hdist_tp : Tendsto (fun n ↦ dist (T (T^[n] x₀)) (T p)) atTop (nhds (dist p (T p))) := by
    simp only [← Function.iterate_succ_apply']
    exact hp1.dist tendsto_const_nhds
  have hstep := tendsto_dist_iterate_succ h x₀
  have hdist_p : Tendsto (fun n ↦ dist (T^[n] x₀) p) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hp
  have hN_lim : Tendsto (fun n ↦ zhengN T (T^[n] x₀) p) atTop (nhds (dist p (T p))) := by
    have heq : (fun n ↦ zhengN T (T^[n] x₀) p) =
        fun n ↦ max (dist (T^[n] x₀) p)
          (max (dist (T^[n] x₀) (T^[n + 1] x₀)) (dist p (T p))) := by
      funext n
      simp only [zhengN_apply, ← Function.iterate_succ_apply']
    rw [heq]
    have hmax := hdist_p.max (hstep.max (tendsto_const_nhds (x := dist p (T p))))
    simpa only [max_eq_right hpos.le, max_self] using hmax
  exact false_of_tendsto_zhengN h hpos hdist_tp hN_lim

/-- **Zheng–Cai–Wang Metric $(\theta, \varphi)$-Contraction Theorem**: every metric
$(\theta, \varphi)$-contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem IsMetricThetaPhiContraction.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsMetricThetaPhiContraction T θ φ) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T p := isFixedPt_of_tendsto_iterate h hp
  exact ⟨p, hfp, fun q hq ↦ h.eq_of_isFixedPt hq hfp⟩

/-- Distinguished fixed point of a metric $(\theta, \varphi)$-contraction on a nonempty complete
metric space. -/
noncomputable def IsMetricThetaPhiContraction.fixedPoint [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsMetricThetaPhiContraction T θ φ) : X := h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsMetricThetaPhiContraction.fixedPoint`. -/
lemma IsMetricThetaPhiContraction.fixedPoint_def [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsMetricThetaPhiContraction T θ φ) :
    h.fixedPoint = h.existsUnique_fixedPt.choose := by rfl

/-- `IsMetricThetaPhiContraction.fixedPoint` is a fixed point of $T$. -/
theorem IsMetricThetaPhiContraction.isFixedPt_fixedPoint [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsMetricThetaPhiContraction T θ φ) :
    IsFixedPt T h.fixedPoint := h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsMetricThetaPhiContraction.fixedPoint`. -/
theorem IsMetricThetaPhiContraction.eq_fixedPoint_of_isFixedPt [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsMetricThetaPhiContraction T θ φ) {q : X} (hq : IsFixedPt T q) :
    q = h.fixedPoint := h.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a metric $(\theta, \varphi)$-contraction on a nonempty complete metric
space is a singleton. -/
theorem IsMetricThetaPhiContraction.fixedPoints_eq_singleton [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsMetricThetaPhiContraction T θ φ) : fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hq, fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint⟩

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a metric $(\theta, \varphi)$-contraction
converges to `IsMetricThetaPhiContraction.fixedPoint`. -/
theorem IsMetricThetaPhiContraction.tendsto_iterate [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsMetricThetaPhiContraction T θ φ) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T p := isFixedPt_of_tendsto_iterate h hp
  rwa [← h.eq_fixedPoint_of_isFixedPt hfp]

end MetricThetaPhiContraction

section ThetaPhiWitnesses

open Set Filter Function
open scoped Topology

/-- The natural exponential function `Real.exp` belongs to $\Theta$. -/
theorem isThetaFunction_exp : IsThetaFunction Real.exp := by
  refine isThetaFunction_of_tendsto_nhdsWithin ?_ (fun _ _ _ _ hab ↦ Real.exp_lt_exp.mpr hab)
    ?_ Real.continuous_exp.continuousOn
  · exact fun _ ht ↦ Real.one_lt_exp_iff.mpr ht
  · simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The root-exponential function $t \mapsto \exp(\sqrt{t})$ belongs to $\Theta$. -/
theorem isThetaFunction_exp_sqrt : IsThetaFunction (fun t ↦ Real.exp (Real.sqrt t)) := by
  refine isThetaFunction_of_tendsto_nhdsWithin ?_ ?_ ?_ ?_
  · exact fun _ ht ↦ Real.one_lt_exp_iff.mpr (Real.sqrt_pos.mpr ht)
  · exact fun _ ha _ _ hab ↦ Real.exp_lt_exp.mpr (Real.sqrt_lt_sqrt (le_of_lt ha) hab)
  · have hcont : Continuous (fun t : ℝ ↦ Real.exp (Real.sqrt t)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact (by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (Real.sqrt t))).continuousOn

/-- The function $t \mapsto \sqrt{t} + 1$ belongs to $\Theta$. -/
theorem isThetaFunction_sqrt_add_one : IsThetaFunction (fun t ↦ Real.sqrt t + 1) := by
  refine isThetaFunction_of_tendsto_nhdsWithin ?_ ?_ ?_ ?_
  · intro t ht; change 1 < Real.sqrt t + 1; linarith [Real.sqrt_pos.mpr ht]
  · intro a ha b _ hab; dsimp only; linarith [Real.sqrt_lt_sqrt (le_of_lt ha) hab]
  · have hcont : Continuous (fun t : ℝ ↦ Real.sqrt t + 1) := by fun_prop
    simpa only [Real.sqrt_zero, zero_add] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact (by fun_prop : Continuous (fun t : ℝ ↦ Real.sqrt t + 1)).continuousOn

/-- The natural exponential function `Real.exp` belongs to $\Theta_{\mathrm{weak}}$. -/
theorem isWeakThetaFunction_exp : IsWeakThetaFunction Real.exp :=
  isThetaFunction_exp.isWeakThetaFunction

/-- The root-exponential function $t \mapsto \exp(\sqrt{t})$ belongs to
$\Theta_{\mathrm{weak}}$. -/
theorem isWeakThetaFunction_exp_sqrt : IsWeakThetaFunction (fun t ↦ Real.exp (Real.sqrt t)) :=
  isThetaFunction_exp_sqrt.isWeakThetaFunction

/-- The function $t \mapsto \sqrt{t} + 1$ belongs to $\Theta_{\mathrm{weak}}$. -/
theorem isWeakThetaFunction_sqrt_add_one : IsWeakThetaFunction (fun t ↦ Real.sqrt t + 1) :=
  isThetaFunction_sqrt_add_one.isWeakThetaFunction

/-- The constant function $2$ does not belong to $\Theta_{\mathrm{weak}}$. -/
theorem not_isWeakThetaFunction_const_two : ¬ IsWeakThetaFunction (fun _ : ℝ ↦ (2 : ℝ)) := by
  intro hθ
  have hx : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hlim := hθ.tendsto_one_of_tendsto_zero hx tendsto_one_div_add_atTop_nhds_zero_nat
  have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h21

/-- The identity map on $\mathbb{R}$ does not belong to $\Theta_{\mathrm{weak}}$. -/
theorem not_isWeakThetaFunction_id : ¬ IsWeakThetaFunction id := by
  intro hθ
  have hlt : (1 : ℝ) < id (1 / 2 : ℝ) := hθ.one_lt (by norm_num)
  norm_num at hlt

/-- The shifted exponential $t \mapsto \exp(t) + 1$ does not belong to
$\Theta_{\mathrm{weak}}$. -/
theorem not_isWeakThetaFunction_exp_add_one :
    ¬ IsWeakThetaFunction (fun t ↦ Real.exp t + 1) := by
  intro hθ
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have ha_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := hθ.tendsto_one_of_tendsto_zero ha_pos ha_tend
  have h2 : Tendsto (fun n : ℕ ↦ Real.exp (1 / ((n : ℝ) + 1)) + 1) atTop (nhds 2) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp t + 1) := by fun_prop
    simpa [Function.comp_def, one_add_one_eq_two] using (hcont.tendsto 0).comp ha_tend
  have heq : (1 : ℝ) = 2 := tendsto_nhds_unique h1 h2
  norm_num at heq

/-- The constant function $2$ does not belong to $\Theta$. -/
theorem not_isThetaFunction_const_two : ¬ IsThetaFunction (fun _ : ℝ ↦ (2 : ℝ)) :=
  fun hθ ↦ not_isWeakThetaFunction_const_two hθ.isWeakThetaFunction

/-- The identity map on $\mathbb{R}$ does not belong to $\Theta$. -/
theorem not_isThetaFunction_id : ¬ IsThetaFunction id :=
  fun hθ ↦ not_isWeakThetaFunction_id hθ.isWeakThetaFunction

/-- The shifted exponential $t \mapsto \exp(t) + 1$ does not belong to $\Theta$. -/
theorem not_isThetaFunction_exp_add_one : ¬ IsThetaFunction (fun t ↦ Real.exp t + 1) :=
  fun hθ ↦ not_isWeakThetaFunction_exp_add_one hθ.isWeakThetaFunction

/-- For every $\alpha \in (0, 1)$, $t \mapsto t^\alpha$ belongs to $\Phi$. -/
theorem isPhiFunction_rpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsPhiFunction (fun t : ℝ ↦ t ^ α) := by
  refine ⟨fun t ht ↦ Real.one_le_rpow ht hα₀.le,
    fun x hx y _ hxy ↦ Real.rpow_le_rpow (zero_le_one.trans hx) hxy hα₀.le,
    fun t ht ↦ ?_, ?_⟩
  · have hiter : ∀ n : ℕ, ((fun s : ℝ ↦ s ^ α)^[n]) t = t ^ (α ^ n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, ← Real.rpow_mul (zero_le_one.trans ht.le),
          ← pow_succ]
    simp_rw [hiter]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hα₀.le hα₁
    have hcont : ContinuousAt (fun p : ℝ ↦ t ^ p) 0 :=
      Real.continuousAt_const_rpow (by linarith [mem_Ioi.mp ht] : t ≠ 0)
    simpa [Function.comp_def] using hcont.tendsto.comp hpow
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (by linarith [mem_Ici.mp hx] : x ≠ 0)

/-- For every $c \in [0, 1)$, $t \mapsto c t + (1 - c)$ belongs to $\Phi$. -/
theorem isPhiFunction_linear {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    IsPhiFunction (fun t : ℝ ↦ c * t + (1 - c)) := by
  refine ⟨fun t ht ↦ ?_, fun x _ y _ hxy ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · rw [mem_Ici] at ht ⊢; nlinarith
  · nlinarith
  · have hiter : ∀ n : ℕ, ((fun s : ℝ ↦ c * s + (1 - c))^[n]) t = c ^ n * (t - 1) + 1 :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply', ih]; ring
    simp_rw [hiter]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).mul_const (t - 1)).add_const 1
  · exact (by fun_prop : Continuous (fun t : ℝ ↦ c * t + (1 - c))).continuousOn

/-- The affine midpoint map $t \mapsto (t + 1) / 2$ belongs to $\Phi$. -/
theorem isPhiFunction_add_one_div_two : IsPhiFunction (fun t ↦ (t + 1) / 2) :=
  (isPhiFunction_linear (c := 1 / 2) (by norm_num) (by norm_num)).congr fun t _ ↦ by ring

/-- The identity map on $\mathbb{R}$ does not belong to $\Phi$. -/
theorem not_isPhiFunction_id : ¬ IsPhiFunction id := fun hφ ↦
  lt_irrefl (2 : ℝ) (hφ.apply_lt_self one_lt_two)

/-- The constant map $t \mapsto 2$ does not belong to $\Phi$. -/
theorem not_isPhiFunction_const_two : ¬ IsPhiFunction (fun _ ↦ 2) := fun hφ ↦ by
  have h1 : (2 : ℝ) = 1 := hφ.map_one
  norm_num at h1

/-- Non-emptiness witness for `IsWeakThetaFunction`. -/
theorem exists_isWeakThetaFunction :
    ∃ θ : ℝ → ℝ, IsWeakThetaFunction θ := ⟨Real.exp, isWeakThetaFunction_exp⟩

/-- Non-triviality witness showing not every real function lies in `IsWeakThetaFunction`. -/
theorem exists_not_isWeakThetaFunction :
    ∃ θ : ℝ → ℝ, ¬ IsWeakThetaFunction θ := ⟨id, not_isWeakThetaFunction_id⟩

/-- Non-emptiness witness for `IsThetaFunction`. -/
theorem exists_isThetaFunction :
    ∃ θ : ℝ → ℝ, IsThetaFunction θ := ⟨Real.exp, isThetaFunction_exp⟩

/-- Non-triviality witness showing not every real function lies in `IsThetaFunction`. -/
theorem exists_not_isThetaFunction :
    ∃ θ : ℝ → ℝ, ¬ IsThetaFunction θ := ⟨id, not_isThetaFunction_id⟩

/-- Non-emptiness witness for `IsPhiFunction`. -/
theorem exists_isPhiFunction :
    ∃ φ : ℝ → ℝ, IsPhiFunction φ := ⟨fun t ↦ (t + 1) / 2, isPhiFunction_add_one_div_two⟩

/-- Non-triviality witness showing not every real function lies in `IsPhiFunction`. -/
theorem exists_not_isPhiFunction :
    ∃ φ : ℝ → ℝ, ¬ IsPhiFunction φ := ⟨id, not_isPhiFunction_id⟩

end ThetaPhiWitnesses

end PaperLib.FixedPoint

namespace PaperLib.ContractingWith

open scoped NNReal

/-- Bridge from Banach contractions to $\theta$-$\phi$ contractions: every `ContractingWith K T`
on a metric space is a $\theta$-$\phi$ contraction with $\theta = \exp$ and
$\varphi(t) = t^{\max(K, 1/2)}$. -/
theorem isThetaPhiContraction {X : Type*} {T : X → X} [MetricSpace X] {K : ℝ≥0}
    (hT : ContractingWith K T) : PaperLib.FixedPoint.IsThetaPhiContraction T := by
  let c : ℝ := max (K : ℝ) (1 / 2)
  have hc₀ : 0 < c := lt_max_of_lt_right (by norm_num)
  have hc₁ : c < 1 := max_lt (NNReal.coe_lt_one.mpr hT.1) (by norm_num)
  refine ⟨Real.exp, fun t : ℝ ↦ t ^ c, PaperLib.FixedPoint.isThetaFunction_exp,
    PaperLib.FixedPoint.isPhiFunction_rpow hc₀ hc₁, fun x y _ ↦ ?_⟩
  have hle : dist (T x) (T y) ≤ c * dist x y :=
    (hT.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  calc Real.exp (dist (T x) (T y))
      ≤ Real.exp (c * dist x y) := Real.exp_le_exp.mpr hle
    _ = Real.exp (dist x y * c) := by ring_nf
    _ = (Real.exp (dist x y)) ^ c := Real.exp_mul (dist x y) c

end PaperLib.ContractingWith

namespace PaperLib.FixedPoint

section ThetaPhiContractionWitnesses

open scoped NNReal

/-- The halving map $x \mapsto x / 2$ on $\mathbb{R}$ is a $\theta$-$\phi$ contraction. -/
theorem isThetaPhiContraction_half : IsThetaPhiContraction (fun x : ℝ ↦ x / 2) := by
  have hcw : ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ x / 2) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_cast
  exact PaperLib.ContractingWith.isThetaPhiContraction hcw

/-- The identity map on $\mathbb{R}$ is not a $\theta$-$\phi$ contraction. -/
theorem not_isThetaPhiContraction_id : ¬ IsThetaPhiContraction (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (Function.isFixedPt_id 0) (Function.isFixedPt_id 1))

/-- Non-vacuity witness: there exists a `Nontrivial` complete metric space and a
$\theta$-$\phi$ contraction on it. -/
theorem exists_nontrivial_isThetaPhiContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsThetaPhiContraction X m.toPseudoMetricSpace T :=
  ⟨ℝ, inferInstance, fun x ↦ x / 2, inferInstance, inferInstance, isThetaPhiContraction_half⟩

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ that is not a $\theta$-$\phi$
contraction. -/
theorem exists_not_isThetaPhiContraction : ∃ T : ℝ → ℝ, ¬ IsThetaPhiContraction T :=
  ⟨id, not_isThetaPhiContraction_id⟩

/-- Concrete witness on $\mathbb{R}$: $x \mapsto x / 2$ is a metric $(\theta, \varphi)$-contraction
for $\theta = \exp$ and $\varphi(t) = t^{1/2}$. -/
theorem isMetricThetaPhiContraction_half_exp_rpow :
    IsMetricThetaPhiContraction (fun x : ℝ ↦ x / 2) Real.exp (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) := by
  refine ⟨isWeakThetaFunction_exp, isPhiFunction_rpow (by norm_num) (by norm_num), fun a b _ ↦ ?_⟩
  have hdist : dist (a / 2) (b / 2) ≤ zhengN (fun x : ℝ ↦ x / 2) a b / 2 := by
    have hhalf : dist (a / 2) (b / 2) = dist a b / 2 := by
      rw [Real.dist_eq, Real.dist_eq, show a / 2 - b / 2 = (a - b) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hhalf]
    exact div_le_div_of_nonneg_right (dist_le_zhengN _ a b) (by norm_num)
  have hrhs : (Real.exp (zhengN (fun x : ℝ ↦ x / 2) a b)) ^ (1 / 2 : ℝ) =
      Real.exp (zhengN (fun x : ℝ ↦ x / 2) a b / 2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
  change Real.exp (dist (a / 2) (b / 2)) ≤ (Real.exp (zhengN (fun x : ℝ ↦ x / 2) a b)) ^ (1 / 2 : ℝ)
  rw [hrhs]
  exact Real.exp_le_exp.mpr hdist

/-- The distinguished fixed point of `x ↦ x / 2` on $\mathbb{R}$ is $0$. -/
theorem fixedPoint_half_exp_rpow_eq_zero :
    isMetricThetaPhiContraction_half_exp_rpow.fixedPoint = 0 := by
  refine (isMetricThetaPhiContraction_half_exp_rpow.eq_fixedPoint_of_isFixedPt ?_).symm
  change (0 : ℝ) / 2 = 0
  norm_num

end ThetaPhiContractionWitnesses

end PaperLib.FixedPoint
