module

public import PaperLib.Dynamics.Flow.ChainTransitivity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Continuous-Gauge Chain Recurrence and Open-Domain Maximal ODE Flows

This module develops continuous-gauge Conley chain recurrence on metric spaces and proof-binder-free
maximal local flows of autonomous vector fields on open subsets of normed spaces under standard Lean
axioms:

1. **Continuous-gauge chains, chain recurrence, and chain equivalence (`Flow.IsGaugeChain`,
   `Flow.IsChainRecurrent`, `Flow.chainRecurrentSet`, `Flow.ChainTransitiveRel`,
   `Flow.chainTransitiveComponent`)**:
   $(\varepsilon, T)$-chains with continuous positive gauge $\varepsilon : X \to (0, \infty)$,
   strict-jump equivalence, concatenation, cycle rotation, cycle splicing, symmetry and
   transitivity of chain equivalence on the chain-recurrent set, and flow invariance and closedness
   of `Flow.chainRecurrentSet` for continuous flows `Flow ℝ X`.
2. **Open-domain maximal local flows and completeness (`ODE.localFlowDomain`, `ODE.localFlow`,
   `ODE.IsCompleteOn`, `ODE.completeFlow`)**:
   proof-binder-free maximal local flow of an autonomous vector field $X : E \to E$ on an open
   subset $U \subseteq E$, openness of `ODE.localFlowDomain`, maximal open-interval solution
   uniqueness, finite-time compact escape, domain-aware group law and inversion, joint $C^l$
   regularity, global-curve completeness criterion, bundled `Flow ℝ U`, and time-direction
   Fréchet derivative pushforward.

## Main declarations

* `Flow.IsGaugeChain`, `Flow.IsChainRecurrent`, `Flow.chainRecurrentSet`,
  `Flow.ChainTransitiveRel`, `Flow.chainTransitiveComponent`
* `Flow.isChainRecurrent_iff_strict`, `Flow.chainTransitiveRel_iff_strict`,
  `Flow.equivalence_chainTransitiveRel_subtype`, `Flow.isInvariant_chainRecurrentSet`,
  `Flow.isClosed_chainRecurrentSet`, `Flow.chainTransitiveRel_flow_self`,
  `Flow.isInvariant_chainTransitiveComponent`
* `ODE.localFlowDomain`, `ODE.localFlow`, `ODE.isOpen_localFlowDomain`,
  `ODE.hasDerivAt_localFlow`, `ODE.subset_localFlowDomain_and_eqOn_of_solution`,
  `ODE.eventually_localFlow_notMem_of_bddAbove`, `ODE.localFlow_add`,
  `ODE.localFlow_neg_localFlow`, `ODE.contDiffOn_localFlow`
* `ODE.IsCompleteOn`, `ODE.isCompleteOn_of_forall_exists_solution`, `ODE.completeFlow`,
  `ODE.fderiv_localFlow_one_zero`

## References

* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Metric Real Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology

/-! ### Part 1: Metric-space continuous-gauge chains (`namespace Flow`) -/

namespace Flow

section GaugeChains

variable {X : Type*} [MetricSpace X]

/-- An $(\varepsilon, T)$-gauge chain of length $m \ge 1$ under $\varphi : \mathbb{R} \to X \to X$
for a gauge function $\varepsilon : X \to \mathbb{R}$ and minimum step duration $T \in \mathbb{R}$:
for every $i < m$, `T ≤ times i` and
`dist (φ (times i) (pts i)) (pts (i + 1)) ≤ ε (φ (times i) (pts i))`. -/
def IsGaugeChain (φ : ℝ → X → X) (ε : X → ℝ) (T : ℝ) (m : ℕ)
    (pts : ℕ → X) (times : ℕ → ℝ) : Prop :=
  1 ≤ m ∧ ∀ i < m, T ≤ times i ∧
    dist (φ (times i) (pts i)) (pts (i + 1)) ≤ ε (φ (times i) (pts i))

/-- Definitional equality for `Flow.IsGaugeChain`. -/
lemma isGaugeChain_def (φ : ℝ → X → X) (ε : X → ℝ) (T : ℝ) (m : ℕ)
    (pts : ℕ → X) (times : ℕ → ℝ) :
    IsGaugeChain φ ε T m pts times ↔
      1 ≤ m ∧ ∀ i < m, T ≤ times i ∧
        dist (φ (times i) (pts i)) (pts (i + 1)) ≤ ε (φ (times i) (pts i)) := Iff.rfl

/-- Characterization of `Flow.IsGaugeChain`. -/
@[simp, grind =]
lemma isGaugeChain_iff {φ : ℝ → X → X} {ε : X → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} :
    IsGaugeChain φ ε T m pts times ↔
      1 ≤ m ∧ ∀ i < m, T ≤ times i ∧
        dist (φ (times i) (pts i)) (pts (i + 1)) ≤ ε (φ (times i) (pts i)) := Iff.rfl

/-- Length positivity projection for `Flow.IsGaugeChain`. -/
lemma IsGaugeChain.one_le {φ : ℝ → X → X} {ε : X → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsGaugeChain φ ε T m pts times) :
    1 ≤ m := h.1

/-- Step-duration lower bound projection for `Flow.IsGaugeChain`. -/
lemma IsGaugeChain.le_time {φ : ℝ → X → X} {ε : X → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsGaugeChain φ ε T m pts times)
    {i : ℕ} (hi : i < m) :
    T ≤ times i := (h.2 i hi).1

/-- Jump-error bound projection for `Flow.IsGaugeChain`. -/
lemma IsGaugeChain.dist_le {φ : ℝ → X → X} {ε : X → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsGaugeChain φ ε T m pts times)
    {i : ℕ} (hi : i < m) :
    dist (φ (times i) (pts i)) (pts (i + 1)) ≤ ε (φ (times i) (pts i)) := (h.2 i hi).2

/-- Monotonicity of `Flow.IsGaugeChain` in the gauge function and minimum step time. -/
theorem IsGaugeChain.mono {φ : ℝ → X → X} {ε ε' : X → ℝ} {T T' : ℝ} {m : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsGaugeChain φ ε T m pts times)
    (hε : ∀ x, ε x ≤ ε' x) (hT : T' ≤ T) :
    IsGaugeChain φ ε' T' m pts times :=
  ⟨h.one_le, fun _ hi ↦ ⟨hT.trans (h.le_time hi), (h.dist_le hi).trans (hε _)⟩⟩

/-- Concatenation of two matching $(\varepsilon, T)$-gauge chains via `Flow.appendPts` and
`Flow.appendTimes`. -/
theorem IsGaugeChain.append {φ : ℝ → X → X} {ε : X → ℝ} {T : ℝ} {m₁ m₂ : ℕ}
    {pts₁ pts₂ : ℕ → X} {times₁ times₂ : ℕ → ℝ}
    (h₁ : IsGaugeChain φ ε T m₁ pts₁ times₁)
    (h₂ : IsGaugeChain φ ε T m₂ pts₂ times₂)
    (hjoin : pts₁ m₁ = pts₂ 0) :
    IsGaugeChain φ ε T (m₁ + m₂) (appendPts m₁ pts₁ pts₂) (appendTimes m₁ times₁ times₂) := by
  refine ⟨by have := h₁.one_le; omega, fun i hi ↦ ?_⟩
  by_cases hin : i < m₁
  · have hi1 : i + 1 ≤ m₁ := hin
    simp only [appendTimes_apply, hin, ↓reduceIte, appendPts_apply, hin.le, hi1]
    exact ⟨h₁.le_time hin, h₁.dist_le hin⟩
  · have hj : i - m₁ < m₂ := by omega
    have hnot1 : ¬ i + 1 ≤ m₁ := by omega
    have hsub1 : i + 1 - m₁ = i - m₁ + 1 := by omega
    simp only [appendTimes_apply, hin, ↓reduceIte]
    by_cases heq : i = m₁
    · subst heq
      have hnot_succ : ¬ i + 1 ≤ i := by omega
      simp only [appendPts_apply, le_refl, ↓reduceIte, hnot_succ, Nat.sub_self,
        add_tsub_cancel_left]
      rw [hjoin]
      exact ⟨h₂.le_time h₂.one_le, h₂.dist_le h₂.one_le⟩
    · have hnot0 : ¬ i ≤ m₁ := by omega
      simp only [appendPts_apply, hnot0, ↓reduceIte, hnot1, hsub1]
      exact ⟨h₂.le_time hj, h₂.dist_le hj⟩

/-- Rotating the point sequence of a closed chain of length $m$ so that index $k$ becomes $0$. -/
def rotatePts {Y : Type*} (m k : ℕ) (pts : ℕ → Y) (i : ℕ) : Y :=
  if i = m then pts k else pts ((i + k) % m)

/-- Evaluation of `Flow.rotatePts`. -/
@[simp, grind =]
lemma rotatePts_apply {Y : Type*} (m k : ℕ) (pts : ℕ → Y) (i : ℕ) :
    rotatePts m k pts i = if i = m then pts k else pts ((i + k) % m) := by rfl

/-- Definitional equality for `Flow.rotatePts`. -/
lemma rotatePts_def {Y : Type*} (m k : ℕ) (pts : ℕ → Y) :
    rotatePts m k pts = fun i ↦ if i = m then pts k else pts ((i + k) % m) :=
  funext (rotatePts_apply m k pts)

/-- Rotating the step-time sequence of a closed chain of length $m$ at index $k$. -/
def rotateTimes (m k : ℕ) (times : ℕ → ℝ) (i : ℕ) : ℝ :=
  times ((i + k) % m)

/-- Evaluation of `Flow.rotateTimes`. -/
@[simp, grind =]
lemma rotateTimes_apply (m k : ℕ) (times : ℕ → ℝ) (i : ℕ) :
    rotateTimes m k times i = times ((i + k) % m) := by rfl

/-- Definitional equality for `Flow.rotateTimes`. -/
lemma rotateTimes_def (m k : ℕ) (times : ℕ → ℝ) :
    rotateTimes m k times = fun i ↦ times ((i + k) % m) :=
  funext (rotateTimes_apply m k times)

/-- Cycle rotation of a closed $(\varepsilon, T)$-gauge chain at `k ≤ m`: the rotated chain runs
from `pts k` to `pts k` and visits `pts 0` at index `m - k`. -/
theorem IsGaugeChain.rotate {φ : ℝ → X → X} {ε : X → ℝ} {T : ℝ} {m k : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ}
    (h : IsGaugeChain φ ε T m pts times) (hclosed : pts m = pts 0) (hk : k ≤ m) :
    IsGaugeChain φ ε T m (rotatePts m k pts) (rotateTimes m k times) ∧
      rotatePts m k pts 0 = pts k ∧ rotatePts m k pts m = pts k ∧
      m - k ≤ m ∧ rotatePts m k pts (m - k) = pts 0 := by
  have hm_pos : 0 < m := h.one_le
  have hrot0 : rotatePts m k pts 0 = pts k := by
    have hm0 : (0 : ℕ) ≠ m := hm_pos.ne
    simp only [rotatePts_apply, hm0, ↓reduceIte, zero_add]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.mod_self, hclosed]
    · rw [Nat.mod_eq_of_lt hlt]
  have hrotm : rotatePts m k pts m = pts k := by simp
  have hrot_mk : rotatePts m k pts (m - k) = pts 0 := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.sub_zero, hrotm]
    · have hne : m - k ≠ m := by omega
      have hadd : m - k + k = m := Nat.sub_add_cancel hk
      simp [hne, hadd]
  refine ⟨⟨h.one_le, fun i hi ↦ ?_⟩, hrot0, hrotm, Nat.sub_le m k, hrot_mk⟩
  have hmod_lt : (i + k) % m < m := Nat.mod_lt _ hm_pos
  have hne_i : i ≠ m := hi.ne
  simp only [rotateTimes_apply, rotatePts_apply, hne_i, ↓reduceIte]
  refine ⟨h.le_time hmod_lt, ?_⟩
  have hstep := h.dist_le hmod_lt
  by_cases hi1 : i + 1 = m
  · simp only [hi1, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      have hik_eq : (i + 0) % m + 1 = m := by
        rw [add_zero, Nat.mod_eq_of_lt hi, hi1]
      rwa [hik_eq, hclosed] at hstep
    · rcases eq_or_lt_of_le hk with hkm | hlt
      · subst hkm
        have hik_eq : (i + k) % k + 1 = k := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi, hi1]
        rwa [hik_eq] at hstep
      · have hik_eq : (i + k) % m + 1 = k := by
          have heq_sum : i + k = m + (k - 1) := by omega
          rw [heq_sum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rwa [hik_eq] at hstep
  · simp only [hi1, ↓reduceIte]
    have hmod_succ : (i + 1 + k) % m = ((i + k) % m + 1) % m := by
      have hcomm : i + 1 + k = i + k + 1 := by omega
      rw [hcomm, ← Nat.mod_add_mod]
    rw [hmod_succ]
    rcases Nat.lt_or_eq_of_le (Nat.add_one_le_of_lt hmod_lt) with hlt | heq
    · rwa [Nat.mod_eq_of_lt hlt]
    · have hpts_eq : pts (((i + k) % m + 1) % m) = pts ((i + k) % m + 1) := by
        rw [heq, Nat.mod_self, ← hclosed]
      rwa [hpts_eq]

/-- Cycle splicing of two closed $(\varepsilon, T)$-gauge chains: if chain $1$ is a cycle through
$p$ visiting $q$ at $k_1 \le m_1$ and chain $2$ is a cycle through $q$ visiting $r$ at
$k_2 \le m_2$, rotating chain $1$ at $k_1$, appending chain $2$, and rotating back yields a
cycle through $p$ visiting $r$. -/
theorem IsGaugeChain.splice {φ : ℝ → X → X} {ε : X → ℝ} {T : ℝ} {m₁ m₂ k₁ k₂ : ℕ}
    {pts₁ pts₂ : ℕ → X} {times₁ times₂ : ℕ → ℝ} {p q r : X}
    (h₁ : IsGaugeChain φ ε T m₁ pts₁ times₁) (h0₁ : pts₁ 0 = p) (hm₁ : pts₁ m₁ = p)
    (hk₁ : k₁ ≤ m₁) (hq₁ : pts₁ k₁ = q)
    (h₂ : IsGaugeChain φ ε T m₂ pts₂ times₂) (h0₂ : pts₂ 0 = q) (hm₂ : pts₂ m₂ = q)
    (hk₂ : k₂ ≤ m₂) (hr₂ : pts₂ k₂ = r) :
    ∃ m pts times, IsGaugeChain φ ε T m pts times ∧
      pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = r := by
  obtain ⟨hrot₁, hrot₁_0, hrot₁_m, hmk₁_le, hrot₁_mk⟩ :=
    h₁.rotate (hm₁.trans h0₁.symm) hk₁
  have hjoin : rotatePts m₁ k₁ pts₁ m₁ = pts₂ 0 := by rw [hrot₁_m, hq₁, h0₂]
  have happ := hrot₁.append h₂ hjoin
  have happ_0 : appendPts m₁ (rotatePts m₁ k₁ pts₁) pts₂ 0 = q := by
    rw [appendPts_of_le _ _ (Nat.zero_le m₁), hrot₁_0, hq₁]
  have happ_end : appendPts m₁ (rotatePts m₁ k₁ pts₁) pts₂ (m₁ + m₂) = q := by
    rw [appendPts_add_of_pos m₁ _ _ h₂.one_le, hm₂]
  have hp_idx_le : m₁ - k₁ ≤ m₁ + m₂ := hmk₁_le.trans (Nat.le_add_right m₁ m₂)
  have happ_p : appendPts m₁ (rotatePts m₁ k₁ pts₁) pts₂ (m₁ - k₁) = p := by
    rw [appendPts_of_le _ _ hmk₁_le, hrot₁_mk, h0₁]
  obtain ⟨hfinal, hf0, hfm, -, hback⟩ :=
    happ.rotate (happ_end.trans happ_0.symm) hp_idx_le
  refine ⟨m₁ + m₂, _, _, hfinal, hf0.trans happ_p, hfm.trans happ_p, ?_⟩
  by_cases hk₂0 : k₂ = 0
  · subst hk₂0
    have hqr : q = r := h0₂.symm.trans hr₂
    refine ⟨m₁ + m₂ - (m₁ - k₁), Nat.sub_le _ _, ?_⟩
    rw [hback, happ_0, hqr]
  · have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero hk₂0
    let idx : ℕ := k₁ + k₂
    have hidx_le : idx ≤ m₁ + m₂ := Nat.add_le_add hk₁ hk₂
    refine ⟨idx, hidx_le, ?_⟩
    rcases eq_or_lt_of_le hk₂ with rfl | hk₂_lt
    · by_cases hidx_eq : idx = m₁ + k₂
      · have hk₁_eq : k₁ = m₁ := by dsimp only [idx] at hidx_eq; omega
        have hpq : p = q := by rw [← hm₁, ← hk₁_eq, hq₁]
        have hqr : q = r := hm₂.symm.trans hr₂
        rw [hidx_eq, hfm, happ_p, hpq, hqr]
      · simp only [rotatePts_apply, hidx_eq, ↓reduceIte]
        have hsum : idx + (m₁ - k₁) = m₁ + k₂ := by
          dsimp only [idx]
          calc k₁ + k₂ + (m₁ - k₁) = k₁ + (m₁ - k₁) + k₂ := by omega
            _ = m₁ + k₂ := by rw [Nat.add_sub_of_le hk₁]
        rw [hsum, Nat.mod_self, happ_0, hm₂.symm.trans hr₂]
    · have hidx_ne : idx ≠ m₁ + m₂ := by dsimp only [idx]; omega
      simp only [rotatePts_apply, hidx_ne, ↓reduceIte]
      have hsum : idx + (m₁ - k₁) = m₁ + k₂ := by
        dsimp only [idx]
        calc k₁ + k₂ + (m₁ - k₁) = k₁ + (m₁ - k₁) + k₂ := by omega
          _ = m₁ + k₂ := by rw [Nat.add_sub_of_le hk₁]
      have hlt : m₁ + k₂ < m₁ + m₂ := Nat.add_lt_add_left hk₂_lt m₁
      rw [hsum, Nat.mod_eq_of_lt hlt, appendPts_add_of_pos m₁ _ _ hk₂_pos, hr₂]

/-- A point $p \in X$ is continuous-gauge chain recurrent under $\varphi : \mathbb{R} \to X \to X$
if for every $T > 0$ and every continuous function $\varepsilon : X \to \mathbb{R}$ with
$\forall x, 0 < \varepsilon(x)$, there exists an $(\varepsilon, T)$-gauge chain from $p$ to $p$. -/
def IsChainRecurrent (φ : ℝ → X → X) (p : X) : Prop :=
  ∀ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
    ∃ m pts times, IsGaugeChain φ ε T m pts times ∧ pts 0 = p ∧ pts m = p

/-- Definitional equality for `Flow.IsChainRecurrent`. -/
lemma isChainRecurrent_def (φ : ℝ → X → X) (p : X) :
    IsChainRecurrent φ p ↔
      ∀ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
        ∃ m pts times, IsGaugeChain φ ε T m pts times ∧ pts 0 = p ∧ pts m = p := Iff.rfl

/-- Characterization of `Flow.IsChainRecurrent`. -/
@[simp, grind =]
lemma isChainRecurrent_iff {φ : ℝ → X → X} {p : X} :
    IsChainRecurrent φ p ↔
      ∀ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
        ∃ m pts times, IsGaugeChain φ ε T m pts times ∧ pts 0 = p ∧ pts m = p := Iff.rfl

/-- The continuous-gauge chain-recurrent set
$\{p \in X \mid \mathrm{IsChainRecurrent}\ \varphi\ p\}$ of $\varphi$. -/
def chainRecurrentSet (φ : ℝ → X → X) : Set X :=
  {p | IsChainRecurrent φ p}

/-- Membership characterization for `Flow.chainRecurrentSet`. -/
@[simp, grind =]
lemma mem_chainRecurrentSet_iff {φ : ℝ → X → X} {p : X} :
    p ∈ chainRecurrentSet φ ↔ IsChainRecurrent φ p := Iff.rfl

/-- Definitional equality for `Flow.chainRecurrentSet`. -/
lemma chainRecurrentSet_def (φ : ℝ → X → X) :
    chainRecurrentSet φ = {p | IsChainRecurrent φ p} := by rfl

/-- Equivalence of `Flow.IsChainRecurrent` with strict `< ε` jumps. -/
theorem isChainRecurrent_iff_strict {φ : ℝ → X → X} {p : X} :
    IsChainRecurrent φ p ↔
      ∀ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
        ∃ (m : ℕ) (pts : ℕ → X) (times : ℕ → ℝ), 1 ≤ m ∧
          (∀ i < m, T ≤ times i ∧
            dist (φ (times i) (pts i)) (pts (i + 1)) < ε (φ (times i) (pts i))) ∧
          pts 0 = p ∧ pts m = p := by
  constructor
  · intro hp T hT ε hε_cont hε_pos
    obtain ⟨m, pts, times, hch, h0, hm⟩ :=
      hp T hT (fun x ↦ ε x / 2) (hε_cont.div_const 2) (fun x ↦ half_pos (hε_pos x))
    refine ⟨m, pts, times, hch.one_le, fun i hi ↦ ⟨hch.le_time hi, ?_⟩, h0, hm⟩
    exact (hch.dist_le hi).trans_lt (half_lt_self (hε_pos _))
  · intro hp T hT ε hε_cont hε_pos
    obtain ⟨m, pts, times, hm1, hsteps, h0, hm⟩ := hp T hT ε hε_cont hε_pos
    exact ⟨m, pts, times, ⟨hm1, fun i hi ↦ ⟨(hsteps i hi).1, (hsteps i hi).2.le⟩⟩, h0, hm⟩

/-- Every forward-stationary point ($\forall t \ge 0,\ \varphi(t, p) = p$) is chain recurrent. -/
theorem isChainRecurrent_of_stationary {φ : ℝ → X → X} {p : X}
    (hp : ∀ t ≥ 0, φ t p = p) :
    IsChainRecurrent φ p := by
  intro T hT ε _ hε_pos
  refine ⟨1, fun _ ↦ p, fun _ ↦ T, ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, ?_⟩⟩, rfl, rfl⟩
  rw [hp T hT.le, dist_self]
  exact (hε_pos p).le

/-- Every periodic point of a continuous flow `φ : Flow ℝ X` is chain recurrent. -/
theorem isChainRecurrent_of_periodic (φ : Flow ℝ X) {p : X} {P : ℝ}
    (hP : 0 < P) (hp : φ P p = p) :
    IsChainRecurrent φ p := by
  intro T _ ε _ hε_pos
  obtain ⟨k, hk⟩ := exists_nat_ge (T / P)
  let m : ℕ := max 1 k
  have hm_ge : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 k
  have ht : T ≤ (m : ℝ) * P := by
    have := (div_le_iff₀ hP).mp (hk.trans hm_ge)
    linarith
  have hper : ∀ n : ℕ, φ ((n : ℝ) * P) p = p := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, φ.map_add, ih, hp]
  refine ⟨1, fun _ ↦ p, fun _ ↦ (m : ℝ) * P, ⟨le_rfl, fun _ _ ↦ ⟨ht, ?_⟩⟩, rfl, rfl⟩
  rw [hper m, dist_self]
  exact (hε_pos p).le

/-- Continuous-gauge chain equivalence $p \sim q$ under $\varphi$: both $p$ and $q$ are chain
recurrent, and there exists $T > 0$ such that for every continuous positive gauge
$\varepsilon : X \to (0, \infty)$ there is a closed $(\varepsilon, T)$-gauge chain through $p$
visiting $q$. -/
def ChainTransitiveRel (φ : ℝ → X → X) (p q : X) : Prop :=
  IsChainRecurrent φ p ∧ IsChainRecurrent φ q ∧
    ∃ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∃ m pts times, IsGaugeChain φ ε T m pts times ∧
        pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q

/-- Definitional equality for `Flow.ChainTransitiveRel`. -/
lemma chainTransitiveRel_def (φ : ℝ → X → X) (p q : X) :
    ChainTransitiveRel φ p q ↔
      IsChainRecurrent φ p ∧ IsChainRecurrent φ q ∧
        ∃ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
          ∃ m pts times, IsGaugeChain φ ε T m pts times ∧
            pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q := Iff.rfl

/-- Characterization of `Flow.ChainTransitiveRel`. -/
@[simp, grind =]
lemma chainTransitiveRel_iff {φ : ℝ → X → X} {p q : X} :
    ChainTransitiveRel φ p q ↔
      IsChainRecurrent φ p ∧ IsChainRecurrent φ q ∧
        ∃ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
          ∃ m pts times, IsGaugeChain φ ε T m pts times ∧
            pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q := Iff.rfl

/-- The chain-transitive component $\{q \in X \mid \mathrm{ChainTransitiveRel}\ \varphi\ p\ q\}$
of $p$. -/
def chainTransitiveComponent (φ : ℝ → X → X) (p : X) : Set X :=
  {q | ChainTransitiveRel φ p q}

/-- Membership characterization for `Flow.chainTransitiveComponent`. -/
@[simp, grind =]
lemma mem_chainTransitiveComponent_iff {φ : ℝ → X → X} {p q : X} :
    q ∈ chainTransitiveComponent φ p ↔ ChainTransitiveRel φ p q := Iff.rfl

/-- Definitional equality for `Flow.chainTransitiveComponent`. -/
lemma chainTransitiveComponent_def (φ : ℝ → X → X) (p : X) :
    chainTransitiveComponent φ p = {q | ChainTransitiveRel φ p q} := by rfl

/-- Equivalence of `Flow.ChainTransitiveRel` with strict `< ε` jumps. -/
theorem chainTransitiveRel_iff_strict {φ : ℝ → X → X} {p q : X} :
    ChainTransitiveRel φ p q ↔
      IsChainRecurrent φ p ∧ IsChainRecurrent φ q ∧
        ∃ T > 0, ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
          ∃ (m : ℕ) (pts : ℕ → X) (times : ℕ → ℝ), 1 ≤ m ∧
            (∀ i < m, T ≤ times i ∧
              dist (φ (times i) (pts i)) (pts (i + 1)) < ε (φ (times i) (pts i))) ∧
            pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun T ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h ε hε_cont hε_pos
    obtain ⟨m, pts, times, hch, h0, hm, hk⟩ :=
      h (fun x ↦ ε x / 2) (hε_cont.div_const 2) (fun x ↦ half_pos (hε_pos x))
    refine ⟨m, pts, times, hch.one_le, fun i hi ↦ ⟨hch.le_time hi, ?_⟩, h0, hm, hk⟩
    exact (hch.dist_le hi).trans_lt (half_lt_self (hε_pos _))
  · intro h ε hε_cont hε_pos
    obtain ⟨m, pts, times, hm1, hsteps, h0, hm, hk⟩ := h ε hε_cont hε_pos
    exact ⟨m, pts, times, ⟨hm1, fun i hi ↦ ⟨(hsteps i hi).1, (hsteps i hi).2.le⟩⟩, h0, hm, hk⟩

/-- Reflexivity of `Flow.ChainTransitiveRel` on chain-recurrent points. -/
theorem IsChainRecurrent.chainTransitiveRel_self {φ : ℝ → X → X} {p : X}
    (hp : IsChainRecurrent φ p) :
    ChainTransitiveRel φ p p := by
  refine ⟨hp, hp, 1, one_pos, fun ε hε_cont hε_pos ↦ ?_⟩
  obtain ⟨m, pts, times, hch, h0, hm⟩ := hp 1 one_pos ε hε_cont hε_pos
  exact ⟨m, pts, times, hch, h0, hm, 0, Nat.zero_le m, h0⟩

/-- Symmetry of `Flow.ChainTransitiveRel`, proved by cycle rotation. -/
theorem ChainTransitiveRel.symm {φ : ℝ → X → X} {p q : X}
    (h : ChainTransitiveRel φ p q) :
    ChainTransitiveRel φ q p := by
  rcases h with ⟨hp, hq, T, hT, hchain⟩
  refine ⟨hq, hp, T, hT, fun ε hε_cont hε_pos ↦ ?_⟩
  obtain ⟨m, pts, times, hch, h0, hm, k, hk, hpts_k⟩ := hchain ε hε_cont hε_pos
  obtain ⟨hrot, hrot0, hrotm, hmk, hrot_mk⟩ := hch.rotate (hm.trans h0.symm) hk
  exact ⟨m, rotatePts m k pts, rotateTimes m k times, hrot,
    hrot0.trans hpts_k, hrotm.trans hpts_k, m - k, hmk, hrot_mk.trans h0⟩

/-- Transitivity of `Flow.ChainTransitiveRel`, proved via `min T₁ T₂` and cycle splicing. -/
theorem ChainTransitiveRel.trans {φ : ℝ → X → X} {p q r : X}
    (hpq : ChainTransitiveRel φ p q) (hqr : ChainTransitiveRel φ q r) :
    ChainTransitiveRel φ p r := by
  rcases hpq with ⟨hp, _, T₁, hT₁, hchain₁⟩
  rcases hqr with ⟨_, hr, T₂, hT₂, hchain₂⟩
  refine ⟨hp, hr, min T₁ T₂, lt_min hT₁ hT₂, fun ε hε_cont hε_pos ↦ ?_⟩
  obtain ⟨m₁, pts₁, times₁, hch₁, h0₁, hm₁, k₁, hk₁, hq₁⟩ := hchain₁ ε hε_cont hε_pos
  obtain ⟨m₂, pts₂, times₂, hch₂, h0₂, hm₂, k₂, hk₂, hr₂⟩ := hchain₂ ε hε_cont hε_pos
  exact (hch₁.mono (fun _ ↦ le_rfl) (min_le_left T₁ T₂)).splice h0₁ hm₁ hk₁ hq₁
    (hch₂.mono (fun _ ↦ le_rfl) (min_le_right T₁ T₂)) h0₂ hm₂ hk₂ hr₂

/-- `Flow.ChainTransitiveRel` defines an equivalence relation on `Flow.chainRecurrentSet φ`. -/
theorem equivalence_chainTransitiveRel_subtype (φ : ℝ → X → X) :
    Equivalence (fun a b : chainRecurrentSet φ ↦ ChainTransitiveRel φ a.val b.val) where
  refl a := a.property.chainTransitiveRel_self
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Every chain-transitive component is contained in `Flow.chainRecurrentSet`. -/
theorem chainTransitiveComponent_subset {φ : ℝ → X → X} {p : X} :
    chainTransitiveComponent φ p ⊆ chainRecurrentSet φ :=
  fun _ h ↦ h.2.1

/-- For chain-recurrent points $p, q$, equality of their chain-transitive components is equivalent
to `ChainTransitiveRel φ p q`. -/
theorem chainTransitiveComponent_eq_iff {φ : ℝ → X → X} {p q : X}
    (hq : q ∈ chainRecurrentSet φ) :
    chainTransitiveComponent φ p = chainTransitiveComponent φ q ↔
      ChainTransitiveRel φ p q := by
  constructor
  · intro heq
    have hqq : q ∈ chainTransitiveComponent φ q := hq.chainTransitiveRel_self
    rwa [← heq] at hqq
  · intro hpq
    ext r
    simp only [mem_chainTransitiveComponent_iff]
    exact ⟨fun hpr ↦ hpq.symm.trans hpr, fun hqr ↦ hpq.trans hqr⟩

/-- Flow invariance of `Flow.chainRecurrentSet` for any continuous flow `φ : Flow ℝ X`. -/
theorem isInvariant_chainRecurrentSet (φ : Flow ℝ X) :
    IsInvariant φ (chainRecurrentSet φ) := by
  intro s p hp T hT ε hε_cont hε_pos
  have hcont_s : ContinuousAt (φ s) p := (φ.continuous_toFun s).continuousAt
  have hcont_εφ : ContinuousAt (fun y ↦ ε (φ s y)) p :=
    hε_cont.continuousAt.comp hcont_s
  have hpos_sp : 0 < ε (φ s p) := hε_pos (φ s p)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont_s.eventually (ball_mem_nhds (φ s p) (half_pos hpos_sp)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hcont_εφ.eventually (lt_mem_nhds (half_lt_self hpos_sp)))
  let η : ℝ := min δ₁ δ₂ / 2
  have hη : 0 < η := half_pos (lt_min hδ₁ hδ₂)
  let ε' : X → ℝ := fun x ↦ min (ε x) η
  have hε'_cont : Continuous ε' := hε_cont.min continuous_const
  have hε'_pos : ∀ x, 0 < ε' x := fun x ↦ lt_min (hε_pos x) hη
  let T₁ : ℝ := T + |s| + 1
  have hT₁ : 0 < T₁ := by dsimp only [T₁]; linarith [abs_nonneg s]
  obtain ⟨m, pts, times, hch, h0, hm⟩ := hp T₁ hT₁ ε' hε'_cont hε'_pos
  have hch2 := hch.append hch (hm.trans h0.symm)
  let M : ℕ := m + m
  let P : ℕ → X := appendPts m pts pts
  let τ : ℕ → ℝ := appendTimes m times times
  have hM_ge2 : 2 ≤ M := by have := hch.one_le; dsimp only [M]; omega
  have hP0 : P 0 = p := by simp [P, h0]
  have hPM : appendPts m pts pts (m + m) = p := by
    rw [appendPts_add_of_pos m pts pts hch.one_le, hm]
  let pts' : ℕ → X := fun i ↦ if i = 0 ∨ i = M then φ s p else P i
  let times' : ℕ → ℝ := fun i ↦
    if i = 0 then τ 0 - s else if i = M - 1 then τ (M - 1) + s else τ i
  refine ⟨M, pts', times', ⟨by omega, fun i hi ↦ ?_⟩, by simp [pts'], by simp [pts']⟩
  by_cases hi0 : i = 0
  · subst hi0
    have h1_ne_0 : (1 : ℕ) ≠ 0 := one_ne_zero
    have h1_ne_M : (1 : ℕ) ≠ M := by omega
    simp only [times', ↓reduceIte, pts', true_or, h1_ne_0, h1_ne_M, or_self]
    have hτ0 : T₁ ≤ τ 0 := hch2.le_time (by omega)
    have ht0 : T ≤ τ 0 - s := by dsimp only [T₁] at hτ0; linarith [le_abs_self s]
    have hflow0 : φ (τ 0 - s) (φ s p) = φ (τ 0) (P 0) := by
      rw [← φ.map_add, sub_add_cancel, hP0]
    refine ⟨ht0, ?_⟩
    rw [hflow0]
    exact (hch2.dist_le (by omega)).trans (min_le_left _ _)
  · by_cases hi_last : i = M - 1
    · subst hi_last
      have hlast_ne0 : M - 1 ≠ 0 := by omega
      have hlast_neM : M - 1 ≠ M := by omega
      have hsucc_eq : M - 1 + 1 = m + m := by dsimp only [M]; omega
      simp only [times', hlast_ne0, ↓reduceIte, pts', hlast_neM, or_self]
      have hsucc_M : M - 1 + 1 = M := by omega
      simp only [hsucc_M, or_true, ↓reduceIte]
      have hτ_last : T₁ ≤ τ (M - 1) := hch2.le_time (by omega)
      have ht_last : T ≤ τ (M - 1) + s := by dsimp only [T₁] at hτ_last; linarith [neg_le_abs s]
      refine ⟨ht_last, ?_⟩
      let w : X := φ (τ (M - 1)) (P (M - 1))
      have hw_dist : dist w p ≤ η := by
        have hstep := hch2.dist_le (i := M - 1) (by omega)
        rw [hsucc_eq, hPM] at hstep
        exact hstep.trans (min_le_right _ _)
      have hw_lt₁ : dist w p < δ₁ :=
        hw_dist.trans_lt (by dsimp only [η]; linarith [min_le_left δ₁ δ₂])
      have hw_lt₂ : dist w p < δ₂ :=
        hw_dist.trans_lt (by dsimp only [η]; linarith [min_le_right δ₁ δ₂])
      have hflow_last : φ (τ (M - 1) + s) (P (M - 1)) = φ s w := by
        rw [add_comm, φ.map_add]
      rw [hflow_last]
      have hd1 : dist (φ s w) (φ s p) < ε (φ s p) / 2 := hball₁ hw_lt₁
      have hd2 : ε (φ s p) / 2 < ε (φ s w) := hball₂ hw_lt₂
      exact (hd1.trans hd2).le
    · have hi_ne_M : i ≠ M := hi.ne
      have hi1_ne_0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
      have hi1_ne_M : i + 1 ≠ M := by omega
      simp only [times', hi0, hi_last, ↓reduceIte, pts', hi_ne_M, or_self, hi1_ne_0, hi1_ne_M]
      exact ⟨(by dsimp only [T₁]; linarith [abs_nonneg s] : T ≤ T₁).trans (hch2.le_time hi),
        (hch2.dist_le hi).trans (min_le_left _ _)⟩

/-- Pointwise flow-invariance equivalence for `Flow.chainRecurrentSet`. -/
theorem mem_chainRecurrentSet_flow_iff (φ : Flow ℝ X) (t : ℝ) (p : X) :
    φ t p ∈ chainRecurrentSet φ ↔ p ∈ chainRecurrentSet φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isInvariant_chainRecurrentSet φ t h⟩
  have hback := isInvariant_chainRecurrentSet φ (-t) h
  rwa [← φ.map_add, neg_add_cancel, φ.map_zero_apply] at hback

/-- Closedness of `Flow.chainRecurrentSet` for any continuous flow `φ : Flow ℝ X`. -/
theorem isClosed_chainRecurrentSet (φ : Flow ℝ X) :
    IsClosed (chainRecurrentSet φ) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp T hT ε hε_cont hε_pos
  have hcont_T : ContinuousAt (φ T) p := (φ.continuous_toFun T).continuousAt
  obtain ⟨δ₁, hδ₁, hball_T⟩ := Metric.eventually_nhds_iff.mp
    (hcont_T.eventually (ball_mem_nhds (φ T p) (hε_pos (φ T p))))
  obtain ⟨δ₂, hδ₂, hball_ε⟩ := Metric.eventually_nhds_iff.mp
    (hε_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self (hε_pos p))))
  let r : ℝ := min δ₁ (min δ₂ (ε p / 2))
  have hr : 0 < r := lt_min hδ₁ (lt_min hδ₂ (half_pos (hε_pos p)))
  obtain ⟨z, hz_cr, hz_dist⟩ := Metric.mem_closure_iff.mp hp (r / 2) (half_pos hr)
  have hzp_r : dist z p < r / 2 := by rwa [dist_comm]
  let ε' : X → ℝ := fun x ↦ min (ε x) (r / 2)
  have hε'_cont : Continuous ε' := hε_cont.min continuous_const
  have hε'_pos : ∀ x, 0 < ε' x := fun x ↦ lt_min (hε_pos x) (half_pos hr)
  obtain ⟨m, pts, times, hch, h0, hm⟩ :=
    hz_cr (2 * T) (by linarith) ε' hε'_cont hε'_pos
  let pts' : ℕ → X := fun i ↦
    if i = 0 then p
    else if i = 1 then φ T z
    else if i = m + 1 then p
    else pts (i - 1)
  let times' : ℕ → ℝ := fun i ↦
    if i = 0 then T
    else if i = 1 then times 0 - T
    else times (i - 1)
  have hm_pos : 1 ≤ m := hch.one_le
  have hlast_jump : ∀ w : X, dist w z ≤ r / 2 → dist w p ≤ ε w := fun w hwz ↦ by
    have hwp : dist w p < r := by
      calc dist w p ≤ dist w z + dist z p := dist_triangle w z p
        _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt hwz hzp_r
        _ = r := add_halves r
    have hwp_δ₂ : dist w p < δ₂ := hwp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hwp_ε : dist w p < ε p / 2 := hwp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact (hwp_ε.trans (hball_ε hwp_δ₂)).le
  refine ⟨m + 1, pts', times', ⟨by omega, fun i hi ↦ ?_⟩, by simp [pts'], ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [times', ↓reduceIte, pts']
      refine ⟨le_rfl, ?_⟩
      have hlt : dist z p < δ₁ :=
        (hzp_r.trans (half_lt_self hr)).trans_le (min_le_left _ _)
      have hd : dist (φ T z) (φ T p) < ε (φ T p) := hball_T hlt
      rw [dist_comm] at hd
      exact hd.le
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [times', one_ne_zero, ↓reduceIte, pts']
        have ht0 : 2 * T ≤ times 0 := hch.le_time (by omega)
        have hflow1 : φ (times 0 - T) (φ T z) = φ (times 0) (pts 0) := by
          rw [← φ.map_add, sub_add_cancel, h0]
        refine ⟨by linarith, ?_⟩
        rw [hflow1]
        by_cases hm1 : m = 1
        · subst hm1
          simp only [↓reduceIte]
          have hstep := hch.dist_le (i := 0) one_pos
          rw [hm] at hstep
          exact hlast_jump _ (hstep.trans (min_le_right _ _))
        · have h2_ne_0 : (2 : ℕ) ≠ 0 := by omega
          have h2_ne_1 : (2 : ℕ) ≠ 1 := by omega
          have h2_ne_m1 : (2 : ℕ) ≠ m + 1 := by omega
          simp only [h2_ne_0, h2_ne_1, h2_ne_m1, ↓reduceIte]
          exact (hch.dist_le (by omega)).trans (min_le_left _ _)
      · have hi_ne_m1 : i ≠ m + 1 := hi.ne
        have hi1_ne_0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
        have hi1_ne_1 : i + 1 ≠ 1 := by omega
        have hsub_lt : i - 1 < m := by omega
        have hsub_succ : i + 1 - 1 = i - 1 + 1 := by omega
        simp only [times', hi0, hi1, ↓reduceIte, pts', hi_ne_m1, hi1_ne_0, hi1_ne_1]
        refine ⟨(by linarith : T ≤ 2 * T).trans (hch.le_time hsub_lt), ?_⟩
        by_cases hi_end : i + 1 = m + 1
        · simp only [hi_end, ↓reduceIte]
          have hsub_eq : i - 1 + 1 = m := by omega
          have hstep := hch.dist_le hsub_lt
          rw [hsub_eq, hm] at hstep
          exact hlast_jump _ (hstep.trans (min_le_right _ _))
        · simp only [hi_end, ↓reduceIte, hsub_succ]
          exact (hch.dist_le hsub_lt).trans (min_le_left _ _)
  · have hm1_ne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hm1_ne1 : m + 1 ≠ 1 := by omega
    simp only [pts', hm1_ne0, hm1_ne1, ↓reduceIte]

/-- A chain-recurrent point $p$ is chain equivalent to every point $\varphi(s, p)$ on its
two-sided orbit. -/
theorem chainTransitiveRel_flow_self (φ : Flow ℝ X) {p : X}
    (hp : p ∈ chainRecurrentSet φ) (s : ℝ) :
    ChainTransitiveRel φ p (φ s p) := by
  have hsp : φ s p ∈ chainRecurrentSet φ := isInvariant_chainRecurrentSet φ s hp
  refine ⟨hp, hsp, 1, one_pos, fun ε hε_cont hε_pos ↦ ?_⟩
  have hcont_s : ContinuousAt (φ s) p := (φ.continuous_toFun s).continuousAt
  have hcont_εφ : ContinuousAt (fun y ↦ ε (φ s y)) p :=
    hε_cont.continuousAt.comp hcont_s
  have hpos_sp : 0 < ε (φ s p) := hε_pos (φ s p)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont_s.eventually (ball_mem_nhds (φ s p) (half_pos hpos_sp)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hcont_εφ.eventually (lt_mem_nhds (half_lt_self hpos_sp)))
  let η : ℝ := min δ₁ δ₂ / 2
  have hη : 0 < η := half_pos (lt_min hδ₁ hδ₂)
  let ε' : X → ℝ := fun x ↦ min (ε x) η
  have hε'_cont : Continuous ε' := hε_cont.min continuous_const
  have hε'_pos : ∀ x, 0 < ε' x := fun x ↦ lt_min (hε_pos x) hη
  let T₁ : ℝ := 1 + |s| + 1
  have hT₁ : 0 < T₁ := by dsimp only [T₁]; linarith [abs_nonneg s]
  obtain ⟨m, pts, times, hch, h0, hm⟩ := hp T₁ hT₁ ε' hε'_cont hε'_pos
  have hch2 := hch.append hch (hm.trans h0.symm)
  let M : ℕ := m + m
  let P : ℕ → X := appendPts m pts pts
  let τ : ℕ → ℝ := appendTimes m times times
  have hM_ge2 : 2 ≤ M := by have := hch.one_le; dsimp only [M]; omega
  have hPm : appendPts m pts pts m = p := by rw [appendPts_of_le _ _ le_rfl, hm]
  have hPM : appendPts m pts pts (m + m) = p := by
    rw [appendPts_add_of_pos m pts pts hch.one_le, hm]
  let pts' : ℕ → X := fun i ↦ if i = m then φ s p else P i
  let times' : ℕ → ℝ := fun i ↦
    if i = m - 1 then τ (m - 1) + s else if i = m then τ m - s else τ i
  refine ⟨M, pts', times', ⟨by omega, fun i hi ↦ ?_⟩, ?_, ?_, m, by omega, by simp [pts']⟩
  · by_cases hi_pre : i = m - 1
    · subst hi_pre
      have hsucc : m - 1 + 1 = m := by have := hch.one_le; omega
      have hne_m : m - 1 ≠ m := by have := hch.one_le; omega
      simp only [times', ↓reduceIte, pts', hne_m, hsucc]
      have hτ_pre : T₁ ≤ τ (m - 1) := hch2.le_time (by omega)
      refine ⟨by dsimp only [T₁] at hτ_pre; linarith [neg_le_abs s], ?_⟩
      let w : X := φ (τ (m - 1)) (P (m - 1))
      have hw_dist : dist w p ≤ η := by
        have hstep := hch2.dist_le (i := m - 1) (by omega)
        rw [hsucc, hPm] at hstep
        exact hstep.trans (min_le_right _ _)
      have hw_lt₁ : dist w p < δ₁ :=
        hw_dist.trans_lt (by dsimp only [η]; linarith [min_le_left δ₁ δ₂])
      have hw_lt₂ : dist w p < δ₂ :=
        hw_dist.trans_lt (by dsimp only [η]; linarith [min_le_right δ₁ δ₂])
      have hflow_pre : φ (τ (m - 1) + s) (P (m - 1)) = φ s w := by
        rw [add_comm, φ.map_add]
      rw [hflow_pre]
      exact ((hball₁ hw_lt₁).trans (hball₂ hw_lt₂)).le
    · by_cases hi_m : i = m
      · rw [hi_m]
        have hm_ne_pre : m ≠ m - 1 := by have := hch.one_le; omega
        have hm1_ne_m : m + 1 ≠ m := by omega
        simp only [times', hm_ne_pre, ↓reduceIte, pts', hm1_ne_m]
        have hτ_m : T₁ ≤ τ m := hch2.le_time (by omega)
        have hflow_m : φ (τ m - s) (φ s p) = φ (τ m) (P m) := by
          rw [← φ.map_add, sub_add_cancel]
          dsimp only [P]
          rw [hPm]
        refine ⟨by dsimp only [T₁] at hτ_m; linarith [le_abs_self s], ?_⟩
        rw [hflow_m]
        exact (hch2.dist_le (by omega)).trans (min_le_left _ _)
      · have hi1_ne_m : i + 1 ≠ m := by omega
        simp only [times', hi_pre, hi_m, ↓reduceIte, pts', hi1_ne_m]
        exact ⟨(by dsimp only [T₁]; linarith [abs_nonneg s] : (1 : ℝ) ≤ T₁).trans
          (hch2.le_time hi), (hch2.dist_le hi).trans (min_le_left _ _)⟩
  · have h0_ne_m : (0 : ℕ) ≠ m := (Nat.pos_of_ne_zero (by have := hch.one_le; omega)).ne
    simp [pts', h0_ne_m, P, h0]
  · have hM_ne_m : M ≠ m := by have := hch.one_le; dsimp only [M]; omega
    simp only [pts', hM_ne_m, ↓reduceIte, P, M, hPM]

/-- Flow invariance of every chain-transitive component under a continuous flow `φ : Flow ℝ X`. -/
theorem isInvariant_chainTransitiveComponent (φ : Flow ℝ X) (p : X) :
    IsInvariant φ (chainTransitiveComponent φ p) :=
  fun s _ hpq ↦ hpq.trans (chainTransitiveRel_flow_self φ hpq.2.1 s)

end GaugeChains

end Flow

/-! ### Part 2: Open-domain autonomous ODE flows, Lyapunov functions, and rescalings -/

namespace ODE

/-! #### 1. Proof-binder-free maximal local flow on open `U ⊆ E` -/

section LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Auxiliary open submanifold `Opens.mk (interior U) isOpen_interior` associated with `U ⊆ E`. -/
private abbrev interiorOpens (U : Set E) : Opens E :=
  ⟨interior U, isOpen_interior⟩

/-- Restriction of `X : E → E` as a tangent vector field on `interiorOpens U`. -/
private def interiorField (U : Set E) (X : E → E) (x : interiorOpens U) :
    TangentSpace 𝓘(ℝ, E) x :=
  X x.val

private theorem contMDiff_interiorField {l : ℕ∞} {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ l X U) :
    CMDiff l (fun x : interiorOpens U ↦
      (⟨x, interiorField U X x⟩ : TangentBundle 𝓘(ℝ, E) (interiorOpens U))) := by
  let M : Opens E := interiorOpens U
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hX_at : ContDiffAt ℝ l X (x : E) := hX.contDiffAt (hU.mem_nhds (interior_subset x.property))
  have hcoord :
      (fun y : M ↦
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x ⟨y, interiorField U X y⟩).2)
      =ᶠ[𝓝 x] (fun y : M ↦ X (y : E)) := by
    have htriv_open :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).baseSet ∈ 𝓝 x :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E _ x)
    filter_upwards [htriv_open,
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E)) (U := M) x] with y hy hsymm
    have hproj :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x ⟨y, interiorField U X y⟩).2 =
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt
            ℝ y (interiorField U X y) :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hy (interiorField U X y)).symm
    rw [hproj]
    let z : E :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt
        ℝ y (interiorField U X y)
    have hz1 :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z =
          interiorField U X y :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL_continuousLinearMapAt
        hy (interiorField U X y)
    have hz2 :
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z) =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z :=
      hsymm z
    rw [hz1] at hz2
    have hmodel :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      have hc := tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E)) (x : E) (y : E) (y : E)
      exact DFunLike.congr_fun hc z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2
    exact hz2.symm
  have hX_mdiff : CMDiffAt l (fun y : M ↦ X (y : E)) x :=
    hX_at.contMDiffAt.comp x (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := M) x)
  exact hX_mdiff.congr_of_eventuallyEq hcoord

private theorem hasDerivWithinAt_val_of_isMIntegralCurveOn_interior {U : Set E} {X : E → E}
    {s : Set ℝ} {γM : ℝ → interiorOpens U}
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM (interiorField U X) s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ (γM r : E)) (X (γM t : E)) s t := by
  let M : Opens E := interiorOpens U
  have hpush : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (Subtype.val ∘ γM)
      (fun x : E ↦ (X x : TangentSpace 𝓘(ℝ, E) x)) s :=
    hγ.map_of_mfderiv_eq (f := (Subtype.val : M → E))
      (fun r _ ↦ (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := M)).mdifferentiableAt one_ne_zero)
      (fun r _ ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, E)) (γM r) (X (γM r : E)))
  exact (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) t ht

private theorem isMIntegralCurveOn_lift_interior {U : Set E} (hU : IsOpen U) {X : E → E}
    {s : Set ℝ} {γ : ℝ → E} (hmem : ∀ t ∈ s, γ t ∈ U)
    (hderiv : ∀ t ∈ s, HasDerivWithinAt γ (X (γ t)) s t) {x₀ : E} (hx₀ : x₀ ∈ interior U)
    [DecidablePred (· ∈ interior U)] :
    let γM : ℝ → interiorOpens U := fun t ↦
      if h : γ t ∈ interior U then ⟨γ t, h⟩ else ⟨x₀, hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM (interiorField U X) s := by
  intro γM t ht
  have hmem_int : ∀ r ∈ s, γ r ∈ interior U := fun r hr ↦ hU.interior_eq.symm ▸ hmem r hr
  have hγM_val : ∀ r ∈ s, (γM r : E) = γ r := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem_int r hr)]
  have hγt : (γM t : E) = γ t := hγM_val t ht
  have hcont_val : ContinuousWithinAt (fun r ↦ (γM r : E)) s t :=
    (hderiv t ht).continuousWithinAt.congr hγM_val hγt
  have hcont : ContinuousWithinAt γM s t := tendsto_subtype_rng.mpr hcont_val
  refine ⟨hcont, ?_⟩
  have hchart_eq :
      writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM =ᶠ[𝓝[s] t] γ := by
    have hsrc : ∀ᶠ r in 𝓝[s] t, γM r ∈ (chartAt E (γM t)).source :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds E (γM t))
    filter_upwards [hsrc, self_mem_nhdsWithin] with r _ hrs
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hchart_at : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM t = γ t := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγt
  have hderiv_self :
      HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γM t : E))) s t := by
    rw [hγt, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hderiv t ht).hasFDerivWithinAt
  have hderiv_chart :
      HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γM t : E))) s t :=
    hderiv_self.congr_of_eventuallyEq hchart_eq hchart_at
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_chart

/-- Proof-binder-free domain of the maximal local flow of $X : E \to E$ on $U \subseteq E$,
consisting of pairs $(t, p)$ with $p \in \mathrm{interior}(U)$ and
$(t, \langle p, hp\rangle) \in \mathrm{TauCeti.flowDomain}$ on `Opens.mk (interior U)`. -/
def localFlowDomain (U : Set E) (X : E → E) : Set (ℝ × E) :=
  {q : ℝ × E | ∃ hp : q.2 ∈ interior U,
    (q.1, (⟨q.2, hp⟩ : interiorOpens U)) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)}

/-- Proof-binder-free maximal local flow of $X : E \to E$ on $U \subseteq E$, returning `p`
outside `interior U`. -/
def localFlow (U : Set E) (X : E → E) (t : ℝ) (p : E) : E :=
  by
    classical
    exact if hp : p ∈ interior U then
      (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) t ⟨p, hp⟩).val
    else p

private lemma localFlow_eq_of_mem_interior {U : Set E} (X : E → E) (t : ℝ) {p : E}
    (hp : p ∈ interior U) :
    localFlow U X t p =
      (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) t ⟨p, hp⟩).val := by
  classical
  change (if h : p ∈ interior U then
    (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) t ⟨p, h⟩).val
    else p) = _
  exact dite_eq_left hp

/-- `ODE.localFlowDomain` depends only on the values of the vector field on $U$. -/
theorem localFlowDomain_congr {U : Set E} {X Y : E → E} (h : EqOn X Y U) :
    localFlowDomain U X = localFlowDomain U Y := by
  have hfield : interiorField U X = interiorField U Y :=
    funext fun x ↦ h (interior_subset x.property)
  ext ⟨t, p⟩
  simp only [localFlowDomain, hfield]

/-- `ODE.localFlow` depends only on the values of the vector field on $U$. -/
theorem localFlow_congr {U : Set E} {X Y : E → E} (h : EqOn X Y U) (t : ℝ) (p : E) :
    localFlow U X t p = localFlow U Y t p := by
  have hfield : interiorField U X = interiorField U Y :=
    funext fun x ↦ h (interior_subset x.property)
  by_cases hp : p ∈ interior U
  · rw [localFlow_eq_of_mem_interior X t hp, localFlow_eq_of_mem_interior Y t hp, hfield]
  · classical
    have h1 : localFlow U X t p = p := by
      change (if h' : p ∈ interior U then
        (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) t ⟨p, h'⟩).val
        else p) = p
      exact dite_eq_right hp
    have h2 : localFlow U Y t p = p := by
      change (if h' : p ∈ interior U then
        (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U Y) t ⟨p, h'⟩).val
        else p) = p
      exact dite_eq_right hp
    rw [h1, h2]

/-- `ODE.localFlowDomain U X` is contained in `Set.univ ×ˢ U`. -/
theorem localFlowDomain_subset (U : Set E) (X : E → E) :
    localFlowDomain U X ⊆ Set.univ ×ˢ U := by
  rintro ⟨t, p⟩ ⟨hp, -⟩
  exact ⟨trivial, interior_subset hp⟩

/-- If $(t, p) \in \mathrm{localFlowDomain}\ U\ X$, then $p \in U$. -/
theorem mem_of_mem_localFlowDomain {U : Set E} {X : E → E} {t : ℝ} {p : E}
    (ht : (t, p) ∈ localFlowDomain U X) : p ∈ U :=
  (localFlowDomain_subset U X ht).2

/-- At time $0$, `ODE.localFlow` is the identity on all of $E$. -/
@[simp, grind =]
theorem localFlow_zero (U : Set E) (X : E → E) (p : E) :
    localFlow U X 0 p = p := by
  by_cases hp : p ∈ interior U
  · rw [localFlow_eq_of_mem_interior X 0 hp, TauCeti.flowOf_zero]
  · classical
    change (if h : p ∈ interior U then
      (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) 0 ⟨p, h⟩).val
      else p) = p
    exact dite_eq_right hp

/-- Outside $U$, `ODE.localFlow` fixes $p$. -/
theorem localFlow_of_notMem {U : Set E} (X : E → E) (t : ℝ) {p : E} (hp : p ∉ U) :
    localFlow U X t p = p := by
  classical
  have hp_int : p ∉ interior U := fun h ↦ hp (interior_subset h)
  change (if h : p ∈ interior U then
    (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) t ⟨p, h⟩).val
    else p) = p
  exact dite_eq_right hp_int

/-- Every point reached by `ODE.localFlow` at a time in `ODE.localFlowDomain` stays in $U$. -/
theorem localFlow_mem {U : Set E} {X : E → E} {t : ℝ} {p : E}
    (ht : (t, p) ∈ localFlowDomain U X) :
    localFlow U X t p ∈ U := by
  rcases ht with ⟨hp, -⟩
  rw [localFlow_eq_of_mem_interior X t hp]
  exact interior_subset (TauCeti.flowOf (I := 𝓘(ℝ, E)) (interiorField U X) t ⟨p, hp⟩).property

/-- Time $0$ belongs to `ODE.localFlowDomain U X` whenever some time does. -/
theorem zero_mem_localFlowDomain_of_mem {U : Set E} {X : E → E} {t : ℝ} {p : E}
    (ht : (t, p) ∈ localFlowDomain U X) :
    ((0 : ℝ), p) ∈ localFlowDomain U X := by
  rcases ht with ⟨hp, ht'⟩
  exact ⟨hp, TauCeti.mem_flowDomain_zero_of_mem ht'⟩

/-- Pointwise maximal interval `{t | (t, p) ∈ localFlowDomain U X}` is order-connected. -/
theorem ordConnected_localFlowDomain_slice (U : Set E) (X : E → E) (p : E) :
    {t : ℝ | (t, p) ∈ localFlowDomain U X}.OrdConnected := by
  by_cases hp : p ∈ interior U
  · have heq : {t : ℝ | (t, p) ∈ localFlowDomain U X} =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (interiorField U X) ⟨p, hp⟩ := by
      ext t
      simp [localFlowDomain, hp]
    rw [heq]
    exact ordConnected_maximalIntegralCurveInterval
  · have heq : {t : ℝ | (t, p) ∈ localFlowDomain U X} = ∅ := by
      ext t
      simp [localFlowDomain, hp]
    rw [heq]
    exact ordConnected_empty

/-- Pointwise maximal interval `{t | (t, p) ∈ localFlowDomain U X}` is open in $\mathbb{R}$. -/
theorem isOpen_localFlowDomain_slice (U : Set E) (X : E → E) (p : E) :
    IsOpen {t : ℝ | (t, p) ∈ localFlowDomain U X} := by
  by_cases hp : p ∈ interior U
  · have heq : {t : ℝ | (t, p) ∈ localFlowDomain U X} =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (interiorField U X) ⟨p, hp⟩ := by
      ext t
      simp [localFlowDomain, hp]
    rw [heq]
    exact isOpen_maximalIntegralCurveInterval
  · have heq : {t : ℝ | (t, p) ∈ localFlowDomain U X} = ∅ := by
      ext t
      simp [localFlowDomain, hp]
    rw [heq]
    exact isOpen_empty

/-- On a complete normed space, `ODE.localFlowDomain U X` is open in $\mathbb{R} \times E$ for any
open $U \subseteq E$ and $C^1$ vector field $X$ on $U$. -/
theorem isOpen_localFlowDomain [CompleteSpace E] {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) :
    IsOpen (localFlowDomain U X) := by
  have hv := contMDiff_interiorField hU hX
  have hopen_sub : IsOpen (TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)) :=
    TauCeti.isOpen_flowDomain hv
  have hemb : Topology.IsOpenEmbedding
      (Prod.map (id : ℝ → ℝ) (Subtype.val : interiorOpens U → E)) :=
    Topology.IsOpenEmbedding.id.prodMap isOpen_interior.isOpenEmbedding_subtypeVal
  have himg : Prod.map (id : ℝ → ℝ) (Subtype.val : interiorOpens U → E) ''
      TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X) = localFlowDomain U X := by
    ext ⟨t, p⟩
    simp only [mem_image, Prod.exists, Subtype.exists, Prod.map_apply, id_eq, Prod.mk.injEq,
      localFlowDomain, mem_ofPred_eq]
    constructor
    · rintro ⟨t', p', hp', hmem, rfl, rfl⟩
      exact ⟨hp', hmem⟩
    · rintro ⟨hp, hmem⟩
      exact ⟨t, p, hp, hmem, rfl, rfl⟩
  rw [← himg]
  exact hemb.isOpenMap _ hopen_sub

/-- Time $0$ belongs to `ODE.localFlowDomain U X` for every $p \in U$ when $U$ is open and $X$ is
$C^1$ on $U$. -/
theorem zero_mem_localFlowDomain [CompleteSpace E] {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {p : E} (hp : p ∈ U) :
    ((0 : ℝ), p) ∈ localFlowDomain U X := by
  have hp_int : p ∈ interior U := hU.interior_eq.symm ▸ hp
  have hv := contMDiff_interiorField hU hX
  exact ⟨hp_int, TauCeti.mem_flowDomain_zero (hv ⟨p, hp_int⟩)⟩

/-- Trajectory ODE law: for $(t, p) \in \mathrm{localFlowDomain}\ U\ X$, the curve
$s \mapsto \mathrm{localFlow}\ U\ X\ s\ p$ has derivative $X(\mathrm{localFlow}\ U\ X\ t\ p)$ at
$t$. -/
theorem hasDerivAt_localFlow {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {t : ℝ} {p : E} (ht : (t, p) ∈ localFlowDomain U X) :
    HasDerivAt (fun s ↦ localFlow U X s p) (X (localFlow U X t p)) t := by
  rcases ht with ⟨hp, ht'⟩
  have hv := contMDiff_interiorField hU hX
  have hic := TauCeti.isMIntegralCurveOn_flowOf hv ⟨p, hp⟩
  have hd_within := hasDerivWithinAt_val_of_isMIntegralCurveOn_interior hic ht'
  have hopen_slice : {s : ℝ | (s, (⟨p, hp⟩ : interiorOpens U)) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)} ∈ 𝓝 t := by
    have heq : {s : ℝ | (s, (⟨p, hp⟩ : interiorOpens U)) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)} =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (interiorField U X) ⟨p, hp⟩ := by
      ext s; exact TauCeti.mem_flowDomain
    rw [heq]
    exact isOpen_maximalIntegralCurveInterval.mem_nhds (TauCeti.mem_flowDomain.mp ht')
  have hd := hd_within.hasDerivAt hopen_slice
  have hfun : (fun s ↦ localFlow U X s p) =
      fun s ↦ (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U)
        (interiorField U X) s ⟨p, hp⟩).val := by
    funext s
    exact localFlow_eq_of_mem_interior X s hp
  rw [hfun, localFlow_eq_of_mem_interior X t hp]
  exact hd

/-- Uniqueness and maximality characterization of `ODE.localFlow`: any solution
$\delta : \mathbb{R} \to E$ on an open order-connected interval $I \ni 0$ staying in $U$ with
$\delta(0) = p$ satisfies $\forall t \in I,\ (t, p) \in \mathrm{localFlowDomain}\ U\ X$ and agrees
with $t \mapsto \mathrm{localFlow}\ U\ X\ t\ p$ on $I$. -/
theorem subset_localFlowDomain_and_eqOn_of_solution {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {p : E} {I : Set ℝ} {δ : ℝ → E}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I) (hδ0 : δ 0 = p)
    (hδ : ∀ t ∈ I, δ t ∈ U ∧ HasDerivAt δ (X (δ t)) t) :
    (∀ t ∈ I, (t, p) ∈ localFlowDomain U X) ∧ EqOn δ (fun t ↦ localFlow U X t p) I := by
  classical
  have hp : p ∈ U := hδ0 ▸ (hδ 0 h0I).1
  have hp_int : p ∈ interior U := hU.interior_eq.symm ▸ hp
  let x₀M : interiorOpens U := ⟨p, hp_int⟩
  have hv := contMDiff_interiorField hU hX
  let δM : ℝ → interiorOpens U := fun s ↦
    if h : δ s ∈ interior U then ⟨δ s, h⟩ else x₀M
  have hδM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) δM (interiorField U X) I :=
    isMIntegralCurveOn_lift_interior hU (fun s hs ↦ (hδ s hs).1)
      (fun s hs ↦ (hδ s hs).2.hasDerivWithinAt) hp_int
  have hδM0 : δM 0 = x₀M := by
    apply Subtype.ext
    dsimp only [δM, x₀M]
    have h0_int : δ 0 ∈ interior U := hU.interior_eq.symm ▸ (hδ 0 h0I).1
    rw [dite_eq_left h0_int]
    exact hδ0
  have hsub : I ⊆ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (interiorField U X) x₀M := by
    intro t ht
    rcases Metric.isOpen_iff.mp hI_open 0 h0I with ⟨ε₀, hε₀, hball₀⟩
    rcases Metric.isOpen_iff.mp hI_open t ht with ⟨ε₁, hε₁, hball₁⟩
    let a : ℝ := min 0 t - min ε₀ ε₁ / 2
    let b : ℝ := max 0 t + min ε₀ ε₁ / 2
    have hε : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
    have ha_mem : a ∈ I := by
      rcases le_total 0 t with h0t | ht0
      · apply hball₀
        rw [Metric.mem_ball, Real.dist_eq]
        have ha_eq : a - 0 = -(min ε₀ ε₁ / 2) := by dsimp only [a]; rw [min_eq_left h0t]; ring
        rw [ha_eq, abs_neg, abs_of_pos (half_pos hε)]; linarith [min_le_left ε₀ ε₁]
      · apply hball₁
        rw [Metric.mem_ball, Real.dist_eq]
        have ha_eq : a - t = -(min ε₀ ε₁ / 2) := by dsimp only [a]; rw [min_eq_right ht0]; ring
        rw [ha_eq, abs_neg, abs_of_pos (half_pos hε)]; linarith [min_le_right ε₀ ε₁]
    have hb_mem : b ∈ I := by
      rcases le_total 0 t with h0t | ht0
      · apply hball₁
        rw [Metric.mem_ball, Real.dist_eq]
        have hb_eq : b - t = min ε₀ ε₁ / 2 := by dsimp only [b]; rw [max_eq_right h0t]; ring
        rw [hb_eq, abs_of_pos (half_pos hε)]; linarith [min_le_right ε₀ ε₁]
      · apply hball₀
        rw [Metric.mem_ball, Real.dist_eq]
        have hb_eq : b - 0 = min ε₀ ε₁ / 2 := by dsimp only [b]; rw [max_eq_left ht0]; ring
        rw [hb_eq, abs_of_pos (half_pos hε)]; linarith [min_le_left ε₀ ε₁]
    have hIoo_sub : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans (hI_ord.out ha_mem hb_mem)
    exact (hδM_ic.mono hIoo_sub).subset_maximalIntegralCurveInterval
      ⟨by dsimp only [a]; linarith [min_le_left 0 t],
        by dsimp only [b]; linarith [le_max_left 0 t]⟩
      hδM0
      ⟨by dsimp only [a]; linarith [min_le_right 0 t],
        by dsimp only [b]; linarith [le_max_right 0 t]⟩
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E))
      (maximalIntegralCurve (I := 𝓘(ℝ, E)) (interiorField U X) x₀M) (interiorField U X)
      (maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) (interiorField U X) x₀M) :=
    isMIntegralCurveOn_maximalIntegralCurve hv
  have heqM : EqOn δM (maximalIntegralCurve (I := 𝓘(ℝ, E)) (interiorField U X) x₀M) I :=
    hδM_ic.eqOn_of_isPreconnected (hγM_ic.mono hsub) hI_ord.isPreconnected h0I
      (fun _ _ ↦ hv.contMDiffAt) (hδM0.trans maximalIntegralCurve_zero.symm)
  refine ⟨fun t ht ↦ ⟨hp_int, TauCeti.mem_flowDomain.mpr (hsub ht)⟩, fun t ht ↦ ?_⟩
  have hval := congrArg Subtype.val (heqM ht)
  have ht_int : δ t ∈ interior U := hU.interior_eq.symm ▸ (hδ t ht).1
  dsimp only [δM] at hval
  rw [dite_eq_left ht_int] at hval
  dsimp only
  rw [localFlow_eq_of_mem_interior X t hp_int, TauCeti.flowOf_apply]
  exact hval

/-- Finite-time escape from compact subsets: if $p \in U$ and `{t | (t, p) ∈ localFlowDomain U X}`
is bounded above, then for every compact $K \subseteq U$, `localFlow U X t p ∉ K` eventually as
$t \to (\sup \{t \mid (t, p) \in \mathrm{localFlowDomain}\ U\ X\})^-$. -/
theorem eventually_localFlow_notMem_of_bddAbove [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) {p : E} (hp : p ∈ U)
    (hbdd : BddAbove {t : ℝ | (t, p) ∈ localFlowDomain U X})
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ t in 𝓝[<] (sSup {t : ℝ | (t, p) ∈ localFlowDomain U X}), localFlow U X t p ∉ K := by
  have hp_int : p ∈ interior U := hU.interior_eq.symm ▸ hp
  have hv := contMDiff_interiorField hU hX
  let x₀M : interiorOpens U := ⟨p, hp_int⟩
  have hdom_eq : {t : ℝ | (t, p) ∈ localFlowDomain U X} =
      {t : ℝ | (t, x₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)} := by
    ext t
    simp [localFlowDomain, x₀M, hp_int]
  have h0_mem : (0 : ℝ) ∈
      {t : ℝ | (t, x₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)} :=
    TauCeti.mem_flowDomain_zero (hv x₀M)
  have hbdd' : BddAbove
      {t : ℝ | (t, x₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)} :=
    hdom_eq ▸ hbdd
  have hlub : IsLUB
      {t : ℝ | (t, x₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)}
      (sSup {t : ℝ | (t, x₀M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E)) (interiorField U X)}) :=
    isLUB_csSup ⟨0, h0_mem⟩ hbdd'
  let KM : Set (interiorOpens U) := (Subtype.val : interiorOpens U → E) ⁻¹' K
  have hKM : IsCompact KM := by
    have himg : (Subtype.val : interiorOpens U → E) '' KM = K := by
      ext x
      simp only [KM, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨?_, hx⟩⟩
      change x ∈ interior U
      rw [hU.interior_eq]
      exact hKU hx
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hK)
  rw [hdom_eq]
  filter_upwards [TauCeti.eventually_flowOf_notMem hv hlub hKM] with t ht
  rw [localFlow_eq_of_mem_interior X t hp_int]
  simpa [KM] using ht

/-- Domain-aware group law for `ODE.localFlow`: if $(s, p)$ and
$(t, \mathrm{localFlow}\ U\ X\ s\ p)$ lie in `ODE.localFlowDomain U X`, then
$(s + t, p) \in \mathrm{localFlowDomain}\ U\ X$ and
`localFlow U X t (localFlow U X s p) = localFlow U X (s + t) p`. -/
theorem localFlow_add {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {s t : ℝ} {p : E} (hs : (s, p) ∈ localFlowDomain U X)
    (ht : (t, localFlow U X s p) ∈ localFlowDomain U X) :
    (s + t, p) ∈ localFlowDomain U X ∧
      localFlow U X t (localFlow U X s p) = localFlow U X (s + t) p := by
  rcases hs with ⟨hp, hs'⟩
  have hval_s : localFlow U X s p =
      (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) s ⟨p, hp⟩).val :=
    localFlow_eq_of_mem_interior X s hp
  rcases ht with ⟨hq, ht'⟩
  have hsub_eq : (⟨localFlow U X s p, hq⟩ : interiorOpens U) =
      TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) s ⟨p, hp⟩ :=
    Subtype.ext hval_s
  rw [hsub_eq] at ht'
  have hv := contMDiff_interiorField hU hX
  obtain ⟨hst, heq⟩ := TauCeti.flowOf_add hv hs' ht'
  refine ⟨⟨hp, hst⟩, ?_⟩
  rw [localFlow_eq_of_mem_interior X t hq, hsub_eq, heq,
    localFlow_eq_of_mem_interior X (s + t) hp]

/-- Backward-time domain membership: if $(t, p) \in \mathrm{localFlowDomain}\ U\ X$, then
$(-t, \mathrm{localFlow}\ U\ X\ t\ p) \in \mathrm{localFlowDomain}\ U\ X$. -/
theorem neg_mem_localFlowDomain {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {t : ℝ} {p : E} (ht : (t, p) ∈ localFlowDomain U X) :
    (-t, localFlow U X t p) ∈ localFlowDomain U X := by
  rcases ht with ⟨hp, ht'⟩
  have hv := contMDiff_interiorField hU hX
  have hneg := TauCeti.neg_mem_flowDomain_flowOf hv ht'
  have hval : localFlow U X t p =
      (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) t ⟨p, hp⟩).val :=
    localFlow_eq_of_mem_interior X t hp
  have hq : localFlow U X t p ∈ interior U :=
    hval ▸ (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M :=
      interiorOpens U) (interiorField U X) t ⟨p, hp⟩).property
  have hsub_eq : (⟨localFlow U X t p, hq⟩ : interiorOpens U) =
      TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) t ⟨p, hp⟩ :=
    Subtype.ext hval
  exact ⟨hq, hsub_eq.symm ▸ hneg⟩

/-- Flowing for time $-t$ undoes flowing for time $t$. -/
theorem localFlow_neg_localFlow {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {t : ℝ} {p : E} (ht : (t, p) ∈ localFlowDomain U X) :
    localFlow U X (-t) (localFlow U X t p) = p := by
  rw [(localFlow_add hU hX ht (neg_mem_localFlowDomain hU hX ht)).2, add_neg_cancel,
    localFlow_zero]

/-- Joint $C^l$ regularity ($1 \le l$) of `ODE.localFlow` on `ODE.localFlowDomain U X`. -/
theorem contDiffOn_localFlow [CompleteSpace E] {l : ℕ∞} (hl : (1 : ℕ∞) ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U) :
    ContDiffOn ℝ l (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (localFlowDomain U X) := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  intro q hq
  rcases q with ⟨t₀, p₀⟩
  rcases hq with ⟨hp₀, ht₀⟩
  have hv := contMDiff_interiorField hU hX
  have hv1 := contMDiff_interiorField hU hX1
  have hflow_mdiff : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) l
      (fun r : ℝ × interiorOpens U ↦
        (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U) (interiorField U X) r.1 r.2).val)
      (t₀, ⟨p₀, hp₀⟩) := by
    have hbase := (TauCeti.contMDiffOn_flowOf hl hv).contMDiffAt
      ((TauCeti.isOpen_flowDomain hv1).mem_nhds ht₀)
    exact (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := interiorOpens U)).contMDiffAt.comp _ hbase
  let W : Opens (ℝ × E) := ⟨(Set.univ : Set ℝ) ×ˢ interior U, isOpen_univ.prod isOpen_interior⟩
  let e : W → ℝ × interiorOpens U := fun w ↦ (w.val.1, ⟨w.val.2, w.property.2⟩)
  have he_mdiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) l e := by
    have hfst : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) l (fun w : W ↦ w.val.1) :=
      contMDiff_fst.comp (contMDiff_subtypeVal (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (U := W))
    have hsnd_val : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) l (fun w : W ↦ w.val.2) :=
      contMDiff_snd.comp (contMDiff_subtypeVal (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (U := W))
    have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) l
        (fun w : W ↦ (⟨w.val.2, w.property.2⟩ : interiorOpens U)) :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff (interiorOpens U) _).mp hsnd_val
    exact hfst.prodMk hsnd
  let w₀ : W := ⟨(t₀, p₀), ⟨trivial, hp₀⟩⟩
  have hcomp_W : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) l
      ((fun r : ℝ × interiorOpens U ↦
        (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U)
          (interiorField U X) r.1 r.2).val) ∘ e) w₀ :=
    hflow_mdiff.comp w₀ he_mdiff.contMDiffAt
  have heq_W : (fun w : W ↦ localFlow U X w.val.1 w.val.2) =
      ((fun r : ℝ × interiorOpens U ↦
        (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := interiorOpens U)
          (interiorField U X) r.1 r.2).val) ∘ e) := by
    funext w
    exact localFlow_eq_of_mem_interior X w.val.1 w.property.2
  rw [← heq_W] at hcomp_W
  have hprod : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) l
      (fun r : ℝ × E ↦ localFlow U X r.1 r.2) (w₀ : ℝ × E) :=
    (contMDiffAt_subtype_iff (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (f := fun r : ℝ × E ↦ localFlow U X r.1 r.2) (U := W) (x := w₀)).mp hcomp_W
  have hid_prod : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) l
      (fun r : ℝ × E ↦ (r.1, r.2)) (t₀, p₀) :=
    (contDiff_fst (𝕜 := ℝ) (n := l)).contDiffAt.contMDiffAt.prodMk
      (contDiff_snd (𝕜 := ℝ) (n := l)).contDiffAt.contMDiffAt
  have hmdiff_ambient : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) l
      ((fun r : ℝ × E ↦ localFlow U X r.1 r.2) ∘ fun r : ℝ × E ↦ (r.1, r.2)) (t₀, p₀) :=
    hprod.comp (t₀, p₀) hid_prod
  exact (contMDiffAt_iff_contDiffAt.mp hmdiff_ambient).contDiffWithinAt

end LocalFlow

/-! #### 2. Completeness on $U$, bundled `Flow ℝ U`, and Fréchet pushforward -/

section Completeness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Completeness of an autonomous vector field $X : E \to E$ on $U \subseteq E$: every $(t, p)$
with $p \in U$ and $t \in \mathbb{R}$ belongs to `ODE.localFlowDomain U X`. -/
def IsCompleteOn (U : Set E) (X : E → E) : Prop :=
  ∀ p ∈ U, ∀ t : ℝ, (t, p) ∈ localFlowDomain U X

/-- Characterization of `ODE.IsCompleteOn`. -/
@[simp, grind =]
lemma isCompleteOn_iff {U : Set E} {X : E → E} :
    IsCompleteOn U X ↔ ∀ p ∈ U, ∀ t : ℝ, (t, p) ∈ localFlowDomain U X := Iff.rfl

/-- Definitional expansion of `ODE.IsCompleteOn`. -/
lemma isCompleteOn_def (U : Set E) (X : E → E) :
    IsCompleteOn U X ↔ ∀ p ∈ U, ∀ t : ℝ, (t, p) ∈ localFlowDomain U X := Iff.rfl

/-- Global-curve completeness criterion: if every initial point $p \in U$ admits a global curve
$\gamma : \mathbb{R} \to E$ staying in $U$ with $\gamma(0) = p$ and $\gamma'(t) = X(\gamma(t))$
for all $t \in \mathbb{R}$, then $X$ is complete on $U$. -/
theorem isCompleteOn_of_forall_exists_solution {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U)
    (hsol : ∀ p ∈ U, ∃ γ : ℝ → E, γ 0 = p ∧ ∀ t : ℝ, γ t ∈ U ∧ HasDerivAt γ (X (γ t)) t) :
    IsCompleteOn U X := by
  intro p hp t
  obtain ⟨γ, hγ0, hγ⟩ := hsol p hp
  exact (subset_localFlowDomain_and_eqOn_of_solution hU hX isOpen_univ ordConnected_univ
    (mem_univ 0) hγ0 (fun s _ ↦ hγ s)).1 t (mem_univ t)

/-- If $X$ is complete on open $U$, then `ODE.localFlowDomain U X = Set.univ ×ˢ U`. -/
theorem IsCompleteOn.localFlowDomain_eq {U : Set E} {X : E → E} (hc : IsCompleteOn U X) :
    localFlowDomain U X = Set.univ ×ˢ U := by
  refine Subset.antisymm (localFlowDomain_subset U X) ?_
  rintro ⟨t, p⟩ ⟨-, hp⟩
  exact hc p hp t

/-- Under `ODE.IsCompleteOn U X`, `ODE.localFlow` maps $U$ into $U$ for all $t \in \mathbb{R}$. -/
theorem IsCompleteOn.localFlow_mem {U : Set E} {X : E → E}
    (hc : IsCompleteOn U X) (t : ℝ) {p : E} (hp : p ∈ U) :
    localFlow U X t p ∈ U :=
  ODE.localFlow_mem (hc p hp t)

/-- Group law for `ODE.localFlow` under `ODE.IsCompleteOn U X`. -/
theorem IsCompleteOn.localFlow_add {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) (s t : ℝ) {p : E} (hp : p ∈ U) :
    localFlow U X t (localFlow U X s p) = localFlow U X (s + t) p :=
  (ODE.localFlow_add hU hX (hc p hp s) (hc _ (hc.localFlow_mem s hp) t)).2

/-- Trajectory ODE law for all $t \in \mathbb{R}$ under `ODE.IsCompleteOn U X`. -/
theorem IsCompleteOn.hasDerivAt_localFlow {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) (t : ℝ) {p : E} (hp : p ∈ U) :
    HasDerivAt (fun s ↦ localFlow U X s p) (X (localFlow U X t p)) t :=
  ODE.hasDerivAt_localFlow hU hX (hc p hp t)

/-- Joint $C^l$ regularity ($1 \le l$) on `Set.univ ×ˢ U` under `ODE.IsCompleteOn U X`. -/
theorem IsCompleteOn.contDiffOn_localFlow [CompleteSpace E] {l : ℕ∞} (hl : (1 : ℕ∞) ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U) (hc : IsCompleteOn U X) :
    ContDiffOn ℝ l (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (Set.univ ×ˢ U) := by
  rw [← hc.localFlowDomain_eq]
  exact ODE.contDiffOn_localFlow hl hU hX

/-- Bundled continuous flow `Flow ℝ U` induced by a complete $C^1$ vector field $X$ on an open
subset $U \subseteq E$ of a complete normed space. -/
def completeFlow [CompleteSpace E] {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) : Flow ℝ U where
  toFun t p := ⟨localFlow U X t p.val, hc.localFlow_mem t p.property⟩
  cont' := by
    have hcd := hc.contDiffOn_localFlow (l := 1) le_rfl hU hX
    have hcont_sub : Continuous (fun q : ℝ × U ↦ localFlow U X q.1 q.2.val) :=
      hcd.continuousOn.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp
        continuous_snd)) (fun q ↦ ⟨trivial, q.2.property⟩)
    exact Continuous.subtype_mk hcont_sub _
  map_add' t₁ t₂ p := Subtype.ext <| by
    dsimp only
    rw [hc.localFlow_add hU hX t₂ t₁ p.property, add_comm]
  map_zero' p := Subtype.ext (localFlow_zero U X p.val)

/-- Coercion of `ODE.completeFlow` to the ambient space $E$ equals `ODE.localFlow`. -/
@[simp, grind =]
theorem coe_completeFlow_apply [CompleteSpace E] {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) (t : ℝ) (p : U) :
    ((completeFlow hU hX hc t p : U) : E) = localFlow U X t p.val := by rfl

/-- Time-direction Fréchet derivative pushforward: for $(t, p) \in \mathrm{localFlowDomain}\ U\ X$,
applying `fderiv ℝ (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (t, p)` to `(1, 0)` gives
`X (localFlow U X t p)`. -/
theorem fderiv_localFlow_one_zero [CompleteSpace E] {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {t : ℝ} {p : E} (ht : (t, p) ∈ localFlowDomain U X) :
    fderiv ℝ (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (t, p) (1, 0) = X (localFlow U X t p) := by
  have hopen := isOpen_localFlowDomain hU hX
  have hdiff_at : DifferentiableAt ℝ (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (t, p) :=
    ((contDiffOn_localFlow (l := 1) le_rfl hU hX).contDiffAt (hopen.mem_nhds ht)).differentiableAt
      one_ne_zero
  have hemb : HasFDerivAt (fun s : ℝ ↦ (s, p))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const p t)
  have hcomp : HasDerivAt ((fun q : ℝ × E ↦ localFlow U X q.1 q.2) ∘ fun s : ℝ ↦ (s, p))
      ((fderiv ℝ (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (t, p)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) 1) t :=
    (hdiff_at.hasFDerivAt.comp t hemb).hasDerivAt
  have hcomp' : HasDerivAt (fun s ↦ localFlow U X s p)
      (fderiv ℝ (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (t, p) (1, 0)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using hcomp
  exact hcomp'.unique (hasDerivAt_localFlow hU hX ht)

end Completeness

end ODE
