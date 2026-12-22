module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Dynamics.Flow.ClosedOrbit

import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Flow Periods and Minimal Positive Periods

This module develops the theory of periodic $\mathbb{R}$-flows, minimal positive periods,
bridges to `Flow.periods` and `Flow.minimalPeriod` for continuous flows on $T_1$ spaces,
Euclidean division of periods, the $T_1$ infimum characterization of minimal periods, compactness
of periodic flow orbits, and translation-flow witnesses on additive circles and $\mathbb{R}$.

## Main declarations
- `Dynamics.IsPeriod`, `Dynamics.IsFlowPeriod`, `Dynamics.IsMinimalPeriod`,
  `Dynamics.HasMinimalPeriod`, `Dynamics.HasPeriodicOrbits`, `Dynamics.HasCommonMinimalPeriod`:
  flow periods, positive flow periods, minimal positive periods, and global periodic-orbit
  predicates.
- `Dynamics.mem_periods_iff_isPeriod`, `Dynamics.isMinimalPeriod_minimalPeriod_of_pos`,
  `Dynamics.IsMinimalPeriod.eq_flow_minimalPeriod`: bridges between `Dynamics.IsPeriod` /
  `Dynamics.IsMinimalPeriod` and `Flow.periods` / `Flow.minimalPeriod` on continuous flows.
- `Dynamics.IsMinimalPeriod.exists_int_mul_eq_of_isPeriod`,
  `Dynamics.hasMinimalPeriod_iff_exists_isFlowPeriod_and_not_fixed`: Euclidean division of periods
  and topological $T_1$ infimum characterization of minimal periods.
- `Dynamics.flowOrbit`, `Dynamics.flowOrbitTrajectory`, `Dynamics.compact_orbit_of_isMinimalPeriod`,
  `Dynamics.addCircleTranslationFlow`, `Dynamics.realAddFlow`: flow orbits, orbit-valued
  trajectories, compactness of periodic orbits, and concrete circle/line translation flows.

## Source correspondence
- Section: `Dynamics.IsPeriod`,
  `Dynamics.IsMinimalPeriod`, `Dynamics.flowOrbit`, `Dynamics.mem_periods_iff_isPeriod`,
  `Dynamics.isMinimalPeriod_minimalPeriod_of_pos`, `Dynamics.IsMinimalPeriod.eq_flow_minimalPeriod`
- Definition: `Dynamics.IsPeriod`,
  `Dynamics.isPeriod_def`, `Dynamics.isPeriod_iff`, `Dynamics.IsFlowPeriod`,
  `Dynamics.isFlowPeriod_def`, `Dynamics.isFlowPeriod_iff`, `Dynamics.IsFlowPeriod.isPeriod`,
  `Dynamics.IsMinimalPeriod`, `Dynamics.isMinimalPeriod_def`, `Dynamics.isMinimalPeriod_iff`,
  `Dynamics.IsMinimalPeriod.unique`, `Dynamics.HasMinimalPeriod`, `Dynamics.hasMinimalPeriod_def`,
  `Dynamics.hasMinimalPeriod_iff`, `Dynamics.IsMinimalPeriod.hasMinimalPeriod`,
  `Dynamics.HasPeriodicOrbits`, `Dynamics.hasPeriodicOrbits_def`, `Dynamics.hasPeriodicOrbits_iff`,
  `Dynamics.HasPeriodicOrbits.hasMinimalPeriod`, `Dynamics.HasCommonMinimalPeriod`,
  `Dynamics.hasCommonMinimalPeriod_def`, `Dynamics.hasCommonMinimalPeriod_iff`,
  `Dynamics.HasCommonMinimalPeriod.hasPeriodicOrbits`, `Dynamics.mem_periods_iff_isPeriod`,
  `Dynamics.isMinimalPeriod_minimalPeriod_of_pos`, `Dynamics.IsMinimalPeriod.eq_flow_minimalPeriod`
- Proposition: `Dynamics.flow_sub_eq_iff`,
  `Dynamics.IsPeriod.zero`, `Dynamics.IsPeriod.flow_add_eq`, `Dynamics.IsPeriod.periodic`,
  `Dynamics.IsPeriod.add`, `Dynamics.IsPeriod.neg`, `Dynamics.IsPeriod.sub`,
  `Dynamics.IsPeriod.nsmul`, `Dynamics.IsPeriod.zsmul`, `Dynamics.IsPeriod.flow_add_int_mul`,
  `Dynamics.IsPeriod.flow`, `Dynamics.isPeriod_flow_iff`, `Dynamics.IsMinimalPeriod.pos`,
  `Dynamics.IsMinimalPeriod.isFlowPeriod`, `Dynamics.IsMinimalPeriod.isPeriod`,
  `Dynamics.IsMinimalPeriod.le_of_isFlowPeriod`, `Dynamics.IsMinimalPeriod.flow`,
  `Dynamics.isMinimalPeriod_flow_iff`, `Dynamics.IsMinimalPeriod.eq_of_flow_eq_on_Ico`,
  `Dynamics.IsMinimalPeriod.injOn_Ico`, `Dynamics.isMinimalPeriod_congr_conjugate`
- Theorem:
  `Dynamics.IsMinimalPeriod.exists_int_mul_eq_of_isPeriod`,
  `Dynamics.IsMinimalPeriod.flow_eq_self_iff`, `Dynamics.IsMinimalPeriod.flow_eq_flow_iff`,
  `Dynamics.IsMinimalPeriod.exists_nat_mul_eq_of_isFlowPeriod`,
  `Dynamics.IsMinimalPeriod.eq_of_isFlowPeriod_of_forall_div_ne`,
  `Dynamics.IsMinimalPeriod.isMinimalPeriod_of_isFlowPeriod_of_forall_div_ne`,
  `Dynamics.hasMinimalPeriod_iff_exists_isFlowPeriod_and_not_fixed`
- Theorem: `Dynamics.flowOrbit`, `Dynamics.flowOrbit_def`,
  `Dynamics.mem_flowOrbit_iff`, `Dynamics.flowOrbitTrajectory`, `Dynamics.flowOrbitTrajectory_def`,
  `Dynamics.flowOrbitTrajectory_apply`, `Dynamics.IsPeriod.periodic_flowOrbitTrajectory`,
  `Dynamics.compact_orbit_of_isMinimalPeriod`
- Theorem:
  `Dynamics.coe_addCircle_ne_zero_of_pos_of_lt`, `Dynamics.nontrivial_addCircle_of_pos`,
  `Dynamics.addCircleTranslationFlow`, `Dynamics.addCircleTranslationFlow_def`,
  `Dynamics.addCircleTranslationFlow_apply`, `Dynamics.isMinimalPeriod_addCircleTranslationFlow`,
  `Dynamics.hasMinimalPeriod_addCircleTranslationFlow`,
  `Dynamics.hasCommonMinimalPeriod_addCircleTranslationFlow`,
  `Dynamics.hasPeriodicOrbits_addCircleTranslationFlow`,
  `Dynamics.exists_nontrivial_hasCommonMinimalPeriod`,
  `Dynamics.exists_nontrivial_hasPeriodicOrbits`,
  `Dynamics.not_isMinimalPeriod_two_mul_addCircleTranslationFlow`, `Dynamics.realAddFlow`,
  `Dynamics.realAddFlow_def`, `Dynamics.realAddFlow_apply`,
  `Dynamics.not_isPeriod_realTranslationFlow`, `Dynamics.not_isFlowPeriod_realTranslationFlow`,
  `Dynamics.not_hasMinimalPeriod_realTranslationFlow`,
  `Dynamics.not_hasPeriodicOrbits_realTranslationFlow`,
  `Dynamics.not_hasCommonMinimalPeriod_realTranslationFlow`
-/

@[expose] public section

section FlowPeriod

namespace Dynamics

open Set

variable {α : Type*}

private lemma flow_neg_cancel {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) (t : ℝ) (x : α) :
    flow (-t) (flow t x) = x := by
  rw [← hadd, neg_add_cancel, hzero]

/-- If $\varphi : \mathbb{R} \to \alpha \to \alpha$ satisfies $\varphi_0(y) = y$ and
$\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, then $\varphi_{s - t}(x) = x$ if and only if
$\varphi_s(x) = \varphi_t(x)$. -/
lemma flow_sub_eq_iff {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) (s t : ℝ) (x : α) :
    flow (s - t) x = x ↔ flow s x = flow t x := by
  rw [← (Function.LeftInverse.injective (flow_neg_cancel hzero hadd t)).eq_iff, ← hadd,
    add_sub_cancel]

/-- Period of a map $\varphi : \mathbb{R} \to \alpha \to \alpha$ at $x \in \alpha$:
$\varphi_T(x) = x$. -/
def IsPeriod (flow : ℝ → α → α) (x : α) (T : ℝ) : Prop := flow T x = x

/-- Definitional characterization of `Dynamics.IsPeriod`. -/
lemma isPeriod_def (flow : ℝ → α → α) (x : α) (T : ℝ) :
    IsPeriod flow x T = (flow T x = x) := rfl

/-- Simp characterization of `Dynamics.IsPeriod`: $T$ is a period of $\varphi$ at $x$ if and only
if $\varphi_T(x) = x$. -/
@[simp, grind =]
lemma isPeriod_iff {flow : ℝ → α → α} {x : α} {T : ℝ} :
    IsPeriod flow x T ↔ flow T x = x := Iff.rfl

/-- At $T = 0$, $0$ is a period of every point $x \in \alpha$ whenever $\varphi_0(y) = y$ for all
$y \in \alpha$. -/
theorem IsPeriod.zero {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x) (x : α) :
    IsPeriod flow x 0 := hzero x

/-- If $\varphi$ satisfies $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$ and $T$ is a period of
$\varphi$ at $x$, then $\varphi_{t + T}(x) = \varphi_t(x)$ for all $t \in \mathbb{R}$. -/
lemma IsPeriod.flow_add_eq {flow : ℝ → α → α} (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {x : α} {T : ℝ} (h : IsPeriod flow x T) (t : ℝ) : flow (t + T) x = flow t x := by
  rw [hadd, h]

/-- If $\varphi$ satisfies $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$ and $T$ is a period of
$\varphi$ at $x$, then the trajectory $t \mapsto \varphi_t(x)$ is $T$-periodic. -/
lemma IsPeriod.periodic {flow : ℝ → α → α} (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {x : α} {T : ℝ} (h : IsPeriod flow x T) : Function.Periodic (fun t : ℝ ↦ flow t x) T :=
  fun t ↦ h.flow_add_eq hadd t

/-- Under the additive law $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, the sum $T_1 + T_2$ of
two periods of $x$ is again a period of $x$. -/
theorem IsPeriod.add {flow : ℝ → α → α} (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {x : α} {T₁ T₂ : ℝ} (h₁ : IsPeriod flow x T₁) (h₂ : IsPeriod flow x T₂) :
    IsPeriod flow x (T₁ + T₂) := by
  rw [isPeriod_iff, hadd, h₂, h₁]

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, the negation
$-T$ of a period $T$ of $x$ is again a period of $x$. -/
theorem IsPeriod.neg {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T) :
    IsPeriod flow x (-T) :=
  (congr_arg (flow (-T)) h.symm).trans (flow_neg_cancel hzero hadd T x)

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, the difference
$T_1 - T_2$ of two periods of $x$ is again a period of $x$. -/
theorem IsPeriod.sub {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T₁ T₂ : ℝ}
    (h₁ : IsPeriod flow x T₁) (h₂ : IsPeriod flow x T₂) : IsPeriod flow x (T₁ - T₂) :=
  sub_eq_add_neg T₁ T₂ ▸ h₁.add hadd (h₂.neg hzero hadd)

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, any
natural-number multiple $n T$ of a period $T$ of $x$ is again a period of $x$. -/
theorem IsPeriod.nsmul {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T)
    (n : ℕ) : IsPeriod flow x ((n : ℝ) * T) := by
  simpa [isPeriod_iff, hzero x] using (h.periodic hadd).nat_mul n 0

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, any integer
multiple $k T$ of a period $T$ of $x$ is again a period of $x$. -/
theorem IsPeriod.zsmul {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T)
    (k : ℤ) : IsPeriod flow x ((k : ℝ) * T) := by
  simpa [isPeriod_iff, hzero x] using (h.periodic hadd).int_mul k 0

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, adding any
integer multiple $k T$ of a period $T$ of $x$ to $t$ preserves $\varphi_t(x)$. -/
lemma IsPeriod.flow_add_int_mul {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T)
    (t : ℝ) (k : ℤ) : flow (t + (k : ℝ) * T) x = flow t x :=
  (h.zsmul hzero hadd k).flow_add_eq hadd t

/-- Under $\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, any period $T$ of $x$ is also a period
of $\varphi_s(x)$. -/
lemma IsPeriod.flow {flow : ℝ → α → α} (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {x : α} {T : ℝ} (h : IsPeriod flow x T) (s : ℝ) : IsPeriod flow (flow s x) T := by
  rw [isPeriod_iff, ← hadd, add_comm, hadd, h]

/-- Under $\varphi_0(y) = y$ and $\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, periods are
invariant along trajectories: $T$ is a period of $\varphi_s(x)$ if and only if $T$ is a period of
$x$. -/
theorem isPeriod_flow_iff {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) (s : ℝ) (x : α) (T : ℝ) :
    IsPeriod flow (flow s x) T ↔ IsPeriod flow x T :=
  ⟨fun h ↦ flow_neg_cancel hzero hadd s x ▸ h.flow hadd (-s), fun h ↦ h.flow hadd s⟩

/-- Positive flow period of $\varphi : \mathbb{R} \to \alpha \to \alpha$ at $x$:
$0 < T$ and $\varphi_T(x) = x$. -/
def IsFlowPeriod (flow : ℝ → α → α) (x : α) (T : ℝ) : Prop := 0 < T ∧ flow T x = x

/-- Definitional characterization of `Dynamics.IsFlowPeriod`. -/
lemma isFlowPeriod_def (flow : ℝ → α → α) (x : α) (T : ℝ) :
    IsFlowPeriod flow x T = (0 < T ∧ flow T x = x) := rfl

/-- Simp characterization of `Dynamics.IsFlowPeriod`: $T$ is a positive flow period of $\varphi$
at $x$ if and only if $0 < T$ and $\varphi_T(x) = x$. -/
@[simp, grind =]
lemma isFlowPeriod_iff {flow : ℝ → α → α} {x : α} {T : ℝ} :
    IsFlowPeriod flow x T ↔ 0 < T ∧ flow T x = x := Iff.rfl

/-- Every positive flow period of $x$ is a period of $x$. -/
theorem IsFlowPeriod.isPeriod {flow : ℝ → α → α} {x : α} {T : ℝ} (h : IsFlowPeriod flow x T) :
    IsPeriod flow x T := h.2

/-- Minimal positive period of $\varphi : \mathbb{R} \to \alpha \to \alpha$ at $x$: $T > 0$,
$\varphi_T(x) = x$, and no smaller $t \in (0, T)$ fixes $x$. -/
def IsMinimalPeriod (flow : ℝ → α → α) (x : α) (T : ℝ) : Prop :=
  0 < T ∧ flow T x = x ∧ ∀ t, 0 < t → t < T → flow t x ≠ x

/-- Definitional characterization of `Dynamics.IsMinimalPeriod`. -/
lemma isMinimalPeriod_def (flow : ℝ → α → α) (x : α) (T : ℝ) :
    IsMinimalPeriod flow x T = (0 < T ∧ flow T x = x ∧ ∀ t, 0 < t → t < T → flow t x ≠ x) :=
  rfl

/-- Simp characterization of `Dynamics.IsMinimalPeriod`. -/
@[simp, grind =]
lemma isMinimalPeriod_iff {flow : ℝ → α → α} {x : α} {T : ℝ} :
    IsMinimalPeriod flow x T ↔ 0 < T ∧ flow T x = x ∧ ∀ t, 0 < t → t < T → flow t x ≠ x := Iff.rfl

/-- Any minimal positive period $T$ satisfies $0 < T$. -/
lemma IsMinimalPeriod.pos {flow : ℝ → α → α} {x : α} {T : ℝ} (h : IsMinimalPeriod flow x T) :
    0 < T := h.1

/-- Every minimal positive period of $x$ is a positive flow period of $x$. -/
lemma IsMinimalPeriod.isFlowPeriod {flow : ℝ → α → α} {x : α} {T : ℝ}
    (h : IsMinimalPeriod flow x T) : IsFlowPeriod flow x T := ⟨h.1, h.2.1⟩

/-- Every minimal positive period of $x$ is a period of $x$. -/
lemma IsMinimalPeriod.isPeriod {flow : ℝ → α → α} {x : α} {T : ℝ} (h : IsMinimalPeriod flow x T) :
    IsPeriod flow x T := h.2.1

/-- A minimal positive period $T$ of $x$ is less than or equal to every positive flow period $P$
of $x$. -/
lemma IsMinimalPeriod.le_of_isFlowPeriod {flow : ℝ → α → α} {x : α} {T P : ℝ}
    (h : IsMinimalPeriod flow x T) (hP : IsFlowPeriod flow x P) : T ≤ P := by
  by_contra! hlt
  exact h.2.2 P hP.1 hlt hP.2

/-- The minimal positive period of a point $x$ under $\varphi$ is unique if it exists. -/
theorem IsMinimalPeriod.unique {flow : ℝ → α → α} {x : α} {T₁ T₂ : ℝ}
    (h₁ : IsMinimalPeriod flow x T₁) (h₂ : IsMinimalPeriod flow x T₂) : T₁ = T₂ :=
  le_antisymm (h₁.le_of_isFlowPeriod h₂.isFlowPeriod) (h₂.le_of_isFlowPeriod h₁.isFlowPeriod)

/-- Under $\varphi_0(y) = y$ and $\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, if $T$ is the
minimal positive period of $x$, then $T$ is the minimal positive period of $\varphi_s(x)$. -/
lemma IsMinimalPeriod.flow {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (h : IsMinimalPeriod flow x T) (s : ℝ) : IsMinimalPeriod flow (flow s x) T :=
  ⟨h.1, h.isPeriod.flow hadd s, fun t ht₀ htT ht ↦
    h.2.2 t ht₀ htT ((isPeriod_flow_iff hzero hadd s x t).mp ht)⟩

/-- Under $\varphi_0(y) = y$ and $\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, minimal positive
periods are invariant along trajectories. -/
theorem isMinimalPeriod_flow_iff {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) (s : ℝ) (x : α) (T : ℝ) :
    IsMinimalPeriod flow (flow s x) T ↔ IsMinimalPeriod flow x T :=
  ⟨fun h ↦ flow_neg_cancel hzero hadd s x ▸ h.flow hzero hadd (-s), fun h ↦ h.flow hzero hadd s⟩

/-- Under $\varphi_0(y) = y$ and $\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, if $T$ is the
minimal positive period of $x$ and $s, t \in [0, T)$ satisfy $\varphi_s(x) = \varphi_t(x)$, then
$s = t$. -/
theorem IsMinimalPeriod.eq_of_flow_eq_on_Ico {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (h : IsMinimalPeriod flow x T) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T)
    (heq : flow s x = flow t x) : s = t := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact (h.2.2 (t - s) (sub_pos.mpr hlt) (by linarith [hs.1, ht.2])
      ((flow_sub_eq_iff hzero hadd t s x).mpr heq.symm)).elim
  · rfl
  · exact (h.2.2 (s - t) (sub_pos.mpr hgt) (by linarith [ht.1, hs.2])
      ((flow_sub_eq_iff hzero hadd s t x).mpr heq)).elim

/-- Under $\varphi_0(y) = y$ and $\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, if $T$ is the
minimal positive period of $x$, then $t \mapsto \varphi_t(x)$ is injective on $[0, T)$. -/
theorem IsMinimalPeriod.injOn_Ico {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (h : IsMinimalPeriod flow x T) : InjOn (fun t : ℝ ↦ flow t x) (Ico 0 T) :=
  fun _ hs _ ht heq ↦ h.eq_of_flow_eq_on_Ico hzero hadd hs ht heq

/-- Minimal positive periods are preserved under equivariant bijections between flows. -/
theorem isMinimalPeriod_congr_conjugate {β : Type*} {flow₁ : ℝ → α → α} {flow₂ : ℝ → β → β}
    (e : α ≃ β) (hconj : ∀ t x, flow₂ t (e x) = e (flow₁ t x)) (x : α) (T : ℝ) :
    IsMinimalPeriod flow₂ (e x) T ↔ IsMinimalPeriod flow₁ x T := by
  simp only [isMinimalPeriod_iff, hconj, ne_eq, e.injective.eq_iff]

/-- A point $x \in \alpha$ admits a minimal positive period under $\varphi$. -/
def HasMinimalPeriod (flow : ℝ → α → α) (x : α) : Prop := ∃ T : ℝ, IsMinimalPeriod flow x T

/-- Definitional characterization of `Dynamics.HasMinimalPeriod`. -/
lemma hasMinimalPeriod_def (flow : ℝ → α → α) (x : α) :
    HasMinimalPeriod flow x = ∃ T : ℝ, IsMinimalPeriod flow x T := rfl

/-- Simp characterization of `Dynamics.HasMinimalPeriod`. -/
@[simp, grind =]
lemma hasMinimalPeriod_iff {flow : ℝ → α → α} {x : α} :
    HasMinimalPeriod flow x ↔ ∃ T : ℝ, IsMinimalPeriod flow x T := Iff.rfl

/-- If $T$ is the minimal positive period of $x$ under $\varphi$, then $x$ admits a minimal
positive period. -/
theorem IsMinimalPeriod.hasMinimalPeriod {flow : ℝ → α → α} {x : α} {T : ℝ}
    (h : IsMinimalPeriod flow x T) : HasMinimalPeriod flow x := ⟨T, h⟩

/-- Every point $x \in \alpha$ admits a minimal positive period under $\varphi$. -/
def HasPeriodicOrbits (flow : ℝ → α → α) : Prop := ∀ x : α, ∃ T : ℝ, IsMinimalPeriod flow x T

/-- Definitional characterization of `Dynamics.HasPeriodicOrbits`. -/
lemma hasPeriodicOrbits_def (flow : ℝ → α → α) :
    HasPeriodicOrbits flow = ∀ x : α, ∃ T : ℝ, IsMinimalPeriod flow x T := rfl

/-- Simp characterization of `Dynamics.HasPeriodicOrbits`. -/
@[simp, grind =]
lemma hasPeriodicOrbits_iff {flow : ℝ → α → α} :
    HasPeriodicOrbits flow ↔ ∀ x : α, ∃ T : ℝ, IsMinimalPeriod flow x T := Iff.rfl

/-- If $\varphi$ has periodic orbits, then every point $x \in \alpha$ admits a minimal positive
period. -/
theorem HasPeriodicOrbits.hasMinimalPeriod {flow : ℝ → α → α} (h : HasPeriodicOrbits flow)
    (x : α) : HasMinimalPeriod flow x := h x

/-- There exists $T > 0$ that is the minimal positive period of every point $x \in \alpha$. -/
def HasCommonMinimalPeriod (flow : ℝ → α → α) : Prop := ∃ T : ℝ, ∀ x : α, IsMinimalPeriod flow x T

/-- Definitional characterization of `Dynamics.HasCommonMinimalPeriod`. -/
lemma hasCommonMinimalPeriod_def (flow : ℝ → α → α) :
    HasCommonMinimalPeriod flow = ∃ T : ℝ, ∀ x : α, IsMinimalPeriod flow x T := rfl

/-- Simp characterization of `Dynamics.HasCommonMinimalPeriod`. -/
@[simp, grind =]
lemma hasCommonMinimalPeriod_iff {flow : ℝ → α → α} :
    HasCommonMinimalPeriod flow ↔ ∃ T : ℝ, ∀ x : α, IsMinimalPeriod flow x T := Iff.rfl

/-- If $\varphi$ has a common minimal positive period, then $\varphi$ has periodic orbits. -/
theorem HasCommonMinimalPeriod.hasPeriodicOrbits {flow : ℝ → α → α}
    (h : HasCommonMinimalPeriod flow) : HasPeriodicOrbits flow :=
  let ⟨T, hT⟩ := h
  fun x ↦ ⟨T, hT x⟩

/-- A real number $T$ belongs to `Flow.periods ϕ x` if and only if $T$ is a period of $\varphi$ at
$x$. -/
theorem mem_periods_iff_isPeriod [TopologicalSpace α] (ϕ : Flow ℝ α) (x : α) (T : ℝ) :
    T ∈ ϕ.periods x ↔ IsPeriod ϕ x T := ϕ.mem_periods

/-- Whenever `ϕ.minimalPeriod x > 0` on a $T_1$ space, `ϕ.minimalPeriod x` is the minimal positive
period of $\varphi$ at $x$. -/
theorem isMinimalPeriod_minimalPeriod_of_pos [TopologicalSpace α] [T1Space α] (ϕ : Flow ℝ α)
    {x : α} (hpos : 0 < ϕ.minimalPeriod x) : IsMinimalPeriod ϕ x (ϕ.minimalPeriod x) :=
  ⟨hpos, ϕ.apply_minimalPeriod x, fun _ ht₀ htlt hfix ↦
    htlt.not_ge (ϕ.minimalPeriod_le hfix ht₀)⟩

/-- On a $T_1$ space, any minimal positive period $T$ of a continuous flow $\varphi$ at $x$ equals
`ϕ.minimalPeriod x`. -/
theorem IsMinimalPeriod.eq_flow_minimalPeriod [TopologicalSpace α] [T1Space α] (ϕ : Flow ℝ α)
    {x : α} {T : ℝ} (h : IsMinimalPeriod ϕ x T) : T = ϕ.minimalPeriod x := by
  have hpos : 0 < ϕ.minimalPeriod x := ϕ.minimalPeriod_pos_iff.mpr
    ⟨⟨T / 2, h.2.2 (T / 2) (half_pos h.1) (half_lt_self h.1)⟩, T, h.1.ne', h.2.1⟩
  exact h.unique (isMinimalPeriod_minimalPeriod_of_pos ϕ hpos)

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, every period $P$
of $x$ is an integer multiple of the minimal positive period $T$ of $x$. -/
theorem IsMinimalPeriod.exists_int_mul_eq_of_isPeriod {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T P : ℝ}
    (hmin : IsMinimalPeriod flow x T) (hP : IsPeriod flow x P) : ∃ k : ℤ, P = (k : ℝ) * T := by
  let k : ℤ := ⌊P / T⌋
  have hle : 0 ≤ P - (k : ℝ) * T :=
    sub_nonneg.mpr ((le_div_iff₀ hmin.pos).mp (Int.floor_le (P / T)))
  have hlt : P - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hmin.pos).mp (Int.lt_floor_add_one (P / T))]
  exact hle.eq_or_lt.elim (fun h0 ↦ ⟨k, sub_eq_zero.mp h0.symm⟩) fun hpos ↦
    (hmin.2.2 _ hpos hlt (hP.sub hzero hadd (hmin.isPeriod.zsmul hzero hadd k))).elim

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$,
$\varphi_t(x) = x$ holds if and only if $t$ is an integer multiple of the minimal positive period
$T$ of $x$. -/
theorem IsMinimalPeriod.flow_eq_self_iff {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) (t : ℝ) : flow t x = x ↔ ∃ k : ℤ, t = ↑k * T :=
  ⟨fun ht ↦ hmin.exists_int_mul_eq_of_isPeriod hzero hadd ht,
    fun ⟨k, hk⟩ ↦ hk ▸ hmin.isPeriod.zsmul hzero hadd k⟩

/-- Under $\varphi_0(y) = y$ and $\varphi_{u + v}(y) = \varphi_u(\varphi_v(y))$, trajectory
coincidence $\varphi_s(x) = \varphi_t(x)$ holds if and only if $s - t = k T$ for some
$k \in \mathbb{Z}$, where $T$ is the minimal positive period of $x$. -/
theorem IsMinimalPeriod.flow_eq_flow_iff {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) (s t : ℝ) :
    flow s x = flow t x ↔ ∃ k : ℤ, s - t = ↑k * T := by
  rw [← flow_sub_eq_iff hzero hadd, hmin.flow_eq_self_iff hzero hadd]

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, every positive
flow period $P > 0$ of $x$ is a positive natural-number multiple $m T$ ($1 \le m$) of the minimal
positive period $T$. -/
theorem IsMinimalPeriod.exists_nat_mul_eq_of_isFlowPeriod {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T P : ℝ} (hmin : IsMinimalPeriod flow x T) (hP : IsFlowPeriod flow x P) :
    ∃ m : ℕ, 1 ≤ m ∧ P = (m : ℝ) * T := by
  obtain ⟨k, hk⟩ := hmin.exists_int_mul_eq_of_isPeriod hzero hadd hP.2
  have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left (hk ▸ hP.1) hmin.pos.le)
  lift k to ℕ using hk_pos.le
  exact ⟨k, by omega, by exact_mod_cast hk⟩

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, a positive flow
period $P$ of $x$ equals the minimal positive period $T$ whenever $\varphi_{P / m}(x) \neq x$ for
every integer $m \ge 2$. -/
theorem IsMinimalPeriod.eq_of_isFlowPeriod_of_forall_div_ne {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T P : ℝ} (hmin : IsMinimalPeriod flow x T) (hP : IsFlowPeriod flow x P)
    (hdiv : ∀ m : ℕ, 2 ≤ m → flow (P / ↑m) x ≠ x) : P = T := by
  obtain ⟨m, hm1, hPm⟩ := hmin.exists_nat_mul_eq_of_isFlowPeriod hzero hadd hP
  obtain rfl | hm2 : m = 1 ∨ 2 ≤ m := by omega
  · simpa using hPm
  · exact (hdiv m hm2
      (by rw [hPm, mul_div_cancel_left₀ T (by positivity)]; exact hmin.2.1)).elim

/-- Under $\varphi_0(y) = y$ and $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, if $x$ admits a
minimal positive period $T$, then a positive flow period $P$ of $x$ is minimal whenever no proper
submultiple $P / m$ ($m \ge 2$) fixes $x$. -/
theorem IsMinimalPeriod.isMinimalPeriod_of_isFlowPeriod_of_forall_div_ne {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T P : ℝ} (hmin : IsMinimalPeriod flow x T) (hP : IsFlowPeriod flow x P)
    (hdiv : ∀ m : ℕ, 2 ≤ m → flow (P / ↑m) x ≠ x) : IsMinimalPeriod flow x P := by
  rwa [hmin.eq_of_isFlowPeriod_of_forall_div_ne hzero hadd hP hdiv]

/-- On a $T_1$ topological space, if $\varphi_0(y) = y$,
$\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, and $t \mapsto \varphi_t(x)$ is continuous, then
$x$ admits a minimal positive period if and only if $x$ admits a positive flow period and is not a
fixed point of $\varphi$. -/
theorem hasMinimalPeriod_iff_exists_isFlowPeriod_and_not_fixed [TopologicalSpace α] [T1Space α]
    {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    (hcont : Continuous (fun t : ℝ ↦ flow t x)) :
    HasMinimalPeriod flow x ↔ (∃ T : ℝ, IsFlowPeriod flow x T) ∧ ¬ (∀ t : ℝ, flow t x = x) := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨⟨T, hT.isFlowPeriod⟩,
    fun hfix ↦ hT.2.2 (T / 2) (half_pos hT.1) (half_lt_self hT.1) (hfix (T / 2))⟩,
    fun ⟨⟨T₁, hT₁⟩, hnotfix⟩ ↦ ?_⟩
  let P : Set ℝ := {t : ℝ | IsFlowPeriod flow x t}
  let S : Set ℝ := {t : ℝ | flow t x = x}
  have hP_ne : P.Nonempty := ⟨T₁, hT₁⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hS_closed : IsClosed S := isClosed_singleton.preimage hcont
  let T₀ : ℝ := sInf P
  have hT₀_pos : 0 < T₀ := (le_csInf hP_ne fun _ ht ↦ ht.1.le).lt_of_ne' fun h0 ↦ hnotfix fun r ↦
    hS_closed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨δ, hδ, hδε⟩ := (csInf_lt_iff hP_bdd hP_ne).mp (by linarith : sInf P < ε)
      let k : ℤ := ⌊r / δ⌋
      refine ⟨(k : ℝ) * δ, (isPeriod_iff.mpr hδ.2).zsmul hzero hadd k, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hδ.1).mp (Int.floor_le _)))]
      linarith [(div_lt_iff₀ hδ.1).mp (Int.lt_floor_add_one (r / δ))])
  exact ⟨T₀, hT₀_pos, hS_closed.closure_subset (closure_mono (fun t (ht : t ∈ P) ↦ ht.2)
    (csInf_mem_closure hP_ne hP_bdd)), fun t ht0 htT₀ hfl ↦
      htT₀.not_ge (csInf_le hP_bdd ⟨ht0, hfl⟩)⟩

/-- The orbit $\mathcal{O}(x) = \{\varphi_t(x) \mid t \in \mathbb{R}\}$ of $x \in \alpha$ under
$\varphi$. -/
def flowOrbit (flow : ℝ → α → α) (x : α) : Set α := range (fun t : ℝ ↦ flow t x)

/-- Simp characterization of membership in `Dynamics.flowOrbit`. -/
@[simp, grind =]
lemma mem_flowOrbit_iff {flow : ℝ → α → α} {x y : α} :
    y ∈ flowOrbit flow x ↔ ∃ t : ℝ, flow t x = y := Iff.rfl

/-- Definitional equality for `Dynamics.flowOrbit`. -/
lemma flowOrbit_def (flow : ℝ → α → α) (x : α) :
    flowOrbit flow x = range (fun t : ℝ ↦ flow t x) := rfl

/-- The orbit-valued trajectory $t \mapsto \varphi_t(x) \in \mathcal{O}(x)$. -/
def flowOrbitTrajectory (flow : ℝ → α → α) (x : α) (t : ℝ) : ↥(flowOrbit flow x) :=
  ⟨flow t x, ⟨t, rfl⟩⟩

/-- Coercion to $\alpha$ of `Dynamics.flowOrbitTrajectory` at time $t$ equals $\varphi_t(x)$. -/
@[simp, grind =]
lemma flowOrbitTrajectory_apply (flow : ℝ → α → α) (x : α) (t : ℝ) :
    (flowOrbitTrajectory flow x t : α) = flow t x := rfl

/-- Definitional equality for `Dynamics.flowOrbitTrajectory`. -/
lemma flowOrbitTrajectory_def (flow : ℝ → α → α) (x : α) (t : ℝ) :
    flowOrbitTrajectory flow x t = ⟨flow t x, ⟨t, rfl⟩⟩ := rfl

/-- Under $\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, if $T$ is a period of $x$, then the
orbit-valued trajectory `Dynamics.flowOrbitTrajectory` is $T$-periodic. -/
lemma IsPeriod.periodic_flowOrbitTrajectory {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T) :
    Function.Periodic (flowOrbitTrajectory flow x) T :=
  fun t ↦ Subtype.ext (h.flow_add_eq hadd t)

/-- Any orbit with minimal positive period $T > 0$ and continuous trajectory is compact. -/
theorem compact_orbit_of_isMinimalPeriod [TopologicalSpace α] {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T : ℝ} (hmin : IsMinimalPeriod flow x T) (hcont : Continuous (fun t : ℝ ↦ flow t x)) :
    IsCompact (flowOrbit flow x) := by
  have hcov : flowOrbit flow x = (fun t : ℝ ↦ flow t x) '' Icc 0 T := by
    ext y
    simp only [mem_flowOrbit_iff, mem_image, mem_Icc]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨Int.fract (t / T) * T, ⟨mul_nonneg (Int.fract_nonneg _) hmin.pos.le,
      mul_le_of_le_one_left hmin.pos.le (Int.fract_lt_one _).le⟩, ?_⟩, fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
    have hfract : Int.fract (t / T) * T = t + ((-⌊t / T⌋ : ℤ) : ℝ) * T := by
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ hmin.pos.ne']
      push_cast
      ring
    rw [← ht, hfract, hmin.isPeriod.flow_add_int_mul hzero hadd]
  rw [hcov]
  exact isCompact_Icc.image hcont

/-- Any real number $s \in (0, T_0)$ has nonzero image in $\mathbb{R} / T_0 \mathbb{Z}$. -/
lemma coe_addCircle_ne_zero_of_pos_of_lt {T₀ s : ℝ} (hs₀ : 0 < s) (hsT : s < T₀) :
    (s : AddCircle T₀) ≠ 0 := by
  have hT₀ : 0 < T₀ := hs₀.trans hsT
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp (pos_of_mul_pos_left (hk ▸ hs₀) hT₀.le))
  linarith [le_mul_of_one_le_left hT₀.le hk_ge]

/-- For any positive period $T_0 > 0$, the additive circle $\mathbb{R} / T_0 \mathbb{Z}$ is
nontrivial. -/
theorem nontrivial_addCircle_of_pos {T₀ : ℝ} (hT₀ : 0 < T₀) : Nontrivial (AddCircle T₀) :=
  ⟨((T₀ / 2 : ℝ) : AddCircle T₀), 0,
    coe_addCircle_ne_zero_of_pos_of_lt (half_pos hT₀) (half_lt_self hT₀)⟩

/-- The translation $\mathbb{R}$-flow $(t, \theta) \mapsto [t] + \theta$ on the additive circle
$\mathbb{R} / T_0 \mathbb{Z}$. -/
def addCircleTranslationFlow (T₀ : ℝ) (t : ℝ) (θ : AddCircle T₀) : AddCircle T₀ :=
  ↑t + θ

/-- Simp evaluation of `Dynamics.addCircleTranslationFlow`. -/
@[simp, grind =]
lemma addCircleTranslationFlow_apply (T₀ : ℝ) (t : ℝ) (θ : AddCircle T₀) :
    addCircleTranslationFlow T₀ t θ = ↑t + θ := rfl

/-- Definitional equality for `Dynamics.addCircleTranslationFlow`. -/
lemma addCircleTranslationFlow_def (T₀ : ℝ) :
    addCircleTranslationFlow T₀ = fun (t : ℝ) (θ : AddCircle T₀) ↦ ↑t + θ := rfl

/-- Every point $\theta \in \mathbb{R} / T_0 \mathbb{Z}$ ($T_0 > 0$) has minimal positive period
$T_0$ under the circle translation flow. -/
theorem isMinimalPeriod_addCircleTranslationFlow {T₀ : ℝ} (hT₀ : 0 < T₀) (θ : AddCircle T₀) :
    IsMinimalPeriod (addCircleTranslationFlow T₀) θ T₀ :=
  ⟨hT₀, by simp, fun _ ht₀ htT hfix ↦
    coe_addCircle_ne_zero_of_pos_of_lt ht₀ htT (add_eq_right.mp hfix)⟩

/-- Every point $\theta \in \mathbb{R} / T_0 \mathbb{Z}$ ($T_0 > 0$) admits a minimal positive
period under the circle translation flow. -/
theorem hasMinimalPeriod_addCircleTranslationFlow {T₀ : ℝ} (hT₀ : 0 < T₀) (θ : AddCircle T₀) :
    HasMinimalPeriod (addCircleTranslationFlow T₀) θ :=
  (isMinimalPeriod_addCircleTranslationFlow hT₀ θ).hasMinimalPeriod

/-- For $T_0 > 0$, the translation flow on $\mathbb{R} / T_0 \mathbb{Z}$ has common minimal
positive period $T_0$. -/
theorem hasCommonMinimalPeriod_addCircleTranslationFlow {T₀ : ℝ} (hT₀ : 0 < T₀) :
    HasCommonMinimalPeriod (addCircleTranslationFlow T₀) :=
  ⟨T₀, isMinimalPeriod_addCircleTranslationFlow hT₀⟩

/-- For $T_0 > 0$, the translation flow on $\mathbb{R} / T_0 \mathbb{Z}$ has periodic orbits. -/
theorem hasPeriodicOrbits_addCircleTranslationFlow {T₀ : ℝ} (hT₀ : 0 < T₀) :
    HasPeriodicOrbits (addCircleTranslationFlow T₀) :=
  (hasCommonMinimalPeriod_addCircleTranslationFlow hT₀).hasPeriodicOrbits

/-- There exists a nontrivial type $X$ and an $\mathbb{R}$-flow on $X$ with a common minimal
positive period. -/
theorem exists_nontrivial_hasCommonMinimalPeriod :
    ∃ X : Type, Nontrivial X ∧ ∃ flow : ℝ → X → X, HasCommonMinimalPeriod flow :=
  ⟨AddCircle 1, nontrivial_addCircle_of_pos one_pos, addCircleTranslationFlow 1,
    hasCommonMinimalPeriod_addCircleTranslationFlow one_pos⟩

/-- There exists a nontrivial type $X$ and an $\mathbb{R}$-flow on $X$ with periodic orbits. -/
theorem exists_nontrivial_hasPeriodicOrbits :
    ∃ X : Type, Nontrivial X ∧ ∃ flow : ℝ → X → X, HasPeriodicOrbits flow :=
  ⟨AddCircle 1, nontrivial_addCircle_of_pos one_pos, addCircleTranslationFlow 1,
    hasPeriodicOrbits_addCircleTranslationFlow one_pos⟩

/-- For $T_0 > 0$, $2 T_0$ is not the minimal positive period of any point under the translation
flow on $\mathbb{R} / T_0 \mathbb{Z}$. -/
theorem not_isMinimalPeriod_two_mul_addCircleTranslationFlow {T₀ : ℝ} (hT₀ : 0 < T₀)
    (θ : AddCircle T₀) : ¬ IsMinimalPeriod (addCircleTranslationFlow T₀) θ (2 * T₀) := fun hmin ↦ by
  linarith [hmin.le_of_isFlowPeriod (isMinimalPeriod_addCircleTranslationFlow hT₀ θ).isFlowPeriod]

/-- The translation $\mathbb{R}$-flow $\varphi_t(x) = x + t$ on $\mathbb{R}$. -/
def realAddFlow (t : ℝ) (x : ℝ) : ℝ := x + t

/-- Simp evaluation of `Dynamics.realAddFlow`. -/
@[simp, grind =]
lemma realAddFlow_apply (t : ℝ) (x : ℝ) :
    realAddFlow t x = x + t := rfl

/-- Definitional equality for `Dynamics.realAddFlow`. -/
lemma realAddFlow_def :
    realAddFlow = fun t x ↦ x + t := rfl

/-- No nonzero real number $T \neq 0$ is a period of the translation flow $\varphi_t(x) = x + t$ on
$\mathbb{R}$. -/
theorem not_isPeriod_realTranslationFlow (x : ℝ) {T : ℝ} (hT : T ≠ 0) :
    ¬ IsPeriod realAddFlow x T := fun h ↦ by
  rw [isPeriod_iff, realAddFlow_apply] at h
  exact hT (by linarith)

/-- No real number $T$ is a positive flow period of the translation flow $\varphi_t(x) = x + t$ on
$\mathbb{R}$. -/
theorem not_isFlowPeriod_realTranslationFlow (x T : ℝ) : ¬ IsFlowPeriod realAddFlow x T :=
  fun h ↦ not_isPeriod_realTranslationFlow x h.1.ne' h.isPeriod

/-- No point $x \in \mathbb{R}$ admits a minimal positive period under the translation flow
$\varphi_t(x) = x + t$ on $\mathbb{R}$. -/
theorem not_hasMinimalPeriod_realTranslationFlow (x : ℝ) :
    ¬ HasMinimalPeriod realAddFlow x :=
  fun ⟨T, hT⟩ ↦ not_isFlowPeriod_realTranslationFlow x T hT.isFlowPeriod

/-- The translation flow $\varphi_t(x) = x + t$ on $\mathbb{R}$ does not have periodic orbits. -/
theorem not_hasPeriodicOrbits_realTranslationFlow : ¬ HasPeriodicOrbits realAddFlow :=
  fun h ↦ not_hasMinimalPeriod_realTranslationFlow 0 (h.hasMinimalPeriod 0)

/-- The translation flow $\varphi_t(x) = x + t$ on $\mathbb{R}$ does not have a common minimal
positive period. -/
theorem not_hasCommonMinimalPeriod_realTranslationFlow :
    ¬ HasCommonMinimalPeriod realAddFlow :=
  fun h ↦ not_hasPeriodicOrbits_realTranslationFlow h.hasPeriodicOrbits

end Dynamics

end FlowPeriod
