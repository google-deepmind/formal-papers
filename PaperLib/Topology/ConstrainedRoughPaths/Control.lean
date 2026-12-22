module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Simplex Superadditive Control Functions and Additive Increment Uniqueness

This module develops nonnegative superadditive control functions on preorders and linear orders,
canonical time and cumulative $1$-variation controls, closure properties under nonnegative linear
combinations, monotone reparametrizations, and superlinear real powers, superlinear uniqueness of
additive two-parameter increments under small-mesh vanishing or continuity, and sharpness against
discontinuous jump controls.

## Main declarations

- `RoughPath.IsControlOn`, `RoughPath.IsControl`: superadditive nonnegative control predicates on a
  subset $S \subseteq \alpha$ or on all of $\alpha$, with `RoughPath.isControlOn_def`,
  `RoughPath.isControl_def`, `RoughPath.isControlOn_iff`, `RoughPath.isControl_iff`,
  `RoughPath.IsControl.isControlOn`, `RoughPath.IsControlOn.diag_eq_zero`,
  `RoughPath.IsControlOn.superadditive`, `RoughPath.IsControlOn.mono`,
  `RoughPath.IsControlOn.mono_endpoints`, and `RoughPath.IsControlOn.sum_range_le`.
- `RoughPath.isControlOn_zero`, `RoughPath.isControl_zero`, `RoughPath.IsControlOn.add`,
  `RoughPath.IsControlOn.smul`, `RoughPath.IsControlOn.comp_monotoneOn`,
  `RoughPath.IsControlOn.rpow`, `RoughPath.IsControl.rpow`: closure of controls under zero,
  addition, scalar multiplication, monotone pullbacks, and powers $p \ge 1$.
- `RoughPath.timeControl`, `RoughPath.variationControl`: the Euclidean time control
  $(s, t) \mapsto \max(t - s, 0)$ and the cumulative $1$-variation control induced by
  `eVariationOn`, together with `RoughPath.isControl_timeControl`,
  `RoughPath.isControlOn_timeControl`,
  `LocallyBoundedVariationOn.isControlOn_variationControl`, and
  `LocallyBoundedVariationOn.edist_le_variationControl`.
- `RoughPath.eq_zero_of_additive_of_control_rpow_le`,
  `RoughPath.eq_zero_of_additive_of_continuousOn_control_rpow_le`,
  `RoughPath.eq_zero_of_additive_of_rpow_sub_le`: vanishing of additive Banach-valued increments
  $\Xi(s, t)$ satisfying $\|\Xi(s, t)\| \le C \,\omega(s, t)^\theta$ for $\theta > 1$.
- `RoughPath.stepControl`, `RoughPath.stepIncrement`,
  `RoughPath.exists_discontinuous_control_nonzero_additive`,
  `RoughPath.not_isControlOn_const_one_Icc`, `RoughPath.not_isControl_const_one_real`:
  discontinuous jump-control counterexample showing sharpness of the small-mesh/continuity
  hypothesis, and positive/negative non-vacuity witnesses on $\mathbb{R}$.

## Source correspondence

-
  `RoughPath.IsControlOn`, `RoughPath.IsControl`, `RoughPath.timeControl`,
  `RoughPath.variationControl`, `RoughPath.eq_zero_of_additive_of_control_rpow_le`,
  `RoughPath.exists_discontinuous_control_nonzero_additive`.
-
  `RoughPath.IsControlOn`, `RoughPath.isControlOn_def`, `RoughPath.isControlOn_iff`,
  `RoughPath.IsControl`, `RoughPath.isControl_def`, `RoughPath.isControl_iff`,
  `RoughPath.IsControl.isControlOn`, `RoughPath.IsControlOn.diag_eq_zero`,
  `RoughPath.IsControlOn.superadditive`, `RoughPath.IsControlOn.mono`,
  `RoughPath.IsControlOn.mono_endpoints`, `RoughPath.timeControl`, `RoughPath.timeControl_def`,
  `RoughPath.timeControl_apply`, `RoughPath.timeControl_of_le`, `RoughPath.timeControl_of_ge`,
  `RoughPath.variationControl`, `RoughPath.variationControl_def`,
  `RoughPath.variationControl_apply`.
-
  `RoughPath.isControlOn_zero`, `RoughPath.isControl_zero`, `RoughPath.IsControlOn.add`,
  `RoughPath.IsControlOn.smul`, `RoughPath.IsControlOn.comp_monotoneOn`,
  `RoughPath.IsControlOn.rpow`, `RoughPath.IsControl.rpow`, `RoughPath.IsControlOn.sum_range_le`,
  `RoughPath.isControl_timeControl`, `RoughPath.isControlOn_timeControl`,
  `LocallyBoundedVariationOn.isControlOn_variationControl`,
  `LocallyBoundedVariationOn.edist_le_variationControl`.
-
  `RoughPath.eq_zero_of_additive_of_control_rpow_le`,
  `RoughPath.eq_zero_of_additive_of_continuousOn_control_rpow_le`,
  `RoughPath.eq_zero_of_additive_of_rpow_sub_le`, `RoughPath.stepControl`,
  `RoughPath.stepControl_def`, `RoughPath.stepControl_apply`,
  `RoughPath.isControlOn_stepControl`, `RoughPath.stepIncrement`, `RoughPath.stepIncrement_def`,
  `RoughPath.stepIncrement_apply`, `RoughPath.exists_discontinuous_control_nonzero_additive`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace RoughPath

section Preorder

variable {α β : Type*} [Preorder α] [Preorder β]

/-- A nonnegative two-parameter map $\omega : \alpha \times \alpha \to \mathbb{R}_{\ge 0}$ is a
*superadditive control* on a subset $S \subseteq \alpha$ of a preordered type if $\omega(t, t) = 0$
for all $t \in S$ and $\omega(s, u) + \omega(u, t) \le \omega(s, t)$ whenever $s, u, t \in S$
satisfy $s \le u \le t$. -/
def IsControlOn (ω : α × α → ℝ≥0) (S : Set α) : Prop :=
  (∀ t ∈ S, ω (t, t) = 0) ∧
    ∀ ⦃s u t : α⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t → ω (s, u) + ω (u, t) ≤ ω (s, t)

/-- A nonnegative two-parameter map $\omega : \alpha \times \alpha \to \mathbb{R}_{\ge 0}$ on a
preordered type is a global *superadditive control* if it is a control on `Set.univ`. -/
def IsControl (ω : α × α → ℝ≥0) : Prop :=
  IsControlOn ω Set.univ

/-- Explicit equational unfolding of `RoughPath.IsControlOn`. -/
theorem isControlOn_def (ω : α × α → ℝ≥0) (S : Set α) :
    IsControlOn ω S =
      ((∀ t ∈ S, ω (t, t) = 0) ∧
        ∀ ⦃s u t : α⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
          ω (s, u) + ω (u, t) ≤ ω (s, t)) :=
  rfl

/-- Explicit equational unfolding of `RoughPath.IsControl`. -/
theorem isControl_def (ω : α × α → ℝ≥0) :
    IsControl ω = IsControlOn ω Set.univ :=
  rfl

@[simp, grind =]
theorem isControlOn_iff {ω : α × α → ℝ≥0} {S : Set α} :
    IsControlOn ω S ↔
      (∀ t ∈ S, ω (t, t) = 0) ∧
        ∀ ⦃s u t : α⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
          ω (s, u) + ω (u, t) ≤ ω (s, t) :=
  Iff.rfl

@[simp, grind =]
theorem isControl_iff {ω : α × α → ℝ≥0} :
    IsControl ω ↔
      (∀ t : α, ω (t, t) = 0) ∧
        ∀ ⦃s u t : α⦄, s ≤ u → u ≤ t → ω (s, u) + ω (u, t) ≤ ω (s, t) := by
  simp [IsControl]

/-- A global control on $\alpha$ restricts to a control on any subset $S \subseteq \alpha$. -/
theorem IsControl.isControlOn {ω : α × α → ℝ≥0} (hω : IsControl ω) (S : Set α) :
    IsControlOn ω S :=
  ⟨fun t _ ↦ (isControl_iff.mp hω).1 t,
    fun _ _ _ _ _ _ hsu hut ↦ (isControl_iff.mp hω).2 hsu hut⟩

/-- A control on $S$ vanishes along the diagonal of $S$. -/
theorem IsControlOn.diag_eq_zero {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {t : α} (ht : t ∈ S) :
    ω (t, t) = 0 :=
  hω.1 t ht

/-- Superadditivity of a control $\omega$ across ordered triples $s \le u \le t$ in $S$. -/
theorem IsControlOn.superadditive {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {s u t : α}
    (hs : s ∈ S) (hu : u ∈ S) (ht : t ∈ S) (hsu : s ≤ u) (hut : u ≤ t) :
    ω (s, u) + ω (u, t) ≤ ω (s, t) :=
  hω.2 hs hu ht hsu hut

/-- Restriction of a superadditive control from $S$ to a subset $S' \subseteq S$. -/
theorem IsControlOn.mono {ω : α × α → ℝ≥0} {S S' : Set α}
    (hω : IsControlOn ω S) (hS : S' ⊆ S) :
    IsControlOn ω S' :=
  ⟨fun _ ht ↦ hω.diag_eq_zero (hS ht),
    fun _ _ _ hs hu ht hsu hut ↦ hω.superadditive (hS hs) (hS hu) (hS ht) hsu hut⟩

/-- Endpoint monotonicity of a control: if $s \le s' \le t' \le t$ lie in $S$, then
$\omega(s', t') \le \omega(s, t)$. -/
theorem IsControlOn.mono_endpoints {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {s s' t' t : α}
    (hs : s ∈ S) (hs' : s' ∈ S) (ht' : t' ∈ S) (ht : t ∈ S)
    (hss' : s ≤ s') (hs't' : s' ≤ t') (ht't : t' ≤ t) :
    ω (s', t') ≤ ω (s, t) := by
  calc
    ω (s', t') ≤ ω (s, s') + ω (s', t') := le_add_self
    _ ≤ ω (s, t') := hω.superadditive hs hs' ht' hss' hs't'
    _ ≤ ω (s, t') + ω (t', t) := le_self_add
    _ ≤ ω (s, t) := hω.superadditive hs ht' ht (hss'.trans hs't') ht't

/-- The identically zero function is a superadditive control on any subset $S \subseteq \alpha$. -/
@[simp high]
theorem isControlOn_zero (S : Set α) : IsControlOn (0 : α × α → ℝ≥0) S := by
  simp

/-- The identically zero function is a global superadditive control on $\alpha$. -/
@[simp high]
theorem isControl_zero : IsControl (0 : α × α → ℝ≥0) := by
  simp

/-- The sum of two superadditive controls on $S$ is a superadditive control on $S$. -/
theorem IsControlOn.add {ω₁ ω₂ : α × α → ℝ≥0} {S : Set α}
    (h₁ : IsControlOn ω₁ S) (h₂ : IsControlOn ω₂ S) :
    IsControlOn (ω₁ + ω₂) S := by
  refine ⟨fun t ht ↦ by simp [h₁.diag_eq_zero ht, h₂.diag_eq_zero ht], ?_⟩
  intro s u t hs hu ht hsu hut
  calc
    (ω₁ + ω₂) (s, u) + (ω₁ + ω₂) (u, t)
        = (ω₁ (s, u) + ω₁ (u, t)) + (ω₂ (s, u) + ω₂ (u, t)) := by
          simp [Pi.add_apply, add_add_add_comm]
    _ ≤ ω₁ (s, t) + ω₂ (s, t) :=
      add_le_add (h₁.superadditive hs hu ht hsu hut) (h₂.superadditive hs hu ht hsu hut)
    _ = (ω₁ + ω₂) (s, t) := rfl

/-- Nonnegative scalar multiplication preserves superadditive controls on $S$. -/
theorem IsControlOn.smul {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) (c : ℝ≥0) :
    IsControlOn (c • ω) S := by
  refine ⟨fun t ht ↦ by simp [hω.diag_eq_zero ht], ?_⟩
  intro s u t hs hu ht hsu hut
  calc
    (c • ω) (s, u) + (c • ω) (u, t) = c * (ω (s, u) + ω (u, t)) := by
      simp [Pi.smul_apply, smul_eq_mul, mul_add]
    _ ≤ c * ω (s, t) :=
      mul_le_mul_of_nonneg_left (hω.superadditive hs hu ht hsu hut) c.coe_nonneg
    _ = (c • ω) (s, t) := rfl

/-- Pulling back a control $\omega$ on $S$ along a map $\varphi : \beta \to \alpha$ that is
monotone on $T$ and maps $T$ into $S$ yields a control on $T$. -/
theorem IsControlOn.comp_monotoneOn {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {φ : β → α} {T : Set β}
    (hφ : MonotoneOn φ T) (hmaps : Set.MapsTo φ T S) :
    IsControlOn (fun st : β × β ↦ ω (φ st.1, φ st.2)) T := by
  refine ⟨fun _ ht ↦ hω.diag_eq_zero (hmaps ht), ?_⟩
  intro s u t hs hu ht hsu hut
  exact hω.superadditive (hmaps hs) (hmaps hu) (hmaps ht) (hφ hs hu hsu) (hφ hu ht hut)

/-- Raising a control $\omega$ on $S$ to any real power $p \ge 1$ preserves superadditivity. -/
theorem IsControlOn.rpow {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {p : ℝ} (hp : 1 ≤ p) :
    IsControlOn (fun st ↦ ω st ^ p) S := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨fun t ht ↦ by simp [hω.diag_eq_zero ht, hp0], ?_⟩
  intro s u t hs hu ht hsu hut
  calc
    ω (s, u) ^ p + ω (u, t) ^ p ≤ (ω (s, u) + ω (u, t)) ^ p :=
      NNReal.add_rpow_le_rpow_add _ _ hp
    _ ≤ ω (s, t) ^ p :=
      NNReal.rpow_le_rpow (hω.superadditive hs hu ht hsu hut) (zero_le_one.trans hp)

/-- Raising a global control $\omega$ to any real power $p \ge 1$ yields a global control. -/
theorem IsControl.rpow {ω : α × α → ℝ≥0} (hω : IsControl ω) {p : ℝ} (hp : 1 ≤ p) :
    IsControl (fun st ↦ ω st ^ p) :=
  IsControlOn.rpow hω hp

private lemma le_of_forall_lt_le_succ {u : ℕ → α} {n : ℕ}
    (humono : ∀ i < n, u i ≤ u (i + 1)) : u 0 ≤ u n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih fun i hi ↦ humono i (Nat.lt_succ_of_lt hi)).trans (humono k (Nat.lt_succ_self k))

/-- Superadditive telescoping over a finite partition: for $u : \mathbb{N} \to \alpha$ with
$u_i \in S$ for $i \le n$ and $u_i \le u_{i+1}$ for $i < n$,
$\sum_{i=0}^{n-1} \omega(u_i, u_{i+1}) \le \omega(u_0, u_n)$. -/
theorem IsControlOn.sum_range_le {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {u : ℕ → α} {n : ℕ}
    (huS : ∀ i ≤ n, u i ∈ S) (humono : ∀ i < n, u i ≤ u (i + 1)) :
    ∑ i ∈ Finset.range n, ω (u i, u (i + 1)) ≤ ω (u 0, u n) := by
  induction n with
  | zero => simp [hω.diag_eq_zero (huS 0 le_rfl)]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ i ∈ Finset.range k, ω (u i, u (i + 1))) + ω (u k, u (k + 1))
          ≤ ω (u 0, u k) + ω (u k, u (k + 1)) :=
        add_le_add_left
          (ih (fun i hi ↦ huS i (Nat.le_succ_of_le hi))
            (fun i hi ↦ humono i (Nat.lt_succ_of_lt hi))) _
      _ ≤ ω (u 0, u (k + 1)) :=
        hω.superadditive (huS 0 (Nat.zero_le _)) (huS k (Nat.le_succ k)) (huS (k + 1) le_rfl)
          (le_of_forall_lt_le_succ fun i hi ↦ humono i (Nat.lt_succ_of_lt hi))
          (humono k (Nat.lt_succ_self k))

end Preorder

section TimeAndVariationControl

/-- The canonical Euclidean time control $(s, t) \mapsto \max(t - s, 0)$ in $\mathbb{R}_{\ge 0}$. -/
def timeControl (st : ℝ × ℝ) : ℝ≥0 :=
  Real.toNNReal (st.2 - st.1)

/-- Explicit equational unfolding of `RoughPath.timeControl`. -/
theorem timeControl_def :
    timeControl = fun st : ℝ × ℝ ↦ Real.toNNReal (st.2 - st.1) :=
  rfl

@[simp, grind =]
theorem timeControl_apply (st : ℝ × ℝ) :
    timeControl st = Real.toNNReal (st.2 - st.1) :=
  rfl

/-- For ordered times $s \le t$, `timeControl (s, t)` coerces in $\mathbb{R}$ to $t - s$. -/
theorem timeControl_of_le {s t : ℝ} (hst : s ≤ t) :
    (timeControl (s, t) : ℝ) = t - s := by
  simp [Real.coe_toNNReal _ (sub_nonneg.mpr hst)]

/-- For reverse-ordered times $t \le s$, `timeControl (s, t)` equals $0$. -/
theorem timeControl_of_ge {s t : ℝ} (hts : t ≤ s) :
    timeControl (s, t) = 0 := by
  simp [sub_nonpos.mpr hts]

/-- The Euclidean time control $(s, t) \mapsto \max(t - s, 0)$ is a global control on
$\mathbb{R}$. -/
theorem isControl_timeControl : IsControl timeControl := by
  rw [isControl_iff]
  refine ⟨fun t ↦ by simp, fun s u t hsu hut ↦ ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_add,
    timeControl_of_le hsu, timeControl_of_le hut, timeControl_of_le (hsu.trans hut)]
  linarith

/-- The Euclidean time control is a superadditive control on every subset
$S \subseteq \mathbb{R}$. -/
theorem isControlOn_timeControl (S : Set ℝ) : IsControlOn timeControl S :=
  isControl_timeControl.isControlOn S

variable {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E]

/-- The cumulative $1$-variation control of $f : \alpha \to E$ relative to $S \subseteq \alpha$,
mapping $(s, t)$ to `(eVariationOn f (S ∩ Set.Icc s t)).toNNReal`. -/
noncomputable def variationControl (f : α → E) (S : Set α) (st : α × α) : ℝ≥0 :=
  (eVariationOn f (S ∩ Set.Icc st.1 st.2)).toNNReal

/-- Explicit equational unfolding of `RoughPath.variationControl`. -/
theorem variationControl_def (f : α → E) (S : Set α) :
    variationControl f S =
      fun st : α × α ↦ (eVariationOn f (S ∩ Set.Icc st.1 st.2)).toNNReal :=
  rfl

@[simp, grind =]
theorem variationControl_apply (f : α → E) (S : Set α) (st : α × α) :
    variationControl f S st = (eVariationOn f (S ∩ Set.Icc st.1 st.2)).toNNReal :=
  rfl

/-- If $f : \alpha \to E$ has locally bounded variation on $S$, then `variationControl f S` is a
superadditive control on $S$. -/
theorem _root_.LocallyBoundedVariationOn.isControlOn_variationControl {f : α → E} {S : Set α}
    (hf : LocallyBoundedVariationOn f S) :
    IsControlOn (variationControl f S) S := by
  refine ⟨fun t _ ↦ ?_, fun s u t hs hu ht hsu hut ↦ ?_⟩
  · have hsub : (S ∩ Set.Icc t t).Subsingleton :=
      Set.Icc_self t ▸ Set.subsingleton_singleton.anti Set.inter_subset_right
    rw [variationControl_apply, eVariationOn.subsingleton f hsub, ENNReal.toNNReal_zero]
  · simp only [variationControl_apply]
    rw [← ENNReal.toNNReal_add (hf s u hs hu) (hf u t hu ht),
      eVariationOn.Icc_add_Icc f hsu hut hu]

/-- If $f : \alpha \to E$ has locally bounded variation on $S$, then the extended distance
`edist (f s) (f t)` for $s, t \in S$ with $s \le t$ is bounded by `variationControl f S (s, t)`. -/
theorem _root_.LocallyBoundedVariationOn.edist_le_variationControl {f : α → E} {S : Set α}
    (hf : LocallyBoundedVariationOn f S) {s t : α} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t) :
    edist (f s) (f t) ≤ variationControl f S (s, t) := by
  rw [variationControl_apply, ENNReal.coe_toNNReal (hf s t hs ht)]
  exact eVariationOn.edist_le f ⟨hs, le_rfl, hst⟩ ⟨ht, hst, le_rfl⟩

end TimeAndVariationControl

section AdditiveUniqueness

variable {E : Type*} [NormedAddCommGroup E]

private lemma additive_sum_range_eq {a b : ℝ} {Ξ : ℝ × ℝ → E}
    (hadd : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → Ξ (s, t) = Ξ (s, u) + Ξ (u, t))
    {u : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (huS : ∀ i ≤ n, u i ∈ Set.Icc a b) (humono : ∀ i < n, u i ≤ u (i + 1)) :
    Ξ (u 0, u n) = ∑ i ∈ Finset.range n, Ξ (u i, u (i + 1)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · rw [Finset.sum_range_succ,
        ← ih hk (fun i hi ↦ huS i (Nat.le_succ_of_le hi))
          (fun i hi ↦ humono i (Nat.lt_succ_of_lt hi)),
        hadd (huS 0 (Nat.zero_le _)) (huS k (Nat.le_succ k)) (huS (k + 1) le_rfl)
          (le_of_forall_lt_le_succ fun i hi ↦ humono i (Nat.lt_succ_of_lt hi))
          (humono k (Nat.lt_succ_self k))]

/-- Superlinear uniqueness for additive two-parameter maps: if $\omega$ is a control on $[a, b]$
that vanishes uniformly as $t - s \to 0^+$, and $\Xi : \mathbb{R} \times \mathbb{R} \to E$ is
additive across ordered triples in $[a, b]$ and satisfies
$\|\Xi(s, t)\| \le C \,\omega(s, t)^\theta$ with $\theta > 1$, then $\Xi(s, t) = 0$ for all
$s, t \in [a, b]$ with $s \le t$. -/
theorem eq_zero_of_additive_of_control_rpow_le {a b : ℝ} {ω : ℝ × ℝ → ℝ≥0}
    {Ξ : ℝ × ℝ → E} {C : ℝ≥0} {θ : ℝ}
    (hω : IsControlOn ω (Set.Icc a b))
    (hmesh : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → t - s ≤ δ →
        (ω (s, t) : ℝ) ≤ ε)
    (hadd : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → Ξ (s, t) = Ξ (s, u) + Ξ (u, t))
    (hbound : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖Ξ (s, t)‖ ≤ (C : ℝ) * (ω (s, t) : ℝ) ^ θ)
    (hθ : 1 < θ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → Ξ (s, t) = 0 := by
  intro s t hs ht hst
  suffices hnorm : ‖Ξ (s, t)‖ ≤ 0 from norm_le_zero_iff.mp hnorm
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  rw [zero_add]
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  set M : ℝ := (C : ℝ) * (ω (s, t) : ℝ) + 1
  have hM : 0 < M := by positivity
  set ε : ℝ := (η / M) ^ ((θ - 1)⁻¹)
  have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hη hM) _
  obtain ⟨δ, hδ, hδ_le⟩ := hmesh ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((t - s) / δ)
  let N : ℕ := k + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_one : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le k)
  let u : ℕ → ℝ := fun i ↦ s + (i : ℝ) / (N : ℝ) * (t - s)
  have hu0 : u 0 = s := by simp [u]
  have huN : u N = t := by
    simp only [u, div_self hN_pos.ne', one_mul, add_sub_cancel]
  have hu_step : ∀ i : ℕ, u (i + 1) - u i = (t - s) / (N : ℝ) := by
    intro i
    simp only [u, Nat.cast_add, Nat.cast_one]
    ring
  have humono : ∀ i < N, u i ≤ u (i + 1) := by
    intro i _
    have hnonneg : 0 ≤ (t - s) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hst) hN_pos.le
    linarith [hu_step i]
  have huS : ∀ i ≤ N, u i ∈ Set.Icc a b := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ (i : ℝ) / (N : ℝ) := by positivity
    have hi1 : (i : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast hi)
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hlow : s ≤ u i := by
      simp only [u]
      nlinarith
    have hhigh : u i ≤ t := by
      simp only [u]
      have : (i : ℝ) / (N : ℝ) * (t - s) ≤ 1 * (t - s) :=
        mul_le_mul_of_nonneg_right hi1 hts
      linarith
    exact ⟨hs.1.trans hlow, hhigh.trans ht.2⟩
  have hstep_le_δ : (t - s) / (N : ℝ) ≤ δ := by
    have hklt : (t - s) / δ < (N : ℝ) := by
      calc
        (t - s) / δ < (k : ℝ) := hk
        _ < (k : ℝ) + 1 := lt_add_one _
        _ = (N : ℝ) := by simp [N]
    rw [div_le_iff₀ hN_pos]
    have := (div_lt_iff₀ hδ).mp hklt
    linarith
  have heq : Ξ (s, t) = ∑ i ∈ Finset.range N, Ξ (u i, u (i + 1)) := by
    rw [← hu0, ← huN]
    exact additive_sum_range_eq hadd hN_one huS humono
  have hterm : ∀ i ∈ Finset.range N,
      ‖Ξ (u i, u (i + 1))‖ ≤ (C : ℝ) * ε ^ (θ - 1) * (ω (u i, u (i + 1)) : ℝ) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hui : u i ∈ Set.Icc a b := huS i hiN.le
    have hui1 : u (i + 1) ∈ Set.Icc a b := huS (i + 1) (Nat.succ_le_of_lt hiN)
    have hle_u : u i ≤ u (i + 1) := humono i hiN
    have hω_le_ε : (ω (u i, u (i + 1)) : ℝ) ≤ ε :=
      hδ_le hui hui1 hle_u ((hu_step i).le.trans hstep_le_δ)
    have hω_nonneg : 0 ≤ (ω (u i, u (i + 1)) : ℝ) := NNReal.coe_nonneg _
    calc
      ‖Ξ (u i, u (i + 1))‖ ≤ (C : ℝ) * (ω (u i, u (i + 1)) : ℝ) ^ θ :=
        hbound hui hui1 hle_u
      _ = (C : ℝ) * ((ω (u i, u (i + 1)) : ℝ) ^ (θ - 1) * (ω (u i, u (i + 1)) : ℝ)) := by
        have hsplit : (ω (u i, u (i + 1)) : ℝ) ^ θ =
            (ω (u i, u (i + 1)) : ℝ) ^ (θ - 1) * (ω (u i, u (i + 1)) : ℝ) := by
          conv_lhs => rw [show θ = (θ - 1) + 1 by ring]
          rw [Real.rpow_add_one' hω_nonneg (by linarith)]
        rw [hsplit]
      _ ≤ (C : ℝ) * (ε ^ (θ - 1) * (ω (u i, u (i + 1)) : ℝ)) := by
        gcongr
      _ = (C : ℝ) * ε ^ (θ - 1) * (ω (u i, u (i + 1)) : ℝ) := by ring
  have hsum_ω : ∑ i ∈ Finset.range N, (ω (u i, u (i + 1)) : ℝ) ≤ (ω (s, t) : ℝ) := by
    rw [← hu0, ← huN]
    exact_mod_cast hω.sum_range_le huS humono
  have hε_pow : ε ^ (θ - 1) = η / M := by
    simp only [ε]
    rw [← Real.rpow_mul (div_pos hη hM).le, inv_mul_cancel₀ hθ1.ne', Real.rpow_one]
  calc
    ‖Ξ (s, t)‖ = ‖∑ i ∈ Finset.range N, Ξ (u i, u (i + 1))‖ := by rw [heq]
    _ ≤ ∑ i ∈ Finset.range N, ‖Ξ (u i, u (i + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N, (C : ℝ) * ε ^ (θ - 1) * (ω (u i, u (i + 1)) : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (C : ℝ) * ε ^ (θ - 1) * ∑ i ∈ Finset.range N, (ω (u i, u (i + 1)) : ℝ) := by
      rw [← Finset.mul_sum]
    _ ≤ (C : ℝ) * ε ^ (θ - 1) * (ω (s, t) : ℝ) := by
      have hCε : 0 ≤ (C : ℝ) * ε ^ (θ - 1) := by positivity
      exact mul_le_mul_of_nonneg_left hsum_ω hCε
    _ = (η / M) * ((C : ℝ) * (ω (s, t) : ℝ)) := by
      rw [hε_pow]
      ring
    _ ≤ (η / M) * M := by
      have hηM : 0 ≤ η / M := (div_pos hη hM).le
      exact mul_le_mul_of_nonneg_left (by simp [M]) hηM
    _ = η := div_mul_cancel₀ η hM.ne'

/-- Continuous-control specialization of `eq_zero_of_additive_of_control_rpow_le`: if $\omega$ is
a control on $[a, b]$ that is continuous on $[a, b] \times [a, b]$, then any additive map $\Xi$
satisfying $\|\Xi(s, t)\| \le C \,\omega(s, t)^\theta$ with $\theta > 1$ vanishes on ordered pairs
in $[a, b]$. -/
theorem eq_zero_of_additive_of_continuousOn_control_rpow_le {a b : ℝ} {ω : ℝ × ℝ → ℝ≥0}
    {Ξ : ℝ × ℝ → E} {C : ℝ≥0} {θ : ℝ}
    (hω : IsControlOn ω (Set.Icc a b))
    (hcont : ContinuousOn ω (Set.Icc a b ×ˢ Set.Icc a b))
    (hadd : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → Ξ (s, t) = Ξ (s, u) + Ξ (u, t))
    (hbound : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖Ξ (s, t)‖ ≤ (C : ℝ) * (ω (s, t) : ℝ) ^ θ)
    (hθ : 1 < θ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → Ξ (s, t) = 0 := by
  refine eq_zero_of_additive_of_control_rpow_le hω (fun ε hε ↦ ?_) hadd hbound hθ
  have huc : UniformContinuousOn ω (Set.Icc a b ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ', hdist⟩ := huc ε hε
  refine ⟨δ' / 2, half_pos hδ', fun s t hs ht hst hts ↦ ?_⟩
  have hd : dist (s, t) (s, s) < δ' := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith
  have hlt := hdist (s, t) ⟨hs, ht⟩ (s, s) ⟨hs, hs⟩ hd
  rw [hω.diag_eq_zero hs, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
    abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
  exact hlt.le

/-- Hölder/time-increment specialization of `eq_zero_of_additive_of_control_rpow_le`: if $\Xi$ is
additive across ordered triples in $[a, b]$ and satisfies $\|\Xi(s, t)\| \le C \,(t - s)^\theta$
with $\theta > 1$, then $\Xi(s, t) = 0$ for all $s, t \in [a, b]$ with $s \le t$. -/
theorem eq_zero_of_additive_of_rpow_sub_le {a b : ℝ} {Ξ : ℝ × ℝ → E} {C : ℝ≥0} {θ : ℝ}
    (hadd : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → Ξ (s, t) = Ξ (s, u) + Ξ (u, t))
    (hbound : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖Ξ (s, t)‖ ≤ (C : ℝ) * (t - s) ^ θ)
    (hθ : 1 < θ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → Ξ (s, t) = 0 := by
  refine eq_zero_of_additive_of_control_rpow_le (C := C)
    (isControlOn_timeControl (Set.Icc a b))
    (fun ε hε ↦ ⟨ε, hε, fun s t _ _ hst hts ↦ ?_⟩)
    hadd
    (fun s t hs ht hst ↦ ?_)
    hθ
  · rwa [timeControl_of_le hst]
  · rw [timeControl_of_le hst]
    exact hbound hs ht hst

end AdditiveUniqueness

section SharpnessAndWitnesses

/-- The discontinuous jump control on $\mathbb{R} \times \mathbb{R}$ taking value $1$ on
$(-\infty, 1 / 2] \times (1 / 2, \infty)$ and $0$ otherwise. -/
noncomputable def stepControl (st : ℝ × ℝ) : ℝ≥0 :=
  Set.indicator (Set.Iic (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)) 1 st

/-- Explicit equational unfolding of `RoughPath.stepControl`. -/
theorem stepControl_def :
    stepControl =
      fun st : ℝ × ℝ ↦ Set.indicator (Set.Iic (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)) 1 st :=
  rfl

@[simp, grind =]
theorem stepControl_apply (st : ℝ × ℝ) :
    stepControl st = Set.indicator (Set.Iic (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)) 1 st :=
  rfl

/-- The jump function `stepControl` is a superadditive control on $[0, 1]$. -/
theorem isControlOn_stepControl : IsControlOn stepControl (Set.Icc 0 1) := by
  classical
  refine ⟨fun t _ ↦ ?_, fun s u t _ _ _ hsu hut ↦ ?_⟩
  · rw [stepControl_apply, Set.indicator_apply, ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2
    linarith
  · simp only [stepControl_apply, Set.indicator_apply, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi,
      Pi.one_apply]
    by_cases hs : s ≤ (1 / 2 : ℝ) <;> by_cases hu : u ≤ (1 / 2 : ℝ) <;>
      by_cases ht : t ≤ (1 / 2 : ℝ) <;> simp_all [not_le]
    all_goals linarith

/-- The discontinuous additive step increment on $\mathbb{R} \times \mathbb{R}$ taking value $1$
on $(-\infty, 1 / 2] \times (1 / 2, \infty)$ and $0$ otherwise. -/
noncomputable def stepIncrement (st : ℝ × ℝ) : ℝ :=
  Set.indicator (Set.Iic (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)) 1 st

/-- Explicit equational unfolding of `RoughPath.stepIncrement`. -/
theorem stepIncrement_def :
    stepIncrement =
      fun st : ℝ × ℝ ↦ Set.indicator (Set.Iic (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)) 1 st :=
  rfl

@[simp, grind =]
theorem stepIncrement_apply (st : ℝ × ℝ) :
    stepIncrement st = Set.indicator (Set.Iic (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)) 1 st :=
  rfl

/-- Sharpness of small-mesh vanishing in `eq_zero_of_additive_of_control_rpow_le`: there exist a
discontinuous superadditive control $\omega$ on $[0, 1]$ and a nonzero additive map
$\Xi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ satisfying $|\Xi(s, t)| \le \omega(s, t)^2$ on
ordered pairs in $[0, 1]$ while $\Xi(0, 1) = 1$. -/
theorem exists_discontinuous_control_nonzero_additive :
    ∃ (ω : ℝ × ℝ → ℝ≥0) (Ξ : ℝ × ℝ → ℝ),
      IsControlOn ω (Set.Icc 0 1) ∧
      (∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc 0 1 → u ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
        s ≤ u → u ≤ t → Ξ (s, t) = Ξ (s, u) + Ξ (u, t)) ∧
      (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 → s ≤ t →
        |Ξ (s, t)| ≤ (ω (s, t) : ℝ) ^ (2 : ℝ)) ∧
      Ξ (0, 1) = 1 := by
  classical
  refine ⟨stepControl, stepIncrement, isControlOn_stepControl, ?_, ?_, ?_⟩
  · intro s u t _ _ _ hsu hut
    simp only [stepIncrement_apply, Set.indicator_apply, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi,
      Pi.one_apply]
    by_cases hs : s ≤ (1 / 2 : ℝ) <;> by_cases hu : u ≤ (1 / 2 : ℝ) <;>
      by_cases ht : t ≤ (1 / 2 : ℝ) <;> simp_all [not_le]
    all_goals linarith
  · intro s t _ _ _
    simp only [stepControl_apply, stepIncrement_apply, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  · simp only [stepIncrement_apply, Set.indicator_apply, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi,
      Pi.one_apply]
    norm_num

/-- Non-tautology witness on $[0, 1] \subseteq \mathbb{R}$: the constant function $1$ is not a
control on $[0, 1]$ since it does not vanish on the diagonal. -/
theorem not_isControlOn_const_one_Icc :
    ¬ IsControlOn (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0)) (Set.Icc (0 : ℝ) 1) := by
  intro h
  have h0 : (1 : ℝ≥0) = 0 := h.diag_eq_zero ⟨le_rfl, zero_le_one⟩
  exact one_ne_zero h0

/-- Non-tautology witness on $\mathbb{R}$: the constant function $1$ is not a global control. -/
theorem not_isControl_const_one_real :
    ¬ IsControl (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0)) :=
  fun h ↦ not_isControlOn_const_one_Icc (h.isControlOn (Set.Icc 0 1))

/-- Positive `[Nontrivial]` witness for `IsControlOn`. -/
example : ∃ (α : Type) (p : Preorder α) (S : Set α) (ω : α × α → ℝ≥0),
    Nontrivial α ∧ @IsControlOn α p ω S :=
  ⟨ℝ, inferInstance, Set.Icc 0 1, timeControl, inferInstance,
    isControlOn_timeControl (Set.Icc 0 1)⟩

/-- Negative `[Nontrivial]` witness for `IsControlOn`. -/
example : ∃ (α : Type) (p : Preorder α) (S : Set α) (ω : α × α → ℝ≥0),
    Nontrivial α ∧ ¬ @IsControlOn α p ω S :=
  ⟨ℝ, inferInstance, Set.Icc 0 1, fun _ ↦ 1, inferInstance, not_isControlOn_const_one_Icc⟩

/-- Positive `[Nontrivial]` witness for `IsControl`. -/
example : ∃ (α : Type) (p : Preorder α) (ω : α × α → ℝ≥0),
    Nontrivial α ∧ @IsControl α p ω :=
  ⟨ℝ, inferInstance, timeControl, inferInstance, isControl_timeControl⟩

/-- Negative `[Nontrivial]` witness for `IsControl`. -/
example : ∃ (α : Type) (p : Preorder α) (ω : α × α → ℝ≥0),
    Nontrivial α ∧ ¬ @IsControl α p ω :=
  ⟨ℝ, inferInstance, fun _ ↦ 1, inferInstance, not_isControl_const_one_real⟩

end SharpnessAndWitnesses

end RoughPath
