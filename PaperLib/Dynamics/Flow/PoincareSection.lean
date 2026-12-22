module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hyperplane Poincaré Sections, Transversal Crossings, and Arzelà–Ascoli Shifted Limit Trajectories

This module develops affine hyperplane Poincaré sections, signed and unsigned vector-field
transversality, sampled Poincaré sequences, Arzelà–Ascoli shifted limit curves, derivative
preservation along shifted trajectories, autonomous LaSalle zero-dissipation limits, and
domain-authentic normed-space witnesses in `Dynamics`:

1. **Sections, transversality, sampled sequences, and shifted limit curves**: level hyperplanes
   $\Sigma_{\ell, c} = \{x \in E \mid \ell(x) = c\}$, signed and unsigned transversal crossings,
   sampled sequences $s_{\pi, \gamma, \tau}(k) = \pi(\gamma(\tau_k))$, and shifted limit curves
   $\tilde{z}(t)$ with past velocity $v_0$.
2. **Section geometry, crossing isolation, intermediate-value crossings, and sampled asymptotics**:
   convexity, zero-level kernel, disjointness, nonemptiness, closedness, signed dichotomy, strict
   sign changes, punctured isolation, intermediate-value crossings on $[a, b]$, and periodic/limit
   asymptotics of sampled sequences.
3. **Arzelà–Ascoli shifted trajectories, derivative preservation, and zero-dissipation limits**:
   Tychonoff shift extraction $\tau_k \to +\infty$ for $M$-Lipschitz curves in compact $K$,
   forward derivative and two-sided autonomous ODE preservation on $[0, \infty)$, and LaSalle
   constancy, zero-dissipation vanishing, and inner-product variational inequalities.
4. **Hahn–Banach transversality and exponential-decay witnesses**: Hahn–Banach witnesses on
   `[Nontrivial E]` for every $c \in \mathbb{R}$, and $z(t) = e^{-t} z_0$ ($z_0 \neq 0$).

## Main declarations

* `Dynamics.poincareSection`, `Dynamics.IsPosTransverseTo`, `Dynamics.IsNegTransverseTo`,
  `Dynamics.IsTransverseTo`, `Dynamics.sampledPoincareSeq`, `Dynamics.shiftedLimitCurve`.
* `Dynamics.convex_poincareSection`, `Dynamics.isClosed_poincareSection`,
  `Dynamics.eventually_lt_and_gt_of_isPosTransverseTo`,
  `Dynamics.eventually_gt_and_lt_of_isNegTransverseTo`,
  `Dynamics.eventually_notMem_poincareSection_nhdsNE_of_isTransverseTo`,
  `Dynamics.exists_mem_poincareSection_Icc`.
* `Dynamics.exists_shiftedLimitCurve_of_isCompact_of_lipschitz`,
  `Dynamics.hasDerivWithinAt_comp_shiftedLimitCurve`,
  `Dynamics.hasDerivAt_shiftedLimitCurve_of_autonomous`,
  `Dynamics.lasalle_constancy_of_antitoneOn`, `Dynamics.eq_zero_of_hasDerivWithinAt_le_neg`,
  `Dynamics.inner_sub_le_zero_of_variational_ineq`.
* `Dynamics.exists_transversality_witnesses`, `Dynamics.expDecay_poincare_lasalle_witness`.

## References

* Razvan C. Fetecau, Seung-Yeal Ha, Hansol Park, *Emergent behaviors of rotation matrix flocks*,
  arXiv:2103.06458 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

namespace Dynamics

/-! ### Affine hyperplane Poincaré sections, transversality, and shifted limit curves -/

section AlgebraicDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The affine hyperplane Poincaré section $\Sigma_{\ell, c} = \{x \in E \mid \ell(x) = c\}$. -/
def poincareSection (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) : Set E := {x : E | ℓ x = c}


/-- Definitional equality for `Dynamics.poincareSection`. -/
lemma poincareSection_def (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) : poincareSection ℓ c = {x : E | ℓ x = c} := rfl

/-- Membership characterization for `Dynamics.poincareSection`. -/
@[simp, grind =]
theorem mem_poincareSection_iff {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {x : E} :
    x ∈ poincareSection ℓ c ↔ ℓ x = c := Iff.rfl

/-- Positive transversality to $\Sigma_{\ell, c}$ at $x$ ($\ell(x) = c$ and $\ell(F(x)) > 0$). -/
def IsPosTransverseTo (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (F : E → E) (x : E) : Prop :=
  x ∈ poincareSection ℓ c ∧ 0 < ℓ (F x)

/-- Definitional equality for `Dynamics.IsPosTransverseTo`. -/
lemma isPosTransverseTo_def (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (F : E → E) (x : E) :
    IsPosTransverseTo ℓ c F x = (x ∈ poincareSection ℓ c ∧ 0 < ℓ (F x)) := rfl

/-- Characterization of `Dynamics.IsPosTransverseTo`. -/
@[simp, grind =]
theorem isPosTransverseTo_iff {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E} :
    IsPosTransverseTo ℓ c F x ↔ ℓ x = c ∧ 0 < ℓ (F x) := Iff.rfl

/-- Negative transversality to $\Sigma_{\ell, c}$ at $x$ ($\ell(x) = c$ and $\ell(F(x)) < 0$). -/
def IsNegTransverseTo (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (F : E → E) (x : E) : Prop :=
  x ∈ poincareSection ℓ c ∧ ℓ (F x) < 0

/-- Definitional equality for `Dynamics.IsNegTransverseTo`. -/
lemma isNegTransverseTo_def (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (F : E → E) (x : E) :
    IsNegTransverseTo ℓ c F x = (x ∈ poincareSection ℓ c ∧ ℓ (F x) < 0) := rfl

/-- Characterization of `Dynamics.IsNegTransverseTo`. -/
@[simp, grind =]
theorem isNegTransverseTo_iff {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E} :
    IsNegTransverseTo ℓ c F x ↔ ℓ x = c ∧ ℓ (F x) < 0 := Iff.rfl

/-- Transversality of $F$ to $\Sigma_{\ell, c}$ at $x$ ($\ell(x) = c$ and $\ell(F(x)) \neq 0$). -/
def IsTransverseTo (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (F : E → E) (x : E) : Prop :=
  x ∈ poincareSection ℓ c ∧ ℓ (F x) ≠ 0

/-- Definitional equality for `Dynamics.IsTransverseTo`. -/
lemma isTransverseTo_def (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (F : E → E) (x : E) :
    IsTransverseTo ℓ c F x = (x ∈ poincareSection ℓ c ∧ ℓ (F x) ≠ 0) := rfl

/-- Characterization of `Dynamics.IsTransverseTo`. -/
@[simp, grind =]
theorem isTransverseTo_iff {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E} :
    IsTransverseTo ℓ c F x ↔ ℓ x = c ∧ ℓ (F x) ≠ 0 := Iff.rfl

end AlgebraicDefs

section SampledSeq

variable {E P : Type*}

/-- Sampled Poincaré sequence $s_{\pi, \gamma, \tau}(k) = \pi(\gamma(\tau_k))$. -/
def sampledPoincareSeq (π : E → P) (γ : ℝ → E) (τ : ℕ → ℝ) (k : ℕ) : P := π (γ (τ k))

/-- Definitional equality for `Dynamics.sampledPoincareSeq`. -/
lemma sampledPoincareSeq_def (π : E → P) (γ : ℝ → E) (τ : ℕ → ℝ) :
    sampledPoincareSeq π γ τ = fun k ↦ π (γ (τ k)) := rfl

/-- Pointwise evaluation of `Dynamics.sampledPoincareSeq`. -/
@[simp, grind =]
theorem sampledPoincareSeq_apply (π : E → P) (γ : ℝ → E) (τ : ℕ → ℝ) (k : ℕ) :
    sampledPoincareSeq π γ τ k = π (γ (τ k)) := rfl

end SampledSeq

section ShiftedLimitCurve

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Shifted limit curve $\lim_{k \to \infty} z(\tau_k + t)$ ($t \ge 0$) with past ray $t v_0$. -/
noncomputable def shiftedLimitCurve (z : ℝ → E) (τ : ℕ → ℝ) (v₀ : E) (t : ℝ) : E :=
  if 0 ≤ t then limUnder atTop (fun k ↦ z (τ k + t))
  else limUnder atTop (fun k ↦ z (τ k)) + t • v₀

/-- Definitional equality for `Dynamics.shiftedLimitCurve`. -/
lemma shiftedLimitCurve_def (z : ℝ → E) (τ : ℕ → ℝ) (v₀ : E) (t : ℝ) :
    shiftedLimitCurve z τ v₀ t =
      if 0 ≤ t then limUnder atTop (fun k ↦ z (τ k + t))
      else limUnder atTop (fun k ↦ z (τ k)) + t • v₀ := by classical rfl

/-- On $[0, \infty)$, `shiftedLimitCurve` evaluates to the limit of $k \mapsto z(\tau_k + t)$. -/
theorem shiftedLimitCurve_of_nonneg (z : ℝ → E) (τ : ℕ → ℝ) (v₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    shiftedLimitCurve z τ v₀ t = limUnder atTop (fun k ↦ z (τ k + t)) := by
  simp [shiftedLimitCurve_def, ht]

/-- At $t = 0$, `Dynamics.shiftedLimitCurve` evaluates to $\lim_{k \to \infty} z(\tau_k)$. -/
@[simp, grind =]
theorem shiftedLimitCurve_zero (z : ℝ → E) (τ : ℕ → ℝ) (v₀ : E) :
    shiftedLimitCurve z τ v₀ 0 = limUnder atTop (fun k ↦ z (τ k)) := by
  simp [shiftedLimitCurve_of_nonneg z τ v₀ le_rfl]

/-- On $(-\infty, 0)$, `shiftedLimitCurve` evaluates to the affine ray with velocity $v_0$. -/
theorem shiftedLimitCurve_of_neg (z : ℝ → E) (τ : ℕ → ℝ) (v₀ : E) {t : ℝ} (ht : t < 0) :
    shiftedLimitCurve z τ v₀ t = limUnder atTop (fun k ↦ z (τ k)) + t • v₀ := by
  simp [shiftedLimitCurve_def, ht.not_ge]

/-- On $(-\infty, 0]$, `shiftedLimitCurve` agrees with $\lim_{k \to \infty} z(\tau_k) + t v_0$. -/
theorem shiftedLimitCurve_of_nonpos (z : ℝ → E) (τ : ℕ → ℝ) (v₀ : E) {t : ℝ} (ht : t ≤ 0) :
    shiftedLimitCurve z τ v₀ t = limUnder atTop (fun k ↦ z (τ k)) + t • v₀ := by
  rcases ht.eq_or_lt with rfl | hlt; · simp
  exact shiftedLimitCurve_of_neg z τ v₀ hlt

section Hausdorff

variable [T2Space E]

/-- In a Hausdorff space, if $t \ge 0$ and $z(\tau_k + t) \to y$, then
`shiftedLimitCurve z τ v₀ t = y`. -/
theorem shiftedLimitCurve_eq_of_tendsto_of_nonneg {z : ℝ → E} {τ : ℕ → ℝ} (v₀ : E) {t : ℝ}
    (ht : 0 ≤ t) {y : E} (h : Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 y)) :
    shiftedLimitCurve z τ v₀ t = y := by rw [shiftedLimitCurve_of_nonneg z τ v₀ ht, h.limUnder_eq]

/-- In a Hausdorff space, if $z(\tau_k) \to y$, then `shiftedLimitCurve z τ v₀ 0 = y`. -/
theorem shiftedLimitCurve_zero_eq_of_tendsto {z : ℝ → E} {τ : ℕ → ℝ} (v₀ : E) {y : E}
    (h : Tendsto (fun k ↦ z (τ k)) atTop (𝓝 y)) : shiftedLimitCurve z τ v₀ 0 = y := by
  rw [shiftedLimitCurve_zero, h.limUnder_eq]

/-- In a Hausdorff space, if $t < 0$ and $z(\tau_k) \to y$, then
`shiftedLimitCurve z τ v₀ t = y + t • v₀`. -/
theorem shiftedLimitCurve_eq_of_tendsto_of_neg {z : ℝ → E} {τ : ℕ → ℝ} (v₀ : E) {t : ℝ}
    (ht : t < 0) {y : E} (h : Tendsto (fun k ↦ z (τ k)) atTop (𝓝 y)) :
    shiftedLimitCurve z τ v₀ t = y + t • v₀ := by
  rw [shiftedLimitCurve_of_neg z τ v₀ ht, h.limUnder_eq]

/-- In a Hausdorff space, if $t \le 0$ and $z(\tau_k) \to y$, then
`shiftedLimitCurve z τ v₀ t = y + t • v₀`. -/
theorem shiftedLimitCurve_eq_of_tendsto_of_nonpos {z : ℝ → E} {τ : ℕ → ℝ} (v₀ : E) {t : ℝ}
    (ht : t ≤ 0) {y : E} (h : Tendsto (fun k ↦ z (τ k)) atTop (𝓝 y)) :
    shiftedLimitCurve z τ v₀ t = y + t • v₀ := by
  rw [shiftedLimitCurve_of_nonpos z τ v₀ ht, h.limUnder_eq]

end Hausdorff

end ShiftedLimitCurve

/-! ### Section geometry, crossing sign changes, local isolation, and sampled asymptotics -/

section SectionGeometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every affine hyperplane Poincaré section $\Sigma_{\ell, c}$ is convex over $\mathbb{R}$. -/
theorem convex_poincareSection (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ (poincareSection ℓ c) :=
  fun _ hx _ hy _ _ _ _ hab ↦ by
    rw [mem_poincareSection_iff, map_add, map_smul, map_smul, hx, hy, smul_eq_mul, smul_eq_mul,
      ← add_mul, hab, one_mul]

/-- The zero-level Poincaré section $\Sigma_{\ell, 0}$ coincides with $\ker(\ell)$. -/
@[simp]
theorem poincareSection_zero_eq_ker (ℓ : E →ₗ[ℝ] ℝ) :
    poincareSection ℓ 0 = (LinearMap.ker ℓ : Set E) := rfl

/-- Distinct levels $c_1 \neq c_2$ define disjoint Poincaré sections. -/
theorem disjoint_poincareSection (ℓ : E →ₗ[ℝ] ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    Disjoint (poincareSection ℓ c₁) (poincareSection ℓ c₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hc (hx₁.symm.trans hx₂)

/-- For $c_1 \neq c_2$, the intersection $\Sigma_{\ell, c_1} \cap \Sigma_{\ell, c_2}$ is empty. -/
theorem poincareSection_inter_eq_empty (ℓ : E →ₗ[ℝ] ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    poincareSection ℓ c₁ ∩ poincareSection ℓ c₂ = ∅ := (disjoint_poincareSection ℓ hc).eq_bot

/-- Whenever $\ell \neq 0$, every level section $\Sigma_{\ell, c}$ is nonempty. -/
theorem poincareSection_nonempty_of_ne_zero {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) (c : ℝ) :
    (poincareSection ℓ c).Nonempty := by
  obtain ⟨v, hv⟩ : ∃ v : E, ℓ v ≠ 0 := by by_contra! h0; exact hℓ (LinearMap.ext h0)
  exact ⟨(c / ℓ v) • v, by simp [div_mul_cancel₀ c hv]⟩

/-- Positive transversality implies unsigned transversality. -/
theorem IsPosTransverseTo.isTransverseTo {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E}
    (h : IsPosTransverseTo ℓ c F x) : IsTransverseTo ℓ c F x := ⟨h.1, h.2.ne'⟩

/-- Negative transversality implies unsigned transversality. -/
theorem IsNegTransverseTo.isTransverseTo {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E}
    (h : IsNegTransverseTo ℓ c F x) : IsTransverseTo ℓ c F x := ⟨h.1, h.2.ne⟩

/-- Unsigned transversality splits into positive or negative transversality. -/
theorem isTransverseTo_iff_pos_or_neg {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E} :
    IsTransverseTo ℓ c F x ↔ IsPosTransverseTo ℓ c F x ∨ IsNegTransverseTo ℓ c F x := by
  simp only [isTransverseTo_iff, isPosTransverseTo_iff, isNegTransverseTo_iff]
  exact ⟨fun ⟨hx, hne⟩ ↦ hne.lt_or_gt.symm.imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
    fun h ↦ h.elim (fun ⟨hx, hp⟩ ↦ ⟨hx, hp.ne'⟩) (fun ⟨hx, hn⟩ ↦ ⟨hx, hn.ne⟩)⟩

/-- Positive transversality excludes negative transversality at the same point. -/
theorem IsPosTransverseTo.not_isNegTransverseTo {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E}
    (h : IsPosTransverseTo ℓ c F x) : ¬ IsNegTransverseTo ℓ c F x :=
  fun hneg ↦ (lt_asymm h.2 hneg.2).elim

/-- Negative transversality excludes positive transversality at the same point. -/
theorem IsNegTransverseTo.not_isPosTransverseTo {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E}
    (h : IsNegTransverseTo ℓ c F x) : ¬ IsPosTransverseTo ℓ c F x :=
  fun hpos ↦ hpos.not_isNegTransverseTo h

/-- Positive and negative transversality at a point are mutually exclusive. -/
theorem not_isPosTransverseTo_and_isNegTransverseTo (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (F : E → E) (x : E) :
    ¬ (IsPosTransverseTo ℓ c F x ∧ IsNegTransverseTo ℓ c F x) :=
  fun ⟨hpos, hneg⟩ ↦ hpos.not_isNegTransverseTo hneg

/-- If $F$ is transverse to $\Sigma_{\ell, c}$ at $x$, then $F(x) \neq 0$. -/
theorem IsTransverseTo.vectorField_ne_zero {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E}
    (h : IsTransverseTo ℓ c F x) : F x ≠ 0 := fun hFx ↦ h.2 (by rw [hFx, map_zero])

/-- If $F$ is transverse to $\Sigma_{\ell, c}$ at $x$, then $\ell \neq 0$. -/
theorem IsTransverseTo.linearMap_ne_zero {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {F : E → E} {x : E}
    (h : IsTransverseTo ℓ c F x) : ℓ ≠ 0 := fun hℓ ↦ h.2 (by rw [hℓ, LinearMap.zero_apply])

end SectionGeometry

section SectionTopology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- When $\ell \colon E \to \mathbb{R}$ is continuous, every $\Sigma_{\ell, c}$ is closed. -/
theorem isClosed_poincareSection_of_continuous {ℓ : E →ₗ[ℝ] ℝ} (hℓ : Continuous ℓ) (c : ℝ) :
    IsClosed (poincareSection ℓ c) := isClosed_singleton.preimage hℓ

/-- Every Poincaré section defined by $\ell \colon E \toL[\mathbb{R}] \mathbb{R}$ is closed. -/
theorem isClosed_poincareSection (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsClosed (poincareSection ℓ.toLinearMap c) :=
  isClosed_poincareSection_of_continuous ℓ.continuous c

/-- If $\gamma \colon \mathbb{R} \to E$ is continuous on $[a, b]$ ($a \le b$) and $c$ lies between
$\ell(\gamma(a))$ and $\ell(\gamma(b))$, then $\gamma$ meets $\Sigma_{\ell, c}$ on $[a, b]$. -/
theorem exists_mem_poincareSection_Icc (ℓ : E →L[ℝ] ℝ) {a b c : ℝ} (hab : a ≤ b)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b)) (hc : c ∈ uIcc (ℓ (γ a)) (ℓ (γ b))) :
    ∃ t ∈ Icc a b, γ t ∈ poincareSection ℓ.toLinearMap c := by
  have hcont : ContinuousOn (fun t ↦ ℓ (γ t)) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact ℓ.continuous.comp_continuousOn hγ
  obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc hcont hc
  exact ⟨t, uIcc_of_le hab ▸ ht, htc⟩

end SectionTopology

section CrossingCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isPosTransverseTo_neg_of_isNegTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {x : E} (htrans : IsNegTransverseTo ℓ.toLinearMap c F x) :
    IsPosTransverseTo (-ℓ).toLinearMap (-c) F x := by
  simp only [isPosTransverseTo_iff, ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply,
    neg_eq_iff_eq_neg, neg_neg, Right.neg_pos_iff]
  exact ⟨htrans.1, htrans.2⟩

private lemma eventually_slope_pos_of_isPosTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsPosTransverseTo ℓ.toLinearMap c F (γ t₀)) :
    ∀ᶠ t in 𝓝[≠] t₀, 0 < slope (fun t ↦ ℓ (γ t)) t₀ t :=
  (hasDerivAt_iff_tendsto_slope.mp (ℓ.hasFDerivAt.comp_hasDerivAt t₀ hγ)).eventually
    (eventually_gt_nhds htrans.2)

/-- If $\dot{\gamma}(t_0) = F(\gamma(t_0))$ is positively transverse to $\Sigma_{\ell, c}$, then
$\ell(\gamma(t)) < c$ eventually as $t \to t_0^-$. -/
theorem eventually_lt_nhdsLT_of_isPosTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsPosTransverseTo ℓ.toLinearMap c F (γ t₀)) : ∀ᶠ t in 𝓝[<] t₀, ℓ (γ t) < c := by
  have hmem : ℓ (γ t₀) = c := htrans.1
  filter_upwards [nhdsLT_le_nhdsNE t₀ (eventually_slope_pos_of_isPosTransverseTo hγ htrans),
    self_mem_nhdsWithin] with t ht hlt
  have hsub : t - t₀ < 0 := sub_neg.mpr hlt
  rw [slope_def_field, hmem, div_pos_iff] at ht
  rcases ht with ⟨_, hbad⟩ | ⟨hnum, _⟩ <;> linarith

/-- If $\dot{\gamma}(t_0) = F(\gamma(t_0))$ is positively transverse to $\Sigma_{\ell, c}$, then
$\ell(\gamma(t)) > c$ eventually as $t \to t_0^+$. -/
theorem eventually_gt_nhdsGT_of_isPosTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsPosTransverseTo ℓ.toLinearMap c F (γ t₀)) : ∀ᶠ t in 𝓝[>] t₀, c < ℓ (γ t) := by
  have hmem : ℓ (γ t₀) = c := htrans.1
  filter_upwards [nhdsGT_le_nhdsNE t₀ (eventually_slope_pos_of_isPosTransverseTo hγ htrans),
    self_mem_nhdsWithin] with t ht hgt
  have hsub : 0 < t - t₀ := sub_pos.mpr hgt
  rw [slope_def_field, hmem, div_pos_iff] at ht
  rcases ht with ⟨hnum, _⟩ | ⟨_, hbad⟩ <;> linarith

/-- Combined strict sign change across $\Sigma_{\ell, c}$ at a positively transverse crossing. -/
theorem eventually_lt_and_gt_of_isPosTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsPosTransverseTo ℓ.toLinearMap c F (γ t₀)) :
    (∀ᶠ t in 𝓝[<] t₀, ℓ (γ t) < c) ∧ (∀ᶠ t in 𝓝[>] t₀, c < ℓ (γ t)) :=
  ⟨eventually_lt_nhdsLT_of_isPosTransverseTo hγ htrans,
    eventually_gt_nhdsGT_of_isPosTransverseTo hγ htrans⟩

/-- If $\dot{\gamma}(t_0) = F(\gamma(t_0))$ is negatively transverse to $\Sigma_{\ell, c}$, then
$\ell(\gamma(t)) > c$ eventually as $t \to t_0^-$. -/
theorem eventually_gt_nhdsLT_of_isNegTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsNegTransverseTo ℓ.toLinearMap c F (γ t₀)) : ∀ᶠ t in 𝓝[<] t₀, c < ℓ (γ t) := by
  filter_upwards [eventually_lt_nhdsLT_of_isPosTransverseTo hγ
    (isPosTransverseTo_neg_of_isNegTransverseTo htrans)] with t ht using by simpa using ht

/-- If $\dot{\gamma}(t_0) = F(\gamma(t_0))$ is negatively transverse to $\Sigma_{\ell, c}$, then
$\ell(\gamma(t)) < c$ eventually as $t \to t_0^+$. -/
theorem eventually_lt_nhdsGT_of_isNegTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsNegTransverseTo ℓ.toLinearMap c F (γ t₀)) : ∀ᶠ t in 𝓝[>] t₀, ℓ (γ t) < c := by
  filter_upwards [eventually_gt_nhdsGT_of_isPosTransverseTo hγ
    (isPosTransverseTo_neg_of_isNegTransverseTo htrans)] with t ht using by simpa using ht

/-- Combined strict sign change across $\Sigma_{\ell, c}$ at a negatively transverse crossing. -/
theorem eventually_gt_and_lt_of_isNegTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ} {F : E → E}
    {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsNegTransverseTo ℓ.toLinearMap c F (γ t₀)) :
    (∀ᶠ t in 𝓝[<] t₀, c < ℓ (γ t)) ∧ (∀ᶠ t in 𝓝[>] t₀, ℓ (γ t) < c) :=
  ⟨eventually_gt_nhdsLT_of_isNegTransverseTo hγ htrans,
    eventually_lt_nhdsGT_of_isNegTransverseTo hγ htrans⟩

/-- If $\dot{\gamma}(t_0) = F(\gamma(t_0))$ is transverse to $\Sigma_{\ell, c}$, then
$\gamma(t) \notin \Sigma_{\ell, c}$ eventually on $t \neq t_0$ near $t_0$. -/
theorem eventually_notMem_poincareSection_nhdsNE_of_isTransverseTo {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    {F : E → E} {γ : ℝ → E} {t₀ : ℝ} (hγ : HasDerivAt γ (F (γ t₀)) t₀)
    (htrans : IsTransverseTo ℓ.toLinearMap c F (γ t₀)) :
    ∀ᶠ t in 𝓝[≠] t₀, γ t ∉ poincareSection ℓ.toLinearMap c := by
  have hg : HasDerivAt (fun t ↦ ℓ (γ t)) (ℓ (F (γ t₀))) t₀ := ℓ.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (eventually_ne_nhds htrans.2)
  have hmem : ℓ (γ t₀) = c := htrans.1
  filter_upwards [hslope] with t ht hγt
  have heq : ℓ (γ t) = c := hγt
  exact ht (by rw [slope_def_field, hmem, heq, sub_self, zero_div])

end CrossingCalculus

section SampledAsymptotics

/-- Periodic constancy when $\gamma(t + T) = \gamma(t)$ and $\tau_{k+1} = \tau_k + T$. -/
theorem sampledPoincareSeq_eq_zero_of_periodic {E P : Type*} {π : E → P} {γ : ℝ → E} {τ : ℕ → ℝ}
    {T : ℝ} (hγ : ∀ t : ℝ, γ (t + T) = γ t) (hτ : ∀ k : ℕ, τ (k + 1) = τ k + T) (k : ℕ) :
    sampledPoincareSeq π γ τ k = sampledPoincareSeq π γ τ 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sampledPoincareSeq_apply] at ih ⊢; rw [hτ k, hγ (τ k), ih]

/-- If $\gamma(t) \to x_0$, $\tau_k \to +\infty$, and $\pi$ is continuous at $x_0$, then
$s_{\pi, \gamma, \tau}(k) \to \pi(x_0)$. -/
theorem tendsto_sampledPoincareSeq_of_tendsto {E P : Type*} [TopologicalSpace E]
    [TopologicalSpace P] {π : E → P} {γ : ℝ → E} {τ : ℕ → ℝ} {x₀ : E}
    (hγ : Tendsto γ atTop (𝓝 x₀)) (hτ : Tendsto τ atTop atTop) (hπ : ContinuousAt π x₀) :
    Tendsto (sampledPoincareSeq π γ τ) atTop (𝓝 (π x₀)) := hπ.tendsto.comp (hγ.comp hτ)

/-- Norm divergence $\|s_{\pi, \gamma, \tau}(k)\| \to +\infty$ along $\tau_k \to +\infty$. -/
theorem tendsto_norm_sampledPoincareSeq_atTop {E P : Type*} [Norm P] {π : E → P} {γ : ℝ → E}
    {τ : ℕ → ℝ} (hγ : Tendsto (fun t ↦ ‖π (γ t)‖) atTop atTop) (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun k ↦ ‖sampledPoincareSeq π γ τ k‖) atTop atTop := hγ.comp hτ

end SampledAsymptotics

/-! ### Arzelà–Ascoli shifted trajectories, derivative preservation, and zero-dissipation limits -/

section PrivateHelpers

private lemma tendsto_comp_continuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {f : X → Y} (hf : ContinuousOn f K) {u : ℕ → X} {x : X} (hx : x ∈ K)
    (huK : ∀ k, u k ∈ K) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x)) :=
  (hf.continuousWithinAt hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall huK))

private lemma antitoneOn_of_hasDerivWithinAt_le_zero {D : Set ℝ} (hD : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf' : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x)
    (hle : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun x hx ↦ (hf' x hx).continuousWithinAt)
    (fun x hx ↦ (hf' x (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ hle x (interior_subset hx))

private lemma sub_le_neg_mul_of_hasDerivWithinAt_le_neg {a δ c : ℝ} (hδ : 0 ≤ δ)
    {f f' : ℝ → ℝ} (hf' : ∀ s ∈ Icc a (a + δ), HasDerivWithinAt f (f' s) (Icc a (a + δ)) s)
    (hle : ∀ s ∈ Icc a (a + δ), f' s ≤ -c) : f (a + δ) - f a ≤ -c * δ := by
  let g : ℝ → ℝ := fun s ↦ f s + c * s
  have hg' : ∀ s ∈ Icc a (a + δ), HasDerivWithinAt g (f' s + c) (Icc a (a + δ)) s := fun s hs ↦
    (hf' s hs).add (by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt)
  have hanti := antitoneOn_of_hasDerivWithinAt_le_zero (convex_Icc a (a + δ)) hg'
    (fun s hs ↦ by linarith [hle s hs])
  have hab : a ≤ a + δ := le_add_of_nonneg_right hδ
  have hcmp := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp [g] at hcmp; linarith

private lemma norm_sub_lt_of_lipschitz_dist {E : Type*} [NormedAddCommGroup E] {z : ℝ → E}
    {M : ℝ} (hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s|) {a s η : ℝ} {y : E}
    (ha0 : 0 ≤ a) (hs0 : 0 ≤ s) (hdiff : |s - a| ≤ η / (2 * max M 1))
    (hclose : ‖z a - y‖ < η / 2) : ‖z s - y‖ < η := by
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  calc ‖z s - y‖
      ≤ ‖z s - z a‖ + ‖z a - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * |s - a| + ‖z a - y‖ := add_le_add_left (hzLip a ha0 s hs0) _
    _ ≤ max M 1 * |s - a| + ‖z a - y‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)) _
    _ ≤ max M 1 * (η / (2 * max M 1)) + ‖z a - y‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hdiff hM'pos.le) _
    _ < max M 1 * (η / (2 * max M 1)) + η / 2 := add_lt_add_right hclose _
    _ = η := by have hne := hM'pos.ne'; field_simp [hne]; ring

private lemma eventually_lipschitz_dist_lt {E : Type*} [NormedAddCommGroup E] {z : ℝ → E}
    {M : ℝ} (hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s|) {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) {y : E} (hlim : Tendsto (fun k ↦ z (a k)) atTop (𝓝 y))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc (a k) (a k + δ), ‖z s - y‖ < η := by
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := η / (2 * max M 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (η / 2) (half_pos hη)
  refine ⟨δ, div_pos hη (mul_pos zero_lt_two hM'pos), eventually_atTop.mpr ⟨N, fun k hk s hs ↦ ?_⟩⟩
  exact norm_sub_lt_of_lipschitz_dist hzLip (ha0 k) ((ha0 k).trans hs.1)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
    (by simpa [dist_eq_norm] using hN k hk)

private lemma dist_lt_div_three_of_lipschitz {E : Type*} [NormedAddCommGroup E] {w : ℝ → E}
    {M : ℝ} (hwLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖w t - w s‖ ≤ M * |t - s|) {s t ε : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (habs : |t - s| < ε / (3 * max M 1)) : dist (w t) (w s) < ε / 3 := by
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rw [dist_eq_norm]
  calc ‖w t - w s‖
      ≤ M * |t - s| := hwLip s hs t ht
    _ ≤ max M 1 * |t - s| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
    _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left habs hM'pos
    _ = ε / 3 := by have hne := hM'pos.ne'; field_simp [hne]

private lemma exists_lipschitz_of_isCompact_hasDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : IsCompact K) {z : ℝ → E}
    {F : E → E} (hzK : ∀ t ≥ 0, z t ∈ K) (hF : ContinuousOn F K)
    (hzDeriv : ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Ici 0) t) :
    ∃ M : ℝ, ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s| := by
  obtain ⟨M, hFK⟩ := (hK.image_of_continuousOn hF).isBounded.exists_norm_le
  refine ⟨M, fun s hs t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ hzDeriv r hr) (fun r hr ↦ hFK (F (z r)) ⟨z r, hzK r hr, rfl⟩) hs ht

end PrivateHelpers

section ArzelaAscoli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Arzelà–Ascoli shifted trajectory extraction**: for $M$-Lipschitz $z$ in compact $K$ on
$[0, \infty)$, there exist $\bar{z} \in K$ and strictly increasing $\tau_k \ge 0$ ($\tau_k \to
+\infty$) such that for every $v_0 \in E$, $\tilde{z}(0) = \bar{z}$, $\tilde{z}(t) \in \omega^+(z)
\cap K$ is $M$-Lipschitz on $[0, \infty)$, and $z(\tau_k + t) \to \tilde{z}(t)$ pointwise on
$[0, \infty)$ and uniformly on $[0, 1]$. -/
theorem exists_shiftedLimitCurve_of_isCompact_of_lipschitz {K : Set E} (hK : IsCompact K)
    {z : ℝ → E} {M : ℝ} (hzK : ∀ t ≥ 0, z t ∈ K)
    (hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s|) :
    ∃ z_bar ∈ K, ∃ τ : ℕ → ℝ, (∀ k, 0 ≤ τ k) ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
      ∀ v₀ : E, shiftedLimitCurve z τ v₀ 0 = z_bar ∧
        (∀ t ≥ 0, MapClusterPt (shiftedLimitCurve z τ v₀ t) atTop z ∧
          shiftedLimitCurve z τ v₀ t ∈ K) ∧
        (∀ s ≥ 0, ∀ t ≥ 0,
          ‖shiftedLimitCurve z τ v₀ t - shiftedLimitCurve z τ v₀ s‖ ≤ M * |t - s|) ∧
        (∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (shiftedLimitCurve z τ v₀ t))) ∧
        TendstoUniformlyOn (fun k t ↦ z (τ k + t)) (shiftedLimitCurve z τ v₀) atTop (Icc 0 1) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun n : ℕ ↦ fun q : {q : ℚ // 0 ≤ (q : ℝ)} ↦
      (⟨z ((n : ℝ) + (q : ℝ)), hzK _ (add_nonneg (Nat.cast_nonneg n) q.property)⟩ : K))
  let τ : ℕ → ℝ := fun k ↦ (φ k : ℝ)
  have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ Nat.cast_nonneg (φ k)
  have hτ_top : Tendsto τ atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hrat : ∀ q : {q : ℚ // 0 ≤ (q : ℝ)},
      Tendsto (fun k ↦ z (τ k + (q : ℝ))) atTop (𝓝 (L q : E)) := fun q ↦
    continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hshift_lip : ∀ k, ∀ s ≥ 0, ∀ t ≥ 0, ‖z (τ k + t) - z (τ k + s)‖ ≤ M * |t - s| :=
    fun k s hs t ht ↦ by
      simpa only [add_sub_add_left_eq_sub] using
        hzLip (τ k + s) (add_nonneg (hτ0 k) hs) (τ k + t) (add_nonneg (hτ0 k) ht)
  have hconv : ∀ t ≥ 0, ∃ y ∈ K, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 y) := by
    intro t ht
    refine cauchySeq_tendsto_of_isComplete hK.isComplete
      (fun k ↦ hzK _ (add_nonneg (hτ0 k) ht)) (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hrad : 0 < ε / (3 * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hrad)
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hqt.le
    have hq_diff : |t - (q : ℝ)| < ε / (3 * max M 1) := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]; linarith
    have hstep : ∀ k, dist (z (τ k + t)) (z (τ k + (q : ℝ))) < ε / 3 := fun k ↦
      dist_lt_div_three_of_lipschitz (hshift_lip k) hq0 ht hq_diff
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hrat ⟨q, hq0⟩).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsymm : dist (z (τ n + (q : ℝ))) (z (τ n + t)) < ε / 3 := by rw [dist_comm]; exact hstep n
    linarith [dist_triangle4 (z (τ m + t)) (z (τ m + (q : ℝ))) (z (τ n + (q : ℝ))) (z (τ n + t)),
      hstep m, hN m hm n hn, hsymm]
  obtain ⟨z_bar, hz_bar_K, hz_bar_lim⟩ := hconv 0 le_rfl
  refine ⟨z_bar, hz_bar_K, τ, hτ0, Nat.strictMono_cast.comp hφ, hτ_top, fun v₀ ↦ ?_⟩
  have hpt : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (shiftedLimitCurve z τ v₀ t)) ∧
      shiftedLimitCurve z τ v₀ t ∈ K := fun t ht ↦ by
    obtain ⟨y, hyK, hy⟩ := hconv t ht
    have heq := shiftedLimitCurve_eq_of_tendsto_of_nonneg v₀ ht hy
    exact ⟨heq ▸ hy, heq ▸ hyK⟩
  have hzero : shiftedLimitCurve z τ v₀ 0 = z_bar :=
    shiftedLimitCurve_zero_eq_of_tendsto v₀ (by simpa only [add_zero] using hz_bar_lim)
  have hcluster : ∀ t ≥ 0, MapClusterPt (shiftedLimitCurve z τ v₀ t) atTop z ∧
      shiftedLimitCurve z τ v₀ t ∈ K := fun t ht ↦
    ⟨((hpt t ht).1.mapClusterPt).of_comp (tendsto_atTop_add_const_right atTop t hτ_top),
      (hpt t ht).2⟩
  have hlip : ∀ s ≥ 0, ∀ t ≥ 0,
      ‖shiftedLimitCurve z τ v₀ t - shiftedLimitCurve z τ v₀ s‖ ≤ M * |t - s| := fun s hs t ht ↦
    le_of_tendsto' (((hpt t ht).1.sub (hpt s hs).1).norm) fun k ↦ hshift_lip k s hs t ht
  refine ⟨hzero, hcluster, hlip, fun t ht ↦ (hpt t ht).1, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  set δ : ℝ := ε / (3 * max M 1)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hM'pos)
  obtain ⟨pts, hpts_sub, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun t : ℝ ↦ Metric.ball t δ) (fun t _ ↦ Metric.ball_mem_nhds t hδ)
  have hfin : ∀ᶠ k in atTop, ∀ p ∈ pts, dist (z (τ k + p)) (shiftedLimitCurve z τ v₀ p) < ε / 3 :=
    (eventually_all_finset pts).mpr fun p hp ↦
      Metric.tendsto_nhds.mp ((hpt p (hpts_sub p hp).1).1) (ε / 3) (by positivity)
  filter_upwards [hfin] with k hk t ht
  obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp (hcover ht)
  have hp0 : 0 ≤ p := (hpts_sub p hp).1
  have htp_abs : |t - p| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using htp
  have h2 : dist (shiftedLimitCurve z τ v₀ p) (z (τ k + p)) < ε / 3 := by
    rw [dist_comm]; exact hk p hp
  have h3 : dist (z (τ k + p)) (z (τ k + t)) < ε / 3 := by
    rw [dist_comm]; exact dist_lt_div_three_of_lipschitz (hshift_lip k) hp0 ht.1 htp_abs
  linarith [dist_triangle4 (shiftedLimitCurve z τ v₀ t) (shiftedLimitCurve z τ v₀ p)
    (z (τ k + p)) (z (τ k + t)), dist_lt_div_three_of_lipschitz hlip hp0 ht.1 htp_abs, h2, h3]

/-- **Derivative preservation along shifted limit curves**: if $z$ is $M$-Lipschitz in $K$ on
$[0, \infty)$, $z(\tau_k + t) \to \tilde{z}(t) \in K$ ($\tau_k \ge 0$), $\Phi, G \colon E \to F'$
are continuous on $K$ and $\frac{\mathrm{d}}{\mathrm{d}t}\Phi(z(t)) = G(z(t))$ within $[0, \infty)$,
then $\frac{\mathrm{d}}{\mathrm{d}t}\Phi(\tilde{z}(t)) = G(\tilde{z}(t))$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_comp_shiftedLimitCurve {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {K : Set E} {z : ℝ → E} {τ : ℕ → ℝ} {v₀ : E} {M : ℝ} {Φ G : E → F'}
    (hzK : ∀ t ≥ 0, z t ∈ K) (hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s|)
    (hτ0 : ∀ k, 0 ≤ τ k) (hztK : ∀ t ≥ 0, shiftedLimitCurve z τ v₀ t ∈ K)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (shiftedLimitCurve z τ v₀ t)))
    (hΦ : ContinuousOn Φ K) (hG : ContinuousOn G K)
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt (Φ ∘ z) (G (z t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Φ ∘ shiftedLimitCurve z τ v₀)
      (G (shiftedLimitCurve z τ v₀ t)) (Ici 0) t := by
  set z_tilde := shiftedLimitCurve z τ v₀
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hGη⟩ := Metric.continuousOn_iff.mp hG (z_tilde t) (hztK t ht) ε hε
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := η / (2 * max M 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim t ht) (η / 2) (half_pos hη)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, div_pos hη (mul_pos zero_lt_two hM'pos), fun u hu hu0 ↦ ?_⟩
  have hu_ge : 0 ≤ u := hu0
  have hsub : uIcc t u ⊆ Ici 0 := fun s hs ↦ le_trans (le_min ht hu_ge) hs.1
  have hbound : ∀ k ≥ N,
      ‖Φ (z (τ k + u)) - Φ (z (τ k + t)) - (u - t) • G (z_tilde t)‖ ≤ ε * ‖u - t‖ := by
    intro k hk
    let fk : ℝ → F' := fun s ↦ Φ (z (τ k + s)) - s • G (z_tilde t)
    have hfk_deriv : ∀ s ∈ uIcc t u,
        HasDerivWithinAt fk (G (z (τ k + s)) - G (z_tilde t)) (uIcc t u) s := by
      intro s hs
      have hτs0 : 0 ≤ τ k + s := add_nonneg (hτ0 k) (hsub hs)
      have hshift : HasDerivWithinAt (fun r ↦ τ k + r) 1 (uIcc t u) s := by
        simpa using ((hasDerivAt_id s).const_add (τ k)).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun r ↦ Φ (z (τ k + r))) (G (z (τ k + s))) (uIcc t u) s := by
        simpa only [Function.comp_def, one_smul] using
          (hderiv (τ k + s) hτs0).scomp s hshift (fun r hr ↦ add_nonneg (hτ0 k) (hsub hr))
      exact hcomp.sub
        (by simpa using ((hasDerivAt_id s).smul_const (G (z_tilde t))).hasDerivWithinAt)
    have hfk_le : ∀ s ∈ uIcc t u, ‖G (z (τ k + s)) - G (z_tilde t)‖ ≤ ε := by
      intro s hs
      have hτs0 : 0 ≤ τ k + s := add_nonneg (hτ0 k) (hsub hs)
      have hst : |s - t| ≤ δ := by
        have hdu : -δ < u - t ∧ u - t < δ := abs_lt.mp (by simpa [Real.dist_eq] using hu)
        rcases le_total t u with htu | hut
        · rw [uIcc_of_le htu] at hs; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · rw [uIcc_of_ge hut] at hs; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdist : dist (z (τ k + s)) (z_tilde t) < η := by
        rw [dist_eq_norm]
        exact norm_sub_lt_of_lipschitz_dist hzLip (add_nonneg (hτ0 k) ht) hτs0
          (by rwa [add_sub_add_left_eq_sub]) (by simpa [dist_eq_norm] using hN k hk)
      simpa only [dist_eq_norm] using (hGη (z (τ k + s)) (hzK _ hτs0) hdist).le
    have hmvi := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le hfk_deriv hfk_le
      left_mem_uIcc right_mem_uIcc
    have heq : fk u - fk t = Φ (z (τ k + u)) - Φ (z (τ k + t)) - (u - t) • G (z_tilde t) := by
      simp only [fk, sub_smul]; abel
    rwa [heq] at hmvi
  have htend_u := tendsto_comp_continuousOn hΦ (hztK u hu_ge)
    (fun k ↦ hzK _ (add_nonneg (hτ0 k) hu_ge)) (hlim u hu_ge)
  have htend_t := tendsto_comp_continuousOn hΦ (hztK t ht)
    (fun k ↦ hzK _ (add_nonneg (hτ0 k) ht)) (hlim t ht)
  exact le_of_tendsto (((htend_u.sub htend_t).sub_const _).norm) (eventually_atTop.mpr ⟨N, hbound⟩)

/-- **Two-sided autonomous ODE preservation**: if $K \subseteq E$ is compact, $F \colon E \to E$ is
continuous on $K$, $z(t) \in K$ solves $\dot{z}(t) = F(z(t))$ within $[0, \infty)$, and
$z(\tau_k + t) \to \tilde{z}(t)$ ($\tau_k \ge 0$, $\tilde{z}(0) = \bar{z}$, $v_0 = F(\bar{z})$),
then $\dot{\tilde{z}}(t) = F(\tilde{z}(t))$ two-sidedly for every $t \ge 0$. -/
theorem hasDerivAt_shiftedLimitCurve_of_autonomous {K : Set E} (hK : IsCompact K)
    {z : ℝ → E} {τ : ℕ → ℝ} {z_bar : E} {F : E → E}
    (hzK : ∀ t ≥ 0, z t ∈ K) (hτ0 : ∀ k, 0 ≤ τ k) (hF : ContinuousOn F K)
    (hzDeriv : ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Ici 0) t)
    (hz_bar : shiftedLimitCurve z τ (F z_bar) 0 = z_bar)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop
      (𝓝 (shiftedLimitCurve z τ (F z_bar) t)))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (shiftedLimitCurve z τ (F z_bar))
      (F (shiftedLimitCurve z τ (F z_bar) t)) t := by
  obtain ⟨M, hzLip⟩ := exists_lipschitz_of_isCompact_hasDerivWithinAt hK hzK hF hzDeriv
  have hztK : ∀ u ≥ 0, shiftedLimitCurve z τ (F z_bar) u ∈ K := fun u hu ↦
    hK.isClosed.mem_of_tendsto (hlim u hu)
      (Eventually.of_forall fun k ↦ hzK _ (add_nonneg (hτ0 k) hu))
  have hright : ∀ u ≥ 0, HasDerivWithinAt (shiftedLimitCurve z τ (F z_bar))
      (F (shiftedLimitCurve z τ (F z_bar) u)) (Ici 0) u := fun u hu ↦
    hasDerivWithinAt_comp_shiftedLimitCurve (Φ := id) hzK hzLip hτ0 hztK hlim
      continuousOn_id hF hzDeriv hu
  rcases ht.eq_or_lt with rfl | hpos
  · have hleft_aff : HasDerivWithinAt (fun u : ℝ ↦ z_bar + u • F z_bar) (F z_bar) (Iic 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (F z_bar)).const_add z_bar).hasDerivWithinAt
    have hleft : HasDerivWithinAt (shiftedLimitCurve z τ (F z_bar))
        (F (shiftedLimitCurve z τ (F z_bar) 0)) (Iic 0) 0 := by
      rw [hz_bar]
      refine hleft_aff.congr (fun u hu ↦ ?_) (by rw [hz_bar, zero_smul, add_zero])
      rw [shiftedLimitCurve_of_nonpos z τ (F z_bar) hu, ← shiftedLimitCurve_zero z τ (F z_bar),
        hz_bar]
    have hunion := hleft.union (hright 0 le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · exact (hright t ht).hasDerivAt (Ici_mem_nhds hpos)

/-- **Autonomous Arzelà–Ascoli shifted trajectory corollary**: for $z$ in compact $K$ solving
$\dot{z}(t) = F(z(t))$ within $[0, \infty)$ ($F$ continuous on $K$), there exist $\bar{z} \in K$ and
strictly increasing $\tau_k \ge 0$ ($\tau_k \to +\infty$) such that $\tilde{z}$ with past velocity
$F(\bar{z})$ starts at $\bar{z}$, lies in $\omega^+(z) \cap K$, converges pointwise on $[0, \infty)$
and uniformly on $[0, 1]$, and solves $\dot{\tilde{z}}(t) = F(\tilde{z}(t))$ for all $t \ge 0$. -/
theorem exists_shiftedLimitCurve_hasDerivAt_of_autonomous {K : Set E} (hK : IsCompact K)
    {z : ℝ → E} {F : E → E} (hzK : ∀ t ≥ 0, z t ∈ K) (hF : ContinuousOn F K)
    (hzDeriv : ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Ici 0) t) :
    ∃ z_bar ∈ K, ∃ τ : ℕ → ℝ, (∀ k, 0 ≤ τ k) ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
      shiftedLimitCurve z τ (F z_bar) 0 = z_bar ∧
      (∀ t ≥ 0, MapClusterPt (shiftedLimitCurve z τ (F z_bar) t) atTop z ∧
        shiftedLimitCurve z τ (F z_bar) t ∈ K) ∧
      (∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (shiftedLimitCurve z τ (F z_bar) t))) ∧
      TendstoUniformlyOn (fun k t ↦ z (τ k + t)) (shiftedLimitCurve z τ (F z_bar)) atTop (Icc 0 1) ∧
      (∀ t ≥ 0, HasDerivAt (shiftedLimitCurve z τ (F z_bar))
        (F (shiftedLimitCurve z τ (F z_bar) t)) t) := by
  obtain ⟨M, hzLip⟩ := exists_lipschitz_of_isCompact_hasDerivWithinAt hK hzK hF hzDeriv
  obtain ⟨z_bar, hz_bar_K, τ, hτ0, hτ_mono, hτ_top, hv₀⟩ :=
    exists_shiftedLimitCurve_of_isCompact_of_lipschitz hK hzK hzLip
  obtain ⟨hz0, hcl, -, hlim, hunif⟩ := hv₀ (F z_bar)
  exact ⟨z_bar, hz_bar_K, τ, hτ0, hτ_mono, hτ_top, hz0, hcl, hlim, hunif,
    fun t ht ↦ hasDerivAt_shiftedLimitCurve_of_autonomous hK hzK hτ0 hF hzDeriv hz0 hlim ht⟩

end ArzelaAscoli

section LaSalleZeroDissipation

/-- **Autonomous LaSalle Lyapunov constancy**: if $z(t), \tilde{z}(t) \in K$ for $t \ge 0$ with
$z(\tau_k + t) \to \tilde{z}(t)$ along $\tau_k \ge 0$, $\tau_k \to +\infty$, and $V \colon E \to
\mathbb{R}$ is continuous on $K$ with $t \mapsto V(z(t))$ antitone on $[0, \infty)$, then
$V(\tilde{z}(t)) = V(\tilde{z}(0))$ for all $t \ge 0$. -/
theorem lasalle_constancy_of_antitoneOn {E : Type*} [TopologicalSpace E] {K : Set E}
    {z z_tilde : ℝ → E} {τ : ℕ → ℝ} {V : E → ℝ}
    (hzK : ∀ t ≥ 0, z t ∈ K) (hztK : ∀ t ≥ 0, z_tilde t ∈ K) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : Tendsto τ atTop atTop)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (z_tilde t)))
    (hV : ContinuousOn V K) (hanti : AntitoneOn (fun t ↦ V (z t)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    V (z_tilde t) = V (z_tilde 0) := by
  have hVt := tendsto_comp_continuousOn hV (hztK t ht)
    (fun k ↦ hzK _ (add_nonneg (hτ0 k) ht)) (hlim t ht)
  have hV0 := tendsto_comp_continuousOn hV (hztK 0 le_rfl) (fun k ↦ hzK _ (hτ0 k))
    (by simpa only [add_zero] using hlim 0 le_rfl)
  have hle : V (z_tilde t) ≤ V (z_tilde 0) := le_of_tendsto_of_tendsto' hVt hV0 fun k ↦
    hanti (hτ0 k) (add_nonneg (hτ0 k) ht) (le_add_of_nonneg_right ht)
  have hge_seq : ∀ m : ℕ, V (z_tilde 0) ≤ V (z (τ m + t)) := fun m ↦
    le_of_tendsto hV0 <| by
      filter_upwards [hτ.eventually_ge_atTop (τ m + t)] with k hk
      exact hanti (add_nonneg (hτ0 m) ht) (hτ0 k) hk
  exact le_antisymm hle (ge_of_tendsto' hVt hge_seq)

/-- **Zero-dissipation limit**: if $z$ is $M$-Lipschitz in $K$ on $[0, \infty)$,
$z(\tau_k + t) \to \tilde{z}(t) \in K$ ($\tau_k \ge 0$, $\tau_k \to +\infty$), and $V$ is bounded
below on $[0, \infty)$ with $V'(t) \le -H(z(t))$ within $[0, \infty)$ ($H \ge 0$ continuous on $K$),
then $H(\tilde{z}(t)) = 0$ for all $t \ge 0$. -/
theorem eq_zero_of_hasDerivWithinAt_le_neg {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {z z_tilde : ℝ → E} {τ : ℕ → ℝ} {M : ℝ} {V V' : ℝ → ℝ} {H : E → ℝ}
    (hzK : ∀ t ≥ 0, z t ∈ K) (hztK : ∀ t ≥ 0, z_tilde t ∈ K) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : Tendsto τ atTop atTop)
    (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (z_tilde t)))
    (hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s|) (hVbdd : BddBelow (V '' Ici 0))
    (hVderiv : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici 0) t) (hVle : ∀ t ≥ 0, V' t ≤ -H (z t))
    (hHcont : ContinuousOn H K) (hHnonneg : ∀ x ∈ K, 0 ≤ H x) {t : ℝ} (ht : 0 ≤ t) :
    H (z_tilde t) = 0 := by
  have hanti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_le_zero (convex_Ici 0) hVderiv fun s hs ↦ by
      linarith [hVle s hs, hHnonneg (z s) (hzK s hs)]
  have hV_ne : (V '' Ici (0 : ℝ)).Nonempty := ⟨V 0, 0, mem_Ici.mpr le_rfl, rfl⟩
  let L : ℝ := sInf (V '' Ici 0)
  have hV_tendsto : Tendsto V atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨y, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hV_ne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    have hLs : L ≤ V s := csInf_le hVbdd ⟨s, hs0, rfl⟩
    have hsVT : V s ≤ V T := hanti hT0 hs0 ((le_max_left T 0).trans hs)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hLs)]; linarith
  by_contra hne
  have hpos : 0 < H (z_tilde t) := lt_of_le_of_ne (hHnonneg _ (hztK t ht)) (Ne.symm hne)
  set c : ℝ := H (z_tilde t) / 2
  obtain ⟨η, hη, hHη⟩ := Metric.continuousOn_iff.mp hHcont (z_tilde t) (hztK t ht) c (half_pos hpos)
  obtain ⟨δ, hδ, hev_close⟩ :=
    eventually_lipschitz_dist_lt hzLip (fun k ↦ add_nonneg (hτ0 k) ht) (hlim t ht) hη
  have hev_drop : ∀ᶠ k in atTop, V (τ k + t + δ) - V (τ k + t) ≤ -c * δ := by
    filter_upwards [hev_close] with k hk
    have ha0 : 0 ≤ τ k + t := add_nonneg (hτ0 k) ht
    refine sub_le_neg_mul_of_hasDerivWithinAt_le_neg (f' := V') hδ.le
      (fun s hs ↦ (hVderiv s (ha0.trans hs.1)).mono (fun r hr ↦ ha0.trans hr.1)) (fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := ha0.trans hs.1
    have hclose := hHη (z s) (hzK s hs0) (by simpa [dist_eq_norm] using hk s hs)
    rw [Real.dist_eq] at hclose
    have hlt := (abs_lt.mp hclose).1
    dsimp [c] at hlt ⊢; linarith [hVle s hs0]
  have hτt : Tendsto (fun k ↦ τ k + t) atTop atTop := tendsto_atTop_add_const_right atTop t hτ
  have h1 := hV_tendsto.comp (tendsto_atTop_add_const_right atTop δ hτt)
  have hdiff : Tendsto (fun k ↦ V (τ k + t + δ) - V (τ k + t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using h1.sub (hV_tendsto.comp hτt)
  have hle0 : (0 : ℝ) ≤ -c * δ := le_of_tendsto hdiff hev_drop
  have hc : 0 < c := half_pos hpos
  nlinarith

/-- **Inner-product variational inequality on shifted limits**: if $z$ is $M$-Lipschitz in $K$ on
$[0, \infty)$ with derivative $v(t)$ within $[0, \infty)$ satisfying
$\langle z(t) - z', v(t) \rangle \le \langle z(t) - z', F(z(t)) \rangle$ ($F$ continuous on $K$) and
$z(\tau_k + t) \to \bar{z} \in K$ ($\tau_k \ge 0$), then
$\langle z' - \bar{z}, F(\bar{z}) \rangle \le 0$. -/
theorem inner_sub_le_zero_of_variational_ineq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {z v : ℝ → E} {τ : ℕ → ℝ} {M : ℝ} {F : E → E}
    {z' z_bar : E} (hzK : ∀ t ≥ 0, z t ∈ K) (hz_bar : z_bar ∈ K) (hτ0 : ∀ k, 0 ≤ τ k)
    (hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s|)
    (hv : ∀ t ≥ 0, HasDerivWithinAt z (v t) (Ici 0) t)
    (hvar : ∀ t ≥ 0, inner ℝ (z t - z') (v t) ≤ inner ℝ (z t - z') (F (z t)))
    (hF : ContinuousOn F K) (hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 z_bar)) :
    inner ℝ (z' - z_bar) (F z_bar) ≤ 0 := by
  by_contra hnot
  have hpos : 0 < inner ℝ (z' - z_bar) (F z_bar) := lt_of_not_ge hnot
  set c : ℝ := inner ℝ (z' - z_bar) (F z_bar) / 2
  have hc : 0 < c := half_pos hpos
  let φ : E → ℝ := fun y ↦ inner ℝ (z' - y) (F y)
  have hφ_cont : ContinuousOn φ K := (continuous_const.sub continuous_id).continuousOn.inner hF
  obtain ⟨η, hη, hφη⟩ := Metric.continuousOn_iff.mp hφ_cont z_bar hz_bar c hc
  have hlim0 : Tendsto (fun k ↦ z (τ k)) atTop (𝓝 z_bar) := by
    simpa only [add_zero] using hlim 0 le_rfl
  obtain ⟨δ, hδ, hev_close⟩ := eventually_lipschitz_dist_lt hzLip hτ0 hlim0 hη
  let W : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖z s - z'‖ ^ 2
  have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (inner ℝ (z s - z') (v s)) (Ici 0) s := by
    intro s hs
    have hinn := ((hv s hs).sub_const z').inner ℝ ((hv s hs).sub_const z')
    have heq_fn : (fun r ↦ (1 / 2 : ℝ) * inner ℝ (z r - z') (z r - z')) = W := by ext r; simp [W]
    have heq_val : (1 / 2 : ℝ) * (inner ℝ (z s - z') (v s) + inner ℝ (v s) (z s - z')) =
        inner ℝ (z s - z') (v s) := by rw [real_inner_comm (v s) (z s - z')]; ring
    exact heq_fn ▸ heq_val ▸ hinn.const_mul (1 / 2 : ℝ)
  have hev_drop : ∀ᶠ k in atTop, W (τ k + δ) - W (τ k) ≤ -c * δ := by
    filter_upwards [hev_close] with k hk
    refine sub_le_neg_mul_of_hasDerivWithinAt_le_neg
      (f' := fun s ↦ inner ℝ (z s - z') (v s)) hδ.le
      (fun s hs ↦ (hW_deriv s ((hτ0 k).trans hs.1)).mono (fun r hr ↦ (hτ0 k).trans hr.1))
      (fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := (hτ0 k).trans hs.1
    have hclose := hφη (z s) (hzK s hs0) (by simpa [dist_eq_norm] using hk s hs)
    rw [Real.dist_eq] at hclose
    have hlt := (abs_lt.mp hclose).1
    have hneg_eq : inner ℝ (z s - z') (F (z s)) = -inner ℝ (z' - z s) (F (z s)) := by
      rw [← inner_neg_left, neg_sub]
    dsimp [φ, c] at hlt ⊢; linarith [hvar s hs0]
  have hW_cont : Continuous (fun y : E ↦ (1 / 2 : ℝ) * ‖y - z'‖ ^ 2) := by fun_prop
  have hdiff : Tendsto (fun k ↦ W (τ k + δ) - W (τ k)) atTop (𝓝 0) := by
    simpa only [W, Function.comp_def, sub_self] using
      ((hW_cont.continuousAt.tendsto).comp (hlim δ hδ.le)).sub
        ((hW_cont.continuousAt.tendsto).comp hlim0)
  have hle0 : (0 : ℝ) ≤ -c * δ := le_of_tendsto hdiff hev_drop
  nlinarith

end LaSalleZeroDissipation

/-! ### Hahn–Banach transversality and exponential-decay dissipation witnesses -/

section TransversalityWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Hahn–Banach unit-norm functional and constant vector fields on `[Nontrivial E]` witnessing
positive, negative, tangential, and off-section transversality cases at level $c$. -/
theorem exists_transversality_witnesses (c : ℝ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (vPos vNeg x x' : E), ‖ℓ‖ = 1 ∧
      IsPosTransverseTo ℓ.toLinearMap c (fun _ ↦ vPos) x ∧
      IsNegTransverseTo ℓ.toLinearMap c (fun _ ↦ vNeg) x ∧
      x ∈ poincareSection ℓ.toLinearMap c ∧ ℓ ((fun _ : E ↦ (0 : E)) x) = 0 ∧
      ¬ IsTransverseTo ℓ.toLinearMap c (fun _ ↦ 0) x ∧
      x' ∉ poincareSection ℓ.toLinearMap c ∧
      ¬ IsTransverseTo ℓ.toLinearMap c (fun _ ↦ vPos) x' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, hℓ_norm, hℓv⟩ := exists_dual_vector ℝ v (norm_pos_iff.mpr hv).ne'
  have hℓv_ne : ℓ v ≠ 0 := by rw [hℓv]; exact (norm_pos_iff.mpr hv).ne'
  let x : E := (c / ℓ v) • v
  let vPos : E := (ℓ v)⁻¹ • v
  have hx_eval : ℓ x = c := by simp [x, div_mul_cancel₀ c hℓv_ne]
  have hvPos_eval : ℓ vPos = 1 := by simp [vPos, inv_mul_cancel₀ hℓv_ne]
  have hx'_notMem : x + vPos ∉ poincareSection ℓ.toLinearMap c := by
    simp [mem_poincareSection_iff, hx_eval, hvPos_eval]
  refine ⟨ℓ, vPos, -vPos, x, x + vPos, hℓ_norm, ?_, ?_, hx_eval, map_zero ℓ, by simp,
    hx'_notMem, fun h ↦ hx'_notMem h.1⟩
  · simp [isPosTransverseTo_iff, hx_eval, hvPos_eval]
  · simp [isNegTransverseTo_iff, hx_eval, hvPos_eval]

/-- Positive transversality witness on any nontrivial real normed space $E$ at level $c$. -/
theorem exists_isPosTransverseTo (c : ℝ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (v x : E), IsPosTransverseTo ℓ.toLinearMap c (fun _ ↦ v) x := by
  obtain ⟨ℓ, vPos, _, x, _, _, hpos, _⟩ := exists_transversality_witnesses (E := E) c
  exact ⟨ℓ, vPos, x, hpos⟩

/-- Negative transversality witness on any nontrivial real normed space $E$ at level $c$. -/
theorem exists_isNegTransverseTo (c : ℝ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (v x : E), IsNegTransverseTo ℓ.toLinearMap c (fun _ ↦ v) x := by
  obtain ⟨ℓ, _, vNeg, x, _, _, _, hneg, _⟩ := exists_transversality_witnesses (E := E) c
  exact ⟨ℓ, vNeg, x, hneg⟩

/-- Tangential non-transversality witness ($x \in \Sigma_{\ell, c}$, $\ell(F(x)) = 0$). -/
theorem exists_mem_poincareSection_not_isTransverseTo (c : ℝ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (x : E), ℓ ≠ 0 ∧ x ∈ poincareSection ℓ.toLinearMap c ∧
      ℓ ((fun _ : E ↦ (0 : E)) x) = 0 ∧ ¬ IsTransverseTo ℓ.toLinearMap c (fun _ ↦ 0) x := by
  obtain ⟨ℓ, _, _, x, _, h1, _, _, hx, h0, hnot, _⟩ := exists_transversality_witnesses (E := E) c
  exact ⟨ℓ, x, fun hz ↦ by rw [hz, norm_zero] at h1; norm_num at h1, hx, h0, hnot⟩

/-- Off-section non-transversality witness ($x \notin \Sigma_{\ell, c}$) on `[Nontrivial E]`. -/
theorem exists_notMem_poincareSection_not_isTransverseTo (c : ℝ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (v x : E), ℓ ≠ 0 ∧ x ∉ poincareSection ℓ.toLinearMap c ∧
      ¬ IsTransverseTo ℓ.toLinearMap c (fun _ ↦ v) x := by
  obtain ⟨ℓ, vPos, _, _, x', h1, _, _, _, _, _, hx', hnot⟩ :=
    exists_transversality_witnesses (E := E) c
  exact ⟨ℓ, vPos, x', fun hz ↦ by rw [hz, norm_zero] at h1; norm_num at h1, hx', hnot⟩

end TransversalityWitnesses

section ExpDecayWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The line segment $\{r z_0 \mid r \in [0, 1]\}$ in a real normed space $E$ is compact. -/
theorem isCompact_smul_Icc (z₀ : E) : IsCompact ((fun r : ℝ ↦ r • z₀) '' Icc 0 1) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

/-- For $t \ge 0$, $e^{-t} z_0$ remains in the compact segment $\{r z_0 \mid r \in [0, 1]\}$. -/
theorem expDecay_mem_smul_Icc (z₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) • z₀ ∈ (fun r : ℝ ↦ r • z₀) '' Icc 0 1 :=
  ⟨Real.exp (-t), ⟨(Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩, rfl⟩

/-- Along shifts $\tau_k = k$, $z(t) = e^{-t} z_0$ has zero shifted limit on $[0, \infty)$. -/
theorem shiftedLimitCurve_expDecay_eq_zero (z₀ v₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    shiftedLimitCurve (fun s ↦ Real.exp (-s) • z₀) (fun k : ℕ ↦ (k : ℝ)) v₀ t = 0 := by
  have hneg : Tendsto (fun k : ℕ ↦ -((k : ℝ) + t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop t tendsto_natCast_atTop_atTop)
  have hsmul : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) + t)) • z₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_smul] using (Real.tendsto_exp_atBot.comp hneg).smul_const z₀
  exact shiftedLimitCurve_eq_of_tendsto_of_nonneg v₀ ht hsmul

/-- Derivative $-\|e^{-t} z_0\|^2$ of $s \mapsto \frac{1}{2}\|e^{-s} z_0\|^2$ at $t$. -/
theorem hasDerivAt_half_norm_sq_expDecay (z₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖Real.exp (-s) • z₀‖ ^ 2)
      (-‖Real.exp (-t) • z₀‖ ^ 2) t := by
  have hsq : ∀ s : ℝ, ‖Real.exp (-s) • z₀‖ ^ 2 = Real.exp ((-2 : ℝ) * s) * ‖z₀‖ ^ 2 := fun s ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-s)), mul_pow,
      ← Real.exp_natCast_mul]
    push_cast; ring_nf
  have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖Real.exp (-s) • z₀‖ ^ 2) =
      fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖z₀‖ ^ 2) * Real.exp ((-2 : ℝ) * s) := by
    ext s; rw [hsq s]; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have hmul := hlin.exp.const_mul ((1 / 2 : ℝ) * ‖z₀‖ ^ 2)
  have hval : ((1 / 2 : ℝ) * ‖z₀‖ ^ 2) * (Real.exp ((-2 : ℝ) * t) * (-2)) =
      -‖Real.exp (-t) • z₀‖ ^ 2 := by rw [hsq t]; ring
  rwa [← hfn, hval] at hmul

/-- Exponential-decay witness ($z_0 \neq 0$): $z(t) = e^{-t} z_0$ in compact $\{r z_0 \mid r \in
[0, 1]\}$ has zero integer-shift limit on $[0, \infty)$ and strict dissipation $-\|z(t)\|^2 < 0$. -/
theorem expDecay_poincare_lasalle_witness {z₀ : E} (hz₀ : z₀ ≠ 0) (v₀ : E) :
    IsCompact ((fun r : ℝ ↦ r • z₀) '' Icc 0 1) ∧ Real.exp (-0 : ℝ) • z₀ ≠ 0 ∧
      (∀ t ≥ 0, Real.exp (-t) • z₀ ∈ (fun r : ℝ ↦ r • z₀) '' Icc 0 1) ∧
      (∀ t ≥ 0, shiftedLimitCurve (fun s ↦ Real.exp (-s) • z₀) (fun k : ℕ ↦ (k : ℝ)) v₀ t = 0) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖Real.exp (-s) • z₀‖ ^ 2)
        (-‖Real.exp (-t) • z₀‖ ^ 2) t ∧ -‖Real.exp (-t) • z₀‖ ^ 2 < 0) := by
  refine ⟨isCompact_smul_Icc z₀, by simpa using hz₀, fun t ht ↦ expDecay_mem_smul_Icc z₀ ht,
    fun t ht ↦ shiftedLimitCurve_expDecay_eq_zero z₀ v₀ ht,
    fun t ↦ ⟨hasDerivAt_half_norm_sq_expDecay z₀ t, ?_⟩⟩
  have hpos : 0 < ‖Real.exp (-t) • z₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))]
    exact mul_pos (Real.exp_pos (-t)) (norm_pos_iff.mpr hz₀)
  nlinarith

end ExpDecayWitness

end Dynamics
