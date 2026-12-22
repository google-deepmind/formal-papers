module

public import PaperLib.Topology.FixedPoint.CClassFunction
public import PaperLib.Topology.FixedPoint.WeakContraction
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Altering Distance Gauges, Ansari Control Functions, and Extended $C$-Class Families

This module develops the Khan–Swaleh–Sessa class $\Phi$ of altering distance functions
(`IsAlteringDistanceFun`), Ansari's class $\Phi_u$ of ultra-altering control functions
(`IsAnsariControlFun`), monotone $(\psi, \varphi, F)$-triples (`IsMonotoneCClassTriple`),
Ansari's extended catalog of two-variable $C$-class functions on $[0, \infty)^2$ complementing
`PaperLib.Topology.FixedPoint.CClassFunction`, sharp parameter and continuity classifications
together with counterexamples for unparenthesized logarithmic and discontinuous upper
semicontinuous gauges, and Ansari's piecewise square-root/quadratic benchmark triples.

## Main declarations

- `IsAlteringDistanceFun`, `isAlteringDistanceFun_def`, `isAlteringDistanceFun_iff`,
  `IsAlteringDistanceFun.le_of_le_cClass`, `IsAlteringDistanceFun.eq_zero_of_le_cClass_self`,
  `IsAlteringDistanceFun.tendsto_zero_iff`: Khan–Swaleh–Sessa altering distance functions on
  $[0, \infty)$, nondecreasing-contraction reflection under $(\psi, \varphi, F)$-inequalities,
  and filter-limit zero reflection.
- `IsAnsariControlFun`, `isAnsariControlFun_def`, `isAnsariControlFun_iff`,
  `IsWeakContractionFun.isAlteringDistanceFun`, `IsChoudhuryGauge.isAlteringDistanceFun`,
  `IsAlteringDistanceFun.isAnsariControlFun`, `isAlteringDistanceFun_div_one_add`,
  `not_isWeakContractionFun_div_one_add`, `isAnsariControlFun_const_one`,
  `not_isAlteringDistanceFun_const_one`: Ansari control functions $\Phi_u$ and the strict
  inclusions $\Psi \subsetneq \Phi \subsetneq \Phi_u$, together with linear and power gauges.
- `IsMonotoneCClassTriple`, `isMonotoneCClassTriple_def`, `isMonotoneCClassTriple_iff`:
  monotonicity of $x \mapsto F(\psi(x), \varphi(x))$ on $[0, \infty)$ for $(\psi, \varphi, F)$
  contraction triples.
- `isCClassFunction_add_rpow_inv_one_add_rpow_sub`, `isCClassFunction_mul_logb_add`,
  `isCClassFunction_sub_one_add_div_two_add_mul`, `isCClassFunction_sub_div_const_add_iff`,
  `isCClassFunction_sub_two_add_div_one_add_mul`, `isCClassFunction_mul_of_lt_one`,
  `isCClassFunction_sub_left_of_zero_iff`, `isCClassFunction_mul_of_lt_one_pos`,
  `isCClassFunction_log_one_add_pow_rpow_inv_iff`, `isCClassFunction_div_one_add_left_rpow_iff`:
  Ansari's extended $C$-class catalog with pointed refinements and boundary counterexamples.
- `not_isCClassFunction_log_one_add_rpow_div_two`,
  `isCClassFunction_log_one_add_rpow_div_two_inside_iff`,
  `isCClassFunction_const_right_iff_continuousOn`, `uscSpikeGauge`,
  `upperSemicontinuous_uscSpikeGauge`, `not_isCClassFunction_uscSpikeGauge`: refutation of the
  unparenthesized half-logarithm $\frac{1}{2}\log(1 + a^s)$, sharp $a \in (0, e]$ classification
  of $\log\bigl(\frac{1 + a^s}{2}\bigr)$, and upper semicontinuous non-$C$-class counterexample.
- `ansariSqrtSqGauge`, `isAlteringDistanceFun_ansariSqrtSqGauge`,
  `isMonotoneCClassTriple_ansariSqrtSqGauge_sqrt`,
  `not_isMonotoneCClassTriple_ansariSqrtSqGauge_sq`,
  `not_isMonotoneCClassTriple_ansariSqrtSqGauge_half_sq`,
  `half_sq_le_ansariSqrtSqGauge`: Ansari's piecewise gauge $\psi(x) = \sqrt{x}$ on $[0, 1]$ and
  $x^2$ on $(1, \infty)$, establishing monotonicity for $\varphi(x) = \sqrt{x}$ and refuting
  monotonicity for both $\varphi(x) = x^2$ and the strictly dominated $\varphi(x) = x^2 / 2$.

## References

* Mohamed Rossafi, Abdelkarim Kari, Arsalan Hojjat Ansari, *C-class functions and fixed points
  for weakly contractive mappings in rectangular b-metric spaces*, arXiv:2305.11925 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section AlteringAndAnsariControls

open Set Filter
open scoped Topology

/-- A real function $\psi : \mathbb{R} \to \mathbb{R}$ is a *Khan–Swaleh–Sessa altering distance
function* (class $\Phi$) if it maps $[0, \infty)$ into $[0, \infty)$, is continuous and
nondecreasing on $[0, \infty)$, and vanishes on $[0, \infty)$ exclusively at $0$. -/
@[expose] def IsAlteringDistanceFun (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
    ∀ t ≥ 0, ψ t = 0 ↔ t = 0

/-- Unfolding identity for `IsAlteringDistanceFun ψ`. -/
lemma isAlteringDistanceFun_def (ψ : ℝ → ℝ) :
    IsAlteringDistanceFun ψ =
      (MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        ∀ t ≥ 0, ψ t = 0 ↔ t = 0) :=
  rfl

/-- Unfolding characterization of `IsAlteringDistanceFun ψ`. -/
lemma isAlteringDistanceFun_iff {ψ : ℝ → ℝ} :
    IsAlteringDistanceFun ψ ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        ∀ t ≥ 0, ψ t = 0 ↔ t = 0 :=
  Iff.rfl

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ is an *Ansari control function*
(class $\Phi_u$) if it maps $[0, \infty)$ into $[0, \infty)$, is continuous on $[0, \infty)$,
and satisfies $\varphi(t) > 0$ for every $t > 0$. -/
@[expose] def IsAnsariControlFun (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, 0 < φ t

/-- Unfolding identity for `IsAnsariControlFun φ`. -/
lemma isAnsariControlFun_def (φ : ℝ → ℝ) :
    IsAnsariControlFun φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, 0 < φ t) :=
  rfl

/-- Unfolding characterization of `IsAnsariControlFun φ`. -/
lemma isAnsariControlFun_iff {φ : ℝ → ℝ} :
    IsAnsariControlFun φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, 0 < φ t :=
  Iff.rfl

namespace IsAnsariControlFun

variable {φ : ℝ → ℝ}

/-- Every Ansari control function maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo (hφ : IsAnsariControlFun φ) : MapsTo φ (Ici 0) (Ici 0) :=
  hφ.1

/-- Every Ansari control function is continuous on $[0, \infty)$. -/
theorem continuousOn (hφ : IsAnsariControlFun φ) : ContinuousOn φ (Ici 0) :=
  hφ.2.1

/-- Every Ansari control function takes nonnegative values on $[0, \infty)$. -/
theorem map_nonneg (hφ : IsAnsariControlFun φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t :=
  hφ.mapsTo ht

/-- Every Ansari control function satisfies $\varphi(0) \ge 0$. -/
theorem map_zero_nonneg (hφ : IsAnsariControlFun φ) : 0 ≤ φ 0 :=
  hφ.map_nonneg le_rfl

/-- Every Ansari control function is strictly positive on $(0, \infty)$. -/
theorem map_pos (hφ : IsAnsariControlFun φ) {t : ℝ} (ht : 0 < t) : 0 < φ t :=
  hφ.2.2 t ht

/-- Zero reflection on $[0, \infty)$: if $\varphi \in \Phi_u$, $t \ge 0$, and $\varphi(t) = 0$,
then $t = 0$. -/
theorem eq_zero_of_map_eq_zero (hφ : IsAnsariControlFun φ) {t : ℝ} (ht : 0 ≤ t)
    (h0 : φ t = 0) : t = 0 :=
  ht.eq_or_lt.elim Eq.symm fun hpos ↦ absurd h0 (hφ.map_pos hpos).ne'

/-- Congruence of `IsAnsariControlFun` under pointwise agreement on $[0, \infty)$. -/
theorem congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsAnsariControlFun φ₁) (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsAnsariControlFun φ₂ :=
  ⟨hφ.mapsTo.congr heq, hφ.continuousOn.congr heq.symm,
    fun _ ht ↦ (heq ht.le) ▸ hφ.map_pos ht⟩

/-- Positive scalar multiples of Ansari control functions belong to $\Phi_u$. -/
theorem const_mul (hφ : IsAnsariControlFun φ) {c : ℝ} (hc : 0 < c) :
    IsAnsariControlFun (fun t ↦ c * φ t) :=
  ⟨fun _ ht ↦ mul_nonneg hc.le (hφ.map_nonneg ht),
    continuousOn_const.mul hφ.continuousOn, fun _ ht ↦ mul_pos hc (hφ.map_pos ht)⟩

/-- Pointwise sums of Ansari control functions belong to $\Phi_u$. -/
theorem add {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsAnsariControlFun φ₁) (hφ₂ : IsAnsariControlFun φ₂) :
    IsAnsariControlFun (fun t ↦ φ₁ t + φ₂ t) :=
  ⟨fun _ ht ↦ add_nonneg (hφ₁.map_nonneg ht) (hφ₂.map_nonneg ht),
    hφ₁.continuousOn.add hφ₂.continuousOn,
    fun _ ht ↦ add_pos (hφ₁.map_pos ht) (hφ₂.map_pos ht)⟩

/-- Right-subtractive $C$-class bridge: for any $\varphi \in \Phi_u$,
$(s, t) \mapsto s - \varphi(t)$ is a $C$-class function. -/
theorem isCClassFunction_sub (hφ : IsAnsariControlFun φ) :
    IsCClassFunction (fun s t ↦ s - φ t) :=
  isCClassFunction_sub_of_zero_iff hφ.continuousOn (fun _ ht ↦ hφ.map_nonneg ht)
    fun _ ht ↦ hφ.eq_zero_of_map_eq_zero ht

end IsAnsariControlFun

/-- Two functions agreeing on $[0, \infty)$ satisfy `IsAnsariControlFun` simultaneously. -/
theorem isAnsariControlFun_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsAnsariControlFun φ₁ ↔ IsAnsariControlFun φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Right-argument composition of a $C$-class function with an Ansari control function yields a
$C$-class function. -/
theorem IsCClassFunction.comp_isAnsariControlFun_right {f : ℝ → ℝ → ℝ} (hf : IsCClassFunction f)
    {φ : ℝ → ℝ} (hφ : IsAnsariControlFun φ) :
    IsCClassFunction (fun s t ↦ f s (φ t)) :=
  hf.comp_right_of_zero_iff hφ.continuousOn (fun _ ht ↦ hφ.map_nonneg ht)
    fun _ ht ↦ hφ.eq_zero_of_map_eq_zero ht

namespace IsAlteringDistanceFun

variable {ψ : ℝ → ℝ}

/-- Every altering distance function maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo (hψ : IsAlteringDistanceFun ψ) : MapsTo ψ (Ici 0) (Ici 0) :=
  hψ.1

/-- Every altering distance function is continuous on $[0, \infty)$. -/
theorem continuousOn (hψ : IsAlteringDistanceFun ψ) : ContinuousOn ψ (Ici 0) :=
  hψ.2.1

/-- Every altering distance function is nondecreasing on $[0, \infty)$. -/
theorem monotoneOn (hψ : IsAlteringDistanceFun ψ) : MonotoneOn ψ (Ici 0) :=
  hψ.2.2.1

/-- On $[0, \infty)$, an altering distance function vanishes if and only if its argument is $0$. -/
theorem map_eq_zero_iff (hψ : IsAlteringDistanceFun ψ) {t : ℝ} (ht : 0 ≤ t) :
    ψ t = 0 ↔ t = 0 :=
  hψ.2.2.2 t ht

/-- Every altering distance function vanishes at $0$. -/
theorem map_zero (hψ : IsAlteringDistanceFun ψ) : ψ 0 = 0 :=
  (hψ.map_eq_zero_iff le_rfl).mpr rfl

/-- Every altering distance function takes nonnegative values on $[0, \infty)$. -/
theorem map_nonneg (hψ : IsAlteringDistanceFun ψ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t :=
  hψ.mapsTo ht

/-- Every altering distance function is strictly positive on $(0, \infty)$. -/
theorem map_pos (hψ : IsAlteringDistanceFun ψ) {t : ℝ} (ht : 0 < t) : 0 < ψ t :=
  lt_of_le_of_ne (hψ.map_nonneg ht.le) fun h0 ↦
    ht.ne' ((hψ.map_eq_zero_iff ht.le).mp h0.symm)

/-- On $[0, \infty)$, $\psi(t) > 0$ holds if and only if $t > 0$. -/
theorem map_pos_iff (hψ : IsAlteringDistanceFun ψ) {t : ℝ} (ht : 0 ≤ t) :
    0 < ψ t ↔ 0 < t :=
  ⟨fun h ↦ lt_of_le_of_ne ht fun h0 ↦ h.ne' (h0 ▸ hψ.map_zero), hψ.map_pos⟩

/-- Congruence of `IsAlteringDistanceFun` under pointwise agreement on $[0, \infty)$. -/
theorem congr {ψ₁ ψ₂ : ℝ → ℝ} (hψ : IsAlteringDistanceFun ψ₁) (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsAlteringDistanceFun ψ₂ :=
  ⟨hψ.mapsTo.congr heq, hψ.continuousOn.congr heq.symm, hψ.monotoneOn.congr heq,
    fun _ ht ↦ by rw [← heq ht]; exact hψ.map_eq_zero_iff ht⟩

/-- Inclusion $\Phi \subseteq \Phi_u$: every altering distance function is an Ansari control
function. -/
theorem isAnsariControlFun (hψ : IsAlteringDistanceFun ψ) : IsAnsariControlFun ψ :=
  ⟨hψ.mapsTo, hψ.continuousOn, fun _ ht ↦ hψ.map_pos ht⟩

/-- Positive scalar multiples of altering distance functions belong to $\Phi$. -/
theorem const_mul (hψ : IsAlteringDistanceFun ψ) {c : ℝ} (hc : 0 < c) :
    IsAlteringDistanceFun (fun t ↦ c * ψ t) :=
  ⟨fun _ ht ↦ mul_nonneg hc.le (hψ.map_nonneg ht),
    continuousOn_const.mul hψ.continuousOn,
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hψ.monotoneOn hx hy hxy) hc.le,
    fun _ ht ↦ (mul_eq_zero_iff_left hc.ne').trans (hψ.map_eq_zero_iff ht)⟩

/-- Pointwise sums of altering distance functions belong to $\Phi$. -/
theorem add {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : IsAlteringDistanceFun ψ₁)
    (hψ₂ : IsAlteringDistanceFun ψ₂) :
    IsAlteringDistanceFun (fun t ↦ ψ₁ t + ψ₂ t) := by
  refine ⟨fun _ ht ↦ add_nonneg (hψ₁.map_nonneg ht) (hψ₂.map_nonneg ht),
    hψ₁.continuousOn.add hψ₂.continuousOn, hψ₁.monotoneOn.add hψ₂.monotoneOn,
    fun t ht ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0, hψ₁.map_zero, hψ₂.map_zero]⟩⟩
  have h1 : 0 ≤ ψ₁ t := hψ₁.map_nonneg ht
  have h2 : 0 ≤ ψ₂ t := hψ₂.map_nonneg ht
  exact (hψ₁.map_eq_zero_iff ht).mp (by linarith)

/-- Composition of two altering distance functions belongs to $\Phi$. -/
theorem comp {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : IsAlteringDistanceFun ψ₁)
    (hψ₂ : IsAlteringDistanceFun ψ₂) :
    IsAlteringDistanceFun (ψ₁ ∘ ψ₂) :=
  ⟨hψ₁.mapsTo.comp hψ₂.mapsTo, hψ₁.continuousOn.comp hψ₂.continuousOn hψ₂.mapsTo,
    hψ₁.monotoneOn.comp hψ₂.monotoneOn hψ₂.mapsTo, fun _ ht ↦
      (hψ₁.map_eq_zero_iff (hψ₂.map_nonneg ht)).trans (hψ₂.map_eq_zero_iff ht)⟩

/-- Filter-limit zero reflection for altering distance functions: if $u \ge 0$ eventually along a
filter $l$, then $\psi(u) \to 0$ holds if and only if $u \to 0$. -/
theorem tendsto_zero_iff {α : Type*} {l : Filter α} (hψ : IsAlteringDistanceFun ψ) {u : α → ℝ}
    (hu : ∀ᶠ n in l, 0 ≤ u n) :
    Tendsto (fun n ↦ ψ (u n)) l (𝓝 0) ↔ Tendsto u l (𝓝 0) := by
  constructor
  · intro hψu
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [hu] with n hn using ha.trans_le hn
    · filter_upwards [hu, (tendsto_order.mp hψu).2 (ψ b) (hψ.map_pos hb)] with n hn hlt
      by_contra! hbu
      exact not_le_of_gt hlt (hψ.monotoneOn hb.le hn hbu)
  · intro hu0
    have hcont := (hψ.continuousOn 0 le_rfl).tendsto
    rw [hψ.map_zero] at hcont
    exact hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0 hu)

/-- Nondecreasing-contraction reflection: if $\psi \in \Phi$, $\varphi \in \Phi_u$,
$F \in \mathcal{C}$, $a, b \ge 0$, and $\psi(a) \le F(\psi(b), \varphi(b))$, then $a \le b$. -/
theorem le_of_le_cClass {φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hψ : IsAlteringDistanceFun ψ) (hφ : IsAnsariControlFun φ) (hF : IsCClassFunction F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ψ a ≤ F (ψ b) (φ b)) : a ≤ b := by
  by_contra! hlt
  have ha_pos : 0 < a := hb.trans_lt hlt
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hψa_le : ψ a ≤ 0 := by
      calc
        ψ a ≤ F (ψ 0) (φ 0) := hle
        _ = F 0 (φ 0) := by rw [hψ.map_zero]
        _ ≤ 0 := hF.map_zero_left_le hφ.map_zero_nonneg
    exact not_lt_of_ge hψa_le (hψ.map_pos ha_pos)
  · have hψ_mono : ψ b ≤ ψ a := hψ.monotoneOn hb ha hlt.le
    have hlt_F : F (ψ b) (φ b) < ψ b := hF.lt_left (hψ.map_pos hb_pos) (hφ.map_pos hb_pos)
    linarith

/-- Self-contraction zero elimination: if $\psi \in \Phi$, $\varphi \in \Phi_u$,
$F \in \mathcal{C}$, $a \ge 0$, and $\psi(a) \le F(\psi(a), \varphi(a))$, then $a = 0$. -/
theorem eq_zero_of_le_cClass_self {φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hψ : IsAlteringDistanceFun ψ) (hφ : IsAnsariControlFun φ) (hF : IsCClassFunction F)
    {a : ℝ} (ha : 0 ≤ a) (hle : ψ a ≤ F (ψ a) (φ a)) : a = 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rfl
  · exact absurd (hle.trans_lt (hF.lt_left (hψ.map_pos ha_pos) (hφ.map_pos ha_pos))) (lt_irrefl _)

/-- Right-subtractive pointed $C$-class bridge: for any $\psi \in \Phi$,
$(s, t) \mapsto s - \psi(t)$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_sub (hψ : IsAlteringDistanceFun ψ) :
    IsPointedCClassFunction (fun s t ↦ s - ψ t) :=
  isPointedCClassFunction_sub_of_zero_iff hψ.continuousOn (fun _ ht ↦ hψ.map_nonneg ht)
    fun _ ht ↦ hψ.map_eq_zero_iff ht

end IsAlteringDistanceFun

/-- Two functions agreeing on $[0, \infty)$ satisfy `IsAlteringDistanceFun` simultaneously. -/
theorem isAlteringDistanceFun_congr {ψ₁ ψ₂ : ℝ → ℝ} (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsAlteringDistanceFun ψ₁ ↔ IsAlteringDistanceFun ψ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Right-argument composition of a $C$-class function with an altering distance function yields
a $C$-class function. -/
theorem IsCClassFunction.comp_isAlteringDistanceFun_right {f : ℝ → ℝ → ℝ}
    (hf : IsCClassFunction f) {ψ : ℝ → ℝ} (hψ : IsAlteringDistanceFun ψ) :
    IsCClassFunction (fun s t ↦ f s (ψ t)) :=
  IsCClassFunction.comp_isAnsariControlFun_right hf hψ.isAnsariControlFun

/-- Inclusion $\Psi \subseteq \Phi$: every Rhoades weak-contraction control function is a
Khan–Swaleh–Sessa altering distance function. -/
theorem IsWeakContractionFun.isAlteringDistanceFun {ψ : ℝ → ℝ}
    (hψ : IsWeakContractionFun ψ) : IsAlteringDistanceFun ψ :=
  ⟨hψ.mapsTo, hψ.continuousOn, hψ.monotoneOn, fun _ ht ↦ hψ.map_eq_zero_iff ht⟩

/-- Every Choudhury homogeneous sub-additive gauge is a Khan–Swaleh–Sessa altering distance
function. -/
theorem IsChoudhuryGauge.isAlteringDistanceFun {s : ℝ} {F : ℝ → ℝ}
    (hF : IsChoudhuryGauge s F) : IsAlteringDistanceFun F :=
  ⟨hF.mapsTo, hF.continuousOn, hF.monotoneOn, fun _ ht ↦ hF.map_eq_zero_iff ht⟩

/-- The bounded rational gauge $t \mapsto t / (1 + t)$ is an altering distance function in
$\Phi$. -/
theorem isAlteringDistanceFun_div_one_add :
    IsAlteringDistanceFun (fun t : ℝ ↦ t / (1 + t)) := by
  refine ⟨fun t (ht : 0 ≤ t) ↦ div_nonneg ht (by linarith), ?_, ?_, fun t ht ↦ ?_⟩
  · exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun t (ht : 0 ≤ t) ↦ by linarith
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · exact div_eq_zero_iff.trans (or_iff_left (by linarith))

/-- The bounded rational gauge $t \mapsto t / (1 + t)$ does not belong to $\Psi$ because it is
bounded above by $1$ on $[0, \infty)$ and therefore fails to diverge to $\infty$. -/
theorem not_isWeakContractionFun_div_one_add :
    ¬ IsWeakContractionFun (fun t : ℝ ↦ t / (1 + t)) := by
  intro h
  obtain ⟨b, hb⟩ := eventually_atTop.mp (h.tendsto_atTop (Ici_mem_atTop (2 : ℝ)))
  let t : ℝ := max b 0
  have ht0 : 0 ≤ t := le_max_right b 0
  have hge : 2 ≤ t / (1 + t) := hb t (le_max_left b 0)
  have hle : t / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

/-- Strict inclusion $\Psi \subsetneq \Phi$: there exists an altering distance function outside
$\Psi$. -/
theorem exists_isAlteringDistanceFun_and_not_isWeakContractionFun :
    ∃ ψ : ℝ → ℝ, IsAlteringDistanceFun ψ ∧ ¬ IsWeakContractionFun ψ :=
  ⟨fun t ↦ t / (1 + t), isAlteringDistanceFun_div_one_add, not_isWeakContractionFun_div_one_add⟩

/-- Any strictly positive constant function $t \mapsto c$ ($c > 0$) belongs to $\Phi_u$. -/
theorem isAnsariControlFun_const_pos {c : ℝ} (hc : 0 < c) :
    IsAnsariControlFun (fun _ : ℝ ↦ c) :=
  ⟨fun _ _ ↦ hc.le, continuousOn_const, fun _ _ ↦ hc⟩

/-- The constant function $t \mapsto 1$ belongs to Ansari's class $\Phi_u$. -/
theorem isAnsariControlFun_const_one : IsAnsariControlFun (fun _ : ℝ ↦ (1 : ℝ)) :=
  isAnsariControlFun_const_pos zero_lt_one

/-- No nonzero constant function belongs to $\Phi$, since $\psi(0) = 0$ fails. -/
theorem not_isAlteringDistanceFun_const_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ IsAlteringDistanceFun (fun _ : ℝ ↦ c) :=
  fun h ↦ hc h.map_zero

/-- The constant function $t \mapsto 1$ does not belong to $\Phi$. -/
theorem not_isAlteringDistanceFun_const_one :
    ¬ IsAlteringDistanceFun (fun _ : ℝ ↦ (1 : ℝ)) :=
  not_isAlteringDistanceFun_const_ne_zero one_ne_zero

/-- Strict inclusion $\Phi \subsetneq \Phi_u$: there exists an Ansari control function outside
$\Phi$. -/
theorem exists_isAnsariControlFun_and_not_isAlteringDistanceFun :
    ∃ φ : ℝ → ℝ, IsAnsariControlFun φ ∧ ¬ IsAlteringDistanceFun φ :=
  ⟨fun _ ↦ 1, isAnsariControlFun_const_one, not_isAlteringDistanceFun_const_one⟩

/-- The constant zero function does not belong to $\Phi_u$. -/
theorem not_isAnsariControlFun_const_zero :
    ¬ IsAnsariControlFun (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.map_pos zero_lt_one)

/-- For any $c > 0$, the linear scaling gauge $t \mapsto c t$ is an altering distance function. -/
theorem isAlteringDistanceFun_const_mul {c : ℝ} (hc : 0 < c) :
    IsAlteringDistanceFun (fun t : ℝ ↦ c * t) :=
  IsWeakContractionFun.isAlteringDistanceFun (isWeakContractionFun_const_mul hc)

/-- The doubling gauge $t \mapsto 2 t$ is an altering distance function. -/
theorem isAlteringDistanceFun_two_mul : IsAlteringDistanceFun (fun t : ℝ ↦ 2 * t) :=
  isAlteringDistanceFun_const_mul zero_lt_two

/-- The identity map $t \mapsto t$ is an altering distance function. -/
theorem isAlteringDistanceFun_id : IsAlteringDistanceFun (fun t : ℝ ↦ t) :=
  (isAlteringDistanceFun_const_mul zero_lt_one).congr fun t _ ↦ one_mul t

/-- For every $p > 0$, the real power gauge $t \mapsto t^p$ is an altering distance function. -/
theorem isAlteringDistanceFun_rpow {p : ℝ} (hp : 0 < p) :
    IsAlteringDistanceFun (fun t : ℝ ↦ t ^ p) :=
  ⟨fun _ ht ↦ Real.rpow_nonneg ht p,
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le,
    fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hp.le,
    fun _ ht ↦ Real.rpow_eq_zero ht hp.ne'⟩

/-- For $p \le 0$, the power map $t \mapsto t^p$ is not an altering distance function on
$[0, \infty)$. -/
theorem not_isAlteringDistanceFun_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ¬ IsAlteringDistanceFun (fun t : ℝ ↦ t ^ p) := by
  intro h
  rcases eq_or_lt_of_le hp with rfl | hp_neg
  · have h0 := h.map_zero
    simp at h0
  · have hmono : (1 : ℝ) ^ p ≤ (2 : ℝ) ^ p :=
      h.monotoneOn zero_le_one (by norm_num) one_le_two
    have hlt : (2 : ℝ) ^ p < (1 : ℝ) ^ p := by
      rw [Real.one_rpow]
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hp_neg
    linarith

/-- Exact parameter classification of power altering distance functions: $t \mapsto t^p$ belongs
to $\Phi$ if and only if $0 < p$. -/
theorem isAlteringDistanceFun_rpow_iff {p : ℝ} :
    IsAlteringDistanceFun (fun t : ℝ ↦ t ^ p) ↔ 0 < p :=
  ⟨fun h ↦ lt_of_not_ge fun hp ↦ not_isAlteringDistanceFun_rpow_of_nonpos hp h,
    isAlteringDistanceFun_rpow⟩

/-- The quadratic gauge $t \mapsto t^2$ is an altering distance function. -/
theorem isAlteringDistanceFun_sq : IsAlteringDistanceFun (fun t : ℝ ↦ t ^ 2) :=
  (isAlteringDistanceFun_rpow zero_lt_two).congr fun t _ ↦ Real.rpow_two t

/-- The square-root gauge `Real.sqrt` is an altering distance function. -/
theorem isAlteringDistanceFun_sqrt : IsAlteringDistanceFun Real.sqrt :=
  (isAlteringDistanceFun_rpow (by norm_num : (0 : ℝ) < 1 / 2)).congr
    fun t _ ↦ (Real.sqrt_eq_rpow t).symm

/-- There exists an altering distance function in $\Phi$. -/
theorem exists_isAlteringDistanceFun : ∃ ψ : ℝ → ℝ, IsAlteringDistanceFun ψ :=
  ⟨Real.sqrt, isAlteringDistanceFun_sqrt⟩

/-- There exists a real function outside $\Phi$. -/
theorem exists_not_isAlteringDistanceFun : ∃ ψ : ℝ → ℝ, ¬ IsAlteringDistanceFun ψ :=
  ⟨fun _ ↦ 1, not_isAlteringDistanceFun_const_one⟩

/-- There exists an Ansari control function in $\Phi_u$. -/
theorem exists_isAnsariControlFun : ∃ φ : ℝ → ℝ, IsAnsariControlFun φ :=
  ⟨fun _ ↦ 1, isAnsariControlFun_const_one⟩

/-- There exists a real function outside $\Phi_u$. -/
theorem exists_not_isAnsariControlFun : ∃ φ : ℝ → ℝ, ¬ IsAnsariControlFun φ :=
  ⟨fun _ ↦ 0, not_isAnsariControlFun_const_zero⟩

/-- A triple $(\psi, \varphi, F)$ is a *monotone $C$-class triple* on $[0, \infty)$ if the
composite one-variable control $x \mapsto F(\psi(x), \varphi(x))$ is nondecreasing on
$[0, \infty)$. -/
@[expose] def IsMonotoneCClassTriple (ψ φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → x ≤ y → F (ψ x) (φ x) ≤ F (ψ y) (φ y)

/-- Unfolding identity for `IsMonotoneCClassTriple ψ φ F`. -/
lemma isMonotoneCClassTriple_def (ψ φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    IsMonotoneCClassTriple ψ φ F =
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → x ≤ y → F (ψ x) (φ x) ≤ F (ψ y) (φ y) :=
  rfl

/-- Unfolding characterization of `IsMonotoneCClassTriple ψ φ F`. -/
lemma isMonotoneCClassTriple_iff {ψ φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} :
    IsMonotoneCClassTriple ψ φ F ↔
      ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → x ≤ y → F (ψ x) (φ x) ≤ F (ψ y) (φ y) :=
  Iff.rfl

/-- Equivalence between `IsMonotoneCClassTriple ψ φ F` and `MonotoneOn` of
$x \mapsto F(\psi(x), \varphi(x))$ on $[0, \infty)$. -/
theorem isMonotoneCClassTriple_iff_monotoneOn {ψ φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} :
    IsMonotoneCClassTriple ψ φ F ↔ MonotoneOn (fun x ↦ F (ψ x) (φ x)) (Ici 0) :=
  ⟨fun h _ hx _ hy hxy ↦ h hx hy hxy, fun h _ _ hx hy hxy ↦ h hx hy hxy⟩

/-- Monotonicity evaluation for `IsMonotoneCClassTriple` requiring only $0 \le x$ and $x \le y$. -/
theorem IsMonotoneCClassTriple.apply_le_apply {ψ φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (h : IsMonotoneCClassTriple ψ φ F) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    F (ψ x) (φ x) ≤ F (ψ y) (φ y) :=
  h hx (hx.trans hxy) hxy

end AlteringAndAnsariControls

section ExtendedCClassCatalog

open Set Filter
open scoped Topology

/-- Shifted variable-exponent equality elimination: for $l > 1$, $r > 0$, and $s, t \ge 0$, if
$(s + l)^{1 / (1 + t)^r} - l = s$, then $t = 0$. -/
theorem add_rpow_inv_one_add_rpow_sub_eq_left_imp_right_eq_zero {l r s t : ℝ}
    (hl : 1 < l) (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (heq : (s + l) ^ (1 / (1 + t) ^ r) - l = s) : t = 0 := by
  by_contra ht_ne
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
  have hbase : 1 < s + l := by linarith
  have hpow : 1 < (1 + t) ^ r := Real.one_lt_rpow (by linarith) hr
  have hexp_lt : 1 / (1 + t) ^ r < 1 := (div_lt_one (zero_lt_one.trans hpow)).mpr hpow
  have hrpow_lt : (s + l) ^ (1 / (1 + t) ^ r) < s + l :=
    (Real.rpow_lt_rpow_of_exponent_lt hbase hexp_lt).trans_eq (Real.rpow_one (s + l))
  linarith

/-- Shifted variable-exponent family: for every $l > 1$ and $r > 0$,
$(s, t) \mapsto (s + l)^{1 / (1 + t)^r} - l$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_add_rpow_inv_one_add_rpow_sub {l r : ℝ} (hl : 1 < l) (hr : 0 < r) :
    IsCClassFunction (fun s t : ℝ ↦ (s + l) ^ (1 / (1 + t) ^ r) - l) := by
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.2) ^ r) (Ici 0 ×ˢ Ici 0) :=
    (continuousOn_const.add continuousOn_snd).rpow continuousOn_const fun _ _ ↦ Or.inr hr
  have hexp : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (1 + p.2) ^ r) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_const.div hden fun p hp ↦
      (Real.rpow_pos_of_pos (by have hp2 : 0 ≤ p.2 := hp.2; linarith) r).ne'
  have hcont : ContinuousOn
      (Function.uncurry fun s t : ℝ ↦ (s + l) ^ (1 / (1 + t) ^ r) - l) (Ici 0 ×ˢ Ici 0) :=
    ((continuousOn_fst.add continuousOn_const).rpow hexp fun p hp ↦
      Or.inl (by have hp1 : 0 ≤ p.1 := hp.1; change p.1 + l ≠ 0; linarith)).sub continuousOn_const
  refine ⟨hcont, fun s hs t ht ↦ ?_, fun s hs t ht heq ↦
    Or.inr (add_rpow_inv_one_add_rpow_sub_eq_left_imp_right_eq_zero hl hr hs ht heq)⟩
  have hpow : 1 ≤ (1 + t) ^ r := Real.one_le_rpow (by linarith) hr.le
  have hexp_le : 1 / (1 + t) ^ r ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le hpow)).mpr hpow
  have hrpow_le : (s + l) ^ (1 / (1 + t) ^ r) ≤ s + l :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le).trans_eq (Real.rpow_one (s + l))
  linarith

/-- For every $l > 1$ and $r > 0$, $(s, t) \mapsto (s + l)^{1 / (1 + t)^r} - l$ belongs to
$\mathcal{C}_0$. -/
theorem isPointedCClassFunction_add_rpow_inv_one_add_rpow_sub {l r : ℝ} (hl : 1 < l)
    (hr : 0 < r) :
    IsPointedCClassFunction (fun s t : ℝ ↦ (s + l) ^ (1 / (1 + t) ^ r) - l) :=
  ⟨isCClassFunction_add_rpow_inv_one_add_rpow_sub hl hr, by
    dsimp only
    rw [zero_add, add_zero, Real.one_rpow, div_one, Real.rpow_one, sub_self]⟩

/-- Variable-base logarithmic damping: for every $a > 1$,
$(s, t) \mapsto s \log_{t + a}(a)$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_mul_logb_add {a : ℝ} (ha : 1 < a) :
    IsCClassFunction (fun s t : ℝ ↦ s * Real.logb (t + a) a) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_den : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (p.2 + a)) (Ici 0 ×ˢ Ici 0) :=
    (continuousOn_snd.add continuousOn_const).log
      fun p hp ↦ by have hp2 : 0 ≤ p.2 := hp.2; change p.2 + a ≠ 0; linarith
  have hcont : ContinuousOn
      (Function.uncurry fun s t : ℝ ↦ s * Real.logb (t + a) a) (Ici 0 ×ˢ Ici 0) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * (Real.log a / Real.log (p.2 + a)))
        (Ici 0 ×ˢ Ici 0) :=
      continuousOn_fst.mul (continuousOn_const.div hlog_den fun p hp ↦
        (Real.log_pos (by have hp2 : 0 ≤ p.2 := hp.2; linarith)).ne')
    exact h1.congr fun _ _ ↦ rfl
  refine ⟨hcont, fun s hs t ht ↦ ?_, fun s hs t ht heq ↦ ?_⟩
  · have hlog_pos : 0 < Real.log (t + a) := Real.log_pos (by linarith)
    have hle1 : Real.logb (t + a) a ≤ 1 := by
      rw [Real.logb, div_le_one hlog_pos]
      exact Real.log_le_log ha0 (by linarith)
    exact mul_le_of_le_one_right hs hle1
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact Or.inl rfl
    · right
      by_contra ht_ne
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
      have hlog_pos : 0 < Real.log (t + a) := Real.log_pos (by linarith)
      have hlt1 : Real.logb (t + a) a < 1 := by
        rw [Real.logb, div_lt_one hlog_pos]
        exact Real.log_lt_log ha0 (by linarith)
      exact (mul_lt_of_lt_one_right hs_pos hlt1).ne heq

/-- For every $a > 1$, $(s, t) \mapsto s \log_{t + a}(a)$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_mul_logb_add {a : ℝ} (ha : 1 < a) :
    IsPointedCClassFunction (fun s t : ℝ ↦ s * Real.logb (t + a) a) :=
  ⟨isCClassFunction_mul_logb_add ha, zero_mul _⟩

/-- Rational subtractive product family:
$(s, t) \mapsto s - \frac{1 + s}{2 + s} \cdot \frac{t}{1 + t}$ is a $C$-class function on
$[0, \infty)^2$. -/
theorem isCClassFunction_sub_one_add_div_two_add_mul :
    IsCClassFunction (fun s t : ℝ ↦ s - (1 + s) / (2 + s) * (t / (1 + t))) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.1) / (2 + p.1)) (Ici 0 ×ˢ Ici 0) :=
    (continuousOn_const.add continuousOn_fst).div
      (continuousOn_const.add continuousOn_fst)
      fun p hp ↦ by have hp1 : 0 ≤ p.1 := hp.1; linarith
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 / (1 + p.2)) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_snd.div (continuousOn_const.add continuousOn_snd)
      fun p hp ↦ by have hp2 : 0 ≤ p.2 := hp.2; linarith
  refine ⟨continuousOn_fst.sub (h1.mul h2), fun s hs t ht ↦ ?_, fun s hs t ht heq ↦ ?_⟩
  · exact sub_le_self s (mul_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg ht (by linarith)))
  · have hfac_pos : 0 < (1 + s) / (2 + s) := div_pos (by linarith) (by linarith)
    have hprod_zero : (1 + s) / (2 + s) * (t / (1 + t)) = 0 := by linarith
    have ht_div : t / (1 + t) = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hfac_pos.ne'
    exact Or.inr ((div_eq_zero_iff.mp ht_div).resolve_right (by linarith))

/-- $(s, t) \mapsto s - \frac{1 + s}{2 + s} \cdot \frac{t}{1 + t}$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_sub_one_add_div_two_add_mul :
    IsPointedCClassFunction (fun s t : ℝ ↦ s - (1 + s) / (2 + s) * (t / (1 + t))) :=
  ⟨isCClassFunction_sub_one_add_div_two_add_mul, by norm_num⟩

/-- Rational subtractive family: for every $k > 0$, $(s, t) \mapsto s - \frac{t}{k + t}$ is a
$C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_sub_div_const_add {k : ℝ} (hk : 0 < k) :
    IsCClassFunction (fun s t : ℝ ↦ s - t / (k + t)) :=
  isCClassFunction_sub_of_zero_iff
    (continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun t (ht : 0 ≤ t) ↦ by linarith)
    (fun t ht ↦ div_nonneg ht (by linarith))
    fun _ ht h0 ↦ (div_eq_zero_iff.mp h0).resolve_right (by linarith)

/-- For every $k > 0$, $(s, t) \mapsto s - \frac{t}{k + t}$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_sub_div_const_add {k : ℝ} (hk : 0 < k) :
    IsPointedCClassFunction (fun s t : ℝ ↦ s - t / (k + t)) :=
  ⟨isCClassFunction_sub_div_const_add hk, by simp⟩

/-- At $k = 0$, the totalized rational difference $(s, t) \mapsto s - \frac{t}{0 + t}$ is not
continuous on $[0, \infty)^2$, because it takes value $0$ at $(0, 0)$ and $-1$ along
$(0, \frac{1}{n + 1})$. -/
theorem not_continuousOn_sub_div_zero_add :
    ¬ ContinuousOn (Function.uncurry fun s t : ℝ ↦ s - t / (0 + t)) (Ici 0 ×ˢ Ici 0) := by
  intro hcont
  let u : ℕ → ℝ × ℝ := fun n ↦ (0, 1 / ((n : ℝ) + 1))
  have hu_mem : ∀ n, u n ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
    fun n ↦ ⟨le_rfl, mem_Ici.mpr (by positivity)⟩
  have hu_tend : Tendsto u atTop (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_tend : Tendsto (fun n ↦ (Function.uncurry fun s t : ℝ ↦ s - t / (0 + t)) (u n))
      atTop (𝓝 ((Function.uncurry fun s t : ℝ ↦ s - t / (0 + t)) (0, 0))) :=
    (hcont (0, 0) ⟨le_rfl, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall hu_mem))
  have hval : (fun n : ℕ ↦ (Function.uncurry fun s t : ℝ ↦ s - t / (0 + t)) (u n)) =
      fun _ ↦ (-1 : ℝ) := by
    ext n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp only [Function.uncurry, u]
    rw [zero_add, div_self hpos.ne', zero_sub]
  have hlim0 : (Function.uncurry fun s t : ℝ ↦ s - t / (0 + t)) (0, 0) = 0 := by simp
  rw [hval, hlim0] at hf_tend
  have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hf_tend
  norm_num at heq

/-- At $k = 0$, $(s, t) \mapsto s - \frac{t}{0 + t}$ is not a $C$-class function. -/
theorem not_isCClassFunction_sub_div_zero_add :
    ¬ IsCClassFunction (fun s t : ℝ ↦ s - t / (0 + t)) :=
  fun hf ↦ not_continuousOn_sub_div_zero_add hf.continuousOn

/-- For $k \le 0$, $(s, t) \mapsto s - \frac{t}{k + t}$ is not a $C$-class function on
$[0, \infty)^2$. -/
theorem not_isCClassFunction_sub_div_const_add_of_nonpos {k : ℝ} (hk : k ≤ 0) :
    ¬ IsCClassFunction (fun s t : ℝ ↦ s - t / (k + t)) := by
  rcases eq_or_lt_of_le hk with rfl | hk_neg
  · exact not_isCClassFunction_sub_div_zero_add
  · intro hf
    have ht : 0 ≤ -k / 2 := by linarith
    have hle := hf.map_zero_left_le ht
    have hkne : k / 2 ≠ 0 := by linarith
    have hcalc : (0 : ℝ) - (-k / 2) / (k + -k / 2) = 1 := by
      have hden : k + -k / 2 = k / 2 := by ring
      rw [hden, neg_div, neg_div_self hkne, sub_neg_eq_add, zero_add]
    linarith

/-- Exact parameter classification of $(s, t) \mapsto s - \frac{t}{k + t}$: it belongs to
$\mathcal{C}$ if and only if $0 < k$. -/
theorem isCClassFunction_sub_div_const_add_iff {k : ℝ} :
    IsCClassFunction (fun s t : ℝ ↦ s - t / (k + t)) ↔ 0 < k :=
  ⟨fun hf ↦ lt_of_not_ge fun hk ↦ not_isCClassFunction_sub_div_const_add_of_nonpos hk hf,
    isCClassFunction_sub_div_const_add⟩

/-- Superlinear rational subtractive family:
$(s, t) \mapsto s - \frac{2 + t}{1 + t} t$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_sub_two_add_div_one_add_mul :
    IsCClassFunction (fun s t : ℝ ↦ s - (2 + t) / (1 + t) * t) :=
  isCClassFunction_sub_of_zero_iff
    (((continuous_const.add continuous_id).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
      fun t (ht : 0 ≤ t) ↦ by change 1 + t ≠ 0; linarith).mul
      continuousOn_id)
    (fun t ht ↦ mul_nonneg (div_nonneg (by linarith) (by linarith)) ht)
    fun t ht h0 ↦ (mul_eq_zero.mp h0).resolve_left
      (div_pos (by linarith) (by linarith)).ne'

/-- $(s, t) \mapsto s - \frac{2 + t}{1 + t} t$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_sub_two_add_div_one_add_mul :
    IsPointedCClassFunction (fun s t : ℝ ↦ s - (2 + t) / (1 + t) * t) :=
  ⟨isCClassFunction_sub_two_add_div_one_add_mul, by norm_num⟩

/-- Left-variable multiplier family (Rakotch-type): if $\beta : \mathbb{R} \to \mathbb{R}$ is
continuous on $[0, \infty)$ and satisfies $\beta(s) < 1$ for all $s > 0$, then
$(s, t) \mapsto s \beta(s)$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_mul_of_lt_one_of_pos {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_lt : ∀ s > 0, β s < 1) :
    IsCClassFunction (fun s _ : ℝ ↦ s * β s) := by
  refine ⟨continuousOn_fst.mul (hβ_cont.comp continuousOn_fst fun p hp ↦ hp.1),
    fun s hs _ _ ↦ ?_, fun s hs _ _ heq ↦ ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · exact (mul_lt_of_lt_one_right hs_pos (hβ_lt s hs_pos)).le
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact Or.inl rfl
    · exact absurd heq (mul_lt_of_lt_one_right hs_pos (hβ_lt s hs_pos)).ne

/-- Left-variable multiplier family (Geraghty–Ansari form): if $\beta : \mathbb{R} \to \mathbb{R}$
is continuous on $[0, \infty)$ and satisfies $\beta(s) < 1$ for all $s \ge 0$, then
$(s, t) \mapsto s \beta(s)$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_mul_of_lt_one {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_lt : ∀ s ≥ 0, β s < 1) :
    IsCClassFunction (fun s _ : ℝ ↦ s * β s) :=
  isCClassFunction_mul_of_lt_one_of_pos hβ_cont fun s hs ↦ hβ_lt s hs.le

/-- Pointed left-variable multiplier family: if $\beta$ is continuous on $[0, \infty)$ and
$\beta(s) < 1$ for all $s > 0$, then $(s, t) \mapsto s \beta(s)$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_mul_of_lt_one_of_pos {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_lt : ∀ s > 0, β s < 1) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ s * β s) :=
  ⟨isCClassFunction_mul_of_lt_one_of_pos hβ_cont hβ_lt, zero_mul _⟩

/-- Left-subtractive gauge family: if $\varphi : \mathbb{R} \to \mathbb{R}$ is continuous and
nonnegative on $[0, \infty)$ with $\varphi(s) = 0 \implies s = 0$ on $[0, \infty)$, then
$(s, t) \mapsto s - \varphi(s)$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_sub_left_of_zero_iff {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_nn : ∀ s ≥ 0, 0 ≤ φ s) (hφ_zero : ∀ s ≥ 0, φ s = 0 → s = 0) :
    IsCClassFunction (fun s _ : ℝ ↦ s - φ s) :=
  ⟨continuousOn_fst.sub (hφ_cont.comp continuousOn_fst fun p hp ↦ hp.1),
    fun s hs _ _ ↦ sub_le_self s (hφ_nn s hs),
    fun s hs _ _ heq ↦ Or.inl (hφ_zero s hs (by linarith))⟩

/-- Pointed left-subtractive gauge family: if $\varphi : \mathbb{R} \to \mathbb{R}$ is continuous
and nonnegative on $[0, \infty)$ with $\varphi(s) = 0 \iff s = 0$ on $[0, \infty)$, then
$(s, t) \mapsto s - \varphi(s)$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_sub_left_of_zero_iff {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_nn : ∀ s ≥ 0, 0 ≤ φ s)
    (hφ_zero : ∀ s ≥ 0, φ s = 0 ↔ s = 0) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ s - φ s) :=
  ⟨isCClassFunction_sub_left_of_zero_iff hφ_cont hφ_nn fun s hs ↦ (hφ_zero s hs).mp,
    by simp [(hφ_zero 0 le_rfl).mpr rfl]⟩

/-- For any altering distance function $\psi \in \Phi$, $(s, t) \mapsto s - \psi(s)$ belongs to
$\mathcal{C}_0$. -/
theorem IsAlteringDistanceFun.isPointedCClassFunction_sub_left {ψ : ℝ → ℝ}
    (hψ : IsAlteringDistanceFun ψ) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ s - ψ s) :=
  isPointedCClassFunction_sub_left_of_zero_iff hψ.continuousOn (fun _ hs ↦ hψ.map_nonneg hs)
    fun _ hs ↦ hψ.map_eq_zero_iff hs

/-- Boundary extension of strict upper bounds on $(0, \infty)^2$: if $\mathrm{uncurry}\,h$ is
continuous on $[0, \infty)^2$ and $h(s, t) < 1$ for all $s > 0$ and $t > 0$, then $h(s, t) \le 1$
for all $s, t \ge 0$. -/
theorem le_one_of_continuousOn_of_lt_one_pos {h : ℝ → ℝ → ℝ}
    (hh_cont : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ici 0))
    (hh_lt : ∀ s > 0, ∀ t > 0, h s t < 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    h s t ≤ 1 := by
  let u : ℕ → ℝ × ℝ := fun n ↦ (s + 1 / ((n : ℝ) + 1), t + 1 / ((n : ℝ) + 1))
  have hu_pos : ∀ n, 0 < (u n).1 ∧ 0 < (u n).2 := fun n ↦
    ⟨add_pos_of_nonneg_of_pos hs (by positivity), add_pos_of_nonneg_of_pos ht (by positivity)⟩
  have hu_mem : ∀ n, u n ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
    fun n ↦ ⟨(hu_pos n).1.le, (hu_pos n).2.le⟩
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_tend : Tendsto u atTop (𝓝 (s, t)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hinv
    · simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hinv
  have hh_tend : Tendsto (fun n ↦ h (u n).1 (u n).2) atTop (𝓝 (h s t)) :=
    (hh_cont (s, t) ⟨hs, ht⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall hu_mem))
  exact le_of_tendsto hh_tend (Eventually.of_forall fun n ↦
    (hh_lt (u n).1 (hu_pos n).1 (u n).2 (hu_pos n).2).le)

/-- Two-variable multiplier family: if $\mathrm{uncurry}\,h$ is continuous on $[0, \infty)^2$ and
$h(s, t) < 1$ for all $s > 0$ and $t > 0$, then $(s, t) \mapsto s \, h(s, t)$ is a $C$-class
function on $[0, \infty)^2$. -/
theorem isCClassFunction_mul_of_lt_one_pos {h : ℝ → ℝ → ℝ}
    (hh_cont : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ici 0))
    (hh_lt : ∀ s > 0, ∀ t > 0, h s t < 1) :
    IsCClassFunction (fun s t ↦ s * h s t) := by
  refine ⟨continuousOn_fst.mul hh_cont, fun s hs t ht ↦ ?_, fun s hs t ht heq ↦ ?_⟩
  · exact mul_le_of_le_one_right hs (le_one_of_continuousOn_of_lt_one_pos hh_cont hh_lt hs ht)
  · by_contra! hpos
    have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hpos.1)
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm hpos.2)
    exact (mul_lt_of_lt_one_right hs_pos (hh_lt s hs_pos t ht_pos)).ne heq

/-- For every continuous $h$ on $[0, \infty)^2$ with $h < 1$ on $(0, \infty)^2$,
$(s, t) \mapsto s \, h(s, t)$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_mul_of_lt_one_pos {h : ℝ → ℝ → ℝ}
    (hh_cont : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ici 0))
    (hh_lt : ∀ s > 0, ∀ t > 0, h s t < 1) :
    IsPointedCClassFunction (fun s t ↦ s * h s t) :=
  ⟨isCClassFunction_mul_of_lt_one_pos hh_cont hh_lt, zero_mul _⟩

/-- Root-logarithm power family: for every $n \in \mathbb{N}$ with $1 \le n$,
$(s, t) \mapsto (\log(1 + s^n))^{1 / n}$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_log_one_add_pow_rpow_inv {n : ℕ} (hn : 1 ≤ n) :
    IsCClassFunction (fun s _ : ℝ ↦ (Real.log (1 + s ^ n)) ^ (1 / (n : ℝ))) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hinv_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnR
  have hlog_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (1 + p.1 ^ n)) (Ici 0 ×ˢ Ici 0) :=
    (continuous_const.add (continuous_fst.pow n)).continuousOn.log fun p hp ↦ by
      have hp0 : 0 ≤ p.1 ^ n := pow_nonneg hp.1 n
      change 1 + p.1 ^ n ≠ 0
      linarith
  have hcont : ContinuousOn
      (Function.uncurry fun s _ : ℝ ↦ (Real.log (1 + s ^ n)) ^ (1 / (n : ℝ)))
      (Ici 0 ×ˢ Ici 0) :=
    hlog_cont.rpow_const fun _ _ ↦ Or.inr hinv_pos.le
  have hpow_root : ∀ s : ℝ, 0 ≤ s → (s ^ n) ^ (1 / (n : ℝ)) = s := fun s hs ↦ by
    rw [← Real.rpow_natCast s n, ← Real.rpow_mul hs, mul_one_div_cancel hnR.ne', Real.rpow_one]
  refine ⟨hcont, fun s hs _ _ ↦ ?_, fun s hs _ _ heq ↦ ?_⟩
  · have hu : 0 ≤ s ^ n := pow_nonneg hs n
    have hlog_nn : 0 ≤ Real.log (1 + s ^ n) := Real.log_nonneg (by linarith)
    have hexp_le : 1 + s ^ n ≤ Real.exp (s ^ n) := by
      simpa [add_comm] using Real.add_one_le_exp (s ^ n)
    have hlog_le : Real.log (1 + s ^ n) ≤ s ^ n :=
      (Real.log_le_log (by linarith) hexp_le).trans_eq (Real.log_exp (s ^ n))
    exact (Real.rpow_le_rpow hlog_nn hlog_le hinv_pos.le).trans_eq (hpow_root s hs)
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact Or.inl rfl
    · have hu_pos : 0 < s ^ n := pow_pos hs_pos n
      have hlog_nn : 0 ≤ Real.log (1 + s ^ n) := Real.log_nonneg (by linarith)
      have hexp_lt : 1 + s ^ n < Real.exp (s ^ n) := by
        simpa [add_comm] using Real.add_one_lt_exp hu_pos.ne'
      have hlog_lt : Real.log (1 + s ^ n) < s ^ n :=
        (Real.log_lt_log (by linarith) hexp_lt).trans_eq (Real.log_exp (s ^ n))
      have hlt : (Real.log (1 + s ^ n)) ^ (1 / (n : ℝ)) < s :=
        (Real.rpow_lt_rpow hlog_nn hlog_lt hinv_pos).trans_eq (hpow_root s hs)
      exact absurd heq hlt.ne

/-- For every $n \in \mathbb{N}$ with $1 \le n$,
$(s, t) \mapsto (\log(1 + s^n))^{1 / n}$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_log_one_add_pow_rpow_inv {n : ℕ} (hn : 1 ≤ n) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ (Real.log (1 + s ^ n)) ^ (1 / (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hinv0 : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn0)
  exact ⟨isCClassFunction_log_one_add_pow_rpow_inv hn, by
    dsimp only
    rw [zero_pow hn0, add_zero, Real.log_one, Real.zero_rpow hinv0]⟩

/-- At $n = 0$, $(s, t) \mapsto (\log(1 + s^0))^{1 / 0} = 1$ fails `IsCClassFunction`. -/
theorem not_isCClassFunction_log_one_add_pow_zero_rpow_inv :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ (Real.log (1 + s ^ (0 : ℕ))) ^ (1 / ((0 : ℕ) : ℝ))) := by
  intro hf
  have h0 := hf.map_zero_zero_le
  simp at h0
  linarith

/-- Exact natural-exponent classification: $(s, t) \mapsto (\log(1 + s^n))^{1 / n}$ belongs to
$\mathcal{C}$ if and only if $1 \le n$. -/
theorem isCClassFunction_log_one_add_pow_rpow_inv_iff {n : ℕ} :
    IsCClassFunction (fun s _ : ℝ ↦ (Real.log (1 + s ^ n)) ^ (1 / (n : ℝ))) ↔ 1 ≤ n := by
  refine ⟨fun hf ↦ ?_, isCClassFunction_log_one_add_pow_rpow_inv⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd hf not_isCClassFunction_log_one_add_pow_zero_rpow_inv
  · exact hpos

/-- Left-variable rational-power damping: for every $r > 0$,
$(s, t) \mapsto \frac{s}{(1 + s)^r}$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_div_one_add_left_rpow {r : ℝ} (hr : 0 < r) :
    IsCClassFunction (fun s _ : ℝ ↦ s / (1 + s) ^ r) := by
  have hβ_cont : ContinuousOn (fun s : ℝ ↦ ((1 + s) ^ r)⁻¹) (Ici 0) :=
    ((continuous_const.add continuous_id).continuousOn.rpow continuousOn_const
      fun _ _ ↦ Or.inr hr).inv₀ fun s (hs : 0 ≤ s) ↦
        (Real.rpow_pos_of_pos (by change 0 < 1 + s; linarith) r).ne'
  have hβ_lt : ∀ s : ℝ, s > 0 → ((1 + s) ^ r)⁻¹ < 1 := fun s hs ↦
    inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hr)
  exact (isCClassFunction_mul_of_lt_one_of_pos hβ_cont hβ_lt).congr
    fun s _ _ _ ↦ (div_eq_mul_inv s ((1 + s) ^ r)).symm

/-- For every $r > 0$, $(s, t) \mapsto \frac{s}{(1 + s)^r}$ belongs to $\mathcal{C}_0$. -/
theorem isPointedCClassFunction_div_one_add_left_rpow {r : ℝ} (hr : 0 < r) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ s / (1 + s) ^ r) :=
  ⟨isCClassFunction_div_one_add_left_rpow hr, zero_div _⟩

/-- For $r \le 0$, $(s, t) \mapsto \frac{s}{(1 + s)^r}$ is not a $C$-class function on
$[0, \infty)^2$. -/
theorem not_isCClassFunction_div_one_add_left_rpow_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ s / (1 + s) ^ r) := by
  intro hf
  have hlt := hf.lt_left zero_lt_one zero_lt_one
  have hpow_pos : 0 < (1 + (1 : ℝ)) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hpow_le : (1 + (1 : ℝ)) ^ r ≤ 1 := by
    have h := (Real.rpow_le_rpow_left_iff (x := (2 : ℝ)) one_lt_two).mpr hr
    norm_num at h ⊢
    exact h
  have hge : 1 ≤ (1 : ℝ) / (1 + 1) ^ r := (one_le_div hpow_pos).mpr hpow_le
  linarith

/-- Exact parameter classification of $(s, t) \mapsto \frac{s}{(1 + s)^r}$: it belongs to
$\mathcal{C}$ if and only if $0 < r$. -/
theorem isCClassFunction_div_one_add_left_rpow_iff {r : ℝ} :
    IsCClassFunction (fun s _ : ℝ ↦ s / (1 + s) ^ r) ↔ 0 < r :=
  ⟨fun hf ↦ lt_of_not_ge fun hr ↦ not_isCClassFunction_div_one_add_left_rpow_of_nonpos hr hf,
    isCClassFunction_div_one_add_left_rpow⟩

/-- Complete refutation of the unparenthesized half-logarithm: for every $a \in \mathbb{R}$,
$(s, t) \mapsto \frac{\log(1 + a^s)}{2}$ is not a $C$-class function on $[0, \infty)^2$, because
at $(0, 0)$ it evaluates to $\frac{\log 2}{2} > 0$. -/
theorem not_isCClassFunction_log_one_add_rpow_div_two (a : ℝ) :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ Real.log (1 + a ^ s) / 2) := by
  intro hf
  have hle := hf.map_zero_zero_le
  have hpos : 0 < Real.log (1 + a ^ (0 : ℝ)) / 2 := by
    rw [Real.rpow_zero]
    norm_num
    exact Real.log_pos one_lt_two
  exact not_lt_of_ge hle hpos

/-- Parenthesized half-logarithm family: for $0 < a \le \exp(1)$,
$(s, t) \mapsto \log\bigl(\frac{1 + a^s}{2}\bigr)$ is a $C$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_log_one_add_rpow_div_two_inside {a : ℝ} (ha0 : 0 < a)
    (hae : a ≤ Real.exp 1) :
    IsCClassFunction (fun s _ : ℝ ↦ Real.log ((1 + a ^ s) / 2)) := by
  have harg_pos : ∀ s : ℝ, 0 < (1 + a ^ s) / 2 :=
    fun s ↦ div_pos (add_pos zero_lt_one (Real.rpow_pos_of_pos ha0 s)) zero_lt_two
  have hcont : ContinuousOn
      (Function.uncurry fun s _ : ℝ ↦ Real.log ((1 + a ^ s) / 2)) (Ici 0 ×ˢ Ici 0) :=
    (((continuousOn_const.add
      (continuousOn_const.rpow continuousOn_fst fun _ _ ↦ Or.inl ha0.ne')).div_const 2).log
      fun p _ ↦ (harg_pos p.1).ne')
  have hstrict : ∀ s > 0, Real.log ((1 + a ^ s) / 2) < s := fun s hs_pos ↦ by
    rcases le_or_gt a 1 with ha1 | ha1
    · have has_le : a ^ s ≤ 1 := Real.rpow_le_one ha0.le ha1 hs_pos.le
      have hdiv_le : (1 + a ^ s) / 2 ≤ 1 := by linarith
      exact (Real.log_nonpos (harg_pos s).le hdiv_le).trans_lt hs_pos
    · have has_gt : 1 < a ^ s := Real.one_lt_rpow ha1 hs_pos
      have hdiv_lt : (1 + a ^ s) / 2 < a ^ s := by linarith
      have hlog_lt : Real.log ((1 + a ^ s) / 2) < s * Real.log a :=
        (Real.log_lt_log (harg_pos s) hdiv_lt).trans_eq (Real.log_rpow ha0 s)
      have hloga_le : Real.log a ≤ 1 :=
        (Real.log_le_log ha0 hae).trans_eq (Real.log_exp 1)
      exact hlog_lt.trans_le (mul_le_of_le_one_right hs_pos.le hloga_le)
  refine ⟨hcont, fun s hs _ _ ↦ ?_, fun s hs _ _ heq ↦ ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · norm_num
    · exact (hstrict s hs_pos).le
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact Or.inl rfl
    · exact absurd heq (hstrict s hs_pos).ne

/-- For $0 < a \le \exp(1)$, $(s, t) \mapsto \log\bigl(\frac{1 + a^s}{2}\bigr)$ belongs to
$\mathcal{C}_0$. -/
theorem isPointedCClassFunction_log_one_add_rpow_div_two_inside {a : ℝ} (ha0 : 0 < a)
    (hae : a ≤ Real.exp 1) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ Real.log ((1 + a ^ s) / 2)) :=
  ⟨isCClassFunction_log_one_add_rpow_div_two_inside ha0 hae, by norm_num⟩

/-- For $a > \exp(1)$, $(s, t) \mapsto \log\bigl(\frac{1 + a^s}{2}\bigr)$ fails $f(s, t) \le s$
for large $s > 0$ because $\log\bigl(\frac{1 + a^s}{2}\bigr) > s \log a - \log 2$. -/
theorem not_isCClassFunction_log_one_add_rpow_div_two_inside_of_exp_one_lt {a : ℝ}
    (ha : Real.exp 1 < a) :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ Real.log ((1 + a ^ s) / 2)) := by
  intro hf
  have ha0 : 0 < a := (Real.exp_pos 1).trans ha
  have hlog_gt : 1 < Real.log a :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) ha)
  have hd : 0 < Real.log a - 1 := sub_pos.mpr hlog_gt
  let s : ℝ := (Real.log 2 + 1) / (Real.log a - 1)
  have hs_pos : 0 < s :=
    div_pos (add_pos (Real.log_pos one_lt_two) zero_lt_one) hd
  have hle := hf.le_left hs_pos.le le_rfl
  have has_pos : 0 < a ^ s := Real.rpow_pos_of_pos ha0 s
  have hlog_lower : Real.log (a ^ s / 2) < Real.log ((1 + a ^ s) / 2) :=
    Real.log_lt_log (div_pos has_pos zero_lt_two) (by linarith)
  have hcalc : Real.log (a ^ s / 2) = s + 1 := by
    rw [Real.log_div has_pos.ne' two_ne_zero, Real.log_rpow ha0]
    have hmul : s * (Real.log a - 1) = Real.log 2 + 1 := div_mul_cancel₀ _ hd.ne'
    linarith
  linarith

/-- Exact positive-base classification of $(s, t) \mapsto \log\bigl(\frac{1 + a^s}{2}\bigr)$:
for $a > 0$, it is a $C$-class function if and only if $a \le \exp(1)$. -/
theorem isCClassFunction_log_one_add_rpow_div_two_inside_iff {a : ℝ} (ha0 : 0 < a) :
    IsCClassFunction (fun s _ : ℝ ↦ Real.log ((1 + a ^ s) / 2)) ↔ a ≤ Real.exp 1 :=
  ⟨fun hf ↦ le_of_not_gt fun ha ↦
      not_isCClassFunction_log_one_add_rpow_div_two_inside_of_exp_one_lt ha hf,
    isCClassFunction_log_one_add_rpow_div_two_inside ha0⟩

/-- Continuity criterion for left-projection Boyd–Wong gauges: if $\varphi(0) = 0$ and
$\varphi(s) < s$ for all $s > 0$, then $(s, t) \mapsto \varphi(s)$ is a $C$-class function on
$[0, \infty)^2$ if and only if $\varphi$ is continuous on $[0, \infty)$. -/
theorem isCClassFunction_const_right_iff_continuousOn {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_lt : ∀ s > 0, φ s < s) :
    IsCClassFunction (fun s _ : ℝ ↦ φ s) ↔ ContinuousOn φ (Ici 0) := by
  constructor
  · intro hf
    have hemb : ContinuousOn (fun s : ℝ ↦ (s, (0 : ℝ))) (Ici 0) :=
      continuousOn_id.prodMk continuousOn_const
    exact hf.continuousOn.comp hemb fun s hs ↦ ⟨hs, le_rfl⟩
  · intro hcont
    refine ⟨hcont.comp continuousOn_fst fun p hp ↦ hp.1,
      fun s hs _ _ ↦ ?_, fun s hs _ _ heq ↦ ?_⟩
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · exact hφ0.le
      · exact (hφ_lt s hs_pos).le
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · exact Or.inl rfl
      · exact absurd heq (hφ_lt s hs_pos).ne

/-- Pointed continuity criterion for left-projection Boyd–Wong gauges. -/
theorem isPointedCClassFunction_const_right_iff_continuousOn {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_lt : ∀ s > 0, φ s < s) :
    IsPointedCClassFunction (fun s _ : ℝ ↦ φ s) ↔ ContinuousOn φ (Ici 0) :=
  ⟨fun hf ↦ (isCClassFunction_const_right_iff_continuousOn hφ0 hφ_lt).mp hf.isCClassFunction,
    fun hcont ↦ ⟨(isCClassFunction_const_right_iff_continuousOn hφ0 hφ_lt).mpr hcont, hφ0⟩⟩

/-- Discontinuous upper semicontinuous Boyd–Wong spike gauge on $\mathbb{R}$, taking value
$\frac{1}{2}$ at $s = 1$ and $0$ elsewhere. -/
@[expose] noncomputable def uscSpikeGauge (s : ℝ) : ℝ :=
  if s = 1 then 1 / 2 else 0

/-- Unfolding identity for `uscSpikeGauge`. -/
lemma uscSpikeGauge_def : uscSpikeGauge = fun s : ℝ ↦ if s = 1 then 1 / 2 else 0 :=
  rfl

/-- Evaluation formula for `uscSpikeGauge s`. -/
@[simp, grind =]
lemma uscSpikeGauge_apply (s : ℝ) : uscSpikeGauge s = if s = 1 then 1 / 2 else 0 :=
  rfl

/-- `uscSpikeGauge` vanishes at $0$. -/
theorem uscSpikeGauge_zero : uscSpikeGauge 0 = 0 := by
  simp

/-- `uscSpikeGauge` takes value $\frac{1}{2}$ at $1$. -/
theorem uscSpikeGauge_one : uscSpikeGauge 1 = 1 / 2 := by
  simp

/-- `uscSpikeGauge` is nonnegative everywhere on $\mathbb{R}$. -/
theorem uscSpikeGauge_nonneg (s : ℝ) : 0 ≤ uscSpikeGauge s := by
  rw [uscSpikeGauge_apply]
  split_ifs <;> norm_num

/-- `uscSpikeGauge` is bounded above by $\frac{1}{2}$ everywhere on $\mathbb{R}$. -/
theorem uscSpikeGauge_le_half (s : ℝ) : uscSpikeGauge s ≤ 1 / 2 := by
  rw [uscSpikeGauge_apply]
  split_ifs <;> norm_num

/-- `uscSpikeGauge` is globally upper semicontinuous on $\mathbb{R}$. -/
theorem upperSemicontinuous_uscSpikeGauge : UpperSemicontinuous uscSpikeGauge := by
  intro s c hc
  by_cases hs : s = 1
  · subst hs
    rw [uscSpikeGauge_one] at hc
    exact Eventually.of_forall fun y ↦ (uscSpikeGauge_le_half y).trans_lt hc
  · have hc0 : 0 < c := by simpa [hs] using hc
    filter_upwards [compl_singleton_mem_nhds hs] with y hy
    have hne : y ≠ 1 := hy
    simpa [hne] using hc0

/-- `uscSpikeGauge` satisfies the strict Boyd–Wong contraction bound $\varphi(s) < s$ for all
$s > 0$. -/
theorem uscSpikeGauge_lt_self {s : ℝ} (hs : 0 < s) : uscSpikeGauge s < s := by
  rw [uscSpikeGauge_apply]
  split_ifs with h1
  · subst h1
    norm_num
  · exact hs

/-- `uscSpikeGauge` is not continuous on $[0, \infty)$ because it jumps at $s = 1$. -/
theorem not_continuousOn_uscSpikeGauge_Ici : ¬ ContinuousOn uscSpikeGauge (Ici 0) := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hu_mem : ∀ n, u n ∈ Ici (0 : ℝ) := fun _ ↦ mem_Ici.mpr (by positivity)
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    simpa only [u, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_tend : Tendsto (fun n ↦ uscSpikeGauge (u n)) atTop (𝓝 (uscSpikeGauge 1)) :=
    (hcont 1 zero_le_one).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall hu_mem))
  have hval : (fun n : ℕ ↦ uscSpikeGauge (u n)) = fun _ ↦ (0 : ℝ) := by
    ext n
    have hgt : 1 < u n := lt_add_of_pos_right 1 (by positivity)
    simp [hgt.ne']
  rw [hval, uscSpikeGauge_one] at hf_tend
  have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hf_tend
  norm_num at heq

/-- Despite being nonnegative, upper semicontinuous, vanishing at $0$, and strictly below the
identity on $(0, \infty)$, `(s, _) ↦ uscSpikeGauge s` is not a $C$-class function. -/
theorem not_isCClassFunction_uscSpikeGauge :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ uscSpikeGauge s) :=
  fun hf ↦ not_continuousOn_uscSpikeGauge_Ici
    ((isCClassFunction_const_right_iff_continuousOn uscSpikeGauge_zero
      fun _ hs ↦ uscSpikeGauge_lt_self hs).mp hf)

end ExtendedCClassCatalog

section AnsariMonotoneTriples

open Set

/-- Ansari's piecewise square-root/quadratic altering distance gauge
$\psi(x) = \sqrt{x}$ for $x \le 1$ and $\psi(x) = x^2$ for $x > 1$. -/
@[expose] noncomputable def ansariSqrtSqGauge (x : ℝ) : ℝ :=
  if x ≤ 1 then Real.sqrt x else x ^ 2

/-- Unfolding identity for `ansariSqrtSqGauge`. -/
lemma ansariSqrtSqGauge_def :
    ansariSqrtSqGauge = fun x : ℝ ↦ if x ≤ 1 then Real.sqrt x else x ^ 2 :=
  rfl

/-- Evaluation formula for `ansariSqrtSqGauge x`. -/
@[simp, grind =]
lemma ansariSqrtSqGauge_apply (x : ℝ) :
    ansariSqrtSqGauge x = if x ≤ 1 then Real.sqrt x else x ^ 2 :=
  rfl

/-- On $(-\infty, 1]$, `ansariSqrtSqGauge x` equals $\sqrt{x}$. -/
theorem ansariSqrtSqGauge_of_le_one {x : ℝ} (hx : x ≤ 1) :
    ansariSqrtSqGauge x = Real.sqrt x := by
  simp [hx]

/-- On $(1, \infty)$, `ansariSqrtSqGauge x` equals $x^2$. -/
theorem ansariSqrtSqGauge_of_one_lt {x : ℝ} (hx : 1 < x) :
    ansariSqrtSqGauge x = x ^ 2 := by
  rw [ansariSqrtSqGauge_apply]
  split_ifs with hle
  · linarith
  · rfl

/-- On $[1, \infty)$, `ansariSqrtSqGauge x` agrees with $x^2$ (matching $\sqrt{1} = 1^2$ at the
knot $x = 1$). -/
theorem ansariSqrtSqGauge_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    ansariSqrtSqGauge x = x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · exact ansariSqrtSqGauge_of_one_lt hlt

/-- `ansariSqrtSqGauge` is continuous on all of $\mathbb{R}$. -/
theorem continuous_ansariSqrtSqGauge : Continuous ansariSqrtSqGauge :=
  Real.continuous_sqrt.if_le (continuous_pow 2) continuous_id continuous_const
    fun x hx ↦ by subst hx; norm_num

/-- `ansariSqrtSqGauge` is a Khan–Swaleh–Sessa altering distance function in $\Phi$. -/
theorem isAlteringDistanceFun_ansariSqrtSqGauge :
    IsAlteringDistanceFun ansariSqrtSqGauge := by
  refine ⟨fun x (hx : 0 ≤ x) ↦ ?_, continuous_ansariSqrtSqGauge.continuousOn,
    fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ansariSqrtSqGauge_apply]
    split_ifs
    · exact Real.sqrt_nonneg x
    · exact sq_nonneg x
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [ansariSqrtSqGauge_of_le_one (hxy.trans hy1), ansariSqrtSqGauge_of_le_one hy1]
      exact Real.sqrt_le_sqrt hxy
    · rcases le_or_gt x 1 with hx1 | hx1
      · rw [ansariSqrtSqGauge_of_le_one hx1, ansariSqrtSqGauge_of_one_lt hy1]
        have h1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
        nlinarith
      · rw [ansariSqrtSqGauge_of_one_lt hx1, ansariSqrtSqGauge_of_one_lt hy1]
        exact pow_le_pow_left₀ hx hxy 2
  · constructor
    · intro h0
      rcases le_or_gt x 1 with hx1 | hx1
      · rw [ansariSqrtSqGauge_of_le_one hx1] at h0
        exact (Real.sqrt_eq_zero hx).mp h0
      · rw [ansariSqrtSqGauge_of_one_lt hx1] at h0
        nlinarith
    · rintro rfl
      simp

/-- Pointwise domination $x^2 \le \psi(x)$ on $[0, \infty)$ for `ansariSqrtSqGauge`. -/
theorem sq_le_ansariSqrtSqGauge {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ ansariSqrtSqGauge x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [ansariSqrtSqGauge_of_le_one hx1]
    let u : ℝ := Real.sqrt x
    have hu0 : 0 ≤ u := Real.sqrt_nonneg x
    have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr hx1
    have hsq : u ^ 2 = x := Real.sq_sqrt hx
    have hpoly : u ^ 4 ≤ u := by
      have hfac : 0 ≤ u * (1 - u) * (1 + u + u ^ 2) :=
        mul_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hu1)) (by positivity)
      linarith
    calc
      x ^ 2 = (u ^ 2) ^ 2 := by rw [hsq]
      _ = u ^ 4 := by ring
      _ ≤ u := hpoly
  · rw [ansariSqrtSqGauge_of_one_lt hx1]

/-- Pointwise domination $\frac{1}{2} x^2 \le \psi(x)$ on $[0, \infty)$ for `ansariSqrtSqGauge`. -/
theorem half_sq_le_ansariSqrtSqGauge {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 ≤ ansariSqrtSqGauge x :=
  (half_le_self (sq_nonneg x)).trans (sq_le_ansariSqrtSqGauge hx)

/-- Positive benchmark triple: $(\psi, \sqrt{\cdot}, (s, t) \mapsto s - t)$ with
$\psi =$ `ansariSqrtSqGauge` satisfies `IsMonotoneCClassTriple`. -/
theorem isMonotoneCClassTriple_ansariSqrtSqGauge_sqrt :
    IsMonotoneCClassTriple ansariSqrtSqGauge Real.sqrt (fun s t ↦ s - t) := by
  intro x y hx hy hxy
  dsimp only
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [ansariSqrtSqGauge_of_le_one (hxy.trans hy1), ansariSqrtSqGauge_of_le_one hy1,
      sub_self, sub_self]
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [ansariSqrtSqGauge_of_le_one hx1, ansariSqrtSqGauge_of_one_lt hy1, sub_self]
      let v : ℝ := Real.sqrt y
      have hv1 : 1 ≤ v := Real.one_le_sqrt.mpr hy1.le
      have hv_sq : v ^ 2 = y := Real.sq_sqrt hy
      have hpos : 0 ≤ v * (v - 1) * (v ^ 2 + v + 1) :=
        mul_nonneg (mul_nonneg (zero_le_one.trans hv1) (sub_nonneg.mpr hv1)) (by positivity)
      have heq : y ^ 2 - v = v * (v - 1) * (v ^ 2 + v + 1) := by
        rw [← hv_sq]
        ring
      exact heq ▸ hpos
    · rw [ansariSqrtSqGauge_of_one_lt hx1, ansariSqrtSqGauge_of_one_lt hy1]
      let u : ℝ := Real.sqrt x
      let v : ℝ := Real.sqrt y
      have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr hx1.le
      have huv : u ≤ v := Real.sqrt_le_sqrt hxy
      have hu_sq : u ^ 2 = x := Real.sq_sqrt hx
      have hv_sq : v ^ 2 = y := Real.sq_sqrt hy
      have hfac : 0 ≤ (v - u) * ((v + u) * (v ^ 2 + u ^ 2) - 1) :=
        mul_nonneg (sub_nonneg.mpr huv) (by nlinarith)
      have hdiff : (y ^ 2 - v) - (x ^ 2 - u) =
          (v - u) * ((v + u) * (v ^ 2 + u ^ 2) - 1) := by
        rw [← hu_sq, ← hv_sq]
        ring
      linarith

/-- Negative benchmark triple: $(\psi, x \mapsto x^2, (s, t) \mapsto s - t)$ with
$\psi =$ `ansariSqrtSqGauge` fails `IsMonotoneCClassTriple`, as witnessed at $x = \frac{1}{4}$ and
$y = 1$ where $\frac{7}{16} > 0$. -/
theorem not_isMonotoneCClassTriple_ansariSqrtSqGauge_sq :
    ¬ IsMonotoneCClassTriple ansariSqrtSqGauge (fun x ↦ x ^ 2) (fun s t ↦ s - t) := by
  intro h
  have hle := h (x := 1 / 4) (y := 1) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hle
  have h14 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [h14, Real.sqrt_sq (by norm_num)]
  rw [ansariSqrtSqGauge_of_le_one (by norm_num), ansariSqrtSqGauge_of_le_one le_rfl,
    hsqrt, Real.sqrt_one] at hle
  norm_num at hle

/-- Strengthened negative benchmark triple: even with $\varphi(x) = \frac{1}{2} x^2 \le \psi(x)$
satisfying $\psi(x) - \varphi(x) > 0$ on $(0, \infty)$, the triple
$(\psi, x \mapsto \frac{1}{2} x^2, (s, t) \mapsto s - t)$ fails `IsMonotoneCClassTriple`, as
witnessed at $x = \frac{4}{9}$ and $y = 1$ where $\frac{46}{81} > \frac{1}{2}$. -/
theorem not_isMonotoneCClassTriple_ansariSqrtSqGauge_half_sq :
    ¬ IsMonotoneCClassTriple ansariSqrtSqGauge (fun x ↦ x ^ 2 / 2) (fun s t ↦ s - t) := by
  intro h
  have hle := h (x := 4 / 9) (y := 1) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hle
  have h49 : (4 / 9 : ℝ) = (2 / 3) ^ 2 := by norm_num
  have hsqrt : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
    rw [h49, Real.sqrt_sq (by norm_num)]
  rw [ansariSqrtSqGauge_of_le_one (by norm_num), ansariSqrtSqGauge_of_le_one le_rfl,
    hsqrt, Real.sqrt_one] at hle
  norm_num at hle

/-- Linear scaling criterion: for $0 \le m$ and any $\psi$ monotone on $[0, \infty)$,
$(\psi, \varphi, (s, t) \mapsto m s)$ satisfies `IsMonotoneCClassTriple`. -/
theorem isMonotoneCClassTriple_const_mul {ψ φ : ℝ → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hψ : MonotoneOn ψ (Ici 0)) :
    IsMonotoneCClassTriple ψ φ (fun s _ ↦ m * s) :=
  fun _ _ hx hy hxy ↦ mul_le_mul_of_nonneg_left (hψ hx hy hxy) hm

/-- Exact parameter classification for linear subtractive triples:
$(x \mapsto a x, x \mapsto b x, (s, t) \mapsto s - t)$ is monotone on $[0, \infty)$ if and only
if $b \le a$. -/
theorem isMonotoneCClassTriple_linear_sub_iff {a b : ℝ} :
    IsMonotoneCClassTriple (fun x ↦ a * x) (fun x ↦ b * x) (fun s t ↦ s - t) ↔ b ≤ a := by
  constructor
  · intro h
    have hle := h (x := 0) (y := 1) le_rfl zero_le_one zero_le_one
    linarith
  · intro hba x y _ _ hxy
    have hdiff : a * y - b * y - (a * x - b * x) = (a - b) * (y - x) := by ring
    have hnn : 0 ≤ (a - b) * (y - x) := mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hxy)
    linarith

/-- Non-vacuity witness: there exists a monotone $(\psi, \varphi, F)$ triple with $\psi \in \Phi$,
$\varphi \in \Phi_u$, and $F \in \mathcal{C}$. -/
theorem exists_isMonotoneCClassTriple :
    ∃ (ψ φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ),
      IsAlteringDistanceFun ψ ∧ IsAnsariControlFun φ ∧ IsCClassFunction F ∧
        IsMonotoneCClassTriple ψ φ F :=
  ⟨ansariSqrtSqGauge, Real.sqrt, fun s t ↦ s - t,
    isAlteringDistanceFun_ansariSqrtSqGauge,
    isAlteringDistanceFun_sqrt.isAnsariControlFun,
    isCClassFunction_sub,
    isMonotoneCClassTriple_ansariSqrtSqGauge_sqrt⟩

/-- Non-tautology witness: there exist $\psi \in \Phi$, $\varphi \in \Phi_u$, and
$F \in \mathcal{C}$ failing `IsMonotoneCClassTriple`. -/
theorem exists_not_isMonotoneCClassTriple :
    ∃ (ψ φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ),
      IsAlteringDistanceFun ψ ∧ IsAnsariControlFun φ ∧ IsCClassFunction F ∧
        ¬ IsMonotoneCClassTriple ψ φ F :=
  ⟨ansariSqrtSqGauge, fun x ↦ x ^ 2 / 2, fun s t ↦ s - t,
    isAlteringDistanceFun_ansariSqrtSqGauge,
    (isAlteringDistanceFun_sq.const_mul (by norm_num : (0 : ℝ) < 1 / 2)).isAnsariControlFun.congr
      (fun x _ ↦ by ring),
    isCClassFunction_sub,
    not_isMonotoneCClassTriple_ansariSqrtSqGauge_half_sq⟩

end AnsariMonotoneTriples

end PaperLib
